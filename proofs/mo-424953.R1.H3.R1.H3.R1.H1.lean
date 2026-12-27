import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Function Set MeasureTheory Module Topology
open scoped InnerProductSpace
open scoped Manifold ContDiff

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

open OMA.R_mo_424953_R1_H3_R1_H3_R1 (range_null_of_small_dimension quotient_projection)

private theorem descend {M : Type} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold 𝓘(ℝ, E 2) ∞ M] [SecondCountableTopology M]
    {n : ℕ} (hn : 5 ≤ n) {f : M → E (n + 1)}
    (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E (n + 1)) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E (n + 1)) f x))
    [Nonempty M] :
    ∃ g : M → E n, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E n) ∞ g ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E n) g x) := by
  let I := 𝓘(ℝ, E 2)
  let J := 𝓘(ℝ, E (n + 1))
  let T : TangentBundle I M → E (n + 1) := fun p => mfderiv I J f p.1 p.2
  have hT : ContMDiff I.tangent J 1 T := by
    exact (contMDiff_snd_tangentBundle_modelSpace (E (n + 1)) J).comp
      (hf.contMDiff_tangentMap (m := 1) (by exact WithTop.coe_le_coe.mpr le_top))
  let : SecondCountableTopology (ModelProd (E 2) (E 2)) :=
    inferInstanceAs (SecondCountableTopology (E 2 × E 2))
  let : SecondCountableTopology (TangentBundle I M) := by
    obtain ⟨s, hs, hc⟩ := TopologicalSpace.countable_cover_nhds
      (fun x : M => (chartAt (E 2) x).open_source.mem_nhds (mem_chart_source (E 2) x))
    let zeroLift (x : M) : TangentBundle I M := ⟨x, 0⟩
    refine ChartedSpace.secondCountable_of_countable_cover (ModelProd (E 2) (E 2)) ?_
      (hs.image zeroLift)
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (show y.1 ∈ ⋃ x ∈ s, (chartAt (E 2) x).source by
      rw [hc]; trivial)
    exact mem_iUnion₂.mpr ⟨zeroLift x, mem_image_of_mem _ hx,
      (TangentBundle.mem_chart_source_iff (I := I) y (zeroLift x)).mpr hy⟩
  have hnull : volume (range T) = 0 := range_null_of_small_dimension volume hT (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin]
    omega)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ range T := by
    by_contra! h
    have heq : range T = univ := eq_univ_of_forall h
    rw [heq] at hnull
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hnull
  have hz0 : z ≠ 0 := by
    intro heq
    obtain ⟨x⟩ := ‹Nonempty M›
    apply hz
    refine ⟨⟨x, 0⟩, ?_⟩
    change (mfderiv I J f x) 0 = z
    rw [heq, map_zero]
    rfl
  obtain ⟨p, hp⟩ := quotient_projection hz0
  refine ⟨p ∘ f, p.contDiff.contMDiff.comp hf, fun x => ?_⟩
  rw [mfderiv_comp x p.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
    p.mfderiv_eq]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let D : TangentSpace I x →L[ℝ] E (n + 1) := mfderiv I J f x
  have hvL : D v ∈ p.ker := hv
  rw [hp] at hvL
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvL
  by_cases hc0 : c = 0
  · have hDv : D v = 0 := by simpa [hc0] using hc.symm
    exact hi x (hDv.trans (map_zero D).symm)
  · exfalso
    apply hz
    refine ⟨⟨x, c⁻¹ • v⟩, ?_⟩
    change D (c⁻¹ • v) = z
    rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

private theorem immersion_five {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (E 2) M]
    [IsManifold 𝓘(ℝ, E 2) ∞ M] [Nonempty M] :
    ∃ g : M → E 5, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ g ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) g x) := by
  obtain ⟨k, f, hf, _, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E 2)) (M := M)
  have descend_all (n : ℕ) (hn : 5 ≤ n) (g : M → E n)
      (hg : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E n) ∞ g)
      (hgi : ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E n) g x)) :
      ∃ g : M → E 5, ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) ∞ g ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 5) g x) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n = 5
      · subst n
        exact ⟨g, hg, hgi⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : 5 ≤ m := by omega
        obtain ⟨f', hf', hi'⟩ := descend hm hg hgi
        exact ih m (by omega) hm f' hf' hi'
  by_cases hk : 5 ≤ k
  · exact descend_all k hk f hf hi
  · obtain ⟨l, hl⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := E k) (M' := E 5)).mp
      (by simpa only [finrank_euclideanSpace_fin] using show k ≤ 5 by omega)
    let p := l.toContinuousLinearMap
    refine ⟨p ∘ f, p.contDiff.contMDiff.comp hf, fun x => ?_⟩
    rw [mfderiv_comp x p.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      p.mfderiv_eq]
    exact hl.comp (hi x)

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H3_R1.H1 := by
  intro M _ _ _ _ _ _ _
  exact immersion_five (M := M)
