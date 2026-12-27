import OMAReductions.R_arxiv_1912_00614_R1
import Mathlib.Analysis.Convex.KreinMilman

open Set
open scoped BigOperators

private theorem minExtreme {m : ℕ} (Q : Set (Fin m → ℝ))
    (hc : IsClosed Q) (hn : ∀ z ∈ Q, ∀ i, 0 ≤ z i)
    (x : Fin m → ℝ) (hx : x ∈ Q) :
    ∃ y ∈ Q.extremePoints ℝ, (∑ i, y i) ≤ ∑ i, x i := by
  classical
  let f : (Fin m → ℝ) →L[ℝ] ℝ := ∑ i : Fin m, ContinuousLinearMap.proj i
  have hf (z : Fin m → ℝ) : f z = ∑ i, z i := by simp [f]
  let K : Set (Fin m → ℝ) := {z ∈ Q | f z ≤ f x}
  have hkclosed : IsClosed K := hc.inter (isClosed_le f.continuous continuous_const)
  have hk : IsCompact K := by
    apply (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := fun _ => f x)).of_isClosed_subset hkclosed
    intro z hz
    refine ⟨?_, ?_⟩
    · exact fun i => hn z hz.1 i
    · intro i
      have hi : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => hn z hz.1 j) (Finset.mem_univ i)
      exact hi.trans ((hf z) ▸ hz.2)
  obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn ⟨x, hx, le_rfl⟩ f.continuous.continuousOn
  have hglobal (z : Fin m → ℝ) (hz : z ∈ Q) : f y ≤ f z := by
    by_cases h : f z ≤ f x
    · exact hmin ⟨hz, h⟩
    · exact hy.2.trans (le_of_lt (lt_of_not_ge h))
  let F := (-f).toExposed Q
  have hF : IsExposed ℝ Q F := ContinuousLinearMap.toExposed.isExposed
  have hyF : y ∈ F := by
    refine ⟨hy.1, ?_⟩
    intro z hz
    simpa using (neg_le_neg (hglobal z hz))
  have hFK : F ⊆ K := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hh := hz.2 x hx
    simpa using hh
  have hFc : IsCompact F := hk.of_isClosed_subset (hF.isClosed hc) hFK
  obtain ⟨w, hw⟩ := hFc.extremePoints_nonempty ⟨y, hyF⟩
  have hwQ : w ∈ Q.extremePoints ℝ := hF.isExtreme.extremePoints_subset_extremePoints hw
  refine ⟨w, hwQ, ?_⟩
  rw [← hf, ← hf]
  exact (hFK hw.1).2


private theorem coveringClosed {m : ℕ} (C : Finset (Finset (Fin m))) :
    IsClosed (OMA.S_arxiv_1912_00614.coveringPolyhedron C) := by
  change IsClosed {z : Fin m → ℝ | (∀ e, 0 ≤ z e) ∧ ∀ S ∈ C, 1 ≤ ∑ e ∈ S, z e}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_iInter fun S => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finset_sum S (fun i _ => continuous_apply i)))

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H3 := by
  intro m C x hx
  exact minExtreme _ (coveringClosed C) (fun z hz => hz.1) x hx
