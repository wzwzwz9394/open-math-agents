-- Credit: @longvvy
import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1

open OMA.S_metric_tsp_subtour_lp_integrality_gap
open scoped Pointwise

private lemma list_sum_map_mul (a : ℝ) {α : Type*} (c : α → ℝ) (l : List α) :
    (l.map (fun e => a * c e)).sum = a * (l.map c).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [ih, mul_add]

theorem OMA.solution :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1.H1 := by
  intro n c a ha
  constructor
  · unfold sep
    have hset :
        {s : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x ∧
          s = ∑ e ∈ completeEdges n, a * c e * x e} =
        a • {s : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x ∧
          s = ∑ e ∈ completeEdges n, c e * x e} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨∑ e ∈ completeEdges n, c e * x e, ⟨x, hx, rfl⟩, ?_⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      · rintro ⟨s₀, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
    rw [hset, Real.sInf_smul_of_nonneg ha, smul_eq_mul]
  · unfold tsp
    have hset :
        {t : ℝ | ∃ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v),
          p.IsHamiltonianCycle ∧ t = (p.edges.map (fun e => a * c e)).sum} =
        a • {t : ℝ | ∃ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v),
          p.IsHamiltonianCycle ∧ t = (p.edges.map c).sum} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨v, p, hp, rfl⟩
        exact ⟨(p.edges.map c).sum, ⟨v, p, hp, rfl⟩, (list_sum_map_mul a c p.edges).symm⟩
      · rintro ⟨t₀, ⟨v, p, hp, rfl⟩, rfl⟩
        exact ⟨v, p, hp, (list_sum_map_mul a c p.edges).symm⟩
    rw [hset, Real.sInf_smul_of_nonneg ha, smul_eq_mul]
