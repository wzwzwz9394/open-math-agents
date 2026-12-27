import OMAReductions.R_Erdos103_erdos_103_R1

namespace OMA.R_Erdos103_erdos_103_R1_H2_R1

open EuclideanGeometry Erdos103
open scoped Classical

/-- The remaining extremal estimate concerns only sizes with finitely many matrices.
It involves neither ambient isometries nor a choice of orbit representatives. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let matrices : Set (Fin n → Fin n → ℝ) :=
    {D | ∃ A : Finset ℝ², IsMinimiser n A ∧
    ∃ e : Fin n ≃ ↥A, ∀ i j : Fin n, D i j = dist (e i).val (e j).val}
    ∀ h : matrices.Finite, k * n.factorial < h.toFinset.card

/-- A single orbit contributes at most n! matrices. Pull a labelling back along
the isometry and enumerate the permutations of a fixed labelling of A. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsMinimiser n A →
    ∃ S : Finset (Fin n → Fin n → ℝ), S.card ≤ n.factorial ∧
      ∀ (B : Finset ℝ²), Congruent A B → ∀ e : Fin n ≃ ↥B,
        (fun i j : Fin n => dist (e i).val (e j).val) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_R1.H2 := by
  intro count orbit m
  obtain ⟨N, hN⟩ := count m
  refine ⟨N, fun n hn => ?_⟩
  let matrices : Set (Fin n → Fin n → ℝ) :=
    {D | ∃ A : Finset ℝ², IsMinimiser n A ∧
    ∃ e : Fin n ≃ ↥A, ∀ i j : Fin n, D i j = dist (e i).val (e j).val}
  have build : ∀ k : ℕ, k ≤ m → ∃ A : Fin k → Finset ℝ²,
      (∀ i, IsMinimiser n (A i)) ∧
      ∀ i j, i ≠ j → ¬ Congruent (A i) (A j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, opt, sep⟩ := ih (by omega)
      choose S size cover using fun i => orbit n (A i) (opt i)
      let U := Finset.univ.biUnion S
      have bound : U.card ≤ m * n.factorial := by
        calc
          U.card ≤ ∑ i : Fin k, (S i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, n.factorial := Finset.sum_le_sum fun i _ => size i
          _ = k * n.factorial := by simp
          _ ≤ m * n.factorial := Nat.mul_le_mul_right _ (by omega)
      have fresh : ¬ matrices ⊆ (U : Set (Fin n → Fin n → ℝ)) := by
        intro sub
        have hf := U.finite_toSet.subset sub
        apply (hN n hn hf).not_ge
        exact (Finset.card_le_card (show hf.toFinset ⊆ U from
          fun D hD => sub (hf.mem_toFinset.mp hD))).trans bound
      obtain ⟨D, ⟨B, best, e, he⟩, outside⟩ := Set.not_subset.mp fresh
      have diff (i : Fin k) : ¬ Congruent (A i) B := by
        intro c
        apply outside
        rw [show D = _ from funext fun a => funext fun b => he a b]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, cover i B c e⟩
      refine ⟨Fin.cons B A, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using best
        | succ i => simpa using opt i
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · rename_i j
          simp only [Fin.cons_zero, Fin.cons_succ]
          rintro ⟨f, hf⟩
          apply diff j
          refine ⟨f.symm, ?_⟩
          rw [← hf, Set.image_image]
          simp
        · rename_i i
          simpa using diff i
        · rename_i i j
          simpa using sep i j (fun h => hij (congrArg Fin.succ h))
  exact build m le_rfl

end OMA.R_Erdos103_erdos_103_R1_H2_R1
