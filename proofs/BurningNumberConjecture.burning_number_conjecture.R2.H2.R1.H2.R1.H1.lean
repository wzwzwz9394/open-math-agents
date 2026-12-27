import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1_H2_R1.H1 := by
  classical
  intro V _ T htree ⟨hcard4, c, hcenter⟩ _ o
  dsimp only
  set k := ⌈Real.sqrt (Fintype.card V)⌉₊
  have hk2 : 2 ≤ k := by
    have h4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard4
    have hsq : (2 : ℝ) ≤ Real.sqrt (Fintype.card V) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt h4
    have hceil : Real.sqrt (Fintype.card V) ≤ (k : ℝ) := Nat.le_ceil _
    have h2k : (2 : ℝ) ≤ (k : ℝ) := le_trans hsq hceil
    exact_mod_cast h2k
  have hdist_c : ∀ v : V, T.dist c v ≤ 1 := by
    intro v
    by_cases hvc : v = c
    · subst hvc; simp
    · exact SimpleGraph.dist_le (hcenter v hvc).toWalk
  have hdiam : ∀ u v : V, T.dist u v ≤ 2 := by
    intro u v
    calc
      T.dist u v ≤ T.dist u c + T.dist c v := htree.connected.dist_triangle
      _ = T.dist c u + T.dist c v := by rw [SimpleGraph.dist_comm]
      _ ≤ 1 + 1 := Nat.add_le_add (hdist_c u) (hdist_c v)
      _ = 2 := rfl
  obtain ⟨p₀, _, hp₀⟩ :=
    Finset.exists_max_image Finset.univ (fun y : V => T.dist o y) ⟨o, Finset.mem_univ o⟩
  let z0 : Fin k := ⟨0, by omega⟩
  refine ⟨Equiv.refl (Fin k), fun _ => z0, fun _ => p₀, ?_⟩
  intro i
  by_cases hi0 : i = z0
  · subst hi0
    refine ⟨fun y _ => hp₀ y (Finset.mem_univ y), fun _ => rfl, fun y _ => ?_⟩
    simp only [Equiv.refl_apply, z0, true_iff]
    exact le_trans (hdiam p₀ y) (by omega)
  · have hfalse : ∀ y : V, ¬ (i ≤ z0) := by
      intro _ hle
      apply hi0
      ext
      exact Nat.eq_zero_of_le_zero hle
    exact ⟨fun y hy => False.elim (hfalse y hy),
      fun ⟨y, hy⟩ => False.elim (hfalse y hy),
      fun y hy => False.elim (hfalse y hy)⟩
