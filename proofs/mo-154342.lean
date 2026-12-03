import OMAStatements.S_mo_154342

/-!
A system forcing a quasigroup which is not isotopic to a group.
Source: https://mathoverflow.net/questions/154342
Credit: @wzwzwz9394

The nine operation symbols even denote pairwise different operations in the five-element model.
-/

namespace QuasigroupConstruction

open OMA.S_mo_154342

private def x : Term := .var 0
private def y : Term := .var 1
private def z : Term := .var 2

/-- Comparing the two equations at indices 0 and 1 makes the diagonal of operation 0 constant. -/
private def diagonalLaw (j : ℕ) : Constraint :=
  .eqn (.app 3 (.app 0 (.var j) (.var j)) (.app 4 x y)) (.app 5 x y)

/-- At any fixed value of z, the two rows give an output relabeling of operation 0. -/
private def relabelLaw (i k : ℕ) : Constraint :=
  .eqn (.app 6 z (.app i x y)) (.app k z (.app 0 x y))

private def excluded : Constraint := .noCompletion 0 1 2

private def system : List Constraint :=
  [diagonalLaw 0, diagonalLaw 1, relabelLaw 1 7, relabelLaw 2 8, excluded]

private theorem valid : ∀ c ∈ system, c.Valid := by
  simp [system, diagonalLaw, relabelLaw, excluded, x, y, z, Constraint.Valid,
    Constraint.ops, Term.vars, Term.ops]

/-- Each row and column is a permutation and all five diagonal entries are zero. -/
private def table : Op (Fin 5) :=
  ![![0,1,2,3,4], ![1,0,3,4,2], ![2,4,0,1,3], ![3,2,4,0,1], ![4,3,1,2,0]]

private def modelOps : ℕ → Op (Fin 5)
  | 0 => table
  | 1 => fun a b ↦ table a b + 1
  | 2 => fun a b ↦ table a b + 2
  | 3 => fun a b ↦ a + b + 3
  | 4 => fun a b ↦ 2 * a + b
  | 5 => fun a b ↦ 2 * a + b + 3
  | 6 => fun a b ↦ a + b
  | 7 => fun a b ↦ a + b + 1
  | 8 => fun a b ↦ a + b + 2
  | _ + 9 => table

private theorem modelLatin (i : ℕ) : Latin (modelOps i) := by
  have finiteCheck : ∀ j : Fin 9, Latin (modelOps j) := by
    unfold Latin Function.Bijective Function.Injective Function.Surjective
    decide
  by_cases hi : i < 9
  · exact finiteCheck ⟨i, hi⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 9 := ⟨i - 9, by omega⟩
    exact finiteCheck 0

private theorem finiteModel :
    Models system modelOps ∧ Function.Injective (fun i : Fin 9 ↦ modelOps i) := by
  refine ⟨⟨inferInstance, modelLatin, ?_⟩, ?_⟩
  · simp only [system, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact (by decide : ∀ a b : Fin 5, modelOps 3 (table a a) (modelOps 4 a b) =
        modelOps 5 a b) (v 0) (v 1)
    · intro v
      exact (by decide : ∀ a b : Fin 5, modelOps 3 (table b b) (modelOps 4 a b) =
        modelOps 5 a b) (v 0) (v 1)
    · intro v
      exact (by decide : ∀ a b t : Fin 5, modelOps 6 t (modelOps 1 a b) =
        modelOps 7 t (table a b)) (v 0) (v 1) (v 2)
    · intro v
      exact (by decide : ∀ a b t : Fin 5, modelOps 6 t (modelOps 2 a b) =
        modelOps 8 t (table a b)) (v 0) (v 1) (v 2)
    · rintro ⟨h, _, hh⟩
      have h₁ : h 1 3 = 1 := hh 0 1 4
      have h₂ : h 1 3 = 0 := hh 1 0 2
      exact (by decide : (1 : Fin 5) ≠ 0) (h₁.symm.trans h₂)
  · unfold Function.Injective
    decide

/-- A constant-diagonal group isotope has a Latin completion, even for a noncommutative group. -/
private theorem completion {S : Type} (t : S) (q : Op S)
    (hd : ∀ a b, q a a = q b b) (hg : GroupIsotope q) :
    ∃ h : Op S, Latin h ∧ ∀ a b c, h (q a b) (q b c) = q a c := by
  obtain ⟨groupS, α, β, γ, hq⟩ := hg
  let : Group S := groupS
  change ∀ a b, γ (q a b) = α a * β b at hq
  let d := γ (q t t)
  have middle (b : S) : α b * β b = d := (hq b b).symm.trans (congrArg γ (hd b t))
  refine ⟨fun u v ↦ γ.symm ((γ u * d⁻¹) * γ v), ⟨?_, ?_⟩, ?_⟩
  · intro u
    exact (γ.trans ((Equiv.mulLeft (γ u * d⁻¹)).trans γ.symm)).bijective
  · intro v
    exact (γ.trans ((Equiv.mulRight d⁻¹).trans ((Equiv.mulRight (γ v)).trans γ.symm))).bijective
  · intro a b c
    apply γ.injective
    simp only [Equiv.apply_symm_apply, hq]
    rw [← middle b]
    group

private theorem forced (S : Type) (q : ℕ → Op S) (hm : Models system q) :
    ¬ GroupIsotope (q 0) := by
  obtain ⟨⟨t⟩, latin, laws⟩ := hm
  simp only [system, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at laws
  obtain ⟨hx, hy, h₁, h₂, hn⟩ := laws
  let valuation (a b : S) : ℕ → S := fun j ↦ if j = 0 then a else if j = 1 then b else t
  have hd (a b : S) : q 0 a a = q 0 b b := by
    have ex : q 3 (q 0 a a) (q 4 a b) = q 5 a b := hx (valuation a b)
    have ey : q 3 (q 0 b b) (q 4 a b) = q 5 a b := hy (valuation a b)
    exact ((latin 3).2 (q 4 a b)).1 (ex.trans ey.symm)
  let row (i : ℕ) : S ≃ S := Equiv.ofBijective (q i t) ((latin i).1 t)
  let φ := (row 7).trans (row 6).symm
  let ψ := (row 8).trans (row 6).symm
  have hb (a b : S) : q 1 a b = φ (q 0 a b) := by
    apply (row 6).injective
    exact (h₁ (valuation a b)).trans ((row 6).apply_symm_apply (row 7 (q 0 a b))).symm
  have hc (a b : S) : q 2 a b = ψ (q 0 a b) := by
    apply (row 6).injective
    exact (h₂ (valuation a b)).trans ((row 6).apply_symm_apply (row 8 (q 0 a b))).symm
  intro hg
  obtain ⟨h, hil, he⟩ := completion t (q 0) hd hg
  apply hn
  refine ⟨fun u v ↦ ψ (h u (φ.symm v)), ⟨?_, ?_⟩, ?_⟩
  · intro u
    exact ψ.bijective.comp (((hil.1 u)).comp φ.symm.bijective)
  · intro v
    exact ψ.bijective.comp (hil.2 (φ.symm v))
  · intro a b c
    change ψ (h (q 0 a b) (φ.symm (q 1 b c))) = q 2 a c
    rw [hb, hc, Equiv.symm_apply_apply, he]

theorem result : type_of% @OMA.S_mo_154342.main := by
  refine ⟨system, valid, ⟨Fin 5, modelOps, finiteModel.1⟩, ?_⟩
  intro S q hm
  exact ⟨excluded, by simp [system], 0, by decide, forced S q hm⟩

end QuasigroupConstruction

theorem OMA.solution : type_of% @OMA.S_mo_154342.main := QuasigroupConstruction.result
