import OMAReductions.R_mo_203667_R2

-- Reduction mo-203667.R2.H2.R1 of step mo-203667.R2.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_203667_R2_H2_R1

open Module

/-- The case with a separating family of quotients of order prime to the characteristic. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, g ≠ 1 → orderOf g = 0) →
    ¬ UniqueProds G → ∀ (K : Type) [Field K], Finite K → (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ (N.index : K) ≠ 0 ∧ g ∉ N) →
    ∀ a : MonoidAlgebra K G, a ≠ 0 →
    (∀ χ : MonoidAlgebra K G →ₐ[K] K, χ a = 0) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : MonoidAlgebra K G →ₐ[K] Module.End K V),
      finrank K V < 2 * finrank K (LinearMap.range (ρ a))

/-- The modular case, where some element dies in all such quotients. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, g ≠ 1 → orderOf g = 0) →
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ g ∉ N) →
    ¬ UniqueProds G → ∀ (K : Type) [Field K], Finite K → ¬ (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ (N.index : K) ≠ 0 ∧ g ∉ N) →
    ∀ a : MonoidAlgebra K G, a ≠ 0 →
    (∀ χ : MonoidAlgebra K G →ₐ[K] K, χ a = 0) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : MonoidAlgebra K G →ₐ[K] Module.End K V),
      finrank K V < 2 * finrank K (LinearMap.range (ρ a))

theorem rank_bound {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (h : T * T = 0) :
    2 * finrank K (LinearMap.range T) ≤ finrank K V := by
  have hin : LinearMap.range T ≤ LinearMap.ker T := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, h]
    rfl
  have hle := Submodule.finrank_mono hin
  have hdim := T.finrank_range_add_finrank_ker
  omega

theorem main : H1 → H2 → OMA.R_mo_203667_R2.H2 := by
  intro h₁ h₂ G _ hfg htf hrf hu K _ hk a ha
  by_contra hne
  have scalar : ∀ χ : MonoidAlgebra K G →ₐ[K] K, χ a = 0 := by
    intro χ
    apply mul_self_eq_zero.mp
    rw [← map_mul, ha, map_zero]
  have detect :
    ∀ a : MonoidAlgebra K G, a ≠ 0 →
    (∀ χ : MonoidAlgebra K G →ₐ[K] K, χ a = 0) →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : MonoidAlgebra K G →ₐ[K] Module.End K V),
      finrank K V < 2 * finrank K (LinearMap.range (ρ a)) := by
    by_cases hs : (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ (N.index : K) ≠ 0 ∧ g ∉ N)
    · exact h₁ G hfg htf hu K hk hs
    · exact h₂ G hfg htf hrf hu K hk hs
  obtain ⟨V, _, _, _, ρ, hr⟩ := detect a hne scalar
  have hs : ρ a * ρ a = 0 := by rw [← map_mul, ha, map_zero]
  exact (not_lt_of_ge (rank_bound (ρ a) hs)) hr

end OMA.R_mo_203667_R2_H2_R1

