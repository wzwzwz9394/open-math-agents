import OMAReductions.R_wp_nearby_lagrangian_conjecture_R1

/-!
# Compactness, Liouville primitive extrema, and surface vs higher-dimensional split for the Nearby Lagrangian Conjecture

Refines `OMA.R_wp_nearby_lagrangian_conjecture_R1.H2` (`2 ≤ n`) by proving unconditionally:
1. Every compact connected smooth manifold `Q` and `L` is nonempty, and every exact Lagrangian
   embedding `e : L → Cotangent n Q` is continuous, injective, and has compact nonempty image
   `range e`.
2. Any smooth Liouville primitive `f : L → ℝ` satisfying `e* λ = df` attains both its global
   minimum `x_min` and its global maximum `x_max` on the compact connected manifold `L`.
3. Splits the remaining `2 ≤ n` frontier into:
   * `H1`: The compact connected surface regime `n = 2`.
   * `H2`: The higher-dimensional Arnold Nearby Lagrangian frontier `3 ≤ n`.
-/

namespace OMA.R_wp_nearby_lagrangian_conjecture_R1_H2_R1

open Manifold Bundle Set OMA.S_wp_nearby_lagrangian_conjecture
open scoped Manifold ContDiff Bundle

private lemma exactLagrangian_compact_and_primitive_extrema {n : ℕ} {Q L : Type}
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
    (e : L → Cotangent n Q) (hexact : IsExactLagrangian e) :
    IsCompact (range e) ∧ (range e).Nonempty ∧ Function.Injective e ∧
      ∃ (f : L → ℝ) (x_min x_max : L),
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ (x : L) (v : TangentSpace (𝓡 n) x),
          liouville (e x) (mfderiv (𝓡 n) (CotModel n) e x v) =
            mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
        (∀ y : L, f x_min ≤ f y) ∧
        (∀ y : L, f y ≤ f x_max) := by
  have hL : Nonempty L := inferInstance
  have hcont_e : Continuous e := hexact.1.continuous
  have hcomp : IsCompact (range e) := isCompact_range hcont_e
  have hne_range : (range e).Nonempty := by
    obtain ⟨x₀⟩ := hL
    exact ⟨e x₀, x₀, rfl⟩
  have hinj : Function.Injective e := hexact.2.1.injective
  obtain ⟨f, hf_smooth, hf_eq⟩ := hexact.2.2.2.2
  have hf_cont : Continuous f := hf_smooth.continuous
  have huniv_ne : (Set.univ : Set L).Nonempty := Set.univ_nonempty
  obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn huniv_ne hf_cont.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn huniv_ne hf_cont.continuousOn
  exact ⟨hcomp, hne_range, hinj, f, x_min, x_max, hf_smooth, hf_eq,
    fun y => hmin (Set.mem_univ y), fun y => hmax (Set.mem_univ y)⟩

/-- Surface case (`n = 2`) of Arnold's Nearby Lagrangian Conjecture, with compactness of `range e`
and global extrema of the Liouville primitive already established. -/
def H1 : Prop :=
  ∀ (Q L : Type)
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    [ChartedSpace (Model 2) Q] [IsManifold (𝓡 2) ∞ Q]
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace (Model 2) L] [IsManifold (𝓡 2) ∞ L]
    (e : L → Cotangent 2 Q),
    range e ≠
      range (Bundle.zeroSection (DualModel 2)
        (fun x : Q => TangentSpace (𝓡 2) x →L[ℝ] Bundle.Trivial Q ℝ x)) →
    IsExactLagrangian e →
    IsCompact (range e) →
    (range e).Nonempty →
    Function.Injective e →
    (∃ (f : L → ℝ) (x_min x_max : L),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ (x : L) (v : TangentSpace (𝓡 2) x),
        liouville (e x) (mfderiv (𝓡 2) (CotModel 2) e x v) =
          mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x v) ∧
      (∀ y : L, f x_min ≤ f y) ∧
      (∀ y : L, f y ≤ f x_max)) →
    HamiltonianIsotopic (range e)
      (range (Bundle.zeroSection (DualModel 2)
        (fun x : Q => TangentSpace (𝓡 2) x →L[ℝ] Bundle.Trivial Q ℝ x)))

/-- Higher-dimensional frontier (`3 ≤ n`) of Arnold's Nearby Lagrangian Conjecture, with
compactness of `range e` and global extrema of the Liouville primitive already established. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (Q L : Type)
    [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    [ChartedSpace (Model n) Q] [IsManifold (𝓡 n) ∞ Q]
    [TopologicalSpace L] [T2Space L] [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace (Model n) L] [IsManifold (𝓡 n) ∞ L]
    (e : L → Cotangent n Q),
    range e ≠
      range (Bundle.zeroSection (DualModel n)
        (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x)) →
    IsExactLagrangian e →
    IsCompact (range e) →
    (range e).Nonempty →
    Function.Injective e →
    (∃ (f : L → ℝ) (x_min x_max : L),
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ (x : L) (v : TangentSpace (𝓡 n) x),
        liouville (e x) (mfderiv (𝓡 n) (CotModel n) e x v) =
          mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) ∧
      (∀ y : L, f x_min ≤ f y) ∧
      (∀ y : L, f y ≤ f x_max)) →
    HamiltonianIsotopic (range e)
      (range (Bundle.zeroSection (DualModel n)
        (fun x : Q => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial Q ℝ x)))

theorem main : H1 → H2 → OMA.R_wp_nearby_lagrangian_conjecture_R1.H2 := by
  intro h1 h2 n hn Q L _ _ _ _ _ _ _ _ _ _ _ _ e hne hexact
  obtain ⟨hcomp, hne_range, hinj, hprim⟩ :=
    exactLagrangian_compact_and_primitive_extrema e hexact
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 Q L e hne hexact hcomp hne_range hinj hprim
  · have hn3 : 3 ≤ n := by omega
    exact h2 n hn3 Q L e hne hexact hcomp hne_range hinj hprim

end OMA.R_wp_nearby_lagrangian_conjecture_R1_H2_R1
