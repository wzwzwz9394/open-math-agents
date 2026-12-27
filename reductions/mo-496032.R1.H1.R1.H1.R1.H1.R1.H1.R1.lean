import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open Set Filter OMA.S_mo_496032

namespace OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1


private theorem connected_reach {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {p : T → Prop} {a : T} (ha : p a) (h : ∀ t, ∀ᶠ u in 𝓝 t, p t ↔ p u) :
    ∀ t, p t := by
  let A : Set T := {t | p t}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu => hu.mp ht
  have hc : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun _ hu hb => ht (hu.mpr hb)
  have hA : A = univ := (show IsClopen A from
    ⟨by simpa only [compl_compl] using hc.isClosed_compl, ho⟩).eq_univ ⟨a, ha⟩
  intro t
  have ht : t ∈ A := by rw [hA]; exact mem_univ t
  exact ht

-- Straight interpolation to a nearby slice of a safe family preserves safety.
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    (F : ℝ → S → E3), SafeFamily F →
    (∀ x : S, let c := chartAt E2 x
      ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (fun y => F p.1 (c.symm y)) p.2)
        (Icc 0 1 ×ˢ c.target)) →
    ∀ t : unitInterval, ∀ᶠ u : unitInterval in 𝓝 t,
      SafeFamily (fun s x => F t x + s • (F u x - F t x))

-- Replace a safe affine chain between embeddings by a chain of embedding segments.
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S],
    let segment (f g : S → E3) (t : ℝ) (x : S) := f x + t • (g x - f x)
    let good (f : S → E3) := IsImmersion f ∧ Function.Injective f
    let safeEdge (f g : S → E3) := SafeFamily (segment f g)
    let embeddingEdge (f g : S → E3) := ∀ t ∈ Icc (0 : ℝ) 1, good (segment f g t)
    ∀ f g : S → E3, good f → good g → Relation.ReflTransGen (Relation.SymmGen safeEdge) f g →
      Relation.ReflTransGen embeddingEdge f g

-- Smooth displacements on a compact smooth embedding obey a relative secant bound.
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] (f d : S → E3), IsImmersion f ∧ Function.Injective f →
    ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ d →
    ∃ C > 0, ∀ x y, ‖d x - d y‖ ≤ C * ‖f x - f y‖

-- Smoothness on the time strip gives continuous spatial chart derivatives.
def H4 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] (F : ℝ → S → E3), SmoothFamily F →
    ∀ x : S, let c := chartAt E2 x
    ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (fun y => F p.1 (c.symm y)) p.2)
      (Icc 0 1 ×ˢ c.target)

section RadiusWalk

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro nearby replace secants chartSmooth S _ _ _ _ _ _ _ F safe start finish
  dsimp only
  intro radius hradius
  let segment (f g : S → E3) (t : ℝ) (x : S) := f x + t • (g x - f x)
  let good (f : S → E3) := IsImmersion f ∧ Function.Injective f
  let safeEdge (f g : S → E3) := SafeFamily (segment f g)
  let embeddingEdge (f g : S → E3) := ∀ t ∈ Icc (0 : ℝ) 1, good (segment f g t)
  have segment_zero (f g : S → E3) : segment f g 0 = f := by
    funext x
    simp [segment]
  have segment_one (f g : S → E3) : segment f g 1 = g := by
    funext x
    simp [segment]
  let step (f g : S → E3) : Prop := good f ∧ good g ∧
    (∀ x, ‖g x - f x‖ ≤ radius f) ∧
    (∀ x y, ‖(g x - f x) - (g y - f y)‖ ≤ radius f * ‖f x - f y‖)
  let edge (f g : S → E3) := step f g ∨ step g f
  change Relation.ReflTransGen edge (F 0) (F 1)
  have small_segment (f g : S → E3) (hfg : embeddingEdge f g) :
      Relation.ReflTransGen edge f g := by
    let G (t : unitInterval) := segment f g (t : ℝ)
    let d (x : S) := g x - f x
    have hG (t) : good (G t) := hfg t t.property
    have hd : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ d := by
      have hf := (hG 0).1.1
      have hg := (hG 1).1.1
      change ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (segment f g 0) at hf
      change ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (segment f g 1) at hg
      rw [segment_zero] at hf
      rw [segment_one] at hg
      exact hg.sub hf
    obtain ⟨B, hB⟩ := (isCompact_univ.image hd.continuous.norm).bddAbove
    have hbound (x : S) : ‖d x‖ ≤ B := hB ⟨x, mem_univ x, rfl⟩
    have reached : ∀ t, Relation.ReflTransGen edge (G 0) (G t) := by
      refine connected_reach (a := (0 : unitInterval)) Relation.ReflTransGen.refl ?_
      intro t
      obtain ⟨C, hC, hsec⟩ := secants S (G t) d (hG t) hd
      let M := max (max B C) 1
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hBM : B ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hCM : C ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hnear : ∀ᶠ u : unitInterval in 𝓝 t, |(u : ℝ) - t| < radius (G t) / M := by
        have hc : Continuous (fun u : unitInterval => |(u : ℝ) - t|) :=
          (continuous_subtype_val.sub continuous_const).abs
        apply hc.continuousAt.eventually_lt continuousAt_const
        simpa only [sub_self, abs_zero] using div_pos (hradius (G t)) hM
      filter_upwards [hnear] with u hu
      have hmul : |(u : ℝ) - t| * M ≤ radius (G t) := ((lt_div_iff₀ hM).mp hu).le
      have heq (x : S) : G u x - G t x = ((u : ℝ) - t) • d x := by
        rw [sub_smul]
        unfold G segment d
        abel
      have hforward : step (G t) (G u) := by
        refine ⟨hG t, hG u, ?_, ?_⟩
        · intro x
          rw [heq, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ((hbound x).trans hBM) (abs_nonneg _)).trans hmul
        · intro x y
          rw [heq, heq, ← smul_sub, norm_smul, Real.norm_eq_abs]
          calc
            _ ≤ |(u : ℝ) - t| * (C * ‖G t x - G t y‖) :=
              mul_le_mul_of_nonneg_left (hsec x y) (abs_nonneg _)
            _ ≤ radius (G t) * ‖G t x - G t y‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hCM (abs_nonneg _)).trans hmul) (norm_nonneg _)
      exact ⟨fun h => h.tail (Or.inl hforward), fun h => h.tail (Or.inr hforward)⟩
    have h := reached 1
    change Relation.ReflTransGen edge (segment f g 0) (segment f g 1) at h
    simpa only [segment_zero, segment_one] using h
  have hf : good (F 0) := ⟨safe.2.1 0 (by simp), start.injective⟩
  have hg : good (F 1) := ⟨safe.2.1 1 (by simp), finish.injective⟩
  let G (t : unitInterval) := F (t : ℝ)
  have polygon : ∀ t : unitInterval,
      Relation.ReflTransGen (Relation.SymmGen safeEdge) (G 0) (G t) := by
    refine connected_reach (a := (0 : unitInterval)) Relation.ReflTransGen.refl ?_
    intro t
    filter_upwards [nearby S F safe (chartSmooth S F safe.1) t] with u hu
    exact ⟨fun h => h.tail (Or.inl hu), fun h => h.tail (Or.inr hu)⟩
  have chain : Relation.ReflTransGen (Relation.SymmGen safeEdge) (F 0) (F 1) := polygon 1
  have path := replace S (F 0) (F 1) hf hg chain
  generalize F 1 = g at path ⊢
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih => exact ih.trans (small_segment x y hxy)

end RadiusWalk

end OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1
