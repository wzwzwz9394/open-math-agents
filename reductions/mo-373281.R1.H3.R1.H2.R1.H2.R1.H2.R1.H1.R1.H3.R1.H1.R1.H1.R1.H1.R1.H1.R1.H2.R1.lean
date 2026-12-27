import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped ContDiff Manifold BigOperators
open AlgebraicTopology CategoryTheory TopCat

open private S S2 S3 CompactManifoldSpace CoreModel CoreModel.space CoreModel.sphere CoreModel.moore
  DegreeTwo Homology2
  from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open private Homology3 from OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

private abbrev Integral3 : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)

private structure Coefficients where
  reduce : ∀ X : TopCat.{0}, Integral3.obj X →+ Homology3.obj X
  boundary : ∀ X : TopCat.{0}, Homology3.obj X →+ Homology2.obj X
  reduce_natural : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (b : Integral3.obj X),
    reduce Y (Integral3.map f b) = Homology3.map f (reduce X b)
  boundary_natural : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (b : Homology3.obj X),
    boundary Y (Homology3.map f b) = Homology2.map f (boundary X b)
  exact_at_mod_two : ∀ X, Function.Exact (reduce X) (boundary X)
  exact_at_integral : ∀ X, Function.Exact (boundary X)
    (fun c : Homology2.obj X => (2 : ℕ) • c)

/-- The Bockstein exact sequence for integral coefficients reduced modulo two. -/
def H1 : Prop := Nonempty Coefficients

/-- Sphericality of integral third homology for simply connected closed six-manifolds. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (S 6) M],
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M → SimplyConnectedSpace M →
    ∀ a : Integral3.obj (TopCat.of M),
      ∃ (f : C(S3, M)) (c : Integral3.obj (TopCat.of S3)),
        Integral3.map (ofHom f) c = a

/-- Realization of integral two-torsion in degree two by maps from degree-two Moore spaces. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (S 6) M],
    IsManifold (𝓡 6) ∞ M → CompactManifoldSpace M → SimplyConnectedSpace M →
    ∀ c : Homology2.obj (TopCat.of M), (2 : ℕ) • c = 0 →
      ∃ (δ : C(S2, S2)) (hδ : DegreeTwo δ)
        (g : C((CoreModel.space (CoreModel.moore δ hδ)), M))
        (d : Homology2.obj (CoreModel.space (CoreModel.moore δ hδ))),
        (2 : ℕ) • d = 0 ∧ Homology2.map (ofHom g) d = c

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨coeff⟩ spherical moore M tM cM hm hc hsc a
  let _ := tM
  let _ := cM
  let X := TopCat.of M
  have ht : (2 : ℕ) • coeff.boundary X a = 0 :=
    ((coeff.exact_at_integral X) _).2 ⟨a, rfl⟩
  obtain ⟨δ, hδ, g, d, hd, hda⟩ := moore M hm hc hsc _ ht
  let D := (CoreModel.space (CoreModel.moore δ hδ))
  obtain ⟨b, hb⟩ := ((coeff.exact_at_integral D) d).1 hd
  let m := Homology3.map (ofHom g) b
  have hm' : coeff.boundary X (a - m) = 0 := by
    rw [map_sub, coeff.boundary_natural (ofHom g), hb, hda, sub_self]
  obtain ⟨c, hc'⟩ := ((coeff.exact_at_mod_two X) _).1 hm'
  obtain ⟨f, z, hz⟩ := spherical M hm hc hsc c
  let models : Fin 2 → CoreModel := Fin.cases CoreModel.sphere (fun _ => CoreModel.moore δ hδ)
  let maps : (i : Fin 2) → C(CoreModel.space (models i), M) :=
    Fin.cases (motive := fun i => C(CoreModel.space (models i), M)) f (fun _ => g)
  let classes : (i : Fin 2) → Homology3.obj (CoreModel.space (models i)) :=
    Fin.cases (motive := fun i => Homology3.obj (CoreModel.space (models i)))
      (coeff.reduce (TopCat.of S3) z) (fun _ => b)
  refine ⟨2, models, maps, classes, ?_⟩
  rw [Fin.sum_univ_two]
  change Homology3.map (ofHom f) (coeff.reduce (TopCat.of S3) z) + m = a
  rw [← coeff.reduce_natural, hz, hc', sub_add_cancel]

end OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
