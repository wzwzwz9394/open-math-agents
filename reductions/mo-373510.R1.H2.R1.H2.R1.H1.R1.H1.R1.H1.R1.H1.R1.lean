import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Kuranishi Local Torelli, Kahler Stability, and Rank-1 Isotropic Period
(mo-373510.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1)

This file reduces OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 to two classical
geometric theorems on compact hyperkahler surfaces (K3 surfaces):

1. H1 (Kuranishi local Torelli, Kahler stability, and rank-1 isotropic period orthogonal to H^(2,0)):
   Every compact hyperkahler surface X is real-smoothly diffeomorphic to a compact hyperkahler
   surface Y equipped with a polydisc cover e, a nowhere-vanishing global holomorphic 2-form s,
   and a smooth S^1-cocycle u with real connection 1-form alpha whose curvature 2-form Theta = d alpha
   is non-exact, isotropic (d xi = pfaffian(Theta)), orthogonal to s in de Rham cohomology
   (d zeta = Theta wedge s), and generates over Z the de Rham cohomology classes of all smooth
   S^1-bundles on (Y, e) having a type-(1,1) curvature connection.
2. H2 (Hodge (1,1)-characterization on compact hyperkahler surfaces):
   On any compact hyperkahler surface Y with a polydisc cover e and nowhere-vanishing global
   holomorphic 2-form s, every global smooth closed real 2-form Theta whose wedge product with s
   is exact (d zeta = Theta wedge s) is cohomologous to a global smooth real (1,1)-form Theta + d gamma.

Inside main and section Helpers, we prove in Lean without extra assumptions:
- The Pfaffian determinant identity on C^2: equality of two alternating 4-forms on the standard
  real frame of C^2 implies pointwise equality on all 4-tuples of tangent vectors.
- Wedge product algebra (wedge22, wedge12) and the exact Leibniz rule d(beta wedge Theta) = d beta wedge Theta
  for closed 2-forms Theta, showing that shifting the connection by a global 1-form gamma preserves
  non-exactness and isotropy (updating xi by (1/2) * (gamma wedge (2 * Theta + d gamma))).
- Global smoothness and chart-compatibility of the curvature 2-form K(alpha) of any S^1-connection
  via pullback of extDerivWithin and closure of the S^1 gauge 1-form Re(2i u^{-1} du).
- Holomorphic-to-unitary conversion (c, h) -> (c / ||c||, -d(log h) o J) and automatic type (1,1)
  of the Chern curvature K(h) of any smooth Hermitian metric on a holomorphic line bundle.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function Relation ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff Manifold Topology Real NNReal ENNReal

/-- H1 (Kuranishi local Torelli, Kahler stability, and rank-1 isotropic S^1-bundle orthogonal to H^(2,0)). -/
def H1 : Prop :=
 let C := Fin 2 → ℂ; let M := ClosedComplexManifold.{0} 2; let I := Complex.I
 let o := ofSubsingleton ℝ C ℝ (0:Fin 1); let b : Fin 4 → C := ![![1,0],I•![1,0],![0,1],I•![0,1]]
 ∀ X:M, IsHyperkahler X → ∃ Y:M, let A := Y.carrier
 ∃ (e : A → OpenPartialHomeomorph A C), ∃ u α ξ, ∃ (ζ : A → C → C [⋀^Fin 3]→L[ℝ] ℂ) (s : A → C → C [⋀^Fin 2]→L[ℂ] ℂ),
 let B a := (e a).target; let T a b w := e b ((e a).symm w); let O a b := B a ∩ (e a).symm ⁻¹' (e b).source
 let d {k} (η : A → C → C [⋀^Fin k]→L[ℝ] ℝ) a := extDerivWithin (η a) (B a)
 let K (β : A → C → C →L[ℝ] ℝ) a := d (fun a => o ∘ β a) a
 let F {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {k} (η : A → C → C [⋀^Fin k]→L[ℝ] E) :=
  (∀ a, ContDiffOn ℝ ∞ (η a) (B a)) ∧ ∀ a b, ∀ z∈O a b, (η b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = η a z
 let U (q : A → A → C → ℂ) := (∀ a b, ContDiffOn ℝ ∞ (q a b) (O a b) ∧ ∀ z∈O a b, ‖q a b z‖=1) ∧
  (∀ a, ∀ z∈B a, q a a z=1) ∧ ∀ a b r, ∀ z∈O a b, (e a).symm z∈(e r).source → q b r (T a b z)*q a b z = q a r z
 let D q (β : A → C → C →L[ℝ] ℝ) := (∀ a, ContDiffOn ℝ ∞ (β a) (B a)) ∧ ∀ a b, ∀ z∈O a b, ∀ w,
  fderiv ℝ (q a b) z w = -(I/2)*q a b z*↑(β b (T a b z) (fderiv ℝ (T a b) z w) - β a z w)
 IsHyperkahler Y ∧ Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ,C), 𝓘(ℝ,C)⟯ A) ∧
 (∀ y, e y∈maximalAtlas 𝓘(ℂ,C) ω A ∧ y∈(e y).source ∧ ∃ z r, 0<r ∧ B y = Metric.ball z r) ∧
 U u ∧ D u α ∧ (¬ ∃ β, F β ∧ ∀ a, ∀ z∈B a, d β a z = K α a z) ∧ F ξ ∧ F ζ ∧
 (∀ a, AnalyticOnNhd ℂ (s a) (B a) ∧ ∀ z∈B a, s a z ≠ 0) ∧
 (∀ a b, ∀ z∈O a b, (s b (T a b z)).compContinuousLinearMap (fderiv ℂ (T a b) z) = s a z) ∧
 (∀ a, ∀ z∈B a, let t := K α a z; d ξ a z b =
  t ![b 0,b 1]*t ![b 2,b 3]-t ![b 0,b 2]*t ![b 1,b 3]+t ![b 0,b 3]*t ![b 1,b 2] ∧
  extDerivWithin (ζ a) (B a) z b = (↑(t ![b 0,b 2]-t ![b 1,b 3])+I*↑(t ![b 0,b 3]+t ![b 1,b 2]))*s a z ![b 0,b 2]) ∧
 ∀ v β, U v → D v β → (∀ a, ∀ z∈B a, ∀ p q, K β a z ![I•p,I•q] = K β a z ![p,q]) →
  ∃ (k:ℤ), ∃ γ, F γ ∧ ∀ a, ∀ z∈B a, K β a z = (k:ℝ)•K α a z + d γ a z

/-- H2 (Hodge (1,1)-characterization on compact hyperkahler surfaces). -/
def H2 : Prop :=
  let C := ComplexCoordinates 2; let M := ClosedComplexManifold.{0} 2; let I := Complex.I
  let b : Fin 4 → C := ![![1,0], I•![1,0], ![0,1], I•![0,1]]
  ∀ (Y : M), IsHyperkahler Y → let A := Y.carrier
  ∀ (e : A → OpenPartialHomeomorph A C) (s : A → C → C [⋀^Fin 2]→L[ℂ] ℂ)
    (Θ : A → C → C [⋀^Fin 2]→L[ℝ] ℝ) (ζ : A → C → C [⋀^Fin 3]→L[ℝ] ℂ),
  let B a := (e a).target; let T a b w := e b ((e a).symm w); let O a b := B a ∩ (e a).symm ⁻¹' (e b).source
  let F {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {k} (η : A → C → C [⋀^Fin k]→L[ℝ] E) :=
    (∀ a, ContDiffOn ℝ ∞ (η a) (B a)) ∧ ∀ a b, ∀ z ∈ O a b, (η b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = η a z
  (∀ y, e y ∈ maximalAtlas 𝓘(ℂ,C) ω A ∧ y ∈ (e y).source ∧ ∃ z r, 0 < r ∧ B y = Metric.ball z r) →
  (∀ a, AnalyticOnNhd ℂ (s a) (B a) ∧ ∀ z ∈ B a, s a z ≠ 0) →
  (∀ a b, ∀ z ∈ O a b, (s b (T a b z)).compContinuousLinearMap (fderiv ℂ (T a b) z) = s a z) →
  F Θ → (∀ a, ∀ z ∈ B a, extDerivWithin (Θ a) (B a) z = 0) → F ζ →
  (∀ a, ∀ z ∈ B a, let t := Θ a z; extDerivWithin (ζ a) (B a) z b =
    (↑(t ![b 0,b 2] - t ![b 1,b 3]) + I*↑(t ![b 0,b 3] + t ![b 1,b 2])) * s a z ![b 0,b 2]) →
  ∃ γ : A → C → C [⋀^Fin 1]→L[ℝ] ℝ, F γ ∧ ∀ a, ∀ z ∈ B a, ∀ v w,
    (Θ a z + extDerivWithin (γ a) (B a) z) ![I•v, I•w] = (Θ a z + extDerivWithin (γ a) (B a) z) ![v, w]

section Helpers

open scoped Classical

noncomputable section

private abbrev C2 := ComplexCoordinates 2
private abbrev M2 := ClosedComplexManifold.{0} 2
private abbrev J2 : C2 →L[ℝ] C2 :=
  (Complex.I • ContinuousLinearMap.id ℂ C2).restrictScalars ℝ
private abbrev o1 : (C2 →L[ℝ] ℝ) → C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ C2 ℝ (0 : Fin 1)

private def frame4 : Fin 4 → C2 :=
  ![![1, 0], Complex.I • ![1, 0], ![0, 1], Complex.I • ![0, 1]]

/-! Part 1: Real basis of C^2 and Pfaffian determinant identity -/

private def basisC2 : Module.Basis (Fin 4) ℝ C2 :=
  Module.Basis.ofEquivFun
    { toFun := fun u => ![(u 0).re, (u 0).im, (u 1).re, (u 1).im]
      invFun := fun c => ![⟨c 0, c 1⟩, ⟨c 2, c 3⟩]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun r u => by ext k; fin_cases k <;> simp
      left_inv := fun u => by ext k; fin_cases k <;> apply Complex.ext <;> simp
      right_inv := fun c => by ext k; fin_cases k <;> simp }

private lemma basisC2_eq_frame4 : (basisC2 : Fin 4 → C2) = frame4 := by
  ext i k
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [basisC2, frame4, Module.Basis.coe_ofEquivFun]

private lemma basisC2_repr_apply (u : C2) :
    basisC2.repr u =
      Finsupp.equivFunOnFinite.symm ![(u 0).re, (u 0).im, (u 1).re, (u 1).im] := rfl

private lemma pfaffian_eq_det_mul_frame (t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    t ![v 0, v 1] * t ![v 2, v 3] - t ![v 0, v 2] * t ![v 1, v 3] + t ![v 0, v 3] * t ![v 1, v 2] =
      basisC2.det v *
        (t ![frame4 0, frame4 1] * t ![frame4 2, frame4 3] -
         t ![frame4 0, frame4 2] * t ![frame4 1, frame4 3] +
         t ![frame4 0, frame4 3] * t ![frame4 1, frame4 2]) := by
  have hexp_v : ∀ u : C2,
      u = (u 0).re • frame4 0 + (u 0).im • frame4 1 + (u 1).re • frame4 2 + (u 1).im • frame4 3 := by
    intro u; ext k; fin_cases k
    · apply Complex.ext <;> simp [frame4]
    · apply Complex.ext <;> simp [frame4]
  have ht_add0 : ∀ x y z : C2, t ![x + y, z] = t ![x, z] + t ![y, z] := fun x y z => by
    have := t.toContinuousMultilinearMap.map_update_add ![x, z] 0 x y
    have u0 : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, z] 0 x = ![x, z] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, z] 0 y = ![y, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at this; exact this
  have ht_add1 : ∀ x y z : C2, t ![x, y + z] = t ![x, y] + t ![x, z] := fun x y z => by
    have := t.toContinuousMultilinearMap.map_update_add ![x, y] 1 y z
    have u0 : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, y] 1 z = ![x, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at this; exact this
  have ht_smul0 : ∀ (r : ℝ) (x y : C2), t ![r • x, y] = r * t ![x, y] := fun r x y => by
    have := t.toContinuousMultilinearMap.map_update_smul ![x, y] 0 r x
    have u0 : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 0 x = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at this; simpa using this
  have ht_smul1 : ∀ (r : ℝ) (x y : C2), t ![x, r • y] = r * t ![x, y] := fun r x y => by
    have := t.toContinuousMultilinearMap.map_update_smul ![x, y] 1 r y
    have u0 : Function.update ![x, y] 1 (r • y) = ![x, r • y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at this; simpa using this
  have ht_self : ∀ x : C2, t ![x, x] = 0 := fun x =>
    t.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have ht_swap : ∀ x y : C2, t ![x, y] = - t ![y, x] := fun x y => by
    have h := t.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    have h1 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext k; fin_cases k <;> rfl
    rw [h1] at h; change t ![y, x] = - t ![x, y] at h; linarith
  have ht_coord : ∀ x y : C2,
      t ![x, y] =
        ((x 0).re * (y 0).im - (x 0).im * (y 0).re) * t ![frame4 0, frame4 1] +
        ((x 0).re * (y 1).re - (x 1).re * (y 0).re) * t ![frame4 0, frame4 2] +
        ((x 0).re * (y 1).im - (x 1).im * (y 0).re) * t ![frame4 0, frame4 3] +
        ((x 0).im * (y 1).re - (x 1).re * (y 0).im) * t ![frame4 1, frame4 2] +
        ((x 0).im * (y 1).im - (x 1).im * (y 0).im) * t ![frame4 1, frame4 3] +
        ((x 1).re * (y 1).im - (x 1).im * (y 1).re) * t ![frame4 2, frame4 3] := by
    intro x y
    conv_lhs => rw [hexp_v x, hexp_v y]
    simp only [ht_add0, ht_add1, ht_smul0, ht_smul1, ht_self]
    rw [ht_swap (frame4 1) (frame4 0), ht_swap (frame4 2) (frame4 0), ht_swap (frame4 3) (frame4 0),
      ht_swap (frame4 2) (frame4 1), ht_swap (frame4 3) (frame4 1), ht_swap (frame4 3) (frame4 2)]
    ring
  have hdet : basisC2.det v = (basisC2.toMatrix v).det := basisC2.det_apply v
  have hM : ∀ i j : Fin 4, basisC2.toMatrix v i j =
      (![(v j 0).re, (v j 0).im, (v j 1).re, (v j 1).im] : Fin 4 → ℝ) i := by
    intro i j
    rw [Module.Basis.toMatrix_apply, basisC2_repr_apply]
    rfl
  rw [hdet, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, hM]
  have s00 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s01 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s02 : (0 : Fin 4).succAbove 2 = 3 := by decide
  have s10 : (1 : Fin 4).succAbove 0 = 0 := by decide
  have s11 : (1 : Fin 4).succAbove 1 = 2 := by decide
  have s12 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have s20 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s21 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s22 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have s30 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have s31 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have s32 : (3 : Fin 4).succAbove 2 = 2 := by decide
  have sf2 : (2 : Fin 3).succ = 3 := by decide
  have hv0 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 0 = a := fun _ _ _ _ => rfl
  have hv1 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 1 = b := fun _ _ _ _ => rfl
  have hv2 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
  have hv3 : ∀ a b c d : ℝ, (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ => rfl
  have hp0 : ((-1 : ℝ) ^ ((0 : Fin 4) : ℕ)) = 1 := by norm_num
  have hp1 : ((-1 : ℝ) ^ ((1 : Fin 4) : ℕ)) = -1 := by norm_num
  have hp2 : ((-1 : ℝ) ^ ((2 : Fin 4) : ℕ)) = 1 := by norm_num
  have hp3 : ((-1 : ℝ) ^ ((3 : Fin 4) : ℕ)) = -1 := by norm_num
  rw [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, sf2,
    hp0, hp1, hp2, hp3]
  simp only [hv0, hv1, hv2, hv3]
  rw [ht_coord (v 0) (v 1), ht_coord (v 2) (v 3), ht_coord (v 0) (v 2),
    ht_coord (v 1) (v 3), ht_coord (v 0) (v 3), ht_coord (v 1) (v 2)]
  ring

private lemma alt4_eq_pfaffian_of_frame (Φ : C2 [⋀^Fin 4]→L[ℝ] ℝ) (t : C2 [⋀^Fin 2]→L[ℝ] ℝ)
    (hframe : Φ frame4 =
      t ![frame4 0, frame4 1] * t ![frame4 2, frame4 3] -
      t ![frame4 0, frame4 2] * t ![frame4 1, frame4 3] +
      t ![frame4 0, frame4 3] * t ![frame4 1, frame4 2]) (v : Fin 4 → C2) :
    Φ v = t ![v 0, v 1] * t ![v 2, v 3] - t ![v 0, v 2] * t ![v 1, v 3] + t ![v 0, v 3] * t ![v 1, v 2] := by
  have h1 := congr_arg (fun f : C2 [⋀^Fin 4]→ₗ[ℝ] ℝ => f v) (Φ.toAlternatingMap.eq_smul_basis_det basisC2)
  change Φ v = Φ basisC2 * basisC2.det v at h1
  rw [basisC2_eq_frame4] at h1
  rw [h1, hframe, pfaffian_eq_det_mul_frame t v]
  ring

/-! Part 2: Wedge products and Leibniz rule -/

private def wedge22Val (s t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) : ℝ :=
  s ![v 0, v 1] * t ![v 2, v 3] - s ![v 0, v 2] * t ![v 1, v 3] +
  s ![v 0, v 3] * t ![v 1, v 2] + s ![v 1, v 2] * t ![v 0, v 3] -
  s ![v 1, v 3] * t ![v 0, v 2] + s ![v 2, v 3] * t ![v 0, v 1]

private lemma wedge22Val_symm (s t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val s t v = wedge22Val t s v := by unfold wedge22Val; ring

private lemma wedge22Val_add_left (s₁ s₂ t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val (s₁ + s₂) t v = wedge22Val s₁ t v + wedge22Val s₂ t v := by
  unfold wedge22Val; simp only [ContinuousAlternatingMap.add_apply]; ring

private lemma wedge22Val_add_right (s t₁ t₂ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val s (t₁ + t₂) v = wedge22Val s t₁ v + wedge22Val s t₂ v := by
  rw [wedge22Val_symm, wedge22Val_add_left, wedge22Val_symm t₁, wedge22Val_symm t₂]

private lemma wedge22Val_smul_right (r : ℝ) (s t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val s (r • t) v = r * wedge22Val s t v := by
  unfold wedge22Val; simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

private lemma wedge22Val_self (t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val t t v =
      2 * (t ![v 0, v 1] * t ![v 2, v 3] - t ![v 0, v 2] * t ![v 1, v 3] +
        t ![v 0, v 3] * t ![v 1, v 2]) := by unfold wedge22Val; ring

private def wedge12 (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) :
    C2 [⋀^Fin 3]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      { toFun := fun v =>
          β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]
        map_update_add' := by
          intro dec m i x y
          have hb : β ![x + y] = β ![x] + β ![y] := by
            have := β.toContinuousMultilinearMap.map_update_add ![x] 0 x y
            have u0 : Function.update ![x] 0 (x + y) = ![x + y] := by ext k; fin_cases k; simp
            have u1 : Function.update ![x] 0 x = ![x] := by ext k; fin_cases k; simp
            have u2 : Function.update ![x] 0 y = ![y] := by ext k; fin_cases k; simp
            rw [u0, u1, u2] at this; exact this
          have ht0 : ∀ w, Θ ![x + y, w] = Θ ![x, w] + Θ ![y, w] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_add ![x, w] 0 x y
            have u0 : Function.update ![x, w] 0 (x + y) = ![x + y, w] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![x, w] 0 x = ![x, w] := by ext k; fin_cases k <;> simp
            have u2 : Function.update ![x, w] 0 y = ![y, w] := by ext k; fin_cases k <;> simp
            rw [u0, u1, u2] at this; exact this
          have ht1 : ∀ w, Θ ![w, x + y] = Θ ![w, x] + Θ ![w, y] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_add ![w, x] 1 x y
            have u0 : Function.update ![w, x] 1 (x + y) = ![w, x + y] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![w, x] 1 x = ![w, x] := by ext k; fin_cases k <;> simp
            have u2 : Function.update ![w, x] 1 y = ![w, y] := by ext k; fin_cases k <;> simp
            rw [u0, u1, u2] at this; exact this
          have h10 : (1 : Fin 3) ≠ 0 := by intro h; cases h
          have h20 : (2 : Fin 3) ≠ 0 := by intro h; cases h
          have h01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
          have h21 : (2 : Fin 3) ≠ 1 := by intro h; cases h
          have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
          have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
          have hmk2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
          fin_cases i
          · dsimp only
            simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20]
            rw [hb, ht0 (m 2), ht0 (m 1)]; ring
          · dsimp only
            simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h21]
            rw [hb, ht0 (m 2), ht1 (m 0)]; ring
          · dsimp only
            simp only [hmk2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
            rw [hb, ht1 (m 1), ht1 (m 0)]; ring
        map_update_smul' := by
          intro dec m i c x
          have hb : β ![c • x] = c * β ![x] := by
            have := β.toContinuousMultilinearMap.map_update_smul ![x] 0 c x
            have u0 : Function.update ![x] 0 (c • x) = ![c • x] := by ext k; fin_cases k; simp
            have u1 : Function.update ![x] 0 x = ![x] := by ext k; fin_cases k; simp
            rw [u0, u1] at this; simpa using this
          have ht0 : ∀ w, Θ ![c • x, w] = c * Θ ![x, w] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_smul ![x, w] 0 c x
            have u0 : Function.update ![x, w] 0 (c • x) = ![c • x, w] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![x, w] 0 x = ![x, w] := by ext k; fin_cases k <;> simp
            rw [u0, u1] at this; simpa using this
          have ht1 : ∀ w, Θ ![w, c • x] = c * Θ ![w, x] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_smul ![w, x] 1 c x
            have u0 : Function.update ![w, x] 1 (c • x) = ![w, c • x] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![w, x] 1 x = ![w, x] := by ext k; fin_cases k <;> simp
            rw [u0, u1] at this; simpa using this
          have h10 : (1 : Fin 3) ≠ 0 := by intro h; cases h
          have h20 : (2 : Fin 3) ≠ 0 := by intro h; cases h
          have h01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
          have h21 : (2 : Fin 3) ≠ 1 := by intro h; cases h
          have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
          have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
          have hmk2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
          fin_cases i
          · dsimp only
            simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20, smul_eq_mul]
            rw [hb, ht0 (m 2), ht0 (m 1)]; ring
          · dsimp only
            simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h21, smul_eq_mul]
            rw [hb, ht0 (m 2), ht1 (m 0)]; ring
          · dsimp only
            simp only [hmk2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12, smul_eq_mul]
            rw [hb, ht1 (m 1), ht1 (m 0)]; ring
        cont := by
          have hc1 : ∀ i : Fin 3, Continuous (fun v : Fin 3 → C2 => β ![v i]) := fun i =>
            β.toContinuousMultilinearMap.cont.comp (continuous_pi fun k => by fin_cases k; exact continuous_apply i)
          have hc2 : ∀ i j : Fin 3, Continuous (fun v : Fin 3 → C2 => Θ ![v i, v j]) := fun i j =>
            Θ.toContinuousMultilinearMap.cont.comp (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _)
          exact (((hc1 0).mul (hc2 1 2)).sub ((hc1 1).mul (hc2 0 2))).add ((hc1 2).mul (hc2 0 1)) }
    map_eq_zero_of_eq' := by
      intro v i j hij hne
      have hswap : ∀ x y, Θ ![x, y] = - Θ ![y, x] := fun x y => by
        have h := Θ.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
        have h1 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext k; fin_cases k <;> rfl
        rw [h1] at h; change Θ ![y, x] = - Θ ![x, y] at h; linarith
      have hself : ∀ x, Θ ![x, x] = 0 := fun x =>
        Θ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · change v 0 = v 1 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · change v 0 = v 2 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself, hswap (v 2) (v 1)]; ring
      · change v 1 = v 0 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · exact absurd rfl hne
      · change v 1 = v 2 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · change v 2 = v 0 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself, hswap (v 0) (v 1)]; ring
      · change v 2 = v 1 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · exact absurd rfl hne }

private lemma wedge12_apply (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → C2) :
    wedge12 β Θ v = β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] := rfl

private lemma wedge12_comp (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (L : C2 →L[ℝ] C2) :
    (wedge12 β Θ).compContinuousLinearMap L =
      wedge12 (β.compContinuousLinearMap L) (Θ.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedge12_apply]
  have h1 : ∀ i : Fin 3, (L ∘ ![v i]) = ![L (v i)] := fun i => by ext k; fin_cases k; rfl
  have h2 : ∀ i j : Fin 3, (L ∘ ![v i, v j]) = ![L (v i), L (v j)] := fun i j => by
    ext k; fin_cases k <;> rfl
  simp only [h1, h2, Function.comp_apply]

private def wedge12BL :
    (C2 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 3]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun β =>
        { toFun := fun Θ => wedge12 β Θ
          map_add' := fun Θ₁ Θ₂ => by ext v; simp only [wedge12_apply, ContinuousAlternatingMap.add_apply]; ring
          map_smul' := fun r Θ => by ext v; simp only [wedge12_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun β₁ β₂ => by ext Θ v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wedge12_apply, ContinuousAlternatingMap.add_apply]; ring
      map_smul' := fun r β => by ext Θ v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, wedge12_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring }
    3
    (fun β Θ => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]| ≤ _
      have hb : ∀ i : Fin 3, |β ![v i]| ≤ ‖β‖ * ‖v i‖ := fun i => by
        simpa [Real.norm_eq_abs] using β.le_opNorm ![v i]
      have ht : ∀ i j : Fin 3, |Θ ![v i, v j]| ≤ ‖Θ‖ * (‖v i‖ * ‖v j‖) := fun i j => by
        simpa [Real.norm_eq_abs, Fin.prod_univ_two] using Θ.le_opNorm ![v i, v j]
      have hprod : ∏ i : Fin 3, ‖v i‖ = ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by simp [Fin.prod_univ_three]
      rw [hprod]
      have h1 : |β ![v 0] * Θ ![v 1, v 2]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 0]| * |Θ ![v 1, v 2]| ≤ (‖β‖ * ‖v 0‖) * (‖Θ‖ * (‖v 1‖ * ‖v 2‖)) :=
              mul_le_mul (hb 0) (ht 1 2) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      have h2 : |β ![v 1] * Θ ![v 0, v 2]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 1]| * |Θ ![v 0, v 2]| ≤ (‖β‖ * ‖v 1‖) * (‖Θ‖ * (‖v 0‖ * ‖v 2‖)) :=
              mul_le_mul (hb 1) (ht 0 2) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      have h3 : |β ![v 2] * Θ ![v 0, v 1]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 2]| * |Θ ![v 0, v 1]| ≤ (‖β‖ * ‖v 2‖) * (‖Θ‖ * (‖v 0‖ * ‖v 1‖)) :=
              mul_le_mul (hb 2) (ht 0 1) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      calc |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]|
          ≤ |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2]| + |β ![v 2] * Θ ![v 0, v 1]| := abs_add_le _ _
        _ ≤ |β ![v 0] * Θ ![v 1, v 2]| + |β ![v 1] * Θ ![v 0, v 2]| + |β ![v 2] * Θ ![v 0, v 1]| := by
            linarith [abs_sub (β ![v 0] * Θ ![v 1, v 2]) (β ![v 1] * Θ ![v 0, v 2])]
        _ ≤ 3 * ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by linarith)

private lemma wedge12_contDiffOn {U : Set C2}
    {β : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ} {Θ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β U) (hΘ : ContDiffOn ℝ ∞ Θ U) :
    ContDiffOn ℝ ∞ (fun z => wedge12 (β z) (Θ z)) U :=
  wedge12BL.isBoundedBilinearMap.contDiff.comp_contDiffOn (hβ.prodMk hΘ)

private lemma extDerivWithin_wedge12 {U : Set C2} (hU : IsOpen U)
    {β : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ} {Θ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β U) (hΘ : ContDiffOn ℝ ∞ Θ U)
    {z : C2} (hz : z ∈ U) (hclosed : extDerivWithin Θ U z = 0) (v : Fin 4 → C2) :
    extDerivWithin (fun w => wedge12 (β w) (Θ w)) U z v =
      wedge22Val (extDerivWithin β U z) (Θ z) v := by
  have hdβ : DifferentiableAt ℝ β z := (hβ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdΘ : DifferentiableAt ℝ Θ z := (hΘ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ (fun w => wedge12 (β w) (Θ w)) z :=
    ((wedge12_contDiffOn hβ hΘ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hext_w := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdw.differentiableWithinAt v
  have hext_β : ∀ a b, extDerivWithin β U z ![a, b] =
      fderiv ℝ (fun w => β w ![b]) z a - fderiv ℝ (fun w => β w ![a]) z b := by
    intro a b
    have h := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdβ.differentiableWithinAt ![a, b]
    rw [Fin.sum_univ_two] at h
    have r0 : (0 : Fin 2).removeNth ![a, b] = ![b] := by ext k; fin_cases k; rfl
    have r1 : (1 : Fin 2).removeNth ![a, b] = ![a] := by ext k; fin_cases k; rfl
    rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz] at h
    simpa [sub_eq_add_neg] using h
  have hext_Θ : ∀ a b c,
      fderiv ℝ (fun w => Θ w ![b, c]) z a - fderiv ℝ (fun w => Θ w ![a, c]) z b +
      fderiv ℝ (fun w => Θ w ![a, b]) z c = 0 := by
    intro a b c
    have h := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdΘ.differentiableWithinAt ![a, b, c]
    rw [hclosed] at h
    rw [Fin.sum_univ_three] at h
    have r0 : (0 : Fin 3).removeNth ![a, b, c] = ![b, c] := by ext k; fin_cases k <;> rfl
    have r1 : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by ext k; fin_cases k <;> rfl
    have r2 : (2 : Fin 3).removeNth ![a, b, c] = ![a, b] := by ext k; fin_cases k <;> rfl
    rw [r0, r1, r2, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz,
      fderivWithin_of_isOpen hU hz] at h
    have h' : (0 : ℝ) = fderiv ℝ (fun w => Θ w ![b, c]) z a +
        -(fderiv ℝ (fun w => Θ w ![a, c]) z b) + fderiv ℝ (fun w => Θ w ![a, b]) z c := by
      simpa using h
    linarith
  have hd_prod : ∀ a b c d,
      fderiv ℝ (fun w => wedge12 (β w) (Θ w) ![b, c, d]) z a =
        fderiv ℝ (fun w => β w ![b]) z a * Θ z ![c, d] + β z ![b] * fderiv ℝ (fun w => Θ w ![c, d]) z a -
        (fderiv ℝ (fun w => β w ![c]) z a * Θ z ![b, d] + β z ![c] * fderiv ℝ (fun w => Θ w ![b, d]) z a) +
        (fderiv ℝ (fun w => β w ![d]) z a * Θ z ![b, c] + β z ![d] * fderiv ℝ (fun w => Θ w ![b, c]) z a) := by
    intro a b c d
    have hb_d : ∀ u, DifferentiableAt ℝ (fun w => β w ![u]) z := fun u =>
      (ContinuousAlternatingMap.apply ℝ C2 ℝ ![u]).differentiableAt.comp z hdβ
    have ht_d : ∀ u w', DifferentiableAt ℝ (fun y => Θ y ![u, w']) z := fun u w' =>
      (ContinuousAlternatingMap.apply ℝ C2 ℝ ![u, w']).differentiableAt.comp z hdΘ
    have h1 := ((hb_d b).hasFDerivAt.mul (ht_d c d).hasFDerivAt).sub
      ((hb_d c).hasFDerivAt.mul (ht_d b d).hasFDerivAt)
    have h2 := h1.add ((hb_d d).hasFDerivAt.mul (ht_d b c).hasFDerivAt)
    have heq : (fun w => wedge12 (β w) (Θ w) ![b, c, d]) =
        (((fun w => β w ![b]) * (fun y => Θ y ![c, d])) -
         ((fun w => β w ![c]) * (fun y => Θ y ![b, d]))) +
        ((fun w => β w ![d]) * (fun y => Θ y ![b, c])) := rfl
    rw [heq, h2.fderiv]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring
  rw [hext_w, Fin.sum_univ_four]
  have r0 : (0 : Fin 4).removeNth v = ![v 1, v 2, v 3] := by ext k; fin_cases k <;> rfl
  have r1 : (1 : Fin 4).removeNth v = ![v 0, v 2, v 3] := by ext k; fin_cases k <;> rfl
  have r2 : (2 : Fin 4).removeNth v = ![v 0, v 1, v 3] := by ext k; fin_cases k <;> rfl
  have r3 : (3 : Fin 4).removeNth v = ![v 0, v 1, v 2] := by ext k; fin_cases k <;> rfl
  rw [r0, r1, r2, r3]
  have hp3 : ((-1 : ℤ) ^ (3 : ℕ)) • (fderiv ℝ (fun x => wedge12 (β x) (Θ x) ![v 0, v 1, v 2]) z (v 3)) =
      - fderiv ℝ (fun x => wedge12 (β x) (Θ x) ![v 0, v 1, v 2]) z (v 3) := by norm_num
  simp only [fderivWithin_of_isOpen hU hz, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
  rw [hp3]
  rw [hd_prod (v 0) (v 1) (v 2) (v 3), hd_prod (v 1) (v 0) (v 2) (v 3),
    hd_prod (v 2) (v 0) (v 1) (v 3), hd_prod (v 3) (v 0) (v 1) (v 2)]
  unfold wedge22Val
  rw [hext_β (v 0) (v 1), hext_β (v 0) (v 2), hext_β (v 0) (v 3),
    hext_β (v 1) (v 2), hext_β (v 1) (v 3), hext_β (v 2) (v 3)]
  have hc0 := hext_Θ (v 1) (v 2) (v 3)
  have hc1 := hext_Θ (v 0) (v 2) (v 3)
  have hc2 := hext_Θ (v 0) (v 1) (v 3)
  have hc3 := hext_Θ (v 0) (v 1) (v 2)
  linear_combination
    -(β z ![v 0]) * hc0 + (β z ![v 1]) * hc1 - (β z ![v 2]) * hc2 + (β z ![v 3]) * hc3

/-! Part 3: Curvature (1,1), holomorphic-to-unitary conversion, and S^1 gauge form closure -/

private lemma curv_type11 {U : Set C2} (hU : IsOpen U) {f : C2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {z : C2} (hz : z ∈ U) (v w : C2) :
    extDerivWithin (fun u => o1 (-((fderiv ℝ f u).comp J2))) U z ![Complex.I • v, Complex.I • w] =
    extDerivWithin (fun u => o1 (-((fderiv ℝ f u).comp J2))) U z ![v, w] := by
  have hfc : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have hsymm := hfc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hfc.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  let Lc : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    -(ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2)
  have hform_eq : (fun u => o1 (-((fderiv ℝ f u).comp J2))) = fun u => Lc (fderiv ℝ f u) := by
    funext u; ext x; simp [Lc, o1]
  have hform_diff : DifferentiableAt ℝ (fun u => o1 (-((fderiv ℝ f u).comp J2))) z := by
    rw [hform_eq]; exact Lc.differentiableAt.comp z hfd_diff
  have heval : ∀ a b : C2,
      extDerivWithin (fun u => o1 (-((fderiv ℝ f u).comp J2))) U z ![a, b] =
        -(fderiv ℝ (fderiv ℝ f) z a (J2 b) - fderiv ℝ (fderiv ℝ f) z b (J2 a)) := by
    intro a b
    have h := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hform_diff.differentiableWithinAt ![a, b]
    rw [Fin.sum_univ_two] at h
    have r0 : (0 : Fin 2).removeNth ![a, b] = ![b] := by ext k; fin_cases k; rfl
    have r1 : (1 : Fin 2).removeNth ![a, b] = ![a] := by ext k; fin_cases k; rfl
    rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz] at h
    have hderiv : ∀ x y : C2,
        fderiv ℝ (fun u => o1 (-((fderiv ℝ f u).comp J2)) ![y]) z x =
          - fderiv ℝ (fderiv ℝ f) z x (J2 y) := by
      intro x y
      have hhas := ((ContinuousLinearMap.apply ℝ ℝ (J2 y)).hasFDerivAt.comp z hfd_diff.hasFDerivAt).neg
      have h1 := congr_arg (fun T : C2 →L[ℝ] ℝ => T x) hhas.fderiv
      change fderiv ℝ (fun u => -(fderiv ℝ f u (J2 y))) z x = - fderiv ℝ (fderiv ℝ f) z x (J2 y) at h1
      have heq1 : (fun u => o1 (-((fderiv ℝ f u).comp J2)) ![y]) =
          fun u => -(fderiv ℝ f u (J2 y)) := by funext u; simp [o1]
      rw [heq1, h1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [hderiv a b, hderiv b a] at h; linarith
  rw [heval (Complex.I • v) (Complex.I • w), heval v w]
  have hJ2 : ∀ x : C2, J2 (Complex.I • x) = -x := fun x => by
    change Complex.I • (Complex.I • x) = -x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hJv : Complex.I • v = J2 v := rfl
  have hJw : Complex.I • w = J2 w := rfl
  rw [hJ2 w, hJ2 v, map_neg, map_neg, hsymm.eq (Complex.I • v) w, hsymm.eq (Complex.I • w) v,
    hJv, hJw]; ring

private lemma hol_to_unitary_conn {O B_a B_b : Set C2}
    (hO : IsOpen O) (hBa : IsOpen B_a) (hBb : IsOpen B_b)
    {T : C2 → C2} {c : C2 → ℂ} {h_a h_b : C2 → ℝ}
    (hT_hol : ContDiffOn ℂ ω T O) (hT_maps : Set.MapsTo T O B_b) (hO_sub : O ⊆ B_a)
    (hc_an : AnalyticOnNhd ℂ c O) (hc_ne : ∀ z ∈ O, c z ≠ 0)
    (hha_sm : ContDiffOn ℝ ∞ h_a B_a) (hha_pos : ∀ z ∈ B_a, 0 < h_a z)
    (hhb_sm : ContDiffOn ℝ ∞ h_b B_b) (hhb_pos : ∀ z ∈ B_b, 0 < h_b z)
    (htr : ∀ z ∈ O, h_b (T z) * ‖c z‖ ^ 2 = h_a z) :
    ContDiffOn ℝ ∞ (fun z => c z / (‖c z‖ : ℂ)) O ∧
    (∀ z ∈ O, ‖c z / (‖c z‖ : ℂ)‖ = 1) ∧
    ∀ z ∈ O, ∀ v : C2,
      fderiv ℝ (fun w => c w / (‖c w‖ : ℂ)) z v =
        -(Complex.I / 2) * (c z / (‖c z‖ : ℂ)) *
          (((-((fderiv ℝ (Real.log ∘ h_b) (T z)).comp J2) (fderiv ℝ T z v)) -
            (-((fderiv ℝ (Real.log ∘ h_a) z).comp J2) v) : ℝ) : ℂ) := by
  have hc_smR : ContDiffOn ℝ ∞ c O :=
    ((hc_an.contDiffOn (hO.uniqueDiffOn)).restrict_scalars ℝ).of_le le_top
  have hnormSq_pos : ∀ z ∈ O, 0 < Complex.normSq (c z) := fun z hz =>
    Complex.normSq_pos.mpr (hc_ne z hz)
  have hnorm_pos : ∀ z ∈ O, 0 < ‖c z‖ := fun z hz => norm_pos_iff.mpr (hc_ne z hz)
  have hnormSq_sm : ContDiffOn ℝ ∞ (fun z => Complex.normSq (c z)) O := by
    have heq : (fun z => Complex.normSq (c z)) = fun z => (c z).re ^ 2 + (c z).im ^ 2 := by
      funext z; simp [Complex.normSq_apply, sq]
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hc_smR).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hc_smR).pow 2)
  have hnorm_sm : ContDiffOn ℝ ∞ (fun z => ‖c z‖) O := by
    have heq : (fun z => ‖c z‖) = fun z => Real.sqrt (Complex.normSq (c z)) := by funext z; rfl
    rw [heq]; exact hnormSq_sm.sqrt fun z hz => (hnormSq_pos z hz).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : (fun z => c z / (‖c z‖ : ℂ)) = fun z => c z * ((‖c z‖ : ℂ))⁻¹ := by
      funext z; exact div_eq_mul_inv _ _
    rw [hdiv]
    exact hc_smR.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hnorm_sm).inv
      fun z hz => Complex.ofReal_ne_zero.mpr (hnorm_pos z hz).ne')
  · intro z hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (hnorm_pos z hz).ne']
  · intro z hz v
    have hc_diffC : DifferentiableAt ℂ c z := (hc_an z hz).differentiableAt
    have hc_diffR : DifferentiableAt ℝ c z := hc_diffC.restrictScalars ℝ
    have hT_diffC : DifferentiableAt ℂ T z := (hT_hol.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hT_diffR : DifferentiableAt ℝ T z := hT_diffC.restrictScalars ℝ
    have hT_I : fderiv ℝ T z (Complex.I • v) = Complex.I • fderiv ℝ T z v := by
      have := hT_diffC.hasFDerivAt.restrictScalars ℝ
      rw [this.fderiv]; exact (fderiv ℂ T z).map_smul Complex.I v
    have hc_I : fderiv ℝ c z (Complex.I • v) = Complex.I * fderiv ℝ c z v := by
      have := hc_diffC.hasFDerivAt.restrictScalars ℝ
      rw [this.fderiv]; exact (fderiv ℂ c z).map_smul Complex.I v
    have hd_re : HasFDerivAt (fun w => (c w).re) (Complex.reCLM.comp (fderiv ℝ c z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hc_diffR.hasFDerivAt
    have hd_im : HasFDerivAt (fun w => (c w).im) (Complex.imCLM.comp (fderiv ℝ c z)) z :=
      Complex.imCLM.hasFDerivAt.comp z hc_diffR.hasFDerivAt
    have hd_normSq : HasFDerivAt (fun w => ‖c w‖ ^ 2)
        ((2 * (c z).re) • (Complex.reCLM.comp (fderiv ℝ c z)) +
         (2 * (c z).im) • (Complex.imCLM.comp (fderiv ℝ c z))) z := by
      have heq : (fun w => ‖c w‖ ^ 2) = fun w => (c w).re * (c w).re + (c w).im * (c w).im := by
        funext w; rw [Complex.sq_norm, Complex.normSq_apply]
      rw [heq]
      refine ((hd_re.mul hd_re).add (hd_im.mul hd_im)).congr_fderiv ?_
      ext u
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]; ring
    have hnormSq_eval : ∀ w' : C2,
        fderiv ℝ (fun w => ‖c w‖ ^ 2) z w' =
          2 * ‖c z‖ ^ 2 * ((c z)⁻¹ * fderiv ℝ c z w').re := by
      intro w'
      rw [hd_normSq.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      rw [Complex.inv_def, Complex.mul_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm]
      have hne : Complex.normSq (c z) ≠ 0 := (hnormSq_pos z hz).ne'
      field_simp [hne]; ring
    have hlog_eq : (fun w => Real.log (‖c w‖ ^ 2)) =ᶠ[𝓝 z]
        fun w => Real.log (h_a w) - Real.log (h_b (T w)) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      have h1 := htr w hw
      have hpos_b : 0 < h_b (T w) := hhb_pos (T w) (hT_maps hw)
      have hpos_c : 0 < ‖c w‖ ^ 2 := sq_pos_of_pos (hnorm_pos w hw)
      have hlog := congr_arg Real.log h1
      rw [Real.log_mul hpos_b.ne' hpos_c.ne'] at hlog; linarith
    have hha_diff : DifferentiableAt ℝ (Real.log ∘ h_a) z :=
      (Real.differentiableAt_log (hha_pos z (hO_sub hz)).ne').comp z
        ((hha_sm.contDiffAt (hBa.mem_nhds (hO_sub hz))).differentiableAt (by simp))
    have hhb_diff : DifferentiableAt ℝ (Real.log ∘ h_b) (T z) :=
      (Real.differentiableAt_log (hhb_pos (T z) (hT_maps hz)).ne').comp (T z)
        ((hhb_sm.contDiffAt (hBb.mem_nhds (hT_maps hz))).differentiableAt (by simp))
    have hlog_lhs : HasFDerivAt (fun w => Real.log (‖c w‖ ^ 2))
        ((‖c z‖ ^ 2)⁻¹ • fderiv ℝ (fun w => ‖c w‖ ^ 2) z) z := by
      have h := (Real.hasDerivAt_log (sq_pos_of_pos (hnorm_pos z hz)).ne').hasFDerivAt.comp z
        hd_normSq.differentiableAt.hasFDerivAt
      exact h.congr_fderiv (by ext u; simp [mul_comm])
    have hlog_rhs : HasFDerivAt (fun w => Real.log (h_a w) - Real.log (h_b (T w)))
        (fderiv ℝ (Real.log ∘ h_a) z - (fderiv ℝ (Real.log ∘ h_b) (T z)).comp (fderiv ℝ T z)) z :=
      hha_diff.hasFDerivAt.sub (hhb_diff.hasFDerivAt.comp z hT_diffR.hasFDerivAt)
    have hlog_fd_eq := hlog_lhs.unique (hlog_rhs.congr_of_eventuallyEq hlog_eq)
    have hconn_real :
        (-((fderiv ℝ (Real.log ∘ h_b) (T z)).comp J2) (fderiv ℝ T z v)) -
        (-((fderiv ℝ (Real.log ∘ h_a) z).comp J2) v) =
          -2 * ((c z)⁻¹ * fderiv ℝ c z v).im := by
      have h1 := congr_arg (fun L : C2 →L[ℝ] ℝ => L (Complex.I • v)) hlog_fd_eq
      simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at h1
      rw [hnormSq_eval (Complex.I • v), hc_I, hT_I] at h1
      have hne : ‖c z‖ ^ 2 ≠ 0 := (sq_pos_of_pos (hnorm_pos z hz)).ne'
      have h2 : (‖c z‖ ^ 2)⁻¹ * (2 * ‖c z‖ ^ 2 * ((c z)⁻¹ * (Complex.I * fderiv ℝ c z v)).re) =
          -2 * ((c z)⁻¹ * fderiv ℝ c z v).im := by
        have hI : ((c z)⁻¹ * (Complex.I * fderiv ℝ c z v)).re = -((c z)⁻¹ * fderiv ℝ c z v).im := by
          rw [← mul_assoc, mul_comm (c z)⁻¹ Complex.I, mul_assoc, Complex.mul_re]; simp
        rw [hI]
        calc (‖c z‖ ^ 2)⁻¹ * (2 * ‖c z‖ ^ 2 * -((c z)⁻¹ * fderiv ℝ c z v).im)
            = ((‖c z‖ ^ 2)⁻¹ * ‖c z‖ ^ 2) * (-2 * ((c z)⁻¹ * fderiv ℝ c z v).im) := by ring
          _ = -2 * ((c z)⁻¹ * fderiv ℝ c z v).im := by rw [inv_mul_cancel₀ hne, one_mul]
      change -(fderiv ℝ (Real.log ∘ h_b) (T z) (Complex.I • fderiv ℝ T z v)) -
        (-(fderiv ℝ (Real.log ∘ h_a) z (Complex.I • v))) = _
      linarith
    have hnorm_has : HasFDerivAt (fun w => ‖c w‖)
        ((2 * ‖c z‖)⁻¹ • fderiv ℝ (fun w => ‖c w‖ ^ 2) z) z := by
      have hsq : (fun w => ‖c w‖) = fun w => Real.sqrt (‖c w‖ ^ 2) := by
        funext w; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hsq]
      have h := (Real.hasDerivAt_sqrt (sq_pos_of_pos (hnorm_pos z hz)).ne').hasFDerivAt.comp z
        hd_normSq.differentiableAt.hasFDerivAt
      rw [Real.sqrt_sq (norm_nonneg _)] at h
      exact h.congr_fderiv (by ext u; simp [mul_comm])
    have hnormC_has : HasFDerivAt (fun w => (‖c w‖ : ℂ))
        (Complex.ofRealCLM.comp ((2 * ‖c z‖)⁻¹ • fderiv ℝ (fun w => ‖c w‖ ^ 2) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hnorm_has
    have hnz_ne : (‖c z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnorm_pos z hz).ne'
    have hinv_has : HasFDerivAt (fun w => ((‖c w‖ : ℂ))⁻¹)
        ((-(‖c z‖ : ℂ) ^ 2)⁻¹ • (Complex.ofRealCLM.comp ((2 * ‖c z‖)⁻¹ • fderiv ℝ (fun w => ‖c w‖ ^ 2) z))) z := by
      have hi := ((hasDerivAt_inv hnz_ne).hasFDerivAt.restrictScalars ℝ).comp z hnormC_has
      exact hi.congr_fderiv (by ext u; simp; ring)
    have hu_eq : (fun w => c w / (‖c w‖ : ℂ)) = fun w => c w * ((‖c w‖ : ℂ))⁻¹ := by
      funext w; exact div_eq_mul_inv _ _
    have hu_has : HasFDerivAt (fun w => c w * ((‖c w‖ : ℂ))⁻¹) _ z :=
      hc_diffR.hasFDerivAt.mul hinv_has
    rw [hu_eq, hu_has.fderiv, hconn_real]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [hnormSq_eval v]
    have hcz_ne : c z ≠ 0 := hc_ne z hz
    have hdecomp : (c z)⁻¹ * fderiv ℝ c z v =
        (((c z)⁻¹ * fderiv ℝ c z v).re : ℂ) + Complex.I * (((c z)⁻¹ * fderiv ℝ c z v).im : ℂ) := by
      simpa [mul_comm Complex.I] using (Complex.re_add_im ((c z)⁻¹ * fderiv ℝ c z v)).symm
    have hfdc : fderiv ℝ c z v =
        c z * ((((c z)⁻¹ * fderiv ℝ c z v).re : ℂ) + Complex.I * (((c z)⁻¹ * fderiv ℝ c z v).im : ℂ)) := by
      rw [← hdecomp, ← mul_assoc, mul_inv_cancel₀ hcz_ne, one_mul]
    push_cast; rw [hfdc]; field_simp [hnz_ne]; simp

private lemma gauge_form_closed {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U z = 0 := by
  have hlam_c : ContDiffAt ℝ ∞ lam z := hlam_sm.contDiffAt (hU.mem_nhds hz)
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw => by
    intro h0; have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hsymm := hlam_c.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hlam_d : DifferentiableAt ℝ lam z := hlam_c.differentiableAt (by simp)
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ lam) z :=
    (hlam_c.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hinv_d : DifferentiableAt ℝ (fun w => 2 * Complex.I * (lam w)⁻¹) z :=
    (hlam_d.inv (hlam_ne z hz)).const_mul (2 * Complex.I)
  have hgamma_d : DifferentiableAt ℝ
      (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) z := by
    let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
    have h1 : DifferentiableAt ℝ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) z :=
      (smulBL.isBoundedBilinearMap.differentiableAt (2 * Complex.I * (lam z)⁻¹, fderiv ℝ lam z)).comp z
        (hinv_d.prodMk hfd_d)
    let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
    let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    exact (L2.comp L1).differentiableAt.comp z h1
  ext v
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv, extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hgamma_d.differentiableWithinAt ![v 0, v 1],
    Fin.sum_univ_two]
  have r0 : (0 : Fin 2).removeNth ![v 0, v 1] = ![v 1] := by ext k; fin_cases k; rfl
  have r1 : (1 : Fin 2).removeNth ![v 0, v 1] = ![v 0] := by ext k; fin_cases k; rfl
  rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ a b : C2,
      fderiv ℝ (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) z a =
        (2 * Complex.I * (-(lam z ^ 2)⁻¹ * fderiv ℝ lam z a * fderiv ℝ lam z b +
          (lam z)⁻¹ * fderiv ℝ (fderiv ℝ lam) z a b)).re := by
    intro a b
    have heq : (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) =
        fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re := by
      funext w; simp [o1, mul_assoc]
    rw [heq]
    have h1 : HasFDerivAt (fun w => (lam w)⁻¹) ((-(lam z ^ 2)⁻¹) • fderiv ℝ lam z) z := by
      have hi := ((hasDerivAt_inv (hlam_ne z hz)).hasFDerivAt.restrictScalars ℝ).comp z hlam_d.hasFDerivAt
      exact hi.congr_fderiv (by ext x; simp [mul_comm])
    have h2 : HasFDerivAt (fun w => fderiv ℝ lam w b)
        ((ContinuousLinearMap.apply ℝ ℂ b).comp (fderiv ℝ (fderiv ℝ lam) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp z hfd_d.hasFDerivAt
    have h3 := (h1.mul h2).const_mul (2 * Complex.I)
    have h4 := Complex.reCLM.hasFDerivAt.comp z h3
    have h5 := congr_arg (fun L : C2 →L[ℝ] ℝ => L a) h4.fderiv
    change fderiv ℝ (fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re) z a = _ at h5
    rw [h5]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
      Complex.reCLM_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    congr 1; ring
  change fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 1]) z (v 0) +
    -(fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 0]) z (v 1)) = 0
  rw [hterm (v 0) (v 1), hterm (v 1) (v 0), hsymm.eq (v 0) (v 1),
    mul_right_comm _ (fderiv ℝ lam z (v 0)) (fderiv ℝ lam z (v 1))]
  ring

private lemma gauge_form_contDiffOn {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1) :
    ContDiffOn ℝ ∞ (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U := by
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw h0 => by
    have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hinv_sm : ContDiffOn ℝ ∞ (fun w => 2 * Complex.I * (lam w)⁻¹) U :=
    contDiffOn_const.mul (hlam_sm.inv hlam_ne)
  have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ lam) U :=
    (hlam_sm.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)).congr fun w hw =>
      (fderivWithin_of_isOpen hU hw).symm
  let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  have h1 : ContDiffOn ℝ ∞ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) U :=
    smulBL.isBoundedBilinearMap.contDiff.comp_contDiffOn (hinv_sm.prodMk hfd_sm)
  let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
  let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  exact (L2.comp L1).contDiff.comp_contDiffOn h1

/-! Part 4: Complex manifold transition smoothness -/

private lemma complexTransition_contDiffOn {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℂ ω (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂).1
  simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using hcomp

private lemma complexTransition_contDiffOn_R {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℝ ∞ (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
  ((complexTransition_contDiffOn he₁ he₂).restrict_scalars ℝ).of_le le_top

private lemma curv_global_form {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    {u : Y.carrier → Y.carrier → C2 → ℂ} {α : Y.carrier → C2 → C2 →L[ℝ] ℝ}
    (hu_sm : ∀ a b, ContDiffOn ℝ ∞ (u a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hu_norm : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ‖u a b z‖ = 1)
    (hα_sm : ∀ a, ContDiffOn ℝ ∞ (α a) (e a).target)
    (hu_conn : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ∀ v,
      fderiv ℝ (u a b) z v = -(Complex.I / 2) * u a b z *
        ((α b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - α a z v : ℝ) : ℂ)) :
    let Θ a := extDerivWithin (o1 ∘ α a) (e a).target
    (∀ a, ContDiffOn ℝ ∞ (Θ a) (e a).target) ∧
    (∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Θ b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Θ a z) ∧
    ∀ a, ∀ z ∈ (e a).target, extDerivWithin (Θ a) (e a).target z = 0 := by
  intro Θ
  let oCLM : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  refine ⟨fun a => ?_, fun a b z hz => ?_, fun a z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (o1 ∘ α a) (e a).target := oCLM.contDiff.comp_contDiffOn (hα_sm a)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 1)).contDiff.comp_contDiffOn
      (h1.fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp))
  · have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    let T := fun w => e b ((e a).symm w)
    have hT_sm : ContDiffOn ℝ ∞ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      complexTransition_contDiffOn_R (he a) (he b)
    have hT_maps : Set.MapsTo T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) (e b).target :=
      fun w hw => (e b).map_source hw.2
    have hαb_d : DifferentiableWithinAt ℝ (o1 ∘ α b) (e b).target (T z) :=
      ((oCLM.contDiff.comp_contDiffOn (hα_sm b)).contDiffWithinAt (hT_maps hz)).differentiableWithinAt (by simp)
    have hpb := extDerivWithin_pullback hαb_d (hT_sm.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hOab.uniqueDiffOn (by rw [hOab.interior_eq]; exact subset_closure hz) hz hT_maps
    rw [fderivWithin_of_isOpen hOab hz] at hpb
    rw [← hpb]
    let g_u : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ := fun w =>
      o1 (Complex.reCLM.comp ((2 * Complex.I * (u a b w)⁻¹) • fderiv ℝ (u a b) w))
    have heq_ov : Set.EqOn
        (fun w => ((o1 ∘ α b) (T w)).compContinuousLinearMap
          (fderivWithin ℝ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) w))
        (fun w => (o1 ∘ α a) w + g_u w) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := by
      intro w hw; ext v
      dsimp only
      rw [fderivWithin_of_isOpen hOab hw]
      change α b (T w) (fderiv ℝ T w (v 0)) =
        α a w (v 0) + (2 * Complex.I * (u a b w)⁻¹ * fderiv ℝ (u a b) w (v 0)).re
      rw [hu_conn a b w hw (v 0)]
      have hu_ne : u a b w ≠ 0 := fun h0 => by
        have := hu_norm a b w hw; rw [h0, norm_zero] at this; norm_num at this
      have hcalc : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w *
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ)) =
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ) := by
        have hI : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w) = 1 := by
          calc 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w)
              = -(Complex.I * Complex.I) * ((u a b w)⁻¹ * u a b w) := by ring
            _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hu_ne]; ring
        rw [← mul_assoc, hI, one_mul]
      rw [hcalc, Complex.ofReal_re]; ring
    rw [extDerivWithin_congr' heq_ov hz]
    have hd1 : DifferentiableWithinAt ℝ (o1 ∘ α a) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      (((oCLM.contDiff.comp_contDiffOn (hα_sm a)).mono Set.inter_subset_left).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ g_u ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      ((gauge_form_contDiffOn hOab (hu_sm a b) (hu_norm a b)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    rw [extDerivWithin_fun_add (hOab.uniqueDiffWithinAt hz) hd1 hd2,
      gauge_form_closed hOab (hu_sm a b) (hu_norm a b) hz, add_zero]
    dsimp only [Θ]
    rw [extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hOab hz,
      fderivWithin_of_isOpen (e a).open_target hz.1]
  · exact extDerivWithin_extDerivWithin_apply
      ((oCLM.contDiff.comp_contDiffOn (hα_sm a)).contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      (e a).open_target.uniqueDiffOn (by rw [(e a).open_target.interior_eq]; exact subset_closure hz) hz

end

end Helpers

theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 X hX
  unfold H1 at h1; unfold H2 at h2
  dsimp only at h1 h2
  rcases h1 X hX with
    ⟨Y, e, u, α, ξ, ζ, s, hY, hdiffeo, he, hu, hα, hΘ_ne, hξ_F, hζ_F, hs_an, hs_tr, hξζ_eq, hgen⟩
  have hΘ_props := curv_global_form (fun y => (he y).1) (fun a b => (hu.1 a b).1)
    (fun a b => (hu.1 a b).2) hα.1 hα.2
  let Θ : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ := fun a => extDerivWithin (o1 ∘ α a) (e a).target
  -- Apply H2 (Hodge (1,1)-characterization) to get global smooth 1-form γ with Θ + d γ of type (1,1)
  obtain ⟨γ, hγ_F, hγ_11⟩ := h2 Y hY e s Θ ζ he hs_an hs_tr ⟨hΘ_props.1, hΘ_props.2.1⟩ hΘ_props.2.2 hζ_F
    (fun a z hz => (hξζ_eq a z hz).2)
  -- Convert γ to continuous linear 1-form γL and define final connection αF = α + γL
  let γL : Y.carrier → C2 → C2 →L[ℝ] ℝ := fun a w =>
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).symm (γ a w)
  have hγL_o1 : ∀ a w, o1 (γL a w) = γ a w := fun a w =>
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).apply_symm_apply (γ a w)
  have hγL_sm : ∀ a, ContDiffOn ℝ ∞ (γL a) (e a).target := fun a =>
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn (hγ_F.1 a)
  have hγL_tr : ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source, ∀ v,
      γL b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) = γL a z v := by
    intro a b z hz v
    have h1 := congr_arg (fun (η : C2 [⋀^Fin 1]→L[ℝ] ℝ) => η ![v]) (hγ_F.2 a b z hz)
    have hl : (γ b (e b ((e a).symm z))).compContinuousLinearMap (fderiv ℝ (fun w => e b ((e a).symm w)) z) ![v] =
        γL b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) := by
      rw [← hγL_o1 b _]; simp [o1]
    have hr : γ a z ![v] = γL a z v := by rw [← hγL_o1 a z]; simp [o1]
    rwa [hl, hr] at h1
  let αF : Y.carrier → C2 → C2 →L[ℝ] ℝ := fun a w => α a w + γL a w
  let ΘF : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ := fun a => extDerivWithin (fun w => o1 (αF a w)) (e a).target
  let oCLM : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  have hΘF_eq : ∀ a, ∀ z ∈ (e a).target, ΘF a z = Θ a z + extDerivWithin (γ a) (e a).target z := by
    intro a z hz
    have heq : (fun w => o1 (αF a w)) = fun w => (o1 ∘ α a) w + γ a w := by
      funext w; rw [← hγL_o1 a w]; ext v; simp [αF, o1]
    have hd1 : DifferentiableWithinAt ℝ (o1 ∘ α a) (e a).target z :=
      ((oCLM.contDiff.comp_contDiffOn (hα.1 a)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ (γ a) (e a).target z :=
      ((hγ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
    dsimp only [ΘF]
    rw [heq, extDerivWithin_fun_add ((e a).open_target.uniqueDiffWithinAt hz) hd1 hd2]
  -- Properties of d γ as a global smooth closed 2-form
  have hdγ_F : (∀ a, ContDiffOn ℝ ∞ (extDerivWithin (γ a) (e a).target) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (extDerivWithin (γ b) (e b).target (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = extDerivWithin (γ a) (e a).target z := by
    refine ⟨fun a => ?_, fun a b z hz => ?_⟩
    · exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 1)).contDiff.comp_contDiffOn
        ((hγ_F.1 a).fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp))
    have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    let T := fun w => e b ((e a).symm w)
    have hT_sm : ContDiffOn ℝ ∞ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      complexTransition_contDiffOn_R (he a).1 (he b).1
    have hT_maps : Set.MapsTo T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) (e b).target :=
      fun w hw => (e b).map_source hw.2
    have hγb_d : DifferentiableWithinAt ℝ (γ b) (e b).target (T z) :=
      ((hγ_F.1 b).contDiffWithinAt (hT_maps hz)).differentiableWithinAt (by simp)
    have hpb := extDerivWithin_pullback hγb_d (hT_sm.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hOab.uniqueDiffOn (by rw [hOab.interior_eq]; exact subset_closure hz) hz hT_maps
    rw [fderivWithin_of_isOpen hOab hz] at hpb
    rw [← hpb]
    have heq_ov : Set.EqOn
        (fun w => (γ b (T w)).compContinuousLinearMap
          (fderivWithin ℝ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) w))
        (γ a) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := fun w hw => by
      dsimp only
      rw [fderivWithin_of_isOpen hOab hw]; exact hγ_F.2 a b w hw
    rw [extDerivWithin_congr' heq_ov hz,
      extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hOab hz,
      fderivWithin_of_isOpen (e a).open_target hz.1]
  -- Define updated 3-form ξF = ξ + (1/2) * (γ ∧ (2 Θ + d γ))
  let Θ_sum : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ := fun a w =>
    (2 : ℝ) • Θ a w + extDerivWithin (γ a) (e a).target w
  have hΘ_sum_sm : ∀ a, ContDiffOn ℝ ∞ (Θ_sum a) (e a).target := fun a =>
    ((contDiffOn_const (c := (2 : ℝ))).smul (hΘ_props.1 a)).add (hdγ_F.1 a)
  have hΘ_sum_tr : ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Θ_sum b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Θ_sum a z := by
    intro a b z hz; ext v
    have h1 := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℝ] ℝ) => η v) (hΘ_props.2.1 a b z hz)
    have h2 := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℝ] ℝ) => η v) (hdγ_F.2 a b z hz)
    simp only [Θ_sum, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
  have hΘ_sum_closed : ∀ a, ∀ z ∈ (e a).target, extDerivWithin (Θ_sum a) (e a).target z = 0 := by
    intro a z hz
    have hBa := (e a).open_target
    have hd1 : DifferentiableWithinAt ℝ (fun w => (2 : ℝ) • Θ a w) (e a).target z :=
      (((contDiffOn_const (c := (2 : ℝ))).smul (hΘ_props.1 a)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ (fun w => extDerivWithin (γ a) (e a).target w) (e a).target z :=
      ((hdγ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hdγ0 : extDerivWithin (fun w => extDerivWithin (γ a) (e a).target w) (e a).target z = 0 :=
      extDerivWithin_extDerivWithin_apply ((hγ_F.1 a).contDiffWithinAt hz)
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
        hBa.uniqueDiffOn (by rw [hBa.interior_eq]; exact subset_closure hz) hz
    dsimp only [Θ_sum]
    rw [extDerivWithin_fun_add (hBa.uniqueDiffWithinAt hz) hd1 hd2,
      extDerivWithin_fun_smul (2 : ℝ) _ (hBa.uniqueDiffWithinAt hz),
      hΘ_props.2.2 a z hz, hdγ0, smul_zero, add_zero]
  let ξF : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun a w =>
    ξ a w + (1 / 2 : ℝ) • wedge12 (γ a w) (Θ_sum a w)
  -- Assemble all conjuncts of OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  refine ⟨Y, e, u, αF, ξF, hY, hdiffeo, he, hu.1, hu.2,
    fun a => (hα.1 a).add (hγL_sm a), ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Connection equation for (u, αF)
    intro a b z hz v
    have h1 := hα.2 a b z hz v
    have h2 := hγL_tr a b z hz v
    have hdiff : αF b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - αF a z v =
        α b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - α a z v := by
      simp only [αF, _root_.add_apply]; linarith
    rw [hdiff]; exact h1
  · -- Type (1,1) of ΘF
    intro a z hz v w
    change ΘF a z ![Complex.I • v, Complex.I • w] = ΘF a z ![v, w]
    rw [hΘF_eq a z hz]; exact hγ_11 a z hz v w
  · -- Non-exactness of ΘF
    rintro ⟨β, hβ_F, hβ_ex⟩
    apply hΘ_ne
    refine ⟨fun a w => β a w - γ a w, ⟨fun a => (hβ_F.1 a).sub (hγ_F.1 a), fun a b z hz => ?_⟩,
      fun a z hz => ?_⟩
    · ext v
      have h1 := congr_arg (fun (η : C2 [⋀^Fin 1]→L[ℝ] ℝ) => η v) (hβ_F.2 a b z hz)
      have h2 := congr_arg (fun (η : C2 [⋀^Fin 1]→L[ℝ] ℝ) => η v) (hγ_F.2 a b z hz)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.sub_apply] at h1 h2 ⊢
      linarith
    · have hBa := (e a).open_target
      have hd1 : DifferentiableWithinAt ℝ (β a) (e a).target z :=
        ((hβ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hd2 : DifferentiableWithinAt ℝ (γ a) (e a).target z :=
        ((hγ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hd2' : DifferentiableWithinAt ℝ (fun w => (-1 : ℝ) • γ a w) (e a).target z :=
        hd2.const_smul (-1 : ℝ)
      have hsub : (fun w => β a w - γ a w) = fun w => β a w + (-1 : ℝ) • γ a w := by
        funext w; ext v
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring
      have hβz : extDerivWithin (β a) (e a).target z = ΘF a z := hβ_ex a z hz
      dsimp only
      rw [hsub, extDerivWithin_fun_add (hBa.uniqueDiffWithinAt hz) hd1 hd2',
        extDerivWithin_fun_smul (-1 : ℝ) _ (hBa.uniqueDiffWithinAt hz),
        hβz, hΘF_eq a z hz]
      ext v
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      change Θ a z v + extDerivWithin (γ a) (e a).target z v +
        (-1 : ℝ) * extDerivWithin (γ a) (e a).target z v = Θ a z v
      ring
  · -- Smoothness of ξF
    intro a
    exact (hξ_F.1 a).add ((contDiffOn_const (c := (1 / 2 : ℝ))).smul (wedge12_contDiffOn (hγ_F.1 a) (hΘ_sum_sm a)))
  · -- Chart compatibility of ξF
    intro a b z hz; ext v
    have h1 := congr_arg (fun (η : C2 [⋀^Fin 3]→L[ℝ] ℝ) => η v) (hξ_F.2 a b z hz)
    have hw : (wedge12 (γ b (e b ((e a).symm z))) (Θ_sum b (e b ((e a).symm z)))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = wedge12 (γ a z) (Θ_sum a z) := by
      rw [wedge12_comp, hγ_F.2 a b z hz, hΘ_sum_tr a b z hz]
    have h2 := congr_arg (fun (η : C2 [⋀^Fin 3]→L[ℝ] ℝ) => η v) hw
    simp only [ξF, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
  · -- Isotropy d ξF = pfaffian(ΘF)
    intro a z hz v
    have hBa := (e a).open_target
    have hd1 : DifferentiableWithinAt ℝ (ξ a) (e a).target z :=
      ((hξ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ (fun w => (1 / 2 : ℝ) • wedge12 (γ a w) (Θ_sum a w)) (e a).target z :=
      (((contDiffOn_const (c := (1 / 2 : ℝ))).smul (wedge12_contDiffOn (hγ_F.1 a) (hΘ_sum_sm a))).contDiffWithinAt hz).differentiableWithinAt (by simp)
    dsimp only [ξF]
    rw [extDerivWithin_fun_add (hBa.uniqueDiffWithinAt hz) hd1 hd2,
      extDerivWithin_fun_smul (1 / 2 : ℝ) _ (hBa.uniqueDiffWithinAt hz)]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [alt4_eq_pfaffian_of_frame (extDerivWithin (ξ a) (e a).target z) (Θ a z) (hξζ_eq a z hz).1 v,
      extDerivWithin_wedge12 hBa (hγ_F.1 a) (hΘ_sum_sm a) hz (hΘ_sum_closed a z hz) v]
    dsimp only [Θ_sum]
    rw [wedge22Val_add_right, wedge22Val_smul_right]
    have hsq : wedge22Val (ΘF a z) (ΘF a z) v =
        wedge22Val (Θ a z) (Θ a z) v +
        (2 * wedge22Val (extDerivWithin (γ a) (e a).target z) (Θ a z) v +
         wedge22Val (extDerivWithin (γ a) (e a).target z) (extDerivWithin (γ a) (e a).target z) v) := by
      rw [hΘF_eq a z hz, wedge22Val_add_left, wedge22Val_add_right, wedge22Val_add_right,
        wedge22Val_symm (Θ a z) (extDerivWithin (γ a) (e a).target z)]
      ring
    have hpf1 := wedge22Val_self (Θ a z) v
    have hpf2 := wedge22Val_self (ΘF a z) v
    linarith
  · -- Picard generation on (Y, e)
    intro c h hc_an hc_coc hh_sm hh_tr
    let uc : Y.carrier → Y.carrier → C2 → ℂ := fun a b z => c a b z / (‖c a b z‖ : ℂ)
    let αc : Y.carrier → C2 → C2 →L[ℝ] ℝ := fun a z => -((fderiv ℝ (Real.log ∘ h a) z).comp J2)
    have huc_props : ∀ a b,
        ContDiffOn ℝ ∞ (uc a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) ∧
        (∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source, ‖uc a b z‖ = 1) ∧
        ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source, ∀ v,
          fderiv ℝ (uc a b) z v = -(Complex.I / 2) * uc a b z *
            ((αc b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - αc a z v : ℝ) : ℂ) := by
      intro a b
      have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
        (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
      exact hol_to_unitary_conn hOab (e a).open_target (e b).open_target
        (complexTransition_contDiffOn (he a).1 (he b).1) (fun z hz => (e b).map_source hz.2)
        Set.inter_subset_left (hc_an a b).1 (hc_an a b).2 (hh_sm a).1 (hh_sm a).2
        (hh_sm b).1 (hh_sm b).2 (hh_tr a b)
    have hαc_sm : ∀ a, ContDiffOn ℝ ∞ (αc a) (e a).target := by
      intro a
      have hlog : ContDiffOn ℝ ∞ (Real.log ∘ h a) (e a).target :=
        (hh_sm a).1.log fun z hz => ((hh_sm a).2 z hz).ne'
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (Real.log ∘ h a)) (e a).target :=
        (hlog.fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp)).congr fun z hz =>
          (fderivWithin_of_isOpen (e a).open_target hz).symm
      exact (((ContinuousLinearMap.compL ℝ C2 C2 ℝ).flip J2).contDiff.comp_contDiffOn hfd).neg
    have huc_U : (∀ a b, ContDiffOn ℝ ∞ (uc a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) ∧
          ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source, ‖uc a b z‖ = 1) ∧
        (∀ a, ∀ z ∈ (e a).target, uc a a z = 1) ∧
        ∀ a b r, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source, (e a).symm z ∈ (e r).source →
          uc b r (e b ((e a).symm z)) * uc a b z = uc a r z := by
      refine ⟨fun a b => ⟨(huc_props a b).1, (huc_props a b).2.1⟩,
        fun a z hz => by dsimp only [uc]; rw [hc_coc.1 a z hz]; simp,
        fun a b r z hab hr => ?_⟩
      dsimp only [uc]
      rw [div_mul_div_comm, hc_coc.2 a b r z hab hr, ← Complex.ofReal_mul, ← norm_mul,
        hc_coc.2 a b r z hab hr]
    obtain ⟨k, γ₁, hγ₁_F, hγ₁_eq⟩ := hgen uc αc huc_U ⟨hαc_sm, fun a b => (huc_props a b).2.2⟩
      (fun a z hz p q => curv_type11 (e a).open_target ((hh_sm a).1.log fun u hu => ((hh_sm a).2 u hu).ne') hz p q)
    refine ⟨k, fun a w => γ₁ a w - (k : ℝ) • γ a w,
      ⟨fun a => (hγ₁_F.1 a).sub ((contDiffOn_const (c := (k : ℝ))).smul (hγ_F.1 a)), fun a b z hz => ?_⟩,
      fun a z hz => ?_⟩
    · ext v
      have h1 := congr_arg (fun (η : C2 [⋀^Fin 1]→L[ℝ] ℝ) => η v) (hγ₁_F.2 a b z hz)
      have h2 := congr_arg (fun (η : C2 [⋀^Fin 1]→L[ℝ] ℝ) => η v) (hγ_F.2 a b z hz)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
    · have hBa := (e a).open_target
      have hd1 : DifferentiableWithinAt ℝ (γ₁ a) (e a).target z :=
        ((hγ₁_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hd2 : DifferentiableWithinAt ℝ (γ a) (e a).target z :=
        ((hγ_F.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hd2' : DifferentiableWithinAt ℝ (fun w => (-(k : ℝ)) • γ a w) (e a).target z :=
        hd2.const_smul (-(k : ℝ))
      have hsub : (fun w => γ₁ a w - (k : ℝ) • γ a w) = fun w => γ₁ a w + (-(k : ℝ)) • γ a w := by
        funext w; ext v
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring
      change extDerivWithin (fun w => o1 (αc a w)) (e a).target z =
        (k : ℝ) • ΘF a z + extDerivWithin (fun w => γ₁ a w - (k : ℝ) • γ a w) (e a).target z
      rw [hsub, extDerivWithin_fun_add (hBa.uniqueDiffWithinAt hz) hd1 hd2',
        extDerivWithin_fun_smul (-(k : ℝ)) _ (hBa.uniqueDiffWithinAt hz),
        hΘF_eq a z hz]
      have h1 : extDerivWithin (fun w => o1 (αc a w)) (e a).target z =
          (k : ℝ) • Θ a z + extDerivWithin (γ₁ a) (e a).target z := hγ₁_eq a z hz
      rw [h1]
      ext v
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
