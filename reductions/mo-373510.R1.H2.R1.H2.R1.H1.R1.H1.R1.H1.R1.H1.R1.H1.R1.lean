import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Kuranishi Local Torelli, Kahler Stability, and Rank-1 Isotropic S^1-Bundle
Orthogonal to H^(2,0) (mo-373510.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1)

This file reduces OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 to two classical
geometric theorems:

1. H1 (Kuranishi local Torelli, Kahler stability, and marked integral H^2-lattice on K3
   deformations): Every compact hyperkahler surface X admits a symmetric nondegenerate integral
   lattice (n, Q) with a 3-dimensional positive real subspace and a nonzero isotropic integer
   vector, together with a nonempty open period neighborhood U intersecting the period cone
   Per(Q), such that every period eta in U with Per(Q)(eta) is realized by a compact hyperkahler
   surface Y diffeomorphic to X carrying a polydisc cover e, a Z-basis of n smooth S^1-bundles
   with unitary connections (u_i, alpha_i) generating all smooth S^1-bundle curvatures on (Y, e),
   a nowhere-vanishing global holomorphic 2-form s cohomologous to sum_j eta_j K(alpha_j), and a
   strictly positive global smooth real 4-form vol representing the intersection pairing Q(i, j)
   via exact differences W(K(alpha_i), K(alpha_j)) - Q(i, j) * vol = d xi_{ij}.
2. H2 (Stokes theorem on compact complex surfaces): On any compact nonempty complex surface with
   a polydisc cover, no strictly positive global smooth real 4-form is exact.

Inside main and section Helpers, we prove in Lean without extra assumptions:
- Density of rank-1 isotropic periods in every nonempty open subset of the period cone of any
  symmetric nondegenerate integral lattice with a 3-dimensional positive real subspace and a
  nonzero isotropic integer vector.
- Integer tensor powers and finite products of smooth S^1-bundles with unitary connections, and
  linearity of their Chern curvature 2-forms.
- Automatic d-closure of global holomorphic 2-forms on complex surfaces and the exact algebraic
  wedge-product identity relating W(t, s) to the (2,0)-orthogonality formula.
- Explicit construction of the isotropic S^1-bundle (u, alpha), the 3-form coboundaries xi and
  zeta, non-exactness of K(alpha) via nondegeneracy of Q and Stokes, and Z-generation of all
  type-(1,1) S^1-bundle curvatures by K(alpha).
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function Relation ContinuousAlternatingMap ContinuousLinearMap
open scoped ContDiff Manifold Topology Real NNReal ENNReal

/-- H1 (Kuranishi local Torelli, Kahler stability, and marked integral H^2-lattice on K3 deformations). -/
def H1 : Prop :=
 let C:=Fin 2→ℂ;let M:=ClosedComplexManifold.{0} 2;let I:=Complex.I;let b:Fin 4→C:=![![1,0],I•![1,0],![0,1],I•![0,1]]
 ∀ X:M,IsHyperkahler X→∃ n,let V:=Fin n;∃ (Q:V→V→ℤ)(U:Set (V→ℂ)),
 let B{R:Type}[CommRing R](u v:V→R):=∑ i,∑ j,u i*(Q i j:R)*v j;let P(η:V→ℂ):=B η η=0∧0<(B η (star η)).re
 (∀ i j,Q i j=Q j i)∧(∀ v:V→ℝ,(∀ w,B v w=0)→v=0)∧(∃ p:Fin 3→V→ℝ,∀ c:Fin 3→ℝ,c≠0→let x:=∑ k,c k•p k;0<B x x)∧
 (∃ r:V→ℤ,r≠0∧B r r=0)∧IsOpen U∧(∃ η∈U,P η)∧∀ η∈U,P η→∃ Y:M,let A:=Y.carrier;let L:=C→L[ℝ] ℝ;let E k:=A→C→C [⋀^Fin k]→L[ℝ] ℝ
 ∃ (e:A→OpenPartialHomeomorph A C)(s:A→C→C [⋀^Fin 2]→L[ℂ] ℂ)(u:V→A→A→C→ℂ)(α:V→A→C→L)(p q:E 1)(μ:E 4)(ξ:V→V→E 3),
 let S a:=(e a).symm;let Z a:=(e a).target;let T a b w:=e b (S a w);let O a b:=Z a∩S a ⁻¹'(e b).source
 let d{k}(f:E k) a:=extDerivWithin (f a) (Z a);let K(β:A→C→L):=d (fun a=>ofSubsingleton ℝ C ℝ (0:Fin 1)∘β a);let t i:=K (α i)
 let F{k}(f:E k):=(∀ a,ContDiffOn ℝ ∞ (f a) (Z a))∧∀ a b,∀ z∈O a b,(f b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z)=f a z
 let H(f:A→A→C→ℂ)(β:A→C→L):=(∀ a b,ContDiffOn ℝ ∞ (f a b) (O a b)∧∀ z∈O a b,‖f a b z‖=1)∧(∀ a,∀ z∈Z a,f a a z=1)∧
  (∀ a b r,∀ z∈O a b,S a z∈(e r).source→f b r (T a b z)*f a b z=f a r z)∧(∀ a,ContDiffOn ℝ ∞ (β a) (Z a))∧
  ∀ a b,∀ z∈O a b,∀ w,fderiv ℝ (f a b) z w=-(I/2)*f a b z*↑(β b (T a b z) (fderiv ℝ (T a b) z w)-β a z w)
 let W i j a z:=let x:=t i a z;let y:=t j a z;x ![b 0,b 1]*y ![b 2,b 3]-x ![b 0,b 2]*y ![b 1,b 3]+x ![b 0,b 3]*y ![b 1,b 2]
 IsHyperkahler Y∧Nonempty (X.carrier≃ₘ⟮𝓘(ℝ,C),𝓘(ℝ,C)⟯ A)∧(∀ i,H (u i) (α i))∧F p∧F q∧F μ∧(∀ i j,F (ξ i j))∧
 (∀ a b,∀ z∈O a b,(s b (T a b z)).compContinuousLinearMap (fderiv ℂ (T a b) z)=s a z)∧
 (∀ a,e a∈maximalAtlas 𝓘(ℂ,C) ω A∧a∈(e a).source∧(∃ z r,0<r∧Z a=Metric.ball z r)∧AnalyticOnNhd ℂ (s a) (Z a)∧
  ∀ z∈Z a,s a z≠0∧0 < μ a z b∧(∀ v,s a z v=(∑ j,η j*↑(t j a z v))+↑(d p a z v)+I*↑(d q a z v))∧
   ∀ i j,d (ξ i j) a z b=W i j a z+W j i a z-(Q i j:ℝ)*μ a z b)∧
 ∀ v β,H v β→∃ (c:V→ℤ),∃ γ,F γ∧∀ a,∀ z∈Z a,K β a z=(∑ i,(c i:ℝ)•t i a z)+d γ a z

/-- H2 (Stokes theorem: no strictly positive global smooth 4-form on a compact complex surface is exact). -/
def H2 : Prop :=
 let C := Fin 2 → ℂ; let M := ClosedComplexManifold.{0} 2; let I := Complex.I
 let b : Fin 4 → C := ![![1,0],I•![1,0],![0,1],I•![0,1]]
 ∀ (Y : M), Nonempty Y.carrier → let A := Y.carrier
 ∀ (e : A → OpenPartialHomeomorph A C) (vol : A → C → C [⋀^Fin 4]→L[ℝ] ℝ)
   (ξ : A → C → C [⋀^Fin 3]→L[ℝ] ℝ),
 let Bc a := (e a).target; let T a b w := e b ((e a).symm w); let O a b := Bc a ∩ (e a).symm ⁻¹' (e b).source
 let F {k} (f : A → C → C [⋀^Fin k]→L[ℝ] ℝ) :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (Bc a)) ∧ ∀ a b, ∀ z∈O a b, (f b (T a b z)).compContinuousLinearMap (fderiv ℝ (T a b) z) = f a z
 (∀ y, e y ∈ maximalAtlas 𝓘(ℂ,C) ω A ∧ y ∈ (e y).source ∧ ∃ z r, 0 < r ∧ Bc y = Metric.ball z r) →
 F vol → (∀ a, ∀ z ∈ Bc a, 0 < vol a z b) → F ξ →
 ¬ (∀ a, ∀ z ∈ Bc a, extDerivWithin (ξ a) (Bc a) z b = vol a z b)

section Helpers

open scoped Classical
noncomputable section

private abbrev C2 := ComplexCoordinates 2
private abbrev M2 := ClosedComplexManifold.{0} 2
private abbrev o1 : (C2 →L[ℝ] ℝ) → C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ C2 ℝ (0 : Fin 1)
private def frame4 : Fin 4 → C2 :=
  ![![1, 0], Complex.I • ![1, 0], ![0, 1], Complex.I • ![0, 1]]

/-! ### Part 1: Density of rank-1 isotropic periods in period cones -/

private def B {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R] (u v : Fin n → R) : R :=
  ∑ i, ∑ j, u i * (Q i j : R) * v j

private lemma B_symm {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    {R : Type} [CommRing R] (u v : Fin n → R) : B Q u v = B Q v u := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hQ j i]
  ring

private lemma B_add_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u₁ u₂ v : Fin n → R) : B Q (u₁ + u₂) v = B Q u₁ v + B Q u₂ v := by
  unfold B
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma B_add_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v₁ v₂ : Fin n → R) : B Q u (v₁ + v₂) = B Q u v₁ + B Q u v₂ := by
  unfold B
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma B_sub_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u₁ u₂ v : Fin n → R) : B Q (u₁ - u₂) v = B Q u₁ v - B Q u₂ v := by
  unfold B
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma B_sub_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v₁ v₂ : Fin n → R) : B Q u (v₁ - v₂) = B Q u v₁ - B Q u v₂ := by
  unfold B
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma B_smul_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (c : R) (u v : Fin n → R) : B Q (c • u) v = c * B Q u v := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma B_smul_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (c : R) (u v : Fin n → R) : B Q u (c • v) = c * B Q u v := by
  unfold B
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma B_zero_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (v : Fin n → R) : B Q 0 v = 0 := by
  simp [B]

private lemma B_zero_right {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u : Fin n → R) : B Q u 0 = 0 := by
  simp [B]

private lemma B_sum_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    {ι : Type*} (s : Finset ι) (u : ι → Fin n → R) (v : Fin n → R) :
    B Q (∑ k ∈ s, u k) v = ∑ k ∈ s, B Q (u k) v := by
  induction s using Finset.induction_on with
  | empty => simp [B_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, B_add_left, ih, Finset.sum_insert ha]

private lemma B_int_cast_real {n : ℕ} (Q : Fin n → Fin n → ℤ) (u v : Fin n → ℤ) :
    B Q (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) = ((B Q (R := ℤ) u v : ℤ) : ℝ) := by
  unfold B
  push_cast
  rfl

private def mkComplex {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℂ :=
  fun i => (x i : ℂ) + Complex.I * (y i : ℂ)

private lemma mkComplex_re_im {n : ℕ} (η : Fin n → ℂ) :
    mkComplex (fun i => (η i).re) (fun i => (η i).im) = η := by
  ext i
  simpa [mkComplex, mul_comm Complex.I] using Complex.re_add_im (η i)

private lemma B_mkComplex_self_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y)).re = B Q x x - B Q y y := by
  unfold B mkComplex
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_mkComplex_self_im {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y)).im = 2 * B Q x y := by
  have h1 : (B Q (mkComplex x y) (mkComplex x y)).im = B Q x y + B Q y x := by
    unfold B mkComplex
    rw [Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im]
    ring
  rw [h1, B_symm hQ y x]
  ring

private lemma B_mkComplex_star_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (star (mkComplex x y))).re = B Q x x + B Q y y := by
  unfold B mkComplex
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_re {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    (B Q (fun i => (v i : ℂ)) (mkComplex x y)).re = B Q v x := by
  unfold B mkComplex
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_im {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    (B Q (fun i => (v i : ℂ)) (mkComplex x y)).im = B Q v y := by
  unfold B mkComplex
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

private lemma B_real_mkComplex_eq_zero_iff {n : ℕ} (Q : Fin n → Fin n → ℤ) (v x y : Fin n → ℝ) :
    B Q (fun i => (v i : ℂ)) (mkComplex x y) = 0 ↔ B Q v x = 0 ∧ B Q v y = 0 := by
  rw [Complex.ext_iff, B_real_mkComplex_re, B_real_mkComplex_im]
  simp

private lemma per_mkComplex_iff {n : ℕ} {Q : Fin n → Fin n → ℤ} (hQ : ∀ i j, Q i j = Q j i)
    (x y : Fin n → ℝ) :
    (B Q (mkComplex x y) (mkComplex x y) = 0 ∧
      0 < (B Q (mkComplex x y) (star (mkComplex x y))).re) ↔
      (B Q x x = B Q y y ∧ B Q x y = 0 ∧ 0 < B Q x x) := by
  rw [Complex.ext_iff, B_mkComplex_self_re, B_mkComplex_self_im hQ, B_mkComplex_star_re]
  simp only [Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private lemma continuous_B_real {n : ℕ} (Q : Fin n → Fin n → ℤ) :
    Continuous (fun uv : (Fin n → ℝ) × (Fin n → ℝ) => B Q uv.1 uv.2) := by
  unfold B
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply i).comp continuous_fst).mul continuous_const).mul
    ((continuous_apply j).comp continuous_snd)

private lemma continuous_mkComplex {n : ℕ} :
    Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => mkComplex xy.1 xy.2) := by
  refine continuous_pi fun i => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)))

private lemma continuousAt_comp' {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : β → γ} {f : α → β} {x : α}
    (hg : ContinuousAt g (f x)) (hf : ContinuousAt f x) :
    ContinuousAt (fun a => g (f a)) x :=
  hg.comp hf

private lemma continuousAt_finsetSum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_B_real {α : Type*} [TopologicalSpace α] {n : ℕ}
    (Q : Fin n → Fin n → ℤ) {f g : α → Fin n → ℝ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => B Q (f a) (g a)) x := by
  unfold B
  refine continuousAt_finsetSum _ fun i _ => continuousAt_finsetSum _ fun j _ => ?_
  have hfi : ContinuousAt (fun a => f a i) x := (continuous_apply i).continuousAt.comp hf
  have hgj : ContinuousAt (fun a => g a j) x := (continuous_apply j).continuousAt.comp hg
  exact (hfi.mul continuousAt_const).mul hgj

/-! Part 1: Gram-Schmidt helper definitions (top-level to keep term size small) -/

private def gsOrth {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  y - (B Q x y / B Q x x) • x

private def gsScale {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  Real.sqrt (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y)) • gsOrth Q x y

private def gsComplex {n : ℕ} (Q : Fin n → Fin n → ℤ) (x y : Fin n → ℝ) : Fin n → ℂ :=
  mkComplex x (gsScale Q x y)

private lemma gsOrth_orth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) : B Q x (gsOrth Q x y) = 0 := by
  simp only [gsOrth, B_sub_right, B_smul_right]
  field_simp [hx]
  ring

private lemma gsScale_orth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) : B Q x (gsScale Q x y) = 0 := by
  simp only [gsScale, B_smul_right, gsOrth_orth Q hx, mul_zero]

private lemma gsScale_norm_eq {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : 0 < B Q x x) (hy' : 0 < B Q (gsOrth Q x y) (gsOrth Q x y)) :
    B Q x x = B Q (gsScale Q x y) (gsScale Q x y) := by
  simp only [gsScale, B_smul_left, B_smul_right]
  set r := Real.sqrt (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y))
  have hr2 : r * r = B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y) :=
    Real.mul_self_sqrt (le_of_lt (div_pos hx hy'))
  calc B Q x x = (B Q x x / B Q (gsOrth Q x y) (gsOrth Q x y)) *
          B Q (gsOrth Q x y) (gsOrth Q x y) := by field_simp [ne_of_gt hy']
    _ = (r * r) * B Q (gsOrth Q x y) (gsOrth Q x y) := by rw [hr2]
    _ = r * (r * B Q (gsOrth Q x y) (gsOrth Q x y)) := by ring

private lemma gsScale_orth_left {n : ℕ} (Q : Fin n → Fin n → ℤ) {v x y : Fin n → ℝ}
    (hvx : B Q v x = 0) (hvy : B Q v y = 0) : B Q v (gsScale Q x y) = 0 := by
  simp only [gsScale, gsOrth, B_smul_right, B_sub_right, hvx, hvy, mul_zero, sub_zero]

private lemma continuousAt_gsOrth {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2) (x, y) := by
  have hBxy : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.2) (x, y) :=
    (continuous_B_real Q).continuousAt
  have hBxx : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.1) (x, y) :=
    continuousAt_B_real Q continuousAt_fst continuousAt_fst
  exact continuousAt_snd.sub ((hBxy.div hBxx hx).smul continuousAt_fst)

private lemma continuousAt_gsScale {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) (hy' : B Q (gsOrth Q x y) (gsOrth Q x y) ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsScale Q p.1 p.2) (x, y) := by
  have hO := continuousAt_gsOrth Q hx (y := y)
  have hBxx : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => B Q p.1 p.1) (x, y) :=
    continuousAt_B_real Q continuousAt_fst continuousAt_fst
  have hBO : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      B Q (gsOrth Q p.1 p.2) (gsOrth Q p.1 p.2)) (x, y) :=
    continuousAt_B_real Q hO hO
  exact (continuousAt_comp' (g := Real.sqrt) Real.continuous_sqrt.continuousAt
    (hBxx.div hBO hy')).smul hO

private lemma continuousAt_gsComplex {n : ℕ} (Q : Fin n → Fin n → ℤ) {x y : Fin n → ℝ}
    (hx : B Q x x ≠ 0) (hy' : B Q (gsOrth Q x y) (gsOrth Q x y) ≠ 0) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2) (x, y) :=
  continuousAt_comp' (g := fun uv : (Fin n → ℝ) × (Fin n → ℝ) => mkComplex uv.1 uv.2)
    continuous_mkComplex.continuousAt (continuousAt_fst.prodMk (continuousAt_gsScale Q hx hy'))

/-! Part 2: Primitive integral vectors -/

private lemma exists_primitive_of_ne_zero {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (v : Fin n → ℤ) (hv : v ≠ 0) (hviso : B Q v v = 0) :
    ∃ (α : Fin n → ℤ) (g : ℕ), 0 < g ∧ v = (g : ℤ) • α ∧ α ≠ 0 ∧ B Q α α = 0 ∧
      ∀ β : Fin n → ℤ,
        (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α := by
  let g : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hg_pos : 0 < g := by
    by_contra hle
    have hg0 : g = 0 := by omega
    apply hv
    ext i
    have hdv : g ∣ (v i).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (v j).natAbs)
    rw [hg0] at hdv
    exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hdv)
  let α : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hdiv : ∀ i, (g : ℤ) * α i = v i := by
    intro i
    have hdvd_nat : g ∣ (v i).natAbs :=
      Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (v j).natAbs)
    have hdvd_int : (g : ℤ) ∣ v i := Int.ofNat_dvd_left.mpr hdvd_nat
    exact Int.mul_ediv_cancel' hdvd_int
  have hv_eq : v = (g : ℤ) • α := by
    ext i
    exact (hdiv i).symm
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hv
    rw [hv_eq, h0, smul_zero]
  have hg_int_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ne_of_gt hg_pos)
  have hα_iso : B Q α α = 0 := by
    have h1 : B Q ((g : ℤ) • α) ((g : ℤ) • α) = 0 := by rwa [← hv_eq]
    rw [B_smul_left, B_smul_right] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact (hg_int_ne h2).elim
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact (hg_int_ne h3).elim
      · exact h3
  have hgcd1 : Finset.univ.gcd (fun i => (α i).natAbs) = 1 := by
    set d := Finset.univ.gcd (fun i => (α i).natAbs)
    have hgd : g * d ∣ g := by
      refine Finset.dvd_gcd fun i _ => ?_
      have hd_i : d ∣ (α i).natAbs := Finset.gcd_dvd (Finset.mem_univ i) (f := fun j => (α j).natAbs)
      have hmul_abs : (v i).natAbs = g * (α i).natAbs := by
        have := congr_arg Int.natAbs (hdiv i)
        simpa [Int.natAbs_mul] using this.symm
      rw [hmul_abs]
      exact Nat.mul_dvd_mul_left g hd_i
    have hd1 : d ∣ 1 := by
      have : g * d ∣ g * 1 := by simpa using hgd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    exact Nat.dvd_one.mp hd1
  refine ⟨α, g, hg_pos, hv_eq, hα_ne, hα_iso, fun β ⟨r, hr⟩ => ?_⟩
  have hex_i : ∃ i₀ : Fin n, α i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hα_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i
  let q : ℚ := (β i₀ : ℚ) / (α i₀ : ℚ)
  have hq_real : (q : ℝ) = r := by
    have h1 : (β i₀ : ℝ) = r * (α i₀ : ℝ) := congr_fun hr i₀
    have hαR : (α i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
    have h2 : r = (β i₀ : ℝ) / (α i₀ : ℝ) := eq_div_of_mul_eq hαR h1.symm
    rw [h2]
    simp [q]
  have hq_all : ∀ i, (β i : ℚ) = q * (α i : ℚ) := by
    intro i
    have h1 : (β i : ℝ) = (q : ℝ) * (α i : ℝ) := by
      rw [hq_real]
      exact congr_fun hr i
    exact_mod_cast h1
  have hden_dvd : ∀ i, q.den ∣ (α i).natAbs := by
    intro i
    have h1 := hq_all i
    rw [← Rat.num_div_den q] at h1
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : (β i : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (α i : ℚ) := by
      field_simp [hden_ne] at h1 ⊢
      linarith
    have h3 : β i * (q.den : ℤ) = q.num * α i := by exact_mod_cast h2
    have h4 : q.den ∣ (q.num * α i).natAbs := by
      have h5 := congr_arg Int.natAbs h3
      rw [Int.natAbs_mul] at h5
      exact ⟨(β i).natAbs, by rw [← h5, Int.natAbs_natCast, mul_comm]⟩
    rw [Int.natAbs_mul] at h4
    exact q.reduced.symm.dvd_of_dvd_mul_left h4
  have hden1 : q.den = 1 := by
    have hd : q.den ∣ Finset.univ.gcd (fun i => (α i).natAbs) :=
      Finset.dvd_gcd fun i _ => hden_dvd i
    rw [hgcd1] at hd
    exact Nat.dvd_one.mp hd
  refine ⟨q.num, ?_⟩
  ext i
  have h1 := hq_all i
  rw [← Rat.num_div_den q, hden1] at h1
  simp only [Nat.cast_one, div_one] at h1
  exact_mod_cast h1

/-! Part 3: Nonzero kernel vector of a 2 x 3 real system and real null pair in P0^perp -/

private lemma exists_ne_zero_orth_two (a b : Fin 3 → ℝ) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ (∑ k : Fin 3, c k * a k = 0) ∧ (∑ k : Fin 3, c k * b k = 0) := by
  let c0 := a 1 * b 2 - a 2 * b 1
  let c1 := a 2 * b 0 - a 0 * b 2
  let c2 := a 0 * b 1 - a 1 * b 0
  let cross : Fin 3 → ℝ := ![c0, c1, c2]
  by_cases hcross : cross ≠ 0
  · refine ⟨cross, hcross, ?_, ?_⟩
    · simp [Fin.sum_univ_three, cross, c0, c1, c2]; ring
    · simp [Fin.sum_univ_three, cross, c0, c1, c2]; ring
  · push Not at hcross
    have h0 : a 1 * b 2 - a 2 * b 1 = 0 := congr_fun hcross 0
    have h1 : a 2 * b 0 - a 0 * b 2 = 0 := congr_fun hcross 1
    have h2 : a 0 * b 1 - a 1 * b 0 = 0 := congr_fun hcross 2
    by_cases ha0 : a 0 ≠ 0
    · refine ⟨![-a 1, a 0, 0], ?_, ?_, ?_⟩
      · intro h; exact ha0 (congr_fun h 1)
      · simp [Fin.sum_univ_three]; ring
      · simp [Fin.sum_univ_three]; linarith
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
        · intro h; have := congr_fun h 0; norm_num at this
        · simp [Fin.sum_univ_three, ha0]
        · simp only [Fin.sum_univ_three]
          have : a 1 * b 0 = 0 := by rw [ha0, zero_mul] at h2; linarith
          have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha1
          simp [hb0]
      · push Not at ha1
        by_cases ha2 : a 2 ≠ 0
        · refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
          · intro h; have := congr_fun h 0; norm_num at this
          · simp [Fin.sum_univ_three, ha0]
          · simp only [Fin.sum_univ_three]
            have : a 2 * b 0 = 0 := by rw [ha0, zero_mul] at h1; linarith
            have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha2
            simp [hb0]
        · push Not at ha2
          by_cases hb0 : b 0 ≠ 0
          · refine ⟨![-b 1, b 0, 0], ?_, ?_, ?_⟩
            · intro h; exact hb0 (congr_fun h 1)
            · simp [Fin.sum_univ_three, ha0, ha1, ha2]
            · simp [Fin.sum_univ_three]; ring
          · push Not at hb0
            refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
            · intro h; have := congr_fun h 0; norm_num at this
            · simp [Fin.sum_univ_three, ha0]
            · simp [Fin.sum_univ_three, hb0]

private lemma exists_real_null_pair {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQpos : ∃ p : Fin 3 → Fin n → ℝ,
      ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    {x₀ y₀ eR : Fin n → ℝ}
    (hxy_eq : B Q x₀ x₀ = B Q y₀ y₀) (hxy_orth : B Q x₀ y₀ = 0) (hx0_pos : 0 < B Q x₀ x₀)
    (heR_iso : B Q eR eR = 0) (horth : ¬ (B Q eR x₀ = 0 ∧ B Q eR y₀ = 0)) :
    ∃ v₀ z₀ : Fin n → ℝ,
      B Q v₀ v₀ = 0 ∧ B Q v₀ x₀ = 0 ∧ B Q v₀ y₀ = 0 ∧ B Q v₀ z₀ = 1 ∧ B Q eR v₀ ≠ 0 := by
  have hy0_pos : 0 < B Q y₀ y₀ := by linarith
  obtain ⟨p, hp⟩ := hQpos
  obtain ⟨c, hc_ne, hc_x, hc_y⟩ :=
    exists_ne_zero_orth_two (fun k => B Q (p k) x₀) (fun k => B Q (p k) y₀)
  let wPlus : Fin n → ℝ := ∑ k, c k • p k
  have hwPlus_pos : 0 < B Q wPlus wPlus := hp c hc_ne
  have hwPlus_x : B Q wPlus x₀ = 0 := by rw [B_sum_left]; simpa [B_smul_left] using hc_x
  have hwPlus_y : B Q wPlus y₀ = 0 := by rw [B_sum_left]; simpa [B_smul_left] using hc_y
  let sPlus : ℝ := Real.sqrt (B Q wPlus wPlus)
  have hsPlus_pos : 0 < sPlus := Real.sqrt_pos.mpr hwPlus_pos
  let uPlus : Fin n → ℝ := sPlus⁻¹ • wPlus
  have huPlus_norm : B Q uPlus uPlus = 1 := by
    rw [B_smul_left, B_smul_right]
    have hsq : sPlus * sPlus = B Q wPlus wPlus := Real.mul_self_sqrt (le_of_lt hwPlus_pos)
    field_simp [ne_of_gt hsPlus_pos]
    linarith
  have huPlus_x : B Q uPlus x₀ = 0 := by rw [B_smul_left, hwPlus_x, mul_zero]
  have huPlus_y : B Q uPlus y₀ = 0 := by rw [B_smul_left, hwPlus_y, mul_zero]
  let ax := B Q eR x₀ / B Q x₀ x₀
  let ay := B Q eR y₀ / B Q y₀ y₀
  let e1 : Fin n → ℝ := eR - ax • x₀ - ay • y₀
  have he1_x : B Q e1 x₀ = 0 := by
    simp only [e1, B_sub_left, B_smul_left, B_symm hQsymm y₀ x₀, hxy_orth, mul_zero, sub_zero, ax]
    field_simp [ne_of_gt hx0_pos]
    ring
  have he1_y : B Q e1 y₀ = 0 := by
    simp only [e1, B_sub_left, B_smul_left, hxy_orth, mul_zero, sub_zero, ay]
    field_simp [ne_of_gt hy0_pos]
    ring
  let au := B Q e1 uPlus
  let e2 : Fin n → ℝ := e1 - au • uPlus
  have he2_x : B Q e2 x₀ = 0 := by
    simp only [e2, B_sub_left, B_smul_left, he1_x, huPlus_x, mul_zero, sub_zero]
  have he2_y : B Q e2 y₀ = 0 := by
    simp only [e2, B_sub_left, B_smul_left, he1_y, huPlus_y, mul_zero, sub_zero]
  have he2_u : B Q e2 uPlus = 0 := by
    simp only [e2, B_sub_left, B_smul_left, huPlus_norm, mul_one, au, sub_self]
  have he1_sq : B Q e1 e1 = -((B Q eR x₀)^2 / B Q x₀ x₀) - (B Q eR y₀)^2 / B Q y₀ y₀ := by
    have h1 : B Q e1 e1 = B Q e1 eR := by
      simp only [e1, B_sub_right, B_smul_right]
      have h1x : B Q e1 x₀ = 0 := he1_x
      have h1y : B Q e1 y₀ = 0 := he1_y
      simp only [e1] at h1x h1y
      rw [h1x, h1y]
      ring
    rw [h1]
    simp only [e1, B_sub_left, B_smul_left, heR_iso, B_symm hQsymm x₀ eR, B_symm hQsymm y₀ eR, ax, ay]
    field_simp [ne_of_gt hx0_pos, ne_of_gt hy0_pos]
    ring
  have he2_neg : B Q e2 e2 < 0 := by
    have h2 : B Q e2 e2 = B Q e1 e1 - au ^ 2 := by
      simp only [e2, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        B_symm hQsymm uPlus e1, huPlus_norm, au]
      ring
    rw [h2, he1_sq]
    have hsum_pos : 0 < (B Q eR x₀)^2 / B Q x₀ x₀ + (B Q eR y₀)^2 / B Q y₀ y₀ := by
      rcases not_and_or.mp horth with hx | hy
      · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hx) hx0_pos)
          (div_nonneg (sq_nonneg _) (le_of_lt hy0_pos))
      · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (le_of_lt hx0_pos))
          (div_pos (sq_pos_of_ne_zero hy) hy0_pos)
    have hau_sq : 0 ≤ au ^ 2 := sq_nonneg au
    linarith
  let sMinus : ℝ := Real.sqrt (- B Q e2 e2)
  have hsMinus_pos : 0 < sMinus := Real.sqrt_pos.mpr (by linarith)
  let uMinus : Fin n → ℝ := sMinus⁻¹ • e2
  have huMinus_norm : B Q uMinus uMinus = -1 := by
    rw [B_smul_left, B_smul_right]
    have hsq : sMinus * sMinus = - B Q e2 e2 := Real.mul_self_sqrt (by linarith)
    field_simp [ne_of_gt hsMinus_pos]
    linarith
  have huMinus_x : B Q uMinus x₀ = 0 := by rw [B_smul_left, he2_x, mul_zero]
  have huMinus_y : B Q uMinus y₀ = 0 := by rw [B_smul_left, he2_y, mul_zero]
  have huMinus_u : B Q uMinus uPlus = 0 := by rw [B_smul_left, he2_u, mul_zero]
  have heR_uMinus_ne : B Q eR uMinus ≠ 0 := by
    have h1 : B Q eR e2 = B Q e2 e2 := by
      have h2 : B Q e2 e2 = B Q e2 eR := by
        have : B Q e2 e1 = B Q e2 eR := by
          simp only [e1, B_sub_right, B_smul_right, he2_x, he2_y, mul_zero, sub_zero]
        rw [← this]
        simp only [e2, B_sub_right, B_smul_right]
        have hu' : B Q e2 uPlus = 0 := he2_u
        simp only [e2] at hu'
        rw [hu']
        ring
      rw [h2, B_symm hQsymm e2 eR]
    rw [B_smul_right, h1]
    exact mul_ne_zero (inv_ne_zero (ne_of_gt hsMinus_pos)) (ne_of_lt he2_neg)
  let σ : ℝ := if B Q eR (uPlus + uMinus) ≠ 0 then 1 else -1
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  refine ⟨uPlus + σ • uMinus, (1 / 2 : ℝ) • (uPlus - σ • uMinus), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B_add_left, B_add_right, B_smul_left, B_smul_right,
      huPlus_norm, huMinus_norm, huMinus_u, B_symm hQsymm uPlus uMinus]
    calc 1 + σ * 0 + σ * (0 + σ * -1) = 1 - σ * σ := by ring
      _ = 0 := by rw [hσ_sq]; ring
  · simp only [B_add_left, B_smul_left, huPlus_x, huMinus_x, mul_zero, add_zero]
  · simp only [B_add_left, B_smul_left, huPlus_y, huMinus_y, mul_zero, add_zero]
  · simp only [B_smul_right, B_add_left, B_sub_right, B_smul_left,
      huPlus_norm, huMinus_norm, huMinus_u, B_symm hQsymm uPlus uMinus]
    calc (1 / 2 : ℝ) * (1 + σ * 0 - σ * (0 + σ * -1)) = (1 / 2 : ℝ) * (1 + σ * σ) := by ring
      _ = 1 := by rw [hσ_sq]; ring
  · by_cases h : B Q eR (uPlus + uMinus) ≠ 0
    · simp [σ, h]
    · push Not at h
      have hsum : B Q eR uPlus + B Q eR uMinus = 0 := by rwa [B_add_right] at h
      simp only [σ, h, ne_eq, not_true_eq_false, ↓reduceIte, neg_smul, one_smul,
        ← sub_eq_add_neg, B_sub_right]
      intro hsub
      apply heR_uMinus_ne
      linarith

/-! Part 4: Finding an integral isotropic vector orthogonal to a nearby period point -/

private def nullPhi {n : ℕ} (Q : Fin n → Fin n → ℤ) (eR w : Fin n → ℝ) : Fin n → ℝ :=
  (2 * B Q eR w) • w - (B Q w w) • eR

private def projPerp {n : ℕ} (Q : Fin n → Fin n → ℤ) (z₀ a v : Fin n → ℝ) : Fin n → ℝ :=
  a - (B Q v a / B Q v z₀) • z₀

private lemma continuous_nullPhi {n : ℕ} (Q : Fin n → Fin n → ℤ) (eR : Fin n → ℝ) :
    Continuous (nullPhi Q eR) := by
  have h1 : Continuous (fun w => B Q eR w) :=
    (continuous_B_real Q).comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun w => B Q w w) :=
    (continuous_B_real Q).comp (continuous_id.prodMk continuous_id)
  exact ((continuous_const.mul h1).smul continuous_id).sub (h2.smul continuous_const)

private lemma continuousAt_projPerp {n : ℕ} (Q : Fin n → Fin n → ℤ) {z₀ a v : Fin n → ℝ}
    (hvz : B Q v z₀ ≠ 0) : ContinuousAt (projPerp Q z₀ a) v := by
  have h1 : ContinuousAt (fun u => B Q u a) v :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  have h2 : ContinuousAt (fun u => B Q u z₀) v :=
    ((continuous_B_real Q).comp (continuous_id.prodMk continuous_const)).continuousAt
  exact continuousAt_const.sub ((h1.div h2 hvz).smul continuousAt_const)

lemma exists_nearby_period_with_primitive_iso {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQpos : ∃ p : Fin 3 → Fin n → ℝ,
      ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    (hQiso : ∃ e : Fin n → ℤ, e ≠ 0 ∧ B Q e e = 0)
    {U : Set (Fin n → ℂ)} (hUopen : IsOpen U)
    {η₀ : Fin n → ℂ} (hη₀U : η₀ ∈ U)
    (hη₀Per : B Q η₀ η₀ = 0 ∧ 0 < (B Q η₀ (star η₀)).re) :
    ∃ (x₂ y₂ : Fin n → ℝ) (α : Fin n → ℤ),
      mkComplex x₂ y₂ ∈ U ∧
      B Q x₂ x₂ = B Q y₂ y₂ ∧ B Q x₂ y₂ = 0 ∧ 0 < B Q x₂ x₂ ∧
      α ≠ 0 ∧ B Q α α = 0 ∧
      B Q (fun i => (α i : ℝ)) x₂ = 0 ∧ B Q (fun i => (α i : ℝ)) y₂ = 0 ∧
      ∀ β : Fin n → ℤ,
        (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α := by
  let x₀ : Fin n → ℝ := fun i => (η₀ i).re
  let y₀ : Fin n → ℝ := fun i => (η₀ i).im
  have hη₀_eq : mkComplex x₀ y₀ = η₀ := mkComplex_re_im η₀
  have hP0 : B Q x₀ x₀ = B Q y₀ y₀ ∧ B Q x₀ y₀ = 0 ∧ 0 < B Q x₀ x₀ := by
    rw [← hη₀_eq] at hη₀Per
    exact (per_mkComplex_iff hQsymm x₀ y₀).mp hη₀Per
  rcases hP0 with ⟨hxy_eq, hxy_orth, hx0_pos⟩
  have hy0_pos : 0 < B Q y₀ y₀ := by linarith
  obtain ⟨e, he_ne, he_iso⟩ := hQiso
  let eR : Fin n → ℝ := fun i => (e i : ℝ)
  have heR_iso : B Q eR eR = 0 := by rw [B_int_cast_real, he_iso]; simp
  by_cases horth : B Q eR x₀ = 0 ∧ B Q eR y₀ = 0
  · obtain ⟨α, g, hg_pos, he_eq, hα_ne, hα_iso, hα_prim⟩ :=
      exists_primitive_of_ne_zero e he_ne he_iso
    have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have heR_smul : eR = (g : ℝ) • (fun i => (α i : ℝ)) := by
      ext i
      have := congr_fun he_eq i
      simp only [eR, Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this
    have hαx : B Q (fun i => (α i : ℝ)) x₀ = 0 := by
      have h1 := horth.1
      rw [heR_smul, B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    have hαy : B Q (fun i => (α i : ℝ)) y₀ = 0 := by
      have h1 := horth.2
      rw [heR_smul, B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    exact ⟨x₀, y₀, α, by rwa [hη₀_eq], hxy_eq, hxy_orth, hx0_pos, hα_ne, hα_iso, hαx, hαy, hα_prim⟩
  · obtain ⟨v₀, z₀, hv₀_iso, hv₀_x, hv₀_y, hv₀_z₀, heR_v₀_ne⟩ :=
      exists_real_null_pair hQsymm hQpos hxy_eq hxy_orth hx0_pos heR_iso horth
    let v1 := nullPhi Q eR v₀
    have hv1_eq : v1 = (2 * B Q eR v₀) • v₀ := by simp [v1, nullPhi, hv₀_iso]
    have hv1_z₀ : B Q v1 z₀ = 2 * B Q eR v₀ := by rw [hv1_eq, B_smul_left, hv₀_z₀, mul_one]
    have hv1_z₀_ne : B Q v1 z₀ ≠ 0 := by rw [hv1_z₀]; exact mul_ne_zero two_ne_zero heR_v₀_ne
    have hv1_x : B Q v1 x₀ = 0 := by rw [hv1_eq, B_smul_left, hv₀_x, mul_zero]
    have hv1_y : B Q v1 y₀ = 0 := by rw [hv1_eq, B_smul_left, hv₀_y, mul_zero]
    have hpx_v1 : projPerp Q z₀ x₀ v1 = x₀ := by simp [projPerp, hv1_x]
    have hpy_v1 : projPerp Q z₀ y₀ v1 = y₀ := by simp [projPerp, hv1_y]
    have hgsO_v1 : gsOrth Q x₀ y₀ = y₀ := by simp [gsOrth, hxy_orth]
    have hgsS_v1 : gsScale Q x₀ y₀ = y₀ := by
      simp [gsScale, hgsO_v1, hxy_eq, div_self (ne_of_gt hy0_pos)]
    have hgsC_v1 : gsComplex Q x₀ y₀ = η₀ := by simp [gsComplex, hgsS_v1, hη₀_eq]
    have hcont_phi : ContinuousAt (nullPhi Q eR) v₀ := (continuous_nullPhi Q eR).continuousAt
    have hcont_px : ContinuousAt (fun w => projPerp Q z₀ x₀ (nullPhi Q eR w)) v₀ :=
      continuousAt_comp' (continuousAt_projPerp Q hv1_z₀_ne) hcont_phi
    have hcont_py : ContinuousAt (fun w => projPerp Q z₀ y₀ (nullPhi Q eR w)) v₀ :=
      continuousAt_comp' (continuousAt_projPerp Q hv1_z₀_ne) hcont_phi
    have hcont_pair : ContinuousAt
        (fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ :=
      hcont_px.prodMk hcont_py
    have hpair_val : (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) =
        (x₀, y₀) := Prod.ext hpx_v1 hpy_v1
    have hcont_C : ContinuousAt (fun w =>
        gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ := by
      have h1 : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2)
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) := by
        rw [hpair_val]
        exact continuousAt_gsComplex Q (ne_of_gt hx0_pos) (by rw [hgsO_v1]; exact ne_of_gt hy0_pos)
      exact continuousAt_comp'
        (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q p.1 p.2)
        (f := fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w)))
        h1 hcont_pair
    have hcont_Bz : ContinuousAt (fun w => B Q (nullPhi Q eR w) z₀) v₀ :=
      continuousAt_B_real Q hcont_phi continuousAt_const
    have hcont_Bx : ContinuousAt (fun w =>
        B Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ x₀ (nullPhi Q eR w))) v₀ :=
      continuousAt_B_real Q hcont_px hcont_px
    have hcont_O : ContinuousAt (fun w =>
        gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) v₀ := by
      have hO : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2)
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀), projPerp Q z₀ y₀ (nullPhi Q eR v₀)) := by
        rw [hpair_val]
        exact continuousAt_gsOrth Q (ne_of_gt hx0_pos) (y := y₀)
      exact continuousAt_comp'
        (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q p.1 p.2)
        (f := fun w => (projPerp Q z₀ x₀ (nullPhi Q eR w), projPerp Q z₀ y₀ (nullPhi Q eR w)))
        hO hcont_pair
    have hcont_By' : ContinuousAt (fun w =>
        B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))
          (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))) v₀ :=
      continuousAt_B_real Q hcont_O hcont_O
    have hev : ∀ᶠ w in 𝓝 v₀,
        gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)) ∈ U ∧
        B Q (nullPhi Q eR w) z₀ ≠ 0 ∧
        0 < B Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ x₀ (nullPhi Q eR w)) ∧
        0 < B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w)))
              (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR w)) (projPerp Q z₀ y₀ (nullPhi Q eR w))) := by
      have h1 : gsComplex Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀)) ∈ U := by
        change gsComplex Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1) ∈ U
        rw [hpx_v1, hpy_v1, hgsC_v1]
        exact hη₀U
      have h2 : 0 < B Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ x₀ (nullPhi Q eR v₀)) := by
        change 0 < B Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ x₀ v1)
        rwa [hpx_v1]
      have h3 : 0 < B Q (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀)))
          (gsOrth Q (projPerp Q z₀ x₀ (nullPhi Q eR v₀))
          (projPerp Q z₀ y₀ (nullPhi Q eR v₀))) := by
        change 0 < B Q (gsOrth Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1))
          (gsOrth Q (projPerp Q z₀ x₀ v1) (projPerp Q z₀ y₀ v1))
        rwa [hpx_v1, hpy_v1, hgsO_v1]
      exact (hcont_C.eventually (hUopen.mem_nhds h1)).and
        ((hcont_Bz.eventually_ne hv1_z₀_ne).and
          ((hcont_Bx.eventually (Ioi_mem_nhds h2)).and (hcont_By'.eventually (Ioi_mem_nhds h3))))
    obtain ⟨W, hW_sub, hW_open, hv₀W⟩ := mem_nhds_iff.mp hev
    have hdense : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    obtain ⟨q, hqW⟩ := hdense.exists_mem_open hW_open ⟨v₀, hv₀W⟩
    rcases hW_sub hqW with ⟨hqU, hqBz, hqBx, hqBy'⟩
    let wR : Fin n → ℝ := fun i => (q i : ℝ)
    let D : ℕ := ∏ i : Fin n, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
    have hD_real_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    let wZ : Fin n → ℤ := fun i => (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hwZ_eq : (fun i => (wZ i : ℝ)) = (D : ℝ) • wR := by
      ext i
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      simp only [wZ, wR, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hdvd hden_ne, Rat.cast_def (q i)]
      field_simp [hden_ne]
    let αRaw : Fin n → ℤ := (2 * B Q e wZ) • wZ - (B Q wZ wZ) • e
    have hαRaw_real : (fun i => (αRaw i : ℝ)) = ((D : ℝ) * (D : ℝ)) • nullPhi Q eR wR := by
      ext i
      have hBew : ((B Q e wZ : ℤ) : ℝ) = (D : ℝ) * B Q eR wR := by
        rw [← B_int_cast_real Q e wZ, hwZ_eq, B_smul_right]
      have hBww : ((B Q wZ wZ : ℤ) : ℝ) = (D : ℝ) * (D : ℝ) * B Q wR wR := by
        rw [← B_int_cast_real Q wZ wZ, hwZ_eq, B_smul_left, B_smul_right]
        ring
      simp only [αRaw, nullPhi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have hwZ_i : (wZ i : ℝ) = (D : ℝ) * wR i := congr_fun hwZ_eq i
      rw [hBew, hBww, hwZ_i]
      change 2 * ((D : ℝ) * B Q eR wR) * ((D : ℝ) * wR i) -
          (D : ℝ) * (D : ℝ) * B Q wR wR * eR i =
        (D : ℝ) * (D : ℝ) * (2 * B Q eR wR * wR i - B Q wR wR * eR i)
      ring
    have hαRaw_iso : B Q αRaw αRaw = 0 := by
      simp only [αRaw, B_sub_left, B_sub_right, B_smul_left, B_smul_right,
        B_symm hQsymm wZ e, he_iso, mul_zero]
      ring
    have hαRaw_ne : αRaw ≠ 0 := by
      intro h0
      apply hqBz
      have h1 : ((D : ℝ) * (D : ℝ)) • nullPhi Q eR wR = 0 := by
        rw [← hαRaw_real, h0]
        ext i; simp
      have hD2 : (D : ℝ) * (D : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hD_real_pos) (ne_of_gt hD_real_pos)
      have h2 : nullPhi Q eR wR = 0 := (smul_eq_zero.mp h1).resolve_left hD2
      change B Q (nullPhi Q eR wR) z₀ = 0
      rw [h2, B_zero_left]
    obtain ⟨α, g, hg_pos, hαRaw_eq, hα_ne, hα_iso, hα_prim⟩ :=
      exists_primitive_of_ne_zero αRaw hαRaw_ne hαRaw_iso
    let vq := nullPhi Q eR wR
    let x2 := projPerp Q z₀ x₀ vq
    let y1 := projPerp Q z₀ y₀ vq
    let y2 := gsScale Q x2 y1
    have hvq_z₀ : B Q vq z₀ ≠ 0 := hqBz
    have hvq_x2 : B Q vq x2 = 0 := by
      simp only [x2, projPerp, B_sub_right, B_smul_right]
      field_simp [hvq_z₀]
      ring
    have hvq_y1 : B Q vq y1 = 0 := by
      simp only [y1, projPerp, B_sub_right, B_smul_right]
      field_simp [hvq_z₀]
      ring
    have hvq_y2 : B Q vq y2 = 0 := gsScale_orth_left Q hvq_x2 hvq_y1
    have hα_rel : (g : ℝ) • (fun i => (α i : ℝ)) = ((D : ℝ) * (D : ℝ)) • vq := by
      rw [← hαRaw_real]
      ext i
      have := congr_fun hαRaw_eq i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      exact_mod_cast this.symm
    have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    have hα_x2 : B Q (fun i => (α i : ℝ)) x2 = 0 := by
      have h1 : B Q ((g : ℝ) • (fun i => (α i : ℝ))) x2 = 0 := by
        rw [hα_rel, B_smul_left, hvq_x2, mul_zero]
      rw [B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    have hα_y2 : B Q (fun i => (α i : ℝ)) y2 = 0 := by
      have h1 : B Q ((g : ℝ) • (fun i => (α i : ℝ))) y2 = 0 := by
        rw [hα_rel, B_smul_left, hvq_y2, mul_zero]
      rw [B_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left hgR_ne
    exact ⟨x2, y2, α, hqU, gsScale_norm_eq Q hqBx hqBy', gsScale_orth Q (ne_of_gt hqBx), hqBx,
      hα_ne, hα_iso, hα_x2, hα_y2, hα_prim⟩

/-! Part 5: Baire category generic perturbation inside alpha^perp -/

private lemma exists_orth_sep {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQnd : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    {α β : Fin n → ℤ} (hα_ne : α ≠ 0)
    (hnot : ¬ ∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) :
    ∃ h : Fin n → ℝ, B Q (fun i => (α i : ℝ)) h = 0 ∧ B Q (fun i => (β i : ℝ)) h ≠ 0 := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  let βR : Fin n → ℝ := fun i => (β i : ℝ)
  have hαR_ne : αR ≠ 0 := by
    intro h0
    apply hα_ne
    ext i
    have := congr_fun h0 i
    exact Int.cast_eq_zero.mp this
  have hex_v0 : ∃ v₀ : Fin n → ℝ, B Q αR v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hαR_ne (hQnd αR hall)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  by_contra hno
  push Not at hno
  apply hnot
  let r : ℝ := B Q βR v₀ / B Q αR v₀
  refine ⟨r, ?_⟩
  have hdiff : βR - r • αR = 0 := by
    refine hQnd _ fun w => ?_
    let h : Fin n → ℝ := w - (B Q αR w / B Q αR v₀) • v₀
    have hh_α : B Q αR h = 0 := by
      simp only [h, B_sub_right, B_smul_right]
      field_simp [hv₀]
      ring
    have hh_β : B Q βR h = 0 := hno h hh_α
    simp only [h, B_sub_right, B_smul_right] at hh_β
    simp only [B_sub_left, B_smul_left, r]
    have : B Q βR w = B Q αR w / B Q αR v₀ * B Q βR v₀ := sub_eq_zero.mp hh_β
    rw [this]
    field_simp [hv₀]
    ring
  exact sub_eq_zero.mp hdiff

lemma baire_generic_in_perp {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQnd : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    {U : Set (Fin n → ℂ)} (hUopen : IsOpen U)
    {x₂ y₂ : Fin n → ℝ} {α : Fin n → ℤ}
    (hmemU : mkComplex x₂ y₂ ∈ U)
    (hxy_eq : B Q x₂ x₂ = B Q y₂ y₂) (hxy_orth : B Q x₂ y₂ = 0) (hx₂_pos : 0 < B Q x₂ x₂)
    (hα_ne : α ≠ 0) (hα_iso : B Q α α = 0)
    (hα_x : B Q (fun i => (α i : ℝ)) x₂ = 0) (hα_y : B Q (fun i => (α i : ℝ)) y₂ = 0)
    (hα_prim : ∀ β : Fin n → ℤ,
      (∃ r : ℝ, (fun i => (β i : ℝ)) = r • (fun i => (α i : ℝ))) → ∃ k : ℤ, β = k • α) :
    ∃ η ∈ U, (B Q η η = 0 ∧ 0 < (B Q η (star η)).re) ∧
      ∃ α' : Fin n → ℤ, α' ≠ 0 ∧ B Q α' α' = 0 ∧
        ∀ β : Fin n → ℤ, B Q (fun i => (β i : ℂ)) η = 0 ↔ ∃ k : ℤ, β = k • α' := by
  let αR : Fin n → ℝ := fun i => (α i : ℝ)
  let Wset : Set (Fin n → ℝ) := { u | B Q αR u = 0 }
  have hW_closed : IsClosed Wset :=
    isClosed_eq ((continuous_B_real Q).comp (continuous_const.prodMk continuous_id)) continuous_const
  let _ : CompleteSpace Wset := hW_closed.completeSpace_coe
  let z0 : Wset := ⟨0, B_zero_right Q αR⟩
  let shift (p : Wset × Wset) : (Fin n → ℝ) × (Fin n → ℝ) := (x₂ + p.1.1, y₂ + p.2.1)
  have hshift0 : shift (z0, z0) = (x₂, y₂) := by simp [shift, z0]
  have hcont_shift : Continuous shift :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_snd))
  have hy₂_pos : 0 < B Q y₂ y₂ := by linarith
  have hgsO0 : gsOrth Q x₂ y₂ = y₂ := by simp [gsOrth, hxy_orth]
  have hgsS0 : gsScale Q x₂ y₂ = y₂ := by
    simp [gsScale, hgsO0, hxy_eq, div_self (ne_of_gt hy₂_pos)]
  have hgsC0 : gsComplex Q x₂ y₂ = mkComplex x₂ y₂ := by simp [gsComplex, hgsS0]
  have hcont_G : ContinuousAt (fun p : Wset × Wset => gsComplex Q (shift p).1 (shift p).2) (z0, z0) := by
    have h1 : ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q q.1 q.2)
        (shift (z0, z0)) := by
      rw [hshift0]
      exact continuousAt_gsComplex Q (ne_of_gt hx₂_pos) (by rw [hgsO0]; exact ne_of_gt hy₂_pos)
    exact continuousAt_comp' (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsComplex Q q.1 q.2)
      h1 hcont_shift.continuousAt
  have hcont_BX : Continuous (fun p : Wset × Wset => B Q (shift p).1 (shift p).1) :=
    (continuous_B_real Q).comp ((continuous_fst.comp hcont_shift).prodMk (continuous_fst.comp hcont_shift))
  have hcont_O : ContinuousAt (fun p : Wset × Wset => gsOrth Q (shift p).1 (shift p).2) (z0, z0) := by
    have hO : ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q q.1 q.2)
        (shift (z0, z0)) := by
      rw [hshift0]
      exact continuousAt_gsOrth Q (ne_of_gt hx₂_pos) (y := y₂)
    exact continuousAt_comp' (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => gsOrth Q q.1 q.2)
      hO hcont_shift.continuousAt
  have hcont_BY' : ContinuousAt (fun p : Wset × Wset =>
      B Q (gsOrth Q (shift p).1 (shift p).2) (gsOrth Q (shift p).1 (shift p).2)) (z0, z0) :=
    continuousAt_B_real Q hcont_O hcont_O
  have hev0 : ∀ᶠ p in 𝓝 (z0, z0),
      gsComplex Q (shift p).1 (shift p).2 ∈ U ∧
      0 < B Q (shift p).1 (shift p).1 ∧
      0 < B Q (gsOrth Q (shift p).1 (shift p).2) (gsOrth Q (shift p).1 (shift p).2) := by
    have h1 : gsComplex Q (shift (z0, z0)).1 (shift (z0, z0)).2 ∈ U := by
      rw [hshift0, hgsC0]; exact hmemU
    have h2 : 0 < B Q (shift (z0, z0)).1 (shift (z0, z0)).1 := by rw [hshift0]; exact hx₂_pos
    have h3 : 0 < B Q (gsOrth Q (shift (z0, z0)).1 (shift (z0, z0)).2)
        (gsOrth Q (shift (z0, z0)).1 (shift (z0, z0)).2) := by
      rw [hshift0, hgsO0]; exact hy₂_pos
    exact (hcont_G.eventually (hUopen.mem_nhds h1)).and
      ((hcont_BX.continuousAt.eventually (Ioi_mem_nhds h2)).and
        (hcont_BY'.eventually (Ioi_mem_nhds h3)))
  obtain ⟨V₀, hV₀_sub, hV₀_open, hz0V₀⟩ := mem_nhds_iff.mp hev0
  let Bad := { β : Fin n → ℤ // ¬ ∃ k : ℤ, β = k • α }
  let O (b : Bad) : Set (Wset × Wset) := { p | B Q (fun i => (b.1 i : ℝ)) (shift p).1 ≠ 0 }
  have hO_open : ∀ b : Bad, IsOpen (O b) := fun b =>
    isOpen_ne.preimage ((continuous_B_real Q).comp
      (continuous_const.prodMk (continuous_fst.comp hcont_shift)))
  have hO_dense : ∀ b : Bad, Dense (O b) := by
    intro b
    have hnotR : ¬ ∃ r : ℝ, (fun i => (b.1 i : ℝ)) = r • αR := fun hr => b.2 (hα_prim b.1 hr)
    obtain ⟨h, hh_α, hh_β⟩ := exists_orth_sep hQnd hα_ne hnotR
    rw [Metric.dense_iff]
    intro p ε hε
    by_cases hp : p ∈ O b
    · exact ⟨p, Metric.mem_ball_self hε, hp⟩
    · have hp0 : B Q (fun i => (b.1 i : ℝ)) (shift p).1 = 0 := not_not.mp hp
      let t : ℝ := ε / (2 * (‖h‖ + 1))
      have ht_pos : 0 < t := div_pos hε (by positivity)
      have ht_norm : ‖t • h‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have h1 : ‖h‖ < ‖h‖ + 1 := lt_add_one ‖h‖
        have hden : 0 < 2 * (‖h‖ + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
      let u' : Wset := ⟨p.1.1 + t • h, by
        change B Q αR (p.1.1 + t • h) = 0
        rw [B_add_right, B_smul_right, p.1.2, hh_α, mul_zero, add_zero]⟩
      refine ⟨(u', p.2), ?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        change dist (p.1.1 + t • h) p.1.1 < ε
        simpa [dist_eq_norm] using ht_norm
      · change B Q (fun i => (b.1 i : ℝ)) (x₂ + (p.1.1 + t • h)) ≠ 0
        have heq : x₂ + (p.1.1 + t • h) = (shift p).1 + t • h := by simp [shift, add_assoc]
        rw [heq, B_add_right, B_smul_right, hp0, zero_add]
        exact mul_ne_zero (ne_of_gt ht_pos) hh_β
  have hdense_inter : Dense (⋂ b : Bad, O b) := dense_iInter_of_isOpen hO_open hO_dense
  obtain ⟨p, hpV₀, hpO⟩ := hdense_inter.inter_open_nonempty V₀ hV₀_open ⟨(z0, z0), hz0V₀⟩
  rcases hV₀_sub hpV₀ with ⟨hpU, hpBX, hpBY'⟩
  have hα_X : B Q αR (shift p).1 = 0 := by
    change B Q αR (x₂ + p.1.1) = 0
    rw [B_add_right, p.1.2, add_zero]
    exact hα_x
  have hα_Y0 : B Q αR (shift p).2 = 0 := by
    change B Q αR (y₂ + p.2.1) = 0
    rw [B_add_right, p.2.2, add_zero]
    exact hα_y
  have hα_Y : B Q αR (gsScale Q (shift p).1 (shift p).2) = 0 := gsScale_orth_left Q hα_X hα_Y0
  refine ⟨gsComplex Q (shift p).1 (shift p).2, hpU,
    (per_mkComplex_iff hQsymm (shift p).1 (gsScale Q (shift p).1 (shift p).2)).mpr
      ⟨gsScale_norm_eq Q hpBX hpBY', gsScale_orth Q (ne_of_gt hpBX), hpBX⟩,
    α, hα_ne, hα_iso, fun β => ?_⟩
  constructor
  · intro hβ0
    by_contra hnot
    have hmem : p ∈ O ⟨β, hnot⟩ := Set.mem_iInter.mp hpO ⟨β, hnot⟩
    have hre : B Q (fun i => (β i : ℝ)) (shift p).1 = 0 := by
      have h1 := (B_real_mkComplex_eq_zero_iff Q (fun i => (β i : ℝ))
        (shift p).1 (gsScale Q (shift p).1 (shift p).2)).mp
      have hcast : (fun i => ((β i : ℝ) : ℂ)) = (fun i => (β i : ℂ)) := by ext i; simp
      rw [hcast] at h1
      exact (h1 hβ0).1
    exact hmem hre
  · rintro ⟨k, rfl⟩
    have hcast : (fun i => (((k • α) i : ℤ) : ℂ)) = (k : ℂ) • (fun i => (α i : ℂ)) := by
      ext i; simp
    rw [hcast, B_smul_left]
    have hα0 : B Q (fun i => (α i : ℂ)) (gsComplex Q (shift p).1 (shift p).2) = 0 := by
      have h1 := (B_real_mkComplex_eq_zero_iff Q αR (shift p).1
        (gsScale Q (shift p).1 (shift p).2)).mpr ⟨hα_X, hα_Y⟩
      have hcast' : (fun i => (αR i : ℂ)) = (fun i => (α i : ℂ)) := by ext i; simp [αR]
      rwa [hcast'] at h1
    rw [hα0, mul_zero]


private lemma rank1_isotropic_period_density
    {n : ℕ} {Q : Fin n → Fin n → ℤ}
    (hQsymm : ∀ i j, Q i j = Q j i)
    (hQnd : ∀ v : Fin n → ℝ, (∀ w, B Q v w = 0) → v = 0)
    (hQpos : ∃ p : Fin 3 → Fin n → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < B Q (∑ k, c k • p k) (∑ k, c k • p k))
    (hQiso : ∃ e : Fin n → ℤ, e ≠ 0 ∧ B Q e e = 0)
    {U : Set (Fin n → ℂ)} (hUopen : IsOpen U)
    (hUne : ∃ η ∈ U, B Q η η = 0 ∧ 0 < (B Q η (star η)).re) :
    ∃ η ∈ U, (B Q η η = 0 ∧ 0 < (B Q η (star η)).re) ∧
      ∃ α : Fin n → ℤ, α ≠ 0 ∧ B Q α α = 0 ∧
        ∀ β : Fin n → ℤ, B Q (fun i => (β i : ℂ)) η = 0 ↔ ∃ k : ℤ, β = k • α := by
  rcases hUne with ⟨η₀, hη₀U, hη₀Per⟩
  obtain ⟨x₂, y₂, α, hmemU, hxy_eq, hxy_orth, hx₂_pos, hα_ne, hα_iso, hα_x, hα_y, hα_prim⟩ :=
    exists_nearby_period_with_primitive_iso hQsymm hQpos hQiso hUopen hη₀U hη₀Per
  exact baire_generic_in_perp hQsymm hQnd hUopen hmemU hxy_eq hxy_orth hx₂_pos
    hα_ne hα_iso hα_x hα_y hα_prim

/-! ### Part 2: Wedge products, Leibniz rule, and global curvature forms -/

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

/-! ### Part 3: Integer powers and finite products of unitary S^1-bundles -/

private lemma s1_pow_nat_conn {O : Set C2} (hO : IsOpen O)
    {q : C2 → ℂ} {L : C2 → C2 →L[ℝ] ℝ}
    (hq_sm : ContDiffOn ℝ ∞ q O) (hq_norm : ∀ z ∈ O, ‖q z‖ = 1)
    (hq_conn : ∀ z ∈ O, ∀ w, fderiv ℝ q z w = -(Complex.I / 2) * q z * ((L z w : ℝ) : ℂ))
    (k : ℕ) :
    ContDiffOn ℝ ∞ (fun z => q z ^ k) O ∧
    (∀ z ∈ O, ‖q z ^ k‖ = 1) ∧
    ∀ z ∈ O, ∀ w, fderiv ℝ (fun u => q u ^ k) z w =
      -(Complex.I / 2) * (q z ^ k) * (((k : ℝ) * L z w : ℝ) : ℂ) := by
  refine ⟨hq_sm.pow k, fun z hz => by rw [norm_pow, hq_norm z hz, one_pow], ?_⟩
  induction k with
  | zero =>
    intro z _ w
    have hconst : (fun u : C2 => q u ^ 0) = fun _ => (1 : ℂ) := by funext u; simp
    rw [hconst]
    simp
  | succ k ih =>
    intro z hz w
    have hq_d : DifferentiableAt ℝ q z :=
      (hq_sm.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hqk_d : DifferentiableAt ℝ (fun u => q u ^ k) z :=
      ((hq_sm.pow k).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hmul : HasFDerivAt (fun u => q u ^ k * q u)
        ((q z ^ k) • fderiv ℝ q z + (q z) • fderiv ℝ (fun u => q u ^ k) z) z :=
      hqk_d.hasFDerivAt.mul hq_d.hasFDerivAt
    have heq : (fun u => q u ^ (k + 1)) = fun u => q u ^ k * q u := by
      funext u; rw [pow_succ]
    rw [heq, hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hq_conn z hz w, ih z hz w, pow_succ]
    push_cast
    ring

private lemma s1_zpow_conn {O : Set C2} (hO : IsOpen O)
    {q : C2 → ℂ} {L : C2 → C2 →L[ℝ] ℝ}
    (hq_sm : ContDiffOn ℝ ∞ q O) (hq_norm : ∀ z ∈ O, ‖q z‖ = 1)
    (hq_conn : ∀ z ∈ O, ∀ w, fderiv ℝ q z w = -(Complex.I / 2) * q z * ((L z w : ℝ) : ℂ))
    (k : ℤ) :
    ContDiffOn ℝ ∞ (fun z => q z ^ k) O ∧
    (∀ z ∈ O, ‖q z ^ k‖ = 1) ∧
    ∀ z ∈ O, ∀ w, fderiv ℝ (fun u => q u ^ k) z w =
      -(Complex.I / 2) * (q z ^ k) * (((k : ℝ) * L z w : ℝ) : ℂ) := by
  cases k with
  | ofNat m =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      s1_pow_nat_conn hO hq_sm hq_norm hq_conn m
  | negSucc m =>
    have hm := s1_pow_nat_conn hO hq_sm hq_norm hq_conn (m + 1)
    have hne : ∀ z ∈ O, q z ^ (m + 1) ≠ 0 := fun z hz h0 => by
      have := hm.2.1 z hz; rw [h0, norm_zero] at this; norm_num at this
    have heq : (fun u => q u ^ Int.negSucc m) = fun u => (q u ^ (m + 1))⁻¹ := by
      funext u; rw [zpow_negSucc]
    rw [heq]
    refine ⟨hm.1.inv hne, fun z hz => by rw [zpow_negSucc, norm_inv, hm.2.1 z hz, inv_one], ?_⟩
    intro z hz w
    have hfm_d : DifferentiableAt ℝ (fun u => q u ^ (m + 1)) z :=
      (hm.1.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hinv : HasFDerivAt (fun u => (q u ^ (m + 1))⁻¹)
        ((-((q z ^ (m + 1)) ^ 2)⁻¹) • fderiv ℝ (fun u => q u ^ (m + 1)) z) z := by
      have hi := ((hasDerivAt_inv (hne z hz)).hasFDerivAt.restrictScalars ℝ).comp z hfm_d.hasFDerivAt
      exact hi.congr_fderiv (by ext x; simp [mul_comm])
    rw [hinv.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [hm.2.2 z hz w, zpow_negSucc]
    have hne_z : q z ^ (m + 1) ≠ 0 := hne z hz
    have hint : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by
      simp [Int.cast_negSucc]
    rw [hint]
    push_cast
    field_simp [hne_z]

private lemma s1_prod_conn {ι : Type*} {O : Set C2} (hO : IsOpen O)
    (s : Finset ι) {q : ι → C2 → ℂ} {L : ι → C2 → C2 →L[ℝ] ℝ}
    (hq_sm : ∀ i ∈ s, ContDiffOn ℝ ∞ (q i) O)
    (hq_norm : ∀ i ∈ s, ∀ z ∈ O, ‖q i z‖ = 1)
    (hq_conn : ∀ i ∈ s, ∀ z ∈ O, ∀ w,
      fderiv ℝ (q i) z w = -(Complex.I / 2) * q i z * ((L i z w : ℝ) : ℂ)) :
    ContDiffOn ℝ ∞ (fun z => ∏ i ∈ s, q i z) O ∧
    (∀ z ∈ O, ‖∏ i ∈ s, q i z‖ = 1) ∧
    ∀ z ∈ O, ∀ w, fderiv ℝ (fun u => ∏ i ∈ s, q i u) z w =
      -(Complex.I / 2) * (∏ i ∈ s, q i z) * ((∑ i ∈ s, L i z w : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffOn_const, fun z _ => by simp, fun z _ w => ?_⟩
    simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hq_sm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hq_norm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hq_conn i (Finset.mem_insert_of_mem hi))
    have ha_sm := hq_sm a (Finset.mem_insert_self a s)
    have ha_norm := hq_norm a (Finset.mem_insert_self a s)
    have ha_conn := hq_conn a (Finset.mem_insert_self a s)
    have heq : (fun u => ∏ i ∈ insert a s, q i u) = fun u => q a u * ∏ i ∈ s, q i u := by
      funext u; exact Finset.prod_insert ha
    rw [heq]
    refine ⟨ha_sm.mul ih'.1, fun z hz => by
      rw [Finset.prod_insert ha, norm_mul, ha_norm z hz, ih'.2.1 z hz, one_mul], ?_⟩
    intro z hz w
    have hd1 : DifferentiableAt ℝ (q a) z := (ha_sm.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun u => ∏ i ∈ s, q i u) z :=
      (ih'.1.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hmul : HasFDerivAt (fun u => q a u * ∏ i ∈ s, q i u)
        ((q a z) • fderiv ℝ (fun u => ∏ i ∈ s, q i u) z +
         (∏ i ∈ s, q i z) • fderiv ℝ (q a) z) z :=
      hd1.hasFDerivAt.mul hd2.hasFDerivAt
    rw [hmul.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [ha_conn z hz w, ih'.2.2 z hz w, Finset.sum_insert ha, Finset.prod_insert ha]
    push_cast
    ring

/-! ### Part 4: Postcomposition, real/imaginary form splitting, and closure of holomorphic 2-forms -/

private def postCompCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F) :
    (C2 [⋀^Fin k]→L[ℝ] E) →L[ℝ] (C2 [⋀^Fin k]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun η => L.compContinuousAlternatingMap η
      map_add' := fun η₁ η₂ => by ext v; simp
      map_smul' := fun r η => by ext v; simp }
    ‖L‖
    (fun η => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖L (η v)‖ ≤ ‖L‖ * ‖η‖ * ∏ i, ‖v i‖
      calc ‖L (η v)‖ ≤ ‖L‖ * ‖η v‖ := L.le_opNorm (η v)
        _ ≤ ‖L‖ * (‖η‖ * ∏ i, ‖v i‖) := mul_le_mul_of_nonneg_left (η.le_opNorm v) (norm_nonneg L)
        _ = ‖L‖ * ‖η‖ * ∏ i, ‖v i‖ := by ring)

private lemma postCompCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F)
    (η : C2 [⋀^Fin k]→L[ℝ] E) (v : Fin k → C2) :
    postCompCLM L η v = L (η v) := rfl

private lemma postCompCLM_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F)
    (η : C2 [⋀^Fin k]→L[ℝ] E) (M : C2 →L[ℝ] C2) :
    (postCompCLM L η).compContinuousLinearMap M = postCompCLM L (η.compContinuousLinearMap M) := by
  ext v; rfl

private lemma extDerivWithin_postCompCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (L : E →L[ℝ] F)
    {U : Set C2} (hU : IsOpen U) {η : C2 → C2 [⋀^Fin k]→L[ℝ] E}
    (hη : ContDiffOn ℝ ∞ η U) {z : C2} (hz : z ∈ U) (v : Fin (k + 1) → C2) :
    extDerivWithin (fun w => postCompCLM L (η w)) U z v = L (extDerivWithin η U z v) := by
  have hd : DifferentiableAt ℝ η z := (hη.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun w => postCompCLM L (η w)) z :=
    (postCompCLM L).differentiableAt.comp z hd
  have h1 := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hd'.differentiableWithinAt v
  have h2 := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hd.differentiableWithinAt v
  rw [h1, h2, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz]
  congr 1
  have happ : DifferentiableAt ℝ (fun w => η w (i.removeNth v)) z :=
    (ContinuousAlternatingMap.apply ℝ C2 E (i.removeNth v)).differentiableAt.comp z hd
  have hcomp : HasFDerivAt (fun w => L (η w (i.removeNth v)))
      (L.comp (fderiv ℝ (fun w => η w (i.removeNth v)) z)) z :=
    L.hasFDerivAt.comp z happ.hasFDerivAt
  have hfeq : (fun x => (postCompCLM L (η x)) (i.removeNth v)) =
      fun x => L (η x (i.removeNth v)) := rfl
  rw [hfeq, hcomp.fderiv]
  rfl

private lemma extDerivWithin_finset_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {U : Set C2} (hU : IsOpen U) (s : Finset ι)
    {f : ι → C2 → C2 [⋀^Fin k]→L[ℝ] E}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) U) {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => ∑ i ∈ s, f i w) U z = ∑ i ∈ s, extDerivWithin (f i) U z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext v
    simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_insert ha
    have hfa : DifferentiableWithinAt ℝ (f a) U z :=
      ((hf a (Finset.mem_insert_self a s)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hfs_sm : ContDiffOn ℝ ∞ (fun w => ∑ i ∈ s, f i w) U :=
      ContDiffOn.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfs : DifferentiableWithinAt ℝ (fun w => ∑ i ∈ s, f i w) U z :=
      (hfs_sm.contDiffWithinAt hz).differentiableWithinAt (by simp)
    rw [heq, extDerivWithin_fun_add (hU.uniqueDiffWithinAt hz) hfa hfs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private def toRealAlt2 (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) : C2 [⋀^Fin 2]→L[ℝ] ℂ :=
  { toContinuousMultilinearMap :=
      { toFun := fun v => σ v
        map_update_add' := by
          intro _ m i x y
          exact σ.toContinuousMultilinearMap.map_update_add m i x y
        map_update_smul' := by
          intro _ m i r x
          have hsm : r • x = (r : ℂ) • x := by
            ext k; simp [Complex.real_smul]
          rw [hsm]
          simpa [Complex.real_smul] using
            σ.toContinuousMultilinearMap.map_update_smul m i (r : ℂ) x
        cont := σ.toContinuousMultilinearMap.cont }
    map_eq_zero_of_eq' := fun v _ _ h hij => σ.map_eq_zero_of_eq v h hij }

private def toRealAlt2CLM : (C2 [⋀^Fin 2]→L[ℂ] ℂ) →L[ℝ] (C2 [⋀^Fin 2]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := toRealAlt2
      map_add' := fun σ₁ σ₂ => by ext v; rfl
      map_smul' := fun r σ => by
        ext v
        change (r • σ) v = (r : ℝ) • σ v
        simp }
    1
    (fun σ => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖σ v‖ ≤ 1 * ‖σ‖ * ∏ i, ‖v i‖
      simpa [one_mul] using σ.le_opNorm v)

private lemma hol2Form_apply (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) (u v : C2) :
    σ ![u, v] = (u 0 * v 1 - u 1 * v 0) * σ ![frame4 0, frame4 2] := by
  have hu : u = u 0 • frame4 0 + u 1 • frame4 2 := by
    ext k; fin_cases k <;> simp [frame4]
  have hv : v = v 0 • frame4 0 + v 1 • frame4 2 := by
    ext k; fin_cases k <;> simp [frame4]
  have hadd0 : ∀ x y z : C2, σ ![x + y, z] = σ ![x, z] + σ ![y, z] := fun x y z => by
    have h := σ.toContinuousMultilinearMap.map_update_add ![x, z] 0 x y
    have u0 : Function.update ![x, z] 0 (x + y) = ![x + y, z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, z] 0 x = ![x, z] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, z] 0 y = ![y, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at h; exact h
  have hadd1 : ∀ x y z : C2, σ ![x, y + z] = σ ![x, y] + σ ![x, z] := fun x y z => by
    have h := σ.toContinuousMultilinearMap.map_update_add ![x, y] 1 y z
    have u0 : Function.update ![x, y] 1 (y + z) = ![x, y + z] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    have u2 : Function.update ![x, y] 1 z = ![x, z] := by ext k; fin_cases k <;> simp
    rw [u0, u1, u2] at h; exact h
  have hsmul0 : ∀ (c : ℂ) (x y : C2), σ ![c • x, y] = c * σ ![x, y] := fun c x y => by
    have h := σ.toContinuousMultilinearMap.map_update_smul ![x, y] 0 c x
    have u0 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 0 x = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at h; simpa using h
  have hsmul1 : ∀ (c : ℂ) (x y : C2), σ ![x, c • y] = c * σ ![x, y] := fun c x y => by
    have h := σ.toContinuousMultilinearMap.map_update_smul ![x, y] 1 c y
    have u0 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := by ext k; fin_cases k <;> simp
    have u1 : Function.update ![x, y] 1 y = ![x, y] := by ext k; fin_cases k <;> simp
    rw [u0, u1] at h; simpa using h
  have hself : ∀ x : C2, σ ![x, x] = 0 := fun x =>
    σ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have hswap : ∀ x y : C2, σ ![x, y] = - σ ![y, x] := fun x y => by
    have h := σ.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    have h1 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext k; fin_cases k <;> rfl
    rw [h1] at h; change σ ![y, x] = - σ ![x, y] at h; rw [h, neg_neg]
  conv_lhs => rw [hu, hv]
  rw [hadd0, hadd1, hadd1, hsmul0, hsmul0, hsmul0, hsmul0,
    hsmul1, hsmul1, hsmul1, hsmul1, hself, hself, hswap (frame4 2) (frame4 0)]
  ring

private lemma hol2Form_closed {U : Set C2} (hU : IsOpen U)
    {s : C2 → C2 [⋀^Fin 2]→L[ℂ] ℂ} (hs : AnalyticOnNhd ℂ s U)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => toRealAlt2 (s w)) U z = 0 := by
  have hs_dC : DifferentiableAt ℂ s z := (hs z hz).differentiableAt
  have hs_dR : DifferentiableAt ℝ (fun w => toRealAlt2 (s w)) z :=
    toRealAlt2CLM.differentiableAt.comp z (hs_dC.restrictScalars ℝ)
  let f : C2 → ℂ := fun w => s w ![frame4 0, frame4 2]
  have hf_dC : DifferentiableAt ℂ f z :=
    (ContinuousAlternatingMap.apply ℂ C2 ℂ ![frame4 0, frame4 2]).differentiableAt.comp z hs_dC
  have hfd_eval : ∀ (u v w : C2),
      fderiv ℝ (fun x => toRealAlt2 (s x) ![v, w]) z u =
        (v 0 * w 1 - v 1 * w 0) *
          (u 0 * fderiv ℂ f z (frame4 0) + u 1 * fderiv ℂ f z (frame4 2)) := by
    intro u v w
    have heq : (fun x => toRealAlt2 (s x) ![v, w]) = fun x => (v 0 * w 1 - v 1 * w 0) * f x := by
      funext x; exact hol2Form_apply (s x) v w
    rw [heq]
    have hhas : HasFDerivAt (fun x => (v 0 * w 1 - v 1 * w 0) * f x)
        (((v 0 * w 1 - v 1 * w 0) • fderiv ℂ f z).restrictScalars ℝ) z :=
      (hf_dC.hasFDerivAt.const_mul (v 0 * w 1 - v 1 * w 0)).restrictScalars ℝ
    rw [hhas.fderiv]
    have hu : u = u 0 • frame4 0 + u 1 • frame4 2 := by
      ext k; fin_cases k <;> simp [frame4]
    change (v 0 * w 1 - v 1 * w 0) * fderiv ℂ f z u = _
    conv_lhs => rw [hu]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ext v
  rw [extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hs_dR.differentiableWithinAt v,
    Fin.sum_univ_three]
  have r0 : (0 : Fin 3).removeNth v = ![v 1, v 2] := by ext k; fin_cases k <;> rfl
  have r1 : (1 : Fin 3).removeNth v = ![v 0, v 2] := by ext k; fin_cases k <;> rfl
  have r2 : (2 : Fin 3).removeNth v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [r0, r1, r2, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz,
    fderivWithin_of_isOpen hU hz]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
    one_smul, neg_smul]
  rw [hfd_eval (v 0) (v 1) (v 2), hfd_eval (v 1) (v 0) (v 2), hfd_eval (v 2) (v 0) (v 1)]
  change _ = (0 : ℂ)
  ring

private lemma wedge22Val_hol2Form (t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ) :
    ((wedge22Val t (postCompCLM Complex.reCLM (toRealAlt2 σ)) frame4 : ℝ) : ℂ) +
      Complex.I * ((wedge22Val t (postCompCLM Complex.imCLM (toRealAlt2 σ)) frame4 : ℝ) : ℂ) =
    (((t ![frame4 0, frame4 2] - t ![frame4 1, frame4 3] : ℝ) : ℂ) +
      Complex.I * ((t ![frame4 0, frame4 3] + t ![frame4 1, frame4 2] : ℝ) : ℂ)) *
      σ ![frame4 0, frame4 2] := by
  have h01 : σ ![frame4 0, frame4 1] = 0 := by
    rw [hol2Form_apply]; simp [frame4]
  have h23 : σ ![frame4 2, frame4 3] = 0 := by
    rw [hol2Form_apply]; simp [frame4]
  have h03 : σ ![frame4 0, frame4 3] = Complex.I * σ ![frame4 0, frame4 2] := by
    rw [hol2Form_apply]; simp [frame4]
  have h12 : σ ![frame4 1, frame4 2] = Complex.I * σ ![frame4 0, frame4 2] := by
    rw [hol2Form_apply]; simp [frame4]
  have h13 : σ ![frame4 1, frame4 3] = - σ ![frame4 0, frame4 2] := by
    rw [hol2Form_apply]; simp [frame4]
  unfold wedge22Val
  simp only [postCompCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  change (((t ![frame4 0, frame4 1] * (σ ![frame4 2, frame4 3]).re -
      t ![frame4 0, frame4 2] * (σ ![frame4 1, frame4 3]).re +
      t ![frame4 0, frame4 3] * (σ ![frame4 1, frame4 2]).re +
      t ![frame4 1, frame4 2] * (σ ![frame4 0, frame4 3]).re -
      t ![frame4 1, frame4 3] * (σ ![frame4 0, frame4 2]).re +
      t ![frame4 2, frame4 3] * (σ ![frame4 0, frame4 1]).re : ℝ) : ℂ) +
    Complex.I * ((t ![frame4 0, frame4 1] * (σ ![frame4 2, frame4 3]).im -
      t ![frame4 0, frame4 2] * (σ ![frame4 1, frame4 3]).im +
      t ![frame4 0, frame4 3] * (σ ![frame4 1, frame4 2]).im +
      t ![frame4 1, frame4 2] * (σ ![frame4 0, frame4 3]).im -
      t ![frame4 1, frame4 3] * (σ ![frame4 0, frame4 2]).im +
      t ![frame4 2, frame4 3] * (σ ![frame4 0, frame4 1]).im : ℝ) : ℂ)) = _
  rw [h01, h23, h03, h12, h13]
  apply Complex.ext <;> simp <;> ring

private lemma wedge22Val_sum_left {ι : Type*} (s : Finset ι) (f : ι → C2 [⋀^Fin 2]→L[ℝ] ℝ)
    (t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val (∑ i ∈ s, f i) t v = ∑ i ∈ s, wedge22Val (f i) t v := by
  induction s using Finset.induction_on with
  | empty => simp [wedge22Val]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, wedge22Val_add_left, ih, Finset.sum_insert ha]

private lemma wedge22Val_sum_right {ι : Type*} (s : Finset ι) (t : C2 [⋀^Fin 2]→L[ℝ] ℝ)
    (f : ι → C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val t (∑ i ∈ s, f i) v = ∑ i ∈ s, wedge22Val t (f i) v := by
  rw [wedge22Val_symm, wedge22Val_sum_left]
  exact Finset.sum_congr rfl fun i _ => wedge22Val_symm _ _ _

private lemma wedge22Val_smul_left (r : ℝ) (s t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) :
    wedge22Val (r • s) t v = r * wedge22Val s t v := by
  rw [wedge22Val_symm, wedge22Val_smul_right, wedge22Val_symm]

private lemma contDiffOn_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set C2} (r : ℝ) {f : C2 → E} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun w => r • f w) U :=
  (contDiffOn_const (c := r)).smul hf

private lemma stokes_scalar_eq_zero {Y : M2} (hYne : Nonempty Y.carrier)
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ y ∈ (e y).source ∧
      ∃ z r, 0 < r ∧ (e y).target = Metric.ball z r)
    {vol : Y.carrier → C2 → C2 [⋀^Fin 4]→L[ℝ] ℝ}
    (hvol_F : (∀ a, ContDiffOn ℝ ∞ (vol a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (vol b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = vol a z)
    (hvol_pos : ∀ a, ∀ z ∈ (e a).target, 0 < vol a z frame4)
    {ψ : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ}
    (hψ_F : (∀ a, ContDiffOn ℝ ∞ (ψ a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (ψ b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = ψ a z)
    {c : ℝ}
    (heq : ∀ a, ∀ z ∈ (e a).target, extDerivWithin (ψ a) (e a).target z frame4 = c * vol a z frame4)
    (h2 : H2) : c = 0 := by
  by_contra hc
  unfold H2 at h2
  dsimp only at h2
  refine h2 Y hYne e vol (fun a w => c⁻¹ • ψ a w) he hvol_F hvol_pos ?_ ?_
  · refine ⟨fun a => contDiffOn_const_smul c⁻¹ (hψ_F.1 a), fun a b z hz => ?_⟩
    ext v
    have h1 := congr_arg (fun (η : C2 [⋀^Fin 3]→L[ℝ] ℝ) => η v) (hψ_F.2 a b z hz)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
  · intro a z hz
    rw [extDerivWithin_fun_smul c⁻¹ (ψ a) ((e a).open_target.uniqueDiffWithinAt hz)]
    change c⁻¹ * extDerivWithin (ψ a) (e a).target z frame4 = vol a z frame4
    rw [heq a z hz, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private lemma pair_linear_comb {Y : M2} {n : ℕ} {Q : Fin n → Fin n → ℤ}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    {Θ : Fin n → Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    {vol : Y.carrier → C2 → C2 [⋀^Fin 4]→L[ℝ] ℝ}
    {ξ : Fin n → Fin n → Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ}
    {τ : Y.carrier → C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ}
    {sPart : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    (r : Fin n → ℝ) (c : Fin n → ℤ)
    (hΘ_props : ∀ i : Fin n,
      (∀ x, ContDiffOn ℝ ∞ (Θ i x) (e x).target) ∧
      (∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
        (Θ i y (e y ((e x).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e y ((e x).symm w)) z) = Θ i x z) ∧
      ∀ x, ∀ z ∈ (e x).target, extDerivWithin (Θ i x) (e x).target z = 0)
    (hξ_all : ∀ i j,
      ((∀ x, ContDiffOn ℝ ∞ (ξ i j x) (e x).target) ∧
       ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
         (ξ i j y (e y ((e x).symm z))).compContinuousLinearMap
           (fderiv ℝ (fun w => e y ((e x).symm w)) z) = ξ i j x z) ∧
      ∀ x, ∀ z ∈ (e x).target,
        extDerivWithin (ξ i j x) (e x).target z frame4 =
          wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4)
    (hτ_F : (∀ x, ContDiffOn ℝ ∞ (τ x) (e x).target) ∧
      ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
        (τ y (e y ((e x).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e y ((e x).symm w)) z) = τ x z)
    (hs_eq : ∀ x, ∀ z ∈ (e x).target,
      sPart x z = (∑ j : Fin n, r j • Θ j x z) + extDerivWithin (τ x) (e x).target z) :
    let Θc : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ := fun x w => ∑ i : Fin n, (c i : ℝ) • Θ i x w
    let ψ : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x w =>
      (∑ i : Fin n, ∑ j : Fin n, ((c i : ℝ) * r j) • ξ i j x w) + wedge12 (τ x w) (Θc x w)
    ((∀ x, ContDiffOn ℝ ∞ (ψ x) (e x).target) ∧
     ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
       (ψ y (e y ((e x).symm z))).compContinuousLinearMap
         (fderiv ℝ (fun w => e y ((e x).symm w)) z) = ψ x z) ∧
    ∀ x, ∀ z ∈ (e x).target,
      extDerivWithin (ψ x) (e x).target z frame4 +
        (∑ i : Fin n, ∑ j : Fin n, (c i : ℝ) * (Q i j : ℝ) * r j) * vol x z frame4 =
      wedge22Val (Θc x z) (sPart x z) frame4 := by
  intro Θc ψ
  have hΘc_sm : ∀ x, ContDiffOn ℝ ∞ (Θc x) (e x).target := fun x =>
    ContDiffOn.sum fun i _ => contDiffOn_const_smul (c i : ℝ) ((hΘ_props i).1 x)
  have hΘc_tr : ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
      (Θc y (e y ((e x).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e y ((e x).symm w)) z) = Θc x z := by
    intro x y z hz; ext v
    simp only [Θc, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congr_arg (fun (f : C2 [⋀^Fin 2]→L[ℝ] ℝ) => f v) ((hΘ_props i).2.1 x y z hz)
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply] using congr_arg ((c i : ℝ) * ·) h1
  have hΘc_cl : ∀ x, ∀ z ∈ (e x).target, extDerivWithin (Θc x) (e x).target z = 0 := fun x z hz => by
    dsimp only [Θc]
    rw [extDerivWithin_finset_sum (e x).open_target Finset.univ
      (fun i _ => contDiffOn_const_smul (c i : ℝ) ((hΘ_props i).1 x)) hz]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [extDerivWithin_fun_smul (c i : ℝ) (Θ i x) ((e x).open_target.uniqueDiffWithinAt hz),
      (hΘ_props i).2.2 x z hz, smul_zero]
  have hsum_sm : ∀ x, ContDiffOn ℝ ∞
      (fun w => ∑ i : Fin n, ∑ j : Fin n, ((c i : ℝ) * r j) • ξ i j x w) (e x).target := fun x =>
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      contDiffOn_const_smul ((c i : ℝ) * r j) ((hξ_all i j).1.1 x)
  refine ⟨⟨fun x => (hsum_sm x).add (wedge12_contDiffOn (hτ_F.1 x) (hΘc_sm x)),
      fun x y z hz => ?_⟩, fun x z hz => ?_⟩
  · ext v
    simp only [ψ, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) ((hξ_all i j).1.2 x y z hz)
      simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply] using
        congr_arg (((c i : ℝ) * r j) * ·) h1
    · have hw : (wedge12 (τ y (e y ((e x).symm z))) (Θc y (e y ((e x).symm z)))).compContinuousLinearMap
          (fderiv ℝ (fun w => e y ((e x).symm w)) z) = wedge12 (τ x z) (Θc x z) := by
        rw [wedge12_comp, hτ_F.2 x y z hz, hΘc_tr x y z hz]
      exact congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) hw
  · have hBx := (e x).open_target
    have hd1 : DifferentiableWithinAt ℝ
        (fun w => ∑ i : Fin n, ∑ j : Fin n, ((c i : ℝ) * r j) • ξ i j x w) (e x).target z :=
      ((hsum_sm x).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ (fun w => wedge12 (τ x w) (Θc x w)) (e x).target z :=
      ((wedge12_contDiffOn (hτ_F.1 x) (hΘc_sm x)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    dsimp only [ψ]
    rw [extDerivWithin_fun_add (hBx.uniqueDiffWithinAt hz) hd1 hd2,
      extDerivWithin_finset_sum hBx Finset.univ
        (fun i _ => ContDiffOn.sum fun j _ => contDiffOn_const_smul ((c i : ℝ) * r j) ((hξ_all i j).1.1 x)) hz]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply]
    rw [extDerivWithin_wedge12 hBx (hτ_F.1 x) (hΘc_sm x) hz (hΘc_cl x z hz) frame4,
      hs_eq x z hz, wedge22Val_add_right, wedge22Val_symm (Θc x z) (extDerivWithin (τ x) (e x).target z),
      wedge22Val_sum_right Finset.univ (Θc x z)]
    have hdouble :
        (∑ i : Fin n, extDerivWithin
            (fun w => ∑ j : Fin n, ((c i : ℝ) * r j) • ξ i j x w) (e x).target z frame4) +
          (∑ i : Fin n, ∑ j : Fin n, (c i : ℝ) * (Q i j : ℝ) * r j) * vol x z frame4 =
        ∑ j : Fin n, wedge22Val (Θc x z) (r j • Θ j x z) frame4 := by
      have h1 : ∀ i : Fin n,
          extDerivWithin (fun w => ∑ j : Fin n, ((c i : ℝ) * r j) • ξ i j x w) (e x).target z frame4 =
          ∑ j : Fin n, ((c i : ℝ) * r j) *
            (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) := by
        intro i
        rw [extDerivWithin_finset_sum hBx Finset.univ
          (fun j _ => contDiffOn_const_smul ((c i : ℝ) * r j) ((hξ_all i j).1.1 x)) hz]
        simp only [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [extDerivWithin_fun_smul ((c i : ℝ) * r j) (ξ i j x) (hBx.uniqueDiffWithinAt hz)]
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        rw [(hξ_all i j).2 x z hz]
      simp_rw [h1]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, ((c i : ℝ) * r j *
            (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) +
            (c i : ℝ) * (Q i j : ℝ) * r j * vol x z frame4) =
          ∑ j : Fin n, r j * ((c i : ℝ) * wedge22Val (Θ i x z) (Θ j x z) frame4) := by
        intro i
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [wedge22Val_smul_right, wedge22Val_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wedge22Val_smul_left]
    linarith

private lemma type11_pair_zero {Y : M2} (hYne : Nonempty Y.carrier)
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ y ∈ (e y).source ∧
      ∃ z r, 0 < r ∧ (e y).target = Metric.ball z r)
    {vol : Y.carrier → C2 → C2 [⋀^Fin 4]→L[ℝ] ℝ}
    (hvol_F : (∀ a, ContDiffOn ℝ ∞ (vol a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (vol b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = vol a z)
    (hvol_pos : ∀ a, ∀ z ∈ (e a).target, 0 < vol a z frame4)
    {Θc Kβ sPart : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : Y.carrier → C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ}
    {ψ0 : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ}
    {val : ℝ}
    (hγ_F : (∀ a, ContDiffOn ℝ ∞ (γ a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (γ b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = γ a z)
    (hs_F : (∀ a, ContDiffOn ℝ ∞ (sPart a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (sPart b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = sPart a z)
    (hs_cl : ∀ a, ∀ z ∈ (e a).target, extDerivWithin (sPart a) (e a).target z = 0)
    (hψ0_F : (∀ a, ContDiffOn ℝ ∞ (ψ0 a) (e a).target) ∧
      ∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
        (ψ0 b (e b ((e a).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e b ((e a).symm w)) z) = ψ0 a z)
    (hψ0_eq : ∀ a, ∀ z ∈ (e a).target,
      extDerivWithin (ψ0 a) (e a).target z frame4 + val * vol a z frame4 =
        wedge22Val (Θc a z) (sPart a z) frame4)
    (hβ_eq : ∀ a, ∀ z ∈ (e a).target, Kβ a z = Θc a z + extDerivWithin (γ a) (e a).target z)
    (hzero : ∀ a, ∀ z ∈ (e a).target, wedge22Val (Kβ a z) (sPart a z) frame4 = 0)
    (h2 : H2) : val = 0 := by
  let ψ : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x w =>
    (-1 : ℝ) • (ψ0 x w + wedge12 (γ x w) (sPart x w))
  have hψ_F : (∀ x, ContDiffOn ℝ ∞ (ψ x) (e x).target) ∧
      ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
        (ψ y (e y ((e x).symm z))).compContinuousLinearMap
          (fderiv ℝ (fun w => e y ((e x).symm w)) z) = ψ x z := by
    refine ⟨fun x => contDiffOn_const_smul (-1 : ℝ)
        ((hψ0_F.1 x).add (wedge12_contDiffOn (hγ_F.1 x) (hs_F.1 x))),
      fun x y z hz => ?_⟩
    ext w
    simp only [ψ, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
    have h1 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f w) (hψ0_F.2 x y z hz)
    have hw : (wedge12 (γ y (e y ((e x).symm z))) (sPart y (e y ((e x).symm z)))).compContinuousLinearMap
        (fderiv ℝ (fun w => e y ((e x).symm w)) z) = wedge12 (γ x z) (sPart x z) := by
      rw [wedge12_comp, hγ_F.2 x y z hz, hs_F.2 x y z hz]
    have h2' := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f w) hw
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1 h2'
    rw [h1, h2']
  refine stokes_scalar_eq_zero hYne he hvol_F hvol_pos hψ_F (fun x z hz => ?_) h2
  have hBx := (e x).open_target
  have hd1 : DifferentiableWithinAt ℝ (ψ0 x) (e x).target z :=
    ((hψ0_F.1 x).contDiffWithinAt hz).differentiableWithinAt (by simp)
  have hd2 : DifferentiableWithinAt ℝ (fun w => wedge12 (γ x w) (sPart x w)) (e x).target z :=
    ((wedge12_contDiffOn (hγ_F.1 x) (hs_F.1 x)).contDiffWithinAt hz).differentiableWithinAt (by simp)
  dsimp only [ψ]
  rw [extDerivWithin_fun_smul (-1 : ℝ) _ (hBx.uniqueDiffWithinAt hz),
    extDerivWithin_fun_add (hBx.uniqueDiffWithinAt hz) hd1 hd2]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
  rw [extDerivWithin_wedge12 hBx (hγ_F.1 x) (hs_F.1 x) hz (hs_cl x z hz) frame4]
  have h1 := hψ0_eq x z hz
  have hz0 := hzero x z hz
  rw [hβ_eq x z hz, wedge22Val_add_left] at hz0
  linarith

private lemma type11_wedge_hol_zero (t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (σ : C2 [⋀^Fin 2]→L[ℂ] ℂ)
    (h11 : ∀ p q : C2, t ![Complex.I • p, Complex.I • q] = t ![p, q]) :
    wedge22Val t (postCompCLM Complex.reCLM (toRealAlt2 σ)) frame4 = 0 ∧
    wedge22Val t (postCompCLM Complex.imCLM (toRealAlt2 σ)) frame4 = 0 := by
  have ht13 : t ![frame4 1, frame4 3] = t ![frame4 0, frame4 2] := h11 (frame4 0) (frame4 2)
  have ht12 : t ![frame4 1, frame4 2] = - t ![frame4 0, frame4 3] := by
    have h := h11 (frame4 0) (frame4 3)
    have hI3 : Complex.I • frame4 3 = - frame4 2 := by
      ext k; fin_cases k <;> simp [frame4, Complex.I_mul_I]
    rw [hI3] at h
    have hneg2 : t ![frame4 1, -frame4 2] = - t ![frame4 1, frame4 2] := by
      have := t.toContinuousMultilinearMap.map_update_smul
        ![frame4 1, frame4 2] 1 (-1 : ℝ) (frame4 2)
      have u0 : Function.update ![frame4 1, frame4 2] 1 ((-1 : ℝ) • frame4 2) = ![frame4 1, -frame4 2] := by
        ext k; fin_cases k <;> simp
      have u1 : Function.update ![frame4 1, frame4 2] 1 (frame4 2) = ![frame4 1, frame4 2] := by
        ext k; fin_cases k <;> simp
      rw [u0, u1] at this; simpa using this
    change t ![frame4 1, -frame4 2] = t ![frame4 0, frame4 3] at h
    rw [hneg2] at h; linarith
  have hw := wedge22Val_hol2Form t σ
  rw [ht13, ht12, sub_self, add_neg_cancel] at hw
  constructor
  · have hre := congr_arg Complex.re hw; simpa using hre
  · have him := congr_arg Complex.im hw; simpa using him

end

end Helpers

theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 X hX
  unfold H1 at h1
  rcases h1 X hX with ⟨n, h1n⟩
  dsimp only at h1n
  rcases h1n with ⟨Q, U, hQsymm, hQnd, hQpos, hQiso, hUopen, hUne, hfam⟩
  obtain ⟨η, hηU, hηPer, a, ha_ne, ha_iso, ha_span⟩ :=
    rank1_isotropic_period_density hQsymm hQnd hQpos hQiso hUopen hUne
  rcases hfam η hηU hηPer with ⟨Y, hYrest⟩
  rcases hYrest with
    ⟨e, s, u, α, τRe, τIm, vol, ξ, hY, hdiffeo, huα, hτRe_F, hτIm_F, hvol_F, hξ_F, hs_tr, hpt, hgen⟩
  have he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier ∧ y ∈ (e y).source ∧
      ∃ z r, 0 < r ∧ (e y).target = Metric.ball z r :=
    fun y => ⟨(hpt y).1, (hpt y).2.1, (hpt y).2.2.1⟩
  have hs_an : ∀ a, AnalyticOnNhd ℂ (s a) (e a).target ∧ ∀ z ∈ (e a).target, s a z ≠ 0 :=
    fun a => ⟨(hpt a).2.2.2.1, fun z hz => ((hpt a).2.2.2.2 z hz).1⟩
  have hvol_pos : ∀ a, ∀ z ∈ (e a).target, 0 < vol a z frame4 :=
    fun a z hz => ((hpt a).2.2.2.2 z hz).2.1
  have hs_coh : ∀ a, ∀ z ∈ (e a).target, ∀ v,
      s a z v = (∑ j : Fin n, η j * ↑(extDerivWithin (o1 ∘ α j a) (e a).target z v)) +
        ↑(extDerivWithin (τRe a) (e a).target z v) +
        Complex.I * ↑(extDerivWithin (τIm a) (e a).target z v) :=
    fun a z hz v => ((hpt a).2.2.2.2 z hz).2.2.1 v
  have hξ_all : ∀ i j,
      ((∀ x, ContDiffOn ℝ ∞ (ξ i j x) (e x).target) ∧
       ∀ x y, ∀ z ∈ (e x).target ∩ (e x).symm ⁻¹' (e y).source,
         (ξ i j y (e y ((e x).symm z))).compContinuousLinearMap
           (fderiv ℝ (fun w => e y ((e x).symm w)) z) = ξ i j x z) ∧
      ∀ x, ∀ z ∈ (e x).target,
        extDerivWithin (ξ i j x) (e x).target z frame4 =
          wedge22Val (extDerivWithin (o1 ∘ α i x) (e x).target z)
            (extDerivWithin (o1 ∘ α j x) (e x).target z) frame4 - (Q i j : ℝ) * vol x z frame4 := by
    intro i j
    refine ⟨hξ_F i j, fun x z hz => ?_⟩
    have h1 := ((hpt x).2.2.2.2 z hz).2.2.2 i j
    unfold wedge22Val
    change extDerivWithin (ξ i j x) (e x).target z frame4 =
      (extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 0, frame4 1] *
        extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 2, frame4 3] -
       extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 0, frame4 2] *
        extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 1, frame4 3] +
       extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 0, frame4 3] *
        extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 1, frame4 2]) +
      (extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 0, frame4 1] *
        extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 2, frame4 3] -
       extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 0, frame4 2] *
        extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 1, frame4 3] +
       extDerivWithin (o1 ∘ α j x) (e x).target z ![frame4 0, frame4 3] *
        extDerivWithin (o1 ∘ α i x) (e x).target z ![frame4 1, frame4 2]) -
      (Q i j : ℝ) * vol x z frame4 at h1
    rw [h1]; ring
  have hYne : Nonempty Y.carrier := by
    have := hY.1
    exact PathConnectedSpace.nonempty
  let Bc (x : Y.carrier) := (e x).target
  let T (x y : Y.carrier) (w : C2) := e y ((e x).symm w)
  let Ov (x y : Y.carrier) := Bc x ∩ (e x).symm ⁻¹' (e y).source
  have hOv_open : ∀ x y, IsOpen (Ov x y) := fun x y =>
    (e x).continuousOn_symm.isOpen_inter_preimage (e x).open_target (e y).open_source
  -- Curvature 2-forms Θ i := K (α i) and their global properties
  let Θ : Fin n → Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun i x => extDerivWithin (o1 ∘ α i x) (Bc x)
  have hΘ_props : ∀ i : Fin n,
      (∀ x, ContDiffOn ℝ ∞ (Θ i x) (Bc x)) ∧
      (∀ x y, ∀ z ∈ Ov x y,
        (Θ i y (T x y z)).compContinuousLinearMap (fderiv ℝ (T x y) z) = Θ i x z) ∧
      ∀ x, ∀ z ∈ Bc x, extDerivWithin (Θ i x) (Bc x) z = 0 := fun i =>
    curv_global_form (fun y => (he y).1) (fun x y => ((huα i).1 x y).1)
      (fun x y => ((huα i).1 x y).2) (huα i).2.2.2.1 (huα i).2.2.2.2
  -- Real and imaginary components of s
  let sRe : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun x w => postCompCLM Complex.reCLM (toRealAlt2 (s x w))
  let sIm : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun x w => postCompCLM Complex.imCLM (toRealAlt2 (s x w))
  have hs_smR : ∀ x, ContDiffOn ℝ ∞ (fun w => toRealAlt2 (s x w)) (Bc x) := fun x =>
    toRealAlt2CLM.contDiff.comp_contDiffOn
      (((hs_an x).1.contDiffOn (e x).open_target.uniqueDiffOn).restrict_scalars ℝ |>.of_le le_top)
  have hsRe_sm : ∀ x, ContDiffOn ℝ ∞ (sRe x) (Bc x) := fun x =>
    (postCompCLM Complex.reCLM).contDiff.comp_contDiffOn (hs_smR x)
  have hsIm_sm : ∀ x, ContDiffOn ℝ ∞ (sIm x) (Bc x) := fun x =>
    (postCompCLM Complex.imCLM).contDiff.comp_contDiffOn (hs_smR x)
  have hsRe_tr : ∀ x y, ∀ z ∈ Ov x y,
      (sRe y (T x y z)).compContinuousLinearMap (fderiv ℝ (T x y) z) = sRe x z := by
    intro x y z hz
    have hT_dC : DifferentiableAt ℂ (T x y) z :=
      ((complexTransition_contDiffOn (he x).1 (he y).1).contDiffAt
        ((hOv_open x y).mem_nhds hz)).differentiableAt (by simp)
    have hfd_eq : ∀ v : C2, fderiv ℝ (T x y) z v = fderiv ℂ (T x y) z v := fun v => by
      have h := hT_dC.hasFDerivAt.restrictScalars ℝ
      rw [h.fderiv]; rfl
    ext v
    have hcomp := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℂ] ℂ) => (η v).re) (hs_tr x y z hz)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      sRe, postCompCLM_apply, Complex.reCLM_apply] at hcomp ⊢
    change (s y (T x y z) (fderiv ℝ (T x y) z ∘ v)).re = (s x z v).re
    have hfn : (fderiv ℝ (T x y) z ∘ v) = (fderiv ℂ (T x y) z ∘ v) := by
      funext k; exact hfd_eq (v k)
    rw [hfn]; exact hcomp
  have hsIm_tr : ∀ x y, ∀ z ∈ Ov x y,
      (sIm y (T x y z)).compContinuousLinearMap (fderiv ℝ (T x y) z) = sIm x z := by
    intro x y z hz
    have hT_dC : DifferentiableAt ℂ (T x y) z :=
      ((complexTransition_contDiffOn (he x).1 (he y).1).contDiffAt
        ((hOv_open x y).mem_nhds hz)).differentiableAt (by simp)
    have hfd_eq : ∀ v : C2, fderiv ℝ (T x y) z v = fderiv ℂ (T x y) z v := fun v => by
      have h := hT_dC.hasFDerivAt.restrictScalars ℝ
      rw [h.fderiv]; rfl
    ext v
    have hcomp := congr_arg (fun (η : C2 [⋀^Fin 2]→L[ℂ] ℂ) => (η v).im) (hs_tr x y z hz)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      sIm, postCompCLM_apply, Complex.imCLM_apply] at hcomp ⊢
    change (s y (T x y z) (fderiv ℝ (T x y) z ∘ v)).im = (s x z v).im
    have hfn : (fderiv ℝ (T x y) z ∘ v) = (fderiv ℂ (T x y) z ∘ v) := by
      funext k; exact hfd_eq (v k)
    rw [hfn]; exact hcomp
  have hsRe_cl : ∀ x, ∀ z ∈ Bc x, extDerivWithin (sRe x) (Bc x) z = 0 := fun x z hz => by
    ext v
    rw [extDerivWithin_postCompCLM Complex.reCLM (e x).open_target (hs_smR x) hz v,
      hol2Form_closed (e x).open_target (hs_an x).1 hz]
    simp
  have hsIm_cl : ∀ x, ∀ z ∈ Bc x, extDerivWithin (sIm x) (Bc x) z = 0 := fun x z hz => by
    ext v
    rw [extDerivWithin_postCompCLM Complex.imCLM (e x).open_target (hs_smR x) hz v,
      hol2Form_closed (e x).open_target (hs_an x).1 hz]
    simp
  -- Cohomology identity split into real and imaginary parts
  have hsRe_eq : ∀ x, ∀ z ∈ Bc x,
      sRe x z = (∑ j : Fin n, (η j).re • Θ j x z) + extDerivWithin (τRe x) (Bc x) z := by
    intro x z hz
    ext v
    have h1 := congr_arg Complex.re (hs_coh x z hz v)
    rw [Complex.add_re, Complex.add_re, Complex.re_sum] at h1
    change (s x z v).re = _
    rw [h1]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero]
    rfl
  have hsIm_eq : ∀ x, ∀ z ∈ Bc x,
      sIm x z = (∑ j : Fin n, (η j).im • Θ j x z) + extDerivWithin (τIm x) (Bc x) z := by
    intro x z hz
    ext v
    have h1 := congr_arg Complex.im (hs_coh x z hz v)
    rw [Complex.add_im, Complex.add_im, Complex.im_sum] at h1
    change (s x z v).im = _
    rw [h1]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      add_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Θ, Bc]
  -- Construct S^1-bundle u_a and connection α_a for the isotropic generator a
  let uA : Y.carrier → Y.carrier → C2 → ℂ := fun x y z => ∏ i : Fin n, (u i x y z) ^ (a i)
  let αA : Y.carrier → C2 → C2 →L[ℝ] ℝ := fun x z => ∑ i : Fin n, (a i : ℝ) • α i x z
  let ΘA : Y.carrier → C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ := fun x => extDerivWithin (o1 ∘ αA x) (Bc x)
  have huA_ov : ∀ x y,
      ContDiffOn ℝ ∞ (uA x y) (Ov x y) ∧
      (∀ z ∈ Ov x y, ‖uA x y z‖ = 1) ∧
      ∀ z ∈ Ov x y, ∀ w,
        fderiv ℝ (uA x y) z w = -(Complex.I / 2) * uA x y z *
          ((αA y (T x y z) (fderiv ℝ (T x y) z w) - αA x z w : ℝ) : ℂ) := by
    intro x y
    let L : Fin n → C2 → C2 →L[ℝ] ℝ := fun i z =>
      (a i : ℝ) • ((α i y (T x y z)).comp (fderiv ℝ (T x y) z) - α i x z)
    have hterm : ∀ i : Fin n,
        ContDiffOn ℝ ∞ (fun z => (u i x y z) ^ (a i)) (Ov x y) ∧
        (∀ z ∈ Ov x y, ‖(u i x y z) ^ (a i)‖ = 1) ∧
        ∀ z ∈ Ov x y, ∀ w, fderiv ℝ (fun z => (u i x y z) ^ (a i)) z w =
          -(Complex.I / 2) * ((u i x y z) ^ (a i)) * ((L i z w : ℝ) : ℂ) := by
      intro i
      have hbase := s1_zpow_conn (hOv_open x y) ((huα i).1 x y).1 ((huα i).1 x y).2
        (L := fun z => (α i y (T x y z)).comp (fderiv ℝ (T x y) z) - α i x z)
        (fun z hz w => (huα i).2.2.2.2 x y z hz w) (a i)
      refine ⟨hbase.1, hbase.2.1, fun z hz w => ?_⟩
      simpa [L] using hbase.2.2 z hz w
    have hprod := s1_prod_conn (hOv_open x y) Finset.univ
      (q := fun i z => (u i x y z) ^ (a i)) (L := L)
      (fun i _ => (hterm i).1) (fun i _ => (hterm i).2.1) (fun i _ => (hterm i).2.2)
    refine ⟨hprod.1, hprod.2.1, fun z hz w => ?_⟩
    have hsum : (∑ i : Fin n, L i z w) = αA y (T x y z) (fderiv ℝ (T x y) z w) - αA x z w := by
      simp only [L, αA, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib]
    simpa only [uA, hsum] using hprod.2.2 z hz w
  have huA_U : (∀ x y, ContDiffOn ℝ ∞ (uA x y) (Ov x y) ∧ ∀ z ∈ Ov x y, ‖uA x y z‖ = 1) ∧
      (∀ x, ∀ z ∈ Bc x, uA x x z = 1) ∧
      ∀ x y r, ∀ z ∈ Ov x y, (e x).symm z ∈ (e r).source →
        uA y r (T x y z) * uA x y z = uA x r z := by
    refine ⟨fun x y => ⟨(huA_ov x y).1, (huA_ov x y).2.1⟩, fun x z hz => ?_, fun x y r z hxy hr => ?_⟩
    · dsimp only [uA]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [(huα i).2.1 x z hz, one_zpow]
    · dsimp only [uA]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_zpow, (huα i).2.2.1 x y r z hxy hr]
  have hαA_D : (∀ x, ContDiffOn ℝ ∞ (αA x) (Bc x)) ∧
      ∀ x y, ∀ z ∈ Ov x y, ∀ w,
        fderiv ℝ (uA x y) z w = -(Complex.I / 2) * uA x y z *
          ((αA y (T x y z) (fderiv ℝ (T x y) z w) - αA x z w : ℝ) : ℂ) :=
    ⟨fun x => ContDiffOn.sum fun i _ => contDiffOn_const_smul (a i : ℝ) ((huα i).2.2.2.1 x),
     fun x y => (huA_ov x y).2.2⟩
  -- Curvature K(αA) = ∑ i, a_i • Θ_i
  have hΘA_eq : ∀ x, ∀ z ∈ Bc x, ΘA x z = ∑ i : Fin n, (a i : ℝ) • Θ i x z := by
    intro x z hz
    let oCLM : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    have hfun : (o1 ∘ αA x) = fun w => ∑ i : Fin n, (a i : ℝ) • (o1 ∘ α i x) w := by
      funext w; ext v
      simp [αA, o1, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
    have hcomp : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun w => (a i : ℝ) • (o1 ∘ α i x) w) (e x).target :=
      fun i => contDiffOn_const_smul (a i : ℝ) (oCLM.contDiff.comp_contDiffOn ((huα i).2.2.2.1 x))
    dsimp only [ΘA]
    rw [hfun]
    change extDerivWithin (fun w => ∑ i : Fin n, (a i : ℝ) • (o1 ∘ α i x) w) (e x).target z = _
    rw [extDerivWithin_finset_sum (e x).open_target Finset.univ (fun i _ => hcomp i) hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact extDerivWithin_fun_smul (a i : ℝ) (o1 ∘ α i x) ((e x).open_target.uniqueDiffWithinAt hz)
  have hΘA_props := curv_global_form (fun y => (he y).1) (fun x y => (huA_U.1 x y).1)
    (fun x y => (huA_U.1 x y).2) hαA_D.1 hαA_D.2
  -- Helper: real and imaginary parts of B Q (c : ℂ) η
  have hB_re_eq : ∀ c : Fin n → ℤ,
      (B Q (fun i => (c i : ℂ)) η).re =
        ∑ i : Fin n, ∑ j : Fin n, (c i : ℝ) * (Q i j : ℝ) * (η j).re := by
    intro c; unfold B
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]
  have hB_im_eq : ∀ c : Fin n → ℤ,
      (B Q (fun i => (c i : ℂ)) η).im =
        ∑ i : Fin n, ∑ j : Fin n, (c i : ℝ) * (Q i j : ℝ) * (η j).im := by
    intro c; unfold B
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Complex.mul_im]
  -- Construct ξA (for pfaffian(K αA)) and ζA (for K αA ∧ s)
  let ξA : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x w =>
    (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) • ξ i j x w
  let ζReA : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x w =>
    (∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (η j).re) • ξ i j x w) +
      wedge12 (τRe x w) (∑ i : Fin n, (a i : ℝ) • Θ i x w)
  let ζImA : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x w =>
    (∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (η j).im) • ξ i j x w) +
      wedge12 (τIm x w) (∑ i : Fin n, (a i : ℝ) • Θ i x w)
  let ζA : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℂ := fun x w =>
    postCompCLM Complex.ofRealCLM (ζReA x w) +
      postCompCLM (Complex.I • Complex.ofRealCLM) (ζImA x w)
  have hζReA_pair := pair_linear_comb (fun j => (η j).re) a hΘ_props hξ_all hτRe_F hsRe_eq
  have hζImA_pair := pair_linear_comb (fun j => (η j).im) a hΘ_props hξ_all hτIm_F hsIm_eq
  have ha_orth : B Q (fun i => (a i : ℂ)) η = 0 := (ha_span a).mpr ⟨1, by simp⟩
  -- Assemble all conjuncts of target H1
  refine ⟨Y, e, uA, αA, ξA, ζA, s, hY, hdiffeo, he, huA_U, hαA_D, ?_, ?_, ?_, hs_an, hs_tr, ?_, ?_⟩
  · -- Non-exactness of K αA
    rintro ⟨β, hβ_F, hβ_eq⟩
    have haR_zero : (fun i : Fin n => (a i : ℝ)) = 0 := by
      refine hQnd (fun i => (a i : ℝ)) fun w => ?_
      have hcol : ∀ j : Fin n, ∑ i : Fin n, (a i : ℝ) * (Q i j : ℝ) = 0 := by
        intro j
        let ψj : Y.carrier → C2 → C2 [⋀^Fin 3]→L[ℝ] ℝ := fun x u =>
          wedge12 (β x u) (Θ j x u) - ∑ i : Fin n, (a i : ℝ) • ξ i j x u
        have hψj_F : (∀ x, ContDiffOn ℝ ∞ (ψj x) (Bc x)) ∧
            ∀ x y, ∀ z ∈ Ov x y,
              (ψj y (T x y z)).compContinuousLinearMap (fderiv ℝ (T x y) z) = ψj x z := by
          refine ⟨fun x => (wedge12_contDiffOn (hβ_F.1 x) ((hΘ_props j).1 x)).sub
              (ContDiffOn.sum fun i _ => contDiffOn_const_smul _ ((hξ_all i j).1.1 x)),
            fun x y z hz => ?_⟩
          ext v
          simp only [ψj, ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
            ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          congr 1
          · have hw : (wedge12 (β y (T x y z)) (Θ j y (T x y z))).compContinuousLinearMap
                (fderiv ℝ (T x y) z) = wedge12 (β x z) (Θ j x z) := by
              rw [wedge12_comp, hβ_F.2 x y z hz, (hΘ_props j).2.1 x y z hz]
            exact congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) hw
          · refine Finset.sum_congr rfl fun i _ => ?_
            have h1 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) ((hξ_all i j).1.2 x y z hz)
            simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply] using
              congr_arg ((a i : ℝ) * ·) h1
        refine stokes_scalar_eq_zero hYne he hvol_F hvol_pos hψj_F (fun x z hz => ?_) h2
        have hBx := (e x).open_target
        have hd1 : DifferentiableWithinAt ℝ (fun u => wedge12 (β x u) (Θ j x u)) (Bc x) z :=
          ((wedge12_contDiffOn (hβ_F.1 x) ((hΘ_props j).1 x)).contDiffWithinAt hz).differentiableWithinAt (by simp)
        have hd2 : DifferentiableWithinAt ℝ (fun u => (-1 : ℝ) • ∑ i : Fin n, (a i : ℝ) • ξ i j x u) (Bc x) z :=
          ((contDiffOn_const_smul (-1 : ℝ) (ContDiffOn.sum fun i _ => contDiffOn_const_smul (a i : ℝ) ((hξ_all i j).1.1 x))).contDiffWithinAt hz).differentiableWithinAt (by simp)
        have hsub : ψj x = fun u => wedge12 (β x u) (Θ j x u) + (-1 : ℝ) • ∑ i : Fin n, (a i : ℝ) • ξ i j x u := by
          funext u; ext v
          simp only [ψj, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
            ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          ring
        rw [hsub, extDerivWithin_fun_add (hBx.uniqueDiffWithinAt hz) hd1 hd2,
          extDerivWithin_fun_smul (-1 : ℝ) _ (hBx.uniqueDiffWithinAt hz),
          extDerivWithin_finset_sum hBx Finset.univ
            (fun i _ => contDiffOn_const_smul _ ((hξ_all i j).1.1 x)) hz]
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.sum_apply, smul_eq_mul]
        rw [extDerivWithin_wedge12 hBx (hβ_F.1 x) ((hΘ_props j).1 x) hz ((hΘ_props j).2.2 x z hz) frame4]
        have hβz : extDerivWithin (β x) (Bc x) z = ΘA x z := hβ_eq x z hz
        rw [hβz, hΘA_eq x z hz, wedge22Val_sum_left]
        have hsum_d : ∑ i : Fin n, extDerivWithin (fun u => (a i : ℝ) • ξ i j x u) (Bc x) z frame4 =
            ∑ i : Fin n, (a i : ℝ) * (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [extDerivWithin_fun_smul (a i : ℝ) (ξ i j x) (hBx.uniqueDiffWithinAt hz)]
          simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
          rw [(hξ_all i j).2 x z hz]
        rw [hsum_d, Finset.sum_mul]
        have hsum_w : ∑ i : Fin n, wedge22Val ((a i : ℝ) • Θ i x z) (Θ j x z) frame4 =
            ∑ i : Fin n, (a i : ℝ) * wedge22Val (Θ i x z) (Θ j x z) frame4 :=
          Finset.sum_congr rfl fun i _ => wedge22Val_smul_left _ _ _ _
        rw [hsum_w]
        have hcomb :
            (∑ i : Fin n, (a i : ℝ) * wedge22Val (Θ i x z) (Θ j x z) frame4) +
            (-1 : ℝ) * ∑ i : Fin n, (a i : ℝ) *
              (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) =
            ∑ i : Fin n, ((a i : ℝ) * wedge22Val (Θ i x z) (Θ j x z) frame4 +
              (-1 : ℝ) * ((a i : ℝ) *
                (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hcomb]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : ∑ i : Fin n, (a i : ℝ) * (Q i j : ℝ) * w j =
          (∑ i : Fin n, (a i : ℝ) * (Q i j : ℝ)) * w j := (Finset.sum_mul _ _ _).symm
      rw [h1, hcol j, zero_mul]
    apply ha_ne
    ext i
    have hi : (a i : ℝ) = 0 := congr_fun haR_zero i
    exact Int.cast_eq_zero.mp hi
  · -- F ξA
    refine ⟨fun x => contDiffOn_const_smul _ (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        contDiffOn_const_smul _ ((hξ_all i j).1.1 x)), fun x y z hz => ?_⟩
    ext v
    simp only [ξA, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) ((hξ_all i j).1.2 x y z hz)
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply] using
      congr_arg (((a i : ℝ) * (a j : ℝ)) * ·) h1
  · -- F ζA
    refine ⟨fun x =>
        ((postCompCLM Complex.ofRealCLM).contDiff.comp_contDiffOn (hζReA_pair.1.1 x)).add
        ((postCompCLM (Complex.I • Complex.ofRealCLM)).contDiff.comp_contDiffOn (hζImA_pair.1.1 x)),
      fun x y z hz => ?_⟩
    ext v
    simp only [ζA, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, postCompCLM_apply]
    have h1 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) (hζReA_pair.1.2 x y z hz)
    have h2 := congr_arg (fun (f : C2 [⋀^Fin 3]→L[ℝ] ℝ) => f v) (hζImA_pair.1.2 x y z hz)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h1 h2
    rw [h1, h2]
  · -- d ξA = pfaffian(K αA) and d ζA = K αA ∧ s
    intro x z hz
    have hBx := (e x).open_target
    constructor
    · -- d ξA
      dsimp only [ξA]
      rw [extDerivWithin_fun_smul (1 / 2 : ℝ) _ (hBx.uniqueDiffWithinAt hz),
        extDerivWithin_finset_sum hBx Finset.univ
          (fun i _ => ContDiffOn.sum fun j _ => contDiffOn_const_smul _ ((hξ_all i j).1.1 x)) hz]
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      have h1 : ∀ i : Fin n,
          extDerivWithin (fun w => ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) • ξ i j x w) (e x).target z frame4 =
          ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) *
            (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) := by
        intro i
        rw [extDerivWithin_finset_sum hBx Finset.univ
          (fun j _ => contDiffOn_const_smul _ ((hξ_all i j).1.1 x)) hz]
        simp only [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [extDerivWithin_fun_smul ((a i : ℝ) * (a j : ℝ)) (ξ i j x) (hBx.uniqueDiffWithinAt hz)]
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        rw [(hξ_all i j).2 x z hz]
      change (1 / 2 : ℝ) * (∑ i : Fin n, extDerivWithin (fun w => ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) • ξ i j x w) (e x).target z frame4) = _
      simp_rw [h1]
      have hBaa : ∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * ((Q i j : ℝ) * vol x z frame4) = 0 := by
        have h0 : ∑ i : Fin n, ∑ j : Fin n, (a i : ℝ) * (Q i j : ℝ) * (a j : ℝ) = 0 := by
          have := B_int_cast_real Q a a
          rw [ha_iso] at this
          simpa [B] using this
        have hfac : ∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * ((Q i j : ℝ) * vol x z frame4) =
            (∑ i : Fin n, ∑ j : Fin n, (a i : ℝ) * (Q i j : ℝ) * (a j : ℝ)) * vol x z frame4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, h0, zero_mul]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) *
            (wedge22Val (Θ i x z) (Θ j x z) frame4 - (Q i j : ℝ) * vol x z frame4) =
          (∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * wedge22Val (Θ i x z) (Θ j x z) frame4) -
          (∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * ((Q i j : ℝ) * vol x z frame4)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsplit, hBaa, sub_zero]
      have hwself := wedge22Val_self (ΘA x z) frame4
      have hwexpand : wedge22Val (ΘA x z) (ΘA x z) frame4 =
          ∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * wedge22Val (Θ i x z) (Θ j x z) frame4 := by
        rw [hΘA_eq x z hz, wedge22Val_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wedge22Val_smul_left, wedge22Val_sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [wedge22Val_smul_right]; ring
      change (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, ((a i : ℝ) * (a j : ℝ)) * wedge22Val (Θ i x z) (Θ j x z) frame4) = _
      have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      rw [← hwexpand, hwself, ← mul_assoc, hhalf, one_mul]
      rfl
    · -- d ζA
      have hd1 : DifferentiableWithinAt ℝ (fun w => postCompCLM Complex.ofRealCLM (ζReA x w)) (Bc x) z :=
        (((postCompCLM Complex.ofRealCLM).contDiff.comp_contDiffOn (hζReA_pair.1.1 x)).contDiffWithinAt hz).differentiableWithinAt (by simp)
      have hd2 : DifferentiableWithinAt ℝ (fun w => postCompCLM (Complex.I • Complex.ofRealCLM) (ζImA x w)) (Bc x) z :=
        (((postCompCLM (Complex.I • Complex.ofRealCLM)).contDiff.comp_contDiffOn (hζImA_pair.1.1 x)).contDiffWithinAt hz).differentiableWithinAt (by simp)
      dsimp only [ζA]
      rw [extDerivWithin_fun_add (hBx.uniqueDiffWithinAt hz) hd1 hd2]
      simp only [ContinuousAlternatingMap.add_apply]
      change extDerivWithin (fun w => postCompCLM Complex.ofRealCLM (ζReA x w)) (e x).target z frame4 +
        extDerivWithin (fun w => postCompCLM (Complex.I • Complex.ofRealCLM) (ζImA x w)) (e x).target z frame4 = _
      rw [extDerivWithin_postCompCLM Complex.ofRealCLM hBx (hζReA_pair.1.1 x) hz frame4,
        extDerivWithin_postCompCLM (Complex.I • Complex.ofRealCLM) hBx (hζImA_pair.1.1 x) hz frame4]
      have hre := hζReA_pair.2 x z hz
      have him := hζImA_pair.2 x z hz
      rw [← hB_re_eq a, ha_orth, Complex.zero_re, zero_mul, add_zero] at hre
      rw [← hB_im_eq a, ha_orth, Complex.zero_im, zero_mul, add_zero] at him
      change ((extDerivWithin (ζReA x) (e x).target z frame4 : ℝ) : ℂ) +
        Complex.I * ((extDerivWithin (ζImA x) (e x).target z frame4 : ℝ) : ℂ) = _
      rw [hre, him]
      change ((wedge22Val (∑ i : Fin n, (a i : ℝ) • Θ i x z) (sRe x z) frame4 : ℝ) : ℂ) +
        Complex.I * ((wedge22Val (∑ i : Fin n, (a i : ℝ) • Θ i x z) (sIm x z) frame4 : ℝ) : ℂ) = _
      rw [← hΘA_eq x z hz]
      exact wedge22Val_hol2Form (ΘA x z) (s x z)
  · -- Type-(1,1) S^1-bundle generation
    intro v β hv hβ h11
    obtain ⟨c, γ, hγ_F, hβ_eq⟩ := hgen v β ⟨hv.1, hv.2.1, hv.2.2, hβ.1, hβ.2⟩
    have hc_re := pair_linear_comb (fun j => (η j).re) c hΘ_props hξ_all hτRe_F hsRe_eq
    have hc_im := pair_linear_comb (fun j => (η j).im) c hΘ_props hξ_all hτIm_F hsIm_eq
    have hB_re_zero : (B Q (fun i => (c i : ℂ)) η).re = 0 := by
      rw [hB_re_eq c]
      exact type11_pair_zero hYne he hvol_F hvol_pos hγ_F ⟨hsRe_sm, hsRe_tr⟩ hsRe_cl
        hc_re.1 hc_re.2 hβ_eq
        (fun x z hz => (type11_wedge_hol_zero _ (s x z) (h11 x z hz)).1) h2
    have hB_im_zero : (B Q (fun i => (c i : ℂ)) η).im = 0 := by
      rw [hB_im_eq c]
      exact type11_pair_zero hYne he hvol_F hvol_pos hγ_F ⟨hsIm_sm, hsIm_tr⟩ hsIm_cl
        hc_im.1 hc_im.2 hβ_eq
        (fun x z hz => (type11_wedge_hol_zero _ (s x z) (h11 x z hz)).2) h2
    have hB_zero : B Q (fun i => (c i : ℂ)) η = 0 :=
      Complex.ext hB_re_zero hB_im_zero
    obtain ⟨k, hk⟩ := (ha_span c).mp hB_zero
    refine ⟨k, γ, hγ_F, fun x z hz => ?_⟩
    change extDerivWithin (o1 ∘ β x) (Bc x) z = (k : ℝ) • ΘA x z + extDerivWithin (γ x) (Bc x) z
    rw [hβ_eq x z hz, hΘA_eq x z hz, hk]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, mul_smul]
    rfl

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
