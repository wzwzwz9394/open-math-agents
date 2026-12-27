import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# The signed expansion for a plane and a hyperplane in dimension four

Credit: @mjkang-estrella

This is a reduction step toward the Hodge–Riemann sign in Conjecture 1.8(b)
of Thomas Wannerer, https://arxiv.org/pdf/2504.16678v3 , pages 4–5.
The root formalization is by @kumagi, https://lefttosolve.com/p/arxiv-2504.16678 .
We prove the precise expansion bound proposed by @bigdegenenergy in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean .
The pencil relation, proved separately by @bigdegenenergy at
https://github.com/lefttosolve2/open-math-agents/pull/344793 , is an explicit
hypothesis here. The argument also works when the odd part vanishes.

First we prove chamber independence of the signed Hodge value. Move along
two line segments, using an intermediate point chosen to avoid simultaneous
crossings on each basis. At a crossing, hold three indices fixed. The three
remaining signs at the center are independent of the fourth vector, so the
sum of jumps is zero by row balance. Next project the common test direction
onto each wall along the vector in the last slot. This converts all the
wall constraints into scalar equations with the appropriate Cramer signs.

Choose the chamber by letting the coordinate on the common line grow.
Write P for the plane members outside the hyperplane, and Q for the rest.
Only PPQQ and PQQQ can contribute, up to permutation. Terms linear in
the odd mixed block cancel by balance. The quadratic correction is a
product of two distance forms on their respective mean-zero subspaces,
so the parent's kernel and Kronecker lemmas give its sign. Testing the
remaining equations against the constant and mixed masses gives the exact
balance equation and eliminates the last hyperplane contribution.

Related even computation by the same author: https://lefttosolve.com/p/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 .
This proof shares elementary block notation and sum identities with that
calculation. Some initial definitions, determinant and permutation lemmas,
the generic point in a wall, and the normalized-normal grouping argument
are reproduced or adapted (Apache-2.0) from the parent and these files
by @bigdegenenergy, in addition to the pencil proof credited above:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean .
-/

namespace SignedSection
open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The matrix with rows u (g 0), u (g 1), u (g 2), ν. -/
private def wallRows {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![u (g 0), u (g 1), u (g 2), ν]

/-- The sign of the coordinate of η at row i of wallRows u g ν (Cramer rule). -/
private noncomputable def wallSign {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (i : Fin 4) : ℝ :=
  Real.sign (((wallRows u g ν).updateRow i η).det * (wallRows u g ν).det)

open Classical in
/-- The density at η of the product of the class (A, B) with the constant mass 1, on the hyperplane
orthogonal to ν, up to a positive factor. -/
private noncomputable def wallSum {ι : Type} [Fintype ι] (u : ι → Space 4) (ν η : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ g : Fin 3 → ι, if ∀ p, dot ν (u (g p)) = 0 then
    |(wallRows u g ν).det| *
      (A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * B (g 0) (g 1)) else 0

/-- The product of the class (A, B) with the constant mass 1 is zero. -/
private def wallZero {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ) : Prop :=
  ∀ ν : Space 4, ν ≠ 0 → ∀ η : Space 4, dot ν η = 0 →
    (∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j}) →
    wallSum u ν η A B = 0

/-- The Hodge value of the class (A, B). -/
private noncomputable def matHodge {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 4 → ι, |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3)))
/-- Every member is in the plane x 2 = x 3 = 0 or in the hyperplane x 0 = 0. -/
private def standard {ι : Type} (u : ι → Space 4) : Prop :=
  ∀ i, (u i 2 = 0 ∧ u i 3 = 0) ∨ u i 0 = 0

/-- The area of the pair a, b in the quotient by the line L, with sign. -/
private def ar (a b : Space 3) : ℝ := a 1 * b 2 - a 2 * b 1

/-- The volume of a, b, c in the hyperplane. -/
private noncomputable def vol {β : Type} (v : β → Space 3) (i j k : β) : ℝ :=
  |(Matrix.of ![v i, v j, v k]).det|

/-- The area form of two combinations of members, in the quotient by L. -/
private noncomputable def V2 {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : ℝ :=
  ∑ j, ∑ k, |ar (v j) (v k)| * a j * b k

/-- The volume form of two combinations of members and the sum of all members. -/
private noncomputable def V3 {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, vol v i j k * a i * b j

/-- The area of two plane members. -/
private def pl {α : Type} (d t : α → ℝ) (p q : α) : ℝ := |d p * t q - d q * t p|

/-- The combination of the rows of y with the weights of d. -/
private def mix {α β : Type} [Fintype α] (d : α → ℝ) (y : α → β → ℝ) (j : β) : ℝ :=
  ∑ p, |d p| * y p j

/-- The explicit form in y. The number X is the common value of the pencil equations, and the
number e is the total area of the plane part of the class. -/
private noncomputable def explicit {α β : Type} [Fintype α] [Fintype β] (d t : α → ℝ)
    (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) : ℝ :=
  4 * e * X + ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) -
    2 / (∑ p, |d p|) * (V3 v (mix d y) (mix d y) + ∑ p, (∑ q, pl d t p q) * V2 v (mix d y) (y p))

/-- The equation that determines the number e. -/
private def balance {α β : Type} [Fintype α] [Fintype β] (d t : α → ℝ)
    (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) : Prop :=
  e * V2 v (fun _ => 1) (fun _ => 1) + V3 v (mix d y) (fun _ => 1) = (∑ p, ∑ q, pl d t p q) * X

/-- The last three coordinates. -/
private def low (x : Space 4) : Space 3 := fun i => x i.succ


noncomputable section
open Finset Filter Topology
open scoped Classical
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
/-! ### Coordinates and signs -/

abbrev Quad := Fin 4
abbrev Pt := Space 4
abbrev Mat := Matrix Quad Quad ℝ

def co (M : Mat) (i : Quad) : Pt →ₗ[ℝ] ℝ where
  toFun z := (M.updateRow i z).det
  map_add' z w := Matrix.det_updateRow_add M i z w
  map_smul' t z := Matrix.det_updateRow_smul M i t z

def sig (M : Mat) (z : Pt) (i : Quad) := Real.sign (co M i z * M.det)

lemma sg_mul (a b : ℝ) : Real.sign (a*b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha|ha|ha
  · rcases lt_trichotomy b 0 with hb|hb|hb
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha, Real.sign_of_neg hb]; ring
    · simp [hb]
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb),Real.sign_of_neg ha,Real.sign_of_pos hb];ring
  · simp [ha]
  · rcases lt_trichotomy b 0 with hb|hb|hb
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb),Real.sign_of_pos ha,Real.sign_of_neg hb];ring
    · simp [hb]
    · rw [Real.sign_of_pos (mul_pos ha hb),Real.sign_of_pos ha,Real.sign_of_pos hb];ring

lemma sg_cancel (a b : ℝ) (hb : b ≠ 0) : Real.sign (a*b*b) = Real.sign a := by
  rw [mul_assoc,sg_mul,Real.sign_of_pos (mul_self_pos.mpr hb),mul_one]

lemma sg_abs (a : ℝ) : |a| * Real.sign a = a := by
  rcases lt_trichotomy a 0 with h|h|h
  · rw [abs_of_neg h,Real.sign_of_neg h]; ring
  · simp [h]
  · rw [abs_of_pos h,Real.sign_of_pos h,mul_one]

lemma sig_rep (M : Mat) (z : Pt) (hd : M.det ≠ 0) (c : Quad → ℝ)
    (e : ∑ i, c i • M i = z) (i : Quad) : sig M z i = Real.sign (c i) := by
  subst z
  unfold sig
  change Real.sign ((M.updateRow i _).det * M.det) = _
  rw [Matrix.det_updateRow_sum,smul_eq_mul,sg_cancel _ _ hd]

lemma rep (M : Mat) (z : Pt) (h : M.det ≠ 0) : ∃ c : Quad → ℝ, ∑ i, c i • M i = z := by
  obtain ⟨c,hc⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h))) z
  exact ⟨c,(Matrix.vecMul_eq_sum c M).symm.trans hc⟩

lemma sig_ne (M : Mat) (i : Quad) (z : Pt) (hd : M.det ≠ 0) :
    sig M z i ≠ 0 ↔ co M i z ≠ 0 := by
  simp [sig,Real.sign_eq_zero_iff,hd]

lemma co_self (M : Mat) (i : Quad) : co M i (M i) = M.det := by
  change (M.updateRow i (M i)).det = _
  simp

lemma co_other (M : Mat) {i j : Quad} (h : j ≠ i) : co M i (M j) = 0 := by
  change (M.updateRow i (M j)).det = _
  exact Matrix.det_zero_of_row_eq h (by simp [h])

lemma sg_local {E : Type} [TopologicalSpace E] (f : E → ℝ) (hf : Continuous f) (x : E) :
    ∀ᶠ y in 𝓝 x, Real.sign (f x) ≠ 0 → Real.sign (f y) = Real.sign (f x) := by
  rcases lt_trichotomy (f x) 0 with h|h|h
  · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact fun _ => (Real.sign_of_neg hy).trans (Real.sign_of_neg h).symm
  · simp [h]
  · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact fun _ => (Real.sign_of_pos hy).trans (Real.sign_of_pos h).symm

/- The permutation identity is from @bigdegenenergy's reduction cited above. -/
lemma sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma vsign_perm {ι : Type} (u : ι → Space 4) (ξ : Space 4) (f : Fin 4 → ι)
    (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : vsign u ξ (f ∘ σ) i = vsign u ξ f (σ i) := by
  have h1 : rows u (f ∘ σ) = (rows u f).submatrix σ id := rfl
  have h2 : (rows u (f ∘ σ)).updateRow i ξ = ((rows u f).updateRow (σ i) ξ).submatrix σ id := by
    ext a b
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, σ.injective.eq_iff]
    rfl
  unfold vsign
  rw [h2, h1, Matrix.det_permute, Matrix.det_permute]
  congr 1
  rcases sign_real σ with h | h <;> rw [h] <;> ring

omit [Fintype ι] in
lemma det_perm (u : ι → Pt) (f : Quad → ι) (σ : Equiv.Perm Quad) :
    |(rows u (f ∘ σ)).det| = |(rows u f).det| := by
  have h1 : rows u (f ∘ σ) = (rows u f).submatrix σ id := rfl
  rw [h1,Matrix.det_permute]
  rcases sign_real σ with h|h <;> simp [h]

lemma sum_perm (F : (Quad → ι) → ℝ) (σ : Equiv.Perm Quad) :
    ∑ f, F (f ∘ σ) = ∑ f, F f :=
  (Equiv.arrowCongr σ.symm (Equiv.refl ι)).sum_comp F

/-! ### Cancellation at an individual wall crossing

Keep the last three indices fixed. On their span the other coordinates
are independent of the choice of the first basis vector. Off this span
there is no jump. The jump sum vanishes by the balance of the first index.
-/

def jump (u : ι → Pt) (A B : ι → ι → ℝ) (x z : Pt) (f : Quad → ι) :=
  if vsign u x f 0 = 0 then
    |(rows u f).det| * (vsign u z f 0 * vsign u x f 1 * B (f 0) (f 1)) *
    (A (f 2) (f 3) + vsign u x f 2 * vsign u x f 3 * B (f 2) (f 3))
  else 0

lemma jump_sum (u : ι → Pt) (A B : ι → ι → ℝ) (sB : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (x z : Pt) : ∑ f, jump u A B x z f = 0 := by
  let e : (ι × ι × ι × ι) ≃ (Quad → ι) :=
    { toFun := fun p => ![p.2.2.2,p.1,p.2.1,p.2.2.1]
      invFun := fun f => (f 1,f 2,f 3,f 0)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
  let g (a : ι) : Quad → ι := ![a,b,c,d]
  let M (a : ι) := rows u (g a)
  change ∑ a, jump u A B x z (g a) = 0
  have trivial (a : ι) (ha : (M a).det = 0) : jump u A B x z (g a) = 0 := by
    change (rows u (g a)).det = 0 at ha
    simp [jump,ha]
  by_cases hex : ∃ a, (M a).det ≠ 0 ∧ vsign u x (g a) 0 = 0
  · obtain ⟨r,hr,hx⟩ := hex
    obtain ⟨v,hv⟩ := rep (M r) x hr
    have h0 : v 0 = 0 := by
      apply Real.sign_eq_zero_iff.mp
      rw [← sig_rep (M r) x hr v hv]
      exact hx
    have comb (a : ι) : ∑ i, v i • (M a) i = x := by
      refine Eq.trans (sum_congr rfl fun i _ => ?_) hv
      fin_cases i <;> first | rfl | simp [h0]
    let L := co (M r) 0
    have L0 (a : ι) (w : Pt) : co (M a) 0 w = L w := by
      change ((M a).updateRow 0 w).det = ((M r).updateRow 0 w).det
      congr 1
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply,M,rows,g]
    have Ld (a : ι) : (M a).det = L (u a) := (co_self (M a) 0).symm.trans (L0 a _)
    let C := Real.sign (L z) * Real.sign (v 1) *
      (A c d + Real.sign (v 2) * Real.sign (v 3) * B c d)
    have term (a : ι) : jump u A B x z (g a) = C * L (B b a • u a) := by
      rw [map_smul,smul_eq_mul,← Ld]
      by_cases ha : (M a).det = 0
      · rw [trivial a ha,ha,mul_zero,mul_zero]
      have sg (i : Quad) : vsign u x (g a) i = Real.sign (v i) :=
        sig_rep (M a) x ha v (comb a) i
      have sz : vsign u z (g a) 0 = Real.sign (L z) * Real.sign (M a).det := by
        change sig (M a) z 0 = _
        rw [sig,L0,sg_mul]
      unfold jump
      simp only [sg,h0,Real.sign_zero,if_true,sz]
      change |(M a).det| * (Real.sign (L z) * Real.sign (M a).det *
          Real.sign (v 1) * B a b) *
          (A c d + Real.sign (v 2) * Real.sign (v 3) * B c d) = _
      unfold C
      rw [sB a b]
      linear_combination (Real.sign (L z) * Real.sign (v 1) * B b a *
        (A c d + Real.sign (v 2) * Real.sign (v 3) * B c d)) * sg_abs (M a).det
    simp only [term,← mul_sum,← map_sum,hb,map_zero,mul_zero]
  · refine sum_eq_zero fun a _ => ?_
    by_cases ha : (M a).det = 0
    · exact trivial a ha
    exact if_neg fun ex => hex ⟨a,ha,ex⟩


/-- Centers at which at most one coordinate vanishes on any basis. -/
def SimplePoint (u : ι → Pt) (x : Pt) : Prop :=
  ∀ f, (rows u f).det ≠ 0 → ∀ i j : Quad, i ≠ j →
    vsign u x f i = 0 → vsign u x f j ≠ 0

lemma four (a b c d D : ℝ) (s t : Quad → ℝ)
    (h : ∀ i j, i ≠ j → s i = 0 → s j ≠ 0)
    (h' : ∀ i, s i ≠ 0 → t i = s i) :
    D * ((a+t 0*t 1*b)*(c+t 2*t 3*d)) - D * ((a+s 0*s 1*b)*(c+s 2*s 3*d)) =
      (if s 0 = 0 then D*(t 0*s 1*b)*(c+s 2*s 3*d) else 0) +
      (if s 1 = 0 then D*(t 1*s 0*b)*(c+s 2*s 3*d) else 0) +
      (if s 2 = 0 then D*(t 2*s 3*d)*(a+s 0*s 1*b) else 0) +
      (if s 3 = 0 then D*(t 3*s 2*d)*(a+s 0*s 1*b) else 0) := by
  by_cases h0 : s 0 = 0
  · have h1 := h 0 1 (by decide) h0
    have h2 := h 0 2 (by decide) h0
    have h3 := h 0 3 (by decide) h0
    simp [h0,h1,h2,h3,h' _ h1,h' _ h2,h' _ h3]; ring
  by_cases h1 : s 1 = 0
  · have h2 := h 1 2 (by decide) h1
    have h3 := h 1 3 (by decide) h1
    simp [h0,h1,h2,h3,h' _ h0,h' _ h2,h' _ h3]; ring
  by_cases h2 : s 2 = 0
  · have h3 := h 2 3 (by decide) h2
    simp [h0,h1,h2,h3,h' _ h0,h' _ h1,h' _ h3]; ring
  by_cases h3 : s 3 = 0
  · simp [h0,h1,h2,h3,h' _ h0,h' _ h1,h' _ h2]; ring
  simp [h0,h1,h2,h3,h' _ h0,h' _ h1,h' _ h2,h' _ h3]

def s1 : Equiv.Perm Quad := Equiv.swap 0 1
def s2 : Equiv.Perm Quad := Equiv.swap 0 2 * Equiv.swap 1 3
def s3 : Equiv.Perm Quad := s2 * s1

lemma around (u : ι → Pt) (A B : ι → ι → ℝ) (sB : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (x : Pt) (hx : SimplePoint u x) :
    ∀ᶠ z in 𝓝 x, matHodge u z A B = matHodge u x A B := by
  have loc : ∀ᶠ z in 𝓝 x, ∀ f i, vsign u x f i ≠ 0 → vsign u z f i = vsign u x f i := by
    apply eventually_all.mpr; intro f
    apply eventually_all.mpr; intro i
    exact sg_local (fun w => co (rows u f) i w * (rows u f).det)
      ((co (rows u f) i).continuous_of_finiteDimensional.mul continuous_const) x
  filter_upwards [loc] with z hz
  let J := jump u A B x z
  have hJ : ∑ f, (J f + J (f ∘ s1) + J (f ∘ s2) + J (f ∘ s3)) = 0 := by
    simp only [sum_add_distrib,sum_perm J,show ∑ f, J f = 0 from jump_sum u A B sB hb x z,
      add_zero]
  rw [← sub_eq_zero,matHodge,matHodge,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun f _ => ?_) hJ
  dsimp only [J,jump]
  simp only [det_perm,vsign_perm,Function.comp_apply]
  by_cases h : (rows u f).det = 0
  · simp [h]
  have hv := four (A (f 0) (f 1)) (B (f 0) (f 1)) (A (f 2) (f 3)) (B (f 2) (f 3))
    |(rows u f).det| (vsign u x f) (vsign u z f) (hx f h) (hz f)
  simp only [show s1 0 = 1 from rfl, show s1 1 = 0 from rfl, show s1 2 = 2 from rfl,
    show s1 3 = 3 from rfl, show s2 0 = 2 from rfl,show s2 1 = 3 from rfl,show s2 2 = 0 from rfl,
    show s2 3 = 1 from rfl, show s3 0 = 3 from rfl,show s3 1 = 2 from rfl,show s3 2 = 0 from rfl,
    show s3 3 = 1 from rfl,sB (f 1) (f 0),sB (f 3) (f 2)]
  exact hv


def transversal (u : ι → Pt) (x z : Pt) : Prop :=
  ∀ f, (rows u f).det ≠ 0 → ∀ i j : Quad, i ≠ j →
    co (rows u f) i x * co (rows u f) j z - co (rows u f) j x * co (rows u f) i z ≠ 0

lemma joint (u : ι → Pt) (x y : Pt) (hx : generic u x) (hy : generic u y) :
    ∃ z, transversal u x z ∧ transversal u y z := by
  let I := {a : (Quad → ι) × Quad × Quad //
    (rows u a.1).det ≠ 0 ∧ a.2.1 ≠ a.2.2}
  let src (b : Bool) := if b then x else y
  let L (b : Bool) (a : I) : Pt →ₗ[ℝ] ℝ :=
    let M := rows u a.val.1
    let i := a.val.2.1
    let j := a.val.2.2
    (co M i (src b)) • co M j - (co M j (src b)) • co M i
  have aux : ∃ z, ∀ b a, L b a z ≠ 0 := by
    by_contra h
    push Not at h
    have hc : ⋃ k : Bool × I, (LinearMap.ker (L k.1 k.2) : Set Pt) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨b,a,h⟩ := h z
      exact Set.mem_iUnion.mpr ⟨(b,a),LinearMap.mem_ker.mpr h⟩
    obtain ⟨⟨b,⟨⟨f,i,j⟩,hd,hij⟩⟩,hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
    let M := rows u f
    have hh : generic u (src b) := by cases b <;> [exact hy; exact hx]
    have nz : co M i (src b) ≠ 0 := hh f i hd
    have hz := LinearMap.mem_ker.mp (show M j ∈ LinearMap.ker
        (L b ⟨(f,i,j),hd,hij⟩) by rw [show LinearMap.ker (L b ⟨(f,i,j),hd,hij⟩) = ⊤ from hk];trivial)
    change co M i (src b) * co M j (M j) - co M j (src b) * co M i (M j) = 0 at hz
    rw [co_self,co_other M hij.symm,mul_zero,sub_zero] at hz
    exact mul_ne_zero nz hd hz
  obtain ⟨z,hz⟩ := aux
  exact ⟨z, fun f hd i j hij => hz true ⟨(f,i,j),hd,hij⟩,
    fun f hd i j hij => hz false ⟨(f,i,j),hd,hij⟩⟩

lemma line (u : ι → Pt) (A B : ι → ι → ℝ) (sB : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (x z : Pt) (h : transversal u x z) :
    matHodge u x A B = matHodge u z A B := by
  let p (t : ℝ) := (1-t) • x + t • z
  have cont : Continuous p := by unfold p; fun_prop
  have hs (t : ℝ) : SimplePoint u (p t) := by
    intro f hd i j hij hi hj
    let M := rows u f
    have zi : co M i (p t) = 0 := Classical.byContradiction fun k => (sig_ne M i _ hd).mpr k hi
    have zj : co M j (p t) = 0 := Classical.byContradiction fun k => (sig_ne M j _ hd).mpr k hj
    simp only [p,map_add,map_smul,smul_eq_mul] at zi zj
    apply h f hd i j hij
    change co M i x * co M j z - co M j x * co M i z = 0
    linear_combination (co M j z - co M j x) * zi + (co M i x - co M i z) * zj
  have hl : IsLocallyConstant (fun t => matHodge u (p t) A B) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    exact cont.continuousAt.eventually (around u A B sB hb (p t) (hs t))
  simpa [p] using hl.apply_eq_of_preconnectedSpace 0 1

lemma invariance (u : ι → Pt) (A B : ι → ι → ℝ) (sB : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (x y : Pt) (hx : generic u x) (hy : generic u y) :
    matHodge u x A B = matHodge u y A B := by
  obtain ⟨z,hxz,hyz⟩ := joint u x y hx hy
  exact (line u A B sB hb x z hxz).trans (line u A B sB hb y z hyz).symm

/-! ### Evaluating the walls in a common chamber

The normal, existence of a test point, determinant comparison and grouping
by normalized normals follow the scalar argument of @bigdegenenergy. -/
lemma dot_pos (ν : Space 4) (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

private noncomputable def dotL (ν : Space 4) : Space 4 →ₗ[ℝ] ℝ where
  toFun x := dot ν x
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma exists_eta {ι : Type} [Fintype ι] (u : ι → Space 4) (ν : Space 4) :
    ∃ η, dot ν η = 0 ∧ ∀ i j, η ∉ Submodule.span ℝ {u i, u j} := by
  classical
  set U := LinearMap.ker (dotL ν) with hU
  have hfin : 3 ≤ Module.finrank ℝ U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (dotL ν)
    have h2 : Module.finrank ℝ (LinearMap.range (dotL ν)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (dotL ν))
      rwa [Module.finrank_self] at this
    rw [Module.finrank_fin_fun, ← hU] at h1
    omega
  by_contra hcon
  push Not at hcon
  have hcov : ⋃ p : ι × ι, (((Submodule.span ℝ {u p.1, u p.2}).comap U.subtype : Submodule ℝ U) :
      Set U) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, j, h⟩ := hcon x.1 (LinearMap.mem_ker.1 x.2)
    exact Set.mem_iUnion.2 ⟨(i, j), h⟩
  obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  have hle : U ≤ Submodule.span ℝ {u p.1, u p.2} := by
    intro x hx
    have : (⟨x, hx⟩ : U) ∈ (Submodule.span ℝ {u p.1, u p.2}).comap U.subtype := by
      rw [hp]; trivial
    exact this
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ ({u p.1, u p.2} : Set (Space 4))) ≤ 2 := by
    have h3 := finrank_span_finset_le_card (R := ℝ) ({u p.1, u p.2} : Finset (Space 4))
    have h4 : ((({u p.1, u p.2} : Finset (Space 4))) : Set (Space 4)) = {u p.1, u p.2} := by simp
    unfold Set.finrank at h3
    rw [h4] at h3
    exact h3.trans Finset.card_le_two
  omega

private noncomputable def lastRow (a b c : Space 4) : Space 4 →ₗ[ℝ] ℝ where
  toFun v := (Matrix.of ![a, b, c, v]).det
  map_add' v w := by
    have h : ∀ v, Matrix.of ![a, b, c, v] = (Matrix.of ![a, b, c, 0]).updateRow 3 v := by
      intro v
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply]
    rw [h (v + w), h v, h w]
    exact Matrix.det_updateRow_add _ _ _ _
  map_smul' r v := by
    have h : ∀ v, Matrix.of ![a, b, c, v] = (Matrix.of ![a, b, c, 0]).updateRow 3 v := by
      intro v
      ext i j
      fin_cases i <;> simp [Matrix.updateRow_apply]
    rw [h (r • v), h v]
    exact Matrix.det_updateRow_smul _ _ _ _

/-- The normal vector of the hyperplane spanned by a, b, c. -/
private noncomputable def normal (a b c : Space 4) : Space 4 :=
  fun m => lastRow a b c fun j => if m = j then 1 else 0

lemma dot_normal (a b c x : Space 4) :
    dot (normal a b c) x = (Matrix.of ![a, b, c, x]).det := by
  have h := LinearMap.pi_apply_eq_sum_univ (lastRow a b c) x
  change _ = (lastRow a b c) x
  rw [h]
  unfold dot normal
  exact Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul, mul_comm]

lemma det_ker (a b c z v : Space 4) (hd : (Matrix.of ![a, b, c, z]).det ≠ 0) (ha : dot v a = 0)
    (hb : dot v b = 0) (hc : dot v c = 0) (hz : dot v z = 0) : v = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hd ?_
  have e : ∀ w : Space 4, w ⬝ᵥ v = dot v w := fun w => dotProduct_comm w v
  funext i
  fin_cases i
  · exact (e a).trans ha
  · exact (e b).trans hb
  · exact (e c).trans hc
  · exact (e z).trans hz

/-- For three vectors orthogonal to ν, the determinant depends only on the component along ν. -/
lemma det_comp (a b c w ν : Space 4) (hν : ν ≠ 0) (ha : dot ν a = 0) (hb : dot ν b = 0)
    (hc : dot ν c = 0) :
    (Matrix.of ![a, b, c, w]).det * dot ν ν = dot ν w * (Matrix.of ![a, b, c, ν]).det := by
  have h1 : dotL ν (dot ν ν • w + (-dot ν w) • ν) = 0 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    show dot ν ν * dot ν w + -dot ν w * dot ν ν = 0
    ring
  have h0 : lastRow a b c (dot ν ν • w + (-dot ν w) • ν) = 0 := by
    by_contra hd
    exact hν (det_ker a b c _ ν hd ha hb hc h1)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  change dot ν ν * (Matrix.of ![a, b, c, w]).det + -dot ν w * (Matrix.of ![a, b, c, ν]).det = 0 at h0
  linarith

lemma up0 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 0 x = Matrix.of ![x, b, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up1 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 1 x = Matrix.of ![a, x, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]

def first (M : Mat) (x : Pt) (a b : ℝ) :=
  a + sig M x 0 * sig M x 1 * b

def unitTerm (u : ι → Pt) (A B : ι → ι → ℝ) (ξ z : Pt) (g : Fin 3 → ι) :=
  let M := wallRows u g z
  |M.det| * first M ξ (A (g 0) (g 1)) (B (g 0) (g 1))

omit [Fintype ι] in
/-- Project along z. The first two Cramer signs agree in both bases. -/
lemma project (u : ι → Pt) (g : Fin 3 → ι) (ν z ξ : Pt) (hν : ν ≠ 0)
    (hz : dot ν z = 1) (hg : ∀ p, dot ν (u (g p)) = 0)
    (i : Quad) (hi : i = 0 ∨ i = 1) :
    sig (wallRows u g ν) (ξ - dot ν ξ • z) i = sig (wallRows u g z) ξ i := by
  let η := ξ - dot ν ξ • z
  have hη : dot ν η = 0 := by
    change dotL ν (ξ - dot ν ξ • z) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    change dot ν ξ - dot ν ξ * dot ν z = 0
    rw [hz,mul_one,sub_self]
  have eq : co (wallRows u g z) i η = co (wallRows u g z) i ξ := by
    dsimp only [η]
    rw [map_sub,map_smul]
    have ho : co (wallRows u g z) i z = 0 :=
      co_other (wallRows u g z) (i:=i) (j:=3) (by rcases hi with rfl|rfl <;> decide)
    rw [ho,smul_zero,sub_zero]
  have det : (wallRows u g z).det * dot ν ν = (wallRows u g ν).det := by
    simpa only [hz,one_mul,wallRows] using det_comp _ _ _ z ν hν (hg 0) (hg 1) (hg 2)
  have dc : co (wallRows u g z) i ξ * dot ν ν = co (wallRows u g ν) i η := by
    rw [← eq]
    change ((wallRows u g z).updateRow i η).det * _ = ((wallRows u g ν).updateRow i η).det
    rcases hi with rfl|rfl
    · simp only [wallRows,up0]
      simpa only [hz,one_mul] using det_comp _ _ _ z ν hν hη (hg 1) (hg 2)
    · simp only [wallRows,up1]
      simpa only [hz,one_mul] using det_comp _ _ _ z ν hν (hg 0) hη (hg 2)
  change sig _ η _ = _
  rw [sig,← det,← dc,mul_mul_mul_comm,sg_mul,Real.sign_of_pos (mul_self_pos.mpr
    (dot_pos ν hν).ne'),mul_one]
  rfl

lemma wall_probe (u : ι → Pt) (A B : ι → ι → ℝ) (hw : wallZero u A B) (ξ : Pt)
    (hξ : generic u ξ) (r : ι) (ν : Pt) (hz : dot ν (u r) = 1) :
    ∑ g : Fin 3 → ι, (if ∀ p, dot ν (u (g p)) = 0 then unitTerm u A B ξ (u r) g else 0) = 0 := by
  have hν : ν ≠ 0 := by rintro rfl; simp [dot] at hz
  have hp := dot_pos ν hν
  let η := ξ - dot ν ξ • u r
  obtain ⟨w,hw0,hout⟩ := exists_eta u ν
  let x (t : ℝ) := η + t • w
  have cx : Continuous x := by unfold x; fun_prop
  have ne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, x t ∉ Submodule.span ℝ {u i,u j} := by
    apply eventually_all.mpr;intro i
    apply eventually_all.mpr;intro j
    let U := Submodule.span ℝ {u i,u j}
    by_cases he : η ∈ U
    · filter_upwards [self_mem_nhdsWithin] with t ht using fun h =>
        hout i j (by
          have hh := U.sub_mem (show η + t • w ∈ U from h) he
          rw [add_sub_cancel_left] at hh
          exact (U.smul_mem_iff (show t ≠ 0 from (show 0 < t from ht).ne')).mp hh)
    · have hc := U.closed_of_finiteDimensional
      exact (cx.continuousAt.eventually (hc.isOpen_compl.eventually_mem
        (show x 0 ∈ (U : Set Pt)ᶜ by simpa [x] using he))).filter_mono nhdsWithin_le_nhds
  have signs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (g : Fin 3 → ι) (i : Quad),
      sig (wallRows u g ν) η i ≠ 0 →
      sig (wallRows u g ν) (x t) i = sig (wallRows u g ν) η i := by
    apply eventually_all.mpr;intro g
    apply eventually_all.mpr;intro i
    let M := wallRows u g ν
    have h := sg_local (fun t => co M i (x t) * M.det)
      (((co M i).continuous_of_finiteDimensional.comp cx).mul continuous_const) 0
    have h0 : x 0 = η := by simp [x]
    rw [h0] at h
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,st⟩ := (ne.and signs).exists
  have hx : dot ν (x t) = 0 := by
    change dotL ν (ξ - dot ν ξ • u r + t • w) = 0
    rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change dot ν ξ - dot ν ξ * dot ν (u r) + t * dot ν w = 0
    rw [hz,hw0];ring
  apply mul_right_cancel₀ hp.ne'
  rw [zero_mul]
  have hz0 := hw ν hν (x t) hx fun i j _ _ => ht i j
  refine Eq.trans ?_ hz0
  rw [sum_mul,wallSum]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ p, dot ν (u (g p)) = 0
  · rw [if_pos hg,if_pos hg]
    have hd : (wallRows u g (u r)).det * dot ν ν = (wallRows u g ν).det := by
      simpa only [hz,one_mul,wallRows] using det_comp _ _ _ (u r) ν hν (hg 0) (hg 1) (hg 2)
    simp only [unitTerm,← hd,abs_mul,abs_of_pos hp]
    by_cases hd0 : (wallRows u g (u r)).det = 0
    · simp [hd0]
    have he (i : Quad) (hi : i = 0 ∨ i = 1) :
        wallSign u g ν (x t) i = sig (wallRows u g (u r)) ξ i := by
      let f : Quad → ι := ![g 0,g 1,g 2,r]
      have hf : rows u f = wallRows u g (u r) := by ext a b; fin_cases a <;> rfl
      have hn : co (wallRows u g (u r)) i ξ ≠ 0 := by rw [← hf];exact hξ f i (by rwa [hf])
      have pr := project u g ν (u r) ξ hν hz hg i hi
      exact (st g i (pr ▸ (sig_ne _ _ _ hd0).mpr hn)).trans pr
    rw [he 0 (.inl rfl),he 1 (.inr rfl)]
    unfold first;ring
  · rw [if_neg hg,if_neg hg,zero_mul]

lemma probes_zero (u : ι → Pt) (A B : ι → ι → ℝ) (hw : wallZero u A B) (ξ : Pt)
    (hξ : generic u ξ) (r : ι) : ∑ g, unitTerm u A B ξ (u r) g = 0 := by
  let z := u r
  have bad (g) (h : (wallRows u g z).det = 0) : unitTerm u A B ξ (u r) g = 0 := by
    simp only [unitTerm, show (wallRows u g (u r)).det = 0 from h,abs_zero,zero_mul]
  set d : (Fin 3 → ι) → ℝ := fun g => (Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det with hd
  set f : (Fin 3 → ι) → Space 4 := fun g => (d g)⁻¹ • normal (u (g 0)) (u (g 1)) (u (g 2)) with hf
  have dsm : ∀ (r : ℝ) (v w : Space 4), dot (r • v) w = r * dot v w := fun r v w => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have fz : ∀ g, d g ≠ 0 → dot (f g) z = 1 := fun g h => by
    simp only [hf]
    rw [dsm, dot_normal]; exact inv_mul_cancel₀ h
  have fu : ∀ g p, dot (f g) (u (g p)) = 0 := by
    intro g p
    simp only [hf]
    rw [dsm, dot_normal]
    have : (Matrix.of ![u (g 0), u (g 1), u (g 2), u (g p)]).det = 0 := by
      fin_cases p
      · exact Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl
    rw [this, mul_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f)
    (fun g hg => Finset.mem_image_of_mem f hg)]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨g₀, -, hg₀⟩ := Finset.mem_image.1 hν
  by_cases h0 : d g₀ = 0
  · have hν0 : ν = 0 := by rw [← hg₀]; simp only [hf]; rw [h0, inv_zero, zero_smul]
    refine Finset.sum_eq_zero fun g hg => ?_
    have h1 : f g = 0 := (Finset.mem_filter.1 hg).2.trans hν0
    have h2 : d g = 0 := by
      by_contra h
      have := fz g h
      rw [h1] at this
      simp [dot] at this
    exact bad g h2
  have hz : dot ν z = 1 := by rw [← hg₀]; exact fz g₀ h0
  refine Eq.trans ?_ (wall_probe u A B hw ξ hξ r ν hz)
  rw [sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : f g = ν
  · rw [if_pos hg,if_pos fun p => by rw [← hg];exact fu g p]
  rw [if_neg hg]
  by_cases hc : ∀ p, dot ν (u (g p)) = 0
  · rw [if_pos hc]
    apply Eq.symm
    apply bad
    by_contra h
    refine hg (sub_eq_zero.1 ?_)
    have dsub : ∀ w : Space 4, dot (f g - ν) w = dot (f g) w - dot ν w := fun w => by
      simp [dot, sub_mul, Finset.sum_sub_distrib]
    exact det_ker _ _ _ z _ h (by rw [dsub, fu g 0, hc 0, sub_zero])
      (by rw [dsub, fu g 1, hc 1, sub_zero]) (by rw [dsub, fu g 2, hc 2, sub_zero])
      (by rw [dsub, fz g h, hz, sub_self])
  exact (if_neg hc).symm


/-! ### Splitting the two pairs -/

def D (a b c d : Pt) := (Matrix.of ![a,b,c,d]).det
def signAt (ξ a b c d : Pt) := Real.sign (D ξ b c d * D a b c d)
def G (u : ι → Pt) (ξ : Pt) (A B : ι → ι → ℝ) (a b c d : ι) :=
  A a b + signAt ξ (u a) (u b) (u c) (u d) * signAt ξ (u b) (u a) (u c) (u d) * B a b
def piece (u : ι → Pt) (ξ : Pt) (A B : ι → ι → ℝ) (a b c d : ι) :=
  |D (u a) (u b) (u c) (u d)| * G u ξ A B a b c d
def score (u : ι → Pt) (ξ : Pt) (A B : ι → ι → ℝ) (a b c d : ι) :=
  piece u ξ A B a b c d * G u ξ A B c d a b

lemma expandD (a b c d : Pt) : D a b c d =
    a 0 * (Matrix.of ![low b, low c, low d]).det -
    b 0 * (Matrix.of ![low a, low c, low d]).det +
    c 0 * (Matrix.of ![low a, low b, low d]).det -
    d 0 * (Matrix.of ![low a, low b, low c]).det := by
  unfold D
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, low]
  ring
lemma det3 (a b c : Space 3) : (Matrix.of ![a, b, c]).det =
    a 0 * ar b c - b 0 * ar a c + c 0 * ar a b := by
  rw [Matrix.det_fin_three]
  simp [ar]
  ring

lemma vol_s1 {ι : Type} (v : ι → Space 3) (i j k : ι) : vol v i j k = vol v j i k := by
  unfold vol
  rw [← abs_neg]; congr 1
  simp only [det3, ar]; ring

lemma vol_s2 {ι : Type} (v : ι → Space 3) (i j k : ι) : vol v i j k = vol v i k j := by
  unfold vol
  rw [← abs_neg]; congr 1
  simp only [det3, ar]; ring

lemma vol_nn {ι : Type} (v : ι → Space 3) (i j k : ι) : 0 ≤ vol v i j k := abs_nonneg _

lemma ar_symm (a b : Space 3) : |ar a b| = |ar b a| := by
  rw [← abs_neg]; congr 1; unfold ar; ring

lemma D_left (a b c d : Pt) : D b a c d = -D a b c d := by
  simp only [expandD,det3,ar];ring
lemma D_right (a b c d : Pt) : D a b d c = -D a b c d := by
  simp only [expandD,det3,ar];ring
lemma D_flip (a b c d : Pt) : D c d a b = D a b c d := by
  simp only [expandD,det3,ar];ring
lemma D_mid (a b c d : Pt) : D a c b d = -D a b c d := by
  simp only [expandD,det3,ar];ring

section
variable (u : ι → Pt) (ξ : Pt) (A B : ι → ι → ℝ)
omit [Fintype ι] in
lemma rows4 (a b c d : ι) : rows u ![a,b,c,d] = Matrix.of ![u a,u b,u c,u d] := by
  ext i j; fin_cases i <;> rfl
omit [Fintype ι] in
lemma G_eq (a b c d : ι) :
    G u ξ A B a b c d =
    A a b + vsign u ξ ![a,b,c,d] 0 * vsign u ξ ![a,b,c,d] 1 * B a b := by
  simp only [vsign,rows4,up0,up1]
  rw [G,signAt,signAt,D_left (u a) (u b),D_left (u a) ξ,neg_mul_neg]
  rfl

omit [Fintype ι] in
lemma piece_eq (a b c d : ι) :
    unitTerm u A B ξ (u d) ![a,b,c] = piece u ξ A B a b c d := by
  rw [piece,G_eq]
  simp only [vsign,rows4]
  rfl

omit [Fintype ι] in
lemma G_left (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i) (a b c d : ι) :
    G u ξ A B b a c d = G u ξ A B a b c d := by
  unfold G; rw [sa b a,sb b a,mul_comm (signAt ..)]

omit [Fintype ι] in
lemma G_right (a b c d : ι) : G u ξ A B a b d c = G u ξ A B a b c d := by
  unfold G signAt
  rw [D_right _ _ (u c) (u d),D_right _ _ (u c) (u d),D_right _ _ (u c) (u d),
    D_right _ _ (u c) (u d),neg_mul_neg,neg_mul_neg]

omit [Fintype ι] in
lemma piece_symm (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i) (a b c d : ι) :
    piece u ξ A B b a c d = piece u ξ A B a b c d := by
  rw [piece,piece,D_left,abs_neg,G_left u ξ A B sa sb]

omit [Fintype ι] in
lemma piece_right (a b c d : ι) : piece u ξ A B a b d c = piece u ξ A B a b c d := by
  rw [piece,piece,D_right,abs_neg,G_right]

omit [Fintype ι] in
lemma score_symm (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i) (a b c d : ι) :
    score u ξ A B b a c d = score u ξ A B a b c d := by
  rw [score,score,piece_symm u ξ A B sa sb,G_right]

omit [Fintype ι] in
lemma score_flip (a b c d : ι) : score u ξ A B c d a b = score u ξ A B a b c d := by
  unfold score piece;rw [D_flip];ring

lemma total_score :
    matHodge u ξ A B = ∑ a, ∑ b, ∑ c, ∑ d, score u ξ A B a b c d := by
  let e : (ι × ι × ι × ι) ≃ (Quad → ι) :=
    { toFun := fun p => ![p.1,p.2.1,p.2.2.1,p.2.2.2]
      invFun := fun f => (f 0,f 1,f 2,f 3)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  unfold matHodge
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  have h : (![c,d,a,b] : Quad → ι) = ![a,b,c,d] ∘ s2 := by funext i;fin_cases i <;> rfl
  change |(rows u ![a,b,c,d]).det| * ((A a b + vsign u ξ ![a,b,c,d] 0 * vsign u ξ ![a,b,c,d] 1 * B a b) *
    (A c d + vsign u ξ ![a,b,c,d] 2 * vsign u ξ ![a,b,c,d] 3 * B c d)) = _
  rw [rows4,score,piece,G_eq,G_eq,h,vsign_perm,vsign_perm,← mul_assoc]
  rfl
end


/-- Move off the exceptional hyperplanes without disturbing any strict signs. -/
lemma perturb (u : ι → Pt) (ξ : Pt) (hξ : generic u ξ) (z : Pt) :
    ∃ w, generic u w ∧ ∀ a b c d,
      signAt z (u a) (u b) (u c) (u d) ≠ 0 →
      signAt w (u a) (u b) (u c) (u d) = signAt z (u a) (u b) (u c) (u d) := by
  let w (t : ℝ) := z + t • ξ
  have cw : Continuous w := by unfold w;fun_prop
  have h0 : w 0 = z := by simp [w]
  have gen : ∀ᶠ t in 𝓝[>] (0:ℝ), generic u (w t) := by
    unfold generic
    apply eventually_all.mpr;intro f
    apply eventually_all.mpr;intro i
    by_cases hd : (rows u f).det = 0
    · exact Eventually.of_forall fun _ e => (e hd).elim
    let L := co (rows u f) i
    have hL : L ξ ≠ 0 := hξ f i hd
    by_cases hl : L z = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      change L (z + t • ξ) ≠ 0
      rw [map_add,map_smul,smul_eq_mul,hl,zero_add]
      exact mul_ne_zero (show 0 < t from ht).ne' hL
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), L (w t) ≠ 0 :=
      (L.continuous_of_finiteDimensional.comp cw).continuousAt.eventually
        (eventually_ne_nhds (by simpa only [Function.comp_apply,h0] using hl))
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ f : Quad → ι, sig (rows u f) z 0 ≠ 0 →
      sig (rows u f) (w t) 0 = sig (rows u f) z 0 := by
    refine eventually_all.mpr fun f => ?_
    let M := rows u f
    have e := sg_local (fun t => co M 0 (w t) * M.det)
        (((co M 0).continuous_of_finiteDimensional.comp cw).mul continuous_const) 0
    rw [h0] at e;exact e
  obtain ⟨t,gt,kt⟩ := (gen.and (keep.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_,gt,fun a b c d => ?_⟩
  have h := kt ![a,b,c,d]
  simp only [sig,rows4,co,LinearMap.coe_mk,AddHom.coe_mk,up0] at h
  exact h


/-! ### Choosing a direction close to the common line -/

def flat (a b : ℝ) : Pt := ![a,b,0,0]
def lift3 (x : Space 3) : Pt := ![0,x 0,x 1,x 2]
def eye (s T : ℝ) : Pt := ![1,T,1,s]
def hgt (s : ℝ) (x : Space 3) := x 2 - s*x 1
def wedge (a b c d : ℝ) := a*d - c*b
def tri (x y z : Space 3) := (Matrix.of ![x,y,z]).det
def tip (s : ℝ) (x y : Space 3) := y 0*hgt s x - x 0*hgt s y
def ray (s : ℝ) (x y z : Space 3) :=
  Real.sign (if ar y z = 0 then tip s y z else ar y z) * Real.sign (tri x y z)

lemma lead (a b : ℝ) (ha : a ≠ 0) :
    ∀ᶠ T in atTop, Real.sign (a*T+b) = Real.sign a := by
  filter_upwards [eventually_gt_atTop (-b/a)] with t ht
  rcases ha.lt_or_gt with h|h
  · have hh := (div_lt_iff_of_neg h).mp ht
    rw [Real.sign_of_neg h,Real.sign_of_neg (by linarith : a*t+b < 0)]
  · have hh := (div_lt_iff₀ h).mp ht
    rw [Real.sign_of_pos h,Real.sign_of_pos (by linarith : 0 < a*t+b)]

lemma sg_neg (x : ℝ) : Real.sign (-x) = - Real.sign x := by
  rw [← neg_one_mul,sg_mul,Real.sign_of_neg (by norm_num : (-1:ℝ)<0),neg_one_mul]

lemma sg_sq (x : ℝ) (hx : x ≠ 0) : Real.sign x * Real.sign x = 1 := by
  rw [← sg_mul,Real.sign_of_pos (mul_self_pos.mpr hx)]

lemma td_ne (s : ℝ) (x y z : Space 3) (he : ar y z = 0)
    (hy : hgt s y = 0 → y 1 = 0 ∧ y 2 = 0)
    (hz : hgt s z = 0 → z 1 = 0 ∧ z 2 = 0) (hd : tri x y z ≠ 0) :
    tip s y z ≠ 0 := by
  intro ht
  have A : tri x y z * hgt s y = 0 := by
    unfold tri; rw [det3]
    unfold tip hgt at ht; unfold hgt; unfold ar at *
    linear_combination (x 0*(y 2-s*y 1)-y 0*(x 2-s*x 1))*he + (x 1*y 2-x 2*y 1)*ht
  have C : tri x y z * hgt s z = 0 := by
    unfold tri; rw [det3]
    unfold tip hgt at ht; unfold hgt; unfold ar at *
    linear_combination (x 0*(z 2-s*z 1)-z 0*(x 2-s*x 1))*he + (x 1*z 2-x 2*z 1)*ht
  obtain ⟨a,b⟩ := hy ((mul_eq_zero.mp A).resolve_left hd)
  obtain ⟨c,d⟩ := hz ((mul_eq_zero.mp C).resolve_left hd)
  exact hd (by simp [tri,det3,ar,a,b,c,d])

lemma D0 (a b c d : Space 3) : D (lift3 a) (lift3 b) (lift3 c) (lift3 d) = 0 := by
  simp [expandD,lift3]
lemma D1 (a b : ℝ) (x y z : Space 3) :
    D (flat a b) (lift3 x) (lift3 y) (lift3 z) = a * tri x y z := by
  simp [expandD,tri,det3,low,ar,lift3,flat]
lemma D2 (a b c d : ℝ) (x y : Space 3) :
    D (flat a b) (flat c d) (lift3 x) (lift3 y) = wedge a b c d * ar x y := by
  simp [expandD,det3,low,ar,lift3,flat,wedge];ring
lemma D3 (a b c d e f : ℝ) (x : Pt) :
    D (flat a b) (flat c d) (flat e f) x = 0 := by
  simp [expandD,det3,low,ar,flat]
lemma ED1 (s T : ℝ) (x y z : Space 3) :
    D (eye s T) (lift3 x) (lift3 y) (lift3 z) = tri x y z := by
  simp [expandD,tri,det3,low,ar,lift3,eye]
lemma ED2 (s T c d : ℝ) (x y : Space 3) :
    D (eye s T) (flat c d) (lift3 x) (lift3 y) =
      -c * ar x y * T + (d * ar x y - c * tip s x y) := by
  simp [expandD,det3,low,ar,lift3,flat,eye,tip,hgt];ring
lemma ED3 (s T a b c d : ℝ) (x : Space 3) :
    D (eye s T) (lift3 x) (flat a b) (flat c d) =
      wedge a b c d * hgt s x := by
  simp [expandD,det3,low,ar,lift3,flat,eye,hgt,wedge];ring

lemma sg1 (s T a b : ℝ) (x y z : Space 3) (hd : tri x y z ≠ 0) :
    signAt (eye s T) (flat a b) (lift3 x) (lift3 y) (lift3 z) = Real.sign a := by
  rw [signAt,ED1,D1,show tri x y z * (a * tri x y z) = a * tri x y z * tri x y z by ring,
    sg_cancel _ _ hd]

lemma sg2 (s a b c d : ℝ) (x y : Space 3) (hc : c ≠ 0) (hr : ar x y ≠ 0) :
    ∀ᶠ T in atTop, signAt (eye s T) (flat a b) (flat c d) (lift3 x) (lift3 y) =
      -Real.sign c * Real.sign (wedge a b c d) := by
  filter_upwards [lead _ (d * ar x y - c * tip s x y) (mul_ne_zero (neg_ne_zero.mpr hc) hr)]
    with T hT
  rw [signAt,ED2,D2,sg_mul,hT,sg_mul,sg_neg,sg_mul,mul_mul_mul_comm,sg_sq _ hr,mul_one]

lemma sg3 (s T a b c d : ℝ) (x y : Space 3) (hk : wedge a b c d ≠ 0) :
    signAt (eye s T) (lift3 x) (lift3 y) (flat a b) (flat c d) =
      Real.sign (hgt s y) * Real.sign (ar x y) := by
  rw [signAt,ED3,D_flip,D2,mul_mul_mul_comm,sg_mul,Real.sign_of_pos (mul_self_pos.mpr hk),
    one_mul,sg_mul]

lemma sg4 (s a b : ℝ) (x y z : Space 3) (ha : a ≠ 0) :
    ∀ᶠ T in atTop, signAt (eye s T) (lift3 x) (flat a b) (lift3 y) (lift3 z) =
      ray s x y z := by
  by_cases he : ar y z = 0
  · refine Eventually.of_forall fun T => ?_
    rw [signAt,ED2,D_left,D1,he,mul_zero,zero_mul,zero_add,mul_zero,zero_sub,neg_mul_neg,
      mul_mul_mul_comm,sg_mul,Real.sign_of_pos (mul_self_pos.mpr ha),one_mul,sg_mul,ray,if_pos he]
  filter_upwards [lead _ (b * ar y z - a * tip s y z) (mul_ne_zero (neg_ne_zero.mpr ha) he)]
    with T hT
  rw [signAt,ED2,D_left,D1,sg_mul,hT,sg_mul,sg_neg,sg_neg,sg_mul,neg_mul,neg_mul_neg,
    mul_mul_mul_comm,sg_sq _ ha,one_mul,ray,if_neg he]


structure Split (u : ι → Pt) (P : α → ι) (Q : β → ι)
    (d t : α → ℝ) (v : β → Space 3) : Prop where
  part (f : ι → ℝ) : ∑ i, f i = (∑ p, f (P p)) + ∑ j, f (Q j)
  point (p) : u (P p) = flat (d p) (t p)
  high (j) : u (Q j) = lift3 (v j)
  nz (p) : d p ≠ 0

def slopes (s : ℝ) (v : β → Space 3) :=
  ∀ i, hgt s (v i) = 0 → v i 1 = 0 ∧ v i 2 = 0

structure Chamber (d t : α → ℝ) (v : β → Space 3) (s : ℝ) (x : Pt) : Prop where
  good : slopes s v
  single (p : α) (i j k : β) : tri (v i) (v j) (v k) ≠ 0 →
    signAt x (flat (d p) (t p)) (lift3 (v i)) (lift3 (v j)) (lift3 (v k)) = Real.sign (d p)
  double (p q : α) (i j : β) : wedge (d p) (t p) (d q) (t q) ≠ 0 → ar (v i) (v j) ≠ 0 →
    signAt x (flat (d p) (t p)) (flat (d q) (t q)) (lift3 (v i)) (lift3 (v j)) =
      -Real.sign (d q) * Real.sign (wedge (d p) (t p) (d q) (t q))
  lowPair (p q : α) (i j : β) : wedge (d p) (t p) (d q) (t q) ≠ 0 → ar (v i) (v j) ≠ 0 →
    signAt x (lift3 (v i)) (lift3 (v j)) (flat (d p) (t p)) (flat (d q) (t q)) =
      Real.sign (hgt s (v j)) * Real.sign (ar (v i) (v j))
  lowOne (p : α) (i j k : β) : tri (v i) (v j) (v k) ≠ 0 →
    signAt x (lift3 (v i)) (flat (d p) (t p)) (lift3 (v j)) (lift3 (v k)) =
      ray s (v i) (v j) (v k)

lemma choose_eye {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
    (S : Split u P Q d t v) (ξ : Pt) (hξ : generic u ξ) :
    ∃ (s : ℝ) (x : Pt), generic u x ∧ Chamber d t v s x := by
  obtain ⟨s,hs⟩ := Infinite.exists_notMem_finset (univ.image fun i => v i 2 / v i 1)
  have hh : slopes s v := by
    intro i h
    unfold hgt at h
    by_cases he : v i 1 = 0
    · exact ⟨he,by simpa [he] using h⟩
    exact (hs (mem_image.mpr ⟨i,mem_univ _,(div_eq_iff he).mpr (sub_eq_zero.mp h)⟩)).elim
  have h2 : ∀ᶠ T in atTop, ∀ p q i j, ar (v i) (v j) ≠ 0 →
      signAt (eye s T) (flat (d p) (t p)) (flat (d q) (t q)) (lift3 (v i)) (lift3 (v j)) =
        -Real.sign (d q) * Real.sign (wedge (d p) (t p) (d q) (t q)) := by
    simp only [eventually_all]
    exact fun p q i j h => sg2 _ _ _ _ _ _ _ (S.nz q) h
  have h4 : ∀ᶠ T in atTop, ∀ p i j k,
      signAt (eye s T) (lift3 (v i)) (flat (d p) (t p)) (lift3 (v j)) (lift3 (v k)) =
        ray s (v i) (v j) (v k) := by
    simp only [eventually_all]
    exact fun p i j k => sg4 _ _ _ _ _ _ (S.nz p)
  obtain ⟨T,t2,t4⟩ := (h2.and h4).exists
  obtain ⟨x,gx,kx⟩ := perturb u ξ hξ (eye s T)
  have keep (a b c e : ι) (r : ℝ) (hr : r ≠ 0) (h : signAt (eye s T) (u a) (u b) (u c) (u e) = r) :
      signAt x (u a) (u b) (u c) (u e) = r :=
    (kx _ _ _ _ (by rwa [h])).trans h
  refine ⟨s,x,gx,hh,?_,?_,?_,?_⟩
  · intro p i j k h
    have h0 := keep (P p) (Q i) (Q j) (Q k)
    simp only [S.point,S.high] at h0
    exact h0 _ (mt Real.sign_eq_zero_iff.mp (S.nz p)) (sg1 _ _ _ _ _ _ _ h)
  · intro p q i j hk hr
    have h0 := keep (P p) (P q) (Q i) (Q j)
    simp only [S.point,S.high] at h0
    exact h0 _ (mul_ne_zero (neg_ne_zero.mpr (mt Real.sign_eq_zero_iff.mp (S.nz q)))
      (mt Real.sign_eq_zero_iff.mp hk)) (t2 p q i j hr)
  · intro p q i j hk hr
    have h0 := keep (Q i) (Q j) (P p) (P q)
    simp only [S.point,S.high] at h0
    have hj : hgt s (v j) ≠ 0 := fun h => hr (by simp [ar,(hh j h).1,(hh j h).2])
    exact h0 _ (mul_ne_zero (mt Real.sign_eq_zero_iff.mp hj) (mt Real.sign_eq_zero_iff.mp hr))
      (sg3 _ _ _ _ _ _ _ _ hk)
  · intro p i j k hd
    have h0 := keep (Q i) (P p) (Q j) (Q k)
    simp only [S.point,S.high] at h0
    refine h0 _ (mul_ne_zero (mt Real.sign_eq_zero_iff.mp ?_) (mt Real.sign_eq_zero_iff.mp hd))
      (t4 p i j k)
    split_ifs with he
    · exact td_ne s _ _ _ he (hh j) (hh k) hd
    exact he


/-! ### Local contributions on the two types of bases -/

def pp (d : α → ℝ) (P : α → ι) (A B : ι → ι → ℝ) (p q : α) :=
  A (P p) (P q) - Real.sign (d p)*Real.sign (d q)*B (P p) (P q)

def tt (s : ℝ) (v : β → Space 3) (Q : β → ι) (A B : ι → ι → ℝ) (i j : β) :=
  A (Q i) (Q j) - Real.sign (hgt s (v i))*Real.sign (hgt s (v j))*B (Q i) (Q j)

def tb (s : ℝ) (v : β → Space 3) (Q : β → ι) (A B : ι → ι → ℝ) (i j k : β) :=
  A (Q i) (Q j) + ray s (v i) (v j) (v k)*ray s (v j) (v i) (v k)*B (Q i) (Q j)

def pt (P : α → ι) (Q : β → ι) (A : ι → ι → ℝ) (p : α) (i : β) := 2 * A (P p) (Q i)

def corr (s : ℝ) (d t : α → ℝ) (v : β → Space 3) (p q : α) (i j : β) :=
  -Real.sign (d q) * Real.sign (hgt s (v j)) *
    Real.sign (wedge (d p) (t p) (d q) (t q)) * Real.sign (ar (v i) (v j))

def err (s : ℝ) (d : α → ℝ) (v : β → Space 3) (m : α → β → ℝ) (p : α) (i : β) :=
  Real.sign (d p) * Real.sign (hgt s (v i)) * m p i

section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)

include S C
lemma pp_value (p q : α) (i j : β) (hk : wedge (d p) (t p) (d q) (t q) ≠ 0)
    (hr : ar (v i) (v j) ≠ 0) :
    G u x A B (P p) (P q) (Q i) (Q j) = pp d P A B p q := by
  have ne : wedge (d q) (t q) (d p) (t p) = -wedge (d p) (t p) (d q) (t q) := by unfold wedge;ring
  rw [G,S.point,S.point,S.high,S.high,C.double p q i j hk hr,
    C.double q p i j (by rw [ne];exact neg_ne_zero.mpr hk) hr,ne,sg_neg,pp]
  linear_combination -(Real.sign (d p)*Real.sign (d q)*B (P p) (P q)) * sg_sq _ hk

lemma tt_value (p q : α) (i j : β) (hk : wedge (d p) (t p) (d q) (t q) ≠ 0)
    (hr : ar (v i) (v j) ≠ 0) :
    G u x A B (Q i) (Q j) (P p) (P q) = tt s v Q A B i j := by
  have ne : ar (v j) (v i) = -ar (v i) (v j) := by unfold ar;ring
  rw [G,S.point,S.point,S.high,S.high,C.lowPair p q i j hk hr,
    C.lowPair p q j i hk (by rw [ne];exact neg_ne_zero.mpr hr),ne,sg_neg,tt]
  linear_combination -(Real.sign (hgt s (v i))*Real.sign (hgt s (v j))*B (Q i) (Q j)) * sg_sq _ hr

lemma cross_value (p q : α) (i j : β) (hk : wedge (d p) (t p) (d q) (t q) ≠ 0)
    (hr : ar (v i) (v j) ≠ 0) :
    2 * G u x A B (P p) (Q i) (P q) (Q j) =
    pt P Q A p i + corr s d t v p q i j * pt P Q B p i := by
  have c1 (a b c e : Pt) : signAt x a c b e = signAt x a b c e := by
    unfold signAt;rw [D_mid,D_mid a b c e,neg_mul_neg]
  have c2 (a b c e : Pt) : signAt x a c e b = signAt x a b c e := by
    rw [show signAt x a c e b = signAt x a c b e by
        unfold signAt;rw [D_right,D_right a c b e,neg_mul_neg], c1]
  rw [G,S.point,S.point,S.high,S.high,c1 _ (flat (d q) (t q)),c2 (lift3 (v i)) (lift3 (v j)),
    C.double p q i j hk hr,C.lowPair p q i j hk hr]
  unfold pt corr;ring

lemma tb_value (p : α) (i j k : β) (h : tri (v i) (v j) (v k) ≠ 0) :
    G u x A B (Q i) (Q j) (P p) (Q k) = tb s v Q A B i j k := by
  have hj : tri (v j) (v i) (v k) ≠ 0 := by
    have h' : vol v j i k ≠ 0 := by rw [vol_s1]; exact abs_ne_zero.mpr h
    exact abs_ne_zero.mp h'
  have c1 (a b c e : Pt) : signAt x a c b e = signAt x a b c e := by
    unfold signAt;rw [D_mid,D_mid a b c e,neg_mul_neg]
  rw [G,S.point,S.high,S.high,S.high,c1,c1 (lift3 (v j)),C.lowOne p i j k h,
    C.lowOne p j i k hj,tb]

lemma pt_value (p : α) (i j k : β) (h : tri (v i) (v j) (v k) ≠ 0) :
    2 * G u x A B (P p) (Q i) (Q j) (Q k) =
    pt P Q A p i + Real.sign (d p) * ray s (v i) (v j) (v k) * pt P Q B p i := by
  rw [G,S.point,S.high,S.high,S.high,C.single p i j k h,C.lowOne p i j k h]
  unfold pt;ring
end

/-! ### Splitting sums and using the balance equations -/

def row (v : β → Space 3) (a : β → ℝ) (j : β) := ∑ i, |ar (v i) (v j)| * a i

def mass (v : β → Space 3) (b : β → β → ℝ) := ∑ i, ∑ j, |ar (v i) (v j)| * b i j

def area (d t : α → ℝ) (c : α → α → ℝ) := ∑ p, ∑ q, pl d t p q * c p q

lemma row_eval (v : β → Space 3) (a b : β → ℝ) :
    ∑ j, row v a j * b j = V2 v a b := by
  simp only [row,sum_mul,V2]
  rw [sum_comm]

lemma V2_symm {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : V2 v a b = V2 v b a := by
  unfold V2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [ar_symm]; ring

lemma V2_sum {α β : Type} [Fintype α] [Fintype β] (v : β → Space 3) (c : α → ℝ) (y : α → β → ℝ)
    (b : β → ℝ) : V2 v (fun j => ∑ p, c p * y p j) b = ∑ p, c p * V2 v (y p) b := by
  unfold V2
  have h : ∀ p, c p * ∑ j, ∑ k, |ar (v j) (v k)| * y p j * b k =
      ∑ j, ∑ k, c p * (|ar (v j) (v k)| * y p j * b k) := fun p => by simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ => h p]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

section
variable (d t : α → ℝ) (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) (B : β → ℝ)

def mixedBlock (a b : ℝ) (j : β) :=
  |a| * B j + ∑ p, |d p*b-a*t p| * row v (y p) j

def highBlock (i j : β) :=
  e * |ar (v i) (v j)| + ∑ k, vol v i j k * mix d y k

lemma mixed_eval (a b : ℝ) (w : β → ℝ) :
    ∑ j, mixedBlock d t v y B a b j * w j =
      |a| * (∑ j, B j * w j) + ∑ p, |d p*b-a*t p| * V2 v (y p) w := by
  simp only [mixedBlock,add_mul,sum_add_distrib,sum_mul]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc .. 
  · rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← row_eval,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..

lemma high_eval (w : β → ℝ) :
    ∑ i, ∑ j, highBlock d v y e i j * w j =
      e * V2 v (fun _ => 1) w + V3 v (mix d y) w := by
  simp only [highBlock,add_mul,sum_add_distrib,sum_mul]
  congr 1
  · simp only [V2,mul_sum,mul_one,mul_assoc]
  · unfold V3
    rw [show (∑ i, ∑ j, ∑ k, vol v i j k * mix d y k * w j) =
        ∑ j, ∑ k, ∑ i, vol v i j k * mix d y k * w j by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm]
    rw [sum_comm (f:=fun i j => ∑ k, vol v i j k * mix d y i * w j)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => by
      rw [vol_s2 v i j k,vol_s1 v i k j,vol_s2 v k i j]

lemma hyperplane_test (h : ∀ j, (∑ p, mixedBlock d t v y B (d p) (t p) j) +
      ∑ i, highBlock d v y e i j = 0) (w : β → ℝ) :
    (∑ p, |d p|) * (∑ j, B j * w j) +
      (∑ p, (∑ q, pl d t p q) * V2 v (y p) w) +
      (e * V2 v (fun _ => 1) w + V3 v (mix d y) w) = 0 := by
  have hp : ∑ j, ((∑ p, mixedBlock d t v y B (d p) (t p) j) +
      ∑ i, highBlock d v y e i j) * w j = 0 :=
    sum_eq_zero fun j _ => by rw [h,zero_mul]
  simp only [add_mul,sum_add_distrib,sum_mul] at hp
  rw [sum_comm,sum_comm (f:=fun j i => highBlock d v y e i j * w j),
    high_eval] at hp
  simp only [mixed_eval,sum_add_distrib,← sum_mul] at hp
  rw [sum_comm (f:=fun p q => |d q * t p - d p * t q| * V2 v (y q) w)] at hp
  simpa only [pl,sum_mul] using hp
end

def dens (v : β → Space 3) (T : β → β → β → ℝ) (k : β) :=
  ∑ i, ∑ j, vol v i j k * T i j k

lemma split_pair {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ}
    {v : β → Space 3} (S : Split u P Q d t v)
    (F : ι → ι → ℝ) (hs : ∀ i j, F j i = F i j) :
    ∑ a, ∑ b, F a b =
      (∑ p, ∑ q, F (P p) (P q)) + (∑ p, ∑ j, 2 * F (P p) (Q j)) +
      ∑ i, ∑ j, F (Q i) (Q j) := by
  rw [S.part]
  simp only [show ∀ i, ∑ j, F i j = _ from fun i => S.part (F i),sum_add_distrib]
  have hh : ∑ i, ∑ p, F (Q i) (P p) = ∑ p, ∑ i, F (P p) (Q i) := by
    rw [sum_comm];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _
  simp only [hh,two_mul,sum_add_distrib]
  ring

structure Conserved (d : α → ℝ) (v : β → Space 3) (m : α → β → ℝ) : Prop where
  plane (j : β) : ∑ p, d p * m p j = 0
  high (p : α) (a : Fin 3) : a ≠ 0 → ∑ i, v i a * m p i = 0

lemma conserved {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
    (S : Split u P Q d t v) (B : ι → ι → ℝ) (sb : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) : Conserved d v (pt P Q B) := by
  have h (i : ι) (k : Quad) : (∑ p, B i (P p) * flat (d p) (t p) k) +
      (∑ j, B i (Q j) * lift3 (v j) k) = 0 := by
    have hz := congrFun (hb i) k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
    rw [S.part] at hz
    simpa only [S.point,S.high] using hz
  constructor
  · intro j
    have hz := h (Q j) 0
    simp [flat,lift3] at hz
    refine Eq.trans ?_ (show 2 * (∑ p, B (Q j) (P p) * d p) = 0 by rw [hz,mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by rw [pt,sb];ring
  · intro p a ha
    have hz : ∑ j, B (P p) (Q j) * v j a = 0 := by
      have e := h (P p) a.succ
      fin_cases a <;> first | contradiction | simpa [flat,lift3] using e
    refine Eq.trans ?_ (show 2 * (∑ j, B (P p) (Q j) * v j a) = 0 by rw [hz,mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold pt;ring

lemma corr_sum (d t : α → ℝ) (v : β → Space 3) (s : ℝ)
    (m : α → β → ℝ) (h : Conserved d v m) (p q : α) (j : β) :
    ∑ i, |ar (v i) (v j)| * (corr s d t v p q i j * m p i) = 0 := by
  let a := -Real.sign (d q) * Real.sign (hgt s (v j)) *
    Real.sign (wedge (d p) (t p) (d q) (t q))
  have step (i : β) : |ar (v i) (v j)| * (corr s d t v p q i j * m p i) =
      a * (v j 2 * (v i 1*m p i) - v j 1 * (v i 2*m p i)) := by
    change |ar (v i) (v j)| * (a * Real.sign (ar (v i) (v j)) * m p i) = _
    rw [show ∀ x y : ℝ, |x| * (a * Real.sign x * y) = a * (|x| * Real.sign x) * y by
      intros;ring,sg_abs]
    unfold ar;ring
  simp only [step,← mul_sum,sum_sub_distrib,h.high p 1 (by decide),h.high p 2 (by decide),
    mul_zero,sub_zero]

lemma ray_sum (d : α → ℝ) (v : β → Space 3) (m : α → β → ℝ) (h : Conserved d v m)
    (i : β) (r : ℝ) : ∑ p, |d p| * (Real.sign (d p) * r * m p i) = 0 := by
  rw [show (∑ p, |d p| * (Real.sign (d p) * r * m p i)) = r * ∑ p, d p * m p i from ?_,h.plane,mul_zero]
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by linear_combination (r * m p i) * sg_abs (d p)

section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
include S C
lemma value_pp (p q : α) (i j : β) :
    piece u x A B (P p) (P q) (Q i) (Q j) =
      pl d t p q * |ar (v i) (v j)| * pp d P A B p q := by
  rw [piece,S.point,S.point,S.high,S.high,D2,abs_mul]
  change pl d t p q * _ * _ = _
  by_cases hk : wedge (d p) (t p) (d q) (t q) = 0
  · have hz : pl d t p q = 0 := abs_eq_zero.mpr hk
    rw [hz,zero_mul,zero_mul,zero_mul]
  by_cases hr : ar (v i) (v j) = 0
  · simp [hr]
  rw [pp_value S C A B p q i j hk hr]

lemma value_tt (p q : α) (i j : β) :
    piece u x A B (Q i) (Q j) (P p) (P q) =
      pl d t p q * |ar (v i) (v j)| * tt s v Q A B i j := by
  rw [piece,D_flip,S.point,S.point,S.high,S.high,D2,abs_mul]
  change pl d t p q * _ * _ = _
  by_cases hk : wedge (d p) (t p) (d q) (t q) = 0
  · have hz : pl d t p q = 0 := abs_eq_zero.mpr hk
    simp [hz]
  by_cases hr : ar (v i) (v j) = 0
  · simp [hr]
  rw [tt_value S C A B p q i j hk hr]

lemma value_cross (p q : α) (i j : β) :
    2 * piece u x A B (P p) (Q i) (P q) (Q j) =
    pl d t p q * |ar (v i) (v j)| *
      (pt P Q A p i + corr s d t v p q i j * pt P Q B p i) := by
  rw [piece,D_mid,S.point,S.point,S.high,S.high,D2,abs_neg,abs_mul,mul_left_comm]
  change pl d t p q * _ * _ = _
  by_cases hk : wedge (d p) (t p) (d q) (t q) = 0
  · have hz : pl d t p q = 0 := abs_eq_zero.mpr hk
    simp [hz]
  by_cases hr : ar (v i) (v j) = 0
  · simp [hr]
  rw [cross_value S C A B p q i j hk hr]

lemma value_tri (p : α) (i j k : β) :
    piece u x A B (Q i) (Q j) (P p) (Q k) =
      |d p| * vol v i j k * tb s v Q A B i j k := by
  rw [piece,D_flip,S.point,S.high,S.high,S.high,D1,abs_mul]
  have eq : |tri (v k) (v i) (v j)| = vol v i j k := by
    change vol v k i j = _
    rw [vol_s1,vol_s2]
  rw [eq]
  by_cases hd : tri (v i) (v j) (v k) = 0
  · have hz : vol v i j k = 0 := abs_eq_zero.mpr hd
    simp [hz]
  rw [tb_value S C A B p i j k hd]

lemma value_pt (p : α) (i j k : β) :
    2 * piece u x A B (P p) (Q i) (Q j) (Q k) =
      |d p| * vol v i j k *
      (pt P Q A p i + Real.sign (d p) * ray s (v i) (v j) (v k) * pt P Q B p i) := by
  rw [piece,S.point,S.high,S.high,S.high,D1,abs_mul,mul_left_comm]
  change |d p| * vol v i j k * _ = _
  by_cases hd : tri (v i) (v j) (v k) = 0
  · have hz : vol v i j k = 0 := abs_eq_zero.mpr hd
    simp [hz]
  rw [pt_value S C A B p i j k hd]

lemma pure_score (p q : α) (i j : β) :
    score u x A B (P p) (P q) (Q i) (Q j) =
      (pl d t p q * pp d P A B p q) * (|ar (v i) (v j)| * tt s v Q A B i j) := by
  rw [score,value_pp S C A B]
  have h := value_tt S C A B p q i j
  rw [piece,D_flip,S.point,S.point,S.high,S.high,D2,abs_mul] at h
  change pl d t p q * _ * _ = _ at h
  linear_combination pp d P A B p q * h

lemma mixed_score (p q : α) (i j : β) :
    4 * score u x A B (P p) (Q i) (P q) (Q j) =
      pl d t p q * |ar (v i) (v j)| *
      (pt P Q A p i + corr s d t v p q i j * pt P Q B p i) *
      (pt P Q A q j + corr s d t v q p j i * pt P Q B q j) := by
  rw [score,show ∀ a b : ℝ, 4*(a*b)=2*a*(2*b) by intros;ring,value_cross S C A B]
  by_cases hk : wedge (d q) (t q) (d p) (t p) = 0
  · have hz : pl d t p q = 0 := abs_eq_zero.mpr (by unfold wedge at hk;linarith)
    simp [hz]
  by_cases hr : ar (v j) (v i) = 0
  · rw [ar_symm,hr];simp
  rw [cross_value S C A B q p j i hk hr]

lemma tri_score (p : α) (i j k : β) :
    2 * score u x A B (Q i) (Q j) (P p) (Q k) =
      |d p| * vol v i j k * tb s v Q A B i j k *
      (pt P Q A p k + Real.sign (d p) * ray s (v k) (v i) (v j) * pt P Q B p k) := by
  rw [score,value_tri S C A B,mul_left_comm]
  by_cases h : tri (v k) (v i) (v j) = 0
  · have hv : vol v k i j = 0 := abs_eq_zero.mpr h
    rw [vol_s1,vol_s2] at hv
    simp [hv]
  rw [pt_value S C A B p k i j h]
end


def H (u : ι → Pt) (x : Pt) (A B : ι → ι → ℝ) (c d : ι) :=
  ∑ a, ∑ b, piece u x A B a b c d

lemma H_zero (u : ι → Pt) (x : Pt) (A B : ι → ι → ℝ) (hw : wallZero u A B)
    (hx : generic u x) (r : ι) : ∑ k, H u x A B k r = 0 := by
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.2.1,p.2.2,p.1]
      invFun := fun f => (f 2,f 0,f 1)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i;fin_cases i <;> rfl }
  have hz := probes_zero u A B hw x hx r
  rw [← e.sum_comp] at hz
  simp only [Fintype.sum_prod_type] at hz
  refine Eq.trans ?_ hz
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    (piece_eq ..).symm

lemma H_symm (u : ι → Pt) (x : Pt) (A B : ι → ι → ℝ) (c d : ι) :
    H u x A B d c = H u x A B c d :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => piece_right .. 

section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
variable (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i)
  (m : Conserved d v (pt P Q B))
include S C sa sb
lemma pp_block (p q : α) : H u x A B (P p) (P q) =
    pl d t p q * mass v (tt s v Q A B) := by
  unfold H
  rw [split_pair S _ (fun i j => piece_symm u x A B sa sb i j _ _)]
  have zero (i : α) (j : ι) : piece u x A B (P i) j (P p) (P q) = 0 := by
    rw [piece,D_flip,S.point,S.point,S.point,D3,abs_zero,zero_mul]
  simp only [zero,mul_zero,sum_const_zero,zero_add,value_tt S C A B,mass,mul_sum,mul_assoc]

include m
lemma pt_block (q : α) (j : β) : H u x A B (P q) (Q j) =
    mixedBlock d t v (pt P Q A) (dens v (tb s v Q A B)) (d q) (t q) j := by
  unfold H
  rw [split_pair S _ (fun i l => piece_symm u x A B sa sb i l _ _)]
  have zero (a b : α) : piece u x A B (P a) (P b) (P q) (Q j) = 0 := by
    rw [piece,S.point,S.point,S.point,D3,abs_zero,zero_mul]
  have h (p : α) :
      ∑ i, 2 * piece u x A B (P p) (Q i) (P q) (Q j) =
        |d p*t q - d q*t p| * row v (pt P Q A p) j := by
    simp only [value_cross S C A B,mul_assoc,← mul_sum]
    rw [show (∑ i, |ar (v i) (v j)| * (pt P Q A p i +
        corr s d t v p q i j * pt P Q B p i)) = row v (pt P Q A p) j by
      simp only [mul_add,sum_add_distrib,corr_sum d t v s _ m p q j,add_zero,row]]
    rfl
  simp only [zero,sum_const_zero,zero_add,h,value_tri S C A B,mixedBlock,dens,mul_sum,mul_assoc]
  rw [add_comm]

lemma tt_block (j k : β) : H u x A B (Q j) (Q k) =
    highBlock d v (pt P Q A) (area d t (pp d P A B)) j k := by
  unfold H
  rw [split_pair S _ (fun i l => piece_symm u x A B sa sb i l _ _)]
  have zero (a b : β) : piece u x A B (Q a) (Q b) (Q j) (Q k) = 0 := by
    rw [piece,S.high,S.high,S.high,S.high,D0,abs_zero,zero_mul]
  simp only [zero,sum_const_zero,add_zero,value_pp S C A B,value_pt S C A B,highBlock]
  congr 1
  · simp only [area,sum_mul];exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have eq : vol v i j k = vol v j k i := by rw [vol_s1,vol_s2]
    rw [← eq]
    simp only [mul_comm (|d _|) (vol v i j k),mul_assoc,← mul_sum]
    have rz := ray_sum d v _ m i (ray s (v i) (v j) (v k))
    simp only [mul_assoc] at rz
    simp only [mul_add,sum_add_distrib,rz,add_zero,mix]

end

section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
include S C
lemma mass_zero [Nonempty α] (hw : wallZero u A B) (hx : generic u x) :
    ∑ k, dens v (tb s v Q A B) k = 0 := by
  obtain ⟨p⟩ := ‹Nonempty α›
  let ν : Pt := ![(d p)⁻¹,0,0,0]
  have dn (z : Pt) : dot ν z = (d p)⁻¹ * z 0 := by simp [dot,ν,Fin.sum_univ_succ]
  have hn : dot ν (u (P p)) = 1 := by rw [dn,S.point]; exact inv_mul_cancel₀ (S.nz p)
  have lo (q) : dot ν (u (P q)) ≠ 0 := by
    rw [dn,S.point]; exact mul_ne_zero (inv_ne_zero (S.nz p)) (S.nz q)
  have hi (j) : dot ν (u (Q j)) = 0 := by simp [dn,S.high,lift3]
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.2.1,p.2.2,p.1]
      invFun := fun f => (f 2,f 0,f 1)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i;fin_cases i <;> rfl }
  have hz := wall_probe u A B hw x hx (P p) ν hn
  rw [← e.sum_comp] at hz
  simp only [Fintype.sum_prod_type] at hz
  let T (k i j : ι) := if dot ν (u i) = 0 ∧ dot ν (u j) = 0 ∧ dot ν (u k) = 0 then
    piece u x A B i j k (P p) else 0
  have h : ∑ k, ∑ i, ∑ j, T k i j = 0 := by
    refine Eq.trans ?_ hz
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ = if ∀ l, dot ν (u ((![i,j,k] : Fin 3 → ι) l)) = 0 then
      unitTerm u A B x (u (P p)) ![i,j,k] else 0
    simp [T,Fin.forall_fin_succ,piece_eq]
  apply (mul_eq_zero.mp (show |d p| * (∑ k, dens v (tb s v Q A B) k) = 0 from ?_)).resolve_left
    (abs_ne_zero.mpr (S.nz p))
  refine Eq.trans ?_ h
  rw [S.part]
  simp only [show ∀ k i j, T (P k) i j = 0 from fun _ _ _ => by simp [T,lo],sum_const_zero,zero_add,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [S.part]
  simp only [show ∀ i j, T (Q k) (P i) j = 0 from fun _ _ => by simp [T,lo],sum_const_zero,zero_add,dens,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [S.part]
  simp only [show ∀ j, T (Q k) (Q i) (P j) = 0 from fun _ => by simp [T,lo],sum_const_zero,zero_add]
  refine sum_congr rfl fun j _ => ?_
  simp only [T,hi,and_self,if_true,piece_right u x A B _ _ (P p) (Q k),value_tri S C A B,mul_assoc]
end


/-! ### The extra term from the odd mixed block is nonnegative -/

def tensor (U : α → α → ℝ) (V : β → β → ℝ) (m : α → β → ℝ) :=
  ∑ p, ∑ q, U p q * ∑ i, ∑ j, V i j * (m p i * m q j)

lemma transpose_tensor (U : α → α → ℝ) (V : β → β → ℝ) (m : α → β → ℝ) :
    tensor U V m = tensor V U (fun i p => m p i) := by
  simp only [tensor,mul_sum]
  calc
    _ = ∑ p, ∑ i, ∑ j, ∑ q, U p q * (V i j * (m p i * m q j)) := by
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

lemma replace_tensor (U : α → α → ℝ) (V K : β → β → ℝ) (m : α → β → ℝ)
    (h g : β → ℝ) (hk : ∀ i j, V i j = h i*g j + g i*h j - K i j)
    (hm : ∀ p, ∑ i, h i*m p i = 0) :
    tensor U V m = - tensor U K m := by
  have hb (p q) : (∑ i, ∑ j, V i j * (m p i * m q j)) =
      (∑ i, h i*m p i)*(∑ j, g j*m q j) + (∑ i, g i*m p i)*(∑ j, h j*m q j) -
      ∑ i, ∑ j, K i j * (m p i * m q j) := by
    simp only [sum_mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hk];ring
  simp only [tensor,hb,hm,zero_mul,mul_zero,zero_add,zero_sub,mul_neg,sum_neg_distrib]

lemma signed_pos (s : ℝ) (d t : α → ℝ) (v : β → Space 3)
    (hd : ∀ p, d p ≠ 0) (hh : slopes s v) (m : α → β → ℝ) (hm : Conserved d v m) :
    0 ≤ tensor (pl d t) (fun i j => |ar (v i) (v j)|) (err s d v m) := by
  let a (p : α) := |d p|
  let h (i : β) := |hgt s (v i)|
  let R (i j : β) := |ar (v i) (v j)|
  let z := err s d v m
  have hz (i : β) : ∑ p, a p * z p i = 0 := by
    refine Eq.trans ?_ (show Real.sign (hgt s (v i)) * ∑ p, d p*m p i = 0 by rw [hm.plane,mul_zero])
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [a,z,err]
    linear_combination (Real.sign (hgt s (v i)) * m p i) * sg_abs (d p)
  have hw (p : α) : ∑ i, h i * z p i = 0 := by
    refine Eq.trans ?_ (show Real.sign (d p) * ((∑ i, v i 2 * m p i) -
        s * ∑ i, v i 1 * m p i) = 0 by rw [hm.high _ 2 (by decide),hm.high _ 1 (by decide)];ring)
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [h,z,err]
    have eq := sg_abs (hgt s (v i))
    unfold hgt at *
    linear_combination (Real.sign (d p) * m p i) * eq
  obtain ⟨K,g,hK,k⟩ := OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.kernel a (fun p => t p / d p) (pl d t) (by
    intro p q
    unfold a pl
    rw [← abs_mul,← abs_mul,abs_sub_comm]
    congr 1
    have := hd p
    have := hd q
    field_simp)
  obtain ⟨L,l,hL,r⟩ := OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.kernel h (fun i => v i 1 / hgt s (v i)) R (by
    intro i j
    unfold h R
    by_cases hi : hgt s (v i) = 0
    · simp [hi,ar,(hh i hi).1,(hh i hi).2]
    by_cases hj : hgt s (v j) = 0
    · simp [hj,ar,(hh j hj).1,(hh j hj).2]
    rw [← abs_mul,← abs_mul]
    congr 1
    field_simp
    unfold ar hgt
    ring)
  change 0 ≤ tensor (pl d t) R z
  rw [replace_tensor _ R L z _ _ r hw,transpose_tensor,
      replace_tensor _ (pl d t) K _ _ _ k hz,neg_neg]
  exact OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.Ph2_nonneg _ _ _ hL hK

omit [Fintype α] [Fintype β] in
lemma corr_product (s : ℝ) (d t : α → ℝ) (v : β → Space 3)
    (m : α → β → ℝ) (p q : α) (i j : β) :
    pl d t p q * |ar (v i) (v j)| *
      ((corr s d t v p q i j*m p i) * (corr s d t v q p j i*m q j)) =
    pl d t p q * |ar (v i) (v j)| * (err s d v m p i * err s d v m q j) := by
  have a : ar (v j) (v i) = -ar (v i) (v j) := by unfold ar;ring
  have b : wedge (d q) (t q) (d p) (t p) = -wedge (d p) (t p) (d q) (t q) := by
    unfold wedge;ring
  by_cases hr : ar (v i) (v j) = 0
  · simp [hr]
  by_cases hk : wedge (d p) (t p) (d q) (t q) = 0
  · have h : pl d t p q = 0 := abs_eq_zero.mpr hk
    simp [h]
  unfold corr err
  rw [a,b,sg_neg,sg_neg]
  congr 1
  let r := Real.sign (ar (v i) (v j))
  let k := Real.sign (wedge (d p) (t p) (d q) (t q))
  have R : r*r = 1 := sg_sq _ hr
  have K : k*k = 1 := sg_sq _ hk
  have h : k*k*(r*r) = 1 := by rw [R,K,mul_one]
  dsimp only [k,r] at h
  linear_combination (Real.sign (d p)*Real.sign (d q)*Real.sign (hgt s (v i))*
    Real.sign (hgt s (v j))*m p i*m q j) * h

lemma mixed_sum (s : ℝ) (d t : α → ℝ) (v : β → Space 3)
    (y m : α → β → ℝ) (hm : Conserved d v m) (p q : α) :
    (∑ i, ∑ j, pl d t p q * |ar (v i) (v j)| *
      (y p i + corr s d t v p q i j * m p i) *
      (y q j + corr s d t v q p j i * m q j)) =
    pl d t p q * V2 v (y p) (y q) +
    pl d t p q * ∑ i, ∑ j, |ar (v i) (v j)| * (err s d v m p i * err s d v m q j) := by
  let f (p q : α) (i j : β) := |ar (v i) (v j)| * (corr s d t v p q i j * m p i) * y q j
  have hf (p q) : ∑ i, ∑ j, f p q i j = 0 := by
    rw [sum_comm];refine sum_eq_zero fun j _ => ?_
    unfold f
    rw [← sum_mul,corr_sum _ _ _ _ _ hm,zero_mul]
  have hg : ∑ i, ∑ j, f q p j i = 0 := by rw [sum_comm,hf]
  conv_rhs =>
    arg 1
    rw [← add_zero (V2 ..),← hf p q,← add_zero (V2 ..),← hg]
  simp only [V2,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h := corr_product s d t v m p q i j
  unfold f
  rw [ar_symm (v j) (v i)]
  linear_combination h

section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
include S C
lemma mixed_eval_total (hm : Conserved d v (pt P Q B)) :
    (∑ p, ∑ i, ∑ q, ∑ j, 4 * score u x A B (P p) (Q i) (P q) (Q j)) =
      (∑ p, ∑ q, pl d t p q * V2 v (pt P Q A p) (pt P Q A q)) +
      tensor (pl d t) (fun i j => |ar (v i) (v j)|) (err s d v (pt P Q B)) := by
  simp only [mixed_score S C A B,tensor,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => mixed_sum _ _ _ _ _ _ hm _ _

lemma pure_eval_total :
    (∑ p, ∑ q, ∑ i, ∑ j, score u x A B (P p) (P q) (Q i) (Q j)) =
    area d t (pp d P A B) * mass v (tt s v Q A B) := by
  simp only [pure_score S C A B,area,mass,← mul_sum,← sum_mul]

lemma tri_eval_total (hm : Conserved d v (pt P Q B)) :
    (∑ i, ∑ j, ∑ p, ∑ k, 2 * score u x A B (Q i) (Q j) (P p) (Q k)) =
    ∑ k, dens v (tb s v Q A B) k * mix d (pt P Q A) k := by
  have step (i j k) : ∑ p, 2 * score u x A B (Q i) (Q j) (P p) (Q k) =
      vol v i j k * tb s v Q A B i j k * mix d (pt P Q A) k := by
    have aux := ray_sum d v _ hm k (ray s (v k) (v i) (v j))
    rw [← add_zero (mix ..),← aux]
    simp only [tri_score S C A B,mix,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun p _ => by ring
  simp only [dens,sum_mul]
  rw [sum_comm (f:=fun k i => ∑ j, vol v i j k * tb s v Q A B i j k * mix d (pt P Q A) k)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f:=fun k j => vol v i j k * tb s v Q A B i j k * mix d (pt P Q A) k)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => step i j k

end


lemma sum_blocks {γ δ : Type} [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  let G (p : α × β) (q : γ × δ) := F p.1 p.2 q.1 q.2
  have h : ∑ p, ∑ q, G p q = ∑ q, ∑ p, G p q := sum_comm
  simp only [Fintype.sum_prod_type] at h
  exact h
section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
variable (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i)

include S sa sb
lemma total_blocks (x : Pt) : matHodge u x A B =
    2 * (∑ p, ∑ q, ∑ i, ∑ j, score u x A B (P p) (P q) (Q i) (Q j)) +
    (∑ p, ∑ i, ∑ q, ∑ j, 4 * score u x A B (P p) (Q i) (P q) (Q j)) +
    2 * (∑ i, ∑ j, ∑ p, ∑ k, 2 * score u x A B (Q i) (Q j) (P p) (Q k)) := by
  let F := score u x A B
  have fs (a b c d : ι) : F b a c d = F a b c d := score_symm u x A B sa sb a b c d
  have ff (a b c d : ι) : F c d a b = F a b c d := score_flip u x A B a b c d
  have fz (a b c : α) (i : ι) : F (P a) (P b) (P c) i = 0 := by
    unfold F score piece;rw [S.point,S.point,S.point,D3,abs_zero,zero_mul,zero_mul]
  have ft (i j k l : β) : F (Q i) (Q j) (Q k) (Q l) = 0 := by
    unfold F score piece;rw [S.high,S.high,S.high,S.high,D0,abs_zero,zero_mul,zero_mul]
  let W (a b : ι) := ∑ c, ∑ e, F a b c e
  have ws (a b) : W b a = W a b := sum_congr rfl fun c _ => sum_congr rfl fun e _ => fs a b c e
  have inner (a b) : W a b =
      (∑ p, ∑ q, F (P p) (P q) a b) + (∑ p, ∑ j, 2 * F (P p) (Q j) a b) +
      ∑ i, ∑ j, F (Q i) (Q j) a b := by
    exact (show W a b = ∑ c, ∑ e, F c e a b from sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => ff ..).trans (split_pair S _ (fun _ _ => fs ..))
  have eq1 (p q : α) : W (P p) (P q) = ∑ i, ∑ j, F (P p) (P q) (Q i) (Q j) := by
    rw [inner]
    simp only [fz,ff (P p) (P q),mul_zero,sum_const_zero,zero_add]
  have eq2 (p : α) (i : β) : 2 * W (P p) (Q i) =
      (∑ q, ∑ j, 4 * F (P p) (Q i) (P q) (Q j)) +
      ∑ j, ∑ k, 2 * F (Q j) (Q k) (P p) (Q i) := by
    rw [inner]
    simp only [fz,sum_const_zero,zero_add,mul_add,mul_sum,ff (P p) (Q i) (P _) (Q _)]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have eq3 (i j : β) : W (Q i) (Q j) =
      (∑ p, ∑ q, F (P p) (P q) (Q i) (Q j)) +
      ∑ p, ∑ k, 2 * F (Q i) (Q j) (P p) (Q k) := by
    rw [inner]
    simp only [ft,sum_const_zero,add_zero,ff (Q i) (Q j) (P _) (Q _)]
  rw [total_score]
  change ∑ a, ∑ b, W a b = _
  rw [split_pair S W ws]
  simp only [eq1,eq2,eq3,sum_add_distrib]
  rw [sum_blocks (fun p i j k => 2 * F (Q j) (Q k) (P p) (Q i)),
      sum_blocks (fun i j p q => F (P p) (P q) (Q i) (Q j))]
  unfold F;ring

include C
lemma objective (hm : Conserved d v (pt P Q B)) :
    2 * area d t (pp d P A B) * mass v (tt s v Q A B) +
    (∑ p, ∑ q, pl d t p q * V2 v (pt P Q A p) (pt P Q A q)) +
    2 * (∑ k, dens v (tb s v Q A B) k * mix d (pt P Q A) k) ≤
      matHodge u x A B := by
  rw [total_blocks S A B sa sb, mixed_eval_total S C A B hm,
    pure_eval_total S C A B, tri_eval_total S C A B hm]
  linarith [signed_pos s d t v S.nz C.good _ hm]
end

/-! ### Recovering the scalar and eliminating the hyperplane term -/

lemma plane_coeff (d t : α → ℝ) (v : β → Space 3) (y : α → β → ℝ)
    (B : β → ℝ) (c : α → α → ℝ) (X Z : ℝ)
    (hy : ∀ p, V2 v (y p) (fun _ => 1) = -X) (hB : ∑ i, B i = 0)
    (h : ∀ q, (∑ p, pl d t p q * Z) +
      ∑ j, mixedBlock d t v y B (d q) (t q) j = 0) :
    area d t c * Z = area d t c * X := by
  have hz (q) : (∑ p, pl d t p q) * (Z-X) = 0 := by
    have e := mixed_eval d t v y B (d q) (t q) (fun _ => 1)
    simp only [hy,mul_one,hB,mul_zero,zero_add,mul_neg,sum_neg_distrib] at e
    rw [sum_mul]
    simp only [mul_sub,sum_sub_distrib]
    have ht := h q
    rw [e] at ht
    simpa only [pl,sub_eq_add_neg] using ht
  by_cases he : Z = X
  · rw [he]
  have hz' (p q) : pl d t p q = 0 :=
    (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => show 0 ≤ pl d t i q from abs_nonneg _)).mp
      ((mul_eq_zero.mp (hz q)).resolve_right (sub_ne_zero.mpr he)) p (mem_univ p)
  simp [area,hz']

lemma eliminate [Nonempty α] (d t : α → ℝ) (v : β → Space 3)
    (y : α → β → ℝ) (e X : ℝ) (B : β → ℝ) (hd : ∀ p, d p ≠ 0)
    (hy : ∀ p, V2 v (y p) (fun _ => 1) = -X) (hB : ∑ j, B j = 0)
    (ht : ∀ j, (∑ p, mixedBlock d t v y B (d p) (t p) j) +
      ∑ i, highBlock d v y e i j = 0) :
    balance d t v y X e ∧ explicit d t v y X e =
      2 * e * X + (∑ p, ∑ q, pl d t p q * V2 v (y p) (y q)) + 2 * (∑ j, B j * mix d y j) := by
  have hb : balance d t v y X e := by
    have h := hyperplane_test d t v y e B ht (fun _ => 1)
    simp only [hy,mul_one,hB,mul_zero,zero_add,mul_neg,sum_neg_distrib,← sum_mul] at h
    unfold balance
    linarith
  have hc : 0 < ∑ p, |d p| := sum_pos (fun p _ => abs_pos.mpr (hd p)) univ_nonempty
  have hz : V2 v (fun _ => 1) (mix d y) = -(∑ p, |d p|) * X := by
    rw [V2_symm]
    unfold mix
    rw [V2_sum]
    simp only [hy,mul_neg,sum_neg_distrib,← sum_mul,neg_mul]
  have h := hyperplane_test d t v y e B ht (mix d y)
  rw [hz] at h
  have hf : (∑ p, (∑ q, pl d t p q) * V2 v (y p) (mix d y)) =
      ∑ p, (∑ q, pl d t p q) * V2 v (mix d y) (y p) :=
    sum_congr rfl fun p _ => by rw [V2_symm]
  rw [hf] at h
  refine ⟨hb,?_⟩
  unfold explicit
  field_simp
  linarith
section
variable {u : ι → Pt} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
  {s : ℝ} {x : Pt} (S : Split u P Q d t v) (C : Chamber d t v s x)
  (A B : ι → ι → ℝ)
include S C
lemma conclude [Nonempty α] (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (hw : wallZero u A B) (hx : generic u x)
    (X : ℝ) (hy : ∀ p, V2 v (pt P Q A p) (fun _ => 1) = -X) :
    ∃ e, balance d t v (pt P Q A) X e ∧ explicit d t v (pt P Q A) X e ≤ matHodge u x A B := by
  have m := conserved S B sb hb
  have h0 := mass_zero S C A B hw hx
  let c := pp d P A B
  let e := area d t c
  let Z := mass v (tt s v Q A B)
  let W := dens v (tb s v Q A B)
  have hZ : e * Z = e * X := by
    refine plane_coeff d t v _ W c X Z hy h0 (fun q => ?_)
    have h := H_zero u x A B hw hx (P q)
    rw [S.part] at h
    simp only [pp_block S C A B sa sb,H_symm u x A B (P q) (Q _),pt_block S C A B sa sb m] at h
    exact h
  have ht (j : β) : (∑ p, mixedBlock d t v (pt P Q A) W (d p) (t p) j) +
      ∑ i, highBlock d v (pt P Q A) e i j = 0 := by
    have h := H_zero u x A B hw hx (Q j)
    rw [S.part] at h
    simp only [pt_block S C A B sa sb m,tt_block S C A B sa sb m] at h
    exact h
  obtain ⟨he,ht'⟩ := eliminate d t v _ e X W S.nz hy h0 ht
  refine ⟨e,he,?_⟩
  rw [ht',mul_assoc,← hZ,← mul_assoc]
  exact objective S C A B sa sb m
end


lemma finish (u : ι → Pt) (hsp : Submodule.span ℝ (Set.range u) = ⊤) (hst : standard u)
    (ξ : Pt) (hξ : generic u ξ) (A B : ι → ι → ℝ)
    (sa : ∀ i j, A i j = A j i) (sb : ∀ i j, B i j = B j i)
    (hb : ∀ i, ∑ j, B i j • u j = 0) (hw : wallZero u A B)
    (X : ℝ) (hy : ∀ p : {i // u i 0 ≠ 0},
      V2 (fun j : {i // u i 0 = 0} => low (u j)) (fun j => 2 * A p j) (fun _ => 1) = - X) :
    ∃ e : ℝ, balance (fun p : {i // u i 0 ≠ 0} => u p 0) (fun p => u p 1)
        (fun j : {i // u i 0 = 0} => low (u j)) (fun p j => 2 * A p j) X e ∧
      explicit (fun p : {i // u i 0 ≠ 0} => u p 0) (fun p => u p 1)
        (fun j : {i // u i 0 = 0} => low (u j)) (fun p j => 2 * A p j) X e ≤ matHodge u ξ A B := by
  let P := {i // u i 0 ≠ 0}
  let Q := {i // u i 0 = 0}
  have hne : Nonempty P := by
    by_contra hem
    have ker : Submodule.span ℝ (Set.range u) ≤
        LinearMap.ker (LinearMap.proj 0 : Space 4 →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (show u i 0 = 0 by
        by_contra h
        exact hem ⟨⟨i,h⟩⟩)
    rw [hsp] at ker
    exact one_ne_zero (LinearMap.mem_ker.mp (ker (Submodule.mem_top (x:= fun _ => (1 : ℝ)))))
  have s : Split u (fun p : P => p.val) (fun j : Q => j.val)
      (fun p => u p 0) (fun p => u p 1) (fun j => low (u j)) := by
    constructor
    · intro f
      let p : ι → Prop := fun i => u i 0 = 0
      rw [add_comm]
      exact (Fintype.sum_subtype_add_sum_subtype p f).symm
    · intro p
      obtain ⟨e2,e3⟩ := (hst p).resolve_right p.2
      funext k
      fin_cases k <;> first | rfl | exact e2 | exact e3
    · intro j
      funext k
      fin_cases k <;> first | rfl | exact j.2
    · exact fun p => p.2
  obtain ⟨r,x,hx,c⟩ := choose_eye s ξ hξ
  rw [invariance u A B sb hb ξ x hξ hx]
  exact conclude s c A B sa sb hb hw hx X hy

end
end SignedSection

open SignedSection in
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro ι _ u _ hsp hst ξ hξ A B sa sb _ hb _ hw X hy
  exact finish u hsp hst ξ hξ A B sa sb hb hw X hy

