import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Even classes on a plane and a hyperplane in dimension four

Credit: @mjkang-estrella

This proves a step toward the nonnegative sign in Conjecture 1.8(b) of
Thomas Wannerer, https://arxiv.org/pdf/2504.16678v3 (pages 4–5).
The underlying question was formalized by @kumagi,
https://lefttosolve.com/p/arxiv-2504.16678 .

The reduction of @bigdegenenergy,
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean ,
proposes the plane/hyperplane split and a formula in terms of the mixed block.
Here is a derivation via the symmetric contraction of the absolute determinant
with A in its first two arguments. Its three blocks are computed separately.
Testing the primitive equation on the affine line (1,s,0,0) gives a constant
plus absolute values of affine functions. A second difference at each corner
recovers every row constraint. Two tests on the hyperplane, with weights 1
and the mixed row sum, give the balance equation and eliminate the remaining
term in the contraction. The result is exactly the nonnegative quadratic
form from the companion reduction. There is no need to pick a generic
chamber or analyze the signs of any barycentric coordinates in this case.

The only permitted problem import is the direct parent. The initial support
lemmas below are therefore reproduced from @bigdegenenergy's two related
reductions in this repository (Apache-2.0), with their original notation.
The scalar wall lemma and its prerequisites come from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean .
The auxiliary definitions and the positivity proof from abs_type through core come from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16678.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean .
Related work on the pencil equation, including the odd part, is at
https://github.com/lefttosolve2/open-math-agents/pull/344793 .
The proof below uses a separate second-difference argument for even classes.
-/

namespace EvenSection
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


/-! Auxiliary results from @bigdegenenergy, as credited above. -/
/-! ### The scalar form of the wall equations -/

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

open Classical in
lemma even_wall {ι : Type} [Fintype ι] (u : ι → Space 4) (A : ι → ι → ℝ)
    (hw : wallZero u A (fun _ _ => 0)) (ν : Space 4) (hν : ν ≠ 0) :
    ∑ g : Fin 3 → ι, (if ∀ p, dot ν (u (g p)) = 0 then
      |(Matrix.of ![u (g 0), u (g 1), u (g 2), ν]).det| * A (g 0) (g 1) else 0) = 0 := by
  obtain ⟨η, h0, h1⟩ := exists_eta u ν
  have h := hw ν hν η h0 fun i j _ _ => h1 i j
  unfold wallSum at h
  simp only [mul_zero, add_zero] at h
  exact h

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

/-- The product of the class with the mass 1 pairs to zero with every vector. -/
lemma scalar_wall {ι : Type} [Fintype ι] (u : ι → Space 4) (A : ι → ι → ℝ)
    (hw : wallZero u A (fun _ _ => 0)) (z : Space 4) :
    ∑ g : Fin 3 → ι, |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) = 0 := by
  classical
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
    change |d g| * _ = 0
    rw [h2, abs_zero, zero_mul]
  have hz : dot ν z = 1 := by rw [← hg₀]; exact fz g₀ h0
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp [dot] at hz
  have hp := dot_pos ν hν0
  have hE := even_wall u A hw ν hν0
  have : ∑ g with f g = ν, |(Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det| * A (g 0) (g 1) =
      (∑ g : Fin 3 → ι, (if ∀ p, dot ν (u (g p)) = 0 then
        |(Matrix.of ![u (g 0), u (g 1), u (g 2), ν]).det| * A (g 0) (g 1) else 0)) / dot ν ν := by
    rw [Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hc : ∀ p, dot ν (u (g p)) = 0
    · rw [if_pos hc]
      have h1 := det_comp _ _ _ z ν hν0 (hc 0) (hc 1) (hc 2)
      rw [hz, one_mul] at h1
      by_cases hg : f g = ν
      · rw [if_pos hg, ← h1, abs_mul, abs_of_pos hp]
        field_simp
      · rw [if_neg hg]
        have h2 : d g = 0 := by
          by_contra h
          refine hg (sub_eq_zero.1 ?_)
          have dsub : ∀ w : Space 4, dot (f g - ν) w = dot (f g) w - dot ν w := fun w => by
            simp [dot, sub_mul, Finset.sum_sub_distrib]
          exact det_ker _ _ _ z _ h (by rw [dsub, fu g 0, hc 0, sub_zero])
            (by rw [dsub, fu g 1, hc 1, sub_zero]) (by rw [dsub, fu g 2, hc 2, sub_zero])
            (by rw [dsub, fz g h, hz, sub_self])
        have h3 : (Matrix.of ![u (g 0), u (g 1), u (g 2), z]).det = 0 := h2
        rw [← h1, h3]; simp
    · rw [if_neg hc, if_neg, zero_div]
      intro hg
      exact hc fun p => by rw [← hg]; exact fu g p
  rw [this, hE, zero_div]


lemma abs_type {ι : Type} [DecidableEq ι] (s : Finset ι) (t y : ι → ℝ) :
    ∀ c, (∀ i ∈ s, t i ≤ c) → ∑ i ∈ s, ∑ j ∈ s, y i * y j * |t i - t j| ≤
      2 * (∑ i ∈ s, y i) * ∑ j ∈ s, y j * (c - t j) := by
  induction s using Finset.induction_on_max_value t with
  | empty => intro c _; simp
  | insert a s ha hmax ih =>
    intro c hc
    have hca : t a ≤ c := hc a (Finset.mem_insert_self a s)
    have h := ih (t a) hmax
    set V := ∑ j ∈ s, y j * (t a - t j) with hV
    set S := ∑ i ∈ s, y i with hS
    have e1 : ∑ j ∈ s, y a * y j * |t a - t j| = y a * V := by
      rw [hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_of_nonneg (sub_nonneg.2 (hmax j hj))]; ring
    have e2 : ∑ i ∈ s, y i * y a * |t i - t a| = y a * V := by
      rw [← e1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [abs_sub_comm]; ring
    have e3 : ∑ j ∈ s, y j * (c - t j) = V + S * (c - t a) := by
      rw [hV, hS, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, e3,
      e1]
    have e4 : ∑ i ∈ s, ∑ j ∈ insert a s, y i * y j * |t i - t j| =
        y a * V + ∑ i ∈ s, ∑ j ∈ s, y i * y j * |t i - t j| := by
      rw [← e2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_insert ha
    rw [e4, sub_self, abs_zero, mul_zero, zero_add]
    have hp := mul_nonneg (sub_nonneg.2 hca) (sq_nonneg (y a + S))
    nlinarith [h, hp]

lemma plane_neg {ι : Type} [Fintype ι] (ω : ι → ι → ℝ) (p q : ι → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (hω : ∀ j k, ω j k * κ = p j * q k - p k * q j) (x : ι → ℝ) (hx : ∑ j, x j * |p j| = 0) :
    ∑ j, ∑ k, |ω j k| * x j * x k ≤ 0 := by
  classical
  set y : ι → ℝ := fun j => x j * |p j| with hy
  set t : ι → ℝ := fun j => q j / p j with ht
  set z : ι → ℝ := fun j => if p j = 0 then x j * |q j| else 0 with hz
  have hterm : ∀ j k, |κ| * (|ω j k| * x j * x k) =
      y j * y k * |t j - t k| + z j * y k + y j * z k := by
    intro j k
    have h1 : |κ| * (|ω j k| * x j * x k) = |p j * q k - p k * q j| * x j * x k := by
      rw [← hω, abs_mul]; ring
    rw [h1]
    by_cases hj : p j = 0 <;> by_cases hk : p k = 0
    · simp [hy, hz, hj, hk]
    · simp [hy, hz, hj, hk, abs_mul]; ring
    · simp [hy, hz, hj, hk, abs_mul]; ring
    · have h2 : |p j * q k - p k * q j| = |p j| * |p k| * |t j - t k| := by
        rw [← abs_mul, ← abs_mul, abs_sub_comm]
        congr 1
        simp only [ht]
        field_simp
      rw [h2]
      simp [hy, hz, hj, hk]; ring
  have hsum : |κ| * ∑ j, ∑ k, |ω j k| * x j * x k =
      ∑ j, ∑ k, y j * y k * |t j - t k| + (∑ j, z j) * ∑ k, y k + (∑ j, y j) * ∑ k, z k := by
    rw [Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hterm j k
  have h0 : ∑ j, y j = 0 := hx
  have hmax : ∀ i ∈ (Finset.univ : Finset ι), t i ≤ ∑ j, |t j| := fun i _ =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |t j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have h1 := abs_type Finset.univ t y _ hmax
  rw [h0, mul_zero, zero_mul] at h1
  rw [h0, mul_zero, zero_mul, add_zero, add_zero] at hsum
  have h2 : |κ| * ∑ j, ∑ k, |ω j k| * x j * x k ≤ 0 := hsum.le.trans h1
  by_contra hc
  exact absurd (mul_pos (abs_pos.2 hκ) (not_le.1 hc)) (not_lt.2 h2)

lemma reverse_cs {ι : Type} [Fintype ι] (W : ι → ι → ℝ) (h0 : ∀ j k, 0 ≤ W j k)
    (hs : ∀ j k, W j k = W k j) (g : ι → ℝ)
    (hneg : ∀ x : ι → ℝ, ∑ j, x j * g j = 0 → ∑ j, ∑ k, W j k * x j * x k ≤ 0) (x : ι → ℝ) :
    (∑ j, ∑ k, W j k * x j * x k) * (∑ j, ∑ k, W j k) ≤ (∑ j, ∑ k, W j k * x j) ^ 2 := by
  set P := ∑ j, ∑ k, W j k with hP
  set R := ∑ j, ∑ k, W j k * x j with hR
  set Q := ∑ j, ∑ k, W j k * x j * x k with hQ
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => h0 j k
  rcases hP0.eq_or_lt with hp | hp
  · rw [← hp, mul_zero]; positivity
  have hR' : ∑ j, ∑ k, W j k * x k = R := by
    rw [hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs]
  have hG : ∑ j, g j ≠ 0 := by
    intro hG
    have := hneg (fun _ => 1) (by simpa using hG)
    simp only [mul_one] at this
    exact absurd hp (not_lt.2 this)
  set r := (∑ j, x j * g j) / ∑ j, g j with hr
  have h1 := hneg (fun j => x j - r) (by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hr, div_mul_cancel₀ _ hG, sub_self])
  have h2 : ∑ j, ∑ k, W j k * (x j - r) * (x k - r) = Q - r * R - r * R + r ^ 2 * P := by
    rw [show Q - r * R - r * R + r ^ 2 * P = Q - r * R - r * (∑ j, ∑ k, W j k * x k) + r ^ 2 * P by
      rw [hR'], hQ, hR, hP]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h2] at h1
  nlinarith [mul_nonneg hp.le (neg_nonneg.2 h1), sq_nonneg (R - r * P)]

lemma spectral {ι : Type} [Fintype ι] (S : Matrix ι ι ℝ) (hS : ∀ i j, S i j = S j i) (z : ι → ℝ)
    (h : ∀ (e : ι → ℝ) (l : ℝ), (∀ i, ∑ j, S i j * e j = l * e i) → ∑ i, e i ^ 2 = 1 →
      l * (∑ i, e i * z i) ^ 2 ≤ 0) : ∑ i, ∑ j, z i * S i j * z j ≤ 0 := by
  classical
  have hH : S.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hS j i]
  have I : ∀ v w : EuclideanSpace ℝ ι, inner ℝ v w = ∑ i, v i * w i := by
    intro v w
    simp [PiLp.inner_apply, mul_comm]
  set b := hH.eigenvectorBasis with hb
  have he : ∀ m i, ∑ j, S i j * b m j = hH.eigenvalues m * b m i := fun m i =>
    congrFun (hH.mulVec_eigenvectorBasis m) i
  have hn : ∀ m, ∑ i, b m i ^ 2 = 1 := by
    intro m
    have h1 : inner ℝ (b m) (b m) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m]; norm_num
    rw [I] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  let w : ι → ℝ := fun i => ∑ j, S i j * z j
  have h1 := b.sum_inner_mul_inner (WithLp.toLp 2 z) (WithLp.toLp 2 w)
  simp only [I] at h1
  have h2 : ∑ i, ∑ j, z i * S i j * z j = ∑ i, z i * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  refine (h1.symm.le).trans (Finset.sum_nonpos fun m _ => ?_)
  have h3 : ∑ i, b m i * w i = hH.eigenvalues m * ∑ i, b m i * z i := by
    simp only [w]
    rw [Finset.mul_sum]
    calc ∑ i, b m i * ∑ j, S i j * z j = ∑ i, ∑ j, b m i * (S i j * z j) := by
          simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, b m i * (S i j * z j) := Finset.sum_comm
      _ = ∑ j, (∑ i, S j i * b m i) * z j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hS i j]; ring
      _ = _ := Finset.sum_congr rfl fun j _ => by rw [he]; ring
  have h4 : ∑ i, z i * b m i = ∑ i, b m i * z i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h5 := h (fun i => b m i) _ (he m) (hn m)
  calc (∑ i, z i * b m i) * ∑ i, b m i * w i =
      hH.eigenvalues m * (∑ i, b m i * z i) ^ 2 := by rw [h3, h4]; ring
    _ ≤ 0 := h5

lemma af {ι : Type} [Fintype ι] (T : ι → ι → ι → ℝ) (h0 : ∀ i j k, 0 ≤ T i j k)
    (hs1 : ∀ i j k, T i j k = T j i k) (hs2 : ∀ i j k, T i j k = T i k j)
    (hloc : ∀ i (x : ι → ℝ), (∑ j, ∑ k, T i j k * x j * x k) * (∑ j, ∑ k, T i j k) ≤
      (∑ j, ∑ k, T i j k * x j) ^ 2)
    (hcon : ∀ i j, i ≠ j → (∑ a, ∑ b, T i a b) ≠ 0 → (∑ a, ∑ b, T j a b) ≠ 0 → ∃ k, T i j k ≠ 0)
    (a : ι → ℝ) (ha : ∑ i, ∑ j, ∑ k, T i j k * a i = 0) :
    ∑ i, ∑ j, ∑ k, T i j k * a i * a j ≤ 0 := by
  classical
  let M : ι → ι → ℝ := fun i j => ∑ k, T i j k
  let P : ι → ℝ := fun i => ∑ j, M i j
  have hMs : ∀ i j, M i j = M j i := fun i j => Finset.sum_congr rfl fun k _ => hs1 i j k
  have hM0 : ∀ i j, 0 ≤ M i j := fun i j => Finset.sum_nonneg fun k _ => h0 i j k
  have hP0 : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => hM0 i j
  have hPM : ∀ i, P i = 0 → ∀ j, M i j = 0 := fun i hi j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM0 i j).1 hi j (Finset.mem_univ j)
  have hPT : ∀ i, P i = 0 → ∀ j k, T i j k = 0 := fun i hi j k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 i j k).1 (hPM i hi j) k (Finset.mem_univ k)
  let r : ι → ℝ := fun i => Real.sqrt (P i)
  have hr2 : ∀ i, r i * r i = P i := fun i => Real.mul_self_sqrt (hP0 i)
  have hr0 : ∀ i, P i ≠ 0 → r i ≠ 0 := fun i hi h => hi (by rw [← hr2, h, zero_mul])
  let S : Matrix ι ι ℝ := fun i j => (r i)⁻¹ * M i j * (r j)⁻¹
  have hMS : ∀ i j, M i j = r i * S i j * r j := by
    intro i j
    by_cases hi : P i = 0
    · simp only [S]; rw [hPM i hi j]; simp
    by_cases hj : P j = 0
    · simp only [S]; rw [hMs, hPM j hj i]; simp
    have := hr0 i hi
    have := hr0 j hj
    simp only [S]
    field_simp
  have hgoal : ∑ i, ∑ j, ∑ k, T i j k * a i * a j =
      ∑ i, ∑ j, (r i * a i) * S i j * (r j * a j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change M i j * a i * a j = _
    rw [hMS i j]; ring
  rw [hgoal]
  refine spectral S (fun i j => by simp only [S]; rw [hMs]; ring) (fun i => r i * a i) ?_
  intro e l he hn
  let x : ι → ℝ := fun i => (r i)⁻¹ * e i
  have h1 : ∀ i, ∑ j, M i j * x j = r i * (l * e i) := by
    intro i
    rw [← he i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [S, x]
    by_cases hi : P i = 0
    · rw [hPM i hi j]; simp
    have := hr0 i hi
    calc M i j * ((r j)⁻¹ * e j) = (r i * (r i)⁻¹) * (M i j * ((r j)⁻¹ * e j)) := by
          rw [mul_inv_cancel₀ this, one_mul]
      _ = _ := by ring
  have h2 : ∀ i, P i = 0 → l * e i = 0 := by
    intro i hi
    rw [← he i]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [S]; rw [hPM i hi j]; simp
  have h3 : ∀ i, ∑ j, ∑ k, T i j k * x j * x k ≤ (l * e i) ^ 2 := by
    intro i
    by_cases hi : P i = 0
    · have : ∑ j, ∑ k, T i j k * x j * x k = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [hPT i hi]; ring
      rw [this]; positivity
    have h := hloc i x
    have e1 : ∑ j, ∑ k, T i j k * x j = r i * (l * e i) := by
      rw [← h1 i]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    rw [e1] at h
    change _ * P i ≤ _ at h
    have hp : 0 < P i := lt_of_le_of_ne (hP0 i) (Ne.symm hi)
    refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) hp
    rw [← hr2 i]; ring
  have h4 : ∑ i, ∑ j, ∑ k, T i j k * x j * x k = ∑ j, ∑ k, M j k * x j * x k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [M]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hs1 i j k, hs2 j i k]
  have h5 : ∑ j, ∑ k, M j k * x j * x k = l := by
    have : ∀ j, ∑ k, M j k * x j * x k = l * e j ^ 2 := by
      intro j
      calc ∑ k, M j k * x j * x k = x j * ∑ k, M j k * x k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = x j * (r j * (l * e j)) := by rw [h1]
        _ = l * e j ^ 2 := by
            by_cases hj : P j = 0
            · rw [h2 j hj]
              have := h2 j hj
              calc x j * (r j * 0) = (l * e j) * e j := by rw [this]; ring
                _ = _ := by ring
            · have := hr0 j hj
              simp only [x]
              field_simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, hn, mul_one]
  have h6 : l ≤ l ^ 2 := by
    calc l = ∑ i, ∑ j, ∑ k, T i j k * x j * x k := by rw [h4, h5]
      _ ≤ ∑ i, (l * e i) ^ 2 := Finset.sum_le_sum fun i _ => h3 i
      _ = l ^ 2 := by simp only [mul_pow]; rw [← Finset.mul_sum, hn, mul_one]
  have h7 : ∑ i, ∑ j, M i j * (x i - x j) ^ 2 = 2 * ∑ i, P i * x i ^ 2 - 2 * l := by
    have a1 : ∑ i, ∑ j, M i j * x i ^ 2 = ∑ i, P i * x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have a2 : ∑ i, ∑ j, M i j * x j ^ 2 = ∑ i, P i * x i ^ 2 := by
      rw [← a1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hMs]
    rw [two_mul]
    nth_rewrite 1 [← a1]
    rw [← a2, ← h5]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h8 : ∀ i, P i * x i ^ 2 ≤ e i ^ 2 := by
    intro i
    by_cases hi : P i = 0
    · rw [hi, zero_mul]; positivity
    · have := hr0 i hi
      rw [← hr2 i]; simp only [x]
      refine le_of_eq ?_
      field_simp
  have h9 : ∑ i, P i * x i ^ 2 ≤ 1 := hn ▸ Finset.sum_le_sum fun i _ => h8 i
  have hnn : ∀ i j, 0 ≤ M i j * (x i - x j) ^ 2 := fun i j => mul_nonneg (hM0 i j) (sq_nonneg _)
  have h10 : 0 ≤ ∑ i, ∑ j, M i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  rcases le_or_gt l 0 with hl | hl
  · exact mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _)
  have hl1 : l = 1 := by
    apply le_antisymm
    · linarith
    · nlinarith
  have h11 : ∑ i, ∑ j, M i j * (x i - x j) ^ 2 = 0 := le_antisymm (by linarith) h10
  have h12 : ∀ i j, M i j * (x i - x j) ^ 2 = 0 := fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j).1 h11 i
        (Finset.mem_univ i)) j (Finset.mem_univ j)
  have h13 : ∀ i j, P i ≠ 0 → P j ≠ 0 → x i = x j := by
    intro i j hi hj
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨k, hk⟩ := hcon i j hij hi hj
    have hm : M i j ≠ 0 := fun hm =>
      hk ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 i j k).1 hm k (Finset.mem_univ k))
    have := (mul_eq_zero.1 (h12 i j)).resolve_left hm
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  have h14 : ∑ i, P i * a i = 0 := by
    rw [← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, M]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
  have h15 : ∑ i, e i * (r i * a i) = 0 := by
    have : ∀ i, e i * (r i * a i) = P i * x i * a i := by
      intro i
      by_cases hi : P i = 0
      · have h := h2 i hi
        rw [hl1, one_mul] at h
        rw [h, hi]; ring
      · have := hr0 i hi
        rw [← hr2 i]; simp only [x]
        field_simp
    rw [Finset.sum_congr rfl fun i _ => this i]
    by_cases hex : ∃ i₀, P i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have : ∀ i, P i * x i * a i = x i₀ * (P i * a i) := by
        intro i
        by_cases hi : P i = 0
        · rw [hi]; ring
        · rw [h13 i i₀ hi hi₀]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, h14, mul_zero]
    · push Not at hex
      exact Finset.sum_eq_zero fun i _ => by rw [hex i]; ring
  rw [h15]; simp


/-! ### Quadratic forms -/

private def Sf {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ k, P i k * (a i * b k)

private def psd {ι : Type} [Fintype ι] (P : ι → ι → ℝ) : Prop :=
  (∀ i k, P i k = P k i) ∧ ∀ c, 0 ≤ Sf P c c

lemma min_nonneg {ι : Type} [DecidableEq ι] (T c : ι → ℝ) (s : Finset ι) :
    ∀ m, (∀ i ∈ s, m ≤ T i) → 0 ≤ ∑ i ∈ s, ∑ k ∈ s, c i * c k * (min (T i) (T k) - m) := by
  induction s using Finset.induction_on_min_value T with
  | empty => intro m _; simp
  | insert a s ha hmin ih =>
    intro m hm
    have h1 : ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - T a) =
        ∑ i ∈ s, ∑ k ∈ s, c i * c k * (min (T i) (T k) - T a) := by
      rw [Finset.sum_insert ha]
      have z : ∑ k ∈ insert a s, c a * c k * (min (T a) (T k) - T a) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have : T a ≤ T k := by
          rcases Finset.mem_insert.1 hk with h | h
          · rw [h]
          · exact hmin k h
        rw [min_eq_left this]; ring
      rw [z, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, min_eq_right (hmin i hi)]; ring
    have h2 : ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - m) =
        ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - T a) +
          (T a - m) * ((∑ i ∈ insert a s, c i) * ∑ i ∈ insert a s, c i) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1]
    exact add_nonneg (ih (T a) hmin) (mul_nonneg
      (sub_nonneg.2 (hm a (Finset.mem_insert_self a s))) (mul_self_nonneg _))

/-- The planar kernel is a rank two part minus a positive semidefinite part. -/
lemma kernel {ι : Type} [Fintype ι] (h T : ι → ℝ) (D : ι → ι → ℝ)
    (hD : ∀ i k, D i k = h i * h k * |T i - T k|) :
    ∃ (K : ι → ι → ℝ) (g : ι → ℝ), psd K ∧ ∀ i k, D i k = h i * g k + g i * h k - K i k := by
  classical
  set N := ∑ i, |T i| with hN
  have hT : ∀ i, 0 ≤ T i + N := fun i => by
    have h1 : |T i| ≤ N := Finset.single_le_sum (f := fun i => |T i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (T i)
    linarith
  refine ⟨fun i k => h i * h k * (2 * min (T i + N) (T k + N)), fun i => h i * (T i + N),
    ⟨fun i k => by
      show h i * h k * (2 * min (T i + N) (T k + N)) = h k * h i * (2 * min (T k + N) (T i + N))
      rw [min_comm]; ring, fun c => ?_⟩, fun i k => ?_⟩
  · have := min_nonneg (fun i => T i + N) (fun i => h i * c i) Finset.univ 0 (fun i _ => hT i)
    have e : Sf (fun i k => h i * h k * (2 * min (T i + N) (T k + N))) c c =
        2 * ∑ i, ∑ k, h i * c i * (h k * c k) * (min (T i + N) (T k + N) - 0) := by
      unfold Sf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact mul_nonneg (by norm_num) this
  · rw [hD]
    show h i * h k * |T i - T k| = h i * (h k * (T k + N)) + h i * (T i + N) * h k -
      h i * h k * (2 * min (T i + N) (T k + N))
    rcases le_total (T i) (T k) with hh | hh
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
/-! ### Tensor products -/

private def Ph2 {α β : Type} [Fintype α] [Fintype β] (P : α → α → ℝ) (Q : β → β → ℝ)
    (R : α → β → ℝ) : ℝ :=
  ∑ i, ∑ k, P i k * Sf Q (R i) (R k)

lemma psd_mat {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (h : psd P) :
    (Matrix.of P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i k
    simp [Matrix.conjTranspose_apply, h.1 k i]
  · have := h.2 x
    have e : star x ⬝ᵥ (Matrix.of P).mulVec x = Sf P x x := by
      unfold Sf
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]; exact this

lemma Ph2_nonneg {α β : Type} [Fintype α] [Fintype β] (P : α → α → ℝ) (Q : β → β → ℝ)
    (R : α → β → ℝ) (hP : psd P) (hQ : psd Q) : 0 ≤ Ph2 P Q R := by
  have h := ((psd_mat P hP).kronecker (psd_mat Q hQ)).dotProduct_mulVec_nonneg
    (fun x : α × β => R x.1 x.2)
  have e : star (fun x : α × β => R x.1 x.2) ⬝ᵥ
      (Matrix.kroneckerMap (fun a b => a * b) (Matrix.of P) (Matrix.of Q)).mulVec
        (fun x : α × β => R x.1 x.2) = Ph2 P Q R := by
    unfold Ph2 Sf
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [← e]; exact h

/-! ### Volumes in dimension 3 -/

lemma det3 (a b c : Space 3) : (Matrix.of ![a, b, c]).det =
    a 0 * ar b c - b 0 * ar a c + c 0 * ar a b := by
  rw [Matrix.det_fin_three]
  simp [ar]
  ring

lemma vol_ar {β : Type} (v : β → Space 3) (h : ∀ i j, ar (v i) (v j) = 0) (i j k : β) :
    vol v i j k = 0 := by
  unfold vol
  rw [det3, h, h, h]; simp

lemma plane_cs {ι : Type} [Fintype ι] (ω : ι → ι → ℝ) (p q : ι → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (hω : ∀ j k, ω j k * κ = p j * q k - p k * q j) (x : ι → ℝ) :
    (∑ j, ∑ k, |ω j k| * x j * x k) * (∑ j, ∑ k, |ω j k|) ≤ (∑ j, ∑ k, |ω j k| * x j) ^ 2 := by
  refine reverse_cs (fun j k => |ω j k|) (fun _ _ => abs_nonneg _) (fun j k => ?_)
    (fun j => |p j|) (fun x hx => plane_neg ω p q κ hκ hω x hx) x
  have : ω j k * κ = -ω k j * κ := by rw [hω, neg_mul, hω]; ring
  show |ω j k| = |ω k j|
  rw [mul_right_cancel₀ hκ this, abs_neg]

lemma vol_loc {ι : Type} [Fintype ι] (v : ι → Space 3) (i : ι) (x : ι → ℝ) :
    (∑ j, ∑ k, vol v i j k * x j * x k) * (∑ j, ∑ k, vol v i j k) ≤
      (∑ j, ∑ k, vol v i j k * x j) ^ 2 := by
  by_cases h0 : v i 0 = 0
  · by_cases h1 : v i 1 = 0
    · by_cases h2 : v i 2 = 0
      · have : ∀ j k, vol v i j k = 0 := fun j k => by
          unfold vol; rw [det3]; simp [ar, h0, h1, h2]
        simp [this]
      · exact plane_cs (fun j k => (Matrix.of ![v i, v j, v k]).det)
          (fun j => v i 2 * v j 0 - v i 0 * v j 2) (fun j => v i 2 * v j 1 - v i 1 * v j 2) (v i 2) h2
          (fun j k => by simp only [det3, ar]; ring) x
    · exact plane_cs (fun j k => (Matrix.of ![v i, v j, v k]).det)
        (fun j => v i 1 * v j 2 - v i 2 * v j 1) (fun j => v i 1 * v j 0 - v i 0 * v j 1) (v i 1) h1
        (fun j k => by simp only [det3, ar]; ring) x
  · exact plane_cs (fun j k => (Matrix.of ![v i, v j, v k]).det)
      (fun j => v i 0 * v j 1 - v i 1 * v j 0) (fun j => v i 0 * v j 2 - v i 2 * v j 0) (v i 0) h0
      (fun j k => by simp only [det3, ar]; ring) x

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

/-- Two independent members of a spanning family have a third independent member. -/
lemma vol_con {ι : Type} [Fintype ι] (v : ι → Space 3)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j]) (i j : ι) (hij : i ≠ j)
    (h : (∑ a, ∑ b, vol v i a b) ≠ 0) : ∃ k, vol v i j k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hD : (Matrix.of ![v i, v a, v b]).det ≠ 0 := fun h => hb (by unfold vol; rw [h, abs_zero])
  have hz : ∀ k, (Matrix.of ![v i, v j, v k]).det = 0 := fun k => abs_eq_zero.1 (hcon k)
  let n : Fin 3 → ℝ := ![v i 1 * v j 2 - v i 2 * v j 1, v i 2 * v j 0 - v i 0 * v j 2,
    v i 0 * v j 1 - v i 1 * v j 0]
  have hn : n = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hD ?_
    have ea := hz a
    have eb := hz b
    rw [det3] at ea eb
    unfold ar at ea eb
    funext r
    fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, n]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, n]; linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, n]; linarith
  have n0 : v i 1 * v j 2 - v i 2 * v j 1 = 0 := congrFun hn 0
  have n1 : v i 2 * v j 0 - v i 0 * v j 2 = 0 := congrFun hn 1
  have n2 : v i 0 * v j 1 - v i 1 * v j 0 = 0 := congrFun hn 2
  have hl := LinearIndependent.pair_iff.1 (hind i j hij)
  have hc : ∀ c, v i c = 0 := by
    intro c
    refine (hl (-v j c) (v i c) ?_).2
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases c <;> fin_cases r <;> simp <;> linarith
  exact hD (by rw [det3]; simp [ar, hc])

/-- The degree one inequality with a member on the line L. -/
lemma af_line {κ : Type} [Fintype κ] (v : κ → Space 3)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j]) (o : κ) (h0 : v o 0 ≠ 0)
    (h1 : v o 1 = 0) (h2 : v o 2 = 0) (hp : (∑ j, ∑ k, |ar (v j) (v k)|) ≠ 0) (a : κ → ℝ)
    (ha : ∑ j, ∑ k, |ar (v j) (v k)| * a j = 0) :
    ∑ i, ∑ j, ∑ k, vol v i j k * a i * a j ≤ 0 := by
  classical
  have ho : ∀ j k, vol v o j k = |v o 0| * |ar (v j) (v k)| := by
    intro j k
    unfold vol
    rw [det3, ← abs_mul]; congr 1; simp [ar, h1, h2]
  have hoo : ∀ k, vol v o o k = 0 := fun k => by rw [ho]; simp [ar, h1, h2]
  set M : κ → κ → ℝ := fun i j => ∑ k, vol v i j k with hM
  have Ms : ∀ i j, M i j = M j i := fun i j => Finset.sum_congr rfl fun k _ => vol_s1 v i j k
  have hMo : M o o = 0 := Finset.sum_eq_zero fun k _ => hoo k
  set s := ∑ j, M o j with hs
  have hs0 : s ≠ 0 := by
    have : s = |v o 0| * ∑ j, ∑ k, |ar (v j) (v k)| := by
      rw [hs]; simp only [hM, ho, Finset.mul_sum]
    rw [this]; exact mul_ne_zero (abs_ne_zero.2 h0) hp
  have hao : ∑ j, M o j * a j = 0 := by
    have : ∑ j, M o j * a j = |v o 0| * ∑ j, ∑ k, |ar (v j) (v k)| * a j := by
      simp only [hM, ho, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this, ha, mul_zero]
  set t := -(∑ i, ∑ j, M i j * a i) / s with ht
  have key := af (vol v) (vol_nn v) (vol_s1 v) (vol_s2 v) (vol_loc v)
    (fun i j hij hi _ => vol_con v hind i j hij hi) (fun i => a i + if i = o then t else 0) (by
      have e1 : ∀ i, ∑ j, ∑ k, vol v i j k * (a i + if i = o then t else 0) =
          (∑ j, M i j * a i) + (if i = o then t * ∑ j, M i j else 0) := by
        intro i
        rw [show (if i = o then t * ∑ j, M i j else 0) = ∑ j, M i j * (if i = o then t else 0) by
          rw [← Finset.sum_mul]; split_ifs <;> ring, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]; ring
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ o, if_pos (Finset.mem_univ o), ← hs, ht]
      field_simp
      ring)
  refine le_trans (le_of_eq ?_) key
  have e2 : ∀ x : κ → ℝ, ∑ i, ∑ j, ∑ k, vol v i j k * x i * x j = ∑ i, ∑ j, M i j * x i * x j := by
    intro x
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hM, Finset.sum_mul]
  rw [e2, e2]
  have e3 : ∀ i j, M i j * (a i + if i = o then t else 0) * (a j + if j = o then t else 0) =
      M i j * a i * a j + (if j = o then t * (M i j * a i) else 0) +
        ((if i = o then t * (M i j * a j) else 0) +
          if i = o then (if j = o then t * t * M i j else 0) else 0) := by
    intro i j; split_ifs <;> ring
  simp only [e3, Finset.sum_add_distrib]
  have z1 : ∑ i, ∑ j, (if j = o then t * (M i j * a i) else 0) = 0 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => by rw [Ms i o], hao, mul_zero]
  have z2 : ∑ i, ∑ j, (if i = o then t * (M i j * a j) else 0) = 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.mul_sum, hao, mul_zero]
  have z3 : ∑ i, ∑ j, (if i = o then (if j = o then t * t * M i j else 0) else 0) = 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hMo, mul_zero]
  rw [z1, z2, z3]; ring

/-- The degree one inequality with the line L. -/
lemma af_low {β : Type} [Fintype β] (v : β → Space 3)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j])
    (hp : (∑ j, ∑ k, |ar (v j) (v k)|) ≠ 0) (a : β → ℝ)
    (ha : ∑ j, ∑ k, |ar (v j) (v k)| * a j = 0) :
    ∑ i, ∑ j, ∑ k, vol v i j k * a i * a j ≤ 0 := by
  classical
  by_cases hex : ∃ o, v o 1 = 0 ∧ v o 2 = 0
  · obtain ⟨o, h1, h2⟩ := hex
    refine af_line v hind o (fun h0 => ?_) h1 h2 hp a ha
    obtain ⟨j, hj⟩ : ∃ j, j ≠ o := by
      by_contra hcon
      push Not at hcon
      refine hp (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_)
      rw [hcon j]; simp [ar, h1, h2]
    have := (LinearIndependent.pair_iff.1 (hind o j hj.symm) 1 0 (by
      funext r; fin_cases r <;> simp [h0, h1, h2])).1
    exact one_ne_zero this
  push Not at hex
  have hv : ∀ i, ¬ (v i 1 = 0 ∧ v i 2 = 0) := fun i h => hex i h.1 h.2
  set Q := ∑ j, ∑ k, |ar (v j) (v k)| * a j * a k with hQ
  have main : ∀ ε : ℝ, 0 < ε → (∑ i, ∑ j, ∑ k, vol v i j k * a i * a j) + ε * Q ≤ 0 := by
    intro ε hε
    let l : Space 3 := ![ε, 0, 0]
    let w : Option β → Space 3 := fun x => x.elim l v
    have hlin : ∀ i, LinearIndependent ℝ ![l, v i] := by
      intro i
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have a0 : s * ε + t * v i 0 = 0 := by simpa [l] using congrFun hst 0
      have a1 : t * v i 1 = 0 := by simpa [l] using congrFun hst 1
      have a2 : t * v i 2 = 0 := by simpa [l] using congrFun hst 2
      have ht : t = 0 := by
        by_contra ht
        exact hv i ⟨(mul_eq_zero.1 a1).resolve_left ht, (mul_eq_zero.1 a2).resolve_left ht⟩
      rw [ht, zero_mul, add_zero] at a0
      exact ⟨(mul_eq_zero.1 a0).resolve_right hε.ne', ht⟩
    have hw : ∀ i j, i ≠ j → LinearIndependent ℝ ![w i, w j] := by
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact hlin j
      · exact LinearIndependent.pair_symm_iff.1 (hlin i)
      · exact hind i j fun h => hij (by rw [h])
    have z1 : ∀ x, ar l x = 0 := fun x => by simp [ar, l]
    have z2 : ∀ x, ar x l = 0 := fun x => by simp [ar, l]
    have h := af_line w hw none hε.ne' rfl rfl (by
      simpa [Fintype.sum_option, w, z1, z2] using hp) (fun x => x.elim 0 a) (by
      simpa [Fintype.sum_option, w, z1, z2] using ha)
    have hvol : ∀ i j, vol w (some i) (some j) none = ε * |ar (v i) (v j)| := by
      intro i j
      unfold vol
      rw [det3]
      change |v i 0 * ar (v j) l - v j 0 * ar (v i) l + ε * ar (v i) (v j)| = _
      rw [z2, z2, mul_zero, mul_zero, sub_zero, zero_add, abs_mul, abs_of_pos hε]
    have hvol' : ∀ i j k, vol w (some i) (some j) (some k) = vol v i j k := fun _ _ _ => rfl
    refine le_trans (le_of_eq ?_) h
    simp only [Fintype.sum_option, hvol, hvol', Option.elim, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
    rw [hQ, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  by_contra hcon
  push Not at hcon
  set F := ∑ i, ∑ j, ∑ k, vol v i j k * a i * a j with hF
  have hd : 0 < 2 * (|Q| + 1) := by positivity
  have h := main (F / (2 * (|Q| + 1))) (div_pos hcon hd)
  have h3 : F / (2 * (|Q| + 1)) * Q ≥ -(F / 2) := by
    have h4 : -|Q| ≤ Q := neg_abs_le Q
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hd]
    nlinarith [abs_nonneg Q]
  linarith

/-! ### Bilinearity -/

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

lemma V2_sub {β : Type} [Fintype β] (v : β → Space 3) (a b a' b' : β → ℝ) (s : ℝ) :
    V2 v (fun j => a j - s * b j) (fun j => a' j - s * b' j) =
      V2 v a a' - s * V2 v b a' - s * V2 v a b' + s ^ 2 * V2 v b b' := by
  unfold V2
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma V3_symm {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) : V3 v a b = V3 v b a := by
  unfold V3
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [vol_s1]; ring

lemma V3_sub {β : Type} [Fintype β] (v : β → Space 3) (a b a' b' : β → ℝ) (s : ℝ) :
    V3 v (fun j => a j - s * b j) (fun j => a' j - s * b' j) =
      V3 v a a' - s * V3 v b a' - s * V3 v a b' + s ^ 2 * V3 v b b' := by
  unfold V3
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

lemma V2_Sf {β : Type} [Fintype β] (v : β → Space 3) (a b : β → ℝ) :
    V2 v a b = Sf (fun j k => |ar (v j) (v k)|) a b := by
  unfold V2 Sf
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The planar inequality. -/
lemma V2_cs {β : Type} [Fintype β] (v : β → Space 3) (a : β → ℝ) :
    V2 v a a * V2 v (fun _ => 1) (fun _ => 1) ≤ V2 v a (fun _ => 1) ^ 2 := by
  have h := plane_cs (fun j k => ar (v j) (v k)) (fun j => v j 1) (fun j => v j 2) 1 one_ne_zero
    (fun j k => by unfold ar; ring) a
  simpa only [V2, mul_one] using h

/-- The part of the form orthogonal to the mean is nonnegative. -/
lemma schur {α β : Type} [Fintype α] [Fintype β] (d t : α → ℝ) (hd : ∀ p, d p ≠ 0)
    (v : β → Space 3) (hv : 0 < V2 v (fun _ => 1) (fun _ => 1)) (z : α → β → ℝ)
    (h1 : ∀ p, V2 v (z p) (fun _ => 1) = 0) (h2 : ∀ j, ∑ p, |d p| * z p j = 0) :
    0 ≤ ∑ p, ∑ q, pl d t p q * V2 v (z p) (z q) := by
  obtain ⟨K, g, hK, hD⟩ := kernel (fun p => |d p|) (fun p => t p / d p) (pl d t) (by
    intro p q
    unfold pl
    rw [← abs_mul, ← abs_mul, abs_sub_comm]
    congr 1
    have := hd p
    have := hd q
    field_simp)
  set m := V2 v (fun _ => 1) (fun _ => 1) with hm
  set r : β → ℝ := fun j => ∑ k, |ar (v j) (v k)| with hr
  have hrs : ∀ a : β → ℝ, V2 v a (fun _ => 1) = ∑ j, r j * a j := by
    intro a
    unfold V2
    simp only [hr, Finset.sum_mul, mul_one]
  have hsplit : ∀ a b : β → ℝ, Sf (fun j k => r j * r k / m - |ar (v j) (v k)|) a b =
      V2 v a (fun _ => 1) * V2 v b (fun _ => 1) / m - V2 v a b := by
    intro a b
    rw [hrs, hrs, V2_Sf]
    unfold Sf
    rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hQ : psd fun j k => r j * r k / m - |ar (v j) (v k)| := by
    refine ⟨fun j k => ?_, fun c => ?_⟩
    · show r j * r k / m - |ar (v j) (v k)| = r k * r j / m - |ar (v k) (v j)|
      rw [ar_symm, mul_comm (r j)]
    · rw [hsplit, sub_nonneg, le_div_iff₀ hv]
      exact (V2_cs v c).trans_eq (by ring)
  have h := Ph2_nonneg K _ z hK hQ
  have e : Ph2 K (fun j k => r j * r k / m - |ar (v j) (v k)|) z =
      ∑ p, ∑ q, pl d t p q * V2 v (z p) (z q) := by
    have e1 : ∀ b, ∑ p, |d p| * V2 v (z p) b = 0 := by
      intro b
      rw [← V2_sum]
      simp only [h2]
      simp [V2]
    have e2 : ∑ p, ∑ q, |d p| * g q * V2 v (z p) (z q) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← mul_zero (g q), ← e1 (z q), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    have e3 : ∑ p, ∑ q, g p * |d q| * V2 v (z p) (z q) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← mul_zero (g p), ← e1 (z p), Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [V2_symm]; ring
    have e4 : ∑ p, ∑ q, pl d t p q * V2 v (z p) (z q) =
        ∑ p, ∑ q, |d p| * g q * V2 v (z p) (z q) + ∑ p, ∑ q, g p * |d q| * V2 v (z p) (z q) -
          ∑ p, ∑ q, K p q * V2 v (z p) (z q) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hD]; ring
    rw [e4, e2, e3, add_zero, zero_sub, ← Finset.sum_neg_distrib]
    unfold Ph2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hsplit, h1, h1]; ring
  rw [← e]; exact h

lemma core (α β : Type) [Fintype α] [Fintype β] [Nonempty α] (d t : α → ℝ) (v : β → Space 3)
    (y : α → β → ℝ) (X e : ℝ) (hd : ∀ p, d p ≠ 0)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j])
    (h1 : ∀ p, V2 v (y p) (fun _ => 1) = -X) (hb : balance d t v y X e) :
    0 ≤ explicit d t v y X e := by
  set W := V2 v (fun _ => 1) (fun _ => 1) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    rw [mul_one, mul_one]; exact abs_nonneg _
  have hWe : W = ∑ j, ∑ k, |ar (v j) (v k)| := by simp only [hW, V2, mul_one]
  rcases hW0.eq_or_lt with hz | hpos
  · have har : ∀ j k, ar (v j) (v k) = 0 := by
      intro j k
      rw [hWe] at hz
      have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => abs_nonneg (ar (v j) (v k))).1 hz.symm j (Finset.mem_univ j)
      exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).1 a1 k
        (Finset.mem_univ k))
    have z2 : ∀ a b, V2 v a b = 0 := fun a b => by simp [V2, har]
    have z3 : ∀ a b, V3 v a b = 0 := fun a b => by simp [V3, vol_ar v har]
    have hX : X = 0 := by
      obtain ⟨p⟩ := ‹Nonempty α›
      have := h1 p
      rw [z2] at this; linarith
    unfold explicit
    simp [z2, z3, hX]
  set C := ∑ p, |d p| with hC
  have hC0 : 0 < C := Finset.sum_pos (fun p _ => abs_pos.2 (hd p)) Finset.univ_nonempty
  set Z := mix d y with hZ
  set R := ∑ p, ∑ q, pl d t p q with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => abs_nonneg _
  have hZ1 : V2 v Z (fun _ => 1) = -(C * X) := by
    have : V2 v Z (fun _ => 1) = ∑ p, |d p| * V2 v (y p) (fun _ => 1) := V2_sum v _ y _
    rw [this, hC, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [h1]; ring
  -- the orthogonal part
  have s1 := schur d t hd v hpos (fun p j => y p j - C⁻¹ * Z j) (by
    intro p
    have h := V2_sub v (y p) Z (fun _ => 1) (fun _ => 0) C⁻¹
    have z0 : ∀ a, V2 v a (fun _ => 0) = 0 := fun a => by simp [V2]
    simp only [mul_zero, sub_zero] at h
    rw [h, z0, z0, h1, hZ1]
    field_simp
    ring) (by
    intro j
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change Z j - C * (C⁻¹ * Z j) = 0
    field_simp
    ring)
  have s2 : ∑ p, ∑ q, pl d t p q * V2 v (fun j => y p j - C⁻¹ * Z j) (fun j => y q j - C⁻¹ * Z j) =
      ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) -
        2 * C⁻¹ * (∑ p, (∑ q, pl d t p q) * V2 v Z (y p)) + C⁻¹ ^ 2 * (R * V2 v Z Z) := by
    have a1 : ∑ p, ∑ q, pl d t p q * V2 v Z (y q) = ∑ p, (∑ q, pl d t p q) * V2 v Z (y p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      unfold pl; rw [abs_sub_comm]
    have a2 : ∑ p, ∑ q, pl d t p q * V2 v (y p) Z = ∑ p, (∑ q, pl d t p q) * V2 v Z (y p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by rw [V2_symm]
    have a3 : R * V2 v Z Z = ∑ p, ∑ q, pl d t p q * V2 v Z Z := by
      simp only [hR, Finset.sum_mul]
    rw [show 2 * C⁻¹ * (∑ p, (∑ q, pl d t p q) * V2 v Z (y p)) =
      C⁻¹ * (∑ p, ∑ q, pl d t p q * V2 v Z (y q)) + C⁻¹ * ∑ p, ∑ q, pl d t p q * V2 v (y p) Z by
        rw [a1, a2]; ring, a3]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [V2_sub]; ring
  rw [s2] at s1
  have s3 := V2_cs v Z
  rw [← hW, hZ1] at s3
  -- the mean part
  set s := -(C * X) / W with hs
  have s4 := af_low v hind (by rw [← hWe]; exact hpos.ne') (fun j => Z j - s * 1) (by
    have h := V2_sub v Z (fun _ => 1) (fun _ => 1) (fun _ => 0) s
    have z0 : ∀ a, V2 v a (fun _ => 0) = 0 := fun a => by simp [V2]
    simp only [mul_zero, sub_zero] at h
    rw [z0, z0, hZ1, ← hW] at h
    have h' : V2 v (fun j => Z j - s * 1) (fun _ => 1) = 0 := by
      rw [h, hs]; field_simp; ring
    simpa only [V2, mul_one] using h')
  have s5 : V3 v Z Z - s * V3 v (fun _ => 1) Z - s * V3 v Z (fun _ => 1) +
      s ^ 2 * V3 v (fun _ => 1) (fun _ => 1) ≤ 0 := by
    rw [← V3_sub]; exact s4
  rw [V3_symm v (fun _ => 1) Z] at s5
  have s6 : 0 ≤ V3 v (fun _ => 1) (fun _ => 1) := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
      rw [mul_one, mul_one]; exact vol_nn v i j k
  have s7 : e * W + V3 v Z (fun _ => 1) = R * X := hb
  have he : e = (R * X - V3 v Z (fun _ => 1)) / W := by
    field_simp; linarith
  unfold explicit
  rw [← hC, ← hZ]
  set S := ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q)
  set G := ∑ p, (∑ q, pl d t p q) * V2 v Z (y p)
  set q1 := V3 v Z (fun _ => 1)
  set q2 := V3 v Z Z
  set q3 := V3 v (fun _ => 1) (fun _ => 1)
  set q4 := V2 v Z Z
  have k1 : q2 ≤ 2 * s * q1 := by nlinarith [mul_nonneg (sq_nonneg s) s6]
  have k2 : C⁻¹ ^ 2 * (R * q4) ≤ R * X ^ 2 / W := by
    have : q4 ≤ (-(C * X)) ^ 2 / W := by rw [le_div_iff₀ hpos]; exact s3
    calc C⁻¹ ^ 2 * (R * q4) ≤ C⁻¹ ^ 2 * (R * ((-(C * X)) ^ 2 / W)) := by gcongr
      _ = R * X ^ 2 / W := by field_simp
  have k3 : 2 / C * q2 ≤ 2 / C * (2 * s * q1) :=
    mul_le_mul_of_nonneg_left k1 (by positivity)
  have k4 : 2 / C * (2 * s * q1) = -(4 * X * q1 / W) := by rw [hs]; field_simp; ring
  have k5 : 4 * e * X = 4 * (R * X ^ 2 / W) - 4 * X * q1 / W := by rw [he]; field_simp
  have k6 : 0 ≤ R * X ^ 2 / W := by positivity
  have k7 : 2 / C * (q2 + G) = 2 / C * q2 + 2 * C⁻¹ * G := by field_simp
  rw [k5, k7]
  linarith



/-! ### The symmetric contraction with two free arguments -/

noncomputable section
open Finset

variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]

def det4 (a b c d : Space 4) := |(Matrix.of ![a,b,c,d]).det|
def flat (a b : ℝ) : Space 4 := ![a,b,0,0]
def lift3 (x : Space 3) : Space 4 := ![0,x 0,x 1,x 2]

lemma det4_expand (a b c d : Space 4) :
    det4 a b c d = |a 0 * (Matrix.of ![low b, low c, low d]).det -
      b 0 * (Matrix.of ![low a, low c, low d]).det +
      c 0 * (Matrix.of ![low a, low b, low d]).det -
      d 0 * (Matrix.of ![low a, low b, low c]).det| := by
  unfold det4
  rw [Matrix.det_succ_row_zero]
  congr 1
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, low]
  ring

lemma det4_left (a b c d : Space 4) : det4 a b c d = det4 b a c d := by
  rw [det4_expand,det4_expand,← abs_neg]
  congr 1
  simp only [det3,ar]; ring

lemma det4_right (a b c d : Space 4) : det4 a b c d = det4 a b d c := by
  rw [det4_expand,det4_expand,← abs_neg]
  congr 1
  simp only [det3,ar]; ring

lemma det4_blocks (a b c d : Space 4) : det4 a b c d = det4 c d a b := by
  rw [det4_expand,det4_expand]
  congr 1
  simp only [det3,ar]; ring

lemma det4_three (r s t u w z : ℝ) (x : Space 4) :
    det4 (flat r s) (flat t u) (flat w z) x = 0 := by
  simp [det4_expand,det3,ar,flat,low]

lemma det4_zero (a b c d : Space 3) :
    det4 (lift3 a) (lift3 b) (lift3 c) (lift3 d) = 0 := by
  simp [det4_expand,lift3]

lemma det4_one (r s : ℝ) (x y z : Space 3) :
    det4 (flat r s) (lift3 x) (lift3 y) (lift3 z) =
      |r| * |(Matrix.of ![x,y,z]).det| := by
  have el (v : Space 3) : low (lift3 v) = v := by funext i; fin_cases i <;> rfl
  simp only [det4_expand, el]
  change |r * _ - 0 * _ + 0 * _ - 0 * _| = _
  simp [abs_mul]

lemma det4_two (r s t u : ℝ) (x y : Space 3) :
    det4 (flat r s) (flat t u) (lift3 x) (lift3 y) = |r*u-t*s| * |ar x y| := by
  rw [det4_expand, ← abs_mul]
  congr 1
  simp [det3,ar,low,lift3,flat]
  ring

lemma det4_cross (r s t u : ℝ) (x y : Space 3) :
    det4 (flat r s) (lift3 x) (flat t u) (lift3 y) = |r*u-t*s| * |ar x y| := by
  rw [det4_expand, ← abs_mul, ← abs_neg]
  congr 1
  simp [det3,ar,low,lift3,flat]
  ring

def probe (u : ι → Space 4) (A : ι → ι → ℝ) (z w : Space 4) :=
  ∑ i, ∑ j, det4 (u i) (u j) z w * A i j

lemma probe_symm (u : ι → Space 4) (A : ι → ι → ℝ) (z w : Space 4) :
    probe u A z w = probe u A w z := by
  unfold probe
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [det4_right]

lemma probe_zero (u : ι → Space 4) (A : ι → ι → ℝ) (hw : wallZero u A (fun _ _ => 0))
    (z : Space 4) : ∑ i, probe u A (u i) z = 0 := by
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.2.1, p.2.2, p.1]
      invFun := fun f => (f 2, f 0, f 1)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  have h := scalar_wall u A hw z
  rw [← e.sum_comp,Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type] at h
  exact h

lemma contraction (u : ι → Space 4) (A : ι → ι → ℝ) (ξ : Space 4) :
    matHodge u ξ A (fun _ _ => 0) = ∑ i, ∑ j, probe u A (u i) (u j) * A i j := by
  let e : (ι × ι × ι × ι) ≃ (Fin 4 → ι) :=
    { toFun := fun p => ![p.2.2.1, p.2.2.2, p.1, p.2.1]
      invFun := fun f => (f 2, f 3, f 0, f 1)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  unfold matHodge
  rw [← e.sum_comp]
  simp only [mul_zero,add_zero,Fintype.sum_prod_type,probe,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [← mul_assoc]
  rfl

/-! ### Block decomposition. The plane is allowed to meet the hyperplane in a member.
Such a member is included in the hyperplane block only. -/

structure Split (u : ι → Space 4) (P : α → ι) (Q : β → ι)
    (d t : α → ℝ) (v : β → Space 3) : Prop where
  part (f : ι → ℝ) : ∑ i, f i = (∑ p, f (P p)) + ∑ j, f (Q j)
  point (p) : u (P p) = flat (d p) (t p)
  high (j) : u (Q j) = lift3 (v j)

def row (v : β → Space 3) (a : β → ℝ) (j : β) := ∑ i, |ar (v i) (v j)| * a i

def mass (v : β → Space 3) (b : β → β → ℝ) := ∑ i, ∑ j, |ar (v i) (v j)| * b i j

def area (d t : α → ℝ) (c : α → α → ℝ) := ∑ p, ∑ q, pl d t p q * c p q

def dens (v : β → Space 3) (b : β → β → ℝ) (k : β) := ∑ i, ∑ j, vol v i j k * b i j

lemma row_eval (v : β → Space 3) (a b : β → ℝ) :
    ∑ j, row v a j * b j = V2 v a b := by
  simp only [row,sum_mul,V2]
  rw [sum_comm]

section
variable {u : ι → Space 4} {P : α → ι} {Q : β → ι} {d t : α → ℝ} {v : β → Space 3}
    {A : ι → ι → ℝ}
    (s : Split u P Q d t v) (sym : ∀ i j, A i j = A j i)

include s sym

lemma pair_split (F : Space 4 → Space 4 → ℝ) (hF : ∀ a b, F a b = F b a) :
    ∑ i, ∑ j, F (u i) (u j) * A i j =
      (∑ p, ∑ q, F (flat (d p) (t p)) (flat (d q) (t q)) * A (P p) (P q)) +
      (∑ p, ∑ j, F (flat (d p) (t p)) (lift3 (v j)) * (2 * A (P p) (Q j))) +
      ∑ i, ∑ j, F (lift3 (v i)) (lift3 (v j)) * A (Q i) (Q j) := by
  rw [s.part]
  have sp (i : ι) := s.part (fun j => F (u i) (u j) * A i j)
  simp only [sp,sum_add_distrib]
  simp only [s.point,s.high]
  have h : (∑ i, ∑ p, F (lift3 (v i)) (flat (d p) (t p)) * A (Q i) (P p)) =
      ∑ p, ∑ i, F (flat (d p) (t p)) (lift3 (v i)) * A (P p) (Q i) := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by rw [hF,sym]
  simp only [h,show ∀ x : ℝ, 2*x = x+x from fun x => two_mul x,mul_add,sum_add_distrib]
  ring

lemma pp (a b c e : ℝ) :
    probe u A (flat a b) (flat c e) =
      |a*e-c*b| * mass v (fun i j => A (Q i) (Q j)) := by
  unfold probe
  rw [pair_split s sym (fun x y => det4 x y (flat a b) (flat c e)) (fun _ _ => det4_left ..)]
  have h (i j : Space 4) := det4_blocks i j (flat a b) (flat c e)
  simp only [h,det4_three,det4_two,zero_mul,sum_const_zero,zero_add,mass,mul_sum,mul_assoc]

lemma pq (a b : ℝ) (j : β) :
    probe u A (flat a b) (lift3 (v j)) =
      |a| * dens v (fun k l => A (Q k) (Q l)) j +
      ∑ p, |d p*b-a*t p| * row v (fun i => 2*A (P p) (Q i)) j := by
  unfold probe
  rw [pair_split s sym (fun x y => det4 x y (flat a b) (lift3 (v j))) (fun _ _ => det4_left ..)]
  have h (k l : β) : det4 (lift3 (v k)) (lift3 (v l)) (flat a b) (lift3 (v j)) =
      |a| * vol v k l j := by
    rw [det4_blocks,det4_one,vol_s2 v k l j,vol_s1 v k j l]
    rfl
  simp only [h,det4_three,det4_cross,zero_mul,sum_const_zero,zero_add,dens,row,mul_sum,mul_assoc]
  rw [add_comm]

lemma qq (i j : β) :
    probe u A (lift3 (v i)) (lift3 (v j)) =
      area d t (fun p q => A (P p) (P q)) * |ar (v i) (v j)| +
      ∑ k, vol v i j k * mix d (fun p l => 2*A (P p) (Q l)) k := by
  unfold probe
  rw [pair_split s sym (fun x y => det4 x y (lift3 (v i)) (lift3 (v j))) (fun _ _ => det4_left ..)]
  simp only [det4_two,det4_one,det4_zero,zero_mul,sum_const_zero,add_zero,area,pl,sum_mul,mix,mul_sum]
  congr 1
  · exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
    rw [vol_s2 v i j k,vol_s1 v i k j]
    unfold vol; ring
end

/-- A second difference localized to a single corner recovers the coefficient
of its absolute value, without making an ordering choice on the plane points. -/
lemma jumps (b f : α → ℝ) (c : ℝ) (hi : Function.Injective b)
    (h : ∀ s, c + ∑ p, |s-b p| * f p = 0) :
    (∀ p, f p = 0) ∧ c = 0 := by
  classical
  have hf (p : α) : f p = 0 := by
    obtain ⟨δ,hd,hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, q ≠ p → δ ≤ |b p - b q| := by
      by_cases ht : (univ.erase p).Nonempty
      · obtain ⟨q,hq,hmin⟩ := exists_min_image (univ.erase p) (fun q => |b p - b q|) ht
        refine ⟨_,abs_pos.2 (sub_ne_zero.mpr (hi.ne (mem_erase.mp hq).1.symm)),?_⟩
        intro r hr
        exact hmin r (mem_erase.mpr ⟨hr,mem_univ _⟩)
      · exact ⟨1,one_pos,fun q hq => (ht ⟨q,mem_erase.mpr ⟨hq,mem_univ _⟩⟩).elim⟩
    let G (q : α) := |b p+δ-b q| * f q + |b p-δ-b q| * f q - 2*(|b p-b q| * f q)
    have hs : ∑ q, G q = 0 := by
      simp only [G,sum_sub_distrib,sum_add_distrib,← mul_sum]
      linarith [h (b p+δ),h (b p-δ),h (b p)]
    rw [sum_eq_single p] at hs
    · simp only [G,add_sub_cancel_left,sub_sub_cancel_left,abs_neg,abs_of_pos hd,
        sub_self,abs_zero,zero_mul,mul_zero,sub_zero] at hs
      exact (mul_eq_zero.mp (show δ*f p = 0 by linarith)).resolve_left hd.ne'
    · intro q _ hq
      rcases le_abs.mp (hδ q hq) with hq'|hq'
      · unfold G
        rw [abs_of_nonneg (by linarith : 0 ≤ b p+δ-b q),
            abs_of_nonneg (by linarith : 0 ≤ b p-δ-b q),
            abs_of_nonneg (by linarith : 0 ≤ b p-b q)]
        ring
      · unfold G
        rw [abs_of_nonpos (by linarith : b p+δ-b q ≤ 0),
            abs_of_nonpos (by linarith : b p-δ-b q ≤ 0),
            abs_of_nonpos (by linarith : b p-b q ≤ 0)]
        ring
    · simp
  exact ⟨hf,by simpa [hf] using h 0⟩

lemma recover (d t g : α → ℝ) (X c : ℝ) (hd : ∀ p, d p ≠ 0)
    (hi : Function.Injective (fun p => t p / d p))
    (h : ∀ b : ℝ, (∑ p, |d p*b - 1*t p| * X) +
      (c + ∑ p, |d p*b - 1*t p| * g p) = 0) :
    (∀ p, g p = -X) ∧ c = 0 := by
  have f := jumps (fun p => t p / d p) (fun p => |d p| * (X + g p)) c hi
  have step (b : ℝ) : c + (∑ p, |b - t p / d p| * (|d p| * (X + g p))) = 0 := by
    have aux (p : α) : |b - t p / d p| * (|d p| * (X + g p)) =
        |d p*b - 1*t p| * X + |d p*b - 1*t p| * g p := by
      rw [← mul_assoc,← abs_mul,← mul_add]
      congr 2
      field_simp [hd p]
    simp only [aux,sum_add_distrib]; linarith [h b]
  obtain ⟨h1,h2⟩ := f step
  refine ⟨fun p => ?_,h2⟩
  have eq := (mul_eq_zero.mp (h1 p)).resolve_left (abs_ne_zero.mpr (hd p))
  linarith

/-! ### Testing the scalar equation with plane and hyperplane vectors -/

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

lemma plane_test (hd : ∀ p, d p ≠ 0) (hi : Function.Injective (fun p => t p / d p))
    (h : ∀ b : ℝ, (∑ p, |d p*b-1*t p| * X) + ∑ j, mixedBlock d t v y B 1 b j = 0) :
    (∀ p, V2 v (y p) (fun _ => 1) = -X) ∧ ∑ j, B j = 0 := by
  apply recover d t _ X _ hd hi
  intro b
  have h' := mixed_eval d t v y B 1 b (fun _ => 1)
  simp only [mul_one,abs_one,one_mul] at h'
  simpa only [one_mul,h'] using h b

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


section
variable (d t : α → ℝ) (v : β → Space 3) (y : α → β → ℝ) (X e : ℝ) (B : β → ℝ)

lemma mixed_term :
    ∑ p, ∑ j, mixedBlock d t v y B (d p) (t p) j * y p j =
      (∑ j, B j * mix d y j) + ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) := by
  simp only [mixed_eval,sum_add_distrib]
  congr 1
  · simp only [mix,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    rfl

lemma high_term (b : β → β → ℝ) :
    ∑ i, ∑ j, highBlock d v y e i j * b i j =
      e * mass v b + ∑ k, dens v b k * mix d y k := by
  simp only [highBlock,add_mul,sum_add_distrib,sum_mul]
  congr 1
  · simp only [mass,mul_sum,mul_assoc]
  · unfold dens
    simp only [sum_mul]
    rw [sum_comm (f:=fun k i => ∑ j, vol v i j k * b i j * mix d y k)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma evaluate (c : α → α → ℝ) (b : β → β → ℝ) (he : e = area d t c) (hX : X = mass v b)
    (hB : B = dens v b) :
    (∑ p, ∑ q, |d p*t q-d q*t p| * X * c p q) +
      (∑ p, ∑ j, mixedBlock d t v y B (d p) (t p) j * y p j) +
      (∑ i, ∑ j, highBlock d v y e i j * b i j) =
    2 * e * X + 2 * (∑ j, B j * mix d y j) + ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) := by
  have hp : (∑ p, ∑ q, |d p*t q-d q*t p| * X * c p q) = e * X := by
    rw [he]
    simp only [area,pl,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hp,mixed_term,high_term,← hB,← hX]
  ring

lemma positive [Nonempty α] (hd : ∀ p, d p ≠ 0)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j])
    (hi : Function.Injective (fun p => t p / d p))
    (hp : ∀ b : ℝ, (∑ p, |d p*b-1*t p| * X) + ∑ j, mixedBlock d t v y B 1 b j = 0)
    (ht : ∀ j, (∑ p, mixedBlock d t v y B (d p) (t p) j) +
      ∑ i, highBlock d v y e i j = 0) :
    0 ≤ 2 * e * X + 2 * (∑ j, B j * mix d y j) + ∑ p, ∑ q, pl d t p q * V2 v (y p) (y q) := by
  obtain ⟨hy,hB⟩ := plane_test d t v y X B hd hi hp
  have hb : balance d t v y X e := by
    have h := hyperplane_test d t v y e B ht (fun _ => 1)
    simp only [hy,mul_one,hB,mul_zero,zero_add,mul_neg,sum_neg_distrib,← sum_mul] at h
    unfold balance
    linarith
  have hn := core _ _ d t v y X e hd hind hy hb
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
  refine hn.trans (le_of_eq ?_)
  unfold explicit
  field_simp
  linarith
end


lemma by_blocks {u : ι → Space 4} {P : α → ι} {Q : β → ι} {d t : α → ℝ}
    {v : β → Space 3} [Nonempty α] (s : Split u P Q d t v)
    (inj : Function.Injective P) (hd : ∀ p, d p ≠ 0)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hv : ∀ i j, i ≠ j → LinearIndependent ℝ ![v i, v j])
    (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i)
    (hw : wallZero u A (fun _ _ => 0)) (ξ : Space 4) :
    0 ≤ matHodge u ξ A (fun _ _ => 0) := by
  have hi : Function.Injective (fun p => t p / d p) := by
    intro p q e
    by_contra hh
    have h := LinearIndependent.pair_iff.mp (hind _ _ (inj.ne hh)) (d q) (-d p)
    rw [s.point,s.point] at h
    have e' : t p * d q = t q * d p := (div_eq_div_iff (hd p) (hd q)).mp e
    refine hd q (h ?_).1
    funext k
    fin_cases k <;> simp [flat] <;> linarith
  let y (p : α) (j : β) := 2 * A (P p) (Q j)
  let b (i j : β) := A (Q i) (Q j)
  let c (p q : α) := A (P p) (P q)
  have hp (w : ℝ) : (∑ p, |d p*w-1*t p| * mass v b) +
      ∑ j, mixedBlock d t v y (dens v b) 1 w j = 0 := by
    have h := probe_zero u A hw (flat 1 w)
    rw [s.part] at h
    simp only [s.point,s.high,pp s hs] at h
    have hq (j : β) := (probe_symm u A (lift3 (v j)) (flat 1 w)).trans (pq s hs 1 w j)
    simp only [hq] at h
    exact h
  have ht (j : β) : (∑ p, mixedBlock d t v y (dens v b) (d p) (t p) j) +
      ∑ i, highBlock d v y (area d t c) i j = 0 := by
    have h := probe_zero u A hw (lift3 (v j))
    rw [s.part] at h
    simp only [s.point,s.high,pq s hs,qq s hs] at h
    exact h
  rw [contraction,pair_split s hs _ (probe_symm u A)]
  simp only [pp s hs,pq s hs,qq s hs]
  exact (evaluate d t v y (mass v b) (area d t c) (dens v b) c b rfl rfl rfl).symm ▸
    positive d t v y (mass v b) (area d t c) (dens v b) hd hv hi hp ht

lemma assemble (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) (hst : standard u)
    (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i)
    (hw : wallZero u A (fun _ _ => 0)) (ξ : Space 4) :
    0 ≤ matHodge u ξ A (fun _ _ => 0) := by
  classical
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
  refine by_blocks s Subtype.val_injective (fun p => p.2) hind ?_ A hs hw ξ
  intro i j hij
  rw [LinearIndependent.pair_iff]
  intro a b h
  refine LinearIndependent.pair_iff.mp (hind i j fun e => hij (Subtype.ext e)) a b ?_
  funext k
  refine Fin.cases ?_ (fun k => congrFun h k) k
  change a * u i 0 + b * u j 0 = 0
  rw [i.2,j.2]; ring

end
end EvenSection

open EvenSection in
theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro ι _ u h hsp hs ξ _ A ha _ hw
  exact assemble u h hsp hs A ha hw ξ

