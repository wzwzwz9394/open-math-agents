import OMAStatements.S_mo_396168

/-!
# Building a finite window of negative twists by exact sequences

S encodes a short exact sequence of bundles on the given charts.
H1 asks for an exceptional family and a finite construction of the
first l twists from it, using any two terms of S to make the third.
This is a sufficient construction problem, with no quantification
over test complexes. We do not assume that every full family admits
such a construction without taking summands.

H2 is the long exact sequence test in the first argument. One can
seek it via splittings on the affine intersections, then the long
exact cohomology sequence for total cochains.

H3 is independent of the exceptional family. In the tautological
frame x / x_i (writing x_i for x (u i)), coefficients pass from
frame j to i by x_i / x_j. For a point a of U i, consider the l-1
forms x_j - (a_j / a_i) x_i for j different from i. Their common
zero set lies in U i by the cover property. The Koszul complex uses
only the indicated twists. The proposed local argument is to apply
Hom into K, restrict to U i by contraction off the common zeros,
and split the resulting acyclic complex on this affine chart. At a
all Koszul maps vanish, leaving shifts of the fiber of K. This route
does not require those l-1 forms to be a regular sequence.
-/

namespace OMA.R_mo_396168_R2

open OMA.S_mo_396168

def H1 : Prop :=
  ∀ (m l : ℕ) (X : Set (Coord m)) (u : Fin l → Fin m), SmoothToric X u →
    let U := fun i => {x ∈ X | x (u i) ≠ 0}
    let L : ℕ → VBundle m l := fun d =>
      ⟨1, fun i j x => (x (u i) / x (u j)) ^ d • (1 : Mat 1 1)⟩
    let S := fun A B C : VBundle m l =>
      Glues U A ∧ Glues U B ∧ Glues U C ∧
      ∃ f : Fin l → Coord m → Mat B.rk A.rk,
      ∃ g : Fin l → Coord m → Mat C.rk B.rk,
        (∀ i, RegMat (U i) (f i) ∧ RegMat (U i) (g i)) ∧
        (∀ i j, ∀ x ∈ U i ∩ U j,
          f i x * A.tr i j x = B.tr i j x * f j x ∧
          g i x * B.tr i j x = C.tr i j x * g j x) ∧
        ∀ i, ∀ x ∈ U i,
          Function.Injective (f i x).mulVec ∧
          LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
          Function.Surjective (g i x).mulVec
    ∃ r : ℕ, ∃ V : Fin r → SequenceData m l,
      (∀ i, Bounded U (V i) ∧ 0 < ((V i).obj 0).rk ∧
        (∀ k, ((V i).obj (k+1)).rk = 0) ∧ ScalarEnd U ((V i).obj 0)) ∧
      (∀ i j t, j < i ∨ (i = j ∧ 0 < t) → ZeroHom U ((V i).obj 0) (V j) t) ∧
      ∃ N : ℕ, ∃ F : ℕ → VBundle m l,
        (∀ d < l, ∃ n < N, F n = L d) ∧
        ∀ n < N, (∃ i, F n = (V i).obj 0) ∨
          ∃ a < n, ∃ b < n,
            S (F n) (F a) (F b) ∨ S (F a) (F n) (F b) ∨ S (F a) (F b) (F n)

def H2 : Prop :=
  ∀ (m l : ℕ) (X : Set (Coord m)) (u : Fin l → Fin m), SmoothToric X u →
    let U := fun i => {x ∈ X | x (u i) ≠ 0}
    let S := fun A B C : VBundle m l =>
      Glues U A ∧ Glues U B ∧ Glues U C ∧
      ∃ f : Fin l → Coord m → Mat B.rk A.rk,
      ∃ g : Fin l → Coord m → Mat C.rk B.rk,
        (∀ i, RegMat (U i) (f i) ∧ RegMat (U i) (g i)) ∧
        (∀ i j, ∀ x ∈ U i ∩ U j,
          f i x * A.tr i j x = B.tr i j x * f j x ∧
          g i x * B.tr i j x = C.tr i j x * g j x) ∧
        ∀ i, ∀ x ∈ U i,
          Function.Injective (f i x).mulVec ∧
          LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
          Function.Surjective (g i x).mulVec
    ∀ K, Bounded U K →
      ∀ A B C : VBundle m l, (S C A B ∨ S A C B ∨ S A B C) →
        (∀ t, ZeroHom U A K t) → (∀ t, ZeroHom U B K t) → ∀ t, ZeroHom U C K t

def H3 : Prop :=
  ∀ (m l : ℕ) (X : Set (Coord m)) (u : Fin l → Fin m), SmoothToric X u →
    let U := fun i => {x ∈ X | x (u i) ≠ 0}
    let L : ℕ → VBundle m l := fun d =>
      ⟨1, fun i j x => (x (u i) / x (u j)) ^ d • (1 : Mat 1 1)⟩
    ∀ K, Bounded U K → (∀ d < l, ∀ t, ZeroHom U (L d) K t) → ExactOnFibers U K

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_396168.main := by
  intro build transfer detect m l X u hX
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨r, V, hv, he, N, F, window, steps⟩ := build m l X u hX
  refine ⟨r, V, hv, he, ?_⟩
  intro K hK orth
  have vanish : ∀ n < N, ∀ t, ZeroHom U (F n) K t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases steps n hn with ⟨i, hi⟩ | ⟨a, ha, b, hb, hs⟩
      · rw [hi]
        exact orth i
      · exact transfer m l X u hX K hK (F a) (F b) (F n) hs
          (ih a ha (ha.trans hn)) (ih b hb (hb.trans hn))
  apply detect m l X u hX K hK
  intro d hd
  obtain ⟨n, hn, e⟩ := window d hd
  rw [← e]
  exact vanish n hn

end OMA.R_mo_396168_R2
