import OMAStatements.S_mo_153375
import Mathlib

/-!
# Binary relations and square saturation on the same cover

A binary product must be tested against squares of arbitrary
cocycles, not merely against coboundaries. And a trivial square
does not imply triviality in an arbitrary group. The second
child isolates precisely the square-root step on the surfaces
at issue. The first child still requires the geometry, including
smoothness and a common cover. Only its exponent choices are finite.

Credit: @TheBeems
-/

namespace OMA.R_mo_153375_R1
open AlgebraicGeometry CategoryTheory OMA.S_mo_153375
open scoped BigOperators

variable {X : Scheme} {ι : Type} {U : ι → X.Opens} {r : ℕ}

private theorem intProduct_isCocycle (g : Fin r → TransitionFamily U)
    (hg : ∀ a, IsCocycle (g a)) (e : Fin r → ℤ) :
    IsCocycle (U := U) (fun i j => ∏ a : Fin r, g a i j ^ e a) := by
  intro i j k
  dsimp only
  simp only [map_prod, map_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro a _
  let W := (U i ⊓ U j) ⊓ U k
  have hpow := congrArg (fun t : (Γ(X, W))ˣ => t ^ e a) (hg a i j k)
  simpa only [mul_zpow] using hpow

private theorem binaryDescent (g : Fin r → TransitionFamily U)
    (hg : ∀ a, IsCocycle (g a))
    (test : ∀ b : Fin r → ℤ, (∀ a, b a = 0 ∨ b a = 1) →
      ∀ t : TransitionFamily U, IsCocycle t →
        IsCoboundary (U := U) (fun i j => (∏ a : Fin r, g a i j ^ b a) * (t i j)^2) →
          ∀ a, b a = 0)
    (sat : ∀ t : TransitionFamily U, IsCocycle t →
      IsCoboundary (U := U) (fun i j => (t i j)^2) → IsCoboundary t)
    (e : Fin r → ℤ)
    (he : IsCoboundary (U := U) (fun i j => ∏ a : Fin r, g a i j ^ e a))
    (a : Fin r) : e a = 0 := by
  suffices aux : ∀ n : ℕ, (e a).natAbs < n → e a = 0 from
    aux _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    intro hn
    let b (j : Fin r) := e j % 2
    let q (j : Fin r) := e j / 2
    let t : TransitionFamily U := fun i j => ∏ c : Fin r, g c i j ^ q c
    have ht : IsCocycle t := intProduct_isCocycle g hg q
    have splitE (c : Fin r) : e c = b c + (q c + q c) := by unfold b q; omega
    have eq : (fun i j => ∏ c : Fin r, g c i j ^ e c) =
        (fun i j => (∏ c : Fin r, g c i j ^ b c) * (t i j)^2 : TransitionFamily U) := by
      funext i j
      unfold t
      rw [pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro c _
      rw [splitE c, zpow_add, zpow_add]
    rw [eq] at he
    have hb := test b (by intro c; unfold b; omega) t ht he
    have hq : IsCoboundary t := by
      apply sat t ht
      simpa only [hb, zpow_zero, Finset.prod_const_one, one_mul] using he
    by_cases ha : e a = 0
    · exact ha
    have hhalf : (q a).natAbs < n := by
      have h := splitE a
      have h' := hb a
      omega
    have hz : q a = 0 := ih q hq hhalf
    have h := splitE a
    rw [hb, hz] at h
    exact h.trans (by norm_num)

/-- Construct one smooth surface with binary independence modulo squares. -/
def H1 : Prop :=
  ∃ (d : ℕ) (_ : 7 ≤ d) (f : PolynomialRing) (_ : f ≠ 0) (_ : f.IsHomogeneous d)
    (A : ℕ → AddSubgroup (CoordinateRing f)) (grading : GradedRing A)
    (hA : ∀ k, A k = degreePiece f k),
    letI := grading
    let n := d * (2 * d ^ 2 + 7 - 6 * d) / 3
    Smooth (toComplex A hA) ∧
      ∃ (J : Type) (V : J → (Proj A).Opens), (⨆ i, V i) = ⊤ ∧
        ∃ g : Fin n → TransitionFamily V, (∀ a, IsCocycle (g a)) ∧
          ∀ b : Fin n → ℤ, (∀ a, b a = 0 ∨ b a = 1) →
          ∀ t : TransitionFamily V, IsCocycle t →
            IsCoboundary (U := V) (fun i j => (∏ a : Fin n, g a i j ^ b a) * (t i j)^2) →
              ∀ a, b a = 0

/-- Exclude two-torsion, uniformly on covers of these smooth hypersurfaces. -/
def H2 : Prop :=
  ∀ (d : ℕ), 7 ≤ d → ∀ (f : PolynomialRing), f ≠ 0 → f.IsHomogeneous d →
    ∀ (A : ℕ → AddSubgroup (CoordinateRing f)) (grading : GradedRing A)
      (hA : ∀ k, A k = degreePiece f k),
      letI := grading
      Smooth (toComplex A hA) →
      ∀ (J : Type) (V : J → (Proj A).Opens), (⨆ i, V i) = ⊤ →
        ∀ t : TransitionFamily V, IsCocycle t →
          IsCoboundary (U := V) (fun i j => (t i j)^2) → IsCoboundary t

theorem main : H1 → H2 → type_of% @OMA.S_mo_153375.main := by
  intro h1 h2
  obtain ⟨d,hd,f,hf,hom,A,grading,hA,sm,J,V,cover,g,hg,test⟩ := h1
  letI := grading
  refine ⟨d,hd,f,hf,hom,A,grading,hA,sm,J,V,cover,g,hg,?_⟩
  exact binaryDescent g hg test (h2 d hd f hf hom A grading hA sm J V cover)

end OMA.R_mo_153375_R1
