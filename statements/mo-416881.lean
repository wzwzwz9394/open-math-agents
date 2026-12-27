import Mathlib

/-!
# Finite anti-flag transitive projective planes are Desarguesian

Source: https://mathoverflow.net/questions/416881
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 416881, 2022). Let `Γ` be an axiomatic projective plane whose automorphism
group acts transitively on the anti-flags, the point-line pairs `(u, V)` such that `u` is not
incident with `V`. For infinite planes this does not even force the plane to be Moufang, but the
asker expects that a finite such plane is Desarguesian, that is, isomorphic to `ℙ²(𝔽_q)` for some
finite field `𝔽_q`, and asks for a reference. A comment notes that Cameron and Kantor credit this
result to Ostrom and Wagner (Theorem 2.1 of Cameron–Kantor, J. Algebra 60 (1979)).

`main` states the result: if a finite projective plane has, for any two anti-flags `(p, l)` and
`(p', l')`, a collineation sending `p` to `p'` and `l` to `l'`, then there are a finite field `F`
and bijections from the points and from the lines onto `ℙ(F³)` under which a point lies on a line
exactly when the corresponding vectors have dot product `0`. A disproof is a finite projective
plane whose collineation group is transitive on anti-flags but which is not isomorphic to `ℙ²(F)`
for any finite field `F`.

Conventions:
* A projective plane is `Configuration.ProjectivePlane P L` for a type `P` of points, a type `L` of
  lines and the incidence relation `p ∈ l`. Its axioms say that two distinct points lie on a line,
  two distinct lines meet in a point, two distinct points lie on at most one common line, no line
  contains every point, no point lies on every line, and some three points and three lines are in
  general position. So every plane here is non-degenerate. `[Finite P]` says the plane is finite
  (the set of lines is then finite too).
* An automorphism of the plane (a collineation) is a pair of bijections `σ : P ≃ P` and
  `τ : L ≃ L` that preserves incidence in both directions: `q ∈ m ↔ σ q ∈ τ m`. The hypothesis on
  the plane says that the group of these pairs is transitive on anti-flags.
* The Desarguesian plane `ℙ²(F)` has the points of `ℙ F (Fin 3 → F)` as its points and again the
  points of `ℙ F (Fin 3 → F)` as its lines, with the point `[v]` on the line `[w]` exactly when
  `v ⬝ᵥ w = 0`. This relation is `Projectivization.orthogonal`, and for a finite field `F` with
  `q` elements this is the plane `PG(2, q)`.
-/

namespace OMA.S_mo_416881

open scoped LinearAlgebra.Projectivization

universe u

theorem main :
    ∀ (P L : Type u) [Membership P L] [Configuration.ProjectivePlane P L] [Finite P],
      (∀ (p : P) (l : L) (p' : P) (l' : L), p ∉ l → p' ∉ l' →
        ∃ (σ : P ≃ P) (τ : L ≃ L), (∀ (q : P) (m : L), q ∈ m ↔ σ q ∈ τ m) ∧
          σ p = p' ∧ τ l = l') →
      ∃ (F : Type) (_ : Field F), Finite F ∧
        ∃ (e : P ≃ ℙ F (Fin 3 → F)) (f : L ≃ ℙ F (Fin 3 → F)),
          ∀ (p : P) (l : L), p ∈ l ↔ Projectivization.orthogonal (e p) (f l) := by
  sorry

end OMA.S_mo_416881
