import OMAStatements.S_mo_218298
import Mathlib

-- Reduction mo-218298.R2: a tower of generators of the algebraic closure of the rationals.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE RECURSION IS THE BOOKKEEPING, AND IT BELONGS IN THE GLUE. The problem asks for an infinite
-- tower: elements α₀, α₁, … with each αᵢ a polynomial in its successor, with the degrees
-- multiplying EXACTLY, and with every algebraic number captured by some stage. Three separable
-- things are tangled there: the one-step extension problem, the exhaustion of a countable field,
-- and the recursion that threads them into a single sequence. My glue performs the recursion - it
-- chooses, by dependent recursion on ℕ with the axiom of choice, a sequence whose (i+1)-st term is
-- the one-step witness applied to the i-th term and to the i-th element of an enumeration - so
-- that neither step below has to mention sequences at all.
--
-- WHAT THE EXACT DEGREE CONDITION MEANS. Since αᵢ = Pᵢ(αᵢ₊₁), the field ℚ(αᵢ) sits inside
-- ℚ(αᵢ₊₁), so deg(αᵢ) divides deg(αᵢ₊₁) and the quotient is the relative degree
-- [ℚ(αᵢ₊₁) : ℚ(αᵢ)]. The condition deg(Pᵢ)·deg(αᵢ) = deg(αᵢ₊₁) therefore says that the
-- polynomial expressing αᵢ in terms of αᵢ₊₁ has degree EXACTLY the relative degree - not merely
-- less than deg(αᵢ₊₁), which is all one gets for free by writing αᵢ in a power basis. That is the
-- whole difficulty, and it is what H1 isolates: a polynomial of the right degree exists after
-- enlarging the field if need be, which is exactly the freedom the tower allows.
--
-- WHY H2 IS SEPARATE AND NOT FREE. The algebraic closure of ℚ is countable, but the sequence has
-- to capture every element, so the construction needs an enumeration as INPUT, not merely the
-- abstract fact of countability. Stating it as a surjection ℕ → ℚ̄ is what the recursion consumes.
-- A prover closes it from the countability of ℚ[X] and the finiteness of root sets.

namespace OMA.R_mo_218298_R2

open Polynomial

/-- **The one-step extension with exact degree.** Given any algebraic number `α` and any target
`x`, there is a single generator `β` and a polynomial `P` over `ℚ` with `α = P(β)`, with the degree
identity `deg P · deg α = deg β`, and with `x` already inside `ℚ(β)`.

This is the mathematical content. Two things are being asked at once. First, `ℚ(β)` must contain
both `ℚ(α)` and `x`: that much is the primitive element theorem applied to the compositum, which is
finite and separable over `ℚ` because the characteristic is zero. Second - and this is the open
part - the polynomial expressing `α` through `β` must have degree exactly `[ℚ(β) : ℚ(α)]`. Writing
`α` in the power basis of `β` gives only `deg P < deg β`; forcing equality is a genuine condition
on the choice of the generator `β`, and the freedom to enlarge `ℚ(β)` further is available, since
the conclusion only asks that `x` be contained in it. -/
def H1 : Prop :=
  ∀ α x : AlgebraicClosure ℚ, ∃ (β : AlgebraicClosure ℚ) (P : Polynomial ℚ),
    α = Polynomial.aeval β P ∧
      P.natDegree * (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree ∧
      x ∈ IntermediateField.adjoin ℚ {β}

/-- **An enumeration of the algebraic numbers.** There is a surjection from `ℕ` onto the algebraic
closure of `ℚ`.

The tower must capture every algebraic number, so the recursion needs a concrete listing to feed
it, one element per stage. This is the countability of `ℚ̄`: `ℚ[X]` is countable, each polynomial
has finitely many roots, and every element of the algebraic closure is a root of its minimal
polynomial, so the whole field is a countable union of finite sets. -/
def H2 : Prop := ∃ e : ℕ → AlgebraicClosure ℚ, Function.Surjective e

theorem main : H1 → H2 → type_of% @OMA.S_mo_218298.main := by
  intro h1 h2
  obtain ⟨e, he⟩ := h2
  choose g G hval hdeg hmem using h1
  classical
  set α : ℕ → AlgebraicClosure ℚ :=
    fun i => Nat.rec (0 : AlgebraicClosure ℚ) (fun n a => g a (e n)) i with hα
  have hstep : ∀ i : ℕ, α (i + 1) = g (α i) (e i) := fun i => rfl
  refine ⟨α, fun i => G (α i) (e i), fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [hstep i]; exact hval (α i) (e i)
  · rw [hstep i]; exact hdeg (α i) (e i)
  · intro x
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n + 1, by rw [hstep n]; exact hmem (α n) (e n)⟩

end OMA.R_mo_218298_R2
