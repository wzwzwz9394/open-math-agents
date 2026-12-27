import Mathlib

/-!
# Mansour's conjecture on Fourier concentration of DNF

Source: https://hexagonmath.org/2612.02266
Reference: TCS500 (https://vaclavrozhon.github.io/TCS500/catalog.csv),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Cube.lean#L27
Credit: @sbkoth

Open problem (Mansour's conjecture, 1995): for every `ε > 0`, does there exist a constant
`c > 0` (depending only on `ε`) such that every Boolean function `f : {0, 1}^n → {±1}`
computable by a DNF with `t ≥ 2` terms has at least a `1 - ε` fraction of its Fourier
weight (`∑ s ∈ S, f̂(s)² ≥ 1 - ε`) concentrated on a family `S` of at most `t^c`
Fourier characters?

Conventions:
* A term is a finite list of literals `List (Fin n × Bool)`, satisfied when every literal
  `(i, b)` matches `x i = b`.
* A DNF is a finite list of terms `List (List (Fin n × Bool))`, satisfied when at least one
  term is satisfied.
* Boolean outputs map to `{±1} ⊂ ℝ` (`false ↦ 1`, `true ↦ -1`), and Walsh–Fourier
  characters are `χ_S(x) = ∏ i ∈ S, (if x i then -1 else 1)`.
* By Parseval's identity, `∑ S, f̂(S)² = 1`, so `1 - ε ≤ ∑ S ∈ F, f̂(S)²` is equivalent
  to `∑ S ∉ F, f̂(S)² ≤ ε`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_mansour_conjecture

/-- Map a Boolean value to `{±1} ⊂ ℝ`. -/
def pmOne (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Evaluate a single conjunctive term (list of literals `(variable, expected value)`). -/
def evalTerm {n : ℕ} (term : List (Fin n × Bool)) (x : Fin n → Bool) : Bool :=
  term.all (fun p => x p.1 == p.2)

/-- Evaluate a DNF formula (disjunction of conjunctive terms). -/
def evalDNF {n : ℕ} (terms : List (List (Fin n × Bool))) (x : Fin n → Bool) : Bool :=
  terms.any (fun term => evalTerm term x)

/-- Walsh–Fourier character `χ_S(x) = ∏ i ∈ S, (-1)^{xᵢ}`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, pmOne (x i)

/-- Fourier coefficient `f̂(S) = 𝔼_x [f(x) χ_S(x)]` under the uniform distribution on
`{0, 1}^n`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, pmOne (f x) * walshChar S x) / (2 : ℝ) ^ n

/-- Mansour's conjecture: for every `ε > 0`, there exists `c > 0` such that every Boolean
function computed by a DNF with `t ≥ 2` terms has Fourier weight at least `1 - ε` on at
most `t^c` coefficients. (A proof of either this statement or its negation resolves the
problem.) -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (terms : List (List (Fin n × Bool))),
          2 ≤ terms.length →
          ∃ F : Finset (Finset (Fin n)),
            (F.card : ℝ) ≤ (terms.length : ℝ) ^ c ∧
            1 - ε ≤ ∑ S ∈ F, (fourierCoeff (evalDNF terms) S) ^ 2 := by
  sorry

end OMA.S_mansour_conjecture
