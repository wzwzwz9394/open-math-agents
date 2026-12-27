import OMAStatements.S_quadratic_uncertainty_principle

/-
Reduction of `quadratic-uncertainty-principle` via Walsh-Fourier attainment of `r(n) ≤ 2^n` and
canonical nonnegative multilinear quadratic-phase normal form over `𝔽₂ⁿ`:
- `H1`: (i) For every `n`, `AND_n` is represented by `2^n` linear (hence degree `≤ 2`) phases, so
  `r n = sInf {k | Represents n k}` is attained;
  (ii) any `k`-term degree-`≤ 2` `MvPolynomial` phase representation of `AND_n` reduces (via
  `x_i^2 = x_i` over `𝔽₂` and absorbing negative signs into the constant phase bit) to nonnegative
  real weights `c_j ≥ 0` and concrete upper-triangular quadratic forms `(b_j, L_j, Q_j)`.
- `H2`: The equivalent `sInf`-free, `MvPolynomial`-free exponential lower bound on concrete
  nonnegative multilinear quadratic-phase representations of `AND_n`.
-/

namespace OMA.R_quadratic_uncertainty_principle_R1

open OMA.S_quadratic_uncertainty_principle

def H1 : Prop :=
  (∀ n : ℕ, Represents n (2 ^ n)) ∧
  (∀ (n k : ℕ), Represents n k →
    ∃ (c : Fin k → ℝ) (b : Fin k → ZMod 2)
      (L : Fin k → Fin n → ZMod 2) (Q : Fin k → Fin n → Fin n → ZMod 2),
      (∀ j, 0 ≤ c j) ∧
      ∀ x : Fin n → ZMod 2,
        AND x = ∑ j : Fin k, c j * sgn (b j + ∑ i : Fin n, L j i * x i +
          ∑ i : Fin n, ∑ i' : Fin n, if i < i' then Q j i i' * x i * x i' else 0))

def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (k : ℕ) (c : Fin k → ℝ) (b : Fin k → ZMod 2)
      (L : Fin k → Fin n → ZMod 2) (Q : Fin k → Fin n → Fin n → ZMod 2),
      (∀ j, 0 ≤ c j) →
      (∀ x : Fin n → ZMod 2,
        AND x = ∑ j : Fin k, c j * sgn (b j + ∑ i : Fin n, L j i * x i +
          ∑ i : Fin n, ∑ i' : Fin n, if i < i' then Q j i i' * x i * x i' else 0)) →
      (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_quadratic_uncertainty_principle.main := by
  intro h1 h2
  rcases h1 with ⟨h2n, hnorm⟩
  rcases h2 with ⟨ε, hε, hev⟩
  refine ⟨ε, hε, hev.mono ?_⟩
  intro n hn
  have hne : {k | Represents n k}.Nonempty := ⟨2 ^ n, h2n n⟩
  have hrep : Represents n (r n) := Nat.sInf_mem hne
  rcases hnorm n (r n) hrep with ⟨c, b, L, Q, hc, heval⟩
  exact hn (r n) c b L Q hc heval

end OMA.R_quadratic_uncertainty_principle_R1
