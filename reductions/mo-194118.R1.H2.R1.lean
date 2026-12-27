import OMAReductions.R_mo_194118_R1

/-!
# Reduction of mo-194118.R1.H2 by evaluating `n ∈ {0, 1}` exactly and isolating `Finset.Ico 2 N`

For every `N ≥ 2`, `0! = 1! = 1` gives `Nat.sqrt (N^2 * n!) = N`, so `D 0 = -N` and `D 1 = -N`.
Splitting `Finset.range N` into `{0, 1}` and `Finset.Ico 2 N` isolates the deterministic boundary
contribution `-2 * N^(2k + 1)` from the interior factorial-root sum over `2 ≤ n < N`.
-/

namespace OMA.R_mo_194118_R1_H2_R1

open Finset

/-- Exact boundary values `D 0 = D 1 = -N` and splitting of even/odd moment sums at `n = 2`. -/
def H1 : Prop :=
  ∀ (k N : ℕ), 2 ≤ N →
    let D := fun n : ℕ => 2 * ((Nat.sqrt (N ^ 2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
    D 0 = -(N : ℤ) ∧ D 1 = -(N : ℤ) ∧
    (∑ n ∈ range N, D n ^ (2 * k)) = 2 * (N : ℤ) ^ (2 * k) + ∑ n ∈ Ico 2 N, D n ^ (2 * k) ∧
    (∑ n ∈ range N, D n ^ (2 * k + 1)) =
      -2 * (N : ℤ) ^ (2 * k + 1) + ∑ n ∈ Ico 2 N, D n ^ (2 * k + 1)

/-- Asymptotic lower bound on the interior odd moment sum over `2 ≤ n < N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ L : ℕ, 2 ≤ L ∧ ∀ N : ℕ, L < N →
    let D := fun n : ℕ => 2 * ((Nat.sqrt (N ^ 2 * n.factorial) % N : ℕ) : ℤ) - (N : ℤ)
    6 * (N : ℤ) ^ (2 * k + 1) - (N : ℤ) * (∑ n ∈ Ico 2 N, D n ^ (2 * k)) ≤
      4 * ∑ n ∈ Ico 2 N, D n ^ (2 * k + 1)

theorem main : H1 → H2 → OMA.R_mo_194118_R1.H2 := by
  intro h1 h2 k
  obtain ⟨L, hL2, hL⟩ := h2 k
  refine ⟨L, fun N hLN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  rcases h1 k N hN2 with ⟨_, _, heven, hodd⟩
  have hint := hL N hLN
  dsimp only at heven hodd hint ⊢
  rw [heven, hodd]
  have hpow : (N : ℤ) * (2 * (N : ℤ) ^ (2 * k)) = 2 * (N : ℤ) ^ (2 * k + 1) := by ring
  linarith

end OMA.R_mo_194118_R1_H2_R1
