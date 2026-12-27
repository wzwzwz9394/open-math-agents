import OMAStatements.S_ph_infinite

/-
Reduction of `ph-infinite` via the polynomial-hierarchy level inclusion `Π_k^p ⊆ Σ_{k+1}^p`:
- `H1`: For every `k : ℕ` and language `L`, if the complement of `L` belongs to `Σ_k^p`
  (i.e. `L ∈ Π_k^p`), then `L` belongs to `Σ_{k+1}^p`.
- `H2`: The equivalent separation `P ≠ NP` together with `Π_k^p ⊈ Σ_k^p` (i.e. `Σ_k^p ≠ Π_k^p`)
  for every `k ≥ 1`.
-/

namespace OMA.R_ph_infinite_R1

open OMA.S_ph_infinite

def H1 : Prop :=
  ∀ (k : ℕ) (L : List Bool → Prop), InSigma k (fun x => ¬ L x) → InSigma (k + 1) L

def H2 : Prop :=
  (∃ L : List Bool → Prop, InSigma 1 L ∧ ¬ InSigma 0 L) ∧
  (∀ k : ℕ, 1 ≤ k → ∃ L : List Bool → Prop, InSigma k (fun x => ¬ L x) ∧ ¬ InSigma k L)

theorem main : H1 → H2 → type_of% @OMA.S_ph_infinite.main := by
  intro h1 h2 k
  rcases h2 with ⟨h0, hge1⟩
  cases k with
  | zero => exact h0
  | succ k' =>
      rcases hge1 (k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) with ⟨L, hpi, hnsig⟩
      exact ⟨L, h1 (k' + 1) L hpi, hnsig⟩

end OMA.R_ph_infinite_R1
