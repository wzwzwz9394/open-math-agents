import OMAReductions.R_mo_171776_R1

/-!
# Reduction of mo-171776.R1.H2 to pairwise coprime odd prime factor orders `≥ 5`

Raising the factor cutoff above `3` guarantees that every injective prime tuple
`orders : Fin m → ℕ` consists of pairwise coprime odd primes `orders i ≥ 5`.
-/

namespace OMA.R_mo_171776_R1_H2_R1

open OMA.S_mo_171776

/-- Pairwise coprimality and oddness (`≥ 5`) for injective prime tuples above `max cutoff 3`. -/
def H1 : Prop :=
  ∀ {m cutoff : ℕ} (orders : Fin m → ℕ),
    (∀ i, Nat.Prime (orders i)) →
    Function.Injective orders →
    (∀ i, max cutoff 3 < orders i) →
    (∀ i, 5 ≤ orders i ∧ Odd (orders i)) ∧
    Pairwise (fun i j => Nat.Coprime (orders i) (orders j))

/-- Existence of a threshold with nontrivial two-relator products over pairwise coprime odd primes `≥ 5`. -/
def H2 : Prop :=
  ∃ cutoff m : ℕ, ∀ orders : Fin m → ℕ,
    (∀ i, Nat.Prime (orders i)) →
    (∀ i, 5 ≤ orders i ∧ Odd (orders i)) →
    Pairwise (fun i j => Nat.Coprime (orders i) (orders j)) →
    (∀ i, cutoff < orders i) →
    ∀ r s : FreeGroup (Fin m), Nontrivial (TwoRelatorProduct orders r s)

theorem main : H1 → H2 → OMA.R_mo_171776_R1.H2 := by
  rintro h1 ⟨cutoff, m, hm⟩
  refine ⟨max cutoff 3, m, fun orders hp hinj hgt r s => ?_⟩
  rcases h1 orders hp hinj hgt with ⟨hodd, hcop⟩
  exact hm orders hp hodd hcop (fun i => lt_of_le_of_lt (le_max_left cutoff 3) (hgt i)) r s

end OMA.R_mo_171776_R1_H2_R1
