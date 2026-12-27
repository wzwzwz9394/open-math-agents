import OMAStatements.S_oeis_a215470

-- Reduction oeis-a215470.R1 of A215470: Prime intersections in a square spiral with positive integers: primes p such that there are four primes among eight nearest neighb
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a215470_R1

/-- The right-edge prime at height one has exactly four prime neighbors when all four diagonals are prime. -/
def H1 : Prop :=
  let f (t y : ℤ) := (4 * t^2 - 3*t + 1 + y).toNat
  ∀ r : ℕ, 3 ≤ r → (f r 1).Prime → (f ((r : ℤ)-1) 0).Prime →
    (f ((r : ℤ)-1) 2).Prime → (f ((r : ℤ)+1) 0).Prime → (f ((r : ℤ)+1) 2).Prime →
    OMA.S_oeis_a215470.primeNbrs (f r 1) = 4

/-- Simultaneous primality for an explicit admissible family of five quadratics. -/
def H2 : Prop :=
  let f (t y : ℤ) := (4 * t^2 - 3*t + 1 + y).toNat
  ∀ N : ℕ, ∃ r : ℕ, N < r ∧ (f r 1).Prime ∧ (f ((r : ℤ)-1) 0).Prime ∧
    (f ((r : ℤ)-1) 2).Prime ∧ (f ((r : ℤ)+1) 0).Prime ∧ (f ((r : ℤ)+1) 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215470.main := by
  intro geom arith
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨r,hr,hc,ha,hb,hd,he⟩ := arith (max N 3)
  have hlarge : 3 ≤ r := by omega
  refine ⟨_, ⟨hc, geom r hlarge hc ha hb hd he⟩, ?_⟩
  have hcast : (N : ℤ) < r := by exact_mod_cast lt_of_le_of_lt (le_max_left N 3) hr
  have hg : (r : ℤ) ≤ 4 * (r : ℤ)^2 - 3*(r : ℤ) + 1 + 1 := by
    nlinarith [sq_nonneg (2*(r : ℤ)-1)]
  change N < (4 * (r : ℤ)^2 - 3*(r : ℤ) + 1 + 1).toNat
  omega

end OMA.R_oeis_a215470_R1
