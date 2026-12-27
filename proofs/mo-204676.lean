import OMAStatements.S_mo_204676

-- Above stem 23 every monomial contains one of six vanishing monomials
-- (sigma^4, nu^4, nu sigma, eta nu, eta^3 sigma, eta^4); each case is a ring identity.
theorem OMA.solution : type_of% @OMA.S_mo_204676.main := fun R _ e n s _ _ _ _ _ =>
  have m : ∀ b c d : ℕ, 23 < b + 3 * c + 7 * d → e ^ b * n ^ c * s ^ d = 0
    | _, _, _+4, _ | _, _+4, _, _ | _, _+1, _+1, _ | _+1, _+1, _, _ | _+3, _, _+1, _ | _+4, _, _, _ => by grind
  ⟨m, by grind [Finset.sum_eq_zero]⟩
