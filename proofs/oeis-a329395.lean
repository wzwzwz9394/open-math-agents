import OMAStatements.S_oeis_a329395

/-!
# A329395: the stated equivalence fails at n = 166

166 is 10100110 in binary, so the trimmed word is 0100110. Its Lyndon factorization is
01 · 0011 · 0 and the complemented word 1011001 factors as 1 · 011 · 001, so both counts are 3.
The composition read from the one bits is [2, 3, 1, 2], which is not a palindrome.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329395.main) := fun h =>
  absurd ((h 166 (by decide)).mp ⟨[[0,1],[0,0,1,1],[0]], [[1],[0,1,1],[0,0,1]],
    by decide +kernel, by decide +kernel, rfl⟩) (by decide +kernel)
