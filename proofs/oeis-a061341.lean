import OMAStatements.S_oeis_a061341

/-!
# The last digits occurring in A061341

Credit: Robert Leshner (@rleshner).

The first claim already fails at Leshner’s root ending in nine. Listing
the roots of the cube blocks lets the kernel check the concatenation directly.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061341.main) := λ h ↦
  absurd (h 376560000000001569 ⟨by decide, [37656,18828,0,3,2,1,0,0,6,4,2,0,0,0,1569],
    by decide, by decide +kernel⟩).1 (by decide)
