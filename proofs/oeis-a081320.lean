import OMAStatements.S_oeis_a081320

open Nat OMA.S_oeis_a081320

-- The first Lean proof is credited to @bnb9001 (#29067).
-- Uses Charles R. Greathouse IV's strong divisibility argument.
-- Shorter proof by @czm111111.
theorem OMA.solution : type_of% @OMA.S_oeis_a081320.main := by
  intro n hn h
  have residue (k : ℕ) (hk : k % 12 ≠ 0) : a k = a ((k % 12).gcd 12) := by
    -- In the eleven nonzero classes, neither exponent can saturate at its value for F₁₂.
    have table : ∀ i : Fin 12, i.val ≠ 0 →
        (i.val.gcd 12).fib.factorization 2 < (fib 12).factorization 2 ∧
        (i.val.gcd 12).fib.factorization 3 < (fib 12).factorization 3 := by decide +kernel
    have t := table ⟨k % 12, mod_lt _ (by decide)⟩ hk
    simp only [a, smooth3Part, ← gcd_rec 12 k, fib_gcd,
      factorization_gcd (by decide : fib 12 ≠ 0) (fib_pos.mpr (by omega : 0 < k)).ne',
      Finsupp.inf_apply] at t ⊢
    congr 2 <;> omega
  rw [residue n h, residue (n - 12) (by omega), show (n - 12) % 12 = n % 12 by omega]
