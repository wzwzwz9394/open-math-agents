import OMAReductions.R_mo_188253_R1

/-!
# Reduction of mo-188253.R1.H2 by absorbing `f.natDegree` into the tape-word length bound

Every coefficient block in `word f` has at least `2` symbols (sign bit and separator `2`), so
`2 * (f.natDegree + 1) ≤ (word f).length`, allowing runtime bounds polynomial in `(word f).length + f.natDegree + 1`.
-/

namespace OMA.R_mo_188253_R1_H2_R1

open OMA.S_mo_188253 Polynomial

/-- Linear degree lower bound `2 * (f.natDegree + 1) ≤ (word f).length` and polynomial time rescaling. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ,
    2 * (f.natDegree + 1) ≤ (word f).length ∧
    ∀ C k : ℕ, C * ((word f).length + f.natDegree + 1) ^ k ≤
      (C * 2 ^ k) * ((word f).length + 1) ^ k

/-- Polynomial-time distinct factor counting with runtime polynomial in `(word f).length + f.natDegree + 1`. -/
def H2 : Prop :=
  ∃ (q : ℕ) (s : Fin q)
    (T : Fin q → Fin 4 → Option (Fin q × Fin 4 × Bool)) (C k : ℕ),
    ∀ f : Polynomial ℤ, f.Monic → f.coeff 0 = 1 →
      ∃ t : ℕ, t ≤ C * ((word f).length + f.natDegree + 1) ^ k ∧
        let c := (step T)^[t] (start s (word f))
        T c.state (c.tape c.head) = none ∧ c.head = factorCount f

theorem main : H1 → H2 → OMA.R_mo_188253_R1.H2 := by
  rintro h1 ⟨q, s, T, C, k, hrun⟩
  refine ⟨q, s, T, C * 2 ^ k, k, fun f hmon h0 => ?_⟩
  obtain ⟨t, ht, hhalt⟩ := hrun f hmon h0
  exact ⟨t, ht.trans ((h1 f).2 C k), hhalt⟩

end OMA.R_mo_188253_R1_H2_R1
