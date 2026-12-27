import OMAStatements.S_oeis_a267886

/-!
# A267886: the rows of Rule 235, read in base 2

An all-ON row has value one less than the next power of two by the finite geometric sum.
Earlier proofs by @caa1982, @Smarcastic, @dmae97 and @romechenko.
Shorter proof by @Abomination81, retaining the generating-function argument from @romechenko.
-/

namespace OMA.S_oeis_a267886

open PowerSeries

private theorem eca_iff : ∀ l c r : Bool, eca 235 l c r = true ↔
    ¬((¬l = true ∧ c = true ∧ ¬r = true) ∨ (l = true ∧ ¬c = true ∧ ¬r = true)) := by decide

lemma state_iff (t : ℕ) (i : ℤ) : state (t + 3) i = true := by
  induction t generalizing i with
  | zero => simp only [state, eca_iff, decide_eq_true_eq]; omega
  | succ t ih => rw [state, ih, ih, ih]; rfl

lemma row_value (n : ℕ) : a (n + 3) + 1 = 2 ^ (2 * (n + 3) + 1) := by
  simp only [a, state_iff, ↓reduceIte]
  have h := Finset.sum_range_reflect (fun i : ℕ ↦ (2:ℕ)^i) (2*(n+3)+1)
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  simpa using geom_sum_mul_add (1 : ℕ) (2*(n+3)+1)

lemma a_step (n : ℕ) : a (n + 4) = 4 * a (n + 3) + 3 := by
  have h := row_value (n+1)
  rw [show 2*(n+1+3)+1 = (2*(n+3)+1)+2 by omega, pow_add] at h
  linarith [row_value n]

end OMA.S_oeis_a267886

open OMA.S_oeis_a267886 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267886.main := by
  have R (n : ℕ) : (a (n + 5) : ℤ) = 5 * a (n + 4) - 4 * a (n + 3) := by
    have prev := a_step n
    have next : a (n + 5) = 4 * a (n + 4) + 3 := a_step (n + 1)
    omega
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact R m
  · have e : ∀ B : ℤ⟦X⟧, B * ((1 - X) * (1 - 4 * X)) =
        B - C 5 * (B * X ^ 1) + C 4 * (B * X ^ 2) := fun B => by simp only [map_ofNat]; ring
    rw [e]
    ext n
    simp only [map_add, map_sub, ← map_ofNat (C : ℤ →+* ℤ⟦X⟧), coeff_C_mul,
      coeff_mul_X_pow', coeff_C, coeff_one, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | n <;> try decide +kernel
    simp [Nat.add_assoc, R n]
