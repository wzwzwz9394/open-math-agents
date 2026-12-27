import OMAStatements.S_mo_435985

/-!
# Trivial Degree-`p^0` Discharge when `¬ p ∣ classNumber K` for mo-435985

Whenever `¬ p ∣ NumberField.classNumber K`, choosing `L = K` with `m = 0` gives
`Module.finrank K K = 1 = p ^ 0`, discharging all prime-to-`p` base fields unconditionally and
reducing `mo-435985` strictly to `p ∣ NumberField.classNumber K`.
-/

namespace OMA.R_mo_435985_R1

/-- Degree-`p^0` self-extension solution `L = K` whenever `¬ p ∣ NumberField.classNumber K`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [NumberField K],
    ¬ p ∣ NumberField.classNumber K →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ m : ℕ, Module.finrank K L = p ^ m) ∧ ¬ p ∣ NumberField.classNumber L

/-- Existence of a `p`-power extension killing `p`-divisibility of the class number when `p ∣ h(K)`. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [Field K] [NumberField K],
    p ∣ NumberField.classNumber K →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ m : ℕ, Module.finrank K L = p ^ m) ∧ ¬ p ∣ NumberField.classNumber L

theorem main : H1 → H2 → type_of% @OMA.S_mo_435985.main := by
  intro h1 h2 p hp K _ _
  by_cases hdvd : p ∣ NumberField.classNumber K
  · exact h2 p hp K hdvd
  · exact h1 p hp K hdvd

end OMA.R_mo_435985_R1
