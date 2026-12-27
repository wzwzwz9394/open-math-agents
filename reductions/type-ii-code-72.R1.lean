import OMAStatements.S_type_ii_code_72

/-
Reduction of `type-ii-code-72` via the dimension formula for dual codes
(MacWilliams-Sloane, "The Theory of Error-Correcting Codes", Ch. 1, §8):
- `H1`: Since the dot product on `𝔽₂⁷²` is nondegenerate, `dim C + dim C^⊥ = 72` for every linear
  code `C`; hence every self-dual code `C = C^⊥` of length 72 has dimension exactly 36.
- `H2`: the equivalent open problem without the (now automatic) dimension condition: a self-dual
  binary code of length 72 with minimum weight exactly 16.
-/

namespace OMA.R_type_ii_code_72_R1

open OMA.S_type_ii_code_72

def H1 : Prop :=
  ∀ C : Submodule (ZMod 2) (Fin 72 → ZMod 2), IsSelfDual C → Module.finrank (ZMod 2) C = 36

open Classical in
def H2 : Prop :=
  ∃ C : Submodule (ZMod 2) (Fin 72 → ZMod 2),
    IsSelfDual C ∧ (∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c) ∧
      ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = 16

theorem main : H1 → H2 → type_of% @OMA.S_type_ii_code_72.main := by
  rintro h1 ⟨C, hC, hmin, hex⟩
  exact ⟨C, hC, h1 C hC, hmin, hex⟩

end OMA.R_type_ii_code_72_R1
