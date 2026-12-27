import OMAStatements.S_apn_permutation_dim8

/-
Reduction of `apn-permutation-dim8` via the classical characterization of APN maps by their
derivatives (Nyberg; Carlet, "Boolean Functions for Cryptography and Coding Theory", §11):
- `H1`: For every `F : 𝔽₂⁸ → 𝔽₂⁸` and `a ≠ 0`, the solution sets of `F x + F (x + a) = b` are
  unions of pairs `{x, x + a}`, so `F` has differential uniformity `≤ 2` at `a` iff the derivative
  `x ↦ F x + F (x + a)` is exactly 2-to-1, i.e. its image has `2⁷ = 128` elements.
- `H2`: the equivalent open problem in the 2-to-1 form, normalized by `F 0 = 0` (replacing `F` by
  `x ↦ F x + F 0` keeps a permutation and leaves every derivative unchanged).
-/

namespace OMA.R_apn_permutation_dim8_R1

open OMA.S_apn_permutation_dim8

def H1 : Prop :=
  ∀ (F : V → V) (a : V), a ≠ 0 →
    ((Finset.univ.image (fun x : V => F x + F (x + a))).card = 128 ↔
      ∀ b : V, (Finset.univ.filter (fun x : V => F x + F (x + a) = b)).card ≤ 2)

def H2 : Prop :=
  ∃ F : V ≃ V, F 0 = 0 ∧
    ∀ a : V, a ≠ 0 → (Finset.univ.image (fun x : V => F x + F (x + a))).card = 128

theorem main : H1 → H2 → type_of% @OMA.S_apn_permutation_dim8.main := by
  rintro h1 ⟨F, -, hF⟩
  exact ⟨F, fun a b ha => (h1 F a ha).1 (hF a ha) b⟩

end OMA.R_apn_permutation_dim8_R1
