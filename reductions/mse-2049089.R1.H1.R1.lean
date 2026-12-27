import OMAReductions.R_mse_2049089_R1

/-!
# Reduction of mse-2049089.R1.H1 from universally quantified chain bounds to integer coordinates

If integer placements `p : Fin 37 → ℕ` satisfy `p i + (i.val + 2) ≤ 138`, then every directed chain
along the induced precedence relation `p i + (i.val + 2) ≤ p j` automatically has total weight at
most `138 - p v ≤ 138`. Thus `H1` reduces to finding 74 integer coordinates `x, y : Fin 37 → ℕ`.
-/

namespace OMA.R_mse_2049089_R1_H1_R1

/-- Every chain along `p i + (i.val + 2) ≤ p j` for a box-bounded coordinate map `p` has weight `≤ 138`. -/
def H1 : Prop :=
  ∀ p : Fin 37 → ℕ, (∀ i : Fin 37, p i + (i.val + 2) ≤ 138) →
    ∀ (v : Fin 37) (rest : List (Fin 37)),
      (v :: rest).IsChain (fun i j : Fin 37 => p i + (i.val + 2) ≤ p j) →
      p v + ((v :: rest).map (fun i : Fin 37 => i.val + 2)).sum ≤ 138

/-- Existence of integer lower-left coordinates for squares of sides `2` through `38` in a `138 × 138` box. -/
def H2 : Prop :=
  ∃ x y : Fin 37 → ℕ,
    (∀ i : Fin 37, x i + (i.val + 2) ≤ 138 ∧ y i + (i.val + 2) ≤ 138) ∧
    (∀ i j : Fin 37, i ≠ j →
      x i + (i.val + 2) ≤ x j ∨ x j + (j.val + 2) ≤ x i ∨
      y i + (i.val + 2) ≤ y j ∨ y j + (j.val + 2) ≤ y i)

theorem main : H1 → H2 → OMA.R_mse_2049089_R1.H1 := by
  intro hchain ⟨x, y, hbox, hsep⟩
  refine ⟨fun i j => x i + (i.val + 2) ≤ x j, fun i j => y i + (i.val + 2) ≤ y j, hsep, ?_, ?_⟩
  · intro v rest hc
    have h := hchain x (fun i => (hbox i).1) v rest hc
    omega
  · intro v rest hc
    have h := hchain y (fun i => (hbox i).2) v rest hc
    omega

end OMA.R_mse_2049089_R1_H1_R1
