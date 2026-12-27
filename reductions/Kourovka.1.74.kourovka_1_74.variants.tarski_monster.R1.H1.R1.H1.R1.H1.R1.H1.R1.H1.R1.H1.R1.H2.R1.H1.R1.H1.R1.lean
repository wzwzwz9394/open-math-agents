import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Remove the classical range from the adjacent-rank perimeter bound. If no special relation
is present and the exponent is at least `16 * (2 * r + 1)` in rank `r`, then all powers of
words of length at most `r` form a small cancellation presentation. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- The bound outside the classical range: a special relation is present, or the rank is
large in comparison with the exponent. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) :=
      ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) :=
      A.norm = i ∧
        (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B : F, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let special (K : Subgroup F) (i : ℕ) : Set F :=
      {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
    let history (J : Set ℕ) : ℕ → Set F :=
      Nat.rec ∅ (fun i S =>
        S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)})
    ∀ (J : Set ℕ) (i : ℕ), 0 < i → (∀ j ∈ J, j ≤ i) →
      ((∃ j ∈ J, 0 < j) ∨ p < 16 * (2 * (i + 1) + 1)) →
      let S := history J i
      let K := Subgroup.normalClosure (short i ∪ S)
      let L := Subgroup.normalClosure (short (i + 1) ∪ S)
      ∀ x ∈ L, x ∉ K →
        (∀ g y : F, g * x * g⁻¹ * y⁻¹ ∈ K → x.norm ≤ y.norm) →
        p * (i + 1) ≤ 2 * x.norm

/-- The classical range. The relators are all `p`-th powers of words of length at most `r`.
An element of length below half of `p * r` needs only the powers of shorter words. -/
def H2 : Prop :=
  let F := FreeGroup (Fin 2)
  let N (p r : ℕ) : Subgroup F := Subgroup.normalClosure {w | ∃ A : F, A.norm ≤ r ∧ w = A ^ p}
  ∀ p r : ℕ, 16 * (2 * (r + 1) + 1) ≤ p →
    ∀ x ∈ N p (r + 1), 2 * x.norm < p * (r + 1) → x ∈ N p r

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro graded classical
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1
  filter_upwards [graded] with h graded
  filter_upwards [graded] with d graded
  filter_upwards [graded] with n graded
  filter_upwards [graded] with p graded
  intro hp F dc per special short history J i hi hJ S K L x hx hxK hmin
  by_cases hc : (∃ j ∈ J, 0 < j) ∨ p < 16 * (2 * (i + 1) + 1)
  · exact graded hp J i hi hJ hc x hx hxK hmin
  · have hJ0 : ∀ j, j + 1 ∉ J := fun j hj => hc (Or.inl ⟨j + 1, hj, Nat.succ_pos j⟩)
    have hpi : 16 * (2 * (i + 1) + 1) ≤ p := not_lt.mp (fun h => hc (Or.inr h))
    have hE : ∀ k, history J k = ∅ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change history J k ∪ {w | k + 1 ∈ J ∧ w ∈ special
          (Subgroup.normalClosure (short k ∪ history J k)) (k + 1)} = ∅
        simp [ih, hJ0 k]
    have hS : S = ∅ := hE i
    by_contra hlen
    apply hxK
    change x ∈ Subgroup.normalClosure (short (i + 1) ∪ S) at hx
    change x ∈ Subgroup.normalClosure (short i ∪ S)
    rw [hS, Set.union_empty] at hx ⊢
    exact classical p i hpi x hx (not_le.mp hlen)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
