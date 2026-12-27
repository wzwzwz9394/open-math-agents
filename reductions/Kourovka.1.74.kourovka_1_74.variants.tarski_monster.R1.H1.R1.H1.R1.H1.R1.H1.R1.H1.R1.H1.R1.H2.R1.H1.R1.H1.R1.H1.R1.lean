import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Separate period overlaps from the diagram count in the adjacent-rank perimeter bound.
Both parts run by one induction on the rank. The overlap part is Olshanskii, Geometry of defining
relations in groups, Lemmas 18.6 and 18.7, and their graded versions in Section 25. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup

private theorem interleave {α : Type} (P Q : α → ℕ → Prop)
    (overlap : ∀ i, (∀ j < i, ∀ J, P J j ∧ Q J j) → ∀ J, Q J i)
    (count : ∀ i, (∀ j < i, ∀ J, P J j) → (∀ j ≤ i, ∀ J, Q J j) → ∀ J, P J i) :
    ∀ i J, P J i := by
  have both : ∀ i, ∀ J, P J i ∧ Q J i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have q := overlap i ih
      refine fun J => ⟨count i (fun j hj J => (ih j hj J).1) (fun j hj J => ?_) J, q J⟩
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact (ih j hj J).2
      · exact q J
  exact fun i J => (both i J).1

/-- Overlaps of periods. In the quotient of rank `i`, let two powers of periods of rank `i + 1`
bound a long thin strip: the sides `X`, `Y` are short next to the power `A ^ s`. Then the periods
are equal and `X` is a power of the period. Here `P` is the perimeter bound and `Q` is the overlap
property. Both are given in all lower ranks. -/
def H1 : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) := ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) := A.norm = i ∧
      (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
      ∀ B : F, B.norm = i →
        ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
        Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let special (K : Subgroup F) (i : ℕ) : Set F := {w | ∃ A T, per K i A ∧
      (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
        (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
      (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
          ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
        ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
          w = of 1 * A ^ (n + 1) *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
    let G (J : Set ℕ) (i j : ℕ) := Subgroup.normalClosure (short j ∪ Nat.rec ∅ (fun i S =>
      S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)}) i)
    let P (J : Set ℕ) (i : ℕ) := 0 < i → (∀ j ∈ J, j ≤ i) →
      ((∃ j ∈ J, 0 < j) ∨ p < 16 * (2 * (i + 1) + 1)) → ∀ x ∈ G J i (i + 1), x ∉ G J i i →
      (∀ g y, g * x * g⁻¹ * y⁻¹ ∈ G J i i → x.norm ≤ y.norm) → p * (i + 1) ≤ 2 * x.norm
    let Q (J : Set ℕ) (i : ℕ) := 0 < i → (∀ j ∈ J, j ≤ i) → ∀ A B X Y,
      per (G J i i) (i + 1) A → per (G J i i) (i + 1) B → ∀ s t : ℤ, n ≤ h * s →
      h * (X.norm + Y.norm) ≤ s * (i + 1) → X * A ^ s * Y * B ^ t ∈ G J i i →
      A = B ∧ ∃ k : ℤ, X * A ^ k ∈ G J i i
    ∀ i, (∀ j < i, ∀ J, P J j ∧ Q J j) → ∀ J, Q J i

/-- The diagram count. If the overlap property `Q` holds up to rank `i`, and the perimeter bound
`P` holds in all lower ranks, then the perimeter bound holds in rank `i`. -/
def H2 : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    let F := FreeGroup (Fin 2)
    let dc (K : Subgroup F) (A x y : F) := ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K
    let per (K : Subgroup F) (i : ℕ) (A : F) := A.norm = i ∧
      (∀ B : F, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
      ∀ B : F, B.norm = i →
        ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
        Encodable.encode A.toWord ≤ Encodable.encode B.toWord
    let special (K : Subgroup F) (i : ℕ) : Set F := {w | ∃ A T, per K i A ∧
      (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
        (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
      (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
          ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
        ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
          w = of 1 * A ^ (n + 1) *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}
    let short (i : ℕ) : Set F := {w | ∃ A, A.norm ≤ i ∧ w = A ^ p}
    let G (J : Set ℕ) (i j : ℕ) := Subgroup.normalClosure (short j ∪ Nat.rec ∅ (fun i S =>
      S ∪ {w | i + 1 ∈ J ∧ w ∈ special (Subgroup.normalClosure (short i ∪ S)) (i + 1)}) i)
    let P (J : Set ℕ) (i : ℕ) := 0 < i → (∀ j ∈ J, j ≤ i) →
      ((∃ j ∈ J, 0 < j) ∨ p < 16 * (2 * (i + 1) + 1)) → ∀ x ∈ G J i (i + 1), x ∉ G J i i →
      (∀ g y, g * x * g⁻¹ * y⁻¹ ∈ G J i i → x.norm ≤ y.norm) → p * (i + 1) ≤ 2 * x.norm
    let Q (J : Set ℕ) (i : ℕ) := 0 < i → (∀ j ∈ J, j ≤ i) → ∀ A B X Y,
      per (G J i i) (i + 1) A → per (G J i i) (i + 1) B → ∀ s t : ℤ, n ≤ h * s →
      h * (X.norm + Y.norm) ≤ s * (i + 1) → X * A ^ s * Y * B ^ t ∈ G J i i →
      A = B ∧ ∃ k : ℤ, X * A ^ k ∈ G J i i
    ∀ i, (∀ j < i, ∀ J, P J j) → (∀ j ≤ i, ∀ J, Q J j) → ∀ J, P J i

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro overlap count
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  filter_upwards [overlap, count] with h overlap count
  filter_upwards [overlap, count] with d overlap count
  filter_upwards [overlap, count] with n overlap count
  filter_upwards [overlap, count] with p overlap count
  intro hp F dc per special short history J i hi hJ hc S K L x hx hxK hmin
  exact interleave _ _ (overlap hp) (count hp) i J hi hJ hc x hx hxK hmin

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
