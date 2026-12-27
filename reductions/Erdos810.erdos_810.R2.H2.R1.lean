import OMAReductions.R_Erdos810_erdos_810_R2

/-!
A partial array can use the same index set for rows and columns.
Require that two different cells of the same symbol have a missing
cross cell. This also forces each symbol to be a partial matching.
A directed cut separates row and column roles at constant cost.
-/

namespace OMA.R_Erdos810_erdos_810_R2_H2_R1

open Filter Erdos810

/-- Dense off-diagonal arrays with no completed pair of equal symbols. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ S : Set (Fin n × Fin n), ∃ f : Fin n → Fin n → Fin n,
      n ^ 2 ≤ k * S.ncard ∧ (∀ x : Fin n, (x,x) ∉ S) ∧
      ∀ x y z w : Fin n, (x,y) ∈ S → (z,w) ∈ S →
        (x,w) ∈ S → (z,y) ∈ S → f x y = f z w → x = z ∧ y = w

/-- A random bipartition retains a quarter of the arcs in expectation. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n × Fin n)), (∀ x : Fin n, (x,x) ∉ S) →
    ∃ L : Set (Fin n), S.ncard ≤ 4 * {p ∈ S | p.1 ∈ L ∧ p.2 ∉ L}.ncard

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R2.H2 := by
  classical
  rintro ⟨k, hk⟩ cut
  refine ⟨k * 4, ?_⟩
  filter_upwards [hk] with n hn
  obtain ⟨S, f, size, loops, good⟩ := hn
  obtain ⟨L, bound⟩ := cut n S loops
  let T : Set (Fin n × Fin n) := {p ∈ S | p.1 ∈ L ∧ p.2 ∉ L}
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => (x,y) ∈ T ∨ (y,x) ∈ T
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := by
        constructor
        intro x h
        exact loops x (or_self_iff.mp h).1 }
  let c := fun x y : Fin n => if x ∈ L then f x y else f y x
  have adj (x y : Fin n) : G.Adj x y ↔
      ((x,y) ∈ S ∧ x ∈ L ∧ y ∉ L) ∨ ((y,x) ∈ S ∧ y ∈ L ∧ x ∉ L) := Iff.rfl
  refine ⟨G, c, ?_, ?_, ?_⟩
  · have count : T.ncard ≤ G.edgeSet.ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun p : Fin n × Fin n => s(p.1,p.2))
      · intro p hp
        change G.Adj p.1 p.2
        exact Or.inl hp
      · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
        change s(x,y) = s(z,w) at he
        rw [Sym2.eq_iff] at he
        change (x,y) ∈ S ∧ x ∈ L ∧ y ∉ L at hx
        change (z,w) ∈ S ∧ z ∈ L ∧ w ∉ L at hz
        grind
    calc
      _ ≤ k * S.ncard := size
      _ ≤ k * (4 * T.ncard) := Nat.mul_le_mul_left k bound
      _ = k * 4 * T.ncard := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) count
  · intro x y h
    rw [adj] at h
    unfold c
    grind
  · rintro a b d e ⟨hd, h₁, h₂, h₃, h₄⟩
    simp only [adj] at h₁ h₂ h₃ h₄
    unfold PairwiseDistinct4 at hd ⊢
    unfold c
    by_cases ha : a ∈ L <;> grind
end OMA.R_Erdos810_erdos_810_R2_H2_R1
