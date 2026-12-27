import OMAReductions.R_mo_165204_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mo_165204_R1_H2_R1_H1_R1

open OMA.S_mo_165204 (DoublyTransitive IsNCycle Stab01 Norm01 orbitOf)

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
    DoublyTransitive G → (∃ g ∈ G, IsNCycle g) →
    ¬ (∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f) →
    (∃ g ∈ Stab01 G, g ≠ 1) →
    (∃ e : Fin (m + 3) ≃ Fin 11,
      ∀ g : Equiv.Perm (Fin (m + 3)), g ∈ G ↔
        ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11,
          (x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          (e (g (e.symm x)) - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) ∨
    (∃ (p r d : ℕ) (_ : Fact p.Prime), 0 < r ∧ 3 ≤ d ∧
      ∃ e : Fin (m + 3) ≃ Projectivization (GaloisField p r) (Fin d → GaloisField p r),
        (∀ A : Matrix.SpecialLinearGroup (Fin d) (GaloisField p r),
          ∃ g ∈ G, ∀ x : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
            (e (g (e.symm x))).rep ∈ Submodule.span (GaloisField p r) {A.1.mulVec x.rep}) ∧
        (∀ g ∈ G, ∀ x y z : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
          z.rep ∈ Submodule.span (GaloisField p r) ({x.rep, y.rep} : Set (Fin d → GaloisField p r)) →
          (e (g (e.symm z))).rep ∈ Submodule.span (GaloisField p r)
            ({(e (g (e.symm x))).rep, (e (g (e.symm y))).rep} :
              Set (Fin d → GaloisField p r))))

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (G : Subgroup (Equiv.Perm (Fin (m + 3)))),
    DoublyTransitive G → (∃ g ∈ G, IsNCycle g) →
    ¬ (∀ a b c d e f : Fin (m + 3),
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ f → e ≠ f →
      ∃ g ∈ G, g a = d ∧ g b = e ∧ g c = f) →
    (∃ g ∈ Stab01 G, g ≠ 1) →
    (∃ e : Fin (m + 3) ≃ Fin 11,
      ∀ g : Equiv.Perm (Fin (m + 3)), g ∈ G ↔
        ∀ k : Fin 11, ∃ j : Fin 11, ∀ x : Fin 11,
          (x - k).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ) ↔
          (e (g (e.symm x)) - j).val ∈ ({1, 3, 4, 5, 9} : Finset ℕ)) ∨
    (∃ (p r d : ℕ) (_ : Fact p.Prime), 0 < r ∧ 3 ≤ d ∧
      ∃ e : Fin (m + 3) ≃ Projectivization (GaloisField p r) (Fin d → GaloisField p r),
        (∀ A : Matrix.SpecialLinearGroup (Fin d) (GaloisField p r),
          ∃ g ∈ G, ∀ x : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
            (e (g (e.symm x))).rep ∈ Submodule.span (GaloisField p r) {A.1.mulVec x.rep}) ∧
        (∀ g ∈ G, ∀ x y z : Projectivization (GaloisField p r) (Fin d → GaloisField p r),
          z.rep ∈ Submodule.span (GaloisField p r) ({x.rep, y.rep} : Set (Fin d → GaloisField p r)) →
          (e (g (e.symm z))).rep ∈ Submodule.span (GaloisField p r)
            ({(e (g (e.symm x))).rep, (e (g (e.symm y))).rep} :
              Set (Fin d → GaloisField p r))))

theorem main : H1 → H2 → OMA.R_mo_165204_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_165204_R1_H2_R1_H1_R1
