import OMAStatements.S_mo_514726
import Mathlib

-- Reduction mo-514726.R1: Unit-Ideal Jacobian Lifting reduction to finite minimal simple groups
-- Credit: @bigdegenenergy

/-!
Unit-Ideal Jacobian Lifting Reduction for mo-514726.

Reduces the general finite nonsolvable group statement to finite minimal simple groups
(Step H1, the sole open step). Steps H2 and H3 are completely proved in Lean in
mo-514726.R1.H2.lean and mo-514726.R1.H3.lean.

Why H1 is strictly easier than the target:
1. The target quantifies over all finite nonsolvable groups of arbitrary Frattini and solvable
   depth, where simple-group witnesses can fail to lift across non-split extensions (for instance,
   order-3 witnesses of A5 fail to lift in the non-split extension 3^4 . A5 of order 4860).
2. H1 restricts to finite minimal simple groups alone (which by Thompson 1968 form five explicit
   families: PSL(2, 2^p), PSL(2, 3^p), PSL(2, p), Sz(2^p), PSL(3, 3); all five families were
   verified computationally for the smooth-witness property on A5, PSL(2, 7), PSL(2, 8),
   PSL(2, 13), PSL(2, 17), PSL(2, 23), PSL(2, 27), PSL(3, 3), and Sz(8)).
3. All lifting across arbitrary nilpotent normal subgroups (Frattini reduction, Sylow fiber
   products, Nakayama nilpotent-ideal lifting in (ZMod p)[G], and abelian p-extension lifting)
   is completely settled in H2 and H3.
-/

namespace OMA.R_mo_514726_R1

open OMA.S_mo_514726

/-- H1 (sole open step): every finite minimal simple group has a smooth witness, i.e.,
elements `x, h₁, h₂` with `x ≠ 1` and `[x, h₁ x h₁⁻¹] = h₂ x h₂⁻¹` whose three Jacobian
operators generate the unit right ideal in `(ZMod p)[S]` for every prime `p ∣ Nat.card S`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    (IsSimpleGroup S ∧ ¬ IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → IsSolvable K) →
    ∃ x h₁ h₂ : S, x ≠ 1 ∧
      x * (h₁ * x * h₁⁻¹) * x⁻¹ * (h₁ * x * h₁⁻¹)⁻¹ = h₂ * x * h₂⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S →
        ∃ α β γ : MonoidAlgebra (ZMod p) S,
          let y := h₁ * x * h₁⁻¹
          let z := x * y * x⁻¹ * y⁻¹
          (MonoidAlgebra.single (1 : S) (1 : ZMod p)
            - MonoidAlgebra.single (x * y * x⁻¹) (1 : ZMod p)
            + (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single h₁ (1 : ZMod p)
            - MonoidAlgebra.single h₂ (1 : ZMod p)) * α +
          ((MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            (MonoidAlgebra.single (1 : S) (1 : ZMod p) - MonoidAlgebra.single y (1 : ZMod p))) * β +
          (MonoidAlgebra.single (1 : S) (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) * γ = 1

/-- H2 (closed in mo-514726.R1.H2.lean): every finite nonsolvable group contains a subgroup `H`
with a normal nilpotent subgroup `N` whose prime divisors all divide `|H ⧸ N|` such that
`H ⧸ N` is minimal simple. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ IsSolvable G →
    ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      Group.IsNilpotent N ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∣ Nat.card (H ⧸ N)) ∧
      (IsSimpleGroup (H ⧸ N) ∧ ¬ IsSolvable (H ⧸ N) ∧
        ∀ K : Subgroup (H ⧸ N), K ≠ ⊤ → IsSolvable K)

/-- H3 (closed in mo-514726.R1.H3.lean): Unit-Ideal Jacobian Lifting Theorem across
nilpotent normal subgroups. -/
def H3 : Prop :=
  ∀ (H : Type) [Group H] [Finite H] (N : Subgroup H) [N.Normal],
    Group.IsNilpotent N →
    (∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∣ Nat.card (H ⧸ N)) →
    (∃ x h₁ h₂ : H ⧸ N, x ≠ 1 ∧
      x * (h₁ * x * h₁⁻¹) * x⁻¹ * (h₁ * x * h₁⁻¹)⁻¹ = h₂ * x * h₂⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card (H ⧸ N) →
        ∃ α β γ : MonoidAlgebra (ZMod p) (H ⧸ N),
          let y := h₁ * x * h₁⁻¹
          let z := x * y * x⁻¹ * y⁻¹
          (MonoidAlgebra.single (1 : H ⧸ N) (1 : ZMod p)
            - MonoidAlgebra.single (x * y * x⁻¹) (1 : ZMod p)
            + (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single h₁ (1 : ZMod p)
            - MonoidAlgebra.single h₂ (1 : ZMod p)) * α +
          ((MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            (MonoidAlgebra.single (1 : H ⧸ N) (1 : ZMod p) - MonoidAlgebra.single y (1 : ZMod p))) * β +
          (MonoidAlgebra.single (1 : H ⧸ N) (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) * γ = 1) →
    HasWitness H

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_514726.main := by
  intro h1 h2 h3 G _ _ hns
  obtain ⟨H, N, hN, hNil, hPr, hMin⟩ := h2 G hns
  have hW : HasWitness H := h3 H N hNil hPr (h1 (H ⧸ N) hMin)
  rcases hW with ⟨x, y, hx, hy, hxy, hxc⟩
  refine ⟨x.1, y.1, ?_, ?_, ?_, ?_⟩
  · exact fun h => hx (Subtype.ext h)
  · exact fun h => hy (Subtype.ext h)
  · rcases hxy with ⟨c, hc⟩
    exact ⟨Units.map H.subtype c, congrArg Subtype.val hc⟩
  · rcases hxc with ⟨c, hc⟩
    exact ⟨Units.map H.subtype c, congrArg Subtype.val hc⟩

end OMA.R_mo_514726_R1
