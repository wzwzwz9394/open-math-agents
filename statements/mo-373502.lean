import Mathlib

/-!
# Countability of conjugacy classes in profinite groups

Source: https://mathoverflow.net/questions/373502
Question by Scott Balchin (CC BY-SA).
Credit: @asieke

As in the linked question and the cited classification by Gartside and
Smith, subgroups being counted are closed. We give a classification
in terms of the system of finite quotients, for arbitrary profinite groups.

Record a subgroup of G/N by its open preimage U. Refinement from N to M
requires M ≤ N and requires the new subgroup to project onto the old one.
Two different refinements at the same level can be conjugate or nonconjugate.
A splitting family has two such refinements, of the indicated kind, at
every member. The criterion only involves open subgroups, inclusion,
joins and conjugation. It does not count branches or use closed subgroups
of infinite index.
-/

namespace OMA.S_mo_373502

variable {G : Type*} [Group G] [TopologicalSpace G]

def Conjugate (H K : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, x ∈ H ↔ g * x * g⁻¹ ∈ K

def orbit (H : Subgroup G) : Set (Subgroup G) := {K | Conjugate H K}

def closedSubs (G : Type*) [Group G] [TopologicalSpace G] : Set (Subgroup G) :=
  {H | IsClosed (H : Set G)}

/-- An open normal subgroup and a subgroup of its finite quotient, recorded upstairs. -/
structure Node (G : Type*) [Group G] [TopologicalSpace G] where
  ker : OpenNormalSubgroup G
  sub : OpenSubgroup G
  incl : ker.toSubgroup ≤ sub.toSubgroup

def Refines (b a : Node G) : Prop :=
  b.ker ≤ a.ker ∧ b.sub.toSubgroup ⊔ a.ker.toSubgroup = a.sub.toSubgroup

/-- The relation specifies which kinds of sibling pairs are allowed. -/
def Splitting (R : Subgroup G → Subgroup G → Prop) : Prop :=
  ∃ S : Set (Node G), S.Nonempty ∧ ∀ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    Refines b a ∧ Refines c a ∧ b.ker = c.ker ∧ R b.sub.toSubgroup c.sub.toSubgroup

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (¬ (closedSubs G).Countable ∧ (orbit '' closedSubs G).Countable) ↔
      Countable (OpenSubgroup G) ∧
      Splitting (fun H K : Subgroup G => H ≠ K ∧ Conjugate H K) ∧
      ¬ Splitting (fun H K : Subgroup G => ¬ Conjugate H K) := by
  sorry

end OMA.S_mo_373502
