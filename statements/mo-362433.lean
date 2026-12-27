import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic

/-!
# A joint project on two-edge projections of Feynman graph hypersurfaces

Source: https://mathoverflow.net/questions/362433 (Hollis Williams, CC BY-SA)
Credit: @PianothShaveck

The question asks us to propose a research problem. Following Vivek
Shende's suggestion about Feynman integrals, here is one outside string
theory. How much of the geometry of the two-edge projections of the
first Symanzik hypersurface is preserved by period-preserving moves
in scalar phi-four theory? More specifically, compare the multisets,
over unordered pairs of edges, of the fiber-size histograms over each
finite field before and after a Schnetz twist. Seek the first loop
order of a discrepancy, or an invariance theorem. Use primitive
log-divergent graphs, comparing pairs of graphs, not assuming any
given correspondence between marked edges.

The physicist can generate twist pairs, check primitiveness and
identify period relations. The geometer can stratify the projections
and compare point counts of their relative powers. For background on
the interplay between period identities and arithmetic point counts
see arXiv:1812.08751 and Brown, Schnetz and Yeats, arXiv:1203.0188.
The histogram here retains more data than the sum of the fiber sizes.

We give a finite test for this project. For any two marked graphs
over the same finite field with the same number of remaining edges,
the histograms agree iff the point counts of relative powers one
through four agree. A point of the j-th power is one assignment to
the remaining variables and j independent lifts, hence the moment
formula below. The base already supplies degree zero. This is the
mathematical reduction supporting the proposed collaboration, without
assuming or asserting twist invariance.

Edges are individually indexed, with two marks and m ordinary edges.
A spanning tree uses v-1 edges and crosses every nontrivial cut.
The first Symanzik polynomial is the sum of products of variables
OUTSIDE each tree. We group trees by the two marked memberships.
-/

namespace OMA.S_mo_362433

abbrev Edge (m : ℕ) := Option (Option (Fin m))
abbrev Graph (v m : ℕ) := Edge m → Fin v × Fin v

def tree {v m : ℕ} (G : Graph v m) (T : Finset (Edge m)) : Prop :=
  T.card + 1 = v ∧ ∀ S : Set (Fin v), S.Nonempty → S ≠ Set.univ →
    ∃ e ∈ T, ¬ ((G e).1 ∈ S ↔ (G e).2 ∈ S)

noncomputable def coeff {K : Type} [Field K] {v m : ℕ} (G : Graph v m)
    (z : Fin m → K) (i j : Bool) : K := by
  classical
  exact ∑ T : Finset (Edge m),
    if tree G T ∧ (none ∈ T ↔ i = true) ∧ (some none ∈ T ↔ j = true)
    then ∏ e : Fin m, if some (some e) ∈ T then 1 else z e
    else 0

noncomputable def psi {K : Type} [Field K] {v m : ℕ} (G : Graph v m)
    (z : Fin m → K) (x y : K) : K :=
  (coeff G z false false * x + coeff G z true false) * y +
    (coeff G z false true * x + coeff G z true true)

noncomputable def fiber {K : Type} [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) (z : Fin m → K) : ℕ := by
  classical
  exact ∑ x : K, ∑ y : K, if psi G z x y = 0 then 1 else 0

noncomputable def moment (K : Type) [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) (j : ℕ) : ℤ :=
  ∑ z : Fin m → K, (fiber G z : ℤ) ^ j

noncomputable def hist (K : Type) [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : Fin m → K => fiber G z = t)).card

theorem main : ∀ (K : Type) [Field K] [Fintype K] (v w m : ℕ)
    (G : Graph v m) (H : Graph w m),
    hist K G = hist K H ↔ ∀ j : ℕ, 1 ≤ j → j ≤ 4 → moment K G j = moment K H j := by
  sorry

end OMA.S_mo_362433
