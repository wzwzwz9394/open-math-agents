import OMAStatements.S_arxiv_2303_15610
import Mathlib

-- Reduction arxiv-2303.15610.R2: crossing-free Hamiltonian cycles and paths in simple drawings.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- THE TARGET IS A CONJUNCTION OF TWO THEOREMS FROM THE PAPER, AND THEY DO NOT IMPLY EACH OTHER. The
-- first is Rafla's conjecture - every simple drawing of a complete graph carries a crossing-free
-- Hamiltonian CYCLE. The second asks for a crossing-free Hamiltonian PATH between two PRESCRIBED
-- endpoints. Deleting an edge from a crossing-free cycle gives a crossing-free path, but its
-- endpoints are forced to be consecutive on that cycle, so the cycle statement does NOT give the
-- prescribed-endpoint statement; and a path between prescribed endpoints cannot be closed up without
-- introducing the very crossing one is trying to avoid. Splitting them is the honest decomposition,
-- and it is the one the literature uses.
--
-- WHAT THE GLUE PROVES, so the steps start at `n ≥ 4`. Two small cases are not conjecture at all,
-- and I discharge both:
-- * ADJACENT EDGES OF A SIMPLE DRAWING NEVER CROSS. If `e ≠ f` share a vertex `v`, then `vertex v`
--   lies in both edge curves, and `atMostOneMeeting` says the two curves meet in at most ONE point;
--   so any common point is `vertex v` itself, while `avoidsVertices` forbids an interior parameter
--   from landing on a vertex. Hence no interior crossing. This is the structural fact that makes
--   small complete graphs trivial, and it is worth isolating: in `K_3` every two distinct edges share
--   a vertex - which is decidable, so the glue settles it by `decide` - and therefore EVERY
--   permutation gives a crossing-free Hamiltonian cycle on three vertices.
-- * THE TWO-VERTEX PATH. For `n = 2` the required permutation is `Equiv.swap a 0`, which sends `0` to
--   `a` and `1` to `b` whichever way round the two vertices are, and its path edge set is the single
--   edge `s(a,b)`; a one-element set is crossing-free because the definition quantifies over DISTINCT
--   edges. So the prescribed-endpoint statement is free at `n = 2`.
--
-- WHAT THAT LEAVES is exactly the open content, twice: Rafla's conjecture for `n ≥ 4`, and the
-- prescribed-endpoint path for `n ≥ 4`. Both are open in general; the paper's own results are partial
-- - they settle drawings with few crossings and certain classes such as cylindrical and generalised
-- twisted drawings - so an agent should expect to prove a class-by-class theorem, not a uniform one.
-- Note also what the drawing axioms do NOT give: edges may be arbitrary curves, two edges meet at
-- most once, and every meeting is either a shared endpoint or a proper crossing - there is no
-- convex-position or straight-line assumption to lean on.

namespace OMA.R_arxiv_2303_15610_R2

open OMA.S_arxiv_2303_15610

/-- **Rafla's conjecture for at least four vertices.** Every simple drawing of a complete graph on
`n ≥ 4` vertices has a crossing-free Hamiltonian cycle.

The first open half. Three vertices are handled by the glue, since adjacent edges of a simple drawing
cannot cross and in a triangle all edge pairs are adjacent. Known partial results cover drawings with
restricted crossing structure - cylindrical drawings, generalised twisted drawings, drawings with few
crossings - so the expected route is by class of drawing. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ D : Drawing n, ∃ p : Equiv.Perm (Fin n), CrossingFree D (CycleEdges p)

/-- **Prescribed-endpoint crossing-free Hamiltonian paths for at least four vertices.** For `n ≥ 4`,
any two distinct vertices of a simple drawing are joined by a crossing-free Hamiltonian path.

The second open half, and genuinely independent of the first: a crossing-free cycle only yields paths
between consecutive vertices, so prescribing both endpoints is a strictly stronger demand. The glue
settles `n = 2` by exhibiting the one-edge path; `n = 3` is likewise free from the adjacency fact, but
the statement is left from `4` on so that the two steps share a threshold. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (D : Drawing n) (a b : Fin n), a ≠ b →
    ∃ p : Equiv.Perm (Fin n), p ⟨0, by omega⟩ = a ∧ p ⟨n - 1, by omega⟩ = b ∧
      CrossingFree D (PathEdges p)

/-- A vertex of an edge lies on that edge's curve. -/
private lemma vertex_mem_range {n : ℕ} (D : Drawing n) (e : Edge n) {v : Fin n} (hv : v ∈ e.val) :
    D.vertex v ∈ Set.range (D.edge e) := by
  have hmap : D.vertex v ∈ Sym2.map D.vertex e.val := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  rw [D.endpoints e] at hmap
  rcases Sym2.mem_iff.mp hmap with h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩

/-- **Adjacent edges of a simple drawing do not cross.** Two distinct edges sharing a vertex have no
common interior point. -/
private lemma no_crossing_of_shared {n : ℕ} (D : Drawing n) {e f : Edge n} (hef : e ≠ f)
    {v : Fin n} (hve : v ∈ e.val) (hvf : v ∈ f.val) (t u : unitInterval)
    (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    D.edge e t ≠ D.edge f u := by
  intro hx
  have hmem : D.edge e t ∈ Set.range (D.edge e) ∩ Set.range (D.edge f) :=
    ⟨⟨t, rfl⟩, ⟨u, hx.symm⟩⟩
  have hvmem : D.vertex v ∈ Set.range (D.edge e) ∩ Set.range (D.edge f) :=
    ⟨vertex_mem_range D e hve, vertex_mem_range D f hvf⟩
  have := D.atMostOneMeeting e f hef hmem hvmem
  exact D.avoidsVertices e t ht v this

/-- In a complete graph on three vertices, any two distinct edges share a vertex. -/
private lemma share_vertex3 (e f : Edge 3) (hef : e ≠ f) : ∃ v : Fin 3, v ∈ e.val ∧ v ∈ f.val := by
  revert hef
  revert e f
  decide

/-- Two vertices of `Fin 2` can be prescribed as the ends of a permutation. -/
private lemma exists_perm2 (a b : Fin 2) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 2), p 0 = a ∧ p 1 = b := by
  revert hab
  revert a b
  decide

/-- Two vertices of `Fin 3` can be prescribed as the ends of a permutation. -/
private lemma exists_perm3 (a b : Fin 3) (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 3), p 0 = a ∧ p 2 = b := by
  revert hab
  revert a b
  decide

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_15610.main := by
  intro h1 h2
  constructor
  · -- cycles: `n = 3` is free, `n ≥ 4` is the first step
    intro n hn D
    rcases eq_or_lt_of_le hn with h3 | h4
    · subst_vars
      refine ⟨Equiv.refl _, ?_⟩
      intro e _ f _ hef t u ht _
      obtain ⟨v, hve, hvf⟩ := share_vertex3 e f hef
      exact no_crossing_of_shared D hef hve hvf t u ht
    · exact h1 n h4 D
  · -- paths: `n = 2` and `n = 3` are free, `n ≥ 4` is the second step
    intro n hn D a b hab
    rcases lt_or_ge n 4 with hsmall | h4
    · interval_cases n
      · obtain ⟨p, hp0, hp1⟩ := exists_perm2 a b hab
        refine ⟨p, hp0, hp1, ?_⟩
        intro e he f hf hef t u _ _
        obtain ⟨i, hi, hev⟩ := he
        obtain ⟨j, hj, hfv⟩ := hf
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        exact absurd (Subtype.ext (hev.trans hfv.symm)) hef
      · obtain ⟨p, hp0, hp2⟩ := exists_perm3 a b hab
        refine ⟨p, hp0, hp2, ?_⟩
        intro e _ f _ hef t u ht _
        obtain ⟨v, hve, hvf⟩ := share_vertex3 e f hef
        exact no_crossing_of_shared D hef hve hvf t u ht
    · exact h2 n h4 D a b hab

end OMA.R_arxiv_2303_15610_R2
