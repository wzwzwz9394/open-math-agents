import FormalConjectures.Paper.BurningNumberConjecture

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/794b3f8fb8f260c1f74bc8d4e312ed0ee492720f/proofs/BurningNumberConjecture.burning_number_conjecture.variants.path.lean (via LTS Wiki)
-- Source: https://arxiv.org/pdf/1507.06524#page=7 (Theorem 10)

/-!
Bonato, Janssen and Roshanbin, "How to burn a graph" (BJR16), Theorem 10.
As in the incumbent and jacklarmer's earlier proof, cover the path by square
blocks, reversing the radii and clipping the last centre. We also reuse the
walk lower bound, ceiling equivalence and natural square-root estimates.

For the upper distance bound, a path graph is the Hasse graph of Fin n.
Induction on a chain of covers from a to b bounds distance by the increase
in the index. This avoids constructing the next vertex by cases.

Conversely, an ordered pair of rounds encodes a centre at the earlier round
and a signed displacement given by their difference. All burned vertices
are among the m² decoded values, including the centre on the diagonal.
-/
open SimpleGraph BurningNumberConjecture Finset

theorem OMA.solution : type_of% @BurningNumberConjecture.burning_number_conjecture.variants.path := by
  intro n hn
  let P := pathGraph n
  have hdl {a b : Fin n} (p : P.Walk a b) : a.1 ≤ b + p.length ∧ b.1 ≤ a + p.length := by
    induction p <;> simp
    grind [pathGraph_adj]
  have upper {a b : Fin n} (h : a ≤ b) : P.dist a b + a.1 ≤ b.1 := by
    rw [le_iff_reflTransGen_covBy] at h
    induction h with
    | refl => simp
    | @tail x y _ e ih =>
      have := e.lt
      have := (show P.Adj x y from Or.inl e).diff_dist_adj (u := a)
      omega
  let k := ⌈Real.sqrt n⌉₊
  have hc (t : ℕ) : k ≤ t ↔ n ≤ t ^ 2 := by
    rw [Nat.ceil_le, Real.sqrt_le_left t.cast_nonneg]; norm_cast
  have hcov : k ∈ {j | ∃ x : Fin j → Fin n, IsBurningSequence P x} := by
    let c (i : Fin k) : Fin n := ⟨min (i.rev * i.rev + i.rev) (n - 1), by omega⟩
    use c; intro v
    let r : Fin k := ⟨v.1.sqrt, Nat.sqrt_lt'.2 (v.2.trans_le ((hc k).1 le_rfl))⟩
    use r.rev, pathGraph_preconnected n _ _
    have := Nat.sqrt_le v.1
    have := Nat.sqrt_le_add v.1
    have : P.dist (c r.rev) v ≤ r := by
      rcases le_total (c r.rev) v with h | h <;> have t := upper h
      · simp [c, r] at t ⊢; omega
      rw [SimpleGraph.dist_comm]
      simp [c, r] at t ⊢; omega
    simp; omega
  refine le_antisymm (Nat.sInf_le hcov) (le_csInf ⟨k, hcov⟩ ?_)
  rintro m ⟨x, hx⟩
  apply (hc m).2
  let f (z : Fin m × Fin m) := (x (min z.1 z.2)).1 + z.2.1 - z.1.1
  have sub : range n ⊆ univ.image f := fun v hv => by
    obtain ⟨i, h, hi⟩ := hx ⟨v, mem_range.1 hv⟩
    have ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    have bh := hdl p
    simp at bh
    let a : Fin m := ⟨i.1 + ((x i).1 - v), by omega⟩
    let b : Fin m := ⟨i.1 + (v - (x i).1), by omega⟩
    refine mem_image.2 ⟨(a, b), mem_univ _, ?_⟩
    dsimp [f]
    rw [show min a b = i by ext; simp [a,b]; omega]
    simp [a,b]
    omega
  simpa [sq] using (card_le_card sub).trans card_image_le
