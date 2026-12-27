import FormalConjectures.ErdosProblems.«742»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/81d7e035729eb36cf9e7b0ab580fce10c612a0c6/proofs/Erdos742.variants.plesnik_bound.lean (via LTS Wiki)
-- Source: https://daillya.github.io/Slides/ICGT2018.pdf#page=19

/-!
Plesník's diameter-two-critical bound [Pl75].

The proof reuses the incumbent's cover and epsilon decoder, including its exclusion
of diagonal pairs. The incumbent credits @steveDOTdigital for the critical-pair
argument, decoding by a unique common neighbour, the incidence cover, the order
bound from a distance-two pair, the diameter conversion and the degree sum.

We apply the sharpened cover just once, at a vertex of maximum degree Δ.
With n = k + 3 the two estimates are 2m ≤ nΔ and
m ≤ Δ + (k+1)(k+2−Δ). Multiplying them by k and n respectively eliminates Δ
and gives 3m ≤ n(n−1), including the case k = 0.
-/
open SimpleGraph Finset in
theorem OMA.solution : type_of% @Erdos742.variants.plesnik_bound := by
  classical
  intro V _ _ G _ c
  have E : G.ediam = 2 := (ENat.toNat_eq_iff two_ne_zero).1 c.1
  have := G.nontrivial_of_diam_ne_zero (by simp [c.1])
  have ⟨x, y, e⟩ := G.exists_edist_eq_ediam_of_finite
  have ⟨u, _, z, r, s⟩ := G.edist_eq_two_iff.1 (e.trans E)
  have ⟨k, n⟩ := Nat.exists_eq_add_of_le' (Fintype.two_lt_card_iff.2 ⟨x, y, z, u, r.ne, s.ne⟩)
  obtain ⟨v, _, hv⟩ := exists_max_image univ (G.degree ·) univ_nonempty
  have L : #G.edgeFinset ≤ G.degree v + Gᶜ.degree v * (k + 1) := by
    refine (card_le_card (t := G.incidenceFinset v ∪ (Gᶜ.neighborFinset v).biUnion fun z ↦
      ({v, z}ᶜ : Finset V).image fun p ↦ s(p, Classical.epsilon fun t ↦
        G.Adj p t ∧ (t = z ∨ ¬G.Adj p z ∧ G.Adj t z))) ?_).trans
      ((card_union_le ..).trans (add_le_add (by simp)
        (card_biUnion_le_card_mul _ _ _ fun z m ↦ card_image_le.trans ?_)))
    · rintro ⟨x, y⟩ h
      have h : G.Adj x y := by simpa using h
      have F := h.symm
      have H := h.ne
      by_contra N
      have A : ¬ (G.deleteEdges {s(x, y)}).ediam ≤ 2 := fun l ↦ c.2 _ h
        (by rw [diam, l.antisymm (E ▸ ediam_anti (G.deleteEdges_le _))]; rfl)
      simp [incidenceSet, h, not_or, and_imp] at N
      have j p q z (e : p = x ∧ q = y ∨ p = y ∧ q = x)
          (a : ∀ t, G.Adj p t ∧ (t = z ∨ ¬G.Adj p z ∧ G.Adj t z) ↔ t = q) :
          p = v ∨ p = z ∨ z = v ∨ G.Adj v z := by
        by_contra!
        have N' := N.2 z (by grind) (by grind) p (by grind) (by grind)
        simp only [a, Classical.epsilon_singleton] at N'
        grind
      have X : G.Adj v y ∧ G.Adj v x := by grind [j x y y, j y x x]
      have B a b := not_lt.2 (ediam_le_iff.1 E.le a b)
      simp only [ediam_le_iff, not_forall, not_le, two_lt_edist_iff,
        Set.eq_empty_iff_forall_notMem, mem_commonNeighbors, deleteEdges_adj,
        Set.mem_singleton_iff, Sym2.eq_iff] at A B
      obtain ⟨a, b, d, f, g⟩ := A
      specialize B a b
      obtain ⟨t, p, q⟩ : ∃ t, G.Adj a t ∧ G.Adj b t := by grind [G.adj_comm]
      have P := j a t b
      have Q := j b t a
      have S := g t
      have R := g v
      grind [G.adj_comm]
    · rw [card_compl, card_pair ((Gᶜ.mem_neighborFinset ..).1 m).ne, n]
      rfl
  have T := sum_le_card_nsmul _ _ _ hv
  simp [sum_degrees_eq_twice_card_edges, n] at T
  have U : Gᶜ.degree v + G.degree v = k + 2 := by
    have := G.degree_lt_card_verts v
    rw [degree_compl]
    omega
  have W : #G.edgeFinset * 3 ≤ k * k + 5 * k + 6 := by nlinarith
  rify at W
  simp [n]
  nlinarith
