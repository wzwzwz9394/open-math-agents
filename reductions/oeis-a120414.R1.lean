import OMAStatements.S_oeis_a120414

-- Reduction oeis-a120414.R1 of A120414: a(0)=0, a(1)=1; thereafter a(n) = ceiling((3/2)^(n-3)*n*(n-1)).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of OEIS A120414 (the diagonal Ramsey formula)

The target says that `proposed n = ceil((3/2)^(n-3) * n * (n-1))` is the least `N` such that every
graph on `N` vertices has an `n`-clique or an `n`-independent set (an `n`-clique of the complement).

We prove the base cases `n ≤ 3` outright and split the remaining conjecture, for `n ≥ 4`, into its
two independent halves.  `H1` says `proposed n` itself has the clique/independent-set property
(every graph on `proposed n` vertices has a witness); `H2` says each smaller order fails (there is a
graph on any `N < proposed n` with neither an `n`-clique nor an `n`-independent set).  Together they
are exactly `IsLeast`.

`n ≤ 2` are direct; `n = 3` (i.e. `R(3,3) = 6`) is the usual pigeonhole on the neighbours of one
vertex, while the five smaller orders are refuted by explicit graphs (the empty graph, the path, the
two cycles).  The witness checks are kernel `decide` over at most 32 vertex subsets.
-/

namespace OMA.R_oeis_a120414_R1

open OMA.S_oeis_a120414

private def Good (n : ℕ) : Set ℕ :=
  {N : ℕ | ∀ G : SimpleGraph (Fin N), ∃ s : Finset (Fin N),
    G.IsNClique n s ∨ Gᶜ.IsNClique n s}

private lemma r33 : ∀ G : SimpleGraph (Fin 6), ∃ s : Finset (Fin 6),
    G.IsNClique 3 s ∨ Gᶜ.IsNClique 3 s := by
  intro G
  classical
  set A := (Finset.univ.erase (0 : Fin 6)).filter (fun x => G.Adj 0 x) with hA
  set B := (Finset.univ.erase (0 : Fin 6)) \ A with hB
  have hA_sub : A ⊆ Finset.univ.erase (0 : Fin 6) := by simp [hA]
  have hA0 : ∀ x ∈ A, G.Adj 0 x := by
    intro x hx; exact (Finset.mem_filter.mp (hA ▸ hx)).2
  have hB0 : ∀ x ∈ B, ¬ G.Adj 0 x := by
    intro x hx
    have hx' := hB ▸ hx
    rw [Finset.mem_sdiff] at hx'
    intro hadj
    exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hadj⟩)
  have hAn0 : ∀ x ∈ A, x ≠ 0 := by
    intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hA ▸ hx)).1).1
  have hBn0 : ∀ x ∈ B, x ≠ 0 := by
    intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hB ▸ hx)).1).1
  have hcard : A.card + B.card = 5 := by
    have hunion : A ∪ B = Finset.univ.erase (0 : Fin 6) := Finset.union_sdiff_of_subset hA_sub
    have h := Finset.card_sdiff_add_card_eq_card hA_sub
    rw [← hB] at h
    have h5 : (Finset.univ.erase (0 : Fin 6)).card = 5 := by simp
    omega
  rcases Nat.lt_or_ge A.card 3 with hlt | hge
  · have hB3 : 3 ≤ B.card := by omega
    obtain ⟨t, htB, ht3⟩ := Finset.exists_subset_card_eq hB3
    by_cases hcl : G.IsClique t
    · exact ⟨t, Or.inl ⟨hcl, ht3⟩⟩
    · rw [SimpleGraph.isClique_iff] at hcl
      simp only [Set.Pairwise] at hcl
      push_neg at hcl
      obtain ⟨a, ha, b, hb, hab, hnab⟩ := hcl
      have ha0 : a ≠ 0 := hBn0 a (htB ha)
      have hb0 : b ≠ 0 := hBn0 b (htB hb)
      have h0a : ¬ G.Adj 0 a := hB0 a (htB ha)
      have h0b : ¬ G.Adj 0 b := hB0 b (htB hb)
      have ha0' : ¬ G.Adj a 0 := fun h => h0a ((G.adj_comm 0 a).mpr h)
      have hb0' : ¬ G.Adj b 0 := fun h => h0b ((G.adj_comm 0 b).mpr h)
      have hnab' : ¬ G.Adj b a := fun h => hnab ((G.adj_comm a b).mpr h)
      have h0a'' : 0 ≠ a := fun h => ha0 h.symm
      have h0b'' : 0 ≠ b := fun h => hb0 h.symm
      refine ⟨{0, a, b}, Or.inr ⟨?_, ?_⟩⟩
      · intro x hx y hy hxy
        rw [SimpleGraph.compl_adj]
        refine ⟨hxy, ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
      · have h0not : (0 : Fin 6) ∉ ({a, b} : Finset (Fin 6)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h0a'', h0b''⟩
        have hanot : a ∉ ({b} : Finset (Fin 6)) := by
          simp only [Finset.mem_singleton]
          exact hab
        rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem hanot,
          Finset.card_singleton]
  · obtain ⟨t, htA, ht3⟩ := Finset.exists_subset_card_eq hge
    by_cases hedge : ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := hedge
      have ha0 : a ≠ 0 := hAn0 a (htA ha)
      have hb0 : b ≠ 0 := hAn0 b (htA hb)
      have h0a : G.Adj 0 a := hA0 a (htA ha)
      have h0b : G.Adj 0 b := hA0 b (htA hb)
      have ha0' : G.Adj a 0 := (G.adj_comm 0 a).mp h0a
      have hb0' : G.Adj b 0 := (G.adj_comm 0 b).mp h0b
      have hab' : G.Adj b a := (G.adj_comm a b).mp hadj
      have h0a'' : 0 ≠ a := fun h => ha0 h.symm
      have h0b'' : 0 ≠ b := fun h => hb0 h.symm
      refine ⟨{0, a, b}, Or.inl ⟨?_, ?_⟩⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
      · have h0not : (0 : Fin 6) ∉ ({a, b} : Finset (Fin 6)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h0a'', h0b''⟩
        have hanot : a ∉ ({b} : Finset (Fin 6)) := by
          simp only [Finset.mem_singleton]
          exact hab
        rw [Finset.card_insert_of_notMem h0not, Finset.card_insert_of_notMem hanot,
          Finset.card_singleton]
    · refine ⟨t, Or.inr ⟨?_, ht3⟩⟩
      intro x hx y hy hxy
      rw [SimpleGraph.compl_adj]
      exact ⟨hxy, fun hadj => hedge ⟨x, hx, y, hy, hxy, hadj⟩⟩

private lemma finite_part : ∀ n ≤ 3, IsLeast (Good n) (proposed n) := by
  intro n hn
  interval_cases n
  · rw [show proposed 0 = 0 by norm_num [proposed]]
    refine ⟨?_, ?_⟩
    · intro G; exact ⟨∅, Or.inl (by simp)⟩
    · intro N _; exact Nat.zero_le N
  · rw [show proposed 1 = 1 by norm_num [proposed]]
    refine ⟨?_, ?_⟩
    · intro G
      exact ⟨Finset.univ, Or.inl ⟨fun a _ b _ hab => absurd (Subsingleton.elim a b) hab, by simp⟩⟩
    · intro N hN
      by_contra h
      push_neg at h
      have hN0 : N = 0 := by omega
      subst hN0
      obtain ⟨s, hs | hs⟩ := hN (⊥ : SimpleGraph (Fin 0))
      all_goals
        have hcard := hs.card_eq
        have hle : s.card ≤ 0 := by simpa using Finset.card_le_univ s
        omega
  · rw [show proposed 2 = 2 by norm_num [proposed]]
    refine ⟨?_, ?_⟩
    · intro G
      refine ⟨Finset.univ, ?_⟩
      by_cases h : G.Adj 0 1
      · left
        refine ⟨?_, by simp⟩
        intro a _ b _ hab
        fin_cases a <;> fin_cases b
        all_goals simp_all
        exact (G.adj_comm 0 1).mp h
      · right
        refine ⟨?_, by simp⟩
        intro a _ b _ hab
        rw [SimpleGraph.compl_adj]
        refine ⟨hab, ?_⟩
        fin_cases a <;> fin_cases b
        all_goals simp_all
        exact fun h10 => h ((G.adj_comm 1 0).mp h10)
    · intro N hN
      by_contra h
      push_neg at h
      have hN1 : N ≤ 1 := by omega
      interval_cases N
      · obtain ⟨s, hs | hs⟩ := hN (⊥ : SimpleGraph (Fin 0))
        all_goals
          have hcard := hs.card_eq
          have hle : s.card ≤ 0 := by simpa using Finset.card_le_univ s
          omega
      · obtain ⟨s, hs | hs⟩ := hN (⊥ : SimpleGraph (Fin 1))
        all_goals
          have hcard := hs.card_eq
          have hle : s.card ≤ 1 := by simpa using Finset.card_le_univ s
          omega
  · rw [show proposed 3 = 6 by norm_num [proposed]]
    refine ⟨?_, ?_⟩
    · exact r33
    · intro N hN
      have hbad : ∀ M < 6, ∃ G : SimpleGraph (Fin M), ∀ t : Finset (Fin M),
          ¬ (G.IsNClique 3 t ∨ Gᶜ.IsNClique 3 t) := by
        intro M hM
        interval_cases M
        · exact ⟨SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 0))), by decide +kernel⟩
        · exact ⟨SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 1))), by decide +kernel⟩
        · exact ⟨SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 2))), by decide +kernel⟩
        · exact ⟨SimpleGraph.fromEdgeSet ((({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))), by decide +kernel⟩
        · exact ⟨SimpleGraph.fromEdgeSet ((({s(0, 1), s(1, 2), s(2, 3), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))),
            by decide +kernel⟩
        · exact ⟨SimpleGraph.fromEdgeSet ((({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))),
            by decide +kernel⟩
      by_contra h
      push_neg at h
      have hN6 : N < 6 := by omega
      obtain ⟨G, hG⟩ := hbad N hN6
      obtain ⟨t, ht⟩ := hN G
      exact hG t ht

/-- Upper half: for every `n ≥ 3`, every graph on `proposed n` vertices has an `n`-clique or an
`n`-independent set. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ G : SimpleGraph (Fin (proposed n)), ∃ s : Finset (Fin (proposed n)),
    G.IsNClique n s ∨ Gᶜ.IsNClique n s

/-- Lower half: for every `n ≥ 3` and every `N < proposed n` there is a graph on `N` vertices with
no `n`-clique and no `n`-independent set. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ N : ℕ, N < proposed n → ∃ G : SimpleGraph (Fin N),
    (∀ s : Finset (Fin N), ¬ G.IsNClique n s) ∧
      ∀ s : Finset (Fin N), ¬ Gᶜ.IsNClique n s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120414.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 3
  · exact finite_part n hn
  · push_neg at hn
    have hmem : proposed n ∈ Good n := by
      intro G
      exact h1 n hn G
    refine ⟨hmem, ?_⟩
    intro N hN
    by_contra hlt
    push_neg at hlt
    obtain ⟨G, hG1, hG2⟩ := h2 n hn N hlt
    obtain ⟨s, hs | hs⟩ := hN G
    · exact hG1 s hs
    · exact hG2 s hs

end OMA.R_oeis_a120414_R1
