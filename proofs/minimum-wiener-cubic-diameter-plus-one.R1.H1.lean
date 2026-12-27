import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1

-- Step minimum-wiener-cubic-diameter-plus-one.R1.H1
-- Credit: @zebramaster
-- Credit: @drdedge
-- Source: https://arxiv.org/abs/2612.04745, Question 7.1 at degree three.

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset

/-- Adding one to each neighbour's distance charges every other vertex
at least two, with equality throughout in a graph of diameter two. -/
private lemma diameter_two_min {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : ConnCubic G) (hH : ConnCubic H) (h : ∀ i j, G.dist i j ≤ 2) :
    wiener G ≤ wiener H := by
  classical
  refine Nat.div_le_div_right (sum_le_sum fun i _ => ?_)
  have row (K : SimpleGraph (Fin n)) (hK : ConnCubic K) :
      (∑ j, K.dist i j) + 3 =
        ∑ j, (K.dist i j + if K.dist i j = 1 then 1 else 0) := by
    rw [sum_add_distrib, sum_boole, Nat.cast_id, ← hK.2 i, ← card_neighborFinset_eq_degree]
    congr 2
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, dist_eq_one_iff_adj]
  apply Nat.le_of_add_le_add_right (b := 3)
  rw [row G hG, row H hH]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  have := hH.1.pos_dist_of_ne hij
  specialize h i j
  split <;> split <;> omega

/-- Certify a small graph by its neighbour sets and two-step routes. -/
private lemma realize {n : ℕ} [Nontrivial (Fin n)] (A : Fin n → Finset (Fin n))
    (valid : (∀ i, i ∉ A i ∧ #(A i) = 3) ∧ (∀ i j, j ∈ A i → i ∈ A j) ∧
      ∀ i j, i = j ∨ j ∈ A i ∨ ∃ k ∈ A i, j ∈ A k) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧
      (∀ H : SimpleGraph (Fin n), ConnCubic H → wiener G ≤ wiener H) ∧
      G.diam ≤ D n + 1 := by
  classical
  obtain ⟨hs, hr, hp⟩ := valid
  let G : SimpleGraph (Fin n) := ⟨fun i j => j ∈ A i, ⟨hr⟩, ⟨fun i => (hs i).1⟩⟩
  have route (i j : Fin n) : ∃ p : G.Walk i j, p.length ≤ 2 := by
    rcases hp i j with rfl | e | ⟨k, e, f⟩
    · exact ⟨.nil, Nat.zero_le _⟩
    · exact ⟨.cons e .nil, Nat.le_succ 1⟩
    · exact ⟨.cons e (.cons f .nil), le_rfl⟩
  have hG : ConnCubic G := by
    refine ⟨⟨fun i j => ⟨(route i j).choose⟩⟩, fun i => ?_⟩
    rw [← card_neighborFinset_eq_degree, ← (hs i).2]
    congr 1
    ext j
    rw [mem_neighborFinset]
  have bound (i j : Fin n) : G.dist i j ≤ 2 := by
    obtain ⟨p, h⟩ := route i j
    exact (dist_le p).trans h
  refine ⟨G, hG, fun _ hH => diameter_two_min hG hH bound, ?_⟩
  obtain ⟨i, j, hd⟩ := G.exists_dist_eq_diam
  have hD : ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = D n :=
    Nat.sInf_mem (s := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d})
      ⟨G.diam, G, hG, rfl⟩
  obtain ⟨H, hH, he⟩ := hD
  have pos := H.diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hH.1)
  rw [← hd, ← he]
  exact (bound i j).trans (Nat.succ_le_succ (Nat.pos_of_ne_zero pos))

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1.H1 := by
  intro n he lo hi
  obtain ⟨k, hk⟩ := he
  have : n = 6 ∨ n = 8 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl
  · -- Complete bipartite graph K₃,₃
    exact realize ![{1, 3, 5}, {0, 2, 4}, {1, 3, 5}, {0, 2, 4}, {1, 3, 5}, {0, 2, 4}]
      (by decide +kernel)
  · -- Eight-cycle with opposite vertices joined
    exact realize ![{1, 4, 7}, {0, 2, 5}, {1, 3, 6}, {2, 4, 7},
        {0, 3, 5}, {1, 4, 6}, {2, 5, 7}, {0, 3, 6}] (by decide +kernel)
  · -- Petersen graph, with spokes i ↔ i + 5
    exact realize ![{1, 4, 5}, {0, 2, 6}, {1, 3, 7}, {2, 4, 8}, {0, 3, 9},
        {0, 7, 8}, {1, 8, 9}, {2, 5, 9}, {3, 5, 6}, {4, 6, 7}] (by decide +kernel)
