import OMAStatements.S_mo_49139

open OMA.S_mo_49139 SimpleGraph Finset

private def T :=
  (({0,1,2,3} : Finset ℤ) ×ˢ {0,1,2,3}).filter fun v => v.1 + v.2 ≤ 3

private def nb (i : ℤ × ℤ) :=
  T.filter fun j => |i.1 - j.1| + |i.2 - j.2| = 1

private def w : ℤ × ℤ → ℤ × ℤ → ℕ
  | (1,0), (0,0) => 3 | (1,0), (2,0) => 8 | (1,0), _ => 1
  | (0,1), (0,0) => 7 | (0,1), (1,1) => 3 | (0,1), _ => 2
  | (1,1), (0,1) => 6 | (1,1), (1,0) => 4 | (1,1), _ => 1
  | i, _ => 12 / (nb i).card

private def g : ℤ × ℤ → ℕ
  | (0,0) => 8 | (1,0) => 3 | (0,1) => 6
  | (2,0) => 1 | (1,1) => 4 | (0,2) => 2 | _ => 0

private lemma mem_T {v : ℤ × ℤ} : v ∈ Tri 4 ↔ v ∈ T := by
  simp only [Tri, T, Set.mem_ofPred_eq, mem_filter, mem_product, mem_insert, mem_singleton]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49139.main) := by
  intro hm
  have hp : ∀ i ∈ T, ∀ j ∈ nb i, 0 < w i j := by decide
  have hs : ∀ i ∈ T, ∑ j ∈ nb i, w i j = 12 := by decide
  have hk : ∀ v ∈ T, v.1 + v.2 = 3 → g v = 0 := by decide
  have hh : ∀ i ∈ T, i ≠ (0,0) → i.1 + i.2 ≠ 3 → g i * 12 = ∑ j ∈ nb i, w i j * g j := by decide
  have nb_eq : ∀ i ∈ T, (G 4).neighborSet i = nb i := fun i hi => by ext j; simp [G, nb, mem_T, hi]
  have h10 : (G 4).Adj (1,0) (0,0) := by simp [G, Tri]
  have h11 : (G 4).Adj (1,1) (1,0) := by simp [G, Tri]
  have hd1 : (G 4).dist (1,0) (0,0) ≤ 1 := dist_le (.cons h10 .nil)
  have hd0 : (G 4).dist (1,1) (0,0) ≠ 0 := fun h => by
    simpa using (h11.reachable.trans h10.reachable).dist_eq_zero_iff.1 h
  have hd2 : (G 4).dist (1,1) (0,0) ≠ 1 := fun h => by
    have := (dist_eq_one_iff_adj.1 h).2.2; norm_num at this
  have hlt := hm 4 (by omega) (fun i j => (w i j : ℝ) / 12)
    (fun i j h => div_pos (Nat.cast_pos.2 (hp i (mem_T.1 h.1) j
      (by simpa [nb, mem_T] using h.2))) (by norm_num))
    (fun i hi => by
      have hT := mem_T.1 hi
      rw [nb_eq i hT, finsum_mem_coe_finset, ← sum_div, div_eq_one_iff_eq (by norm_num)]
      exact_mod_cast hs i hT)
    (fun v => (g v : ℝ) / 8)
    (by norm_num [g])
    (fun v hv h => by simp [hk v (mem_T.1 hv) (by omega)])
    (fun i hi => by
      have hT := mem_T.1 hi.1
      rw [nb_eq i hT, finsum_mem_coe_finset]
      simp only [div_mul_div_comm, ← sum_div]
      field_simp
      exact_mod_cast hh i hT hi.2.1 (by simpa using hi.2.2))
    (1,0) (1,1) (by simp [Interior, Tri]) (by simp [Interior, Tri]) h11.symm (by omega)
  norm_num [g] at hlt
