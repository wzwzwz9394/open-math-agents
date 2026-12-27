import OMAReductions.R_oeis_a300002_R2_H2_R1

-- Credit: @remuonageru

open Finset Polynomial

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1.H1 := by
  classical
  intro a y M ha T
  let P (S : Finset ℕ) := Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))
  let R (S : Finset ℕ) := (P S - C (y : ℚ)).roots.toFinset
  have inj (S : Finset ℕ) : Set.InjOn (fun i : ℕ => (i : ℚ)) S :=
    fun _ _ _ _ h => Nat.cast_injective h
  -- Count positions, even if a position has several different witnesses.
  rw [← card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
  refine le_trans (b := ((range M).powerset.biUnion R).card) (card_le_card ?_) ?_
  · intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    obtain ⟨S, hS, hs, he⟩ := (mem_filter.mp hn).2
    refine mem_biUnion.mpr ⟨S, mem_powerset.mpr hS, ?_⟩
    -- Evaluating at one of the old nodes rules out the zero polynomial.
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have hp : P S - C (y : ℚ) ≠ 0 := by
      intro h
      have e := Lagrange.eval_interpolate_at_node (fun j => (a j : ℚ)) (inj S) hi
      change (P S).eval (i : ℚ) = (a i : ℚ) at e
      rw [sub_eq_zero.mp h, eval_C] at e
      exact ha i (Nat.cast_injective e.symm)
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (by
      rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero]
      exact he))
  · have hmul : M * 2 ^ M = (range M).powerset.card * M := by simp [mul_comm]
    rw [hmul]
    apply card_biUnion_le_card_mul
    intro S hS
    have hd : (P S).natDegree ≤ S.card :=
      natDegree_le_iff_degree_le.mpr (Lagrange.degree_interpolate_lt _ (inj S)).le
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    exact (natDegree_sub_le _ _).trans (max_le
      (hd.trans (by simpa using card_le_card (mem_powerset.mp hS))) (by simp))
