import FormalConjectures.ErdosProblems.«156»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60665484bc192436a91dd85aa4a9d32f23a261c2/proofs/Erdos156.erdos_156.variants.greedy_lower_bound.lean (via LTS Wiki)
-- Source: https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sidoninfinito.pdf#page=1

/-!
Use a single triple cover and obtain constant one. If x is missing from
A + A - A, no greedy prefix can cross x: when all earlier entries are
smaller than x, the other obstruction 2x = a+b is impossible.
-/

open Finset Filter

theorem OMA.solution : type_of% @Erdos156.erdos_156.variants.greedy_lower_bound := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun N hN => ?_⟩
  let A := greedySidonBelow N
  have cov : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image (fun z => z.2.1 + z.2.2 - z.1) := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
    by_contra miss
    simp only [mem_image, mem_product, not_exists, not_and] at miss
    have ho : x ∉ A := fun h => miss (x,x,x) ⟨h,h,h⟩ (by dsimp; omega)
    have inv (k : ℕ) :
        let S := (greedySidon.aux k).1.1
        (∃ t ∈ S, k+1 ≤ t) ∧ (S.filter (· ≤ N) ⊆ A → ∀ y ∈ S, y < x) := by
      induction k with
      | zero =>
        simp only [greedySidon.aux, mem_singleton]
        refine ⟨⟨1,rfl,le_rfl⟩, fun sub y hy => ?_⟩
        subst y
        exact lt_of_le_of_ne hx1 (fun e => ho (e ▸ sub (by simp [hN])))
      | succ k ih =>
        obtain ⟨⟨t, ht, ht'⟩, ih⟩ := ih
        let B := (greedySidon.aux k).1
        have hne : B.1.Nonempty := ⟨t, ht⟩
        let s := greedySidon.go B.1 B.2 (B.1.max' hne + 1)
        dsimp only [greedySidon.aux]
        rw [dif_pos hne]
        refine ⟨⟨s, mem_union_right _ (mem_singleton_self _),
          (Nat.succ_le_succ (ht'.trans (le_max' _ _ ht))).trans s.2.1⟩, fun sub => ?_⟩
        have lt := ih ((filter_subset_filter _ subset_union_left).trans sub)
        have inA {z} (hz : z ∈ B.1) := sub (mem_filter.2 ⟨mem_union_left _ hz, (lt z hz).le.trans hxN⟩)
        have hs : IsSidon (↑(B.1 ∪ {x}) : Set ℕ) := by
          rw [coe_union, coe_singleton]
          refine (Set.IsSidon.insert B.2).2 (Or.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩)
          · change x+x ≠ a+b
            have := lt a ha; have := lt b hb; omega
          · intro eq
            exact miss (a,b,c) ⟨inA ha, inA hb, inA hc⟩ (by change x+a=b+c at eq; dsimp; omega)
        have sle : s.1 ≤ x := by
          dsimp only [s, greedySidon.go]
          rw [dif_pos hne]
          exact Nat.find_min' _ ⟨lt _ (max'_mem _ _), fun h => ho (inA h), hs⟩
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · exact lt y hy
        · have e : y = s.1 := mem_singleton.mp hy
          exact lt_of_le_of_ne (e.trans_le sle) fun h => ho (sub (mem_filter.2
            ⟨h ▸ mem_union_right _ hy, hxN⟩))
    obtain ⟨⟨t, ht, ht'⟩, h⟩ := inv N
    have := h (Subset.refl _) t ht
    omega
  have hc := (card_le_card cov).trans card_image_le
  simp [Nat.card_Icc] at hc
  have hpow : (N : ℝ) ≤ (A.card : ℝ)^3 :=
    mod_cast (show N ≤ A.card^3 by simpa [pow_succ, mul_assoc] using hc)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  calc (N : ℝ) ^ (1 / 3 : ℝ)
      ≤ ((A.card : ℝ) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    _ = (A.card : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
