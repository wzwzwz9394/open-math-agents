import OMAReductions.R_oeis_a085577_R1
open Finset

open OMA.S_oeis_a085577

theorem OMA.solution : OMA.R_oeis_a085577_R1.H1 := by
  intro n _ _
  let cls (r : Fin 5) : Finset (Fin n × Fin n) :=
    univ.filter (fun p => (p.1.val + 2 * p.2.val) % 5 = r.val)
  have hsum : ∑ r : Fin 5, (cls r).card = n ^ 2 := by
    rw [← card_biUnion]
    · have huniv : (univ.biUnion cls) = (univ : Finset (Fin n × Fin n)) := by
        ext p
        simp only [mem_biUnion, mem_univ, true_and, cls, mem_filter, iff_true]
        exact ⟨⟨(p.1.val + 2 * p.2.val) % 5, Nat.mod_lt _ (by omega)⟩, rfl⟩
      rw [huniv, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro p h1 h2
      simp only [cls, mem_filter, mem_univ, true_and] at h1 h2
      exact hne (Fin.ext (h1.symm.trans h2))
  have hex : ∃ r : Fin 5, (n ^ 2 + 4) / 5 ≤ (cls r).card := by
    by_contra hall
    push_neg at hall
    have hle : ∑ r : Fin 5, (cls r).card ≤ ∑ _r : Fin 5, ((n ^ 2 + 4) / 5 - 1) := by
      refine sum_le_sum fun r _ => ?_
      have := hall r
      omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have h0 : 1 ≤ (n ^ 2 + 4) / 5 := by
      rcases n with _ | n
      · omega
      · have : 1 ≤ (n + 1) ^ 2 := by nlinarith
        omega
    omega
  obtain ⟨r, hr⟩ := hex
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hr
  refine ⟨S, hScard, fun x hx y hy hne => ?_⟩
  have hx' := mem_filter.mp (hSsub hx)
  have hy' := mem_filter.mp (hSsub hy)
  have hmod : (x.1.val + 2 * x.2.val) % 5 = (y.1.val + 2 * y.2.val) % 5 := hx'.2.trans hy'.2.symm
  unfold manhattan
  set dx : ℤ := (x.1 : ℤ) - (y.1 : ℤ)
  set dy : ℤ := (x.2 : ℤ) - (y.2 : ℤ)
  have hxy_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hq : ∃ q : ℤ, dx + 2 * dy = 5 * q := ⟨(dx + 2 * dy) / 5, by omega⟩
  obtain ⟨q, hq⟩ := hq
  have h3 : 3 ≤ dx.natAbs + dy.natAbs := by
    by_contra hlt
    have hdx : -2 ≤ dx ∧ dx ≤ 2 := by omega
    have hdy : -2 ≤ dy ∧ dy ≤ 2 := by omega
    rcases hdx with ⟨hdx1, hdx2⟩
    rcases hdy with ⟨hdy1, hdy2⟩
    interval_cases dx <;> interval_cases dy <;> omega
  exact h3
