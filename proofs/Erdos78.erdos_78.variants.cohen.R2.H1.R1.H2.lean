import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R2_H1_R1.H2 := by
  intro m S hS c hc
  let χ (I : Finset (Fin m)) (z : Fin m → Bool) : ℝ :=
    ∏ i ∈ I, (if z i then (-1 : ℝ) else 1)
  have unit (I : Finset (Fin m)) (z : Fin m → Bool) : |χ I z| = 1 := by
    unfold χ
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    cases z i <;> simp
  -- Flipping a bit in just one support cancels the entire inner product.
  have cancel (I J : Finset (Fin m)) (k : Fin m) (hi : k ∈ I) (hj : k ∉ J) :
      (∑ z, χ I z * χ J z) = 0 := by
    let f (z : Fin m → Bool) := fun i => if i = k then !(z i) else z i
    have inv : Function.Involutive f := by
      intro z
      funext i
      by_cases h : i = k <;> simp [f, h]
    have same (K : Finset (Fin m)) (hk : k ∉ K) (z : Fin m → Bool) :
        χ K (f z) = χ K z := by
      apply Finset.prod_congr rfl
      intro i hi'
      have ne : i ≠ k := by rintro rfl; contradiction
      simp [f, ne]
    have neg (z : Fin m → Bool) : χ I (f z) = -χ I z := by
      unfold χ
      rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase I
        (fun i => if z i then (-1 : ℝ) else 1) hi]
      change (if f z k then (-1 : ℝ) else 1) * χ (I.erase k) (f z) =
        -((if z k then (-1 : ℝ) else 1) * χ (I.erase k) z)
      rw [same _ (Finset.notMem_erase _ _)]
      simp only [f, if_true]
      cases z k <;> simp
    have e := Equiv.sum_comp (show (Fin m → Bool) ≃ (Fin m → Bool) from
      ⟨f, f, inv, inv⟩) (fun z => χ I z * χ J z)
    change (∑ z, χ I (f z) * χ J (f z)) = _ at e
    simp only [neg, same J hj, neg_mul, Finset.sum_neg_distrib] at e
    linarith
  let N : ℝ := Fintype.card (Fin m → Bool)
  have hn : 0 < N := by unfold N; positivity
  have orth (I J : Finset (Fin m)) :
      (∑ z, χ I z * χ J z) = if I = J then N else 0 := by
    split
    · subst J
      have sq (z : Fin m → Bool) : χ I z * χ I z = 1 := by
        rw [← pow_two, ← sq_abs, unit, one_pow]
      simp [sq, N]
    · rename_i ne
      obtain ⟨k, hk⟩ := Finset.ext_iff.not.mp ne |> not_forall.mp
      by_cases h : k ∈ I
      · exact cancel I J k h (fun hj => hk (iff_of_true h hj))
      · simp_rw [mul_comm (χ I _)]
        exact cancel J I k (by by_contra hj; exact hk (iff_of_false h hj)) h
  let q := fun z => (1 + ∑ I ∈ S, c I * χ I z) / N
  have moment (J : Finset (Fin m)) :
      (∑ z, q z * χ J z) =
        ((if ∅ = J then N else 0) + ∑ I ∈ S, c I * (if I = J then N else 0)) / N := by
    have base := orth ∅ J
    simp only [show ∀ z, χ ∅ z = 1 from fun z => Finset.prod_empty, one_mul] at base
    simp only [q, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, one_mul,
      Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]
    rw [base, Finset.sum_comm]
    simp only [← Finset.mul_sum, orth]
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    apply div_nonneg _ hn.le
    have h := Finset.abs_sum_le_sum_abs (fun I => c I * χ I z) S
    simp only [abs_mul, unit, mul_one] at h
    linarith [(abs_le.mp (h.trans hc)).1]
  · have h := moment ∅
    simp [χ, ← ite_mul, mul_ite, hS, hn.ne'] at h
    exact h
  · intro I hi
    have ne : ∅ ≠ I := by rintro rfl; contradiction
    rw [moment]
    simp [ne, mul_ite, hi, hn.ne']
