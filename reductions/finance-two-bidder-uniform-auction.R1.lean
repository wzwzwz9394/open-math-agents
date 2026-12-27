import OMAStatements.S_finance_two_bidder_uniform_auction

-- Credit: @bigdegenenergy
namespace OMA.R_finance_two_bidder_uniform_auction_R1

open OMA.S_finance_two_bidder_uniform_auction (Profile cube IsMechanism revenue Rdet Rstar)
open MeasureTheory
open scoped BigOperators

/-- Separate sales: item allocations and item payment terms depend only on the
reports for that item. The optimum on this subclass is attained deterministically. -/
def H1 : Prop :=
  (∀ (x : Profile → Fin 2 → Fin 2 → ℝ) (pay : Profile → Fin 2 → ℝ),
    IsMechanism x pay →
    (∃ a p : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ j, Measurable (a j) ∧ Measurable (p j)) ∧
      ∀ v ∈ cube, (∀ i j, x v i j = a j (fun k => v k j) i) ∧
        (∀ i, pay v i = ∑ j, p j (fun k => v k j) i)) →
    revenue pay ≤ 5 / 6) ∧
  (∃ (x : Profile → Fin 2 → Fin 2 → ℝ) (pay : Profile → Fin 2 → ℝ),
    IsMechanism x pay ∧ (∀ v ∈ cube, ∀ i j, x v i j = 0 ∨ x v i j = 1) ∧
    (∃ a p : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ j, Measurable (a j) ∧ Measurable (p j)) ∧
      ∀ v ∈ cube, (∀ i j, x v i j = a j (fun k => v k j) i) ∧
        (∀ i, pay v i = ∑ j, p j (fun k => v k j) i)) ∧
    revenue pay = 5 / 6)

/-- Open remainder: only nonseparable mechanisms above the separate-sales
benchmark need a further comparison with the deterministic supremum. -/
def H2 : Prop :=
  ∀ (x : Profile → Fin 2 → Fin 2 → ℝ) (pay : Profile → Fin 2 → ℝ),
    IsMechanism x pay →
    (¬ ∃ a p : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ,
      (∀ j, Measurable (a j) ∧ Measurable (p j)) ∧
      ∀ v ∈ cube, (∀ i j, x v i j = a j (fun k => v k j) i) ∧
        (∀ i, pay v i = ∑ j, p j (fun k => v k j) i)) →
    5 / 6 < revenue pay → revenue pay ≤ Rdet

theorem cube_measurable : MeasurableSet cube := by
  have hc : cube = ⋂ i : Fin 2, ⋂ j : Fin 2,
      (fun v : Profile => v i j) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext v
    simp [cube]
  rw [hc]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_Icc.preimage ((measurable_pi_apply j).comp (measurable_pi_apply i))

private theorem cube_volume : volume cube = 1 := by
  have h : cube = Set.univ.pi (fun _ : Fin 2 =>
      Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) := by
    ext v
    simp only [cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  rw [h, volume_pi_pi]
  have hi : volume (Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  simp only [hi, Finset.prod_const_one]

private theorem revenue_le_four {x : Profile → Fin 2 → Fin 2 → ℝ}
    {pay : Profile → Fin 2 → ℝ} (hm : IsMechanism x pay) : revenue pay ≤ 4 := by
  obtain ⟨_, hp, ⟨M, hM⟩, hc⟩ := hm
  have hlt : volume cube < ⊤ := by simp [cube_volume]
  have hint : IntegrableOn (fun v => pay v 0 + pay v 1) cube := by
    refine IntegrableOn.of_bound hlt
      (((measurable_pi_apply 0).comp hp).add ((measurable_pi_apply 1).comp hp)).aestronglyMeasurable
      (M + M) ?_
    filter_upwards [ae_restrict_mem cube_measurable] with v hv
    exact (norm_add_le _ _).trans (add_le_add (hM v hv 0) (hM v hv 1))
  have hconst : IntegrableOn (fun _ : Profile => (4 : ℝ)) cube :=
    integrableOn_const hlt.ne
  calc
    revenue pay ≤ ∫ _ in cube, (4 : ℝ) := by
      apply setIntegral_mono_on hint hconst cube_measurable
      intro v hv
      have hpay (i : Fin 2) : pay v i ≤ 2 := by
        have hterm (j : Fin 2) : v i j * x v i j ≤ 1 :=
          mul_le_one₀ (hv i j).2 ((hc v hv).1 i j).1 ((hc v hv).1 i j).2
        have hir := (hc v hv).2.2.2 i
        rw [Fin.sum_univ_two] at hir
        linarith [hterm 0, hterm 1]
      exact (add_le_add (hpay 0) (hpay 1)).trans (by norm_num)
    _ = 4 := by simp [setIntegral_const, measureReal_def, cube_volume]

private theorem benchmark_le_det (h : H1) : (5 / 6 : ℝ) ≤ Rdet := by
  obtain ⟨x, pay, hm, hd, _, hr⟩ := h.2
  change (5 / 6 : ℝ) ≤ sSup _
  apply le_csSup (a := (5 / 6 : ℝ))
  · use 4
    rintro r ⟨y, q, hmy, _, rfl⟩
    exact revenue_le_four hmy
  · exact ⟨x, pay, hm, hd, hr.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_finance_two_bidder_uniform_auction.main := by
  intro hsep hopen
  have hbase := benchmark_le_det hsep
  apply le_antisymm
  · unfold Rdet
    apply csSup_le
    · obtain ⟨x, pay, hm, hd, _, _⟩ := hsep.2
      exact ⟨revenue pay, x, pay, hm, hd, rfl⟩
    · rintro r ⟨x, pay, hm, _, rfl⟩
      exact le_csSup (by
        use 4
        rintro s ⟨y, q, hmy, rfl⟩
        exact revenue_le_four hmy) ⟨x, pay, hm, rfl⟩
  · unfold Rstar
    apply csSup_le
    · obtain ⟨x, pay, hm, _, _, _⟩ := hsep.2
      exact ⟨revenue pay, x, pay, hm, rfl⟩
    · rintro r ⟨x, pay, hm, rfl⟩
      by_cases hr : revenue pay ≤ (5 / 6 : ℝ)
      · exact hr.trans hbase
      · apply hopen x pay hm ?_ (lt_of_not_ge hr)
        intro hs
        exact hr (hsep.1 x pay hm hs)

end OMA.R_finance_two_bidder_uniform_auction_R1
