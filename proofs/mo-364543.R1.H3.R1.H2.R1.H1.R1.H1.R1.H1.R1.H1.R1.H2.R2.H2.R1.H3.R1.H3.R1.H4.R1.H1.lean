import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1
-- Credit: @amp2600
-- H1 := ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ → 4 ≤ γ.length →     balanced γ.toFinset w → supportBound γ.toFinset w

open OMA.S_mo_364543

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  classical
  intro γ w hg hlen hbal x hx hne
  let S := γ.toFinset
  let A := S.filter fun z => z ≠ x ∧ w z x ≠ 0
  change A.Nonempty at hne
  change 4 ≤ A.card
  by_contra! ha
  have sub : A ⊆ S.erase x := by
    intro z hz
    obtain ⟨hz,hzx,_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨hzx,hz⟩
  have big : 3 ≤ (S.erase x).card := by
    rw [Finset.card_erase_of_mem (show x ∈ S from hx), List.toFinset_card_of_nodup hg.1]
    omega
  obtain ⟨T,hAT,hTS,hT⟩ := Finset.exists_subsuperset_card_eq sub (by omega : A.card ≤ 3) big
  obtain ⟨y,hy⟩ := hne
  have hyT := hAT hy
  obtain ⟨hyS,hyx,hwy⟩ := Finset.mem_filter.mp hy
  let V := (T.erase y).image fun z => x - z
  let P := Submodule.span ℝ (V : Set E)
  have dim : Module.finrank ℝ P ≤ 2 := by
    have hV : V.card ≤ 2 := by
      exact Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hyT,hT])
    exact (finrank_span_finset_le_card V).trans hV
  have base (z : E) (hz : z ∈ T) (hzy : z ≠ y) : x - z ∈ P :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨hzy,hz⟩,rfl⟩)
  have all (z : E) (hz : z ∈ T) : x - z ∈ P := by
    by_cases hzy : z = y
    · subst z
      have hi : ∑ z ∈ S.erase y, w z x • direction z x ∈ P := by
        apply Submodule.sum_mem
        intro z hz
        obtain ⟨hzy,hzS⟩ := Finset.mem_erase.mp hz
        by_cases hzx : z = x
        · simp [hzx,direction]
        by_cases hw : w z x = 0
        · simp [hw]
        have hz := hAT (Finset.mem_filter.mpr ⟨hzS,hzx,hw⟩)
        exact P.smul_mem _ (P.smul_mem _ (base z hz hzy))
      have eq := Finset.sum_erase_add (s := S) (f := fun z => w z x • direction z x) hyS
      rw [hbal x hx] at eq
      have hp : w y x • direction y x ∈ P := by
        rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)]
        exact P.neg_mem hi
      exact (P.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx.symm)))).mp
        ((P.smul_mem_iff hwy).mp hp)
    exact base z hz hzy
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hT
  have props (z : E) (hz : z ∈ T) : z ∈ γ ∧ x ≠ z := by
    obtain ⟨h,hz⟩ := Finset.mem_erase.mp (hTS hz)
    exact ⟨List.mem_toFinset.mp hz,h.symm⟩
  obtain ⟨ha,hxa⟩ := props a (by simp [he])
  obtain ⟨hb,hxb⟩ := props b (by simp [he])
  obtain ⟨hc,hxc⟩ := props c (by simp [he])
  apply hg.2.2 x (List.mem_toFinset.mp hx) a ha b hb c hc hxa hxb hxc hab hac hbc
  apply coplanar_iff_finrank_le_two.mpr
  refine le_trans (Submodule.finrank_mono ?_) dim
  rw [vectorSpan_eq_span_vsub_set_left ℝ (show x ∈ ({x,a,b,c} : Set E) by simp)]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change x - z ∈ P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | hz
  · simp
  exact all z (by simpa [he] using hz)
