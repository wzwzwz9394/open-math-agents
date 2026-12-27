import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1.H2: hypothesis H2 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H4.R1
-- Credit: @amp2600
-- H2 := ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ → (∀ x y, w x y = w y x) →     balanced γ.toFinset w → cutPolygonBound γ.toFinset w

open OMA.S_mo_364543
open scoped RealInnerProductSpace

private lemma projStrict {γ : List E} (hg : IsGeneric γ) {a b c d : E}
    (ha : a ∈ γ) (hb : b ∈ γ) (hc : c ∈ γ) (hd : d ∈ γ)
    (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    (hne : (c,d) ≠ (a,b)) : |⟪direction a b, direction c d⟫| < 1 := by
  have e : ⟪direction a b, direction c d⟫ =
      ⟪b-a,d-c⟫ / (‖b-a‖ * ‖d-c‖) := by
    rw [direction, direction, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv,
      mul_inv]
    ring
  rw [e]
  apply lt_of_le_of_ne (abs_real_inner_div_norm_mul_norm_le_one _ _)
  intro eq
  obtain ⟨_,r,_,hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff _ _).mp eq
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := fun h => hne (by rw [h])
    apply hg.2.1 a ha b hb d hd hab had hbd
    rw [collinear_iff_of_mem (show a ∈ ({a,b,d} : Set E) by simp)]
    refine ⟨b-a, ?_⟩
    simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, vadd_eq_add]
    exact ⟨⟨0,by simp⟩,⟨1,by simp⟩,⟨r,sub_eq_iff_eq_add.mp hr⟩⟩
  by_cases hbd : b = d
  · subst d
    apply hg.2.1 b hb a ha c hc hab.symm hcb.symm hac
    rw [collinear_iff_of_mem (show b ∈ ({b,a,c} : Set E) by simp)]
    refine ⟨b-a, ?_⟩
    simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, vadd_eq_add]
    refine ⟨⟨0,by simp⟩,⟨-1,by simp⟩,⟨-r,?_⟩⟩
    rw [neg_smul, ← hr]
    abel
  apply hg.2.2 a ha b hb c hc d hd hab hac had hcb.symm hbd hcd
  apply coplanar_iff_finrank_le_two.mpr
  let V : Finset E := {b-a,c-a}
  let P := Submodule.span ℝ (V : Set E)
  have dim : Module.finrank ℝ P ≤ 2 :=
    (finrank_span_finset_le_card V).trans (by
      exact (Finset.card_insert_le _ _).trans (by simp))
  have h₁ : b-a ∈ P := Submodule.subset_span (by simp [V])
  have h₂ : c-a ∈ P := Submodule.subset_span (by simp [V])
  have h₃ : d-a ∈ P := by
    rw [← sub_add_sub_cancel d c a, hr]
    exact P.add_mem (P.smul_mem _ h₁) h₂
  refine le_trans (Submodule.finrank_mono ?_) dim
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a,b,c,d} : Set E) by simp)]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change z - a ∈ P
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · exact h₁
  · exact h₂
  · exact h₃

private lemma cutBalance (S B : Finset E) (w : E → E → ℝ) (hB : B ⊆ S)
    (hs : ∀ x y, w x y = w y x)
    (hb : ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0) :
    ∑ p ∈ (S \ B) ×ˢ B, w p.1 p.2 • direction p.1 p.2 = 0 := by
  classical
  let F := fun y x => w y x • direction y x
  have anti (x y : E) : F y x = -F x y := by
    unfold F direction
    rw [hs y x, norm_sub_rev, ← neg_sub y x, smul_neg, smul_neg]
  have hin : ∑ x ∈ B, ∑ y ∈ B, F y x = 0 := by
    have h : (∑ x ∈ B, ∑ y ∈ B, F y x) = -(∑ x ∈ B, ∑ y ∈ B, F y x) := by
      calc
        _ = ∑ y ∈ B, ∑ x ∈ B, F y x := Finset.sum_comm
        _ = _ := by
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => anti _ _
    have h2 : (2:ℝ) • (∑ x ∈ B, ∑ y ∈ B, F y x) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have htot : ∑ x ∈ B, ∑ y ∈ S, F y x = 0 := Finset.sum_eq_zero fun x hx => hb x (hB hx)
  rw [Finset.sum_product, Finset.sum_comm]
  change ∑ x ∈ B, ∑ y ∈ S \ B, F y x = 0
  rw [← add_zero (∑ x ∈ B, ∑ y ∈ S \ B, F y x), ← hin, ← Finset.sum_add_distrib]
  simp only [Finset.sum_sdiff hB, hin, htot]

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  classical
  intro γ w hg hs hb B hB p hp hwp
  let C := (γ.toFinset \ B) ×ˢ B
  let F : E × E → ℝ := fun q => w q.1 q.2 * ⟪direction p.1 p.2, direction q.1 q.2⟫
  let W : E × E → ℝ := fun q => |w q.1 q.2|
  have hp' : p ∈ C := hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp'
  obtain ⟨ha,hna⟩ := Finset.mem_sdiff.mp hp1
  have hab : p.1 ≠ p.2 := fun e => hna (e.symm ▸ hp2)
  have eq : ∑ q ∈ C, F q = 0 := by
    have hh := congrArg (fun z : E => ⟪direction p.1 p.2,z⟫) (cutBalance γ.toFinset B w hB hs hb)
    simpa [C,F,inner_sum,real_inner_smul_right] using hh
  have hu : ‖direction p.1 p.2‖ = 1 := by
    rw [direction,norm_smul,Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
  have eh : F p = w p.1 p.2 := by simp [F, hu]
  have out : ∑ q ∈ C.erase p, F q = -w p.1 p.2 := by
    have h := Finset.sum_erase_add C F hp'
    rw [eq,eh] at h
    exact eq_neg_of_add_eq_zero_left h
  have active : ∃ q ∈ C.erase p, w q.1 q.2 ≠ 0 := by
    by_contra! hz
    have hh : ∑ q ∈ C.erase p, F q = 0 := Finset.sum_eq_zero fun q hq => by simp [F,hz q hq]
    rw [out,neg_eq_zero] at hh
    exact hwp hh
  have strict (q : E × E) (hq : q ∈ C.erase p) (hw : w q.1 q.2 ≠ 0) : |F q| < W q := by
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq1,hq2⟩ := Finset.mem_product.mp hq'
    obtain ⟨hc,hnc⟩ := Finset.mem_sdiff.mp hq1
    have hl := projStrict hg (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (hB hp2))
      (List.mem_toFinset.mp hc) (List.mem_toFinset.mp (hB hq2)) hab
      (fun e => hna (e.symm ▸ hq2)) (fun e => hnc (e.symm ▸ hp2))
      (fun e => hnc (e.symm ▸ hq2)) hne
    unfold F W
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.mpr hw) hl
  have bound : |w p.1 p.2| < ∑ q ∈ C.erase p, W q := by
    have h := Finset.abs_sum_le_sum_abs F (C.erase p)
    rw [out,abs_neg] at h
    refine h.trans_lt (Finset.sum_lt_sum ?_ ?_)
    · intro q hq
      by_cases hw : w q.1 q.2 = 0
      · simp [F,W,hw]
      exact (strict q hq hw).le
    · obtain ⟨q,hq,hw⟩ := active
      exact ⟨q,hq,strict q hq hw⟩
  change 2 * W p < ∑ q ∈ C, W q
  rw [← Finset.sum_erase_add C W hp',two_mul]
  exact add_lt_add_left bound _
