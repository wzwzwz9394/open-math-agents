import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1_H2_R1

-- Step matching-pennies-pairwise-shared-dice.R1.H2.R1.H1: hypothesis H1 of reduction matching-pennies-pairwise-shared-dice.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ (J : Type) [Fintype J] (U V : J → ℝ) (P Q : ℝ),     0 < P → 0 < Q → (∀ j, 0 ≤ U j ∧ 0 ≤ V j) →     (∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, P*Q ≤ t^2*Q*U j + (1-t)^2*P*V j) →     ∃ i j : J, ∃ b ∈ Set.Icc (0:ℝ) 1, ∃ r ∈ Set.Icc (0:ℝ) 1,       P ≤ ((1-b)*U i+b*U j)*r ∧ Q ≤ ((1-b)*V i+b*V j)*(1-r)

open Finset

-- At some common parameter there are two qualifying directions
-- with slopes of opposite weak signs.
private lemma crossing {J : Type} [Fintype J] (F D : ℝ → J → ℝ)
    (hf : ∀ j, Continuous (fun t => F t j)) (hd : ∀ j, Continuous (fun t => D t j))
    (hl : ∀ j, D 0 j ≤ 0) (hr : ∀ j, 0 ≤ D 1 j)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, 0 ≤ F t j) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ i j, 0 ≤ F t i ∧ 0 ≤ F t j ∧ D t i ≤ 0 ∧ 0 ≤ D t j := by
  let L := ⋃ i, {t | 0 ≤ F t i} ∩ {t | D t i ≤ 0}
  let R := ⋃ j, {t | 0 ≤ F t j} ∩ {t | 0 ≤ D t j}
  have hL : IsClosed L := isClosed_iUnion_of_finite fun i =>
    (isClosed_le continuous_const (hf i)).inter (isClosed_le (hd i) continuous_const)
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j =>
    (isClosed_le continuous_const (hf j)).inter (isClosed_le continuous_const (hd j))
  have cv : Set.Icc (0:ℝ) 1 ⊆ L ∪ R := by
    intro t ht
    obtain ⟨j,hj⟩ := h t ht
    rcases le_total (D t j) 0 with e|e
    · exact Or.inl (Set.mem_iUnion.mpr ⟨j,hj,e⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j,hj,e⟩)
  obtain ⟨a,ha⟩ := h 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨b,hb⟩ := h 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨t,ht,htl,htr⟩ := isPreconnected_Icc_aux 0 1 L R zero_le_one hL hR cv
    ⟨⟨le_rfl,zero_le_one⟩,Set.mem_iUnion.mpr ⟨a,ha,hl a⟩⟩
    ⟨⟨zero_le_one,le_rfl⟩,Set.mem_iUnion.mpr ⟨b,hb,hr b⟩⟩
  obtain ⟨i,hi,di⟩ := Set.mem_iUnion.mp htl
  obtain ⟨j,hj,dj⟩ := Set.mem_iUnion.mp htr
  exact ⟨t,ht,i,j,hi,hj,di,dj⟩

theorem OMA.solution : OMA.R_matching_pennies_pairwise_shared_dice_R1_H2_R1.H1 := by
  intro J inst U V P Q hp hq hn h
  let D := fun (t : ℝ) j => t*Q*U j-(1-t)*P*V j
  let F := fun (t : ℝ) j => t^2*Q*U j+(1-t)^2*P*V j-P*Q
  have left (j : J) : D 0 j ≤ 0 := by
    simp only [D,zero_mul,sub_zero,one_mul,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hp.le (hn j).2)
  have right (j : J) : 0 ≤ D 1 j := by
    simp only [D,one_mul,sub_self,zero_mul,sub_zero]
    exact mul_nonneg hq.le (hn j).1
  obtain ⟨t,ht,i,j,hi,hj,di,dj⟩ := crossing F D (by intro; unfold F; fun_prop)
    (by intro; unfold D; fun_prop) left right (by
      intro t ht
      obtain ⟨j,hj⟩ := h t ht
      exact ⟨j,sub_nonneg.mpr hj⟩)
  let f := fun b : ℝ => (1-b)*D t i + b*D t j
  obtain ⟨b,hb,hb0⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (f:=f) (by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by simpa [f] using di, by simpa [f] using dj⟩)
  have bound := add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) hi) (mul_nonneg hb.1 hj)
  unfold f D at hb0
  unfold F at bound
  refine ⟨i,j,b,hb,t,ht,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hq).mp
    linarith only [bound,congrArg (fun x => (1-t)*x) hb0]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [bound,congrArg (fun x => t*x) hb0]
