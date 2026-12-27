import OMAReductions.R_mo_504306_R1

-- Step mo-504306.R1.H1: from a window bound to a k-coloring via rank mod k
-- Credit: @seionwon

namespace OMA.P_mo_504306_R1_H1

open OMA.S_mo_504306

private def lexLt (P Q : ℤ × ℤ) : Prop :=
  P.1 < Q.1 ∨ (P.1 = Q.1 ∧ P.2 < Q.2)

private instance : DecidableRel lexLt := fun P Q => by
  unfold lexLt; infer_instance

private lemma lexLt_irrefl (P : ℤ × ℤ) : ¬ lexLt P P := by
  unfold lexLt; omega

private lemma lexLt_trans {P Q R : ℤ × ℤ} (h1 : lexLt P Q) (h2 : lexLt Q R) : lexLt P R := by
  unfold lexLt at *; omega

private lemma lexLt_trichotomy (P Q : ℤ × ℤ) (hne : P ≠ Q) : lexLt P Q ∨ lexLt Q P := by
  unfold lexLt
  by_cases h1 : P.1 < Q.1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : Q.1 < P.1
    · exact Or.inr (Or.inl h2)
    · have hx : P.1 = Q.1 := by omega
      have hy : P.2 ≠ Q.2 := fun hy => hne (Prod.ext hx hy)
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr (Or.inr ⟨hx.symm, hgt⟩)

private lemma x_lower_bound (A B : ℤ) (P : ℤ × ℤ) (hP : P ∈ IntegralPoints A B) :
    -(max (A.natAbs : ℤ) (B.natAbs : ℤ) + 2) ≤ P.1 := by
  have heq : P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B := hP
  have hsq : 0 ≤ P.1 ^ 3 + A * P.1 + B := by rw [← heq]; positivity
  set R : ℤ := max (A.natAbs : ℤ) (B.natAbs : ℤ) + 2
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  have hA2 : A ≤ R - 2 := by have := Int.le_natAbs (a := A); dsimp [R]; omega
  have hB2 : B ≤ R - 2 := by have := Int.le_natAbs (a := B); dsimp [R]; omega
  by_contra hlt
  push Not at hlt
  set t : ℤ := -P.1
  have ht : R < t := by omega
  have ht2 : 2 < t := by omega
  have hAt : A * P.1 ≤ (t - 2) * t := by
    have : -A ≤ t - 2 := by
      have h1 : (A.natAbs : ℤ) ≤ R - 2 := by dsimp [R]; omega
      have h2 : -A ≤ (A.natAbs : ℤ) := by omega
      omega
    nlinarith
  have hBt : B ≤ t - 2 := by omega
  have hcube : P.1 ^ 3 = -(t ^ 3) := by dsimp [t]; ring
  nlinarith [sq_nonneg (t - 2)]

private lemma y_abs_le_sq (y : ℤ) : -(y ^ 2) ≤ y ∧ y ≤ y ^ 2 := by
  rcases le_total 0 y with hy | hy
  · constructor
    · nlinarith
    · by_cases h0 : y = 0
      · subst h0; norm_num
      · nlinarith
  · constructor
    · by_cases h0 : y = 0
      · subst h0; norm_num
      · nlinarith
    · nlinarith

end OMA.P_mo_504306_R1_H1

open OMA.S_mo_504306 OMA.P_mo_504306_R1_H1

theorem OMA.solution : OMA.R_mo_504306_R1.H1 := by
  intro k D hk A B hwin
  let M : ℤ := -(max (A.natAbs : ℤ) (B.natAbs : ℤ) + 2)
  let F : ℤ → Finset (ℤ × ℤ) := fun x₀ =>
    ((Finset.Icc M x₀).biUnion fun x =>
      (Finset.Icc (-(x ^ 3 + A * x + B)) (x ^ 3 + A * x + B)).image fun y => (x, y)).filter
      fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B
  have hmem_F : ∀ (x₀ : ℤ) (P : ℤ × ℤ),
      P ∈ F x₀ ↔ P ∈ IntegralPoints A B ∧ P.1 ≤ x₀ := by
    intro x₀ P
    simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      IntegralPoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, ⟨_, hxx₀⟩, y, _, rfl⟩, heq⟩
      exact ⟨heq, hxx₀⟩
    · rintro ⟨heq, hle⟩
      refine ⟨⟨P.1, ⟨x_lower_bound A B P heq, hle⟩, P.2, ?_, rfl⟩, heq⟩
      rw [← heq]
      exact y_abs_le_sq P.2
  let below : IntegralPoints A B → Finset (ℤ × ℤ) := fun P =>
    (F P.val.1).filter fun R => lexLt R P.val
  let rank : IntegralPoints A B → ℕ := fun P => (below P).card
  let color : IntegralPoints A B → Fin k := fun P => ⟨rank P % k, Nat.mod_lt _ hk⟩
  refine ⟨color, ?_⟩
  have hsep : ∀ (P Q : IntegralPoints A B), lexLt P.val Q.val → color P = color Q →
      D ≤ (P.val.1 - Q.val.1).natAbs := by
    intro P Q hlt hcol
    have hPx_le_Qx : P.val.1 ≤ Q.val.1 := by unfold lexLt at hlt; omega
    have hsub : below P ⊆ below Q := by
      intro R hR
      simp only [below, Finset.mem_filter, hmem_F] at hR ⊢
      exact ⟨⟨hR.1.1, hR.1.2.trans hPx_le_Qx⟩, lexLt_trans hR.2 hlt⟩
    have hP_in_Q : P.val ∈ below Q := by
      simp only [below, Finset.mem_filter, hmem_F]
      exact ⟨⟨P.2, hPx_le_Qx⟩, hlt⟩
    have hP_not_P : P.val ∉ below P := by
      simp only [below, Finset.mem_filter]
      intro h; exact lexLt_irrefl P.val h.2
    have hlt_rank : rank P < rank Q := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hP_not_P (heq ▸ hP_in_Q)⟩
    have hmod_eq : rank P % k = rank Q % k := congrArg Fin.val hcol
    have hgap : rank P + k ≤ rank Q := by
      have hq1 := Nat.div_add_mod (rank P) k
      have hq2 := Nat.div_add_mod (rank Q) k
      have hdiv : rank P / k < rank Q / k := by
        by_contra hge
        have : rank Q / k ≤ rank P / k := by omega
        have : k * (rank Q / k) ≤ k * (rank P / k) := Nat.mul_le_mul_left k this
        omega
      have : k * (rank P / k + 1) ≤ k * (rank Q / k) := Nat.mul_le_mul_left k hdiv
      linarith
    let W : Finset (ℤ × ℤ) := insert Q.val (below Q \ below P)
    have hQ_not_sdiff : Q.val ∉ below Q \ below P := by
      simp only [Finset.mem_sdiff, below, Finset.mem_filter]
      intro h; exact lexLt_irrefl Q.val h.1.2
    have hW_card : k + 1 ≤ W.card := by
      rw [Finset.card_insert_of_notMem hQ_not_sdiff, Finset.card_sdiff_of_subset hsub]
      change k + 1 ≤ rank Q - rank P + 1
      omega
    have hW_prop : ∀ R ∈ W, R ∈ IntegralPoints A B ∧ P.val.1 ≤ R.1 ∧ R.1 ≤ Q.val.1 := by
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hRs
      · exact ⟨Q.2, hPx_le_Qx, le_rfl⟩
      · rw [Finset.mem_sdiff] at hRs
        have hRQ := hRs.1
        have hRP := hRs.2
        simp only [below, Finset.mem_filter, hmem_F] at hRQ hRP
        have hPR : P.val.1 ≤ R.1 := by
          by_contra hlt'
          push Not at hlt'
          exact hRP ⟨⟨hRQ.1.1, hlt'.le⟩, Or.inl hlt'⟩
        exact ⟨hRQ.1.1, hPR, hRQ.1.2⟩
    by_contra hsmall
    push Not at hsmall
    have hQ_lt : Q.val.1 < P.val.1 + (D : ℤ) := by omega
    have hW_card' : k + 1 ≤ Fintype.card W := by rwa [Fintype.card_coe]
    let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    let f : Fin (k + 1) → IntegralPoints A B := fun i =>
      let w := e (Fin.castLE hW_card' i)
      ⟨w.val, (hW_prop w.val w.2).1⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 : (e (Fin.castLE hW_card' i)).val = (e (Fin.castLE hW_card' j)).val := by
        simpa only [f] using congrArg Subtype.val hij
      have h2 : e (Fin.castLE hW_card' i) = e (Fin.castLE hW_card' j) := Subtype.ext h1
      have h3 : Fin.castLE hW_card' i = Fin.castLE hW_card' j := e.injective h2
      exact Fin.ext (by simpa using congrArg Fin.val h3)
    obtain ⟨i, hi⟩ := hwin P.val.1 f hf_inj
    have hmem_i : (f i).val ∈ W := (e (Fin.castLE hW_card' i)).2
    have hp_i := hW_prop (f i).val hmem_i
    exact hi ⟨hp_i.2.1, lt_of_le_of_lt hp_i.2.2 hQ_lt⟩
  intro P Q hne hcol
  rcases lexLt_trichotomy P.val Q.val (fun h => hne (Subtype.ext h)) with hlt | hgt
  · exact hsep P Q hlt hcol
  · have h := hsep Q P hgt hcol.symm
    rwa [show (Q.val.1 - P.val.1).natAbs = (P.val.1 - Q.val.1).natAbs by
      rw [← Int.natAbs_neg]; congr 1; ring] at h
