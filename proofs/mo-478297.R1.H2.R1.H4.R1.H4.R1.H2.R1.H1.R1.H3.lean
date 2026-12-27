import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

private lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

private def Acts (X : Matrix ι ι (L →L[ℂ] L)) (Q : Vectors ι L →L[ℂ] Vectors ι L) : Prop :=
  ∀ w i, Q w i = ∑ j, X i j (w j)

variable [CompleteSpace L]

private def rowCut (p q : Bool) : Vectors (Rows n) L →L[ℂ] Vectors (Fin n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      PiLp.proj 2 (fun _ : Rows n => L) (p, q, some i))

private lemma rowCut_apply (p q : Bool) (v : Vectors (Rows n) L) (i : Fin n) :
    rowCut p q v i = v (p, q, some i) := rfl

private def rowPut (p q : Bool) : Vectors (Fin n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ⟨b, c, j⟩ =>
      if b = p ∧ c = q then j.elim 0 (PiLp.proj 2 (fun _ : Fin n => L)) else 0)

private lemma rowPut_apply (p q b c : Bool) (j : Option (Fin n)) (v : Vectors (Fin n) L) :
    rowPut p q v (b, c, j) =
      if b = p ∧ c = q then j.elim 0 (fun i => v i) else 0 := by
  change ((if b = p ∧ c = q then j.elim 0 (PiLp.proj 2 (fun _ : Fin n => L)) else 0) :
    Vectors (Fin n) L →L[ℂ] L) v = _
  rcases j with _ | i <;> by_cases h : b = p ∧ c = q <;> simp [h]

private lemma rowPut_inner (p q : Bool) (v : Vectors (Fin n) L) (w : Vectors (Rows n) L) :
    ⟪rowPut p q v, w⟫_ℂ = ⟪v, rowCut p q w⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_option, rowPut_apply,
    Option.elim, rowCut_apply]
  cases p <;> cases q <;> simp [Fintype.sum_bool]

private lemma rowPut_norm (p q : Bool) (v : Vectors (Fin n) L) : ‖rowPut p q v‖ = ‖v‖ := by
  have he : rowCut p q (rowPut p q v) = v := by
    ext i
    simp [rowCut_apply, rowPut_apply]
  have hh := rowPut_inner p q v (rowPut p q v)
  rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
  have hrs : ‖rowPut p q v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hh
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hrs.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hrs.ge)

private lemma rowPut_adjoint (p q : Bool) :
    (rowPut p q : Vectors (Fin n) L →L[ℂ] Vectors (Rows n) L).adjoint = rowCut p q := by
  symm
  apply (eq_adjoint_iff _ _).2
  intro x y
  calc
    _ = star (⟪y, rowCut p q x⟫_ℂ) := (inner_conj_symm _ _).symm
    _ = star (⟪rowPut p q y, x⟫_ℂ) := congrArg star (rowPut_inner p q y x).symm
    _ = _ := inner_conj_symm _ _

private lemma rowCut_total (v : Vectors (Rows n) L) :
    (∑ p : Bool, ∑ q : Bool, ‖rowCut p q v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, rowCut_apply, Fintype.sum_prod_type, Fintype.sum_option]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  exact le_add_of_nonneg_left (sq_nonneg _)

private def rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Rows n => PiLp.proj 2 (fun _ : Rows n => L) (!i.1, i.2))

private lemma rowFlip_apply (v : Vectors (Rows n) L) (i : Rows n) :
    rowFlip v i = v (!i.1, i.2) := rfl

private def rowSign (b : Bool) : ℂ := if b then -1 else 1

private def rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Rows n =>
      rowSign i.1 • PiLp.proj 2 (fun _ : Rows n => L) i)

private lemma rowGrading_apply (v : Vectors (Rows n) L) (i : Rows n) :
    rowGrading v i = rowSign i.1 • v i := rfl

private lemma rowCut_rowPut (p q r s : Bool) (x : Vectors (Fin n) L) :
    rowCut p q (rowPut r s x) = if p = r ∧ q = s then x else 0 := by
  ext i
  by_cases h : p = r ∧ q = s <;> simp [rowCut_apply, rowPut_apply, h]

private lemma rowCut_lift (p q : Bool) (T : L →L[ℂ] L) (x : Vectors (Rows n) L) :
    rowCut p q (liftCLM T x) = liftCLM T (rowCut p q x) := by
  ext i
  rfl

private lemma lift_rowPut (p q : Bool) (T : L →L[ℂ] L) (x : Vectors (Fin n) L) :
    liftCLM T (rowPut p q x) = rowPut p q (liftCLM T x) := by
  ext ⟨b, c, j⟩
  rcases j with _ | i <;> by_cases h : b = p ∧ c = q <;> simp [lift_apply, rowPut_apply, h]

private def upperBlock (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  ∑ p : Bool, (rowPut p false).comp (Q.comp (rowCut p true))

private def hermitianBlock (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  upperBlock Q + star (upperBlock Q)

private lemma upperBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    upperBlock Q v (b, c, i) =
      if c then 0 else i.elim 0 (fun j => Q (rowCut b true v) j) := by
  cases b <;> cases c <;> cases i <;>
    simp [upperBlock, Fintype.sum_bool, rowPut_apply, add_apply, comp_apply, PiLp.add_apply]

private lemma lowerBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    (star (upperBlock Q)) v (b, c, i) =
      if c then i.elim 0 (fun j => Q.adjoint (rowCut b false v) j) else 0 := by
  have hid : star (upperBlock Q) =
      ∑ p : Bool, (rowPut p true).comp (Q.adjoint.comp (rowCut p false)) := by
    rw [upperBlock, star_eq_adjoint, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hcut : (rowCut p true : Vectors (Rows n) L →L[ℂ] Vectors (Fin n) L).adjoint =
        rowPut p true := by rw [← rowPut_adjoint, adjoint_adjoint]
    rw [adjoint_comp, adjoint_comp, rowPut_adjoint, hcut, comp_assoc]
  rw [hid]
  cases b <;> cases c <;> cases i <;>
    simp [Fintype.sum_bool, rowPut_apply, add_apply, comp_apply, PiLp.add_apply]

private lemma hermitianBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    hermitianBlock Q v (b, c, i) =
      if c then i.elim 0 (fun j => Q.adjoint (rowCut b false v) j)
      else i.elim 0 (fun j => Q (rowCut b true v) j) := by
  cases c <;> simp [hermitianBlock, add_apply, PiLp.add_apply, upperBlock_apply, lowerBlock_apply]

private lemma upperBlock_mem
    (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hP : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
      A ∈ P ↔ ∃ C : Matrix (Rows n) (Rows n) (L →L[ℂ] L), (∀ i j, C i j ∈ N) ∧ Acts C A)
    (X : Matrix (Fin n) (Fin n) (L →L[ℂ] L))
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) (hX : ∀ i j, X i j ∈ N) (hQ : Acts X Q) :
    upperBlock Q ∈ P := by
  have hqa : ∀ w i, Q w i = ∑ j, X i j (w j) := hQ
  let C : Matrix (Rows n) (Rows n) (L →L[ℂ] L) :=
    fun ⟨b, c, i⟩ ⟨p, q, j⟩ =>
      if p = b ∧ c = false ∧ q = true then
        i.elim 0 (fun r => j.elim 0 (fun s => X r s)) else 0
  refine (hP _).mpr ⟨C, ?_, ?_⟩
  · rintro ⟨b,c,i⟩ ⟨p,q,j⟩
    dsimp only [C]
    split_ifs <;> cases i <;> cases j <;> simp [hX, N.zero_mem]
  · rintro v ⟨b,c,i⟩
    rw [upperBlock_apply]
    cases b <;> cases c <;> cases i <;>
      simp [C, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, hqa, rowCut_apply]

private lemma hermitianBlock_bound (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    ‖hermitianBlock Q‖ ≤ ‖Q‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro w
  have hsum : ‖hermitianBlock Q w‖ ^ 2 =
      ∑ p : Bool, (‖Q (rowCut p true w)‖ ^ 2 + ‖Q.adjoint (rowCut p false w)‖ ^ 2) := by
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
      hermitianBlock_apply]
    abel
  have hle : ∀ p : Bool,
      ‖Q (rowCut p true w)‖ ^ 2 + ‖Q.adjoint (rowCut p false w)‖ ^ 2 ≤
        ‖Q‖ ^ 2 * (∑ q : Bool, ‖rowCut p q w‖ ^ 2) := by
    intro p
    rw [Fintype.sum_bool, mul_add, ← mul_pow, ← mul_pow]
    apply add_le_add
    · gcongr
      exact Q.le_opNorm _
    · gcongr
      simpa only [LinearIsometryEquiv.norm_map] using Q.adjoint.le_opNorm (rowCut p false w)
  have hsq : ‖hermitianBlock Q w‖ ^ 2 ≤ (‖Q‖ * ‖w‖) ^ 2 := by
    rw [hsum, mul_pow]
    refine (Finset.sum_le_sum (fun p _ => hle p)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rowCut_total w) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma rowGrading_square :
    (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowGrading = 1 := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, rowGrading_apply, rowSign]

private lemma rowFlip_square :
    (rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowFlip = 1 := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, rowFlip_apply]

private lemma rowGrading_star :
    star (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) = rowGrading := by
  rw [eq_comm, star_eq_adjoint, eq_adjoint_iff]
  intro w z
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, rowGrading_apply,
    rowSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul, inner_neg_left, inner_neg_right]

private lemma rowFlip_star :
    star (rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) = rowFlip := by
  rw [eq_comm, star_eq_adjoint, eq_adjoint_iff]
  intro w z
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, rowFlip_apply]
  exact add_comm _ _

private lemma rowGrading_anticommutes :
    (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowFlip =
      -(rowFlip * rowGrading) := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, neg_apply, rowGrading_apply, rowFlip_apply, rowSign]

private lemma hermitianBlock_commutes_flip
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) : Commute (hermitianBlock Q) rowFlip := by
  show hermitianBlock Q * rowFlip = rowFlip * hermitianBlock Q
  ext w ⟨p,q,i⟩
  have hc : ∀ b c, rowCut b c (rowFlip w) = rowCut (!b) c w := by
    intro b c
    ext j
    rfl
  cases q <;> cases i <;> simp [ContinuousLinearMap.mul_def, comp_apply, hermitianBlock_apply, rowFlip_apply, hc]

private lemma hermitianBlock_commutes_grading
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) : Commute (hermitianBlock Q) rowGrading := by
  show hermitianBlock Q * rowGrading = rowGrading * hermitianBlock Q
  ext w ⟨p,q,i⟩
  have hc : ∀ b c, rowCut b c (rowGrading w) = rowSign b • rowCut b c w := by
    intro b c
    ext j
    rfl
  cases q <;> cases i <;>
    simp [ContinuousLinearMap.mul_def, comp_apply, hermitianBlock_apply, rowGrading_apply, hc, map_smul, PiLp.smul_apply]

private lemma rowGrading_mem
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L, A ∈ U ↔
      ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j) : rowGrading ∈ U := by
  classical
  refine (hU _).mpr ⟨fun i j => if i = j then rowSign i.1 else 0, ?_⟩
  intro w i
  rw [rowGrading_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h, Ne.symm h]
  · simp

private lemma rowFlip_mem
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L, A ∈ U ↔
      ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j) : rowFlip ∈ U := by
  classical
  refine (hU _).mpr ⟨fun i j => if j = (!i.1, i.2) then 1 else 0, ?_⟩
  intro w i
  rw [rowFlip_apply, Finset.sum_eq_single (!i.1, i.2)]
  · simp
  · intro j _ h
    simp [h]
  · simp

end

open OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro L _ _ _ N n P U Ω e hmodel T X Q hX hQ w z
  obtain ⟨_, _, hU, hP, _, _⟩ := hmodel
  let v : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := rowGrading
  let u : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := rowFlip
  let A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := hermitianBlock Q
  let r : ℂ := (‖Q‖ : ℂ)
  let a := r⁻¹ • A
  let ξ := r • rowPut false true w
  let η := rowPut false false z
  have hA : A ∈ P := by
    have h := upperBlock_mem N P hP X Q hX hQ
    exact P.add_mem h (P.star_mem' h)
  have hAs : star A = A := (IsSelfAdjoint.add_star_self (upperBlock Q)).star_eq
  have hr : ‖r‖ = ‖Q‖ := Complex.norm_of_nonneg (norm_nonneg Q)
  refine ⟨a, v, u, ξ, η, P.smul_mem hA _, ?_, ?_,
    rowGrading_mem U hU, rowFlip_mem U hU, rowGrading_star, rowFlip_star,
    rowGrading_square, rowFlip_square, rowGrading_anticommutes,
    ?_, ?_, ?_, ?_, ?_, (rowPut_norm false false z).le, ?_⟩
  · simp [a, r, star_smul, hAs]
  · rw [show a = r⁻¹ • A from rfl, norm_smul, norm_inv, hr]
    by_cases hzero : ‖Q‖ = 0
    · simp [hzero]
    · exact (mul_le_mul_of_nonneg_left (hermitianBlock_bound Q) (by positivity)).trans
        (le_of_eq (inv_mul_cancel₀ hzero))
  · exact (hermitianBlock_commutes_grading Q).smul_left _
  · exact (hermitianBlock_commutes_flip Q).smul_left _
  · ext ⟨b,c,i⟩
    cases b <;> simp [v, ξ, rowGrading_apply, rowSign, rowPut_apply, PiLp.smul_apply]
  · ext ⟨b,c,i⟩
    cases b <;> simp [v, η, rowGrading_apply, rowSign, rowPut_apply]
  · change ‖r • rowPut false true w‖ ≤ _
    rw [norm_smul, hr, rowPut_norm]
  · by_cases hzero : r = 0
    · have hq : Q = 0 := norm_eq_zero.mp (by rw [← hr, hzero, norm_zero])
      simp [ξ, hzero, hq]
    have hc : liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T =
        r⁻¹ • (liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) := by
      dsimp only [a]
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    have hcut : ∀ x : Vectors (Fin n) L,
        rowCut false false (A (rowPut false true x)) = Q x := by
      intro x
      ext i
      simp [A, rowCut_apply, hermitianBlock_apply, rowCut_rowPut]
    have htest : ∀ x : Vectors (Fin n) L,
        rowCut false false ((liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) (rowPut false true x)) =
          (liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) x := by
      intro x
      simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, map_sub, rowCut_lift, lift_rowPut, hcut]
    change ⟪(liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T) ξ, η⟫_ℂ =
      ⟪(liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) w, z⟫_ℂ
    rw [hc]
    change ⟪r⁻¹ • ((liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) (r • rowPut false true w)),
      rowPut false false z⟫_ℂ = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hzero, one_smul,
      ← adjoint_inner_left, rowPut_adjoint, htest]
