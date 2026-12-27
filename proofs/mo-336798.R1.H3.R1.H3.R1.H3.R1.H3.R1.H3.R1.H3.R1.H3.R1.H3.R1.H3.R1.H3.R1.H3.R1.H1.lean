import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

lemma gq_incidence_to_projection
    {n m q : ℕ} (N : Matrix (Fin n) (Fin m) ℤ)
    (hq : 4 ≤ q)
    (hn : n = (q + 1) * (q ^ 3 + 1))
    (_hm : m = (q ^ 2 + 1) * (q ^ 3 + 1))
    (h01 : ∀ p : Fin n, ∀ l : Fin m, N p l = 0 ∨ N p l = 1)
    (hrow : ∀ p : Fin n, ∑ l : Fin m, N p l = (q : ℤ) ^ 2 + 1)
    (hcol : ∀ l : Fin m, ∑ p : Fin n, N p l = (q : ℤ) + 1)
    (hoff : ∀ x y : Fin n, x ≠ y → (N * N.transpose) x y = 0 ∨ (N * N.transpose) x y = 1)
    (hcub : N * N.transpose * N = ((q : ℤ) ^ 2 + (q : ℤ)) • N + Matrix.of (fun _ _ => (1 : ℤ)))
    (hasym : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, (N * N.transpose) (σ x) (σ y) = (N * N.transpose) x y) →
      ∀ x : Fin n, σ x = x) :
    ∃ P : Matrix (Fin n) (Fin n) ℚ,
      4 ≤ q ∧
      n = (q + 1) * (q ^ 3 + 1) ∧
      P.transpose = P ∧
      P * P = P ∧
      (∀ x : Fin n, P x x = (q : ℚ) / ((q : ℚ) + 1) ^ 2) ∧
      (∀ x y : Fin n, x ≠ y →
        P x y = 1 / ((q : ℚ) * ((q : ℚ) + 1) ^ 2) ∨
        P x y = -(1 / ((q : ℚ) + 1) ^ 2)) ∧
      (∀ σ : Equiv.Perm (Fin n),
        (∀ x y : Fin n, (P (σ x) (σ y) < 0) ↔ (P x y < 0)) →
        ∀ x : Fin n, σ x = x) := by
  let M : Matrix (Fin n) (Fin n) ℤ := N * N.transpose
  let J : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun _ _ => (1 : ℚ))
  let Mq : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun x y => (M x y : ℚ))
  let qQ : ℚ := (q : ℚ)
  have hqpos : (0 : ℚ) < qQ := by
    change (0 : ℚ) < (q : ℚ)
    exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℚ) < qQ + 1 := by linarith
  have hqne : qQ ≠ 0 := ne_of_gt hqpos
  have hq1ne : qQ + 1 ≠ 0 := ne_of_gt hq1pos
  have hMdiag : ∀ x : Fin n, M x x = (q : ℤ) ^ 2 + 1 := by
    intro x
    have hmul : M x x = ∑ l : Fin m, N x l * N x l := by
      simp [M, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul]
    have hsq01 : ∀ l : Fin m, N x l * N x l = N x l := by
      intro l
      rcases h01 x l with h | h <;> simp [h]
    simp_rw [hsq01]
    exact hrow x
  have hMsym : ∀ x y : Fin n, M x y = M y x := by
    intro x y
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hMqsym : Mq.transpose = Mq := by
    ext x y
    simp [Mq, Matrix.transpose_apply, hMsym]
  have hJsym : J.transpose = J := by
    ext x y
    simp [J, Matrix.transpose_apply]
  have hMsq_int : ∀ x y : Fin n,
      (M * M) x y = ((q : ℤ) ^ 2 + (q : ℤ)) * M x y + ((q : ℤ) ^ 2 + 1) := by
    intro x y
    have h1 : M * M = ((q : ℤ) ^ 2 + (q : ℤ)) • M +
        (Matrix.of (fun (_ : Fin n) (_ : Fin m) => (1 : ℤ))) * N.transpose := by
      calc M * M = (N * N.transpose * N) * N.transpose := by simp [M, Matrix.mul_assoc]
        _ = (((q : ℤ) ^ 2 + (q : ℤ)) • N + Matrix.of (fun _ _ => (1 : ℤ))) * N.transpose := by rw [hcub]
        _ = ((q : ℤ) ^ 2 + (q : ℤ)) • M +
            (Matrix.of (fun (_ : Fin n) (_ : Fin m) => (1 : ℤ))) * N.transpose := by
          rw [Matrix.add_mul, Matrix.smul_mul]
    rw [h1]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : ((Matrix.of (fun (_ : Fin n) (_ : Fin m) => (1 : ℤ))) * N.transpose) x y =
        (q : ℤ) ^ 2 + 1 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, one_mul]
      exact hrow y
    rw [h2]
  have hMqsq : Mq * Mq = (qQ ^ 2 + qQ) • Mq + (qQ ^ 2 + 1) • J := by
    ext x y
    have hsum : (Mq * Mq) x y = ((M * M) x y : ℚ) := by
      simp only [Matrix.mul_apply, Mq, Matrix.of_apply]
      push_cast
      rfl
    rw [hsum, hMsq_int x y]
    simp [Mq, J, qQ]
  have hMrow : ∀ x : Fin n, ∑ v : Fin n, M x v = ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + 1) := by
    intro x
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin m, ∑ v : Fin n, N x l * N v l = N x l * ((q : ℤ) + 1) := by
      intro l
      rw [← Finset.mul_sum, hcol l]
    simp_rw [hinner]
    rw [← Finset.sum_mul, hrow x, mul_comm]
  have hMqJ : Mq * J = ((qQ + 1) * (qQ ^ 2 + 1)) • J := by
    ext x y
    have hsum : (Mq * J) x y = ((∑ v : Fin n, M x v : ℤ) : ℚ) := by
      simp only [Matrix.mul_apply, Mq, J, Matrix.of_apply, mul_one]
      push_cast
      rfl
    rw [hsum, hMrow x]
    simp [J, qQ]
  have hJMq : J * Mq = ((qQ + 1) * (qQ ^ 2 + 1)) • J := by
    ext x y
    have hsum : (J * Mq) x y = ((∑ v : Fin n, M y v : ℤ) : ℚ) := by
      simp only [Matrix.mul_apply, Mq, J, Matrix.of_apply, one_mul]
      simp_rw [hMsym _ y]
      push_cast
      rfl
    rw [hsum, hMrow y]
    simp [J, qQ]
  have hJJ : J * J = ((qQ + 1) * (qQ ^ 3 + 1)) • J := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hn]
    push_cast [qQ]
    ring
  have hoffM : ∀ x y : Fin n, x ≠ y → M x y = 0 ∨ M x y = 1 := hoff
  let a : ℚ := -(1 / (qQ * (qQ + 1)))
  let b : ℚ := 1 / (qQ * (qQ + 1) ^ 2)
  let P : Matrix (Fin n) (Fin n) ℚ := (1 : Matrix (Fin n) (Fin n) ℚ) + a • Mq + b • J
  refine ⟨P, hq, hn, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, Matrix.transpose_add, Matrix.transpose_smul, hMqsym, hJsym]
  · have hPP : P * P =
        (1 : Matrix (Fin n) (Fin n) ℚ) +
        (2 * a + a * a * (qQ ^ 2 + qQ)) • Mq +
        (2 * b + a * a * (qQ ^ 2 + 1) + 2 * a * b * ((qQ + 1) * (qQ ^ 2 + 1)) +
          b * b * ((qQ + 1) * (qQ ^ 3 + 1))) • J := by
      dsimp only [P]
      calc ((1 : Matrix (Fin n) (Fin n) ℚ) + a • Mq + b • J) * (1 + a • Mq + b • J)
          = 1 + a • Mq + b • J +
            (a • Mq + (a * a) • (Mq * Mq) + (a * b) • (J * Mq)) +
            (b • J + (b * a) • (Mq * J) + (b * b) • (J * J)) := by
              simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
                smul_smul]
        _ = _ := by
              rw [hMqsq, hMqJ, hJMq, hJJ]
              ext x y
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              ring
    rw [hPP]
    ext x y
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have ha : 2 * a + a * a * (qQ ^ 2 + qQ) = a := by
      dsimp only [a]
      field_simp [hqne, hq1ne]
      ring
    have hb : 2 * b + a * a * (qQ ^ 2 + 1) + 2 * a * b * ((qQ + 1) * (qQ ^ 2 + 1)) +
        b * b * ((qQ + 1) * (qQ ^ 3 + 1)) = b := by
      dsimp only [a, b]
      field_simp [hqne, hq1ne]
      ring
    rw [ha, hb]
  · intro x
    simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, hMdiag x]
    dsimp only [a, b]
    push_cast [qQ]
    field_simp [hqne, hq1ne]
    ring
  · intro x y hxy
    rcases hoffM x y hxy with h0 | h1
    · left
      simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
        Matrix.of_apply, smul_eq_mul, h0]
      dsimp only [a, b, qQ]
      push_cast
      ring
    · right
      simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
        Matrix.of_apply, smul_eq_mul, h1]
      dsimp only [a, b, qQ]
      push_cast
      field_simp [hqne, hq1ne]
      ring
  · have hneg : ∀ x y : Fin n, P x y < 0 ↔ x ≠ y ∧ M x y = 1 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        have hpxx : P x x = qQ / (qQ + 1) ^ 2 := by
          simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.of_apply, smul_eq_mul, hMdiag x]
          dsimp only [a, b]
          push_cast [qQ]
          field_simp [hqne, hq1ne]
          ring
        have hpos : (0 : ℚ) < P x x := by
          rw [hpxx]
          exact div_pos hqpos (pow_pos hq1pos 2)
        constructor
        · intro hlt
          linarith
        · intro ⟨hne, _⟩
          exact (hne rfl).elim
      · rcases hoffM x y hxy with h0 | h1
        · have hpxy : P x y = 1 / (qQ * (qQ + 1) ^ 2) := by
            simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
              Matrix.of_apply, smul_eq_mul, h0]
            dsimp only [a, b]
            push_cast
            ring
          have hpos : (0 : ℚ) < P x y := by
            rw [hpxy]
            exact div_pos one_pos (mul_pos hqpos (pow_pos hq1pos 2))
          constructor
          · intro hlt
            linarith
          · intro ⟨_, hm1⟩
            omega
        · have hpxy : P x y = -(1 / (qQ + 1) ^ 2) := by
            simp only [P, Mq, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
              Matrix.of_apply, smul_eq_mul, h1]
            dsimp only [a, b]
            push_cast
            field_simp [hqne, hq1ne]
            ring
          have hlt : P x y < 0 := by
            rw [hpxy]
            exact neg_lt_zero.mpr (div_pos one_pos (pow_pos hq1pos 2))
          exact ⟨fun _ => ⟨hxy, h1⟩, fun _ => hlt⟩
    intro σ hσ
    apply hasym σ
    intro x y
    by_cases hxy : x = y
    · subst hxy
      change M (σ x) (σ x) = M x x
      rw [hMdiag (σ x), hMdiag x]
    · have hne' : σ x ≠ σ y := fun h => hxy (σ.injective h)
      have hiff : M (σ x) (σ y) = 1 ↔ M x y = 1 := by
        have h1 := hσ x y
        rw [hneg (σ x) (σ y), hneg x y] at h1
        exact ⟨fun h => (h1.mp ⟨hne', h⟩).2, fun h => (h1.mpr ⟨hxy, h⟩).2⟩
      change M (σ x) (σ y) = M x y
      rcases hoffM (σ x) (σ y) hne' with h0' | h1' <;> rcases hoffM x y hxy with h0 | h1
      · rw [h0', h0]
      · exfalso
        have := hiff.mpr h1
        omega
      · exfalso
        have := hiff.mp h1'
        omega
      · rw [h1', h1]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n m q N hq hn hm h01 hrow hcol hoff hcub hasym
  exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.gq_incidence_to_projection
    N hq hn hm h01 hrow hcol hoff hcub hasym
