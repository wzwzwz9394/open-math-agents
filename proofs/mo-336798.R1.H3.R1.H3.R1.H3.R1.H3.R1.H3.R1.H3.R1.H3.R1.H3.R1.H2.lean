import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma zmod2_xor (a b : ZMod 2) :
    Bool.xor (decide (a = 1)) (decide (b = 1)) = decide (a + b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_sign_mul (a b : ZMod 2) :
    (if a = 1 then (-1 : ℤ) else 1) * (if b = 1 then (-1 : ℤ) else 1) =
      (if a + b = 1 then (-1 : ℤ) else 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_sign_sq (a : ZMod 2) :
    (if a = 1 then (-1 : ℤ) else 1) * (if a = 1 then (-1 : ℤ) else 1) = 1 := by
  fin_cases a <;> decide

private lemma zmod2_eq_iff (a b : ZMod 2) :
    decide (a = 1) = decide (b = 1) ↔ a = b := by
  fin_cases a <;> fin_cases b <;> simp <;> tauto

private lemma sum_sign_eq {n : ℕ} (f : Fin n → ZMod 2) :
    ∑ v : Fin n, (if f v = 1 then (-1 : ℤ) else 1) =
      (n : ℤ) - 2 * ((Finset.univ.filter fun v : Fin n => f v = 1).card : ℤ) := by
  have hstep : ∀ v : Fin n,
      (if f v = 1 then (-1 : ℤ) else 1) = 1 - 2 * (if f v = 1 then (1 : ℤ) else 0) := by
    intro v; split_ifs <;> ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_boole]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m C hm hn hdiag hsym htri hasym
  let A : Fin n → Fin n → Bool := fun x y => decide (C x y = 1)
  let H : Fin n → Fin n → ℤ := fun x y => if C x y = 1 then -1 else 1
  have hH_sq : ∀ x y : Fin n, H x y * H x y = 1 := fun x y =>
    OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_sq (C x y)
  have hH_sym : ∀ x y : Fin n, H x y = H y x := by
    intro x y; dsimp [H]; rw [hsym x y]
  have hH_diag : ∀ x : Fin n, H x x = 1 := by
    intro x; dsimp [H]; rw [hdiag x]; decide
  have hH_st : ∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x := by
    intro x y z
    have hprod : ∀ v : Fin n,
        H x v * H y v * H z v = (if C x v + C y v + C z v = 1 then (-1 : ℤ) else 1) := by
      intro v
      dsimp [H]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_mul,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_mul]
    have hrhs_prod :
        H x y * H y z * H z x = (if C x y + C y z + C z x = 1 then (-1 : ℤ) else 1) := by
      dsimp [H]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_mul,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_mul]
    simp_rw [hprod]
    rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.sum_sign_eq,
      htri x y z, hn]
    have hmul_assoc : 4 * m * H x y * H y z * H z x = 4 * m * (H x y * H y z * H z x) := by ring
    rw [hmul_assoc, hrhs_prod]
    split_ifs <;> ring
  have hH_row : ∀ x : Fin n, ∑ v : Fin n, H x v = 4 * m := by
    intro x
    have h := hH_st x x x
    have hlhs : ∀ v : Fin n, H x v * H x v * H x v = H x v := by
      intro v; rw [hH_sq x v, one_mul]
    simp_rw [hlhs] at h
    rw [hH_diag x] at h
    simpa using h
  let G : Fin n → Fin n → ℤ := fun x y => ∑ v : Fin n, H x v * H y v
  have hG_diag : ∀ x : Fin n, G x x = (n : ℤ) := by
    intro x
    dsimp [G]
    simp_rw [hH_sq x]
    simp
  have hG_sym : ∀ x y : Fin n, G x y = G y x := by
    intro x y
    dsimp [G]
    refine Finset.sum_congr rfl ?_
    intro v _; ring
  have hGH : ∀ x y z : Fin n, ∑ v : Fin n, G x v * H y v * H z v = (n : ℤ) * H x y * H x z := by
    intro x y z
    have h1 : ∑ u : Fin n, H x u * (∑ v : Fin n, H u v * H y v * H z v) =
        ∑ v : Fin n, G x v * H y v * H z v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro v _
      calc
        ∑ u : Fin n, H x u * (H u v * H y v * H z v)
            = ∑ u : Fin n, (H x u * H v u) * (H y v * H z v) := by
                refine Finset.sum_congr rfl ?_
                intro u _; rw [hH_sym u v]; ring
        _ = (∑ u : Fin n, H x u * H v u) * (H y v * H z v) := by rw [← Finset.sum_mul]
        _ = G x v * H y v * H z v := by dsimp [G]; ring
    have h2 : ∑ u : Fin n, H x u * (∑ v : Fin n, H u v * H y v * H z v) =
        (n : ℤ) * H x y * H x z := by
      simp_rw [hH_st]
      calc
        ∑ u : Fin n, H x u * (4 * m * H u y * H y z * H z u)
            = ∑ u : Fin n, (4 * m * H y z) * (H x u * H y u * H z u) := by
                refine Finset.sum_congr rfl ?_
                intro u _; rw [hH_sym u y]; ring
        _ = (4 * m * H y z) * ∑ u : Fin n, H x u * H y u * H z u := by rw [← Finset.mul_sum]
        _ = (4 * m * H y z) * (4 * m * H x y * H y z * H z x) := by rw [hH_st x y z]
        _ = (16 * m ^ 2) * (H y z * H y z) * H x y * H z x := by ring
        _ = (n : ℤ) * H x y * H x z := by rw [← hn, hH_sq y z, hH_sym z x]; ring
    exact h1.symm.trans h2
  have hH3 : ∀ x y : Fin n, ∑ v : Fin n, G x v * H y v = (n : ℤ) * H x y := by
    intro x y
    have hsum : ∑ z : Fin n, ∑ v : Fin n, G x v * H y v * H z v =
        ∑ z : Fin n, (n : ℤ) * H x y * H x z := by
      refine Finset.sum_congr rfl ?_
      intro z _; exact hGH x y z
    have hlhs : ∑ z : Fin n, ∑ v : Fin n, G x v * H y v * H z v =
        (4 * m) * ∑ v : Fin n, G x v * H y v := by
      rw [Finset.sum_comm]
      calc
        ∑ v : Fin n, ∑ z : Fin n, G x v * H y v * H z v
            = ∑ v : Fin n, (G x v * H y v) * ∑ z : Fin n, H v z := by
                refine Finset.sum_congr rfl ?_
                intro v _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro z _; rw [hH_sym z v]
        _ = ∑ v : Fin n, (G x v * H y v) * (4 * m) := by
              refine Finset.sum_congr rfl ?_
              intro v _; rw [hH_row v]
        _ = (4 * m) * ∑ v : Fin n, G x v * H y v := by rw [← Finset.sum_mul, mul_comm]
    have hrhs : ∑ z : Fin n, (n : ℤ) * H x y * H x z = (4 * m) * ((n : ℤ) * H x y) := by
      rw [← Finset.mul_sum, hH_row x, mul_comm]
    rw [hlhs, hrhs] at hsum
    exact mul_left_cancel₀ (by omega : (4 : ℤ) * m ≠ 0) hsum
  have hG_sq_sum : ∑ x : Fin n, ∑ y : Fin n, G x y ^ 2 = (n : ℤ) ^ 3 := by
    calc
      ∑ x : Fin n, ∑ y : Fin n, G x y ^ 2
          = ∑ x : Fin n, ∑ y : Fin n, G x y * ∑ v : Fin n, H x v * H y v := by
              refine Finset.sum_congr rfl ?_
              intro x _
              refine Finset.sum_congr rfl ?_
              intro y _; dsimp [G]; ring
      _ = ∑ x : Fin n, ∑ v : Fin n, H x v * ∑ y : Fin n, G x y * H v y := by
            refine Finset.sum_congr rfl ?_
            intro x _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro v _
            refine Finset.sum_congr rfl ?_
            intro y _; rw [hH_sym y v]; ring
      _ = ∑ x : Fin n, ∑ v : Fin n, H x v * ((n : ℤ) * H x v) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            refine Finset.sum_congr rfl ?_
            intro v _; rw [hH3 x v]
      _ = ∑ x : Fin n, ∑ v : Fin n, (n : ℤ) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            refine Finset.sum_congr rfl ?_
            intro v _
            have h1 : H x v * ((n : ℤ) * H x v) = (n : ℤ) * (H x v * H x v) := by ring
            rw [h1, hH_sq x v, mul_one]
      _ = (n : ℤ) ^ 3 := by simp [pow_three]
  have h_sos : ∑ x : Fin n, ∑ y : Fin n, (G x y - if x = y then (n : ℤ) else 0) ^ 2 = 0 := by
    have hexp : ∀ x y : Fin n,
        (G x y - if x = y then (n : ℤ) else 0) ^ 2 =
          G x y ^ 2 - (if x = y then 2 * (n : ℤ) * G x y else 0) +
            (if x = y then (n : ℤ) ^ 2 else 0) := by
      intro x y
      by_cases hxy : x = y
      · simp [hxy]; ring
      · simp [hxy]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hG_sq_sum]
    have hmid : ∑ x : Fin n, ∑ y : Fin n, (if x = y then 2 * (n : ℤ) * G x y else 0) =
        2 * (n : ℤ) ^ 3 := by
      have hinner : ∀ x : Fin n,
          ∑ y : Fin n, (if x = y then 2 * (n : ℤ) * G x y else 0) = 2 * (n : ℤ) ^ 2 := by
        intro x
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ x), hG_diag x]
        ring
      simp_rw [hinner]
      simp [pow_three, pow_two]
      ring
    have htail : ∑ x : Fin n, ∑ y : Fin n, (if x = y then (n : ℤ) ^ 2 else 0) = (n : ℤ) ^ 3 := by
      have hinner : ∀ x : Fin n,
          ∑ y : Fin n, (if x = y then (n : ℤ) ^ 2 else 0) = (n : ℤ) ^ 2 := by
        intro x
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
      simp_rw [hinner]
      simp [pow_three, pow_two]
    rw [hmid, htail]
    ring
  have hG_orth : ∀ x y : Fin n, x ≠ y → G x y = 0 := by
    intro x y hne
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg (fun b _ => sq_nonneg _))).mp h_sos x (Finset.mem_univ x)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      sq_nonneg _)).mp houter y (Finset.mem_univ y)
    have hsub : G x y - (if x = y then (n : ℤ) else 0) = 0 := sq_eq_zero_iff.mp hinner
    simp [hne] at hsub
    exact hsub
  refine ⟨A, hm, hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [A]; rw [hdiag x]; decide
  · intro x y; dsimp [A]; rw [hsym x y]
  · intro x y hne
    have h0 := hG_orth x y hne
    have hG_eq : G x y =
        (n : ℤ) - 2 * ((Finset.univ.filter fun v : Fin n => C x v + C y v = 1).card : ℤ) := by
      dsimp [G]
      have hmul : ∀ v : Fin n,
          H x v * H y v = (if C x v + C y v = 1 then (-1 : ℤ) else 1) := by
        intro v; dsimp [H]
        exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_sign_mul
          (C x v) (C y v)
      simp_rw [hmul]
      exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.sum_sign_eq
        (fun v => C x v + C y v)
    have hfilt : (Finset.univ.filter fun v : Fin n => Bool.xor (A x v) (A y v) = true) =
        (Finset.univ.filter fun v : Fin n => C x v + C y v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_xor]
      simp
    rw [hfilt]
    linarith
  · intro x y z
    have hfilt : (Finset.univ.filter fun v : Fin n =>
          Bool.xor (Bool.xor (A x v) (A y v)) (A z v) = true) =
        (Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_xor,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_xor]
      simp
    have hcond : Bool.xor (Bool.xor (A x y) (A y z)) (A z x) =
        decide (C x y + C y z + C z x = 1) := by
      dsimp [A]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_xor,
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_xor]
    rw [hfilt, hcond, htri x y z]
    by_cases h1 : C x y + C y z + C z x = 1 <;> simp [h1]
  · intro σ hσ
    apply hasym σ
    intro x y
    exact (OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.zmod2_eq_iff
      (C (σ x) (σ y)) (C x y)).mp (hσ x y)
