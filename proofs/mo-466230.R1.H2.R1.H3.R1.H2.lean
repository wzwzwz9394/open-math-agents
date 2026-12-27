import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H2

open Finset Real Complex

lemma Q_bounds (N : ℕ) (hN : 30004 ≤ N) :
    1 ≤ ⌊Real.log N ^ 2⌋₊ ∧ ⌊Real.log N ^ 2⌋₊ < N + 1 := by
  have h : (30004 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have h2 := (Real.pow_div_factorial_le_exp (hx := zero_le_one.trans h1) (n := 4)).trans_eq
    (Real.exp_log (by linarith))
  norm_num at h2
  exact ⟨(Nat.one_le_floor_iff _).2 (one_le_pow₀ h1),
    (Nat.floor_lt (by positivity)).2 (by push_cast; nlinarith)⟩

lemma parseval (N b q : ℕ) :
    ∑ a ∈ range (N + 1), Complex.normSq (∑ n ∈ range (N + 1),
      Complex.exp (2 * π * I * (a / (N + 1 : ℕ) - b / q) * n)) = ((N + 1 : ℕ) : ℝ) ^ 2 := by
  have h : ∀ a m n : ℕ, Complex.exp (2 * π * I * (a / (N + 1 : ℕ) - b / q) * m) *
      starRingEnd ℂ (Complex.exp (2 * π * I * (a / (N + 1 : ℕ) - b / q) * n)) =
      Complex.exp (-2 * π * I * (b / q) * ((m : ℤ) - n : ℤ)) *
        Complex.exp (2 * π * I * a * ((m : ℤ) - n : ℤ) / (N + 1 : ℕ)) := fun a m n => by
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_sub, map_div₀, map_ofNat, map_natCast, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, h]
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_card_nsmul (b := ((N + 1 : ℕ) : ℂ)) fun m hm => ?_).trans (by simp; ring)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem m hm]
  · simp
  · intro n hn hnm
    rw [Finset.mem_range] at hm hn
    rw [← Finset.mul_sum, R_mo_466230_R1_H2_R1.geom_root_orthog N _ (by omega) (by omega),
      if_neg (by omega), mul_zero]

lemma dz (N a b : ℕ) (ha : a < N + 1) (h0 : a ≠ 0) :
    ∑ n ∈ range (N + 1), Complex.exp (2 * π * I * (a / (N + 1 : ℕ) - b / (1 : ℕ)) * n) = 0 := by
  refine (Finset.sum_congr rfl fun n _ => ?_).trans
    ((R_mo_466230_R1_H2_R1.geom_root_orthog N a (by omega) (by omega)).trans (if_neg (by omega)))
  rw [show 2 * π * I * (a / (N + 1 : ℕ) - b / (1 : ℕ)) * n =
      2 * π * I * n * (a : ℤ) / (N + 1 : ℕ) + (-(b * n : ℕ) : ℤ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H2

open scoped Classical in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1.H2 := by
  open Finset Real Complex in
  intro N hN Q C2 phi2 c2 coef V Tmod
  obtain ⟨hQ1, hQlt⟩ : 1 ≤ Q ∧ Q < N + 1 := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.Q_bounds N hN
  have h1 : (1 : ℕ) ∉ Icc 2 Q := by simp
  rw [(show Icc 1 Q = insert 1 (Icc 2 Q) by
      ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega),
    Finset.sum_insert h1, Finset.sum_insert h1, mul_add, add_assoc]
  congr 1
  · rw [show (Icc 0 1).filter (fun b => Nat.Coprime b 1) = {0, 1} by decide,
      show (range 1).filter (fun b => Nat.Coprime b 1) = {0} by decide,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton,
      Finset.sum_eq_single_of_mem 0 (by simp), Finset.sum_eq_zero, add_zero]
    · simp only [Tmod, show V 1 0 0 = ((N + 1 : ℕ) : ℂ) by simp [V], Complex.normSq_natCast]
      field_simp
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range, abs_le] at ha
      simp [Tmod, show V 1 1 a = 0 from
        OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.dz N a 1 ha.1 (by omega)]
    · intro a ha h0
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      simp [Tmod, show V 1 0 a = 0 from OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.dz N a 0 ha.1 h0]
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.Ico_insert_right q.zero_le, Finset.filter_insert,
      if_neg (by simp at hq; rw [Nat.coprime_self]; omega), ← Finset.range_eq_Ico,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
    simp only [Tmod]
    rw [← Finset.mul_sum, OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.parseval N b q]
    field_simp
