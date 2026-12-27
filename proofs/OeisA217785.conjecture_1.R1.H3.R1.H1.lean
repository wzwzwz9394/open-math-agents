import OMAReductions.R_OeisA217785_conjecture_1_R1_H3_R1

/-!
# Signed evaluation of an integral factor
We evaluate both factors together. Coprimality assigns each prime power
in the result to one factor. Homotopy of the scale fixes the signs.
-/

-- Credit: @huynd2210
-- Source: the parent reduction, for the leading-coefficient Bezout identity
-- and the reduction of the scaled evaluation modulo a leading factor.

open Polynomial OeisA217785
open OMA.R_OeisA217785_conjecture_1_R1

namespace FactorValue

private theorem weighted (m : ℕ) (x y : ℤ) :
    (x - y)^2 * (∑ i ∈ Finset.range (m+1), ((i:ℤ)+1) * y^(m-i) * x^i) =
      y^(m+2) - ((m:ℤ)+2) * y * x^(m+1) + ((m:ℤ)+1) * x^(m+2) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have lower : (∑ i ∈ Finset.range (m+1), ((i:ℤ)+1) * y^(m+1-i) * x^i) =
        y * ∑ i ∈ Finset.range (m+1), ((i:ℤ)+1) * y^(m-i) * x^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show m+1-i = m-i+1 by omega, pow_succ]
      ring
    rw [lower, mul_add, mul_left_comm _ y, ih]
    simp only [Nat.sub_self, pow_zero, Nat.cast_succ]
    ring

private theorem product (n : ℕ) :
    eval ((n : ℤ)+2) ((polyS n).scaleRoots ((n:ℤ)+1)) = ((n:ℤ)+1)^(n+2) := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, natDegree_polyS]
  have h := weighted n ((n:ℤ)+2) ((n:ℤ)+1)
  rw [show (n:ℤ)+2-((n:ℤ)+1) = 1 by ring, one_pow, one_mul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [coeff_scaleRoots, natDegree_polyS, coeff_polyS, if_pos (by omega)]
  · rw [show ((n:ℤ)+2)^(n+2) = ((n:ℤ)+2)^(n+1)*((n:ℤ)+2) by rw [pow_succ _ (n+1)]]
    ring

private theorem residue (A : ℤ[X]) (N : ℤ) (b : ℕ) (h : (N : ZMod b) = 0) :
    ((eval (N + 1) (A.scaleRoots N) : ℤ) : ZMod b) = (A.leadingCoeff : ZMod b) := by
  rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, Int.cast_add]
  have low : ((∑ i ∈ Finset.range A.natDegree,
      (A.scaleRoots N).coeff i * (N + 1) ^ i : ℤ) : ZMod b) = 0 := by
    rw [Int.cast_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [coeff_scaleRoots, h, zero_pow (show A.natDegree - i ≠ 0 by omega)]
  rw [low]
  simp [coeff_scaleRoots, h]

private theorem coprime_value (n : ℕ) (A : ℤ[X]) (b : ℕ)
    (hc : A.leadingCoeff.natAbs.Coprime b) (hb : b ∣ n+1) :
    (eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1))).natAbs.Coprime b := by
  have h0 : (((n : ℤ) + 1 : ℤ) : ZMod b) = 0 := by
    rw [show (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) by simp, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact hb
  have hr := residue A _ b h0
  rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring] at hr
  have aux (z : ℤ) : IsUnit (z : ZMod b) ↔ z.natAbs.Coprime b := by
    rw [← ZMod.isUnit_iff_coprime]
    rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with h | h <;>
      rw [h] <;> simp
  rw [← aux, hr, aux]
  exact hc

private theorem abs_value {a b x y m : ℕ} (h : x*y = (a*b)^m)
    (hx : x.Coprime b) (hy : y.Coprime a) : x = a^m := by
  rw [mul_pow] at h
  apply Nat.dvd_antisymm
  · exact (hx.pow_right m).dvd_of_dvd_mul_right (by rw [← h]; exact dvd_mul_right _ _)
  · exact (hy.symm.pow_left m).dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)

private noncomputable def V (n : ℕ) (A : ℤ[X]) (t : ℝ) : ℝ :=
  eval ((n:ℝ)+2) ((A.map (Int.castRingHom ℝ)).scaleRoots t)

private theorem V_sum (n : ℕ) (A : ℤ[X]) (t : ℝ) :
    V n A t = ∑ i ∈ Finset.range (A.natDegree+1),
      (A.coeff i : ℝ) * t^(A.natDegree-i) * ((n:ℝ)+2)^i := by
  unfold V
  have hi : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have he : (A.map (Int.castRingHom ℝ)).natDegree = A.natDegree := natDegree_map_eq_of_injective hi A
  rw [eval_eq_sum_range, natDegree_scaleRoots, he]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_scaleRoots, he, coeff_map]
  rfl

private theorem V_zero (n : ℕ) (A : ℤ[X]) :
    V n A 0 = (A.leadingCoeff : ℝ) * ((n:ℝ)+2)^A.natDegree := by
  rw [V_sum, Finset.sum_range_succ]
  have low : (∑ i ∈ Finset.range A.natDegree, (A.coeff i : ℝ) *
      (0:ℝ)^(A.natDegree-i) * ((n:ℝ)+2)^i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [zero_pow (show A.natDegree-i ≠ 0 by omega)]
  simp [low]

private theorem V_end (n : ℕ) (A : ℤ[X]) :
    V n A ((n:ℝ)+1) = ((eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) : ℤ) : ℝ) := by
  rw [V_sum, eval_eq_sum_range, natDegree_scaleRoots, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [coeff_scaleRoots]

private theorem sign_value (n : ℕ) (A B : ℤ[X]) (he : A * B = polyS n) :
    0 < A.leadingCoeff * eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) := by
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < V n (polyS n) t := by
    rw [V_sum, natDegree_polyS]
    apply Finset.sum_pos'
    · intro i hi
      have := Finset.mem_range.mp hi
      rw [coeff_polyS, if_pos (by omega)]
      positivity
    · refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
      rw [coeff_polyS, if_pos le_rfl, Nat.sub_self, pow_zero]
      positivity
  have nonzero (t : ℝ) (ht : 0 ≤ t) : V n A t ≠ 0 := by
    intro h
    have H := pos t ht
    rw [← he] at H
    unfold V at h H
    have hn : (A.map (Int.castRingHom ℝ)).leadingCoeff *
        (B.map (Int.castRingHom ℝ)).leadingCoeff ≠ 0 := by
      rw [← leadingCoeff_mul, ← Polynomial.map_mul, he]
      intro hzero
      have hz := leadingCoeff_eq_zero.mp hzero
      have := pos t ht
      unfold V at this
      simp [hz] at this
    rw [Polynomial.map_mul, mul_scaleRoots' _ _ _ hn, eval_mul, h, zero_mul] at H
    exact (lt_irrefl _ H)
  have hc : Continuous (V n A) := by
    rw [funext (V_sum n A)]
    fun_prop
  have hs : 0 < V n A 0 * V n A ((n:ℝ)+1) := by
    have h0 := nonzero 0 le_rfl
    have h1 := nonzero ((n:ℝ)+1) (by positivity)
    have le : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    rcases lt_or_gt_of_ne h0 with h | h <;> rcases lt_or_gt_of_ne h1 with j | j
    · exact mul_pos_of_neg_of_neg h j
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc le hc.continuousOn ⟨h.le,j.le⟩
      exact (nonzero x hx.1 hz).elim
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' le hc.continuousOn ⟨j.le,h.le⟩
      exact (nonzero x hx.1 hz).elim
    · exact mul_pos h j
  rw [V_zero, V_end, mul_right_comm] at hs
  have h := pos_of_mul_pos_left hs (by positivity)
  exact_mod_cast h

private theorem recover (x a : ℤ) (n : ℕ)
    (h : x.natAbs = a.natAbs^(n+2)) (hs : 0 < a*x) :
    x = a * (a.natAbs : ℤ)^(n+1) := by
  have hh : |x| = |a| * (a.natAbs : ℤ)^(n+1) := by
    have hu := congrArg (fun m : ℕ => (m : ℤ)) h
    rw [pow_succ a.natAbs (n+1)] at hu
    simp only [Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs] at hu ⊢
    exact hu.trans (mul_comm _ _)
  rcases mul_pos_iff.mp hs with ⟨ha,hx⟩ | ⟨ha,hx⟩
  · rwa [abs_of_pos ha, abs_of_pos hx] at hh
  · rw [abs_of_neg ha, abs_of_neg hx, neg_mul] at hh
    exact neg_inj.mp hh

end FactorValue

open FactorValue

theorem OMA.solution : OMA.R_OeisA217785_conjecture_1_R1_H3_R1.H1 := by
  intro n hn A hA
  obtain ⟨B,hB⟩ := hA
  have he := hB.symm
  have hl : A.leadingCoeff * B.leadingCoeff = ((n + 1 : ℕ) : ℤ) := by
    rw [← leadingCoeff_mul, he, leadingCoeff, natDegree_polyS, coeff_polyS, if_pos le_rfl]
    simp
  have hab : A.leadingCoeff.natAbs * B.leadingCoeff.natAbs = n+1 := by
    rw [← Int.natAbs_mul, hl, Int.natAbs_natCast]
  have hc : A.leadingCoeff.natAbs.Coprime B.leadingCoeff.natAbs := by
    apply Int.isCoprime_iff_nat_coprime.mp
    have hnext : (polyS n).nextCoeff = (n : ℤ) := by
      rw [nextCoeff_of_natDegree_pos (by rw [natDegree_polyS]; omega : 0 < (polyS n).natDegree),
        natDegree_polyS, coeff_polyS, if_pos (Nat.sub_le n 1)]
      omega
    have hsum := congrArg (fun f : ℤ[X] => f.reverse.coeff 1) he
    simp only [reverse_mul_of_domain, mul_coeff_one, coeff_zero_reverse, coeff_one_reverse,
      hnext] at hsum
    refine ⟨B.leadingCoeff - B.nextCoeff, -A.nextCoeff, ?_⟩
    push_cast at hl
    linear_combination hl - hsum
  refine recover _ _ n ?_ (sign_value n A B he)
  refine abs_value ?_ (coprime_value n A _ hc (by rw [← hab]; exact dvd_mul_left _ _))
    (coprime_value n B _ hc.symm (by rw [← hab]; exact dvd_mul_right _ _))
  have hne : A.leadingCoeff * B.leadingCoeff ≠ 0 := by rw [hl]; positivity
  have hg := product n
  rw [← he, mul_scaleRoots' _ _ _ hne, eval_mul] at hg
  rw [← Int.natAbs_mul, hg, hab, Int.natAbs_pow,
    show (n:ℤ)+1 = ((n+1:ℕ):ℤ) by simp, Int.natAbs_natCast]
