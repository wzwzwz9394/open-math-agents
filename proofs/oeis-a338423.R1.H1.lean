import OMAReductions.R_oeis_a338423_R1
import Mathlib

-- Step oeis-a338423.R1.H1: hypothesis H1 of reduction oeis-a338423.R1
-- Credit: @ToshikiShimizu
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 642 → (rayEdges n).Finite ∧ ({e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard : ℤ) = 4 * n - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0)

namespace OMA.P_oeis_a338423_R1_H1

open OMA.S_oeis_a338423
open OMA.R_oeis_a338423_R1

private lemma norm_source (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

private lemma source_ne_zero (j : Fin 4) : source j ≠ 0 := by
  intro h
  have := norm_source j
  rw [h, norm_zero] at this
  norm_num at this

private lemma source_injective : Function.Injective source := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [source, Complex.ext_iff] at h ⊢ <;> norm_num at h

private lemma norm_direction {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  unfold direction
  rw [norm_mul, norm_source, one_mul]
  have h : Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma direction_ne_zero {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h
  have := norm_direction j k
  rw [h, norm_zero] at this
  norm_num at this

private noncomputable def rayMap {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ :=
  source j + (t : ℂ) * direction j k

private lemma rayMap_injective {n : ℕ} (j : Fin 4) (k : Fin n) :
    Function.Injective (rayMap j k) := by
  intro t1 t2 h
  unfold rayMap at h
  have h1 : ((t1 : ℂ) - (t2 : ℂ)) * direction j k = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with ht | hd
  · exact Complex.ofReal_injective (sub_eq_zero.mp ht)
  · exact absurd hd (direction_ne_zero j k)

private lemma rayMap_continuous {n : ℕ} (j : Fin 4) (k : Fin n) :
    Continuous (rayMap j k) := by
  unfold rayMap
  fun_prop

private lemma norm_rayMap_sub {n : ℕ} (j : Fin 4) (k : Fin n) (t1 t2 : ℝ) :
    ‖rayMap j k t1 - rayMap j k t2‖ = |t1 - t2| := by
  unfold rayMap
  have h : source j + (t1 : ℂ) * direction j k - (source j + (t2 : ℂ) * direction j k) =
      (((t1 - t2 : ℝ) : ℂ)) * direction j k := by push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_direction, mul_one]

private lemma rayMap_isometry {n : ℕ} (j : Fin 4) (k : Fin n) :
    Isometry (rayMap j k) := by
  rw [isometry_iff_dist_eq]
  intro t1 t2
  rw [Complex.dist_eq, norm_rayMap_sub, Real.dist_eq]

private lemma rayMap_isClosed_image {n : ℕ} (j : Fin 4) (k : Fin n) {A : Set ℝ}
    (hA : IsClosed A) : IsClosed (rayMap j k '' A) :=
  (rayMap_isometry j k).isClosedEmbedding.isClosedMap A hA

private lemma exp_angle_eq_iff {n : ℕ} (hn : 0 < n) (k : Fin n) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ2 : φ < 2 * Real.pi) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) ↔
      2 * Real.pi * (k.val : ℝ) / (n : ℝ) = φ := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) - φ - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0 := by
      push_cast at hm ⊢
      linear_combination hm
    rcases mul_eq_zero.mp hm' with hI | hreal
    · exact absurd hI Complex.I_ne_zero
    · have h0 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) - φ - (m : ℝ) * (2 * Real.pi) = 0 :=
        Complex.ofReal_eq_zero.mp hreal
      have hkn : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hθ0 : 0 ≤ 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by positivity
      have hθ2 : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
        rw [div_lt_iff₀ hn_pos]
        nlinarith
      have hm1 : (m : ℝ) < 1 := by nlinarith
      have hm_neg1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have hm0 : m = 0 := by
        have : m < 1 := by exact_mod_cast hm1
        have : -1 < m := by exact_mod_cast hm_neg1
        omega
      subst hm0
      simp at h0
      linarith
  · intro h
    exact ⟨0, by simp [h]⟩

private lemma direction_injective_in_k {n : ℕ} (hn : 0 < n) (j : Fin 4) :
    Function.Injective (direction (n := n) j) := by
  intro k1 k2 h
  unfold direction at h
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k1.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (k2.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) :=
    mul_left_cancel₀ (source_ne_zero j) h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk2_lt : (k2.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k2.isLt
  have hφ2 : 2 * Real.pi * (k2.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn_pos]; nlinarith
  have heq := (exp_angle_eq_iff hn k1 (by positivity) hφ2).mp hexp
  have hk_real : (k1.val : ℝ) = (k2.val : ℝ) := by
    have hmul : 2 * Real.pi * (k1.val : ℝ) = 2 * Real.pi * (k2.val : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hn_pos)] at heq
      exact mul_right_cancel₀ (ne_of_gt hn_pos) heq
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  exact Fin.ext (Nat.cast_injective hk_real)

private lemma exp_three_pi_div_four :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      (((-Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]

private lemma exp_five_pi_div_four :
    Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) =
      (((-Real.sqrt 2 / 2 : ℝ) : ℂ) + ((-Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Real.cos (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_four]
    ring
  have hsin : Real.sin (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_four]
    ring
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]

private def isHitRay (n : ℕ) (k : Fin n) : Prop :=
  2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n

private lemma source_ratio_cases {i j : Fin 4} (hij : i ≠ j) :
    source i = -source j ∨ source i = Complex.I * source j ∨ source i = -Complex.I * source j := by
  fin_cases i <;> fin_cases j <;> simp [source] at hij ⊢

private lemma hit_ray_iff {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    (∃ (i : Fin 4) (u : ℝ), i ≠ j ∧ 0 < u ∧ rayMap j k u = source i) ↔ isHitRay n k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · rintro ⟨i, u, hij, hu, hhit⟩
    unfold rayMap direction at hhit
    have hsub : (u : ℂ) * (source j * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
        source i - source j := by linear_combination hhit
    have hnorm : u = ‖source i - source j‖ := by
      have h1 := congrArg (‖·‖) hsub
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu,
        norm_source, one_mul] at h1
      have hexp1 : ‖Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one] at h1
      exact h1
    rcases source_ratio_cases hij with hrel | hrel | hrel
    · -- opposite: source i = -source j
      have hu2 : u = 2 := by
        rw [hnorm, hrel]
        have : -source j - source j = (-2 : ℂ) * source j := by ring
        rw [this, norm_mul, norm_source, mul_one]
        norm_num
      rw [hu2, hrel] at hsub
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        apply mul_left_cancel₀ (source_ne_zero j)
        apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        push_cast at hsub ⊢
        linear_combination hsub
      have heq := (exp_angle_eq_iff hn k (by positivity) (by linarith)).mp hexp
      left
      have hreal : (2 * k.val : ℝ) = (n : ℝ) := by
        rw [div_eq_iff (ne_of_gt hn_pos)] at heq
        nlinarith
      exact_mod_cast hreal
    · -- ccw adjacent: source i = I * source j
      have hu2 : u = Real.sqrt 2 := by
        rw [hnorm, hrel]
        have : Complex.I * source j - source j = (Complex.I - 1) * source j := by ring
        rw [this, norm_mul, norm_source, mul_one, Complex.norm_def]
        simp [Complex.normSq_apply]
        norm_num
      rw [hu2, hrel] at hsub
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_three_pi_div_four]
        apply mul_left_cancel₀ (source_ne_zero j)
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos))
        have hcalc : (Real.sqrt 2 : ℂ) * (source j * (((-Real.sqrt 2 / 2 : ℝ) : ℂ) +
            ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)) = Complex.I * source j - source j := by
          have hsq2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hsq2
          push_cast
          linear_combination (source j * (Complex.I - 1) / 2) * hsq2c
        rw [hcalc]
        exact hsub
      have heq := (exp_angle_eq_iff hn k (by positivity) (by linarith)).mp hexp
      right; left
      have hreal : (8 * k.val : ℝ) = (3 * n : ℝ) := by
        rw [div_eq_iff (ne_of_gt hn_pos)] at heq
        nlinarith
      exact_mod_cast hreal
    · -- cw adjacent: source i = -I * source j
      have hu2 : u = Real.sqrt 2 := by
        rw [hnorm, hrel]
        have : -Complex.I * source j - source j = (-Complex.I - 1) * source j := by ring
        rw [this, norm_mul, norm_source, mul_one, Complex.norm_def]
        simp [Complex.normSq_apply]
        norm_num
      rw [hu2, hrel] at hsub
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_five_pi_div_four]
        apply mul_left_cancel₀ (source_ne_zero j)
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos))
        have hcalc : (Real.sqrt 2 : ℂ) * (source j * (((-Real.sqrt 2 / 2 : ℝ) : ℂ) +
            ((-Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I * source j - source j := by
          have hsq2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hsq2
          push_cast
          linear_combination (source j * (-Complex.I - 1) / 2) * hsq2c
        rw [hcalc]
        exact hsub
      have heq := (exp_angle_eq_iff hn k (by positivity) (by linarith)).mp hexp
      right; right
      have hreal : (8 * k.val : ℝ) = (5 * n : ℝ) := by
        rw [div_eq_iff (ne_of_gt hn_pos)] at heq
        nlinarith
      exact_mod_cast hreal
  · rintro (h2 | h3 | h5)
    · -- opposite source
      have hex : ∃ i : Fin 4, i ≠ j ∧ source i = -source j := by
        fin_cases j
        · exact ⟨2, by decide, by simp [source]⟩
        · exact ⟨3, by decide, by simp [source]⟩
        · exact ⟨0, by decide, by simp [source]⟩
        · exact ⟨1, by decide, by simp [source]⟩
      obtain ⟨i, hij, hrel⟩ := hex
      refine ⟨i, 2, hij, by norm_num, ?_⟩
      unfold rayMap direction
      dsimp only
      have hangle : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = Real.pi := by
        have hk : (2 * k.val : ℝ) = (n : ℝ) := by exact_mod_cast h2
        rw [div_eq_iff (ne_of_gt hn_pos)]; nlinarith
      rw [hangle, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, hrel]
      push_cast
      ring
    · -- ccw adjacent
      have hex : ∃ i : Fin 4, i ≠ j ∧ source i = Complex.I * source j := by
        fin_cases j
        · exact ⟨1, by decide, by simp [source]⟩
        · exact ⟨2, by decide, by simp [source]⟩
        · exact ⟨3, by decide, by simp [source]⟩
        · exact ⟨0, by decide, by simp [source]⟩
      obtain ⟨i, hij, hrel⟩ := hex
      refine ⟨i, Real.sqrt 2, hij, hsq2_pos, ?_⟩
      unfold rayMap direction
      dsimp only
      have hangle : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 3 * Real.pi / 4 := by
        have hk : (8 * k.val : ℝ) = (3 * n : ℝ) := by exact_mod_cast h3
        rw [div_eq_iff (ne_of_gt hn_pos)]; nlinarith
      rw [hangle, exp_three_pi_div_four, hrel]
      have hsq2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hsq2
      push_cast
      linear_combination (source j * (Complex.I - 1) / 2) * hsq2c
    · -- cw adjacent
      have hex : ∃ i : Fin 4, i ≠ j ∧ source i = -Complex.I * source j := by
        fin_cases j
        · exact ⟨3, by decide, by simp [source]⟩
        · exact ⟨0, by decide, by simp [source]⟩
        · exact ⟨1, by decide, by simp [source]⟩
        · exact ⟨2, by decide, by simp [source]⟩
      obtain ⟨i, hij, hrel⟩ := hex
      refine ⟨i, Real.sqrt 2, hij, hsq2_pos, ?_⟩
      unfold rayMap direction
      dsimp only
      have hangle : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 5 * Real.pi / 4 := by
        have hk : (8 * k.val : ℝ) = (5 * n : ℝ) := by exact_mod_cast h5
        rw [div_eq_iff (ne_of_gt hn_pos)]; nlinarith
      rw [hangle, exp_five_pi_div_four, hrel]
      have hsq2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast hsq2
      push_cast
      linear_combination (source j * (-Complex.I - 1) / 2) * hsq2c

private lemma trace_eq_Ici_of_not_hit {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hnh : ¬ isHitRay n k) : trace j k = rayMap j k '' Set.Ici 0 := by
  ext z
  simp only [trace, Set.mem_setOf_eq, Set.mem_image, Set.mem_Ici, rayMap]
  constructor
  · rintro ⟨t, ht, rfl, _⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, rfl, fun i u hij hu _ hhit => hnh ?_⟩
    exact (hit_ray_iff hn j k).mp ⟨i, u, hij, hu, hhit⟩

private lemma trace_eq_Icc_of_hit {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : isHitRay n k) : ∃ T : ℝ, 0 < T ∧ trace j k = rayMap j k '' Set.Icc 0 T := by
  obtain ⟨i0, u0, hij0, hu0, hhit0⟩ := (hit_ray_iff hn j k).mpr hh
  refine ⟨u0, hu0, ?_⟩
  ext z
  simp only [trace, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc, rayMap]
  constructor
  · rintro ⟨t, ht, rfl, hfirst⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    by_contra hgt
    push Not at hgt
    exact hfirst i0 u0 hij0 hu0 hgt hhit0
  · rintro ⟨t, ⟨ht0, htu0⟩, rfl⟩
    refine ⟨t, ht0, rfl, fun i u hij hu hut hhit => ?_⟩
    -- u < t ≤ u0 and rayMap j k u = source i, rayMap j k u0 = source i0
    -- Notice ‖source i - source j‖ = u and ‖source i0 - source j‖ = u0, and direction is fixed
    have hu_eq : (u : ℂ) * direction j k = source i - source j := by linear_combination hhit
    have hu0_eq : (u0 : ℂ) * direction j k = source i0 - source j := by
      unfold rayMap at hhit0; linear_combination hhit0
    have hcol : (u : ℂ) * (source i0 - source j) = (u0 : ℂ) * (source i - source j) := by
      calc (u : ℂ) * (source i0 - source j)
          = (u : ℂ) * ((u0 : ℂ) * direction j k) := by rw [hu0_eq]
        _ = (u0 : ℂ) * ((u : ℂ) * direction j k) := by ring
        _ = (u0 : ℂ) * (source i - source j) := by rw [hu_eq]
    have hii0 : i = i0 := by
      rcases source_ratio_cases hij with h1 | h1 | h1 <;>
        rcases source_ratio_cases hij0 with h2 | h2 | h2
      · exact source_injective (by rw [h1, h2])
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (Complex.I - 1) - (u0 : ℂ) * (-2)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (-Complex.I - 1) - (u0 : ℂ) * (-2)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (-2) - (u0 : ℂ) * (Complex.I - 1)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exact source_injective (by rw [h1, h2])
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (-Complex.I - 1) - (u0 : ℂ) * (Complex.I - 1)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (-2) - (u0 : ℂ) * (-Complex.I - 1)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exfalso
        rw [h1, h2] at hcol
        have h0 : ((u : ℂ) * (Complex.I - 1) - (u0 : ℂ) * (-Complex.I - 1)) * source j = 0 := by
          linear_combination hcol
        have h0' := (mul_eq_zero.mp h0).resolve_right (source_ne_zero j)
        have him := congrArg Complex.im h0'
        simp at him
        linarith
      · exact source_injective (by rw [h1, h2])
    subst hii0
    have hequ : u = u0 := rayMap_injective j k (hhit.trans hhit0.symm)
    linarith

private lemma trace_isClosed {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    IsClosed (trace j k) := by
  by_cases hh : isHitRay n k
  · obtain ⟨T, _, hT⟩ := trace_eq_Icc_of_hit hn j k hh
    rw [hT]
    exact rayMap_isClosed_image j k isClosed_Icc
  · rw [trace_eq_Ici_of_not_hit hn j k hh]
    exact rayMap_isClosed_image j k isClosed_Ici

private lemma trace_isBounded_of_hit {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : isHitRay n k) : Bornology.IsBounded (trace j k) := by
  obtain ⟨T, _, hT⟩ := trace_eq_Icc_of_hit hn j k hh
  rw [hT]
  exact (isCompact_Icc.image (rayMap_continuous j k)).isBounded

private lemma nonparallel_inter_subsingleton {n : ℕ} (i j : Fin 4) (k l : Fin n)
    (hdet : (direction i k).re * (direction j l).im - (direction i k).im * (direction j l).re ≠ 0) :
    ({z | z ∈ trace i k ∧ z ∈ trace j l} : Set ℂ).Subsingleton := by
  intro z1 hz1 z2 hz2
  obtain ⟨t1, _, hz1_i, _⟩ := hz1.1
  obtain ⟨s1, _, hz1_j, _⟩ := hz1.2
  obtain ⟨t2, _, hz2_i, _⟩ := hz2.1
  obtain ⟨s2, _, hz2_j, _⟩ := hz2.2
  have hdiff : ((t1 - t2 : ℝ) : ℂ) * direction i k = ((s1 - s2 : ℝ) : ℂ) * direction j l := by
    push_cast
    linear_combination (hz1_j - hz1_i) - (hz2_j - hz2_i)
  have hre := congrArg Complex.re hdiff
  have him := congrArg Complex.im hdiff
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hre him
  have ht : (t1 - t2) * ((direction i k).re * (direction j l).im -
      (direction i k).im * (direction j l).re) = 0 := by
    linear_combination (direction j l).im * hre - (direction j l).re * him
  have ht0 : t1 - t2 = 0 := (mul_eq_zero.mp ht).resolve_right hdet
  have ht_eq : t1 = t2 := sub_eq_zero.mp ht0
  rw [hz1_i, hz2_i, ht_eq]

private lemma vertices_finite (n : ℕ) : (vertices n).Finite := by
  unfold vertices
  apply Set.Finite.union (Set.finite_range source)
  have hsub : {z | ∃ (i j : Fin 4) (k l : Fin n), z ∈ trace i k ∧ z ∈ trace j l ∧
      (direction i k).re * (direction j l).im - (direction i k).im * (direction j l).re ≠ 0} ⊆
      ⋃ (p : (Fin 4 × Fin n) × (Fin 4 × Fin n)),
        if (direction p.1.1 p.1.2).re * (direction p.2.1 p.2.2).im -
           (direction p.1.1 p.1.2).im * (direction p.2.1 p.2.2).re ≠ 0
        then {z | z ∈ trace p.1.1 p.1.2 ∧ z ∈ trace p.2.1 p.2.2}
        else ∅ := by
    rintro z ⟨i, j, k, l, h1, h2, hdet⟩
    exact Set.mem_iUnion.mpr ⟨((i, k), (j, l)), by simp [hdet, h1, h2]⟩
  apply Set.Finite.subset _ hsub
  apply Set.finite_iUnion
  rintro ⟨⟨i, k⟩, ⟨j, l⟩⟩
  split_ifs with hdet
  · exact (nonparallel_inter_subsingleton i j k l hdet).finite
  · exact Set.finite_empty

private lemma convex_sdiff_finset (I : Set ℝ) (hI : Convex ℝ I) (F : Finset ℝ) :
    ∃ 𝒞 : Set (Set ℝ), 𝒞.Finite ∧ (∀ C ∈ 𝒞, Convex ℝ C) ∧ I \ (F : Set ℝ) = ⋃₀ 𝒞 := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨{I}, Set.finite_singleton I, by simp [hI], by simp⟩
  | @insert a F _ ih =>
    obtain ⟨𝒞, hfin, hconv, heq⟩ := ih
    let 𝒞' := (fun C => C ∩ Set.Iio a) '' 𝒞 ∪ (fun C => C ∩ Set.Ioi a) '' 𝒞
    refine ⟨𝒞', (hfin.image _).union (hfin.image _), ?_, ?_⟩
    · rintro D (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
      · exact (hconv C hC).inter (convex_Iio a)
      · exact (hconv C hC).inter (convex_Ioi a)
    · ext x
      simp only [Finset.coe_insert, Set.mem_diff, Set.mem_insert_iff, not_or, Set.mem_sUnion, 𝒞',
        Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨hxI, hxa, hxF⟩
        have hx : x ∈ I \ (F : Set ℝ) := ⟨hxI, hxF⟩
        rw [heq, Set.mem_sUnion] at hx
        obtain ⟨C, hC, hxC⟩ := hx
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · exact ⟨C ∩ Set.Iio a, Or.inl ⟨C, hC, rfl⟩, hxC, hlt⟩
        · exact ⟨C ∩ Set.Ioi a, Or.inr ⟨C, hC, rfl⟩, hxC, hgt⟩
      · rintro ⟨D, (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩), hxC, hord⟩
        · have hx : x ∈ I \ (F : Set ℝ) := by rw [heq]; exact Set.mem_sUnion.mpr ⟨C, hC, hxC⟩
          exact ⟨hx.1, ne_of_lt hord, hx.2⟩
        · have hx : x ∈ I \ (F : Set ℝ) := by rw [heq]; exact Set.mem_sUnion.mpr ⟨C, hC, hxC⟩
          exact ⟨hx.1, ne_of_gt hord, hx.2⟩

private lemma rayEdges_finite {n : ℕ} (hn : 0 < n) : (rayEdges n).Finite := by
  set s := drawing n \ vertices n
  have htrace_decomp : ∀ (j : Fin 4) (k : Fin n),
      ∃ 𝒟 : Set (Set ℂ), 𝒟.Finite ∧ (∀ D ∈ 𝒟, IsPreconnected D ∧ D ⊆ s) ∧
        trace j k \ vertices n = ⋃₀ 𝒟 := by
    intro j k
    obtain ⟨I, hIconv, hIeq⟩ : ∃ I : Set ℝ, Convex ℝ I ∧ trace j k = rayMap j k '' I := by
      by_cases hh : isHitRay n k
      · obtain ⟨T, _, hT⟩ := trace_eq_Icc_of_hit hn j k hh
        exact ⟨Set.Icc 0 T, convex_Icc 0 T, hT⟩
      · exact ⟨Set.Ici 0, convex_Ici 0, trace_eq_Ici_of_not_hit hn j k hh⟩
    have hF_fin : (rayMap j k ⁻¹' vertices n).Finite :=
      (vertices_finite n).preimage (rayMap_injective j k).injOn
    let F := hF_fin.toFinset
    obtain ⟨𝒞, hCfin, hCconv, hCeq⟩ := convex_sdiff_finset I hIconv F
    refine ⟨(fun C => rayMap j k '' C) '' 𝒞, hCfin.image _, ?_, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      refine ⟨(hCconv C hC).isPreconnected.image _ (rayMap_continuous j k).continuousOn, ?_⟩
      rintro _ ⟨t, htC, rfl⟩
      have ht : t ∈ I \ (F : Set ℝ) := by rw [hCeq]; exact Set.mem_sUnion.mpr ⟨C, hC, htC⟩
      refine ⟨⟨j, k, ?_⟩, ?_⟩
      · rw [hIeq]; exact ⟨t, ht.1, rfl⟩
      · intro hv
        exact ht.2 (by simpa [F] using hv)
    · ext z
      simp only [Set.mem_diff, hIeq, Set.mem_image, Set.mem_sUnion, exists_exists_and_eq_and]
      constructor
      · rintro ⟨⟨t, htI, rfl⟩, hnv⟩
        have ht : t ∈ I \ (F : Set ℝ) := ⟨htI, by simpa [F] using hnv⟩
        rw [hCeq, Set.mem_sUnion] at ht
        obtain ⟨C, hC, htC⟩ := ht
        exact ⟨C, hC, t, htC, rfl⟩
      · rintro ⟨C, hC, t, htC, rfl⟩
        have ht : t ∈ I \ (F : Set ℝ) := by rw [hCeq]; exact Set.mem_sUnion.mpr ⟨C, hC, htC⟩
        exact ⟨⟨t, ht.1, rfl⟩, by simpa [F] using ht.2⟩
  choose 𝒟 h𝒟_fin h𝒟_prop h𝒟_eq using htrace_decomp
  have hs_eq : s = ⋃ (p : Fin 4 × Fin n), ⋃₀ 𝒟 p.1 p.2 := by
    ext z
    simp only [s, Set.mem_diff, drawing, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨j, k, hjk⟩, hnv⟩
      exact ⟨(j, k), by rw [← h𝒟_eq j k]; exact ⟨hjk, hnv⟩⟩
    · rintro ⟨⟨j, k⟩, hz⟩
      rw [← h𝒟_eq j k] at hz
      exact ⟨⟨j, k, hz.1⟩, hz.2⟩
  unfold rayEdges
  change (connectedComponentIn s '' s).Finite
  have himg : connectedComponentIn s '' s =
      connectedComponentIn s '' (⋃ (p : Fin 4 × Fin n), ⋃₀ 𝒟 p.1 p.2) := by
    rw [← hs_eq]
  rw [himg, Set.image_iUnion]
  apply Set.finite_iUnion
  rintro ⟨j, k⟩
  rw [Set.image_sUnion]
  apply Set.Finite.sUnion
  · exact (h𝒟_fin j k).image _
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨hconn, hsub⟩ := h𝒟_prop j k D hD
    have hss : (connectedComponentIn s '' D).Subsingleton := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hsub1 : D ⊆ connectedComponentIn s x := hconn.subset_connectedComponentIn hx hsub
      exact connectedComponentIn_eq (hsub1 hy)
    exact hss.finite

private lemma parallel_not_both_unbounded {n : ℕ} (hn : 0 < n)
    {j1 j2 : Fin 4} {k1 k2 : Fin n}
    (hnh1 : ¬ isHitRay n k1) (hnh2 : ¬ isHitRay n k2)
    (hpar : (direction j1 k1).re * (direction j2 k2).im -
            (direction j1 k1).im * (direction j2 k2).re = 0)
    {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 ≤ t2)
    (heq : rayMap j1 k1 t1 = rayMap j2 k2 t2) :
    j1 = j2 ∧ k1 = k2 := by
  -- First, direction j2 k2 = ± direction j1 k1 since both have norm 1 and det = 0
  have hsign : direction j2 k2 = direction j1 k1 ∨ direction j2 k2 = -direction j1 k1 := by
    set u := direction j1 k1
    set v := direction j2 k2
    have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := norm_direction j1 k1
      rw [Complex.norm_def, Real.sqrt_eq_one] at this
      simpa [Complex.normSq_apply, sq] using this
    have hv : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := norm_direction j2 k2
      rw [Complex.norm_def, Real.sqrt_eq_one] at this
      simpa [Complex.normSq_apply, sq] using this
    have hdot_sq : (u.re * v.re + u.im * v.im) ^ 2 = 1 := by
      nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
    have hdot : u.re * v.re + u.im * v.im = 1 ∨ u.re * v.re + u.im * v.im = -1 := by
      have : (u.re * v.re + u.im * v.im - 1) * (u.re * v.re + u.im * v.im + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hdot with hd | hd
    · left
      apply Complex.ext
      · nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
      · nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
    · right
      apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im] <;>
        nlinarith [sq_nonneg (v.re + u.re), sq_nonneg (v.im + u.im)]
  by_cases hj : j1 = j2
  · subst hj
    rcases hsign with hs | hs
    · exact ⟨rfl, (direction_injective_in_k hn j1 hs).symm⟩
    · exfalso
      unfold rayMap at heq
      rw [hs] at heq
      have h0 : ((t1 + t2 : ℝ) : ℂ) * direction j1 k1 = 0 := by
        push_cast; linear_combination heq
      rcases mul_eq_zero.mp h0 with hsum | hd
      · have : t1 + t2 = 0 := Complex.ofReal_eq_zero.mp hsum
        linarith
      · exact direction_ne_zero j1 k1 hd
  · exfalso
    unfold rayMap at heq
    rcases hsign with hs | hs
    · rw [hs] at heq
      rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
      · -- source j1 = source j2 + (t2 - t1) * d2, so ray (j2, k2) hits source j1!
        apply hnh2
        refine (hit_ray_iff hn j2 k2).mp ⟨j1, t2 - t1, hj, by linarith, ?_⟩
        unfold rayMap; rw [hs]; push_cast; linear_combination -heq
      · subst heqt
        exact hj (source_injective (by linear_combination heq))
      · -- source j2 = source j1 + (t1 - t2) * d1, so ray (j1, k1) hits source j2!
        apply hnh1
        refine (hit_ray_iff hn j1 k1).mp ⟨j2, t1 - t2, Ne.symm hj, by linarith, ?_⟩
        unfold rayMap; push_cast; linear_combination heq
    · rw [hs] at heq
      -- source j2 = source j1 + (t1 + t2) * d1 with t1 + t2 > 0!
      apply hnh1
      refine (hit_ray_iff hn j1 k1).mp ⟨j2, t1 + t2, Ne.symm hj, by linarith, ?_⟩
      unfold rayMap; push_cast; linear_combination heq

private lemma exists_tMax {n : ℕ} (j : Fin 4) (k : Fin n) :
    ∃ T : ℝ, 0 ≤ T ∧ rayMap j k T ∈ vertices n ∧ ∀ t : ℝ, T < t → rayMap j k t ∉ vertices n := by
  have hfin : (rayMap j k ⁻¹' vertices n).Finite :=
    (vertices_finite n).preimage (rayMap_injective j k).injOn
  let F := hfin.toFinset
  have h0 : (0 : ℝ) ∈ F := by
    rw [Set.Finite.mem_toFinset]
    change rayMap j k 0 ∈ vertices n
    left
    exact ⟨j, by simp [rayMap]⟩
  let T := F.max' ⟨0, h0⟩
  refine ⟨T, Finset.le_max' F 0 h0, ?_, ?_⟩
  · have hT : T ∈ F := Finset.max'_mem F ⟨0, h0⟩
    rwa [Set.Finite.mem_toFinset] at hT
  · intro t ht hv
    have htF : t ∈ F := by rwa [Set.Finite.mem_toFinset]
    have hle := Finset.le_max' F t htF
    linarith

private lemma tail_not_mem_other_trace {n : ℕ} (hn : 0 < n)
    {j1 j2 : Fin 4} {k1 k2 : Fin n} (hne : (j1, k1) ≠ (j2, k2))
    (hnh1 : ¬ isHitRay n k1) {t1 : ℝ} (ht1 : 0 < t1)
    (hnv : rayMap j1 k1 t1 ∉ vertices n) :
    rayMap j1 k1 t1 ∉ trace j2 k2 := by
  intro hmem
  have hmem1 : rayMap j1 k1 t1 ∈ trace j1 k1 := by
    rw [trace_eq_Ici_of_not_hit hn j1 k1 hnh1]
    exact ⟨t1, le_of_lt ht1, rfl⟩
  have hpar : (direction j1 k1).re * (direction j2 k2).im -
      (direction j1 k1).im * (direction j2 k2).re = 0 := by
    by_contra hdet
    exact hnv (Or.inr ⟨j1, j2, k1, k2, hmem1, hmem, hdet⟩)
  obtain ⟨t2, ht2, heq, hfirst2⟩ := hmem
  by_cases hnh2 : ¬ isHitRay n k2
  · obtain ⟨hj, hk⟩ := parallel_not_both_unbounded hn hnh1 hnh2 hpar ht1 ht2 heq
    exact hne (Prod.ext hj hk)
  · push Not at hnh2
    -- Ray (j2, k2) is a hit ray, yet parallel to (j1, k1) and intersects ray (j1, k1) at t1 > 0
    -- If t2 = 0, then rayMap j1 k1 t1 = source j2 ∈ vertices n, contradiction!
    have ht2_pos : 0 < t2 := by
      rcases eq_or_lt_of_le ht2 with rfl | hpos
      · exfalso
        apply hnv
        left
        exact ⟨j2, by simpa [rayMap] using heq.symm⟩
      · exact hpos
    -- Also j1 ≠ j2 (if j1 = j2, then t1 > 0 and t2 > 0, so d2 = d1 -> k1 = k2, contradicting hnh1/hnh2)
    have hsign : direction j2 k2 = direction j1 k1 ∨ direction j2 k2 = -direction j1 k1 := by
      set u := direction j1 k1
      set v := direction j2 k2
      have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := norm_direction j1 k1
        rw [Complex.norm_def, Real.sqrt_eq_one] at this
        simpa [Complex.normSq_apply, sq] using this
      have hv : v.re ^ 2 + v.im ^ 2 = 1 := by
        have := norm_direction j2 k2
        rw [Complex.norm_def, Real.sqrt_eq_one] at this
        simpa [Complex.normSq_apply, sq] using this
      have hdot : u.re * v.re + u.im * v.im = 1 ∨ u.re * v.re + u.im * v.im = -1 := by
        have h1 : (u.re * v.re + u.im * v.im) ^ 2 = 1 := by
          nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
        have : (u.re * v.re + u.im * v.im - 1) * (u.re * v.re + u.im * v.im + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases hdot with hd | hd
      · left; apply Complex.ext <;> nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
      · right; apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im] <;>
          nlinarith [sq_nonneg (v.re + u.re), sq_nonneg (v.im + u.im)]
    by_cases hj : j1 = j2
    · subst hj
      rcases hsign with hs | hs
      · exact hnh1 ((direction_injective_in_k hn j1 hs) ▸ hnh2)
      · unfold rayMap at heq; rw [hs] at heq
        have h0 : ((t1 + t2 : ℝ) : ℂ) * direction j1 k1 = 0 := by push_cast; linear_combination heq
        rcases mul_eq_zero.mp h0 with hsum | hd
        · linarith [Complex.ofReal_eq_zero.mp hsum]
        · exact direction_ne_zero j1 k1 hd
    · unfold rayMap at heq
      rcases hsign with hs | hs
      · rw [hs] at heq
        rcases lt_trichotomy t1 t2 with hlt | heqt | hgt
        · -- ray (j2, k2) passes through source j1 at u = t2 - t1 ∈ (0, t2)! Contradicts hfirst2!
          exact hfirst2 j1 (t2 - t1) hj (by linarith) (by linarith)
            (by rw [hs]; push_cast; linear_combination -heq)
        · subst heqt
          exact hj (source_injective (by linear_combination heq))
        · -- ray (j1, k1) hits source j2 at t1 - t2 > 0! Contradicts hnh1!
          exact hnh1 ((hit_ray_iff hn j1 k1).mp ⟨j2, t1 - t2, Ne.symm hj, by linarith,
            by unfold rayMap; push_cast; linear_combination heq⟩)
      · rw [hs] at heq
        -- ray (j1, k1) hits source j2 at t1 + t2 > 0! Contradicts hnh1!
        exact hnh1 ((hit_ray_iff hn j1 k1).mp ⟨j2, t1 + t2, Ne.symm hj, by linarith,
          by unfold rayMap; push_cast; linear_combination heq⟩)

private lemma tail_is_component {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hnh : ¬ isHitRay n k) {T : ℝ} (hT0 : 0 ≤ T) (hTv : rayMap j k T ∈ vertices n)
    (hTall : ∀ t : ℝ, T < t → rayMap j k t ∉ vertices n) :
    let U := rayMap j k '' Set.Ioi T
    U ∈ rayEdges n ∧ ¬ Bornology.IsBounded U := by
  intro U
  set s := drawing n \ vertices n
  have hU_sub : U ⊆ s := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨j, k, ?_⟩, hTall t (Set.mem_Ioi.mp ht)⟩
    rw [trace_eq_Ici_of_not_hit hn j k hnh]
    exact ⟨t, Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp ht]), rfl⟩
  have hU_ne : U.Nonempty := ⟨rayMap j k (T + 1), T + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hU_conn : IsConnected U :=
    ⟨hU_ne, isPreconnected_Ioi.image _ (rayMap_continuous j k).continuousOn⟩
  have hU_unb : ¬ Bornology.IsBounded U := by
    intro hb
    rw [Metric.isBounded_iff] at hb
    obtain ⟨C, hC⟩ := hb
    have h1 : rayMap j k (T + 1) ∈ U := ⟨T + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
    have h2 : rayMap j k (T + 1 + max C 0 + 1) ∈ U :=
      ⟨T + 1 + max C 0 + 1, Set.mem_Ioi.mpr (by linarith [le_max_right C 0]), rfl⟩
    have hd := hC h1 h2
    rw [Complex.dist_eq, norm_rayMap_sub] at hd
    have hval : |T + 1 - (T + 1 + max C 0 + 1)| = max C 0 + 1 := by
      rw [show T + 1 - (T + 1 + max C 0 + 1) = -(max C 0 + 1) by ring, abs_neg,
        abs_of_pos (by linarith [le_max_right C 0])]
    linarith [le_max_left C 0]
  -- Show U is closed in s and open in s, hence U = connectedComponentIn s (rayMap j k (T + 1))!
  have hU_closed : IsClosed ((Subtype.val : s → ℂ) ⁻¹' U) := by
    have hcl : IsClosed (rayMap j k '' Set.Ici T) := rayMap_isClosed_image j k isClosed_Ici
    have heq : (Subtype.val : s → ℂ) ⁻¹' U = (Subtype.val : s → ℂ) ⁻¹' (rayMap j k '' Set.Ici T) := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, U, Set.mem_image, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, le_of_lt ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact absurd hTv hz.2
        · exact ⟨t, hlt, rfl⟩
    rw [heq]
    exact hcl.preimage continuous_subtype_val
  have hU_open : IsOpen ((Subtype.val : s → ℂ) ⁻¹' U) := by
    rw [← isClosed_compl_iff]
    let K : Set ℂ := (rayMap j k '' Set.Icc 0 T) ∪
      ⋃ (p : {p : Fin 4 × Fin n // p ≠ (j, k)}), trace p.1.1 p.1.2
    have hK_closed : IsClosed K := by
      apply IsClosed.union (rayMap_isClosed_image j k isClosed_Icc)
      exact isClosed_iUnion_of_finite (fun p => trace_isClosed hn p.1.1 p.1.2)
    have hcompl : ((Subtype.val : s → ℂ) ⁻¹' U)ᶜ = (Subtype.val : s → ℂ) ⁻¹' K := by
      ext ⟨z, hz⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage, K, Set.mem_union, Set.mem_iUnion,
        Subtype.exists]
      constructor
      · intro hnotU
        obtain ⟨j', k', hjk'⟩ := hz.1
        by_cases hp : (j', k') = (j, k)
        · obtain ⟨hj', hk'⟩ := Prod.mk.inj hp
          rw [hj', hk'] at hjk'
          left
          rw [trace_eq_Ici_of_not_hit hn j k hnh] at hjk'
          obtain ⟨t, ht0, rfl⟩ := hjk'
          refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
          by_contra hgt
          push Not at hgt
          exact hnotU ⟨t, Set.mem_Ioi.mpr hgt, rfl⟩
        · right
          exact ⟨(j', k'), hp, hjk'⟩
      · rintro (⟨t, ⟨_, htT⟩, rfl⟩ | ⟨⟨j', k'⟩, hp, hmem⟩) hU
        · obtain ⟨t', ht', heq⟩ := hU
          have := rayMap_injective j k heq
          linarith [Set.mem_Ioi.mp ht']
        · obtain ⟨t', ht', rfl⟩ := hU
          exact tail_not_mem_other_trace hn (Ne.symm hp) hnh
            (by linarith [Set.mem_Ioi.mp ht']) (hTall t' (Set.mem_Ioi.mp ht')) hmem
    rw [hcompl]
    exact hK_closed.preimage continuous_subtype_val
  have hcomp_eq : connectedComponentIn s (rayMap j k (T + 1)) = U := by
    have hT1_mem : rayMap j k (T + 1) ∈ U := ⟨T + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
    apply subset_antisymm
    · -- connectedComponentIn s x ⊆ U because U is clopen in s and contains x
      have hx_s : rayMap j k (T + 1) ∈ s := hU_sub hT1_mem
      have hconn_cc : IsPreconnected ((Subtype.val : s → ℂ) ⁻¹' connectedComponentIn s (rayMap j k (T + 1))) := by
        rw [isPreconnected_iff_subset_of_disjoint_closed]
        intro A B hA hB hsub hdisj
        -- pull back via connectedComponent
        have hcc_eq : (Subtype.val : s → ℂ) ⁻¹' connectedComponentIn s (rayMap j k (T + 1)) =
            connectedComponent (⟨rayMap j k (T + 1), hx_s⟩ : s) := by
          ext ⟨z, hz⟩
          simp [connectedComponentIn, hx_s]
        rw [hcc_eq] at hsub hdisj ⊢
        exact isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponent
          A B hA hB hsub hdisj
      have hsub_union : (Subtype.val : s → ℂ) ⁻¹' connectedComponentIn s (rayMap j k (T + 1)) ⊆
          (Subtype.val : s → ℂ) ⁻¹' U ∪ ((Subtype.val : s → ℂ) ⁻¹' U)ᶜ := by
        intro x _; exact em _
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn_cc
          ((Subtype.val : s → ℂ) ⁻¹' U) (((Subtype.val : s → ℂ) ⁻¹' U)ᶜ)
          hU_closed (isClosed_compl_iff.mpr hU_open) hsub_union
          (by simp) with hL | hR
      · intro z hz
        have hzs : z ∈ s := connectedComponentIn_subset s _ hz
        exact hL (show (⟨z, hzs⟩ : s) ∈ _ from hz)
      · exfalso
        have hx_in : (⟨rayMap j k (T + 1), hx_s⟩ : s) ∈
            (Subtype.val : s → ℂ) ⁻¹' connectedComponentIn s (rayMap j k (T + 1)) :=
          mem_connectedComponentIn hx_s
        exact hR hx_in hT1_mem
    · exact hU_conn.isPreconnected.subset_connectedComponentIn hT1_mem hU_sub
  refine ⟨?_, hU_unb⟩
  unfold rayEdges
  exact ⟨rayMap j k (T + 1), hU_sub ⟨T + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩, hcomp_eq⟩

open Classical in
private lemma card_not_hit_rays {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.univ.filter (fun p : Fin 4 × Fin n => ¬ isHitRay n p.2)).card : ℤ) =
      4 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0) := by
  have hprod : (Finset.univ.filter (fun p : Fin 4 × Fin n => ¬ isHitRay n p.2)).card =
      4 * (Finset.univ.filter (fun k : Fin n => ¬ isHitRay n k)).card := by
    have h1 : Finset.univ.filter (fun p : Fin 4 × Fin n => ¬ isHitRay n p.2) =
        (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ.filter (fun k : Fin n => ¬ isHitRay n k)) := by
      ext ⟨j, k⟩; simp
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hcompl : (Finset.univ.filter (fun k : Fin n => ¬ isHitRay n k)).card +
      (Finset.univ.filter (fun k : Fin n => isHitRay n k)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun k : Fin n => isHitRay n k)
    simpa [add_comm] using this
  have hhit_card : (Finset.univ.filter (fun k : Fin n => isHitRay n k)).card =
      (if n % 2 = 0 then 1 else 0) + (if n % 8 = 0 then 2 else 0) := by
    let S2 := Finset.univ.filter (fun k : Fin n => 2 * k.val = n)
    let S3 := Finset.univ.filter (fun k : Fin n => 8 * k.val = 3 * n)
    let S5 := Finset.univ.filter (fun k : Fin n => 8 * k.val = 5 * n)
    have hunion : Finset.univ.filter (fun k : Fin n => isHitRay n k) = S2 ∪ (S3 ∪ S5) := by
      ext k
      dsimp only [S2, S3, S5]
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_filter]
      simp [isHitRay]
    have hd1 : Disjoint S2 (S3 ∪ S5) := by
      rw [Finset.disjoint_left]
      intro k hk2 hk35
      simp only [S2, S3, S5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk2 hk35
      omega
    have hd2 : Disjoint S3 S5 := by
      rw [Finset.disjoint_left]
      intro k hk3 hk5
      simp only [S3, S5, Finset.mem_filter, Finset.mem_univ, true_and] at hk3 hk5
      omega
    rw [hunion, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    have hS2 : S2.card = if n % 2 = 0 then 1 else 0 := by
      split_ifs with hmod
      · have hsub : S2 = {⟨n / 2, by omega⟩} := by
          ext k; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsub, Finset.card_singleton]
      · have hemp : S2 = ∅ := by
          ext k; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hemp, Finset.card_empty]
    have hS3 : S3.card = if n % 8 = 0 then 1 else 0 := by
      split_ifs with hmod
      · have hsub : S3 = {⟨3 * n / 8, by omega⟩} := by
          ext k; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsub, Finset.card_singleton]
      · have hemp : S3 = ∅ := by
          ext k; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hemp, Finset.card_empty]
    have hS5 : S5.card = if n % 8 = 0 then 1 else 0 := by
      split_ifs with hmod
      · have hsub : S5 = {⟨5 * n / 8, by omega⟩} := by
          ext k; simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsub, Finset.card_singleton]
      · have hemp : S5 = ∅ := by
          ext k; simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hemp, Finset.card_empty]
    rw [hS2, hS3, hS5]
    split_ifs <;> omega
  rw [hprod]
  split_ifs at hhit_card ⊢ <;> omega

end OMA.P_oeis_a338423_R1_H1

theorem OMA.solution : OMA.R_oeis_a338423_R1.H1 := by
  intro n hn3 _
  have hn : 0 < n := by omega
  refine ⟨OMA.P_oeis_a338423_R1_H1.rayEdges_finite hn, ?_⟩
  classical
  -- Choose T(j, k) for each ray (j, k)
  choose T hT0 hTv hTall using fun (p : Fin 4 × Fin n) =>
    OMA.P_oeis_a338423_R1_H1.exists_tMax p.1 p.2
  let Good := Finset.univ.filter (fun p : Fin 4 × Fin n =>
    ¬ OMA.P_oeis_a338423_R1_H1.isHitRay n p.2)
  let tail : Fin 4 × Fin n → Set ℂ := fun p =>
    OMA.P_oeis_a338423_R1_H1.rayMap p.1 p.2 '' Set.Ioi (T p)
  have hset_eq : {e ∈ OMA.S_oeis_a338423.rayEdges n | ¬ Bornology.IsBounded e} =
      tail '' (Good : Set (Fin 4 × Fin n)) := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Good, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he_mem, he_unb⟩
      -- Show e intersects some tail p for p ∈ Good, because s \ ⋃_{p ∈ Good} tail p is bounded!
      have hcore_bdd : Bornology.IsBounded
          (OMA.S_oeis_a338423.drawing n \ ⋃ (p : Fin 4 × Fin n) (_ : ¬ OMA.P_oeis_a338423_R1_H1.isHitRay n p.2), tail p) := by
        have hsub : OMA.S_oeis_a338423.drawing n \
            ⋃ (p : Fin 4 × Fin n) (_ : ¬ OMA.P_oeis_a338423_R1_H1.isHitRay n p.2), tail p ⊆
            ⋃ (p : Fin 4 × Fin n),
              if OMA.P_oeis_a338423_R1_H1.isHitRay n p.2
              then OMA.S_oeis_a338423.trace p.1 p.2
              else OMA.P_oeis_a338423_R1_H1.rayMap p.1 p.2 '' Set.Icc 0 (T p) := by
          rintro z ⟨⟨j, k, hjk⟩, hnot_tail⟩
          refine Set.mem_iUnion.mpr ⟨(j, k), ?_⟩
          split_ifs with hh
          · exact hjk
          · rw [OMA.P_oeis_a338423_R1_H1.trace_eq_Ici_of_not_hit hn j k hh] at hjk
            obtain ⟨t, ht0, rfl⟩ := hjk
            refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
            by_contra hgt
            push Not at hgt
            exact hnot_tail (Set.mem_iUnion₂.mpr ⟨(j, k), hh, t, hgt, rfl⟩)
        refine Bornology.IsBounded.subset ?_ hsub
        rw [Bornology.isBounded_iUnion]
        intro p
        split_ifs with hh
        · exact OMA.P_oeis_a338423_R1_H1.trace_isBounded_of_hit hn p.1 p.2 hh
        · exact (isCompact_Icc.image (OMA.P_oeis_a338423_R1_H1.rayMap_continuous p.1 p.2)).isBounded
      have hex : ∃ p : Fin 4 × Fin n, ¬ OMA.P_oeis_a338423_R1_H1.isHitRay n p.2 ∧
          (e ∩ tail p).Nonempty := by
        by_contra hno
        push Not at hno
        apply he_unb
        apply hcore_bdd.subset
        intro z hz
        obtain ⟨x, hx, rfl⟩ := he_mem
        refine ⟨(connectedComponentIn_subset _ _ hz).1, ?_⟩
        intro hmem_u
        obtain ⟨p, hnh, hzt⟩ := Set.mem_iUnion₂.mp hmem_u
        exact Set.not_nonempty_iff_eq_empty.mpr (hno p hnh) ⟨z, hz, hzt⟩
      obtain ⟨p, hnh, z, hze, hzt⟩ := hex
      have htail_comp := OMA.P_oeis_a338423_R1_H1.tail_is_component hn p.1 p.2 hnh
        (hT0 p) (hTv p) (hTall p)
      obtain ⟨x, hx, rfl⟩ := he_mem
      obtain ⟨y, hy, hyeq⟩ := htail_comp.1
      have hcc_eq : connectedComponentIn (OMA.S_oeis_a338423.drawing n \ OMA.S_oeis_a338423.vertices n) x =
          tail p := by
        dsimp only [tail] at hzt ⊢
        rw [← hyeq] at hzt ⊢
        have h1 := connectedComponentIn_eq hze
        have h2 := connectedComponentIn_eq hzt
        exact h1.trans h2.symm
      exact ⟨p, hnh, hcc_eq.symm⟩
    · rintro ⟨p, hnh, rfl⟩
      exact OMA.P_oeis_a338423_R1_H1.tail_is_component hn p.1 p.2 hnh (hT0 p) (hTv p) (hTall p)
  have hinj : Set.InjOn tail (Good : Set (Fin 4 × Fin n)) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    by_contra hne
    have hz1 : OMA.P_oeis_a338423_R1_H1.rayMap p1.1 p1.2 (T p1 + 1) ∈ tail p1 :=
      ⟨T p1 + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
    rw [heq] at hz1
    obtain ⟨t2, ht2, heq2⟩ := hz1
    have hmem2 : OMA.P_oeis_a338423_R1_H1.rayMap p1.1 p1.2 (T p1 + 1) ∈
        OMA.S_oeis_a338423.trace p2.1 p2.2 := by
      rw [OMA.P_oeis_a338423_R1_H1.trace_eq_Ici_of_not_hit hn p2.1 p2.2 hp2]
      exact ⟨t2, Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp ht2, hT0 p2]), heq2⟩
    exact OMA.P_oeis_a338423_R1_H1.tail_not_mem_other_trace hn hne hp1
      (by linarith [hT0 p1]) (hTall p1 (T p1 + 1) (by linarith)) hmem2
  rw [hset_eq, hinj.ncard_image, Set.ncard_coe_finset]
  exact OMA.P_oeis_a338423_R1_H1.card_not_hit_rays hn3
