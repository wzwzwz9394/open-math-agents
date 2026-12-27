import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @seionwon
-- H4 := ∀ (l : ℕ) [Fact l.Prime], l = 5 ∨ l = 7 →   ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[l], A.det = 1 →     (∃ n : ℕ, 0 < n ∧ (A ^ n).trace = 2) → A.trace ≠ 2 → PadicInt.toZMod A.trace ≠ 2

private lemma sq_eq_trace_smul_sub_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma trace_pow_add_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    (A ^ (k + 2)).trace = A.trace * (A ^ (k + 1)).trace - (A ^ k).trace := by
  have hsq := sq_eq_trace_smul_sub_one A hdet
  have hpow : A ^ (k + 2) = A.trace • A ^ (k + 1) - A ^ k := by
    calc
      A ^ (k + 2) = A ^ k * A ^ 2 := pow_add A k 2
      _ = A ^ k * (A.trace • A - 1) := by rw [hsq]
      _ = A.trace • (A ^ k * A) - A ^ k := by rw [mul_sub, mul_smul_comm, mul_one]
      _ = A.trace • A ^ (k + 1) - A ^ k := by rw [← pow_succ]
  rw [hpow]
  simp [Matrix.trace_fin_two]

private lemma trace_pow_sub_two_rec {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    (A ^ (k + 2)).trace - 2 =
      2 * ((A ^ (k + 1)).trace - 2) - ((A ^ k).trace - 2) +
      2 * (A.trace - 2) + (A.trace - 2) * ((A ^ (k + 1)).trace - 2) := by
  rw [trace_pow_add_two A hdet k]
  ring

private lemma trace_pow_sub_two_mod_sq {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    ∃ r : R, (A ^ k).trace - 2 = (k : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r := by
  suffices h : ∀ n : ℕ,
      (∃ r0 : R, (A ^ n).trace - 2 = (n : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r0) ∧
      (∃ r1 : R, (A ^ (n + 1)).trace - 2 =
        ((n + 1 : ℕ) : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r1) from
    (h k).1
  intro n
  induction n with
  | zero =>
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · simp
    · simp
  | succ n ih =>
    rcases ih with ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩
    refine ⟨⟨r1, hr1⟩, ⟨2 * r1 - r0 + ((n + 1 : ℕ) : R) ^ 2 + (A.trace - 2) * r1, ?_⟩⟩
    rw [trace_pow_sub_two_rec A hdet n, hr0, hr1]
    push_cast
    ring

private lemma trace_pow_five_sub_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    let y := A.trace - 2
    (A ^ 5).trace - 2 = 25 * y + 50 * y ^ 2 + 35 * y ^ 3 + 10 * y ^ 4 + y ^ 5 := by
  intro y
  have h0 : (A ^ 0).trace - 2 = 0 := by simp
  have h1 : (A ^ 1).trace - 2 = y := by simp [y]
  have h2 : (A ^ 2).trace - 2 = 4 * y + y ^ 2 := by
    rw [trace_pow_sub_two_rec A hdet 0, h0, h1]; ring
  have h3 : (A ^ 3).trace - 2 = 9 * y + 6 * y ^ 2 + y ^ 3 := by
    rw [trace_pow_sub_two_rec A hdet 1, h1, h2]; ring
  have h4 : (A ^ 4).trace - 2 = 16 * y + 20 * y ^ 2 + 8 * y ^ 3 + y ^ 4 := by
    rw [trace_pow_sub_two_rec A hdet 2, h2, h3]; ring
  rw [trace_pow_sub_two_rec A hdet 3, h3, h4]; ring

private lemma trace_pow_seven_sub_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    let y := A.trace - 2
    (A ^ 7).trace - 2 =
      49 * y + 196 * y ^ 2 + 294 * y ^ 3 + 210 * y ^ 4 + 77 * y ^ 5 + 14 * y ^ 6 + y ^ 7 := by
  intro y
  have h0 : (A ^ 0).trace - 2 = 0 := by simp
  have h1 : (A ^ 1).trace - 2 = y := by simp [y]
  have h2 : (A ^ 2).trace - 2 = 4 * y + y ^ 2 := by
    rw [trace_pow_sub_two_rec A hdet 0, h0, h1]; ring
  have h3 : (A ^ 3).trace - 2 = 9 * y + 6 * y ^ 2 + y ^ 3 := by
    rw [trace_pow_sub_two_rec A hdet 1, h1, h2]; ring
  have h4 : (A ^ 4).trace - 2 = 16 * y + 20 * y ^ 2 + 8 * y ^ 3 + y ^ 4 := by
    rw [trace_pow_sub_two_rec A hdet 2, h2, h3]; ring
  have h5 : (A ^ 5).trace - 2 = 25 * y + 50 * y ^ 2 + 35 * y ^ 3 + 10 * y ^ 4 + y ^ 5 := by
    rw [trace_pow_sub_two_rec A hdet 3, h3, h4]; ring
  have h6 : (A ^ 6).trace - 2 =
      36 * y + 105 * y ^ 2 + 112 * y ^ 3 + 54 * y ^ 4 + 12 * y ^ 5 + y ^ 6 := by
    rw [trace_pow_sub_two_rec A hdet 4, h4, h5]; ring
  rw [trace_pow_sub_two_rec A hdet 5, h5, h6]; ring

private lemma dvd_of_toZMod_eq_zero {l : ℕ} [Fact l.Prime] {y : ℤ_[l]}
    (hy : PadicInt.toZMod y = 0) : (l : ℤ_[l]) ∣ y := by
  have hker : y ∈ RingHom.ker (PadicInt.toZMod : ℤ_[l] →+* ZMod l) := hy
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  exact hker

private lemma one_add_p_mul_ne_zero {l : ℕ} [Fact l.Prime] (w : ℤ_[l]) :
    (1 : ℤ_[l]) + (l : ℤ_[l]) * w ≠ 0 := by
  intro h
  have h0 := congrArg (PadicInt.toZMod : ℤ_[l] →+* ZMod l) h
  simp at h0

private lemma pow_l_step {l : ℕ} [Fact l.Prime] (hl : l = 5 ∨ l = 7)
    (A : Matrix (Fin 2) (Fin 2) ℤ_[l]) (hdet : A.det = 1)
    (htr : A.trace ≠ 2) (hmod : PadicInt.toZMod A.trace = 2) :
    (A ^ l).trace ≠ 2 ∧ PadicInt.toZMod (A ^ l).trace = 2 := by
  have hy0 : A.trace - 2 ≠ 0 := sub_ne_zero.mpr htr
  have hymod : PadicInt.toZMod (A.trace - 2) = 0 := by
    rw [map_sub, map_ofNat, hmod, sub_self]
  obtain ⟨z, hz⟩ := dvd_of_toZMod_eq_zero hymod
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[l],
      (A ^ l).trace - 2 = (l : ℤ_[l]) ^ 2 * (A.trace - 2) * (1 + (l : ℤ_[l]) * w) := by
    rcases hl with rfl | rfl
    · refine ⟨2 * z + 7 * z ^ 2 + 10 * z ^ 3 + 5 * z ^ 4, ?_⟩
      have hf := trace_pow_five_sub_two A hdet
      dsimp only at hf
      rw [hf, hz]
      ring
    · refine ⟨4 * z + 42 * z ^ 2 + 210 * z ^ 3 + 539 * z ^ 4 + 686 * z ^ 5 + 343 * z ^ 6, ?_⟩
      have hf := trace_pow_seven_sub_two A hdet
      dsimp only at hf
      rw [hf, hz]
      ring
  have hpne : (l : ℤ_[l]) ^ 2 ≠ 0 := pow_ne_zero 2 PadicInt.prime_p.ne_zero
  have hu : (1 : ℤ_[l]) + (l : ℤ_[l]) * w ≠ 0 := one_add_p_mul_ne_zero w
  refine ⟨?_, ?_⟩
  · intro hEq
    have h0 : (A ^ l).trace - 2 = 0 := sub_eq_zero.mpr hEq
    rw [hw] at h0
    exact mul_ne_zero (mul_ne_zero hpne hy0) hu h0
  · have hsub : PadicInt.toZMod ((A ^ l).trace - 2) = 0 := by
      rw [hw]
      simp [hymod]
    rw [map_sub, map_ofNat] at hsub
    exact sub_eq_zero.mp hsub

private lemma trace_pow_ne_two_of_not_dvd {l : ℕ} [Fact l.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ_[l]) (hdet : A.det = 1)
    (htr : A.trace ≠ 2) (hmod : PadicInt.toZMod A.trace = 2)
    {n : ℕ} (hndiv : ¬ l ∣ n) :
    (A ^ n).trace ≠ 2 := by
  intro hAn
  obtain ⟨r, hr⟩ := trace_pow_sub_two_mod_sq A hdet n
  have h0 : (A.trace - 2) * ((n : ℤ_[l]) ^ 2 + (A.trace - 2) * r) = 0 := by
    have hsub : (A ^ n).trace - 2 = 0 := sub_eq_zero.mpr hAn
    rw [hr] at hsub
    linear_combination hsub
  have hfac : (n : ℤ_[l]) ^ 2 + (A.trace - 2) * r = 0 :=
    (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr htr)
  have hmod0 := congrArg (PadicInt.toZMod : ℤ_[l] →+* ZMod l) hfac
  have hymod : PadicInt.toZMod (A.trace - 2) = 0 := by
    rw [map_sub, map_ofNat, hmod, sub_self]
  have hsq0 : (n : ZMod l) ^ 2 = 0 := by
    simpa only [map_add, map_pow, map_natCast, map_mul, map_zero, hymod, zero_mul, add_zero]
      using hmod0
  have hn0 : (n : ZMod l) = 0 := by rwa [sq, mul_self_eq_zero] at hsq0
  exact hndiv ((ZMod.natCast_eq_zero_iff n l).mp hn0)

private lemma trace_pow_ne_two {l : ℕ} [Fact l.Prime] (hl : l = 5 ∨ l = 7) :
    ∀ n : ℕ, 0 < n → ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[l],
      A.det = 1 → A.trace ≠ 2 → PadicInt.toZMod A.trace = 2 → (A ^ n).trace ≠ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A hdet htr hmod
    by_cases hdiv : l ∣ n
    · obtain ⟨k, rfl⟩ := hdiv
      have hl1 : 1 < l := (Fact.out : l.Prime).one_lt
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left hn
      have hk_lt : k < l * k := lt_mul_of_one_lt_left hk_pos hl1
      obtain ⟨htr', hmod'⟩ := pow_l_step hl A hdet htr hmod
      have hdet' : (A ^ l).det = 1 := by rw [Matrix.det_pow, hdet, one_pow]
      rw [pow_mul]
      exact ih k hk_lt hk_pos (A ^ l) hdet' htr' hmod'
    · exact trace_pow_ne_two_of_not_dvd A hdet htr hmod hdiv

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro l _ hl A hdet ⟨n, hn, hAn⟩ htr hmod
  exact trace_pow_ne_two hl n hn A hdet htr hmod hAn
