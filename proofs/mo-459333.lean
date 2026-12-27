import OMAStatements.S_mo_459333

section

open OMA.S_mo_459333 Complex Matrix

namespace P459333

theorem ode (a : ℝ) (f : ℝ → ℂ) (hf : ∀ φ, HasDerivAt f (I * a * f φ) φ) (φ : ℝ) :
    f φ = exp (I * φ * a) * f 0 := by
  have hg : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => exp (-(I * a) * φ) * f φ) 0 φ := fun φ =>
    ((show HasDerivAt (fun φ : ℝ => -(I * a) * (φ : ℂ)) (-(I * a) * 1) φ from
      (ofRealCLM.hasDerivAt (x := φ)).const_mul _).cexp.mul (hf φ)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun φ => (hg φ).differentiableAt) (fun φ => (hg φ).deriv) φ 0
  simp only [ofReal_zero, mul_zero, exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← exp_add, show I * φ * a + -(I * a) * φ = 0 by ring, exp_zero, one_mul]

theorem wr_app (u v : List Bool) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe]

theorem mon_app (k : ℕ) (u v : List (Fin 2 × Bool)) : mon k (u ++ v) = mon k u * mon k v := by
  simp [mon]

theorem mon_diag (k : ℕ) (w : List Bool) :
    mon k (w.map fun c => ((0 : Fin 2), c)) = diagonal fun j => lam k j ^ writhe w := by
  induction w with
  | nil => simp [mon, writhe]
  | cons b w ih =>
    simp only [mon, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, show B k (0, b) = halfMon k b by simp [B], halfMon, diagonal_mul_diagonal]
    congr 1
    funext j
    have : lam k j ≠ 0 := mul_ne_zero (by fin_cases j <;> simp [sgn]) (exp_ne_zero _)
    cases b <;> simp [writhe, zpow_add₀ this]

end P459333

open P459333 in
theorem OMA.solution : type_of% @OMA.S_mo_459333.main := by
  intro k hk
  have hk2C : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  set x : ℝ := Real.pi / (k + 2) with hx
  have hs : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by norm_cast; omega))).ne'
  set t : ℂ := exp (I * Real.pi / (2 * (k + 2))) with ht
  have t0 : t ≠ 0 := exp_ne_zero _
  have t2 : t ^ 2 = exp (x * I) := by
    rw [ht, ← exp_nat_mul, hx]
    congr 1
    push_cast
    field
  have hd : 2 * cos (x : ℂ) = (t ^ 4 + 1) / t ^ 2 := by
    rw [two_cos, neg_mul, Complex.exp_neg, ← t2]
    field
  have hprim : IsPrimitiveRoot (t ^ 4) (k + 2) := by
    convert isPrimitiveRoot_exp (k + 2) (by omega) using 1
    rw [ht, ← exp_nat_mul]
    congr 1
    push_cast
    field
  have s0 : t ^ 4 + 1 ≠ 0 := fun e => by
    have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one 2 (by linear_combination (t ^ 4 - 1) * e))
    omega
  have l1 : lam k 1 = t := by
    simp only [lam, expo, h, sgn, ht]
    rw [show (![-1, 1] : Fin 2 → ℂ) 1 = 1 from rfl, one_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  have l0 : lam k 0 = -(t ^ 3)⁻¹ := by
    simp only [lam, expo, h, sgn]
    rw [show (![-1, 1] : Fin 2 → ℂ) 0 = -1 from rfl, neg_one_mul, ht, ← exp_nat_mul,
      ← Complex.exp_neg]
    congr 2
    push_cast
    field_simp
    norm_num
  have th : theta k = t ^ 3 := by
    simp only [theta, h]
    rw [ht, ← exp_nat_mul]
    congr 1
    push_cast
    field
  have hq : ∀ (n : ℕ) (c : ℝ), Real.sin (n * x) = c * Real.sin x → qd k n = c := fun n c e => by
    rw [qd, mul_div_assoc, ← hx, e, mul_div_assoc, div_self hs, mul_one]
  have q1 : qd k 1 = 1 := by simpa using hq 1 1 (by simp)
  have q2 : qd k 2 = (t ^ 4 + 1) / t ^ 2 := by
    rw [hq 2 (2 * Real.cos x) (by push_cast; rw [Real.sin_two_mul]; ring)]
    push_cast [hd]
    rfl
  have q3 : qd k 3 = (t ^ 8 + t ^ 4 + 1) / t ^ 4 := by
    rw [hq 3 ((2 * Real.cos x) ^ 2 - 1) (by
      push_cast
      rw [Real.sin_three_mul]
      linear_combination (-4 * Real.sin x) * Real.sin_sq_add_cos_sq x)]
    push_cast [hd]
    field
  have q4 : qd k 4 = (t ^ 12 + t ^ 8 + t ^ 4 + 1) / t ^ 6 := by
    rw [hq 4 ((2 * Real.cos x) ^ 3 - 2 * (2 * Real.cos x)) (by
      push_cast
      rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, Real.sin_two_mul, Real.sin_two_mul,
        Real.cos_two_mul]
      ring)]
    push_cast [hd]
    field
  have M : (∀ i, B k (i, true) = t⁻¹ ^ 2 • B k (i, false) + (t - t⁻¹ ^ 3) • (1 : Matrix _ _ ℂ)) ∧
      fus k * fus k = 1 ∧
      B k (0, true) * B k (1, true) * B k (0, true) = B k (1, true) * B k (0, true) * B k (1, true) ∧
      (∀ i b, B k (i, b) * B k (i, !b) = 1) ∧
      ∀ i, lam k 1 • B k (i, true) - (lam k 1)⁻¹ • B k (i, false) =
        (lam k 1 ^ 2 - (lam k 1)⁻¹ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨fun i => ?_, ?_, ?_, fun i b => ?_, fun i => ?_⟩ <;> ext r c <;> (try fin_cases i) <;>
      (try cases b) <;> fin_cases r <;> fin_cases c <;>
      simp [B, halfMon, fus, diagonal_fin_two, l1, l0, q2] <;> field
  refine ⟨fun j f hf => ⟨?_, ?_⟩, M.2, ⟨?_, ?_, ?_, ?_, ?_, fun b => ?_, ?_, ?_⟩, ?_⟩
  · rw [ode _ f hf, lam]; ring
  · rw [ode _ f hf, lam, mul_inv, show (sgn j)⁻¹ = sgn j by fin_cases j <;> simp [sgn],
      ← Complex.exp_neg, ofReal_neg, mul_neg, neg_mul]
    ring
  · intro u v
    simp only [link3, List.map_append, wr_app, mon_app]
    rw [trace_mul_comm, add_comm (writhe _)]
  · intro u v i b
    have h1 : mon k [(i, b), (i, !b)] = 1 := by simp [mon, M.2.2.2.1]
    have h2 : writhe [b, !b] = 0 := by cases b <;> simp [writhe]
    simp only [link3, List.map_append, wr_app, mon_app, h1, List.map_cons, List.map_nil, h2,
      mul_one, add_zero]
  · intro u v
    have h1 : mon k [(0, true), (1, true), (0, true)] = mon k [(1, true), (0, true), (1, true)] := by
      simpa [mon, mul_assoc] using M.2.2.1
    simp only [link3, List.map_append, mon_app, h1, List.map_cons, List.map_nil]
  · intro w b
    have h2 : (w.map fun c => ((0 : Fin 2), c)).map Prod.snd = w := by simp [Function.comp_def]
    simp only [link3, link2, List.map_append, wr_app, mon_app, h2, mon_diag, trace_fin_two,
      diagonal_mul, l1, th, neg_add, zpow_add₀ t0, zpow_add₀ (pow_ne_zero 3 t0)]
    generalize (t ^ 3) ^ (-writhe w) = P
    generalize lam k 0 ^ writhe w = Q
    generalize t ^ writhe w = R
    cases b <;> simp [mon, writhe, B, halfMon, fus, diagonal_fin_two, l1, l0, q1, q2, q3, q4] <;>
      field
  · intro u v i
    have h1 : ∀ b, mon k [(i, b)] = B k (i, b) := fun b => by simp [mon]
    simp only [link3, List.map_append, wr_app, mon_app, h1, M.1, List.map_cons, List.map_nil,
      show writhe [false] = -1 by simp [writhe], show writhe [true] = 1 by simp [writhe], l1, th,
      neg_add, neg_neg, zpow_add₀ t0, zpow_add₀ (pow_ne_zero 3 t0), zpow_one, _root_.zpow_neg_one,
      mul_add, add_mul, Matrix.mul_smul, smul_mul, mul_one, trace_add, trace_smul, smul_eq_mul]
    field
  · cases b <;> simp [link2, writhe, l1, l0, th, q1, q2, q3] <;> field
  · simp [link2, writhe, q1, q2, q3]
    field
  · simp [link3, writhe, mon, q2, q4]
    field
  · have key : (link2 k [true, true, true] - link2 k [false, false, false]) * t ^ 18 =
        ((t ^ 4) ^ 3 - 1) * ((t ^ 4) ^ 2 - 1) * ((t ^ 4) ^ 4 - 1) := by
      simp [link2, writhe, l1, l0, th, q1, q3]
      field
    rw [← sub_eq_zero, ← mul_eq_zero_iff_right (pow_ne_zero 18 t0), key]
    simp only [mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ((e | e) | e) <;> have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one _ e) <;>
        omega
    · intro e
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      exacts [.inl (.inl hprim.pow_eq_one), .inr hprim.pow_eq_one]

end
