import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1

-- Step two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H1.R1.H2: support 10-11 boundary core
-- Credit: @PythonProgrammer77
-- Source: Fourier/Parseval and Gowers-U2 helper lemmas adapted from
--   https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H1.R1.lean (@justinehler)

namespace SupportTenElevenProof

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

/-! ### Part 1: Basic F2, character, Parseval, and Gowers-U2 infrastructure -/

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

private lemma card_F2 : Fintype.card F2 = 25 := by
  simp [F2]

private lemma card_univ_erase_zero : (Finset.univ.erase (0 : F2)).card = 24 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2)), Finset.card_univ, card_F2]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : ω ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold ω at him
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I] at him
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.one_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma omega_pow_mod (n : ℕ) : ω ^ (n % 5) = ω ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma omega_pow_add (a b : ZMod 5) : ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [ZMod.val_add, omega_pow_mod, pow_add]

private lemma star_omega_pow (a : ZMod 5) : star (ω ^ a.val) = ω ^ (-a).val := by
  have hstar_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]
    norm_num
  have h1 : star (ω ^ a.val) * ω ^ a.val = 1 := by
    rw [star_pow, ← mul_pow, hstar_mul, one_pow]
  have h2 : ω ^ a.val * ω ^ (-a).val = 1 := by
    rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  calc star (ω ^ a.val)
      = star (ω ^ a.val) * (ω ^ a.val * ω ^ (-a).val) := by rw [h2, mul_one]
    _ = (star (ω ^ a.val) * ω ^ a.val) * ω ^ (-a).val := by ring
    _ = ω ^ (-a).val := by rw [h1, one_mul]

private lemma sum_omega_zmod (a : ZMod 5) :
    (∑ c : ZMod 5, ω ^ (c * a).val) = if a = 0 then (5 : ℂ) else 0 := by
  have hgeom : (1 : ℂ) + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4) = 0 := by
      linear_combination omega_pow_five
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_ne_one)
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hbij : (∑ c : ZMod 5, ω ^ (c * a).val) = ∑ d : ZMod 5, ω ^ d.val := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c => ω ^ (c * a).val) (fun d => ω ^ d.val) fun _ => rfl
    rw [hbij]
    change (∑ d : Fin 5, ω ^ d.val) = 0
    rw [Fin.sum_univ_five]
    change ω ^ (0 : ℕ) + ω ^ (1 : ℕ) + ω ^ (2 : ℕ) + ω ^ (3 : ℕ) + ω ^ (4 : ℕ) = 0
    simp only [pow_zero, pow_one]
    exact hgeom

private lemma sum_omega_F2 (z : F2) :
    (∑ v : F2, ω ^ (dot v z).val) = if z = 0 then (25 : ℂ) else 0 := by
  have hsplit :
      (∑ v : F2, ω ^ (dot v z).val) =
        (∑ a : ZMod 5, ω ^ (a * z 0).val) * (∑ b : ZMod 5, ω ^ (b * z 1).val) := by
    rw [Fintype.sum_equiv f2Equiv
      (fun v => ω ^ (dot v z).val)
      (fun p : ZMod 5 × ZMod 5 => ω ^ (p.1 * z 0).val * ω ^ (p.2 * z 1).val)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · intro v
      simp only [f2Equiv, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, omega_pow_add]
  rw [hsplit, sum_omega_zmod, sum_omega_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · simp only [hz, ↓reduceIte]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma dot_add (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]
  ring

private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]
  ring

private lemma dot_neg (v x : F2) : dot v (-x) = -dot v x := by
  simp only [dot, Fin.sum_univ_two, Pi.neg_apply]
  ring

private lemma dot_smul (v : F2) (c : ZMod 5) (x : F2) : dot v (c • x) = c * dot v x := by
  simp only [dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2,
          g x * star (g y) * ω ^ (dot v (x - y)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [star_mul]
        calc g x * ω ^ (dot v x).val * (star (ω ^ (dot v y).val) * star (g y))
            = g x * star (g y) * (ω ^ (dot v x).val * ω ^ (-dot v y).val) := by
              rw [star_omega_pow]; ring
          _ = g x * star (g y) * ω ^ (dot v (x - y)).val := by
              rw [← omega_pow_add, dot_sub]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, ω ^ (dot v (x - y)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : F2, ∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0) := by
        simp_rw [sum_omega_F2]
    _ = 25 * ∑ x : F2, g x * star (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro y _ hne
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro hx; exact absurd (Finset.mem_univ x) hx

private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2

private noncomputable def autocorr (ψ : F2 → ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2

private noncomputable def Q (ψ : F2 → ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2

private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x

private noncomputable def ac (g : F2 → ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)

private lemma autocorr_zero (ψ : F2 → ℂ) : autocorr ψ 0 = P2 ψ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_zero]; ring

private lemma autocorr_nonneg (ψ : F2 → ℂ) (u : F2) : 0 ≤ autocorr ψ u :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma autocorr_neg (ψ : F2 → ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  have h : x + -u + u = x := by abel
  rw [h, mul_comm]

private lemma autocorr_sum (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, autocorr ψ u) = 1 := by
  calc ∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
      = ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := Finset.sum_comm
    _ = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [← hψ]
        exact Fintype.sum_equiv (Equiv.addLeft x)
          (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
    _ = 1 := by simp_rw [one_mul]; exact hψ

private lemma sum_pow4_dft (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4) =
      25 * ∑ h : F2, ‖ac g h‖ ^ 2 := by
  have hsq : ∀ v : F2,
      ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        ∑ h : F2, ac g h * ω ^ (dot v h).val := by
    intro v
    have hnorm : ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
        (∑ y : F2, g y * ω ^ (dot v y).val) * star (∑ x : F2, g x * ω ^ (dot v x).val) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, star_sum, Finset.sum_mul]
    calc (∑ y : F2, g y * ω ^ (dot v y).val * ∑ x : F2, star (g x * ω ^ (dot v x).val))
        = ∑ y : F2, ∑ x : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul, star_omega_pow]
          calc g y * ω ^ (dot v y).val * (ω ^ (-dot v x).val * star (g x))
              = g y * star (g x) * (ω ^ (dot v y).val * ω ^ (-dot v x).val) := by ring
            _ = g y * star (g x) * ω ^ (dot v (y - x)).val := by rw [← omega_pow_add, dot_sub]
      _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
      _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
            (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
            fun h => by simp).symm
      _ = ∑ h : F2, ∑ x : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := Finset.sum_comm
      _ = ∑ h : F2, ac g h * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun h _ => ?_
          unfold ac; rw [Finset.sum_mul]
  have hlhs : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    rw [← hsq v, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [hlhs]
  exact parseval_F2 (ac g)

private lemma purity_eq_gowers (ψ : F2 → ℂ) :
    purity ψ = Q ψ +
      ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
        ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
  have hu : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) =
        25 * ∑ h : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2,
        W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
      intro v; unfold W; refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew]
    exact sum_pow4_dft (fun x => star (ψ (x + u)) * ψ x)
  have hsum : purity ψ =
      ∑ u : F2, ∑ h : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 = _
    simp_rw [hu, ← Finset.mul_sum]
    ring
  have hac_zero_u : ∀ h : F2,
      ‖ac (fun x => star (ψ (x + 0)) * ψ x) h‖ ^ 2 = autocorr ψ h ^ 2 := by
    intro h
    have hval : ac (fun x => star (ψ (x + 0)) * ψ x) h = ((autocorr ψ h : ℝ) : ℂ) := by
      unfold ac autocorr
      have hterm : ∀ x : F2,
          (star (ψ (x + h + 0)) * ψ (x + h)) * star (star (ψ (x + 0)) * ψ x) =
            ((‖ψ (x + h)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [add_zero, add_zero, star_mul, star_star]
        have h1 : star (ψ (x + h)) * ψ (x + h) = ((‖ψ (x + h)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, h1, h2]
      simp_rw [hterm]
      push_cast; rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (autocorr_nonneg ψ h)]
  have hac_zero_h : ∀ u : F2,
      ‖ac (fun x => star (ψ (x + u)) * ψ x) 0‖ ^ 2 = autocorr ψ u ^ 2 := by
    intro u
    have hval : ac (fun x => star (ψ (x + u)) * ψ x) 0 = ((autocorr ψ u : ℝ) : ℂ) := by
      unfold ac autocorr
      have hterm : ∀ x : F2,
          (star (ψ (x + 0 + u)) * ψ (x + 0)) * star (star (ψ (x + u)) * ψ x) =
            ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [add_zero, star_mul, star_star]
        have h1 : star (ψ (x + u)) * ψ (x + u) = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (star (ψ (x + u)) * ψ x) * (star (ψ x) * ψ (x + u))
            = (star (ψ (x + u)) * ψ (x + u)) * (star (ψ x) * ψ x) := by ring
          _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
          _ = ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      simp_rw [hterm]
      push_cast; rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (autocorr_nonneg ψ u)]
  rw [hsum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2))]
  simp_rw [hac_zero_u]
  rw [← Finset.add_sum_erase _ (fun h => autocorr ψ h ^ 2) (Finset.mem_univ (0 : F2))]
  rw [autocorr_zero]
  have hsplit :
      (∑ u ∈ Finset.univ.erase (0 : F2), ∑ h : F2,
        ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
      (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
          ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2)), hac_zero_h u]
  rw [hsplit]
  unfold Q
  ring

private lemma neg_ne_self_F2 {u : F2} (hu : u ≠ 0) : -u ≠ u := by
  intro heq
  apply hu
  funext i
  have hi := congrFun heq i
  simp only [Pi.neg_apply] at hi
  have h2 : (2 : ZMod 5) * u i = 0 := by
    have : u i + u i = 0 := by linear_combination -hi
    linear_combination this
  have hinv : (3 : ZMod 5) * 2 = 1 := by decide
  calc u i = 1 * u i := (one_mul _).symm
    _ = ((3 : ZMod 5) * 2) * u i := by rw [hinv]
    _ = 3 * (2 * u i) := by ring
    _ = 0 := by rw [h2, mul_zero]

private lemma norm_ac_neg_shift (g : F2 → ℂ) (h : F2) : ‖ac g (-h)‖ = ‖ac g h‖ := by
  have hstar : ac g (-h) = star (ac g h) := by
    unfold ac
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-h)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, star_mul, star_star]
    have hx : x + -h + h = x := by abel
    rw [hx, mul_comm]
  rw [hstar, norm_star]

private lemma norm_ac_neg_u (ψ : F2 → ℂ) (u h : F2) :
    ‖ac (fun x => star (ψ (x + -u)) * ψ x) h‖ = ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ := by
  have hstar : ac (fun x => star (ψ (x + -u)) * ψ x) h =
      star (ac (fun x => star (ψ (x + u)) * ψ x) h) := by
    unfold ac
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, star_mul, star_star]
    have h1 : x + -u + u = x := by abel
    have h2 : x + -u + h + u = x + h := by abel
    have h3 : x + h + -u = x + -u + h := by abel
    rw [h1, h2, h3]
    ring
  rw [hstar, norm_star]

/-! ### Part 2: Canonical 12-element half-set of opposite shift pairs -/

private def Half : Finset F2 :=
  Finset.univ.filter fun u : F2 =>
    (u 0 = 1 ∨ u 0 = 2) ∨ (u 0 = 0 ∧ (u 1 = 1 ∨ u 1 = 2))

private lemma Half_card : Half.card = 12 := by decide

private lemma Half_ne_zero : ∀ u ∈ Half, u ≠ 0 := by decide

private lemma Half_disjoint_neg : Disjoint Half (Half.image Neg.neg) := by decide

private lemma Half_union_neg : Half ∪ Half.image Neg.neg = Finset.univ.erase (0 : F2) := by decide

private lemma mem_Half_or_neg {u : F2} (hu : u ≠ 0) : u ∈ Half ∨ -u ∈ Half := by
  have hmem : u ∈ Finset.univ.erase (0 : F2) := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
  rw [← Half_union_neg, Finset.mem_union] at hmem
  rcases hmem with h1 | h2
  · exact Or.inl h1
  · right
    rcases Finset.mem_image.mp h2 with ⟨v, hv, hvu⟩
    have : -u = v := by rw [← hvu, neg_neg]
    rw [this]; exact hv

private def diffRep (x y : F2) : F2 :=
  if y - x ∈ Half then y - x else x - y

private lemma diffRep_mem_Half {x y : F2} (hne : x ≠ y) : diffRep x y ∈ Half := by
  unfold diffRep
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rcases mem_Half_or_neg hsub with h1 | h2
  · rw [if_pos h1]; exact h1
  · split_ifs with h1
    · exact h1
    · have : -(y - x) = x - y := by abel
      rw [← this]; exact h2

private lemma diffRep_eq_or_neg (x y : F2) : diffRep x y = y - x ∨ diffRep x y = x - y := by
  unfold diffRep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sum_erase_zero_even {f : F2 → ℝ} (heven : ∀ u : F2, f (-u) = f u) :
    ∑ u ∈ Finset.univ.erase (0 : F2), f u = 2 * ∑ u ∈ Half, f u := by
  rw [← Half_union_neg, Finset.sum_union Half_disjoint_neg]
  have himg : ∑ u ∈ Half.image Neg.neg, f u = ∑ u ∈ Half, f u := by
    rw [Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
    exact Finset.sum_congr rfl fun u _ => heven u
  rw [himg]; ring

private lemma sum_erase_zero_even_nat {f : F2 → ℕ} (heven : ∀ u : F2, f (-u) = f u) :
    ∑ u ∈ Finset.univ.erase (0 : F2), f u = 2 * ∑ u ∈ Half, f u := by
  rw [← Half_union_neg, Finset.sum_union Half_disjoint_neg]
  have himg : ∑ u ∈ Half.image Neg.neg, f u = ∑ u ∈ Half, f u := by
    rw [Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
    exact Finset.sum_congr rfl fun u _ => heven u
  rw [himg]; ring

private lemma Q_ge_of_subset_Half (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (T : Finset F2) (hT : T ⊆ Half) (hTcard : T.card < 12) :
    P2 ψ ^ 2 + 4 * (∑ u ∈ T, autocorr ψ u ^ 2) +
      (2 / ((24 - 2 * T.card : ℕ) : ℝ)) * (1 - P2 ψ - 2 * ∑ u ∈ T, autocorr ψ u) ^ 2 ≤ Q ψ := by
  have hsum_all : ∑ u ∈ Half, autocorr ψ u = (1 - P2 ψ) / 2 := by
    have h1 := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
    rw [autocorr_zero, autocorr_sum ψ hψ, sum_erase_zero_even (autocorr_neg ψ)] at h1
    linarith only [h1]
  have hQ_half : Q ψ = P2 ψ ^ 2 + 4 * ∑ u ∈ Half, autocorr ψ u ^ 2 := by
    unfold Q
    rw [sum_erase_zero_even (fun u => by rw [autocorr_neg ψ u])]
    ring
  let R := Half \ T
  have hR_card : R.card = 12 - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT, Half_card]
  have hdisj : Disjoint T R := Finset.disjoint_sdiff
  have hunion : T ∪ R = Half := Finset.union_sdiff_of_subset hT
  have hsum1 : ∑ u ∈ R, autocorr ψ u = (1 - P2 ψ - 2 * ∑ u ∈ T, autocorr ψ u) / 2 := by
    have h := Finset.sum_union hdisj (f := autocorr ψ)
    rw [hunion, hsum_all] at h
    linarith only [h]
  have hsum2 : ∑ u ∈ Half, autocorr ψ u ^ 2 =
      (∑ u ∈ T, autocorr ψ u ^ 2) + ∑ u ∈ R, autocorr ψ u ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcs : (∑ u ∈ R, autocorr ψ u) ^ 2 ≤ (R.card : ℝ) * ∑ u ∈ R, autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum1, hR_card] at hcs
  have hpos : (0 : ℝ) < ((12 - T.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hTcard
  have h24 : ((24 - 2 * T.card : ℕ) : ℝ) = 2 * ((12 - T.card : ℕ) : ℝ) := by
    have : 24 - 2 * T.card = 2 * (12 - T.card) := by omega
    rw [this]; push_cast; ring
  rw [hQ_half, hsum2, h24]
  have hdiv : ((1 - P2 ψ - 2 * ∑ u ∈ T, autocorr ψ u) / 2) ^ 2 / ((12 - T.card : ℕ) : ℝ) ≤
      ∑ u ∈ R, autocorr ψ u ^ 2 := (div_le_iff₀ hpos).mpr (by linarith only [hcs])
  have hmul : 4 * (((1 - P2 ψ - 2 * ∑ u ∈ T, autocorr ψ u) / 2) ^ 2 / ((12 - T.card : ℕ) : ℝ)) =
      2 / (2 * ((12 - T.card : ℕ) : ℝ)) * (1 - P2 ψ - 2 * ∑ u ∈ T, autocorr ψ u) ^ 2 := by
    field_simp
    ring
  linarith only [hdiv, hmul]

private noncomputable def extraPair (ψ : F2 → ℂ) (u : F2) : ℝ :=
  2 * ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2

private lemma purity_ge_Q_add_extra_subset (ψ : F2 → ℂ) (T : Finset F2) (hT : T ⊆ Half) :
    Q ψ + ∑ u ∈ T, extraPair ψ u ≤ purity ψ := by
  rw [purity_eq_gowers ψ]
  have heven : ∀ u : F2,
      (∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + -u)) * ψ x) h‖ ^ 2) =
      ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    intro u
    exact Finset.sum_congr rfl fun h _ => by rw [norm_ac_neg_u ψ u h]
  rw [sum_erase_zero_even heven]
  have hsub :
      (∑ u ∈ T, extraPair ψ u) ≤
        2 * ∑ u ∈ Half, ∑ h ∈ Finset.univ.erase (0 : F2),
          ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    unfold extraPair
    rw [← Finset.mul_sum]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT
      (f := fun u => ∑ h ∈ Finset.univ.erase (0 : F2),
        ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hle]
  linarith only [hsub]

/-! ### Part 3: Universal phase-free 2*S2 - S1^2 lower bound on |ac g h|^2 -/

private lemma norm_sq_sum_ge_two_s2_sub_s1_sq {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℂ) :
    2 * (∑ x ∈ P, ‖f x‖ ^ 2) - (∑ x ∈ P, ‖f x‖) ^ 2 ≤ ‖∑ x ∈ P, f x‖ ^ 2 := by
  have hre : ‖∑ x ∈ P, f x‖ ^ 2 = ∑ x ∈ P, ∑ y ∈ P, (f x * star (f y)).re := by
    have h1 : ((‖∑ x ∈ P, f x‖ ^ 2 : ℝ) : ℂ) = (∑ x ∈ P, f x) * star (∑ y ∈ P, f y) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at h2
    rw [h2, star_sum, Finset.sum_mul]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
  have hterm : ∀ x ∈ P,
      2 * ‖f x‖ ^ 2 - ‖f x‖ * (∑ y ∈ P, ‖f y‖) ≤ ∑ y ∈ P, (f x * star (f y)).re := by
    intro x hx
    have hsplit_re := Finset.add_sum_erase P (fun y => (f x * star (f y)).re) hx
    rw [← hsplit_re]
    have hdiag : (f x * star (f x)).re = ‖f x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hdiag]
    have hoff : ∀ y ∈ P.erase x, -(‖f x‖ * ‖f y‖) ≤ (f x * star (f y)).re := by
      intro y _
      have h1 : |(f x * star (f y)).re| ≤ ‖f x * star (f y)‖ := Complex.abs_re_le_norm _
      have h2 : -(‖f x * star (f y)‖) ≤ (f x * star (f y)).re := neg_le_of_abs_le h1
      rw [norm_mul, norm_star] at h2
      exact h2
    have hsum_off : -(∑ y ∈ P.erase x, ‖f x‖ * ‖f y‖) ≤ ∑ y ∈ P.erase x, (f x * star (f y)).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hoff
    have hsplit : ∑ y ∈ P, ‖f y‖ = ‖f x‖ + ∑ y ∈ P.erase x, ‖f y‖ :=
      (Finset.add_sum_erase P (fun y => ‖f y‖) hx).symm
    rw [← Finset.mul_sum] at hsum_off
    rw [hsplit]
    linarith only [hsum_off, sq (‖f x‖)]
  have htot := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← sq] at htot
  rw [hre]
  exact htot

private lemma norm_ac_sq_ge_two_s2_sub_s1_sq (g : F2 → ℂ) (h : F2) (P : Finset F2)
    (hP : ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 → x ∈ P) :
    2 * (∑ x ∈ P, (‖g (x + h)‖ * ‖g x‖) ^ 2) - (∑ x ∈ P, ‖g (x + h)‖ * ‖g x‖) ^ 2 ≤
      ‖ac g h‖ ^ 2 := by
  have heq : ac g h = ∑ x ∈ P, g (x + h) * star (g x) := by
    unfold ac
    refine (Finset.sum_subset (Finset.subset_univ P) ?_).symm
    intro x _ hxP
    by_cases h1 : g x = 0
    · simp only [h1, star_zero, mul_zero]
    · by_cases h2 : g (x + h) = 0
      · simp only [h2, zero_mul]
      · exact absurd (hP x h2 h1) hxP
  rw [heq]
  have h1 := norm_sq_sum_ge_two_s2_sub_s1_sq P (fun x => g (x + h) * star (g x))
  have hn : ∀ x : F2, ‖g (x + h) * star (g x)‖ = ‖g (x + h)‖ * ‖g x‖ := fun x => by
    rw [norm_mul, norm_star]
  simp_rw [hn] at h1
  exact h1

/-! ### Part 4: No two empty parallel lines from Q < 49/625 -/

private lemma card_line_ker (ℓ : F2) (hℓ : ℓ ≠ 0) :
    (Finset.univ.filter fun u : F2 => dot ℓ u = 0).card = 5 := by
  have hne : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 := by
    by_contra h; push Not at h; apply hℓ; funext i; fin_cases i <;> [exact h.1; exact h.2]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  trans (Finset.univ : Finset (ZMod 5)).card
  swap
  · decide
  rcases hne with h0 | h1
  · refine Finset.card_bij (fun u _ => u 1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have hd₁ : ℓ 0 * u₁ 0 + ℓ 1 * u₁ 1 = 0 := by
        simpa [dot, Fin.sum_univ_two] using (Finset.mem_filter.mp hu₁).2
      have hd₂ : ℓ 0 * u₂ 0 + ℓ 1 * u₂ 1 = 0 := by
        simpa [dot, Fin.sum_univ_two] using (Finset.mem_filter.mp hu₂).2
      funext i; fin_cases i
      · have hmul : ℓ 0 * u₁ 0 = ℓ 0 * u₂ 0 := by
          rw [heq] at hd₁
          linear_combination hd₁ - hd₂
        exact mul_left_cancel₀ h0 hmul
      · exact heq
    · intro t _
      refine ⟨pair (-(ℓ 0)⁻¹ * (ℓ 1 * t)) t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [dot, Fin.sum_univ_two, pair, ↓reduceIte, Fin.isValue, one_ne_zero]
        calc ℓ 0 * (-(ℓ 0)⁻¹ * (ℓ 1 * t)) + ℓ 1 * t
            = -((ℓ 0 * (ℓ 0)⁻¹) * (ℓ 1 * t)) + ℓ 1 * t := by ring
          _ = -(1 * (ℓ 1 * t)) + ℓ 1 * t := by rw [mul_inv_cancel₀ h0]
          _ = 0 := by ring
      · simp [pair]
  · refine Finset.card_bij (fun u _ => u 0) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have hd₁ : ℓ 0 * u₁ 0 + ℓ 1 * u₁ 1 = 0 := by
        simpa [dot, Fin.sum_univ_two] using (Finset.mem_filter.mp hu₁).2
      have hd₂ : ℓ 0 * u₂ 0 + ℓ 1 * u₂ 1 = 0 := by
        simpa [dot, Fin.sum_univ_two] using (Finset.mem_filter.mp hu₂).2
      funext i; fin_cases i
      · exact heq
      · have hmul : ℓ 1 * u₁ 1 = ℓ 1 * u₂ 1 := by
          rw [heq] at hd₁
          linear_combination hd₁ - hd₂
        exact mul_left_cancel₀ h1 hmul
    · intro t _
      refine ⟨pair t (-(ℓ 1)⁻¹ * (ℓ 0 * t)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [dot, Fin.sum_univ_two, pair, ↓reduceIte, Fin.isValue, one_ne_zero]
        calc ℓ 0 * t + ℓ 1 * (-(ℓ 1)⁻¹ * (ℓ 0 * t))
            = ℓ 0 * t - (ℓ 1 * (ℓ 1)⁻¹) * (ℓ 0 * t) := by ring
          _ = ℓ 0 * t - 1 * (ℓ 0 * t) := by rw [mul_inv_cancel₀ h1]
          _ = 0 := by ring
      · simp [pair]

private lemma no_two_empty_lines (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hP2 : P2 ψ < 37 / 325) (hQ : Q ψ < 49 / 625) (ℓ : F2) (hℓ : ℓ ≠ 0) :
    4 ≤ (Finset.univ.filter fun c : ZMod 5 =>
      ∃ x : F2, ψ x ≠ 0 ∧ dot ℓ x = c).card := by
  classical
  by_contra hlt
  push Not at hlt
  let C : Finset (ZMod 5) := Finset.univ.filter fun c : ZMod 5 =>
    ∃ x : F2, ψ x ≠ 0 ∧ dot ℓ x = c
  have hC_card : C.card ≤ 3 := by dsimp only [C]; omega
  let M : ZMod 5 → ℝ := fun c => ∑ x ∈ Finset.univ.filter (fun x : F2 => dot ℓ x = c), ‖ψ x‖ ^ 2
  have hM_sum1 : ∑ c ∈ C, M c = 1 := by
    have hsub : ∑ c ∈ C, M c = ∑ c : ZMod 5, M c := by
      refine Finset.sum_subset (Finset.subset_univ C) fun c _ hc => ?_
      refine Finset.sum_eq_zero fun x hx => ?_
      have hdx : dot ℓ x = c := (Finset.mem_filter.mp hx).2
      have h0 : ψ x = 0 := by
        by_contra hnz
        exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, x, hnz, hdx⟩)
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hsub]
    have hpart : ∑ c : ZMod 5, M c = ∑ x : F2, ‖ψ x‖ ^ 2 := by
      unfold M
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : F2 => dot ℓ x)
        (fun x _ => Finset.mem_univ (dot ℓ x))]
    rw [hpart]
    exact hψ
  have hM_sq : (1 / 3 : ℝ) ≤ ∑ c : ZMod 5, M c ^ 2 := by
    have hcs : (∑ c ∈ C, M c) ^ 2 ≤ (C.card : ℝ) * ∑ c ∈ C, M c ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hM_sum1, one_pow] at hcs
    have hC3 : (C.card : ℝ) ≤ 3 := by exact_mod_cast hC_card
    have hnn : 0 ≤ ∑ c ∈ C, M c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ∑ c ∈ C, M c ^ 2 ≤ ∑ c : ZMod 5, M c ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun _ _ _ => sq_nonneg _
    nlinarith only [hcs, hC3, hnn, hle]
  let K : Finset F2 := Finset.univ.filter fun u : F2 => dot ℓ u = 0
  have hK_card : K.card = 5 := card_line_ker ℓ hℓ
  have h0_mem_K : (0 : F2) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [dot]⟩
  let K0 : Finset F2 := K.erase 0
  have hK0_card : K0.card = 4 := by rw [Finset.card_erase_of_mem h0_mem_K, hK_card]
  have hK0_sub : K0 ⊆ Finset.univ.erase (0 : F2) := fun u hu =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ u⟩
  have hsum_K : ∑ u ∈ K, autocorr ψ u = ∑ c : ZMod 5, M c ^ 2 := by
    have hlhs : ∑ u ∈ K, autocorr ψ u =
        ∑ x : F2, ∑ y ∈ Finset.univ.filter (fun y : F2 => dot ℓ y = dot ℓ x),
          ‖ψ y‖ ^ 2 * ‖ψ x‖ ^ 2 := by
      unfold autocorr
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_bij (fun u _ => x + u) ?_ ?_ ?_ ?_
      · intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dot_add, (Finset.mem_filter.mp hu).2, add_zero]
      · intro u₁ _ u₂ _ heq; exact add_left_cancel heq
      · intro y hy
        refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel x y⟩
        rw [← dot_sub, (Finset.mem_filter.mp hy).2, add_neg_cancel]
      · intro _ _; rfl
    rw [hlhs]
    have hfib :
        (∑ x : F2, ∑ y ∈ Finset.univ.filter (fun y : F2 => dot ℓ y = dot ℓ x),
          ‖ψ y‖ ^ 2 * ‖ψ x‖ ^ 2) =
        ∑ c : ZMod 5, ∑ x ∈ Finset.univ.filter (fun x : F2 => dot ℓ x = c),
          ∑ y ∈ Finset.univ.filter (fun y : F2 => dot ℓ y = dot ℓ x),
            ‖ψ y‖ ^ 2 * ‖ψ x‖ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (g := fun x : F2 => dot ℓ x)
        (fun x _ => Finset.mem_univ (dot ℓ x)) _).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinner : ∀ x ∈ Finset.univ.filter (fun x : F2 => dot ℓ x = c),
        (∑ y ∈ Finset.univ.filter (fun y : F2 => dot ℓ y = dot ℓ x), ‖ψ y‖ ^ 2 * ‖ψ x‖ ^ 2) =
          M c * ‖ψ x‖ ^ 2 := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sq]
  let SL : ℝ := ∑ u ∈ K0, autocorr ψ u
  have hSL_ge : 1 / 3 - P2 ψ ≤ SL := by
    have h := Finset.add_sum_erase K (autocorr ψ) h0_mem_K
    rw [autocorr_zero, hsum_K] at h
    linarith only [h, hM_sq]
  let E := Finset.univ.erase (0 : F2)
  let R := E \ K0
  have hR_card : R.card = 20 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK0_sub, card_univ_erase_zero, hK0_card]
  have hsum_E : ∑ u ∈ E, autocorr ψ u = 1 - P2 ψ := by
    have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
    rw [autocorr_zero, autocorr_sum ψ hψ] at h
    linarith only [h]
  have hsum_R : ∑ u ∈ R, autocorr ψ u = 1 - P2 ψ - SL := by
    have h := Finset.sum_union (Finset.disjoint_sdiff (s := K0) (t := E)) (f := autocorr ψ)
    rw [Finset.union_sdiff_of_subset hK0_sub, hsum_E] at h
    linarith only [h]
  have hcs1 : SL ^ 2 ≤ (K0.card : ℝ) * ∑ u ∈ K0, autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs2 : (∑ u ∈ R, autocorr ψ u) ^ 2 ≤ (R.card : ℝ) * ∑ u ∈ R, autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hK0_card] at hcs1
  rw [hR_card, hsum_R] at hcs2
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [h4] at hcs1
  rw [h20] at hcs2
  have hQ_split : ∑ u ∈ E, autocorr ψ u ^ 2 =
      (∑ u ∈ K0, autocorr ψ u ^ 2) + ∑ u ∈ R, autocorr ψ u ^ 2 := by
    have h := Finset.sum_union (Finset.disjoint_sdiff (s := K0) (t := E))
      (f := fun u => autocorr ψ u ^ 2)
    rw [Finset.union_sdiff_of_subset hK0_sub] at h
    exact h
  have hQ_lb : P2 ψ ^ 2 + SL ^ 2 / 2 + (1 - P2 ψ - SL) ^ 2 / 10 ≤ Q ψ := by
    unfold Q
    rw [hQ_split]
    linarith only [hcs1, hcs2]
  have hmono :
      P2 ψ ^ 2 + (1 / 3 - P2 ψ) ^ 2 / 2 + (2 / 3 : ℝ) ^ 2 / 10 ≤
        P2 ψ ^ 2 + SL ^ 2 / 2 + (1 - P2 ψ - SL) ^ 2 / 10 := by
    have hid :
        (P2 ψ ^ 2 + SL ^ 2 / 2 + (1 - P2 ψ - SL) ^ 2 / 10) -
          (P2 ψ ^ 2 + (1 / 3 - P2 ψ) ^ 2 / 2 + (2 / 3 : ℝ) ^ 2 / 10) =
        (3 / 5 : ℝ) * (SL - (1 / 3 - P2 ψ)) ^ 2 +
          (1 / 5 : ℝ) * (1 - 5 * P2 ψ) * (SL - (1 / 3 - P2 ψ)) := by ring
    have h1 : 0 ≤ SL - (1 / 3 - P2 ψ) := by linarith only [hSL_ge]
    have h2 : 0 ≤ 1 - 5 * P2 ψ := by linarith only [hP2]
    have h3 : 0 ≤ (3 / 5 : ℝ) * (SL - (1 / 3 - P2 ψ)) ^ 2 +
        (1 / 5 : ℝ) * (1 - 5 * P2 ψ) * (SL - (1 / 3 - P2 ψ)) := by positivity
    linarith only [hid, h3]
  have hfin : (49 / 625 : ℝ) < P2 ψ ^ 2 + (1 / 3 - P2 ψ) ^ 2 / 2 + (2 / 3 : ℝ) ^ 2 / 10 := by
    have hid :
        (P2 ψ ^ 2 + (1 / 3 - P2 ψ) ^ 2 / 2 + (2 / 3 : ℝ) ^ 2 / 10) - 49 / 625 =
        (3 / 2 : ℝ) * (P2 ψ - 1 / 9) ^ 2 + 52 / 16875 := by ring
    have hsq : 0 ≤ (P2 ψ - 1 / 9) ^ 2 := sq_nonneg _
    linarith only [hid, hsq]
  linarith only [hQ, hQ_lb, hmono, hfin]

/-! ### Part 5: Elementary real algebraic lemmas (zero Real.sqrt!) -/

private lemma alg_ap3_bound {a b c W : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hW : 0 ≤ W)
    (haW : a ^ 2 ≤ W) (hbW : b ^ 2 ≤ W) (hcW : c ^ 2 ≤ W) :
    (max 0 (a ^ 2 + b ^ 2 + c ^ 2 - W)) ^ 2 ≤
      4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by
  by_cases hpos : a ^ 2 + b ^ 2 + c ^ 2 ≤ W
  · rw [max_eq_left (by linarith only [hpos])]
    have : 0 ≤ 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by positivity
    linarith only [this]
  · push Not at hpos
    rw [max_eq_right (by linarith only [hpos])]
    by_cases hsub1 : a ^ 2 + c ^ 2 ≤ 2 * b ^ 2
    · have h1 : (a + c) ^ 2 ≤ 4 * b ^ 2 := by nlinarith only [hsub1, sq_nonneg (a - c)]
      have hid : 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) =
          (a ^ 2 + c ^ 2) ^ 2 + (a - c) ^ 2 * (4 * b ^ 2 - (a + c) ^ 2) := by ring
      have hge1 : (a ^ 2 + c ^ 2) ^ 2 ≤ 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by
        nlinarith only [hid, h1, sq_nonneg (a - c)]
      have hge2 : a ^ 2 + b ^ 2 + c ^ 2 - W ≤ a ^ 2 + c ^ 2 := by linarith only [hbW]
      nlinarith only [hge1, hge2, hpos]
    · push Not at hsub1
      by_cases hR : a ^ 2 + c ^ 2 ≤ W
      · have h1 : a ^ 2 + b ^ 2 + c ^ 2 - W ≤ b ^ 2 := by linarith only [hR]
        have h2 : b ^ 2 < a ^ 2 + c ^ 2 - b ^ 2 := by linarith only [hsub1]
        have hid : 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) =
            (2 * a * c - 2 * b ^ 2) ^ 2 + 4 * b ^ 2 * (a ^ 2 + c ^ 2 - b ^ 2) := by ring
        nlinarith only [hid, h1, h2, hpos, sq_nonneg (2 * a * c - 2 * b ^ 2), sq_nonneg b]
      · push Not at hR
        have hac : W * (a ^ 2 + c ^ 2 - W) ≤ a ^ 2 * c ^ 2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr haW) (sub_nonneg.mpr hcW)]
        let u := a ^ 2 + c ^ 2 - W
        have hu_pos : 0 < u := by linarith only [hR]
        have hu_le : u ≤ W := by linarith only [haW, hcW]
        by_cases ht : b ^ 2 ≤ a * c
        · have hstep : 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * (a - c) ^ 2 ≥
              4 * W * u + 4 * b ^ 2 * (W + u - 2 * a * c) := by
            nlinarith only [hac]
          -- Wait: t = 2ac >= 2b^2 and t^2 >= 4Wu; compare t >= sqrt(4Wu)
          -- Direct polynomial check using t = 2ac and x = sqrt(u), y = sqrt(W) avoids sqrt by
          -- checking two cases: 4*b^4 <= 4*W*u vs 4*W*u < 4*b^4!
          by_cases hbu : b ^ 4 ≤ W * u
          · -- Here 4*W*u >= 4*b^4, and a*c >= sqrt(W*u) >= b^2
            -- Notice f(t) = t^2 + 4*b^2*(W + u - t) is increasing for t >= 2*b^2!
            -- Let t0 = 2 * sqrt(W * u) <= 2*a*c; actually use r := sqrt(W*u) cleanly:
            let y := Real.sqrt W
            let x := Real.sqrt u
            have hy_nn : 0 ≤ y := Real.sqrt_nonneg W
            have hx_nn : 0 ≤ x := Real.sqrt_nonneg u
            have hy2 : y ^ 2 = W := Real.sq_sqrt hW
            have hx2 : x ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
            have hxy : x ≤ y := Real.sqrt_le_sqrt hu_le
            have hac_ge : x * y ≤ a * c := by
              have hsq : (x * y) ^ 2 ≤ (a * c) ^ 2 := by
                have h1 : (x * y) ^ 2 = W * u := by rw [mul_pow, hx2, hy2]; ring
                have h2 : (a * c) ^ 2 = a ^ 2 * c ^ 2 := by ring
                rw [h1, h2]; exact hac
              nlinarith only [hsq, mul_nonneg hx_nn hy_nn, mul_nonneg ha hc]
            have hbx : b ^ 2 ≤ x * y := by
              have hsq : (b ^ 2) ^ 2 ≤ (x * y) ^ 2 := by
                have h1 : (x * y) ^ 2 = W * u := by rw [mul_pow, hx2, hy2]; ring
                rw [h1]; linarith only [hbu]
              nlinarith only [hsq, sq_nonneg b, mul_nonneg hx_nn hy_nn]
            have hmon :
                4 * (x * y) ^ 2 + 4 * b ^ 2 * (y ^ 2 + x ^ 2 - 2 * x * y) ≤
                  4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by
              have hid :
                  4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) -
                    (4 * (x * y) ^ 2 + 4 * b ^ 2 * (y ^ 2 + x ^ 2 - 2 * x * y)) =
                  4 * (a * c - x * y) * (a * c + x * y - 2 * b ^ 2) := by
                have hsum : a ^ 2 + c ^ 2 = y ^ 2 + x ^ 2 := by rw [hy2, hx2]; ring
                nlinarith only [hsum]
              have hfac1 : 0 ≤ a * c - x * y := by linarith only [hac_ge]
              have hfac2 : 0 ≤ a * c + x * y - 2 * b ^ 2 := by linarith only [hac_ge, hbx]
              nlinarith only [hid, hfac1, hfac2]
            have hconc :
                (x ^ 2 + b ^ 2) ^ 2 ≤
                  4 * (x * y) ^ 2 + 4 * b ^ 2 * (y ^ 2 + x ^ 2 - 2 * x * y) := by
              have h0 : 0 ≤ (y - x) ^ 3 * (3 * y + x) := by
                have : 0 ≤ y - x := by linarith only [hxy]
                positivity
              have h1 : 0 ≤ x ^ 2 * (4 * y ^ 2 - x ^ 2) := by
                have h4 : 0 ≤ 4 * y ^ 2 - x ^ 2 := by nlinarith only [hxy, hx_nn, hy_nn]
                positivity
              have h2 : 0 ≤ b ^ 2 * (y ^ 2 - b ^ 2) := by
                have : b ^ 2 ≤ y ^ 2 := by rw [hy2]; exact hbW
                nlinarith only [this, sq_nonneg b]
              -- Quadratic in v = b^2 is concave (-v^2), hence >= convex comb of v=0 and v=y^2!
              have hid :
                  y ^ 2 * ((4 * (x * y) ^ 2 + 4 * b ^ 2 * (y ^ 2 + x ^ 2 - 2 * x * y)) -
                    (x ^ 2 + b ^ 2) ^ 2) =
                  (y ^ 2 - b ^ 2) * (x ^ 2 * (4 * y ^ 2 - x ^ 2)) +
                    b ^ 2 * ((y - x) ^ 3 * (3 * y + x)) +
                    y ^ 2 * (b ^ 2 * (y ^ 2 - b ^ 2)) := by ring
              have hy2_pos : 0 < y ^ 2 := by rw [hy2]; linarith only [hu_pos, hu_le]
              nlinarith only [hid, h0, h1, h2, hy2_pos, sq_nonneg b, hbW, hy2]
            have hEq : a ^ 2 + b ^ 2 + c ^ 2 - W = x ^ 2 + b ^ 2 := by rw [hx2]; ring
            rw [hEq]
            linarith only [hmon, hconc]
          · push Not at hbu
            -- Here b^4 > W*u and 2*b^2 < W + u (from hsub1)
            have hcrit : 4 * b ^ 2 * (W + u - b ^ 2) ≤ 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by
              have hid : 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) - 4 * b ^ 2 * (W + u - b ^ 2) =
                  (2 * a * c - 2 * b ^ 2) ^ 2 := by
                have hsum : a ^ 2 + c ^ 2 = W + u := by ring
                nlinarith only [hsum]
              nlinarith only [hid, sq_nonneg (2 * a * c - 2 * b ^ 2)]
            have hgoal : (u + b ^ 2) ^ 2 ≤ 4 * b ^ 2 * (W + u - b ^ 2) := by
              -- Concave in v = b^2 on [sqrt(Wu), (W+u)/2]
              have hvb : 2 * b ^ 2 < W + u := by linarith only [hsub1]
              have h1 : 0 ≤ (W + u - 2 * b ^ 2) * (4 * b ^ 2 - u) := by
                have hbu2 : u ^ 2 < b ^ 4 := by nlinarith only [hbu, hu_pos, hu_le]
                have hu_lt_b2 : u < b ^ 2 := by nlinarith only [hbu2, hu_pos, sq_nonneg b]
                nlinarith only [hvb, hu_lt_b2, hu_pos]
              -- Direct check: 4*v*(W+u-v) - (u+v)^2 = 4*v*W + 2*v*u - 5*v^2 - u^2
              -- Since 2*v < W + u and v^2 > W*u:
              -- At v = (W+u)/2: (W-u)*(3*W+5*u)/4 >= 0;
              -- Check 4*v*W + 2*v*u - 5*v^2 - u^2 = (W + u - 2*v)*(2*v - u) + (2*v*W - v^2 - u*W)
              -- Wait: check identity!
              -- (W + u - 2*v)*(2*v - u) + (2*v*W - v^2 - u*W)
              --   = 2*v*W - u*W + 2*v*u - u^2 - 4*v^2 + 2*v*u + 2*v*W - v^2 - u*W
              --   = 4*v*W + 4*v*u - 2*u*W - 5*v^2 - u^2 (off by 2*u*(v - W))
              -- Exact identity using (W + u - 2*v) >= 0 and (v^2 - W*u) >= 0:
              -- Write 4*v*W + 2*v*u - 5*v^2 - u^2:
              -- Note: v > u (since v^2 > W*u >= u^2) and v <= W (since hbW), and 2*v < W + u!
              -- Split: v * (4*W + 2*u - 5*v) - u^2
              -- Since 2*v < W + u, 5*v < (5/2)*(W + u), so 4*W + 2*u - 5*v > (3/2)*W - (1/2)*u >= W!
              -- Wait: at u = W, v = W -> 4W^2 + 2W^2 - 5W^2 - W^2 = 0!
              -- So 4*W + 2*u - 5*v = (3/2)*(W - u) + (5/2)*(W + u - 2*v) + u!
              -- Multiply by v: v*u + (3/2)*v*(W - u) + (5/2)*v*(W + u - 2*v) - u^2
              -- = u*(v - u) + (3/2)*v*(W - u) + (5/2)*v*(W + u - 2*v) >= 0 !!
              have hbu2 : u ^ 2 < b ^ 4 := by nlinarith only [hbu, hu_pos, hu_le]
              have hu_lt_b2 : u < b ^ 2 := by nlinarith only [hbu2, hu_pos, sq_nonneg b]
              have hid :
                  4 * b ^ 2 * (W + u - b ^ 2) - (u + b ^ 2) ^ 2 =
                  u * (b ^ 2 - u) + (3 / 2 : ℝ) * b ^ 2 * (W - u) +
                    (5 / 2 : ℝ) * b ^ 2 * (W + u - 2 * b ^ 2) := by ring
              nlinarith only [hid, hu_pos, hu_le, hu_lt_b2, hvb, sq_nonneg b]
            have hEq : a ^ 2 + b ^ 2 + c ^ 2 - W = u + b ^ 2 := by ring
            rw [hEq]
            linarith only [hcrit, hgoal]
        · push Not at ht
          -- Here a*c < b^2; then 4*b^2*(W+u-b^2) <= LHS directly, AND wait:
          -- if b^4 > W*u, same proof as above! What if b^4 <= W*u?
          -- Since a^2*c^2 >= W*u and a*c < b^2, we get W*u <= a^2*c^2 < b^4!
          -- So b^4 > W*u ALWAYS holds in this branch!!
          have hbu : W * u < b ^ 4 := by
            have h1 : a ^ 2 * c ^ 2 < b ^ 4 := by
              nlinarith only [ht, mul_nonneg ha hc, sq_nonneg b]
            linarith only [hac, h1]
          have hcrit : 4 * b ^ 2 * (W + u - b ^ 2) ≤ 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) := by
            have hid : 4 * (a ^ 2 * c ^ 2 + b ^ 2 * (a - c) ^ 2) - 4 * b ^ 2 * (W + u - b ^ 2) =
                (2 * a * c - 2 * b ^ 2) ^ 2 := by
              have hsum : a ^ 2 + c ^ 2 = W + u := by ring
              nlinarith only [hsum]
            nlinarith only [hid, sq_nonneg (2 * a * c - 2 * b ^ 2)]
          have hvb : 2 * b ^ 2 < W + u := by linarith only [hsub1]
          have hbu2 : u ^ 2 < b ^ 4 := by nlinarith only [hbu, hu_pos, hu_le]
          have hu_lt_b2 : u < b ^ 2 := by nlinarith only [hbu2, hu_pos, sq_nonneg b]
          have hid :
              4 * b ^ 2 * (W + u - b ^ 2) - (u + b ^ 2) ^ 2 =
              u * (b ^ 2 - u) + (3 / 2 : ℝ) * b ^ 2 * (W - u) +
                (5 / 2 : ℝ) * b ^ 2 * (W + u - 2 * b ^ 2) := by ring
          have hgoal : (u + b ^ 2) ^ 2 ≤ 4 * b ^ 2 * (W + u - b ^ 2) := by
            nlinarith only [hid, hu_pos, hu_le, hu_lt_b2, hvb, sq_nonneg b]
          have hEq : a ^ 2 + b ^ 2 + c ^ 2 - W = u + b ^ 2 := by ring
          rw [hEq]
          linarith only [hcrit, hgoal]

private lemma alg_parallelogram_bound {a b c d W : ℝ}
    (haW : a ^ 2 ≤ W) (hbW : b ^ 2 ≤ W) (hcW : c ^ 2 ≤ W) (hdW : d ^ 2 ≤ W) :
    (8 / 9 : ℝ) * (max 0 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - W)) ^ 2 ≤
      4 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + (a * b - c * d) ^ 2 + (a * c - b * d) ^ 2) := by
  by_cases hpos : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ W
  · rw [max_eq_left (by linarith only [hpos])]
    have : 0 ≤ 4 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + (a * b - c * d) ^ 2 + (a * c - b * d) ^ 2) := by
      positivity
    linarith only [this]
  · push Not at hpos
    rw [max_eq_right (by linarith only [hpos])]
    let S := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
    have h1 : 0 ≤ 4 * W - S := by linarith only [haW, hbW, hcW, hdW]
    have h2 : 0 < S - W := by linarith only [hpos]
    have h3 : 0 ≤ a ^ 2 * (W - a ^ 2) := mul_nonneg (sq_nonneg _) (by linarith only [haW])
    have h4 : 0 ≤ b ^ 2 * (W - b ^ 2) := mul_nonneg (sq_nonneg _) (by linarith only [hbW])
    have h5 : 0 ≤ c ^ 2 * (W - c ^ 2) := mul_nonneg (sq_nonneg _) (by linarith only [hcW])
    have h6 : 0 ≤ d ^ 2 * (W - d ^ 2) := mul_nonneg (sq_nonneg _) (by linarith only [hdW])
    have hid :
        4 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 + (a * b - c * d) ^ 2 + (a * c - b * d) ^ 2) -
          (8 / 9 : ℝ) * (S - W) ^ 2 =
        (8 / 3 : ℝ) * ((a * b - c * d) ^ 2 + (a * c - b * d) ^ 2 + (a * d - b * c) ^ 2) +
        (2 / 9 : ℝ) * (4 * W - S) * (S - W) +
        (2 / 3 : ℝ) * (a ^ 2 * (W - a ^ 2) + b ^ 2 * (W - b ^ 2) +
          c ^ 2 * (W - c ^ 2) + d ^ 2 * (W - d ^ 2)) := by
      dsimp only [S]; ring
    have hsq : 0 ≤ (a * b - c * d) ^ 2 + (a * c - b * d) ^ 2 + (a * d - b * c) ^ 2 := by positivity
    nlinarith only [hid, h1, h2, h3, h4, h5, h6, hsq]

private lemma alg_add_isolated_pt {S w W c : ℝ}
    (hS : 0 ≤ S) (hw : 0 ≤ w) (hwW : w ≤ W) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * (max 0 (S + w - W)) ^ 2 ≤ c * (max 0 (S - W)) ^ 2 + 4 * w * S := by
  by_cases hA : S + w ≤ W
  · rw [max_eq_left (by linarith only [hA])]
    have : 0 ≤ c * (max 0 (S - W)) ^ 2 + 4 * w * S := by positivity
    linarith only [this]
  · push Not at hA
    rw [max_eq_right (by linarith only [hA])]
    by_cases hS_ge : W ≤ S
    · rw [max_eq_right (by linarith only [hS_ge])]
      have hid :
          (c * (S - W) ^ 2 + 4 * w * S) - c * (S + w - W) ^ 2 =
          w * (2 * (2 - c) * S + 2 * c * W - c * w) := by ring
      have hfac : 0 ≤ 2 * (2 - c) * S + 2 * c * W - c * w := by nlinarith only [hS, hw, hwW, hc0, hc1]
      nlinarith only [hid, hw, hfac]
    · push Not at hS_ge
      rw [max_eq_left (by linarith only [hS_ge])]
      have h1 : (S + w - W) ^ 2 ≤ 4 * w * S := by
        have hid2 : 4 * w * S - (S + w - W) ^ 2 =
            4 * w * (W - w) + (W + w - S + 2 * w) * (2 * w - (W + w - S)) := by ring
        have hlo : 0 ≤ 2 * w - (W + w - S) := by linarith only [hA]
        have hhi : 0 ≤ W + w - S + 2 * w := by linarith only [hS_ge, hw]
        have hWge : 0 ≤ W - w := by linarith only [hwW]
        nlinarith only [hid2, hlo, hhi, hWge, hw]
      nlinarith only [h1, hc0, hc1, sq_nonneg (S + w - W)]

private lemma alg_e5_subcase2b_opp {S3 d e W : ℝ}
    (hS3 : 0 ≤ S3) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hdW : d ^ 2 ≤ W) (heW : e ^ 2 ≤ W) :
    (1 / 2 : ℝ) * (max 0 (S3 + d ^ 2 + e ^ 2 - W)) ^ 2 ≤
      (max 0 (S3 - W)) ^ 2 + 4 * d ^ 2 * e ^ 2 + 4 * (d - e) ^ 2 * S3 := by
  by_cases hA : S3 + d ^ 2 + e ^ 2 ≤ W
  · rw [max_eq_left (by linarith only [hA])]
    have : 0 ≤ (max 0 (S3 - W)) ^ 2 + 4 * d ^ 2 * e ^ 2 + 4 * (d - e) ^ 2 * S3 := by positivity
    linarith only [this]
  · push Not at hA
    rw [max_eq_right (by linarith only [hA])]
    by_cases hS : W ≤ S3
    · rw [max_eq_right (by linarith only [hS])]
      have hde : (d + e) ^ 2 ≤ 4 * S3 := by
        have h1 : (d + e) ^ 2 ≤ 2 * (d ^ 2 + e ^ 2) := by nlinarith only [sq_nonneg (d - e)]
        linarith only [h1, hdW, heW, hS]
      have hmid : (d ^ 2 + e ^ 2) ^ 2 ≤ 4 * d ^ 2 * e ^ 2 + 4 * (d - e) ^ 2 * S3 := by
        have hid : 4 * d ^ 2 * e ^ 2 + 4 * (d - e) ^ 2 * S3 - (d ^ 2 + e ^ 2) ^ 2 =
            (d - e) ^ 2 * (4 * S3 - (d + e) ^ 2) := by ring
        nlinarith only [hid, hde, sq_nonneg (d - e)]
      have hsq : (1 / 2 : ℝ) * (S3 + d ^ 2 + e ^ 2 - W) ^ 2 ≤
          (S3 - W) ^ 2 + (d ^ 2 + e ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg ((S3 - W) - (d ^ 2 + e ^ 2))]
      linarith only [hmid, hsq]
    · push Not at hS
      rw [max_eq_left (by linarith only [hS])]
      have hde_le : (d - e) ^ 2 ≤ W := by
        have h1 : (d - e) ^ 2 ≤ d ^ 2 + e ^ 2 - 2 * d * e := by ring_nf; linarith
        have h2 : d ^ 2 - W ≤ 0 := by linarith only [hdW]
        have h3 : e ^ 2 - W ≤ 0 := by linarith only [heW]
        -- Since 0 <= d, e and d^2, e^2 <= W: (d - e)^2 <= max(d^2, e^2) <= W
        by_cases hde : e ≤ d
        · have : 0 ≤ e * (2 * d - e) := by nlinarith only [he, hde]
          nlinarith only [this, hdW]
        · have : 0 ≤ d * (2 * e - d) := by nlinarith only [hd, hde]
          nlinarith only [this, heW]
      let z := max 0 (S3 + (d - e) ^ 2 - W)
      have hz_nn : 0 ≤ z := le_max_left _ _
      have hz_le1 : z ≤ S3 := max_le hS3 (by linarith only [hde_le])
      have hz_le2 : z ≤ (d - e) ^ 2 := max_le (sq_nonneg _) (by linarith only [hS])
      have hz2 : z ^ 2 ≤ S3 * (d - e) ^ 2 := by nlinarith only [hz_nn, hz_le1, hz_le2, hS3]
      have hlin : S3 + d ^ 2 + e ^ 2 - W ≤ 2 * d * e + z := by
        have h1 : S3 + (d - e) ^ 2 - W ≤ z := le_max_right _ _
        nlinarith only [h1]
      have hsq : (1 / 2 : ℝ) * (S3 + d ^ 2 + e ^ 2 - W) ^ 2 ≤ 4 * d ^ 2 * e ^ 2 + z ^ 2 := by
        have h1 : (S3 + d ^ 2 + e ^ 2 - W) ^ 2 ≤ (2 * d * e + z) ^ 2 := by
          nlinarith only [hlin, hA, mul_nonneg hd he, hz_nn]
        have h2 : (2 * d * e + z) ^ 2 ≤ 2 * (2 * d * e) ^ 2 + 2 * z ^ 2 := by
          nlinarith only [sq_nonneg (2 * d * e - z)]
        nlinarith only [h1, h2]
      have h4 : S3 * (d - e) ^ 2 ≤ 4 * (d - e) ^ 2 * S3 := by
        nlinarith only [hS3, sq_nonneg (d - e)]
      linarith only [hsq, hz2, h4]

private lemma alg_e5_subcase2b_two {u v y W : ℝ}
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) (huW : u ≤ W) :
    (1 / 2 : ℝ) * (max 0 (u + v + y - W)) ^ 2 ≤
      (max 0 (u + v - W)) ^ 2 + (max 0 (u + y - W)) ^ 2 + 4 * v * y := by
  by_cases hA : u + v + y ≤ W
  · rw [max_eq_left (by linarith only [hA])]
    have : 0 ≤ (max 0 (u + v - W)) ^ 2 + (max 0 (u + y - W)) ^ 2 + 4 * v * y := by positivity
    linarith only [this]
  · push Not at hA
    rw [max_eq_right (by linarith only [hA])]
    by_cases hvy : v ≤ y
    · let b := max 0 (u + y - W)
      have hb_nn : 0 ≤ b := le_max_left _ _
      have hb_le : b ≤ y := max_le hy (by linarith only [huW])
      have hlin : u + v + y - W ≤ b + v := by
        have : u + y - W ≤ b := le_max_right _ _
        linarith only [this]
      have hsq : (u + v + y - W) ^ 2 ≤ (b + v) ^ 2 := by
        nlinarith only [hlin, hA, hb_nn, hv]
      have hbd : (1 / 2 : ℝ) * (b + v) ^ 2 ≤ b ^ 2 + 4 * v * y := by
        have h1 : b * v ≤ y * v := mul_le_mul_of_nonneg_right hb_le hv
        have h2 : v ^ 2 ≤ y * v := by nlinarith only [hvy, hv]
        nlinarith only [h1, h2, sq_nonneg b, hv, hy]
      have ha_nn : 0 ≤ (max 0 (u + v - W)) ^ 2 := sq_nonneg _
      linarith only [hsq, hbd, ha_nn]
    · push Not at hvy
      let a := max 0 (u + v - W)
      have ha_nn : 0 ≤ a := le_max_left _ _
      have ha_le : a ≤ v := max_le hv (by linarith only [huW])
      have hlin : u + v + y - W ≤ a + y := by
        have : u + v - W ≤ a := le_max_right _ _
        linarith only [this]
      have hsq : (u + v + y - W) ^ 2 ≤ (a + y) ^ 2 := by
        nlinarith only [hlin, hA, ha_nn, hy]
      have hbd : (1 / 2 : ℝ) * (a + y) ^ 2 ≤ a ^ 2 + 4 * v * y := by
        have h1 : a * y ≤ v * y := mul_le_mul_of_nonneg_right ha_le hy
        have h2 : y ^ 2 ≤ v * y := by nlinarith only [hvy, hy]
        nlinarith only [h1, h2, sq_nonneg a, hv, hy]
      have hb_nn : 0 ≤ (max 0 (u + y - W)) ^ 2 := sq_nonneg _
      linarith only [hsq, hbd, hb_nn]

private lemma alg_e5_subcase2a_two {a b c d e W : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hW : 0 < W)
    (haW : a ^ 2 ≤ W) (hbW : b ^ 2 ≤ W) (hcW : c ^ 2 ≤ W) (hdW : d ^ 2 ≤ W) (heW : e ^ 2 ≤ W) :
    (1 / 2 : ℝ) * (max 0 (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 - W)) ^ 2 ≤
      4 * (a ^ 2 * c ^ 2 +
        max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
          (a * b + b * c + d * e) ^ 2) +
        d ^ 2 * c ^ 2 + e ^ 2 * a ^ 2 +
        (d * a - e * b) ^ 2 + (d * b - e * c) ^ 2) := by
  -- Scale by W > 0: let S3 = (a^2+b^2+c^2)/W, Y = (d^2+e^2)/W, x = (a*c)/W
  let S3 : ℝ := (a ^ 2 + b ^ 2 + c ^ 2) / W
  let Y : ℝ := (d ^ 2 + e ^ 2) / W
  let x : ℝ := (a * c) / W
  have hS3_nn : 0 ≤ S3 := div_nonneg (by positivity) (le_of_lt hW)
  have hS3_le : S3 ≤ 3 := (div_le_iff₀ hW).mpr (by linarith only [haW, hbW, hcW])
  have hY_nn : 0 ≤ Y := div_nonneg (by positivity) (le_of_lt hW)
  have hY_le : Y ≤ 2 := (div_le_iff₀ hW).mpr (by linarith only [hdW, heW])
  have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg ha hc) (le_of_lt hW)
  have hx_le : x ≤ 1 := (div_le_iff₀ hW).mpr (by
    have h1 : (a * c) ^ 2 ≤ W ^ 2 := by nlinarith only [haW, hcW, sq_nonneg a, sq_nonneg c]
    nlinarith only [h1, mul_nonneg ha hc, hW])
  have hx2_ge : S3 - 2 ≤ x ^ 2 := by
    have h1 : W * (a ^ 2 + c ^ 2 - W) ≤ a ^ 2 * c ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr haW) (sub_nonneg.mpr hcW)]
    have h2 : W ^ 2 * (S3 - 2) ≤ W * (a ^ 2 + c ^ 2 - W) := by
      have : W ^ 2 * (S3 - 2) = W * (a ^ 2 + b ^ 2 + c ^ 2 - 2 * W) := by
        dsimp only [S3]; field_simp
      rw [this]; nlinarith only [hbW, hW]
    have h3 : W ^ 2 * x ^ 2 = a ^ 2 * c ^ 2 := by dsimp only [x]; field_simp
    have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
    nlinarith only [h1, h2, h3, hW2]
  by_cases hA : S3 + Y ≤ 1
  · have hA' : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ W := by
      have : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = W * (S3 + Y) := by
        dsimp only [S3, Y]; field_simp; ring
      rw [this]; nlinarith only [hA, hW]
    rw [max_eq_left (by linarith only [hA'])]
    have : 0 ≤ 4 * (a ^ 2 * c ^ 2 +
        max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
          (a * b + b * c + d * e) ^ 2) +
        d ^ 2 * c ^ 2 + e ^ 2 * a ^ 2 +
        (d * a - e * b) ^ 2 + (d * b - e * c) ^ 2) := by
      have hm : 0 ≤ max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
          (a * b + b * c + d * e) ^ 2) := le_max_left _ _
      positivity
    linarith only [this]
  · push Not at hA
    have hA' : W < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 := by
      have : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = W * (S3 + Y) := by
        dsimp only [S3, Y]; field_simp; ring
      rw [this]; nlinarith only [hA, hW]
    rw [max_eq_right (by linarith only [hA'])]
    -- Bound b*(a+c) <= (5/7)*(a^2+b^2+c^2)
    have hbac : b * (a + c) ≤ (5 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have hid : (5 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) - b * (a + c) =
          (5 / 7 : ℝ) * (a - (7 / 10 : ℝ) * b) ^ 2 +
          (5 / 7 : ℝ) * (c - (7 / 10 : ℝ) * b) ^ 2 +
          (1 / 70 : ℝ) * b ^ 2 := by ring
      have : 0 ≤ (5 / 7 : ℝ) * (a - (7 / 10 : ℝ) * b) ^ 2 +
          (5 / 7 : ℝ) * (c - (7 / 10 : ℝ) * b) ^ 2 +
          (1 / 70 : ℝ) * b ^ 2 := by positivity
      linarith only [hid, this]
    have hde_le : 2 * (d * e) ≤ d ^ 2 + e ^ 2 := by nlinarith only [sq_nonneg (d - e)]
    have hdebac : 2 * d * e * b * (a + c) ≤ (5 / 7 : ℝ) * (d ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have h1 : 0 ≤ 2 * d * e := by positivity
      have h2 : 2 * d * e * (b * (a + c)) ≤ 2 * d * e * ((5 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2)) :=
        mul_le_mul_of_nonneg_left hbac h1
      have h3 : 0 ≤ (5 / 7 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by positivity
      have h4 := mul_le_mul_of_nonneg_right hde_le h3
      linarith only [h2, h4]
    let V := 4 * (a ^ 2 * c ^ 2 +
      max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
        (a * b + b * c + d * e) ^ 2) +
      d ^ 2 * c ^ 2 + e ^ 2 * a ^ 2 +
      (d * a - e * b) ^ 2 + (d * b - e * c) ^ 2)
    have hcoset : d ^ 2 * c ^ 2 + e ^ 2 * a ^ 2 + (d * a - e * b) ^ 2 + (d * b - e * c) ^ 2 =
        (d ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * d * e * b * (a + c) := by ring
    have hV_eq : V = 4 * (a ^ 2 * c ^ 2 +
        max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) - (a * b + b * c + d * e) ^ 2) +
        ((d ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) - 2 * d * e * b * (a + c))) := by
      dsimp only [V]; ring
    -- First lower bound: W^2 * L1 <= V
    let L1 : ℝ := 4 * x ^ 2 + (8 / 7 : ℝ) * Y * S3
    have hL1 : W ^ 2 * L1 ≤ V := by
      have hm : 0 ≤ max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
          (a * b + b * c + d * e) ^ 2) := le_max_left _ _
      have hW1 : W ^ 2 * L1 = 4 * a ^ 2 * c ^ 2 + (8 / 7 : ℝ) * (d ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
        dsimp only [L1, x, Y, S3]; field_simp
      rw [hW1, hV_eq]
      linarith only [hm, hdebac]
    -- Second lower bound: W^2 * L3 <= V
    let L3 : ℝ := 4 * x ^ 2 + 4 * max 0 (S3 - 1 - x ^ 2) * max 0 (S3 - 1 - 2 * x) +
      4 * max 0 (Y - 1) - (12 / 7 : ℝ) * Y * S3
    have hL3 : W ^ 2 * L3 ≤ V := by
      have hm : 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) - (a * b + b * c + d * e) ^ 2 ≤
          max 0 (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) -
            (a * b + b * c + d * e) ^ 2) := le_max_right _ _
      have hid0 : 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + d ^ 2 * e ^ 2) - (a * b + b * c + d * e) ^ 2 =
          b ^ 2 * (a - c) ^ 2 + d ^ 2 * e ^ 2 - 2 * d * e * b * (a + c) := by ring
      have hb_ge : W * max 0 (S3 - 1 - x ^ 2) ≤ b ^ 2 := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hW), mul_zero]
        refine max_le (sq_nonneg _) ?_
        have h1 : W * (a ^ 2 + c ^ 2 - W) ≤ a ^ 2 * c ^ 2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr haW) (sub_nonneg.mpr hcW)]
        have h2 : W * (S3 - 1 - x ^ 2) = a ^ 2 + b ^ 2 + c ^ 2 - W - a ^ 2 * c ^ 2 / W := by
          dsimp only [S3, x]; field_simp
        rw [h2]
        have h3 : a ^ 2 + c ^ 2 - W ≤ a ^ 2 * c ^ 2 / W := (le_div_iff₀ hW).mpr (by linarith only [h1])
        linarith only [h3]
      have hac_ge : W * max 0 (S3 - 1 - 2 * x) ≤ (a - c) ^ 2 := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hW), mul_zero]
        refine max_le (sq_nonneg _) ?_
        have h2 : W * (S3 - 1 - 2 * x) = a ^ 2 + b ^ 2 + c ^ 2 - W - 2 * a * c := by
          dsimp only [S3, x]; field_simp
        rw [h2]
        nlinarith only [hbW]
      have hbac_prod : W ^ 2 * (max 0 (S3 - 1 - x ^ 2) * max 0 (S3 - 1 - 2 * x)) ≤
          b ^ 2 * (a - c) ^ 2 := by
        have hprod := mul_le_mul hb_ge hac_ge (mul_nonneg (le_of_lt hW) (le_max_left _ _)) (sq_nonneg b)
        linarith only [hprod]
      have hde_ge : W ^ 2 * max 0 (Y - 1) ≤ d ^ 2 * e ^ 2 := by
        have h1 : W * (d ^ 2 + e ^ 2 - W) ≤ d ^ 2 * e ^ 2 := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hdW) (sub_nonneg.mpr heW)]
        have h2 : W ^ 2 * (Y - 1) = W * (d ^ 2 + e ^ 2 - W) := by dsimp only [Y]; field_simp
        by_cases hY1 : Y ≤ 1
        · rw [max_eq_left (by linarith only [hY1]), mul_zero]; positivity
        · push Not at hY1
          rw [max_eq_right (by linarith only [hY1]), h2]; exact h1
      have hW3 : W ^ 2 * L3 =
          4 * a ^ 2 * c ^ 2 +
          4 * (W ^ 2 * (max 0 (S3 - 1 - x ^ 2) * max 0 (S3 - 1 - 2 * x))) +
          4 * (W ^ 2 * max 0 (Y - 1)) -
          (12 / 7 : ℝ) * (d ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
        dsimp only [L3, x, Y, S3]; field_simp
      rw [hW3, hV_eq]
      linarith only [hm, hid0, hbac_prod, hde_ge, hdebac]
    -- Combined bound M = (3/5)*L1 + (2/5)*L3
    let M : ℝ := 4 * x ^ 2 + (8 / 5 : ℝ) * max 0 (S3 - 1 - x ^ 2) * max 0 (S3 - 1 - 2 * x) +
      (8 / 5 : ℝ) * max 0 (Y - 1)
    have hM : W ^ 2 * M ≤ V := by
      have hEq : W ^ 2 * M = (3 / 5 : ℝ) * (W ^ 2 * L1) + (2 / 5 : ℝ) * (W ^ 2 * L3) := by
        dsimp only [M, L1, L3]; ring
      rw [hEq]; linarith only [hL1, hL3]
    -- Now prove (1/2)*(S3 + Y - 1)^2 <= max(L1, M) and multiply by W^2 > 0!
    have hmain : (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 ≤ max L1 M := by
      by_cases hS1 : S3 ≤ 1
      · by_cases hY1 : Y ≤ 1
        · refine le_trans ?_ (le_max_left L1 M)
          have h1 : S3 + Y - 1 ≤ S3 := by linarith only [hY1]
          have h2 : S3 + Y - 1 ≤ Y := by linarith only [hS1]
          have h3 : (S3 + Y - 1) ^ 2 ≤ Y * S3 := by
            have := mul_le_mul h2 h1 (by linarith only [hA]) hY_nn
            linarith only [this]
          dsimp only [L1]
          nlinarith only [h3, sq_nonneg x, hY_nn, hS3_nn]
        · push Not at hY1
          by_cases hhalf : S3 ≤ (Y - 1) / 2
          · refine le_trans ?_ (le_max_right L1 M)
            have h1 : S3 + Y - 1 ≤ (3 / 2 : ℝ) * (Y - 1) := by linarith only [hhalf]
            have h2 : (Y - 1) ^ 2 ≤ Y - 1 := by nlinarith only [hY1, hY_le]
            have h3 : (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 ≤ (8 / 5 : ℝ) * (Y - 1) := by
              nlinarith only [h1, h2, hA, hY1]
            have hMge : (8 / 5 : ℝ) * (Y - 1) ≤ M := by
              dsimp only [M]
              have hy : Y - 1 ≤ max 0 (Y - 1) := le_max_right _ _
              have hnn1 : 0 ≤ 4 * x ^ 2 := by positivity
              have hnn2 : 0 ≤ (8 / 5 : ℝ) * max 0 (S3 - 1 - x ^ 2) * max 0 (S3 - 1 - 2 * x) :=
                mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)
              linarith only [hy, hnn1, hnn2]
            linarith only [h3, hMge]
          · push Not at hhalf
            refine le_trans ?_ (le_max_left L1 M)
            -- Concave in S3 on [(Y-1)/2, 1]: check both endpoints!
            have h1 : 0 ≤ (1 - S3) * (S3 - (Y - 1) / 2) := by nlinarith only [hS1, hhalf]
            have h2 : 0 ≤ (Y - 1) * (63 - 31 * Y) := by nlinarith only [hY1, hY_le]
            have h3 : 0 ≤ Y * (16 - 7 * Y) := by nlinarith only [hY1, hY_le]
            have hgap : (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 ≤ (8 / 7 : ℝ) * Y * S3 := by
              -- Concave quadratic in S3: f(S3) = (8/7)*Y*S3 - (1/2)*(S3+Y-1)^2
              -- Since S3 in [(Y-1)/2, 1]: write as convex comb of endpoints plus (1/2)*(1-S3)*(S3-(Y-1)/2)!
              have hden : 0 < 3 - Y := by linarith only [hY_le]
              have hid :
                  (3 - Y) * ((8 / 7 : ℝ) * Y * S3 - (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2) =
                  (1 - S3) * ((Y - 1) * (63 - 31 * Y) / 56) * 2 +
                  (S3 - (Y - 1) / 2) * (Y * (16 - 7 * Y) / 14) * 2 +
                  (3 - Y) * ((1 / 2 : ℝ) * (1 - S3) * (S3 - (Y - 1) / 2)) := by ring
              nlinarith only [hid, hden, h1, h2, h3, hS1, hhalf]
            dsimp only [L1]
            linarith only [hgap, sq_nonneg x]
      · push Not at hS1
        by_cases hYhalf : (1 / 2 : ℝ) ≤ Y
        · refine le_trans ?_ (le_max_left L1 M)
          by_cases hS2 : S3 ≤ 2
          · -- S3 in [1, 2], Y in [1/2, 2]: bilinearly concave, all 4 corners positive!
            have hgap : (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 ≤ (8 / 7 : ℝ) * Y * S3 := by
              have hid :
                  (8 / 7 : ℝ) * Y * S3 - (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 =
                  (1 / 2 : ℝ) * (2 - S3) * (S3 - 1) +
                  (1 / 2 : ℝ) * (2 - Y) * (Y - 1 / 2) +
                  (25 / 84 : ℝ) * (2 - S3) * (2 - Y) +
                  (4 / 21 : ℝ) * (2 - S3) * (Y - 1 / 2) +
                  (1 / 84 : ℝ) * (S3 - 1) * (2 - Y) +
                  (1 / 21 : ℝ) * (S3 - 1) * (Y - 1 / 2) := by ring
              have h1 : 0 ≤ 2 - S3 := by linarith only [hS2]
              have h2 : 0 ≤ S3 - 1 := by linarith only [hS1]
              have h3 : 0 ≤ 2 - Y := by linarith only [hY_le]
              have h4 : 0 ≤ Y - 1 / 2 := by linarith only [hYhalf]
              nlinarith only [hid, h1, h2, h3, h4]
            dsimp only [L1]; linarith only [hgap, sq_nonneg x]
          · push Not at hS2
            have hgap : (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 ≤ 4 * (S3 - 2) + (8 / 7 : ℝ) * Y * S3 := by
              have hid :
                  4 * (S3 - 2) + (8 / 7 : ℝ) * Y * S3 - (1 / 2 : ℝ) * (S3 + Y - 1) ^ 2 =
                  (1 / 2 : ℝ) * (3 - S3) * (S3 - 2) +
                  (1 / 2 : ℝ) * (2 - Y) * (Y - 1 / 2) +
                  (1 / 84 : ℝ) * (3 - S3) * (2 - Y) +
                  (1 / 21 : ℝ) * (3 - S3) * (Y - 1 / 2) +
                  (145 / 84 : ℝ) * (S3 - 2) * (2 - Y) +
                  (40 / 21 : ℝ) * (S3 - 2) * (Y - 1 / 2) := by ring
              have h1 : 0 ≤ 3 - S3 := by linarith only [hS3_le]
              have h2 : 0 ≤ S3 - 2 := by linarith only [hS2]
              have h3 : 0 ≤ 2 - Y := by linarith only [hY_le]
              have h4 : 0 ≤ Y - 1 / 2 := by linarith only [hYhalf]
              nlinarith only [hid, h1, h2, h3, h4]
            dsimp only [L1]; linarith only [hgap, hx2_ge]
        · push Not at hYhalf
          -- S3 > 1, Y < 1/2: use (1/2)*L1 + (1/2)*M <= max L1 M!
          have hHM : (1 / 2 : ℝ) * L1 + (1 / 2 : ℝ) * M ≤ max L1 M := by
            linarith only [le_max_left L1 M, le_max_right L1 M]
          refine le_trans ?_ hHM
          let u := S3 - 1
          have hu_pos : 0 < u := by linarith only [hS1]
          have hu_le : u ≤ 2 := by linarith only [hS3_le]
          have hHM_ge : 4 * x ^ 2 + (4 / 7 : ℝ) * Y * (u + 1) +
              (4 / 5 : ℝ) * max 0 (u - x ^ 2) * max 0 (u - 2 * x) ≤
              (1 / 2 : ℝ) * L1 + (1 / 2 : ℝ) * M := by
            dsimp only [L1, M, u]
            have hnn : 0 ≤ max 0 (Y - 1) := le_max_left _ _
            linarith only [hnn]
          refine le_trans ?_ hHM_ge
          have hEqR : S3 + Y - 1 = u + Y := by dsimp only [u]; ring
          rw [hEqR]
          by_cases hu32 : (3 / 2 : ℝ) ≤ u
          · have hx2u : u - 1 ≤ x ^ 2 := by dsimp only [u]; linarith only [hx2_ge]
            have hnn : 0 ≤ (4 / 5 : ℝ) * max 0 (u - x ^ 2) * max 0 (u - 2 * x) :=
              mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)
            have hid :
                4 * (u - 1) + (4 / 7 : ℝ) * Y * (u + 1) - (1 / 2 : ℝ) * (u + Y) ^ 2 =
                (1 / 2 : ℝ) * (2 - u) * (u - 3 / 2) +
                (1 / 2 : ℝ) * (1 / 2 - Y) * Y +
                (7 / 2 : ℝ) * (2 - u) * (1 / 2 - Y) +
                (20 / 7 : ℝ) * (2 - u) * Y +
                (8 : ℝ) * (u - 3 / 2) * (1 / 2 - Y) +
                (97 / 14 : ℝ) * (u - 3 / 2) * Y := by ring
            have h1 : 0 ≤ 2 - u := by linarith only [hu_le]
            have h2 : 0 ≤ u - 3 / 2 := by linarith only [hu32]
            have h3 : 0 ≤ 1 / 2 - Y := by linarith only [hYhalf]
            nlinarith only [hid, h1, h2, h3, hY_nn, hx2u, hnn]
          · push Not at hu32
            by_cases hxu : u / 2 ≤ x
            · have hnn : 0 ≤ (4 / 5 : ℝ) * max 0 (u - x ^ 2) * max 0 (u - 2 * x) :=
                mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (le_max_left _ _)
              have h4x : u ^ 2 ≤ 4 * x ^ 2 := by nlinarith only [hxu, hu_pos]
              have hid :
                  u ^ 2 + (4 / 7 : ℝ) * Y * (u + 1) - (1 / 2 : ℝ) * (u + Y) ^ 2 =
                  (1 / 2 : ℝ) * (u - (3 / 7 : ℝ) * Y) ^ 2 +
                  Y * ((4 / 7 : ℝ) - (58 / 98 : ℝ) * Y) := by ring
              have h1 : 0 ≤ (4 / 7 : ℝ) - (58 / 98 : ℝ) * Y := by linarith only [hYhalf]
              nlinarith only [hid, h1, hY_nn, h4x, hnn, sq_nonneg (u - (3 / 7 : ℝ) * Y)]
            · push Not at hxu
              by_cases hx12 : x ≤ 1 / 2
              · have hux2 : u - x / 2 ≤ u - x ^ 2 := by nlinarith only [hx_nn, hx12]
                have hux2_nn : 0 ≤ u - x / 2 := by linarith only [hxu, hx_nn]
                have hu2x_nn : 0 ≤ u - 2 * x := by linarith only [hxu]
                have hprod : (u - x / 2) * (u - 2 * x) ≤
                    max 0 (u - x ^ 2) * max 0 (u - 2 * x) := by
                  rw [max_eq_right (by linarith only [hux2, hux2_nn]),
                      max_eq_right hu2x_nn]
                  exact mul_le_mul_of_nonneg_right hux2 hu2x_nn
                have hid :
                    4 * x ^ 2 + (4 / 7 : ℝ) * Y * (u + 1) +
                      (4 / 5 : ℝ) * (u - x / 2) * (u - 2 * x) - (1 / 2 : ℝ) * (u + Y) ^ 2 =
                    (24 / 5 : ℝ) * (x - (5 / 24 : ℝ) * u) ^ 2 +
                    (11 / 120 : ℝ) * (u - (180 / 77 : ℝ) * Y) ^ 2 +
                    Y * ((4 / 7 : ℝ) - (1079 / 1078 : ℝ) * Y) := by ring
                have h1 : 0 ≤ (4 / 7 : ℝ) - (1079 / 1078 : ℝ) * Y := by linarith only [hYhalf]
                have hsq1 : 0 ≤ (24 / 5 : ℝ) * (x - (5 / 24 : ℝ) * u) ^ 2 := by positivity
                have hsq2 : 0 ≤ (11 / 120 : ℝ) * (u - (180 / 77 : ℝ) * Y) ^ 2 := by positivity
                nlinarith only [hid, h1, hY_nn, hsq1, hsq2, hprod]
              · push Not at hx12
                have hx34 : x ≤ 3 / 4 := by linarith only [hxu, hu32]
                have hux2 : u - (3 / 4 : ℝ) * x ≤ u - x ^ 2 := by nlinarith only [hx_nn, hx34]
                have hux2_nn : 0 ≤ u - (3 / 4 : ℝ) * x := by linarith only [hxu, hx_nn]
                have hu2x_nn : 0 ≤ u - 2 * x := by linarith only [hxu]
                have hprod : (u - (3 / 4 : ℝ) * x) * (u - 2 * x) ≤
                    max 0 (u - x ^ 2) * max 0 (u - 2 * x) := by
                  rw [max_eq_right (by linarith only [hux2, hux2_nn]),
                      max_eq_right hu2x_nn]
                  exact mul_le_mul_of_nonneg_right hux2 hu2x_nn
                have hmon_x :
                    (13 / 10 : ℝ) - (11 / 10 : ℝ) * u + (4 / 5 : ℝ) * u ^ 2 ≤
                      4 * x ^ 2 + (4 / 5 : ℝ) * (u - (3 / 4 : ℝ) * x) * (u - 2 * x) := by
                  have hdx :
                      (4 * x ^ 2 + (4 / 5 : ℝ) * (u - (3 / 4 : ℝ) * x) * (u - 2 * x)) -
                        ((13 / 10 : ℝ) - (11 / 10 : ℝ) * u + (4 / 5 : ℝ) * u ^ 2) =
                      (x - 1 / 2) * ((26 / 5 : ℝ) * x + (13 / 5 : ℝ) - (11 / 5 : ℝ) * u) := by ring
                  have hpos1 : 0 < x - 1 / 2 := by linarith only [hx12]
                  have hpos2 : 0 ≤ (26 / 5 : ℝ) * x + (13 / 5 : ℝ) - (11 / 5 : ℝ) * u := by
                    linarith only [hx12, hu32]
                  nlinarith only [hdx, hpos1, hpos2]
                have hrem :
                    (1 / 2 : ℝ) * (u + Y) ^ 2 ≤
                      (13 / 10 : ℝ) - (11 / 10 : ℝ) * u + (4 / 5 : ℝ) * u ^ 2 +
                        (4 / 7 : ℝ) * Y * (u + 1) := by
                  have hclean :
                      ((13 / 10 : ℝ) - (11 / 10 : ℝ) * u + (4 / 5 : ℝ) * u ^ 2 +
                        (4 / 7 : ℝ) * Y * (u + 1)) - (1 / 2 : ℝ) * (u + Y) ^ 2 =
                      (3 / 10 : ℝ) * (3 / 2 - u) ^ 2 + (1 / 5 : ℝ) * (3 / 2 - u) +
                      (3 / 7 : ℝ) * (3 / 2 - u) * Y + (1 / 2 : ℝ) * (1 / 2 - Y) * Y +
                      ((13 / 40 : ℝ) - (9 / 28 : ℝ) * Y) := by ring
                  have ha1 : 0 ≤ 3 / 2 - u := by linarith only [hu32]
                  have ha2 : 0 ≤ 1 / 2 - Y := by linarith only [hYhalf]
                  have ha3 : 0 ≤ (13 / 40 : ℝ) - (9 / 28 : ℝ) * Y := by linarith only [hYhalf]
                  nlinarith only [hclean, ha1, ha2, ha3, hY_nn]
                linarith only [hprod, hmon_x, hrem]
    have hW2_pos : 0 < W ^ 2 := sq_pos_of_pos hW
    have hVmax : W ^ 2 * max L1 M ≤ V := by
      rcases max_cases L1 M with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · exact hL1
      · exact hM
    have hEqL : (1 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 - W) ^ 2 =
        W ^ 2 * ((1 / 2 : ℝ) * (S3 + Y - 1) ^ 2) := by
      dsimp only [S3, Y]; field_simp; ring
    rw [hEqL]
    nlinarith only [hmain, hW2_pos, hVmax]

/-! ### Part 6: Exact rational SOS closure lemmas for k = 10 and k = 11 -/

private lemma max_zero_sq_ge_tangent (t x : ℝ) (ht : 0 ≤ t) :
    2 * t * x - t ^ 2 ≤ (max 0 x) ^ 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
    nlinarith only [sq_nonneg (x - t)]
  · push Not at hx
    rw [max_eq_left (le_of_lt hx)]
    nlinarith only [ht, hx, sq_nonneg t]

private lemma close_k10_singleton {P2 A1 M1 M2 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + (1 - M1 - M2) ^ 2 / 8 ≤ P2)
    (hA1 : A1 ≤ M1 * M2) :
    (49 / 625 : ℝ) < P2 ^ 2 + 4 * A1 ^ 2 + (2 / 22 : ℝ) * (1 - P2 - 2 * A1) ^ 2 := by
  have h1 : 2 * (14 / 125 : ℝ) * P2 - (14 / 125) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 14 / 125)]
  have h2 : 8 * (57 / 2000 : ℝ) * A1 - 4 * (57 / 2000) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 57 / 2000)]
  have h3 : (2 / 22 : ℝ) * (2 * (831 / 1000 : ℝ) * (1 - P2 - 2 * A1) - (831 / 1000) ^ 2) ≤
      (2 / 22 : ℝ) * (1 - P2 - 2 * A1) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * A1) - 831 / 1000)]
  have h4 : (102 / 1375 : ℝ) * (A1 - M1 * M2) ≤ 0 := by linarith only [hA1]
  have h5 : (401 / 5500 : ℝ) * (M1 ^ 2 + M2 ^ 2 + (1 - M1 - M2) ^ 2 / 8) ≤
      (401 / 5500 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (2 * (14 / 125 : ℝ) * (M1 ^ 2 + M2 ^ 2 + (1 - M1 - M2) ^ 2 / 8) - (14 / 125) ^ 2) +
      (8 * (57 / 2000 : ℝ) * A1 - 4 * (57 / 2000) ^ 2) +
      (2 / 22 : ℝ) * (2 * (831 / 1000 : ℝ) * (1 - (M1 ^ 2 + M2 ^ 2 + (1 - M1 - M2) ^ 2 / 8) - 2 * A1) -
        (831 / 1000) ^ 2) +
      (102 / 1375 : ℝ) * (A1 - M1 * M2) - 49 / 625 =
      (3609 / 44000 : ℝ) * ((M1 - 401 / 2378) + (-1231 / 3609 : ℝ) * (M2 - 401 / 2378)) ^ 2 +
      (13079 / 180450 : ℝ) * (M2 - 401 / 2378) ^ 2 + 521931 / 3269750000 := by ring
  have hpos : 0 < (3609 / 44000 : ℝ) *
        ((M1 - 401 / 2378) + (-1231 / 3609 : ℝ) * (M2 - 401 / 2378)) ^ 2 +
      (13079 / 180450 : ℝ) * (M2 - 401 / 2378) ^ 2 + 521931 / 3269750000 := by positivity
  linarith only [h1, h2, h3, h4, h5, hid, hpos]

private lemma close_k10_2pairs_a {P2 A1 A2 M1 M2 M3 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2) + (2 / 20 : ℝ) * (1 - P2 - 2 * (A1 + A2)) ^ 2 +
      4 * (max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 := by
  have h1 : 2 * (11 / 100 : ℝ) * P2 - (11 / 100) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 11 / 100)]
  have h2 : 8 * (31 / 1000 : ℝ) * A1 - 4 * (31 / 1000) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 31 / 1000)]
  have h3 : 8 * (69 / 2000 : ℝ) * A2 - 4 * (69 / 2000) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 69 / 2000)]
  have h4 : (2 / 20 : ℝ) * (2 * (759 / 1000 : ℝ) * (1 - P2 - 2 * (A1 + A2)) - (759 / 1000) ^ 2) ≤
      (2 / 20 : ℝ) * (1 - P2 - 2 * (A1 + A2)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2)) - 759 / 1000)]
  have h5 := max_zero_sq_ge_tangent (139 / 20000 : ℝ) (A1 - M1 * M2) (by norm_num)
  have h6 := max_zero_sq_ge_tangent (69 / 5000 : ℝ) (A2 - M1 * M3) (by norm_num)
  have hP2' : (341 / 5000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7) ≤
      (341 / 5000 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (341 / 5000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7) -
      (139 / 2500 : ℝ) * (M1 * M2) - (69 / 2500 : ℝ) * (M1 * M3) +
      (-(11 / 100 : ℝ) ^ 2 - 4 * (31 / 1000) ^ 2 - 4 * (69 / 2000) ^ 2 +
        (2 / 20 : ℝ) * (2 * (759 / 1000) - (759 / 1000) ^ 2) -
        4 * (139 / 20000) ^ 2 - (69 / 5000) ^ 2) - 49 / 625 =
      (341 / 4375 : ℝ) * ((M1 - 20801 / 125688) + (-79 / 341 : ℝ) * (M2 - 28085 / 188532) +
        (-71 / 1364 : ℝ) * (M3 - 5420 / 47133)) ^ 2 +
      (3144 / 42625 : ℝ) * ((M2 - 28085 / 188532) + (5003 / 41920 : ℝ) * (M3 - 5420 / 47133)) ^ 2 +
      (16072353 / 209600000 : ℝ) * (M3 - 5420 / 47133) ^ 2 + 49388429 / 188532000000 := by ring
  have hpos : 0 < (341 / 4375 : ℝ) * ((M1 - 20801 / 125688) +
        (-79 / 341 : ℝ) * (M2 - 28085 / 188532) + (-71 / 1364 : ℝ) * (M3 - 5420 / 47133)) ^ 2 +
      (3144 / 42625 : ℝ) * ((M2 - 28085 / 188532) + (5003 / 41920 : ℝ) * (M3 - 5420 / 47133)) ^ 2 +
      (16072353 / 209600000 : ℝ) * (M3 - 5420 / 47133) ^ 2 + 49388429 / 188532000000 := by positivity
  linarith only [h1, h2, h3, h4, h5, h6, hP2', hid, hpos]

private lemma close_k10_2pairs_b {P2 A1 A2 M1 M2 M3 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2) + (2 / 20 : ℝ) * (1 - P2 - 2 * (A1 + A2)) ^ 2 +
      (max 0 (A1 - M1 * M2)) ^ 2 + 4 * (max 0 (A2 - M1 * M3)) ^ 2 := by
  have h := close_k10_2pairs_a (P2 := P2) (A1 := A2) (A2 := A1) (M1 := M1) (M2 := M3) (M3 := M2)
    (by linarith only [hP2])
  linarith only [h]

private lemma close_k10_3pairs {P2 A1 A2 A3 M1 M2 M3 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) +
      (2 / 18 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3)) ^ 2 +
      (max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 + (max 0 (A3 - M1 * M3)) ^ 2 := by
  have h1 : 2 * (27 / 250 : ℝ) * P2 - (27 / 250) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 27 / 250)]
  have h2 : 8 * (17 / 500 : ℝ) * A1 - 4 * (17 / 500) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 17 / 500)]
  have h3 : 8 * (7 / 200 : ℝ) * A2 - 4 * (7 / 200) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 7 / 200)]
  have h4 : 8 * (7 / 200 : ℝ) * A3 - 4 * (7 / 200) ^ 2 ≤ 4 * A3 ^ 2 := by
    nlinarith only [sq_nonneg (A3 - 7 / 200)]
  have h5 : (2 / 18 : ℝ) * (2 * (171 / 250 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3)) - (171 / 250) ^ 2) ≤
      (2 / 18 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2 + A3)) - 171 / 250)]
  have h6 := max_zero_sq_ge_tangent (2 / 125 : ℝ) (A1 - M1 * M2) (by norm_num)
  have h7 := max_zero_sq_ge_tangent (3 / 250 : ℝ) (A2 - M1 * M3) (by norm_num)
  have h8 := max_zero_sq_ge_tangent (3 / 250 : ℝ) (A3 - M1 * M3) (by norm_num)
  have hP2' : (8 / 125 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7) ≤
      (8 / 125 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (8 / 125 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7) -
      (4 / 125 : ℝ) * (M1 * M2) - (6 / 125 : ℝ) * (M1 * M3) +
      (-(27 / 250 : ℝ) ^ 2 - 4 * (17 / 500) ^ 2 - 8 * (7 / 200) ^ 2 +
        (2 / 18 : ℝ) * (2 * (171 / 250) - (171 / 250) ^ 2) -
        (2 / 125) ^ 2 - 2 * (3 / 250) ^ 2) - 49 / 625 =
      (64 / 875 : ℝ) * ((M1 - 26 / 157) + (-3 / 32 : ℝ) * (M2 - 77 / 628) +
        (-13 / 64 : ℝ) * (M3 - 45 / 314)) ^ 2 +
      (29 / 400 : ℝ) * ((M2 - 77 / 628) + (31 / 290 : ℝ) * (M3 - 45 / 314)) ^ 2 +
      (1256 / 18125 : ℝ) * (M3 - 45 / 314) ^ 2 + 3561 / 19625000 := by ring
  have hpos : 0 < (64 / 875 : ℝ) * ((M1 - 26 / 157) + (-3 / 32 : ℝ) * (M2 - 77 / 628) +
        (-13 / 64 : ℝ) * (M3 - 45 / 314)) ^ 2 +
      (29 / 400 : ℝ) * ((M2 - 77 / 628) + (31 / 290 : ℝ) * (M3 - 45 / 314)) ^ 2 +
      (1256 / 18125 : ℝ) * (M3 - 45 / 314) ^ 2 + 3561 / 19625000 := by positivity
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, hP2', hid, hpos]

private lemma close_k11_2singletons {P2 A1 A2 M1 M2 M3 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 8 ≤ P2)
    (hA1 : A1 ≤ M1 * M2) (hA2 : A2 ≤ M1 * M3) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2) + (2 / 20 : ℝ) * (1 - P2 - 2 * (A1 + A2)) ^ 2 := by
  have h1 : 2 * (29 / 250 : ℝ) * P2 - (29 / 250) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 29 / 250)]
  have h2 : 8 * (59 / 2000 : ℝ) * A1 - 4 * (59 / 2000) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 59 / 2000)]
  have h3 : 8 * (59 / 2000 : ℝ) * A2 - 4 * (59 / 2000) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 59 / 2000)]
  have h4 : (2 / 20 : ℝ) * (2 * (383 / 500 : ℝ) * (1 - P2 - 2 * (A1 + A2)) - (383 / 500) ^ 2) ≤
      (2 / 20 : ℝ) * (1 - P2 - 2 * (A1 + A2)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2)) - 383 / 500)]
  have h5 : (44 / 625 : ℝ) * (A1 - M1 * M2) ≤ 0 := by linarith only [hA1]
  have h6 : (44 / 625 : ℝ) * (A2 - M1 * M3) ≤ 0 := by linarith only [hA2]
  have hP2' : (197 / 2500 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 8) ≤
      (197 / 2500 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (197 / 2500 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 8) -
      (44 / 625 : ℝ) * (M1 * M2) - (44 / 625 : ℝ) * (M1 * M3) +
      (-(29 / 250 : ℝ) ^ 2 - 8 * (59 / 2000) ^ 2 +
        (2 / 20 : ℝ) * (2 * (383 / 500) - (383 / 500) ^ 2)) - 49 / 625 =
      (1773 / 20000 : ℝ) * ((M1 - 73481 / 372339) + (-169 / 591 : ℝ) * (M2 - 18715 / 124113) +
        (-169 / 591 : ℝ) * (M3 - 18715 / 124113)) ^ 2 +
      (4009 / 49250 : ℝ) * ((M2 - 18715 / 124113) + (1281 / 40090 : ℝ) * (M3 - 18715 / 124113)) ^ 2 +
      (8150087 / 100225000 : ℝ) * (M3 - 18715 / 124113) ^ 2 + 298775087 / 465423750000 := by ring
  have hpos : 0 < (1773 / 20000 : ℝ) * ((M1 - 73481 / 372339) +
        (-169 / 591 : ℝ) * (M2 - 18715 / 124113) + (-169 / 591 : ℝ) * (M3 - 18715 / 124113)) ^ 2 +
      (4009 / 49250 : ℝ) * ((M2 - 18715 / 124113) + (1281 / 40090 : ℝ) * (M3 - 18715 / 124113)) ^ 2 +
      (8150087 / 100225000 : ℝ) * (M3 - 18715 / 124113) ^ 2 + 298775087 / 465423750000 := by
    positivity
  linarith only [h1, h2, h3, h4, h5, h6, hP2', hid, hpos]

private lemma close_k11_4pairs_M2M3 {P2 A1 A2 A3 A4 M1 M2 M3 M4 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2) +
      (2 / 16 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) ^ 2 +
      (8 / 9 : ℝ) * ((max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 +
        (max 0 (A3 - M2 * M3)) ^ 2 + (max 0 (A4 - M1 * M4)) ^ 2) := by
  have h1 : 2 * (13 / 125 : ℝ) * P2 - (13 / 125) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 13 / 125)]
  have h2 : 8 * (71 / 2000 : ℝ) * A1 - 4 * (71 / 2000) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 71 / 2000)]
  have h3 : 8 * (71 / 2000 : ℝ) * A2 - 4 * (71 / 2000) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 71 / 2000)]
  have h4 : 8 * (7 / 200 : ℝ) * A3 - 4 * (7 / 200) ^ 2 ≤ 4 * A3 ^ 2 := by
    nlinarith only [sq_nonneg (A3 - 7 / 200)]
  have h5 : 8 * (69 / 2000 : ℝ) * A4 - 4 * (69 / 2000) ^ 2 ≤ 4 * A4 ^ 2 := by
    nlinarith only [sq_nonneg (A4 - 69 / 2000)]
  have h6 : (2 / 16 : ℝ) * (2 * (123 / 200 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) - (123 / 200) ^ 2) ≤
      (2 / 16 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2 + A3 + A4)) - 123 / 200)]
  have ht1 := max_zero_sq_ge_tangent (423 / 32000 : ℝ) (A1 - M1 * M2) (by norm_num)
  have ht2 := max_zero_sq_ge_tangent (423 / 32000 : ℝ) (A2 - M1 * M3) (by norm_num)
  have ht3 := max_zero_sq_ge_tangent (99 / 6400 : ℝ) (A3 - M2 * M3) (by norm_num)
  have ht4 := max_zero_sq_ge_tangent (567 / 32000 : ℝ) (A4 - M1 * M4) (by norm_num)
  have hP2' : (217 / 4000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) ≤
      (217 / 4000 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (217 / 4000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) -
      (47 / 2000 : ℝ) * (M1 * M2) - (47 / 2000 : ℝ) * (M1 * M3) -
      (11 / 400 : ℝ) * (M2 * M3) - (63 / 2000 : ℝ) * (M1 * M4) +
      (-(13 / 125 : ℝ) ^ 2 - 8 * (71 / 2000) ^ 2 - 4 * (7 / 200) ^ 2 - 4 * (69 / 2000) ^ 2 +
        (2 / 16 : ℝ) * (2 * (123 / 200) - (123 / 200) ^ 2) -
        (8 / 9 : ℝ) * (2 * (423 / 32000) ^ 2 + (99 / 6400) ^ 2 + (567 / 32000) ^ 2)) - 49 / 625 =
      (31 / 500 : ℝ) * ((M1 - 1019249 / 6503688) + (-2 / 31 : ℝ) * (M2 - 72695 / 541974) +
        (-2 / 31 : ℝ) * (M3 - 72695 / 541974) + (-4 / 31 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (957 / 15500 : ℝ) * ((M2 - 72695 / 541974) + (-97 / 957 : ℝ) * (M3 - 72695 / 541974) +
        (299 / 2552 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (1462 / 23925 : ℝ) * ((M3 - 72695 / 541974) + (897 / 6880 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (812961 / 13760000 : ℝ) * (M4 - 90799 / 812961) ^ 2 + 1567607467 / 5202950400000 := by ring
  have hpos : 0 < (31 / 500 : ℝ) * ((M1 - 1019249 / 6503688) +
        (-2 / 31 : ℝ) * (M2 - 72695 / 541974) + (-2 / 31 : ℝ) * (M3 - 72695 / 541974) +
        (-4 / 31 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (957 / 15500 : ℝ) * ((M2 - 72695 / 541974) + (-97 / 957 : ℝ) * (M3 - 72695 / 541974) +
        (299 / 2552 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (1462 / 23925 : ℝ) * ((M3 - 72695 / 541974) + (897 / 6880 : ℝ) * (M4 - 90799 / 812961)) ^ 2 +
      (812961 / 13760000 : ℝ) * (M4 - 90799 / 812961) ^ 2 + 1567607467 / 5202950400000 := by
    positivity
  linarith only [h1, h2, h3, h4, h5, h6, ht1, ht2, ht3, ht4, hP2', hid, hpos]

private lemma close_k11_4pairs_M1M4 {P2 A1 A2 A3 A4 M1 M2 M3 M4 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2) +
      (2 / 16 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) ^ 2 +
      (8 / 9 : ℝ) * ((max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 +
        (max 0 (A3 - M1 * M4)) ^ 2 + (max 0 (A4 - M1 * M4)) ^ 2) := by
  have h1 : 2 * (21 / 200 : ℝ) * P2 - (21 / 200) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 21 / 200)]
  have h2 : 8 * (7 / 200 : ℝ) * A1 - 4 * (7 / 200) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 7 / 200)]
  have h3 : 8 * (7 / 200 : ℝ) * A2 - 4 * (7 / 200) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 7 / 200)]
  have h4 : 8 * (71 / 2000 : ℝ) * A3 - 4 * (71 / 2000) ^ 2 ≤ 4 * A3 ^ 2 := by
    nlinarith only [sq_nonneg (A3 - 71 / 2000)]
  have h5 : 8 * (71 / 2000 : ℝ) * A4 - 4 * (71 / 2000) ^ 2 ≤ 4 * A4 ^ 2 := by
    nlinarith only [sq_nonneg (A4 - 71 / 2000)]
  have h6 : (2 / 16 : ℝ) * (2 * (613 / 1000 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) - (613 / 1000) ^ 2) ≤
      (2 / 16 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2 + A3 + A4)) - 613 / 1000)]
  have ht1 := max_zero_sq_ge_tangent (477 / 32000 : ℝ) (A1 - M1 * M2) (by norm_num)
  have ht2 := max_zero_sq_ge_tangent (477 / 32000 : ℝ) (A2 - M1 * M3) (by norm_num)
  have ht3 := max_zero_sq_ge_tangent (81 / 6400 : ℝ) (A3 - M1 * M4) (by norm_num)
  have ht4 := max_zero_sq_ge_tangent (81 / 6400 : ℝ) (A4 - M1 * M4) (by norm_num)
  have hP2' : (227 / 4000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) ≤
      (227 / 4000 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (227 / 4000 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) -
      (53 / 2000 : ℝ) * (M1 * M2) - (53 / 2000 : ℝ) * (M1 * M3) - (18 / 400 : ℝ) * (M1 * M4) +
      (-(21 / 200 : ℝ) ^ 2 - 8 * (7 / 200) ^ 2 - 8 * (71 / 2000) ^ 2 +
        (2 / 16 : ℝ) * (2 * (613 / 1000) - (613 / 1000) ^ 2) -
        (8 / 9 : ℝ) * (2 * (477 / 32000) ^ 2 + 2 * (81 / 6400) ^ 2)) - 49 / 625 =
      (227 / 3500 : ℝ) * ((M1 - 96021 / 557039) + (-18 / 227 : ℝ) * (M2 - 60230 / 557039) +
        (-18 / 227 : ℝ) * (M3 - 60230 / 557039) + (-403 / 1816 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (1463 / 22700 : ℝ) * ((M2 - 60230 / 557039) + (6991 / 58520 : ℝ) * (M3 - 60230 / 557039) +
        (115 / 1064 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (14870997 / 234080000 : ℝ) * ((M3 - 60230 / 557039) +
        (6325 / 65511 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (126447853 / 2096352000 : ℝ) * (M4 - 75881 / 557039) ^ 2 + 2570427533 / 17825248000000 := by
    ring
  have hpos : 0 < (227 / 3500 : ℝ) * ((M1 - 96021 / 557039) +
        (-18 / 227 : ℝ) * (M2 - 60230 / 557039) + (-18 / 227 : ℝ) * (M3 - 60230 / 557039) +
        (-403 / 1816 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (1463 / 22700 : ℝ) * ((M2 - 60230 / 557039) + (6991 / 58520 : ℝ) * (M3 - 60230 / 557039) +
        (115 / 1064 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (14870997 / 234080000 : ℝ) * ((M3 - 60230 / 557039) +
        (6325 / 65511 : ℝ) * (M4 - 75881 / 557039)) ^ 2 +
      (126447853 / 2096352000 : ℝ) * (M4 - 75881 / 557039) ^ 2 + 2570427533 / 17825248000000 := by
    positivity
  linarith only [h1, h2, h3, h4, h5, h6, ht1, ht2, ht3, ht4, hP2', hid, hpos]

private lemma close_k11_7pairs_M2M3 {P2 A1 A2 A3 A4 A5 A6 A7 M1 M2 M3 M4 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 + A5 ^ 2 + A6 ^ 2 + A7 ^ 2) +
      (2 / 10 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) ^ 2 +
      (1 / 2 : ℝ) * ((max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 +
        (max 0 (A3 - M2 * M3)) ^ 2 + (max 0 (A4 - M1 * M4)) ^ 2 +
        (max 0 (A5 - M1 * M4)) ^ 2 + (max 0 (A6 - M1 * M4)) ^ 2 +
        (max 0 (A7 - M1 * M4)) ^ 2) := by
  have h0 : 2 * (21 / 200 : ℝ) * P2 - (21 / 200) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 21 / 200)]
  have h1 : 8 * (73 / 2000 : ℝ) * A1 - 4 * (73 / 2000) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 73 / 2000)]
  have h2 : 8 * (73 / 2000 : ℝ) * A2 - 4 * (73 / 2000) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 73 / 2000)]
  have h3 : 8 * (71 / 2000 : ℝ) * A3 - 4 * (71 / 2000) ^ 2 ≤ 4 * A3 ^ 2 := by
    nlinarith only [sq_nonneg (A3 - 71 / 2000)]
  have h4 : 8 * (37 / 1000 : ℝ) * A4 - 4 * (37 / 1000) ^ 2 ≤ 4 * A4 ^ 2 := by
    nlinarith only [sq_nonneg (A4 - 37 / 1000)]
  have h5 : 8 * (37 / 1000 : ℝ) * A5 - 4 * (37 / 1000) ^ 2 ≤ 4 * A5 ^ 2 := by
    nlinarith only [sq_nonneg (A5 - 37 / 1000)]
  have h6 : 8 * (37 / 1000 : ℝ) * A6 - 4 * (37 / 1000) ^ 2 ≤ 4 * A6 ^ 2 := by
    nlinarith only [sq_nonneg (A6 - 37 / 1000)]
  have h7 : 8 * (37 / 1000 : ℝ) * A7 - 4 * (37 / 1000) ^ 2 ≤ 4 * A7 ^ 2 := by
    nlinarith only [sq_nonneg (A7 - 37 / 1000)]
  have hr : (2 / 10 : ℝ) * (2 * (191 / 500 : ℝ) *
      (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) - (191 / 500) ^ 2) ≤
      (2 / 10 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) - 191 / 500)]
  have ht1 := max_zero_sq_ge_tangent (17 / 1250 : ℝ) (A1 - M1 * M2) (by norm_num)
  have ht2 := max_zero_sq_ge_tangent (17 / 1250 : ℝ) (A2 - M1 * M3) (by norm_num)
  have ht3 := max_zero_sq_ge_tangent (27 / 1250 : ℝ) (A3 - M2 * M3) (by norm_num)
  have ht4 := max_zero_sq_ge_tangent (6 / 625 : ℝ) (A4 - M1 * M4) (by norm_num)
  have ht5 := max_zero_sq_ge_tangent (6 / 625 : ℝ) (A5 - M1 * M4) (by norm_num)
  have ht6 := max_zero_sq_ge_tangent (6 / 625 : ℝ) (A6 - M1 * M4) (by norm_num)
  have ht7 := max_zero_sq_ge_tangent (6 / 625 : ℝ) (A7 - M1 * M4) (by norm_num)
  have hP2' : (143 / 2500 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) ≤
      (143 / 2500 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (143 / 2500 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) -
      (17 / 1250 : ℝ) * (M1 * M2) - (17 / 1250 : ℝ) * (M1 * M3) -
      (27 / 1250 : ℝ) * (M2 * M3) - (24 / 625 : ℝ) * (M1 * M4) +
      (-(21 / 200 : ℝ) ^ 2 - 8 * (73 / 2000) ^ 2 - 4 * (71 / 2000) ^ 2 - 16 * (37 / 1000) ^ 2 +
        (2 / 10 : ℝ) * (2 * (191 / 500) - (191 / 500) ^ 2) -
        (1 / 2 : ℝ) * (2 * (17 / 1250) ^ 2 + (27 / 1250) ^ 2 + 4 * (6 / 625) ^ 2)) - 49 / 625 =
      (286 / 4375 : ℝ) * ((M1 - 1931787 / 13727939) + (3 / 143 : ℝ) * (M2 - 1529528 / 13727939) +
        (3 / 143 : ℝ) * (M3 - 1529528 / 13727939) + (-193 / 1144 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (1168 / 17875 : ℝ) * ((M2 - 1529528 / 13727939) + (-95 / 2336 : ℝ) * (M3 - 1529528 / 13727939) +
        (751 / 5840 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (38097 / 584000 : ℝ) * ((M3 - 1529528 / 13727939) +
        (1502 / 11205 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (13727939 / 224100000 : ℝ) * (M4 - 1659515 / 13727939) ^ 2 +
      4236453839 / 21449904687500 := by ring
  have hpos : 0 < (286 / 4375 : ℝ) * ((M1 - 1931787 / 13727939) +
        (3 / 143 : ℝ) * (M2 - 1529528 / 13727939) + (3 / 143 : ℝ) * (M3 - 1529528 / 13727939) +
        (-193 / 1144 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (1168 / 17875 : ℝ) * ((M2 - 1529528 / 13727939) + (-95 / 2336 : ℝ) * (M3 - 1529528 / 13727939) +
        (751 / 5840 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (38097 / 584000 : ℝ) * ((M3 - 1529528 / 13727939) +
        (1502 / 11205 : ℝ) * (M4 - 1659515 / 13727939)) ^ 2 +
      (13727939 / 224100000 : ℝ) * (M4 - 1659515 / 13727939) ^ 2 +
      4236453839 / 21449904687500 := by positivity
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, hr, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hP2', hid, hpos]

private lemma close_k11_7pairs_M1M4 {P2 A1 A2 A3 A4 A5 A6 A7 M1 M2 M3 M4 : ℝ}
    (hP2 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7 ≤ P2) :
    (49 / 625 : ℝ) <
      P2 ^ 2 + 4 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 + A5 ^ 2 + A6 ^ 2 + A7 ^ 2) +
      (2 / 10 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) ^ 2 +
      (1 / 2 : ℝ) * ((max 0 (A1 - M1 * M2)) ^ 2 + (max 0 (A2 - M1 * M3)) ^ 2 +
        (max 0 (A3 - M1 * M4)) ^ 2 + (max 0 (A4 - M1 * M4)) ^ 2 +
        (max 0 (A5 - M1 * M4)) ^ 2 + (max 0 (A6 - M1 * M4)) ^ 2 +
        (max 0 (A7 - M1 * M4)) ^ 2) := by
  have h0 : 2 * (21 / 200 : ℝ) * P2 - (21 / 200) ^ 2 ≤ P2 ^ 2 := by
    nlinarith only [sq_nonneg (P2 - 21 / 200)]
  have h1 : 8 * (9 / 250 : ℝ) * A1 - 4 * (9 / 250) ^ 2 ≤ 4 * A1 ^ 2 := by
    nlinarith only [sq_nonneg (A1 - 9 / 250)]
  have h2 : 8 * (9 / 250 : ℝ) * A2 - 4 * (9 / 250) ^ 2 ≤ 4 * A2 ^ 2 := by
    nlinarith only [sq_nonneg (A2 - 9 / 250)]
  have h3 : 8 * (37 / 1000 : ℝ) * A3 - 4 * (37 / 1000) ^ 2 ≤ 4 * A3 ^ 2 := by
    nlinarith only [sq_nonneg (A3 - 37 / 1000)]
  have h4 : 8 * (37 / 1000 : ℝ) * A4 - 4 * (37 / 1000) ^ 2 ≤ 4 * A4 ^ 2 := by
    nlinarith only [sq_nonneg (A4 - 37 / 1000)]
  have h5 : 8 * (37 / 1000 : ℝ) * A5 - 4 * (37 / 1000) ^ 2 ≤ 4 * A5 ^ 2 := by
    nlinarith only [sq_nonneg (A5 - 37 / 1000)]
  have h6 : 8 * (37 / 1000 : ℝ) * A6 - 4 * (37 / 1000) ^ 2 ≤ 4 * A6 ^ 2 := by
    nlinarith only [sq_nonneg (A6 - 37 / 1000)]
  have h7 : 8 * (37 / 1000 : ℝ) * A7 - 4 * (37 / 1000) ^ 2 ≤ 4 * A7 ^ 2 := by
    nlinarith only [sq_nonneg (A7 - 37 / 1000)]
  have hr : (2 / 10 : ℝ) * (2 * (381 / 1000 : ℝ) *
      (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) - (381 / 1000) ^ 2) ≤
      (2 / 10 : ℝ) * (1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - P2 - 2 * (A1 + A2 + A3 + A4 + A5 + A6 + A7)) - 381 / 1000)]
  have ht1 := max_zero_sq_ge_tangent (21 / 1250 : ℝ) (A1 - M1 * M2) (by norm_num)
  have ht2 := max_zero_sq_ge_tangent (21 / 1250 : ℝ) (A2 - M1 * M3) (by norm_num)
  have ht3 := max_zero_sq_ge_tangent (11 / 1250 : ℝ) (A3 - M1 * M4) (by norm_num)
  have ht4 := max_zero_sq_ge_tangent (11 / 1250 : ℝ) (A4 - M1 * M4) (by norm_num)
  have ht5 := max_zero_sq_ge_tangent (11 / 1250 : ℝ) (A5 - M1 * M4) (by norm_num)
  have ht6 := max_zero_sq_ge_tangent (11 / 1250 : ℝ) (A6 - M1 * M4) (by norm_num)
  have ht7 := max_zero_sq_ge_tangent (11 / 1250 : ℝ) (A7 - M1 * M4) (by norm_num)
  have hP2' : (36 / 625 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) ≤
      (36 / 625 : ℝ) * P2 := by linarith only [hP2]
  have hid :
      (36 / 625 : ℝ) * (M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7) -
      (21 / 1250 : ℝ) * (M1 * M2) - (21 / 1250 : ℝ) * (M1 * M3) - (55 / 1250 : ℝ) * (M1 * M4) +
      (-(21 / 200 : ℝ) ^ 2 - 8 * (9 / 250) ^ 2 - 20 * (37 / 1000) ^ 2 +
        (2 / 10 : ℝ) * (2 * (381 / 1000) - (381 / 1000) ^ 2) -
        (1 / 2 : ℝ) * (2 * (21 / 1250) ^ 2 + 5 * (11 / 1250) ^ 2)) - 49 / 625 =
      (288 / 4375 : ℝ) * ((M1 - 11568 / 75457) + (-1 / 384 : ℝ) * (M2 - 21890 / 226371) +
        (-1 / 384 : ℝ) * (M3 - 21890 / 226371) + (-241 / 1152 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (4213 / 64000 : ℝ) * ((M2 - 21890 / 226371) + (2633 / 21065 : ℝ) * (M3 - 21890 / 226371) +
        (143 / 1149 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (853128 / 13165625 : ℝ) * ((M3 - 21890 / 226371) +
        (7865 / 71094 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (452742 / 7405625 : ℝ) * (M4 - 10028 / 75457) ^ 2 + 1029559 / 943212500000 := by ring
  have hpos : 0 < (288 / 4375 : ℝ) * ((M1 - 11568 / 75457) +
        (-1 / 384 : ℝ) * (M2 - 21890 / 226371) + (-1 / 384 : ℝ) * (M3 - 21890 / 226371) +
        (-241 / 1152 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (4213 / 64000 : ℝ) * ((M2 - 21890 / 226371) + (2633 / 21065 : ℝ) * (M3 - 21890 / 226371) +
        (143 / 1149 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (853128 / 13165625 : ℝ) * ((M3 - 21890 / 226371) +
        (7865 / 71094 : ℝ) * (M4 - 10028 / 75457)) ^ 2 +
      (452742 / 7405625 : ℝ) * (M4 - 10028 / 75457) ^ 2 + 1029559 / 943212500000 := by positivity
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, hr, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hP2', hid, hpos]

/-! ### Part 7: F2 geometry and extraG lower bounds for |E| <= 5 (max_line <= 3) -/

private def perp (v : F2) : F2 := pair (-(v 1)) (v 0)

private lemma perp_ne_zero {v : F2} (hv : v ≠ 0) : perp v ≠ 0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · have h1 := congrFun h 1
    simpa [perp, pair] using h1
  · have h0 := congrFun h 0
    simpa [perp, pair] using h0

private lemma dot_perp_self (v : F2) : dot (perp v) v = 0 := by
  simp only [dot, perp, pair, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
  ring

private lemma dot_perp_eq_zero_iff {v w : F2} (hv : v ≠ 0) :
    dot (perp v) w = 0 ↔ ∃ t : ZMod 5, w = t • v := by
  constructor
  · intro hd
    have hdet : -(v 1) * w 0 + v 0 * w 1 = 0 := by
      simpa [dot, perp, pair, Fin.sum_univ_two] using hd
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · refine ⟨w 0 * (v 0)⁻¹, ?_⟩
      funext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul]
        calc w 0 = w 0 * 1 := (mul_one _).symm
          _ = w 0 * ((v 0)⁻¹ * v 0) := by rw [inv_mul_cancel₀ h0]
          _ = w 0 * (v 0)⁻¹ * v 0 := by ring
      · simp only [Pi.smul_apply, smul_eq_mul]
        have heq : v 0 * w 1 = w 0 * v 1 := by linear_combination hdet
        calc w 1 = (v 0)⁻¹ * (v 0 * w 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
          _ = (v 0)⁻¹ * (w 0 * v 1) := by rw [heq]
          _ = w 0 * (v 0)⁻¹ * v 1 := by ring
    · refine ⟨w 1 * (v 1)⁻¹, ?_⟩
      funext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul]
        have heq : v 1 * w 0 = w 1 * v 0 := by linear_combination -hdet
        calc w 0 = (v 1)⁻¹ * (v 1 * w 0) := by
              rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
          _ = (v 1)⁻¹ * (w 1 * v 0) := by rw [heq]
          _ = w 1 * (v 1)⁻¹ * v 0 := by ring
      · simp only [Pi.smul_apply, smul_eq_mul]
        calc w 1 = w 1 * 1 := (mul_one _).symm
          _ = w 1 * ((v 1)⁻¹ * v 1) := by rw [inv_mul_cancel₀ h1]
          _ = w 1 * (v 1)⁻¹ * v 1 := by ring
  · rintro ⟨t, rfl⟩
    rw [dot_smul, dot_perp_self, mul_zero]

private lemma smul_ne_zero_F2 {v : F2} (hv : v ≠ 0) {c : ZMod 5} (hc : c ≠ 0) : c • v ≠ 0 := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply hv
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

private lemma smul_left_cancel_F2 {v : F2} (hv : v ≠ 0) {a b : ZMod 5} (h : a • v = b • v) :
    a = b := by
  by_contra hne
  have hsub : (a - b) • v = 0 := by rw [sub_smul, h, sub_self]
  exact smul_ne_zero_F2 hv (sub_ne_zero.mpr hne) hsub

private lemma two_smul_ne_zero_F2 {v : F2} (hv : v ≠ 0) : (2 : ZMod 5) • v ≠ 0 :=
  smul_ne_zero_F2 hv (by decide)

private lemma two_smul_eq_add (v : F2) : (2 : ZMod 5) • v = v + v := by
  funext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]; ring

private noncomputable def extraG_on (g : F2 → ℂ) (H : Finset F2) : ℝ :=
  2 * ∑ h ∈ H, ‖ac g h‖ ^ 2

private lemma extraG_on_mono (g : F2 → ℂ) {H₁ H₂ : Finset F2} (hsub : H₁ ⊆ H₂) :
    extraG_on g H₁ ≤ extraG_on g H₂ := by
  unfold extraG_on
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun h => ‖ac g h‖ ^ 2) fun _ _ _ => sq_nonneg _
  linarith only [h]

private lemma extraG_on_union (g : F2 → ℂ) {H₁ H₂ : Finset F2} (hd : Disjoint H₁ H₂) :
    extraG_on g (H₁ ∪ H₂) = extraG_on g H₁ + extraG_on g H₂ := by
  unfold extraG_on
  rw [Finset.sum_union hd]
  ring

private lemma extraG_on_pair (g : F2 → ℂ) {h : F2} (hh : h ≠ 0) :
    extraG_on g ({h, -h} : Finset F2) = 4 * ‖ac g h‖ ^ 2 := by
  unfold extraG_on
  rw [Finset.sum_pair (neg_ne_self_F2 hh).symm, norm_ac_neg_shift]
  ring

private lemma ac_sq_ge_single (g : F2 → ℂ) (h x₀ : F2)
    (huniq : ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 → x = x₀) :
    ‖g (x₀ + h)‖ ^ 2 * ‖g x₀‖ ^ 2 ≤ ‖ac g h‖ ^ 2 := by
  have h1 := norm_ac_sq_ge_two_s2_sub_s1_sq g h {x₀} (fun x h2 h1 =>
    Finset.mem_singleton.mpr (huniq x h2 h1))
  simp only [Finset.sum_singleton] at h1
  nlinarith only [h1]

private lemma ac_sq_ge_pair (g : F2 → ℂ) (h x₁ x₂ : F2) (hne : x₁ ≠ x₂)
    (hsub : ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 → x = x₁ ∨ x = x₂) :
    (‖g (x₁ + h)‖ * ‖g x₁‖ - ‖g (x₂ + h)‖ * ‖g x₂‖) ^ 2 ≤ ‖ac g h‖ ^ 2 := by
  have h1 := norm_ac_sq_ge_two_s2_sub_s1_sq g h {x₁, x₂} (fun x h2 h1 => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hsub x h2 h1)
  rw [Finset.sum_pair hne, Finset.sum_pair hne] at h1
  nlinarith only [h1]

private lemma ac_sq_ge_triple (g : F2 → ℂ) (h x₁ x₂ x₃ : F2)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hsub : ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 → x = x₁ ∨ x = x₂ ∨ x = x₃) :
    max 0 (2 * ((‖g (x₁ + h)‖ * ‖g x₁‖) ^ 2 + (‖g (x₂ + h)‖ * ‖g x₂‖) ^ 2 +
        (‖g (x₃ + h)‖ * ‖g x₃‖) ^ 2) -
      (‖g (x₁ + h)‖ * ‖g x₁‖ + ‖g (x₂ + h)‖ * ‖g x₂‖ + ‖g (x₃ + h)‖ * ‖g x₃‖) ^ 2) ≤
      ‖ac g h‖ ^ 2 := by
  refine max_le (sq_nonneg _) ?_
  have h1 := norm_ac_sq_ge_two_s2_sub_s1_sq g h {x₁, x₂, x₃} (fun x h2 h1 => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hsub x h2 h1)
  have h1n : x₁ ∉ ({x₂, x₃} : Finset F2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  rw [Finset.sum_insert h1n, Finset.sum_pair h23, Finset.sum_insert h1n, Finset.sum_pair h23] at h1
  linarith only [h1]

private lemma extraG_card_eq2 (g : F2 → ℂ) (W : ℝ) (_hW : 0 ≤ W)
    (hcard : (Finset.univ.filter fun x : F2 => g x ≠ 0).card = 2)
    (hbound : ∀ x : F2, ‖g x‖ ^ 2 ≤ W) :
    4 * (max 0 ((∑ x : F2, ‖g x‖ ^ 2) - W)) ^ 2 ≤ extraG_on g (Finset.univ.erase (0 : F2)) := by
  classical
  let E := Finset.univ.filter fun x : F2 => g x ≠ 0
  rcases Finset.card_eq_two.mp hcard with ⟨x₁, x₂, hne, hEeq⟩
  have hsum : ∑ x : F2, ‖g x‖ ^ 2 = ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 := by
    have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = ∑ x : F2, ‖g x‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => ?_
      have h0 : g x = 0 := by
        by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [← hsub]; dsimp only [E]; rw [hEeq, Finset.sum_pair hne]
  let h := x₂ - x₁
  have hh0 : h ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsubH : ({h, -h} : Finset F2) ⊆ Finset.univ.erase (0 : F2) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hh0, Finset.mem_univ _⟩
  have huniq : ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 → x = x₁ := by
    intro x hxh hx
    have hxE : x ∈ ({x₁, x₂} : Finset F2) := by
      rw [← hEeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hxhE : x + h ∈ ({x₁, x₂} : Finset F2) := by
      rw [← hEeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
    rcases hxE with hx1 | hx2
    · exact hx1
    · rw [hx2] at hxhE
      rcases hxhE with heq | heq
      · exfalso
        have h2 : (2 : ZMod 5) • h = 0 := by
          rw [two_smul_eq_add]; dsimp only [h] at heq ⊢
          have : x₂ + (x₂ - x₁) - x₁ = 0 := by rw [heq, sub_self]
          calc (x₂ - x₁) + (x₂ - x₁) = x₂ + (x₂ - x₁) - x₁ := by abel
            _ = 0 := this
        exact two_smul_ne_zero_F2 hh0 h2
      · exfalso
        apply hh0
        calc h = (x₂ + h) - x₂ := by abel
          _ = x₂ - x₂ := by rw [heq]
          _ = 0 := sub_self x₂
  have hac := ac_sq_ge_single g h x₁ huniq
  have hx1h : x₁ + h = x₂ := add_sub_cancel x₁ x₂
  rw [hx1h] at hac
  have hge : 4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2) ≤ extraG_on g (Finset.univ.erase (0 : F2)) := by
    have h1 := extraG_on_mono g hsubH
    rw [extraG_on_pair g hh0] at h1
    linarith only [h1, hac]
  rw [hsum]
  by_cases hpos : ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 ≤ W
  · rw [max_eq_left (by linarith only [hpos])]
    have : 0 ≤ 4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2) := by positivity
    linarith only [hge, this]
  · push Not at hpos
    rw [max_eq_right (by linarith only [hpos])]
    have hw1 := hbound x₁
    have hw2 := hbound x₂
    have hprod : W * (‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 - W) ≤ ‖g x₁‖ ^ 2 * ‖g x₂‖ ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hw2)]
    have hleW : ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 - W ≤ W := by linarith only [hw1, hw2]
    have hsq : (‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 - W) ^ 2 ≤ ‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2 := by
      nlinarith only [hprod, hleW, hpos]
    linarith only [hge, hsq]

private lemma extraG_isolated_ap3 (g : F2 → ℂ) (H : Finset F2) (a b c : F2) (W : ℝ)
    (hW : 0 ≤ W) (hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c)
    (hap : b - a = c - b)
    (hH_sub : ({b - a, -(b - a), (2 : ZMod 5) • (b - a), -((2 : ZMod 5) • (b - a))} : Finset F2) ⊆ H)
    (hiso_d : ∀ x : F2, g (x + (b - a)) ≠ 0 → g x ≠ 0 → x = a ∨ x = b)
    (hiso_2d : ∀ x : F2, g (x + (2 : ZMod 5) • (b - a)) ≠ 0 → g x ≠ 0 → x = a)
    (haW : ‖g a‖ ^ 2 ≤ W) (hbW : ‖g b‖ ^ 2 ≤ W) (hcW : ‖g c‖ ^ 2 ≤ W) :
    (max 0 (‖g a‖ ^ 2 + ‖g b‖ ^ 2 + ‖g c‖ ^ 2 - W)) ^ 2 ≤ extraG_on g H := by
  let d := b - a
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h2d0 : (2 : ZMod 5) • d ≠ 0 := two_smul_ne_zero_F2 hd0
  have hdisj : Disjoint ({d, -d} : Finset F2) ({(2 : ZMod 5) • d, -((2 : ZMod 5) • d)} : Finset F2) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have h1 : (1 : ZMod 5) • d = d := one_smul _ _
    have hm1 : (-1 : ZMod 5) • d = -d := by rw [neg_smul, one_smul]
    have hm2 : (-2 : ZMod 5) • d = -((2 : ZMod 5) • d) := by rw [neg_smul]
    rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
    · have : (1 : ZMod 5) = 2 := smul_left_cancel_F2 hd0 (by rw [h1]; exact heq)
      exact absurd this (by decide)
    · have : (1 : ZMod 5) = -2 := smul_left_cancel_F2 hd0 (by rw [h1, hm2]; exact heq)
      exact absurd this (by decide)
    · have : (-1 : ZMod 5) = 2 := smul_left_cancel_F2 hd0 (by rw [hm1]; exact heq)
      exact absurd this (by decide)
    · have : (-1 : ZMod 5) = -2 := smul_left_cancel_F2 hd0 (by rw [hm1, hm2]; exact heq)
      exact absurd this (by decide)
  have hunion : ({d, -d} : Finset F2) ∪ {(2 : ZMod 5) • d, -((2 : ZMod 5) • d)} =
      {d, -d, (2 : ZMod 5) • d, -((2 : ZMod 5) • d)} := by
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hge_sum : 4 * ‖ac g d‖ ^ 2 + 4 * ‖ac g ((2 : ZMod 5) • d)‖ ^ 2 ≤ extraG_on g H := by
    have h1 := extraG_on_mono g hH_sub
    rw [← hunion, extraG_on_union g hdisj, extraG_on_pair g hd0, extraG_on_pair g h2d0] at h1
    exact h1
  have hac_d := ac_sq_ge_pair g d a b hab hiso_d
  have had : a + d = b := add_sub_cancel a b
  have hbd : b + d = c := by
    dsimp only [d]; rw [hap]; exact add_sub_cancel b c
  have ha2d : a + (2 : ZMod 5) • d = c := by
    rw [two_smul_eq_add, ← add_assoc, had, hbd]
  rw [had, hbd] at hac_d
  have hac_2d := ac_sq_ge_single g ((2 : ZMod 5) • d) a hiso_2d
  rw [ha2d] at hac_2d
  have hfactor : (‖g b‖ * ‖g a‖ - ‖g c‖ * ‖g b‖) ^ 2 = ‖g b‖ ^ 2 * (‖g a‖ - ‖g c‖) ^ 2 := by ring
  rw [hfactor] at hac_d
  have halg := alg_ap3_bound (norm_nonneg (g a)) (norm_nonneg (g b)) (norm_nonneg (g c)) hW haW hbW hcW
  linarith only [hge_sum, hac_d, hac_2d, halg]

private lemma extraG_isolated_triple (g : F2 → ℂ) (H : Finset F2) (L : Finset F2) (W : ℝ)
    (hW : 0 ≤ W) (hL_card : L.card ≤ 3)
    (hH_diffs : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → y - x ∈ H)
    (hH_iso : ∀ x y : F2, g x ≠ 0 → g y ≠ 0 → y - x ∈ H → x ∈ L ∧ y ∈ L)
    (hWL : ∀ x ∈ L, ‖g x‖ ^ 2 ≤ W) :
    (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) - W)) ^ 2 ≤ extraG_on g H := by
  have hcard_cases : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 ∨ L.card = 3 := by omega
  rcases hcard_cases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, max_eq_left (by linarith only [hW])]
    unfold extraG_on
    have : 0 ≤ ∑ h ∈ H, ‖ac g h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [this]
  · rcases Finset.card_eq_one.mp h1 with ⟨x₁, rfl⟩
    rw [Finset.sum_singleton]
    have hx1 : ‖g x₁‖ ^ 2 ≤ W := hWL x₁ (Finset.mem_singleton_self x₁)
    rw [max_eq_left (by linarith only [hx1])]
    unfold extraG_on
    have : 0 ≤ ∑ h ∈ H, ‖ac g h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [this]
  · rcases Finset.card_eq_two.mp h2 with ⟨x₁, x₂, hne, rfl⟩
    rw [Finset.sum_pair hne]
    let d := x₂ - x₁
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hsub : ({d, -d} : Finset F2) ⊆ H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hH_diffs x₁ (by simp) x₂ (by simp) hne
      · have : -d = x₁ - x₂ := by dsimp only [d]; abel
        rw [this]; exact hH_diffs x₂ (by simp) x₁ (by simp) hne.symm
    have huniq : ∀ x : F2, g (x + d) ≠ 0 → g x ≠ 0 → x = x₁ := by
      intro x hxd hx
      have hmem := hH_iso x (x + d) hx hxd (by
        have : (x + d) - x = d := by abel
        rw [this]; exact hsub (by simp))
      have hx12 := hmem.1
      have hxd12 := hmem.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 hxd12
      rcases hx12 with hx1 | hx2
      · exact hx1
      · rw [hx2] at hxd12
        rcases hxd12 with heq | heq
        · exfalso
          have h2d : (2 : ZMod 5) • d = 0 := by
            rw [two_smul_eq_add]; dsimp only [d] at heq ⊢
            calc (x₂ - x₁) + (x₂ - x₁) = x₂ + (x₂ - x₁) - x₁ := by abel
              _ = x₁ - x₁ := by rw [heq]
              _ = 0 := sub_self x₁
          exact two_smul_ne_zero_F2 hd0 h2d
        · exfalso; apply hd0
          calc d = (x₂ + d) - x₂ := by abel
            _ = x₂ - x₂ := by rw [heq]
            _ = 0 := sub_self x₂
    have hac := ac_sq_ge_single g d x₁ huniq
    rw [add_sub_cancel] at hac
    have hge : 4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2) ≤ extraG_on g H := by
      have hm := extraG_on_mono g hsub
      rw [extraG_on_pair g hd0] at hm
      linarith only [hm, hac]
    have halg := alg_ap3_bound (norm_nonneg (g x₁)) (le_refl (0 : ℝ)) (norm_nonneg (g x₂)) hW
      (hWL x₁ (by simp)) (by linarith only [hW]) (hWL x₂ (by simp))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul] at halg
    linarith only [hge, halg]
  · rcases Finset.card_eq_three.mp h3 with ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩
    have hsum : ∑ x ∈ ({x₁, x₂, x₃} : Finset F2), ‖g x‖ ^ 2 =
        ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 := by
      have h1n : x₁ ∉ ({x₂, x₃} : Finset F2) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
      rw [Finset.sum_insert h1n, Finset.sum_pair h23]; ring
    rw [hsum]
    have hw1 : ‖g x₁‖ ^ 2 ≤ W := hWL x₁ (by simp)
    have hw2 : ‖g x₂‖ ^ 2 ≤ W := hWL x₂ (by simp)
    have hw3 : ‖g x₃‖ ^ 2 ≤ W := hWL x₃ (by simp)
    -- Helper to discharge any 3-AP ordering (a, b, c) with b - a = c - b
    have hap_case : ∀ a b c : F2, ({a, b, c} : Finset F2) = {x₁, x₂, x₃} →
        a ≠ b → a ≠ c → b ≠ c → b - a = c - b →
        (max 0 (‖g a‖ ^ 2 + ‖g b‖ ^ 2 + ‖g c‖ ^ 2 - W)) ^ 2 ≤ extraG_on g H := by
      intro a b c hset hab hac hbc hap
      have ha_m : a ∈ ({x₁, x₂, x₃} : Finset F2) := by rw [← hset]; simp
      have hb_m : b ∈ ({x₁, x₂, x₃} : Finset F2) := by rw [← hset]; simp
      have hc_m : c ∈ ({x₁, x₂, x₃} : Finset F2) := by rw [← hset]; simp
      let d := b - a
      have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have h2d_eq : (2 : ZMod 5) • d = c - a := by
        calc (2 : ZMod 5) • d = d + d := two_smul_eq_add d
          _ = (b - a) + (c - b) := by dsimp only [d]; rw [← hap]
          _ = c - a := by abel
      have hsub : ({d, -d, (2 : ZMod 5) • d, -((2 : ZMod 5) • d)} : Finset F2) ⊆ H := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact hH_diffs a ha_m b hb_m hab
        · have : -d = a - b := by dsimp only [d]; abel
          rw [this]; exact hH_diffs b hb_m a ha_m hab.symm
        · rw [h2d_eq]; exact hH_diffs a ha_m c hc_m hac
        · have : -((2 : ZMod 5) • d) = a - c := by rw [h2d_eq]; abel
          rw [this]; exact hH_diffs c hc_m a ha_m hac.symm
      have h3d : ∀ k : ZMod 5, a + k • d = c ↔ k = 2 := by
        intro k
        have : a + k • d = c ↔ k • d = (2 : ZMod 5) • d := by
          rw [h2d_eq]; constructor <;> intro h
          · calc k • d = (a + k • d) - a := by abel
              _ = c - a := by rw [h]
          · calc a + k • d = a + (c - a) := by rw [h]
              _ = c := add_sub_cancel a c
        rw [this]
        exact ⟨smul_left_cancel_F2 hd0, fun hk => by rw [hk]⟩
      have h3b : ∀ k : ZMod 5, a + k • d = b ↔ k = 1 := by
        intro k
        have : a + k • d = b ↔ k • d = (1 : ZMod 5) • d := by
          rw [one_smul]; dsimp only [d]; constructor <;> intro h
          · calc k • d = (a + k • d) - a := by abel
              _ = b - a := by rw [h]
          · calc a + k • d = a + (b - a) := by rw [h]
              _ = b := add_sub_cancel a b
        rw [this]
        exact ⟨smul_left_cancel_F2 hd0, fun hk => by rw [hk]⟩
      have h3a : ∀ k : ZMod 5, a + k • d = a ↔ k = 0 := by
        intro k
        have : a + k • d = a ↔ k • d = (0 : ZMod 5) • d := by
          rw [zero_smul]; constructor <;> intro h
          · calc k • d = (a + k • d) - a := by abel
              _ = a - a := by rw [h]
              _ = 0 := sub_self a
          · rw [h, add_zero]
        rw [this]
        exact ⟨smul_left_cancel_F2 hd0, fun hk => by rw [hk]⟩
      have hbd_eq : b = a + (1 : ZMod 5) • d := (h3b 1).mpr rfl |>.symm
      have hcd_eq : c = a + (2 : ZMod 5) • d := (h3d 2).mpr rfl |>.symm
      refine extraG_isolated_ap3 g H a b c W hW hab hac hbc hap hsub ?_ ?_ (hWL a ha_m) (hWL b hb_m) (hWL c hc_m)
      · intro x hxd hx
        have hmem := hH_iso x (x + d) hx hxd (by
          have : (x + d) - x = d := by abel
          rw [this]; exact hsub (by simp))
        have hx1 := hmem.1; have hx2 := hmem.2
        rw [← hset] at hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with hxa | hxb | hxc
        · exact Or.inl hxa
        · exact Or.inr hxb
        · rw [hxc] at hx2
          exfalso
          have hcd : c + d = a + (3 : ZMod 5) • d := by
            rw [hcd_eq]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hcd] at hx2
          rcases hx2 with hq | hq | hq
          · exact absurd ((h3a 3).mp hq) (by decide)
          · exact absurd ((h3b 3).mp hq) (by decide)
          · exact absurd ((h3d 3).mp hq) (by decide)
      · intro x hx2d hx
        have hmem := hH_iso x (x + (2 : ZMod 5) • d) hx hx2d (by
          have : (x + (2 : ZMod 5) • d) - x = (2 : ZMod 5) • d := by abel
          rw [this]; exact hsub (by simp))
        have hx1 := hmem.1; have hx2 := hmem.2
        rw [← hset] at hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with hxa | hxb | hxc
        · exact hxa
        · rw [hxb] at hx2
          exfalso
          have hb2 : b + (2 : ZMod 5) • d = a + (3 : ZMod 5) • d := by
            rw [hbd_eq]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hb2] at hx2
          rcases hx2 with hq | hq | hq
          · exact absurd ((h3a 3).mp hq) (by decide)
          · exact absurd ((h3b 3).mp hq) (by decide)
          · exact absurd ((h3d 3).mp hq) (by decide)
        · rw [hxc] at hx2
          exfalso
          have hc2 : c + (2 : ZMod 5) • d = a + (4 : ZMod 5) • d := by
            rw [hcd_eq]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hc2] at hx2
          rcases hx2 with hq | hq | hq
          · exact absurd ((h3a 4).mp hq) (by decide)
          · exact absurd ((h3b 4).mp hq) (by decide)
          · exact absurd ((h3d 4).mp hq) (by decide)
    by_cases hap1 : x₂ - x₁ = x₃ - x₂
    · exact hap_case x₁ x₂ x₃ rfl h12 h13 h23 hap1
    by_cases hap2 : x₁ - x₂ = x₃ - x₁
    · have h := hap_case x₂ x₁ x₃ (by ext z; simp; tauto) h12.symm h23 h13 hap2
      have heq : ‖g x₂‖ ^ 2 + ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 = ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 := by ring
      rw [heq] at h; exact h
    by_cases hap3 : x₃ - x₁ = x₂ - x₃
    · have h := hap_case x₁ x₃ x₂ (by ext z; simp; tauto) h13 h12 h23.symm hap3
      have heq : ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₂‖ ^ 2 = ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 := by ring
      rw [heq] at h; exact h
    -- Non-AP: all 6 nonzero differences +-d12, +-d13, +-d23 are pairwise distinct and unique!
    let d12 := x₂ - x₁
    let d13 := x₃ - x₁
    let d23 := x₃ - x₂
    have hd12 : d12 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
    have hd13 : d13 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
    have hd23 : d23 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
    have hdisj12_13 : Disjoint ({d12, -d12} : Finset F2) ({d13, -d13} : Finset F2) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · exact h23 (by dsimp only [d12, d13] at heq; calc x₂ = x₁ + (x₂ - x₁) := (add_sub_cancel _ _).symm
          _ = x₁ + (x₃ - x₁) := by rw [heq]
          _ = x₃ := add_sub_cancel _ _)
      · exact hap2 (by dsimp only [d12, d13] at heq; calc x₁ - x₂ = -(x₂ - x₁) := by abel
          _ = x₃ - x₁ := by rw [heq, neg_neg])
      · exact hap2 (by dsimp only [d12, d13] at heq; calc x₁ - x₂ = -(x₂ - x₁) := by abel
          _ = x₃ - x₁ := heq)
      · exact h23 (by
          dsimp only [d12, d13] at heq
          have h' := neg_inj.mp heq
          calc x₂ = x₁ + (x₂ - x₁) := (add_sub_cancel _ _).symm
            _ = x₁ + (x₃ - x₁) := by rw [h']
            _ = x₃ := add_sub_cancel _ _)
    have hdisj12_23 : Disjoint ({d12, -d12} : Finset F2) ({d23, -d23} : Finset F2) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · exact hap1 heq
      · exact h13 (by
          dsimp only [d12, d23] at heq
          have h' : x₂ - x₁ = x₂ - x₃ := by
            calc x₂ - x₁ = -(x₃ - x₂) := heq
              _ = x₂ - x₃ := by abel
          calc x₁ = x₂ - (x₂ - x₁) := by abel
            _ = x₂ - (x₂ - x₃) := by rw [h']
            _ = x₃ := by abel)
      · exact h13 (by
          dsimp only [d12, d23] at heq
          have h' : x₁ - x₂ = x₃ - x₂ := by
            calc x₁ - x₂ = -(x₂ - x₁) := by abel
              _ = x₃ - x₂ := heq
          exact sub_left_inj.mp h')
      · exact hap1 (neg_inj.mp heq)
    have hdisj13_23 : Disjoint ({d13, -d13} : Finset F2) ({d23, -d23} : Finset F2) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · exact h12 (by
          dsimp only [d13, d23] at heq
          calc x₁ = x₃ - (x₃ - x₁) := by abel
            _ = x₃ - (x₃ - x₂) := by rw [heq]
            _ = x₂ := by abel)
      · exact hap3 (by
          dsimp only [d13, d23] at heq
          calc x₃ - x₁ = -(x₃ - x₂) := heq
            _ = x₂ - x₃ := by abel)
      · exact hap3 (by
          dsimp only [d13, d23] at heq
          calc x₃ - x₁ = -(-(x₃ - x₁)) := (neg_neg _).symm
            _ = -(x₃ - x₂) := by rw [heq]
            _ = x₂ - x₃ := by abel)
      · exact h12 (by
          dsimp only [d13, d23] at heq
          have h' := neg_inj.mp heq
          calc x₁ = x₃ - (x₃ - x₁) := by abel
            _ = x₃ - (x₃ - x₂) := by rw [h']
            _ = x₂ := by abel)
    have hsubH : ({d12, -d12} ∪ {d13, -d13} ∪ {d23, -d23} : Finset F2) ⊆ H := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
      · exact hH_diffs x₁ (by simp) x₂ (by simp) h12
      · have : -d12 = x₁ - x₂ := by dsimp only [d12]; abel
        rw [this]; exact hH_diffs x₂ (by simp) x₁ (by simp) h12.symm
      · exact hH_diffs x₁ (by simp) x₃ (by simp) h13
      · have : -d13 = x₁ - x₃ := by dsimp only [d13]; abel
        rw [this]; exact hH_diffs x₃ (by simp) x₁ (by simp) h13.symm
      · exact hH_diffs x₂ (by simp) x₃ (by simp) h23
      · have : -d23 = x₂ - x₃ := by dsimp only [d23]; abel
        rw [this]; exact hH_diffs x₃ (by simp) x₂ (by simp) h23.symm
    have huniq_pair : ∀ a b : F2, a ∈ ({x₁, x₂, x₃} : Finset F2) → b ∈ ({x₁, x₂, x₃} : Finset F2) →
        a ≠ b → (∀ x : F2, g (x + (b - a)) ≠ 0 → g x ≠ 0 → x = a) := by
      intro a b ha hb hab x hxd hx
      have hmem := hH_iso x (x + (b - a)) hx hxd (by
        have : (x + (b - a)) - x = b - a := by abel
        rw [this]; exact hH_diffs a ha b hb hab)
      have hx_in := hmem.1; have hxb_in := hmem.2
      by_contra hne
      have hdiff_eq : (x + (b - a)) - x = b - a := by abel
      -- All 6 ordered pairs in {x1, x2, x3} have distinct differences since not an AP!
      have hxne : x ≠ x + (b - a) := by
        intro heq; apply sub_ne_zero.mpr (Ne.symm hab)
        calc b - a = (x + (b - a)) - x := by abel
          _ = x - x := by rw [← heq]
          _ = 0 := sub_self x
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hx_in hxb_in
      -- Exhaustive check: every collision among distinct ordered pairs gives a = b, h12/h13/h23, or hap1/hap2/hap3!
      have hno2 : ∀ u v : F2, u ≠ v → u + (v - u) ≠ v - (v - u) → True := fun _ _ _ _ => trivial
      have h2ne0 : ∀ u v : F2, u ≠ v → (v - u) ≠ -(v - u) := fun u v huv =>
        (neg_ne_self_F2 (sub_ne_zero.mpr (Ne.symm huv))).symm
      have hd_in : ∀ p q : F2, p ∈ ({x₁, x₂, x₃} : Finset F2) → q ∈ ({x₁, x₂, x₃} : Finset F2) →
          p ≠ q → (q - p = b - a → p = a) := by
        intro p q hp hq hpq heq
        by_cases hpa : p = a
        · exact hpa
        exfalso
        by_cases hqb : q = b
        · exact hpa (by rw [hqb] at heq; linear_combination -heq)
        -- Every 3-element subset check: if u, v, w are 3 distinct elements of {x1,x2,x3}, v - u != w - v!
        have hno_ap : ∀ u v w : F2, u ∈ ({x₁, x₂, x₃} : Finset F2) →
            v ∈ ({x₁, x₂, x₃} : Finset F2) → w ∈ ({x₁, x₂, x₃} : Finset F2) →
            u ≠ v → u ≠ w → v ≠ w → v - u ≠ w - v := by
          intro u v w hu hv hw huv huw hvw hap_uv
          have h3eq : ({u, v, w} : Finset F2) = {x₁, x₂, x₃} := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            · have hc3 : ({u, v, w} : Finset F2).card = 3 := by
                have h1 : u ∉ ({v, w} : Finset F2) := by simp [huv, huw]
                rw [Finset.card_insert_of_notMem h1, Finset.card_pair hvw]
              have h1' : x₁ ∉ ({x₂, x₃} : Finset F2) := by simp [h12, h13]
              rw [hc3, Finset.card_insert_of_notMem h1', Finset.card_pair h23]
          have hsum3 : u + v + w = x₁ + x₂ + x₃ := by
            have h1 : ∑ z ∈ ({u, v, w} : Finset F2), z = ∑ z ∈ ({x₁, x₂, x₃} : Finset F2), z := by rw [h3eq]
            have h1u : u ∉ ({v, w} : Finset F2) := by simp [huv, huw]
            have h1x : x₁ ∉ ({x₂, x₃} : Finset F2) := by simp [h12, h13]
            rw [Finset.sum_insert h1u, Finset.sum_pair hvw, Finset.sum_insert h1x, Finset.sum_pair h23] at h1
            linear_combination h1
          have h3v : (3 : ZMod 5) • v = x₁ + x₂ + x₃ := by
            funext i
            have hsi := congrFun hsum3 i
            have hapi := congrFun hap_uv i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsi hapi ⊢
            linear_combination hsi + hapi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with hv1 | hv2 | hv3
          · apply hap2; rw [hv1] at h3v
            funext i; have hi := congrFun h3v i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
          · apply hap1; rw [hv2] at h3v
            funext i; have hi := congrFun h3v i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
          · apply hap3; rw [hv3] at h3v
            funext i; have hi := congrFun h3v i
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
        -- Since p, q, a, b lie in a 3-element set and p != q, a != b, p != a, q != b, we must have p = b or q = a!
        by_cases hpb : p = b
        · by_cases hqa : q = a
          · rw [hpb, hqa] at heq
            exact h2ne0 a b hab (by linear_combination -heq)
          · exact hno_ap a b q (by simpa using ha) (by simpa using hb) hq hab (Ne.symm hqa)
              (by rw [← hpb]; exact hpq) (by rw [hpb] at heq; exact heq.symm)
        · by_cases hqa : q = a
          · exact hno_ap p a b hp (by simpa using ha) (by simpa using hb) hpa hpb hab
              (by rw [hqa] at heq; exact heq)
          · -- All 4 of p, q, a, b distinct inside a 3-element set: impossible!
            have h4sub : ({p, q, a, b} : Finset F2) ⊆ {x₁, x₂, x₃} := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> [exact hp; exact hq; exact (by simpa using ha); exact (by simpa using hb)]
            have hc4 : ({p, q, a, b} : Finset F2).card = 4 := by
              have h1 : p ∉ ({q, a, b} : Finset F2) := by simp [hpq, hpa, hpb]
              have h2 : q ∉ ({a, b} : Finset F2) := by simp [hqa, hqb]
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hab]
            have hle := Finset.card_le_card h4sub
            have h1x : x₁ ∉ ({x₂, x₃} : Finset F2) := by simp [h12, h13]
            rw [hc4, Finset.card_insert_of_notMem h1x, Finset.card_pair h23] at hle
            omega
      exact hne (hd_in x (x + (b - a)) (by simpa using hx_in) (by simpa using hxb_in) hxne hdiff_eq)
    have hc12 := ac_sq_ge_single g d12 x₁ (huniq_pair x₁ x₂ (by simp) (by simp) h12)
    have hc13 := ac_sq_ge_single g d13 x₁ (huniq_pair x₁ x₃ (by simp) (by simp) h13)
    have hc23 := ac_sq_ge_single g d23 x₂ (huniq_pair x₂ x₃ (by simp) (by simp) h23)
    rw [add_sub_cancel] at hc12 hc13 hc23
    have hge_sum : 4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₂‖ ^ 2) ≤
        extraG_on g H := by
      have hm := extraG_on_mono g hsubH
      have hd_u : Disjoint ({d12, -d12} ∪ {d13, -d13} : Finset F2) ({d23, -d23} : Finset F2) :=
        Finset.disjoint_union_left.mpr ⟨hdisj12_23, hdisj13_23⟩
      rw [extraG_on_union g hd_u, extraG_on_union g hdisj12_13,
          extraG_on_pair g hd12, extraG_on_pair g hd13, extraG_on_pair g hd23] at hm
      linarith only [hm, hc12, hc13, hc23]
    have halg := alg_ap3_bound (norm_nonneg (g x₁)) (norm_nonneg (g x₂)) (norm_nonneg (g x₃)) hW hw1 hw2 hw3
    have hdom : 4 * (‖g x₁‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₂‖ ^ 2 * (‖g x₁‖ - ‖g x₃‖) ^ 2) ≤
        4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₂‖ ^ 2) := by
      have hid : 4 * (‖g x₂‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₂‖ ^ 2) -
          4 * (‖g x₁‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₂‖ ^ 2 * (‖g x₁‖ - ‖g x₃‖) ^ 2) =
          8 * ‖g x₂‖ ^ 2 * ‖g x₁‖ * ‖g x₃‖ := by ring
      have hnn : 0 ≤ 8 * ‖g x₂‖ ^ 2 * ‖g x₁‖ * ‖g x₃‖ := by positivity
      linarith only [hid, hnn]
    linarith only [hge_sum, halg, hdom]

private def MaxLineLe3 (E : Finset F2) : Prop :=
  ∀ ℓ : F2, ℓ ≠ 0 → ∀ c : ZMod 5, (E.filter fun x => dot ℓ x = c).card ≤ 3

private def NoThreeCollinear (E : Finset F2) : Prop :=
  ∀ ℓ : F2, ℓ ≠ 0 → ∀ c : ZMod 5, (E.filter fun x => dot ℓ x = c).card ≤ 2

private lemma not_collinear3_of_noThreeCollinear {E : Finset F2} (hno3 : NoThreeCollinear E)
    {a b c : F2} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : ZMod 5) :
    c - a ≠ t • (b - a) := by
  intro heq
  let ℓ := perp (b - a)
  have hℓ : ℓ ≠ 0 := perp_ne_zero (sub_ne_zero.mpr (Ne.symm hab))
  have hdb : dot ℓ b = dot ℓ a := by
    have h0 : dot ℓ (b - a) = 0 := dot_perp_self (b - a)
    have hsub : dot ℓ (b - a) = dot ℓ b - dot ℓ a := by
      have : b - a = b + (-1 : ZMod 5) • a := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, dot_add, dot_smul]; ring
    linear_combination h0 - hsub
  have hdc : dot ℓ c = dot ℓ a := by
    have h0 : dot ℓ (c - a) = 0 := by rw [heq, dot_smul, dot_perp_self, mul_zero]
    have hsub : dot ℓ (c - a) = dot ℓ c - dot ℓ a := by
      have : c - a = c + (-1 : ZMod 5) • a := by
        funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, dot_add, dot_smul]; ring
    linear_combination h0 - hsub
  have hsub : ({a, b, c} : Finset F2) ⊆ E.filter (fun x => dot ℓ x = dot ℓ a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hb, hdb⟩
    · exact Finset.mem_filter.mpr ⟨hc, hdc⟩
  have hc3 : ({a, b, c} : Finset F2).card = 3 := by
    have h1 : a ∉ ({b, c} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  have h2 := hno3 ℓ hℓ (dot ℓ a)
  omega

private lemma not_ap3_of_noThreeCollinear {E : Finset F2} (hno3 : NoThreeCollinear E)
    {a b c : F2} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : b - a ≠ c - b := by
  intro heq
  apply not_collinear3_of_noThreeCollinear hno3 ha hb hc hab hac hbc (2 : ZMod 5)
  calc c - a = (b - a) + (c - b) := by abel
    _ = (b - a) + (b - a) := by rw [heq]
    _ = (2 : ZMod 5) • (b - a) := (two_smul_eq_add _).symm

private lemma dot_sub_eq (ℓ x y : F2) : dot ℓ (x - y) = dot ℓ x - dot ℓ y := by
  rw [← dot_sub]; ring

private lemma dot_zero_right (ℓ : F2) : dot ℓ 0 = 0 := by
  simp [dot]

private lemma dot_comm_F2 (u v : F2) : dot u v = dot v u := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_smul_left (c : ZMod 5) (v x : F2) : dot (c • v) x = c * dot v x := by
  rw [dot_comm_F2, dot_smul, dot_comm_F2]

private lemma zmod5_neg_ne_self {r : ZMod 5} (hr : r ≠ 0) : -r ≠ r := by
  revert r hr; decide

private lemma zmod5_card3_class (T : Finset (ZMod 5)) (hcard : T.card = 3) :
    (∃ t₀ : ZMod 5, T = {t₀, t₀ + 1, t₀ + 2}) ∨
    (∃ t₀ : ZMod 5, T = {t₀, t₀ + 1, t₀ + 3}) := by
  revert T hcard; decide

private lemma zmod5_not_eq_not_neg {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a ≠ b) (hop : a + b ≠ 0) : b = 2 * a ∨ a = 2 * b := by
  revert a b ha hb hne hop; decide

private lemma extraG_on_coset_pair (g : F2 → ℂ) (ℓ : F2) {r : ZMod 5} (hr : r ≠ 0) :
    let Hr := Finset.univ.filter fun h : F2 => dot ℓ h = r
    let Hmr := Finset.univ.filter fun h : F2 => dot ℓ h = -r
    extraG_on g (Hr ∪ Hmr) = 4 * ∑ h ∈ Hr, ‖ac g h‖ ^ 2 := by
  intro Hr Hmr
  have hdisj : Disjoint Hr Hmr := by
    rw [Finset.disjoint_left]; intro h h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact zmod5_neg_ne_self hr (e2.symm.trans e1)
  rw [extraG_on_union g hdisj]
  unfold extraG_on
  have heq : ∑ h ∈ Hmr, ‖ac g h‖ ^ 2 = ∑ h ∈ Hr, ‖ac g h‖ ^ 2 := by
    refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
    · intro h hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [dot_neg, (Finset.mem_filter.mp hh).2, neg_neg]
    · intro a _ b _ hab; exact neg_inj.mp hab
    · intro h hh
      refine ⟨-h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg h⟩
      rw [dot_neg, (Finset.mem_filter.mp hh).2]
    · intro h _; rw [norm_ac_neg_shift]
  rw [heq]; ring

private lemma sum_norm_sq_eq_support (g : F2 → ℂ) :
    ∑ x : F2, ‖g x‖ ^ 2 = ∑ x ∈ Finset.univ.filter (fun x : F2 => g x ≠ 0), ‖g x‖ ^ 2 := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  have h0 : g x = 0 := by
    by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
  simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

private lemma extraG_card_le3 (g : F2 → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Finset.univ.filter fun x : F2 => g x ≠ 0).card ≤ 3)
    (hbound : ∀ x : F2, ‖g x‖ ^ 2 ≤ W) :
    (max 0 ((∑ x : F2, ‖g x‖ ^ 2) - W)) ^ 2 ≤ extraG_on g (Finset.univ.erase (0 : F2)) := by
  rw [sum_norm_sq_eq_support]
  refine extraG_isolated_triple g (Finset.univ.erase 0) (Finset.univ.filter fun x => g x ≠ 0) W hW
    hcard ?_ ?_ (fun x _ => hbound x)
  · intro x _ y _ hxy
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy), Finset.mem_univ _⟩
  · intro x y hx hy _
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

private lemma extraG_isolated_parallelogram (g : F2 → ℂ) (H : Finset F2)
    (x₁ x₂ x₃ x₄ : F2) (W : ℝ) (_hW : 0 ≤ W)
    (hno3 : NoThreeCollinear ({x₁, x₂, x₃, x₄} : Finset F2))
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hpar : x₂ - x₁ = x₄ - x₃)
    (hH_diffs : ∀ x ∈ ({x₁, x₂, x₃, x₄} : Finset F2), ∀ y ∈ ({x₁, x₂, x₃, x₄} : Finset F2),
      x ≠ y → y - x ∈ H)
    (hH_iso : ∀ x y : F2, g x ≠ 0 → g y ≠ 0 → y - x ∈ H →
      x ∈ ({x₁, x₂, x₃, x₄} : Finset F2) ∧ y ∈ ({x₁, x₂, x₃, x₄} : Finset F2))
    (hw1 : ‖g x₁‖ ^ 2 ≤ W) (hw2 : ‖g x₂‖ ^ 2 ≤ W) (hw3 : ‖g x₃‖ ^ 2 ≤ W) (hw4 : ‖g x₄‖ ^ 2 ≤ W) :
    (8 / 9 : ℝ) * (max 0 (‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 - W)) ^ 2 ≤
      extraG_on g H := by
  let P : Finset F2 := {x₁, x₂, x₃, x₄}
  have hm1 : x₁ ∈ P := by simp [P]
  have hm2 : x₂ ∈ P := by simp [P]
  have hm3 : x₃ ∈ P := by simp [P]
  have hm4 : x₄ ∈ P := by simp [P]
  let d1 := x₂ - x₁
  let d2 := x₃ - x₁
  let d3 := x₄ - x₁
  let d4 := x₃ - x₂
  have hd1 : d1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have hd2 : d2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have hd3 : d3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h14)
  have hd4 : d4 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have hpar2 : x₃ - x₁ = x₄ - x₂ := by
    calc x₃ - x₁ = (x₂ - x₁) - (x₂ - x₃) := by abel
      _ = (x₄ - x₃) - (x₂ - x₃) := by rw [hpar]
      _ = x₄ - x₂ := by abel
  -- Check pairwise disjointness of {+-d1}, {+-d2}, {+-d3}, {+-d4}
  have hpair_disj : ∀ a b : F2, a ≠ b → a ≠ -b →
      Disjoint ({a, -a} : Finset F2) ({b, -b} : Finset F2) := by
    intro a b h1 h2
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
    · exact h1 heq
    · exact h2 heq
    · exact h2 (by rw [← neg_neg a, heq])
    · exact h1 (neg_inj.mp heq)
  have hd12 : d1 ≠ d2 := fun h => h23 (by dsimp only [d1, d2] at h; linear_combination h)
  have hd12n : d1 ≠ -d2 := fun h =>
    not_ap3_of_noThreeCollinear hno3 hm3 hm1 hm2 h13.symm h23.symm h12 (by dsimp only [d1, d2] at h; linear_combination -h)
  have hd13 : d1 ≠ d3 := fun h => h24 (by dsimp only [d1, d3] at h; linear_combination h)
  have hd13n : d1 ≠ -d3 := fun h =>
    not_ap3_of_noThreeCollinear hno3 hm4 hm1 hm2 h14.symm h24.symm h12 (by dsimp only [d1, d3] at h; linear_combination -h)
  have hd14 : d1 ≠ d4 := fun h => not_ap3_of_noThreeCollinear hno3 hm1 hm2 hm3 h12 h13 h23 h
  have hd14n : d1 ≠ -d4 := fun h => h13 (by dsimp only [d1, d4] at h; linear_combination -h)
  have hd23 : d2 ≠ d3 := fun h => h34 (by dsimp only [d2, d3] at h; linear_combination h)
  have hd23n : d2 ≠ -d3 := fun h =>
    not_ap3_of_noThreeCollinear hno3 hm4 hm1 hm3 h14.symm h34.symm h13 (by dsimp only [d2, d3] at h; linear_combination -h)
  have hd24 : d2 ≠ d4 := fun h => h12 (by dsimp only [d2, d4] at h; linear_combination -h)
  have hd24n : d2 ≠ -d4 := fun h =>
    not_ap3_of_noThreeCollinear hno3 hm1 hm3 hm2 h13 h12 h23.symm (by dsimp only [d2, d4] at h; linear_combination h)
  have hd34 : d3 ≠ d4 := fun h => by
    have h2eq : (2 : ZMod 5) • (x₂ - x₁) = 0 := by
      rw [two_smul_eq_add]; dsimp only [d3, d4] at h
      linear_combination h + hpar
    exact two_smul_ne_zero_F2 hd1 h2eq
  have hd34n : d3 ≠ -d4 := fun h => by
    have h2eq : (2 : ZMod 5) • (x₃ - x₁) = 0 := by
      rw [two_smul_eq_add]; dsimp only [d3, d4] at h
      linear_combination h + hpar
    exact two_smul_ne_zero_F2 hd2 h2eq
  have hsubH : ({d1, -d1} ∪ {d2, -d2} ∪ {d3, -d3} ∪ {d4, -d4} : Finset F2) ⊆ H := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl)
    · exact hH_diffs x₁ hm1 x₂ hm2 h12
    · have : -d1 = x₁ - x₂ := by dsimp only [d1]; abel
      rw [this]; exact hH_diffs x₂ hm2 x₁ hm1 h12.symm
    · exact hH_diffs x₁ hm1 x₃ hm3 h13
    · have : -d2 = x₁ - x₃ := by dsimp only [d2]; abel
      rw [this]; exact hH_diffs x₃ hm3 x₁ hm1 h13.symm
    · exact hH_diffs x₁ hm1 x₄ hm4 h14
    · have : -d3 = x₁ - x₄ := by dsimp only [d3]; abel
      rw [this]; exact hH_diffs x₄ hm4 x₁ hm1 h14.symm
    · exact hH_diffs x₂ hm2 x₃ hm3 h23
    · have : -d4 = x₂ - x₃ := by dsimp only [d4]; abel
      rw [this]; exact hH_diffs x₃ hm3 x₂ hm2 h23.symm
  -- Classify preimages of d1, d2, d3, d4 in P x P
  have hpre : ∀ (h : F2), h ∈ H → ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 →
      x ∈ P ∧ x + h ∈ P := by
    intro h hh x hxh hx
    exact hH_iso x (x + h) hx hxh (by rw [add_sub_cancel_left]; exact hh)
  have h_d1 : ∀ x : F2, g (x + d1) ≠ 0 → g x ≠ 0 → x = x₁ ∨ x = x₃ := by
    intro x hxh hx
    have ⟨hxP, hxhP⟩ := hpre d1 (hsubH (by simp)) x hxh hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hxhP
    rcases hxP with hx1 | hx2 | hx3 | hx4
    · exact Or.inl hx1
    · rw [hx2] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact two_smul_ne_zero_F2 hd1 (by rw [two_smul_eq_add]; dsimp only [d1] at hq ⊢; linear_combination hq)
      · exact hd1 (by dsimp only [d1] at hq ⊢; linear_combination hq)
      · exact hd14 (by dsimp only [d1, d4] at hq ⊢; linear_combination hq)
      · exact hd12 (by dsimp only [d1, d2] at hq ⊢; linear_combination hq - hpar2)
    · exact Or.inr hx3
    · rw [hx4] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd13n (by dsimp only [d1, d3] at hq ⊢; linear_combination hq)
      · exact hd12n (by dsimp only [d1, d2] at hq ⊢; linear_combination hq + hpar2)
      · exact two_smul_ne_zero_F2 hd1 (by rw [two_smul_eq_add]; dsimp only [d1] at hq ⊢; linear_combination hq + hpar)
      · exact hd1 (by dsimp only [d1] at hq ⊢; linear_combination hq)
  have h_d2 : ∀ x : F2, g (x + d2) ≠ 0 → g x ≠ 0 → x = x₁ ∨ x = x₂ := by
    intro x hxh hx
    have ⟨hxP, hxhP⟩ := hpre d2 (hsubH (by simp)) x hxh hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hxhP
    rcases hxP with hx1 | hx2 | hx3 | hx4
    · exact Or.inl hx1
    · exact Or.inr hx2
    · rw [hx3] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact two_smul_ne_zero_F2 hd2 (by rw [two_smul_eq_add]; dsimp only [d2] at hq ⊢; linear_combination hq)
      · exact hd24n (by dsimp only [d2, d4] at hq ⊢; linear_combination hq)
      · exact hd2 (by dsimp only [d2] at hq ⊢; linear_combination hq)
      · exact hd12 (by dsimp only [d1, d2] at hq ⊢; linear_combination hpar - hq)
    · rw [hx4] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd23n (by dsimp only [d2, d3] at hq ⊢; linear_combination hq)
      · exact two_smul_ne_zero_F2 hd2 (by rw [two_smul_eq_add]; dsimp only [d2] at hq ⊢; linear_combination hq + hpar2)
      · exact hd3 (by dsimp only [d2, d3] at hq ⊢; linear_combination hq)
      · exact hd2 (by dsimp only [d2] at hq ⊢; linear_combination hq)
  have h_d3 : ∀ x : F2, g (x + d3) ≠ 0 → g x ≠ 0 → x = x₁ := by
    intro x hxh hx
    have ⟨hxP, hxhP⟩ := hpre d3 (hsubH (by simp)) x hxh hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hxhP
    rcases hxP with hx1 | hx2 | hx3 | hx4
    · exact hx1
    · rw [hx2] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd13n (by dsimp only [d1, d3] at hq ⊢; linear_combination hq)
      · exact hd3 (by dsimp only [d3] at hq ⊢; linear_combination hq)
      · exact hd34 (by dsimp only [d3, d4] at hq ⊢; linear_combination hq)
      · exact hd23 (by dsimp only [d2, d3] at hq ⊢; linear_combination hpar2 - hq)
    · rw [hx3] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd23n (by dsimp only [d2, d3] at hq ⊢; linear_combination hq)
      · exact hd34n (by dsimp only [d3, d4] at hq ⊢; linear_combination hq)
      · exact hd3 (by dsimp only [d3] at hq ⊢; linear_combination hq)
      · exact hd13 (by dsimp only [d1, d3] at hq ⊢; linear_combination hpar - hq)
    · rw [hx4] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact two_smul_ne_zero_F2 hd3 (by rw [two_smul_eq_add]; dsimp only [d3] at hq ⊢; linear_combination hq)
      · exact hd23n (by dsimp only [d2, d3] at hq ⊢; linear_combination hpar2 + hq)
      · exact hd13n (by dsimp only [d1, d3] at hq ⊢; linear_combination hpar + hq)
      · exact hd3 (by dsimp only [d3] at hq ⊢; linear_combination hq)
  have h_d4 : ∀ x : F2, g (x + d4) ≠ 0 → g x ≠ 0 → x = x₂ := by
    intro x hxh hx
    have ⟨hxP, hxhP⟩ := hpre d4 (hsubH (by simp)) x hxh hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hxhP
    rcases hxP with hx1 | hx2 | hx3 | hx4
    · rw [hx1] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd4 (by dsimp only [d4] at hq ⊢; linear_combination hq)
      · exact hd14 (by dsimp only [d1, d4] at hq ⊢; linear_combination -hq)
      · exact hd24 (by dsimp only [d2, d4] at hq ⊢; linear_combination -hq)
      · exact hd34 (by dsimp only [d3, d4] at hq ⊢; linear_combination -hq)
    · exact hx2
    · rw [hx3] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd24n (by dsimp only [d2, d4] at hq ⊢; linear_combination hq)
      · exact two_smul_ne_zero_F2 hd4 (by rw [two_smul_eq_add]; dsimp only [d4] at hq ⊢; linear_combination hq)
      · exact hd4 (by dsimp only [d4] at hq ⊢; linear_combination hq)
      · exact hd14 (by dsimp only [d1, d4] at hq ⊢; linear_combination hpar - hq)
    · rw [hx4] at hxhP; exfalso
      rcases hxhP with hq | hq | hq | hq
      · exact hd34n (by dsimp only [d3, d4] at hq ⊢; linear_combination hq)
      · exact hd24n (by dsimp only [d2, d4] at hq ⊢; linear_combination hpar2 + hq)
      · exact h24 (by dsimp only [d4] at hq; linear_combination -hq)
      · exact hd4 (by dsimp only [d4] at hq ⊢; linear_combination hq)
  have hc1 := ac_sq_ge_pair g d1 x₁ x₃ h13 h_d1
  have hc2 := ac_sq_ge_pair g d2 x₁ x₂ h12 h_d2
  have hc3 := ac_sq_ge_single g d3 x₁ h_d3
  have hc4 := ac_sq_ge_single g d4 x₂ h_d4
  have hx1d1 : x₁ + d1 = x₂ := add_sub_cancel _ _
  have hx3d1 : x₃ + d1 = x₄ := by dsimp only [d1]; rw [hpar]; exact add_sub_cancel _ _
  have hx1d2 : x₁ + d2 = x₃ := add_sub_cancel _ _
  have hx2d2 : x₂ + d2 = x₄ := by dsimp only [d2]; rw [hpar2]; exact add_sub_cancel _ _
  have hx1d3 : x₁ + d3 = x₄ := add_sub_cancel _ _
  have hx2d4 : x₂ + d4 = x₃ := add_sub_cancel _ _
  rw [hx1d1, hx3d1] at hc1
  rw [hx1d2, hx2d2] at hc2
  rw [hx1d3] at hc3
  rw [hx2d4] at hc4
  have hd_12 := hpair_disj d1 d2 hd12 hd12n
  have hd_13 := hpair_disj d1 d3 hd13 hd13n
  have hd_14 := hpair_disj d1 d4 hd14 hd14n
  have hd_23 := hpair_disj d2 d3 hd23 hd23n
  have hd_24 := hpair_disj d2 d4 hd24 hd24n
  have hd_34 := hpair_disj d3 d4 hd34 hd34n
  have hge_sum :
      4 * (‖ac g d1‖ ^ 2 + ‖ac g d2‖ ^ 2 + ‖ac g d3‖ ^ 2 + ‖ac g d4‖ ^ 2) ≤ extraG_on g H := by
    have hm := extraG_on_mono g hsubH
    have hd_a : Disjoint ({d1, -d1} ∪ {d2, -d2} : Finset F2) ({d3, -d3} : Finset F2) :=
      Finset.disjoint_union_left.mpr ⟨hd_13, hd_23⟩
    have hd_b : Disjoint ({d1, -d1} ∪ {d2, -d2} ∪ {d3, -d3} : Finset F2) ({d4, -d4} : Finset F2) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_14, hd_24⟩, hd_34⟩
    rw [extraG_on_union g hd_b, extraG_on_union g hd_a, extraG_on_union g hd_12,
        extraG_on_pair g hd1, extraG_on_pair g hd2, extraG_on_pair g hd3, extraG_on_pair g hd4] at hm
    linarith only [hm]
  have halg := alg_parallelogram_bound hw1 hw2 hw3 hw4
  have hrew :
      (‖g x₂‖ * ‖g x₁‖ - ‖g x₄‖ * ‖g x₃‖) ^ 2 + (‖g x₃‖ * ‖g x₁‖ - ‖g x₄‖ * ‖g x₂‖) ^ 2 +
        ‖g x₄‖ ^ 2 * ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₂‖ ^ 2 =
      (‖g x₁‖ * ‖g x₂‖ - ‖g x₃‖ * ‖g x₄‖) ^ 2 + (‖g x₁‖ * ‖g x₃‖ - ‖g x₂‖ * ‖g x₄‖) ^ 2 +
        ‖g x₁‖ ^ 2 * ‖g x₄‖ ^ 2 + ‖g x₂‖ ^ 2 * ‖g x₃‖ ^ 2 := by ring
  linarith only [hge_sum, hc1, hc2, hc3, hc4, halg, hrew]

private lemma extraG_card_eq4 (g : F2 → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Finset.univ.filter fun x : F2 => g x ≠ 0).card = 4)
    (hmax3 : MaxLineLe3 (Finset.univ.filter fun x : F2 => g x ≠ 0))
    (hbound : ∀ x : F2, ‖g x‖ ^ 2 ≤ W) :
    (8 / 9 : ℝ) * (max 0 ((∑ x : F2, ‖g x‖ ^ 2) - W)) ^ 2 ≤
      extraG_on g (Finset.univ.erase (0 : F2)) := by
  classical
  let E := Finset.univ.filter fun x : F2 => g x ≠ 0
  have hsumE : ∑ x : F2, ‖g x‖ ^ 2 = ∑ x ∈ E, ‖g x‖ ^ 2 := sum_norm_sq_eq_support g
  rw [hsumE]
  by_cases hno3 : NoThreeCollinear E
  · -- Extract 4 distinct elements of E
    have hne : E.Nonempty := Finset.card_pos.mp (by dsimp only [E]; omega)
    rcases hne with ⟨x₁, hx₁⟩
    have hc3 : (E.erase x₁).card = 3 := by rw [Finset.card_erase_of_mem hx₁, hcard]
    rcases Finset.card_eq_three.mp hc3 with ⟨x₂, x₃, x₄, h23, h24, h34, hE1⟩
    have hx2_e : x₂ ∈ E.erase x₁ := by rw [hE1]; simp
    have hx3_e : x₃ ∈ E.erase x₁ := by rw [hE1]; simp
    have hx4_e : x₄ ∈ E.erase x₁ := by rw [hE1]; simp
    have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx2_e).1.symm
    have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx3_e).1.symm
    have h14 : x₁ ≠ x₄ := (Finset.mem_erase.mp hx4_e).1.symm
    have hEeq : E = {x₁, x₂, x₃, x₄} := by
      rw [← Finset.insert_erase hx₁, hE1]
    have hsum4 : ∑ x ∈ E, ‖g x‖ ^ 2 = ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 := by
      rw [hEeq]
      have h1n : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
      have h2n : x₂ ∉ ({x₃, x₄} : Finset F2) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
      rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair h34]; ring
    rw [hsum4]
    have hno3_4 : NoThreeCollinear ({x₁, x₂, x₃, x₄} : Finset F2) := by rw [← hEeq]; exact hno3
    have hpar_apply : ∀ a b c d : F2, ({a, b, c, d} : Finset F2) = {x₁, x₂, x₃, x₄} →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → b - a = d - c →
        (8 / 9 : ℝ) * (max 0 (‖g a‖ ^ 2 + ‖g b‖ ^ 2 + ‖g c‖ ^ 2 + ‖g d‖ ^ 2 - W)) ^ 2 ≤
          extraG_on g (Finset.univ.erase 0) := by
      intro a b c d hset hab hac had hbc hbd hcd hpar
      refine extraG_isolated_parallelogram g (Finset.univ.erase 0) a b c d W hW
        (by rw [hset]; exact hno3_4) hab hac had hbc hbd hcd hpar
        (fun x _ y _ hxy => Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy), Finset.mem_univ _⟩)
        (fun x y hx hy _ => by
          have h1 : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          have h2 : y ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
          rw [hEeq, ← hset] at h1 h2; exact ⟨h1, h2⟩)
        (hbound a) (hbound b) (hbound c) (hbound d)
    by_cases hp1 : x₂ - x₁ = x₄ - x₃
    · exact hpar_apply x₁ x₂ x₃ x₄ rfl h12 h13 h14 h23 h24 h34 hp1
    by_cases hp2 : x₂ - x₁ = x₃ - x₄
    · have h := hpar_apply x₁ x₂ x₄ x₃ (by ext z; simp; tauto) h12 h14 h13 h24 h23 h34.symm hp2
      have heq : ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₄‖ ^ 2 + ‖g x₃‖ ^ 2 =
          ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 := by ring
      rw [heq] at h; exact h
    by_cases hp3 : x₃ - x₁ = x₂ - x₄
    · have h := hpar_apply x₁ x₃ x₄ x₂ (by ext z; simp; tauto) h13 h14 h12 h34 h23.symm h24.symm hp3
      have heq : ‖g x₁‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 + ‖g x₂‖ ^ 2 =
          ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 := by ring
      rw [heq] at h; exact h
    -- No parallelogram and no 3 collinear: all 12 nonzero ordered differences in E are distinct!
    have hdiff_inj : ∀ a b c d : F2, a ∈ E → b ∈ E → c ∈ E → d ∈ E →
        a ≠ b → c ≠ d → b - a = d - c → a = c ∧ b = d := by
      intro a b c d ha hb hc hd hab hcd heq
      by_cases hac : a = c
      · exact ⟨hac, by rw [hac] at heq; linear_combination heq⟩
      · exfalso
        by_cases hbd : b = d
        · exact hac (by rw [hbd] at heq; linear_combination -heq)
        by_cases had : a = d
        · have hne_cb : c ≠ b := fun h =>
            two_smul_ne_zero_F2 (sub_ne_zero.mpr (Ne.symm hcd))
              (by rw [two_smul_eq_add]; rw [had, ← h] at heq; linear_combination -heq)
          exact not_ap3_of_noThreeCollinear hno3 hc hd hb hcd hne_cb
            (by rw [← had]; exact hab) (by rw [had] at heq; exact heq.symm)
        by_cases hbc : b = c
        · exact not_ap3_of_noThreeCollinear hno3 ha hc hd
            (by rw [← hbc]; exact hab) had hcd (by rw [hbc] at heq; exact heq)
        -- All 4 distinct: {a, b, c, d} = {x1, x2, x3, x4}, so a+d = b+c pairs x1 with one of {x2, x3, x4}!
        have h4eq : ({a, b, c, d} : Finset F2) = {x₁, x₂, x₃, x₄} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [← hEeq]; rcases hu with rfl | rfl | rfl | rfl <;> assumption
          · have hc4 : ({a, b, c, d} : Finset F2).card = 4 := by
              have h1 : a ∉ ({b, c, d} : Finset F2) := by simp [hab, hac, had]
              have h2 : b ∉ ({c, d} : Finset F2) := by simp [hbc, hbd]
              rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hcd]
            rw [hc4, ← hEeq]; dsimp only [E]; omega
        have hsum_all : a + b + c + d = x₁ + x₂ + x₃ + x₄ := by
          have h1 : ∑ u ∈ ({a, b, c, d} : Finset F2), u = ∑ u ∈ ({x₁, x₂, x₃, x₄} : Finset F2), u := by
            rw [h4eq]
          have ha_n : a ∉ ({b, c, d} : Finset F2) := by simp [hab, hac, had]
          have hb_n : b ∉ ({c, d} : Finset F2) := by simp [hbc, hbd]
          have h1_n : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by simp [h12, h13, h14]
          have h2_n : x₂ ∉ ({x₃, x₄} : Finset F2) := by simp [h23, h24]
          rw [Finset.sum_insert ha_n, Finset.sum_insert hb_n, Finset.sum_pair hcd,
              Finset.sum_insert h1_n, Finset.sum_insert h2_n, Finset.sum_pair h34] at h1
          linear_combination h1
        have hpair_x1 : x₁ + x₂ = x₃ + x₄ ∨ x₁ + x₃ = x₂ + x₄ ∨ x₁ + x₄ = x₂ + x₃ := by
          have hx1m : x₁ ∈ ({a, b, c, d} : Finset F2) := by rw [h4eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1m
          have hbc_ad : a + d = b + c := by linear_combination -heq
          have hcheck : ∀ p q : F2, p = x₁ → p + q = (a + b + c + d) - (p + q) →
              q ∈ ({x₂, x₃, x₄} : Finset F2) →
              x₁ + x₂ = x₃ + x₄ ∨ x₁ + x₃ = x₂ + x₄ ∨ x₁ + x₄ = x₂ + x₃ := by
            intro p q hp hbal hqm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
            rcases hqm with hq2 | hq3 | hq4
            · exact Or.inl (by rw [hp, hq2, hsum_all] at hbal; linear_combination hbal)
            · exact Or.inr (Or.inl (by rw [hp, hq3, hsum_all] at hbal; linear_combination hbal))
            · exact Or.inr (Or.inr (by rw [hp, hq4, hsum_all] at hbal; linear_combination hbal))
          rcases hx1m with hx1a | hx1b | hx1c | hx1d
          · exact hcheck a d hx1a.symm (by linear_combination hbc_ad) (by
              have hd_m : d ∈ ({x₁, x₂, x₃, x₄} : Finset F2) := by rw [← h4eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd_m ⊢
              exact hd_m.resolve_left (fun h => had (hx1a.symm.trans h.symm)))
          · exact hcheck b c hx1b.symm (by linear_combination -hbc_ad) (by
              have hc_m : c ∈ ({x₁, x₂, x₃, x₄} : Finset F2) := by rw [← h4eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_m ⊢
              exact hc_m.resolve_left (fun h => hbc (hx1b.symm.trans h.symm)))
          · exact hcheck c b hx1c.symm (by linear_combination -hbc_ad) (by
              have hb_m : b ∈ ({x₁, x₂, x₃, x₄} : Finset F2) := by rw [← h4eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb_m ⊢
              exact hb_m.resolve_left (fun h => hbc (h.trans hx1c)))
          · exact hcheck d a hx1d.symm (by linear_combination hbc_ad) (by
              have ha_m : a ∈ ({x₁, x₂, x₃, x₄} : Finset F2) := by rw [← h4eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_m ⊢
              exact ha_m.resolve_left (fun h => had (h.trans hx1d)))
        rcases hpair_x1 with h | h | h
        · exact hp3 (by linear_combination -h)
        · exact hp2 (by linear_combination -h)
        · exact hp1 (by linear_combination -h)
    -- Every unordered pair {x, y} in E gives a unique difference y - x!
    have huniq_edge : ∀ a b : F2, a ∈ E → b ∈ E → a ≠ b →
        ‖g b‖ ^ 2 * ‖g a‖ ^ 2 ≤ ‖ac g (b - a)‖ ^ 2 := by
      intro a b ha hb hab
      have h1 := ac_sq_ge_single g (b - a) a (fun x hxd hx => by
        have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hxdE : x + (b - a) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxd⟩
        have hxne : x ≠ x + (b - a) := fun h => sub_ne_zero.mpr (Ne.symm hab) (by linear_combination -h)
        exact (hdiff_inj x (x + (b - a)) a b hxE hxdE ha hb hxne hab (by abel)).1)
      rw [add_sub_cancel] at h1; exact h1
    -- Sum over the 6 pairwise disjoint pairs {+-(y-x)} for unordered pairs in E
    let S_all : Finset (F2 × F2) := E.offDiag
    have hbij : ∀ p ∈ S_all, p.2 - p.1 ∈ Finset.univ.erase (0 : F2) := fun p hp => by
      have hne := (Finset.mem_offDiag.mp hp).2.2
      exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hne), Finset.mem_univ _⟩
    have hinj : ∀ p ∈ S_all, ∀ q ∈ S_all, p.2 - p.1 = q.2 - q.1 → p = q := fun p hp q hq heq => by
      have hp' := Finset.mem_offDiag.mp hp
      have hq' := Finset.mem_offDiag.mp hq
      have ⟨h1, h2⟩ := hdiff_inj p.1 p.2 q.1 q.2 hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2 hq'.2.2 heq
      exact Prod.ext h1 h2
    have hsum_ge : 2 * ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 ≤ extraG_on g (Finset.univ.erase 0) := by
      have hsub_img : S_all.image (fun p => p.2 - p.1) ⊆ Finset.univ.erase 0 := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩; exact hbij p hp
      have hm := extraG_on_mono g hsub_img
      unfold extraG_on at hm ⊢
      rw [Finset.sum_image hinj] at hm
      have hterm : ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 ≤ ∑ p ∈ S_all, ‖ac g (p.2 - p.1)‖ ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_offDiag.mp hp
        exact huniq_edge p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
      linarith only [hm, hterm]
    have hdiag_sum :
        2 * ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 =
        4 * (‖g x₁‖ ^ 2 * ‖g x₂‖ ^ 2 + ‖g x₁‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₁‖ ^ 2 * ‖g x₄‖ ^ 2 +
          ‖g x₂‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₂‖ ^ 2 * ‖g x₄‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₄‖ ^ 2) := by
      have h1 : (∑ x ∈ E, ‖g x‖ ^ 2) ^ 2 =
          (∑ x ∈ E, (‖g x‖ ^ 2) ^ 2) + ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        have hpart : E ×ˢ E = S_all ∪ E.diag := by
          ext ⟨a, b⟩; simp only [S_all, Finset.mem_product, Finset.mem_union,
            Finset.mem_offDiag, Finset.mem_diag]
          by_cases hab : a = b <;> simp [hab]
        have hdisj : Disjoint S_all E.diag := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          exact (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
        have hprod : ∑ x ∈ E, ∑ y ∈ E, ‖g x‖ ^ 2 * ‖g y‖ ^ 2 =
            ∑ p ∈ E ×ˢ E, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hprod, hpart, Finset.sum_union hdisj, add_comm]
        congr 1
        rw [Finset.sum_diag]
        exact Finset.sum_congr rfl fun x _ => (sq _).symm
      have hsq_sum : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 =
          (‖g x₁‖ ^ 2) ^ 2 + (‖g x₂‖ ^ 2) ^ 2 + (‖g x₃‖ ^ 2) ^ 2 + (‖g x₄‖ ^ 2) ^ 2 := by
        rw [hEeq]
        have h1n : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
        have h2n : x₂ ∉ ({x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
        rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair h34]; ring
      rw [hsum4, hsq_sum] at h1
      linarith only [h1]
    have halg := alg_parallelogram_bound (hbound x₁) (hbound x₂) (hbound x₃) (hbound x₄)
    have hdom :
        4 * ((‖g x₁‖ * ‖g x₂‖ - ‖g x₃‖ * ‖g x₄‖) ^ 2 + (‖g x₁‖ * ‖g x₃‖ - ‖g x₂‖ * ‖g x₄‖) ^ 2 +
          ‖g x₁‖ ^ 2 * ‖g x₄‖ ^ 2 + ‖g x₂‖ ^ 2 * ‖g x₃‖ ^ 2) ≤
        2 * ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 := by
      rw [hdiag_sum]
      have hid :
          4 * (‖g x₁‖ ^ 2 * ‖g x₂‖ ^ 2 + ‖g x₁‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₁‖ ^ 2 * ‖g x₄‖ ^ 2 +
            ‖g x₂‖ ^ 2 * ‖g x₃‖ ^ 2 + ‖g x₂‖ ^ 2 * ‖g x₄‖ ^ 2 + ‖g x₃‖ ^ 2 * ‖g x₄‖ ^ 2) -
          4 * ((‖g x₁‖ * ‖g x₂‖ - ‖g x₃‖ * ‖g x₄‖) ^ 2 + (‖g x₁‖ * ‖g x₃‖ - ‖g x₂‖ * ‖g x₄‖) ^ 2 +
            ‖g x₁‖ ^ 2 * ‖g x₄‖ ^ 2 + ‖g x₂‖ ^ 2 * ‖g x₃‖ ^ 2) =
          16 * ‖g x₁‖ * ‖g x₂‖ * ‖g x₃‖ * ‖g x₄‖ := by ring
      have hnn : 0 ≤ 16 * ‖g x₁‖ * ‖g x₂‖ * ‖g x₃‖ * ‖g x₄‖ := by positivity
      linarith only [hid, hnn]
    linarith only [hsum_ge, halg, hdom]
  · -- E has 3 collinear points on a line dot l = c0, and 1 point w outside it!
    unfold NoThreeCollinear at hno3
    push Not at hno3
    rcases hno3 with ⟨ℓ, hℓ, c₀, hge3⟩
    let L := E.filter fun x => dot ℓ x = c₀
    have hL3 : L.card = 3 := le_antisymm (hmax3 ℓ hℓ c₀) (by dsimp only [L]; omega)
    have hrem1 : (E \ L).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hcard, hL3]
    rcases Finset.card_eq_one.mp hrem1 with ⟨w, hw_eq⟩
    have hw_in : w ∈ E \ L := by rw [hw_eq]; simp
    have hwE : w ∈ E := (Finset.mem_sdiff.mp hw_in).1
    have hwL : w ∉ L := (Finset.mem_sdiff.mp hw_in).2
    have hwc : dot ℓ w ≠ c₀ := fun hc => hwL (Finset.mem_filter.mpr ⟨hwE, hc⟩)
    let r := dot ℓ w - c₀
    have hr0 : r ≠ 0 := sub_ne_zero.mpr hwc
    let H0 := (Finset.univ.erase (0 : F2)).filter fun h : F2 => dot ℓ h = 0
    let Hr := Finset.univ.filter fun h : F2 => dot ℓ h = r
    let Hmr := Finset.univ.filter fun h : F2 => dot ℓ h = -r
    have hsubH : H0 ∪ (Hr ∪ Hmr) ⊆ Finset.univ.erase (0 : F2) := by
      intro h hh
      simp only [Finset.mem_union] at hh
      rcases hh with h1 | h2 | h3
      · exact (Finset.mem_filter.mp h1).1
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ h⟩
        intro h0; subst h0; exact hr0 (by simpa [Hr, dot_zero_right] using (Finset.mem_filter.mp h2).2.symm)
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ h⟩
        intro h0; subst h0
        exact neg_ne_zero.mpr hr0 (by simpa [Hmr, dot_zero_right] using (Finset.mem_filter.mp h3).2.symm)
    have hdisj : Disjoint H0 (Hr ∪ Hmr) := by
      rw [Finset.disjoint_left]; intro h h1 h2
      have d0 := (Finset.mem_filter.mp h1).2
      simp only [Hr, Hmr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with dr | dmr
      · exact hr0 (dr.symm.trans d0)
      · exact neg_ne_zero.mpr hr0 (dmr.symm.trans d0)
    have hE_part : E = L ∪ {w} := by
      rw [← hw_eq, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hdisjLw : Disjoint L {w} := Finset.disjoint_singleton_right.mpr hwL
    have hsum_split : ∑ x ∈ E, ‖g x‖ ^ 2 = (∑ x ∈ L, ‖g x‖ ^ 2) + ‖g w‖ ^ 2 := by
      rw [hE_part, Finset.sum_union hdisjLw, Finset.sum_singleton]
    have hH0_bd : (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) - W)) ^ 2 ≤ extraG_on g H0 := by
      refine extraG_isolated_triple g H0 L W hW (by omega) ?_ ?_ (fun x _ => hbound x)
      · intro x hx y hy hxy
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy), Finset.mem_univ _⟩, ?_⟩
        rw [dot_sub_eq, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2, sub_self]
      · intro x y hx hy hmem
        have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hyE : y ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
        have hne : y ≠ x := sub_ne_zero.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1
        have hdeq : dot ℓ y = dot ℓ x := sub_eq_zero.mp (by rw [← dot_sub_eq]; exact (Finset.mem_filter.mp hmem).2)
        rw [hE_part, Finset.mem_union, Finset.mem_singleton] at hxE hyE
        rcases hxE with hxL | hxw <;> rcases hyE with hyL | hyw
        · exact ⟨hxL, hyL⟩
        · exfalso; rw [hyw] at hdeq; exact hwc (hdeq.trans (Finset.mem_filter.mp hxL).2)
        · exfalso; rw [hxw] at hdeq; exact hwc (hdeq.symm.trans (Finset.mem_filter.mp hyL).2)
        · exact absurd (hyw.trans hxw.symm) hne
    have hHr_bd : 4 * ‖g w‖ ^ 2 * (∑ x ∈ L, ‖g x‖ ^ 2) ≤ extraG_on g (Hr ∪ Hmr) := by
      rw [extraG_on_coset_pair g ℓ hr0]
      have hsub_L : L.image (fun x => w - x) ⊆ Hr := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨x, hx, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dot_sub_eq, (Finset.mem_filter.mp hx).2]
      have h1 : ∑ h ∈ L.image (fun x => w - x), ‖ac g h‖ ^ 2 ≤ ∑ h ∈ Hr, ‖ac g h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_L fun _ _ _ => sq_nonneg _
      have hinj : ∀ a ∈ L, ∀ b ∈ L, w - a = w - b → a = b := fun a _ b _ h => by linear_combination -h
      rw [Finset.sum_image hinj] at h1
      have hterm : ∀ x ∈ L, ‖g w‖ ^ 2 * ‖g x‖ ^ 2 ≤ ‖ac g (w - x)‖ ^ 2 := by
        intro x hx
        have hac := ac_sq_ge_single g (w - x) x (fun z hzw hz => by
          have hzE : z ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
          have hzwE : z + (w - x) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩
          have hd : dot ℓ (z + (w - x)) - dot ℓ z = r := by
            rw [dot_add, dot_sub_eq, (Finset.mem_filter.mp hx).2]; dsimp only [r]; ring
          rw [hE_part, Finset.mem_union, Finset.mem_singleton] at hzE hzwE
          rcases hzE with hzL | hzw1 <;> rcases hzwE with hzwL | hzw_w
          · exfalso
            have e1 := (Finset.mem_filter.mp hzL).2
            have e2 := (Finset.mem_filter.mp hzwL).2
            exact hr0 (by linear_combination -hd + e2 - e1)
          · linear_combination hzw_w
          · exfalso
            have e2 := (Finset.mem_filter.mp hzwL).2
            rw [e2, hzw1] at hd
            exact zmod5_neg_ne_self hr0 (by dsimp only [r] at hd ⊢; linear_combination hd)
          · exfalso; rw [hzw_w, hzw1, sub_self] at hd; exact hr0 hd.symm)
        have hxwx : x + (w - x) = w := by abel
        rw [hxwx] at hac; exact hac
      have hsum_t := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum_t
      linarith only [h1, hsum_t]
    have htot : (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) - W)) ^ 2 + 4 * ‖g w‖ ^ 2 * (∑ x ∈ L, ‖g x‖ ^ 2) ≤
        extraG_on g (Finset.univ.erase 0) := by
      have hm := extraG_on_mono g hsubH
      rw [extraG_on_union g hdisj] at hm
      linarith only [hm, hH0_bd, hHr_bd]
    have hadd := alg_add_isolated_pt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg (‖g w‖))
      (hbound w) (by norm_num : (0 : ℝ) ≤ 1) (le_refl (1 : ℝ))
      (S := ∑ x ∈ L, ‖g x‖ ^ 2) (w := ‖g w‖ ^ 2) (W := W) (c := 1)
    rw [hsum_split]
    have h89 : (8 / 9 : ℝ) * (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) + ‖g w‖ ^ 2 - W)) ^ 2 ≤
        1 * (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) + ‖g w‖ ^ 2 - W)) ^ 2 := by
      nlinarith only [sq_nonneg (max 0 ((∑ x ∈ L, ‖g x‖ ^ 2) + ‖g w‖ ^ 2 - W))]
    linarith only [htot, hadd, h89]

private lemma extraG_e5_2b_2s (g : F2 → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (ℓ : F2) (c₀ s : ZMod 5) (hs : s ≠ 0)
    (E0 : Finset F2) (z₁ z₂ : F2)
    (hE0_sub : ∀ x ∈ E0, dot ℓ x = c₀)
    (hE0_nz : ∀ x : F2, g x ≠ 0 → dot ℓ x = c₀ → x ∈ E0)
    (hEz : (Finset.univ.filter fun x : F2 => g x ≠ 0) = E0 ∪ {z₁, z₂})
    (hz1 : dot ℓ z₁ = c₀ + s) (hz2 : dot ℓ z₂ = c₀ + 2 * s)
    (hH0_bd : (max 0 ((∑ x ∈ E0, ‖g x‖ ^ 2) - W)) ^ 2 ≤
      extraG_on g ((Finset.univ.erase (0 : F2)).filter fun h : F2 => dot ℓ h = 0))
    (hbound : ∀ x : F2, ‖g x‖ ^ 2 ≤ W) :
    (1 / 2 : ℝ) * (max 0 ((∑ x ∈ E0, ‖g x‖ ^ 2) + ‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2 - W)) ^ 2 ≤
      extraG_on g (Finset.univ.erase (0 : F2)) := by
  classical
  let E := Finset.univ.filter fun x : F2 => g x ≠ 0
  let H0 := (Finset.univ.erase (0 : F2)).filter fun h : F2 => dot ℓ h = 0
  have h2s : 2 * s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero (by decide) hs
  have hne_s_2s : s ≠ 2 * s := fun h => hs (by linear_combination -h)
  have hne_s_m2s : s ≠ -(2 * s) := fun h => by
    have h3 : (3 : ZMod 5) * s = 0 := by linear_combination h
    have h30 : (3 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hs ((mul_eq_zero.mp h3).resolve_left h30)
  have h01 : dot ℓ z₁ ≠ c₀ := fun h => hs (by linear_combination h - hz1)
  have h02 : dot ℓ z₂ ≠ c₀ := fun h => h2s (by linear_combination h - hz2)
  let Hs := Finset.univ.filter fun h : F2 => dot ℓ h = s
  let Hms := Finset.univ.filter fun h : F2 => dot ℓ h = -s
  let H2s := Finset.univ.filter fun h : F2 => dot ℓ h = 2 * s
  let Hm2s := Finset.univ.filter fun h : F2 => dot ℓ h = -(2 * s)
  let h₀ := z₂ - z₁
  let x₀ := z₁ - h₀
  have hdh0 : dot ℓ h₀ = s := by dsimp only [h₀]; rw [dot_sub_eq, hz2, hz1]; ring
  have hdx0 : dot ℓ x₀ = c₀ := by dsimp only [x₀]; rw [dot_sub_eq, hz1, hdh0]; ring
  have hh0_in : h₀ ∈ Hs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdh0⟩
  have h2h0_in : (2 : ZMod 5) • h₀ ∈ H2s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_smul, hdh0]⟩
  have hne_x0z1 : x₀ ≠ z₁ := fun h => h01 (by rw [← h, hdx0])
  -- Helper: classify (x, x+h) when dot l h = s
  have hclass_s : ∀ (h : F2), dot ℓ h = s → ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 →
      (x ∈ E0 ∧ x + h = z₁) ∨ (x = z₁ ∧ x + h = z₂) := by
    intro h hdh x hxh hx
    have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hxhE : x + h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
    have hd : dot ℓ (x + h) - dot ℓ x = s := by rw [dot_add, hdh]; ring
    rw [show E = E0 ∪ {z₁, z₂} from hEz, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
    rcases hxE with hx0 | hx1 | hx2 <;> rcases hxhE with hxh0 | hxh1 | hxh2
    · exfalso; exact hs (by rw [← hd, hE0_sub _ hxh0, hE0_sub _ hx0, sub_self])
    · exact Or.inl ⟨hx0, hxh1⟩
    · exfalso; rw [hxh2, hz2, hE0_sub _ hx0] at hd; exact hne_s_2s (by linear_combination -hd)
    · exfalso; rw [hE0_sub _ hxh0, hx1, hz1] at hd; exact zmod5_neg_ne_self hs (by linear_combination hd)
    · exfalso; rw [hxh1, hx1, sub_self] at hd; exact hs hd.symm
    · exact Or.inr ⟨hx1, hxh2⟩
    · exfalso; rw [hE0_sub _ hxh0, hx2, hz2] at hd; exact hne_s_m2s (by linear_combination -hd)
    · exfalso; rw [hxh1, hx2, hz1, hz2] at hd; exact zmod5_neg_ne_self hs (by linear_combination hd)
    · exfalso; rw [hxh2, hx2, sub_self] at hd; exact hs hd.symm
  -- Helper: classify (x, x+h) when dot l h = 2*s
  have hclass_2s : ∀ (h : F2), dot ℓ h = 2 * s → ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 →
      x ∈ E0 ∧ x + h = z₂ := by
    intro h hdh x hxh hx
    have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hxhE : x + h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
    have hd : dot ℓ (x + h) - dot ℓ x = 2 * s := by rw [dot_add, hdh]; ring
    rw [show E = E0 ∪ {z₁, z₂} from hEz, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
    rcases hxE with hx0 | hx1 | hx2 <;> rcases hxhE with hxh0 | hxh1 | hxh2
    · exfalso; exact h2s (by rw [← hd, hE0_sub _ hxh0, hE0_sub _ hx0, sub_self])
    · exfalso; rw [hxh1, hz1, hE0_sub _ hx0] at hd; exact hne_s_2s (by linear_combination hd)
    · exact ⟨hx0, hxh2⟩
    · exfalso; rw [hE0_sub _ hxh0, hx1, hz1] at hd; exact hne_s_m2s (by linear_combination -hd)
    · exfalso; rw [hxh1, hx1, sub_self] at hd; exact h2s hd.symm
    · exfalso; rw [hxh2, hx1, hz1, hz2] at hd; exact hne_s_2s (by linear_combination hd)
    · exfalso; rw [hE0_sub _ hxh0, hx2, hz2] at hd; exact zmod5_neg_ne_self h2s (by linear_combination hd)
    · exfalso; rw [hxh1, hx2, hz1, hz2] at hd; exact hne_s_m2s (by linear_combination -hd)
    · exfalso; rw [hxh2, hx2, sub_self] at hd; exact h2s hd.symm
  have hac_h0 := ac_sq_ge_pair g h₀ x₀ z₁ hne_x0z1 (fun x hxh hx => by
    rcases hclass_s h₀ hdh0 x hxh hx with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact Or.inl (by dsimp only [x₀]; linear_combination h1)
    · exact Or.inr h1)
  have hx0_h0 : x₀ + h₀ = z₁ := sub_add_cancel _ _
  have hz1_h0 : z₁ + h₀ = z₂ := by dsimp only [h₀]; abel
  rw [hx0_h0, hz1_h0] at hac_h0
  have hac_2h0 := ac_sq_ge_single g ((2 : ZMod 5) • h₀) x₀ (fun x hxh hx => by
    have ⟨_, h2⟩ := hclass_2s ((2 : ZMod 5) • h₀) (by rw [dot_smul, hdh0]) x hxh hx
    rw [two_smul_eq_add] at h2; dsimp only [x₀, h₀] at h2 ⊢; linear_combination h2)
  have hx0_2h0 : x₀ + (2 : ZMod 5) • h₀ = z₂ := by rw [two_smul_eq_add]; dsimp only [x₀, h₀]; abel
  rw [hx0_2h0] at hac_2h0
  let E0' := E0.erase x₀
  have hHs_rem : ‖ac g h₀‖ ^ 2 + ‖g z₁‖ ^ 2 * (∑ x ∈ E0', ‖g x‖ ^ 2) ≤ ∑ h ∈ Hs, ‖ac g h‖ ^ 2 := by
    rw [← Finset.add_sum_erase Hs _ hh0_in]
    have hsub1 : E0'.image (fun x => z₁ - x) ⊆ Hs.erase h₀ := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨fun heq => hx'.1 (by dsimp only [x₀]; linear_combination -heq), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, hz1, hE0_sub _ hx'.2]; ring⟩
    have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (f := fun h => ‖ac g h‖ ^ 2) fun _ _ _ => sq_nonneg _
    rw [Finset.sum_image (fun a _ b _ h => by linear_combination -h)] at hm
    have hterm : ∀ x ∈ E0', ‖g z₁‖ ^ 2 * ‖g x‖ ^ 2 ≤ ‖ac g (z₁ - x)‖ ^ 2 := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hdh : dot ℓ (z₁ - x) = s := by rw [dot_sub_eq, hz1, hE0_sub _ hx'.2]; ring
      have hac := ac_sq_ge_single g (z₁ - x) x (fun a hah ha => by
        rcases hclass_s (z₁ - x) hdh a hah ha with ⟨_, h1⟩ | ⟨h1, h2⟩
        · linear_combination h1
        · exfalso; rw [h1] at h2; exact hx'.1 (by dsimp only [x₀, h₀]; linear_combination -h2))
      have hxz : x + (z₁ - x) = z₁ := by abel
      rw [hxz] at hac; exact hac
    have hst := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hst
    linarith only [hm, hst]
  have hH2s_rem : ‖ac g ((2 : ZMod 5) • h₀)‖ ^ 2 + ‖g z₂‖ ^ 2 * (∑ x ∈ E0', ‖g x‖ ^ 2) ≤ ∑ h ∈ H2s, ‖ac g h‖ ^ 2 := by
    rw [← Finset.add_sum_erase H2s _ h2h0_in]
    have hsub2 : E0'.image (fun x => z₂ - x) ⊆ H2s.erase ((2 : ZMod 5) • h₀) := by
      intro h hh; rcases Finset.mem_image.mp hh with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨fun heq => hx'.1 (by
        rw [two_smul_eq_add] at heq; dsimp only [x₀, h₀] at heq ⊢; linear_combination -heq), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, hz2, hE0_sub _ hx'.2]; ring⟩
    have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (f := fun h => ‖ac g h‖ ^ 2) fun _ _ _ => sq_nonneg _
    rw [Finset.sum_image (fun a _ b _ h => by linear_combination -h)] at hm
    have hterm : ∀ x ∈ E0', ‖g z₂‖ ^ 2 * ‖g x‖ ^ 2 ≤ ‖ac g (z₂ - x)‖ ^ 2 := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hdh : dot ℓ (z₂ - x) = 2 * s := by rw [dot_sub_eq, hz2, hE0_sub _ hx'.2]; ring
      have hac := ac_sq_ge_single g (z₂ - x) x (fun a hah ha => by
        have ⟨_, h2⟩ := hclass_2s (z₂ - x) hdh a hah ha
        linear_combination h2)
      have hxz : x + (z₂ - x) = z₂ := by abel
      rw [hxz] at hac; exact hac
    have hst := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hst
    linarith only [hm, hst]
  have hsub_r : ∀ r : ZMod 5, r ≠ 0 →
      (Finset.univ.filter fun h : F2 => dot ℓ h = r) ∪
        (Finset.univ.filter fun h : F2 => dot ℓ h = -r) ⊆ Finset.univ.erase (0 : F2) := by
    intro r hr h hh
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ h⟩
    intro h0; subst h0
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, dot_zero_right] at hh
    rcases hh with e1 | e2
    · exact hr e1.symm
    · exact neg_ne_zero.mpr hr e2.symm
  have hdisj_H0 : ∀ r : ZMod 5, r ≠ 0 →
      Disjoint H0 ((Finset.univ.filter fun h : F2 => dot ℓ h = r) ∪
        (Finset.univ.filter fun h : F2 => dot ℓ h = -r)) := by
    intro r hr; rw [Finset.disjoint_left]; intro h h1 h2
    have d0 := (Finset.mem_filter.mp h1).2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases h2 with e1 | e2
    · exact hr (e1.symm.trans d0)
    · exact neg_ne_zero.mpr hr (e2.symm.trans d0)
  have hdisj_s2s : Disjoint (Hs ∪ Hms) (H2s ∪ Hm2s) := by
    rw [Finset.disjoint_left]; intro h h1 h2
    simp only [Hs, Hms, H2s, Hm2s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
    · exact hne_s_2s (e1.symm.trans e2)
    · exact hne_s_m2s (e1.symm.trans e2)
    · exact hne_s_m2s (by linear_combination e1 - e2)
    · exact hne_s_2s (neg_inj.mp (e1.symm.trans e2))
  have htot_sub : H0 ∪ (Hs ∪ Hms) ∪ (H2s ∪ Hm2s) ⊆ Finset.univ.erase (0 : F2) :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (hsub_r s hs)) (hsub_r (2 * s) h2s)
  have htot := extraG_on_mono g htot_sub
  have hd1 : Disjoint (H0 ∪ (Hs ∪ Hms)) (H2s ∪ Hm2s) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_H0 (2 * s) h2s, hdisj_s2s⟩
  rw [extraG_on_union g hd1, extraG_on_union g (hdisj_H0 s hs),
      extraG_on_coset_pair g ℓ hs, extraG_on_coset_pair g ℓ h2s] at htot
  have hE0_split : ∑ x ∈ E0, ‖g x‖ ^ 2 = ‖g x₀‖ ^ 2 + ∑ x ∈ E0', ‖g x‖ ^ 2 := by
    by_cases hx0_in : x₀ ∈ E0
    · exact (Finset.add_sum_erase E0 (fun x => ‖g x‖ ^ 2) hx0_in).symm
    · have hgx0 : g x₀ = 0 := by
        by_contra hnz; exact hx0_in (hE0_nz x₀ hnz hdx0)
      dsimp only [E0']
      rw [Finset.erase_eq_of_notMem hx0_in, hgx0, norm_zero, zero_pow (by decide), zero_add]
  have hap3 := alg_ap3_bound (norm_nonneg (g x₀)) (norm_nonneg (g z₁)) (norm_nonneg (g z₂))
    hW (hbound x₀) (hbound z₁) (hbound z₂)
  have hfac : (‖g z₁‖ * ‖g x₀‖ - ‖g z₂‖ * ‖g z₁‖) ^ 2 = ‖g z₁‖ ^ 2 * (‖g x₀‖ - ‖g z₂‖) ^ 2 := by ring
  rw [hfac] at hac_h0
  have h2b := alg_e5_subcase2b_two (v := ∑ x ∈ E0', ‖g x‖ ^ 2) (sq_nonneg (‖g x₀‖))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity : (0 : ℝ) ≤ ‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2) (hbound x₀)
  rw [hE0_split] at hH0_bd ⊢
  have hrew1 : ‖g x₀‖ ^ 2 + (∑ x ∈ E0', ‖g x‖ ^ 2) + (‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2) =
      ‖g x₀‖ ^ 2 + (∑ x ∈ E0', ‖g x‖ ^ 2) + ‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2 := by ring
  have hrew2 : ‖g x₀‖ ^ 2 + (‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2) = ‖g x₀‖ ^ 2 + ‖g z₁‖ ^ 2 + ‖g z₂‖ ^ 2 := by ring
  rw [hrew1, hrew2] at h2b
  linarith only [htot, hH0_bd, hHs_rem, hH2s_rem, hac_h0, hac_2h0, hap3, h2b]

private lemma extraG_card_eq5 (g : F2 → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Finset.univ.filter fun x : F2 => g x ≠ 0).card = 5)
    (hmax3 : MaxLineLe3 (Finset.univ.filter fun x : F2 => g x ≠ 0))
    (hbound : ∀ x : F2, ‖g x‖ ^ 2 ≤ W) :
    (1 / 2 : ℝ) * (max 0 ((∑ x : F2, ‖g x‖ ^ 2) - W)) ^ 2 ≤
      extraG_on g (Finset.univ.erase (0 : F2)) := by
  classical
  let E := Finset.univ.filter fun x : F2 => g x ≠ 0
  have hsumE : ∑ x : F2, ‖g x‖ ^ 2 = ∑ x ∈ E, ‖g x‖ ^ 2 := sum_norm_sq_eq_support g
  rw [hsumE]
  -- Handle W = 0 trivially
  by_cases hW0 : W = 0
  · subst hW0
    have hzero : ∑ x ∈ E, ‖g x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => le_antisymm (hbound x) (sq_nonneg _)
    rw [hzero, sub_self, max_self]
    unfold extraG_on
    have : 0 ≤ ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [this]
  have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
  by_cases hno3 : NoThreeCollinear E
  · -- Case 5.1: No 3 collinear points in E!
    by_cases hpar : ∃ x₁ ∈ E, ∃ x₂ ∈ E, ∃ x₃ ∈ E, ∃ x₄ ∈ E,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧ x₂ - x₁ = x₄ - x₃
    · -- Subcase 5.1b: E = P union {z} where P is a parallelogram, z is completely isolated!
      rcases hpar with ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, h12, h13, h14, h23, h24, h34, hpeq⟩
      let P : Finset F2 := {x₁, x₂, x₃, x₄}
      have hPsub : P ⊆ E := by
        intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hPcard : P.card = 4 := by
        have h1 : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
        have h2 : x₂ ∉ ({x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair h34]
      have hrem1 : (E \ P).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsub, hcard, hPcard]
      rcases Finset.card_eq_one.mp hrem1 with ⟨z, hz_eq⟩
      have hz_in : z ∈ E \ P := by rw [hz_eq]; simp
      have hzE : z ∈ E := (Finset.mem_sdiff.mp hz_in).1
      have hzP : z ∉ P := (Finset.mem_sdiff.mp hz_in).2
      have hE_part : E = P ∪ {z} := by rw [← hz_eq, Finset.union_sdiff_of_subset hPsub]
      -- Key geometric fact: z - u ≠ v - w for all u, v, w ∈ P with v ≠ w!
      have hno_cross : ∀ u ∈ P, ∀ v ∈ P, ∀ w ∈ P, v ≠ w → z - u ≠ v - w := by
        intro u hu v hv w hw hvw heq
        by_cases huv : u = v
        · rw [huv] at heq
          exact not_ap3_of_noThreeCollinear hno3 (hPsub hw) (hPsub hv) hzE hvw.symm
            (fun h => hzP (h ▸ hw)) (fun h => hzP (h ▸ hv)) heq.symm
        by_cases huw : u = w
        · exfalso; apply hzP
          have hzv : z = v := by rw [huw] at heq; linear_combination heq
          rw [hzv]; exact hv
        -- u, v, w are 3 distinct elements of P; let t be the 4th element of P!
        have h3sub : ({u, v, w} : Finset F2) ⊆ P := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        have h3card : ({u, v, w} : Finset F2).card = 3 := by
          have h1 : u ∉ ({v, w} : Finset F2) := by simp [huv, huw]
          rw [Finset.card_insert_of_notMem h1, Finset.card_pair hvw]
        have hrem_t : (P \ {u, v, w}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, hPcard, h3card]
        rcases Finset.card_eq_one.mp hrem_t with ⟨t, ht_eq⟩
        have ht_in : t ∈ P \ {u, v, w} := by rw [ht_eq]; simp
        have htP : t ∈ P := (Finset.mem_sdiff.mp ht_in).1
        have ht_not : t ∉ ({u, v, w} : Finset F2) := (Finset.mem_sdiff.mp ht_in).2
        have htu : t ≠ u := fun h => ht_not (by simp [h])
        have htv : t ≠ v := fun h => ht_not (by simp [h])
        have htw : t ≠ w := fun h => ht_not (by simp [h])
        have h4eq : ({u, v, w, t} : Finset F2) = P := by
          have : P = {u, v, w} ∪ {t} := by rw [← ht_eq, Finset.union_sdiff_of_subset h3sub]
          rw [this]; ext a; simp
        have hsum_all : u + v + w + t = x₁ + x₂ + x₃ + x₄ := by
          have h1 : ∑ a ∈ ({u, v, w, t} : Finset F2), a = ∑ a ∈ P, a := by rw [h4eq]
          have hu_n : u ∉ ({v, w, t} : Finset F2) := by simp [huv, huw, htu.symm]
          have hv_n : v ∉ ({w, t} : Finset F2) := by simp [hvw, htv.symm]
          have h1_n : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by simp [h12, h13, h14]
          have h2_n : x₂ ∉ ({x₃, x₄} : Finset F2) := by simp [h23, h24]
          rw [Finset.sum_insert hu_n, Finset.sum_insert hv_n, Finset.sum_pair htw.symm,
              Finset.sum_insert h1_n, Finset.sum_insert h2_n, Finset.sum_pair h34] at h1
          linear_combination h1
        have hx14_23 : x₁ + x₄ = x₂ + x₃ := by linear_combination -hpeq
        -- One of u, v, w pairs with t in {x1, x4} or {x2, x3}!
        have hbal : u + v = w + t ∨ u + w = v + t ∨ v + w = u + t := by
          have ht_m : t ∈ ({x₁, x₂, x₃, x₄} : Finset F2) := htP
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_m
          have hpartner : ∀ p : F2, p ∈ P → p ≠ t → p + t = x₁ + x₄ →
              u + v = w + t ∨ u + w = v + t ∨ v + w = u + t := by
            intro p hp hpt hpt_eq
            have hpm : p ∈ ({u, v, w, t} : Finset F2) := by rw [h4eq]; exact hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
            rcases hpm with hpu | hpv | hpw | hpt'
            · exact Or.inr (Or.inr (by rw [hpu] at hpt_eq; linear_combination hsum_all - 2 * hpt_eq - hx14_23))
            · exact Or.inr (Or.inl (by rw [hpv] at hpt_eq; linear_combination hsum_all - 2 * hpt_eq - hx14_23))
            · exact Or.inl (by rw [hpw] at hpt_eq; linear_combination hsum_all - 2 * hpt_eq - hx14_23)
            · exact absurd hpt' hpt
          rcases ht_m with ht1 | ht2 | ht3 | ht4
          · exact hpartner x₄ (by simp [P]) (fun h => h14 (ht1.symm.trans h.symm)) (by rw [ht1]; ring)
          · exact hpartner x₃ (by simp [P]) (fun h => h23 (ht2.symm.trans h.symm)) (by rw [ht2]; linear_combination -hx14_23)
          · exact hpartner x₂ (by simp [P]) (fun h => h23 (h.trans ht3)) (by rw [ht3]; linear_combination -hx14_23)
          · exact hpartner x₁ (by simp [P]) (fun h => h14 (h.trans ht4)) (by rw [ht4])
        rcases hbal with h | h | h
        · exfalso; apply hzP
          have hzt : z = t := by linear_combination heq + h
          rw [hzt]; exact htP
        · exact not_ap3_of_noThreeCollinear hno3 (hPsub htP) (hPsub hu) hzE htu
            (fun h0 => hzP (h0 ▸ htP)) (fun h0 => hzP (h0 ▸ hu))
            (by linear_combination h - heq)
        · exact not_ap3_of_noThreeCollinear hno3 (hPsub htP) (hPsub hv) hzE htv
            (fun h0 => hzP (h0 ▸ htP)) (fun h0 => hzP (h0 ▸ hv))
            (by linear_combination h - heq)
      -- Split shifts into H_P = {y - x : x != y in P} and H_z = {z - x, x - z : x in P}
      let H_P := P.offDiag.image (fun p => p.2 - p.1)
      let H_z1 := P.image (fun x => z - x)
      let H_z2 := P.image (fun x => x - z)
      have hdisj_z : Disjoint H_z1 H_z2 := by
        rw [Finset.disjoint_left]; intro h h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, hb, heq⟩
        by_cases hab : a = b
        · rw [hab] at heq
          have hzb : z - b ≠ 0 := sub_ne_zero.mpr (fun h0 => hzP (by rw [h0]; exact hb))
          exact two_smul_ne_zero_F2 hzb (by rw [two_smul_eq_add]; linear_combination -heq)
        · exact not_ap3_of_noThreeCollinear hno3 (hPsub ha) hzE (hPsub hb)
            (fun h0 => hzP (h0.symm ▸ ha)) hab (fun h0 => hzP (h0 ▸ hb)) heq.symm
      have hdisj_Pz : Disjoint H_P (H_z1 ∪ H_z2) := by
        rw [Finset.disjoint_left]; intro h hP hz'
        rcases Finset.mem_image.mp hP with ⟨⟨w, v⟩, hwv, rfl⟩
        have hwv' := Finset.mem_offDiag.mp hwv
        rcases Finset.mem_union.mp hz' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨u, hu, heq⟩
          exact hno_cross u hu v hwv'.2.1 w hwv'.1 hwv'.2.2.symm heq
        · rcases Finset.mem_image.mp h2 with ⟨u, hu, heq⟩
          exact hno_cross u hu w hwv'.1 v hwv'.2.1 hwv'.2.2 (by linear_combination -heq)
      have hsub_tot : H_P ∪ (H_z1 ∪ H_z2) ⊆ Finset.univ.erase (0 : F2) := by
        intro h hh
        rcases Finset.mem_union.mp hh with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, hab, rfl⟩
          exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm (Finset.mem_offDiag.mp hab).2.2), Finset.mem_univ _⟩
        · rcases Finset.mem_union.mp h2 with h21 | h22
          · rcases Finset.mem_image.mp h21 with ⟨a, ha, rfl⟩
            exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun h0 => hzP (h0 ▸ ha)), Finset.mem_univ _⟩
          · rcases Finset.mem_image.mp h22 with ⟨a, ha, rfl⟩
            exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun h0 => hzP (h0.symm ▸ ha)), Finset.mem_univ _⟩
      have hP_no3 : NoThreeCollinear P := fun ℓ hℓ c =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hPsub)) (hno3 ℓ hℓ c)
      have hP_bd : (8 / 9 : ℝ) * (max 0 (‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 - W)) ^ 2 ≤
          extraG_on g H_P := by
        refine extraG_isolated_parallelogram g H_P x₁ x₂ x₃ x₄ W hW hP_no3 h12 h13 h14 h23 h24 h34 hpeq
          (fun a ha b hb hab => Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)
          ?_ (hbound x₁) (hbound x₂) (hbound x₃) (hbound x₄)
        intro a b ha hb hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨w, v⟩, hwv, heq⟩
        have hwv' := Finset.mem_offDiag.mp hwv
        have haE : a ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        have hbE : b ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
        rw [hE_part, Finset.mem_union, Finset.mem_singleton] at haE hbE
        rcases haE with haP | haz <;> rcases hbE with hbP | hbz
        · exact ⟨haP, hbP⟩
        · exact absurd (by rw [hbz] at heq; exact heq.symm) (hno_cross a haP v hwv'.2.1 w hwv'.1 hwv'.2.2.symm)
        · exact absurd (by rw [haz] at heq; linear_combination heq : z - b = w - v)
            (hno_cross b hbP w hwv'.1 v hwv'.2.1 hwv'.2.2)
        · exfalso; rw [haz, hbz, sub_self] at heq; exact hwv'.2.2 (sub_eq_zero.mp heq).symm
      have hz_bd : 4 * ‖g z‖ ^ 2 * (∑ x ∈ P, ‖g x‖ ^ 2) ≤ extraG_on g (H_z1 ∪ H_z2) := by
        rw [extraG_on_union g hdisj_z]
        unfold extraG_on
        have hsum_neg : ∑ h ∈ H_z2, ‖ac g h‖ ^ 2 = ∑ h ∈ H_z1, ‖ac g h‖ ^ 2 := by
          refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
          · intro h hh; rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
            exact Finset.mem_image.mpr ⟨a, ha, by abel⟩
          · intro a _ b _ hab; exact neg_inj.mp hab
          · intro h hh; rcases Finset.mem_image.mp hh with ⟨a, ha, rfl⟩
            exact ⟨a - z, Finset.mem_image.mpr ⟨a, ha, rfl⟩, by abel⟩
          · intro h _; rw [norm_ac_neg_shift]
        rw [hsum_neg]
        have hinj : ∀ a ∈ P, ∀ b ∈ P, z - a = z - b → a = b := fun a _ b _ h => by linear_combination -h
        rw [Finset.sum_image hinj]
        have hterm : ∀ x ∈ P, ‖g z‖ ^ 2 * ‖g x‖ ^ 2 ≤ ‖ac g (z - x)‖ ^ 2 := by
          intro x hx
          have hac := ac_sq_ge_single g (z - x) x (fun a haz ha => by
            have haE : a ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
            have hazE : a + (z - x) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩
            rw [hE_part, Finset.mem_union, Finset.mem_singleton] at haE hazE
            rcases haE with haP | haz <;> rcases hazE with hazP | hazz
            · exfalso
              refine hno_cross x hx (a + (z - x)) hazP a haP ?_ (by abel)
              intro h0; apply hzP
              have hzx : z = x := by linear_combination h0
              rw [hzx]; exact hx
            · linear_combination hazz
            · exfalso
              rw [haz] at hazP
              exact Finset.disjoint_left.mp hdisj_z
                (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
                (Finset.mem_image.mpr ⟨z + (z - x), hazP, by abel⟩)
            · exfalso; apply hzP
              rw [haz] at hazz
              have hzx : z = x := by linear_combination hazz
              rw [hzx]; exact hx)
          have hx1 : x + (z - x) = z := by abel
          rw [hx1] at hac; exact hac
        have hsum_t := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at hsum_t
        linarith only [hsum_t]
      have hsumP : ∑ x ∈ P, ‖g x‖ ^ 2 = ‖g x₁‖ ^ 2 + ‖g x₂‖ ^ 2 + ‖g x₃‖ ^ 2 + ‖g x₄‖ ^ 2 := by
        have h1 : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩
        have h2 : x₂ ∉ ({x₃, x₄} : Finset F2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h34]; ring
      have hsum_split : ∑ x ∈ E, ‖g x‖ ^ 2 = (∑ x ∈ P, ‖g x‖ ^ 2) + ‖g z‖ ^ 2 := by
        rw [hE_part, Finset.sum_union (Finset.disjoint_singleton_right.mpr hzP), Finset.sum_singleton]
      have htot : (8 / 9 : ℝ) * (max 0 ((∑ x ∈ P, ‖g x‖ ^ 2) - W)) ^ 2 +
          4 * ‖g z‖ ^ 2 * (∑ x ∈ P, ‖g x‖ ^ 2) ≤ extraG_on g (Finset.univ.erase 0) := by
        have hm := extraG_on_mono g hsub_tot
        rw [extraG_on_union g hdisj_Pz] at hm
        rw [hsumP] at hz_bd ⊢
        linarith only [hm, hP_bd, hz_bd]
      have hadd := alg_add_isolated_pt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg (‖g z‖))
        (hbound z) (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num : (8 / 9 : ℝ) ≤ 1)
        (S := ∑ x ∈ P, ‖g x‖ ^ 2) (w := ‖g z‖ ^ 2) (W := W) (c := 8 / 9)
      rw [hsum_split]
      have h12 : (1 / 2 : ℝ) * (max 0 ((∑ x ∈ P, ‖g x‖ ^ 2) + ‖g z‖ ^ 2 - W)) ^ 2 ≤
          (8 / 9 : ℝ) * (max 0 ((∑ x ∈ P, ‖g x‖ ^ 2) + ‖g z‖ ^ 2 - W)) ^ 2 := by
        nlinarith only [sq_nonneg (max 0 ((∑ x ∈ P, ‖g x‖ ^ 2) + ‖g z‖ ^ 2 - W))]
      linarith only [htot, hadd, h12]
    · -- Subcase 5.1a: No 3 collinear AND no parallelogram: ALL 20 ordered differences are distinct!
      push Not at hpar
      have hdiff_inj : ∀ a b c d : F2, a ∈ E → b ∈ E → c ∈ E → d ∈ E →
          a ≠ b → c ≠ d → b - a = d - c → a = c ∧ b = d := by
        intro a b c d ha hb hc hd hab hcd heq
        by_cases hac : a = c
        · exact ⟨hac, by rw [hac] at heq; linear_combination heq⟩
        · exfalso
          by_cases hbd : b = d
          · exact hac (by rw [hbd] at heq; linear_combination -heq)
          by_cases had : a = d
          · have hne_cb : c ≠ b := fun h =>
              two_smul_ne_zero_F2 (sub_ne_zero.mpr (Ne.symm hcd))
                (by rw [two_smul_eq_add]; rw [had, ← h] at heq; linear_combination -heq)
            exact not_ap3_of_noThreeCollinear hno3 hc hd hb hcd hne_cb
              (by rw [← had]; exact hab) (by rw [had] at heq; exact heq.symm)
          by_cases hbc : b = c
          · exact not_ap3_of_noThreeCollinear hno3 ha hc hd
              (by rw [← hbc]; exact hab) had hcd (by rw [hbc] at heq; exact heq)
          exact hpar a ha b hb c hc d hd hab hac had hbc hbd hcd heq
      let S_all := E.offDiag
      have hinj : ∀ p ∈ S_all, ∀ q ∈ S_all, p.2 - p.1 = q.2 - q.1 → p = q := fun p hp q hq heq => by
        have hp' := Finset.mem_offDiag.mp hp
        have hq' := Finset.mem_offDiag.mp hq
        have ⟨h1, h2⟩ := hdiff_inj p.1 p.2 q.1 q.2 hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2 hq'.2.2 heq
        exact Prod.ext h1 h2
      have hsub_img : S_all.image (fun p => p.2 - p.1) ⊆ Finset.univ.erase (0 : F2) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
        exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm (Finset.mem_offDiag.mp hp).2.2), Finset.mem_univ _⟩
      have hm := extraG_on_mono g hsub_img
      unfold extraG_on at hm
      rw [Finset.sum_image hinj] at hm
      have hterm : ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 ≤ ∑ p ∈ S_all, ‖ac g (p.2 - p.1)‖ ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_offDiag.mp hp
        have h1 := ac_sq_ge_single g (p.2 - p.1) p.1 (fun x hxd hx => by
          have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          have hxdE : x + (p.2 - p.1) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxd⟩
          have hxne : x ≠ x + (p.2 - p.1) := fun h => sub_ne_zero.mpr (Ne.symm hp'.2.2) (by linear_combination -h)
          exact (hdiff_inj x (x + (p.2 - p.1)) p.1 p.2 hxE hxdE hp'.1 hp'.2.1 hxne hp'.2.2 (by abel)).1)
        rw [add_sub_cancel] at h1; exact h1
      have hpart : (∑ x ∈ E, ‖g x‖ ^ 2) ^ 2 =
          (∑ x ∈ E, (‖g x‖ ^ 2) ^ 2) + ∑ p ∈ S_all, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        have hu : E ×ˢ E = S_all ∪ E.diag := by
          ext ⟨a, b⟩; simp only [S_all, Finset.mem_product, Finset.mem_union, Finset.mem_offDiag, Finset.mem_diag]
          by_cases hab : a = b <;> simp [hab]
        have hd : Disjoint S_all E.diag := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          exact (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
        have hprod : ∑ x ∈ E, ∑ y ∈ E, ‖g x‖ ^ 2 * ‖g y‖ ^ 2 = ∑ p ∈ E ×ˢ E, ‖g p.2‖ ^ 2 * ‖g p.1‖ ^ 2 := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hprod, hu, Finset.sum_union hd, add_comm]
        congr 1; rw [Finset.sum_diag]; exact Finset.sum_congr rfl fun x _ => (sq _).symm
      have hsq_le : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 ≤ W * ∑ x ∈ E, ‖g x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        nlinarith only [hbound x, sq_nonneg (‖g x‖)]
      set S := ∑ x ∈ E, ‖g x‖ ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hge2 : 2 * (S ^ 2 - W * S) ≤ extraG_on g (Finset.univ.erase 0) := by
        unfold extraG_on
        linarith only [hm, hterm, hpart, hsq_le]
      by_cases hA : S ≤ W
      · rw [max_eq_left (by linarith only [hA])]
        unfold extraG_on
        have : 0 ≤ ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [this]
      · push Not at hA
        rw [max_eq_right (by linarith only [hA])]
        nlinarith only [hge2, hA, hS_nn, hW]
  · -- Case 5.2: E has 3 collinear points on dot l = c0, and 2 points y1, y2 outside!
    unfold NoThreeCollinear at hno3
    push Not at hno3
    rcases hno3 with ⟨ℓ, hℓ, c₀, hge3⟩
    let E0 := E.filter fun x => dot ℓ x = c₀
    have hE0_3 : E0.card = 3 := le_antisymm (hmax3 ℓ hℓ c₀) (by dsimp only [E0]; omega)
    have hrem2 : (E \ E0).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hcard, hE0_3]
    rcases Finset.card_eq_two.mp hrem2 with ⟨y₁, y₂, hy12, hrem_eq⟩
    have hy1_in : y₁ ∈ E \ E0 := by rw [hrem_eq]; simp
    have hy2_in : y₂ ∈ E \ E0 := by rw [hrem_eq]; simp
    have hy1E : y₁ ∈ E := (Finset.mem_sdiff.mp hy1_in).1
    have hy2E : y₂ ∈ E := (Finset.mem_sdiff.mp hy2_in).1
    have hy1_n : dot ℓ y₁ ≠ c₀ := fun hc => (Finset.mem_sdiff.mp hy1_in).2 (Finset.mem_filter.mpr ⟨hy1E, hc⟩)
    have hy2_n : dot ℓ y₂ ≠ c₀ := fun hc => (Finset.mem_sdiff.mp hy2_in).2 (Finset.mem_filter.mpr ⟨hy2E, hc⟩)
    let r₁ := dot ℓ y₁ - c₀
    let r₂ := dot ℓ y₂ - c₀
    have hr1 : r₁ ≠ 0 := sub_ne_zero.mpr hy1_n
    have hr2 : r₂ ≠ 0 := sub_ne_zero.mpr hy2_n
    have hE_part : E = E0 ∪ {y₁, y₂} := by
      rw [← hrem_eq, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hdisjE : Disjoint E0 {y₁, y₂} := by
      rw [Finset.disjoint_right]; intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (Finset.mem_sdiff.mp hy1_in).2
      · exact (Finset.mem_sdiff.mp hy2_in).2
    have hsum_split : ∑ x ∈ E, ‖g x‖ ^ 2 = (∑ x ∈ E0, ‖g x‖ ^ 2) + ‖g y₁‖ ^ 2 + ‖g y₂‖ ^ 2 := by
      rw [hE_part, Finset.sum_union hdisjE, Finset.sum_pair hy12]; ring
    let H0 := (Finset.univ.erase (0 : F2)).filter fun h : F2 => dot ℓ h = 0
    -- Helper: coset sets Hr for r != 0
    have hcoset_sub : ∀ r : ZMod 5, r ≠ 0 →
        (Finset.univ.filter fun h : F2 => dot ℓ h = r) ∪
          (Finset.univ.filter fun h : F2 => dot ℓ h = -r) ⊆ Finset.univ.erase (0 : F2) := by
      intro r hr h hh
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ h⟩
      intro h0; subst h0
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, dot_zero_right] at hh
      rcases hh with e1 | e2
      · exact hr e1.symm
      · exact neg_ne_zero.mpr hr e2.symm
    have hcoset_disj_H0 : ∀ r : ZMod 5, r ≠ 0 →
        Disjoint H0 ((Finset.univ.filter fun h : F2 => dot ℓ h = r) ∪
          (Finset.univ.filter fun h : F2 => dot ℓ h = -r)) := by
      intro r hr; rw [Finset.disjoint_left]; intro h h1 h2
      have d0 := (Finset.mem_filter.mp h1).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with e1 | e2
      · exact hr (e1.symm.trans d0)
      · exact neg_ne_zero.mpr hr (e2.symm.trans d0)
    have hcoset_disj : ∀ a b : ZMod 5, a ≠ b → a ≠ -b →
        Disjoint ((Finset.univ.filter fun h : F2 => dot ℓ h = a) ∪
            (Finset.univ.filter fun h : F2 => dot ℓ h = -a))
          ((Finset.univ.filter fun h : F2 => dot ℓ h = b) ∪
            (Finset.univ.filter fun h : F2 => dot ℓ h = -b)) := by
      intro a b hab hanb; rw [Finset.disjoint_left]; intro h h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
      · exact hab (e1.symm.trans e2)
      · exact hanb (e1.symm.trans e2)
      · exact hanb (by linear_combination e1 - e2)
      · exact hab (neg_inj.mp (e1.symm.trans e2))
    by_cases hreq : r₁ = r₂
    · -- Subcase 5.2a: y1, y2 on the SAME parallel line dot l = c0 + r1!
      have hy_same : dot ℓ y₁ = dot ℓ y₂ := by dsimp only [r₁, r₂] at hreq; linear_combination hreq
      let v := y₂ - y₁
      have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hy12)
      have hdv : dot ℓ v = 0 := by dsimp only [v]; rw [dot_sub_eq, hy_same, sub_self]
      -- Every x in E0 lies on the line x0 + ZMod 5 * v (since dot l (x - x0) = 0 and v != 0)
      have hE0_ne : E0.Nonempty := Finset.card_pos.mp (by omega)
      rcases hE0_ne with ⟨x₀, hx₀⟩
      have hline_coord : ∀ x : F2, dot ℓ x = c₀ → ∃ t : ZMod 5, x = x₀ + t • v := by
        intro x hx
        have hd0 : dot ℓ (x - x₀) = 0 := by rw [dot_sub_eq, hx, (Finset.mem_filter.mp hx₀).2, sub_self]
        -- Since dot ℓ v = 0 and ℓ ≠ 0, v = s • perp ℓ for some s ≠ 0, and x - x0 = t' • perp ℓ
        have hv_p : dot (perp ℓ) (perp ℓ) = dot (perp ℓ) (perp ℓ) := rfl
        have hdet : dot (perp v) (x - x₀) = 0 := by
          -- Both ℓ and perp v are orthogonal to v (nonzero), so ℓ is a nonzero scalar multiple of perp v!
          have hv_orth : ∃ s : ZMod 5, ℓ = s • perp v := by
            have hd_pv : dot (perp (perp v)) ℓ = 0 := by
              have hpp : perp (perp v) = -v := by
                funext i; fin_cases i <;> simp [perp, pair]
              rw [hpp, dot_comm_F2, dot_neg, hdv, neg_zero]
            exact (dot_perp_eq_zero_iff (perp_ne_zero hv0)).mp hd_pv
          rcases hv_orth with ⟨s, hs⟩
          have hs0 : s ≠ 0 := by
            intro h0; subst h0; rw [zero_smul] at hs; exact hℓ hs
          rw [hs, dot_smul_left] at hd0
          have : Fact (Nat.Prime 5) := ⟨by decide⟩
          exact (mul_eq_zero.mp hd0).resolve_left hs0
        rcases (dot_perp_eq_zero_iff hv0).mp hdet with ⟨t, ht⟩
        exact ⟨t, by linear_combination ht⟩
      -- Map E0 to a 3-element subset T of ZMod 5
      let T : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 => x₀ + t • v ∈ E0
      have hT_card : T.card = 3 := by
        rw [← hE0_3]
        refine Finset.card_bij (fun t _ => x₀ + t • v) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro a _ b _ hab
          exact smul_left_cancel_F2 hv0 (by linear_combination hab)
        · intro x hx
          rcases hline_coord x (Finset.mem_filter.mp hx).2 with ⟨t, rfl⟩
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx⟩, rfl⟩
      -- Every 3-element subset T of ZMod 5 is EITHER {t0, t0+1, t0+2} (2-matched) OR {t0, t0+1, t0+3} (1-matched)!
      have hT_class :
          (∃ t₀ : ZMod 5, T = {t₀, t₀ + 1, t₀ + 2}) ∨
          (∃ t₀ : ZMod 5, T = {t₀, t₀ + 1, t₀ + 3}) :=
        zmod5_card3_class T hT_card
      -- Common helper: classify pairs in E x E with difference in Hr (dot l = r1) or H0 (dot l = 0)
      have hH0_pair : ∀ h : F2, dot ℓ h = 0 → h ≠ 0 → ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 →
          (x ∈ E0 ∧ x + h ∈ E0) ∨ (x = y₁ ∧ x + h = y₂) ∨ (x = y₂ ∧ x + h = y₁) := by
        intro h hdh hh0 x hxh hx
        have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hxhE : x + h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
        have hdeq : dot ℓ (x + h) = dot ℓ x := by rw [dot_add, hdh, add_zero]
        rw [hE_part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
        rcases hxE with hx0 | rfl | rfl <;> rcases hxhE with hxh0 | hxh1 | hxh2
        · exact Or.inl ⟨hx0, hxh0⟩
        · exfalso; rw [hxh1] at hdeq; exact hy1_n (hdeq.trans (Finset.mem_filter.mp hx0).2)
        · exfalso; rw [hxh2] at hdeq; exact hy2_n (hdeq.trans (Finset.mem_filter.mp hx0).2)
        · exfalso; exact hy1_n (hdeq.symm.trans (Finset.mem_filter.mp hxh0).2)
        · exfalso; exact hh0 (by linear_combination hxh1)
        · exact Or.inr (Or.inl ⟨rfl, hxh2⟩)
        · exfalso; exact hy2_n (hdeq.symm.trans (Finset.mem_filter.mp hxh0).2)
        · exact Or.inr (Or.inr ⟨rfl, hxh1⟩)
        · exfalso; exact hh0 (by linear_combination hxh2)
      have hHr_pair : ∀ h : F2, dot ℓ h = r₁ → ∀ x : F2, g (x + h) ≠ 0 → g x ≠ 0 →
          x ∈ E0 ∧ (x + h = y₁ ∨ x + h = y₂) := by
        intro h hdh x hxh hx
        have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hxhE : x + h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
        have hd : dot ℓ (x + h) - dot ℓ x = r₁ := by rw [dot_add, hdh]; ring
        rw [hE_part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
        rcases hxE with hx0 | rfl | rfl <;> rcases hxhE with hxh0 | hxh1 | hxh2
        · exfalso; exact hr1 (by rw [← hd, (Finset.mem_filter.mp hxh0).2, (Finset.mem_filter.mp hx0).2, sub_self])
        · exact ⟨hx0, Or.inl hxh1⟩
        · exact ⟨hx0, Or.inr hxh2⟩
        · exfalso; exact zmod5_neg_ne_self hr1 (by dsimp only [r₁] at hd ⊢; rw [(Finset.mem_filter.mp hxh0).2] at hd; linear_combination hd)
        · exfalso; exact hr1 (by rw [← hd, hxh1, sub_self])
        · exfalso; exact hr1 (by rw [← hd, hxh2, hy_same, sub_self])
        · exfalso; exact zmod5_neg_ne_self hr1 (by dsimp only [r₁] at hd ⊢; rw [(Finset.mem_filter.mp hxh0).2, ← hy_same] at hd; linear_combination hd)
        · exfalso; exact hr1 (by rw [← hd, hxh1, hy_same, sub_self])
        · exfalso; exact hr1 (by rw [← hd, hxh2, sub_self])
      have hHr_set_eq : ∀ t₀ : ZMod 5, ∀ t : ZMod 5, x₀ + t • v ∈ E0 ↔ t ∈ T := fun _ t => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hE0_mem_coord : ∀ x ∈ E0, ∃ t ∈ T, x = x₀ + t • v := fun x hx => by
        rcases hline_coord x (Finset.mem_filter.mp hx).2 with ⟨t, rfl⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx⟩, rfl⟩
      rcases hT_class with ⟨t₀, hTeq⟩ | ⟨t₀, hTeq⟩
      · -- 2-matched: E0 = {xa, xb, xc} with xb = xa + v, xc = xa + 2v
        let xa := x₀ + t₀ • v
        let xb := x₀ + (t₀ + 1) • v
        let xc := x₀ + (t₀ + 2) • v
        have hxb : xb = xa + v := by
          dsimp only [xa, xb]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hxc : xc = xa + (2 : ZMod 5) • v := by
          dsimp only [xa, xc]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hxc_b : xc = xb + v := by
          dsimp only [xb, xc]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hy2_eq : y₂ = y₁ + v := by dsimp only [v]; abel
        have hE0_eq : E0 = {xa, xb, xc} := by
          ext x; constructor
          · intro hx
            rcases hE0_mem_coord x hx with ⟨t, ht, rfl⟩
            rw [hTeq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
            rcases ht with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (hHr_set_eq t₀ t₀).mpr (by rw [hTeq]; simp)
            · exact (hHr_set_eq t₀ (t₀ + 1)).mpr (by rw [hTeq]; simp)
            · exact (hHr_set_eq t₀ (t₀ + 2)).mpr (by rw [hTeq]; simp)
        have hne_ab : xa ≠ xb := fun h => hv0 (by linear_combination -(hxb + h))
        have hne_ac : xa ≠ xc := fun h => two_smul_ne_zero_F2 hv0 (by linear_combination -(hxc + h))
        have hne_bc : xb ≠ xc := fun h => hv0 (by linear_combination -(hxc_b + h))
        have hsumE0 : ∑ x ∈ E0, ‖g x‖ ^ 2 = ‖g xa‖ ^ 2 + ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2 := by
          rw [hE0_eq]
          have h1 : xa ∉ ({xb, xc} : Finset F2) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_ac⟩
          rw [Finset.sum_insert h1, Finset.sum_pair hne_bc]; ring
        -- Compute ac bounds on v, 2v (in H0) and u0, u0-v, u0-2v, u0+v (in Hr)
        let u₀ := y₁ - xa
        have hdu0 : dot ℓ u₀ = r₁ := by
          dsimp only [u₀, r₁]
          have hxa0 : xa ∈ E0 := by rw [hE0_eq]; simp
          rw [dot_sub_eq, (Finset.mem_filter.mp hxa0).2]
        have h2v0 : (2 : ZMod 5) • v ≠ 0 := two_smul_ne_zero_F2 hv0
        -- Shift v in H0: preimages are xa, xb, y1
        have hne_ay1 : xa ≠ y₁ := fun h => hy1_n (by rw [← h]; exact (Finset.mem_filter.mp (by rw [hE0_eq]; simp : xa ∈ E0)).2)
        have hne_by1 : xb ≠ y₁ := fun h => hy1_n (by rw [← h]; exact (Finset.mem_filter.mp (by rw [hE0_eq]; simp : xb ∈ E0)).2)
        have hac_v := ac_sq_ge_triple g v xa xb y₁ hne_ab hne_ay1 hne_by1 (fun x hxv hx => by
          rcases hH0_pair v hdv hv0 x hxv hx with ⟨hx0, hxv0⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · rw [hE0_eq] at hx0 hxv0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hxv0
            rcases hx0 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exfalso
              rcases hxv0 with hq | hq | hq
              · exact smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0)
                  (by rw [hxc] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
              · exact two_smul_ne_zero_F2 hv0
                  (by rw [hxc, hxb] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
              · exact hv0 (by linear_combination hq)
          · exact Or.inr (Or.inr h1)
          · exfalso; rw [h1, hy2_eq] at h2
            exact two_smul_ne_zero_F2 hv0 (by rw [two_smul_eq_add]; linear_combination h2))
        rw [← hxb, ← hxc_b, ← hy2_eq] at hac_v
        -- Shift 2v in H0: unique preimage xa
        have hac_2v := ac_sq_ge_single g ((2 : ZMod 5) • v) xa (fun x hx2v hx => by
          have hd2v : dot ℓ ((2 : ZMod 5) • v) = 0 := by rw [dot_smul, hdv, mul_zero]
          rcases hH0_pair ((2 : ZMod 5) • v) hd2v h2v0 x hx2v hx with ⟨hx0, hxv0⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hE0_eq] at hx0 hxv0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hxv0
            rcases hx0 with hx_a | hx_b | hx_c
            · exact hx_a
            · rw [hx_b] at hxv0; exfalso
              rcases hxv0 with hq | hq | hq
              · exact smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0)
                  (by rw [hxb] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
              · exact h2v0 (by linear_combination hq)
              · exact hv0 (by rw [hxc_b] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
            · rw [hx_c] at hxv0; exfalso
              rcases hxv0 with hq | hq | hq
              · exact smul_ne_zero_F2 hv0 (by decide : (4 : ZMod 5) ≠ 0)
                  (by rw [hxc] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
              · exact smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0)
                  (by rw [hxc, hxb] at hq; funext i; have hi := congrFun hq i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
              · exact h2v0 (by linear_combination hq)
          · exfalso; rw [h1, hy2_eq] at h2
            exact hv0 (by funext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
          · exfalso; rw [h1, hy2_eq] at h2
            exact smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0)
              (by funext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi))
        rw [← hxc] at hac_2v
        -- Helper for shifts u0 + k * v in Hr
        have hHr_step : ∀ k : ZMod 5, ∀ x : F2, g (x + (u₀ + k • v)) ≠ 0 → g x ≠ 0 →
            x ∈ E0 ∧ (x = xa + (-k) • v ∨ x = xa + (1 - k) • v) := by
          intro k x hxh hx
          have hdh : dot ℓ (u₀ + k • v) = r₁ := by rw [dot_add, hdu0, dot_smul, hdv, mul_zero, add_zero]
          rcases hHr_pair (u₀ + k • v) hdh x hxh hx with ⟨hx0, h1 | h2⟩
          · refine ⟨hx0, Or.inl ?_⟩
            funext i; have hi := congrFun h1 i
            simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
          · refine ⟨hx0, Or.inr ?_⟩
            rw [hy2_eq] at h2
            funext i; have hi := congrFun h2 i
            simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
        have hE0_coord_mem : ∀ s : ZMod 5, xa + s • v ∈ E0 → s = 0 ∨ s = 1 ∨ s = 2 := by
          intro s hs
          rw [hE0_eq] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with h0 | h1 | h2
          · exact Or.inl (smul_left_cancel_F2 hv0 (by rw [zero_smul]; linear_combination h0))
          · exact Or.inr (Or.inl (smul_left_cancel_F2 hv0 (by rw [one_smul]; linear_combination h1 + hxb)))
          · exact Or.inr (Or.inr (smul_left_cancel_F2 hv0 (by linear_combination h2 + hxc)))
        -- 4 shifts in Hr: u0 (k=0), u0-v (k=-1), u0-2v (k=-2), u0+v (k=1)
        have hac_u0 := ac_sq_ge_pair g (u₀ + (0 : ZMod 5) • v) xa xb hne_ab (fun x hxh hx => by
          rcases hHr_step 0 x hxh hx with ⟨_, h1 | h2⟩
          · exact Or.inl (by simpa using h1)
          · exact Or.inr (by rw [hxb]; simpa using h2))
        have hac_um1 := ac_sq_ge_pair g (u₀ + (-1 : ZMod 5) • v) xb xc hne_bc (fun x hxh hx => by
          rcases hHr_step (-1) x hxh hx with ⟨_, h1 | h2⟩
          · exact Or.inl (by rw [hxb]; simpa using h1)
          · exact Or.inr (by rw [hxc]; simpa [show (1 : ZMod 5) - -1 = 2 by decide] using h2))
        have hac_um2 := ac_sq_ge_single g (u₀ + (-2 : ZMod 5) • v) xc (fun x hxh hx => by
          rcases hHr_step (-2) x hxh hx with ⟨hx0, h1 | h2⟩
          · rw [hxc]; simpa [show -(-2 : ZMod 5) = 2 by decide] using h1
          · exfalso; rw [h2] at hx0
            have h3 := hE0_coord_mem (1 - (-2)) hx0
            revert h3; decide)
        have hac_up1 := ac_sq_ge_single g (u₀ + (1 : ZMod 5) • v) xa (fun x hxh hx => by
          rcases hHr_step 1 x hxh hx with ⟨hx0, h1 | h2⟩
          · exfalso; rw [h1] at hx0
            have h3 := hE0_coord_mem (-1) hx0
            revert h3; decide
          · simpa using h2)
        have heq_0a : xa + (u₀ + (0 : ZMod 5) • v) = y₁ := by
          rw [zero_smul, add_zero]; dsimp only [u₀]; abel
        have heq_0b : xb + (u₀ + (0 : ZMod 5) • v) = y₂ := by
          rw [zero_smul, add_zero, hxb, hy2_eq]; dsimp only [u₀]; abel
        have heq_m1b : xb + (u₀ + (-1 : ZMod 5) • v) = y₁ := by
          rw [hxb, neg_smul, one_smul]; dsimp only [u₀]; abel
        have heq_m1c : xc + (u₀ + (-1 : ZMod 5) • v) = y₂ := by
          rw [hxc, hy2_eq]; funext i; simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have heq_m2c : xc + (u₀ + (-2 : ZMod 5) • v) = y₁ := by
          rw [hxc]; funext i; simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have heq_p1a : xa + (u₀ + (1 : ZMod 5) • v) = y₂ := by
          rw [one_smul, hy2_eq]; dsimp only [u₀]; abel
        rw [heq_0a, heq_0b] at hac_u0
        rw [heq_m1b, heq_m1c] at hac_um1
        rw [heq_m2c] at hac_um2
        rw [heq_p1a] at hac_up1
        -- Sum over H0 ({+-v, +-2v}) and Hr U Hmr ({u0 + k*v : k in {0,-1,-2,1}})
        have hdisj_v : Disjoint ({v, -v} : Finset F2) ({(2 : ZMod 5) • v, -((2 : ZMod 5) • v)} : Finset F2) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have h1v : (1 : ZMod 5) • v = v := one_smul _ _
          have hm1v : (-1 : ZMod 5) • v = -v := by rw [neg_smul, one_smul]
          have hm2v : (-2 : ZMod 5) • v = -((2 : ZMod 5) • v) := by rw [neg_smul]
          rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
          · exact absurd (smul_left_cancel_F2 hv0 (h1v.trans heq)) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (h1v.trans (heq.trans hm2v.symm))) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (hm1v.trans heq)) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (hm1v.trans (heq.trans hm2v.symm))) (by decide)
        have hsub_H0 : ({v, -v} ∪ {(2 : ZMod 5) • v, -((2 : ZMod 5) • v)} : Finset F2) ⊆ H0 := by
          intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with (rfl | rfl) | (rfl | rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩, hdv⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hv0, Finset.mem_univ _⟩, by rw [dot_neg, hdv, neg_zero]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2v0, Finset.mem_univ _⟩, by rw [dot_smul, hdv, mul_zero]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h2v0, Finset.mem_univ _⟩, by rw [dot_neg, dot_smul, hdv, mul_zero, neg_zero]⟩
        have hH0_ge : 4 * ‖ac g v‖ ^ 2 + 4 * ‖ac g ((2 : ZMod 5) • v)‖ ^ 2 ≤ extraG_on g H0 := by
          have hm := extraG_on_mono g hsub_H0
          rw [extraG_on_union g hdisj_v, extraG_on_pair g hv0, extraG_on_pair g h2v0] at hm
          exact hm
        let Hr := Finset.univ.filter fun h : F2 => dot ℓ h = r₁
        let Hmr := Finset.univ.filter fun h : F2 => dot ℓ h = -r₁
        have hHr_ge :
            4 * (‖ac g (u₀ + (0 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (-1 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (-2 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (1 : ZMod 5) • v)‖ ^ 2) ≤
            extraG_on g (Hr ∪ Hmr) := by
          rw [extraG_on_coset_pair g ℓ hr1]
          let Ks : Finset (ZMod 5) := {0, -1, -2, 1}
          have hsub_K : Ks.image (fun k => u₀ + k • v) ⊆ Hr := by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨k, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_add, hdu0, dot_smul, hdv, mul_zero, add_zero]⟩
          have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub_K (f := fun h => ‖ac g h‖ ^ 2) fun _ _ _ => sq_nonneg _
          have hinj : ∀ a ∈ Ks, ∀ b ∈ Ks, u₀ + a • v = u₀ + b • v → a = b := fun a _ b _ h =>
            smul_left_cancel_F2 hv0 (by linear_combination h)
          rw [Finset.sum_image hinj] at hm
          have hKsum : ∑ k ∈ Ks, ‖ac g (u₀ + k • v)‖ ^ 2 =
              ‖ac g (u₀ + (0 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (-1 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (-2 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (1 : ZMod 5) • v)‖ ^ 2 := by
            dsimp only [Ks]
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            ring
          linarith only [hm, hKsum]
        have htot_sub : H0 ∪ (Hr ∪ Hmr) ⊆ Finset.univ.erase (0 : F2) :=
          Finset.union_subset (Finset.filter_subset _ _) (hcoset_sub r₁ hr1)
        have htot := extraG_on_mono g htot_sub
        rw [extraG_on_union g (hcoset_disj_H0 r₁ hr1)] at htot
        have halg := alg_e5_subcase2a_two (norm_nonneg (g xa)) (norm_nonneg (g xb))
          (norm_nonneg (g xc)) (norm_nonneg (g y₁)) (norm_nonneg (g y₂)) hWpos
          (hbound xa) (hbound xb) (hbound xc) (hbound y₁) (hbound y₂)
        have hrew_tr :
            2 * ((‖g xb‖ * ‖g xa‖) ^ 2 + (‖g xc‖ * ‖g xb‖) ^ 2 + (‖g y₂‖ * ‖g y₁‖) ^ 2) -
              (‖g xb‖ * ‖g xa‖ + ‖g xc‖ * ‖g xb‖ + ‖g y₂‖ * ‖g y₁‖) ^ 2 =
            2 * (‖g xa‖ ^ 2 * ‖g xb‖ ^ 2 + ‖g xb‖ ^ 2 * ‖g xc‖ ^ 2 + ‖g y₁‖ ^ 2 * ‖g y₂‖ ^ 2) -
              (‖g xa‖ * ‖g xb‖ + ‖g xb‖ * ‖g xc‖ + ‖g y₁‖ * ‖g y₂‖) ^ 2 := by ring
        rw [hrew_tr] at hac_v
        have hrew_rest :
            (‖g xc‖ ^ 2 * ‖g xa‖ ^ 2) + (‖g y₁‖ * ‖g xa‖ - ‖g y₂‖ * ‖g xb‖) ^ 2 +
              (‖g y₁‖ * ‖g xb‖ - ‖g y₂‖ * ‖g xc‖) ^ 2 + ‖g y₁‖ ^ 2 * ‖g xc‖ ^ 2 + ‖g y₂‖ ^ 2 * ‖g xa‖ ^ 2 =
            ‖g xa‖ ^ 2 * ‖g xc‖ ^ 2 + ‖g y₁‖ ^ 2 * ‖g xc‖ ^ 2 + ‖g y₂‖ ^ 2 * ‖g xa‖ ^ 2 +
              (‖g y₁‖ * ‖g xa‖ - ‖g y₂‖ * ‖g xb‖) ^ 2 + (‖g y₁‖ * ‖g xb‖ - ‖g y₂‖ * ‖g xc‖) ^ 2 := by ring
        rw [hsum_split, hsumE0]
        linarith only [htot, hH0_ge, hHr_ge, hac_v, hac_2v, hac_u0, hac_um1, hac_um2, hac_up1, halg, hrew_rest]
      · -- 1-matched: E0 = {xa, xb, xc} with xb = xa + v, xc = xa + 3v!
        let xa := x₀ + t₀ • v
        let xb := x₀ + (t₀ + 1) • v
        let xc := x₀ + (t₀ + 3) • v
        have hxb : xb = xa + v := by
          dsimp only [xa, xb]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hxc : xc = xa + (3 : ZMod 5) • v := by
          dsimp only [xa, xc]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hxc_2v : xb + (2 : ZMod 5) • v = xc := by
          rw [hxb, hxc]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hxa_2v : xc + (2 : ZMod 5) • v = xa := by
          rw [hxc]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : (3 : ZMod 5) + 2 = 0 := by decide
          calc xa i + 3 * v i + 2 * v i = xa i + (3 + 2) * v i := by ring
            _ = xa i + 0 * v i := by rw [this]
            _ = xa i := by ring
        have hy2_eq : y₂ = y₁ + v := by dsimp only [v]; abel
        have hE0_eq : E0 = {xa, xb, xc} := by
          ext x; constructor
          · intro hx
            rcases hE0_mem_coord x hx with ⟨t, ht, rfl⟩
            rw [hTeq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
            rcases ht with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact (hHr_set_eq t₀ t₀).mpr (by rw [hTeq]; simp)
            · exact (hHr_set_eq t₀ (t₀ + 1)).mpr (by rw [hTeq]; simp)
            · exact (hHr_set_eq t₀ (t₀ + 3)).mpr (by rw [hTeq]; simp)
        have hne_ab : xa ≠ xb := fun h => hv0 (by linear_combination -(hxb + h))
        have hne_ac : xa ≠ xc := fun h => smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0) (by linear_combination -(hxc + h))
        have hne_bc : xb ≠ xc := fun h => two_smul_ne_zero_F2 hv0 (by linear_combination hxc_2v - h)
        have hsumE0 : ∑ x ∈ E0, ‖g x‖ ^ 2 = ‖g xa‖ ^ 2 + ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2 := by
          rw [hE0_eq]
          have h1 : xa ∉ ({xb, xc} : Finset F2) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_ac⟩
          rw [Finset.sum_insert h1, Finset.sum_pair hne_bc]; ring
        let u₀ := y₁ - xa
        have hdu0 : dot ℓ u₀ = r₁ := by
          dsimp only [u₀, r₁]
          have hxa0 : xa ∈ E0 := by rw [hE0_eq]; simp
          rw [dot_sub_eq, (Finset.mem_filter.mp hxa0).2]
        have h2v0 : (2 : ZMod 5) • v ≠ 0 := two_smul_ne_zero_F2 hv0
        have hne_ay1 : xa ≠ y₁ := fun h => hy1_n (by rw [← h]; exact (Finset.mem_filter.mp (by rw [hE0_eq]; simp : xa ∈ E0)).2)
        have hE0_coord_mem : ∀ s : ZMod 5, xa + s • v ∈ E0 → s = 0 ∨ s = 1 ∨ s = 3 := by
          intro s hs
          rw [hE0_eq] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with h0 | h1 | h2
          · exact Or.inl (smul_left_cancel_F2 hv0 (by rw [zero_smul]; linear_combination h0))
          · exact Or.inr (Or.inl (smul_left_cancel_F2 hv0 (by rw [one_smul]; linear_combination h1 + hxb)))
          · exact Or.inr (Or.inr (smul_left_cancel_F2 hv0 (by linear_combination h2 + hxc)))
        -- Shift v: preimages xa and y1
        have hac_v := ac_sq_ge_pair g v xa y₁ hne_ay1 (fun x hxv hx => by
          rcases hH0_pair v hdv hv0 x hxv hx with ⟨hx0, hxv0⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
          · rw [hE0_eq] at hx0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
            rcases hx0 with hx_a | hx_b | hx_c
            · exact Or.inl hx_a
            · exfalso; rw [hx_b, hxb] at hxv0
              have h2 := hE0_coord_mem 2 (by convert hxv0 using 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
              revert h2; decide
            · exfalso; rw [hx_c, hxc] at hxv0
              have h4 := hE0_coord_mem 4 (by convert hxv0 using 1; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
              revert h4; decide
          · exact Or.inr h1
          · exfalso; rw [h1, hy2_eq] at h2
            exact two_smul_ne_zero_F2 hv0 (by rw [two_smul_eq_add]; linear_combination h2))
        rw [← hxb, ← hy2_eq] at hac_v
        -- Shift 2v: preimages xb and xc
        have hac_2v := ac_sq_ge_pair g ((2 : ZMod 5) • v) xb xc hne_bc (fun x hx2v hx => by
          have hd2v : dot ℓ ((2 : ZMod 5) • v) = 0 := by rw [dot_smul, hdv, mul_zero]
          rcases hH0_pair ((2 : ZMod 5) • v) hd2v h2v0 x hx2v hx with ⟨hx0, hxv0⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hE0_eq] at hx0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
            rcases hx0 with hx_a | hx_b | hx_c
            · exfalso; rw [hx_a] at hxv0
              have h2 := hE0_coord_mem 2 hxv0
              revert h2; decide
            · exact Or.inl hx_b
            · exact Or.inr hx_c
          · exfalso; rw [h1, hy2_eq] at h2
            exact hv0 (by funext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi)
          · exfalso; rw [h1, hy2_eq] at h2
            exact smul_ne_zero_F2 hv0 (by decide : (3 : ZMod 5) ≠ 0)
              (by funext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi))
        rw [hxc_2v, hxa_2v] at hac_2v
        -- Helper for Hr shifts u0 + k*v
        have hHr_step : ∀ k : ZMod 5, ∀ x : F2, g (x + (u₀ + k • v)) ≠ 0 → g x ≠ 0 →
            x ∈ E0 ∧ (x = xa + (-k) • v ∨ x = xa + (1 - k) • v) := by
          intro k x hxh hx
          have hdh : dot ℓ (u₀ + k • v) = r₁ := by rw [dot_add, hdu0, dot_smul, hdv, mul_zero, add_zero]
          rcases hHr_pair (u₀ + k • v) hdh x hxh hx with ⟨hx0, h1 | h2⟩
          · refine ⟨hx0, Or.inl ?_⟩
            funext i; have hi := congrFun h1 i
            simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
          · refine ⟨hx0, Or.inr ?_⟩
            rw [hy2_eq] at h2
            funext i; have hi := congrFun h2 i
            simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
            linear_combination hi
        -- All 5 shifts u0 + k*v in Hr (k = 0, -1, 1, 2, 3)!
        have hac_k0 := ac_sq_ge_pair g (u₀ + (0 : ZMod 5) • v) xa xb hne_ab (fun x hxh hx => by
          rcases hHr_step 0 x hxh hx with ⟨_, h1 | h2⟩
          · exact Or.inl (by simpa using h1)
          · exact Or.inr (by rw [hxb]; simpa using h2))
        have hac_km1 := ac_sq_ge_single g (u₀ + (-1 : ZMod 5) • v) xb (fun x hxh hx => by
          rcases hHr_step (-1) x hxh hx with ⟨hx0, h1 | h2⟩
          · rw [hxb]; simpa using h1
          · exfalso; rw [h2] at hx0; have h := hE0_coord_mem (1 - (-1)) hx0; revert h; decide)
        have hac_kp1 := ac_sq_ge_single g (u₀ + (1 : ZMod 5) • v) xa (fun x hxh hx => by
          rcases hHr_step 1 x hxh hx with ⟨hx0, h1 | h2⟩
          · exfalso; rw [h1] at hx0; have h := hE0_coord_mem (-1) hx0; revert h; decide
          · simpa using h2)
        have hac_kp2 := ac_sq_ge_single g (u₀ + (2 : ZMod 5) • v) xc (fun x hxh hx => by
          rcases hHr_step 2 x hxh hx with ⟨hx0, h1 | h2⟩
          · rw [hxc]; simpa [show -(2 : ZMod 5) = 3 by decide] using h1
          · exfalso; rw [h2] at hx0; have h := hE0_coord_mem (1 - 2) hx0; revert h; decide)
        have hac_kp3 := ac_sq_ge_single g (u₀ + (3 : ZMod 5) • v) xc (fun x hxh hx => by
          rcases hHr_step 3 x hxh hx with ⟨hx0, h1 | h2⟩
          · exfalso; rw [h1] at hx0; have h := hE0_coord_mem (-3) hx0; revert h; decide
          · rw [hxc]; simpa [show (1 : ZMod 5) - 3 = 3 by decide] using h2)
        have heq_0a : xa + (u₀ + (0 : ZMod 5) • v) = y₁ := by rw [zero_smul, add_zero]; dsimp only [u₀]; abel
        have heq_0b : xb + (u₀ + (0 : ZMod 5) • v) = y₂ := by rw [zero_smul, add_zero, hxb, hy2_eq]; dsimp only [u₀]; abel
        have heq_m1b : xb + (u₀ + (-1 : ZMod 5) • v) = y₁ := by rw [hxb, neg_smul, one_smul]; dsimp only [u₀]; abel
        have heq_p1a : xa + (u₀ + (1 : ZMod 5) • v) = y₂ := by rw [one_smul, hy2_eq]; dsimp only [u₀]; abel
        have heq_p2c : xc + (u₀ + (2 : ZMod 5) • v) = y₁ := by
          rw [hxc]; funext i; simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have : (3 : ZMod 5) + 2 = 0 := by decide
          calc xa i + 3 * v i + (y₁ i - xa i + 2 * v i) = y₁ i + (3 + 2) * v i := by ring
            _ = y₁ i + 0 * v i := by rw [this]
            _ = y₁ i := by ring
        have heq_p3c : xc + (u₀ + (3 : ZMod 5) • v) = y₂ := by
          rw [hxc, hy2_eq]; funext i; simp only [u₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have : (3 : ZMod 5) + 3 = 1 := by decide
          calc xa i + 3 * v i + (y₁ i - xa i + 3 * v i) = y₁ i + (3 + 3) * v i := by ring
            _ = y₁ i + 1 * v i := by rw [this]
            _ = y₁ i + v i := by ring
        rw [heq_0a, heq_0b] at hac_k0
        rw [heq_m1b] at hac_km1
        rw [heq_p1a] at hac_kp1
        rw [heq_p2c] at hac_kp2
        rw [heq_p3c] at hac_kp3
        -- Combine H0 and Hr U Hmr
        have hdisj_v : Disjoint ({v, -v} : Finset F2) ({(2 : ZMod 5) • v, -((2 : ZMod 5) • v)} : Finset F2) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          have h1v : (1 : ZMod 5) • v = v := one_smul _ _
          have hm1v : (-1 : ZMod 5) • v = -v := by rw [neg_smul, one_smul]
          have hm2v : (-2 : ZMod 5) • v = -((2 : ZMod 5) • v) := by rw [neg_smul]
          rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
          · exact absurd (smul_left_cancel_F2 hv0 (h1v.trans heq)) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (h1v.trans (heq.trans hm2v.symm))) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (hm1v.trans heq)) (by decide)
          · exact absurd (smul_left_cancel_F2 hv0 (hm1v.trans (heq.trans hm2v.symm))) (by decide)
        have hsub_H0 : ({v, -v} ∪ {(2 : ZMod 5) • v, -((2 : ZMod 5) • v)} : Finset F2) ⊆ H0 := by
          intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with (rfl | rfl) | (rfl | rfl)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩, hdv⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hv0, Finset.mem_univ _⟩, by rw [dot_neg, hdv, neg_zero]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2v0, Finset.mem_univ _⟩, by rw [dot_smul, hdv, mul_zero]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h2v0, Finset.mem_univ _⟩, by rw [dot_neg, dot_smul, hdv, mul_zero, neg_zero]⟩
        have hH0_ge : 4 * ‖ac g v‖ ^ 2 + 4 * ‖ac g ((2 : ZMod 5) • v)‖ ^ 2 ≤ extraG_on g H0 := by
          have hm := extraG_on_mono g hsub_H0
          rw [extraG_on_union g hdisj_v, extraG_on_pair g hv0, extraG_on_pair g h2v0] at hm
          exact hm
        let Hr := Finset.univ.filter fun h : F2 => dot ℓ h = r₁
        let Hmr := Finset.univ.filter fun h : F2 => dot ℓ h = -r₁
        have hHr_ge :
            4 * (‖ac g (u₀ + (0 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (-1 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (1 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (2 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (3 : ZMod 5) • v)‖ ^ 2) ≤ extraG_on g (Hr ∪ Hmr) := by
          rw [extraG_on_coset_pair g ℓ hr1]
          let Ks : Finset (ZMod 5) := {0, -1, 1, 2, 3}
          have hsub_K : Ks.image (fun k => u₀ + k • v) ⊆ Hr := by
            intro h hh; rcases Finset.mem_image.mp hh with ⟨k, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_add, hdu0, dot_smul, hdv, mul_zero, add_zero]⟩
          have hm := Finset.sum_le_sum_of_subset_of_nonneg hsub_K (f := fun h => ‖ac g h‖ ^ 2) fun _ _ _ => sq_nonneg _
          have hinj : ∀ a ∈ Ks, ∀ b ∈ Ks, u₀ + a • v = u₀ + b • v → a = b := fun a _ b _ h =>
            smul_left_cancel_F2 hv0 (by linear_combination h)
          rw [Finset.sum_image hinj] at hm
          have hKsum : ∑ k ∈ Ks, ‖ac g (u₀ + k • v)‖ ^ 2 =
              ‖ac g (u₀ + (0 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (-1 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (1 : ZMod 5) • v)‖ ^ 2 + ‖ac g (u₀ + (2 : ZMod 5) • v)‖ ^ 2 +
              ‖ac g (u₀ + (3 : ZMod 5) • v)‖ ^ 2 := by
            dsimp only [Ks]
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
            ring
          linarith only [hm, hKsum]
        have htot_sub : H0 ∪ (Hr ∪ Hmr) ⊆ Finset.univ.erase (0 : F2) :=
          Finset.union_subset (Finset.filter_subset _ _) (hcoset_sub r₁ hr1)
        have htot := extraG_on_mono g htot_sub
        rw [extraG_on_union g (hcoset_disj_H0 r₁ hr1)] at htot
        -- Exact 3-line reduction via alg_ap3_bound + alg_e5_subcase2b_opp!
        have hap3 := alg_ap3_bound (norm_nonneg (g xa)) (norm_nonneg (g xc)) (norm_nonneg (g xb))
          hW (hbound xa) (hbound xc) (hbound xb)
        have hopp := alg_e5_subcase2b_opp (by positivity : (0 : ℝ) ≤ ‖g xa‖ ^ 2 + ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2)
          (norm_nonneg (g y₁)) (norm_nonneg (g y₂)) (hbound y₁) (hbound y₂)
        have hid :
            4 * ((‖g xb‖ * ‖g xa‖ - ‖g y₂‖ * ‖g y₁‖) ^ 2 + (‖g xc‖ * ‖g xb‖ - ‖g xa‖ * ‖g xc‖) ^ 2 +
              (‖g y₁‖ * ‖g xa‖ - ‖g y₂‖ * ‖g xb‖) ^ 2 + ‖g y₁‖ ^ 2 * ‖g xb‖ ^ 2 + ‖g y₂‖ ^ 2 * ‖g xa‖ ^ 2 +
              ‖g y₁‖ ^ 2 * ‖g xc‖ ^ 2 + ‖g y₂‖ ^ 2 * ‖g xc‖ ^ 2) -
            (4 * (‖g xa‖ ^ 2 * ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2 * (‖g xa‖ - ‖g xb‖) ^ 2) +
              4 * ‖g y₁‖ ^ 2 * ‖g y₂‖ ^ 2 + 4 * (‖g y₁‖ - ‖g y₂‖) ^ 2 * (‖g xa‖ ^ 2 + ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2)) =
            8 * ‖g y₁‖ * ‖g y₂‖ * ((‖g xa‖ - ‖g xb‖) ^ 2 + ‖g xc‖ ^ 2) := by ring
        have hnn : 0 ≤ 8 * ‖g y₁‖ * ‖g y₂‖ * ((‖g xa‖ - ‖g xb‖) ^ 2 + ‖g xc‖ ^ 2) := by positivity
        have hrew_sum : ‖g xa‖ ^ 2 + ‖g xc‖ ^ 2 + ‖g xb‖ ^ 2 = ‖g xa‖ ^ 2 + ‖g xb‖ ^ 2 + ‖g xc‖ ^ 2 := by ring
        rw [hrew_sum] at hap3
        rw [hsum_split, hsumE0]
        linarith only [htot, hH0_ge, hHr_ge, hac_v, hac_2v, hac_k0, hac_km1, hac_kp1, hac_kp2, hac_kp3,
          hap3, hopp, hid, hnn]
    · -- Subcase 5.2b: r1 != r2, so y1 and y2 lie on DISTINCT parallel lines!
      have hy_diff : dot ℓ y₁ ≠ dot ℓ y₂ := fun h => hreq (by dsimp only [r₁, r₂]; rw [h])
      -- First: H0 is isolated to E0!
      have hH0_bd : (max 0 ((∑ x ∈ E0, ‖g x‖ ^ 2) - W)) ^ 2 ≤ extraG_on g H0 := by
        refine extraG_isolated_triple g H0 E0 W hW (by omega) ?_ ?_ (fun x _ => hbound x)
        · intro x hx y hy hxy
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy), Finset.mem_univ _⟩, ?_⟩
          rw [dot_sub_eq, (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2, sub_self]
        · intro x y hx hy hmem
          have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          have hyE : y ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
          have hne : y ≠ x := sub_ne_zero.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1
          have hdeq : dot ℓ y = dot ℓ x := sub_eq_zero.mp (by rw [← dot_sub_eq]; exact (Finset.mem_filter.mp hmem).2)
          rw [hE_part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hyE
          rcases hxE with hx0 | hx1 | hx2 <;> rcases hyE with hy0 | hy1 | hy2
          · exact ⟨hx0, hy0⟩
          · exfalso; rw [hy1] at hdeq; exact hy1_n (hdeq.trans (Finset.mem_filter.mp hx0).2)
          · exfalso; rw [hy2] at hdeq; exact hy2_n (hdeq.trans (Finset.mem_filter.mp hx0).2)
          · exfalso; rw [hx1] at hdeq; exact hy1_n (hdeq.symm.trans (Finset.mem_filter.mp hy0).2)
          · exact absurd (hy1.trans hx1.symm) hne
          · exfalso; rw [hx1, hy2] at hdeq; exact hy_diff hdeq.symm
          · exfalso; rw [hx2] at hdeq; exact hy2_n (hdeq.symm.trans (Finset.mem_filter.mp hy0).2)
          · exfalso; rw [hx2, hy1] at hdeq; exact hy_diff hdeq
          · exact absurd (hy2.trans hx2.symm) hne
      by_cases hrop : r₁ + r₂ = 0
      · -- Subcase 5.2b-i: r2 = -r1! Use H0, Hr1 U H(-r1), and H(2*r1) U H(-2*r1)!
        have hr2_eq : r₂ = -r₁ := by linear_combination hrop
        let Hr1 := Finset.univ.filter fun h : F2 => dot ℓ h = r₁
        let Hmr1 := Finset.univ.filter fun h : F2 => dot ℓ h = -r₁
        let H2r1 := Finset.univ.filter fun h : F2 => dot ℓ h = 2 * r₁
        let Hm2r1 := Finset.univ.filter fun h : F2 => dot ℓ h = -(2 * r₁)
        have h2r1 : 2 * r₁ ≠ 0 := by
          have : Fact (Nat.Prime 5) := ⟨by decide⟩
          exact mul_ne_zero (by decide) hr1
        have hne_r1_2r1 : r₁ ≠ 2 * r₁ := fun h => hr1 (by linear_combination -h)
        have hne_r1_m2r1 : r₁ ≠ -(2 * r₁) := fun h => by
          have h3 : (3 : ZMod 5) * r₁ = 0 := by linear_combination h
          have h30 : (3 : ZMod 5) ≠ 0 := by decide
          have : Fact (Nat.Prime 5) := ⟨by decide⟩
          exact hr1 ((mul_eq_zero.mp h3).resolve_left h30)
        -- Bound on Hr1 U Hmr1: >= 4 * (||g y1|| - ||g y2||)^2 * S0!
        have hHr1_bd : 4 * (‖g y₁‖ - ‖g y₂‖) ^ 2 * (∑ x ∈ E0, ‖g x‖ ^ 2) ≤ extraG_on g (Hr1 ∪ Hmr1) := by
          rw [extraG_on_coset_pair g ℓ hr1]
          have hterm : ∀ h ∈ Hr1, (‖g y₁‖ * ‖g (y₁ - h)‖ - ‖g (y₂ + h)‖ * ‖g y₂‖) ^ 2 ≤ ‖ac g h‖ ^ 2 := by
            intro h hh
            have hdh : dot ℓ h = r₁ := (Finset.mem_filter.mp hh).2
            have hne_pair : y₁ - h ≠ y₂ := fun heq => by
              have h1 := congrArg (dot ℓ) heq
              rw [dot_sub_eq, hdh] at h1
              exact hy2_n (by dsimp only [r₁] at h1; linear_combination -h1)
            have hac := ac_sq_ge_pair g h (y₁ - h) y₂ hne_pair (fun x hxh hx => by
              have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
              have hxhE : x + h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
              have hd : dot ℓ (x + h) - dot ℓ x = r₁ := by rw [dot_add, hdh]; ring
              rw [hE_part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
              rcases hxE with hx0 | hx1 | hx2 <;> rcases hxhE with hxh0 | hxh1 | hxh2
              · exfalso; exact hr1 (by rw [← hd, (Finset.mem_filter.mp hxh0).2, (Finset.mem_filter.mp hx0).2, sub_self])
              · exact Or.inl (by linear_combination hxh1)
              · exfalso; rw [hxh2, (Finset.mem_filter.mp hx0).2] at hd
                exact zmod5_neg_ne_self hr1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination -hr2_eq + hd)
              · exfalso; rw [(Finset.mem_filter.mp hxh0).2, hx1] at hd
                exact zmod5_neg_ne_self hr1 (by dsimp only [r₁] at hd ⊢; linear_combination hd)
              · exfalso; rw [hxh1, hx1, sub_self] at hd; exact hr1 hd.symm
              · exfalso; rw [hxh2, hx1] at hd
                exact hne_r1_m2r1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination hr2_eq - hd)
              · exact Or.inr hx2
              · exfalso; rw [hxh1, hx2] at hd
                exact hne_r1_2r1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination -(hd + hr2_eq))
              · exfalso; rw [hxh2, hx2, sub_self] at hd; exact hr1 hd.symm)
            have hy1h : y₁ - h + h = y₁ := sub_add_cancel _ _
            rw [hy1h] at hac; exact hac
          have hsum_t := Finset.sum_le_sum hterm
          let L0 := Finset.univ.filter fun x : F2 => dot ℓ x = c₀
          have hS0_eq : ∑ x ∈ L0, ‖g x‖ ^ 2 = ∑ x ∈ E0, ‖g x‖ ^ 2 := by
            symm
            refine Finset.sum_subset (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩) ?_
            intro x hxL hxE0
            have h0 : g x = 0 := by
              by_contra hnz
              exact hxE0 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩, (Finset.mem_filter.mp hxL).2⟩)
            simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have hsum_a : ∑ h ∈ Hr1, ‖g (y₁ - h)‖ ^ 2 = ∑ x ∈ E0, ‖g x‖ ^ 2 := by
            rw [← hS0_eq]
            refine Finset.sum_bij (fun h _ => y₁ - h) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro h hh; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [dot_sub_eq, (Finset.mem_filter.mp hh).2]; dsimp only [r₁]; ring
            · intro a _ b _ hab; linear_combination -hab
            · intro x hx; refine ⟨y₁ - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
              rw [dot_sub_eq, (Finset.mem_filter.mp hx).2]
          have hsum_b : ∑ h ∈ Hr1, ‖g (y₂ + h)‖ ^ 2 = ∑ x ∈ E0, ‖g x‖ ^ 2 := by
            rw [← hS0_eq]
            refine Finset.sum_bij (fun h _ => y₂ + h) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro h hh; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [dot_add, (Finset.mem_filter.mp hh).2]; dsimp only [r₁, r₂] at hr2_eq ⊢; linear_combination hr2_eq
            · intro a _ b _ hab; linear_combination hab
            · intro x hx; refine ⟨x - y₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
              rw [dot_sub_eq, (Finset.mem_filter.mp hx).2]; dsimp only [r₁, r₂] at hr2_eq ⊢; linear_combination -hr2_eq
          have hcross : ∑ h ∈ Hr1, 2 * ‖g (y₁ - h)‖ * ‖g (y₂ + h)‖ ≤
              ∑ h ∈ Hr1, (‖g (y₁ - h)‖ ^ 2 + ‖g (y₂ + h)‖ ^ 2) :=
            Finset.sum_le_sum fun h _ => by nlinarith only [sq_nonneg (‖g (y₁ - h)‖ - ‖g (y₂ + h)‖)]
          have hexpand : ∑ h ∈ Hr1, (‖g y₁‖ * ‖g (y₁ - h)‖ - ‖g (y₂ + h)‖ * ‖g y₂‖) ^ 2 =
              ‖g y₁‖ ^ 2 * (∑ h ∈ Hr1, ‖g (y₁ - h)‖ ^ 2) +
              ‖g y₂‖ ^ 2 * (∑ h ∈ Hr1, ‖g (y₂ + h)‖ ^ 2) -
              ‖g y₁‖ * ‖g y₂‖ * (∑ h ∈ Hr1, 2 * ‖g (y₁ - h)‖ * ‖g (y₂ + h)‖) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun h _ => by ring
          rw [Finset.sum_add_distrib, hsum_a, hsum_b] at hcross
          rw [hsum_a, hsum_b] at hexpand
          have hmul_c : ‖g y₁‖ * ‖g y₂‖ * (∑ h ∈ Hr1, 2 * ‖g (y₁ - h)‖ * ‖g (y₂ + h)‖) ≤
              ‖g y₁‖ * ‖g y₂‖ * (2 * ∑ x ∈ E0, ‖g x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hcross]) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          linarith only [hsum_t, hexpand, hmul_c]
        -- Bound on H2r1 U Hm2r1: unique shift y1 - y2!
        have hH2r1_bd : 4 * ‖g y₁‖ ^ 2 * ‖g y₂‖ ^ 2 ≤ extraG_on g (H2r1 ∪ Hm2r1) := by
          rw [extraG_on_coset_pair g ℓ h2r1]
          have hmem : y₁ - y₂ ∈ H2r1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [dot_sub_eq]; dsimp only [r₁, r₂] at hr2_eq ⊢; linear_combination -hr2_eq⟩
          have hsingle : ‖ac g (y₁ - y₂)‖ ^ 2 ≤ ∑ h ∈ H2r1, ‖ac g h‖ ^ 2 :=
            Finset.single_le_sum (f := fun h => ‖ac g h‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
          have hac := ac_sq_ge_single g (y₁ - y₂) y₂ (fun x hxh hx => by
            have hxE : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
            have hxhE : x + (y₁ - y₂) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxh⟩
            have hd : dot ℓ (x + (y₁ - y₂)) - dot ℓ x = 2 * r₁ := by
              rw [dot_add, dot_sub_eq]; dsimp only [r₁, r₂] at hr2_eq ⊢; linear_combination -hr2_eq
            rw [hE_part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxE hxhE
            rcases hxE with hx0 | hx1 | hx2 <;> rcases hxhE with hxh0 | hxh1 | hxh2
            · exfalso; exact h2r1 (by rw [← hd, (Finset.mem_filter.mp hxh0).2, (Finset.mem_filter.mp hx0).2, sub_self])
            · exfalso; rw [hxh1, (Finset.mem_filter.mp hx0).2] at hd
              exact hne_r1_2r1 (by dsimp only [r₁] at hd ⊢; exact hd)
            · exfalso; rw [hxh2, (Finset.mem_filter.mp hx0).2] at hd
              exact hne_r1_m2r1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination hr2_eq - hd)
            · exfalso; rw [(Finset.mem_filter.mp hxh0).2, hx1] at hd
              exact hne_r1_m2r1 (by dsimp only [r₁] at hd ⊢; linear_combination -hd)
            · exfalso; rw [hxh1, hx1, sub_self] at hd; exact h2r1 hd.symm
            · exfalso; rw [hxh2, hx1] at hd
              exact zmod5_neg_ne_self h2r1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination hd - hr2_eq)
            · exfalso; rw [(Finset.mem_filter.mp hxh0).2, hx2] at hd
              exact hne_r1_2r1 (by dsimp only [r₁, r₂] at hd hr2_eq ⊢; linear_combination hd + hr2_eq)
            · exact hx2
            · exfalso; rw [hxh2, hx2, sub_self] at hd; exact h2r1 hd.symm)
          have hy2_add : y₂ + (y₁ - y₂) = y₁ := by abel
          rw [hy2_add] at hac
          linarith only [hsingle, hac]
        have htot_sub : H0 ∪ (Hr1 ∪ Hmr1) ∪ (H2r1 ∪ Hm2r1) ⊆ Finset.univ.erase (0 : F2) :=
          Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (hcoset_sub r₁ hr1))
            (hcoset_sub (2 * r₁) h2r1)
        have htot := extraG_on_mono g htot_sub
        have hd1 : Disjoint (H0 ∪ (Hr1 ∪ Hmr1)) (H2r1 ∪ Hm2r1) :=
          Finset.disjoint_union_left.mpr ⟨hcoset_disj_H0 (2 * r₁) h2r1, hcoset_disj r₁ (2 * r₁) hne_r1_2r1 hne_r1_m2r1⟩
        rw [extraG_on_union g hd1, extraG_on_union g (hcoset_disj_H0 r₁ hr1)] at htot
        have hopp := alg_e5_subcase2b_opp (S3 := ∑ x ∈ E0, ‖g x‖ ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (norm_nonneg (g y₁)) (norm_nonneg (g y₂)) (hbound y₁) (hbound y₂)
        rw [hsum_split]
        linarith only [htot, hH0_bd, hHr1_bd, hH2r1_bd, hopp]
      · -- Subcase 5.2b-ii: r1 != r2 and r1 + r2 != 0! So EITHER r2 = 2*r1 OR r1 = 2*r2!
        have h2cases : r₂ = 2 * r₁ ∨ r₁ = 2 * r₂ := zmod5_not_eq_not_neg hr1 hr2 hreq hrop
        have hE0_sub : ∀ x ∈ E0, dot ℓ x = c₀ := fun x hx => (Finset.mem_filter.mp hx).2
        have hE0_nz : ∀ x : F2, g x ≠ 0 → dot ℓ x = c₀ → x ∈ E0 := fun x hx hdc =>
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, hdc⟩
        rw [hsum_split]
        rcases h2cases with hr2_2 | hr1_2
        · exact extraG_e5_2b_2s g W hW ℓ c₀ r₁ hr1 E0 y₁ y₂ hE0_sub hE0_nz hE_part
            (by dsimp only [r₁]; ring) (by dsimp only [r₁, r₂] at hr2_2 ⊢; linear_combination hr2_2)
            hH0_bd hbound
        · have h := extraG_e5_2b_2s g W hW ℓ c₀ r₂ hr2 E0 y₂ y₁ hE0_sub hE0_nz
            (by change E = E0 ∪ {y₂, y₁}; rw [hE_part, Finset.pair_comm])
            (by dsimp only [r₂]; ring) (by dsimp only [r₁, r₂] at hr1_2 ⊢; linear_combination hr1_2)
            hH0_bd hbound
          have heq : (∑ x ∈ E0, ‖g x‖ ^ 2) + ‖g y₂‖ ^ 2 + ‖g y₁‖ ^ 2 =
              (∑ x ∈ E0, ‖g x‖ ^ 2) + ‖g y₁‖ ^ 2 + ‖g y₂‖ ^ 2 := by ring
          rw [heq] at h; exact h

/-! ### Part 7c: Bridges from extraG bounds to extraPair ψ u -/

private def Eset (S : Finset F2) (u : F2) : Finset F2 :=
  S.filter fun x => x + u ∈ S

private lemma extraPair_eq_extraG (ψ : F2 → ℂ) (u : F2) :
    extraPair ψ u = extraG_on (fun x => star (ψ (x + u)) * ψ x) (Finset.univ.erase (0 : F2)) := rfl

private lemma support_shift_eq_Eset (ψ : F2 → ℂ) (u : F2) :
    (Finset.univ.filter fun x : F2 => star (ψ (x + u)) * ψ x ≠ 0) =
      Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u := by
  ext x
  simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, mul_eq_zero,
    star_eq_zero, not_or, and_comm]

private lemma sum_norm_sq_shift_eq_autocorr (ψ : F2 → ℂ) (u : F2) :
    ∑ x : F2, ‖star (ψ (x + u)) * ψ x‖ ^ 2 = autocorr ψ u := by
  unfold autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]

private lemma norm_sq_shift_eq (ψ : F2 → ℂ) (u x : F2) :
    ‖star (ψ (x + u)) * ψ x‖ ^ 2 = ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  rw [norm_mul, norm_star, mul_pow]

private lemma extraPair_card_eq1_le (ψ : F2 → ℂ) (u : F2) (W : ℝ) (_hW : 0 ≤ W)
    (hcard : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card = 1)
    (hbound : ∀ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ W) :
    autocorr ψ u ≤ W := by
  rw [← sum_norm_sq_shift_eq_autocorr, sum_norm_sq_eq_support, support_shift_eq_Eset]
  rcases Finset.card_eq_one.mp hcard with ⟨x₀, hx₀⟩
  rw [hx₀, Finset.sum_singleton, norm_sq_shift_eq]
  exact hbound x₀

private lemma extraPair_card_eq2 (ψ : F2 → ℂ) (u : F2) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card = 2)
    (hbound : ∀ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ W) :
    4 * (max 0 (autocorr ψ u - W)) ^ 2 ≤ extraPair ψ u := by
  rw [extraPair_eq_extraG, ← sum_norm_sq_shift_eq_autocorr]
  exact extraG_card_eq2 _ W hW (by rw [support_shift_eq_Eset]; exact hcard)
    (fun x => by rw [norm_sq_shift_eq]; exact hbound x)

private lemma extraPair_card_le3 (ψ : F2 → ℂ) (u : F2) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card ≤ 3)
    (hbound : ∀ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ W) :
    (max 0 (autocorr ψ u - W)) ^ 2 ≤ extraPair ψ u := by
  rw [extraPair_eq_extraG, ← sum_norm_sq_shift_eq_autocorr]
  exact extraG_card_le3 _ W hW (by rw [support_shift_eq_Eset]; exact hcard)
    (fun x => by rw [norm_sq_shift_eq]; exact hbound x)

private lemma extraPair_card_le4 (ψ : F2 → ℂ) (u : F2) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card ≤ 4)
    (hmax3 : MaxLineLe3 (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u))
    (hbound : ∀ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ W) :
    (8 / 9 : ℝ) * (max 0 (autocorr ψ u - W)) ^ 2 ≤ extraPair ψ u := by
  by_cases h3 : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card ≤ 3
  · have h := extraPair_card_le3 ψ u W hW h3 hbound
    have h89 : (8 / 9 : ℝ) * (max 0 (autocorr ψ u - W)) ^ 2 ≤ (max 0 (autocorr ψ u - W)) ^ 2 := by
      nlinarith only [sq_nonneg (max 0 (autocorr ψ u - W))]
    linarith only [h, h89]
  · have h4 : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card = 4 := by omega
    rw [extraPair_eq_extraG, ← sum_norm_sq_shift_eq_autocorr]
    exact extraG_card_eq4 _ W hW (by rw [support_shift_eq_Eset]; exact h4)
      (by rw [support_shift_eq_Eset]; exact hmax3)
      (fun x => by rw [norm_sq_shift_eq]; exact hbound x)

private lemma extraPair_card_le5 (ψ : F2 → ℂ) (u : F2) (W : ℝ) (hW : 0 ≤ W)
    (hcard : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card ≤ 5)
    (hmax3 : MaxLineLe3 (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u))
    (hbound : ∀ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ W) :
    (1 / 2 : ℝ) * (max 0 (autocorr ψ u - W)) ^ 2 ≤ extraPair ψ u := by
  by_cases h4 : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card ≤ 4
  · have h := extraPair_card_le4 ψ u W hW h4 hmax3 hbound
    have h12 : (1 / 2 : ℝ) * (max 0 (autocorr ψ u - W)) ^ 2 ≤ (8 / 9 : ℝ) * (max 0 (autocorr ψ u - W)) ^ 2 := by
      nlinarith only [sq_nonneg (max 0 (autocorr ψ u - W))]
    linarith only [h, h12]
  · have h5 : (Eset (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u).card = 5 := by omega
    rw [extraPair_eq_extraG, ← sum_norm_sq_shift_eq_autocorr]
    exact extraG_card_eq5 _ W hW (by rw [support_shift_eq_Eset]; exact h5)
      (by rw [support_shift_eq_Eset]; exact hmax3)
      (fun x => by rw [norm_sq_shift_eq]; exact hbound x)

/-! ### Part 8: Top-4 weight extraction, distinct-pair edge caps, and avoiding selection -/

private lemma P2_ge_of_subset (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (A : Finset F2) (hAsub : A ⊆ Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    (hAlt : A.card < (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card) :
    (∑ x ∈ A, (‖ψ x‖ ^ 2) ^ 2) +
      (1 - ∑ x ∈ A, ‖ψ x‖ ^ 2) ^ 2 /
        (((Finset.univ.filter fun x : F2 => ψ x ≠ 0).card - A.card : ℕ) : ℝ) ≤ P2 ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  let R := S \ A
  have hS_sum1 : ∑ x ∈ S, ‖ψ x‖ ^ 2 = 1 := by
    have h1 : ∑ x ∈ S, ‖ψ x‖ ^ 2 = ∑ x : F2, ‖ψ x‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have h0 : ψ x = 0 := by by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [h1]; exact hψ
  have hS_sum2 : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ := by
    unfold P2
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have h0 : ψ x = 0 := by by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hdisj : Disjoint A R := Finset.disjoint_sdiff
  have hunion : A ∪ R = S := Finset.union_sdiff_of_subset hAsub
  have hR_card : R.card = S.card - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub]
  have hR_sum1 : ∑ x ∈ R, ‖ψ x‖ ^ 2 = 1 - ∑ x ∈ A, ‖ψ x‖ ^ 2 := by
    have h := Finset.sum_union hdisj (f := fun x => ‖ψ x‖ ^ 2)
    rw [hunion, hS_sum1] at h; linarith only [h]
  have hR_sum2 : P2 ψ = (∑ x ∈ A, (‖ψ x‖ ^ 2) ^ 2) + ∑ x ∈ R, (‖ψ x‖ ^ 2) ^ 2 := by
    rw [← hS_sum2, ← hunion, Finset.sum_union hdisj]
  have hcs : (∑ x ∈ R, ‖ψ x‖ ^ 2) ^ 2 ≤ (R.card : ℝ) * ∑ x ∈ R, (‖ψ x‖ ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hR_sum1, hR_card] at hcs
  have hpos : (0 : ℝ) < ((S.card - A.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hAlt
  have hdiv : (1 - ∑ x ∈ A, ‖ψ x‖ ^ 2) ^ 2 / ((S.card - A.card : ℕ) : ℝ) ≤
      ∑ x ∈ R, (‖ψ x‖ ^ 2) ^ 2 := (div_le_iff₀ hpos).mpr (by linarith only [hcs])
  linarith only [hR_sum2, hdiv]

private lemma exists_top4 (ψ : F2 → ℂ)
    (hge4 : 4 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card) :
    ∃ x₁ x₂ x₃ x₄ : F2,
      x₁ ∈ (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ∧
      x₂ ∈ (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ∧
      x₃ ∈ (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ∧
      x₄ ∈ (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
      (∀ x : F2, ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2) ∧
      (∀ x : F2, x ≠ x₁ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2) ∧
      (∀ x : F2, x ≠ x₁ → x ≠ x₂ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₃‖ ^ 2) ∧
      (∀ x : F2, x ≠ x₁ → x ≠ x₂ → x ≠ x₃ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₄‖ ^ 2) := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hS1 : S.Nonempty := Finset.card_pos.mp (by dsimp only [S]; omega)
  rcases Finset.exists_max_image S (fun x => ‖ψ x‖ ^ 2) hS1 with ⟨x₁, hx₁S, hx₁max⟩
  let S₁ := S.erase x₁
  have hc1 : S₁.card = S.card - 1 := Finset.card_erase_of_mem hx₁S
  have hS2 : S₁.Nonempty := Finset.card_pos.mp (by dsimp only [S] at hc1 ⊢; omega)
  rcases Finset.exists_max_image S₁ (fun x => ‖ψ x‖ ^ 2) hS2 with ⟨x₂, hx₂S1, hx₂max⟩
  have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂S1).1.symm
  have hx₂S : x₂ ∈ S := (Finset.mem_erase.mp hx₂S1).2
  let S₂ := S₁.erase x₂
  have hc2 : S₂.card = S₁.card - 1 := Finset.card_erase_of_mem hx₂S1
  have hS3 : S₂.Nonempty := Finset.card_pos.mp (by dsimp only [S] at hc1 hc2 ⊢; omega)
  rcases Finset.exists_max_image S₂ (fun x => ‖ψ x‖ ^ 2) hS3 with ⟨x₃, hx₃S2, hx₃max⟩
  have h23 : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃S2).1.symm
  have hx₃S1 : x₃ ∈ S₁ := (Finset.mem_erase.mp hx₃S2).2
  have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃S1).1.symm
  have hx₃S : x₃ ∈ S := (Finset.mem_erase.mp hx₃S1).2
  let S₃ := S₂.erase x₃
  have hc3 : S₃.card = S₂.card - 1 := Finset.card_erase_of_mem hx₃S2
  have hS4 : S₃.Nonempty := Finset.card_pos.mp (by dsimp only [S] at hc1 hc2 hc3 ⊢; omega)
  rcases Finset.exists_max_image S₃ (fun x => ‖ψ x‖ ^ 2) hS4 with ⟨x₄, hx₄S3, hx₄max⟩
  have h34 : x₃ ≠ x₄ := (Finset.mem_erase.mp hx₄S3).1.symm
  have hx₄S2 : x₄ ∈ S₂ := (Finset.mem_erase.mp hx₄S3).2
  have h24 : x₂ ≠ x₄ := (Finset.mem_erase.mp hx₄S2).1.symm
  have hx₄S1 : x₄ ∈ S₁ := (Finset.mem_erase.mp hx₄S2).2
  have h14 : x₁ ≠ x₄ := (Finset.mem_erase.mp hx₄S1).1.symm
  have hx₄S : x₄ ∈ S := (Finset.mem_erase.mp hx₄S1).2
  refine ⟨x₁, x₂, x₃, x₄, hx₁S, hx₂S, hx₃S, hx₄S, h12, h13, h14, h23, h24, h34, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : ψ x = 0
    · rw [hx, norm_zero, zero_pow (by decide)]; exact sq_nonneg _
    · exact hx₁max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  · intro x hx1
    by_cases hx : ψ x = 0
    · rw [hx, norm_zero, zero_pow (by decide)]; exact sq_nonneg _
    · exact hx₂max x (Finset.mem_erase.mpr ⟨hx1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
  · intro x hx1 hx2
    by_cases hx : ψ x = 0
    · rw [hx, norm_zero, zero_pow (by decide)]; exact sq_nonneg _
    · exact hx₃max x (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩)
  · intro x hx1 hx2 hx3
    by_cases hx : ψ x = 0
    · rw [hx, norm_zero, zero_pow (by decide)]; exact sq_nonneg _
    · exact hx₄max x (Finset.mem_erase.mpr ⟨hx3, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩⟩⟩)

private lemma not_edge_of_ne_diffRep {u a b x : F2} (hu : u ∈ Half) (hne : u ≠ diffRep a b) :
    ¬ (x = a ∧ x + u = b) ∧ ¬ (x = b ∧ x + u = a) := by
  constructor
  · rintro ⟨rfl, h2⟩
    apply hne
    have hu_eq : u = b - x := by linear_combination h2
    unfold diffRep
    rw [if_pos (by rw [← hu_eq]; exact hu), hu_eq]
  · rintro ⟨rfl, h2⟩
    apply hne
    have hu_eq : u = a - x := by linear_combination h2
    have hneg_not : x - a ∉ Half := by
      intro hmem
      have hne_u : -(x - a) = u := by rw [hu_eq]; abel
      exact Finset.disjoint_left.mp Half_disjoint_neg hu
        (Finset.mem_image.mpr ⟨x - a, hmem, hne_u⟩)
    unfold diffRep
    rw [if_neg hneg_not, hu_eq]

private lemma edge_le_M1M2 {ψ : F2 → ℂ} {x₁ x₂ : F2}
    (h1 : ∀ x : F2, ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2)
    (h2 : ∀ x : F2, x ≠ x₁ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2)
    {u : F2} (hu : u ∈ Half) (x : F2) :
    ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 * ‖ψ x₂‖ ^ 2 := by
  have hne : x + u ≠ x := fun h => Half_ne_zero u hu (by linear_combination h)
  by_cases hx : x = x₁
  · have hxu : x + u ≠ x₁ := by rw [← hx]; exact hne
    have ha := h2 (x + u) hxu
    have hb := h1 x
    nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖)]
  · have ha := h1 (x + u)
    have hb := h2 x hx
    nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖)]

private lemma edge_le_M1M3 {ψ : F2 → ℂ} {x₁ x₂ x₃ : F2}
    (h1 : ∀ x : F2, ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2)
    (h2 : ∀ x : F2, x ≠ x₁ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2)
    (h3 : ∀ x : F2, x ≠ x₁ → x ≠ x₂ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₃‖ ^ 2)
    {u : F2} (hu : u ∈ Half) (hne12 : u ≠ diffRep x₁ x₂) (x : F2) :
    ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 * ‖ψ x₃‖ ^ 2 := by
  have hne : x + u ≠ x := fun h => Half_ne_zero u hu (by linear_combination h)
  have hno := not_edge_of_ne_diffRep hu hne12 (x := x)
  have hM21 : ‖ψ x₂‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 := h1 x₂
  by_cases hx1 : x = x₁
  · have hxu1 : x + u ≠ x₁ := by rw [← hx1]; exact hne
    have hxu2 : x + u ≠ x₂ := fun h => hno.1 ⟨hx1, h⟩
    have ha := h3 (x + u) hxu1 hxu2
    have hb := h1 x
    nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₃‖)]
  · by_cases hxu1 : x + u = x₁
    · have hx2 : x ≠ x₂ := fun h => hno.2 ⟨h, hxu1⟩
      have ha := h1 (x + u)
      have hb := h3 x hx1 hx2
      nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₃‖)]
    · by_cases hx2 : x = x₂
      · have hxu2 : x + u ≠ x₂ := by rw [← hx2]; exact hne
        have ha := h3 (x + u) hxu1 hxu2
        have hb := h2 x hx1
        nlinarith only [ha, hb, hM21, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₃‖)]
      · have ha := h2 (x + u) hxu1
        have hb := h3 x hx1 hx2
        nlinarith only [ha, hb, hM21, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₃‖)]

private lemma edge_le_max {ψ : F2 → ℂ} {x₁ x₂ x₃ x₄ : F2}
    (h1 : ∀ x : F2, ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2)
    (h2 : ∀ x : F2, x ≠ x₁ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2)
    (h3 : ∀ x : F2, x ≠ x₁ → x ≠ x₂ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₃‖ ^ 2)
    (h4 : ∀ x : F2, x ≠ x₁ → x ≠ x₂ → x ≠ x₃ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₄‖ ^ 2)
    {u : F2} (hu : u ∈ Half) (hne12 : u ≠ diffRep x₁ x₂) (hne13 : u ≠ diffRep x₁ x₃) (x : F2) :
    ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ max (‖ψ x₂‖ ^ 2 * ‖ψ x₃‖ ^ 2) (‖ψ x₁‖ ^ 2 * ‖ψ x₄‖ ^ 2) := by
  have hne : x + u ≠ x := fun h => Half_ne_zero u hu (by linear_combination h)
  have hno12 := not_edge_of_ne_diffRep hu hne12 (x := x)
  have hno13 := not_edge_of_ne_diffRep hu hne13 (x := x)
  by_cases hx1 : x = x₁
  · have ha := h4 (x + u) (by rw [← hx1]; exact hne) (fun h => hno12.1 ⟨hx1, h⟩) (fun h => hno13.1 ⟨hx1, h⟩)
    have hb := h1 x
    have hle : ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 * ‖ψ x₄‖ ^ 2 := by
      nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₄‖)]
    exact le_trans hle (le_max_right _ _)
  · by_cases hxu1 : x + u = x₁
    · have ha := h1 (x + u)
      have hb := h4 x hx1 (fun h => hno12.2 ⟨h, hxu1⟩) (fun h => hno13.2 ⟨h, hxu1⟩)
      have hle : ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 * ‖ψ x₄‖ ^ 2 := by
        nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₄‖)]
      exact le_trans hle (le_max_right _ _)
    · by_cases hx2 : x = x₂
      · have ha := h3 (x + u) hxu1 (by rw [← hx2]; exact hne)
        have hb := h2 x hx1
        have hle : ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2 * ‖ψ x₃‖ ^ 2 := by
          nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₃‖)]
        exact le_trans hle (le_max_left _ _)
      · have ha := h2 (x + u) hxu1
        have hb := h3 x hx1 hx2
        have hle : ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2 * ‖ψ x₃‖ ^ 2 := by
          nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₃‖)]
        exact le_trans hle (le_max_left _ _)

private lemma edge_le_M1M4 {ψ : F2 → ℂ} {x₁ x₂ x₃ x₄ : F2}
    (h1 : ∀ x : F2, ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2)
    (h2 : ∀ x : F2, x ≠ x₁ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₂‖ ^ 2)
    (h3 : ∀ x : F2, x ≠ x₁ → x ≠ x₂ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₃‖ ^ 2)
    (h4 : ∀ x : F2, x ≠ x₁ → x ≠ x₂ → x ≠ x₃ → ‖ψ x‖ ^ 2 ≤ ‖ψ x₄‖ ^ 2)
    {u : F2} (hu : u ∈ Half)
    (hne12 : u ≠ diffRep x₁ x₂) (hne13 : u ≠ diffRep x₁ x₃) (hne23 : u ≠ diffRep x₂ x₃) (x : F2) :
    ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 * ‖ψ x₄‖ ^ 2 := by
  have hne : x + u ≠ x := fun h => Half_ne_zero u hu (by linear_combination h)
  have hno12 := not_edge_of_ne_diffRep hu hne12 (x := x)
  have hno13 := not_edge_of_ne_diffRep hu hne13 (x := x)
  have hno23 := not_edge_of_ne_diffRep hu hne23 (x := x)
  have hM21 : ‖ψ x₂‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 := h1 x₂
  have hM31 : ‖ψ x₃‖ ^ 2 ≤ ‖ψ x₁‖ ^ 2 := h1 x₃
  by_cases hx1 : x = x₁
  · have ha := h4 (x + u) (by rw [← hx1]; exact hne) (fun h => hno12.1 ⟨hx1, h⟩) (fun h => hno13.1 ⟨hx1, h⟩)
    have hb := h1 x
    nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₄‖)]
  · by_cases hxu1 : x + u = x₁
    · have ha := h1 (x + u)
      have hb := h4 x hx1 (fun h => hno12.2 ⟨h, hxu1⟩) (fun h => hno13.2 ⟨h, hxu1⟩)
      nlinarith only [ha, hb, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₄‖)]
    · by_cases hx2 : x = x₂
      · have ha := h4 (x + u) hxu1 (by rw [← hx2]; exact hne) (fun h => hno23.1 ⟨hx2, h⟩)
        have hb := h2 x hx1
        nlinarith only [ha, hb, hM21, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₄‖)]
      · by_cases hxu2 : x + u = x₂
        · have ha := h2 (x + u) hxu1
          have hb := h4 x hx1 hx2 (fun h => hno23.2 ⟨h, hxu2⟩)
          nlinarith only [ha, hb, hM21, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₂‖), sq_nonneg (‖ψ x₄‖)]
        · by_cases hx3 : x = x₃
          · have ha := h4 (x + u) hxu1 hxu2 (by rw [← hx3]; exact hne)
            have hb := h3 x hx1 hx2
            nlinarith only [ha, hb, hM31, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₃‖), sq_nonneg (‖ψ x₄‖)]
          · have ha := h3 (x + u) hxu1 hxu2
            have hb := h4 x hx1 hx2 hx3
            nlinarith only [ha, hb, hM31, sq_nonneg (‖ψ x‖), sq_nonneg (‖ψ (x + u)‖), sq_nonneg (‖ψ x₁‖), sq_nonneg (‖ψ x₃‖), sq_nonneg (‖ψ x₄‖)]

private lemma pick_avoid (T : Finset F2) (b : F2) (hT : T.Nonempty) :
    ∃ u ∈ T, ∀ v ∈ T.erase u, v ≠ b := by
  by_cases hb : b ∈ T
  · exact ⟨b, hb, fun v hv => (Finset.mem_erase.mp hv).1⟩
  · rcases hT with ⟨u, hu⟩
    exact ⟨u, hu, fun v hv hvb => hb (hvb ▸ (Finset.mem_erase.mp hv).2)⟩

/-! ### Part 9: Eset counting and complete closure of |supp| = 10 -/

private lemma card_Eset_neg (S : Finset F2) (u : F2) : (Eset S (-u)).card = (Eset S u).card := by
  refine Finset.card_bij (fun x _ => x + -u) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx'.2, ?_⟩
    have : x + -u + u = x := by abel
    rw [this]; exact hx'.1
  · intro a _ b _ hab; linear_combination hab
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨y + u, Finset.mem_filter.mpr ⟨hy'.2, ?_⟩, by abel⟩
    have : y + u + -u = y := by abel
    rw [this]; exact hy'.1

private lemma maxLineLe3_Eset_neg (S : Finset F2) (u : F2) :
    MaxLineLe3 (Eset S (-u)) ↔ MaxLineLe3 (Eset S u) := by
  have hstep : ∀ v : F2, MaxLineLe3 (Eset S v) → MaxLineLe3 (Eset S (-v)) := by
    intro v hv ℓ hℓ c
    have hbij : ((Eset S (-v)).filter fun x => dot ℓ x = c).card =
        ((Eset S v).filter fun x => dot ℓ x = c - dot ℓ v).card := by
      refine Finset.card_bij (fun x _ => x + -v) ?_ ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxE := Finset.mem_filter.mp hx'.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxE.2, by rw [show x + -v + v = x by abel]; exact hxE.1⟩, ?_⟩
        rw [dot_add, dot_neg, hx'.2]; ring
      · intro a _ b _ hab; linear_combination hab
      · intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hyE := Finset.mem_filter.mp hy'.1
        refine ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyE.2, by rw [show y + v + -v = y by abel]; exact hyE.1⟩, ?_⟩, by abel⟩
        rw [dot_add, hy'.2]; ring
    rw [hbij]
    exact hv ℓ hℓ (c - dot ℓ v)
  exact ⟨fun h => by simpa [neg_neg] using hstep (-u) h, hstep u⟩

private lemma two_mul_sum_Eset_Half (S : Finset F2) :
    2 * ∑ u ∈ Half, (Eset S u).card = S.card * (S.card - 1) := by
  rw [← sum_erase_zero_even_nat (card_Eset_neg S)]
  have h1 : ∑ u ∈ Finset.univ.erase (0 : F2), (Eset S u).card =
      ((Finset.univ.erase (0 : F2)).sigma fun u => Eset S u).card :=
    (Finset.card_sigma _ _).symm
  rw [h1]
  have h2 : ((Finset.univ.erase (0 : F2)).sigma fun u => Eset S u).card = S.offDiag.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.2 + p.1)) ?_ ?_ ?_
    · intro ⟨u, x⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hu0 := (Finset.mem_erase.mp hp'.1).1
      have hx' := Finset.mem_filter.mp hp'.2
      refine Finset.mem_offDiag.mpr ⟨hx'.1, hx'.2, fun heq => hu0 (by linear_combination -heq)⟩
    · intro ⟨u₁, x₁⟩ _ ⟨u₂, x₂⟩ _ heq
      have h1' : x₁ = x₂ := congrArg Prod.fst heq
      have h2' : x₁ + u₁ = x₂ + u₂ := congrArg Prod.snd heq
      subst h1'
      have hu : u₁ = u₂ := by linear_combination h2'
      subst hu; rfl
    · intro ⟨x, y⟩ hxy
      have hxy' := Finset.mem_offDiag.mp hxy
      refine ⟨⟨y - x, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy'.2.2), Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hxy'.1, by rw [add_sub_cancel]; exact hxy'.2.1⟩⟩, ?_⟩
      simp [add_sub_cancel]
  rw [h2, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma purity_ge_Q (ψ : F2 → ℂ) : Q ψ ≤ purity ψ := by
  have h := purity_ge_Q_add_extra_subset ψ ∅ (Finset.empty_subset Half)
  simpa using h

private lemma solve_k10 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 10)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hS10 : S.card = 10 := hcard
  have hsum45 : ∑ u ∈ Half, (Eset S u).card = 45 := by
    have h := two_mul_sum_Eset_Half S
    rw [hS10] at h; omega
  have hpos_E : ∀ u ∈ Half, 1 ≤ (Eset S u).card := by
    intro u hu
    rcases hDiff u (Half_ne_zero u hu) with ⟨x, hxu, hx⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩⟩
  rcases exists_top4 ψ (by omega) with
    ⟨x₁, x₂, x₃, x₄, hx₁S, hx₂S, hx₃S, _, h12, h13, _, h23, _, _, hmax1, hmax2, hmax3, _⟩
  let M1 := ‖ψ x₁‖ ^ 2
  let M2 := ‖ψ x₂‖ ^ 2
  let M3 := ‖ψ x₃‖ ^ 2
  have hP2_top2 : M1 ^ 2 + M2 ^ 2 + (1 - M1 - M2) ^ 2 / 8 ≤ P2 ψ := by
    have h := P2_ge_of_subset ψ hψ {x₁, x₂} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair h12]; omega)
    rw [Finset.sum_pair h12, Finset.sum_pair h12, Finset.card_pair h12, hcard] at h
    norm_num at h ⊢; linarith only [h]
  have hP2_top3 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 7 ≤ P2 ψ := by
    have h1n : x₁ ∉ ({x₂, x₃} : Finset F2) := by simp [h12, h13]
    have h := P2_ge_of_subset ψ hψ {x₁, x₂, x₃} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by rw [Finset.card_insert_of_notMem h1n, Finset.card_pair h23]; omega)
    rw [Finset.sum_insert h1n, Finset.sum_pair h23, Finset.sum_insert h1n, Finset.sum_pair h23,
        Finset.card_insert_of_notMem h1n, Finset.card_pair h23, hcard] at h
    norm_num at h ⊢; linarith only [h]
  -- Case 1: exists u1 in Half with |E_u1| = 1
  by_cases h1 : ∃ u₁ ∈ Half, (Eset S u₁).card = 1
  · rcases h1 with ⟨u₁, hu₁, hc1⟩
    have hA1 : autocorr ψ u₁ ≤ M1 * M2 :=
      extraPair_card_eq1_le ψ u₁ (M1 * M2) (by positivity) hc1 (edge_le_M1M2 hmax1 hmax2 hu₁)
    have hQ := Q_ge_of_subset_Half ψ hψ {u₁} (Finset.singleton_subset_iff.mpr hu₁) (by simp)
    rw [Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton] at hQ
    norm_num at hQ
    have hcl := close_k10_singleton hP2_top2 hA1
    have hpQ := purity_ge_Q ψ
    linarith only [hpQ, hQ, hcl]
  -- Case 2: exists u1 in Half with |E_u1| = 2
  by_cases h2 : ∃ u₁ ∈ Half, (Eset S u₁).card = 2
  · rcases h2 with ⟨u₁, hu₁, hc2⟩
    have hrem_sum : ∑ u ∈ Half.erase u₁, (Eset S u).card = 43 := by
      have hsp := Finset.add_sum_erase Half (fun u => (Eset S u).card) hu₁
      omega
    have hex_u2 : ∃ u₂ ∈ Half.erase u₁, (Eset S u₂).card ≤ 3 := by
      by_contra hall; push Not at hall
      have hge4 : ∑ u ∈ Half.erase u₁, 4 ≤ ∑ u ∈ Half.erase u₁, (Eset S u).card :=
        Finset.sum_le_sum fun u hu => hall u hu
      rw [Finset.sum_const, Finset.card_erase_of_mem hu₁, Half_card] at hge4
      simp only [smul_eq_mul] at hge4; omega
    rcases hex_u2 with ⟨u₂, hu₂_e, hcu2⟩
    have hne12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu₂_e).1.symm
    have hu₂ : u₂ ∈ Half := (Finset.mem_erase.mp hu₂_e).2
    have hsub12 : ({u₁, u₂} : Finset F2) ⊆ Half := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hQ := Q_ge_of_subset_Half ψ hψ {u₁, u₂} hsub12 (by rw [Finset.card_pair hne12]; omega)
    rw [Finset.sum_pair hne12, Finset.sum_pair hne12, Finset.card_pair hne12] at hQ
    norm_num at hQ
    have hp := purity_ge_Q_add_extra_subset ψ {u₁, u₂} hsub12
    rw [Finset.sum_pair hne12] at hp
    by_cases hrep : u₁ = diffRep x₁ x₂
    · have hu2_ne : u₂ ≠ diffRep x₁ x₂ := fun h => hne12 (hrep.trans h.symm)
      have he1 := extraPair_card_eq2 ψ u₁ (M1 * M2) (by positivity) hc2 (edge_le_M1M2 hmax1 hmax2 hu₁)
      have he2 := extraPair_card_le3 ψ u₂ (M1 * M3) (by positivity) hcu2 (edge_le_M1M3 hmax1 hmax2 hmax3 hu₂ hu2_ne)
      have hcl := close_k10_2pairs_a (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂) hP2_top3
      linarith only [hp, hQ, he1, he2, hcl]
    · have he1 := extraPair_card_eq2 ψ u₁ (M1 * M3) (by positivity) hc2 (edge_le_M1M3 hmax1 hmax2 hmax3 hu₁ hrep)
      have he2 := extraPair_card_le3 ψ u₂ (M1 * M2) (by positivity) hcu2 (edge_le_M1M2 hmax1 hmax2 hu₂)
      have hcl := close_k10_2pairs_b (A1 := autocorr ψ u₂) (A2 := autocorr ψ u₁) hP2_top3
      have hcomm1 : autocorr ψ u₂ ^ 2 + autocorr ψ u₁ ^ 2 = autocorr ψ u₁ ^ 2 + autocorr ψ u₂ ^ 2 := by ring
      have hcomm2 : autocorr ψ u₂ + autocorr ψ u₁ = autocorr ψ u₁ + autocorr ψ u₂ := by ring
      rw [hcomm1, hcomm2] at hcl
      linarith only [hp, hQ, he1, he2, hcl]
  -- Case 3: every u in Half has |E_u| >= 3, so at least 3 have |E_u| = 3!
  push Not at h1 h2
  have hge3 : ∀ u ∈ Half, 3 ≤ (Eset S u).card := fun u hu => by
    have hp := hpos_E u hu; have hn1 := h1 u hu; have hn2 := h2 u hu; omega
  let T3 := Half.filter fun u => (Eset S u).card = 3
  have hT3_ge : 3 ≤ T3.card := by
    by_contra hlt
    have hsplit : ∑ u ∈ Half, (Eset S u).card =
        (∑ u ∈ T3, (Eset S u).card) + ∑ u ∈ Half \ T3, (Eset S u).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hsum_T3 : ∑ u ∈ T3, (Eset S u).card = 3 * T3.card := by
      have h : ∑ u ∈ T3, (Eset S u).card = ∑ _u ∈ T3, 3 :=
        Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      rw [h, Finset.sum_const, smul_eq_mul]; ring
    have hsum_rem : 4 * (Half \ T3).card ≤ ∑ u ∈ Half \ T3, (Eset S u).card := by
      have h : ∑ u ∈ Half \ T3, 4 ≤ ∑ u ∈ Half \ T3, (Eset S u).card := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' := Finset.mem_sdiff.mp hu
        have h3 := hge3 u hu'.1
        have hne3 : (Eset S u).card ≠ 3 := fun hc => hu'.2 (Finset.mem_filter.mpr ⟨hu'.1, hc⟩)
        omega
      rw [Finset.sum_const, smul_eq_mul] at h; linarith only [h]
    have hcard_rem : (Half \ T3).card = 12 - T3.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Half_card]
    have hT3_le12 : T3.card ≤ 12 := by
      have := Finset.card_le_card (Finset.filter_subset (fun u => (Eset S u).card = 3) Half)
      rw [Half_card] at this; exact this
    omega
  rcases Finset.exists_subset_card_eq hT3_ge with ⟨T, hTsub, hTcard⟩
  rcases pick_avoid T (diffRep x₁ x₂) (Finset.card_pos.mp (by omega)) with ⟨u₁, hu₁T, hu1_av⟩
  have hT1_card : (T.erase u₁).card = 2 := by rw [Finset.card_erase_of_mem hu₁T, hTcard]
  rcases Finset.card_eq_two.mp hT1_card with ⟨u₂, u₃, hne23, hT1_eq⟩
  have hu2_e : u₂ ∈ T.erase u₁ := by rw [hT1_eq]; simp
  have hu3_e : u₃ ∈ T.erase u₁ := by rw [hT1_eq]; simp
  have hne12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu2_e).1.symm
  have hne13 : u₁ ≠ u₃ := (Finset.mem_erase.mp hu3_e).1.symm
  have hTeq : T = {u₁, u₂, u₃} := by rw [← Finset.insert_erase hu₁T, hT1_eq]
  have hu₁ : u₁ ∈ Half := (Finset.mem_filter.mp (hTsub hu₁T)).1
  have hu₂ : u₂ ∈ Half := (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu2_e).2)).1
  have hu₃ : u₃ ∈ Half := (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu3_e).2)).1
  have hcu1 : (Eset S u₁).card ≤ 3 := le_of_eq (Finset.mem_filter.mp (hTsub hu₁T)).2
  have hcu2 : (Eset S u₂).card ≤ 3 := le_of_eq (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu2_e).2)).2
  have hcu3 : (Eset S u₃).card ≤ 3 := le_of_eq (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu3_e).2)).2
  have hTsubH : T ⊆ Half := fun u hu => (Finset.mem_filter.mp (hTsub hu)).1
  have hQ := Q_ge_of_subset_Half ψ hψ T hTsubH (by omega)
  have hp := purity_ge_Q_add_extra_subset ψ T hTsubH
  have h1n : u₁ ∉ ({u₂, u₃} : Finset F2) := by simp [hne12, hne13]
  rw [hTcard, hTeq, Finset.sum_insert h1n, Finset.sum_pair hne23,
      Finset.sum_insert h1n, Finset.sum_pair hne23] at hQ
  rw [hTeq, Finset.sum_insert h1n, Finset.sum_pair hne23] at hp
  norm_num at hQ
  have he1 := extraPair_card_le3 ψ u₁ (M1 * M2) (by positivity) hcu1 (edge_le_M1M2 hmax1 hmax2 hu₁)
  have he2 := extraPair_card_le3 ψ u₂ (M1 * M3) (by positivity) hcu2
    (edge_le_M1M3 hmax1 hmax2 hmax3 hu₂ (hu1_av u₂ hu2_e))
  have he3 := extraPair_card_le3 ψ u₃ (M1 * M3) (by positivity) hcu3
    (edge_le_M1M3 hmax1 hmax2 hmax3 hu₃ (hu1_av u₃ hu3_e))
  have hcl := close_k10_3pairs (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂) (A3 := autocorr ψ u₃) hP2_top3
  linarith only [hp, hQ, he1, he2, he3, hcl]

/-! ### Part 10: Combinatorics of |supp| = 11 and complete closure of H2 -/

private lemma card_dot_coset (ℓ : F2) (hℓ : ℓ ≠ 0) (c : ZMod 5) :
    (Finset.univ.filter fun u : F2 => dot ℓ u = c).card = 5 := by
  have hex : ∃ x₀ : F2, dot ℓ x₀ = c := by
    have hne : ℓ 0 ≠ 0 ∨ ℓ 1 ≠ 0 := by
      by_contra h; push Not at h; apply hℓ; funext i; fin_cases i <;> [exact h.1; exact h.2]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases hne with h0 | h1
    · refine ⟨pair (c * (ℓ 0)⁻¹) 0, ?_⟩
      simp only [dot, pair, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, add_zero]
      calc ℓ 0 * (c * (ℓ 0)⁻¹) = c * ((ℓ 0)⁻¹ * ℓ 0) := by ring
        _ = c * 1 := by rw [inv_mul_cancel₀ h0]
        _ = c := mul_one c
    · refine ⟨pair 0 (c * (ℓ 1)⁻¹), ?_⟩
      simp only [dot, pair, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, zero_add]
      calc ℓ 1 * (c * (ℓ 1)⁻¹) = c * ((ℓ 1)⁻¹ * ℓ 1) := by ring
        _ = c * 1 := by rw [inv_mul_cancel₀ h1]
        _ = c := mul_one c
  rcases hex with ⟨x₀, hx₀⟩
  trans (Finset.univ.filter fun u : F2 => dot ℓ u = 0).card
  · refine Finset.card_bij (fun u _ => u - x₀) ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [dot_sub_eq, (Finset.mem_filter.mp hu).2, hx₀, sub_self]
    · intro a _ b _ hab; linear_combination hab
    · intro w hw
      refine ⟨w + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
      rw [dot_add, (Finset.mem_filter.mp hw).2, hx₀, zero_add]
  · exact card_line_ker ℓ hℓ

private lemma card_coset_le_five (S : Finset F2) (ℓ : F2) (hℓ : ℓ ≠ 0) (c : ZMod 5) :
    (S.filter fun x => dot ℓ x = c).card ≤ 5 := by
  calc (S.filter fun x => dot ℓ x = c).card
      ≤ (Finset.univ.filter fun x : F2 => dot ℓ x = c).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = 5 := card_dot_coset ℓ hℓ c

private lemma sum_coset_cards (S : Finset F2) (ℓ : F2) :
    ∑ c : ZMod 5, (S.filter fun x => dot ℓ x = c).card = S.card := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (ZMod 5)))
    (t := fun c => S.filter fun x => dot ℓ x = c) (by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x ha hb
      exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  calc ∑ c : ZMod 5, (S.filter fun x => dot ℓ x = c).card
      = ((Finset.univ : Finset (ZMod 5)).biUnion fun c => S.filter fun x => dot ℓ x = c).card := h.symm
    _ = S.card := by
        congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨dot ℓ x, hx, rfl⟩⟩

private lemma sum_zmod5_nat (f : ZMod 5 → ℕ) :
    ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  omega

private lemma zmod5_mul2_eq_2 {t : ZMod 5} (h : t * 2 = 2) : t = 1 := by
  revert t h; decide

private lemma zmod5_mul2_eq_1 {t : ZMod 5} (h : t * 2 = 1) : t = 3 := by
  revert t h; decide

private lemma zmod5_ne_zero_cases {t : ZMod 5} (ht : t ≠ 0) :
    t = 1 ∨ t = 4 ∨ t = 2 ∨ t = 3 := by
  revert t ht; decide

private lemma maxLineLe3_of_cosets (E : Finset F2) (ℓ : F2) (hℓ : ℓ ≠ 0)
    (hcap : ∀ c : ZMod 5, (E.filter fun x => dot ℓ x = c).card ≤ 3)
    (hocc : (Finset.univ.filter fun c : ZMod 5 => (E.filter fun x => dot ℓ x = c).Nonempty).card ≤ 3) :
    MaxLineLe3 E := by
  intro m hm d
  by_cases hpar : dot (perp ℓ) m = 0
  · rcases (dot_perp_eq_zero_iff hℓ).mp hpar with ⟨t, rfl⟩
    have ht0 : t ≠ 0 := by intro h0; subst h0; rw [zero_smul] at hm; exact hm rfl
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have heq : (E.filter fun x => dot (t • ℓ) x = d) = (E.filter fun x => dot ℓ x = t⁻¹ * d) := by
      ext x; simp only [Finset.mem_filter, dot_smul_left]
      constructor
      · rintro ⟨hx, hd⟩; refine ⟨hx, ?_⟩
        calc dot ℓ x = t⁻¹ * (t * dot ℓ x) := by rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
          _ = t⁻¹ * d := by rw [hd]
      · rintro ⟨hx, hd⟩; refine ⟨hx, ?_⟩
        rw [hd, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    rw [heq]; exact hcap (t⁻¹ * d)
  · -- Transversal line: dot ℓ is injective on E ∩ {dot m = d}!
    let C := Finset.univ.filter fun c : ZMod 5 => (E.filter fun x => dot ℓ x = c).Nonempty
    have hle : (E.filter fun x => dot m x = d).card ≤ C.card := by
      refine Finset.card_le_card_of_injOn (dot ℓ) ?_ ?_
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, Finset.mem_filter.mpr ⟨hx'.1, rfl⟩⟩⟩
      · intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hd_l : dot ℓ (x - y) = 0 := by rw [dot_sub_eq, hxy, sub_self]
        have hd_m : dot m (x - y) = 0 := by rw [dot_sub_eq, hx'.2, hy'.2, sub_self]
        have hpp : perp (perp ℓ) = -ℓ := by funext i; fin_cases i <;> simp [perp, pair]
        have hdp : dot (perp (perp ℓ)) (x - y) = 0 := by rw [hpp, dot_comm_F2, dot_neg, dot_comm_F2, hd_l, neg_zero]
        rcases (dot_perp_eq_zero_iff (perp_ne_zero hℓ)).mp hdp with ⟨t, ht⟩
        rw [ht, dot_smul, dot_comm_F2] at hd_m
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        have ht0 : t = 0 := (mul_eq_zero.mp hd_m).resolve_right hpar
        rw [ht0, zero_smul] at ht
        linear_combination ht
    exact le_trans hle hocc

private lemma card_coset_Eset_le (S : Finset F2) (ℓ u : F2) (r : ZMod 5) :
    ((Eset S u).filter fun x => dot ℓ x = r).card ≤
      min (S.filter fun x => dot ℓ x = r).card (S.filter fun x => dot ℓ x = r + dot ℓ u).card := by
  refine le_min ?_ ?_
  · refine Finset.card_le_card fun x hx => ?_
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).1, hx'.2⟩
  · refine Finset.card_le_card_of_injOn (fun x => x + u) ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxE := Finset.mem_filter.mp hx'.1
      exact Finset.mem_filter.mpr ⟨hxE.2, by rw [dot_add, hx'.2]⟩
    · intro a _ b _ hab; linear_combination hab

private lemma card_Eset_coset_proj_Half (S : Finset F2) (ℓ : F2) {d : ZMod 5} (hd : d ≠ 0)
    (T : Finset F2) (hT : ∀ u ∈ T, dot ℓ u = d) :
    let proj : F2 → F2 := fun u => if u ∈ Half then u else -u
    (T.image proj).card = T.card ∧
    (∀ v ∈ T.image proj, v ∈ Half ∧ (dot ℓ v = d ∨ dot ℓ v = -d)) ∧
    (∀ u ∈ T, (Eset S (proj u)).card = (Eset S u).card ∧ (MaxLineLe3 (Eset S (proj u)) ↔ MaxLineLe3 (Eset S u))) := by
  intro proj
  have hinj : ∀ a ∈ T, ∀ b ∈ T, proj a = proj b → a = b := by
    intro a ha b hb heq
    have hda := hT a ha; have hdb := hT b hb
    dsimp only [proj] at heq
    split_ifs at heq with h1 h2
    · exact heq
    · exfalso; have h := congrArg (dot ℓ) heq; rw [dot_neg, hda, hdb] at h
      exact zmod5_neg_ne_self hd h.symm
    · exfalso; have h := congrArg (dot ℓ) heq; rw [dot_neg, hda, hdb] at h
      exact zmod5_neg_ne_self hd h
    · exact neg_inj.mp heq
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := by intro h0; subst h0; exact hd (by simpa [dot_zero_right] using (hT 0 hu).symm)
    dsimp only [proj]
    split_ifs with hH
    · exact ⟨hH, Or.inl (hT u hu)⟩
    · exact ⟨(mem_Half_or_neg hu0).resolve_left hH, Or.inr (by rw [dot_neg, hT u hu])⟩
  · intro u _
    dsimp only [proj]
    split_ifs
    · exact ⟨rfl, Iff.rfl⟩
    · exact ⟨card_Eset_neg S u, maxLineLe3_Eset_neg S u⟩

open Classical in
private lemma k11_profile_G4_of_cosets (S : Finset F2) (ℓ : F2) (hℓ : ℓ ≠ 0) (b : ZMod 5)
    (hcap : ∀ u : F2, dot ℓ u = 2 → ∀ i : ZMod 5, ((Eset S u).filter fun x => dot ℓ x = b + i).card ≤ 2)
    (hsum : ∀ u : F2, dot ℓ u = 2 → (Eset S u).card ≤ 4)
    (hocc : ∀ u : F2, dot ℓ u = 2 →
      (Finset.univ.filter fun c : ZMod 5 => ((Eset S u).filter fun x => dot ℓ x = c).Nonempty).card ≤ 3) :
    4 ≤ (Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)).card := by
  let L2 := Finset.univ.filter fun u : F2 => dot ℓ u = 2
  have hL2_card : L2.card = 5 := card_dot_coset ℓ hℓ 2
  have hproj := card_Eset_coset_proj_Half S ℓ (by decide : (2 : ZMod 5) ≠ 0) L2
    (fun u hu => (Finset.mem_filter.mp hu).2)
  have hsub : L2.image (fun u => if u ∈ Half then u else -u) ⊆
      Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hdu : dot ℓ u = 2 := (Finset.mem_filter.mp hu).2
    have hvH : (if u ∈ Half then u else -u) ∈ Half := (hproj.2.1 _ (Finset.mem_image_of_mem _ hu)).1
    have ⟨hce, hme⟩ := hproj.2.2 u hu
    refine Finset.mem_filter.mpr ⟨hvH, ?_, ?_⟩
    · rw [hce]; exact hsum u hdu
    · rw [hme]
      refine maxLineLe3_of_cosets (Eset S u) ℓ hℓ ?_ (hocc u hdu)
      intro c
      have hc : c = b + (c - b) := by ring
      rw [hc]; exact le_trans (hcap u hdu (c - b)) (by decide)
  have hle := Finset.card_le_card hsub
  rw [hproj.1, hL2_card] at hle; omega

open Classical in
private lemma k11_subcase4A_norm (S : Finset F2) (ℓ : F2) (b : ZMod 5) (hℓ : ℓ ≠ 0)
    (c : ZMod 5 → ℕ) (hc : ∀ i : ZMod 5, (S.filter fun x => dot ℓ x = b + i).card = c i)
    (hprof :
      ((c 0 = 5 ∧ c 1 = 4 ∧ ((c 2 = 1 ∧ c 3 = 1 ∧ c 4 = 0) ∨ (c 2 = 1 ∧ c 3 = 0 ∧ c 4 = 1) ∨ (c 2 = 0 ∧ c 3 = 1 ∧ c 4 = 1))) ∨
       (c 0 = 4 ∧ c 1 = 4 ∧ ((c 2 = 2 ∧ c 3 = 1 ∧ c 4 = 0) ∨ (c 2 = 2 ∧ c 3 = 0 ∧ c 4 = 1))) ∨
       (c 0 = 4 ∧ c 1 = 4 ∧ c 2 = 1 ∧ c 3 = 1 ∧ c 4 = 1) ∨
       (c 0 = 4 ∧ c 1 = 4 ∧ c 2 = 1 ∧ c 3 = 2 ∧ c 4 = 0))) :
    4 ≤ (Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)).card ∨
    7 ≤ ((Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)) ∪
          (Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u))).card := by
    let G4 := Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)
    let G5 := Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u)
    change 4 ≤ G4.card ∨ 7 ≤ (G4 ∪ G5).card
    have hE_sum : ∀ u : F2, (Eset S u).card = ∑ i : ZMod 5, ((Eset S u).filter fun x => dot ℓ x = b + i).card := by
      intro u
      rw [← sum_coset_cards (Eset S u) ℓ]
      exact (Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)).symm
    have hE_le : ∀ u : F2, ∀ i : ZMod 5,
        ((Eset S u).filter fun x => dot ℓ x = b + i).card ≤ min (c i) (c (i + dot ℓ u)) := by
      intro u i
      have h := card_coset_Eset_le S ℓ u (b + i)
      rw [add_assoc] at h
      rw [← hc i, ← hc (i + dot ℓ u)]
      exact h
    have hocc_from_2zero : ∀ (u : F2) (j₁ j₂ : ZMod 5), j₁ ≠ j₂ →
        ((Eset S u).filter fun x => dot ℓ x = b + j₁).card = 0 →
        ((Eset S u).filter fun x => dot ℓ x = b + j₂).card = 0 →
        (Finset.univ.filter fun r : ZMod 5 => ((Eset S u).filter fun x => dot ℓ x = r).Nonempty).card ≤ 3 := by
      intro u j₁ j₂ hj12 hz1 hz2
      have hsub : (Finset.univ.filter fun r : ZMod 5 => ((Eset S u).filter fun x => dot ℓ x = r).Nonempty) ⊆
          (Finset.univ : Finset (ZMod 5)) \ {b + j₁, b + j₂} := by
        intro r hr
        have hne_r := (Finset.mem_filter.mp hr).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by rw [h] at hne_r; exact (Finset.card_pos.mpr hne_r).ne' hz1,
               fun h => by rw [h] at hne_r; exact (Finset.card_pos.mpr hne_r).ne' hz2⟩
      have hle := Finset.card_le_card hsub
      have hne_b : b + j₁ ≠ b + j₂ := fun h => hj12 (by linear_combination h)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          ZMod.card 5, Finset.card_pair hne_b] at hle
      exact hle
    rcases hprof with ⟨hc0, hc1, h54⟩ | ⟨hc0, hc1, h44a⟩ | ⟨hc0, hc1, hc2, hc3, hc4⟩ | ⟨hc0, hc1, hc2, hc3, hc4⟩
    · -- Profiles 1-3: (5,4,1,1,0), (5,4,1,0,1), (5,4,0,1,1) -> all 5 shifts in L2 have |E_u| <= 3 -> G4.card >= 5
      left
      refine k11_profile_G4_of_cosets S ℓ hℓ b ?_ ?_ ?_
      · intro u hdu i
        have h := hE_le u i; rw [hdu] at h
        fin_cases i
        · change _ ≤ min (c 0) (c 2) at h; rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 1) (c 3) at h; rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 2) (c 4) at h; rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 3) (c 0) at h; rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 4) (c 1) at h; rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
      · intro u hdu
        rw [hE_sum u, sum_zmod5_nat]
        have h0 := hE_le u 0; have h1 := hE_le u 1; have h2' := hE_le u 2; have h3' := hE_le u 3; have h4' := hE_le u 4
        rw [hdu] at h0 h1 h2' h3' h4'
        change _ ≤ min (c 0) (c 2) at h0
        change _ ≤ min (c 1) (c 3) at h1
        change _ ≤ min (c 2) (c 4) at h2'
        change _ ≤ min (c 3) (c 0) at h3'
        change _ ≤ min (c 4) (c 1) at h4'
        rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
      · intro u hdu
        rcases h54 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
        · refine hocc_from_2zero u 2 4 (by decide) ?_ ?_
          · have h := hE_le u 2; rw [hdu] at h; change _ ≤ min (c 2) (c 4) at h; omega
          · have h := hE_le u 4; rw [hdu] at h; change _ ≤ min (c 4) (c 1) at h; omega
        · refine hocc_from_2zero u 1 3 (by decide) ?_ ?_
          · have h := hE_le u 1; rw [hdu] at h; change _ ≤ min (c 1) (c 3) at h; omega
          · have h := hE_le u 3; rw [hdu] at h; change _ ≤ min (c 3) (c 0) at h; omega
        · refine hocc_from_2zero u 0 2 (by decide) ?_ ?_
          · have h := hE_le u 0; rw [hdu] at h; change _ ≤ min (c 0) (c 2) at h; omega
          · have h := hE_le u 2; rw [hdu] at h; change _ ≤ min (c 2) (c 4) at h; omega
    · -- Profiles 4-5: (4,4,2,1,0) and (4,4,2,0,1) -> all 5 shifts in L2 have |E_u| <= 4 and <= 3 cosets -> G4.card >= 5
      left
      refine k11_profile_G4_of_cosets S ℓ hℓ b ?_ ?_ ?_
      · intro u hdu i
        have h := hE_le u i; rw [hdu] at h
        fin_cases i
        · change _ ≤ min (c 0) (c 2) at h; rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 1) (c 3) at h; rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 2) (c 4) at h; rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 3) (c 0) at h; rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
        · change _ ≤ min (c 4) (c 1) at h; rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
      · intro u hdu
        rw [hE_sum u, sum_zmod5_nat]
        have h0 := hE_le u 0; have h1 := hE_le u 1; have h2' := hE_le u 2; have h3' := hE_le u 3; have h4' := hE_le u 4
        rw [hdu] at h0 h1 h2' h3' h4'
        change _ ≤ min (c 0) (c 2) at h0
        change _ ≤ min (c 1) (c 3) at h1
        change _ ≤ min (c 2) (c 4) at h2'
        change _ ≤ min (c 3) (c 0) at h3'
        change _ ≤ min (c 4) (c 1) at h4'
        rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> omega
      · intro u hdu
        rcases h44a with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
        · refine hocc_from_2zero u 2 4 (by decide) ?_ ?_
          · have h := hE_le u 2; rw [hdu] at h; change _ ≤ min (c 2) (c 4) at h; omega
          · have h := hE_le u 4; rw [hdu] at h; change _ ≤ min (c 4) (c 1) at h; omega
        · refine hocc_from_2zero u 1 3 (by decide) ?_ ?_
          · have h := hE_le u 1; rw [hdu] at h; change _ ≤ min (c 1) (c 3) at h; omega
          · have h := hE_le u 3; rw [hdu] at h; change _ ≤ min (c 3) (c 0) at h; omega
    · -- Profile 6: (4,4,1,1,1) -> 4 shifts in L2 \ {p4 - p2} are in G4!
      left
      rcases Finset.card_eq_one.mp ((hc 2).trans hc2) with ⟨p₂, hp2_eq⟩
      rcases Finset.card_eq_one.mp ((hc 3).trans hc3) with ⟨p₃, hp3_eq⟩
      rcases Finset.card_eq_one.mp ((hc 4).trans hc4) with ⟨p₄, hp4_eq⟩
      have hp2_in : p₂ ∈ S.filter (fun x => dot ℓ x = b + 2) := by rw [hp2_eq]; simp
      have hp3_in : p₃ ∈ S.filter (fun x => dot ℓ x = b + 3) := by rw [hp3_eq]; simp
      have hp4_in : p₄ ∈ S.filter (fun x => dot ℓ x = b + 4) := by rw [hp4_eq]; simp
      have hp2d : dot ℓ p₂ = b + 2 := (Finset.mem_filter.mp hp2_in).2
      have hp3d : dot ℓ p₃ = b + 3 := (Finset.mem_filter.mp hp3_in).2
      have hp4d : dot ℓ p₄ = b + 4 := (Finset.mem_filter.mp hp4_in).2
      let L2 := Finset.univ.filter fun u : F2 => dot ℓ u = 2
      have hp42_in : p₄ - p₂ ∈ L2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, hp4d, hp2d]; ring⟩
      let L2' := L2.erase (p₄ - p₂)
      have hL2'_card : L2'.card = 4 := by rw [Finset.card_erase_of_mem hp42_in, card_dot_coset ℓ hℓ 2]
      have hproj := card_Eset_coset_proj_Half S ℓ (by decide : (2 : ZMod 5) ≠ 0) L2'
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2)
      have hsubG4 : L2'.image (fun u => if u ∈ Half then u else -u) ⊆ G4 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu_ne : u ≠ p₄ - p₂ := (Finset.mem_erase.mp hu).1
        have hdu : dot ℓ u = 2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        have hvH : (if u ∈ Half then u else -u) ∈ Half := (hproj.2.1 _ (Finset.mem_image_of_mem _ hu)).1
        have ⟨hce, hme⟩ := hproj.2.2 u hu
        -- Coset b+2 is EMPTY in Eset S u because p2 + u != p4!
        have hc2_zero : ((Eset S u).filter fun x => dot ℓ x = b + 2).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hxE hdx
          have hxS := (Finset.mem_filter.mp hxE).1
          have hxuS := (Finset.mem_filter.mp hxE).2
          have hxp2 : x = p₂ := Finset.mem_singleton.mp (hp2_eq ▸ Finset.mem_filter.mpr ⟨hxS, hdx⟩)
          have hxup4 : x + u = p₄ := Finset.mem_singleton.mp (hp4_eq ▸ Finset.mem_filter.mpr ⟨hxuS, by rw [dot_add, hdx, hdu]; ring⟩)
          exact hu_ne (by rw [hxp2] at hxup4; linear_combination hxup4)
        have hEu_le4 : (Eset S u).card ≤ 4 := by
          rw [hE_sum u, sum_zmod5_nat]
          have h0 := hE_le u 0; have h1 := hE_le u 1; have h3' := hE_le u 3; have h4' := hE_le u 4
          rw [hdu] at h0 h1 h3' h4'
          change _ ≤ min (c 0) (c 2) at h0
          change _ ≤ min (c 1) (c 3) at h1
          change _ ≤ min (c 3) (c 0) at h3'
          change _ ≤ min (c 4) (c 1) at h4'
          omega
        -- MaxLineLe3 (Eset S u): if 4 points of Eset S u lay on dot m = d, they must be p2-u, p3-u, p3, p4 -> forces u = p4 - p2!
        have hEu_max3 : MaxLineLe3 (Eset S u) := by
          intro m hm d
          by_contra hgt
          have hge4 : 4 ≤ ((Eset S u).filter fun x => dot m x = d).card := by omega
          have hle_f := Finset.card_le_card (Finset.filter_subset (fun x => dot m x = d) (Eset S u))
          have heq_Eu : ((Eset S u).filter fun x => dot m x = d) = Eset S u :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          have hcard4 : (Eset S u).card = 4 := by omega
          -- Each of cosets 0, 1, 3, 4 must have card = 1 in Eset S u!
          have h0 := hE_le u 0; have h1 := hE_le u 1; have h3' := hE_le u 3; have h4' := hE_le u 4
          rw [hdu] at h0 h1 h3' h4'
          change _ ≤ min (c 0) (c 2) at h0
          change _ ≤ min (c 1) (c 3) at h1
          change _ ≤ min (c 3) (c 0) at h3'
          change _ ≤ min (c 4) (c 1) at h4'
          have hsum_eq := hE_sum u; rw [sum_zmod5_nat, hcard4, hc2_zero] at hsum_eq
          have hc0_1 : ((Eset S u).filter fun x => dot ℓ x = b + 0).card = 1 := by omega
          have hc1_1 : ((Eset S u).filter fun x => dot ℓ x = b + 1).card = 1 := by omega
          have hc3_1 : ((Eset S u).filter fun x => dot ℓ x = b + 3).card = 1 := by omega
          have hc4_1 : ((Eset S u).filter fun x => dot ℓ x = b + 4).card = 1 := by omega
          rcases Finset.card_eq_one.mp hc0_1 with ⟨q₀, hq0_eq⟩
          rcases Finset.card_eq_one.mp hc1_1 with ⟨q₁, hq1_eq⟩
          rcases Finset.card_eq_one.mp hc3_1 with ⟨q₃, hq3_eq⟩
          rcases Finset.card_eq_one.mp hc4_1 with ⟨q₄, hq4_eq⟩
          have hq0_in : q₀ ∈ (Eset S u).filter (fun x => dot ℓ x = b + 0) := by rw [hq0_eq]; simp
          have hq1_in : q₁ ∈ (Eset S u).filter (fun x => dot ℓ x = b + 1) := by rw [hq1_eq]; simp
          have hq3_in : q₃ ∈ (Eset S u).filter (fun x => dot ℓ x = b + 3) := by rw [hq3_eq]; simp
          have hq4_in : q₄ ∈ (Eset S u).filter (fun x => dot ℓ x = b + 4) := by rw [hq4_eq]; simp
          have hq0E := (Finset.mem_filter.mp hq0_in).1
          have hq1E := (Finset.mem_filter.mp hq1_in).1
          have hq3E := (Finset.mem_filter.mp hq3_in).1
          have hq4E := (Finset.mem_filter.mp hq4_in).1
          have hq0_p2 : q₀ + u = p₂ := Finset.mem_singleton.mp (hp2_eq ▸ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq0E).2, by rw [dot_add, (Finset.mem_filter.mp hq0_in).2, hdu]; ring⟩)
          have hq1_p3 : q₁ + u = p₃ := Finset.mem_singleton.mp (hp3_eq ▸ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq1E).2, by rw [dot_add, (Finset.mem_filter.mp hq1_in).2, hdu]; ring⟩)
          have hq3_p3 : q₃ = p₃ := Finset.mem_singleton.mp (hp3_eq ▸ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq3E).1, (Finset.mem_filter.mp hq3_in).2⟩)
          have hq4_p4 : q₄ = p₄ := Finset.mem_singleton.mp (hp4_eq ▸ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq4E).1, (Finset.mem_filter.mp hq4_in).2⟩)
          have hdm : ∀ q ∈ Eset S u, dot m q = d := fun q hq => by
            rw [← heq_Eu] at hq; exact (Finset.mem_filter.mp hq).2
          have hdmu : dot m u = 0 := by
            have e1 := hdm q₃ hq3E; have e2 := hdm q₁ hq1E
            have hu_eq : u = q₃ - q₁ := by rw [hq3_p3, ← hq1_p3]; abel
            rw [hu_eq, dot_sub_eq, e1, e2, sub_self]
          have hu0 : u ≠ 0 := by intro h0; subst h0; rw [dot_zero_right] at hdu; exact absurd hdu (by decide)
          -- Every vector w with dot m w = 0 is a scalar multiple of u!
          have hker_m : ∀ w : F2, dot m w = 0 → ∃ t : ZMod 5, w = t • u := by
            intro w hdw
            have hpp : perp (perp u) = -u := by funext i; fin_cases i <;> simp [perp, pair]
            have hm_orth : ∃ s : ZMod 5, m = s • perp u := by
              refine (dot_perp_eq_zero_iff (perp_ne_zero hu0)).mp ?_
              rw [hpp, dot_comm_F2, dot_neg, hdmu, neg_zero]
            rcases hm_orth with ⟨s, hs⟩
            have hs0 : s ≠ 0 := by intro h0; subst h0; rw [zero_smul] at hs; exact hm hs
            rw [hs, dot_smul_left] at hdw
            have : Fact (Nat.Prime 5) := ⟨by decide⟩
            exact (dot_perp_eq_zero_iff hu0).mp ((mul_eq_zero.mp hdw).resolve_left hs0)
          have ⟨t0, ht0⟩ := hker_m (q₀ - q₃) (by rw [dot_sub_eq, hdm q₀ hq0E, hdm q₃ hq3E, sub_self])
          have ⟨t4, ht4⟩ := hker_m (q₄ - q₃) (by rw [dot_sub_eq, hdm q₄ hq4E, hdm q₃ hq3E, sub_self])
          have ht0_val : t0 = 1 := by
            have h := congrArg (dot ℓ) ht0
            rw [dot_sub_eq, (Finset.mem_filter.mp hq0_in).2, (Finset.mem_filter.mp hq3_in).2, dot_smul, hdu] at h
            have h32 : (-3 : ZMod 5) = 2 := by decide
            exact zmod5_mul2_eq_2 (by linear_combination -h + h32)
          have ht4_val : t4 = 3 := by
            have h := congrArg (dot ℓ) ht4
            rw [dot_sub_eq, (Finset.mem_filter.mp hq4_in).2, (Finset.mem_filter.mp hq3_in).2, dot_smul, hdu] at h
            exact zmod5_mul2_eq_1 (by linear_combination -h)
          rw [ht0_val, one_smul] at ht0
          rw [ht4_val] at ht4
          apply hu_ne
          funext i
          have h1i := congrFun ht0 i; have h4i := congrFun ht4 i
          have hp2i := congrFun hq0_p2 i; have hp4i := congrFun hq4_p4 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1i h4i hp2i hp4i ⊢
          linear_combination (h1i - hp2i) - (h4i - hp4i)
        refine Finset.mem_filter.mpr ⟨hvH, ?_, ?_⟩
        · rw [hce]; exact hEu_le4
        · rw [hme]; exact hEu_max3
      have hle := Finset.card_le_card hsubG4
      rw [hproj.1, hL2'_card] at hle; exact hle
    · -- Profile 7: (4,4,1,2,0) -> 5 shifts from L2 + 4 shifts from L1 = 9 >= 7 in G4 U G5!
      right
      let L2 := Finset.univ.filter fun u : F2 => dot ℓ u = 2
      have hL2_card : L2.card = 5 := card_dot_coset ℓ hℓ 2
      have hproj2 := card_Eset_coset_proj_Half S ℓ (by decide : (2 : ZMod 5) ≠ 0) L2
        (fun u hu => (Finset.mem_filter.mp hu).2)
      -- Missing point a0 in coset b+0 and a1 in coset b+1
      let C0 := Finset.univ.filter fun x : F2 => dot ℓ x = b + 0
      let C1 := Finset.univ.filter fun x : F2 => dot ℓ x = b + 1
      have hmiss0 : (C0 \ (S.filter fun x => dot ℓ x = b + 0)).card = 1 := by
        dsimp only [C0]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ (Finset.subset_univ _)),
            card_dot_coset ℓ hℓ (b + 0), hc 0, hc0]
      have hmiss1 : (C1 \ (S.filter fun x => dot ℓ x = b + 1)).card = 1 := by
        dsimp only [C1]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ (Finset.subset_univ _)),
            card_dot_coset ℓ hℓ (b + 1), hc 1, hc1]
      rcases Finset.card_eq_one.mp hmiss0 with ⟨a₀, ha0_eq⟩
      rcases Finset.card_eq_one.mp hmiss1 with ⟨a₁, ha1_eq⟩
      have ha0_in : a₀ ∈ C0 \ (S.filter fun x => dot ℓ x = b + 0) := by rw [ha0_eq]; simp
      have ha1_in : a₁ ∈ C1 \ (S.filter fun x => dot ℓ x = b + 1) := by rw [ha1_eq]; simp
      have ha0_d : dot ℓ a₀ = b + 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha0_in).1).2
      have ha1_d : dot ℓ a₁ = b + 1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1_in).1).2
      have ha0_nS : a₀ ∉ S := fun h => (Finset.mem_sdiff.mp ha0_in).2 (Finset.mem_filter.mpr ⟨h, ha0_d⟩)
      have ha1_nS : a₁ ∉ S := fun h => (Finset.mem_sdiff.mp ha1_in).2 (Finset.mem_filter.mpr ⟨h, ha1_d⟩)
      let L1 := Finset.univ.filter fun u : F2 => dot ℓ u = 1
      have ha10_in : a₁ - a₀ ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, ha1_d, ha0_d]; ring⟩
      let L1' := L1.erase (a₁ - a₀)
      have hL1'_card : L1'.card = 4 := by rw [Finset.card_erase_of_mem ha10_in, card_dot_coset ℓ hℓ 1]
      have hproj1 := card_Eset_coset_proj_Half S ℓ (by decide : (1 : ZMod 5) ≠ 0) L1'
        (fun u hu => (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2)
      let P2_img := L2.image (fun u => if u ∈ Half then u else -u)
      let P1_img := L1'.image (fun u => if u ∈ Half then u else -u)
      have hdisj12 : Disjoint P2_img P1_img := by
        rw [Finset.disjoint_left]; intro v hv2 hv1
        have d2 := (hproj2.2.1 v hv2).2
        have d1 := (hproj1.2.1 v hv1).2
        rcases d2 with e2 | e2 <;> rcases d1 with e1 | e1
        · exact absurd (e2.symm.trans e1) (by decide)
        · exact absurd (e2.symm.trans e1) (by decide)
        · exact absurd (e2.symm.trans e1) (by decide)
        · exact absurd (e2.symm.trans e1) (by decide)
      have hsub2 : P2_img ⊆ G4 ∪ G5 := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hdu : dot ℓ u = 2 := (Finset.mem_filter.mp hu).2
        have hvH : (if u ∈ Half then u else -u) ∈ Half := (hproj2.2.1 _ (Finset.mem_image_of_mem _ hu)).1
        have ⟨hce, hme⟩ := hproj2.2.2 u hu
        have hEu_le5 : (Eset S u).card ≤ 5 := by
          rw [hE_sum u, sum_zmod5_nat]
          have h0 := hE_le u 0; have h1 := hE_le u 1; have h2' := hE_le u 2; have h3' := hE_le u 3; have h4' := hE_le u 4
          rw [hdu] at h0 h1 h2' h3' h4'
          change _ ≤ min (c 0) (c 2) at h0; change _ ≤ min (c 1) (c 3) at h1
          change _ ≤ min (c 2) (c 4) at h2'; change _ ≤ min (c 3) (c 0) at h3'; change _ ≤ min (c 4) (c 1) at h4'
          omega
        have hEu_max3 : MaxLineLe3 (Eset S u) := by
          refine maxLineLe3_of_cosets (Eset S u) ℓ hℓ ?_ ?_
          · intro r; have hr : r = b + (r - b) := by ring
            rw [hr]; have h := hE_le u (r - b); rw [hdu] at h
            generalize r - b = i at h
            fin_cases i
            · change _ ≤ min (c 0) (c 2) at h; omega
            · change _ ≤ min (c 1) (c 3) at h; omega
            · change _ ≤ min (c 2) (c 4) at h; omega
            · change _ ≤ min (c 3) (c 0) at h; omega
            · change _ ≤ min (c 4) (c 1) at h; omega
          · refine hocc_from_2zero u 2 4 (by decide) ?_ ?_
            · have h := hE_le u 2; rw [hdu] at h; change _ ≤ min (c 2) (c 4) at h; omega
            · have h := hE_le u 4; rw [hdu] at h; change _ ≤ min (c 4) (c 1) at h; omega
        rw [Finset.mem_union]
        by_cases h4 : (Eset S u).card ≤ 4
        · exact Or.inl (Finset.mem_filter.mpr ⟨hvH, by rw [hce]; exact h4, by rw [hme]; exact hEu_max3⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hvH, by rw [hce]; omega, by rw [hme]; exact hEu_max3⟩)
      have hsub1 : P1_img ⊆ G4 ∪ G5 := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu_ne : u ≠ a₁ - a₀ := (Finset.mem_erase.mp hu).1
        have hdu : dot ℓ u = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
        have hvH : (if u ∈ Half then u else -u) ∈ Half := (hproj1.2.1 _ (Finset.mem_image_of_mem _ hu)).1
        have ⟨hce, hme⟩ := hproj1.2.2 u hu
        -- Coset 0 in Eset S u avoids BOTH a0 and a1 - u (which are distinct since u != a1 - a0)!
        have hc0_le3 : ((Eset S u).filter fun x => dot ℓ x = b + 0).card ≤ 3 := by
          have hsub0 : ((Eset S u).filter fun x => dot ℓ x = b + 0) ⊆ C0 \ {a₀, a₁ - u} := by
            intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxE := Finset.mem_filter.mp hx'.1
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'.2⟩, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ha0_nS (h ▸ hxE.1), fun h => ha1_nS ?_⟩
            have hxa1 : x + u = a₁ := by rw [h]; abel
            rw [← hxa1]; exact hxE.2
          have hpair_sub : ({a₀, a₁ - u} : Finset F2) ⊆ C0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0_d⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, ha1_d, hdu]; ring⟩
          have hne_a : a₀ ≠ a₁ - u := fun h => hu_ne (by linear_combination h)
          have hle := Finset.card_le_card hsub0
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, card_dot_coset ℓ hℓ (b + 0),
              Finset.card_pair hne_a] at hle
          exact hle
        have hEu_le5 : (Eset S u).card ≤ 5 := by
          rw [hE_sum u, sum_zmod5_nat]
          have h1 := hE_le u 1; have h2' := hE_le u 2; have h3' := hE_le u 3; have h4' := hE_le u 4
          rw [hdu] at h1 h2' h3' h4'
          change _ ≤ min (c 1) (c 2) at h1; change _ ≤ min (c 2) (c 3) at h2'
          change _ ≤ min (c 3) (c 4) at h3'; change _ ≤ min (c 4) (c 0) at h4'
          omega
        have hEu_max3 : MaxLineLe3 (Eset S u) := by
          refine maxLineLe3_of_cosets (Eset S u) ℓ hℓ ?_ ?_
          · intro r; have hr : r = b + (r - b) := by ring
            rw [hr]; generalize r - b = i
            fin_cases i
            · exact hc0_le3
            · have h := hE_le u 1; rw [hdu] at h; change _ ≤ min (c 1) (c 2) at h; exact le_trans h (by omega)
            · have h := hE_le u 2; rw [hdu] at h; change _ ≤ min (c 2) (c 3) at h; exact le_trans h (by omega)
            · have h := hE_le u 3; rw [hdu] at h; change _ ≤ min (c 3) (c 4) at h; exact le_trans h (by omega)
            · have h := hE_le u 4; rw [hdu] at h; change _ ≤ min (c 4) (c 0) at h; exact le_trans h (by omega)
          · refine hocc_from_2zero u 3 4 (by decide) ?_ ?_
            · have h := hE_le u 3; rw [hdu] at h; change _ ≤ min (c 3) (c 4) at h; omega
            · have h := hE_le u 4; rw [hdu] at h; change _ ≤ min (c 4) (c 0) at h; omega
        rw [Finset.mem_union]
        by_cases h4 : (Eset S u).card ≤ 4
        · exact Or.inl (Finset.mem_filter.mpr ⟨hvH, by rw [hce]; exact h4, by rw [hme]; exact hEu_max3⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hvH, by rw [hce]; omega, by rw [hme]; exact hEu_max3⟩)
      have hle := Finset.card_le_card (Finset.union_subset hsub2 hsub1)
      rw [Finset.card_union_of_disjoint hdisj12, hproj2.1, hproj1.1, hL2_card, hL1'_card] at hle
      omega

private lemma nat_sum2_no2zero {a b d : ℕ} (hs : a + b + d = 2)
    (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ¬(a = 0 ∧ d = 0)) (h3 : ¬(b = 0 ∧ d = 0)) :
    (a = 1 ∧ b = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ d = 1) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> rcases d with _ | _ | d <;> simp_all <;> omega

private lemma nat_sum3_classify {a b d : ℕ} (hs : a + b + d = 3)
    (h1 : ¬(a = 0 ∧ b = 0)) (h2 : ¬(a = 0 ∧ d = 0)) (h3 : ¬(b = 0 ∧ d = 0)) :
    (a = 1 ∧ b = 1 ∧ d = 1) ∨
    ((a = 2 ∧ b = 1 ∧ d = 0) ∨ (a = 2 ∧ b = 0 ∧ d = 1)) ∨
    (a = 1 ∧ b = 2 ∧ d = 0) ∨ (a = 0 ∧ b = 2 ∧ d = 1) ∨
    ((d = 2 ∧ b = 1 ∧ a = 0) ∨ (d = 2 ∧ b = 0 ∧ a = 1)) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rcases d with _ | _ | _ | d <;> simp_all <;> omega

open Classical in
private lemma k11_subcase4A (S : Finset F2) (hS11 : S.card = 11)
    (hno2 : ∀ ℓ : F2, ℓ ≠ 0 → 4 ≤ (Finset.univ.filter fun c : ZMod 5 => (S.filter fun x => dot ℓ x = c).Nonempty).card)
    (h4A : ∃ ℓ : F2, ℓ ≠ 0 ∧ ∃ r₁ r₂ : ZMod 5, r₁ ≠ r₂ ∧
      4 ≤ (S.filter fun x => dot ℓ x = r₁).card ∧ 4 ≤ (S.filter fun x => dot ℓ x = r₂).card) :
    4 ≤ (Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)).card ∨
    7 ≤ ((Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)) ∪
          (Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u))).card := by
  -- Normalize direction so r1 -> b1, r2 -> b1 + 1 (keep Fact (Nat.Prime 5) scoped inside hnorm!)
  have hnorm : ∃ (ℓ₁ : F2) (b₁ : ZMod 5), ℓ₁ ≠ 0 ∧
      4 ≤ (S.filter fun x => dot ℓ₁ x = b₁ + 0).card ∧
      4 ≤ (S.filter fun x => dot ℓ₁ x = b₁ + 1).card := by
    rcases h4A with ⟨ℓ₀, hℓ₀, r₁, r₂, hr12, hc_r1, hc_r2⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let δ := r₂ - r₁
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hr12.symm
    let ℓ₁ := δ⁻¹ • ℓ₀
    have hℓ₁ : ℓ₁ ≠ 0 := smul_ne_zero_F2 hℓ₀ (inv_ne_zero hδ)
    let b₁ := δ⁻¹ * r₁
    have hnorm_eq : ∀ r : ZMod 5, (S.filter fun x => dot ℓ₁ x = δ⁻¹ * r) = (S.filter fun x => dot ℓ₀ x = r) := by
      intro r; ext x; simp only [Finset.mem_filter, ℓ₁, dot_smul_left]
      constructor
      · rintro ⟨hx, hd⟩; refine ⟨hx, ?_⟩
        calc dot ℓ₀ x = δ * (δ⁻¹ * dot ℓ₀ x) := by rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
          _ = δ * (δ⁻¹ * r) := by rw [hd]
          _ = r := by rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul]
      · rintro ⟨hx, hd⟩; exact ⟨hx, by rw [hd]⟩
    refine ⟨ℓ₁, b₁, hℓ₁, ?_, ?_⟩
    · rw [add_zero]; dsimp only [b₁]; rw [hnorm_eq]; exact hc_r1
    · have hb1 : b₁ + 1 = δ⁻¹ * r₂ := by
        dsimp only [b₁, δ]
        calc δ⁻¹ * r₁ + 1 = δ⁻¹ * r₁ + δ⁻¹ * (r₂ - r₁) := by rw [inv_mul_cancel₀ hδ]
          _ = δ⁻¹ * r₂ := by ring
      rw [hb1, hnorm_eq]; exact hc_r2
  rcases hnorm with ⟨ℓ₁, b₁, hℓ₁, hc0_ge, hc1_ge⟩
  have hsolve_norm := k11_subcase4A_norm S
  -- Now classify (c 0, c 1, c 2, c 3, c 4) for (ℓ1, b1), reflecting if needed!
  let c := fun i : ZMod 5 => (S.filter fun x => dot ℓ₁ x = b₁ + i).card
  have hcle5 : ∀ i : ZMod 5, c i ≤ 5 := fun i => card_coset_le_five S ℓ₁ hℓ₁ (b₁ + i)
  have hcsum : c 0 + c 1 + c 2 + c 3 + c 4 = 11 := by
    have h1 := sum_coset_cards S ℓ₁
    rw [hS11] at h1
    have h2 : ∑ i : ZMod 5, c i = ∑ r : ZMod 5, (S.filter fun x => dot ℓ₁ x = r).card :=
      Fintype.sum_equiv (Equiv.addLeft b₁) _ _ (fun _ => rfl)
    rw [h1, sum_zmod5_nat] at h2; exact h2
  have hno2_1 : ¬ (c 2 = 0 ∧ c 3 = 0) ∧ ¬ (c 2 = 0 ∧ c 4 = 0) ∧ ¬ (c 3 = 0 ∧ c 4 = 0) := by
    have h4 := hno2 ℓ₁ hℓ₁
    have hpair_imp : ∀ j₁ j₂ : ZMod 5, j₁ ≠ j₂ → c j₁ = 0 → c j₂ = 0 → False := by
      intro j₁ j₂ hj12 hz1 hz2
      have hsub : (Finset.univ.filter fun r : ZMod 5 => (S.filter fun x => dot ℓ₁ x = r).Nonempty) ⊆
          (Finset.univ : Finset (ZMod 5)) \ {b₁ + j₁, b₁ + j₂} := by
        intro r hr; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hne := (Finset.mem_filter.mp hr).2
        exact ⟨fun h => by rw [h] at hne; exact (Finset.card_pos.mpr hne).ne' hz1,
               fun h => by rw [h] at hne; exact (Finset.card_pos.mpr hne).ne' hz2⟩
      have hle := Finset.card_le_card hsub
      have hne_b : b₁ + j₁ ≠ b₁ + j₂ := fun h => hj12 (by linear_combination h)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
          ZMod.card 5, Finset.card_pair hne_b] at hle
      omega
    exact ⟨fun ⟨h2, h3⟩ => hpair_imp 2 3 (by decide) h2 h3,
           fun ⟨h2, h4⟩ => hpair_imp 2 4 (by decide) h2 h4,
           fun ⟨h3, h4⟩ => hpair_imp 3 4 (by decide) h3 h4⟩
  -- Reflected direction (-ℓ1, -(b1 + 1)) swaps (c0, c1, c2, c3, c4) -> (c1, c0, c4, c3, c2)!
  let cr : ZMod 5 → ℕ := fun i => c (1 - i)
  have hrefl : ∀ i : ZMod 5, (S.filter fun x => dot (-ℓ₁) x = -(b₁ + 1) + i).card = cr i := by
    intro i; dsimp only [cr, c]; congr 1; ext x; simp only [Finset.mem_filter, dot_comm_F2 (-ℓ₁) x, dot_neg, dot_comm_F2 x ℓ₁]
    constructor <;> rintro ⟨hx, hd⟩ <;> exact ⟨hx, by linear_combination -hd⟩
  have hcr0 : cr 0 = c 1 := by dsimp only [cr]; rw [show (1 : ZMod 5) - 0 = 1 by decide]
  have hcr1 : cr 1 = c 0 := by dsimp only [cr]; rw [show (1 : ZMod 5) - 1 = 0 by decide]
  have hcr2 : cr 2 = c 4 := by dsimp only [cr]; rw [show (1 : ZMod 5) - 2 = 4 by decide]
  have hcr3 : cr 3 = c 3 := by dsimp only [cr]; rw [show (1 : ZMod 5) - 3 = 3 by decide]
  have hcr4 : cr 4 = c 2 := by dsimp only [cr]; rw [show (1 : ZMod 5) - 4 = 2 by decide]
  have hℓ1_neg : -ℓ₁ ≠ 0 := neg_ne_zero.mpr hℓ₁
  have hc0_4 : 4 ≤ c 0 := hc0_ge
  have hc1_4 : 4 ≤ c 1 := hc1_ge
  have hc0_5 := hcle5 0; have hc1_5 := hcle5 1
  have hn23 := hno2_1.1; have hn24 := hno2_1.2.1; have hn34 := hno2_1.2.2
  -- Case split on (c0, c1) in {(5,4), (4,5), (4,4)}
  by_cases h54 : c 0 = 5 ∧ c 1 = 4
  · exact hsolve_norm ℓ₁ b₁ hℓ₁ c (fun _ => rfl)
      (Or.inl ⟨h54.1, h54.2, nat_sum2_no2zero (by omega) hn23 hn24 hn34⟩)
  by_cases h45 : c 0 = 4 ∧ c 1 = 5
  · exact hsolve_norm (-ℓ₁) (-(b₁ + 1)) hℓ1_neg cr hrefl
      (Or.inl ⟨by omega, by omega,
        nat_sum2_no2zero (by omega) (fun ⟨h1, h2⟩ => hn34 ⟨by omega, by omega⟩)
          (fun ⟨h1, h2⟩ => hn24 ⟨by omega, by omega⟩) (fun ⟨h1, h2⟩ => hn23 ⟨by omega, by omega⟩)⟩)
  have h44 : c 0 = 4 ∧ c 1 = 4 := by omega
  rcases nat_sum3_classify (by omega : c 2 + c 3 + c 4 = 3) hn23 hn24 hn34 with
    ⟨h2, h3, h4⟩ | h210 | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | h012
  · exact hsolve_norm ℓ₁ b₁ hℓ₁ c (fun _ => rfl) (Or.inr (Or.inr (Or.inl ⟨h44.1, h44.2, h2, h3, h4⟩)))
  · exact hsolve_norm ℓ₁ b₁ hℓ₁ c (fun _ => rfl) (Or.inr (Or.inl ⟨h44.1, h44.2, h210⟩))
  · exact hsolve_norm ℓ₁ b₁ hℓ₁ c (fun _ => rfl) (Or.inr (Or.inr (Or.inr ⟨h44.1, h44.2, h2, h3, h4⟩)))
  · exact hsolve_norm (-ℓ₁) (-(b₁ + 1)) hℓ1_neg cr hrefl
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega⟩)))
  · rcases h012 with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩
    · exact hsolve_norm (-ℓ₁) (-(b₁ + 1)) hℓ1_neg cr hrefl
        (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))
    · exact hsolve_norm (-ℓ₁) (-(b₁ + 1)) hℓ1_neg cr hrefl
        (Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩))

open Classical in
private lemma k11_subcase4B (S : Finset F2) (hS11 : S.card = 11)
    (hDiff : ∀ u ∈ Half, 1 ≤ (Eset S u).card)
    (h4B : ∀ ℓ : F2, ℓ ≠ 0 → ∀ r₁ r₂ : ZMod 5, r₁ ≠ r₂ →
      ¬ (4 ≤ (S.filter fun x => dot ℓ x = r₁).card ∧ 4 ≤ (S.filter fun x => dot ℓ x = r₂).card)) :
    2 ≤ (Half.filter fun u => (Eset S u).card = 1).card ∨
    4 ≤ (Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)).card ∨
    7 ≤ ((Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)) ∪
          (Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u))).card := by
  let Sing := Half.filter fun u => (Eset S u).card = 1
  let G4 := Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)
  let G5 := Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u)
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨hSing_lt, hG4_lt, hG45_lt⟩
  -- Define Par = shifts in Half parallel to a full 5-line of S
  let Par := Half.filter fun u => ∃ c : ZMod 5, (S.filter fun x => dot (perp u) x = c).card = 5
  let Dir := fun u : F2 => Half.filter fun v => dot (perp u) v = 0
  have hDir_card : ∀ u ∈ Half, (Dir u).card = 2 := by
    intro u hu
    have hu0 := Half_ne_zero u hu
    let u2 := if (2 : ZMod 5) • u ∈ Half then (2 : ZMod 5) • u else -((2 : ZMod 5) • u)
    have h2u0 : (2 : ZMod 5) • u ≠ 0 := two_smul_ne_zero_F2 hu0
    have hu2H : u2 ∈ Half := by
      dsimp only [u2]; split_ifs with h
      · exact h
      · exact (mem_Half_or_neg h2u0).resolve_left h
    have hu_ne_u2 : u ≠ u2 := by
      have h1u : (1 : ZMod 5) • u = u := one_smul _ _
      have hm2u : (-2 : ZMod 5) • u = -((2 : ZMod 5) • u) := by rw [neg_smul]
      dsimp only [u2]; split_ifs
      · intro h; exact absurd (smul_left_cancel_F2 hu0 (h1u.trans h)) (by decide)
      · intro h; exact absurd (smul_left_cancel_F2 hu0 (h1u.trans (h.trans hm2u.symm))) (by decide)
    have hDir_eq : Dir u = {u, u2} := by
      ext v; simp only [Dir, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvH, hdv⟩
        rcases (dot_perp_eq_zero_iff hu0).mp hdv with ⟨t, rfl⟩
        have ht0 : t ≠ 0 := fun h => Half_ne_zero _ hvH (by rw [h, zero_smul])
        rcases zmod5_ne_zero_cases ht0 with rfl | rfl | rfl | rfl
        · exact Or.inl (one_smul _ _)
        · exfalso
          have h4u : (4 : ZMod 5) • u = -u := by
            funext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
            have h4 : (4 : ZMod 5) = -1 := by decide
            rw [h4]; ring
          rw [h4u] at hvH
          exact Finset.disjoint_left.mp Half_disjoint_neg hvH (Finset.mem_image_of_mem _ hu)
        · right; dsimp only [u2]; rw [if_pos hvH]
        · right
          have h3u : (3 : ZMod 5) • u = -((2 : ZMod 5) • u) := by
            funext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
            have h3 : (3 : ZMod 5) = -2 := by decide
            rw [h3]; ring
          rw [h3u] at hvH ⊢
          have hnot : (2 : ZMod 5) • u ∉ Half := fun h =>
            Finset.disjoint_left.mp Half_disjoint_neg hvH (Finset.mem_image_of_mem _ h)
          dsimp only [u2]; rw [if_neg hnot]
      · rintro (hvu | hvu2)
        · rw [hvu]; exact ⟨hu, dot_perp_self u⟩
        · rw [hvu2]; refine ⟨hu2H, ?_⟩
          dsimp only [u2]; split_ifs
          · rw [dot_smul, dot_perp_self, mul_zero]
          · rw [dot_neg, dot_smul, dot_perp_self, mul_zero, neg_zero]
    rw [hDir_eq, Finset.card_pair hu_ne_u2]
  -- Dir u is an equivalence class of Par: if u in Par then Dir u subset Par!
  have hDir_sub_Par : ∀ u ∈ Par, Dir u ⊆ Par := by
    intro u hu v hv
    have huH := (Finset.mem_filter.mp hu).1
    have ⟨c, hc⟩ := (Finset.mem_filter.mp hu).2
    have hvH := (Finset.mem_filter.mp hv).1
    have hdv := (Finset.mem_filter.mp hv).2
    rcases (dot_perp_eq_zero_iff (Half_ne_zero u huH)).mp hdv with ⟨t, rfl⟩
    have ht0 : t ≠ 0 := fun h => Half_ne_zero _ hvH (by rw [h, zero_smul])
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine Finset.mem_filter.mpr ⟨hvH, ⟨t * c, ?_⟩⟩
    have hperp : perp (t • u) = t • perp u := by
      funext i; fin_cases i <;> simp [perp, pair, mul_neg]
    rw [hperp]
    have heq : (S.filter fun x => dot (t • perp u) x = t * c) = (S.filter fun x => dot (perp u) x = c) := by
      ext x; simp only [Finset.mem_filter, dot_smul_left]
      exact ⟨fun ⟨hx, hd⟩ => ⟨hx, mul_left_cancel₀ ht0 hd⟩, fun ⟨hx, hd⟩ => ⟨hx, by rw [hd]⟩⟩
    rw [heq]; exact hc
  have hDir_disj : ∀ u ∈ Half, ∀ v ∈ Half, v ∉ Dir u → Disjoint (Dir u) (Dir v) := by
    intro u hu v hv hv_not
    rw [Finset.disjoint_left]; intro w hwu hwv
    have hu0 := Half_ne_zero u hu; have hv0 := Half_ne_zero v hv; have hw0 := Half_ne_zero w (Finset.mem_filter.mp hwu).1
    rcases (dot_perp_eq_zero_iff hu0).mp (Finset.mem_filter.mp hwu).2 with ⟨t₁, htw1⟩
    rcases (dot_perp_eq_zero_iff hv0).mp (Finset.mem_filter.mp hwv).2 with ⟨t₂, htw2⟩
    have ht2 : t₂ ≠ 0 := fun h => hw0 (by rw [htw2, h, zero_smul])
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply hv_not
    refine Finset.mem_filter.mpr ⟨hv, (dot_perp_eq_zero_iff hu0).mpr ⟨t₂⁻¹ * t₁, ?_⟩⟩
    rw [mul_smul, ← htw1, htw2, ← mul_smul, inv_mul_cancel₀ ht2, one_smul]
  -- Helper: two non-parallel full 5-lines intersect in at most 1 point, so S has at most 2 non-parallel 5-lines!
  have hPar_le4 : Par.card ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ Par.card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < Par.card) with ⟨u₁, hu₁P⟩
    have hu₁H := (Finset.mem_filter.mp hu₁P).1
    have hD1_sub := hDir_sub_Par u₁ hu₁P
    have hrem1 : 0 < (Par \ Dir u₁).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hD1_sub, hDir_card u₁ hu₁H]; omega
    rcases Finset.card_pos.mp hrem1 with ⟨u₂, hu₂_r⟩
    have hu₂P := (Finset.mem_sdiff.mp hu₂_r).1
    have hu₂_n1 := (Finset.mem_sdiff.mp hu₂_r).2
    have hu₂H := (Finset.mem_filter.mp hu₂P).1
    have hD2_sub := hDir_sub_Par u₂ hu₂P
    have hdisj12 := hDir_disj u₁ hu₁H u₂ hu₂H hu₂_n1
    have hrem2 : 0 < (Par \ (Dir u₁ ∪ Dir u₂)).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset hD1_sub hD2_sub),
          Finset.card_union_of_disjoint hdisj12, hDir_card u₁ hu₁H, hDir_card u₂ hu₂H]; omega
    rcases Finset.card_pos.mp hrem2 with ⟨u₃, hu₃_r⟩
    have hu₃P := (Finset.mem_sdiff.mp hu₃_r).1
    have hu₃_n12 := (Finset.mem_sdiff.mp hu₃_r).2
    have hu₃H := (Finset.mem_filter.mp hu₃P).1
    have hu₃_n1 : u₃ ∉ Dir u₁ := fun h => hu₃_n12 (Finset.mem_union_left _ h)
    have hu₃_n2 : u₃ ∉ Dir u₂ := fun h => hu₃_n12 (Finset.mem_union_right _ h)
    -- Three pairwise non-parallel 5-lines L1, L2, L3 subset S!
    rcases (Finset.mem_filter.mp hu₁P).2 with ⟨c₁, hc₁⟩
    rcases (Finset.mem_filter.mp hu₂P).2 with ⟨c₂, hc₂⟩
    rcases (Finset.mem_filter.mp hu₃P).2 with ⟨c₃, hc₃⟩
    let L1 := S.filter fun x => dot (perp u₁) x = c₁
    let L2 := S.filter fun x => dot (perp u₂) x = c₂
    let L3 := S.filter fun x => dot (perp u₃) x = c₃
    have hinter_le1 : ∀ a b : F2, a ∈ Half → b ∈ Half → b ∉ Dir a → ∀ ca cb : ZMod 5,
        ((S.filter fun x => dot (perp a) x = ca) ∩ (S.filter fun x => dot (perp b) x = cb)).card ≤ 1 := by
      intro a b ha hb hbn ca cb
      refine Finset.card_le_one.mpr ?_
      intro x hx y hy
      have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      have hy2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      have hd1 : dot (perp a) (x - y) = 0 := by rw [dot_sub_eq, hx1, hy1, sub_self]
      have hd2 : dot (perp b) (x - y) = 0 := by rw [dot_sub_eq, hx2, hy2, sub_self]
      rcases (dot_perp_eq_zero_iff (Half_ne_zero a ha)).mp hd1 with ⟨t, ht⟩
      rw [ht, dot_smul] at hd2
      have hne0 : dot (perp b) a ≠ 0 := by
        intro h0
        have hba : dot (perp a) b = 0 := by
          have : dot (perp a) b = -dot (perp b) a := by simp [dot, perp, pair, Fin.sum_univ_two]; ring
          rw [this, h0, neg_zero]
        exact hbn (Finset.mem_filter.mpr ⟨hb, hba⟩)
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have ht0 : t = 0 := (mul_eq_zero.mp hd2).resolve_right hne0
      rw [ht0, zero_smul] at ht
      linear_combination ht
    have hL1c : L1.card = 5 := hc₁
    have hL2c : L2.card = 5 := hc₂
    have hL3c : L3.card = 5 := hc₃
    have h12_le1 : (L1 ∩ L2).card ≤ 1 := hinter_le1 u₁ u₂ hu₁H hu₂H hu₂_n1 c₁ c₂
    have h13_le1 : (L1 ∩ L3).card ≤ 1 := hinter_le1 u₁ u₃ hu₁H hu₃H hu₃_n1 c₁ c₃
    have h23_le1 : (L2 ∩ L3).card ≤ 1 := hinter_le1 u₂ u₃ hu₂H hu₃H hu₃_n2 c₂ c₃
    have hu12 : (L1 ∪ L2).card ≥ 9 := by
      have h := Finset.card_union_add_card_inter L1 L2; omega
    have hinter_12_3 : ((L1 ∪ L2) ∩ L3).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      have h := Finset.card_union_le (L1 ∩ L3) (L2 ∩ L3)
      omega
    have hu123 : ((L1 ∪ L2) ∪ L3).card ≥ 12 := by
      have h := Finset.card_union_add_card_inter (L1 ∪ L2) L3; omega
    have hsubS : (L1 ∪ L2) ∪ L3 ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hleS := Finset.card_le_card hsubS
    omega
  -- Sum bound on each Dir u subset Par: sum_{v in Dir u} |E_v| >= 12!
  have hDir_sum_ge12 : ∀ u ∈ Par, 12 ≤ ∑ v ∈ Dir u, (Eset S v).card := by
    intro u huP
    have huH := (Finset.mem_filter.mp huP).1
    have hu0 := Half_ne_zero u huH
    let ℓ := perp u
    have hℓ : ℓ ≠ 0 := perp_ne_zero hu0
    -- Double-count ordered pairs (x, y) in S x S with dot l x = dot l y and x != y
    let K0 := (Finset.univ.erase (0 : F2)).filter fun v : F2 => dot ℓ v = 0
    have hK0_part : K0 = Dir u ∪ (Dir u).image Neg.neg := by
      ext v; simp only [K0, Dir, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hv0, hdv⟩
        rcases mem_Half_or_neg hv0 with hH | hnH
        · exact Or.inl ⟨hH, hdv⟩
        · exact Or.inr ⟨-v, ⟨hnH, by rw [dot_neg, hdv, neg_zero]⟩, neg_neg v⟩
      · rintro (⟨hvH, hdv⟩ | ⟨w, ⟨hwH, hdw⟩, rfl⟩)
        · exact ⟨Half_ne_zero v hvH, hdv⟩
        · exact ⟨neg_ne_zero.mpr (Half_ne_zero w hwH), by rw [dot_neg, hdw, neg_zero]⟩
    have hdisj_K : Disjoint (Dir u) ((Dir u).image Neg.neg) :=
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp Half_disjoint_neg (Finset.filter_subset _ _ h1)
          (Finset.image_subset_image (Finset.filter_subset _ _) h2)
    have h2sum : 2 * ∑ v ∈ Dir u, (Eset S v).card = ∑ v ∈ K0, (Eset S v).card := by
      rw [hK0_part, Finset.sum_union hdisj_K,
          Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
      have hneg : ∑ v ∈ Dir u, (Eset S (-v)).card = ∑ v ∈ Dir u, (Eset S v).card :=
        Finset.sum_congr rfl fun v _ => card_Eset_neg S v
      rw [hneg]; omega
    have hsum_cosets : ∑ v ∈ K0, (Eset S v).card =
        ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).card * ((S.filter fun x => dot ℓ x = r).card - 1) := by
      have hleft : ∑ v ∈ K0, (Eset S v).card = (K0.sigma fun v => Eset S v).card := (Finset.card_sigma _ _).symm
      have hright : ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).card * ((S.filter fun x => dot ℓ x = r).card - 1) =
          ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).offDiag.card := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [hleft, hright, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨dot ℓ p.2, (p.2, p.2 + p.1)⟩) ?_ ?_ ?_
      · intro ⟨v, x⟩ hp
        have hp' := Finset.mem_sigma.mp hp
        have hv' := Finset.mem_filter.mp hp'.1
        have hv0 := (Finset.mem_erase.mp hv'.1).1
        have hx' := Finset.mem_filter.mp hp'.2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hx'.1, rfl⟩,
           Finset.mem_filter.mpr ⟨hx'.2, by rw [dot_add, hv'.2, add_zero]⟩,
           fun h => hv0 (by linear_combination -h)⟩⟩
      · intro ⟨v₁, x₁⟩ _ ⟨v₂, x₂⟩ _ heq
        have hp2 : (x₁, x₁ + v₁) = (x₂, x₂ + v₂) := by
          have := congrArg Sigma.snd heq; simpa using this
        have hx : x₁ = x₂ := congrArg Prod.fst hp2
        have hv : x₁ + v₁ = x₂ + v₂ := congrArg Prod.snd hp2
        subst hx; have hvv : v₁ = v₂ := by linear_combination hv
        subst hvv; rfl
      · intro ⟨r, ⟨x, y⟩⟩ hp
        have hp' := Finset.mem_sigma.mp hp
        have hxy := Finset.mem_offDiag.mp hp'.2
        have hx' := Finset.mem_filter.mp hxy.1
        have hy' := Finset.mem_filter.mp hxy.2.1
        refine ⟨⟨y - x, x⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hxy.2.2), Finset.mem_univ _⟩,
             by rw [dot_sub_eq, hy'.2, hx'.2, sub_self]⟩,
           Finset.mem_filter.mpr ⟨hx'.1, by rw [add_sub_cancel]; exact hy'.1⟩⟩, ?_⟩
        ext
        · exact hx'.2
        · simp [add_sub_cancel]
    rcases (Finset.mem_filter.mp huP).2 with ⟨c₀, hc0⟩
    -- Shift by c0 so f 0 = 5 and f 1 + f 2 + f 3 + f 4 = 6 -> sum f(i)*(f(i)-1) >= 20 + 4 = 24!
    let f := fun i : ZMod 5 => (S.filter fun x => dot ℓ x = c₀ + i).card
    have hf0 : f 0 = 5 := by dsimp only [f]; rw [add_zero]; exact hc0
    have hfsum : f 0 + f 1 + f 2 + f 3 + f 4 = 11 := by
      have h1 := sum_coset_cards S ℓ; rw [hS11] at h1
      have h2 : ∑ i : ZMod 5, f i = ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).card :=
        Fintype.sum_equiv (Equiv.addLeft c₀) _ _ (fun _ => rfl)
      rw [h1] at h2
      have h5 : ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := sum_zmod5_nat f
      omega
    have hsum_f : ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).card * ((S.filter fun x => dot ℓ x = r).card - 1) =
        f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) + f 3 * (f 3 - 1) + f 4 * (f 4 - 1) := by
      have h1 : ∑ i : ZMod 5, f i * (f i - 1) =
          ∑ r : ZMod 5, (S.filter fun x => dot ℓ x = r).card * ((S.filter fun x => dot ℓ x = r).card - 1) :=
        Fintype.sum_equiv (Equiv.addLeft c₀) _ _ (fun _ => rfl)
      rw [← h1]; exact sum_zmod5_nat (fun i => f i * (f i - 1))
    have hge4_nat : ∀ a b c d : ℕ, a + b + c + d = 6 → 4 ≤ a * (a - 1) + b * (b - 1) + c * (c - 1) + d * (d - 1) := by
      intro a b c d hs
      have hlin : ∀ n : ℕ, 2 * n ≤ n * (n - 1) + 2 := fun n => by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k =>
            have hk : (k + 2) * (k + 2 - 1) = (k + 2) * (k + 1) := by rfl
            rw [hk]; nlinarith
      have ha := hlin a; have hb := hlin b; have hc := hlin c; have hd := hlin d; omega
    have hge24 : 24 ≤ f 0 * (f 0 - 1) + f 1 * (f 1 - 1) + f 2 * (f 2 - 1) + f 3 * (f 3 - 1) + f 4 * (f 4 - 1) := by
      have h4 := hge4_nat (f 1) (f 2) (f 3) (f 4) (by omega)
      rw [hf0]; omega
    omega
  -- Aggregate: 6 * Par.card <= sum_{u in Par} |E_u|!
  have hPar_sum : 6 * Par.card ≤ ∑ u ∈ Par, (Eset S u).card := by
    by_cases hp0 : Par.card = 0
    · rw [hp0]; omega
    rcases Finset.card_pos.mp (by omega : 0 < Par.card) with ⟨u₁, hu₁P⟩
    have hu₁H := (Finset.mem_filter.mp hu₁P).1
    have hD1_sub := hDir_sub_Par u₁ hu₁P
    have hD1_card := hDir_card u₁ hu₁H
    by_cases hp2 : Par = Dir u₁
    · rw [hp2, hD1_card]; have := hDir_sum_ge12 u₁ hu₁P; omega
    · have hrem_pos : 0 < (Par \ Dir u₁).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hD1_sub]
        have hlt : (Dir u₁).card < Par.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD1_sub, Ne.symm hp2⟩)
        omega
      rcases Finset.card_pos.mp hrem_pos with ⟨u₂, hu₂_r⟩
      have hu₂P := (Finset.mem_sdiff.mp hu₂_r).1
      have hu₂_n1 := (Finset.mem_sdiff.mp hu₂_r).2
      have hu₂H := (Finset.mem_filter.mp hu₂P).1
      have hD2_sub := hDir_sub_Par u₂ hu₂P
      have hdisj12 := hDir_disj u₁ hu₁H u₂ hu₂H hu₂_n1
      have hPar_eq : Par = Dir u₁ ∪ Dir u₂ := by
        refine (Finset.eq_of_subset_of_card_le (Finset.union_subset hD1_sub hD2_sub) ?_).symm
        rw [Finset.card_union_of_disjoint hdisj12, hD1_card, hDir_card u₂ hu₂H]; exact hPar_le4
      rw [hPar_eq, Finset.card_union_of_disjoint hdisj12, Finset.sum_union hdisj12, hD1_card, hDir_card u₂ hu₂H]
      have s1 := hDir_sum_ge12 u₁ hu₁P; have s2 := hDir_sum_ge12 u₂ hu₂P; omega
  -- Every u in Rem := Half \ Par has MaxLineLe3 (Eset S u)!
  let Rem := Half \ Par
  have hRem_max3 : ∀ u ∈ Rem, MaxLineLe3 (Eset S u) := by
    intro u huR m hm c
    have huH := (Finset.mem_sdiff.mp huR).1
    have hu_nP := (Finset.mem_sdiff.mp huR).2
    by_contra hgt
    have hge4 : 4 ≤ ((Eset S u).filter fun x => dot m x = c).card := by omega
    by_cases hdmu : dot m u = 0
    · -- Line is parallel to u: 4 shifts in ZMod 5 forces full 5-line -> contradicts u not in Par!
      have hu0 := Half_ne_zero u huH
      have hpp : perp (perp u) = -u := by funext i; fin_cases i <;> simp [perp, pair]
      have hm_orth : ∃ s : ZMod 5, m = s • perp u := by
        refine (dot_perp_eq_zero_iff (perp_ne_zero hu0)).mp ?_
        rw [hpp, dot_comm_F2, dot_neg, hdmu, neg_zero]
      rcases hm_orth with ⟨s, hs⟩
      have hs0 : s ≠ 0 := by intro h0; subst h0; rw [zero_smul] at hs; exact hm hs
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let c' := s⁻¹ * c
      have hline_eq : ∀ T : Finset F2, (T.filter fun x => dot m x = c) = (T.filter fun x => dot (perp u) x = c') := by
        intro T; ext x; simp only [Finset.mem_filter, hs, dot_smul_left]
        constructor
        · rintro ⟨hx, hd⟩; refine ⟨hx, ?_⟩
          dsimp only [c']; rw [← hd, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
        · rintro ⟨hx, hd⟩; refine ⟨hx, ?_⟩
          rw [hd]; dsimp only [c']; rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      rw [hline_eq] at hge4
      -- If S ∩ {dot (perp u) = c'} had card <= 4, there is a missing point a0, so Eset S u misses BOTH a0 and a0 - u -> card <= 3!
      have hfull5 : (S.filter fun x => dot (perp u) x = c').card = 5 := by
        by_contra hne5
        have hlt5 : (S.filter fun x => dot (perp u) x = c').card < 5 :=
          lt_of_le_of_ne (card_coset_le_five S (perp u) (perp_ne_zero hu0) c') hne5
        let C := Finset.univ.filter fun x : F2 => dot (perp u) x = c'
        have hmiss : 0 < (C \ (S.filter fun x => dot (perp u) x = c')).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ (Finset.subset_univ _)),
              card_dot_coset (perp u) (perp_ne_zero hu0) c']; omega
        rcases Finset.card_pos.mp hmiss with ⟨a₀, ha0⟩
        have ha0_C := (Finset.mem_sdiff.mp ha0).1
        have ha0_d : dot (perp u) a₀ = c' := (Finset.mem_filter.mp ha0_C).2
        have ha0_nS : a₀ ∉ S := fun h => (Finset.mem_sdiff.mp ha0).2 (Finset.mem_filter.mpr ⟨h, ha0_d⟩)
        have hsub3 : ((Eset S u).filter fun x => dot (perp u) x = c') ⊆ C \ {a₀, a₀ - u} := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hxE := Finset.mem_filter.mp hx'.1
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'.2⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ha0_nS (h ▸ hxE.1), fun h => ha0_nS ?_⟩
          have hxa0 : x + u = a₀ := by rw [h]; abel
          rw [← hxa0]; exact hxE.2
        have hpair_sub : ({a₀, a₀ - u} : Finset F2) ⊆ C := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ha0_C
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot_sub_eq, ha0_d, dot_perp_self, sub_zero]⟩
        have hne_a : a₀ ≠ a₀ - u := fun h => hu0 (by linear_combination h)
        have hle := Finset.card_le_card hsub3
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, card_dot_coset (perp u) (perp_ne_zero hu0) c',
            Finset.card_pair hne_a] at hle
        omega
      exact hu_nP (Finset.mem_filter.mpr ⟨huH, ⟨c', hfull5⟩⟩)
    · -- Transversal line: BOTH coset c and coset c + dot m u have >= 4 points of S -> contradicts h4B!
      have h1 : 4 ≤ (S.filter fun x => dot m x = c).card := le_trans hge4 (le_trans (card_coset_Eset_le S m u c) (min_le_left _ _))
      have h2 : 4 ≤ (S.filter fun x => dot m x = c + dot m u).card := le_trans hge4 (le_trans (card_coset_Eset_le S m u c) (min_le_right _ _))
      exact h4B m hm c (c + dot m u) (fun h => hdmu (by linear_combination -h)) ⟨h1, h2⟩
  -- Exact cancellation: 56 - 6 * Par.card <= sum_{Rem} |E_u| <= 55 - 6 * Par.card!
  have hsum55 : ∑ u ∈ Half, (Eset S u).card = 55 := by
    have h := two_mul_sum_Eset_Half S; rw [hS11] at h; omega
  have hRem_upper : ∑ u ∈ Rem, (Eset S u).card + 6 * Par.card ≤ 55 := by
    have hsplit : ∑ u ∈ Half, (Eset S u).card = (∑ u ∈ Par, (Eset S u).card) + ∑ u ∈ Rem, (Eset S u).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    omega
  let Rle4 := Rem.filter fun u => (Eset S u).card ≤ 4
  let Req5 := Rem.filter fun u => (Eset S u).card = 5
  let Rge6 := Rem.filter fun u => 6 ≤ (Eset S u).card
  have hsub_G4 : Rle4 ⊆ G4 := fun u hu => by
    have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu'.1).1, hu'.2, hRem_max3 u hu'.1⟩
  have hsub_G45 : Rle4 ∪ Req5 ⊆ G4 ∪ G5 := by
    refine Finset.union_subset (Finset.Subset.trans hsub_G4 Finset.subset_union_left) ?_
    intro u hu; have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu'.1).1, hu'.2, hRem_max3 u hu'.1⟩)
  have hd_45 : Disjoint Rle4 Req5 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
  have hd_45_6 : Disjoint (Rle4 ∪ Req5) Rge6 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have e2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h4 | h5
    · have e1 := (Finset.mem_filter.mp h4).2; omega
    · have e1 := (Finset.mem_filter.mp h5).2; omega
  have hRem_part : Rem = (Rle4 ∪ Req5) ∪ Rge6 := by
    ext u; simp only [Rle4, Req5, Rge6, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu; by_cases h4 : (Eset S u).card ≤ 4
      · exact Or.inl (Or.inl ⟨hu, h4⟩)
      · by_cases h5 : (Eset S u).card = 5
        · exact Or.inl (Or.inr ⟨hu, h5⟩)
        · exact Or.inr ⟨hu, by omega⟩
    · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  have hcard_part : Rle4.card + Req5.card + Rge6.card = 12 - Par.card := by
    have h1 : Rem.card = 12 - Par.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Half_card]
    rw [hRem_part, Finset.card_union_of_disjoint hd_45_6, Finset.card_union_of_disjoint hd_45] at h1
    exact h1
  have hSing_lt' : Sing.card < 2 := hSing_lt
  have hG4_lt' : G4.card < 4 := hG4_lt
  have hG45_lt' : (G4 ∪ G5).card < 7 := hG45_lt
  have ha_le3 : Rle4.card ≤ 3 := by have := Finset.card_le_card hsub_G4; omega
  have hab_le6 : Rle4.card + Req5.card ≤ 6 := by
    have := Finset.card_le_card hsub_G45
    rw [Finset.card_union_of_disjoint hd_45] at this; omega
  have hsum_Rle4 : 2 * Rle4.card ≤ (∑ u ∈ Rle4, (Eset S u).card) + 1 := by
    let R1 := Rle4.filter fun u => (Eset S u).card = 1
    have hR1_sub : R1 ⊆ Sing := fun u hu => by
      have hu' := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hu'.1).1).1, hu'.2⟩
    have hR1_le1 : R1.card ≤ 1 := by have := Finset.card_le_card hR1_sub; omega
    have hsp : ∑ u ∈ Rle4, (Eset S u).card = (∑ u ∈ R1, (Eset S u).card) + ∑ u ∈ Rle4 \ R1, (Eset S u).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hs1 : R1.card ≤ ∑ u ∈ R1, (Eset S u).card := by
      have h : ∑ u ∈ R1, 1 ≤ ∑ u ∈ R1, (Eset S u).card :=
        Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
      simpa using h
    have hs2 : 2 * (Rle4 \ R1).card ≤ ∑ u ∈ Rle4 \ R1, (Eset S u).card := by
      have h : ∑ u ∈ Rle4 \ R1, 2 ≤ ∑ u ∈ Rle4 \ R1, (Eset S u).card := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hu' := Finset.mem_sdiff.mp hu
        have hp := hDiff u (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu'.1).1).1
        have hne1 : (Eset S u).card ≠ 1 := fun h => hu'.2 (Finset.mem_filter.mpr ⟨hu'.1, h⟩)
        omega
      rw [Finset.sum_const, smul_eq_mul] at h; linarith only [h]
    have hcr : (Rle4 \ R1).card = Rle4.card - R1.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
    have hR1_le : R1.card ≤ Rle4.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hsum_Req5 : 5 * Req5.card = ∑ u ∈ Req5, (Eset S u).card := by
    have h : ∑ u ∈ Req5, (Eset S u).card = ∑ _u ∈ Req5, 5 :=
      Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
    rw [h, Finset.sum_const, smul_eq_mul]; ring
  have hsum_Rge6 : 6 * Rge6.card ≤ ∑ u ∈ Rge6, (Eset S u).card := by
    have h : ∑ u ∈ Rge6, 6 ≤ ∑ u ∈ Rge6, (Eset S u).card :=
      Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
    rw [Finset.sum_const, smul_eq_mul] at h; linarith only [h]
  have hRem_sum_split : ∑ u ∈ Rem, (Eset S u).card =
      (∑ u ∈ Rle4, (Eset S u).card) + (∑ u ∈ Req5, (Eset S u).card) + ∑ u ∈ Rge6, (Eset S u).card := by
    rw [hRem_part, Finset.sum_union hd_45_6, Finset.sum_union hd_45]
  omega

open Classical in
private lemma solve_k11 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 11)
    (hP2 : P2 ψ < 37 / 325) (hQ : Q ψ < 49 / 625)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hS11 : S.card = 11 := hcard
  have hDiff_E : ∀ u ∈ Half, 1 ≤ (Eset S u).card := by
    intro u hu
    rcases hDiff u (Half_ne_zero u hu) with ⟨x, hxu, hx⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩⟩
  have hno2_S : ∀ ℓ : F2, ℓ ≠ 0 → 4 ≤ (Finset.univ.filter fun c : ZMod 5 => (S.filter fun x => dot ℓ x = c).Nonempty).card := by
    intro ℓ hℓ
    have h := no_two_empty_lines ψ hψ hP2 hQ ℓ hℓ
    have heq : (Finset.univ.filter fun c : ZMod 5 => (S.filter fun x => dot ℓ x = c).Nonempty) =
        (Finset.univ.filter fun c : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ dot ℓ x = c) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, S]
    rw [heq]; exact h
  have hcomb :
      2 ≤ (Half.filter fun u => (Eset S u).card = 1).card ∨
      4 ≤ (Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)).card ∨
      7 ≤ ((Half.filter fun u => (Eset S u).card ≤ 4 ∧ MaxLineLe3 (Eset S u)) ∪
            (Half.filter fun u => (Eset S u).card = 5 ∧ MaxLineLe3 (Eset S u))).card := by
    by_cases h4A : ∃ ℓ : F2, ℓ ≠ 0 ∧ ∃ r₁ r₂ : ZMod 5, r₁ ≠ r₂ ∧
        4 ≤ (S.filter fun x => dot ℓ x = r₁).card ∧ 4 ≤ (S.filter fun x => dot ℓ x = r₂).card
    · exact Or.inr (k11_subcase4A S hS11 hno2_S h4A)
    · push Not at h4A
      exact k11_subcase4B S hS11 hDiff_E (fun ℓ hℓ r₁ r₂ hr ⟨h1, h2⟩ => Nat.not_le.mpr (h4A ℓ hℓ r₁ r₂ hr h1) h2)
  rcases exists_top4 ψ (by omega) with
    ⟨x₁, x₂, x₃, x₄, hx₁S, hx₂S, hx₃S, hx₄S, h12, h13, h14, h23, h24, h34, hmax1, hmax2, hmax3, hmax4⟩
  let M1 := ‖ψ x₁‖ ^ 2
  let M2 := ‖ψ x₂‖ ^ 2
  let M3 := ‖ψ x₃‖ ^ 2
  let M4 := ‖ψ x₄‖ ^ 2
  have hP2_top3 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + (1 - M1 - M2 - M3) ^ 2 / 8 ≤ P2 ψ := by
    have h1n : x₁ ∉ ({x₂, x₃} : Finset F2) := by simp [h12, h13]
    have h := P2_ge_of_subset ψ hψ {x₁, x₂, x₃} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by rw [Finset.card_insert_of_notMem h1n, Finset.card_pair h23]; omega)
    rw [Finset.sum_insert h1n, Finset.sum_pair h23, Finset.sum_insert h1n, Finset.sum_pair h23,
        Finset.card_insert_of_notMem h1n, Finset.card_pair h23, hcard] at h
    norm_num at h ⊢; linarith only [h]
  have hP2_top4 : M1 ^ 2 + M2 ^ 2 + M3 ^ 2 + M4 ^ 2 + (1 - M1 - M2 - M3 - M4) ^ 2 / 7 ≤ P2 ψ := by
    have h1n : x₁ ∉ ({x₂, x₃, x₄} : Finset F2) := by simp [h12, h13, h14]
    have h2n : x₂ ∉ ({x₃, x₄} : Finset F2) := by simp [h23, h24]
    have h := P2_ge_of_subset ψ hψ {x₁, x₂, x₃, x₄} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem h2n, Finset.card_pair h34]; omega)
    rw [Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair h34,
        Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair h34,
        Finset.card_insert_of_notMem h1n, Finset.card_insert_of_notMem h2n, Finset.card_pair h34, hcard] at h
    norm_num at h ⊢; linarith only [h]
  rcases hcomb with hSing | hG4 | hG45
  · -- Branch 1: >= 2 singletons -> close_k11_2singletons!
    rcases Finset.exists_subset_card_eq hSing with ⟨T, hTsub, hTcard⟩
    rcases pick_avoid T (diffRep x₁ x₂) (Finset.card_pos.mp (by omega)) with ⟨u₁, hu₁T, hu1_av⟩
    have hT1_card : (T.erase u₁).card = 1 := by rw [Finset.card_erase_of_mem hu₁T, hTcard]
    rcases Finset.card_eq_one.mp hT1_card with ⟨u₂, hT1_eq⟩
    have hu2_e : u₂ ∈ T.erase u₁ := by rw [hT1_eq]; simp
    have hne12 : u₁ ≠ u₂ := (Finset.mem_erase.mp hu2_e).1.symm
    have hTeq : T = {u₁, u₂} := by rw [← Finset.insert_erase hu₁T, hT1_eq]
    have hu₁ : u₁ ∈ Half := (Finset.mem_filter.mp (hTsub hu₁T)).1
    have hu₂ : u₂ ∈ Half := (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu2_e).2)).1
    have hc1 : (Eset S u₁).card = 1 := (Finset.mem_filter.mp (hTsub hu₁T)).2
    have hc2 : (Eset S u₂).card = 1 := (Finset.mem_filter.mp (hTsub (Finset.mem_erase.mp hu2_e).2)).2
    have hA1 : autocorr ψ u₁ ≤ M1 * M2 := extraPair_card_eq1_le ψ u₁ (M1 * M2) (by positivity) hc1 (edge_le_M1M2 hmax1 hmax2 hu₁)
    have hA2 : autocorr ψ u₂ ≤ M1 * M3 := extraPair_card_eq1_le ψ u₂ (M1 * M3) (by positivity) hc2
      (edge_le_M1M3 hmax1 hmax2 hmax3 hu₂ (hu1_av u₂ hu2_e))
    have hQ := Q_ge_of_subset_Half ψ hψ T (fun u hu => (Finset.mem_filter.mp (hTsub hu)).1) (by omega)
    rw [hTcard, hTeq, Finset.sum_pair hne12, Finset.sum_pair hne12] at hQ
    norm_num at hQ
    have hcl := close_k11_2singletons hP2_top3 hA1 hA2
    have hpQ := purity_ge_Q ψ
    linarith only [hpQ, hQ, hcl]
  · -- Branch 2: >= 4 shifts in G4 -> close_k11_4pairs_M2M3 / M1M4!
    rcases Finset.exists_subset_card_eq hG4 with ⟨T, hTsub, hTcard⟩
    rcases pick_avoid T (diffRep x₁ x₂) (Finset.card_pos.mp (by omega)) with ⟨u₁, hu₁T, hu1_av⟩
    let T₁ := T.erase u₁
    have hT1c : T₁.card = 3 := by rw [Finset.card_erase_of_mem hu₁T, hTcard]
    rcases pick_avoid T₁ (diffRep x₁ x₃) (Finset.card_pos.mp (by omega)) with ⟨u₂, hu₂T1, hu2_av⟩
    let T₂ := T₁.erase u₂
    have hT2c : T₂.card = 2 := by rw [Finset.card_erase_of_mem hu₂T1, hT1c]
    rcases pick_avoid T₂ (diffRep x₂ x₃) (Finset.card_pos.mp (by omega)) with ⟨u₃, hu₃T2, hu3_av⟩
    let T₃ := T₂.erase u₃
    have hT3c : T₃.card = 1 := by rw [Finset.card_erase_of_mem hu₃T2, hT2c]
    rcases Finset.card_eq_one.mp hT3c with ⟨u₄, hT3_eq⟩
    have hu₄T3 : u₄ ∈ T₃ := by rw [hT3_eq]; simp
    have hu₄T2 : u₄ ∈ T₂ := (Finset.mem_erase.mp hu₄T3).2
    have hu₄T1 : u₄ ∈ T₁ := (Finset.mem_erase.mp hu₄T2).2
    have hu₄T : u₄ ∈ T := (Finset.mem_erase.mp hu₄T1).2
    have hu₃T1 : u₃ ∈ T₁ := (Finset.mem_erase.mp hu₃T2).2
    have hu₃T : u₃ ∈ T := (Finset.mem_erase.mp hu₃T1).2
    have hu₂T : u₂ ∈ T := (Finset.mem_erase.mp hu₂T1).2
    have hTeq : T = {u₁, u₂, u₃, u₄} := by
      rw [← Finset.insert_erase hu₁T, show T.erase u₁ = T₁ from rfl,
          ← Finset.insert_erase hu₂T1, show T₁.erase u₂ = T₂ from rfl,
          ← Finset.insert_erase hu₃T2, show T₂.erase u₃ = T₃ from rfl, hT3_eq]
    have h1n : u₁ ∉ ({u₂, u₃, u₄} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₂T1).1.symm, (Finset.mem_erase.mp hu₃T1).1.symm, (Finset.mem_erase.mp hu₄T1).1.symm⟩
    have h2n : u₂ ∉ ({u₃, u₄} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₃T2).1.symm, (Finset.mem_erase.mp hu₄T2).1.symm⟩
    have hne34 : u₃ ≠ u₄ := (Finset.mem_erase.mp hu₄T3).1.symm
    have hTsubH : T ⊆ Half := fun u hu => (Finset.mem_filter.mp (hTsub hu)).1
    have hQ := Q_ge_of_subset_Half ψ hψ T hTsubH (by omega)
    have hp := purity_ge_Q_add_extra_subset ψ T hTsubH
    rw [hTcard, hTeq, Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair hne34,
        Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair hne34] at hQ
    rw [hTeq, Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_pair hne34] at hp
    norm_num at hQ
    have hG4m := fun {u} (hu : u ∈ T) => (Finset.mem_filter.mp (hTsub hu))
    have he1 := extraPair_card_le4 ψ u₁ (M1 * M2) (by positivity) (hG4m hu₁T).2.1 (hG4m hu₁T).2.2
      (edge_le_M1M2 hmax1 hmax2 (hG4m hu₁T).1)
    have he2 := extraPair_card_le4 ψ u₂ (M1 * M3) (by positivity) (hG4m hu₂T).2.1 (hG4m hu₂T).2.2
      (edge_le_M1M3 hmax1 hmax2 hmax3 (hG4m hu₂T).1 (hu1_av u₂ hu₂T1))
    have he3 := extraPair_card_le4 ψ u₃ (max (M2 * M3) (M1 * M4)) (by positivity) (hG4m hu₃T).2.1 (hG4m hu₃T).2.2
      (edge_le_max hmax1 hmax2 hmax3 hmax4 (hG4m hu₃T).1 (hu1_av u₃ hu₃T1) (hu2_av u₃ hu₃T2))
    have he4 := extraPair_card_le4 ψ u₄ (M1 * M4) (by positivity) (hG4m hu₄T).2.1 (hG4m hu₄T).2.2
      (edge_le_M1M4 hmax1 hmax2 hmax3 hmax4 (hG4m hu₄T).1 (hu1_av u₄ hu₄T1) (hu2_av u₄ hu₄T2) (hu3_av u₄ hu₄T3))
    by_cases hcmp : M1 * M4 ≤ M2 * M3
    · rw [max_eq_left hcmp] at he3
      have hcl := close_k11_4pairs_M2M3 (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂)
        (A3 := autocorr ψ u₃) (A4 := autocorr ψ u₄) hP2_top4
      linarith only [hp, hQ, he1, he2, he3, he4, hcl]
    · push Not at hcmp
      rw [max_eq_right (le_of_lt hcmp)] at he3
      have hcl := close_k11_4pairs_M1M4 (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂)
        (A3 := autocorr ψ u₃) (A4 := autocorr ψ u₄) hP2_top4
      linarith only [hp, hQ, he1, he2, he3, he4, hcl]
  · -- Branch 3: >= 7 shifts in G4 U G5 -> close_k11_7pairs_M2M3 / M1M4!
    rcases Finset.exists_subset_card_eq hG45 with ⟨T, hTsub, hTcard⟩
    rcases pick_avoid T (diffRep x₁ x₂) (Finset.card_pos.mp (by omega)) with ⟨u₁, hu₁T, hu1_av⟩
    let T₁ := T.erase u₁
    have hT1c : T₁.card = 6 := by rw [Finset.card_erase_of_mem hu₁T, hTcard]
    rcases pick_avoid T₁ (diffRep x₁ x₃) (Finset.card_pos.mp (by omega)) with ⟨u₂, hu₂T1, hu2_av⟩
    let T₂ := T₁.erase u₂
    have hT2c : T₂.card = 5 := by rw [Finset.card_erase_of_mem hu₂T1, hT1c]
    rcases pick_avoid T₂ (diffRep x₂ x₃) (Finset.card_pos.mp (by omega)) with ⟨u₃, hu₃T2, hu3_av⟩
    let T₃ := T₂.erase u₃
    have hT3c : T₃.card = 4 := by rw [Finset.card_erase_of_mem hu₃T2, hT2c]
    rcases Finset.card_pos.mp (by omega : 0 < T₃.card) with ⟨u₄, hu₄T3⟩
    have hT4c : (T₃.erase u₄).card = 3 := by rw [Finset.card_erase_of_mem hu₄T3, hT3c]
    rcases Finset.card_eq_three.mp hT4c with ⟨u₅, u₆, u₇, hne56, hne57, hne67, hT4_eq⟩
    have hu₅T4 : u₅ ∈ T₃.erase u₄ := by rw [hT4_eq]; simp
    have hu₆T4 : u₆ ∈ T₃.erase u₄ := by rw [hT4_eq]; simp
    have hu₇T4 : u₇ ∈ T₃.erase u₄ := by rw [hT4_eq]; simp
    have hu₅T3 : u₅ ∈ T₃ := (Finset.mem_erase.mp hu₅T4).2
    have hu₆T3 : u₆ ∈ T₃ := (Finset.mem_erase.mp hu₆T4).2
    have hu₇T3 : u₇ ∈ T₃ := (Finset.mem_erase.mp hu₇T4).2
    have hT3_sub_T2 : T₃ ⊆ T₂ := Finset.erase_subset _ _
    have hT2_sub_T1 : T₂ ⊆ T₁ := Finset.erase_subset _ _
    have hT1_sub_T : T₁ ⊆ T := Finset.erase_subset _ _
    have hTeq : T = {u₁, u₂, u₃, u₄, u₅, u₆, u₇} := by
      rw [← Finset.insert_erase hu₁T, show T.erase u₁ = T₁ from rfl,
          ← Finset.insert_erase hu₂T1, show T₁.erase u₂ = T₂ from rfl,
          ← Finset.insert_erase hu₃T2, show T₂.erase u₃ = T₃ from rfl,
          ← Finset.insert_erase hu₄T3, hT4_eq]
    have h5n : u₅ ∉ ({u₆, u₇} : Finset F2) := by simp [hne56, hne57]
    have h4n : u₄ ∉ ({u₅, u₆, u₇} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₅T4).1.symm, (Finset.mem_erase.mp hu₆T4).1.symm, (Finset.mem_erase.mp hu₇T4).1.symm⟩
    have h3n : u₃ ∉ ({u₄, u₅, u₆, u₇} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₄T3).1.symm, (Finset.mem_erase.mp hu₅T3).1.symm,
             (Finset.mem_erase.mp hu₆T3).1.symm, (Finset.mem_erase.mp hu₇T3).1.symm⟩
    have h2n : u₂ ∉ ({u₃, u₄, u₅, u₆, u₇} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₃T2).1.symm, (Finset.mem_erase.mp (hT3_sub_T2 hu₄T3)).1.symm,
             (Finset.mem_erase.mp (hT3_sub_T2 hu₅T3)).1.symm, (Finset.mem_erase.mp (hT3_sub_T2 hu₆T3)).1.symm,
             (Finset.mem_erase.mp (hT3_sub_T2 hu₇T3)).1.symm⟩
    have h1n : u₁ ∉ ({u₂, u₃, u₄, u₅, u₆, u₇} : Finset F2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.mem_erase.mp hu₂T1).1.symm, (Finset.mem_erase.mp (hT2_sub_T1 hu₃T2)).1.symm,
             (Finset.mem_erase.mp (hT2_sub_T1 (hT3_sub_T2 hu₄T3))).1.symm,
             (Finset.mem_erase.mp (hT2_sub_T1 (hT3_sub_T2 hu₅T3))).1.symm,
             (Finset.mem_erase.mp (hT2_sub_T1 (hT3_sub_T2 hu₆T3))).1.symm,
             (Finset.mem_erase.mp (hT2_sub_T1 (hT3_sub_T2 hu₇T3))).1.symm⟩
    have hG45m : ∀ u ∈ T, u ∈ Half ∧ (Eset S u).card ≤ 5 ∧ MaxLineLe3 (Eset S u) := fun u hu => by
      rcases Finset.mem_union.mp (hTsub hu) with h4 | h5
      · have h := Finset.mem_filter.mp h4; exact ⟨h.1, by omega, h.2.2⟩
      · have h := Finset.mem_filter.mp h5; exact ⟨h.1, by omega, h.2.2⟩
    have hTsubH : T ⊆ Half := fun u hu => (hG45m u hu).1
    have hQ := Q_ge_of_subset_Half ψ hψ T hTsubH (by omega)
    have hp := purity_ge_Q_add_extra_subset ψ T hTsubH
    rw [hTcard, hTeq, Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_insert h3n,
        Finset.sum_insert h4n, Finset.sum_insert h5n, Finset.sum_pair hne67,
        Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_insert h3n,
        Finset.sum_insert h4n, Finset.sum_insert h5n, Finset.sum_pair hne67] at hQ
    rw [hTeq, Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_insert h3n,
        Finset.sum_insert h4n, Finset.sum_insert h5n, Finset.sum_pair hne67] at hp
    norm_num at hQ
    have hu₂T := hT1_sub_T hu₂T1
    have hu₃T1 := hT2_sub_T1 hu₃T2; have hu₃T := hT1_sub_T hu₃T1
    have hu₄T2 := hT3_sub_T2 hu₄T3; have hu₄T1 := hT2_sub_T1 hu₄T2; have hu₄T := hT1_sub_T hu₄T1
    have hu₅T2 := hT3_sub_T2 hu₅T3; have hu₅T1 := hT2_sub_T1 hu₅T2; have hu₅T := hT1_sub_T hu₅T1
    have hu₆T2 := hT3_sub_T2 hu₆T3; have hu₆T1 := hT2_sub_T1 hu₆T2; have hu₆T := hT1_sub_T hu₆T1
    have hu₇T2 := hT3_sub_T2 hu₇T3; have hu₇T1 := hT2_sub_T1 hu₇T2; have hu₇T := hT1_sub_T hu₇T1
    have he1 := extraPair_card_le5 ψ u₁ (M1 * M2) (by positivity) (hG45m u₁ hu₁T).2.1 (hG45m u₁ hu₁T).2.2
      (edge_le_M1M2 hmax1 hmax2 (hG45m u₁ hu₁T).1)
    have he2 := extraPair_card_le5 ψ u₂ (M1 * M3) (by positivity) (hG45m u₂ hu₂T).2.1 (hG45m u₂ hu₂T).2.2
      (edge_le_M1M3 hmax1 hmax2 hmax3 (hG45m u₂ hu₂T).1 (hu1_av u₂ hu₂T1))
    have he3 := extraPair_card_le5 ψ u₃ (max (M2 * M3) (M1 * M4)) (by positivity) (hG45m u₃ hu₃T).2.1 (hG45m u₃ hu₃T).2.2
      (edge_le_max hmax1 hmax2 hmax3 hmax4 (hG45m u₃ hu₃T).1 (hu1_av u₃ hu₃T1) (hu2_av u₃ hu₃T2))
    have he4 := extraPair_card_le5 ψ u₄ (M1 * M4) (by positivity) (hG45m u₄ hu₄T).2.1 (hG45m u₄ hu₄T).2.2
      (edge_le_M1M4 hmax1 hmax2 hmax3 hmax4 (hG45m u₄ hu₄T).1 (hu1_av u₄ hu₄T1) (hu2_av u₄ hu₄T2) (hu3_av u₄ hu₄T3))
    have he5 := extraPair_card_le5 ψ u₅ (M1 * M4) (by positivity) (hG45m u₅ hu₅T).2.1 (hG45m u₅ hu₅T).2.2
      (edge_le_M1M4 hmax1 hmax2 hmax3 hmax4 (hG45m u₅ hu₅T).1 (hu1_av u₅ hu₅T1) (hu2_av u₅ hu₅T2) (hu3_av u₅ hu₅T3))
    have he6 := extraPair_card_le5 ψ u₆ (M1 * M4) (by positivity) (hG45m u₆ hu₆T).2.1 (hG45m u₆ hu₆T).2.2
      (edge_le_M1M4 hmax1 hmax2 hmax3 hmax4 (hG45m u₆ hu₆T).1 (hu1_av u₆ hu₆T1) (hu2_av u₆ hu₆T2) (hu3_av u₆ hu₆T3))
    have he7 := extraPair_card_le5 ψ u₇ (M1 * M4) (by positivity) (hG45m u₇ hu₇T).2.1 (hG45m u₇ hu₇T).2.2
      (edge_le_M1M4 hmax1 hmax2 hmax3 hmax4 (hG45m u₇ hu₇T).1 (hu1_av u₇ hu₇T1) (hu2_av u₇ hu₇T2) (hu3_av u₇ hu₇T3))
    by_cases hcmp : M1 * M4 ≤ M2 * M3
    · rw [max_eq_left hcmp] at he3
      have hcl := close_k11_7pairs_M2M3 (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂)
        (A3 := autocorr ψ u₃) (A4 := autocorr ψ u₄) (A5 := autocorr ψ u₅)
        (A6 := autocorr ψ u₆) (A7 := autocorr ψ u₇) hP2_top4
      linarith only [hp, hQ, he1, he2, he3, he4, he5, he6, he7, hcl]
    · push Not at hcmp
      rw [max_eq_right (le_of_lt hcmp)] at he3
      have hcl := close_k11_7pairs_M1M4 (A1 := autocorr ψ u₁) (A2 := autocorr ψ u₂)
        (A3 := autocorr ψ u₃) (A4 := autocorr ψ u₄) (A5 := autocorr ψ u₅)
        (A6 := autocorr ψ u₆) (A7 := autocorr ψ u₇) hP2_top4
      linarith only [hp, hQ, he1, he2, he3, he4, he5, he6, he7, hcl]

private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1.H2 := by
  classical
  intro ψ hψ h10 h11 hP2 hQ hDiff _ _ _ _
  have hP2' : P2 ψ < 37 / 325 := hP2
  have hQ' : Q ψ < 49 / 625 := hQ
  by_cases hcard10 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 10
  · exact solve_k10 ψ hψ hcard10 hDiff
  · exact solve_k11 ψ hψ (by omega) hP2' hQ' hDiff

end SupportTenElevenProof

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1.H2 :=
  SupportTenElevenProof.solution_aux
