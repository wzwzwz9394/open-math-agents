import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1

-- Step two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H1.R1.H1: support-9 boundary core
-- Credit: @PythonProgrammer77
-- Source: Fourier/Parseval and Gowers-U2 helper lemmas adapted from
--   https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H1.R1.lean (@justinehler)
-- Uses note #3203813 (@retiredrats): support-9 pigeonhole and unique-difference argument.

namespace SupportNineProof

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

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

private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]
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

private lemma autocorr_neg (ψ : F2 → ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by
      have h1 : (x + -u) + u = x := by abel
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ ((x + -u) + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [h1, mul_comm]

private lemma ft_ac (g : F2 → ℂ) (v : F2) :
    (∑ h : F2, ac g h * ω ^ (dot v h).val) =
      ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm : ((‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2 : ℝ) : ℂ) =
      (∑ y : F2, g y * ω ^ (dot v y).val) * star (∑ x : F2, g x * ω ^ (dot v x).val) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, star_sum, Finset.sum_mul]
  calc (∑ h : F2, ac g h * ω ^ (dot v h).val)
      = ∑ h : F2, ∑ x : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
        refine Finset.sum_congr rfl fun h _ => ?_
        unfold ac
        rw [Finset.sum_mul]
    _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := Finset.sum_comm
    _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Fintype.sum_equiv (Equiv.addLeft x)
          (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
          (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
          fun h => by
            have hsub : x + h - x = h := by abel
            change g (x + h) * star (g x) * ω ^ (dot v h).val =
              g (x + h) * star (g x) * ω ^ (dot v (x + h - x)).val
            rw [hsub]
    _ = ∑ y : F2, ∑ x : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
    _ = ∑ y : F2, g y * ω ^ (dot v y).val * ∑ x : F2, star (g x * ω ^ (dot v x).val) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul, star_omega_pow, ← dot_sub, omega_pow_add]
        ring

private lemma parseval_fourth (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4) = 25 * ∑ h : F2, ‖ac g h‖ ^ 2 := by
  have hpow : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    rw [ft_ac g v, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [hpow]
  exact parseval_F2 (ac g)

private lemma purity_eq_gowers (ψ : F2 → ℂ) :
    purity ψ = Q ψ +
      ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
        ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
  have hinner : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) =
        25 * ∑ h : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2,
        W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
      intro v
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    simp_rw [hrew]
    exact parseval_fourth _
  have hpurity_eq :
      purity ψ = ∑ u : F2, ∑ h : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * (∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4) = _
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  have hu0 : ∀ h : F2, ‖ac (fun x => star (ψ (x + 0)) * ψ x) h‖ ^ 2 = autocorr ψ h ^ 2 := by
    intro h
    have heq : ac (fun x => star (ψ (x + 0)) * ψ x) h = ((autocorr ψ h : ℝ) : ℂ) := by
      unfold ac autocorr
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∀ y : F2, star (ψ y) * ψ y = ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [add_zero, add_zero, hterm (x + h), hterm x, Complex.star_def, Complex.conj_ofReal]
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (autocorr_nonneg ψ h)]
  have hh0 : ∀ u : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) 0‖ ^ 2 = autocorr ψ u ^ 2 := by
    intro u
    have heq : ac (fun x => star (ψ (x + u)) * ψ x) 0 = ((autocorr ψ u : ℝ) : ℂ) := by
      unfold ac autocorr
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      have hnorm : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [add_zero, hnorm, norm_mul, norm_star, mul_pow]
      push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (autocorr_nonneg ψ u)]
  rw [hpurity_eq]
  rw [← Finset.add_sum_erase Finset.univ
    (fun u => ∑ h : F2, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) (Finset.mem_univ (0 : F2))]
  rw [← Finset.add_sum_erase Finset.univ
    (fun h => ‖ac (fun x => star (ψ (x + 0)) * ψ x) h‖ ^ 2) (Finset.mem_univ (0 : F2))]
  simp_rw [hu0, autocorr_zero]
  have hsplit_u :
      (∑ u ∈ Finset.univ.erase (0 : F2), ∑ h : F2,
          ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
        (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
          ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
            ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun h => ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) (Finset.mem_univ (0 : F2)), hh0 u]
  rw [hsplit_u]
  unfold Q
  ring

private lemma Q_ge_of_P2 (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 ≤ Q ψ := by
  have herase : ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u = 1 - P2 ψ := by
    have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
    rw [autocorr_zero, autocorr_sum ψ hψ] at h
    linarith
  have hcs : (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u) ^ 2 ≤
      ((Finset.univ.erase (0 : F2)).card : ℝ) *
        ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [herase, card_univ_erase_zero] at hcs
  have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
  rw [h24] at hcs
  unfold Q
  linarith

private lemma neg_ne_self_F2 {u : F2} (hu : u ≠ 0) : -u ≠ u := by
  intro h
  apply hu
  have h0 : ∀ z : ZMod 5, -z = z → z = 0 := by decide
  funext i
  exact h0 (u i) (congrFun h i)

private lemma two_smul_ne_zero_F2 {u : F2} (hu : u ≠ 0) : u + u ≠ 0 := by
  intro h
  apply hu
  have h0 : ∀ z : ZMod 5, z + z = 0 → z = 0 := by decide
  funext i
  exact h0 (u i) (congrFun h i)

private lemma three_smul_ne_zero_F2 {u : F2} (hu : u ≠ 0) : u + u + u ≠ 0 := by
  intro h
  apply hu
  have h0 : ∀ z : ZMod 5, z + z + z = 0 → z = 0 := by decide
  funext i
  exact h0 (u i) (congrFun h i)

private lemma four_smul_ne_zero_F2 {u : F2} (hu : u ≠ 0) : u + u + u + u ≠ 0 := by
  intro h
  apply hu
  have h0 : ∀ z : ZMod 5, z + z + z + z = 0 → z = 0 := by decide
  funext i
  exact h0 (u i) (congrFun h i)

/-- Every 2- or 3-element subset of F2 has a nonzero directed difference occurring uniquely. -/
private lemma exists_unique_diff_of_card_two_or_three (E : Finset F2)
    (hcard : E.card = 2 ∨ E.card = 3) :
    ∃ s : F2, s ≠ 0 ∧ ∃ x₀ ∈ E, x₀ + s ∈ E ∧ ∀ x ∈ E, x + s ∈ E → x = x₀ := by
  rcases hcard with h2 | h3
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    refine ⟨b - a, sub_ne_zero.mpr (Ne.symm hab), a, by simp, by simp [add_sub_cancel], ?_⟩
    intro x hx hxs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxs
    rcases hx with hEq | hEq
    · exact hEq
    · exfalso
      rw [hEq] at hxs
      have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      rcases hxs with hba | hbb
      · apply two_smul_ne_zero_F2 hd
        calc (b - a) + (b - a) = (b + (b - a)) - a := by abel
          _ = a - a := by rw [hba]
          _ = 0 := sub_self a
      · apply hd
        calc b - a = (b + (b - a)) - b := by abel
          _ = b - b := by rw [hbb]
          _ = 0 := sub_self b
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    let d : F2 := b - a
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    by_cases h1 : b + d = c
    · -- Arithmetic progression a, a+d, a+2d: difference 2d = d + d occurs only at a
      have hc_eq : c = a + d + d := by
        calc c = b + d := h1.symm
          _ = a + d + d := by simp [d]
      have hb_eq : b = a + d := by simp [d]
      refine ⟨d + d, two_smul_ne_zero_F2 hd, a, by simp, ?_, ?_⟩
      · have : a + (d + d) = c := by rw [hc_eq]; abel
        simp [this]
      · intro x hx hxs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxs
        rcases hx with hEq | hEq | hEq
        · exact hEq
        · exfalso
          rw [hEq, hb_eq, hc_eq] at hxs
          rcases hxs with heq | heq | heq
          · apply three_smul_ne_zero_F2 hd
            calc d + d + d = (a + d + (d + d)) - a := by abel
              _ = a - a := by rw [heq]
              _ = 0 := sub_self a
          · apply two_smul_ne_zero_F2 hd
            calc d + d = (a + d + (d + d)) - (a + d) := by abel
              _ = (a + d) - (a + d) := by rw [heq]
              _ = 0 := sub_self _
          · apply hd
            calc d = (a + d + (d + d)) - (a + d + d) := by abel
              _ = (a + d + d) - (a + d + d) := by rw [heq]
              _ = 0 := sub_self _
        · exfalso
          rw [hEq, hb_eq, hc_eq] at hxs
          rcases hxs with heq | heq | heq
          · apply four_smul_ne_zero_F2 hd
            calc d + d + d + d = (a + d + d + (d + d)) - a := by abel
              _ = a - a := by rw [heq]
              _ = 0 := sub_self a
          · apply three_smul_ne_zero_F2 hd
            calc d + d + d = (a + d + d + (d + d)) - (a + d) := by abel
              _ = (a + d) - (a + d) := by rw [heq]
              _ = 0 := sub_self _
          · apply two_smul_ne_zero_F2 hd
            calc d + d = (a + d + d + (d + d)) - (a + d + d) := by abel
              _ = (a + d + d) - (a + d + d) := by rw [heq]
              _ = 0 := sub_self _
    · by_cases h2 : c + d = a
      · -- Arithmetic progression c, c+d=a, c+2d=b: difference 2d occurs only at c
        have ha_eq : a = c + d := h2.symm
        have hb_eq : b = c + d + d := by
          calc b = a + d := by simp [d]
            _ = c + d + d := by rw [ha_eq]
        refine ⟨d + d, two_smul_ne_zero_F2 hd, c, by simp, ?_, ?_⟩
        · have : c + (d + d) = b := by rw [hb_eq]; abel
          simp [this]
        · intro x hx hxs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxs
          rcases hx with hEq | hEq | hEq
          · exfalso
            rw [hEq, ha_eq, hb_eq] at hxs
            rcases hxs with heq | heq | heq
            · apply two_smul_ne_zero_F2 hd
              calc d + d = (c + d + (d + d)) - (c + d) := by abel
                _ = (c + d) - (c + d) := by rw [heq]
                _ = 0 := sub_self _
            · apply hd
              calc d = (c + d + (d + d)) - (c + d + d) := by abel
                _ = (c + d + d) - (c + d + d) := by rw [heq]
                _ = 0 := sub_self _
            · apply three_smul_ne_zero_F2 hd
              calc d + d + d = (c + d + (d + d)) - c := by abel
                _ = c - c := by rw [heq]
                _ = 0 := sub_self _
          · exfalso
            rw [hEq, ha_eq, hb_eq] at hxs
            rcases hxs with heq | heq | heq
            · apply three_smul_ne_zero_F2 hd
              calc d + d + d = (c + d + d + (d + d)) - (c + d) := by abel
                _ = (c + d) - (c + d) := by rw [heq]
                _ = 0 := sub_self _
            · apply two_smul_ne_zero_F2 hd
              calc d + d = (c + d + d + (d + d)) - (c + d + d) := by abel
                _ = (c + d + d) - (c + d + d) := by rw [heq]
                _ = 0 := sub_self _
            · apply four_smul_ne_zero_F2 hd
              calc d + d + d + d = (c + d + d + (d + d)) - c := by abel
                _ = c - c := by rw [heq]
                _ = 0 := sub_self _
          · exact hEq
      · -- Neither b+d=c nor c+d=a: difference d occurs only at a
        refine ⟨d, hd, a, by simp, by simp [d], ?_⟩
        intro x hx hxs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxs
        rcases hx with hEq | hEq | hEq
        · exact hEq
        · exfalso
          rw [hEq] at hxs
          rcases hxs with hba | hbb | hbc'
          · apply two_smul_ne_zero_F2 hd
            calc d + d = (b + d) - a := by simp [d]; abel
              _ = a - a := by rw [hba]
              _ = 0 := sub_self a
          · apply hd
            calc d = (b + d) - b := by abel
              _ = b - b := by rw [hbb]
              _ = 0 := sub_self b
          · exact h1 hbc'
        · exfalso
          rw [hEq] at hxs
          rcases hxs with hca | hcb | hcc
          · exact h2 hca
          · apply hac
            calc a = b - d := by simp [d]
              _ = (c + d) - d := by rw [hcb]
              _ = c := by abel
          · apply hd
            calc d = (c + d) - c := by abel
              _ = c - c := by rw [hcc]
              _ = 0 := sub_self c

private lemma norm_ac_neg_shift (g : F2 → ℂ) (s : F2) : ‖ac g (-s)‖ = ‖ac g s‖ := by
  have hstar : ac g (-s) = star (ac g s) := by
    unfold ac
    rw [star_sum]
    exact Fintype.sum_equiv (Equiv.addRight (-s))
      (fun x => g (x + -s) * star (g x))
      (fun y => star (g (y + s) * star (g y)))
      fun x => by
        have h1 : (x + -s) + s = x := by abel
        change g (x + -s) * star (g x) = star (g ((x + -s) + s) * star (g (x + -s)))
        rw [h1, star_mul, star_star, mul_comm]
  rw [hstar, norm_star]

private lemma norm_ac_neg_u (ψ : F2 → ℂ) (u s : F2) :
    ‖ac (fun x => star (ψ (x + -u)) * ψ x) s‖ = ‖ac (fun x => star (ψ (x + u)) * ψ x) s‖ := by
  have hstar : ac (fun x => star (ψ (x + -u)) * ψ x) s =
      star (ac (fun x => star (ψ (x + u)) * ψ x) s) := by
    unfold ac
    rw [star_sum]
    exact Fintype.sum_equiv (Equiv.addRight (-u))
      (fun x => (star (ψ (x + s + -u)) * ψ (x + s)) * star (star (ψ (x + -u)) * ψ x))
      (fun y => star ((star (ψ (y + s + u)) * ψ (y + s)) * star (star (ψ (y + u)) * ψ y)))
      fun x => by
        have h1 : (x + -u) + s + u = x + s := by abel
        have h2 : (x + -u) + u = x := by abel
        have h3 : (x + -u) + s = x + s + -u := by abel
        change (star (ψ (x + s + -u)) * ψ (x + s)) * star (star (ψ (x + -u)) * ψ x) =
          star ((star (ψ ((x + -u) + s + u)) * ψ ((x + -u) + s)) *
            star (star (ψ ((x + -u) + u)) * ψ (x + -u)))
        rw [h1, h2, h3]
        simp only [star_mul, star_star]
        ring
  rw [hstar, norm_star]

/-- On a 9-element support, a shift u with a single starting point contradicts Q < 49/625. -/
private lemma no_singleton_shift (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hcard : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 9)
    (hP2 : P2 ψ < (37 / 325 : ℝ))
    (hQ : Q ψ < (49 / 625 : ℝ))
    {u : F2} (hu : u ≠ 0) :
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ≠ 1 := by
  intro h1
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hS_sum1 : ∑ x ∈ S, ‖ψ x‖ ^ 2 = 1 := by
    have hsub : ∑ x ∈ S, ‖ψ x‖ ^ 2 = ∑ x ∈ (Finset.univ : Finset F2), ‖ψ x‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      have h0 : ψ x = 0 := by
        by_contra hnz
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hsub]
    exact hψ
  have hS_sum2 : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ := by
    unfold P2
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : ψ x = 0 := by
      by_contra hnz
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hc_ge : (1 / 9 : ℝ) ≤ P2 ψ := by
    have hcs : (∑ x ∈ S, ‖ψ x‖ ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hS_sum1, hS_sum2, hcard] at hcs
    norm_num at hcs
    linarith
  rcases Finset.card_eq_one.mp h1 with ⟨x₀, hEu⟩
  have hx0_mem : x₀ ∈ Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0 := by
    rw [hEu]; exact Finset.mem_singleton_self x₀
  have hx0_nz : ψ x₀ ≠ 0 := (Finset.mem_filter.mp hx0_mem).2.1
  have hx0u_nz : ψ (x₀ + u) ≠ 0 := (Finset.mem_filter.mp hx0_mem).2.2
  have hAu_eq : autocorr ψ u = ‖ψ (x₀ + u)‖ ^ 2 * ‖ψ x₀‖ ^ 2 := by
    unfold autocorr
    rw [Finset.sum_eq_single x₀]
    · intro x _ hxne
      by_cases hpair : ψ x ≠ 0 ∧ ψ (x + u) ≠ 0
      · have hmem : x ∈ Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpair⟩
        rw [hEu, Finset.mem_singleton] at hmem
        exact absurd hmem hxne
      · push Not at hpair
        by_cases hx : ψ x = 0
        · simp [hx]
        · simp [hpair hx]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  -- Bound a = ‖ψ x₀‖^2, b = ‖ψ (x₀ + u)‖^2 via Cauchy-Schwarz on S \ {x₀, x₀ + u}
  have hx0_in_S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx0_nz⟩
  have hne_u : x₀ + u ≠ x₀ := by
    intro h
    apply hu
    calc u = (x₀ + u) - x₀ := by abel
      _ = x₀ - x₀ := by rw [h]
      _ = 0 := sub_self x₀
  have hx0u_in_S1 : x₀ + u ∈ S.erase x₀ :=
    Finset.mem_erase.mpr ⟨hne_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0u_nz⟩⟩
  let R := (S.erase x₀).erase (x₀ + u)
  have hR_card : R.card = 7 := by
    rw [Finset.card_erase_of_mem hx0u_in_S1, Finset.card_erase_of_mem hx0_in_S, hcard]
  let a := ‖ψ x₀‖ ^ 2
  let b := ‖ψ (x₀ + u)‖ ^ 2
  have hR_sum1 : ∑ x ∈ R, ‖ψ x‖ ^ 2 = 1 - a - b := by
    have h1' := Finset.add_sum_erase S (fun x => ‖ψ x‖ ^ 2) hx0_in_S
    have h2' := Finset.add_sum_erase (S.erase x₀) (fun x => ‖ψ x‖ ^ 2) hx0u_in_S1
    linarith
  have hR_sum2 : ∑ x ∈ R, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ - a ^ 2 - b ^ 2 := by
    have h1' := Finset.add_sum_erase S (fun x => (‖ψ x‖ ^ 2) ^ 2) hx0_in_S
    have h2' := Finset.add_sum_erase (S.erase x₀) (fun x => (‖ψ x‖ ^ 2) ^ 2) hx0u_in_S1
    linarith
  have hcsR : (∑ x ∈ R, ‖ψ x‖ ^ 2) ^ 2 ≤ (R.card : ℝ) * ∑ x ∈ R, (‖ψ x‖ ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hR_sum1, hR_sum2, hR_card] at hcsR
  have h7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7] at hcsR
  have hab_sq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have hs_lt : a + b < 13 / 45 := by
    have hq : (9 * (a + b) - 2) ^ 2 < (3 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (9 * (a + b) - 2)]
  have hAu_lt : autocorr ψ u < 169 / 8100 := by
    have hprod : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha_nn : 0 ≤ a := sq_nonneg _
    have hb_nn : 0 ≤ b := sq_nonneg _
    rw [hAu_eq]
    nlinarith
  -- Lower bound Q using A_u = A_{-u} and Cauchy-Schwarz on the remaining 22 shifts
  have hneg_ne0 : -u ≠ 0 := neg_ne_zero.mpr hu
  have hneg_ne : -u ≠ u := neg_ne_self_F2 hu
  let E := Finset.univ.erase (0 : F2)
  let T1 := E.erase u
  let T2 := T1.erase (-u)
  have hu_mem : u ∈ E := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
  have hneg_mem : -u ∈ T1 :=
    Finset.mem_erase.mpr ⟨hneg_ne, Finset.mem_erase.mpr ⟨hneg_ne0, Finset.mem_univ (-u)⟩⟩
  have hT2_card : T2.card = 22 := by
    rw [Finset.card_erase_of_mem hneg_mem, Finset.card_erase_of_mem hu_mem, card_univ_erase_zero]
  have hT2_sum1 : ∑ v ∈ T2, autocorr ψ v = 1 - P2 ψ - 2 * autocorr ψ u := by
    have hE : ∑ v ∈ E, autocorr ψ v = 1 - P2 ψ := by
      have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
      rw [autocorr_zero, autocorr_sum ψ hψ] at h
      linarith
    have h1' := Finset.add_sum_erase E (autocorr ψ) hu_mem
    have h2' := Finset.add_sum_erase T1 (autocorr ψ) hneg_mem
    rw [autocorr_neg] at h2'
    linarith
  have hT2_sum2 : ∑ v ∈ T2, autocorr ψ v ^ 2 =
      (∑ v ∈ E, autocorr ψ v ^ 2) - 2 * autocorr ψ u ^ 2 := by
    have h1' := Finset.add_sum_erase E (fun v => autocorr ψ v ^ 2) hu_mem
    have h2' := Finset.add_sum_erase T1 (fun v => autocorr ψ v ^ 2) hneg_mem
    rw [autocorr_neg] at h2'
    linarith
  have hcsT2 : (∑ v ∈ T2, autocorr ψ v) ^ 2 ≤ (T2.card : ℝ) * ∑ v ∈ T2, autocorr ψ v ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hT2_sum1, hT2_sum2, hT2_card] at hcsT2
  have h22 : ((22 : ℕ) : ℝ) = 22 := by norm_num
  rw [h22] at hcsT2
  have hQlb : P2 ψ ^ 2 + 4 * autocorr ψ u ^ 2 + (1 - P2 ψ - 2 * autocorr ψ u) ^ 2 / 11 ≤ Q ψ := by
    unfold Q
    linarith
  have hAu_nn : 0 ≤ autocorr ψ u := autocorr_nonneg ψ u
  -- Convex quadratic in (c, r) is > 49/625 for c >= 1/9 and r <= 169/8100
  have hpoly : (49 / 625 : ℝ) <
      P2 ψ ^ 2 + 4 * autocorr ψ u ^ 2 + (1 - P2 ψ - 2 * autocorr ψ u) ^ 2 / 11 := by
    have hgap_c : 0 ≤ P2 ψ - 1 / 9 := by linarith
    have hgap_r : 0 < 169 / 8100 - autocorr ψ u := by linarith
    have hid :
        (P2 ψ ^ 2 + 4 * autocorr ψ u ^ 2 + (1 - P2 ψ - 2 * autocorr ψ u) ^ 2 / 11) - 49 / 625 =
        (12 / 11 : ℝ) * (P2 ψ - 1 / 9) ^ 2 +
        (48 / 11 : ℝ) * (169 / 8100 - autocorr ψ u) ^ 2 -
        (4 / 11 : ℝ) * (P2 ψ - 1 / 9) * (169 / 8100 - autocorr ψ u) +
        (1519 / 22275 : ℝ) * (P2 ψ - 1 / 9) +
        (1048 / 7425 : ℝ) * (169 / 8100 - autocorr ψ u) +
        (13993 / 15035625 : ℝ) := by ring
    have hquad :
        0 ≤ (12 / 11 : ℝ) * (P2 ψ - 1 / 9) ^ 2 +
          (48 / 11 : ℝ) * (169 / 8100 - autocorr ψ u) ^ 2 -
          (4 / 11 : ℝ) * (P2 ψ - 1 / 9) * (169 / 8100 - autocorr ψ u) := by
      have : (12 / 11 : ℝ) * (P2 ψ - 1 / 9) ^ 2 +
          (48 / 11 : ℝ) * (169 / 8100 - autocorr ψ u) ^ 2 -
          (4 / 11 : ℝ) * (P2 ψ - 1 / 9) * (169 / 8100 - autocorr ψ u) =
        (12 / 11 : ℝ) * ((P2 ψ - 1 / 9) - (1 / 6 : ℝ) * (169 / 8100 - autocorr ψ u)) ^ 2 +
        (143 / 33 : ℝ) * (169 / 8100 - autocorr ψ u) ^ 2 := by ring
      rw [this]
      positivity
    linarith
  linarith

private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1.H1
  intro ψ hψ hcard hP2 hQ hDiff _ _ _ _
  let S : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hS_card : S.card = 9 := hcard
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  -- Minimum nonzero probability m = min_{x ∈ S} ‖ψ x‖^2
  obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := S.exists_min_image (fun x : F2 => ‖ψ x‖ ^ 2) hS_nonempty
  let m : ℝ := ‖ψ xmin‖ ^ 2
  have hm_nn : 0 ≤ m := sq_nonneg _
  have hm_le : ∀ x ∈ S, m ≤ ‖ψ x‖ ^ 2 := hxmin_le
  -- Bound P2 ψ in terms of m via Cauchy-Schwarz on S \ {xmin}
  have hS_sum1 : ∑ x ∈ S, ‖ψ x‖ ^ 2 = 1 := by
    have hsub : ∑ x ∈ S, ‖ψ x‖ ^ 2 = ∑ x ∈ (Finset.univ : Finset F2), ‖ψ x‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      have h0 : ψ x = 0 := by
        by_contra hnz
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hsub]
    exact hψ
  have hS_sum2 : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ := by
    unfold P2
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : ψ x = 0 := by
      by_contra hnz
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnz⟩)
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hP2_ge_m : m ^ 2 + (1 - m) ^ 2 / 8 ≤ P2 ψ := by
    let T := S.erase xmin
    have hT_card : T.card = 8 := by rw [Finset.card_erase_of_mem hxmin_mem, hS_card]
    have hT_sum1 : ∑ x ∈ T, ‖ψ x‖ ^ 2 = 1 - m := by
      have h := Finset.add_sum_erase S (fun x => ‖ψ x‖ ^ 2) hxmin_mem
      linarith
    have hT_sum2 : ∑ x ∈ T, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ - m ^ 2 := by
      have h := Finset.add_sum_erase S (fun x => (‖ψ x‖ ^ 2) ^ 2) hxmin_mem
      linarith
    have hcs : (∑ x ∈ T, ‖ψ x‖ ^ 2) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, (‖ψ x‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hT_sum1, hT_sum2, hT_card] at hcs
    have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [h8] at hcs
    linarith
  -- Pigeonhole over 24 nonzero shifts: ∑_{u ≠ 0} |E_u| = 9 * 8 = 72, so some u has |E_u| ≤ 3
  let Eu : F2 → Finset F2 := fun u => Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0
  have hsum_Eu : ∑ u ∈ Finset.univ.erase (0 : F2), (Eu u).card = 72 := by
    have hswap :
        (∑ u ∈ Finset.univ.erase (0 : F2), (Eu u).card) =
          ∑ x ∈ S, ((Finset.univ.erase (0 : F2)).filter (fun u : F2 => ψ (x + u) ≠ 0)).card := by
      simp_rw [Eu, Finset.card_filter]
      rw [Finset.sum_comm]
      have hsub :
          (∑ x : F2, ∑ u ∈ Finset.univ.erase (0 : F2),
            if ψ x ≠ 0 ∧ ψ (x + u) ≠ 0 then (1 : ℕ) else 0) =
          ∑ x ∈ S, ∑ u ∈ Finset.univ.erase (0 : F2),
            if ψ x ≠ 0 ∧ ψ (x + u) ≠ 0 then (1 : ℕ) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
        intro x _ hx
        have h0 : ψ x = 0 := by simpa [S] using hx
        simp [h0]
      rw [hsub]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxnz : ψ x ≠ 0 := (Finset.mem_filter.mp hx).2
      simp [hxnz]
    rw [hswap]
    have hconst : ∀ x ∈ S,
        ((Finset.univ.erase (0 : F2)).filter fun u : F2 => ψ (x + u) ≠ 0).card = 8 := by
      intro x hx
      have hbij :
          ((Finset.univ.erase (0 : F2)).filter fun u : F2 => ψ (x + u) ≠ 0).card =
            (S.erase x).card := by
        refine Finset.card_bij (fun u _ => x + u) ?_ ?_ ?_
        · intro u hu
          have h1 := Finset.mem_filter.mp hu
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp h1.1).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩
          intro hxu
          apply hu0
          calc u = (x + u) - x := by abel
            _ = x - x := by rw [hxu]
            _ = 0 := sub_self x
        · intro u₁ _ u₂ _ heq
          exact add_left_cancel heq
        · intro y hy
          have h1 := Finset.mem_erase.mp hy
          refine ⟨y - x, ?_, add_sub_cancel x y⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr h1.1,
            Finset.mem_univ _⟩, ?_⟩
          rw [add_sub_cancel]
          exact (Finset.mem_filter.mp h1.2).2
      rw [hbij, Finset.card_erase_of_mem hx, hS_card]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS_card]
    norm_num
  have hex_u : ∃ u ∈ Finset.univ.erase (0 : F2), (Eu u).card ≤ 3 := by
    by_contra h
    push Not at h
    have hge4 : ∀ u ∈ Finset.univ.erase (0 : F2), 4 ≤ (Eu u).card := fun u hu => h u hu
    have hsum_ge : 24 * 4 ≤ ∑ u ∈ Finset.univ.erase (0 : F2), (Eu u).card := by
      have := Finset.sum_le_sum hge4
      rw [Finset.sum_const, card_univ_erase_zero] at this
      simpa using this
    omega
  rcases hex_u with ⟨u, hu_mem, hu_le3⟩
  have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu_mem).1
  have hu_pos : 1 ≤ (Eu u).card := by
    rcases hDiff u hu0 with ⟨x, hxu, hx⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxu⟩⟩
  have hu_ne1 : (Eu u).card ≠ 1 :=
    no_singleton_shift ψ hψ hcard hP2 hQ hu0
  have hu_23 : (Eu u).card = 2 ∨ (Eu u).card = 3 := by omega
  -- Find a unique nonzero difference s in Eu u
  rcases exists_unique_diff_of_card_two_or_three (Eu u) hu_23 with
    ⟨s, hs0, x₀, hx0_Eu, hx0s_Eu, huniq⟩
  -- The single surviving term at (u, s) has squared norm >= m^4
  have hterm_ge : m ^ 4 ≤ ‖ac (fun x => star (ψ (x + u)) * ψ x) s‖ ^ 2 := by
    have hsingle :
        ac (fun x => star (ψ (x + u)) * ψ x) s =
          (star (ψ (x₀ + s + u)) * ψ (x₀ + s)) * star (star (ψ (x₀ + u)) * ψ x₀) := by
      unfold ac
      rw [Finset.sum_eq_single x₀]
      · intro x _ hxne
        by_cases hxE : x ∈ Eu u ∧ x + s ∈ Eu u
        · exact absurd (huniq x hxE.1 hxE.2) hxne
        · push Not at hxE
          by_cases h1 : x ∈ Eu u
          · have h2 : x + s ∉ Eu u := hxE h1
            have hnot : ¬ (ψ (x + s) ≠ 0 ∧ ψ (x + s + u) ≠ 0) := by
              intro hp
              exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
            by_cases ha : ψ (x + s) = 0
            · simp only [ha, mul_zero, zero_mul]
            · have hb : ψ (x + s + u) = 0 := by
                by_contra hbnz
                exact hnot ⟨ha, hbnz⟩
              simp only [hb, star_zero, zero_mul]
          · have hnot : ¬ (ψ x ≠ 0 ∧ ψ (x + u) ≠ 0) := by
              intro hp
              exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
            by_cases ha : ψ x = 0
            · simp only [ha, mul_zero, star_zero]
            · have hb : ψ (x + u) = 0 := by
                by_contra hbnz
                exact hnot ⟨ha, hbnz⟩
              simp only [hb, star_zero, zero_mul, mul_zero]
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    rw [hsingle]
    simp only [norm_mul, norm_star, mul_pow]
    have hm_of_nz : ∀ y : F2, ψ y ≠ 0 → m ≤ ‖ψ y‖ ^ 2 := fun y hy =>
      hm_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
    have hx0_pair : ψ x₀ ≠ 0 ∧ ψ (x₀ + u) ≠ 0 := (Finset.mem_filter.mp hx0_Eu).2
    have hx0s_pair : ψ (x₀ + s) ≠ 0 ∧ ψ (x₀ + s + u) ≠ 0 := (Finset.mem_filter.mp hx0s_Eu).2
    have h1 : m ≤ ‖ψ (x₀ + s + u)‖ ^ 2 := hm_of_nz _ hx0s_pair.2
    have h2 : m ≤ ‖ψ (x₀ + s)‖ ^ 2 := hm_of_nz _ hx0s_pair.1
    have h3 : m ≤ ‖ψ (x₀ + u)‖ ^ 2 := hm_of_nz _ hx0_pair.2
    have h4 : m ≤ ‖ψ x₀‖ ^ 2 := hm_of_nz _ hx0_pair.1
    have h12 : m * m ≤ ‖ψ (x₀ + s + u)‖ ^ 2 * ‖ψ (x₀ + s)‖ ^ 2 :=
      mul_le_mul h1 h2 hm_nn (sq_nonneg _)
    have h34 : m * m ≤ ‖ψ (x₀ + u)‖ ^ 2 * ‖ψ x₀‖ ^ 2 :=
      mul_le_mul h3 h4 hm_nn (sq_nonneg _)
    have h1234 := mul_le_mul h12 h34 (mul_nonneg hm_nn hm_nn) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have heq : m ^ 4 = (m * m) * (m * m) := by ring
    rw [heq]
    exact h1234
  -- Extract the 4 distinct off-axis terms (+-u, +-s)
  have hoff_ge : 4 * m ^ 4 ≤
      ∑ u' ∈ Finset.univ.erase (0 : F2), ∑ h' ∈ Finset.univ.erase (0 : F2),
        ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2 := by
    let E := Finset.univ.erase (0 : F2)
    have hneg_u_mem : -u ∈ E := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hu0, Finset.mem_univ _⟩
    have hs_mem : s ∈ E := Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩
    have hneg_s_mem : -s ∈ E := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hs0, Finset.mem_univ _⟩
    have hpair_u : ({u, -u} : Finset F2) ⊆ E := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu_mem
      · exact hneg_u_mem
    have hpair_s : ({s, -s} : Finset F2) ⊆ E := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hs_mem
      · exact hneg_s_mem
    have hsub_u :
        (∑ u' ∈ ({u, -u} : Finset F2), ∑ h' ∈ ({s, -s} : Finset F2),
          ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2) ≤
        ∑ u' ∈ E, ∑ h' ∈ E,
          ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2 := by
      calc (∑ u' ∈ ({u, -u} : Finset F2), ∑ h' ∈ ({s, -s} : Finset F2),
              ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2)
          ≤ ∑ u' ∈ ({u, -u} : Finset F2), ∑ h' ∈ E,
              ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2 := by
            refine Finset.sum_le_sum fun u' _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg hpair_s fun _ _ _ => sq_nonneg _
        _ ≤ ∑ u' ∈ E, ∑ h' ∈ E,
              ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair_u
              fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hne_u : u ≠ -u := (neg_ne_self_F2 hu0).symm
    have hne_s : s ≠ -s := (neg_ne_self_F2 hs0).symm
    have h4eq :
        (∑ u' ∈ ({u, -u} : Finset F2), ∑ h' ∈ ({s, -s} : Finset F2),
          ‖ac (fun x => star (ψ (x + u')) * ψ x) h'‖ ^ 2) =
        4 * ‖ac (fun x => star (ψ (x + u)) * ψ x) s‖ ^ 2 := by
      rw [Finset.sum_pair hne_u, Finset.sum_pair hne_s, Finset.sum_pair hne_s]
      rw [norm_ac_neg_shift, norm_ac_neg_shift, norm_ac_neg_u]
      ring
    linarith only [hsub_u, h4eq, hterm_ge]
  -- Final algebraic closure via quadratic tangents at c0 = 9/80 and m0 = 3/40
  have hpurity_lb : Q ψ + 4 * m ^ 4 ≤ purity ψ := by
    rw [purity_eq_gowers ψ]
    linarith only [hoff_ge]
  have hQ_lb : (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 ≤ Q ψ :=
    Q_ge_of_P2 ψ hψ
  have hc_tan :
      ((13 * (9 / 80 : ℝ) ^ 2 - 2 * (9 / 80) + 1) / 12) +
        (37 / 480 : ℝ) * (P2 ψ - 9 / 80) ≤
      (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 := by
    have hdiff : (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 -
        (((13 * (9 / 80 : ℝ) ^ 2 - 2 * (9 / 80) + 1) / 12) +
          (37 / 480 : ℝ) * (P2 ψ - 9 / 80)) =
      (13 / 12 : ℝ) * (P2 ψ - 9 / 80) ^ 2 := by ring
    have hsq : 0 ≤ (P2 ψ - 9 / 80) ^ 2 := sq_nonneg _
    linarith only [hdiff, hsq]
  have hm_tan : 4 * (2 * (3 / 40 : ℝ) ^ 2 * m ^ 2 - (3 / 40 : ℝ) ^ 4) ≤ 4 * m ^ 4 := by
    have hdiff : 4 * m ^ 4 - 4 * (2 * (3 / 40 : ℝ) ^ 2 * m ^ 2 - (3 / 40 : ℝ) ^ 4) =
      4 * (m ^ 2 - (3 / 40 : ℝ) ^ 2) ^ 2 := by ring
    have hsq : 0 ≤ (m ^ 2 - (3 / 40 : ℝ) ^ 2) ^ 2 := sq_nonneg _
    linarith only [hdiff, hsq]
  have hquad_pos :
      (49 / 625 : ℝ) ≤
        ((13 * (9 / 80 : ℝ) ^ 2 - 2 * (9 / 80) + 1) / 12) +
        (37 / 480 : ℝ) * (m ^ 2 + (1 - m) ^ 2 / 8 - 9 / 80) +
        4 * (2 * (3 / 40 : ℝ) ^ 2 * m ^ 2 - (3 / 40 : ℝ) ^ 4) := by
    have hdiff :
        (((13 * (9 / 80 : ℝ) ^ 2 - 2 * (9 / 80) + 1) / 12) +
          (37 / 480 : ℝ) * (m ^ 2 + (1 - m) ^ 2 / 8 - 9 / 80) +
          4 * (2 * (3 / 40 : ℝ) ^ 2 * m ^ 2 - (3 / 40 : ℝ) ^ 4)) - 49 / 625 =
        (843 / 6400 : ℝ) * (m - 185 / 2529) ^ 2 + 16027 / 606960000 := by ring
    have hsq : 0 ≤ (m - 185 / 2529) ^ 2 := sq_nonneg _
    linarith only [hdiff, hsq]
  linarith only [hpurity_lb, hQ_lb, hc_tan, hm_tan, hquad_pos, hP2_ge_m]

end SupportNineProof

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H1_R1.H1 :=
  SupportNineProof.solution_aux
