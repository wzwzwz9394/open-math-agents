import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1

-- Credit: @derek1403, @justinehler, @PythonProgrammer77
-- Complete proof of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H1.R1.H1
-- (|supp psi| = 13, maxLine(supp psi) <= 4):
-- 1. Proves by incidence double counting that every 13-point support with maxLine <= 4
--    and no two empty parallel lines falls into one of three affine-canonical families:
--    Case 1 (two parallel 4-lines), Case 0a (a direction with counts (4,3,3,3,0)),
--    or Case 0b (a direction with counts (4,3,3,2,1)).
-- 2. Verifies 40 sparse exact integer Hermitian degree-(2,2) diagonally-dominant Cholesky
--    certificates (spHermCheckSlice) covering all shift sets via affine subset inclusion.
-- 3. Exhaustively matches all 873 valid canonical grids to the 195 H1 affine orbits and
--    discharges every orbit via the harmonic-mean (mu, 1/4) master theorem for |supp| = 13.

namespace Support13H1Proof

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

/-! ### Section 1: Basic F2 arithmetic, Weyl Parseval, Gowers-U2, and AGL(2, 5) invariance -/

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private lemma pair_zero : pair 0 0 = (0 : F2) := by
  funext i; fin_cases i <;> rfl

private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl

private lemma card_F2 : Fintype.card F2 = 25 := by simp [F2]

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
      by_contra h; push Not at h; apply hz; funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma dot_sub (v x y : F2) : dot v x + (-dot v y) = dot v (x - y) := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring

private lemma parseval_F2 (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) = 25 * ∑ x : F2, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ v : F2, (∑ x : F2, g x * ω ^ (dot v x).val) *
          star (∑ y : F2, g y * ω ^ (dot v y).val))
      = ∑ v : F2, ∑ x : F2, ∑ y : F2, g x * star (g y) * ω ^ (dot v (x - y)).val := by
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
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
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

private noncomputable def W (ψ : F2 → ℂ) (u v : F2) : ℂ :=
  ∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x

private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2

private noncomputable def P4 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 4

private noncomputable def autocorr (ψ : F2 → ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2

private noncomputable def Q (ψ : F2 → ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2

private noncomputable def gShift (ψ : F2 → ℂ) (u : F2) : F2 → ℂ :=
  fun x => star (ψ (x + u)) * ψ x

private noncomputable def ac (g : F2 → ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)

private noncomputable def Aval (g : F2 → ℂ) : ℝ := ∑ x : F2, ‖g x‖ ^ 2

private noncomputable def Bval (g : F2 → ℂ) : ℝ := ∑ x : F2, (‖g x‖ ^ 2) ^ 2

private noncomputable def extraG (g : F2 → ℂ) : ℝ :=
  ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac g h‖ ^ 2

private lemma Aval_gShift (ψ : F2 → ℂ) (u : F2) : Aval (gShift ψ u) = autocorr ψ u := by
  unfold Aval gShift autocorr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, norm_star, mul_pow]

private lemma autocorr_neg (ψ : F2 → ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2) fun x => by
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ (x + -u + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [neg_add_cancel_right]; ring

private lemma sum_autocorr_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, autocorr ψ u) = 1 := by
  unfold autocorr
  rw [Finset.sum_comm]
  calc ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
      = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; rw [← hψ]
        exact Fintype.sum_equiv (Equiv.addLeft x)
          (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
    _ = 1 := by simp_rw [one_mul]; exact hψ

private lemma sum_autocorr_erase (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u) = 1 - P2 ψ := by
  have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
  have h0 : autocorr ψ 0 = P2 ψ := by
    unfold autocorr P2
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
  linarith [sum_autocorr_total ψ hψ]

private lemma sum_Bval_gShift (ψ : F2 → ℂ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) = P2 ψ ^ 2 - P4 ψ := by
  have htot : (∑ u : F2, Bval (gShift ψ u)) = P2 ψ ^ 2 := by
    have hterm : ∀ u x : F2, (‖gShift ψ u x‖ ^ 2) ^ 2 = (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      intro u x; unfold gShift; rw [norm_mul, norm_star]; ring
    unfold Bval; simp_rw [hterm]; rw [Finset.sum_comm]
    calc ∑ x : F2, ∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2
        = ∑ x : F2, (∑ u : F2, (‖ψ (x + u)‖ ^ 2) ^ 2) * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : F2, P2 ψ * (‖ψ x‖ ^ 2) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1; unfold P2
          exact Fintype.sum_equiv (Equiv.addLeft x)
            (fun u => (‖ψ (x + u)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl
      _ = P2 ψ ^ 2 := by rw [← Finset.mul_sum]; unfold P2; ring
  have h0 : Bval (gShift ψ 0) = P4 ψ := by
    unfold Bval gShift P4
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero, norm_mul, norm_star]; ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u => Bval (gShift ψ u)) (Finset.mem_univ (0 : F2))
  linarith

private lemma P4_ge_P2_sq_div (ψ : F2 → ℂ) (k : ℕ) (hk : 0 < k)
    (hcard : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ k) :
    P2 ψ ^ 2 / (k : ℝ) ≤ P4 ψ := by
  classical
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hP2 : ∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ := by
    unfold P2
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    have h0 : ψ x = 0 := by
      by_contra hne; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    simp [h0]
  have hcs : (∑ x ∈ S, (‖ψ x‖ ^ 2) ^ 2) ^ 2 ≤
      (S.card : ℝ) * ∑ x ∈ S, ((‖ψ x‖ ^ 2) ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hle : ∑ x ∈ S, ((‖ψ x‖ ^ 2) ^ 2) ^ 2 ≤ P4 ψ := by
    have h4 : ∀ x : F2, ((‖ψ x‖ ^ 2) ^ 2) ^ 2 = (‖ψ x‖ ^ 2) ^ 4 := fun x => by ring
    simp_rw [h4]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => by positivity
  have hP4_nn : 0 ≤ P4 ψ := Finset.sum_nonneg fun _ _ => by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcardR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
  rw [hP2] at hcs
  exact (div_le_iff₀ hk_pos).mpr (by nlinarith)

private lemma fourier_fourth_eq_sum_ac_sq (g : F2 → ℂ) :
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
            _ = g y * star (g x) * ω ^ (dot v (y - x)).val := by
                rw [← omega_pow_add, dot_sub]
      _ = ∑ x : F2, ∑ y : F2, g y * star (g x) * ω ^ (dot v (y - x)).val := Finset.sum_comm
      _ = ∑ x : F2, ∑ h : F2, g (x + h) * star (g x) * ω ^ (dot v h).val := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => g (x + h) * star (g x) * ω ^ (dot v h).val)
            (fun y => g y * star (g x) * ω ^ (dot v (y - x)).val)
            fun h => by simp [add_sub_cancel_left]).symm
      _ = ∑ h : F2, ac g h * ω ^ (dot v h).val := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by unfold ac; rw [Finset.sum_mul]
  have h4 : ∀ v : F2,
      ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        ‖∑ h : F2, ac g h * ω ^ (dot v h).val‖ ^ 2 := by
    intro v
    have h1 := congrArg norm (hsq v)
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
    have h2 : ‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 4 =
        (‖∑ x : F2, g x * ω ^ (dot v x).val‖ ^ 2) ^ 2 := by ring
    rw [h2, h1]
  simp_rw [h4]
  exact parseval_F2 (ac g)

private lemma ac_zero (g : F2 → ℂ) : ‖ac g 0‖ ^ 2 = Aval g ^ 2 := by
  have hsum : ac g 0 = ((Aval g : ℝ) : ℂ) := by
    unfold ac Aval
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ Aval g from Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma ac_gShift_zero (ψ : F2 → ℂ) (h : F2) :
    ‖ac (gShift ψ 0) h‖ ^ 2 = autocorr ψ h ^ 2 := by
  have hsum : ac (gShift ψ 0) h = ((autocorr ψ h : ℝ) : ℂ) := by
    unfold ac gShift autocorr
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_zero, add_zero, star_mul, star_star, Complex.ofReal_mul]
    have h1 : star (ψ (x + h)) * ψ (x + h) = ((‖ψ (x + h)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
  rw [hsum, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ autocorr ψ h from Finset.sum_nonneg fun _ _ => by positivity)]

private lemma purity_eq_Q_add_extra (ψ : F2 → ℂ) :
    purity ψ = Q ψ + ∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u) := by
  have hinner : ∀ u : F2,
      (∑ v : F2, ‖W ψ u v‖ ^ 4) = 25 * ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    intro u
    have hrew : ∀ v : F2, W ψ u v = ∑ x : F2, gShift ψ u x * ω ^ (dot v x).val := by
      intro v; unfold W gShift
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew]
    exact fourier_fourth_eq_sum_ac_sq (gShift ψ u)
  have hp : purity ψ = ∑ u : F2, ∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2 := by
    unfold purity
    change (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4 = _
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [hp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
  have hu0 : (∑ h : F2, ‖ac (gShift ψ 0) h‖ ^ 2) =
      P2 ψ ^ 2 + ∑ h ∈ Finset.univ.erase (0 : F2), autocorr ψ h ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2))]
    simp_rw [ac_gShift_zero]
    have h0 : autocorr ψ 0 = P2 ψ := by
      unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    rw [h0]
  have hune : ∀ u ∈ Finset.univ.erase (0 : F2),
      (∑ h : F2, ‖ac (gShift ψ u) h‖ ^ 2) = autocorr ψ u ^ 2 + extraG (gShift ψ u) := by
    intro u _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2)), ac_zero, Aval_gShift]
    rfl
  rw [hu0, Finset.sum_congr rfl hune, Finset.sum_add_distrib]
  unfold Q; ring

/-! ### AGL(2, 5) affine invariance -/

private def affMap (a b c d tx ty : ZMod 5) (x : F2) : F2 :=
  pair (a * x 0 + b * x 1 + tx) (c * x 0 + d * x 1 + ty)

private lemma affMap_add_sub (a b c d tx ty : ZMod 5) (x u : F2) :
    affMap a b c d tx ty (x + u) =
      affMap a b c d tx ty x + affMap a b c d 0 0 u := by
  funext i; fin_cases i <;> simp [affMap, pair] <;> ring

private def affEquiv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) : F2 ≃ F2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  refine
    { toFun := affMap a b c d tx ty
      invFun := fun y =>
        affMap (d * detInv) (-b * detInv) (-c * detInv) (a * detInv)
          (-(d * detInv * tx + (-b * detInv) * ty))
          (-((-c * detInv) * tx + a * detInv * ty)) y
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    · change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    · change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv

private lemma isNormalized_comp_aff (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl

private lemma ac_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h : F2) :
    ac (fun x => g (affMap a b c d tx ty x)) h = ac g (affMap a b c d 0 0 h) := by
  unfold ac
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => g (affMap a b c d tx ty (x + h)) * star (g (affMap a b c d tx ty x)))
    (fun y => g (y + affMap a b c d 0 0 h) * star (g y))
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]

private lemma Aval_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Aval (fun x => g (affMap a b c d tx ty x)) = Aval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖g (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖g y‖ ^ 2) fun _ => rfl

private lemma Bval_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Bval (fun x => g (affMap a b c d tx ty x)) = Bval g :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖g (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖g y‖ ^ 2) ^ 2) fun _ => rfl

private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]

private lemma extraG_comp_aff (g : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    extraG (fun x => g (affMap a b c d tx ty x)) = extraG g := by
  have htot : (∑ h : F2, ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) =
      ∑ h : F2, ‖ac g h‖ ^ 2 := by
    simp_rw [ac_comp_aff g a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun h => ‖ac g (affMap a b c d 0 0 h)‖ ^ 2) (fun h => ‖ac g h‖ ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun h => ‖ac (fun x => g (affMap a b c d tx ty x)) h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ (fun h => ‖ac g h‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : ‖ac (fun x => g (affMap a b c d tx ty x)) 0‖ ^ 2 = ‖ac g 0‖ ^ 2 := by
    rw [ac_zero, ac_zero, Aval_comp_aff g a b c d tx ty hdet]
  unfold extraG; linarith

private lemma P2_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl

private lemma autocorr_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]

private lemma Q_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Q (fun x => ψ (affMap a b c d tx ty x)) = Q ψ := by
  have htot : (∑ u : F2, autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) =
      ∑ u : F2, autocorr ψ u ^ 2 := by
    simp_rw [autocorr_comp_aff ψ a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => autocorr ψ (affMap a b c d 0 0 u) ^ 2) (fun u => autocorr ψ u ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr ψ u ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : autocorr (fun x => ψ (affMap a b c d tx ty x)) 0 = autocorr ψ 0 := by
    rw [autocorr_comp_aff ψ a b c d tx ty hdet 0, affMap_lin_zero]
  unfold Q
  rw [P2_comp_aff ψ a b c d tx ty hdet]
  rw [h0] at h1
  linarith

private lemma purity_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    purity (fun x => ψ (affMap a b c d tx ty x)) = purity ψ := by
  rw [purity_eq_Q_add_extra, purity_eq_Q_add_extra, Q_comp_aff ψ a b c d tx ty hdet]
  congr 1
  have hstep : ∀ u : F2,
      extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u) =
        extraG (gShift ψ (affMap a b c d 0 0 u)) := by
    intro u
    have hfun : gShift (fun x => ψ (affMap a b c d tx ty x)) u =
        fun x => gShift ψ (affMap a b c d 0 0 u) (affMap a b c d tx ty x) := by
      funext x; unfold gShift; dsimp only; rw [affMap_add_sub]
    rw [hfun]
    exact extraG_comp_aff (gShift ψ (affMap a b c d 0 0 u)) a b c d tx ty hdet
  have htot : (∑ u : F2, extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) =
      ∑ u : F2, extraG (gShift ψ u) := by
    simp_rw [hstep]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => extraG (gShift ψ (affMap a b c d 0 0 u)))
      (fun u => extraG (gShift ψ u)) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) u)) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => extraG (gShift ψ u)) (Finset.mem_univ (0 : F2))
  have h0 : extraG (gShift (fun x => ψ (affMap a b c d tx ty x)) 0) = extraG (gShift ψ 0) := by
    rw [hstep 0, affMap_lin_zero]
  linarith

private lemma supp_card_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    (Finset.univ.filter fun x : F2 => ψ (affMap a b c d tx ty x) ≠ 0).card =
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card := by
  classical
  let e := affEquiv a b c d tx ty hdet
  refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun x1 _ x2 _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]

private lemma full_diff_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    ∀ u : F2, u ≠ 0 → ∃ x : F2,
      ψ (affMap a b c d tx ty (x + u)) ≠ 0 ∧ ψ (affMap a b c d tx ty x) ≠ 0 := by
  intro u hu
  let eL := affEquiv a b c d 0 0 hdet
  let e := affEquiv a b c d tx ty hdet
  have hu' : affMap a b c d 0 0 u ≠ 0 := by
    intro h0; apply hu; apply eL.injective
    change affMap a b c d 0 0 u = affMap a b c d 0 0 0
    rw [h0, affMap_lin_zero]
  rcases hDiff (affMap a b c d 0 0 u) hu' with ⟨y, hy1, hy2⟩
  refine ⟨e.symm y, ?_, ?_⟩
  · rw [affMap_add_sub]
    change ψ (e (e.symm y) + affMap a b c d 0 0 u) ≠ 0
    rwa [e.apply_symm_apply]
  · change ψ (e (e.symm y)) ≠ 0
    rwa [e.apply_symm_apply]


/-! ### Section 2: Master Harmonic-Mean (mu, 1/4) Theorem for |supp| = 13 -/

private lemma purity_ge_harmonic_13 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 13)
    (w : F2 → ℝ) (hw_pos : ∀ u ∈ Finset.univ.erase (0 : F2), 0 < w u)
    (hshift : ∀ u ∈ Finset.univ.erase (0 : F2),
      extraG (gShift ψ u) + (1 / 4 : ℝ) * Bval (gShift ψ u) ≥
        (1 / w u - 2) * autocorr ψ u ^ 2)
    (hH : ∑ u ∈ Finset.univ.erase (0 : F2), w u ≤ (114551020 / 10000000 : ℝ)) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hP4 : P2 ψ ^ 2 / 13 ≤ P4 ψ := P4_ge_P2_sq_div ψ 13 (by norm_num) h13
  have hBsum : ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) ≤ (12 / 13 : ℝ) * P2 ψ ^ 2 := by
    rw [sum_Bval_gShift]; linarith
  have hsum_extra :
      (∑ u ∈ Finset.univ.erase (0 : F2), (1 / w u) * autocorr ψ u ^ 2) ≤
        2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
        (∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u)) +
        (1 / 4 : ℝ) * (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) := by
    have hle : ∑ u ∈ Finset.univ.erase (0 : F2), (1 / w u - 2) * autocorr ψ u ^ 2 ≤
        ∑ u ∈ Finset.univ.erase (0 : F2),
          (extraG (gShift ψ u) + (1 / 4 : ℝ) * Bval (gShift ψ u)) :=
      Finset.sum_le_sum fun u hu => hshift u hu
    have hexp : ∑ u ∈ Finset.univ.erase (0 : F2), (1 / w u - 2) * autocorr ψ u ^ 2 =
        (∑ u ∈ Finset.univ.erase (0 : F2), (1 / w u) * autocorr ψ u ^ 2) -
          2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    linarith
  set H := ∑ u ∈ Finset.univ.erase (0 : F2), w u
  set Sinv := ∑ u ∈ Finset.univ.erase (0 : F2), (1 / w u) * autocorr ψ u ^ 2
  have hH_pos : 0 < H := by
    have hne : (Finset.univ.erase (0 : F2)).Nonempty := by
      refine ⟨pair 1 0, Finset.mem_erase.mpr ⟨fun h0 => by
        have := congrFun h0 0; revert this; decide, Finset.mem_univ _⟩⟩
    exact Finset.sum_pos hw_pos hne
  have hCS : (1 - P2 ψ) ^ 2 ≤ H * Sinv := by
    have hsumA := sum_autocorr_erase ψ hψ
    have hnonneg : ∀ u ∈ Finset.univ.erase (0 : F2),
        0 ≤ (H * autocorr ψ u - (1 - P2 ψ) * w u) ^ 2 / w u :=
      fun u hu => div_nonneg (sq_nonneg _) (le_of_lt (hw_pos u hu))
    have hsum_nn := Finset.sum_nonneg hnonneg
    have hident :
        ∑ u ∈ Finset.univ.erase (0 : F2), (H * autocorr ψ u - (1 - P2 ψ) * w u) ^ 2 / w u =
          H ^ 2 * Sinv - H * (1 - P2 ψ) ^ 2 := by
      have hterm : ∀ u ∈ Finset.univ.erase (0 : F2),
          (H * autocorr ψ u - (1 - P2 ψ) * w u) ^ 2 / w u =
            H ^ 2 * ((1 / w u) * autocorr ψ u ^ 2) - 2 * H * (1 - P2 ψ) * autocorr ψ u +
              (1 - P2 ψ) ^ 2 * w u := by
        intro u hu
        have hw0 : w u ≠ 0 := ne_of_gt (hw_pos u hu)
        field_simp [hw0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsumA]
      ring
    rw [hident] at hsum_nn
    nlinarith
  have hp_lb : (10 / 13 : ℝ) * P2 ψ ^ 2 + Sinv ≤ purity ψ := by
    rw [purity_eq_Q_add_extra]; unfold Q; linarith
  have hSinv_lb : (1 - P2 ψ) ^ 2 ≤ (114551020 / 10000000 : ℝ) * Sinv := by
    have hSinv_nn : 0 ≤ Sinv := Finset.sum_nonneg fun u hu =>
      mul_nonneg (div_nonneg zero_le_one (le_of_lt (hw_pos u hu))) (sq_nonneg _)
    nlinarith
  have hquad :
      (49 / 625 : ℝ) * (114551020 / 10000000 : ℝ) ≤
        (10 / 13 : ℝ) * (114551020 / 10000000 : ℝ) * P2 ψ ^ 2 + (1 - P2 ψ) ^ 2 := by
    have hsq : 0 ≤ ((10 * 114551020 / 130000000 + 1 : ℝ) * P2 ψ - 1) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

/-! ### Section 3: Universal elementary extraG + (1/4) B >= mu A^2 lemmas -/

private lemma extraG_nonneg (g : F2 → ℂ) : 0 ≤ extraG g :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma extraG_triv (E : Finset F2) (hE : 0 < E.card) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / (4 * (E.card : ℝ))) * Aval g ^ 2 := by
  have hA : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g := by
    unfold Aval
    refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
  have hcs : (∑ x ∈ E, ‖g x‖ ^ 2) ^ 2 ≤ (E.card : ℝ) * ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hB : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 ≤ Bval g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun _ _ _ => sq_nonneg _
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE
  rw [hA] at hcs
  have h1 : Aval g ^ 2 / (E.card : ℝ) ≤ Bval g := (div_le_iff₀ hE_pos).mpr (by nlinarith)
  have h2 : (1 / (4 * (E.card : ℝ))) * Aval g ^ 2 = (1 / 4 : ℝ) * (Aval g ^ 2 / (E.card : ℝ)) := by
    ring
  linarith [extraG_nonneg g]

private lemma ac_unique_term (E : Finset F2) (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0)
    (x y : F2) (_hxy : x ≠ y)
    (huniq : ∀ a ∈ E, ∀ b ∈ E, a - b = x - y → a = x ∧ b = y) :
    ‖ac g (x - y)‖ ^ 2 = ‖g x‖ ^ 2 * ‖g y‖ ^ 2 := by
  have hsum : ac g (x - y) = g x * star (g y) := by
    unfold ac
    rw [Finset.sum_eq_single y]
    · simp [add_sub_cancel]
    · intro b _ hby
      by_cases hb : b ∈ E
      · by_cases hba : b + (x - y) ∈ E
        · exfalso
          have hsub : (b + (x - y)) - b = x - y := by abel
          exact hby (huniq (b + (x - y)) hba b hb hsub).2
        · simp [hsupp _ hba]
      · simp [hsupp _ hb]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [hsum, norm_mul, norm_star, mul_pow]

-- Helper: unique difference pair (x, y) contributes ‖g x‖^2 * ‖g y‖^2 to ‖ac g (x - y)‖^2.
-- Hence summing over distinct pairs in a G1-clique C gives sum_{x != y in C} b_x b_y!
private lemma extraG_clique_cover (E : Finset F2) (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0)
    (c : ℕ) (hc : 0 < c) (col : F2 → Fin c)
    (huniq : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → col x = col y →
      ∀ a ∈ E, ∀ b ∈ E, a - b = x - y → a = x ∧ b = y) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / (4 * (c : ℝ))) * Aval g ^ 2 := by
  classical
  -- Map each ordered pair (x, y) with x, y in E, x != y, col x = col y to h = x - y != 0.
  -- This map is INJECTIVE on such pairs because of huniq!
  let P : Finset (F2 × F2) :=
    (E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ col p.1 = col p.2
  have hsub : P.image (fun p => p.1 - p.2) ⊆ Finset.univ.erase (0 : F2) := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨p, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hp.2.1, Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun p : F2 × F2 => p.1 - p.2) P := by
    intro p1 hp1 p2 hp2 heq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    have := huniq p2.1 hp2.1.1 p2.2 hp2.1.2 hp2.2.1 hp2.2.2 p1.1 hp1.1.1 p1.2 hp1.1.2 heq
    exact Prod.ext this.1 this.2
  have hex_ge : ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2 ≤ extraG g := by
    calc ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2
        = ∑ p ∈ P, ‖ac g (p.1 - p.2)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [P, Finset.mem_filter, Finset.mem_product] at hp
          exact (ac_unique_term E g hsupp p.1 p.2 hp.2.1
            (huniq p.1 hp.1.1 p.2 hp.1.2 hp.2.1 hp.2.2)).symm
      _ = ∑ h ∈ P.image (fun p => p.1 - p.2), ‖ac g h‖ ^ 2 :=
          (Finset.sum_image (f := fun h => ‖ac g h‖ ^ 2) hinj).symm
      _ ≤ extraG g := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  -- Partition E into color classes C_r = E.filter (col · = r)
  let C : Fin c → Finset F2 := fun r => E.filter fun x => col x = r
  have hsum_P : ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2 =
      ∑ r : Fin c, ((∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 - ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2) := by
    have hP_eq : ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2 =
        ∑ x ∈ E, ∑ y ∈ E, if x ≠ y ∧ col x = col y then ‖g x‖ ^ 2 * ‖g y‖ ^ 2 else 0 := by
      simp only [P, Finset.sum_filter, Finset.sum_product]
    have hR_eq : ∀ r : Fin c,
        (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 - ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, if x ≠ y ∧ col x = r ∧ col y = r then ‖g x‖ ^ 2 * ‖g y‖ ^ 2 else 0 := by
      intro r
      have hsq : (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, if col x = r ∧ col y = r then ‖g x‖ ^ 2 * ‖g y‖ ^ 2 else 0 := by
        rw [sq, Finset.sum_mul]; simp only [C, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : col x = r
        · simp only [hx, true_and, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        · simp [hx]
      have hdiag : ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, if x = y ∧ col x = r ∧ col y = r then ‖g x‖ ^ 2 * ‖g y‖ ^ 2 else 0 := by
        simp only [C, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · by_cases hxr : col x = r <;> simp [hxr, sq]
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro h; exact absurd hx h
      rw [hsq, hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> by_cases hxr : col x = r <;> by_cases hyr : col y = r <;>
        simp [hxy, hxr, hyr]
    rw [hP_eq]; simp_rw [hR_eq]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (col x)]
    · by_cases hxy : x = y <;> by_cases hcc : col x = col y <;> simp [hxy, hcc, eq_comm]
    · intro r _ hrc; simp [Ne.symm hrc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_A : ∑ r : Fin c, ∑ x ∈ C r, ‖g x‖ ^ 2 = Aval g := by
    have hA : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g := by
      unfold Aval
      refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
    rw [← hA]
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (col x)) _
  have hsum_B : ∑ r : Fin c, ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2 = Bval g := by
    have hB : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g := by
      unfold Bval
      refine Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
    rw [← hB]
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (col x)) _
  have hpart : (1 / 4 : ℝ) * ∑ r : Fin c, (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 ≤
      extraG g + (1 / 4 : ℝ) * Bval g := by
    have hle1 : ∑ r : Fin c, (1 / 4 : ℝ) * (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 ≤
        ∑ r : Fin c, (((∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 - ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2) +
          (1 / 4 : ℝ) * ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hsq_le : ∑ x ∈ C r, (‖g x‖ ^ 2) ^ 2 ≤ (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => sq_nonneg _
      linarith
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_B, ← hsum_P] at hle1
    linarith
  have hcs : (∑ r : Fin c, ∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 ≤
      (c : ℝ) * ∑ r : Fin c, (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin c)))
      (f := fun r => ∑ x ∈ C r, ‖g x‖ ^ 2)
    simpa using h
  rw [hsum_A] at hcs
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdiv : Aval g ^ 2 / (c : ℝ) ≤ ∑ r : Fin c, (∑ x ∈ C r, ‖g x‖ ^ 2) ^ 2 :=
    (div_le_iff₀ hc_pos).mpr (by nlinarith)
  have hrew : (1 / (4 * (c : ℝ))) * Aval g ^ 2 = (1 / 4 : ℝ) * (Aval g ^ 2 / (c : ℝ)) := by ring
  linarith

private lemma extraG_unique_all (E : Finset F2) (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0)
    (huniq : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ a ∈ E, ∀ b ∈ E, a - b = x - y → a = x ∧ b = y) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h := extraG_clique_cover E g hsupp 1 (by norm_num) (fun _ => ⟨0, by norm_num⟩)
    (fun x hx y hy hne _ => huniq x hx y hy hne)
  norm_num at h; exact h

-- External-point induction: if z in E has unique differences z - y (and y - z) for all y in E \ {z},

private lemma extraG_of_card_le_two (E : Finset F2) (h2 : E.card ≤ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  refine extraG_unique_all E g hsupp ?_
  intro x hx y hy hxy a ha b hb hab
  have hE_eq : E = {x, y} := by
    have hsub : ({x, y} : Finset F2) ⊆ E := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc : ({x, y} : Finset F2).card = 2 := Finset.card_pair hxy
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hE_eq] at ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exfalso; exact hxy (sub_eq_zero.mp (by simpa using hab.symm))
  · exact ⟨rfl, rfl⟩
  · exfalso
    have h2z : (2 : ZMod 5) * (a 0 - b 0) = 0 ∧ (2 : ZMod 5) * (a 1 - b 1) = 0 := by
      have h0 := congrFun hab 0; have h1 := congrFun hab 1
      simp only [Pi.sub_apply] at h0 h1
      exact ⟨by linear_combination h0, by linear_combination h1⟩
    have h2ne : (2 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply hxy; funext i; fin_cases i
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp h2z.1).resolve_left h2ne)).symm
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp h2z.2).resolve_left h2ne)).symm
  · exfalso; exact hxy (sub_eq_zero.mp (by simpa using hab.symm))


private lemma extraG_three_ap (a d : F2) (hd : d ≠ 0) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ≠ a → x ≠ a + d → x ≠ a + (2 : ZMod 5) • d → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (5 / 28 : ℝ) * Aval g ^ 2 := by
  have hd_nz : ∀ c : ZMod 5, c ≠ 0 → c • d ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro c hc h0; apply hd; funext i
    have hi := congrFun h0 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  let x0 := a; let x1 := a + d; let x2 := a + (2 : ZMod 5) • d
  have h01 : x0 ≠ x1 := fun h => hd (by
    have := congrArg (· - a) h; simp [x0, x1] at this; exact this.symm)
  have h02 : x0 ≠ x2 := fun h => hd_nz 2 (by decide) (by
    have := congrArg (· - a) h; simp [x0, x2] at this; exact this.symm)
  have h12 : x1 ≠ x2 := fun h => hd (by
    have := congrArg (· - a - d) h
    have h2 : (2 : ZMod 5) • d - d = d := by funext i; simp; ring
    simpa [x1, x2, add_sub_cancel_left, h2] using this.symm)
  have hE_eq : ∀ f : F2 → ℝ, (∀ x : F2, x ≠ x0 → x ≠ x1 → x ≠ x2 → f x = 0) →
      ∑ x : F2, f x = f x0 + f x1 + f x2 := by
    intro f hf
    let S : Finset F2 := {x0, x1, x2}
    have hsub : ∑ x : F2, f x = ∑ x ∈ S, f x := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2.1 hx.2.2
    rw [hsub, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]; ring
  have hA : Aval g = ‖g x0‖ ^ 2 + ‖g x1‖ ^ 2 + ‖g x2‖ ^ 2 := by
    unfold Aval; exact hE_eq _ fun x h0 h1 h2 => by simp [hsupp x h0 h1 h2]
  have hB : Bval g = (‖g x0‖ ^ 2) ^ 2 + (‖g x1‖ ^ 2) ^ 2 + (‖g x2‖ ^ 2) ^ 2 := by
    unfold Bval; exact hE_eq _ fun x h0 h1 h2 => by simp [hsupp x h0 h1 h2]
  -- Four distinct nonzero shifts: d, -d, 2•d, -(2•d)
  have hs_ne : ∀ c1 c2 : ZMod 5, c1 ≠ c2 → c1 • d ≠ c2 • d := fun c1 c2 hne heq =>
    hd_nz (c1 - c2) (sub_ne_zero.mpr hne) (by rw [sub_smul, sub_eq_zero]; exact heq)
  let h1 := d; let h2 := (-1 : ZMod 5) • d; let h3 := (2 : ZMod 5) • d; let h4 := (-2 : ZMod 5) • d
  have h_h1 : h1 = (1 : ZMod 5) • d := by simp [h1]
  have hne01 : h1 ≠ 0 := hd
  have hne02 : h2 ≠ 0 := hd_nz (-1) (by decide)
  have hne03 : h3 ≠ 0 := hd_nz 2 (by decide)
  have hne04 : h4 ≠ 0 := hd_nz (-2) (by decide)
  have h12s : h1 ≠ h2 := by rw [h_h1]; exact hs_ne 1 (-1) (by decide)
  have h13s : h1 ≠ h3 := by rw [h_h1]; exact hs_ne 1 2 (by decide)
  have h14s : h1 ≠ h4 := by rw [h_h1]; exact hs_ne 1 (-2) (by decide)
  have h23s : h2 ≠ h3 := hs_ne (-1) 2 (by decide)
  have h24s : h2 ≠ h4 := hs_ne (-1) (-2) (by decide)
  have h34s : h3 ≠ h4 := hs_ne 2 (-2) (by decide)
  have hsub4 : ({h1, h2, h3, h4} : Finset F2) ⊆ Finset.univ.erase (0 : F2) := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
  have hex_ge : ‖ac g h1‖ ^ 2 + ‖ac g h2‖ ^ 2 + ‖ac g h3‖ ^ 2 + ‖ac g h4‖ ^ 2 ≤ extraG g := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub4 (f := fun v => ‖ac g v‖ ^ 2)
      fun _ _ _ => sq_nonneg _
    rw [Finset.sum_insert (by simp [h12s, h13s, h14s]),
      Finset.sum_insert (by simp [h23s, h24s]),
      Finset.sum_insert (by simp [h34s]), Finset.sum_singleton] at hle
    unfold extraG; linarith
  have hneg2 : h2 = -h1 := by funext i; simp [h1, h2]
  have hneg4 : h4 = -h3 := by funext i; simp [h3, h4]
  have hac_neg : ∀ v : F2, ‖ac g (-v)‖ ^ 2 = ‖ac g v‖ ^ 2 := fun v => by
    have hstar : ac g (-v) = star (ac g v) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-v))
        (fun x => g (x + -v) * star (g x)) (fun y => star (g (y + v) * star (g y)))
        fun x => by
          change g (x + -v) * star (g x) = star (g (x + -v + v) * star (g (x + -v)))
          rw [neg_add_cancel_right, star_mul, star_star]
    rw [hstar, norm_star]
  -- Compute ac g h3 = g x2 * star (g x0)
  have hac_h3 : ac g h3 = g x2 * star (g x0) := by
    unfold ac
    rw [Finset.sum_eq_single x0]
    · intro x _ hx0
      by_cases hx1 : x = x1
      · subst hx1
        have h3ne : x1 + h3 ≠ x0 ∧ x1 + h3 ≠ x1 ∧ x1 + h3 ≠ x2 := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have : (3 : ZMod 5) • d = 0 := by
              have := congrArg (· - a) h; funext i; have hi := congrFun this i
              simp [x0, x1, h3] at hi ⊢; linear_combination hi
            exact hd_nz 3 (by decide) this
          · exact hne03 (by have := congrArg (· - x1) h; simpa using this)
          · have : d = 0 := by
              have := congrArg (· - a) h; funext i; have hi := congrFun this i
              simp [x1, x2, h3] at hi ⊢; linear_combination hi
            exact hd this
        rw [hsupp _ h3ne.1 h3ne.2.1 h3ne.2.2, zero_mul]
      · by_cases hx2 : x = x2
        · subst hx2
          have h3ne : x2 + h3 ≠ x0 ∧ x2 + h3 ≠ x1 ∧ x2 + h3 ≠ x2 := by
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · have : (4 : ZMod 5) • d = 0 := by
                have := congrArg (· - a) h; funext i; have hi := congrFun this i
                simp [x0, x2, h3] at hi ⊢; linear_combination hi
              exact hd_nz 4 (by decide) this
            · have : (3 : ZMod 5) • d = 0 := by
                have := congrArg (· - a) h; funext i; have hi := congrFun this i
                simp [x1, x2, h3] at hi ⊢; linear_combination hi
              exact hd_nz 3 (by decide) this
            · exact hne03 (by have := congrArg (· - x2) h; simpa using this)
          rw [hsupp _ h3ne.1 h3ne.2.1 h3ne.2.2, zero_mul]
        · rw [hsupp x hx0 hx1 hx2, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Compute ac g h1 = g x1 * star (g x0) + g x2 * star (g x1)
  have hac_h1 : ac g h1 = g x1 * star (g x0) + g x2 * star (g x1) := by
    unfold ac
    have hsub2 : ∑ x : F2, g (x + h1) * star (g x) =
        ∑ x ∈ ({x0, x1} : Finset F2), g (x + h1) * star (g x) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      by_cases hx2 : x = x2
      · subst hx2
        have h1ne : x2 + h1 ≠ x0 ∧ x2 + h1 ≠ x1 ∧ x2 + h1 ≠ x2 := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have : (3 : ZMod 5) • d = 0 := by
              have := congrArg (· - a) h; funext i; have hi := congrFun this i
              simp [x0, x2, h1] at hi ⊢; linear_combination hi
            exact hd_nz 3 (by decide) this
          · have : (2 : ZMod 5) • d = 0 := by
              have := congrArg (· - a) h; funext i; have hi := congrFun this i
              simp [x1, x2, h1] at hi ⊢; linear_combination hi
            exact hd_nz 2 (by decide) this
          · exact hd (by have := congrArg (· - x2) h; simpa using this)
        rw [hsupp _ h1ne.1 h1ne.2.1 h1ne.2.2, zero_mul]
      · rw [hsupp x hx.1 hx.2 hx2, star_zero, mul_zero]
    rw [hsub2, Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    have hx01 : x0 + h1 = x1 := rfl
    have hx12 : x1 + h1 = x2 := by funext i; simp [x1, x2, h1]; ring
    rw [hx01, hx12]
  have hnorm_h3 : ‖ac g h3‖ ^ 2 = ‖g x0‖ ^ 2 * ‖g x2‖ ^ 2 := by
    rw [hac_h3, norm_mul, norm_star, mul_pow]; ring
  have hnorm_h1 : (‖g x1‖ * (‖g x0‖ - ‖g x2‖)) ^ 2 ≤ ‖ac g h1‖ ^ 2 := by
    have htri : |‖g x1 * star (g x0)‖ - ‖g x2 * star (g x1)‖| ≤
        ‖g x1 * star (g x0) + g x2 * star (g x1)‖ := by
      have h1' := norm_sub_norm_le (g x1 * star (g x0)) (-(g x2 * star (g x1)))
      have h2' := norm_sub_norm_le (g x2 * star (g x1)) (-(g x1 * star (g x0)))
      rw [sub_neg_eq_add, norm_neg] at h1' h2'
      rw [add_comm] at h2'
      exact abs_le.mpr ⟨by linarith, h1'⟩
    have heq : |‖g x1 * star (g x0)‖ - ‖g x2 * star (g x1)‖| = |‖g x1‖ * (‖g x0‖ - ‖g x2‖)| := by
      rw [norm_mul, norm_mul, norm_star, norm_star]; congr 1; ring
    rw [heq] at htri
    rw [hac_h1, ← sq_abs (‖g x1‖ * (‖g x0‖ - ‖g x2‖))]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have h_ex_lb : 2 * (‖g x0‖ ^ 2 * ‖g x2‖ ^ 2) + 2 * (‖g x1‖ * (‖g x0‖ - ‖g x2‖)) ^ 2 ≤ extraG g := by
    rw [hneg2, hneg4, hac_neg h1, hac_neg h3, hnorm_h3] at hex_ge
    linarith
  set r0 := ‖g x0‖; set r1 := ‖g x1‖; set r2 := ‖g x2‖
  have hr0 : 0 ≤ r0 := norm_nonneg _
  have hr1 : 0 ≤ r1 := norm_nonneg _
  have hr2 : 0 ≤ r2 := norm_nonneg _
  rw [hA, hB]
  have hid :
      (2 * (r0 ^ 2 * r2 ^ 2) + 2 * (r1 * (r0 - r2)) ^ 2 +
        (1 / 4 : ℝ) * ((r0 ^ 2) ^ 2 + (r1 ^ 2) ^ 2 + (r2 ^ 2) ^ 2)) -
      (5 / 28 : ℝ) * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) ^ 2 =
      (1 / 14 : ℝ) * (r0 - r2) ^ 2 * (r0 ^ 2 + 2 * r0 * r2 + r2 ^ 2 + 23 * r1 ^ 2) +
      (1 / 14 : ℝ) * (5 * r0 * r2 - r1 ^ 2) ^ 2 := by ring
  have hnn1 : 0 ≤ (r0 - r2) ^ 2 * (r0 ^ 2 + 2 * r0 * r2 + r2 ^ 2 + 23 * r1 ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hnn2 : 0 ≤ (5 * r0 * r2 - r1 ^ 2) ^ 2 := sq_nonneg _
  linarith

private lemma extraG_of_card_three (E : Finset F2) (hc : E.card = 3)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (5 / 28 : ℝ) * Aval g ^ 2 := by
  classical
  rcases Finset.card_eq_three.mp hc with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h2ne : ∀ v : F2, (2 : ZMod 5) • v = 0 → v = 0 := by
    have h2z : (2 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro v hv; funext i; have hi := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left h2z
  by_cases hap1 : y - x = z - y
  · refine extraG_three_ap x (y - x) (sub_ne_zero.mpr (Ne.symm hxy)) g ?_
    intro w hw0 hw1 hw2; apply hsupp w
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hy_eq : x + (y - x) = y := by abel
    have hz_eq : x + (2 : ZMod 5) • (y - x) = z := by
      funext i; have hi := congrFun hap1 i; simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linear_combination hi
    rw [hy_eq] at hw1; rw [hz_eq] at hw2
    exact ⟨hw0, hw1, hw2⟩
  by_cases hap2 : x - y = z - x
  · refine extraG_three_ap y (x - y) (sub_ne_zero.mpr hxy) g ?_
    intro w hw0 hw1 hw2; apply hsupp w
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hx_eq : y + (x - y) = x := by abel
    have hz_eq : y + (2 : ZMod 5) • (x - y) = z := by
      funext i; have hi := congrFun hap2 i; simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linear_combination hi
    rw [hx_eq] at hw1; rw [hz_eq] at hw2
    exact ⟨hw1, hw0, hw2⟩
  by_cases hap3 : z - y = x - z
  · refine extraG_three_ap y (z - y) (sub_ne_zero.mpr (Ne.symm hyz)) g ?_
    intro w hw0 hw1 hw2; apply hsupp w
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have hz_eq : y + (z - y) = z := by abel
    have hx_eq : y + (2 : ZMod 5) • (z - y) = x := by
      funext i; have hi := congrFun hap3 i; simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linear_combination hi
    rw [hz_eq] at hw1; rw [hx_eq] at hw2
    exact ⟨hw2, hw0, hw1⟩
  · -- All 6 nonzero pairwise differences are distinct!
    have h14 := extraG_unique_all {x, y, z} g hsupp ?_
    · have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; linarith
    · intro u hu v hv huv a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ha hb
      have hbad2 : ∀ p q : F2, p ≠ q → p - q ≠ q - p := fun p q hpq heq =>
        hpq (sub_eq_zero.mp (h2ne (p - q) (by
          funext i; have hi := congrFun heq i; simp at hi ⊢; linear_combination hi)))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd rfl huv
        | exact absurd (sub_eq_zero.mp (by simpa using hab.symm)) huv
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) hxy
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) hxz
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) hyz
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) (Ne.symm hxy)
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) (Ne.symm hxz)
        | exact absurd (sub_eq_zero.mp (by simpa using hab)) (Ne.symm hyz)
        | exact absurd hab (hbad2 _ _ hxy)
        | exact absurd hab (hbad2 _ _ hxz)
        | exact absurd hab (hbad2 _ _ hyz)
        | exact absurd hab (hbad2 _ _ (Ne.symm hxy))
        | exact absurd hab (hbad2 _ _ (Ne.symm hxz))
        | exact absurd hab (hbad2 _ _ (Ne.symm hyz))
        | exact absurd (sub_right_inj.mp hab) hyz
        | exact absurd (sub_right_inj.mp hab) hxy
        | exact absurd (sub_right_inj.mp hab) hxz
        | exact absurd (sub_right_inj.mp hab).symm hyz
        | exact absurd (sub_right_inj.mp hab).symm hxy
        | exact absurd (sub_right_inj.mp hab).symm hxz
        | exact absurd (sub_left_inj.mp hab) hyz
        | exact absurd (sub_left_inj.mp hab) hxy
        | exact absurd (sub_left_inj.mp hab) hxz
        | exact absurd (sub_left_inj.mp hab).symm hyz
        | exact absurd (sub_left_inj.mp hab).symm hxy
        | exact absurd (sub_left_inj.mp hab).symm hxz
        | (exfalso; apply hap1; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination hi)
        | (exfalso; apply hap1; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination -hi)
        | (exfalso; apply hap2; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination hi)
        | (exfalso; apply hap2; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination -hi)
        | (exfalso; apply hap3; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination hi)
        | (exfalso; apply hap3; funext i; have hi := congrFun hab i; simp at hi ⊢; linear_combination -hi)

private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)

private lemma extraG_of_affImage_subset (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E T : Finset F2) (hsub : affImage a b c d tx ty E ⊆ T) (mu : ℝ)
    (hT : ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ T → g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  let e := affEquiv a b c d tx ty hdet
  let g' : F2 → ℂ := fun y => g (e.symm y)
  have hg_eq : g = fun x => g' (affMap a b c d tx ty x) := by
    funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
  have hg'_supp : ∀ y : F2, y ∉ T → g' y = 0 := by
    intro y hy
    apply hsupp (e.symm y)
    intro hm
    exact hy (hsub (Finset.mem_image.mpr ⟨e.symm y, hm, e.apply_symm_apply y⟩))
  have hb := hT g' hg'_supp
  rw [hg_eq, extraG_comp_aff _ _ _ _ _ _ _ hdet, Bval_comp_aff _ _ _ _ _ _ _ hdet,
    Aval_comp_aff _ _ _ _ _ _ _ hdet]
  exact hb

/-! ### Section 4: F2/Nat bridge, PF12 SOS checker, Hermitian DD-Cholesky checker, and witness engine -/

private def f2OfNat (n : Nat) : F2 := pair ((n / 5 : Nat) : ZMod 5) ((n % 5 : Nat) : ZMod 5)

private def natOfF2 (x : F2) : Nat := 5 * (x 0).val + (x 1).val

private lemma natOfF2_lt (x : F2) : natOfF2 x < 25 := by
  unfold natOfF2
  have h0 : (x 0).val < 5 := ZMod.val_lt (x 0)
  have h1 : (x 1).val < 5 := ZMod.val_lt (x 1)
  omega

private lemma f2OfNat_natOfF2 (x : F2) : f2OfNat (natOfF2 x) = x := by
  have h : ∀ a b : ZMod 5, f2OfNat (5 * a.val + b.val) = pair a b := by decide
  rw [← pair_eta x]
  exact h (x 0) (x 1)

private lemma natOfF2_f2OfNat (n : Nat) (hn : n < 25) : natOfF2 (f2OfNat n) = n := by
  have h : ∀ k : Fin 25, natOfF2 (f2OfNat k.val) = k.val := by decide
  exact h ⟨n, hn⟩

private lemma natOfF2_inj : Function.Injective natOfF2 := by
  intro x y h
  have := congrArg f2OfNat h
  rwa [f2OfNat_natOfF2, f2OfNat_natOfF2] at this

private def subF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + 5 - b / 5) % 5) + (a % 5 + 5 - b % 5) % 5

private def addF2Nat (a b : Nat) : Nat :=
  5 * ((a / 5 + b / 5) % 5) + (a % 5 + b % 5) % 5

private lemma subF2Nat_spec (x y : F2) :
    subF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x - y) := by
  have h : ∀ a b c d : ZMod 5,
      subF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a - c).val + (b - d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)

private lemma addF2Nat_spec (x y : F2) :
    addF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x + y) := by
  have h : ∀ a b c d : ZMod 5,
      addF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a + c).val + (b + d).val := by decide
  exact h (x 0) (x 1) (y 0) (y 1)

private lemma subF2Nat_eq_zero_iff (a b : Nat) (ha : a < 25) (hb : b < 25) :
    subF2Nat a b = 0 ↔ a = b := by
  have h : ∀ x y : Fin 25, (subF2Nat x.val y.val == 0) = (x.val == y.val) := by decide
  have := h ⟨a, ha⟩ ⟨b, hb⟩
  simpa using this

private def affNat (a b c d tx ty p : Nat) : Nat :=
  5 * ((a * (p / 5) + b * (p % 5) + tx) % 5) + (c * (p / 5) + d * (p % 5) + ty) % 5

private def detNat (a b c d : Nat) : Nat :=
  (a * d + 5 - (b * c) % 5) % 5

private lemma detNat_ne_zero (a b c d : Nat) (h : detNat a b c d ≠ 0) :
    ((a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5)) ≠ 0 := by
  intro h0
  have heq : ((a * d : Nat) : ZMod 5) = ((b * c : Nat) : ZMod 5) := by
    push_cast; exact sub_eq_zero.mp h0
  have hmod : (a * d) % 5 = (b * c) % 5 := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp heq
  unfold detNat at h
  omega

private lemma affNat_spec (a b c d tx ty : Nat) (x : F2) :
    affNat a b c d tx ty (natOfF2 x) =
      natOfF2 (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)
        (tx : ZMod 5) (ty : ZMod 5) x) := by
  unfold affNat natOfF2 affMap pair
  have h0 : (x 0).val < 5 := ZMod.val_lt (x 0)
  have h1 : (x 1).val < 5 := ZMod.val_lt (x 1)
  have hdiv : (5 * (x 0).val + (x 1).val) / 5 = (x 0).val := by omega
  have hmod : (5 * (x 0).val + (x 1).val) % 5 = (x 1).val := by omega
  rw [hdiv, hmod]
  have hval : ∀ u v w : Nat, ∀ s t : ZMod 5,
      ((u : ZMod 5) * s + (v : ZMod 5) * t + (w : ZMod 5)).val =
        (u * s.val + v * t.val + w) % 5 := by
    intro u v w s t
    have : (u : ZMod 5) * s + (v : ZMod 5) * t + (w : ZMod 5) =
        (((u * s.val + v * t.val + w : Nat)) : ZMod 5) := by
      push_cast; simp
    rw [this, ZMod.val_natCast]
  have hf0 : (if (0 : Fin 2) = 0 then
      (a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5) else
      (c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5)) =
      (a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5) := rfl
  have hf1 : (if (1 : Fin 2) = 0 then
      (a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5) else
      (c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5)) =
      (c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5) := rfl
  rw [hf0, hf1, hval, hval]

private def setOfPts (pts : List Nat) : Finset F2 :=
  (pts.map f2OfNat).toFinset

private lemma mem_setOfPts_iff (pts : List Nat) (hvalid : ∀ p ∈ pts, p < 25) (x : F2) :
    x ∈ setOfPts pts ↔ natOfF2 x ∈ pts := by
  unfold setOfPts
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [natOfF2_f2OfNat p (hvalid p hp)]
  · intro hx
    exact ⟨natOfF2 x, hx, f2OfNat_natOfF2 x⟩

private def getDNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n

private lemma getDNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private lemma getDNat_mem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    getDNat xs i ∈ xs := by
  rw [getDNat_eq_getElem xs i hi]
  exact List.getElem_mem hi

private lemma sum_setOfPts {M : Type*} [AddCommMonoid M] (pts : List Nat)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25) (f : F2 → M) :
    ∑ x ∈ setOfPts pts, f x = ∑ i ∈ Finset.range pts.length, f (f2OfNat (getDNat pts i)) := by
  have hnd_map : (pts.map f2OfNat).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnd
    have := congrArg natOfF2 hab
    rwa [natOfF2_f2OfNat a (hlt a ha), natOfF2_f2OfNat b (hlt b hb)] at this
  unfold setOfPts
  rw [List.sum_toFinset _ hnd_map, List.map_map]
  have hsum : ∀ (l : List Nat) (g : Nat → M),
      (l.map g).sum = ∑ i ∈ Finset.range l.length, g (getDNat l i) := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
        getDNat, ih, add_comm]
  exact hsum pts (fun p => f (f2OfNat p))

private def ptsValid (pts : List Nat) : Bool :=
  pts.all (· < 25) && pts.Nodup

private lemma ptsValid_spec (pts : List Nat) (h : ptsValid pts = true) :
    (∀ p ∈ pts, p < 25) ∧ pts.Nodup := by
  simp only [ptsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private def pairsList (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i => (List.range (m - i)).map fun d => (i, i + d)

private lemma mem_pairsList_iff (m : Nat) (p : Nat × Nat) :
    p ∈ pairsList m ↔ p.1 ≤ p.2 ∧ p.2 < m := by
  unfold pairsList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, d, hd, heq⟩
    cases heq; omega
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2 - p.1, by omega, Prod.ext rfl (by dsimp; omega)⟩

private lemma nodup_pairsList (m : Nat) : (pairsList m).Nodup := by
  unfold pairsList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map (fun d1 d2 h => by injection h with _ h2; omega)
    List.nodup_range, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun i _ j _ hij => ?_
  intro p hp1 hp2
  simp only [List.mem_map, List.mem_range] at hp1 hp2
  rcases hp1 with ⟨d1, _, rfl⟩
  rcases hp2 with ⟨d2, _, h⟩
  injection h with h1 _; exact hij h1.symm

private lemma mem_zipIdx_iff {α : Type*} (l : List α) (a : α) (i : Nat) :
    (a, i) ∈ l.zipIdx ↔ ∃ hi : i < l.length, l[i] = a := by
  have h : ∀ (l : List α) (n : Nat) (a : α) (i : Nat),
      (a, i) ∈ l.zipIdx n ↔ n ≤ i ∧ ∃ hi : i - n < l.length, l[i - n] = a := by
    intro l
    induction l with
    | nil => intro n a i; simp
    | cons x xs ih =>
      intro n a i
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih (n + 1) a i]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hge, hi, hget⟩)
        · exact ⟨le_refl _, ⟨by simp, by simp⟩⟩
        · refine ⟨by omega, ⟨by simp; omega, ?_⟩⟩
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          simp [hsub, hget]
      · rintro ⟨hge, hi, hget⟩
        by_cases hni : i = n
        · left; subst hni; simp at hget; exact ⟨hget.symm, rfl⟩
        · right
          have hge' : n + 1 ≤ i := by omega
          have hsub : i - n = (i - (n + 1)) + 1 := by omega
          have hi' : i - (n + 1) < xs.length := by simp at hi; omega
          refine ⟨hge', hi', ?_⟩
          simp [hsub] at hget; exact hget
  simpa using h l 0 a i

private lemma nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  have h : ∀ (l : List α) (n : Nat), (l.zipIdx n).Nodup := by
    intro l; induction l with
    | nil => intro n; simp
    | cons x xs ih =>
      intro n
      simp only [List.zipIdx_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih (n + 1)⟩
      have hge := (List.mem_zipIdx hmem).1
      omega
  exact h l 0

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring


/-! ### Section 4b: Sparse Hermitian degree-(2,2) diagonally-dominant Cholesky checker and soundness -/

private def getDSp2H (L : List (List (List (Nat × Int)))) (i j : Nat) : List (Nat × Int) :=
  (L.getD i []).getD j []

private def getDSp2G (L : List (List (List (Nat × Int)))) (p : Nat) : List (Nat × Int) :=
  (L.getD (p / 8) []).getD (p % 8) []

private def evalSp (xs : List (Nat × Int)) (k : Nat) : Int :=
  xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0

private def dotSp (xs ys : List (Nat × Int)) : Int :=
  xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) 0

private lemma evalSp_foldl_shift (xs : List (Nat × Int)) (k : Nat) (init : Int) :
    xs.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + evalSp xs k := by
  unfold evalSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons]
    by_cases h : a.1 = k
    · simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
      rw [ih (init + a.2), ih a.2]; ring
    · have hb : (a.1 == k) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih init

private lemma evalSp_cons (a : Nat × Int) (xs : List (Nat × Int)) (k : Nat) :
    evalSp (a :: xs) k = (if a.1 = k then a.2 else 0) + evalSp xs k := by
  unfold evalSp; simp only [List.foldl_cons]
  by_cases h : a.1 = k
  · simp only [h, beq_self_eq_true, ↓reduceIte, zero_add]
    exact evalSp_foldl_shift xs k a.2
  · have hb : (a.1 == k) = false := beq_false_of_ne h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h, zero_add]

private lemma dotSp_foldl_shift (xs ys : List (Nat × Int)) (init : Int) :
    xs.foldl (fun acc p => acc + p.2 * evalSp ys p.1) init = init + dotSp xs ys := by
  unfold dotSp
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + a.2 * evalSp ys a.1), ih (a.2 * evalSp ys a.1)]; ring

private lemma dotSp_cons (a : Nat × Int) (xs ys : List (Nat × Int)) :
    dotSp (a :: xs) ys = a.2 * evalSp ys a.1 + dotSp xs ys := by
  unfold dotSp; simp only [List.foldl_cons, zero_add]
  exact dotSp_foldl_shift xs ys (a.2 * evalSp ys a.1)

private lemma dotSp_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hx : ∀ p ∈ xs, p.1 < K) :
    dotSp xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction xs with
  | nil => simp [dotSp, evalSp]
  | cons a xs ih =>
    rw [dotSp_cons, ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
    have ha : a.1 < K := hx a (List.mem_cons_self ..)
    have hsplit : (∑ r ∈ Finset.range K, evalSp (a :: xs) r * evalSp ys r) =
        (∑ r ∈ Finset.range K, (if a.1 = r then a.2 * evalSp ys r else 0)) +
        ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalSp_cons]; split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq (Finset.range K) a.1 (fun r => a.2 * evalSp ys r),
      if_pos (Finset.mem_range.mpr ha)]

private lemma maxKeySp_spec (xs : List (Nat × Int)) :
    ∀ p ∈ xs, p.1 < xs.foldl (fun acc q => max acc (q.1 + 1)) 0 := by
  have hgen : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have h1 := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) h1.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) h1.1)
      · exact h1.2 p hm
  exact (hgen xs 0).2

private lemma dotSp_comm (xs ys : List (Nat × Int)) : dotSp xs ys = dotSp ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hx : ∀ p ∈ xs, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hy : ∀ p ∈ ys, p.1 < K := fun p hp =>
    Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSp_eq_sum_range xs ys K hx, dotSp_eq_sum_range ys xs K hy]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def maxKeySp3 (L : List (List (List (Nat × Int)))) : Nat :=
  L.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) 0

private lemma maxKeySp3_spec (L : List (List (List (Nat × Int)))) (i j : Nat) :
    ∀ p ∈ (L.getD i []).getD j [], p.1 < maxKeySp3 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons a l ih =>
      intro init; have hr := ih (max init (a.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      · exact hr.2 p hm
  have h2 : ∀ (b : List (List (Nat × Int))) (init : Nat),
      init ≤ b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ c ∈ b, ∀ p ∈ c, p.1 < b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro b; induction b with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons c cs ih =>
      intro init
      let mid := c.foldl (fun a3 q => max a3 (q.1 + 1)) init
      have hc := h1 c init; have hcs := ih mid
      refine ⟨le_trans hc.1 hcs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · exact Nat.lt_of_lt_of_le (hc.2 p hp) hcs.1
      · exact hcs.2 d hm p hp
  have h3 : ∀ (L' : List (List (List (Nat × Int)))) (init : Nat),
      init ≤ L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ b ∈ L', ∀ c ∈ b, ∀ p ∈ c,
        p.1 < L'.foldl (fun a1 b => b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro L'; induction L' with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons b bs ih =>
      intro init
      let mid := b.foldl (fun a2 c => c.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init
      have hb := h2 b init; have hbs := ih mid
      refine ⟨le_trans hb.1 hbs.1, fun b' hb' c hc p hp => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hm
      · exact Nat.lt_of_lt_of_le (hb.2 c hc p hp) hbs.1
      · exact hbs.2 b' hm c hc p hp
  have hgetD_mem : ∀ {α : Type} (l : List α) (k : Nat) (d : α), l.getD k d = d ∨ l.getD k d ∈ l := by
    intro α l k d; rw [List.getD_eq_getElem?_getD]
    cases h : l[k]? with
    | none => left; rfl
    | some x => right; exact List.mem_of_getElem? h
  rcases hgetD_mem L i [] with hi0 | him
  · rw [hi0]; intro p hp; simp at hp
  · rcases hgetD_mem (L.getD i []) j [] with hj0 | hjm
    · rw [hj0]; intro p hp; simp at hp
    · exact (h3 L 0).2 _ him _ hjm

private def spHContribPQ (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) : Int :=
  let term (i j k l : Nat) : Int :=
    dotSp (getDSp2H LH i j) (getDSp2H LH k l)
  if p0 == p1 then
    if q0 == q1 then term p0 q0 q0 p0
    else term p0 q0 q1 p0 + term p0 q1 q0 p0
  else
    if q0 == q1 then term p0 q0 q0 p1 + term p1 q0 q0 p0
    else term p0 q0 q1 p1 + term p0 q1 q0 p1 + term p1 q0 q1 p0 + term p1 q1 q0 p0

private def cIntPQ (pts : List Nat) (p_num q_den : Nat) (p0 p1 q0 q1 : Nat) : Int :=
  let L : Int := 4 * (q_den : Int)
  let hit (i j k l : Nat) : Int :=
    let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
    let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
    if d1 != 0 && d1 == d2 then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  let diag : Int :=
    if p0 == q0 && p1 == q1 then
      if p0 == p1 then (q_den : Int) - 4 * (p_num : Int)
      else -(8 * (p_num : Int))
    else 0
  ex + diag


private def spHermCheckRow (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (psIdx : List ((Nat × Nat) × Nat))
    (p0 p1 p : Nat) : Bool :=
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let lgp := getDSp2G LG p
  let rPP : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 p0 p1 - spHContribPQ LH p0 p1 p0 p1) -
    dotSp lgp lgp
  let offSum : Int := psIdx.foldl (fun acc ((q0, q1), q) =>
    if p == q then acc
    else
      let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 q0 q1 - spHContribPQ LH p0 p1 q0 q1) -
        dotSp lgp (getDSp2G LG q)
      acc + (if rPQ < 0 then -rPQ else rPQ)) 0
  rPP >= offSum

private def spHermCheckSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int)))) (lo len : Nat) : Bool :=
  ptsValid pts && q_den > 0 && S > 0 && T > 0 &&
  let psIdx := (pairsList pts.length).zipIdx
  ((psIdx.drop lo).take len).all fun ((p0, p1), p) =>
    spHermCheckRow pts p_num q_den S T LH LG psIdx p0 p1 p

private lemma sum_4tuple_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat → Nat → Nat → Nat → M) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
      F i j k l) =
    ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
      if p.1 = p.2 then
        if q.1 = q.2 then F p.1 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
      else
        if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
        else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
  -- Factor as two independent unordered-pair regroupings: (i, l) -> p and (j, k) -> q!
  have h2 : ∀ (G : Nat → Nat → M),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        ∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1 := by
    intro G
    have hsplit : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        G a b = (if a = b then G a a else 0) + (if a < b then G a b else 0) +
          (if b < a then G a b else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp
      · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hL : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b) =
        (∑ a ∈ Finset.range m, G a a) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      calc ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, G a b
          = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
              ((if a = b then G a a else 0) + (if a < b then G a b else 0) +
               (if b < a then G a b else 0)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb
        _ = (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b else 0) +
            (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ a ∈ Finset.range m, G a a) +
            ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
            have hd : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) =
                ∑ a ∈ Finset.range m, G a a := Finset.sum_congr rfl fun a ha => by simp [ha]
            have hsw : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if b < a then G a b else 0) =
                ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G b a else 0 := by
              rw [Finset.sum_comm]
            rw [hd, hsw, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    have hR : (∑ p ∈ (pairsList m).toFinset, if p.1 = p.2 then G p.1 p.1 else G p.1 p.2 + G p.2 p.1) =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a ≤ b then (if a = b then G a a else G a b + G b a) else 0 := by
      have hset : (pairsList m).toFinset =
          (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ≤ p.2 := by
        ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
    rw [hL, hR]
    have hsplitR : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        (if a ≤ b then (if a = b then G a a else G a b + G b a) else 0) =
          (if a = b then G a a else 0) + (if a < b then G a b + G b a else 0) := by
      intro a _ b _
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp [le_of_lt hlt, ne_of_lt hlt, hlt]
      · simp
      · simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
    have hR2 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          if a ≤ b then (if a = b then G a a else G a b + G b a) else 0) =
        (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a = b then G a a else 0) +
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, if a < b then G a b + G b a else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplitR a ha b hb
    rw [hR2]
    congr 1
    exact (Finset.sum_congr rfl fun a ha => by simp [ha]).symm
  -- Reorder (i, j, k, l) -> (i, l, j, k), then apply h2 twice!
  calc (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
      = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, F i j k l)
            = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ l ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l :=
              Finset.sum_comm
    _ = ∑ p ∈ (pairsList m).toFinset,
          if p.1 = p.2 then ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.1
          else (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.1 j k p.2) +
               (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F p.2 j k p.1) :=
        h2 (fun i l => ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F i j k l)
    _ = ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          if p.1 = p.2 then
            if q.1 = q.2 then F p.1 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.1 + F p.1 q.2 q.1 p.1
          else
            if q.1 = q.2 then F p.1 q.1 q.1 p.2 + F p.2 q.1 q.1 p.1
            else F p.1 q.1 q.2 p.2 + F p.1 q.2 q.1 p.2 + F p.2 q.1 q.2 p.1 + F p.2 q.2 q.1 p.1 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        · simp only [hp, ↓reduceIte]
          exact h2 (fun j k => F p.2 j k p.2)
        · simp only [hp, ↓reduceIte]
          rw [h2 (fun j k => F p.1 j k p.2), h2 (fun j k => F p.2 j k p.1),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by
            split_ifs <;> abel

private lemma diag_dom_herm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (R : ι → ι → ℝ) (hsym : ∀ p ∈ s, ∀ q ∈ s, R p q = R q p)
    (hdd : ∀ p ∈ s, ∑ q ∈ s.erase p, |R p q| ≤ R p p)
    (u : ι → ℂ) :
    0 ≤ (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re := by
  have hre : (∑ p ∈ s, ∑ q ∈ s, ((R p q : ℝ) : ℂ) * u p * star (u q)).re =
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re := by
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hre]
  have hterm : ∀ p ∈ s, ∀ q ∈ s,
      (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
        R p q * (u p * star (u q)).re := by
    intro p _ q _
    by_cases hpq : p = q
    · subst hpq
      have h1 : (u p * star (u p)).re = ‖u p‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [if_pos rfl, h1]
    · simp only [hpq, ↓reduceIte]
      have h1 : |(u p * star (u q)).re| ≤ ‖u p‖ * ‖u q‖ := by
        calc |(u p * star (u q)).re| ≤ ‖u p * star (u q)‖ := Complex.abs_re_le_norm _
          _ = ‖u p‖ * ‖u q‖ := by rw [norm_mul, norm_star]
      have h2 : ‖u p‖ * ‖u q‖ ≤ (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖u p‖ - ‖u q‖)]
      have h3 : |R p q * (u p * star (u q)).re| ≤ |R p q| * ((‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
      have h4 := neg_abs_le (R p q * (u p * star (u q)).re)
      linarith
  have hsum_le :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) ≤
      ∑ p ∈ s, ∑ q ∈ s, R p q * (u p * star (u q)).re :=
    Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
  have hsplit :
      (∑ p ∈ s, ∑ q ∈ s,
        if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
      ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
    have hinner : ∀ p ∈ s,
        (∑ q ∈ s, if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
        R p p * ‖u p‖ ^ 2 - (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 -
          (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2 := by
      intro p hp
      rw [← Finset.add_sum_erase s _ hp]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ s.erase p,
          (if p = q then R p p * ‖u p‖ ^ 2 else -(|R p q| * (‖u p‖ ^ 2 + ‖u q‖ ^ 2) / 2)) =
          ∑ q ∈ s.erase p, (-(1 / 2 : ℝ) * (|R p q| * ‖u p‖ ^ 2) +
            -(1 / 2 : ℝ) * (|R p q| * ‖u q‖ ^ 2)) :=
        Finset.sum_congr rfl fun q hq => by
          simp only [Ne.symm (Finset.mem_erase.mp hq).1, ↓reduceIte]; ring
      rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsym_sum :
        (∑ p ∈ s, (1 / 2 : ℝ) * ∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ p ∈ s, (1 / 2 : ℝ) * (∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 := by
      have h1 : ∀ p ∈ s, (∑ q ∈ s.erase p, |R p q| * ‖u q‖ ^ 2) =
          ∑ q ∈ s, if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0 := by
        intro p hp
        rw [← Finset.add_sum_erase s (fun q => if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) hp]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      rw [← Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ q ∈ s, ∑ p ∈ s, (if p ≠ q then |R p q| * ‖u q‖ ^ 2 else 0) =
          ∑ q ∈ s, (∑ p ∈ s.erase q, |R q p|) * ‖u q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← Finset.add_sum_erase s _ hq]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p hp => by
          have hne := (Finset.mem_erase.mp hp).1
          simp only [hne, not_false_eq_true, ↓reduceIte]
          rw [hsym p (Finset.mem_erase.mp hp).2 q hq]
      rw [h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsym_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hnn : 0 ≤ ∑ p ∈ s, (R p p - ∑ q ∈ s.erase p, |R p q|) * ‖u p‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (hdd p hp)) (sq_nonneg _)
  linarith


private lemma spHContribPQ_symm (LH : List (List (List (Nat × Int)))) (p0 p1 q0 q1 : Nat) :
    spHContribPQ LH p0 p1 q0 q1 = spHContribPQ LH q0 q1 p0 p1 := by
  unfold spHContribPQ
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  · simp only [hp, hq, beq_self_eq_true, ↓reduceIte]; exact dotSp_comm _ _
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring
  · simp only [hp, hq, beq_iff_eq, ↓reduceIte, dotSp_comm]; ring

private lemma cIntPQ_symm (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 q0 q1 : Nat) :
    cIntPQ pts p_num q_den p0 p1 q0 q1 = cIntPQ pts p_num q_den q0 q1 p0 p1 := by
  have hhit : ∀ i j k l,
      (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
       subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) =
      (subF2Nat (getDNat pts k) (getDNat pts l) != 0 &&
       subF2Nat (getDNat pts k) (getDNat pts l) == subF2Nat (getDNat pts i) (getDNat pts j)) := by
    intro i j k l
    by_cases h1 : subF2Nat (getDNat pts i) (getDNat pts j) =
        subF2Nat (getDNat pts k) (getDNat pts l)
    · rw [h1]
    · have h2 : subF2Nat (getDNat pts k) (getDNat pts l) ≠
          subF2Nat (getDNat pts i) (getDNat pts j) := Ne.symm h1
      have hb1 : (subF2Nat (getDNat pts i) (getDNat pts j) ==
          subF2Nat (getDNat pts k) (getDNat pts l)) = false := beq_false_of_ne h1
      have hb2 : (subF2Nat (getDNat pts k) (getDNat pts l) ==
          subF2Nat (getDNat pts i) (getDNat pts j)) = false := beq_false_of_ne h2
      rw [hb1, hb2, Bool.and_false, Bool.and_false]
  unfold cIntPQ
  dsimp only
  have hdiag :
      (if (p0 == q0 && p1 == q1) = true then
        if (p0 == p1) = true then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
       else 0) =
      (if (q0 == p0 && q1 == p1) = true then
        if (q0 == q1) = true then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
       else 0) := by
    by_cases h0 : p0 = q0
    · subst h0
      by_cases h1 : p1 = q1
      · subst h1; rfl
      · have h1' : q1 ≠ p1 := Ne.symm h1; simp [h1, h1']
    · have h0' : q0 ≠ p0 := Ne.symm h0; simp [h0, h0']
  rw [hdiag]
  congr 1
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  · subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; rw [hhit]
  · subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p0, hhit p0 q1 q0 p0]; ring
  · subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte]
    rw [hhit p0 q0 q0 p1, hhit p1 q0 q0 p0]; ring
  · simp only [beq_iff_eq, hp, hq, ↓reduceIte]
    rw [hhit p0 q0 q1 p1, hhit p0 q1 q0 p1, hhit p1 q0 q1 p0, hhit p1 q1 q0 p0]; ring

private lemma spHerm_of_allRows (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hvalid : ptsValid pts = true) (hq_pos : 0 < q_den) (hS_pos : 0 < S) (hT_pos : 0 < T)
    (hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let v : Nat × Nat → ℂ := fun ij => z ij.1 * star (z ij.2)
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  -- Step 1: Express 4 * q_den * (extraG g + (1/4) Bval g - (p_num / q_den) Aval g ^ 2) as Hermitian form C_int in u!
  have hPhi_eq :
      ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q) := by
    let E := setOfPts pts
    have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    -- Part A: extraG g
    have hex_eq : ((extraG g : ℝ) : ℂ) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
             subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
          then u (i, l) * star (u (j, k)) else 0 := by
      unfold extraG
      rw [Complex.ofReal_sum]
      have hac_expand : ∀ h : F2,
          ac g h = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h then
              z i * star (z j) else 0 := by
        intro h
        have h1 : ac g h = ∑ x ∈ E, g (x + h) * star (g x) := by
          unfold ac; symm
          exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
        have h2 : ∑ x ∈ E, g (x + h) * star (g x) =
            ∑ x ∈ E, ∑ y ∈ E, if y - x = h then g y * star (g x) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hxh : x + h ∈ E
          · rw [Finset.sum_eq_single (x + h)]
            · rw [if_pos (by abel)]
            · intro y _ hy; have hne : y - x ≠ h := fun heq => hy (by rw [← heq]; abel); rw [if_neg hne]
            · intro hn; exact absurd hxh hn
          · rw [hsupp _ hxh, zero_mul]; symm
            refine Finset.sum_eq_zero fun y hy => ?_
            have hne : y - x ≠ h := fun heq => hxh (by
              have : x + h = y := by rw [← heq]; abel
              rwa [this])
            rw [if_neg hne]
        rw [h1, h2]
        dsimp only [E]
        rw [sum_setOfPts pts hnd hlt]
        simp_rw [sum_setOfPts pts hnd hlt]
        rw [Finset.sum_comm]
      have hterm_h : ∀ h ∈ Finset.univ.erase (0 : F2),
          ((‖ac g h‖ ^ 2 : ℝ) : ℂ) =
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h ∧
                 f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
              then u (i, l) * star (u (j, k)) else 0 := by
        intro h _
        rw [hnorm, hac_expand h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h1 : f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = h <;>
          by_cases h2 : f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l) = h
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
          dsimp only [u]; rw [star_mul, star_mul, star_star]; ring
        · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 hc.2), star_zero, mul_zero]
        · rw [if_neg h1, if_pos h2, if_neg (fun hc => h1 hc.1), zero_mul]
        · rw [if_neg h1, if_neg h2, if_neg (fun hc => h1 hc.1), zero_mul]
      rw [Finset.sum_congr rfl hterm_h]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (Finset.mem_range.mp hi))
      have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (Finset.mem_range.mp hj))
      have hlk : getDNat pts k < 25 := hlt _ (getDNat_mem pts k (Finset.mem_range.mp hk))
      have hll : getDNat pts l < 25 := hlt _ (getDNat_mem pts l (Finset.mem_range.mp hl))
      set d1F := f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j)
      set d2F := f2OfNat (getDNat pts k) - f2OfNat (getDNat pts l)
      have hd1 : natOfF2 d1F = subF2Nat (getDNat pts i) (getDNat pts j) := by
        dsimp only [d1F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj]
      have hd2 : natOfF2 d2F = subF2Nat (getDNat pts k) (getDNat pts l) := by
        dsimp only [d2F]; rw [← subF2Nat_spec, natOfF2_f2OfNat _ hlk, natOfF2_f2OfNat _ hll]
      have hnat0 : natOfF2 (0 : F2) = 0 := by decide
      have h0eq : d1F = 0 ↔ subF2Nat (getDNat pts i) (getDNat pts j) = 0 := by
        rw [← hd1]; constructor
        · intro h; rw [h, hnat0]
        · intro h; apply natOfF2_inj; rw [h, hnat0]
      have heq12 : d1F = d2F ↔ subF2Nat (getDNat pts i) (getDNat pts j) =
          subF2Nat (getDNat pts k) (getDNat pts l) := by
        rw [← hd1, ← hd2]; exact ⟨congrArg natOfF2, fun h => natOfF2_inj h⟩
      by_cases hnz : d1F = 0
      · have hnz' := h0eq.mp hnz
        rw [if_neg (fun hc => hc.1 hnz')]
        refine Finset.sum_eq_zero fun h hh => ?_
        have hne0 := (Finset.mem_erase.mp hh).1
        rw [if_neg (fun ⟨hc, _⟩ => hne0 (hc.symm.trans hnz))]
      · have hnz' : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 := fun hc => hnz (h0eq.mpr hc)
        rw [Finset.sum_eq_single d1F]
        · by_cases he : d1F = d2F
          · have he' := heq12.mp he
            rw [if_pos ⟨rfl, he.symm⟩, if_pos ⟨hnz', he'⟩]
          · have he' : subF2Nat (getDNat pts i) (getDNat pts j) ≠
                subF2Nat (getDNat pts k) (getDNat pts l) := fun hc => he (heq12.mpr hc)
            rw [if_neg (fun hc => he hc.2.symm), if_neg (fun hc => he' hc.2)]
        · intro h _ hne; rw [if_neg (fun hc => hne hc.1.symm)]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hnz, Finset.mem_univ _⟩) hnot
    -- Regroup extraG by sum_4tuple_regroup!
    let hit (i j k l : Nat) : Int :=
      let d1 := subF2Nat (getDNat pts i) (getDNat pts j)
      let d2 := subF2Nat (getDNat pts k) (getDNat pts l)
      if d1 != 0 && d1 == d2 then L else 0
    have hex_reg :
        ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) =
          ∑ p ∈ Pset, ∑ q ∈ Pset,
            (((if p.1 == p.2 then
                if q.1 == q.2 then hit p.1 q.1 q.1 p.1
                else hit p.1 q.1 q.2 p.1 + hit p.1 q.2 q.1 p.1
              else
                if q.1 == q.2 then hit p.1 q.1 q.1 p.2 + hit p.2 q.1 q.1 p.1
                else hit p.1 q.1 q.2 p.2 + hit p.1 q.2 q.1 p.2 +
                     hit p.2 q.1 q.2 p.1 + hit p.2 q.2 q.1 p.1 : Int) : ℝ) : ℂ) *
              u p * star (u q) := by
      push_cast; rw [hex_eq, Finset.mul_sum]
      have hmul4 :
          (∑ i ∈ Finset.range m, ((4 : ℂ) * (q_den : ℂ)) *
            ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              if subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
                 subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
              then u (i, l) * star (u (j, k)) else 0) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ((hit i j k l : ℝ) : ℂ) * (u (i, l) * star (u (j, k))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [hit]
        by_cases hc : subF2Nat (getDNat pts i) (getDNat pts j) ≠ 0 ∧
            subF2Nat (getDNat pts i) (getDNat pts j) = subF2Nat (getDNat pts k) (getDNat pts l)
        · have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
              subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hc
          rw [if_pos hc, if_pos hb]; dsimp only [L]; push_cast; ring
        · have hb : (subF2Nat (getDNat pts i) (getDNat pts j) != 0 &&
              subF2Nat (getDNat pts i) (getDNat pts j) == subF2Nat (getDNat pts k) (getDNat pts l)) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
            tauto
          rw [if_neg hc, if_neg (by rw [hb]; decide)]; simp
      rw [hmul4, sum_4tuple_regroup m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
      rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
      by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
      · subst hp; subst hq; rw [if_pos rfl, if_pos rfl, if_pos (beq_self_eq_true _), if_pos (beq_self_eq_true _)]; ring
      · subst hp
        rw [if_pos rfl, if_neg hq, if_pos (beq_self_eq_true _), if_neg (by simp [hq])]
        push_cast; rw [hu_comm q1 q0]; ring
      · subst hq
        rw [if_neg hp, if_pos rfl, if_neg (by simp [hp]), if_pos (beq_self_eq_true _)]
        push_cast; rw [hu_comm p1 p0]; ring
      · rw [if_neg hp, if_neg hq, if_neg (by simp [hp]), if_neg (by simp [hq])]
        push_cast; rw [hu_comm p1 p0, hu_comm q1 q0]; ring
    -- Part B: q_den * Bval g - 4 * p_num * Aval g ^ 2
    have hdiag_eq :
        (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ Pset, ∑ q ∈ Pset,
            (((if p.1 == q.1 && p.2 == q.2 then
                if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
              else 0 : Int) : ℝ) : ℂ) * u p * star (u q) := by
      have hdiag_sum :
          (∑ p ∈ Pset, ∑ q ∈ Pset,
            (((if p.1 == q.1 && p.2 == q.2 then
                if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int))
              else 0 : Int) : ℝ) : ℂ) * u p * star (u q)) =
          ∑ p ∈ Pset,
            (((if p.1 == p.2 then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) : ℂ) *
              ((‖z p.1‖ ^ 2 * ‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_eq_single p]
        · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, mul_assoc]
          congr 1; dsimp only [u]
          rw [Complex.ofReal_mul, hnorm, hnorm, star_mul]; ring
        · intro q _ hqp
          have hne : (p.1 == q.1 && p.2 == q.2) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_contra h; push Not at h; exact hqp (Prod.ext h.1.symm h.2.symm)
          simp [hne]
        · intro hnot; exact absurd hp hnot
      rw [hdiag_sum]
      have hA : Aval g = ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 := by
        have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
          Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
        rw [← hsub, sum_setOfPts pts hnd hlt]
      have hB : Bval g = ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := by
        have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
          Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
        rw [← hsub, sum_setOfPts pts hnd hlt]
      have hset : Pset = (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 ≤ p.2 := by
        ext p; simp only [Pset, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range]; omega
      rw [hset, Finset.sum_filter, Finset.sum_product]
      have hreal : (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i ≤ j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0 := by
        rw [hA, hB, sq, Finset.sum_mul]
        have hsq_exp : (∑ i ∈ Finset.range m, ‖z i‖ ^ 2 * ∑ j ∈ Finset.range m, ‖z j‖ ^ 2) =
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hsq_exp]
        have hA2 : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2) =
            (∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2) +
            2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
          have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
              ‖z i‖ ^ 2 * ‖z j‖ ^ 2 = (if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
                (if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
                (if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
            intro i _ j _
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
            · simp; ring
            · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
          calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ‖z i‖ ^ 2 * ‖z j‖ ^ 2
              = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) +
                (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) +
                (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
            _ = _ := by
                have hd : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then (‖z i‖ ^ 2) ^ 2 else 0) =
                    ∑ i ∈ Finset.range m, (‖z i‖ ^ 2) ^ 2 := Finset.sum_congr rfl fun i hi => by simp [hi]
                have hsw : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0) =
                    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
                rw [hd, hsw]; ring
        rw [hA2]
        have hR : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i ≤ j then
              ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
            else 0) =
            (∑ i ∈ Finset.range m, ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2) +
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
              if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
          have hsp : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
              (if i ≤ j then
                ((if i == j then (q_den : Int) - 4 * (p_num : Int) else -(8 * (p_num : Int)) : Int) : ℝ) *
                  (‖z i‖ ^ 2 * ‖z j‖ ^ 2)
              else 0) =
              (if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
              (if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) := by
            intro i _ j _
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · simp only [le_of_lt hlt, ↓reduceIte, beq_iff_eq, ne_of_lt hlt, hlt, zero_add]
              push_cast; ring
            · simp only [le_refl, ↓reduceIte, beq_self_eq_true, lt_self_iff_false, add_zero]
              push_cast; ring
            · simp [not_le_of_gt hgt, ne_of_gt hgt, not_lt_of_gt hgt]
          calc _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                    if i = j then ((q_den : ℝ) - 4 * (p_num : ℝ)) * (‖z i‖ ^ 2) ^ 2 else 0) +
                  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
                    if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0 := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj
            _ = _ := by
                congr 1; exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hR, ← Finset.mul_sum]
        have hpull : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            if i < j then -(8 * (p_num : ℝ)) * (‖z i‖ ^ 2 * ‖z j‖ ^ 2) else 0) =
            -(8 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
              if i < j then ‖z i‖ ^ 2 * ‖z j‖ ^ 2 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hpull]; ring
      rw [hreal]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i ≤ j <;> by_cases heq : i = j <;> simp [hij, heq]
    have hadd : ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
        ((4 * (q_den : ℝ) * extraG g : ℝ) : ℂ) + (((q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hadd, hex_reg, hdiag_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold cIntPQ; dsimp only [hit, L]; push_cast; ring
  -- Step 2: Nonnegativity of LH term!
  have hLH_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
    let KH := maxKeySp3 LH
    have hKH_get : ∀ i j, ∀ p ∈ getDSp2H LH i j, p.1 < KH := maxKeySp3_spec LH
    have hreg :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l))) := by
      rw [sum_4tuple_regroup m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hv_eq : ∀ i j k l, v (i, j) * star (v (k, l)) = u (i, l) * star (u (j, k)) := by
        intro i j k l; dsimp only [v, u]; rw [star_mul, star_mul, star_star]; ring
      have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
      simp_rw [hv_eq]
      unfold spHContribPQ
      rcases p with ⟨p0, p1⟩; rcases q with ⟨q0, q1⟩; dsimp only
      by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
      · subst hp; subst hq; simp only [beq_self_eq_true, ↓reduceIte]; ring
      · subst hp; simp only [beq_self_eq_true, beq_iff_eq, hq, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      · subst hq; simp only [beq_self_eq_true, beq_iff_eq, hp, ↓reduceIte, Int.cast_add,
          Complex.ofReal_add, hu_comm]; ring
      · simp only [beq_iff_eq, hp, hq, ↓reduceIte, Int.cast_add, Complex.ofReal_add, hu_comm]; ring
    rw [hreg]
    have hgram :
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l)))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) * v (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ i j k l,
          ((dotSp (getDSp2H LH i j) (getDSp2H LH k l) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) := by
        intro i j k l
        rw [dotSp_eq_sum_range _ _ KH (hKH_get i j)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      have hswap :
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ∑ r ∈ Finset.range KH,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l)))) =
          ∑ r ∈ Finset.range KH,
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((evalSp (getDSp2H LH i j) r : ℝ) : ℂ) *
              ((evalSp (getDSp2H LH k l) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l))) := by
        calc _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  -- Step 3: Nonnegativity of LG term and R_int term!
  let psIdx := (pairsList m).zipIdx
  have hpsIdx_uniq : ∀ p i1 i2, (p, i1) ∈ psIdx → (p, i2) ∈ psIdx → i1 = i2 := by
    intro p i1 i2 h1 h2
    rcases (mem_zipIdx_iff (pairsList m) p i1).mp h1 with ⟨hi1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p i2).mp h2 with ⟨hi2, he2⟩
    have hnd_p := nodup_pairsList m
    exact (List.Nodup.getElem_inj_iff hnd_p).mp (he1.trans he2.symm)
  let pIdx : Nat × Nat → Nat := fun p => (pairsList m).idxOf p
  have hpIdx_mem : ∀ p ∈ Pset, (p, pIdx p) ∈ psIdx := by
    intro p hp
    have hmem : p ∈ pairsList m := List.mem_toFinset.mp hp
    have hlt_i : pIdx p < (pairsList m).length := List.idxOf_lt_length_iff.mpr hmem
    exact (mem_zipIdx_iff (pairsList m) p (pIdx p)).mpr ⟨hlt_i, List.getElem_idxOf hlt_i⟩
  have hpIdx_inj : Set.InjOn pIdx Pset := by
    intro p1 hp1 p2 hp2 heq
    rcases (mem_zipIdx_iff (pairsList m) p1 (pIdx p1)).mp (hpIdx_mem p1 hp1) with ⟨h1, he1⟩
    rcases (mem_zipIdx_iff (pairsList m) p2 (pIdx p2)).mp (hpIdx_mem p2 hp2) with ⟨h2, he2⟩
    rw [← he1, ← he2]; congr 1
  -- Nonnegativity of LG * LG^T term
  have hLG_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset,
      ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re := by
    let KG := maxKeySp3 LG
    have hKG_get : ∀ a, ∀ p ∈ getDSp2G LG a, p.1 < KG := fun a => maxKeySp3_spec LG (a / 8) (a % 8)
    have hgram :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Pset, ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) * u p‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ p q,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KG,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) := by
        intro p q
        rw [dotSp_eq_sum_range _ _ KG (hKG_get _)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Pset, ∑ r ∈ Finset.range KG, ∑ q ∈ Pset,
                ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
                ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Pset, ∑ q ∈ Pset,
              ((evalSp (getDSp2G LG (pIdx p)) r : ℝ) : ℂ) *
              ((evalSp (getDSp2G LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
              star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  -- Step 4: Nonnegativity of residual R_int via diag_dom_herm_nonneg!
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let Rint : Nat × Nat → Nat × Nat → Int := fun p q =>
    T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 - spHContribPQ LH p.1 p.2 q.1 q.2) -
      dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q))
  have hR_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    refine diag_dom_herm_nonneg Pset (fun p q => (Rint p q : ℝ)) ?_ ?_ u
    · intro p _ q _
      congr 1; dsimp only [Rint]
      rw [cIntPQ_symm pts p_num q_den p.1 p.2 q.1 q.2,
        spHContribPQ_symm LH p.1 p.2 q.1 q.2, dotSp_comm]
    · intro p hp
      have hchk_p := hall (p, pIdx p) (hpIdx_mem p hp)
      simp only [spHermCheckRow, decide_eq_true_eq] at hchk_p
      have hfold_eq :
          psIdx.foldl (fun acc ((q0, q1), q) =>
            if pIdx p == q then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q)
              acc + (if rPQ < 0 then -rPQ else rPQ)) 0 =
          ∑ q ∈ Pset.erase p, |Rint p q| := by
        have hstep : ∀ acc (x : (Nat × Nat) × Nat),
            (if pIdx p == x.2 then acc
             else
               let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
               acc + (if rPQ < 0 then -rPQ else rPQ)) =
            acc + (if pIdx p == x.2 then 0
             else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
               spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) := by
          intro acc ⟨⟨q0, q1⟩, q⟩
          by_cases hEq : pIdx p == q
          · simp [hEq]
          · simp only [hEq]
            by_cases hlt0 : T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                spHContribPQ LH p.1 p.2 q0 q1) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG q) < 0
            · simp [hlt0, abs_of_neg hlt0]
            · simp [hlt0, abs_of_nonneg (not_lt.mp hlt0)]
        have hfeq : (fun acc (x : (Nat × Nat) × Nat) =>
            if pIdx p == x.2 then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
              acc + (if rPQ < 0 then -rPQ else rPQ)) =
            (fun acc (x : (Nat × Nat) × Nat) =>
              acc + (if pIdx p == x.2 then 0
               else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|)) :=
          funext fun a => funext fun b => hstep a b
        change psIdx.foldl (fun acc (x : (Nat × Nat) × Nat) =>
          if pIdx p == x.2 then acc
          else
            let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
              spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)
            acc + (if rPQ < 0 then -rPQ else rPQ)) 0 = _
        rw [hfeq, foldl_add_eq_sum, zero_add]
        have hnd_z : psIdx.Nodup := nodup_zipIdx (pairsList m)
        rw [← List.sum_toFinset _ hnd_z]
        have hbij :
            (∑ x ∈ psIdx.toFinset,
              if pIdx p == x.2 then (0 : Int)
              else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                spHContribPQ LH p.1 p.2 x.1.1 x.1.2) - dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG x.2)|) =
            ∑ q ∈ Pset, if p = q then (0 : Int) else |Rint p q| := by
          refine Finset.sum_bij (fun x _ => x.1) (fun x hx => ?_) (fun x1 hx1 x2 hx2 h => ?_)
            (fun q hq => ⟨(q, pIdx q), List.mem_toFinset.mpr (hpIdx_mem q hq), rfl⟩)
            (fun x hx => ?_)
          · rw [List.mem_toFinset] at hx ⊢
            rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
            rw [← heq]; exact List.getElem_mem hlt_i
          · rw [List.mem_toFinset] at hx1 hx2
            have heq2 := hpsIdx_uniq x1.1 x1.2 x2.2 hx1 (h ▸ hx2)
            exact Prod.ext h heq2
          · rw [List.mem_toFinset] at hx
            have hq_mem : x.1 ∈ Pset := by
              rw [List.mem_toFinset]
              rcases (mem_zipIdx_iff (pairsList m) x.1 x.2).mp hx with ⟨hlt_i, heq⟩
              rw [← heq]; exact List.getElem_mem hlt_i
            have hx2 : x.2 = pIdx x.1 := hpsIdx_uniq x.1 x.2 (pIdx x.1) hx (hpIdx_mem x.1 hq_mem)
            rw [hx2]
            by_cases hpq : p = x.1
            · subst hpq; simp
            · have hne : pIdx p ≠ pIdx x.1 := fun h => hpq (hpIdx_inj hp hq_mem h)
              simp [hpq, hne, Rint]
        rw [hbij, ← Finset.add_sum_erase Pset _ hp]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun q hq => by simp [Ne.symm (Finset.mem_erase.mp hq).1]
      have hint : (∑ q ∈ Pset.erase p, |Rint p q|) ≤ Rint p p := by
        dsimp only [m, S2, T2, psIdx, Rint] at hfold_eq hchk_p ⊢
        rwa [hfold_eq] at hchk_p
      have hreal : ((∑ q ∈ Pset.erase p, |Rint p q| : Int) : ℝ) ≤ (Rint p p : ℝ) := by
        exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal
  -- Step 5: Combine T2 * S2 * Phi = T2 * LH + LG + R >= 0!
  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) =
      (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotSp (getDSp2G LG (pIdx p)) (getDSp2G LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)) := by
      rw [Complex.ofReal_mul, hPhi_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Rint, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((spHContribPQ LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre
    exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi_nn : 0 ≤ 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    have hprod_nn : 0 ≤ (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
      rw [hident]; nlinarith
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 ≤ (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by
    linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ ≤ ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]

private lemma spHerm_of_full (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hlen : (pairsList pts.length).length ≤ 45)
    (hchk : spHermCheckSlice pts p_num q_den S T LH LG 0 45 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  simp only [spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.drop_zero] at hchk
  rcases hchk with ⟨⟨⟨⟨hv, hq⟩, hS⟩, hT⟩, hall⟩
  have htake : ((pairsList pts.length).zipIdx).take 45 = (pairsList pts.length).zipIdx :=
    List.take_of_length_le (by simp [hlen])
  rw [htake] at hall
  exact spHerm_of_allRows pts p_num q_den S T LH LG hv hq hS hT hall g hsupp

private lemma spHerm_of_slices3 (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hlen : (pairsList pts.length).length ≤ 45)
    (h0 : spHermCheckSlice pts p_num q_den S T LH LG 0 15 = true)
    (h1 : spHermCheckSlice pts p_num q_den S T LH LG 15 15 = true)
    (h2 : spHermCheckSlice pts p_num q_den S T LH LG 30 15 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  simp only [spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0 h1 h2
  rcases h0 with ⟨⟨⟨⟨hv, hq⟩, hS⟩, hT⟩, hall0⟩
  have hall1 := h1.2; have hall2 := h2.2
  have hall : ∀ x ∈ (pairsList pts.length).zipIdx,
      spHermCheckRow pts p_num q_den S T LH LG ((pairsList pts.length).zipIdx) x.1.1 x.1.2 x.2 = true := by
    intro x hx
    let L := (pairsList pts.length).zipIdx
    rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
    have hkL : k < (pairsList pts.length).length := by simpa [L] using hk
    have hLle : L.length ≤ 45 := by simp [L, hlen]
    by_cases hk15 : k < 15
    · apply hall0
      simp only [List.drop_zero]
      have hk' : k < (L.take 15).length := by simp [L]; omega
      have heq : (L.take 15)[k]'hk' = L[k]'hk := List.getElem_take
      rw [← heq]; exact List.getElem_mem hk'
    by_cases hk30 : k < 30
    · apply hall1
      have hk' : k - 15 < ((L.drop 15).take 15).length := by simp [L]; omega
      have heq : ((L.drop 15).take 15)[k - 15]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
    · apply hall2
      have hk' : k - 30 < ((L.drop 30).take 15).length := by simp [L]; omega
      have heq : ((L.drop 30).take 15)[k - 30]'hk' = L[k]'hk := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hk'
  exact spHerm_of_allRows pts p_num q_den S T LH LG hv hq hS hT hall g hsupp


/-! ### Section 5: Grid5 Boolean engine, 40 Sparse Hermitian Certificates, and H1 Witness Tables -/

private abbrev Row5 := Bool × Bool × Bool × Bool × Bool
private abbrev Grid5 := Row5 × Row5 × Row5 × Row5 × Row5

private def pop5 : Bool → Bool → Bool → Bool → Bool → Nat
  | false, false, false, false, false => 0
  | true, false, false, false, false => 1
  | false, true, false, false, false => 1
  | false, false, true, false, false => 1
  | false, false, false, true, false => 1
  | false, false, false, false, true => 1
  | true, true, false, false, false => 2
  | true, false, true, false, false => 2
  | true, false, false, true, false => 2
  | true, false, false, false, true => 2
  | false, true, true, false, false => 2
  | false, true, false, true, false => 2
  | false, true, false, false, true => 2
  | false, false, true, true, false => 2
  | false, false, true, false, true => 2
  | false, false, false, true, true => 2
  | false, false, true, true, true => 3
  | false, true, false, true, true => 3
  | false, true, true, false, true => 3
  | false, true, true, true, false => 3
  | true, false, false, true, true => 3
  | true, false, true, false, true => 3
  | true, false, true, true, false => 3
  | true, true, false, false, true => 3
  | true, true, false, true, false => 3
  | true, true, true, false, false => 3
  | false, true, true, true, true => 4
  | true, false, true, true, true => 4
  | true, true, false, true, true => 4
  | true, true, true, false, true => 4
  | true, true, true, true, false => 4
  | true, true, true, true, true => 5

private def rowPop (r : Row5) : Nat := pop5 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
private def gridPop (G : Grid5) : Nat :=
  rowPop G.1 + rowPop G.2.1 + rowPop G.2.2.1 + rowPop G.2.2.2.1 + rowPop G.2.2.2.2
private def rowAny (r : Row5) : Bool :=
  r.1 || r.2.1 || r.2.2.1 || r.2.2.2.1 || r.2.2.2.2
private def gridNonempty (G : Grid5) : Bool :=
  rowAny G.1 || rowAny G.2.1 || rowAny G.2.2.1 || rowAny G.2.2.2.1 || rowAny G.2.2.2.2
private def rowAnd (a b : Row5) : Row5 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2.1 && b.2.2.2.1, a.2.2.2.2 && b.2.2.2.2)
private def rowRot (r : Row5) : Nat → Row5
  | 0 => r
  | 1 => (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1)
  | 2 => (r.2.2.1, r.2.2.2.1, r.2.2.2.2, r.1, r.2.1)
  | 3 => (r.2.2.2.1, r.2.2.2.2, r.1, r.2.1, r.2.2.1)
  | _ => (r.2.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2.1)
private def gridRotRows (G : Grid5) : Nat → Grid5
  | 0 => G
  | 1 => (G.2.1, G.2.2.1, G.2.2.2.1, G.2.2.2.2, G.1)
  | 2 => (G.2.2.1, G.2.2.2.1, G.2.2.2.2, G.1, G.2.1)
  | 3 => (G.2.2.2.1, G.2.2.2.2, G.1, G.2.1, G.2.2.1)
  | _ => (G.2.2.2.2, G.1, G.2.1, G.2.2.1, G.2.2.2.1)
private def gridShiftAnd (G : Grid5) (dx dy : Nat) : Grid5 :=
  let H := gridRotRows G dx
  (rowAnd G.1 (rowRot H.1 dy), rowAnd G.2.1 (rowRot H.2.1 dy),
   rowAnd G.2.2.1 (rowRot H.2.2.1 dy), rowAnd G.2.2.2.1 (rowRot H.2.2.2.1 dy),
   rowAnd G.2.2.2.2 (rowRot H.2.2.2.2 dy))

private abbrev Counts5 := Nat × Nat × Nat × Nat × Nat
private def rowCounts (G : Grid5) : Counts5 :=
  (rowPop G.1, rowPop G.2.1, rowPop G.2.2.1, rowPop G.2.2.2.1, rowPop G.2.2.2.2)
private def colCounts (G : Grid5) : Counts5 :=
  (pop5 G.1.1 G.2.1.1 G.2.2.1.1 G.2.2.2.1.1 G.2.2.2.2.1,
   pop5 G.1.2.1 G.2.1.2.1 G.2.2.1.2.1 G.2.2.2.1.2.1 G.2.2.2.2.2.1,
   pop5 G.1.2.2.1 G.2.1.2.2.1 G.2.2.1.2.2.1 G.2.2.2.1.2.2.1 G.2.2.2.2.2.2.1,
   pop5 G.1.2.2.2.1 G.2.1.2.2.2.1 G.2.2.1.2.2.2.1 G.2.2.2.1.2.2.2.1 G.2.2.2.2.2.2.2.1,
   pop5 G.1.2.2.2.2 G.2.1.2.2.2.2 G.2.2.1.2.2.2.2 G.2.2.2.1.2.2.2.2 G.2.2.2.2.2.2.2.2)
private def dirCounts (G : Grid5) : Nat → Counts5
  | 0 => rowCounts G
  | 1 => colCounts G
  | 2 => colCounts (G.1, rowRot G.2.1 4, rowRot G.2.2.1 3, rowRot G.2.2.2.1 2, rowRot G.2.2.2.2 1)
  | 3 => colCounts (G.1, rowRot G.2.1 3, rowRot G.2.2.1 1, rowRot G.2.2.2.1 4, rowRot G.2.2.2.2 2)
  | 4 => colCounts (G.1, rowRot G.2.1 2, rowRot G.2.2.1 4, rowRot G.2.2.2.1 1, rowRot G.2.2.2.2 3)
  | _ => colCounts (G.1, rowRot G.2.1 1, rowRot G.2.2.1 2, rowRot G.2.2.2.1 3, rowRot G.2.2.2.2 4)
private def max5 (c : Counts5) : Nat := max c.1 (max c.2.1 (max c.2.2.1 (max c.2.2.2.1 c.2.2.2.2)))
private def nz5 (c : Counts5) : Nat := pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)
private def cntEq5 (k : Nat) (c : Counts5) : Nat :=
  pop5 (c.1 == k) (c.2.1 == k) (c.2.2.1 == k) (c.2.2.2.1 == k) (c.2.2.2.2 == k)
private def gridMaxLine (G : Grid5) : Nat :=
  max (max5 (dirCounts G 0)) (max (max5 (dirCounts G 1)) (max (max5 (dirCounts G 2))
    (max (max5 (dirCounts G 3)) (max (max5 (dirCounts G 4)) (max5 (dirCounts G 5))))))
private def gridNoTwoEmpty (G : Grid5) : Bool :=
  nz5 (dirCounts G 0) >= 4 && nz5 (dirCounts G 1) >= 4 && nz5 (dirCounts G 2) >= 4 &&
  nz5 (dirCounts G 3) >= 4 && nz5 (dirCounts G 4) >= 4 && nz5 (dirCounts G 5) >= 4
private def gridNoPar4 (G : Grid5) : Bool :=
  cntEq5 4 (dirCounts G 0) <= 1 && cntEq5 4 (dirCounts G 1) <= 1 && cntEq5 4 (dirCounts G 2) <= 1 &&
  cntEq5 4 (dirCounts G 3) <= 1 && cntEq5 4 (dirCounts G 4) <= 1 && cntEq5 4 (dirCounts G 5) <= 1
private def gridFullDiff (G : Grid5) : Bool :=
  gridNonempty (gridShiftAnd G 0 1) && gridNonempty (gridShiftAnd G 0 2) &&
  gridNonempty (gridShiftAnd G 1 0) && gridNonempty (gridShiftAnd G 1 1) &&
  gridNonempty (gridShiftAnd G 1 2) && gridNonempty (gridShiftAnd G 1 3) &&
  gridNonempty (gridShiftAnd G 1 4) && gridNonempty (gridShiftAnd G 2 0) &&
  gridNonempty (gridShiftAnd G 2 1) && gridNonempty (gridShiftAnd G 2 2) &&
  gridNonempty (gridShiftAnd G 2 3) && gridNonempty (gridShiftAnd G 2 4)

private def rowGet (r : Row5) : Nat → Bool
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2.1 | _ => r.2.2.2.2
private def gridGet (G : Grid5) (x y : Nat) : Bool :=
  match x with
  | 0 => rowGet G.1 y | 1 => rowGet G.2.1 y | 2 => rowGet G.2.2.1 y
  | 3 => rowGet G.2.2.2.1 y | _ => rowGet G.2.2.2.2 y
private def rowSet (r : Row5) : Nat → Row5
  | 0 => (true, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 1 => (r.1, true, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 2 => (r.1, r.2.1, true, r.2.2.2.1, r.2.2.2.2)
  | 3 => (r.1, r.2.1, r.2.2.1, true, r.2.2.2.2)
  | _ => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, true)
private def gridSet (G : Grid5) (p : Nat) : Grid5 :=
  match p / 5 with
  | 0 => (rowSet G.1 (p % 5), G.2.1, G.2.2.1, G.2.2.2.1, G.2.2.2.2)
  | 1 => (G.1, rowSet G.2.1 (p % 5), G.2.2.1, G.2.2.2.1, G.2.2.2.2)
  | 2 => (G.1, G.2.1, rowSet G.2.2.1 (p % 5), G.2.2.2.1, G.2.2.2.2)
  | 3 => (G.1, G.2.1, G.2.2.1, rowSet G.2.2.2.1 (p % 5), G.2.2.2.2)
  | _ => (G.1, G.2.1, G.2.2.1, G.2.2.2.1, rowSet G.2.2.2.2 (p % 5))
private def rowRef3 (r : Row5) : Row5 := (r.2.2.2.1, r.2.2.1, r.2.1, r.1, r.2.2.2.2)
private def gridRef3 (G : Grid5) : Grid5 :=
  (rowRef3 G.1, rowRef3 G.2.1, rowRef3 G.2.2.1, rowRef3 G.2.2.2.1, rowRef3 G.2.2.2.2)
private def rowCmp (a b : Row5) : Ordering :=
  compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2.1 b.2.2.1)
    |>.then (compare a.2.2.2.1 b.2.2.2.1) |>.then (compare a.2.2.2.2 b.2.2.2.2)
private def gridLe (A B : Grid5) : Bool :=
  (rowCmp A.1 B.1 |>.then (rowCmp A.2.1 B.2.1) |>.then (rowCmp A.2.2.1 B.2.2.1)
    |>.then (rowCmp A.2.2.2.1 B.2.2.2.1) |>.then (rowCmp A.2.2.2.2 B.2.2.2.2)) != Ordering.gt
private def rowAffSub (a b c d tx ty : Nat) (r : Row5) (x : Nat) (T : Grid5) : Bool :=
  (!r.1 || gridGet T ((a * x + tx) % 5) ((c * x + ty) % 5)) &&
  (!r.2.1 || gridGet T ((a * x + b + tx) % 5) ((c * x + d + ty) % 5)) &&
  (!r.2.2.1 || gridGet T ((a * x + 2 * b + tx) % 5) ((c * x + 2 * d + ty) % 5)) &&
  (!r.2.2.2.1 || gridGet T ((a * x + 3 * b + tx) % 5) ((c * x + 3 * d + ty) % 5)) &&
  (!r.2.2.2.2 || gridGet T ((a * x + 4 * b + tx) % 5) ((c * x + 4 * d + ty) % 5))
private def gridAffSubset (a b c d tx ty : Nat) (G T : Grid5) : Bool :=
  rowAffSub a b c d tx ty G.1 0 T &&
  rowAffSub a b c d tx ty G.2.1 1 T &&
  rowAffSub a b c d tx ty G.2.2.1 2 T &&
  rowAffSub a b c d tx ty G.2.2.2.1 3 T &&
  rowAffSub a b c d tx ty G.2.2.2.2 4 T

private def rowEmpty : Row5 := (false, false, false, false, false)
private def gridEmpty : Grid5 := (rowEmpty, rowEmpty, rowEmpty, rowEmpty, rowEmpty)
private def row0 : Row5 := (true, false, false, false, false)
private def row0123 : Row5 := (true, true, true, true, false)
private def row012 : Row5 := (true, true, true, false, false)
private def row013 : Row5 := (true, true, false, true, false)
private def baseC1 : Grid5 := (row0123, row0123, rowEmpty, rowEmpty, rowEmpty)
private def pairs5Rows : List Row5 := [
  (true,true,false,false,false), (true,false,true,false,false), (true,false,false,true,false),
  (true,false,false,false,true), (false,true,true,false,false), (false,true,false,true,false),
  (false,true,false,false,true), (false,false,true,true,false), (false,false,true,false,true),
  (false,false,false,true,true)]
private def triples5Rows : List Row5 := [
  (true,true,true,false,false), (true,true,false,true,false), (true,true,false,false,true),
  (true,false,true,true,false), (true,false,true,false,true), (true,false,false,true,true),
  (false,true,true,true,false), (false,true,true,false,true), (false,true,false,true,true),
  (false,false,true,true,true)]

private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def elemWeight (s : Nat) : Nat :=
  if s <= 2 then 4444445
  else if s == 3 then 4590164
  else (40000000 * s + 8 * s) / (8 * s + 1)

private def runList {α : Type} (f : α → List Nat → Option (List Nat)) : List α → List Nat → Option (List Nat)
  | [], ws => some ws
  | x :: xs, ws => match f x ws with | none => none | some ws' => runList f xs ws'

private def runRange (f : Nat → List Nat → Option (List Nat)) : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, ws => some ws
  | i, k + 1, ws => match f i ws with | none => none | some ws' => runRange f (i + 1) k ws'

/-! ### Section 5a: Verified Sparse Hermitian DD-Cholesky Certificates (40 targets) -/

private def hc0_pts : List Nat := [0,2,5,6,7,10]
private def hc0_LH : List (List (List (Nat × Int))) := [
[[(0,386)],[(1,1192)],[(2,1265)],[(3,42)],[(4,42)],[(5,42)]],
[[(6,1192)],[(0,207),(7,326)],[(8,494)],[(9,1212)],[(2,1281),(10,63)],[(11,42)]],
[[(12,1265)],[(13,494)],[(0,-263),(7,101),(14,57)],[(15,1232)],[(1,464),(16,47)],[(2,1250),(10,32),(17,52)]],
[[(18,42)],[(19,1212)],[(20,1232)],[(0,92),(7,39),(14,-3),(21,43)],[(15,1235),(22,79)],[(9,1225),(23,61)]],
[[(24,42)],[(12,1281),(25,63)],[(6,464),(26,47)],[(20,1235),(27,79)],[(0,-240),(7,-296),(14,-6),(21,-6),(28,57)],[(8,1185),(29,111)]],
[[(30,42)],[(31,42)],[(12,1250),(25,32),(32,52)],[(19,1225),(33,61)],[(13,1185),(34,111)],[(0,105),(7,-364),(14,-35),(21,-2),(28,25),(35,60)]]
]
private def hc0_LG : List (List (List (Nat × Int))) := [
[[(0,172)],[(1,91)],[(2,272)],[(3,6844)],[(4,7137)],[(5,6832)],[(6,166)],[(4,6395),(7,100)]],
[[(8,102)],[(9,270)],[(10,7147)],[(5,1025),(11,205)],[(12,341)],[(10,6319),(13,296)],[(14,194)],[(10,1412),(13,-33),(15,480)]],
[[(16,331)],[(17,196)],[(18,192)],[(19,96)],[(20,173)]]
]
private theorem hc0_ok : spHermCheckSlice hc0_pts 83 500 30 4 hc0_LH hc0_LG 0 45 = true := by decide
private lemma hc0_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (83 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc0_pts 83 500 30 4 hc0_LH hc0_LG (by decide) hc0_ok g h

private def hc1_pts : List Nat := [0,1,2,5,6,7,10]
private def hc1_LH : List (List (List (Nat × Int))) := [
[[(0,589)],[(1,1581)],[(2,1156)],[(3,1579)],[(4,1153)],[(5,50)],[(6,50)]],
[[(7,1581)],[(0,-471),(8,341)],[(1,1596),(9,75)],[(10,1299)],[(3,1419),(11,89)],[(4,1245),(12,88)],[(13,50)]],
[[(14,1156)],[(7,1596),(15,75)],[(0,552),(8,-200),(16,63)],[(17,421)],[(10,1350),(18,81)],[(3,1601),(11,25),(19,67)],[(20,50)]],
[[(21,1579)],[(22,1299)],[(23,421)],[(0,-455),(8,-344),(16,-6),(24,108)],[(1,1400),(9,35),(25,81)],[(2,75),(26,376)],[(3,1529),(11,35),(19,23),(27,58)]],
[[(28,1153)],[(21,1419),(29,89)],[(22,1350),(30,81)],[(7,1400),(15,35),(31,81)],[(0,365),(8,-264),(16,18),(24,20),(32,57)],[(1,1572),(9,37),(25,52),(33,69)],[(10,1558),(18,40),(34,82)]],
[[(35,50)],[(28,1245),(36,88)],[(21,1601),(29,25),(37,67)],[(14,75),(38,376)],[(7,1572),(15,37),(31,52),(39,69)],[(0,-547),(8,210),(16,-23),(32,-14),(40,57)],[(17,1408),(41,178)]],
[[(42,50)],[(43,50)],[(44,50)],[(21,1529),(29,35),(37,23),(45,58)],[(22,1558),(30,40),(46,82)],[(23,1408),(47,178)],[(0,-178),(8,553),(16,-20),(24,-79),(32,-23),(40,12),(48,68)]]
]
private def hc1_LG : List (List (List (Nat × Int))) := [
[[(0,339)],[(1,487)],[(2,4264)],[(3,371)],[(4,4682)],[(5,9032)],[(6,8638)],[(2,-175),(7,475)]],
[[(8,396)],[(4,3731),(9,567)],[(5,3824),(10,649)],[(11,3311)],[(12,7909)],[(13,295)],[(5,8451),(10,-23),(14,315)],[(11,2071),(15,595)]],
[[(16,461)],[(17,8831)],[(6,318),(18,415)],[(12,3251),(19,391)],[(17,7091),(20,3272)],[(21,369)],[(17,1426),(20,-217),(22,525)],[(23,432)]],
[[(24,508)],[(25,331)],[(26,119)],[(27,274)]]
]
private theorem hc1_ok : spHermCheckSlice hc1_pts 27 250 50 4 hc1_LH hc1_LG 0 45 = true := by decide
private lemma hc1_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (27 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc1_pts 27 250 50 4 hc1_LH hc1_LG (by decide) hc1_ok g h

private def hc2_pts : List Nat := [1,3,5,6,10]
private def hc2_LH : List (List (List (Nat × Int))) := [
[[(0,60)],[(1,60)],[(2,1621)],[(3,1621)],[(4,60)]],
[[(5,60)],[(6,60)],[(7,60)],[(8,60)],[(9,60)]],
[[(10,1621)],[(11,60)],[(12,60)],[(13,60)],[(3,1600),(14,262)]],
[[(15,1621)],[(16,60)],[(17,60)],[(18,60)],[(2,1600),(19,262)]],
[[(20,60)],[(21,60)],[(15,1600),(22,262)],[(10,1600),(23,262)],[(24,60)]]
]
private def hc2_LG : List (List (List (Nat × Int))) := [
[[(0,60)],[(1,2326)],[(2,403)],[(3,403)],[(4,2326)],[(5,60)],[(6,2326)],[(7,2326)]],
[[(8,2326)],[(9,60)],[(4,1731),(10,1554)],[(11,401)],[(12,60)],[(13,401)],[(14,60)]]
]
private theorem hc2_ok : spHermCheckSlice hc2_pts 247 1000 30 1 hc2_LH hc2_LG 0 45 = true := by decide
private lemma hc2_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc2_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (247 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc2_pts 247 1000 30 1 hc2_LH hc2_LG (by decide) hc2_ok g h

private def hc3_pts : List Nat := [0,3,4,6,7,10,15]
private def hc3_LH : List (List (List (Nat × Int))) := [
[[(0,638)],[(1,60)],[(2,1888)],[(3,60)],[(4,1695)],[(5,1882)],[(6,1771)]],
[[(7,60)],[(0,656),(8,150)],[(9,1886)],[(10,1896)],[(11,1372)],[(12,60)],[(13,1769)]],
[[(9,1886),(14,86)],[(2,1884),(15,86)],[(0,-639),(8,126),(16,160)],[(4,1412),(17,101)],[(10,1647),(18,99)],[(19,60)],[(20,1784)]],
[[(21,60)],[(22,1896)],[(23,1416)],[(0,-624),(8,-218),(16,-79),(24,96)],[(9,1692),(14,33),(25,95)],[(11,1686),(26,118)],[(27,1785)]],
[[(23,1690),(28,121)],[(29,1372)],[(22,1647),(30,99)],[(2,1691),(15,44),(31,95)],[(0,447),(8,-70),(16,-84),(24,9),(32,69)],[(10,1855),(18,39),(33,97)],[(34,1772)]],
[[(6,1880),(35,90)],[(36,60)],[(37,60)],[(29,1686),(38,118)],[(22,1855),(30,39),(39,97)],[(0,-597),(8,227),(16,196),(24,-42),(32,-33),(40,87)],[(41,60)]],
[[(5,1769),(42,85)],[(34,1767),(43,99)],[(27,1782),(44,100)],[(20,1783),(45,100)],[(13,1770),(46,99)],[(47,60)],[(0,42),(8,9),(16,2),(24,-3),(48,60)]]
]
private def hc3_LG : List (List (List (Nat × Int))) := [
[[(0,949)],[(1,9367)],[(2,476)],[(3,10671)],[(4,466)],[(5,284)],[(6,132)],[(7,409)]],
[[(8,480)],[(9,596)],[(10,5653)],[(11,10610)],[(12,368)],[(1,147),(13,441)],[(10,5020),(14,648)],[(3,4839),(15,752)]],
[[(16,9327)],[(17,406)],[(18,419)],[(11,4131),(19,693)],[(20,349)],[(21,392)],[(16,1856),(22,709)],[(23,664)]],
[[(24,382)],[(25,323)],[(0,9127),(26,4306)],[(10,2654),(14,136),(27,513)]]
]
private theorem hc3_ok : spHermCheckSlice hc3_pts 121 1000 30 4 hc3_LH hc3_LG 0 45 = true := by decide
private lemma hc3_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc3_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (121 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc3_pts 121 1000 30 4 hc3_LH hc3_LG (by decide) hc3_ok g h

private def hc4_pts : List Nat := [0,1,3,5,6,10,11]
private def hc4_LH : List (List (List (Nat × Int))) := [
[[(0,639)],[(1,1497)],[(2,1763)],[(3,1872)],[(4,941)],[(5,958)],[(6,60)]],
[[(7,1497)],[(0,-633),(8,85)],[(9,1763)],[(10,941)],[(3,1869),(11,106)],[(12,60)],[(5,913),(13,289)]],
[[(9,1759),(14,125)],[(2,1759),(15,125)],[(16,60)],[(17,60)],[(18,60)],[(19,60)],[(20,60)]],
[[(21,1872)],[(22,941)],[(23,60)],[(0,-619),(8,41),(24,73)],[(1,1247),(25,97)],[(3,1871),(11,42),(26,80)],[(4,1163),(27,114)]],
[[(28,941)],[(21,1869),(29,106)],[(30,60)],[(7,1247),(31,97)],[(0,619),(8,-41),(24,-23),(32,69)],[(10,1163),(33,114)],[(3,1870),(11,63),(26,22),(34,77)]],
[[(35,958)],[(36,60)],[(37,60)],[(21,1871),(29,42),(38,80)],[(22,1163),(39,114)],[(0,634),(8,-42),(24,-24),(32,17),(40,67)],[(1,1874),(25,52),(41,84)]],
[[(42,60)],[(35,913),(43,289)],[(44,60)],[(28,1163),(45,114)],[(21,1870),(29,63),(38,22),(46,77)],[(7,1874),(31,52),(47,84)],[(0,-634),(8,42),(24,24),(32,-17),(40,-14),(48,66)]]
]
private def hc4_LG : List (List (List (Nat × Int))) := [
[[(0,101)],[(1,1602)],[(2,148)],[(3,149)],[(4,1918)],[(5,1896)],[(6,2654)],[(7,103)]],
[[(8,148)],[(4,1913),(9,134)],[(10,147)],[(6,2653),(11,73)],[(12,1896)],[(1,623),(13,165)],[(14,2497)],[(15,2497)]],
[[(16,2497)],[(17,2497)],[(5,103),(18,134)],[(6,1963),(11,10),(19,173)],[(20,118)],[(21,1648)],[(12,104),(22,133)],[(21,1644),(23,118)]],
[[(24,130)],[(25,97)],[(26,87)],[(27,97)]]
]
private theorem hc4_ok : spHermCheckSlice hc4_pts 133 1000 30 1 hc4_LH hc4_LG 0 45 = true := by decide
private lemma hc4_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc4_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (133 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc4_pts 133 1000 30 1 hc4_LH hc4_LG (by decide) hc4_ok g h

private def hc5_pts : List Nat := [1,2,5,6,7,10]
private def hc5_LH : List (List (List (Nat × Int))) := [
[[(0,298)],[(1,924)],[(2,924)],[(3,799)],[(4,30)],[(5,30)]],
[[(6,924)],[(0,-296),(7,42)],[(8,116)],[(2,812),(9,47)],[(3,923),(10,53)],[(11,30)]],
[[(12,924)],[(13,116)],[(0,-296),(7,21),(14,37)],[(1,812),(15,47)],[(16,30)],[(3,923),(10,36),(17,39)]],
[[(18,799)],[(12,812),(19,47)],[(6,812),(20,47)],[(0,-37),(7,3),(14,2),(21,30)],[(1,879),(15,19),(22,44)],[(2,879),(9,19),(23,44)]],
[[(24,30)],[(18,923),(25,53)],[(26,30)],[(6,879),(20,19),(27,44)],[(0,297),(7,-21),(14,-12),(21,-1),(28,35)],[(8,794),(29,215)]],
[[(30,30)],[(31,30)],[(18,923),(25,36),(32,39)],[(12,879),(19,19),(33,44)],[(13,794),(34,215)],[(0,297),(7,-21),(14,-12),(21,-1),(28,9),(35,34)]]
]
private def hc5_LG : List (List (List (Nat × Int))) := [
[[(0,97)],[(1,85)],[(2,85)],[(3,1055)],[(4,2327)],[(5,2327)],[(6,84)],[(3,2271),(7,400)]],
[[(4,860),(8,102)],[(9,66)],[(10,2614)],[(11,83)],[(5,860),(12,102)],[(10,2613),(13,71)],[(14,65)],[(10,567),(13,8),(15,184)]],
[[(16,146)],[(17,146)],[(18,68)],[(19,75)],[(20,67)]]
]
private theorem hc5_ok : spHermCheckSlice hc5_pts 37 250 30 2 hc5_LH hc5_LG 0 45 = true := by decide
private lemma hc5_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc5_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (37 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc5_pts 37 250 30 2 hc5_LH hc5_LG (by decide) hc5_ok g h

private def hc6_pts : List Nat := [0,1,4,5,10,11,12]
private def hc6_LH : List (List (List (Nat × Int))) := [
[[(0,409)],[(1,1309)],[(2,1309)],[(3,1242)],[(4,787)],[(5,874)],[(6,788)]],
[[(2,1307),(7,68)],[(0,-428),(8,64)],[(9,389)],[(10,42)],[(11,42)],[(4,784),(12,75)],[(5,1311),(13,95)]],
[[(1,1307),(14,68)],[(15,389)],[(0,-428),(8,29),(16,55)],[(17,1242)],[(5,1310),(13,77),(18,61)],[(6,784),(19,75)],[(20,42)]],
[[(21,1242)],[(22,42)],[(23,1242)],[(24,42)],[(3,1240),(25,71)],[(17,1240),(26,71)],[(27,42)]],
[[(28,787)],[(29,42)],[(30,1314)],[(21,1240),(31,71)],[(0,428),(8,-32),(16,-20),(32,51)],[(1,1306),(14,34),(33,67)],[(15,384),(34,63)]],
[[(30,871),(35,65)],[(28,784),(36,75)],[(37,787)],[(23,1240),(38,71)],[(2,1307),(7,33),(39,67)],[(0,-405),(8,31),(16,17),(32,-12),(40,47)],[(1,1307),(14,34),(33,33),(41,59)]],
[[(37,784),(42,75)],[(30,1313),(35,23),(43,59)],[(44,42)],[(45,42)],[(9,384),(46,63)],[(2,1307),(7,34),(39,33),(47,59)],[(0,429),(8,-31),(16,-19),(32,9),(40,-10),(48,49)]]
]
private def hc6_LG : List (List (List (Nat × Int))) := [
[[(0,318)],[(1,208)],[(2,208)],[(3,87)],[(4,2448)],[(5,2751)],[(6,2445)],[(7,146)]],
[[(0,2239),(8,2155)],[(9,3512)],[(5,3702),(10,331)],[(6,2433),(11,248)],[(12,100)],[(13,150)],[(14,87)],[(15,143)]],
[[(4,2435),(16,239)],[(5,3699),(10,333),(17,156)],[(4,849),(16,45),(18,200)],[(19,84)],[(20,84)],[(21,3512)],[(22,147)],[(23,224)]],
[[(24,3107)],[(24,229),(25,218)],[(26,203)],[(27,137)]]
]
private theorem hc6_ok : spHermCheckSlice hc6_pts 71 500 30 2 hc6_LH hc6_LG 0 45 = true := by decide
private lemma hc6_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc6_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (71 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc6_pts 71 500 30 2 hc6_LH hc6_LG (by decide) hc6_ok g h

private def hc7_pts : List Nat := [0,2,4,5,10,11]
private def hc7_LH : List (List (List (Nat × Int))) := [
[[(0,561)],[(1,1854)],[(2,438)],[(3,1820)],[(4,63)],[(5,1905)]],
[[(6,1854)],[(0,-225),(7,68)],[(1,1850),(8,117)],[(9,63)],[(10,63)],[(11,63)]],
[[(12,438)],[(6,1850),(13,117)],[(0,553),(7,-24),(14,86)],[(15,1820)],[(5,1903),(16,91)],[(17,63)]],
[[(18,1820)],[(19,63)],[(20,1820)],[(21,63)],[(3,1817),(22,111)],[(15,1817),(23,111)]],
[[(24,63)],[(25,63)],[(26,1905)],[(18,1817),(27,111)],[(0,-554),(7,24),(14,-40),(28,76)],[(12,1714),(29,260)]],
[[(26,1903),(30,91)],[(31,63)],[(32,63)],[(20,1817),(33,111)],[(2,1714),(34,260)],[(0,-554),(7,24),(14,-40),(28,24),(35,73)]]
]
private def hc7_LG : List (List (List (Nat × Int))) := [
[[(0,261)],[(1,518)],[(2,9495)],[(3,476)],[(4,10772)],[(5,172)],[(2,1921),(6,727)],[(7,547)]],
[[(8,10300)],[(9,10102)],[(10,10102)],[(11,288)],[(12,476)],[(13,128)],[(4,10766),(14,362)],[(4,2059),(14,38),(15,894)]],
[[(16,426)],[(17,426)],[(18,256)],[(19,319)],[(20,252)]]
]
private theorem hc7_ok : spHermCheckSlice hc7_pts 17 100 100 4 hc7_LH hc7_LG 0 45 = true := by decide
private lemma hc7_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc7_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (17 / 100 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc7_pts 17 100 100 4 hc7_LH hc7_LG (by decide) hc7_ok g h

private def hc8_pts : List Nat := [0,3,4,5,6,10]
private def hc8_LH : List (List (List (Nat × Int))) := [
[[(0,653)],[(1,60)],[(2,1884)],[(3,1554)],[(4,1885)],[(5,60)]],
[[(6,60)],[(0,650),(7,85)],[(8,1885)],[(9,1725)],[(10,60)],[(11,60)]],
[[(8,1882),(12,86)],[(2,1883),(13,86)],[(0,-646),(7,-42),(14,73)],[(4,1600),(15,96)],[(9,1271),(16,83)],[(17,60)]],
[[(18,1554)],[(19,1725)],[(20,1603)],[(0,241),(7,16),(14,-9),(21,61)],[(8,1810),(12,32),(22,88)],[(3,1809),(23,116)]],
[[(20,1882),(24,113)],[(25,60)],[(19,1271),(26,83)],[(2,1809),(13,51),(27,88)],[(0,-649),(7,-42),(14,24),(21,-7),(28,69)],[(29,60)]],
[[(30,60)],[(31,60)],[(32,60)],[(18,1809),(33,116)],[(34,60)],[(0,-650),(7,-42),(14,24),(21,-7),(28,17),(35,67)]]
]
private def hc8_LG : List (List (List (Nat × Int))) := [
[[(0,170)],[(1,4653)],[(2,238)],[(3,2121)],[(4,189)],[(5,5333)],[(6,125)],[(7,199)]],
[[(8,89)],[(9,5334)],[(10,5334)],[(1,90),(11,170)],[(9,2394),(12,215)],[(3,2923),(13,416)],[(14,4654)],[(5,1183),(15,293)]],
[[(16,261)],[(17,231)],[(18,145)],[(19,4652)],[(20,126)]]
]
private theorem hc8_ok : spHermCheckSlice hc8_pts 129 1000 30 2 hc8_LH hc8_LG 0 45 = true := by decide
private lemma hc8_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc8_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (129 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc8_pts 129 1000 30 2 hc8_LH hc8_LG (by decide) hc8_ok g h

private def hc9_pts : List Nat := [0,4,5,6,7,10]
private def hc9_LH : List (List (List (Nat × Int))) := [
[[(0,503)],[(1,1360)],[(2,1075)],[(3,1130)],[(4,1262)],[(5,42)]],
[[(6,1360)],[(0,-490),(7,113)],[(3,1260),(8,82)],[(4,1128),(9,74)],[(10,1075)],[(11,42)]],
[[(12,1075)],[(13,1262)],[(0,24),(7,212),(14,139)],[(6,1312),(15,76)],[(16,42)],[(2,1314),(17,82)]],
[[(13,1128),(18,74)],[(19,1130)],[(1,1312),(20,76)],[(0,-47),(7,-415),(14,-247),(21,90)],[(6,1312),(15,51),(22,57)],[(23,42)]],
[[(19,1260),(24,82)],[(25,1075)],[(26,42)],[(1,1312),(20,51),(27,57)],[(0,24),(7,212),(14,126),(21,-36),(28,47)],[(10,1314),(29,82)]],
[[(30,42)],[(31,42)],[(12,1314),(32,82)],[(33,42)],[(25,1314),(34,82)],[(0,-49),(7,-426),(14,-253),(21,71),(28,-16),(35,55)]]
]
private def hc9_LG : List (List (List (Nat × Int))) := [
[[(0,69)],[(1,103)],[(2,939)],[(3,842)],[(4,76)],[(5,1806)],[(6,70)],[(7,74)]],
[[(2,835),(8,112)],[(3,931),(9,122)],[(10,1806)],[(5,429),(11,94)],[(12,98)],[(13,1757)],[(14,60)],[(13,85),(15,83)]],
[[(16,97)],[(17,1648)],[(10,429),(18,93)],[(19,60)],[(20,39)]]
]
private theorem hc9_ok : spHermCheckSlice hc9_pts 53 500 30 1 hc9_LH hc9_LG 0 45 = true := by decide
private lemma hc9_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc9_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (53 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc9_pts 53 500 30 1 hc9_LH hc9_LG (by decide) hc9_ok g h

private def hc10_pts : List Nat := [0,1,3,5,6,8,10,11]
private def hc10_LH : List (List (List (Nat × Int))) := [
[[(0,523)],[(1,991)],[(2,1347)],[(3,1370)],[(4,470)],[(5,1156)],[(6,1134)],[(7,42)]],
[[(8,991)],[(0,309),(9,422)],[(10,1347)],[(11,470)],[(3,1369),(12,64)],[(13,1156)],[(14,42)],[(6,1132),(15,61)]],
[[(10,1345),(16,66)],[(2,1345),(17,66)],[(0,-363),(9,-184),(18,318)],[(13,1145),(19,70)],[(5,1145),(20,70)],[(3,1264),(12,29),(21,81)],[(22,42)],[(23,42)]],
[[(24,1370)],[(25,470)],[(26,1147)],[(0,-481),(9,159),(18,-109),(27,72)],[(1,237),(28,572)],[(2,1255),(17,31),(29,82)],[(3,1327),(12,27),(21,28),(30,52)],[(4,675),(31,76)]],
[[(32,470)],[(24,1369),(33,64)],[(34,1147)],[(8,237),(35,572)],[(0,-156),(9,-482),(18,-109),(27,-12),(36,71)],[(10,1255),(16,31),(37,82)],[(11,675),(38,76)],[(3,1326),(12,35),(21,28),(30,10),(39,51)]],
[[(34,1154),(40,71)],[(26,1154),(41,71)],[(24,1264),(33,29),(42,81)],[(10,1255),(16,31),(37,56),(43,60)],[(2,1255),(17,31),(29,56),(44,60)],[(0,245),(9,124),(18,-331),(27,14),(36,16),(45,59)],[(13,1333),(19,49),(46,64)],[(5,1333),(20,49),(47,64)]],
[[(48,1134)],[(49,42)],[(50,42)],[(24,1327),(33,27),(42,28),(51,52)],[(25,675),(52,76)],[(26,1334),(41,32),(53,64)],[(0,78),(9,-319),(18,402),(27,-50),(36,-6),(45,-33),(54,60)],[(1,584),(28,1101),(55,99)]],
[[(56,42)],[(48,1132),(57,61)],[(58,42)],[(32,675),(59,76)],[(24,1326),(33,35),(42,28),(51,10),(60,51)],[(34,1334),(40,32),(61,64)],[(8,584),(35,1101),(62,99)],[(0,-211),(9,252),(18,402),(27,2),(36,-51),(45,-33),(54,14),(63,59)]]
]
private def hc10_LG : List (List (List (Nat × Int))) := [
[[(0,321)],[(1,3946)],[(2,450)],[(3,402)],[(4,6908)],[(5,2303)],[(6,3117)],[(7,7460)]],
[[(8,320)],[(9,449)],[(4,6901),(10,303)],[(11,345)],[(12,2303)],[(7,7454),(13,307)],[(14,3119)],[(1,-95),(15,450)]],
[[(5,2475),(16,634)],[(12,2466),(17,669)],[(4,2715),(10,61),(18,614)],[(19,6859)],[(20,6860)],[(6,-185),(21,257)],[(7,6289),(13,-62),(22,211)],[(19,1818),(23,416)]],
[[(24,168)],[(25,5854)],[(14,-180),(26,259)],[(20,1823),(27,391)],[(25,5848),(28,264)],[(29,330)],[(7,1110),(13,22),(22,209),(30,426)],[(31,288)]],
[[(32,288)],[(33,229)],[(34,117)],[(35,217)]]
]
private theorem hc10_ok : spHermCheckSlice hc10_pts 47 500 30 4 hc10_LH hc10_LG 0 45 = true := by decide
private lemma hc10_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc10_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (47 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc10_pts 47 500 30 4 hc10_LH hc10_LG (by decide) hc10_ok g h

private def hc11_pts : List Nat := [0,2,4,5,6,10,11]
private def hc11_LH : List (List (List (Nat × Int))) := [
[[(0,704)],[(1,1887)],[(2,1727)],[(3,1722)],[(4,1755)],[(5,60)],[(6,685)]],
[[(7,1887)],[(0,-517),(8,474)],[(1,1908),(9,97)],[(10,60)],[(11,1848)],[(12,60)],[(13,60)]],
[[(14,1727)],[(7,1908),(15,97)],[(0,306),(8,-624),(16,105)],[(4,1863),(17,90)],[(18,60)],[(6,1653),(19,160)],[(20,60)]],
[[(21,1722)],[(22,60)],[(23,1865)],[(0,-201),(8,351),(16,-39),(24,66)],[(14,1665),(25,93)],[(3,1857),(26,91)],[(4,1555),(17,41),(27,87)]],
[[(23,1753),(28,84)],[(29,1848)],[(30,60)],[(2,1665),(31,93)],[(0,160),(8,-295),(16,33),(24,-10),(32,64)],[(11,1509),(33,98)],[(3,1841),(26,38),(34,106)]],
[[(35,60)],[(36,60)],[(37,1661)],[(21,1857),(38,91)],[(29,1509),(39,98)],[(0,547),(8,-429),(16,40),(24,-12),(32,9),(40,70)],[(14,1915),(25,25),(41,96)]],
[[(37,682),(42,66)],[(43,60)],[(44,60)],[(23,1555),(28,34),(45,87)],[(21,1841),(38,38),(46,106)],[(2,1915),(31,25),(47,96)],[(0,-557),(8,415),(16,-37),(24,12),(32,-8),(40,-18),(48,67)]]
]
private def hc11_LG : List (List (List (Nat × Int))) := [
[[(0,523)],[(1,654)],[(2,530)],[(3,6941)],[(4,977)],[(5,18970)],[(6,19993)],[(2,-96),(7,706)]],
[[(8,738)],[(9,19354)],[(10,986)],[(11,21711)],[(12,18631)],[(13,612)],[(14,893)],[(3,19458),(15,536)]],
[[(16,555)],[(5,18625),(17,10851)],[(5,2714),(17,3594),(18,927)],[(6,8329),(19,1386)],[(20,898)],[(21,8106)],[(11,4783),(22,1251)],[(21,9270),(23,1826)]],
[[(24,1218)],[(25,797)],[(26,1058)],[(27,840)]]
]
private theorem hc11_ok : spHermCheckSlice hc11_pts 111 1000 30 8 hc11_LH hc11_LG 0 45 = true := by decide
private lemma hc11_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc11_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (111 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc11_pts 111 1000 30 8 hc11_LH hc11_LG (by decide) hc11_ok g h

private def hc12_pts : List Nat := [0,2,4,6,10,15]
private def hc12_LH : List (List (List (Nat × Int))) := [
[[(0,76)],[(1,865)],[(2,30)],[(3,30)],[(4,873)],[(5,865)]],
[[(6,865)],[(0,-64),(7,41)],[(1,871),(8,52)],[(9,865)],[(10,30)],[(11,30)]],
[[(12,30)],[(6,871),(13,52)],[(0,240),(7,-69),(14,81)],[(15,30)],[(16,30)],[(17,873)]],
[[(18,30)],[(19,865)],[(20,30)],[(0,64),(7,-19),(14,19),(21,31)],[(9,871),(22,52)],[(23,865)]],
[[(5,871),(24,52)],[(25,30)],[(26,30)],[(19,871),(27,52)],[(0,-240),(7,69),(14,-70),(21,-7),(28,40)],[(29,30)]],
[[(4,864),(30,52)],[(31,30)],[(23,871),(32,52)],[(17,864),(33,52)],[(34,30)],[(0,-64),(7,19),(14,-19),(21,-2),(28,5),(35,30)]]
]
private def hc12_LG : List (List (List (Nat × Int))) := [
[[(0,1010)],[(1,221)],[(2,4819)],[(3,4863)],[(4,210)],[(5,182)],[(2,973),(6,270)],[(7,235)]],
[[(8,221)],[(9,4819)],[(10,4863)],[(11,101)],[(12,4819)],[(13,5097)],[(14,208)],[(9,973),(15,270)]],
[[(16,237)],[(17,183)],[(18,102)],[(0,4630),(19,1338)],[(12,970),(20,281)]]
]
private theorem hc12_ok : spHermCheckSlice hc12_pts 43 250 30 4 hc12_LH hc12_LG 0 45 = true := by decide
private lemma hc12_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc12_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (43 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc12_pts 43 250 30 4 hc12_LH hc12_LG (by decide) hc12_ok g h

private def hc13_pts : List Nat := [2,3,5,6,10]
private def hc13_LH : List (List (List (Nat × Int))) := [
[[(0,403)],[(1,1294)],[(2,1294)],[(3,1172)],[(4,42)]],
[[(5,1294)],[(0,-400),(6,60)],[(7,42)],[(2,1236),(8,64)],[(9,42)]],
[[(10,1294)],[(11,42)],[(0,-400),(6,30),(12,52)],[(1,1236),(13,64)],[(14,42)]],
[[(15,1172)],[(10,1236),(16,64)],[(5,1236),(17,64)],[(0,46),(6,-3),(12,-2),(18,43)],[(3,1235),(19,79)]],
[[(20,42)],[(21,42)],[(22,42)],[(15,1235),(23,79)],[(0,-399),(6,30),(12,17),(18,-2),(24,49)]]
]
private def hc13_LG : List (List (List (Nat × Int))) := [
[[(0,94)],[(1,122)],[(2,122)],[(3,992)],[(4,3660)],[(5,63)],[(3,3236),(6,583)],[(7,123)]],
[[(8,3289)],[(9,63)],[(10,123)],[(11,3289)],[(4,771),(12,220)],[(13,133)],[(14,85)]]
]
private theorem hc13_ok : spHermCheckSlice hc13_pts 79 500 30 2 hc13_LH hc13_LG 0 45 = true := by decide
private lemma hc13_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc13_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (79 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc13_pts 79 500 30 2 hc13_LH hc13_LG (by decide) hc13_ok g h

private def hc14_pts : List Nat := [0,3,5,6,7,10]
private def hc14_LH : List (List (List (Nat × Int))) := [
[[(0,512)],[(1,1312)],[(2,1100)],[(3,42)],[(4,1354)],[(5,42)]],
[[(6,1312)],[(0,-211),(7,468)],[(4,1279),(8,71)],[(9,1277)],[(10,1083)],[(11,42)]],
[[(12,1100)],[(13,1281)],[(0,-241),(7,-167),(14,52)],[(15,1302)],[(6,1044),(16,65)],[(2,1325),(17,78)]],
[[(18,42)],[(19,1277)],[(20,1302)],[(0,287),(7,91),(14,-16),(21,48)],[(15,1251),(22,88)],[(10,1206),(23,76)]],
[[(13,1352),(24,75)],[(25,1083)],[(1,1044),(26,65)],[(20,1251),(27,88)],[(0,-431),(7,-264),(14,30),(21,-20),(28,56)],[(9,1366),(29,75)]],
[[(30,42)],[(31,42)],[(12,1325),(32,78)],[(25,1206),(33,76)],[(19,1366),(34,75)],[(0,466),(7,204),(14,-29),(21,20),(28,-23),(35,50)]]
]
private def hc14_LG : List (List (List (Nat × Int))) := [
[[(0,106)],[(1,138)],[(2,2057)],[(3,3426)],[(4,153)],[(5,3317)],[(6,76)],[(7,129)]],
[[(8,153)],[(2,1938),(9,216)],[(10,3596)],[(5,826),(11,151)],[(12,213)],[(13,1725)],[(14,122)],[(13,794),(15,238)]],
[[(10,1222),(16,206)],[(17,118)],[(18,143)],[(19,105)],[(20,88)]]
]
private theorem hc14_ok : spHermCheckSlice hc14_pts 51 500 30 2 hc14_LH hc14_LG 0 45 = true := by decide
private lemma hc14_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc14_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (51 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc14_pts 51 500 30 2 hc14_LH hc14_LG (by decide) hc14_ok g h

private def hc15_pts : List Nat := [1,2,3,5,6,7,10,11,12]
private def hc15_LH : List (List (List (Nat × Int))) := [
[[(0,1337)],[(1,3186)],[(2,2792)],[(3,3260)],[(4,2977)],[(5,2751)],[(6,2073)],[(7,1529)],[(8,100)]],
[[(9,3186)],[(0,-637),(10,1172)],[(1,3140),(11,855)],[(12,2902)],[(3,3082),(13,183)],[(4,2909),(14,152)],[(15,1529)],[(6,1298),(16,119)],[(7,1329),(17,135)]],
[[(18,2792)],[(9,3140),(19,855)],[(0,1117),(10,-500),(20,540)],[(21,2986)],[(12,2984),(22,195)],[(3,3231),(13,96),(23,132)],[(24,100)],[(15,1329),(25,135)],[(6,1830),(16,49),(26,132)]],
[[(27,3260)],[(28,2902)],[(29,2986)],[(0,-1009),(10,187),(20,467),(30,193)],[(1,3125),(11,468),(31,182)],[(2,2633),(32,140)],[(4,3254),(14,106),(33,156)],[(5,2898),(34,160)],[(21,2980),(35,190)]],
[[(36,2977)],[(27,3082),(37,183)],[(28,2984),(38,195)],[(9,3125),(19,468),(39,182)],[(0,320),(10,-855),(20,-819),(30,-169),(40,183)],[(1,2996),(11,720),(31,67),(41,170)],[(3,2972),(13,108),(23,49),(42,126)],[(4,3084),(14,79),(33,24),(43,133)],[(5,2986),(34,49),(44,157)]],
[[(45,2751)],[(36,2909),(46,152)],[(27,3231),(37,96),(47,132)],[(18,2633),(48,140)],[(9,2996),(19,720),(39,67),(49,170)],[(0,-1223),(10,34),(20,406),(30,136),(40,-37),(50,131)],[(12,2747),(22,90),(51,122)],[(3,2909),(13,88),(23,39),(42,25),(52,114)],[(4,3231),(14,86),(33,51),(43,32),(53,120)]],
[[(54,2073)],[(55,1529)],[(56,100)],[(36,3254),(46,106),(57,156)],[(27,2972),(37,108),(47,49),(58,126)],[(28,2747),(38,90),(59,122)],[(0,1176),(10,402),(20,-448),(30,-146),(40,17),(50,-64),(60,132)],[(1,3159),(11,158),(31,52),(41,-220),(61,306)],[(2,2788),(32,74),(62,129)]],
[[(63,1529)],[(54,1298),(64,119)],[(55,1329),(65,135)],[(45,2898),(66,160)],[(36,3084),(46,79),(57,24),(67,133)],[(27,2909),(37,88),(47,39),(58,25),(68,114)],[(9,3159),(19,158),(39,52),(49,-220),(69,306)],[(0,-208),(10,33),(20,1274),(30,258),(40,-130),(50,45),(60,-46),(70,152)],[(1,3156),(11,735),(31,31),(41,210),(61,-126),(71,165)]],
[[(72,100)],[(63,1329),(73,135)],[(54,1830),(64,49),(74,132)],[(29,2980),(75,190)],[(45,2986),(66,49),(76,157)],[(36,3231),(46,86),(57,51),(67,32),(77,120)],[(18,2788),(48,74),(78,129)],[(9,3156),(19,735),(39,31),(49,210),(69,-126),(79,165)],[(0,650),(10,729),(20,-872),(30,-206),(40,46),(50,-68),(60,72),(70,-62),(80,128)]]
]
private def hc15_LG : List (List (List (Nat × Int))) := [
[[(0,266)],[(1,264)],[(2,389)],[(3,482)],[(4,372)],[(5,5196)],[(6,5244)],[(7,7615)]],
[[(8,8211)],[(2,-83),(9,311)],[(10,341)],[(4,-77),(11,433)],[(5,2763),(12,464)],[(13,164)],[(7,7611),(14,224)],[(8,7709),(15,263)]],
[[(16,7527)],[(17,253)],[(5,3257),(12,47),(18,516)],[(13,71),(19,420)],[(20,209)],[(8,8205),(15,199),(21,218)],[(16,7525),(22,214)],[(23,6956)]],
[[(23,1267),(24,618)],[(6,952),(25,772)],[(7,2673),(14,110),(26,190)],[(27,509)],[(28,427)],[(29,3296)],[(7,860),(14,70),(26,-4),(30,459)],[(8,2111),(15,22),(21,10),(31,208)]],
[[(28,-51),(32,372)],[(29,2735),(33,585)],[(34,422)],[(16,625),(22,-13),(35,188)],[(29,5142),(33,520),(36,534)],[(34,18),(37,176)],[(38,213)],[(39,260)]],
[[(40,277)],[(41,397)],[(41,-56),(42,325)],[(43,357)],[(44,256)]]
]
private theorem hc15_ok0 : spHermCheckSlice hc15_pts 69 1000 50 2 hc15_LH hc15_LG 0 15 = true := by decide
private theorem hc15_ok1 : spHermCheckSlice hc15_pts 69 1000 50 2 hc15_LH hc15_LG 15 15 = true := by decide
private theorem hc15_ok2 : spHermCheckSlice hc15_pts 69 1000 50 2 hc15_LH hc15_LG 30 15 = true := by decide
private lemma hc15_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc15_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (69 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_slices3 hc15_pts 69 1000 50 2 hc15_LH hc15_LG (by decide) hc15_ok0 hc15_ok1 hc15_ok2 g h

private def hc16_pts : List Nat := [1,2,3,5,10]
private def hc16_LH : List (List (List (Nat × Int))) := [
[[(0,367)],[(1,1236)],[(2,42)],[(3,42)],[(4,42)]],
[[(5,1236)],[(0,-118),(6,70)],[(1,1234),(7,71)],[(8,42)],[(9,42)]],
[[(10,42)],[(5,1234),(11,71)],[(0,237),(6,-219),(12,176)],[(13,42)],[(14,42)]],
[[(15,42)],[(16,42)],[(17,42)],[(18,42)],[(19,42)]],
[[(20,42)],[(21,42)],[(22,42)],[(23,42)],[(24,42)]]
]
private def hc16_LG : List (List (List (Nat × Int))) := [
[[(0,71)],[(1,126)],[(2,3344)],[(3,3446)],[(4,3446)],[(2,657),(5,191)],[(6,122)],[(7,3446)]],
[[(8,3446)],[(9,58)],[(10,3446)],[(11,3446)],[(12,733)],[(13,3446)],[(14,733)]]
]
private theorem hc16_ok : spHermCheckSlice hc16_pts 87 500 30 2 hc16_LH hc16_LG 0 45 = true := by decide
private lemma hc16_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc16_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (87 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc16_pts 87 500 30 2 hc16_LH hc16_LG (by decide) hc16_ok g h

private def hc17_pts : List Nat := [1,2,3,5,6,7,10]
private def hc17_LH : List (List (List (Nat × Int))) := [
[[(0,308)],[(1,853)],[(2,600)],[(3,854)],[(4,689)],[(5,27)],[(6,27)]],
[[(7,853)],[(0,-302),(8,38)],[(1,852),(9,39)],[(10,647)],[(3,762),(11,46)],[(4,646),(12,43)],[(13,27)]],
[[(14,600)],[(7,852),(15,39)],[(0,305),(8,-19),(16,33)],[(17,27)],[(10,687),(18,46)],[(3,853),(11,14),(19,35)],[(20,27)]],
[[(21,854)],[(22,647)],[(23,27)],[(0,-306),(8,19),(16,-11),(24,31)],[(1,807),(9,19),(25,43)],[(2,-31),(26,228)],[(4,735),(12,28),(27,35)]],
[[(28,689)],[(21,762),(29,46)],[(22,687),(30,46)],[(7,807),(15,19),(31,43)],[(0,260),(8,-16),(16,9),(24,-7),(32,29)],[(1,807),(9,18),(25,25),(33,35)],[(3,845),(11,17),(19,13),(34,37)]],
[[(35,27)],[(28,646),(36,43)],[(21,853),(29,14),(37,35)],[(14,-31),(38,228)],[(7,807),(15,18),(31,25),(39,35)],[(0,-306),(8,19),(16,-11),(24,8),(32,-5),(40,30)],[(10,735),(18,21),(41,35)]],
[[(42,27)],[(43,27)],[(44,27)],[(28,735),(36,28),(45,35)],[(21,845),(29,17),(37,13),(46,37)],[(22,735),(30,21),(47,35)],[(0,-307),(8,19),(16,-11),(24,8),(32,-6),(40,5),(48,30)]]
]
private def hc17_LG : List (List (List (Nat × Int))) := [
[[(0,181)],[(1,281)],[(2,2421)],[(3,252)],[(4,1622)],[(5,4835)],[(6,4836)],[(2,-89),(7,245)]],
[[(8,281)],[(4,1990),(9,225)],[(5,2029),(10,392)],[(11,1998)],[(12,4168)],[(13,197)],[(5,4832),(10,70),(14,129)],[(11,1619),(15,190)]],
[[(16,258)],[(17,4835)],[(18,171)],[(6,1402),(19,272)],[(12,3750),(20,1269)],[(21,69)],[(12,578),(20,-11),(22,339)],[(17,1407),(23,248)]],
[[(24,230)],[(25,170)],[(26,126)],[(27,136)]]
]
private theorem hc17_ok : spHermCheckSlice hc17_pts 23 200 30 4 hc17_LH hc17_LG 0 45 = true := by decide
private lemma hc17_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc17_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (23 / 200 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc17_pts 23 200 30 4 hc17_LH hc17_LG (by decide) hc17_ok g h

private def hc18_pts : List Nat := [0,1,5,6,7,8,10,11]
private def hc18_LH : List (List (List (Nat × Int))) := [
[[(0,840)],[(1,2021)],[(2,1825)],[(3,1840)],[(4,1866)],[(5,1852)],[(6,183)],[(7,60)]],
[[(8,2021)],[(0,-807),(9,231)],[(10,1897)],[(2,1844),(11,87)],[(3,1836),(12,86)],[(4,1797),(13,84)],[(14,60)],[(6,232),(15,111)]],
[[(16,1825)],[(17,1897)],[(0,89),(9,-524),(18,607)],[(1,1897),(19,100)],[(20,1899)],[(21,1889)],[(2,1823),(11,44),(22,81)],[(3,1895),(12,45),(23,80)]],
[[(24,1840)],[(16,1844),(25,87)],[(8,1897),(26,100)],[(0,24),(9,87),(18,-353),(27,733)],[(1,1891),(19,15),(28,100)],[(20,1889),(29,125)],[(10,1838),(30,89)],[(2,1843),(11,44),(22,35),(31,73)]],
[[(32,1866)],[(24,1836),(33,86)],[(21,1894),(34,128)],[(8,1891),(26,15),(35,100)],[(0,-88),(9,-188),(18,-531),(27,-493),(36,351)],[(1,1903),(19,22),(28,20),(37,96)],[(5,1864),(38,88)],[(10,1836),(30,46),(39,75)]],
[[(40,1852)],[(32,1797),(41,84)],[(20,1885),(29,69),(42,107)],[(21,1890),(34,60),(43,105)],[(8,1903),(26,22),(35,20),(44,96)],[(0,-27),(9,642),(18,263),(27,-213),(36,-322),(45,116)],[(4,1850),(13,42),(46,77)],[(5,1797),(38,44),(47,74)]],
[[(48,183)],[(49,60)],[(16,1823),(25,44),(50,81)],[(17,1838),(51,89)],[(40,1864),(52,88)],[(32,1850),(41,42),(53,77)],[(0,-436),(9,-108),(18,93),(27,100),(36,-98),(54,689)],[(1,2019),(19,34),(28,29),(37,22),(55,69)]],
[[(56,60)],[(48,232),(57,111)],[(24,1895),(33,45),(58,80)],[(16,1843),(25,44),(50,35),(59,73)],[(17,1836),(51,46),(60,75)],[(40,1797),(52,44),(61,74)],[(8,2019),(26,34),(35,29),(44,22),(62,69)],[(0,390),(9,303),(18,-113),(27,-102),(36,26),(45,20),(54,-656),(63,84)]]
]
private def hc18_LG : List (List (List (Nat × Int))) := [
[[(0,451)],[(1,558)],[(2,679)],[(3,643)],[(4,350)],[(5,476)],[(6,21885)],[(7,19848)]],
[[(8,517)],[(3,172),(9,622)],[(4,18),(10,213)],[(5,225),(11,590)],[(12,581)],[(7,19844),(13,505)],[(14,21429)],[(6,1597),(15,1073)]],
[[(7,2255),(13,-451),(16,1465)],[(14,1398),(17,1618)],[(18,1571)],[(19,612)],[(20,530)],[(14,1181),(17,-128),(21,1034)],[(18,43),(22,1398)],[(23,1493)]],
[[(20,482),(24,226)],[(25,621)],[(23,-77),(26,1055)],[(6,1730),(15,-32),(27,1603)],[(28,385)],[(29,534)],[(7,1754),(13,31),(16,-52),(30,1015)],[(29,221),(31,402)]],
[[(32,557)],[(33,509)],[(34,659)],[(35,455)]]
]
private theorem hc18_ok : spHermCheckSlice hc18_pts 53 1000 30 8 hc18_LH hc18_LG 0 45 = true := by decide
private lemma hc18_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc18_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (53 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc18_pts 53 1000 30 8 hc18_LH hc18_LG (by decide) hc18_ok g h

private def hc19_pts : List Nat := [0,1,2,5,6,10]
private def hc19_LH : List (List (List (Nat × Int))) := [
[[(0,285)],[(1,813)],[(2,27)],[(3,813)],[(4,27)],[(5,27)]],
[[(6,813)],[(0,-142),(7,217)],[(1,812),(8,42)],[(9,724)],[(3,723),(10,47)],[(11,27)]],
[[(12,27)],[(6,812),(13,42)],[(0,111),(7,-113),(14,236)],[(15,27)],[(9,811),(16,53)],[(17,27)]],
[[(18,813)],[(19,724)],[(20,27)],[(0,-142),(7,-197),(14,81),(21,44)],[(1,723),(8,18),(22,43)],[(3,812),(10,16),(23,38)]],
[[(24,27)],[(18,723),(25,47)],[(19,811),(26,53)],[(6,723),(13,18),(27,43)],[(0,90),(7,-46),(14,-235),(21,-2),(28,44)],[(9,811),(16,36),(29,38)]],
[[(30,27)],[(31,27)],[(32,27)],[(18,812),(25,16),(33,38)],[(19,811),(26,36),(34,38)],[(0,111),(7,190),(14,173),(21,-23),(28,-25),(35,39)]]
]
private def hc19_LG : List (List (List (Nat × Int))) := [
[[(0,28)],[(1,62)],[(2,1086)],[(3,62)],[(4,1092)],[(5,1086)],[(2,110),(6,51)],[(7,56)]],
[[(4,484),(8,84)],[(9,490)],[(10,1092)],[(11,35)],[(9,1081),(12,155)],[(13,66)],[(14,1086)],[(5,110),(15,49)]],
[[(10,485),(16,71)],[(17,56)],[(14,111),(18,48)],[(19,69)],[(20,31)]]
]
private theorem hc19_ok : spHermCheckSlice hc19_pts 27 200 30 1 hc19_LH hc19_LG 0 45 = true := by decide
private lemma hc19_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc19_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (27 / 200 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc19_pts 27 200 30 1 hc19_LH hc19_LG (by decide) hc19_ok g h

private def hc20_pts : List Nat := [0,2,4,5,6,7,10]
private def hc20_LH : List (List (List (Nat × Int))) := [
[[(0,587)],[(1,1342)],[(2,1403)],[(3,1291)],[(4,1223)],[(5,1179)],[(6,42)]],
[[(7,1342)],[(0,-177),(8,562)],[(1,1341),(9,61)],[(10,1344)],[(11,1180)],[(3,1341),(12,86)],[(13,42)]],
[[(14,1403)],[(7,1341),(15,61)],[(0,-469),(8,-333),(16,114)],[(4,1176),(17,83)],[(5,1220),(18,86)],[(10,1288),(19,83)],[(20,42)]],
[[(21,1291)],[(22,1344)],[(23,1179)],[(0,-420),(8,-325),(16,16),(24,218)],[(14,1336),(25,85)],[(1,1393),(9,31),(26,80)],[(3,1310),(12,44),(27,53)]],
[[(23,1220),(28,86)],[(29,1180)],[(30,1223)],[(2,1336),(31,85)],[(0,-165),(8,497),(16,-79),(24,3),(32,66)],[(14,1336),(25,63),(33,57)],[(11,1330),(34,68)]],
[[(30,1176),(35,83)],[(21,1341),(36,86)],[(22,1288),(37,83)],[(7,1393),(15,31),(38,80)],[(2,1336),(31,63),(39,57)],[(0,524),(8,-27),(16,-86),(24,-200),(32,21),(40,85)],[(10,1310),(19,41),(41,53)]],
[[(42,42)],[(43,42)],[(44,42)],[(21,1310),(36,44),(45,53)],[(29,1330),(46,68)],[(22,1310),(37,41),(47,53)],[(0,59),(8,-22),(16,483),(24,-47),(32,-187),(40,-185),(48,206)]]
]
private def hc20_LG : List (List (List (Nat × Int))) := [
[[(0,700)],[(1,835)],[(2,1097)],[(3,6012)],[(4,6234)],[(5,797)],[(6,14603)],[(2,44),(7,566)]],
[[(8,771)],[(5,-102),(9,750)],[(10,451)],[(11,780)],[(12,14853)],[(13,732)],[(11,-160),(14,826)],[(3,6116),(15,1218)]],
[[(4,5899),(16,1209)],[(17,14603)],[(6,954),(18,725)],[(19,642)],[(12,680),(20,971)],[(21,481)],[(12,1987),(20,-106),(22,593)],[(23,587)]],
[[(24,193)],[(17,958),(25,693)],[(26,530)],[(27,268)]]
]
private theorem hc20_ok : spHermCheckSlice hc20_pts 27 500 30 8 hc20_LH hc20_LG 0 45 = true := by decide
private lemma hc20_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc20_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (27 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc20_pts 27 500 30 8 hc20_LH hc20_LG (by decide) hc20_ok g h

private def hc21_pts : List Nat := [0,3,4,5,6,7,10,11,12]
private def hc21_LH : List (List (List (Nat × Int))) := [
[[(0,825)],[(1,1691)],[(2,1914)],[(3,1689)],[(4,1812)],[(5,1970)],[(6,60)],[(7,455)],[(8,1034)]],
[[(9,1691)],[(0,633),(10,527)],[(11,1954)],[(5,1935),(12,99)],[(13,1829)],[(14,1812)],[(8,1067),(15,90)],[(16,422)],[(17,60)]],
[[(11,1842),(18,519)],[(2,1881),(19,530)],[(0,-339),(10,-423),(20,619)],[(4,1806),(21,94)],[(5,1852),(12,49),(22,97)],[(13,1798),(23,103)],[(7,413),(24,83)],[(8,705),(15,30),(25,75)],[(16,446),(26,89)]],
[[(27,1689)],[(28,1937)],[(29,1808)],[(0,-523),(10,-81),(20,-166),(30,547)],[(11,1848),(18,223),(31,100)],[(9,1629),(32,97)],[(3,1935),(33,94)],[(4,1806),(21,40),(34,89)],[(5,1687),(12,51),(22,25),(35,70)]],
[[(29,1810),(36,94)],[(37,1829)],[(28,1853),(38,107)],[(2,1840),(19,286),(39,100)],[(0,113),(10,-79),(20,-383),(30,-605),(40,124)],[(11,1865),(18,224),(31,57),(41,91)],[(14,1826),(42,110)],[(3,1853),(33,41),(43,95)],[(4,1809),(21,55),(34,41),(44,80)]],
[[(28,1967),(38,43),(45,91)],[(46,1812)],[(37,1798),(47,103)],[(1,1629),(48,97)],[(2,1856),(19,290),(39,57),(49,91)],[(0,-610),(10,119),(20,-34),(30,424),(40,-42),(50,77)],[(13,1809),(23,67),(51,86)],[(14,1799),(42,45),(52,81)],[(3,1967),(33,52),(43,27),(53,87)]],
[[(54,60)],[(55,1071)],[(56,422)],[(27,1935),(57,94)],[(46,1826),(58,110)],[(37,1809),(47,67),(59,86)],[(0,169),(10,-316),(20,633),(30,-377),(50,-23),(60,86)],[(11,1897),(18,455),(31,34),(41,20),(61,99)],[(9,1689),(32,39),(62,80)]],
[[(56,446),(63,89)],[(64,422)],[(55,705),(65,80)],[(29,1805),(36,54),(66,89)],[(27,1853),(57,41),(67,95)],[(46,1799),(58,45),(68,81)],[(2,1949),(19,76),(39,34),(49,20),(69,99)],[(0,234),(10,607),(20,-173),(30,460),(40,-65),(50,27),(60,-21),(70,81)],[(11,1909),(18,-59),(31,44),(41,17),(61,19),(71,102)]],
[[(55,1030),(65,32),(72,81)],[(73,60)],[(64,446),(74,89)],[(28,1687),(38,37),(45,21),(75,70)],[(29,1810),(36,39),(66,41),(76,80)],[(27,1967),(57,52),(67,27),(77,87)],[(1,1689),(48,39),(78,80)],[(2,1822),(19,574),(39,44),(49,17),(69,19),(79,102)],[(0,578),(10,-431),(20,334),(30,-198),(40,12),(50,-42),(60,21),(70,-22),(80,83)]]
]
private def hc21_LG : List (List (List (Nat × Int))) := [
[[(0,126)],[(1,187)],[(2,153)],[(3,2778)],[(4,264)],[(5,273)],[(6,5094)],[(7,4888)]],
[[(8,3837)],[(9,157)],[(10,200)],[(11,234)],[(12,296)],[(3,1827),(13,270)],[(14,4288)],[(15,4682)]],
[[(6,5090),(16,209)],[(1,11),(17,174)],[(12,-18),(18,246)],[(3,1171),(13,-15),(19,325)],[(4,-28),(20,240)],[(15,4679),(21,160)],[(6,5154),(16,71),(22,194)],[(7,4885),(23,155)]],
[[(6,521),(16,-4),(22,-4),(24,198)],[(7,1306),(23,23),(25,366)],[(8,1157),(26,263)],[(27,239)],[(28,242)],[(29,2777)],[(8,670),(26,6),(30,319)],[(14,1087),(31,450)]],
[[(28,-11),(32,283)],[(29,1173),(33,303)],[(34,264)],[(15,581),(21,25),(35,317)],[(29,1826),(33,-26),(36,264)],[(34,-36),(37,214)],[(38,267)],[(39,147)]],
[[(40,243)],[(41,148)],[(41,90),(42,153)],[(43,179)],[(44,131)]]
]
private theorem hc21_ok0 : spHermCheckSlice hc21_pts 59 1000 30 2 hc21_LH hc21_LG 0 15 = true := by decide
private theorem hc21_ok1 : spHermCheckSlice hc21_pts 59 1000 30 2 hc21_LH hc21_LG 15 15 = true := by decide
private theorem hc21_ok2 : spHermCheckSlice hc21_pts 59 1000 30 2 hc21_LH hc21_LG 30 15 = true := by decide
private lemma hc21_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc21_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (59 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_slices3 hc21_pts 59 1000 30 2 hc21_LH hc21_LG (by decide) hc21_ok0 hc21_ok1 hc21_ok2 g h

private def hc22_pts : List Nat := [1,2,5,6,8,10,11]
private def hc22_LH : List (List (List (Nat × Int))) := [
[[(0,238)],[(1,600)],[(2,610)],[(3,485)],[(4,544)],[(5,19)],[(6,19)]],
[[(7,600)],[(0,-140),(8,194)],[(9,537)],[(2,600),(10,32)],[(11,575)],[(12,19)],[(5,-1),(13,20)]],
[[(14,610)],[(15,537)],[(0,-192),(8,-136),(16,33)],[(1,492),(17,29)],[(18,568)],[(3,610),(19,32)],[(11,536),(20,33)]],
[[(21,485)],[(14,600),(22,32)],[(7,492),(23,29)],[(0,9),(8,-171),(16,14),(24,23)],[(25,582)],[(2,484),(10,12),(26,22)],[(3,600),(19,16),(27,28)]],
[[(28,544)],[(29,575)],[(25,566),(30,44)],[(18,580),(31,45)],[(0,132),(8,78),(16,-15),(24,-4),(32,21)],[(4,543),(33,27)],[(9,574),(34,35)]],
[[(35,19)],[(36,19)],[(21,610),(37,32)],[(14,484),(22,12),(38,22)],[(28,543),(39,27)],[(0,237),(8,-1),(16,-14),(32,5),(40,23)],[(1,600),(17,12),(41,26)]],
[[(42,19)],[(35,-1),(43,20)],[(29,536),(44,33)],[(21,600),(37,16),(45,28)],[(15,574),(46,35)],[(7,600),(23,12),(47,26)],[(0,-140),(8,192),(16,-8),(24,-9),(40,-5),(48,24)]]
]
private def hc22_LG : List (List (List (Nat × Int))) := [
[[(0,226)],[(1,328)],[(2,378)],[(3,3397)],[(4,148)],[(5,5887)],[(6,6793)],[(7,116)]],
[[(3,2216),(8,198)],[(9,345)],[(10,177)],[(6,6784),(11,354)],[(12,5882)],[(13,252)],[(5,2803),(14,400)],[(12,2254),(15,484)]],
[[(16,171)],[(17,2224)],[(6,1300),(11,110),(18,225)],[(19,423)],[(17,3335),(20,682)],[(21,338)],[(5,1405),(14,-60),(22,389)],[(23,233)]],
[[(24,147)],[(25,183)],[(26,100)],[(27,123)]]
]
private theorem hc22_ok : spHermCheckSlice hc22_pts 9 100 30 8 hc22_LH hc22_LG 0 45 = true := by decide
private lemma hc22_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc22_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (9 / 100 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc22_pts 9 100 30 8 hc22_LH hc22_LG (by decide) hc22_ok g h

private def hc23_pts : List Nat := [3,5,6,7,8,10]
private def hc23_LH : List (List (List (Nat × Int))) := [
[[(0,623)],[(1,1374)],[(2,1374)],[(3,1374)],[(4,1374)],[(5,45)]],
[[(6,1374)],[(7,618)],[(8,1412)],[(9,1412)],[(10,1420)],[(4,1373),(11,65)]],
[[(12,1374)],[(13,1412)],[(7,-180),(14,591)],[(8,1417),(15,88)],[(9,1409),(16,86)],[(3,1373),(17,65)]],
[[(18,1374)],[(10,1409),(19,88)],[(13,1417),(20,88)],[(7,-180),(14,-321),(21,496)],[(8,1409),(15,42),(22,75)],[(2,1373),(23,65)]],
[[(24,1374)],[(9,1417),(16,43),(25,77)],[(10,1409),(19,46),(26,75)],[(13,1409),(20,42),(27,75)],[(7,-255),(14,-266),(21,-488),(28,89)],[(1,1373),(29,65)]],
[[(30,45)],[(24,1373),(31,65)],[(18,1373),(32,65)],[(12,1373),(33,65)],[(6,1373),(34,65)],[(0,-620),(35,63)]]
]
private def hc23_LG : List (List (List (Nat × Int))) := [
[[(0,70)],[(1,120)],[(2,120)],[(3,120)],[(4,120)],[(5,4265)],[(6,172)],[(7,240)]],
[[(8,245)],[(5,426),(9,262)],[(10,51)],[(8,-26),(11,173)],[(5,426),(9,-48),(12,259)],[(13,255)],[(14,51)],[(13,-8),(15,178)]],
[[(6,-37),(16,247)],[(17,51)],[(7,-17),(18,172)],[(19,51)],[(20,63)]]
]
private theorem hc23_ok : spHermCheckSlice hc23_pts 11 200 50 2 hc23_LH hc23_LG 0 45 = true := by decide
private lemma hc23_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc23_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (11 / 200 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc23_pts 11 200 50 2 hc23_LH hc23_LG (by decide) hc23_ok g h

private def hc24_pts : List Nat := [1,2,4,5,6,10,11,15]
private def hc24_LH : List (List (List (Nat × Int))) := [
[[(0,420)],[(1,805)],[(2,879)],[(3,967)],[(4,930)],[(5,951)],[(6,866)],[(7,838)]],
[[(8,805)],[(0,-238),(9,344)],[(10,914)],[(11,30)],[(3,932),(12,44)],[(13,30)],[(5,988),(14,52)],[(15,880)]],
[[(10,877),(16,54)],[(2,912),(17,56)],[(0,-107),(9,-294),(18,109)],[(19,969)],[(20,30)],[(21,875)],[(22,882)],[(23,982)]],
[[(24,967)],[(25,30)],[(26,969)],[(0,-199),(9,320),(18,-133),(27,121)],[(1,906),(28,48)],[(4,967),(29,81)],[(19,929),(30,61)],[(6,852),(31,56)]],
[[(32,930)],[(24,932),(33,44)],[(34,30)],[(8,906),(35,48)],[(0,-129),(9,-144),(18,-66),(27,332),(36,147)],[(3,932),(12,22),(37,38)],[(4,961),(29,53),(38,49)],[(5,905),(14,14),(39,45)]],
[[(23,949),(40,56)],[(41,30)],[(7,873),(42,57)],[(32,967),(43,81)],[(24,932),(33,22),(44,38)],[(0,-125),(9,-166),(18,224),(27,-273),(36,-77),(45,53)],[(1,854),(28,19),(46,42)],[(4,925),(29,71),(38,17),(47,54)]],
[[(48,866)],[(23,987),(40,40),(49,48)],[(15,879),(50,61)],[(26,929),(51,61)],[(32,961),(43,53),(52,49)],[(8,854),(35,19),(53,42)],[(0,159),(9,-266),(18,109),(27,-235),(36,-85),(45,7),(54,40)],[(3,971),(12,21),(37,20),(55,49)]],
[[(21,837),(56,54)],[(22,878),(57,61)],[(5,981),(14,20),(39,27),(58,47)],[(48,852),(59,56)],[(23,905),(40,27),(49,5),(60,39)],[(32,925),(43,71),(52,17),(61,54)],[(24,971),(33,21),(44,20),(62,49)],[(0,97),(9,287),(18,-196),(27,197),(36,49),(45,-28),(54,-6),(63,36)]]
]
private def hc24_LG : List (List (List (Nat × Int))) := [
[[(0,322)],[(1,6249)],[(2,4011)],[(3,453)],[(4,2329)],[(5,444)],[(6,2158)],[(7,3744)]],
[[(8,441)],[(9,3462)],[(4,9310),(10,1501)],[(11,421)],[(6,10279),(12,2630)],[(13,715)],[(14,616)],[(1,2015),(15,554)]],
[[(16,428)],[(17,10140)],[(18,360)],[(19,609)],[(20,735)],[(19,-42),(21,484)],[(5,-160),(22,397)],[(23,569)]],
[[(7,4212),(24,974)],[(25,456)],[(6,372),(12,26),(26,382)],[(7,2709),(24,345),(27,357)],[(14,-126),(28,731)],[(29,131)],[(25,-63),(30,292)],[(29,278),(31,408)]],
[[(2,4327),(32,852)],[(33,620)],[(9,2081),(34,903)],[(17,139),(35,518)]]
]
private theorem hc24_ok : spHermCheckSlice hc24_pts 13 250 30 8 hc24_LH hc24_LG 0 45 = true := by decide
private lemma hc24_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc24_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (13 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc24_pts 13 250 30 8 hc24_LH hc24_LG (by decide) hc24_ok g h

private def hc25_pts : List Nat := [0,1,3,5,6,7,10]
private def hc25_LH : List (List (List (Nat × Int))) := [
[[(0,617)],[(1,1479)],[(2,1426)],[(3,1359)],[(4,1412)],[(5,1355)],[(6,45)]],
[[(7,1479)],[(0,-496),(8,368)],[(9,1404)],[(10,1364)],[(3,1416),(11,91)],[(4,1345),(12,87)],[(13,45)]],
[[(9,1425),(14,64)],[(2,1402),(15,63)],[(0,-242),(8,-559),(16,113)],[(5,1407),(17,91)],[(18,1229)],[(10,1427),(19,91)],[(20,45)]],
[[(21,1359)],[(22,1364)],[(23,1410)],[(0,49),(8,133),(16,-165),(24,559)],[(1,1404),(25,87)],[(9,1463),(14,34),(26,85)],[(3,1370),(11,48),(27,56)]],
[[(28,1412)],[(21,1416),(29,91)],[(30,1229)],[(7,1404),(31,87)],[(0,-176),(8,-583),(16,92),(24,10),(32,61)],[(1,1421),(25,59),(33,64)],[(10,1501),(19,46),(34,57)]],
[[(23,1352),(35,87)],[(28,1345),(36,87)],[(22,1427),(37,91)],[(2,1463),(15,32),(38,85)],[(7,1421),(31,59),(39,64)],[(0,77),(8,286),(16,90),(24,-529),(32,-20),(40,65)],[(18,1276),(41,67)]],
[[(42,45)],[(43,45)],[(44,45)],[(21,1370),(29,48),(45,56)],[(22,1501),(37,46),(46,57)],[(30,1276),(47,67)],[(0,119),(8,585),(16,-52),(24,-155),(32,-29),(40,18),(48,53)]]
]
private def hc25_LG : List (List (List (Nat × Int))) := [
[[(0,372)],[(1,514)],[(2,395)],[(3,634)],[(4,380)],[(5,453)],[(6,7619)],[(7,355)]],
[[(8,398)],[(4,-72),(9,374)],[(5,-56),(10,333)],[(11,439)],[(12,7443)],[(1,1),(13,297)],[(11,-2),(14,456)],[(15,104)]],
[[(3,354),(16,551)],[(17,8484)],[(6,580),(18,368)],[(12,36),(19,459)],[(20,558)],[(21,237)],[(20,-12),(22,314)],[(17,1078),(23,403)]],
[[(24,212)],[(25,380)],[(26,216)],[(27,189)]]
]
private theorem hc25_ok : spHermCheckSlice hc25_pts 11 200 50 4 hc25_LH hc25_LG 0 45 = true := by decide
private lemma hc25_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc25_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (11 / 200 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc25_pts 11 200 50 4 hc25_LH hc25_LG (by decide) hc25_ok g h

private def hc26_pts : List Nat := [0,2,3,5,6,10]
private def hc26_LH : List (List (List (Nat × Int))) := [
[[(0,457)],[(1,1837)],[(2,1837)],[(3,1693)],[(4,60)],[(5,60)]],
[[(2,1833),(6,111)],[(0,-618),(7,101)],[(8,1441)],[(9,1847)],[(10,1649)],[(11,60)]],
[[(1,1833),(12,111)],[(13,1441)],[(0,-618),(7,66),(14,77)],[(15,60)],[(9,1811),(16,93)],[(17,60)]],
[[(18,1693)],[(19,1847)],[(20,60)],[(0,503),(7,-54),(14,-25),(21,67)],[(8,1712),(22,103)],[(3,1846),(23,90)]],
[[(24,60)],[(25,1649)],[(19,1811),(26,93)],[(13,1712),(27,103)],[(0,305),(7,-33),(14,-15),(21,8),(28,62)],[(10,1810),(29,109)]],
[[(30,60)],[(31,60)],[(32,60)],[(18,1846),(33,90)],[(25,1810),(34,109)],[(0,-620),(7,66),(14,31),(21,-17),(28,-9),(35,68)]]
]
private def hc26_LG : List (List (List (Nat × Int))) := [
[[(0,1742)],[(1,508)],[(2,508)],[(3,306)],[(4,9726)],[(5,10398)],[(6,319)],[(0,4276),(7,1414)]],
[[(8,355)],[(9,4277)],[(10,9305)],[(11,317)],[(9,10385),(12,1149)],[(13,282)],[(14,9305)],[(5,1461),(15,254)]],
[[(16,210)],[(17,134)],[(10,2116),(18,571)],[(19,334)],[(20,246)]]
]
private theorem hc26_ok : spHermCheckSlice hc26_pts 139 1000 30 4 hc26_LH hc26_LG 0 45 = true := by decide
private lemma hc26_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc26_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (139 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc26_pts 139 1000 30 4 hc26_LH hc26_LG (by decide) hc26_ok g h

private def hc27_pts : List Nat := [0,1,2,5,10]
private def hc27_LH : List (List (List (Nat × Int))) := [
[[(0,367)],[(1,1236)],[(2,42)],[(3,1236)],[(4,42)]],
[[(5,1236)],[(0,-118),(6,70)],[(1,1234),(7,71)],[(8,42)],[(9,42)]],
[[(10,42)],[(5,1234),(11,71)],[(0,237),(6,-218),(12,175)],[(13,42)],[(14,42)]],
[[(15,1236)],[(16,42)],[(17,42)],[(0,-118),(6,30),(12,-21),(18,60)],[(3,1234),(19,71)]],
[[(20,42)],[(21,42)],[(22,42)],[(15,1234),(23,71)],[(0,237),(6,-146),(12,108),(18,-144),(24,156)]]
]
private def hc27_LG : List (List (List (Nat × Int))) := [
[[(0,65)],[(1,123)],[(2,3344)],[(3,123)],[(4,3344)],[(2,657),(5,188)],[(6,117)],[(7,3428)]],
[[(8,3490)],[(9,76)],[(10,3490)],[(11,3320)],[(4,657),(12,188)],[(13,118)],[(14,78)]]
]
private theorem hc27_ok : spHermCheckSlice hc27_pts 87 500 30 2 hc27_LH hc27_LG 0 45 = true := by decide
private lemma hc27_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc27_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (87 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc27_pts 87 500 30 2 hc27_LH hc27_LG (by decide) hc27_ok g h

private def hc28_pts : List Nat := [0,1,2,4,6,10,15]
private def hc28_LH : List (List (List (Nat × Int))) := [
[[(0,826)],[(1,1899)],[(2,1898)],[(3,1900)],[(4,60)],[(5,1884)],[(6,1912)]],
[[(3,1895),(7,115)],[(0,-271),(8,780)],[(1,1897),(9,114)],[(10,1898)],[(11,1893)],[(12,1943)],[(13,1862)]],
[[(10,1895),(14,112)],[(3,1897),(7,55),(15,97)],[(0,-269),(8,-387),(16,678)],[(2,1897),(17,114)],[(18,1947)],[(19,60)],[(20,60)]],
[[(1,1897),(9,59),(21,98)],[(2,1895),(17,54),(22,98)],[(10,1897),(14,57),(23,100)],[(0,-277),(8,-382),(16,-667),(24,119)],[(25,60)],[(26,1875)],[(27,1911)]],
[[(28,60)],[(29,1893)],[(30,1947)],[(31,60)],[(0,348),(8,-124),(16,-518),(24,39),(32,72)],[(18,1532),(33,76)],[(12,1954),(34,85)]],
[[(6,1883),(35,84)],[(27,1941),(36,86)],[(37,60)],[(13,1873),(38,85)],[(30,1532),(39,76)],[(0,-192),(8,-557),(16,581),(24,-16),(32,-16),(40,78)],[(11,1633),(41,79)]],
[[(5,1910),(42,86)],[(26,1861),(43,85)],[(44,60)],[(12,1909),(34,42),(45,73)],[(27,1954),(36,44),(46,74)],[(29,1633),(47,79)],[(0,-316),(8,-300),(16,686),(24,-34),(32,-24),(40,27),(48,70)]]
]
private def hc28_LG : List (List (List (Nat × Int))) := [
[[(0,1777)],[(1,2612)],[(2,2669)],[(3,2546)],[(4,39863)],[(5,1060)],[(6,224)],[(2,-340),(7,1775)]],
[[(8,2513)],[(0,-418),(9,2704)],[(10,1081)],[(11,1029)],[(12,6167)],[(3,-171),(13,1801)],[(1,-299),(14,2547)],[(15,608)]],
[[(16,37386)],[(17,37352)],[(8,-150),(18,1811)],[(19,39775)],[(20,1173)],[(21,1138)],[(16,8452),(22,1015)],[(12,25919),(23,3938)]],
[[(24,473)],[(25,924)],[(0,182),(9,469),(26,6860)],[(19,-1724),(27,1971)]]
]
private theorem hc28_ok : spHermCheckSlice hc28_pts 57 1000 30 16 hc28_LH hc28_LG 0 45 = true := by decide
private lemma hc28_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc28_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (57 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc28_pts 57 1000 30 16 hc28_LH hc28_LG (by decide) hc28_ok g h

private def hc29_pts : List Nat := [0,1,4,5,6,7,10]
private def hc29_LH : List (List (List (Nat × Int))) := [
[[(0,699)],[(1,1943)],[(2,1948)],[(3,1685)],[(4,1786)],[(5,1675)],[(6,60)]],
[[(2,1941),(7,88)],[(0,-687),(8,347)],[(9,1490)],[(10,1603)],[(3,1732),(11,108)],[(4,1897),(12,114)],[(13,60)]],
[[(1,1946),(14,88)],[(15,1490)],[(0,-715),(8,-252),(16,131)],[(4,1947),(12,79),(17,82)],[(5,1599),(18,97)],[(19,1658)],[(20,60)]],
[[(21,1685)],[(22,1603)],[(23,1950)],[(0,527),(8,462),(16,-133),(24,95)],[(1,1849),(14,43),(25,102)],[(15,1682),(26,95)],[(3,1942),(11,52),(27,87)]],
[[(23,1783),(28,104)],[(21,1732),(29,108)],[(30,1602)],[(2,1850),(7,41),(31,102)],[(0,-597),(8,-445),(16,135),(24,-56),(32,76)],[(1,1942),(14,50),(25,56),(33,86)],[(10,1671),(34,107)]],
[[(30,1672),(35,101)],[(23,1899),(28,31),(36,82)],[(37,1658)],[(9,1682),(38,95)],[(2,1943),(7,39),(31,56),(39,86)],[(0,603),(8,272),(16,-100),(24,39),(32,-20),(40,66)],[(19,1911),(41,105)]],
[[(42,60)],[(43,60)],[(44,60)],[(21,1942),(29,52),(45,87)],[(22,1671),(46,107)],[(37,1911),(47,105)],[(0,-254),(8,-700),(16,163),(24,-77),(32,37),(40,-14),(48,81)]]
]
private def hc29_LG : List (List (List (Nat × Int))) := [
[[(0,332)],[(1,99)],[(2,100)],[(3,430)],[(4,1027)],[(5,381)],[(6,2636)],[(7,79)]],
[[(0,-1092),(8,400)],[(4,1340),(9,262)],[(5,196),(10,164)],[(11,119)],[(12,2594)],[(13,82)],[(14,122)],[(3,559),(15,204)]],
[[(4,1436),(9,222),(16,128)],[(17,2415)],[(6,249),(18,137)],[(12,888),(19,179)],[(20,51)],[(21,95)],[(20,-9),(22,130)],[(23,157)]],
[[(24,89)],[(17,357),(25,131)],[(26,55)],[(27,59)]]
]
private theorem hc29_ok : spHermCheckSlice hc29_pts 83 1000 30 1 hc29_LH hc29_LG 0 45 = true := by decide
private lemma hc29_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc29_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (83 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc29_pts 83 1000 30 1 hc29_LH hc29_LG (by decide) hc29_ok g h

private def hc30_pts : List Nat := [1,2,5,7,8,10,15]
private def hc30_LH : List (List (List (Nat × Int))) := [
[[(0,807)],[(1,1876)],[(2,60)],[(3,1876)],[(4,1644)],[(5,60)],[(6,60)]],
[[(7,1876)],[(0,-209),(8,774)],[(9,1875)],[(10,1922)],[(3,1794),(11,110)],[(12,1763)],[(13,1849)]],
[[(14,60)],[(15,1875)],[(0,798),(8,-1),(16,85)],[(17,1849)],[(18,1951)],[(10,1983),(19,119)],[(20,60)]],
[[(21,1876)],[(22,1922)],[(18,1846),(23,115)],[(0,-209),(8,-769),(16,-22),(24,88)],[(1,1794),(25,110)],[(9,1759),(26,112)],[(12,1872),(27,119)]],
[[(28,1644)],[(21,1794),(29,110)],[(17,1947),(30,121)],[(7,1794),(31,110)],[(0,-567),(8,1),(16,-30),(24,8),(32,67)],[(4,1709),(33,99)],[(34,1951)]],
[[(35,60)],[(36,1763)],[(22,1983),(37,119)],[(15,1759),(38,112)],[(28,1709),(39,99)],[(0,-745),(8,1),(16,-39),(24,10),(32,17),(40,69)],[(10,1983),(19,88),(41,80)]],
[[(42,60)],[(34,1846),(43,115)],[(44,60)],[(36,1872),(45,119)],[(13,1947),(46,121)],[(22,1983),(37,88),(47,80)],[(0,798),(8,-1),(16,42),(24,-11),(32,-18),(40,-18),(48,68)]]
]
private def hc30_LG : List (List (List (Nat × Int))) := [
[[(0,64)],[(1,113)],[(2,2328)],[(3,113)],[(4,1491)],[(5,2812)],[(6,2328)],[(7,112)]],
[[(8,134)],[(4,629),(9,183)],[(10,120)],[(11,430)],[(12,458)],[(13,106)],[(11,421),(14,181)],[(15,111)]],
[[(16,130)],[(17,2329)],[(18,110)],[(13,-15),(19,121)],[(12,386),(20,196)],[(21,113)],[(5,562),(22,111)],[(23,59)]],
[[(24,111)],[(17,-294),(25,84)],[(26,130)],[(10,-13),(27,106)]]
]
private theorem hc30_ok : spHermCheckSlice hc30_pts 67 1000 30 1 hc30_LH hc30_LG 0 45 = true := by decide
private lemma hc30_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc30_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (67 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc30_pts 67 1000 30 1 hc30_LH hc30_LG (by decide) hc30_ok g h

private def hc31_pts : List Nat := [0,3,4,6,7,8,10,15]
private def hc31_LH : List (List (List (Nat × Int))) := [
[[(0,696)],[(1,1363)],[(2,1585)],[(3,50)],[(4,1453)],[(5,1682)],[(6,1536)],[(7,1631)]],
[[(8,1363)],[(0,693),(9,73)],[(10,1588)],[(5,1647),(11,78)],[(12,1413)],[(13,1607)],[(14,1587)],[(15,1541)]],
[[(10,1583),(16,72)],[(2,1587),(17,72)],[(0,-209),(9,-146),(18,640)],[(4,1102),(19,68)],[(5,1486),(11,51),(20,71)],[(12,1506),(21,88)],[(22,50)],[(23,1547)]],
[[(24,50)],[(25,1649)],[(26,1104)],[(0,-510),(9,43),(18,-451),(27,162)],[(10,1535),(16,35),(28,62)],[(8,1093),(29,66)],[(12,1591),(21,56),(30,64)],[(31,1443)]],
[[(26,1451),(32,90)],[(33,1413)],[(25,1487),(34,73)],[(2,1535),(17,35),(35,62)],[(0,360),(9,161),(18,-480),(27,-201),(36,127)],[(10,1577),(16,33),(28,26),(37,77)],[(5,1668),(11,63),(20,44),(38,69)],[(39,1554)]],
[[(25,1680),(34,21),(40,77)],[(41,1607)],[(33,1506),(42,88)],[(1,1093),(43,66)],[(2,1577),(17,38),(35,26),(44,77)],[(0,-677),(9,-36),(18,-86),(27,107),(36,-28),(45,59)],[(4,1428),(19,54),(46,85)],[(14,1434),(47,94)]],
[[(7,1533),(48,97)],[(49,1587)],[(50,50)],[(33,1591),(42,56),(51,64)],[(25,1669),(34,46),(40,4),(52,69)],[(26,1428),(32,34),(53,85)],[(0,-204),(9,-166),(18,630),(27,96),(36,-76),(45,1),(54,63)],[(13,1545),(55,97)]],
[[(6,1628),(56,103)],[(39,1538),(57,95)],[(31,1545),(58,77)],[(23,1441),(59,72)],[(15,1551),(60,96)],[(49,1434),(61,94)],[(41,1545),(62,97)],[(0,-426),(9,26),(18,-170),(27,-54),(36,41),(45,7),(54,-9),(63,58)]]
]
private def hc31_LG : List (List (List (Nat × Int))) := [
[[(0,804)],[(1,1949)],[(2,676)],[(3,18667)],[(4,936)],[(5,1240)],[(6,4416)],[(7,853)]],
[[(8,756)],[(9,566)],[(10,376)],[(11,3786)],[(3,5074),(12,2724)],[(13,774)],[(14,6077)],[(1,-959),(15,596)]],
[[(11,3726),(16,12551)],[(3,6622),(12,4918),(17,1892)],[(4,174),(18,510)],[(19,15583)],[(20,175)],[(21,433)],[(13,-38),(22,394)],[(19,8395),(23,5310)]],
[[(24,612)],[(25,439)],[(19,123),(23,1649),(26,773)],[(6,3468),(27,1354)],[(28,1049)],[(29,906)],[(30,868)],[(14,5085),(31,1472)]],
[[(32,1073)],[(33,779)],[(0,-74),(34,923)],[(11,3717),(16,1657),(35,1031)]]
]
private theorem hc31_ok : spHermCheckSlice hc31_pts 13 250 50 8 hc31_LH hc31_LG 0 45 = true := by decide
private lemma hc31_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc31_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (13 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc31_pts 13 250 50 8 hc31_LH hc31_LG (by decide) hc31_ok g h

private def hc32_pts : List Nat := [2,3,4,5,6,10,11]
private def hc32_LH : List (List (List (Nat × Int))) := [
[[(0,538)],[(1,1384)],[(2,42)],[(3,1293)],[(4,1131)],[(5,289)],[(6,42)]],
[[(7,1384)],[(0,-514),(8,59)],[(1,1383),(9,61)],[(10,1142)],[(3,1139),(11,79)],[(12,281)],[(5,274),(13,65)]],
[[(14,42)],[(7,1383),(15,61)],[(0,535),(8,-29),(16,52)],[(17,1131)],[(10,1290),(18,90)],[(19,42)],[(12,281),(20,67)]],
[[(21,1293)],[(22,1142)],[(23,1131)],[(0,-57),(8,5),(16,-4),(24,195)],[(1,1287),(9,28),(25,78)],[(26,1315)],[(17,1207),(27,83)]],
[[(28,1131)],[(21,1139),(29,79)],[(22,1290),(30,90)],[(7,1287),(15,28),(31,78)],[(0,-58),(8,2),(16,1),(24,-186),(32,60)],[(4,1207),(33,83)],[(26,1313),(34,79)]],
[[(35,289)],[(36,281)],[(37,42)],[(38,1315)],[(28,1207),(39,83)],[(0,-14),(8,-3),(16,7),(24,-461),(32,72),(40,267)],[(1,1386),(9,30),(25,24),(41,56)]],
[[(42,42)],[(35,274),(43,65)],[(36,281),(44,67)],[(23,1207),(45,83)],[(38,1313),(46,79)],[(7,1386),(15,30),(31,24),(47,56)],[(0,-13),(8,5),(16,-8),(24,461),(32,-72),(40,-260),(48,60)]]
]
private def hc32_LG : List (List (List (Nat × Int))) := [
[[(0,65)],[(1,105)],[(2,1646)],[(3,80)],[(4,890)],[(5,1771)],[(6,1816)],[(2,-139),(7,82)]],
[[(8,97)],[(4,777),(9,131)],[(10,789)],[(6,1765),(11,56)],[(12,1765)],[(13,62)],[(10,875),(14,160)],[(15,81)]],
[[(12,1815),(16,60)],[(17,1771)],[(17,491),(18,106)],[(19,168)],[(20,93)],[(21,424)],[(5,491),(22,104)],[(21,410),(23,108)]],
[[(24,84)],[(25,66)],[(26,108)],[(27,67)]]
]
private theorem hc32_ok : spHermCheckSlice hc32_pts 43 500 30 1 hc32_LH hc32_LG 0 45 = true := by decide
private lemma hc32_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc32_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (43 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc32_pts 43 500 30 1 hc32_LH hc32_LG (by decide) hc32_ok g h

private def hc33_pts : List Nat := [0,1,2,5,6,7,8,10]
private def hc33_LH : List (List (List (Nat × Int))) := [
[[(0,428)],[(1,958)],[(2,986)],[(3,914)],[(4,913)],[(5,877)],[(6,917)],[(7,30)]],
[[(8,958)],[(0,-141),(9,403)],[(1,939),(10,174)],[(11,881)],[(3,948),(12,58)],[(4,947),(13,53)],[(5,889),(14,52)],[(15,30)]],
[[(16,986)],[(8,939),(17,174)],[(0,-263),(9,-226),(18,252)],[(6,916),(19,51)],[(11,888),(20,56)],[(3,911),(12,20),(21,40)],[(4,911),(13,19),(22,41)],[(23,30)]],
[[(24,914)],[(25,881)],[(26,917)],[(0,55),(9,223),(18,-34),(27,335)],[(1,974),(10,99),(28,63)],[(2,914),(29,46)],[(16,974),(30,56)],[(3,897),(12,29),(21,10),(31,37)]],
[[(32,913)],[(24,948),(33,58)],[(25,888),(34,56)],[(8,974),(17,99),(35,63)],[(0,59),(9,-297),(18,-178),(27,-176),(36,156)],[(1,909),(10,80),(28,41),(37,42)],[(2,912),(29,16),(38,44)],[(11,969),(20,29),(39,39)]],
[[(40,877)],[(32,947),(41,53)],[(24,911),(33,20),(42,40)],[(16,914),(30,4),(43,45)],[(8,909),(17,80),(35,41),(44,42)],[(0,92),(9,-265),(18,-34),(27,191),(36,-230),(45,106)],[(1,981),(10,90),(28,23),(37,2),(46,49)],[(6,984),(19,26),(47,39)]],
[[(26,916),(48,51)],[(40,889),(49,52)],[(32,911),(41,19),(50,41)],[(2,974),(29,5),(38,20),(51,51)],[(16,912),(30,18),(43,14),(52,41)],[(8,981),(17,90),(35,23),(44,2),(53,49)],[(0,-152),(9,107),(18,45),(27,-331),(36,87),(45,-45),(54,42)],[(5,906),(14,25),(55,38)]],
[[(56,30)],[(57,30)],[(58,30)],[(24,897),(33,29),(42,10),(59,37)],[(25,969),(34,29),(60,39)],[(26,983),(48,30),(61,39)],[(40,906),(49,25),(62,38)],[(0,74),(9,209),(18,277),(27,32),(36,201),(45,-115),(54,-3),(63,60)]]
]
private def hc33_LG : List (List (List (Nat × Int))) := [
[[(0,344)],[(1,599)],[(2,274)],[(3,405)],[(4,423)],[(5,2573)],[(6,3279)],[(7,10293)]],
[[(2,205),(8,366)],[(9,532)],[(4,132),(10,481)],[(5,3212),(11,842)],[(6,3144),(12,633)],[(13,581)],[(14,10027)],[(15,287)]],
[[(5,3291),(11,498),(16,865)],[(6,2694),(12,314),(17,742)],[(13,-120),(18,368)],[(3,-106),(19,363)],[(20,10469)],[(7,997),(21,465)],[(14,1203),(22,549)],[(20,976),(23,733)]],
[[(24,829)],[(25,411)],[(20,463),(23,104),(26,425)],[(24,-22),(27,660)],[(28,641)],[(29,153)],[(28,9),(30,541)],[(7,1285),(21,-128),(31,852)]],
[[(32,347)],[(14,1191),(22,-109),(33,577)],[(34,478)],[(35,239)]]
]
private theorem hc33_ok : spHermCheckSlice hc33_pts 11 250 30 8 hc33_LH hc33_LG 0 45 = true := by decide
private lemma hc33_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc33_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (11 / 250 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc33_pts 11 250 30 8 hc33_LH hc33_LG (by decide) hc33_ok g h

private def hc34_pts : List Nat := [0,2,3,5,10]
private def hc34_LH : List (List (List (Nat × Int))) := [
[[(0,350)],[(1,1776)],[(2,1776)],[(3,1737)],[(4,60)]],
[[(2,1774),(5,86)],[(0,-512),(6,108)],[(7,60)],[(8,60)],[(9,60)]],
[[(1,1774),(10,86)],[(11,60)],[(0,-512),(6,74),(12,78)],[(13,60)],[(14,60)]],
[[(15,1737)],[(16,60)],[(17,60)],[(0,-135),(6,26),(12,11),(18,98)],[(3,1743),(19,102)]],
[[(20,60)],[(21,60)],[(22,60)],[(15,1743),(23,102)],[(0,332),(6,-79),(12,-34),(18,-307),(24,247)]]
]
private def hc34_LG : List (List (List (Nat × Int))) := [
[[(0,782)],[(1,99)],[(2,99)],[(3,227)],[(4,4780)],[(5,82)],[(0,4595),(6,710)],[(7,4817)]],
[[(8,5021)],[(9,85)],[(10,4817)],[(11,5021)],[(4,958),(12,264)],[(13,205)],[(14,102)]]
]
private theorem hc34_ok : spHermCheckSlice hc34_pts 173 1000 30 2 hc34_LH hc34_LG 0 45 = true := by decide
private lemma hc34_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc34_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (173 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc34_pts 173 1000 30 2 hc34_LH hc34_LG (by decide) hc34_ok g h

private def hc35_pts : List Nat := [0,2,3,5,6,10,11]
private def hc35_LH : List (List (List (Nat × Int))) := [
[[(0,245)],[(1,669)],[(2,674)],[(3,673)],[(4,611)],[(5,21)],[(6,21)]],
[[(2,668),(7,43)],[(0,-204),(8,140)],[(9,604)],[(10,608)],[(11,605)],[(12,164)],[(13,21)]],
[[(1,672),(14,43)],[(15,604)],[(0,-227),(8,-90),(16,40)],[(17,21)],[(10,648),(18,37)],[(19,21)],[(12,584),(20,81)]],
[[(21,673)],[(22,608)],[(23,21)],[(0,-219),(8,-107),(16,31),(24,29)],[(9,611),(25,36)],[(3,674),(26,31)],[(4,521),(27,33)]],
[[(28,611)],[(29,605)],[(22,648),(30,37)],[(15,611),(31,36)],[(0,105),(8,-11),(16,-5),(24,-2),(32,22)],[(11,583),(33,43)],[(3,650),(26,10),(34,34)]],
[[(35,21)],[(36,164)],[(37,21)],[(21,674),(38,31)],[(29,583),(39,43)],[(0,243),(8,24),(16,-20),(24,-8),(32,3),(40,24)],[(9,675),(25,12),(41,31)]],
[[(42,21)],[(43,21)],[(36,584),(44,81)],[(28,521),(45,33)],[(21,650),(38,10),(46,34)],[(15,675),(31,12),(47,31)],[(0,-242),(8,42),(16,10),(24,3),(32,-3),(40,-5),(48,24)]]
]
private def hc35_LG : List (List (List (Nat × Int))) := [
[[(0,1443)],[(1,1889)],[(2,1657)],[(3,791)],[(4,1046)],[(5,26372)],[(6,30641)],[(7,929)]],
[[(0,142),(8,1464)],[(9,671)],[(10,10758)],[(11,29290)],[(12,26538)],[(13,922)],[(10,26074),(14,3672)],[(15,1664)]],
[[(12,30600),(16,310)],[(17,915)],[(5,-280),(18,889)],[(6,9639),(19,1823)],[(20,1417)],[(21,12651)],[(11,6802),(22,2311)],[(21,7889),(23,2034)]],
[[(24,1929)],[(25,1191)],[(26,1432)],[(27,1018)]]
]
private theorem hc35_ok : spHermCheckSlice hc35_pts 14 125 30 32 hc35_LH hc35_LG 0 45 = true := by decide
private lemma hc35_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc35_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (14 / 125 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc35_pts 14 125 30 32 hc35_LH hc35_LG (by decide) hc35_ok g h

private def hc36_pts : List Nat := [1,4,5,6,7,10,15]
private def hc36_LH : List (List (List (Nat × Int))) := [
[[(0,292)],[(1,653)],[(2,572)],[(3,701)],[(4,648)],[(5,655)],[(6,627)]],
[[(7,653)],[(0,-194),(8,219)],[(4,707),(9,44)],[(10,21)],[(11,661)],[(12,589)],[(13,706)]],
[[(14,572)],[(15,708)],[(0,212),(8,-169),(16,110)],[(17,654)],[(7,613),(18,41)],[(3,712),(19,44)],[(20,21)]],
[[(21,701)],[(22,21)],[(23,654)],[(0,-235),(8,170),(16,18),(24,30)],[(17,688),(25,46)],[(2,588),(26,45)],[(5,699),(27,39)]],
[[(15,647),(28,40)],[(29,661)],[(1,613),(30,41)],[(23,688),(31,46)],[(0,11),(8,-286),(16,-44),(24,-20),(32,40)],[(11,681),(33,42)],[(34,21)]],
[[(13,654),(35,38)],[(6,588),(36,38)],[(21,712),(37,44)],[(14,588),(38,45)],[(29,681),(39,42)],[(0,-221),(8,154),(16,-111),(24,-4),(32,5),(40,30)],[(3,631),(19,25),(41,26)]],
[[(12,626),(42,40)],[(5,704),(27,29),(43,29)],[(44,21)],[(13,699),(35,13),(45,28)],[(46,21)],[(21,631),(37,25),(47,26)],[(0,104),(8,-246),(16,54),(24,-7),(32,12),(40,-9),(48,25)]]
]
private def hc36_LG : List (List (List (Nat × Int))) := [
[[(0,40)],[(1,331)],[(2,266)],[(3,60)],[(4,51)],[(5,346)],[(6,42)],[(7,35)]],
[[(8,49)],[(9,826)],[(2,312),(10,85)],[(11,43)],[(12,39)],[(13,35)],[(5,373),(14,89)],[(15,51)]],
[[(16,39)],[(17,842)],[(15,2),(18,39)],[(19,58)],[(6,-3),(20,40)],[(21,21)],[(11,-7),(22,31)],[(23,27)]],
[[(24,842)],[(17,-1),(25,32)],[(1,422),(26,78)],[(9,-105),(27,26)]]
]
private theorem hc36_ok : spHermCheckSlice hc36_pts 7 125 30 1 hc36_LH hc36_LG 0 45 = true := by decide
private lemma hc36_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc36_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (7 / 125 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc36_pts 7 125 30 1 hc36_LH hc36_LG (by decide) hc36_ok g h

private def hc37_pts : List Nat := [0,1,3,5,6,7]
private def hc37_LH : List (List (List (Nat × Int))) := [
[[(0,825)],[(1,1979)],[(2,1898)],[(3,1487)],[(4,1550)],[(5,1487)]],
[[(6,1979)],[(0,-653),(7,503)],[(8,1898)],[(9,1487)],[(3,1546),(10,116)],[(4,1483),(11,111)]],
[[(8,1896),(12,86)],[(2,1896),(13,86)],[(0,-263),(7,-771),(14,145)],[(5,1546),(15,116)],[(16,60)],[(9,1546),(17,116)]],
[[(18,1487)],[(19,1487)],[(20,1550)],[(0,84),(7,245),(14,-38),(21,782)],[(1,1895),(22,113)],[(8,1976),(12,45),(23,109)]],
[[(24,1550)],[(18,1546),(25,116)],[(26,60)],[(6,1895),(27,113)],[(0,-263),(7,-771),(14,120),(21,-1),(28,81)],[(1,1895),(22,80),(29,79)]],
[[(20,1483),(30,111)],[(24,1483),(31,111)],[(19,1546),(32,116)],[(2,1976),(13,45),(33,109)],[(6,1895),(27,80),(34,79)],[(0,84),(7,245),(14,-38),(21,-777),(28,-23),(35,89)]]
]
private def hc37_LG : List (List (List (Nat × Int))) := [
[[(0,96)],[(1,171)],[(2,118)],[(3,1491)],[(4,1554)],[(5,1491)],[(6,102)],[(7,110)]],
[[(4,1482),(8,174)],[(5,1544),(9,160)],[(10,1492)],[(1,16),(11,71)],[(10,1543),(12,176)],[(13,2327)],[(3,1543),(14,168)],[(15,99)]],
[[(16,99)],[(17,161)],[(17,-1),(18,73)],[(19,103)],[(20,96)]]
]
private theorem hc37_ok : spHermCheckSlice hc37_pts 57 1000 30 1 hc37_LH hc37_LG 0 45 = true := by decide
private lemma hc37_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc37_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (57 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc37_pts 57 1000 30 1 hc37_LH hc37_LG (by decide) hc37_ok g h

private def hc38_pts : List Nat := [0,4,5,6,7,10,11]
private def hc38_LH : List (List (List (Nat × Int))) := [
[[(0,766)],[(1,1967)],[(2,1702)],[(3,1828)],[(4,1745)],[(5,60)],[(6,61)]],
[[(7,1967)],[(0,-761),(8,86)],[(3,1919),(9,114)],[(4,1690),(10,111)],[(11,1681)],[(12,61)],[(13,60)]],
[[(14,1702)],[(15,1923)],[(0,518),(8,-104),(16,490)],[(7,1876),(17,109)],[(18,60)],[(2,1920),(19,94)],[(3,1699),(9,63),(20,74)]],
[[(15,1825),(21,108)],[(22,1693)],[(1,1876),(23,109)],[(0,-547),(8,110),(16,-509),(24,87)],[(7,1901),(17,76),(25,80)],[(26,1693)],[(2,1825),(19,40),(27,97)]],
[[(22,1741),(28,114)],[(29,1681)],[(30,60)],[(1,1901),(23,76),(31,80)],[(0,324),(8,-65),(16,302),(24,-27),(32,65)],[(11,1678),(33,105)],[(26,1741),(34,114)]],
[[(35,60)],[(36,61)],[(14,1920),(37,94)],[(38,1693)],[(29,1678),(39,105)],[(0,-49),(8,119),(16,-746),(24,67),(32,-25),(40,94)],[(7,1965),(17,32),(25,14),(41,78)]],
[[(42,61)],[(43,60)],[(15,1700),(21,38),(44,74)],[(14,1825),(37,40),(45,97)],[(38,1741),(46,114)],[(1,1965),(23,32),(31,14),(47,78)],[(0,36),(8,-118),(16,747),(24,-67),(32,25),(40,-56),(48,76)]]
]
private def hc38_LG : List (List (List (Nat × Int))) := [
[[(0,1904)],[(1,2762)],[(2,1956)],[(3,13914)],[(4,2065)],[(5,41322)],[(6,40916)],[(7,1920)]],
[[(8,1954)],[(2,315),(9,1999)],[(3,18857),(10,4108)],[(11,40791)],[(5,41320),(12,398)],[(5,4116),(12,-613),(13,1897)],[(6,12359),(14,2832)],[(15,39027)]],
[[(16,2161)],[(17,1976)],[(15,334),(18,2401)],[(19,2820)],[(17,625),(20,2100)],[(21,13914)],[(11,9781),(22,2364)],[(21,18894),(23,3885)]],
[[(24,2101)],[(25,1886)],[(26,2860)],[(27,1870)]]
]
private theorem hc38_ok : spHermCheckSlice hc38_pts 83 1000 30 16 hc38_LH hc38_LG 0 45 = true := by decide
private lemma hc38_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc38_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (83 / 1000 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc38_pts 83 1000 30 16 hc38_LH hc38_LG (by decide) hc38_ok g h

private def hc39_pts : List Nat := [1,2,3,5,6,10]
private def hc39_LH : List (List (List (Nat × Int))) := [
[[(0,473)],[(1,1341)],[(2,42)],[(3,1340)],[(4,999)],[(5,42)]],
[[(6,1341)],[(0,-469),(7,60)],[(1,1340),(8,60)],[(9,1006)],[(3,1186),(10,73)],[(11,42)]],
[[(12,42)],[(6,1340),(13,60)],[(0,473),(7,-30),(14,52)],[(15,42)],[(9,1182),(16,83)],[(17,42)]],
[[(18,1340)],[(19,1006)],[(20,42)],[(0,-469),(7,30),(14,-17),(21,49)],[(1,1221),(8,29),(22,68)],[(4,1161),(23,80)]],
[[(24,999)],[(18,1186),(25,73)],[(19,1182),(26,83)],[(6,1221),(13,29),(27,68)],[(0,366),(7,-23),(14,14),(21,-9),(28,46)],[(3,1320),(10,34),(29,65)]],
[[(30,42)],[(31,42)],[(32,42)],[(24,1161),(33,80)],[(18,1320),(25,34),(34,65)],[(0,-473),(7,30),(14,-17),(21,12),(28,-8),(35,47)]]
]
private def hc39_LG : List (List (List (Nat × Int))) := [
[[(0,143)],[(1,160)],[(2,3291)],[(3,217)],[(4,1808)],[(5,3796)],[(2,7),(6,146)],[(7,180)]],
[[(4,1652),(8,190)],[(9,1651)],[(10,3291)],[(11,78)],[(9,3746),(12,618)],[(13,93)],[(14,3798)],[(15,146)]],
[[(5,1415),(16,222)],[(17,117)],[(10,564),(18,224)],[(19,226)],[(20,78)]]
]
private theorem hc39_ok : spHermCheckSlice hc39_pts 61 500 30 2 hc39_LH hc39_LG 0 45 = true := by decide
private lemma hc39_bound (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hc39_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (61 / 500 : ℝ) * Aval g ^ 2 :=
  spHerm_of_full hc39_pts 61 500 30 2 hc39_LH hc39_LG (by decide) hc39_ok g h

private abbrev T := true
private abbrev F := false

private def certGrids : List (List (Grid5 × Nat)) := [
[(((T,F,T,F,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4616806),
 (((T,T,T,F,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4743834),
 (((F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4450379),
 (((T,F,F,T,T),(F,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4714758),
 (((T,T,F,T,F),(T,T,F,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4688233),
 (((F,T,T,F,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4655494),
 (((T,T,F,F,T),(T,F,F,F,F),(T,T,T,F,F),(F,F,F,F,F),(F,F,F,F,F)),4668535),
 (((T,F,T,F,T),(T,F,F,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4608295)],
[(((T,F,F,T,T),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4697041),
 (((T,F,F,F,T),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4748339),
 (((T,T,F,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4775550),
 (((T,F,T,F,T),(T,T,F,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4737092),
 (((T,F,T,F,T),(F,T,F,F,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4604052),
 (((F,F,T,T,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4633921),
 (((T,F,F,T,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4757374),
 (((F,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F),(F,F,F,F,F)),4833253)],
[(((F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4599817),
 (((F,T,T,T,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4728133),
 (((T,T,F,F,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4870921),
 (((T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4683841),
 (((T,F,T,F,T),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4868550),
 (((T,F,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F),(F,F,F,F,F)),4856727),
 (((F,T,T,F,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4784689),
 (((F,F,F,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4866181)],
[(((F,T,T,F,T),(T,T,F,F,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4873295),
 (((T,T,F,T,F),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4866181),
 (((T,F,T,T,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4675082),
 (((T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4599817),
 (((T,T,T,F,T),(F,T,F,F,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4861449),
 (((T,T,F,F,T),(T,T,T,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4800769),
 (((F,T,T,F,F),(T,F,T,T,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4837930),
 (((T,F,F,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4873295)],
[(((F,F,T,T,T),(T,T,F,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4793864),
 (((T,T,T,F,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4892368),
 (((T,F,T,T,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4601933),
 (((T,F,T,T,F),(T,T,F,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4734849),
 (((F,T,F,F,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F),(F,F,F,F,F)),4863814),
 (((T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4861449),
 (((T,F,F,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4800769),
 (((F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F),(F,F,F,F,F),(F,F,F,F,F)),4712536)]
]

private def certPtsList : List (List Nat) := [hc0_pts,hc1_pts,hc2_pts,hc3_pts,hc4_pts,hc5_pts,hc6_pts,hc7_pts,hc8_pts,hc9_pts,hc10_pts,hc11_pts,hc12_pts,hc13_pts,hc14_pts,hc15_pts,hc16_pts,hc17_pts,hc18_pts,hc19_pts,hc20_pts,hc21_pts,hc22_pts,hc23_pts,hc24_pts,hc25_pts,hc26_pts,hc27_pts,hc28_pts,hc29_pts,hc30_pts,hc31_pts,hc32_pts,hc33_pts,hc34_pts,hc35_pts,hc36_pts,hc37_pts,hc38_pts,hc39_pts]

private def h1OrbGrids : List (List Grid5) := [
[((T,T,T,T,F),(T,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,T,F),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F))],
[((T,T,T,F,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,F,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,F,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,F,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,F,T,T,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,F,T,T,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,F,T,T,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,F,T,T,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F))],
[((F,T,T,T,T),(T,F,T,T,T),(T,T,F,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,F,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,F,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,F,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,F,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,F,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,F,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,F,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F))],
[((T,F,T,T,T),(F,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,F),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,F),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,F,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,F,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,F,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,F,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,F,T,T,T),(T,T,T,T,F),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,T,F,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F))],
[((T,F,T,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,F),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,F),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,F),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,F),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,F,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,F,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,F,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,F,T,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,F,T,T,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,T,F,F),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,F),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,F,T,T,F),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,T,T,F),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F))],
[((T,F,F,T,T),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(F,T,T,T,T),(T,T,T,T,F),(T,T,F,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,F,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,T,F,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,F,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,F,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,F,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,F,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F))],
[((T,F,T,F,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,F,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(T,T,T,T,F),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,F,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,F,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,F,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(F,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(F,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(F,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,F),(T,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,F),(T,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,F,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(T,T,F,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,F),(T,F,T,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,F),(T,F,T,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,F,T,T),(T,F,T,T,T),(T,T,T,F,F),(T,T,T,F,F),(F,F,F,F,F))],
[((T,T,T,F,T),(T,T,F,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(T,F,T,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(T,F,T,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(T,F,T,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,F,T,T,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,F,T),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,F,T),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,F,T),(T,T,F,T,F),(T,T,T,F,F),(F,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,T,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,T,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,T),(T,T,T,F,F),(T,F,F,F,F),(T,F,F,F,F))],
[((F,T,T,T,T),(T,T,T,T,F),(T,F,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,T),(T,F,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,T),(T,F,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,T,F),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,T,F),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,T,F),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(T,T,T,F,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,F,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(T,T,F,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(T,T,F,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,F,T,T,T),(T,T,F,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(T,F,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(T,F,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F))],
[((T,T,T,T,F),(F,T,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,T),(F,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,F),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,F),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,T,F,T,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,F,T,T,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,F,T,T,T),(T,T,T,T,F),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,F),(F,T,T,T,T),(T,F,F,F,F),(T,F,F,F,F))],
[((F,T,T,T,T),(T,F,T,T,F),(F,T,T,T,T),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,F),(F,T,T,T,T),(T,F,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,F,T),(T,T,F,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,T),(T,T,F,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,T),(T,T,F,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,F,T),(T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,F,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,F,T,T),(T,T,T,F,T),(T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,F),(T,T,F,T,T),(T,T,T,F,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,T,F),(T,F,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,T),(T,F,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(F,T,T,T,T),(T,F,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(T,T,T,T,F),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,F,T,T,T),(T,T,T,T,F),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,T,T,F),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F))],
[((T,T,T,T,F),(T,T,T,F,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,F,T,T),(T,T,T,F,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(T,T,F,T,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,T,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,T,T),(F,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,F,T),(T,T,T,T,F),(T,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,F,T,T,T),(T,T,F,T,T),(T,T,F,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,T),(F,T,T,F,T),(T,F,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,T,F),(F,T,T,F,T),(F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(F,T,T,F,T),(F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,F,F,T),(T,T,T,F,T),(F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((T,T,T,F,F),(F,T,T,T,T),(F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,F),(F,T,T,T,T),(F,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,F,T,T),(F,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,F,F,T,T),(T,T,T,F,T),(T,T,T,T,F),(T,T,F,F,F),(T,F,F,F,F))],
[((T,T,T,F,T),(T,T,T,T,F),(F,F,F,T,T),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,T,T),(T,T,F,T,F),(T,F,F,T,T),(T,T,F,F,F),(T,F,F,F,F)),
 ((F,T,T,F,T),(T,T,T,F,F),(T,T,F,T,T),(T,T,F,F,F),(T,F,F,F,F))]
]

private def h1ShiftWits : List (List (List Nat)) := [
[[0,0,0,809735,222482,216066,808066,811293,212945,220945,228956,835281],[432080,16086,8098,472290,630490,216094,808090,3548,8093,433745,620881,835363],[8086,16080,0,8135,0,412898,819298,3868,409745,424093,83612,630556],
 [432086,424080,0,35302,408098,0,808082,8163,0,614545,24093,835356],[8080,424086,0,432102,630466,216085,0,8081,24145,827345,819363,638493],[33686,627280,8066,20898,222498,622485,0,811293,425763,220945,228956,835281],
 [0,0,8094,0,835294,622494,228894,3868,236956,0,83612,630556],[0,16066,0,1940,3841,58247,998736,3522,16129,634243,450248,611335],[0,828894,638736,0,420936,608091,0,3522,436968,618883,985553,892498],
 [0,16082,0,438504,56083,608104,0,811847,16163,419363,373575,35340],[0,820894,638736,16098,436936,824091,0,3522,446086,57105,866769,611335],[0,24066,0,414482,9736,162580,82882,3522,42891,75523,580163,892498],
 [0,820866,432080,0,4481,824104,808076,811847,43521,414556,819329,35340],[0,24094,0,414466,72083,529927,432076,219537,246787,633737,35368,754002],[0,24082,0,414490,164545,0,161922,232136,851525,704398,35368,433735],
 [0,227294,8069,414485,436935,0,632080,3522,446086,633733,858449,163548]],
[[0,617682,42882,24098,812902,209704,0,3522,42891,207683,904785,212942],[0,617694,0,414466,408102,308231,808086,811847,43521,4737,628929,900177],[0,227266,204555,0,408135,425682,33675,219537,246787,81995,614548,753987],
 [0,617666,232100,414494,873890,236873,27280,232136,851525,485190,614548,835345],[0,407056,0,809927,630504,224066,161940,8133,437148,490563,409736,730248],[0,225680,0,0,43015,224082,538247,811847,436955,530307,221329,212964],
 [0,16080,8075,24091,0,224090,808091,8133,212177,628956,93193,848521],[0,424080,424080,2580,630491,0,808104,637457,611363,628929,409740,155589],[0,424086,0,24104,162260,611298,0,493777,578641,163975,526150,417735],
 [0,627280,1922,820894,417704,825691,0,8133,113481,932572,228956,730248],[41939,19286,0,211298,417684,825684,435298,811847,436964,875089,610129,212964],[0,428880,8076,24085,0,533255,228866,637457,825735,704398,35355,155589],
 [32096,25686,424080,820890,0,436898,217704,819847,113481,358153,409736,377923],[0,620880,211275,24082,38473,0,409682,16129,436964,670289,221329,819346],[0,827280,614480,820866,408091,620890,0,819847,834568,209736,93193,409731],
 [0,422480,0,836898,38491,224082,291591,227857,825735,485190,409740,373827]],
[[0,25680,812880,0,408073,620866,228873,914563,972549,633740,526150,819345],[0,204235,638736,8094,611278,985033,730247,3522,0,409745,30556,212964],[0,324293,233938,8094,611304,314130,569929,8133,16163,424093,83604,212940],
 [0,16071,296267,8074,611304,35280,161926,16135,611363,86785,0,163147],[0,627271,1936,836879,630465,35280,161922,124673,789831,633864,35368,0],[0,284171,8075,438748,898566,244171,593938,0,3540,220946,220956,163548],
 [0,617680,8075,438491,740456,66245,27280,3522,0,433745,419356,212955],[0,16080,8075,438478,630466,271369,697868,8133,16163,424093,614568,232155],[72160,424080,8075,438491,630465,244171,500037,16135,611363,614568,0,212937],
 [0,323915,8075,581969,630466,676168,27280,124673,789831,163975,614548,638493],[0,203851,422480,24067,222504,608075,569925,0,3540,220946,409736,12945],[0,16080,422480,24078,222504,224080,409669,819847,16163,424093,83586,783175],
 [323603,424080,422480,837761,408065,224080,768775,8163,611363,614568,0,35368],[0,284165,838480,609673,630467,608069,161936,0,6721,220946,409736,611335],[0,219271,609703,609673,43015,609554,499467,212968,252947,433745,12936,212964],
 [0,424071,838480,233923,43015,283595,969554,3847,409745,424093,83586,212940]],
[[0,243973,752402,71185,77329,283595,808080,417745,616145,614568,0,163147],[0,323915,838480,698894,373441,121926,808080,163548,232264,163975,164738,0],[1936,226256,0,8065,226246,608075,161936,16135,115089,634243,409736,161923],
 [1936,504258,0,8070,898566,608075,998736,124673,825921,490563,450248,163521],[0,710686,8083,8094,630490,224080,808086,811847,16163,408081,36232,848521],[0,424080,0,8085,630479,224080,499467,219537,611363,618883,12936,155589],
 [1936,16086,0,828898,740456,224080,0,232136,789831,530307,985553,417735],[0,897874,0,8074,408098,0,969554,637457,0,419363,83586,4614],[0,16080,0,836879,630466,608087,0,493777,851523,628956,373575,212936],
 [0,302686,0,836865,630465,0,808080,161987,369041,628929,164738,123585],[0,820871,810247,414465,835270,162050,33686,0,84674,633755,417745,163548],[0,364037,42882,414466,575848,573257,313032,8133,43521,209693,86785,232155],
 [0,243979,42886,414466,835266,162054,299468,16135,825735,633737,75347,212937],[0,219280,487686,625682,9665,506697,824086,0,633768,633755,228956,611335],[0,228880,609676,625682,417684,741705,616080,212968,0,236956,30556,212964],
 [0,364043,609676,625682,109532,825680,616086,3847,236956,209693,83604,212940]],
[[0,244363,331593,219270,417684,121936,824086,417745,227345,633737,0,163147],[0,820880,609676,625670,835265,825680,808087,163548,164231,811355,35368,0],[0,99486,638736,0,9665,811275,0,3522,84674,95441,0,730248],
 [0,627280,233938,0,9679,825680,616086,8133,32136,633763,94801,979537],[0,627280,296267,20883,222498,811287,824086,16135,110289,57105,228956,161923],[0,509074,1936,0,835270,0,0,124673,393031,932572,866769,163521],
 [0,707458,432080,0,9674,811275,432087,811847,43521,435281,209425,848521],[567833,627286,0,208083,9685,811275,616080,219537,825735,75523,30556,155589],[0,820880,0,0,835265,811275,808075,232136,811333,875089,580163,417735],
 [0,901058,8103,414498,835294,825680,616086,637457,72387,414556,83604,4614],[0,820880,432080,0,575848,825680,824080,493777,954513,820956,819329,212936],[0,905886,809680,836883,835266,0,808087,161987,369041,704398,35368,123585],
 [0,101074,609703,219290,28890,38503,0,212968,633768,316232,77443,730248],[801945,219280,838480,625682,28879,0,0,3847,95441,227335,102801,979537],[726800,219280,752402,219266,221992,99467,0,417745,250307,633733,409736,161923],
 [0,507486,838480,633698,816082,832080,0,163548,743745,358153,450248,163521]],
[[0,309058,609680,219270,28865,608080,0,610243,0,4737,83586,4614],[0,219286,0,625670,816070,0,0,979537,875089,209736,373575,212936],[0,786316,233936,42882,2908,125123,569929,405122,432144,611368,914024,8144],
 [0,3549,296267,42886,2908,121948,161926,296197,210962,833758,409758,754002],[0,16068,406722,8076,16078,66243,27280,637136,44482,96841,904785,212944],[0,122842,0,42886,16104,244163,697868,811847,432144,614544,913990,630551],
 [0,445904,204555,8076,16067,419281,500037,217093,210962,614544,614530,753989],[0,730325,8080,8076,16104,753923,27280,486086,432144,827339,614548,617740],[272473,0,296261,627271,431068,608091,409669,216139,436968,96841,235340,235367],
 [0,371926,310668,933905,2260,608078,409669,13129,24155,614544,914002,409750],[0,42259,0,990161,32065,608091,768775,827527,64398,614544,38544,526150],[0,0,8080,627271,813441,958748,409669,518089,833743,827339,164738,409750],
 [0,418573,487682,1921,235292,608078,499467,405136,44500,617731,235340,212944],[0,126025,8080,316168,235292,608104,969554,405126,44615,235368,914002,235350],[0,730314,8080,232072,744721,749121,808080,731847,212929,913990,164738,235350],
 [0,137243,233936,42882,16091,608078,808086,405122,44481,117649,463822,315394]],
[[0,221149,296267,8076,210897,608091,499467,296197,42883,96841,235340,694601],[0,193156,1936,232076,16078,958748,0,486082,876489,913793,985553,212944],[0,526050,8080,874889,16104,749121,0,696227,748425,999753,373575,902604],
 [0,2267,96264,162950,812866,209704,808904,8130,811367,614544,757394,235337],[0,828484,407745,596553,597352,209704,43073,8130,42891,614544,209733,235338],[0,122831,204555,153095,812865,425665,43073,16129,833750,614544,914000,235343],
 [827552,268517,609671,609675,617665,308231,26697,212946,636944,633733,757394,161931],[839065,525840,0,268357,744721,308231,37896,424129,425740,4738,914000,630551],[954000,674379,323589,609675,812867,236867,33675,64771,210949,485200,566160,753989],
 [0,751769,0,307467,812865,308231,808904,811847,636944,209735,308995,385928],[0,63504,204555,0,812870,425682,26697,217093,118601,614544,757394,161925],[0,122327,432080,33680,812890,209678,27280,486086,42891,199751,515985,341513],
 [0,357538,0,312594,820898,897041,697868,708177,710604,566146,485190,485830],[0,591193,310668,833669,32085,54312,409700,13129,8776,209735,694791,356485],[0,42259,0,162950,227298,608079,91593,827527,93006,614544,38544,327747],
 [0,525727,8086,833669,812865,236865,409669,13123,697804,566146,485186,505804]],
[[0,0,8075,8072,857415,477761,162817,235538,8140,164294,209731,0],[0,0,8075,8072,122818,408065,424072,8133,88840,17744,235346,617739],[364560,0,8075,8072,345225,42580,582216,99404,611364,827339,614554,579144],
 [3545,0,8075,990161,122818,263388,162817,353481,811344,0,220929,123906],[435536,0,424080,1936,2241,224070,587528,0,8129,18256,42251,565126],[44647,0,25033,25680,70225,224082,657352,216139,436955,164294,608521,0],
 [0,0,23049,746697,2241,224082,122689,628944,421788,17744,99403,697803],[0,962853,424080,501705,345225,611298,808080,305827,334857,827339,526150,497800],[3550,2402,232072,219280,227591,493905,417680,0,636944,932572,44354,731847],
 [254082,0,232072,211280,2754,873361,417680,235536,307920,328718,824520,0],[123609,0,666897,219280,631561,233699,458770,35340,425740,124295,19339,697803],[232086,24082,0,862682,954152,0,0,5137,854734,4483,377546,164420],
 [12880,422494,24089,0,677074,0,781575,5137,875089,735560,377566,595972],[609686,625682,0,465683,92648,0,228898,1955,97059,112385,863080,693773],[411280,219294,0,475471,249683,236866,0,1955,465930,420515,769571,586856],
 [838480,625694,0,677057,870657,0,157200,0,854734,735560,377566,164420]],
[[432094,817680,0,661071,0,367961,868883,941262,24273,570216,595176,630556],[14494,228880,0,467490,0,42055,459458,435537,164443,618280,2570,879694],[14482,219286,0,677077,539943,548263,653077,0,164443,570216,595176,164123],
 [233680,424094,0,273858,0,122781,781575,3857,617937,45211,104414,980643],[432086,424082,0,35302,835865,0,163166,939726,0,33537,104414,955585],[8080,420894,433735,661082,757925,0,0,935822,3523,741505,184775,955585],
 [33686,217682,216587,56277,0,932610,0,795660,812173,427875,94801,653852],[414480,217694,0,273858,0,162631,0,3537,812173,5453,98243,169415],[612880,627266,129049,273890,835294,327577,42329,3857,97059,46172,85193,996737],
 [835280,627294,417735,273890,363024,0,42333,935822,990876,956067,940225,537995],[436880,830494,136735,64271,0,209682,0,3537,812173,79815,75601,169415],[11286,22482,0,72266,835290,0,250905,3857,97059,408081,104394,996737],
 [812880,22494,631044,73683,363024,0,83037,939726,51921,66129,104394,537995],[211280,819294,450279,854671,0,42009,22498,795660,425763,618280,94824,672721],[409680,25666,64293,946472,0,0,83033,3537,425763,2244,626574,773889],
 [409686,25682,164737,0,773287,0,0,935822,592465,741505,184775,774337]],
[[632080,228894,0,54483,831013,97057,409685,8145,812173,618280,94824,653852],[808086,616082,0,48262,0,209684,0,0,812173,2244,626574,169415],[609680,616094,0,467457,28891,0,282000,0,97059,45211,104414,996737],
 [998736,616066,0,677066,162846,0,0,0,990876,741505,184775,537995],[8080,627271,376395,273351,177448,367961,0,771724,24273,588612,377546,638493],[432071,25680,655079,946472,815055,0,781575,771724,24145,163780,377566,638493],
 [432080,219271,0,48262,54809,608078,969569,1955,830557,2244,2570,393226],[609680,424071,0,427521,43015,0,572738,2275,16291,209821,104414,44493],[324619,25680,2600,669074,344552,0,980042,771724,622556,588612,377546,0],
 [203531,219280,1953,467458,637992,716328,228866,16093,812173,427867,269467,693773],[204549,364043,129036,467458,109532,548263,207333,2275,465930,209821,85193,47684],[609671,820880,638489,287508,798215,548263,326941,8081,164443,588612,377546,0],
 [812871,219280,2273,257866,977249,97057,22474,16093,812173,2255,47055,693773],[211280,228871,674256,854657,42021,207013,409665,16093,425763,815070,450270,217827],[838480,422471,525200,854657,935111,327581,286814,8081,622556,163780,377566,0],
 [835280,420871,287747,780709,326887,798247,742245,849688,797377,782017,940225,955585]],
[[363531,819280,450248,362704,753112,728792,362384,849688,163592,554315,530635,164552],[363531,323845,433735,287774,42973,82397,163166,0,797377,554315,530635,955585],[0,416135,8089,780065,123747,620957,0,427847,669135,901199,337358,638759],
 [0,624135,0,2905,852883,797326,951069,427847,669135,485190,164776,586856],[8096,616135,47712,113098,43585,449683,0,3847,104705,714397,176775,838739],[0,820881,671710,367909,954152,932609,829139,829122,851542,704398,775976,164420],
 [743940,24104,583525,780065,339073,0,587975,437129,851525,901199,164766,0],[42911,625684,353049,82727,0,548263,410457,3847,465930,822346,365575,0],[575833,820870,0,0,913923,548263,0,427847,851535,580067,365575,983197],
 [184544,723939,129541,0,677074,323024,0,829122,789288,307585,775945,693773],[123141,630494,16089,427396,0,530081,636957,136449,420164,427851,377576,661329],[614535,816082,371926,435396,0,123082,951065,136449,865951,738977,988771,879694],
 [212935,427294,0,82718,43015,0,420063,3847,288387,330951,96394,0],[8135,420866,0,64083,254171,224104,163140,619847,217949,741505,419747,155595],[638535,424082,0,4161,87108,0,379166,637468,222748,498397,96414,155595],
 [123141,420894,0,946472,42957,0,0,637447,825955,0,176775,512744]],
[[811335,217682,830750,56266,82713,123082,0,129477,0,932551,94801,919686],[835335,627266,458910,667283,417691,125903,0,129477,218269,851624,115612,579138],[32135,830494,0,4195,162846,2055,0,619847,0,743119,43601,919106],
 [614535,830466,585573,958862,0,367001,0,637447,168458,330521,629441,169415],[82949,228894,0,814557,831013,2250,450325,900177,25231,963809,102824,919686],[433735,616066,0,163811,162846,701133,0,979537,145358,0,176775,512722],
 [206729,222503,433952,2585,354314,620870,0,427847,420164,741505,377553,638489],[525410,977256,0,32104,0,265031,696723,226275,477188,704400,164776,169415],[425677,427297,0,300321,87113,741705,82401,829129,0,811853,84493,0],
 [203543,217704,638759,467457,637992,198855,0,232137,812453,79717,94801,338023],[690649,217673,638489,903516,798215,38617,0,163548,378057,458905,365575,538003],[623776,724323,0,273858,9674,811269,663136,619847,811869,41994,420643,579138],
 [0,61966,0,48262,831013,41990,0,212942,812453,814885,63054,919686],[889369,723875,0,677066,394825,0,879129,163548,378057,963809,586375,337994],[323599,364043,638489,903490,891921,0,0,714595,854734,370462,365575,0],
 [0,348935,0,836883,575848,0,0,226275,659523,578472,365575,538003]],
[[0,828935,89371,0,0,611291,731978,876490,129482,177095,629339,88711],[363671,816104,2280,988367,0,265031,732007,949271,0,558183,998991,850129],[566873,567489,1938,780697,579073,611265,0,668498,691929,782017,377923,638489]]
]

private def witsC1_10 : List Nat := [
864256,2528256,2438662,1185024,2849024,378630,2521860,70657,941058,57861,1651459,353027,2017028,1185025,2849026,378629,
1747485,168967,896267,1651479,1626972,168968,2684217,915598,838688,3302674,1677075,7764,330322,1871480,1949537,2528276,
3270668,168970,2684254,2684209,57881,169026,330335,168993,102792,1664403,353074,168971,1865040,378691,2855502,2017075,
2042694,2684208,1210697,2874698,64282,2445065,1689880,3347470,877084,38781,2432395,3334799,1753872,1741201,3347579,57990,
147588,1664386,1191505,359500,2017078,2849079,1210695,2874693,1197616,1197612,169012,3272890,2029632,1197628,1871482,491632,
2029603,2013496,330249,2013538,1197608,169027,523609,168994,115620,491446,3433068,168972,1865041,2684253,523610,2684207,
845227,147630,58032,2013495,169030,3272885,523613,330146,2019773,827330,1150119
]

private def witsC1_11 : List Nat := [
1734657,889861,857860,109058,2483459,353028,2017026,1185027,2849025,1210629,1638674,915485,1670688,3341075,7762,1626977,
169044,530040,3232267,1696276,889881,7775,491586,491553,491527,2483479,1788252,1342777,491528,3251598,934668,1342814,
1342769,491530,2438792,3328403,353075,1185074,2023502,378694,523600,1342768,2042698,491531,1210691,2874697,3277065,3232282,
2515470,857880,89872,77201,1683579,1721990,2541084,870781,2502799,3264395,3315588,832386,1191500,359505,2017079,2849078,
1210693,2874695,2861632,365628,169072,530042,2861616,365612,491572,1098170,2861608,1194329,491587,491554,2861603,1342818,
1342776,491529,2483630,2509227,1722032,7750,1865053,2690493,1342775,2763445,168866,2451620,168886,1194330,1419628,1342813,
523601,1342767,491532,988610,827559,141083,3309069,1715471,1734677,64391,1670780,1702800,2445078,3264273,889866,2515593,
3283602,953886,902664,77182,2647423,857984,2470796,1632287,1741185,1689989,109187,921994,877197,2496383,353080,1185081,
2023503,378696,359501,2017076,2042699,2849077,1210690,2874692,2016810,330260,1210406,1149499,2535791,330265,2016813,1210414,
169065,1943130,169045,1943150,2016829,2058309,330261,2200432,1734829,2438833,2058298,3258981,1149510,3258988,330266,2200435,
491557,1210401,2768753,1374786,491558,2016826,1149457,491578,2762432,1130334,1149452,1374778,1210430,1342811,523563,491535,
168873,3421879,2509219,1098119,2768755,1788254,1342810,2647447,523575,523564,1884863,491536,1098129,168869,845235,3328437,
1149456,1419621,1879486,523567,330152,1207989,1884858,1884862,588722
]

private def witsC1_12 : List Nat := [
141069,3289886,109078,1734664,1976703,2521984,3245182,1638796,2547471,2477083,70677,838780,3232391,2534800,2432273,3296287,
77185,857989,941187,57866,2451602,3347593,45197,1753994,3328383,353081,1185077,2023501,378690,2855503,2017080,2042696,
2849076,1210692,2874699,2848813,2848810,378414,7765,7785,2104430,2104410,168997,378430,168975,2684251,1865003,491433,
378401,220226,594033,168998,3341219,1247159,3272839,1626974,168976,1865015,3272849,2684250,594035,1976727,1865004,491429,
2555583,491540,2848829,2709872,555589,491541,378406,1194351,1310779,491545,102833,70829,1245541,2709875,1245548,1310790,
555578,491546,2848826,169018,1310737,2509235,1664437,3433061,1865007,537269,1310736,2872766,168872,587712,1291614,220218,
1310732,2555578,1098162,2555582,2023209,1204002,1204011,3354026,2534836,989105,1204027,2023204,1149859,10925,1204007,1247131,
3281327,1976700,2056614,947628,1976725,1149864,1149858,1976734,1149861,752036,3281326,1204031,2023217,1756563,3318177,1204015,
2515618,989106,715176,1756595,3318149,2447294,230847,537262,1756597,3318163,649659,2023233,10928,858031,1756554,1201807,
1756561,1201811,1201822,2543235,1754034,2543255,1859005,3281333,715198,651175,2543236,1756594,750529,3318148,1184768,2023172,
7719,1722952,2104416,109466,378369,175456,330353,175443,2104408,3354260,864668,2023317,378518,1184773,988182,988273,
988199,3354267,2023316,109463,3272844,864665,2023320,2861571,175448,555592,491542,3354264,1756556,2763401,3354261,864669,
2023326,3354270,2023323
]

private def witsC1_13 : List Nat := [
2868002,2868031,2868015,1311666,851618,359209,2868011,2522026,1702836,1311665,359217,1247123,1976737,2056616,1247155,1976709,
3440574,1247157,1976723,1894847,1207982,172219,2868027,2868007,1422767,3421851,359233,488368,1690031,922034,1872515,1422773,
1872535,517565,359204,827299,488365,115628,2647420,1385894,2647445,827298,827301,1422766,827304,2647454,2610596,1247114,
2543247,1247121,2543251,2543262,328615,1247154,1976708,2056638,1872516,2447809,2848768,1210369,7793,1943128,498016,498003,
2029571,2058312,330262,498008,359326,2522261,2528669,359172,220232,1943136,168999,2445466,359317,2522260,2528668,1210518,
1247116,2522264,3272841,2848773,1310833,1310759,1310742,359320,1098124,2528665,359323,2522270,359316,2522267,2445463,371974,
2035970,372122,1664673,731273,686496,371970,1204122,3328673,3421833,879776,903062,1204119,2496671,1735062,372119,3328671
]

private def witsC0a : List Nat := [
83573,2541155,2446184,2446186,2509143,1689943,1095018,51555,902773,3302742,1811821,245846,115559,883558,2605419,3302770,
3257956,896377,877172,330356,1747556,1097081,2483570,1702758,1095019,301421,2483542,3264359,1227094,192631,109174,2714231,
3252566,947559,134742,3475821,877155,3251573,269419,51558,3271801,1651570,491636,83556,941174,1050231,1856631,2534758,
3431019,432744,432746,3431018,3341143,857943,1728377,45172,134770,921956,1715555,1734773,1651542,2220374,2637421,2432359
]

private def witsC0b_0 : List Nat := [
26966,518262,518253,33209,1717367,891757,3401318,511349,188269,188266,350563,188259,350573,233079,2075832,2684759,
427110,680633,885944,3246455,3349335,1885881,1413734,26997,2071142,2200429,2542701,1374839,2542009,865910,511318,189270,
362358,890809,195191,350325,550246,1213549,2703981,356205,923494,189301,1716409,2865015,1878125,1878134,350294,2452582,
867257,1323607,2239607,1379256,2872505,3440486,1988183,3250104,1220983,511597,511587,27235,27242,27245
]

private def witsC0b_1 : List Nat := [
356195,189298,2781624,2548665,3336022,1220715,2710379,1220695,3246180,181860,562873,2201205,26994,549816,1188793,2200419,
195186,427111,3407975,2865010,3259506,227702,350326,2220658,2077799,3440487,356981,2053049,3246167,2206827,3246187,2671446,
505188,234084,3239798,246130,1232754,2232950,1717362,2452583,555623,1413735,898151,1374834,923064,511346,891747,1885369,
2703477,20836,1220708,2239339,2008150,2239319,866155,3413945,904121,2239332,344164,1343574,234091,891253,362603,234071,
2703971,524217,340664,350322
]

private def witsC0b_2 : List Nat := [
820567,1304919,1756345,3409849,975467,904124,2452579,981862,923491,2678887,135801,1214583,904548,981948,866135,1355637,
227701,1305273,3401315,1317735,3413948,1298795,3440483,1305190,820838,427107,814443,1227708,3342183,2071139,1877879,1136761,
1698165,2206807,1844156,820921,562020,1246325,550243,1144166,1413731,2014311,2872508,1137771,3239797,207989,981945,820924,
2052196,518007,814713,362583,1222073,712121,1143895,982871,2232949,3414372,1144249,2710359,2877813,3472505,2542455,1018556
]


/-! ### Section 5b: Kernel-verified orbit and canonical grid witness checkers -/

private def getCertGrid (tid : Nat) : Grid5 × Nat :=
  (certGrids.getD (tid / 8) []).getD (tid % 8) (gridEmpty, 5000000)

private def getOrbGrid (oid : Nat) : Grid5 :=
  (h1OrbGrids.getD (oid / 16) []).getD (oid % 16) gridEmpty

private def checkShiftWit (Eu : Grid5) (w : Nat) : Option Nat :=
  if w == 0 then some (elemWeight (gridPop Eu))
  else
    let tid := w % 64 - 1
    let m := w / 64
    let a := m % 5; let m := m / 5
    let b := m % 5; let m := m / 5
    let c := m % 5; let m := m / 5
    let d := m % 5; let m := m / 5
    let tx := m % 5; let ty := m / 5
    if detNat a b c d != 0 && tid < 40 then
      let tc := getCertGrid tid
      if gridAffSubset a b c d tx ty Eu tc.1 then some tc.2 else none
    else none

private def halfShifts2 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]

private def checkOrbShifts (G : Grid5) : List (Nat × Nat) → List Nat → Option Nat
  | [], [] => some 0
  | (dx, dy) :: hs, w :: ws =>
    match checkShiftWit (gridShiftAnd G dx dy) w with
    | none => none
    | some wt =>
      match checkOrbShifts G hs ws with
      | none => none
      | some rest => some (wt + rest)
  | _, _ => none

private def checkOrb (G : Grid5) (ws : List Nat) : Bool :=
  gridPop G == 13 &&
  match checkOrbShifts G halfShifts2 ws with
  | none => false
  | some tot => tot <= 57275510

private def checkOrbBlock (k : Nat) : Bool :=
  let gs := h1OrbGrids.getD k []
  let wss := h1ShiftWits.getD k []
  gs.length == wss.length && (gs.zip wss).all fun (G, ws) => checkOrb G ws

private theorem certGrids_match :
    (List.range 40).all (fun i => (getCertGrid i).1 == gridOfPts (certPtsList.getD i [])) = true := by decide
private theorem ok_orbs_0 : checkOrbBlock 0 = true := by decide
private theorem ok_orbs_1 : checkOrbBlock 1 = true := by decide
private theorem ok_orbs_2 : checkOrbBlock 2 = true := by decide
private theorem ok_orbs_3 : checkOrbBlock 3 = true := by decide
private theorem ok_orbs_4 : checkOrbBlock 4 = true := by decide
private theorem ok_orbs_5 : checkOrbBlock 5 = true := by decide
private theorem ok_orbs_6 : checkOrbBlock 6 = true := by decide
private theorem ok_orbs_7 : checkOrbBlock 7 = true := by decide
private theorem ok_orbs_8 : checkOrbBlock 8 = true := by decide
private theorem ok_orbs_9 : checkOrbBlock 9 = true := by decide
private theorem ok_orbs_10 : checkOrbBlock 10 = true := by decide
private theorem ok_orbs_11 : checkOrbBlock 11 = true := by decide
private theorem ok_orbs_12 : checkOrbBlock 12 = true := by decide

private def stepGrid (G : Grid5) (needNoPar4 : Bool) (ws : List Nat) : Option (List Nat) :=
  if gridMaxLine G <= 4 && (!needNoPar4 || gridNoPar4 G) && gridNoTwoEmpty G && gridFullDiff G then
    match ws with
    | [] => none
    | w :: rest =>
      let oid := w % 256
      let m := w / 256
      let a := m % 5; let m := m / 5
      let b := m % 5; let m := m / 5
      let c := m % 5; let m := m / 5
      let d := m % 5; let m := m / 5
      let tx := m % 5; let ty := m / 5
      if detNat a b c d != 0 && oid < 195 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
        some rest
      else none
  else some ws

private def checkC1Range (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    let G1 := gridSet baseC1 a
    runRange (fun b =>
      let G2 := gridSet G1 b
      runRange (fun c =>
        let G3 := gridSet G2 c
        runRange (fun d =>
          let G4 := gridSet G3 d
          runRange (fun e =>
            let G := gridSet G4 e
            if rowPop G.2.2.2.2 <= rowPop G.2.2.1 && gridLe G (gridRef3 G) then stepGrid G false else some)
            (d + 1) (24 - d)) (c + 1) (24 - c)) (b + 1) (24 - b)) (a + 1) (24 - a)) aLo aLen ws).isSome

private def checkC0a (ws : List Nat) : Bool :=
  (runList (fun r1 =>
    runList (fun r2 =>
      runList (fun r3 => stepGrid (row0123, r1, r2, r3, rowEmpty) true) triples5Rows) triples5Rows)
    [row012, row013] ws).isSome

private def checkC0b (ppos : Nat) (ws : List Nat) : Bool :=
  (runList (fun rp =>
    runList (fun rt1 =>
      runList (fun rt2 =>
        let G := match ppos with
          | 0 => (row0123, row0, rp, rt1, rt2)
          | 1 => (row0123, row0, rt1, rp, rt2)
          | _ => (row0123, row0, rt1, rt2, rp)
        stepGrid G true) triples5Rows) triples5Rows) pairs5Rows ws).isSome

private theorem ok_C1_10 : checkC1Range 10 1 witsC1_10 = true := by decide
private theorem ok_C1_11 : checkC1Range 11 1 witsC1_11 = true := by decide
private theorem ok_C1_12 : checkC1Range 12 1 witsC1_12 = true := by decide
private theorem ok_C1_13 : checkC1Range 13 12 witsC1_13 = true := by decide
private theorem ok_C0a : checkC0a witsC0a = true := by decide
private theorem ok_C0b_0 : checkC0b 0 witsC0b_0 = true := by decide
private theorem ok_C0b_1 : checkC0b 1 witsC0b_1 = true := by decide
private theorem ok_C0b_2 : checkC0b 2 witsC0b_2 = true := by decide

/-! ### Section 6: Affine line geometry and Grid5 <-> Finset F2 bridge -/

private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

private def b2n (b : Bool) : Nat := if b then 1 else 0

private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩


private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]

private def zmod5List : List (ZMod 5) := [0, 1, 2, 3, 4]

private def HposF2 : Finset F2 := (halfShiftsNat.map f2OfNat).toFinset
private def HnegF2 : Finset F2 := HposF2.image (-·)

private lemma zmod5List_mem : ∀ r : ZMod 5, r ∈ zmod5List := by decide
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 ∨ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private lemma dirListF2_det_ne_zero :
    ∀ p ∈ dirListF2, ∀ q ∈ dirListF2, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by decide
private lemma dirListF2_toFinset_card : dirListF2.toFinset.card = 6 := by decide
private lemma dirListF2_mem_10 : ((1 : ZMod 5), (0 : ZMod 5)) ∈ dirListF2.toFinset := by decide
private lemma dirListF2_erase10_card :
    (dirListF2.toFinset.erase ((1 : ZMod 5), (0 : ZMod 5))).card = 5 := by decide
private lemma halfShiftsNat_lt25 : ∀ u ∈ halfShiftsNat, u < 25 := by decide
private lemma halfShiftsNat_nodup : halfShiftsNat.Nodup := by decide
private lemma HposF2_disj : Disjoint HposF2 HnegF2 := by decide
private lemma HposF2_union : HposF2 ∪ HnegF2 = Finset.univ.erase (0 : F2) := by decide

private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card

private def maxLineF (E : Finset F2) : Nat :=
  dirListF2.foldl (fun best d =>
    zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) 0

private lemma foldl_max_ge_init {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun b x => max b (f x)) init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a l ih => exact le_trans (le_max_left _ _) (ih _)

private lemma foldl_max_le_iff {α : Type*} (l : List α) (f : α → Nat) (init k : Nat) :
    l.foldl (fun b x => max b (f x)) init ≤ k ↔ init ≤ k ∧ ∀ x ∈ l, f x ≤ k := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma foldl_max_eq_or_exists {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun b x => max b (f x)) init = init ∨
      ∃ x ∈ l, f x = l.foldl (fun b x => max b (f x)) init := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases ih (max init (f a)) with heq | ⟨y, hy, hfy⟩
    · rw [heq]
      by_cases hle : init ≤ f a
      · right; exact ⟨a, List.mem_cons_self .., (max_eq_right hle).symm⟩
      · left; exact max_eq_left (le_of_not_ge hle)
    · right; exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private lemma maxLineF_le_iff (E : Finset F2) (k : Nat) :
    maxLineF E ≤ k ↔ ∀ d ∈ dirListF2, ∀ r : ZMod 5, lineCount E d.1 d.2 r ≤ k := by
  have hgen : ∀ (ds : List (ZMod 5 × ZMod 5)) (init : Nat),
      ds.foldl (fun best d => zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) init ≤ k ↔
        init ≤ k ∧ ∀ d ∈ ds, ∀ r : ZMod 5, lineCount E d.1 d.2 r ≤ k := by
    intro ds
    induction ds with
    | nil => intro init; simp
    | cons d ds ih =>
      intro init
      simp only [List.foldl_cons, ih, foldl_max_le_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨hi, hd⟩, hds⟩
        exact ⟨hi, fun r => hd r (zmod5List_mem r), hds⟩
      · rintro ⟨hi, hd, hds⟩
        exact ⟨⟨hi, fun r _ => hd r⟩, hds⟩
  unfold maxLineF
  rw [hgen]
  simp

private lemma exists_line_eq_maxLineF (E : Finset F2) (hpos : 0 < maxLineF E) :
    ∃ d ∈ dirListF2, ∃ r : ZMod 5, lineCount E d.1 d.2 r = maxLineF E := by
  have hgen : ∀ (ds : List (ZMod 5 × ZMod 5)) (init : Nat),
      ds.foldl (fun best d =>
        zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) init = init ∨
      ∃ d ∈ ds, ∃ r : ZMod 5, lineCount E d.1 d.2 r =
        ds.foldl (fun best d =>
          zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) init := by
    intro ds
    induction ds with
    | nil => intro init; left; rfl
    | cons d ds ih =>
      intro init
      simp only [List.foldl_cons]
      let m1 := zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) init
      rcases ih m1 with heq | ⟨d', hd', r', hr'⟩
      · rw [heq]
        rcases foldl_max_eq_or_exists zmod5List (fun r => lineCount E d.1 d.2 r) init with h0 | ⟨r, _, hr⟩
        · left; exact h0
        · right; exact ⟨d, List.mem_cons_self .., r, hr⟩
      · right; exact ⟨d', List.mem_cons_of_mem _ hd', r', hr'⟩
  rcases hgen dirListF2 0 with h0 | hex
  · unfold maxLineF at hpos; omega
  · exact hex

private lemma normalize_dir (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ s : ZMod 5, s ≠ 0 ∧ (s * a, s * b) ∈ dirListF2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
    rw [mul_zero, inv_mul_cancel₀ hb]
    exact dirListF2_mem_01
  · refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [inv_mul_cancel₀ ha]
    exact dirListF2_mem_1 (a⁻¹ * b)

private lemma lineCount_scale (E : Finset F2) (s a b r : ZMod 5) (hs : s ≠ 0) :
    lineCount E (s * a) (s * b) (s * r) = lineCount E a b r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold lineCount
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, heq⟩
    refine ⟨hx, ?_⟩
    have h1 : s * (a * x 0 + b * x 1) = s * r := by linear_combination heq
    exact mul_left_cancel₀ hs h1
  · rintro ⟨hx, heq⟩
    exact ⟨hx, by linear_combination s * heq⟩

private lemma lineCount_le_maxLineF (E : Finset F2) (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0)
    (r : ZMod 5) : lineCount E a b r ≤ maxLineF E := by
  rcases normalize_dir a b hab with ⟨s, hs, hmem⟩
  rw [← lineCount_scale E s a b r hs]
  exact ((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) (s * a, s * b) hmem (s * r)

private lemma maxLineF_pos_of_card_pos (E : Finset F2) (hpos : 0 < E.card) : 0 < maxLineF E := by
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  have h1 : 1 ≤ lineCount E 1 0 (x 0) := by
    unfold lineCount
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simp⟩⟩
  have hle := lineCount_le_maxLineF E 1 0 (Or.inl (by decide)) (x 0)
  omega

private def shiftSet (S : Finset F2) (u : F2) : Finset F2 :=
  S.filter fun x => x + u ∈ S

private lemma card_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (E : Finset F2) :
    (affImage a b c d tx ty E).card = E.card :=
  Finset.card_image_of_injective E (affEquiv a b c d tx ty hdet).injective

private lemma line_pullback (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (d' : ZMod 5 × ZMod 5) (hd' : d' ∈ dirListF2) :
    ∃ d0 ∈ dirListF2, ∃ σ : ZMod 5 ≃ ZMod 5, ∀ E : Finset F2, ∀ r : ZMod 5,
      lineCount (affImage a b c d tx ty E) d'.1 d'.2 r = lineCount E d0.1 d0.2 (σ r) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne' : d'.1 ≠ 0 ∨ d'.2 ≠ 0 := dirListF2_ne_zero d' hd'
  let u0 := d'.1 * a + d'.2 * c
  let u1 := d'.1 * b + d'.2 * d
  let t0 := d'.1 * tx + d'.2 * ty
  have hu : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : d'.1 * (a * d - b * c) = 0 := by
      have hu0 : d'.1 * a + d'.2 * c = 0 := h.1
      have hu1 : d'.1 * b + d'.2 * d = 0 := h.2
      linear_combination d * hu0 - c * hu1
    have h2 : d'.2 * (a * d - b * c) = 0 := by
      have hu0 : d'.1 * a + d'.2 * c = 0 := h.1
      have hu1 : d'.1 * b + d'.2 * d = 0 := h.2
      linear_combination a * hu1 - b * hu0
    rcases hne' with hne1 | hne2
    · exact (mul_eq_zero.mp h1).resolve_left hne1 |> hdet
    · exact (mul_eq_zero.mp h2).resolve_left hne2 |> hdet
  rcases normalize_dir u0 u1 hu with ⟨s, hs, hmem⟩
  let σ : ZMod 5 ≃ ZMod 5 :=
    (Equiv.addRight (-t0)).trans (Equiv.mulLeft₀ s hs)
  refine ⟨(s * u0, s * u1), hmem, σ, fun E r => ?_⟩
  let e := affEquiv a b c d tx ty hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => e.symm.injective h) (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hsym : e.symm (affMap a b c d tx ty x) = x := e.symm_apply_apply x
    rw [hsym]
    refine ⟨hx, ?_⟩
    have h0 : (affMap a b c d tx ty x) 0 = a * x 0 + b * x 1 + tx := rfl
    have h1 : (affMap a b c d tx ty x) 1 = c * x 0 + d * x 1 + ty := rfl
    rw [h0, h1] at hlin
    change s * u0 * x 0 + s * u1 * x 1 = s * (r + -t0)
    dsimp only [u0, u1, t0]
    linear_combination s * hlin
  · simp only [Finset.mem_filter] at hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    have h0 : (e x) 0 = a * x 0 + b * x 1 + tx := rfl
    have h1 : (e x) 1 = c * x 0 + d * x 1 + ty := rfl
    rw [h0, h1]
    have hx' : s * (u0 * x 0 + u1 * x 1) = s * (r - t0) := by
      have := hx.2
      change s * u0 * x 0 + s * u1 * x 1 = s * (r + -t0) at this
      linear_combination this
    have hcancel := mul_left_cancel₀ hs hx'
    dsimp only [u0, u1, t0] at hcancel
    linear_combination hcancel

private lemma maxLineF_affImage_le (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : maxLineF (affImage a b c d tx ty E) ≤ maxLineF E := by
  rw [maxLineF_le_iff]
  intro d' hd' r
  rcases line_pullback a b c d tx ty hdet d' hd' with ⟨d0, hd0, σ, hlc⟩
  rw [hlc]
  exact ((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) d0 hd0 (σ r)

private lemma affImage_inv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (E : Finset F2) :
    ∃ a' b' c' d' tx' ty' : ZMod 5, a' * d' - b' * c' ≠ 0 ∧
      affImage a' b' c' d' tx' ty' (affImage a b c d tx ty E) = E := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']
      linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  refine ⟨a', b', c', d', tx', ty', hdet', ?_⟩
  let e := affEquiv a b c d tx ty hdet
  have hcomp : ∀ x : F2, affMap a' b' c' d' tx' ty' (affMap a b c d tx ty x) = x :=
    e.left_inv
  ext x
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [hcomp y]
  · intro hx
    exact ⟨affMap a b c d tx ty x, ⟨x, hx, rfl⟩, hcomp x⟩

private lemma maxLineF_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : maxLineF (affImage a b c d tx ty E) = maxLineF E := by
  have h1 := maxLineF_affImage_le a b c d tx ty hdet E
  rcases affImage_inv a b c d tx ty hdet E with ⟨a', b', c', d', tx', ty', hdet', hinv⟩
  have h2 := maxLineF_affImage_le a' b' c' d' tx' ty' hdet' (affImage a b c d tx ty E)
  rw [hinv] at h2
  omega

private def sortedPtsOfSet (E : Finset F2) : List Nat :=
  (List.range 25).filter fun p => decide (f2OfNat p ∈ E)

private lemma mem_sortedPtsOfSet (E : Finset F2) (p : Nat) :
    p ∈ sortedPtsOfSet E ↔ p < 25 ∧ f2OfNat p ∈ E := by
  unfold sortedPtsOfSet
  simp [List.mem_filter, List.mem_range]

private lemma sortedPtsOfSet_lt (E : Finset F2) : ∀ p ∈ sortedPtsOfSet E, p < 25 :=
  fun p hp => ((mem_sortedPtsOfSet E p).mp hp).1

private lemma sortedPtsOfSet_nodup (E : Finset F2) : (sortedPtsOfSet E).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma sortedPtsOfSet_pairwise_lt (E : Finset F2) :
    (sortedPtsOfSet E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma setOfPts_sortedPtsOfSet (E : Finset F2) : setOfPts (sortedPtsOfSet E) = E := by
  ext x
  rw [mem_setOfPts_iff _ (sortedPtsOfSet_lt E) x, mem_sortedPtsOfSet, f2OfNat_natOfF2]
  exact ⟨fun h => h.2, fun h => ⟨natOfF2_lt x, h⟩⟩

private lemma pair_zero_apply (a b : ZMod 5) : pair a b 0 = a := rfl
private lemma pair_one_apply (a b : ZMod 5) : pair a b 1 = b := rfl

private def rowOfSet (S : Finset F2) (i : ZMod 5) : Row5 :=
  (decide (pair i 0 ∈ S), decide (pair i 1 ∈ S), decide (pair i 2 ∈ S),
   decide (pair i 3 ∈ S), decide (pair i 4 ∈ S))

private def gridOfSet (S : Finset F2) : Grid5 :=
  (rowOfSet S 0, rowOfSet S 1, rowOfSet S 2, rowOfSet S 3, rowOfSet S 4)

private lemma pop5_eq_sum : ∀ b0 b1 b2 b3 b4 : Bool,
    pop5 b0 b1 b2 b3 b4 = b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 := by decide

private lemma sum_zmod5_eq (f : ZMod 5 → Nat) :
    ∑ r : ZMod 5, f r = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have h5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [h5]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  omega

private lemma sum_zmod5_ite (P : ZMod 5 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      pop5 (decide (P 0)) (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) := by
  rw [pop5_eq_sum, Finset.card_filter, sum_zmod5_eq]
  simp [b2n]

private lemma lineCount_row (S : Finset F2) (i : ZMod 5) :
    lineCount S 1 0 i = rowPop (rowOfSet S i) := by
  unfold rowPop rowOfSet
  rw [← sum_zmod5_ite (fun j : ZMod 5 => pair i j ∈ S)]
  unfold lineCount
  refine Finset.card_bij (fun x _ => x 1) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx0 : x 0 = i := by simpa using hx.2
    rw [← hx0, pair_eta]; exact hx.1
  · simp only [Finset.mem_filter] at hx hy
    have hx0 : x 0 = i := by simpa using hx.2
    have hy0 : y 0 = i := by simpa using hy.2
    funext k; fin_cases k
    · exact hx0.trans hy0.symm
    · exact hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨pair i j, Finset.mem_filter.mpr ⟨hj, by simp [pair]⟩, rfl⟩

private lemma lineCount_slope (S : Finset F2) (m j : ZMod 5) :
    lineCount S m 1 j =
      pop5 (decide (pair 0 j ∈ S)) (decide (pair 1 (j - m) ∈ S))
        (decide (pair 2 (j - 2 * m) ∈ S)) (decide (pair 3 (j - 3 * m) ∈ S))
        (decide (pair 4 (j - 4 * m) ∈ S)) := by
  have hsum := sum_zmod5_ite (fun i : ZMod 5 => pair i (j - m * i) ∈ S)
  have h0 : j - m * 0 = j := by ring
  have h1 : j - m * 1 = j - m := by ring
  have h2 : j - m * 2 = j - 2 * m := by ring
  have h3 : j - m * 3 = j - 3 * m := by ring
  have h4 : j - m * 4 = j - 4 * m := by ring
  rw [h0, h1, h2, h3, h4] at hsum
  rw [← hsum]
  unfold lineCount
  refine Finset.card_bij (fun x _ => x 0) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx1 : j - m * x 0 = x 1 := by linear_combination -hx.2
    rw [hx1, pair_eta]; exact hx.1
  · simp only [Finset.mem_filter] at hx hy
    funext k; fin_cases k
    · exact hxy
    · change x 1 = y 1; linear_combination hx.2 - hy.2 - m * hxy
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨pair i (j - m * i), Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
    change m * i + 1 * (j - m * i) = j; ring

private lemma dirCounts_0_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 0 =
      (lineCount S 1 0 0, lineCount S 1 0 1, lineCount S 1 0 2, lineCount S 1 0 3, lineCount S 1 0 4) := by
  simp [dirCounts, rowCounts, gridOfSet, lineCount_row]

private lemma dirCounts_1_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 1 =
      (lineCount S 0 1 0, lineCount S 0 1 1, lineCount S 0 1 2, lineCount S 0 1 3, lineCount S 0 1 4) := by
  simp [dirCounts, colCounts, gridOfSet, rowOfSet, lineCount_slope]

private lemma dirCounts_2_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 2 =
      (lineCount S 1 1 0, lineCount S 1 1 1, lineCount S 1 1 2, lineCount S 1 1 3, lineCount S 1 1 4) := by
  have hm0 : (0 : ZMod 5) - 1 = 4 ∧ (0 : ZMod 5) - 2 * 1 = 3 ∧ (0 : ZMod 5) - 3 * 1 = 2 ∧ (0 : ZMod 5) - 4 * 1 = 1 := by decide
  have hm1 : (1 : ZMod 5) - 1 = 0 ∧ (1 : ZMod 5) - 2 * 1 = 4 ∧ (1 : ZMod 5) - 3 * 1 = 3 ∧ (1 : ZMod 5) - 4 * 1 = 2 := by decide
  have hm2 : (2 : ZMod 5) - 1 = 1 ∧ (2 : ZMod 5) - 2 * 1 = 0 ∧ (2 : ZMod 5) - 3 * 1 = 4 ∧ (2 : ZMod 5) - 4 * 1 = 3 := by decide
  have hm3 : (3 : ZMod 5) - 1 = 2 ∧ (3 : ZMod 5) - 2 * 1 = 1 ∧ (3 : ZMod 5) - 3 * 1 = 0 ∧ (3 : ZMod 5) - 4 * 1 = 4 := by decide
  have hm4 : (4 : ZMod 5) - 1 = 3 ∧ (4 : ZMod 5) - 2 * 1 = 2 ∧ (4 : ZMod 5) - 3 * 1 = 1 ∧ (4 : ZMod 5) - 4 * 1 = 0 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]

private lemma dirCounts_3_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 3 =
      (lineCount S 1 3 0, lineCount S 1 3 3, lineCount S 1 3 1, lineCount S 1 3 4, lineCount S 1 3 2) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 3 (3 * j) = lineCount S 2 1 j := fun j => by
    have h := lineCount_scale S 3 2 1 j (by decide)
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    have h31 : (3 : ZMod 5) * 1 = 3 := by decide
    rwa [h32, h31] at h
  have h0 : lineCount S 1 3 0 = lineCount S 2 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 3 3 = lineCount S 2 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 3 1 = lineCount S 2 1 2 := by
    have := hsc 2; rwa [show (3 : ZMod 5) * 2 = 1 by decide] at this
  have h3 : lineCount S 1 3 4 = lineCount S 2 1 3 := by
    have := hsc 3; rwa [show (3 : ZMod 5) * 3 = 4 by decide] at this
  have h4 : lineCount S 1 3 2 = lineCount S 2 1 4 := by
    have := hsc 4; rwa [show (3 : ZMod 5) * 4 = 2 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 2 = 3 ∧ (0 : ZMod 5) - 2 * 2 = 1 ∧ (0 : ZMod 5) - 3 * 2 = 4 ∧ (0 : ZMod 5) - 4 * 2 = 2 := by decide
  have hm1 : (1 : ZMod 5) - 2 = 4 ∧ (1 : ZMod 5) - 2 * 2 = 2 ∧ (1 : ZMod 5) - 3 * 2 = 0 ∧ (1 : ZMod 5) - 4 * 2 = 3 := by decide
  have hm2 : (2 : ZMod 5) - 2 = 0 ∧ (2 : ZMod 5) - 2 * 2 = 3 ∧ (2 : ZMod 5) - 3 * 2 = 1 ∧ (2 : ZMod 5) - 4 * 2 = 4 := by decide
  have hm3 : (3 : ZMod 5) - 2 = 1 ∧ (3 : ZMod 5) - 2 * 2 = 4 ∧ (3 : ZMod 5) - 3 * 2 = 2 ∧ (3 : ZMod 5) - 4 * 2 = 0 := by decide
  have hm4 : (4 : ZMod 5) - 2 = 2 ∧ (4 : ZMod 5) - 2 * 2 = 0 ∧ (4 : ZMod 5) - 3 * 2 = 3 ∧ (4 : ZMod 5) - 4 * 2 = 1 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]

private lemma dirCounts_4_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 4 =
      (lineCount S 1 2 0, lineCount S 1 2 2, lineCount S 1 2 4, lineCount S 1 2 1, lineCount S 1 2 3) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 2 (2 * j) = lineCount S 3 1 j := fun j => by
    have h := lineCount_scale S 2 3 1 j (by decide)
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    have h21 : (2 : ZMod 5) * 1 = 2 := by decide
    rwa [h23, h21] at h
  have h0 : lineCount S 1 2 0 = lineCount S 3 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 2 2 = lineCount S 3 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 2 4 = lineCount S 3 1 2 := by
    have := hsc 2; rwa [show (2 : ZMod 5) * 2 = 4 by decide] at this
  have h3 : lineCount S 1 2 1 = lineCount S 3 1 3 := by
    have := hsc 3; rwa [show (2 : ZMod 5) * 3 = 1 by decide] at this
  have h4 : lineCount S 1 2 3 = lineCount S 3 1 4 := by
    have := hsc 4; rwa [show (2 : ZMod 5) * 4 = 3 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 3 = 2 ∧ (0 : ZMod 5) - 2 * 3 = 4 ∧ (0 : ZMod 5) - 3 * 3 = 1 ∧ (0 : ZMod 5) - 4 * 3 = 3 := by decide
  have hm1 : (1 : ZMod 5) - 3 = 3 ∧ (1 : ZMod 5) - 2 * 3 = 0 ∧ (1 : ZMod 5) - 3 * 3 = 2 ∧ (1 : ZMod 5) - 4 * 3 = 4 := by decide
  have hm2 : (2 : ZMod 5) - 3 = 4 ∧ (2 : ZMod 5) - 2 * 3 = 1 ∧ (2 : ZMod 5) - 3 * 3 = 3 ∧ (2 : ZMod 5) - 4 * 3 = 0 := by decide
  have hm3 : (3 : ZMod 5) - 3 = 0 ∧ (3 : ZMod 5) - 2 * 3 = 2 ∧ (3 : ZMod 5) - 3 * 3 = 4 ∧ (3 : ZMod 5) - 4 * 3 = 1 := by decide
  have hm4 : (4 : ZMod 5) - 3 = 1 ∧ (4 : ZMod 5) - 2 * 3 = 3 ∧ (4 : ZMod 5) - 3 * 3 = 0 ∧ (4 : ZMod 5) - 4 * 3 = 2 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]

private lemma dirCounts_5_ofSet (S : Finset F2) :
    dirCounts (gridOfSet S) 5 =
      (lineCount S 1 4 0, lineCount S 1 4 4, lineCount S 1 4 3, lineCount S 1 4 2, lineCount S 1 4 1) := by
  have hsc : ∀ j : ZMod 5, lineCount S 1 4 (4 * j) = lineCount S 4 1 j := fun j => by
    have h := lineCount_scale S 4 4 1 j (by decide)
    have h44 : (4 : ZMod 5) * 4 = 1 := by decide
    have h41 : (4 : ZMod 5) * 1 = 4 := by decide
    rwa [h44, h41] at h
  have h0 : lineCount S 1 4 0 = lineCount S 4 1 0 := by simpa using hsc 0
  have h1 : lineCount S 1 4 4 = lineCount S 4 1 1 := by simpa using hsc 1
  have h2 : lineCount S 1 4 3 = lineCount S 4 1 2 := by
    have := hsc 2; rwa [show (4 : ZMod 5) * 2 = 3 by decide] at this
  have h3 : lineCount S 1 4 2 = lineCount S 4 1 3 := by
    have := hsc 3; rwa [show (4 : ZMod 5) * 3 = 2 by decide] at this
  have h4 : lineCount S 1 4 1 = lineCount S 4 1 4 := by
    have := hsc 4; rwa [show (4 : ZMod 5) * 4 = 1 by decide] at this
  rw [h0, h1, h2, h3, h4]
  have hm0 : (0 : ZMod 5) - 4 = 1 ∧ (0 : ZMod 5) - 2 * 4 = 2 ∧ (0 : ZMod 5) - 3 * 4 = 3 ∧ (0 : ZMod 5) - 4 * 4 = 4 := by decide
  have hm1 : (1 : ZMod 5) - 4 = 2 ∧ (1 : ZMod 5) - 2 * 4 = 3 ∧ (1 : ZMod 5) - 3 * 4 = 4 ∧ (1 : ZMod 5) - 4 * 4 = 0 := by decide
  have hm2 : (2 : ZMod 5) - 4 = 3 ∧ (2 : ZMod 5) - 2 * 4 = 4 ∧ (2 : ZMod 5) - 3 * 4 = 0 ∧ (2 : ZMod 5) - 4 * 4 = 1 := by decide
  have hm3 : (3 : ZMod 5) - 4 = 4 ∧ (3 : ZMod 5) - 2 * 4 = 0 ∧ (3 : ZMod 5) - 3 * 4 = 1 ∧ (3 : ZMod 5) - 4 * 4 = 2 := by decide
  have hm4 : (4 : ZMod 5) - 4 = 0 ∧ (4 : ZMod 5) - 2 * 4 = 1 ∧ (4 : ZMod 5) - 3 * 4 = 2 ∧ (4 : ZMod 5) - 4 * 4 = 3 := by decide
  simp only [dirCounts, colCounts, rowRot, gridOfSet, rowOfSet, lineCount_slope, hm0, hm1, hm2, hm3, hm4]

private lemma lineCount_sum_univ (S : Finset F2) (a b : ZMod 5) :
    ∑ r : ZMod 5, lineCount S a b r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp
  · intro r1 _ r2 _ hne
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)

private lemma gridPop_ofSet (S : Finset F2) : gridPop (gridOfSet S) = S.card := by
  rw [← lineCount_sum_univ S 1 0, sum_zmod5_eq]
  unfold gridPop gridOfSet
  simp only [← lineCount_row]

private lemma rowAny_iff_pos : ∀ r : Row5, rowAny r = true ↔ 0 < rowPop r := by decide

private lemma gridNonempty_iff_pop_pos (G : Grid5) :
    gridNonempty G = true ↔ 0 < gridPop G := by
  unfold gridNonempty gridPop
  simp only [Bool.or_eq_true, rowAny_iff_pos]
  omega

private lemma gridNonempty_ofSet (S : Finset F2) :
    gridNonempty (gridOfSet S) = true ↔ S.Nonempty := by
  rw [gridNonempty_iff_pop_pos, gridPop_ofSet, Finset.card_pos]

private lemma max5_perm_3 (a b c d e : Nat) :
    max5 (a, d, b, e, c) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega

private lemma max5_perm_2 (a b c d e : Nat) :
    max5 (a, c, e, b, d) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega

private lemma max5_perm_4 (a b c d e : Nat) :
    max5 (a, e, d, c, b) = max5 (a, b, c, d, e) := by
  unfold max5; dsimp only; omega

private lemma foldl_max_zmod5 (f : ZMod 5 → Nat) (init : Nat) :
    zmod5List.foldl (fun b r => max b (f r)) init = max init (max5 (f 0, f 1, f 2, f 3, f 4)) := by
  unfold zmod5List max5; dsimp only
  simp only [List.foldl_cons, List.foldl_nil, max_assoc]

private lemma gridMaxLine_ofSet (S : Finset F2) : gridMaxLine (gridOfSet S) = maxLineF S := by
  have hm0 : max5 (dirCounts (gridOfSet S) 0) = max5 (lineCount S 1 0 0, lineCount S 1 0 1, lineCount S 1 0 2, lineCount S 1 0 3, lineCount S 1 0 4) := by rw [dirCounts_0_ofSet]
  have hm1 : max5 (dirCounts (gridOfSet S) 1) = max5 (lineCount S 0 1 0, lineCount S 0 1 1, lineCount S 0 1 2, lineCount S 0 1 3, lineCount S 0 1 4) := by rw [dirCounts_1_ofSet]
  have hm2 : max5 (dirCounts (gridOfSet S) 2) = max5 (lineCount S 1 1 0, lineCount S 1 1 1, lineCount S 1 1 2, lineCount S 1 1 3, lineCount S 1 1 4) := by rw [dirCounts_2_ofSet]
  have hm3 : max5 (dirCounts (gridOfSet S) 3) = max5 (lineCount S 1 3 0, lineCount S 1 3 1, lineCount S 1 3 2, lineCount S 1 3 3, lineCount S 1 3 4) := by rw [dirCounts_3_ofSet, max5_perm_3]
  have hm4 : max5 (dirCounts (gridOfSet S) 4) = max5 (lineCount S 1 2 0, lineCount S 1 2 1, lineCount S 1 2 2, lineCount S 1 2 3, lineCount S 1 2 4) := by rw [dirCounts_4_ofSet, max5_perm_2]
  have hm5 : max5 (dirCounts (gridOfSet S) 5) = max5 (lineCount S 1 4 0, lineCount S 1 4 1, lineCount S 1 4 2, lineCount S 1 4 3, lineCount S 1 4 4) := by rw [dirCounts_5_ofSet, max5_perm_4]
  unfold gridMaxLine maxLineF dirListF2
  rw [hm0, hm1, hm2, hm3, hm4, hm5]
  simp only [List.foldl_cons, List.foldl_nil, foldl_max_zmod5, Nat.zero_max]
  omega

private lemma nz5_perm_3 (a b c d e : Nat) :
    nz5 (a, d, b, e, c) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma nz5_perm_2 (a b c d e : Nat) :
    nz5 (a, c, e, b, d) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma nz5_perm_4 (a b c d e : Nat) :
    nz5 (a, e, d, c, b) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma cntEq5_perm_3 (k a b c d e : Nat) :
    cntEq5 k (a, d, b, e, c) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma cntEq5_perm_2 (k a b c d e : Nat) :
    cntEq5 k (a, c, e, b, d) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma cntEq5_perm_4 (k a b c d e : Nat) :
    cntEq5 k (a, e, d, c, b) = cntEq5 k (a, b, c, d, e) := by
  unfold cntEq5; dsimp only; simp only [pop5_eq_sum]; omega

private lemma nz5_lineCount (S : Finset F2) (a b : ZMod 5) :
    nz5 (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => 0 < lineCount S a b r)]
  rfl

private lemma cntEq5_lineCount (S : Finset F2) (a b : ZMod 5) (k : Nat) :
    cntEq5 k (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => lineCount S a b r = k).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => lineCount S a b r = k)]
  unfold cntEq5
  have heq : ∀ r : ZMod 5, (lineCount S a b r == k) = decide (lineCount S a b r = k) := fun r => by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  simp only [heq]

private lemma gridNoTwoEmpty_ofSet (S : Finset F2)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card) :
    gridNoTwoEmpty (gridOfSet S) = true := by
  have h0 : nz5 (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 0 r).card := by
    rw [dirCounts_0_ofSet, nz5_lineCount]
  have h1 : nz5 (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 0 1 r).card := by
    rw [dirCounts_1_ofSet, nz5_lineCount]
  have h2 : nz5 (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 1 r).card := by
    rw [dirCounts_2_ofSet, nz5_lineCount]
  have h3 : nz5 (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 3 r).card := by
    rw [dirCounts_3_ofSet, nz5_perm_3, nz5_lineCount]
  have h4 : nz5 (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 2 r).card := by
    rw [dirCounts_4_ofSet, nz5_perm_2, nz5_lineCount]
  have h5 : nz5 (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S 1 4 r).card := by
    rw [dirCounts_5_ofSet, nz5_perm_4, nz5_lineCount]
  unfold gridNoTwoEmpty
  rw [h0, h1, h2, h3, h4, h5]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hNo2 1 0 (Or.inl (by decide)), hNo2 0 1 (Or.inr (by decide))⟩,
    hNo2 1 1 (Or.inl (by decide))⟩, hNo2 1 3 (Or.inl (by decide))⟩,
    hNo2 1 2 (Or.inl (by decide))⟩, hNo2 1 4 (Or.inl (by decide))⟩


private lemma rowRot_ofSet (S : Finset F2) (i : ZMod 5) (dy : Nat) (hdy : dy < 5) :
    rowRot (rowOfSet S i) dy =
      (decide (pair i (0 + (dy : ZMod 5)) ∈ S), decide (pair i (1 + (dy : ZMod 5)) ∈ S),
       decide (pair i (2 + (dy : ZMod 5)) ∈ S), decide (pair i (3 + (dy : ZMod 5)) ∈ S),
       decide (pair i (4 + (dy : ZMod 5)) ∈ S)) := by
  have ha0 : (0 : ZMod 5) + 0 = 0 ∧ (1 : ZMod 5) + 0 = 1 ∧ (2 : ZMod 5) + 0 = 2 ∧ (3 : ZMod 5) + 0 = 3 ∧ (4 : ZMod 5) + 0 = 4 := by decide
  have ha1 : (0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) + 1 = 3 ∧ (3 : ZMod 5) + 1 = 4 ∧ (4 : ZMod 5) + 1 = 0 := by decide
  have ha2 : (0 : ZMod 5) + 2 = 2 ∧ (1 : ZMod 5) + 2 = 3 ∧ (2 : ZMod 5) + 2 = 4 ∧ (3 : ZMod 5) + 2 = 0 ∧ (4 : ZMod 5) + 2 = 1 := by decide
  have ha3 : (0 : ZMod 5) + 3 = 3 ∧ (1 : ZMod 5) + 3 = 4 ∧ (2 : ZMod 5) + 3 = 0 ∧ (3 : ZMod 5) + 3 = 1 ∧ (4 : ZMod 5) + 3 = 2 := by decide
  have ha4 : (0 : ZMod 5) + 4 = 4 ∧ (1 : ZMod 5) + 4 = 0 ∧ (2 : ZMod 5) + 4 = 1 ∧ (3 : ZMod 5) + 4 = 2 ∧ (4 : ZMod 5) + 4 = 3 := by decide
  interval_cases dy <;>
    simp only [rowRot, rowOfSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ha0, ha1, ha2, ha3, ha4]

private lemma rowAnd_shift_ofSet (S : Finset F2) (i i' dx dy : ZMod 5) (hi : i + dx = i') :
    rowAnd (rowOfSet S i)
      (decide (pair i' (0 + dy) ∈ S), decide (pair i' (1 + dy) ∈ S),
       decide (pair i' (2 + dy) ∈ S), decide (pair i' (3 + dy) ∈ S),
       decide (pair i' (4 + dy) ∈ S)) =
    rowOfSet (shiftSet S (pair dx dy)) i := by
  subst hi
  have heq : ∀ j : ZMod 5,
      (decide (pair i j ∈ S) && decide (pair (i + dx) (j + dy) ∈ S)) =
      decide (pair i j ∈ shiftSet S (pair dx dy)) := by
    intro j
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [shiftSet, Finset.mem_filter, pair_add]
  simp only [rowAnd, rowOfSet, heq]

private lemma gridShiftAnd_ofSet (S : Finset F2) (dx dy : Nat) (hdx : dx < 5) (hdy : dy < 5) :
    gridShiftAnd (gridOfSet S) dx dy = gridOfSet (shiftSet S (pair (dx : ZMod 5) (dy : ZMod 5))) := by
  interval_cases dx <;>
    simp only [gridShiftAnd, gridRotRows, gridOfSet, rowRot_ofSet _ _ dy hdy,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · rw [rowAnd_shift_ofSet S 0 0 0 dy (by decide), rowAnd_shift_ofSet S 1 1 0 dy (by decide),
      rowAnd_shift_ofSet S 2 2 0 dy (by decide), rowAnd_shift_ofSet S 3 3 0 dy (by decide),
      rowAnd_shift_ofSet S 4 4 0 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 1 1 dy (by decide), rowAnd_shift_ofSet S 1 2 1 dy (by decide),
      rowAnd_shift_ofSet S 2 3 1 dy (by decide), rowAnd_shift_ofSet S 3 4 1 dy (by decide),
      rowAnd_shift_ofSet S 4 0 1 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 2 2 dy (by decide), rowAnd_shift_ofSet S 1 3 2 dy (by decide),
      rowAnd_shift_ofSet S 2 4 2 dy (by decide), rowAnd_shift_ofSet S 3 0 2 dy (by decide),
      rowAnd_shift_ofSet S 4 1 2 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 3 3 dy (by decide), rowAnd_shift_ofSet S 1 4 3 dy (by decide),
      rowAnd_shift_ofSet S 2 0 3 dy (by decide), rowAnd_shift_ofSet S 3 1 3 dy (by decide),
      rowAnd_shift_ofSet S 4 2 3 dy (by decide)]
  · rw [rowAnd_shift_ofSet S 0 4 4 dy (by decide), rowAnd_shift_ofSet S 1 0 4 dy (by decide),
      rowAnd_shift_ofSet S 2 1 4 dy (by decide), rowAnd_shift_ofSet S 3 2 4 dy (by decide),
      rowAnd_shift_ofSet S 4 3 4 dy (by decide)]

private lemma rowSet_ofSet (S : Finset F2) (i : ZMod 5) (j : Nat) (hj : j < 5) :
    rowSet (rowOfSet S i) j = rowOfSet (insert (pair i (j : ZMod 5)) S) i := by
  have hmem : ∀ a b : ZMod 5,
      decide (pair i a ∈ insert (pair i b) S) = (decide (a = b) || decide (pair i a ∈ S)) := by
    intro a b
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      Finset.mem_insert]
    constructor
    · rintro (heq | hm)
      · left; have := congrFun heq 1; simpa [pair] using this
      · exact Or.inr hm
    · rintro (rfl | hm)
      · exact Or.inl rfl
      · exact Or.inr hm
  have hne : ∀ a b : ZMod 5, a ≠ b → decide (a = b) = false := fun a b h => decide_eq_false h
  interval_cases j <;>
    simp only [rowSet, rowOfSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hmem]
  · rw [hne 1 0 (by decide), hne 2 0 (by decide), hne 3 0 (by decide), hne 4 0 (by decide)]; simp
  · rw [hne 0 1 (by decide), hne 2 1 (by decide), hne 3 1 (by decide), hne 4 1 (by decide)]; simp
  · rw [hne 0 2 (by decide), hne 1 2 (by decide), hne 3 2 (by decide), hne 4 2 (by decide)]; simp
  · rw [hne 0 3 (by decide), hne 1 3 (by decide), hne 2 3 (by decide), hne 4 3 (by decide)]; simp
  · rw [hne 0 4 (by decide), hne 1 4 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)]; simp

private lemma rowOfSet_insert_ne (S : Finset F2) (i i' j : ZMod 5) (hne : i ≠ i') :
    rowOfSet (insert (pair i' j) S) i = rowOfSet S i := by
  have hmem : ∀ a : ZMod 5,
      decide (pair i a ∈ insert (pair i' j) S) = decide (pair i a ∈ S) := by
    intro a
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Finset.mem_insert]
    constructor
    · rintro (heq | hm)
      · exfalso; apply hne; have := congrFun heq 0; simpa [pair] using this
      · exact hm
    · exact Or.inr
  simp only [rowOfSet, hmem]

private lemma gridSet_ofSet (S : Finset F2) (p : Nat) (hp : p < 25) :
    gridSet (gridOfSet S) p = gridOfSet (insert (f2OfNat p) S) := by
  have hd : p / 5 < 5 := by omega
  have hm : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hrow := rowSet_ofSet S ((p / 5 : Nat) : ZMod 5) (p % 5) hm
  unfold gridSet gridOfSet f2OfNat
  generalize hq : p / 5 = q at hd hrow ⊢
  interval_cases q <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hrow ⊢ <;>
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first | exact hrow | exact (rowOfSet_insert_ne _ _ _ _ (by decide)).symm

private lemma mem_affImage_ref3 (S : Finset F2) (x : F2) :
    x ∈ affImage 1 0 0 4 0 3 S ↔ pair (x 0) (4 * x 1 + 3) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = x 0 := by
      have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
    have h1 : y 1 = 4 * x 1 + 3 := by
      have := congrFun heq 1; change 0 * y 0 + 4 * y 1 + 3 = x 1 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 1 * h16 - h15
    rwa [← h0, ← h1, pair_eta]
  · intro hm
    refine ⟨pair (x 0) (4 * x 1 + 3), hm, ?_⟩
    funext k; fin_cases k
    · change 1 * x 0 + 0 * (4 * x 1 + 3) + 0 = x 0; ring
    · change 0 * x 0 + 4 * (4 * x 1 + 3) + 3 = x 1
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h15 : (15 : ZMod 5) = 0 := by decide
      linear_combination x 1 * h16 + h15

private lemma mem_affImage_swap01 (S : Finset F2) (x : F2) :
    x ∈ affImage 4 0 0 1 1 0 S ↔ pair (4 * x 0 + 1) (x 1) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = 4 * x 0 + 1 := by
      have := congrFun heq 0; change 4 * y 0 + 0 * y 1 + 1 = x 0 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 0 * h16 - h5
    have h1 : y 1 = x 1 := by
      have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + 0 = x 1 at this; linear_combination this
    rwa [← h0, ← h1, pair_eta]
  · intro hm
    refine ⟨pair (4 * x 0 + 1) (x 1), hm, ?_⟩
    funext k; fin_cases k
    · change 4 * (4 * x 0 + 1) + 0 * x 1 + 1 = x 0
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination x 0 * h16 + h5
    · change 0 * (4 * x 0 + 1) + 1 * x 1 + 0 = x 1; ring

private lemma gridRef3_ofSet (S : Finset F2) :
    gridRef3 (gridOfSet S) = gridOfSet (affImage 1 0 0 4 0 3 S) := by
  have hmem : ∀ i y : ZMod 5,
      decide (pair i y ∈ affImage 1 0 0 4 0 3 S) = decide (pair i (4 * y + 3) ∈ S) := fun i y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simpa [pair] using mem_affImage_ref3 S (pair i y)
  have h0 : (4 : ZMod 5) * 0 + 3 = 3 := by decide
  have h1 : (4 : ZMod 5) * 1 + 3 = 2 := by decide
  have h2 : (4 : ZMod 5) * 2 + 3 = 1 := by decide
  have h3 : (4 : ZMod 5) * 3 + 3 = 0 := by decide
  have h4 : (4 : ZMod 5) * 4 + 3 = 4 := by decide
  simp only [gridRef3, rowRef3, gridOfSet, rowOfSet, hmem, h0, h1, h2, h3, h4]

private lemma gridRef3_invol (G : Grid5) : gridRef3 (gridRef3 G) = G := by
  rcases G with ⟨⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩⟩; rfl


private lemma ordering_then_swap : ∀ a b : Ordering, (a.then b).swap = a.swap.then b.swap := by decide
private lemma compare_bool_swap : ∀ a b : Bool, compare b a = (compare a b).swap := by decide
private lemma ordering_ne_gt_or_swap : ∀ o : Ordering, (o != Ordering.gt) = true ∨ (o.swap != Ordering.gt) = true := by decide
private lemma rowPop_rowRef3 : ∀ r : Row5, rowPop (rowRef3 r) = rowPop r := by decide
private lemma zmod5_det_id : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_det_ref : (1 : ZMod 5) * 4 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_det_swap : (4 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
private lemma zmod5_ref3_ne4 : ∀ y : ZMod 5, (4 * y + 3 ≠ 4) ↔ (y ≠ 4) := by decide
private lemma zmod5_ref2_012 : ∀ y : ZMod 5, (4 * y + 2 = 0 ∨ 4 * y + 2 = 1 ∨ 4 * y + 2 = 2) ↔ (y = 0 ∨ y = 1 ∨ y = 2) := by decide
private lemma zmod5_swap_01 : ∀ x : ZMod 5, (x = 0 ∨ x = 1) → (4 * x + 1 = 0 ∨ 4 * x + 1 = 1) := by decide
private lemma zmod5_swap_4 : (4 : ZMod 5) * 4 + 1 = 2 := by decide
private lemma zmod5_swap_2 : (4 : ZMod 5) * 2 + 1 = 4 := by decide
private lemma zmod5_row1_uniq : ∀ r : Row5, rowPop r = 1 → r.1 = true → r = row0 := by decide

private lemma rowPop_pairs5Rows : ∀ r : Row5, rowPop r = 2 → r ∈ pairs5Rows := by decide

private lemma rowCmp_swap (a b : Row5) : rowCmp b a = (rowCmp a b).swap := by
  unfold rowCmp
  rw [compare_bool_swap a.1 b.1, compare_bool_swap a.2.1 b.2.1, compare_bool_swap a.2.2.1 b.2.2.1,
    compare_bool_swap a.2.2.2.1 b.2.2.2.1, compare_bool_swap a.2.2.2.2 b.2.2.2.2]
  simp only [ordering_then_swap]

private lemma gridLe_total (A B : Grid5) : gridLe A B = true ∨ gridLe B A = true := by
  unfold gridLe
  have hsw : (rowCmp B.1 A.1 |>.then (rowCmp B.2.1 A.2.1) |>.then (rowCmp B.2.2.1 A.2.2.1)
      |>.then (rowCmp B.2.2.2.1 A.2.2.2.1) |>.then (rowCmp B.2.2.2.2 A.2.2.2.2)) =
      (rowCmp A.1 B.1 |>.then (rowCmp A.2.1 B.2.1) |>.then (rowCmp A.2.2.1 B.2.2.1)
      |>.then (rowCmp A.2.2.2.1 B.2.2.2.1) |>.then (rowCmp A.2.2.2.2 B.2.2.2.2)).swap := by
    rw [rowCmp_swap A.1 B.1, rowCmp_swap A.2.1 B.2.1, rowCmp_swap A.2.2.1 B.2.2.1,
      rowCmp_swap A.2.2.2.1 B.2.2.2.1, rowCmp_swap A.2.2.2.2 B.2.2.2.2]
    simp only [ordering_then_swap]
  rw [hsw]
  exact ordering_ne_gt_or_swap _


private lemma lineCount_affImage_scaleX (S : Finset F2) (k : ZMod 5) (hk : k ≠ 0) (r : ZMod 5) :
    lineCount (affImage k⁻¹ 0 0 1 0 0 S) 1 0 r = lineCount S 1 0 (k * r) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdet : k⁻¹ * 1 - (0 : ZMod 5) * 0 ≠ 0 := by simp [inv_ne_zero hk]
  have hsc : lineCount (affImage k⁻¹ 0 0 1 0 0 S) 1 0 r = lineCount S k⁻¹ 0 r := by
    let e := affEquiv k⁻¹ 0 0 1 0 0 hdet
    unfold lineCount affImage
    refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_) (fun _ _ _ _ h => e.symm.injective h)
      (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
    · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
      rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
      have hs : e.symm (affMap k⁻¹ 0 0 1 0 0 x) = x := e.symm_apply_apply x
      rw [hs]; refine ⟨hx, ?_⟩
      change 1 * (k⁻¹ * x 0 + 0 * x 1 + 0) + 0 * _ = r at hlin; linear_combination hlin
    · simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      change 1 * (k⁻¹ * x 0 + 0 * x 1 + 0) + 0 * _ = r; linear_combination hx.2
  rw [hsc, ← lineCount_scale S k k⁻¹ 0 r hk, mul_inv_cancel₀ hk, mul_zero]

private lemma lineCount_affImage_shearY (S : Finset F2) (mc s ty : ZMod 5) (hs : s ≠ 0) (r : ZMod 5) :
    lineCount (affImage 1 0 mc s 0 ty S) 1 0 r = lineCount S 1 0 r := by
  have hdet : (1 : ZMod 5) * s - 0 * mc ≠ 0 := by simpa using hs
  let e := affEquiv 1 0 mc s 0 ty hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_) (fun _ _ _ _ h => e.symm.injective h)
    (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hs' : e.symm (affMap 1 0 mc s 0 ty x) = x := e.symm_apply_apply x
    rw [hs']; refine ⟨hx, ?_⟩
    change 1 * (1 * x 0 + 0 * x 1 + 0) + 0 * _ = r at hlin; linear_combination hlin
  · simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change 1 * (1 * x 0 + 0 * x 1 + 0) + 0 * _ = r; linear_combination hx.2

private lemma lineCount_affImage_mapRow (S : Finset F2) (a b c d r0 s : ZMod 5)
    (hs : s ≠ 0) (hdet : (s * a) * d - (s * b) * c ≠ 0) (r : ZMod 5) :
    lineCount (affImage (s * a) (s * b) c d (-s * r0) 0 S) 1 0 (s * (r - r0)) =
      lineCount S a b r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := affEquiv (s * a) (s * b) c d (-s * r0) 0 hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_) (fun _ _ _ _ h => e.symm.injective h)
    (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hlin⟩
    have hs' : e.symm (affMap (s * a) (s * b) c d (-s * r0) 0 x) = x := e.symm_apply_apply x
    rw [hs']; refine ⟨hx, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0) at hlin
    have hmul : s * (a * x 0 + b * x 1) = s * r := by linear_combination hlin
    exact mul_left_cancel₀ hs hmul
  · simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change 1 * (s * a * x 0 + s * b * x 1 + -s * r0) + 0 * _ = s * (r - r0)
    linear_combination s * hx.2

private lemma gridOfSet_eq_base_plus_rest (S B : Finset F2)
    (hB_sub : ∀ x ∈ B, x 0 = 0 ∨ x 0 = 1)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S ↔ x ∈ B)) :
    ∃ rest : List Nat,
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, 10 ≤ p ∧ p < 25) ∧
      rest.length + B.card = S.card ∧
      gridOfSet S = rest.foldl gridSet (gridOfSet B) := by
  let rest := (sortedPtsOfSet S).filter (fun p => !(p < 10))
  have hrest_pw : rest.Pairwise (· < ·) := (sortedPtsOfSet_pairwise_lt S).filter _
  have hrest_bd : ∀ p ∈ rest, 10 ≤ p ∧ p < 25 := by
    intro p hp
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    exact ⟨by omega, hp.1.1⟩
  have hB_eq : B = S.filter (fun x => x 0 = 0 ∨ x 0 = 1) := by
    ext x; simp only [Finset.mem_filter]
    constructor
    · intro hx; exact ⟨(hmatch x (hB_sub x hx)).mpr hx, hB_sub x hx⟩
    · rintro ⟨hxS, hx01⟩; exact (hmatch x hx01).mp hxS
  have hR_set : setOfPts rest = S.filter (fun x => ¬(x 0 = 0 ∨ x 0 = 1)) := by
    ext x
    rw [mem_setOfPts_iff rest (fun p hp => (hrest_bd p hp).2) x]
    simp only [rest, List.mem_filter, mem_sortedPtsOfSet, f2OfNat_natOfF2, natOfF2_lt, true_and,
      Bool.not_eq_true', decide_eq_false_iff_not, Finset.mem_filter]
    have hlt10 : natOfF2 x < 10 ↔ x 0 = 0 ∨ x 0 = 1 := by
      have h : ∀ a b : ZMod 5, 5 * a.val + b.val < 10 ↔ a = 0 ∨ a = 1 := by decide
      exact h (x 0) (x 1)
    rw [hlt10]
  have hdisj : Disjoint B (setOfPts rest) := by
    rw [hB_eq, hR_set, Finset.disjoint_left]
    intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : B ∪ setOfPts rest = S := by
    rw [hB_eq, hR_set]; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hrest_card : (setOfPts rest).card = rest.length := by
    unfold setOfPts
    have hnd : (rest.map f2OfNat).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) ((sortedPtsOfSet_nodup S).filter _)
      have := congrArg natOfF2 hab
      rwa [natOfF2_f2OfNat a (hrest_bd a ha).2, natOfF2_f2OfNat b (hrest_bd b hb).2] at this
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hlen : rest.length + B.card = S.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hrest_card] at this; omega
  have hfold : ∀ (l : List Nat) (T : Finset F2), (∀ p ∈ l, p < 25) →
      l.foldl gridSet (gridOfSet T) = gridOfSet (T ∪ setOfPts l) := by
    intro l
    induction l with
    | nil => intro T _; simp [setOfPts]
    | cons a l ih =>
      intro T hl
      simp only [List.foldl_cons]
      rw [gridSet_ofSet T a (hl a (List.mem_cons_self ..)),
        ih (insert (f2OfNat a) T) (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      congr 1; ext x; simp [setOfPts]
  refine ⟨rest, hrest_pw, hrest_bd, hlen, ?_⟩
  rw [hfold rest B (fun p hp => (hrest_bd p hp).2), hunion]

private lemma filter_nonempty_of_hDiff (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    let G := gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)
    gridNonempty (gridShiftAnd G 0 1) = true ∧ gridNonempty (gridShiftAnd G 0 2) = true ∧
    gridNonempty (gridShiftAnd G 1 0) = true ∧ gridNonempty (gridShiftAnd G 1 1) = true ∧
    gridNonempty (gridShiftAnd G 1 2) = true ∧ gridNonempty (gridShiftAnd G 1 3) = true ∧
    gridNonempty (gridShiftAnd G 1 4) = true ∧ gridNonempty (gridShiftAnd G 2 0) = true ∧
    gridNonempty (gridShiftAnd G 2 1) = true ∧ gridNonempty (gridShiftAnd G 2 2) = true ∧
    gridNonempty (gridShiftAnd G 2 3) = true ∧ gridNonempty (gridShiftAnd G 2 4) = true := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hne : ∀ dx dy : Nat, dx < 5 → dy < 5 → pair (dx : ZMod 5) (dy : ZMod 5) ≠ 0 →
      gridNonempty (gridShiftAnd (gridOfSet S) dx dy) = true := by
    intro dx dy hdx hdy hnz
    rw [gridShiftAnd_ofSet S dx dy hdx hdy, gridNonempty_ofSet]
    rcases hDiff (pair (dx : ZMod 5) (dy : ZMod 5)) hnz with ⟨x, hx1, hx2⟩
    exact ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩⟩
  refine ⟨hne 0 1 (by decide) (by decide) (by decide), hne 0 2 (by decide) (by decide) (by decide),
    hne 1 0 (by decide) (by decide) (by decide), hne 1 1 (by decide) (by decide) (by decide),
    hne 1 2 (by decide) (by decide) (by decide), hne 1 3 (by decide) (by decide) (by decide),
    hne 1 4 (by decide) (by decide) (by decide), hne 2 0 (by decide) (by decide) (by decide),
    hne 2 1 (by decide) (by decide) (by decide), hne 2 2 (by decide) (by decide) (by decide),
    hne 2 3 (by decide) (by decide) (by decide), hne 2 4 (by decide) (by decide) (by decide)⟩



/-! ### Section 6b: Grid5 subset/orbit/certificate bridge and sound dispatch -/

private def setOfGrid (G : Grid5) : Finset F2 :=
  Finset.univ.filter fun x : F2 => gridGet G (x 0).val (x 1).val = true

private lemma rowGet_rowOfSet (S : Finset F2) (i : ZMod 5) (j : Nat) (hj : j < 5) :
    rowGet (rowOfSet S i) j = decide (pair i (j : ZMod 5) ∈ S) := by
  interval_cases j <;> rfl

private lemma gridGet_gridOfSet (S : Finset F2) (i j : Nat) (hi : i < 5) (hj : j < 5) :
    gridGet (gridOfSet S) i j = decide (pair (i : ZMod 5) (j : ZMod 5) ∈ S) := by
  interval_cases i <;> exact rowGet_rowOfSet S _ j hj

private lemma gridOfSet_setOfGrid (G : Grid5) : gridOfSet (setOfGrid G) = G := by
  have hrow : ∀ (r : Row5),
      (decide (rowGet r 0 = true), decide (rowGet r 1 = true),
       decide (rowGet r 2 = true), decide (rowGet r 3 = true),
       decide (rowGet r 4 = true)) = r := by decide
  have hmem : ∀ (a b : ZMod 5), pair a b ∈ setOfGrid G ↔ gridGet G a.val b.val = true := fun a b => by
    simp [setOfGrid, pair_zero_apply, pair_one_apply]
  rcases G with ⟨r0, r1, r2, r3, r4⟩
  unfold gridOfSet rowOfSet
  simp only [hmem]
  exact Prod.ext (hrow r0) (Prod.ext (hrow r1) (Prod.ext (hrow r2) (Prod.ext (hrow r3) (hrow r4))))

private lemma card_setOfGrid (G : Grid5) : (setOfGrid G).card = gridPop G := by
  rw [← gridPop_ofSet, gridOfSet_setOfGrid]

private lemma setOfGrid_gridOfSet (S : Finset F2) : setOfGrid (gridOfSet S) = S := by
  ext x
  simp only [setOfGrid, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [gridGet_gridOfSet S (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pair_eta, decide_eq_true_eq]

private lemma gridOfPts_eq (pts : List Nat) (hlt : ∀ p ∈ pts, p < 25) :
    gridOfPts pts = gridOfSet (setOfPts pts) := by
  have hfold : ∀ (l : List Nat) (T : Finset F2), (∀ p ∈ l, p < 25) →
      l.foldl gridSet (gridOfSet T) = gridOfSet (T ∪ setOfPts l) := by
    intro l; induction l with
    | nil => intro T _; simp [setOfPts]
    | cons a l ih =>
      intro T hl
      simp only [List.foldl_cons]
      rw [gridSet_ofSet T a (hl a (List.mem_cons_self ..)),
        ih (insert (f2OfNat a) T) (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
      congr 1; ext x; simp [setOfPts]
  have hempty : gridEmpty = gridOfSet ∅ := by
    simp [gridEmpty, gridOfSet, rowOfSet, rowEmpty]
  unfold gridOfPts; rw [hempty, hfold pts ∅ hlt, Finset.empty_union]

private lemma setOfGrid_gridOfPts (pts : List Nat) (hlt : ∀ p ∈ pts, p < 25) :
    setOfGrid (gridOfPts pts) = setOfPts pts := by
  rw [gridOfPts_eq pts hlt, setOfGrid_gridOfSet]

private lemma gridAffSubset_spec (a b c d tx ty : Nat) (E : Finset F2) (T : Grid5)
    (h : gridAffSubset a b c d tx ty (gridOfSet E) T = true) :
    affImage (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) E ⊆
      setOfGrid T := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  simp only [setOfGrid, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0val : ((affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 0).val =
      (a * (x 0).val + b * (x 1).val + tx) % 5 := by
    have : (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 0 =
        (((a * (x 0).val + b * (x 1).val + tx : Nat)) : ZMod 5) := by
      change (a : ZMod 5) * x 0 + (b : ZMod 5) * x 1 + (tx : ZMod 5) = _; push_cast; simp
    rw [this, ZMod.val_natCast]
  have h1val : ((affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 1).val =
      (c * (x 0).val + d * (x 1).val + ty) % 5 := by
    have : (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5) (tx : ZMod 5) (ty : ZMod 5) x) 1 =
        (((c * (x 0).val + d * (x 1).val + ty : Nat)) : ZMod 5) := by
      change (c : ZMod 5) * x 0 + (d : ZMod 5) * x 1 + (ty : ZMod 5) = _; push_cast; simp
    rw [this, ZMod.val_natCast]
  rw [h0val, h1val]
  have hx_mem : gridGet (gridOfSet E) (x 0).val (x 1).val = true := by
    rw [gridGet_gridOfSet E (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pair_eta, decide_eq_true_eq]
    exact hx
  have hcheck : ∀ (ix iy : Nat), ix < 5 → iy < 5 →
      gridAffSubset a b c d tx ty (gridOfSet E) T = true →
      gridGet (gridOfSet E) ix iy = true →
      gridGet T ((a * ix + b * iy + tx) % 5) ((c * ix + d * iy + ty) % 5) = true := by
    intro ix iy hix hiy hab hget
    unfold gridAffSubset rowAffSub at hab
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hab
    rcases hab with ⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩
    interval_cases ix <;> interval_cases iy <;> simp only [gridGet, rowGet] at hget <;>
      first
      | exact hr0.1.1.1.1.resolve_left (by rw [hget]; decide)
      | exact hr0.1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr0.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr0.1.2.resolve_left (by rw [hget]; decide)
      | exact hr0.2.resolve_left (by rw [hget]; decide)
      | exact hr1.1.1.1.1.resolve_left (by rw [hget]; decide)
      | exact hr1.1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr1.2.resolve_left (by rw [hget]; decide)
      | exact hr2.1.1.1.1.resolve_left (by rw [hget]; decide)
      | exact hr2.1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr2.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr2.1.2.resolve_left (by rw [hget]; decide)
      | exact hr2.2.resolve_left (by rw [hget]; decide)
      | exact hr3.1.1.1.1.resolve_left (by rw [hget]; decide)
      | exact hr3.1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr3.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr3.1.2.resolve_left (by rw [hget]; decide)
      | exact hr3.2.resolve_left (by rw [hget]; decide)
      | exact hr4.1.1.1.1.resolve_left (by rw [hget]; decide)
      | exact hr4.1.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr4.1.1.2.resolve_left (by rw [hget]; decide)
      | exact hr4.1.2.resolve_left (by rw [hget]; decide)
      | exact hr4.2.resolve_left (by rw [hget]; decide)
      | (have h1 := hr0.1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_zero, Nat.mul_one, Nat.zero_add] using h1)
      | (have h1 := hr0.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_zero, Nat.zero_add, Nat.mul_comm] using h1)
      | (have h1 := hr0.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_zero, Nat.zero_add, Nat.mul_comm] using h1)
      | (have h1 := hr0.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_zero, Nat.zero_add, Nat.mul_comm] using h1)
      | (have h1 := hr1.1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one] using h1)
      | (have h1 := hr1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one, Nat.mul_comm] using h1)
      | (have h1 := hr1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one, Nat.mul_comm] using h1)
      | (have h1 := hr1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one, Nat.mul_comm] using h1)
      | (have h1 := hr2.1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one] using h1)
      | (have h1 := hr2.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr2.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr2.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr3.1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one] using h1)
      | (have h1 := hr3.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr3.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr3.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr4.1.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_one] using h1)
      | (have h1 := hr4.1.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr4.1.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
      | (have h1 := hr4.2.resolve_left (by rw [hget]; decide); simpa [Nat.mul_comm] using h1)
  exact hcheck (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)) h hx_mem

private lemma cert_bound_of_idx (tid : Nat) (htid : tid < 40) :
    0 < (getCertGrid tid).2 ∧
    ∀ g : F2 → ℂ, (∀ x : F2, x ∉ setOfGrid (getCertGrid tid).1 → g x = 0) →
      extraG g + (1 / 4 : ℝ) * Bval g ≥
        (1 / (((getCertGrid tid).2 : ℝ) / 10000000) - 2) * Aval g ^ 2 := by
  have hgrid : (getCertGrid tid).1 = gridOfPts (certPtsList.getD tid []) := by
    have h := List.all_eq_true.mp certGrids_match tid (List.mem_range.mpr htid)
    exact beq_iff_eq.mp h
  match tid with
  | 0 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc0_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 0).1 = setOfPts hc0_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc0_pts hlt
    have hb := hc0_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 0).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 500 : ℝ) := by
      change (1 / ((4616806 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 1 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc1_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 1).1 = setOfPts hc1_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc1_pts hlt
    have hb := hc1_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 1).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 250 : ℝ) := by
      change (1 / ((4743834 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 2 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc2_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 2).1 = setOfPts hc2_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc2_pts hlt
    have hb := hc2_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 2).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (247 / 1000 : ℝ) := by
      change (1 / ((4450379 : ℝ) / 10000000) - 2 : ℝ) ≤ (247 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 3 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc3_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 3).1 = setOfPts hc3_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc3_pts hlt
    have hb := hc3_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 3).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (121 / 1000 : ℝ) := by
      change (1 / ((4714758 : ℝ) / 10000000) - 2 : ℝ) ≤ (121 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 4 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc4_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 4).1 = setOfPts hc4_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc4_pts hlt
    have hb := hc4_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 4).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (133 / 1000 : ℝ) := by
      change (1 / ((4688233 : ℝ) / 10000000) - 2 : ℝ) ≤ (133 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 5 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc5_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 5).1 = setOfPts hc5_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc5_pts hlt
    have hb := hc5_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 5).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (37 / 250 : ℝ) := by
      change (1 / ((4655494 : ℝ) / 10000000) - 2 : ℝ) ≤ (37 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 6 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc6_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 6).1 = setOfPts hc6_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc6_pts hlt
    have hb := hc6_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 6).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (71 / 500 : ℝ) := by
      change (1 / ((4668535 : ℝ) / 10000000) - 2 : ℝ) ≤ (71 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 7 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc7_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 7).1 = setOfPts hc7_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc7_pts hlt
    have hb := hc7_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 7).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (17 / 100 : ℝ) := by
      change (1 / ((4608295 : ℝ) / 10000000) - 2 : ℝ) ≤ (17 / 100 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 8 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc8_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 8).1 = setOfPts hc8_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc8_pts hlt
    have hb := hc8_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 8).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (129 / 1000 : ℝ) := by
      change (1 / ((4697041 : ℝ) / 10000000) - 2 : ℝ) ≤ (129 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 9 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc9_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 9).1 = setOfPts hc9_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc9_pts hlt
    have hb := hc9_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 9).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (53 / 500 : ℝ) := by
      change (1 / ((4748339 : ℝ) / 10000000) - 2 : ℝ) ≤ (53 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 10 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc10_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 10).1 = setOfPts hc10_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc10_pts hlt
    have hb := hc10_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 10).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (47 / 500 : ℝ) := by
      change (1 / ((4775550 : ℝ) / 10000000) - 2 : ℝ) ≤ (47 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 11 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc11_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 11).1 = setOfPts hc11_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc11_pts hlt
    have hb := hc11_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 11).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (111 / 1000 : ℝ) := by
      change (1 / ((4737092 : ℝ) / 10000000) - 2 : ℝ) ≤ (111 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 12 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc12_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 12).1 = setOfPts hc12_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc12_pts hlt
    have hb := hc12_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 12).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (43 / 250 : ℝ) := by
      change (1 / ((4604052 : ℝ) / 10000000) - 2 : ℝ) ≤ (43 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 13 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc13_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 13).1 = setOfPts hc13_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc13_pts hlt
    have hb := hc13_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 13).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (79 / 500 : ℝ) := by
      change (1 / ((4633921 : ℝ) / 10000000) - 2 : ℝ) ≤ (79 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 14 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc14_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 14).1 = setOfPts hc14_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc14_pts hlt
    have hb := hc14_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 14).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (51 / 500 : ℝ) := by
      change (1 / ((4757374 : ℝ) / 10000000) - 2 : ℝ) ≤ (51 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 15 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc15_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 15).1 = setOfPts hc15_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc15_pts hlt
    have hb := hc15_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 15).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (69 / 1000 : ℝ) := by
      change (1 / ((4833253 : ℝ) / 10000000) - 2 : ℝ) ≤ (69 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 16 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc16_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 16).1 = setOfPts hc16_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc16_pts hlt
    have hb := hc16_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 16).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (87 / 500 : ℝ) := by
      change (1 / ((4599817 : ℝ) / 10000000) - 2 : ℝ) ≤ (87 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 17 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc17_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 17).1 = setOfPts hc17_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc17_pts hlt
    have hb := hc17_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 17).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (23 / 200 : ℝ) := by
      change (1 / ((4728133 : ℝ) / 10000000) - 2 : ℝ) ≤ (23 / 200 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 18 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc18_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 18).1 = setOfPts hc18_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc18_pts hlt
    have hb := hc18_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 18).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (53 / 1000 : ℝ) := by
      change (1 / ((4870921 : ℝ) / 10000000) - 2 : ℝ) ≤ (53 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 19 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc19_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 19).1 = setOfPts hc19_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc19_pts hlt
    have hb := hc19_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 19).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 200 : ℝ) := by
      change (1 / ((4683841 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 200 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 20 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc20_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 20).1 = setOfPts hc20_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc20_pts hlt
    have hb := hc20_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 20).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 500 : ℝ) := by
      change (1 / ((4868550 : ℝ) / 10000000) - 2 : ℝ) ≤ (27 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 21 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc21_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 21).1 = setOfPts hc21_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc21_pts hlt
    have hb := hc21_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 21).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (59 / 1000 : ℝ) := by
      change (1 / ((4856727 : ℝ) / 10000000) - 2 : ℝ) ≤ (59 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 22 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc22_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 22).1 = setOfPts hc22_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc22_pts hlt
    have hb := hc22_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 22).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (9 / 100 : ℝ) := by
      change (1 / ((4784689 : ℝ) / 10000000) - 2 : ℝ) ≤ (9 / 100 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 23 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc23_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 23).1 = setOfPts hc23_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc23_pts hlt
    have hb := hc23_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 23).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 200 : ℝ) := by
      change (1 / ((4866181 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 200 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 24 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc24_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 24).1 = setOfPts hc24_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc24_pts hlt
    have hb := hc24_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 24).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (13 / 250 : ℝ) := by
      change (1 / ((4873295 : ℝ) / 10000000) - 2 : ℝ) ≤ (13 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 25 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc25_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 25).1 = setOfPts hc25_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc25_pts hlt
    have hb := hc25_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 25).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 200 : ℝ) := by
      change (1 / ((4866181 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 200 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 26 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc26_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 26).1 = setOfPts hc26_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc26_pts hlt
    have hb := hc26_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 26).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (139 / 1000 : ℝ) := by
      change (1 / ((4675082 : ℝ) / 10000000) - 2 : ℝ) ≤ (139 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 27 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc27_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 27).1 = setOfPts hc27_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc27_pts hlt
    have hb := hc27_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 27).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (87 / 500 : ℝ) := by
      change (1 / ((4599817 : ℝ) / 10000000) - 2 : ℝ) ≤ (87 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 28 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc28_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 28).1 = setOfPts hc28_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc28_pts hlt
    have hb := hc28_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 28).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (57 / 1000 : ℝ) := by
      change (1 / ((4861449 : ℝ) / 10000000) - 2 : ℝ) ≤ (57 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 29 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc29_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 29).1 = setOfPts hc29_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc29_pts hlt
    have hb := hc29_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 29).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 1000 : ℝ) := by
      change (1 / ((4800769 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 30 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc30_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 30).1 = setOfPts hc30_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc30_pts hlt
    have hb := hc30_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 30).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (67 / 1000 : ℝ) := by
      change (1 / ((4837930 : ℝ) / 10000000) - 2 : ℝ) ≤ (67 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 31 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc31_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 31).1 = setOfPts hc31_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc31_pts hlt
    have hb := hc31_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 31).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (13 / 250 : ℝ) := by
      change (1 / ((4873295 : ℝ) / 10000000) - 2 : ℝ) ≤ (13 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 32 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc32_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 32).1 = setOfPts hc32_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc32_pts hlt
    have hb := hc32_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 32).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (43 / 500 : ℝ) := by
      change (1 / ((4793864 : ℝ) / 10000000) - 2 : ℝ) ≤ (43 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 33 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc33_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 33).1 = setOfPts hc33_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc33_pts hlt
    have hb := hc33_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 33).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 250 : ℝ) := by
      change (1 / ((4892368 : ℝ) / 10000000) - 2 : ℝ) ≤ (11 / 250 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 34 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc34_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 34).1 = setOfPts hc34_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc34_pts hlt
    have hb := hc34_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 34).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (173 / 1000 : ℝ) := by
      change (1 / ((4601933 : ℝ) / 10000000) - 2 : ℝ) ≤ (173 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 35 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc35_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 35).1 = setOfPts hc35_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc35_pts hlt
    have hb := hc35_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 35).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (14 / 125 : ℝ) := by
      change (1 / ((4734849 : ℝ) / 10000000) - 2 : ℝ) ≤ (14 / 125 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 36 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc36_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 36).1 = setOfPts hc36_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc36_pts hlt
    have hb := hc36_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 36).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (7 / 125 : ℝ) := by
      change (1 / ((4863814 : ℝ) / 10000000) - 2 : ℝ) ≤ (7 / 125 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 37 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc37_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 37).1 = setOfPts hc37_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc37_pts hlt
    have hb := hc37_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 37).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (57 / 1000 : ℝ) := by
      change (1 / ((4861449 : ℝ) / 10000000) - 2 : ℝ) ≤ (57 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 38 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc38_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 38).1 = setOfPts hc38_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc38_pts hlt
    have hb := hc38_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 38).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 1000 : ℝ) := by
      change (1 / ((4800769 : ℝ) / 10000000) - 2 : ℝ) ≤ (83 / 1000 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | 39 =>
    refine ⟨by decide, fun g hg => ?_⟩
    have hlt : ∀ p ∈ hc39_pts, p < 25 := by decide
    have hset : setOfGrid (getCertGrid 39).1 = setOfPts hc39_pts := by
      rw [hgrid]; exact setOfGrid_gridOfPts hc39_pts hlt
    have hb := hc39_bound g (fun x hx => hg x (by rwa [hset]))
    have hrat : (1 / (((getCertGrid 39).2 : ℝ) / 10000000) - 2 : ℝ) ≤ (61 / 500 : ℝ) := by
      change (1 / ((4712536 : ℝ) / 10000000) - 2 : ℝ) ≤ (61 / 500 : ℝ); norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  | n + 40 => omega

private lemma elemWeight_spec (E : Finset F2) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    0 < elemWeight E.card ∧
    extraG g + (1 / 4 : ℝ) * Bval g ≥
      (1 / ((elemWeight E.card : ℝ) / 10000000) - 2) * Aval g ^ 2 := by
  by_cases h2 : E.card ≤ 2
  · have hw : elemWeight E.card = 4444445 := by unfold elemWeight; simp [h2]
    rw [hw]; refine ⟨by decide, ?_⟩
    have hb := extraG_of_card_le_two E h2 g hsupp
    have hrat : (1 / ((4444445 : ℝ) / 10000000) - 2 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  by_cases h3 : E.card = 3
  · have hw : elemWeight E.card = 4590164 := by unfold elemWeight; simp [h3]
    rw [hw]; refine ⟨by decide, ?_⟩
    have hb := extraG_of_card_three E h3 g hsupp
    have hrat : (1 / ((4590164 : ℝ) / 10000000) - 2 : ℝ) ≤ (5 / 28 : ℝ) := by norm_num
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
  · have hge4 : 4 ≤ E.card := by omega
    have hw : elemWeight E.card = (40000000 * E.card + 8 * E.card) / (8 * E.card + 1) := by
      unfold elemWeight
      have h1 : ¬(E.card ≤ 2) := by omega
      have h2' : (E.card == 3) = false := beq_false_of_ne h3
      simp [h1, h2']
    have hw_pos : 0 < elemWeight E.card := by
      rw [hw]; exact Nat.div_pos (by omega) (by omega)
    refine ⟨hw_pos, ?_⟩
    have hb := extraG_triv E (by omega) g hsupp
    have hmul_nat : 40000000 * E.card ≤ elemWeight E.card * (8 * E.card + 1) := by
      rw [hw]
      have hdiv := Nat.div_add_mod (40000000 * E.card + 8 * E.card) (8 * E.card + 1)
      have hmod := Nat.mod_lt (40000000 * E.card + 8 * E.card) (show 0 < 8 * E.card + 1 by omega)
      nlinarith
    have hmul_r : (40000000 : ℝ) * (E.card : ℝ) ≤ (elemWeight E.card : ℝ) * (8 * (E.card : ℝ) + 1) := by
      exact_mod_cast hmul_nat
    have hw_r : (0 : ℝ) < (elemWeight E.card : ℝ) := by exact_mod_cast hw_pos
    have hE_r : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (show 0 < E.card by omega)
    have hrat : (1 / ((elemWeight E.card : ℝ) / 10000000) - 2 : ℝ) ≤ 1 / (4 * (E.card : ℝ)) := by
      rw [show (1 / ((elemWeight E.card : ℝ) / 10000000) - 2 : ℝ) =
        (10000000 - 2 * (elemWeight E.card : ℝ)) / (elemWeight E.card : ℝ) by field_simp]
      rw [div_le_div_iff₀ hw_r (by positivity)]
      linarith
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith

private lemma checkShiftWit_spec (E : Finset F2) (w wt : Nat)
    (h : checkShiftWit (gridOfSet E) w = some wt) :
    0 < wt ∧ ∀ g : F2 → ℂ, (∀ x : F2, x ∉ E → g x = 0) →
      extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / ((wt : ℝ) / 10000000) - 2) * Aval g ^ 2 := by
  unfold checkShiftWit at h
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h, gridPop_ofSet]
    refine ⟨(elemWeight_spec E (fun _ => 0) (fun _ _ => rfl)).1, fun g hg => (elemWeight_spec E g hg).2⟩
  · have hbeq : (w == 0) = false := beq_false_of_ne hw0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with h1 h2
    · injection h with hwt
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h1
      rcases h1 with ⟨hdet_nat, htid⟩
      have hdet : (((w / 64 % 5 : Nat) : ZMod 5) * ((w / 64 / 5 / 5 / 5 % 5 : Nat) : ZMod 5) -
          ((w / 64 / 5 % 5 : Nat) : ZMod 5) * ((w / 64 / 5 / 5 % 5 : Nat) : ZMod 5)) ≠ 0 :=
        detNat_ne_zero _ _ _ _ hdet_nat
      have hsub := gridAffSubset_spec _ _ _ _ _ _ E (getCertGrid (w % 64 - 1)).1 h2
      rcases cert_bound_of_idx (w % 64 - 1) htid with ⟨hw_pos, hbd⟩
      rw [← hwt]
      exact ⟨hw_pos, fun g hg => extraG_of_affImage_subset _ _ _ _ _ _ hdet E _ hsub _ hbd g hg⟩

private lemma ok_orbs_all (oid : Nat) (hoid : oid < 195) :
    ∃ ws : List Nat, checkOrb (getOrbGrid oid) ws = true := by
  have hblk : checkOrbBlock (oid / 16) = true := by
    have hk : oid / 16 < 13 := by omega
    interval_cases (oid / 16)
    · exact ok_orbs_0
    · exact ok_orbs_1
    · exact ok_orbs_2
    · exact ok_orbs_3
    · exact ok_orbs_4
    · exact ok_orbs_5
    · exact ok_orbs_6
    · exact ok_orbs_7
    · exact ok_orbs_8
    · exact ok_orbs_9
    · exact ok_orbs_10
    · exact ok_orbs_11
    · exact ok_orbs_12
  unfold checkOrbBlock at hblk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk
  rcases hblk with ⟨hlen, hall⟩
  have hmem_len : oid % 16 < (h1OrbGrids.getD (oid / 16) []).length := by
    have hlt_all : ∀ k < 13, (h1OrbGrids.getD k []).length = if k < 12 then 16 else 3 := by decide
    have hk := hlt_all (oid / 16) (by omega)
    rw [hk]; split_ifs <;> omega
  let gs := h1OrbGrids.getD (oid / 16) []
  let wss := h1ShiftWits.getD (oid / 16) []
  have hmem_w : oid % 16 < wss.length := by dsimp only [wss]; rw [← hlen]; exact hmem_len
  have hlt_z : oid % 16 < (gs.zip wss).length := by
    rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hmem_len, hmem_w⟩
  have hpair := hall (gs.zip wss)[oid % 16] (List.getElem_mem hlt_z)
  have hget_g : getOrbGrid oid = gs[oid % 16]'hmem_len := by
    unfold getOrbGrid; dsimp only [gs]; rw [List.getD_eq_getElem _ _ hmem_len]
  have hzip_eq : (gs.zip wss)[oid % 16]'hlt_z = (gs[oid % 16]'hmem_len, wss[oid % 16]'hmem_w) :=
    List.getElem_zip
  rw [hzip_eq, ← hget_g] at hpair
  exact ⟨wss[oid % 16]'hmem_w, hpair⟩

private def halfShiftIdx (u : F2) : Nat :=
  if u = pair 0 1 ∨ u = -pair 0 1 then 0
  else if u = pair 0 2 ∨ u = -pair 0 2 then 1
  else if u = pair 1 0 ∨ u = -pair 1 0 then 2
  else if u = pair 1 1 ∨ u = -pair 1 1 then 3
  else if u = pair 1 2 ∨ u = -pair 1 2 then 4
  else if u = pair 1 3 ∨ u = -pair 1 3 then 5
  else if u = pair 1 4 ∨ u = -pair 1 4 then 6
  else if u = pair 2 0 ∨ u = -pair 2 0 then 7
  else if u = pair 2 1 ∨ u = -pair 2 1 then 8
  else if u = pair 2 2 ∨ u = -pair 2 2 then 9
  else if u = pair 2 3 ∨ u = -pair 2 3 then 10
  else 11

private lemma halfShiftIdx_vals :
    (halfShiftIdx (pair 0 1) = 0 ∧ halfShiftIdx (-pair 0 1) = 0) ∧
    (halfShiftIdx (pair 0 2) = 1 ∧ halfShiftIdx (-pair 0 2) = 1) ∧
    (halfShiftIdx (pair 1 0) = 2 ∧ halfShiftIdx (-pair 1 0) = 2) ∧
    (halfShiftIdx (pair 1 1) = 3 ∧ halfShiftIdx (-pair 1 1) = 3) ∧
    (halfShiftIdx (pair 1 2) = 4 ∧ halfShiftIdx (-pair 1 2) = 4) ∧
    (halfShiftIdx (pair 1 3) = 5 ∧ halfShiftIdx (-pair 1 3) = 5) ∧
    (halfShiftIdx (pair 1 4) = 6 ∧ halfShiftIdx (-pair 1 4) = 6) ∧
    (halfShiftIdx (pair 2 0) = 7 ∧ halfShiftIdx (-pair 2 0) = 7) ∧
    (halfShiftIdx (pair 2 1) = 8 ∧ halfShiftIdx (-pair 2 1) = 8) ∧
    (halfShiftIdx (pair 2 2) = 9 ∧ halfShiftIdx (-pair 2 2) = 9) ∧
    (halfShiftIdx (pair 2 3) = 10 ∧ halfShiftIdx (-pair 2 3) = 10) ∧
    (halfShiftIdx (pair 2 4) = 11 ∧ halfShiftIdx (-pair 2 4) = 11) := by decide

private lemma f2_nonzero_cases : ∀ u : F2, u ≠ 0 →
    u = pair 0 1 ∨ u = -pair 0 1 ∨ u = pair 0 2 ∨ u = -pair 0 2 ∨
    u = pair 1 0 ∨ u = -pair 1 0 ∨ u = pair 1 1 ∨ u = -pair 1 1 ∨
    u = pair 1 2 ∨ u = -pair 1 2 ∨ u = pair 1 3 ∨ u = -pair 1 3 ∨
    u = pair 1 4 ∨ u = -pair 1 4 ∨ u = pair 2 0 ∨ u = -pair 2 0 ∨
    u = pair 2 1 ∨ u = -pair 2 1 ∨ u = pair 2 2 ∨ u = -pair 2 2 ∨
    u = pair 2 3 ∨ u = -pair 2 3 ∨ u = pair 2 4 ∨ u = -pair 2 4 := by decide

private lemma sum_HposF2_nat (g : F2 → Nat) :
    ∑ u ∈ HposF2, g u =
      g (pair 0 1) + g (pair 0 2) + g (pair 1 0) + g (pair 1 1) +
      g (pair 1 2) + g (pair 1 3) + g (pair 1 4) + g (pair 2 0) +
      g (pair 2 1) + g (pair 2 2) + g (pair 2 3) + g (pair 2 4) := by
  have hnd : (halfShiftsNat.map f2OfNat).Nodup := by decide
  unfold HposF2; rw [List.sum_toFinset _ hnd]; unfold halfShiftsNat
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : f2OfNat 1 = pair 0 1 := by decide
  have h2 : f2OfNat 2 = pair 0 2 := by decide
  have h5 : f2OfNat 5 = pair 1 0 := by decide
  have h6 : f2OfNat 6 = pair 1 1 := by decide
  have h7 : f2OfNat 7 = pair 1 2 := by decide
  have h8 : f2OfNat 8 = pair 1 3 := by decide
  have h9 : f2OfNat 9 = pair 1 4 := by decide
  have h10 : f2OfNat 10 = pair 2 0 := by decide
  have h11 : f2OfNat 11 = pair 2 1 := by decide
  have h12 : f2OfNat 12 = pair 2 2 := by decide
  have h13 : f2OfNat 13 = pair 2 3 := by decide
  have h14 : f2OfNat 14 = pair 2 4 := by decide
  rw [h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]; omega

private lemma sum_erase0_f2_nat (f : F2 → Nat) :
    ∑ u ∈ Finset.univ.erase (0 : F2), f u =
      (f (pair 0 1) + f (-pair 0 1)) + (f (pair 0 2) + f (-pair 0 2)) +
      (f (pair 1 0) + f (-pair 1 0)) + (f (pair 1 1) + f (-pair 1 1)) +
      (f (pair 1 2) + f (-pair 1 2)) + (f (pair 1 3) + f (-pair 1 3)) +
      (f (pair 1 4) + f (-pair 1 4)) + (f (pair 2 0) + f (-pair 2 0)) +
      (f (pair 2 1) + f (-pair 2 1)) + (f (pair 2 2) + f (-pair 2 2)) +
      (f (pair 2 3) + f (-pair 2 3)) + (f (pair 2 4) + f (-pair 2 4)) := by
  rw [← HposF2_union, Finset.sum_union HposF2_disj]
  unfold HnegF2
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h), sum_HposF2_nat, sum_HposF2_nat]
  omega

private lemma extraG_Bval_gShift_neg (ψ : F2 → ℂ) (u : F2) :
    extraG (gShift ψ (-u)) = extraG (gShift ψ u) ∧
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  constructor
  · have hac_eq : ∀ h : F2, ac (gShift ψ (-u)) h = star (ac (gShift ψ u) h) := fun h => by
      unfold ac gShift; rw [star_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
      change (star (ψ (x + h + -u)) * ψ (x + h)) * star (star (ψ (x + -u)) * ψ x) =
        star ((star (ψ (x + -u + h + u)) * ψ (x + -u + h)) * star (star (ψ (x + -u + u)) * ψ (x + -u)))
      have h1' : x + h + -u = x + -u + h := by abel
      have h2' : x + -u + h + u = x + h := by abel
      have h3' : x + -u + u = x := by abel
      rw [h1', h2', h3']; simp only [star_mul, star_star]; ring
    unfold extraG
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hac_eq h, norm_star]
  · unfold Bval gShift
    refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring

private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 195)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = getOrbGrid oid) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases ok_orbs_all oid hoid with ⟨ws, hchk⟩
  unfold checkOrb at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hpop13, hshifts⟩
  have hS13 : S.card = 13 := by rw [← gridPop_ofSet, hG]; exact hpop13
  cases hres : checkOrbShifts (getOrbGrid oid) halfShifts2 ws with
  | none => rw [hres] at hshifts; simp at hshifts
  | some tot =>
    rw [hres, decide_eq_true_eq] at hshifts
    have hlen12 : ws.length = 12 := by
      have hlen_aux : ∀ (hs : List (Nat × Nat)) (l : List Nat) (t : Nat),
          checkOrbShifts (getOrbGrid oid) hs l = some t → l.length = hs.length := by
        intro hs; induction hs with
        | nil => intro l t h; cases l <;> simp [checkOrbShifts] at h ⊢
        | cons h0 hs ih =>
          intro l t h; cases l with
          | nil => simp [checkOrbShifts] at h
          | cons w ws' =>
            simp only [checkOrbShifts] at h
            cases h1 : checkShiftWit (gridShiftAnd (getOrbGrid oid) h0.1 h0.2) w with
            | none => rw [h1] at h; cases h
            | some wt =>
              rw [h1] at h
              cases h2 : checkOrbShifts (getOrbGrid oid) hs ws' with
              | none => rw [h2] at h; cases h
              | some rest => simp [ih ws' rest h2]
      exact hlen_aux halfShifts2 ws tot hres
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
      _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ | ⟨w10, _ | ⟨w11, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try (simp at hlen12; done)
    have hextract : ∀ (dx dy w : Nat) (hs : List (Nat × Nat)) (ws' : List Nat) (t : Nat),
        checkOrbShifts (getOrbGrid oid) ((dx, dy) :: hs) (w :: ws') = some t →
        ∃ wt rest, checkShiftWit (gridShiftAnd (getOrbGrid oid) dx dy) w = some wt ∧
          checkOrbShifts (getOrbGrid oid) hs ws' = some rest ∧ t = wt + rest := by
      intro dx dy w hs ws' t h
      simp only [checkOrbShifts] at h
      cases h1 : checkShiftWit (gridShiftAnd (getOrbGrid oid) dx dy) w with
      | none => rw [h1] at h; simp at h
      | some wt =>
        rw [h1] at h
        cases h2 : checkOrbShifts (getOrbGrid oid) hs ws' with
        | none => rw [h2] at h; simp at h
        | some rest =>
          rw [h2] at h; simp only [Option.some.injEq] at h
          exact ⟨wt, rest, rfl, rfl, h.symm⟩
    unfold halfShifts2 at hres
    rcases hextract 0 1 w0 _ _ tot hres with ⟨t0, r0, hw0, hres0, rfl⟩
    rcases hextract 0 2 w1 _ _ r0 hres0 with ⟨t1, r1, hw1, hres1, rfl⟩
    rcases hextract 1 0 w2 _ _ r1 hres1 with ⟨t2, r2, hw2, hres2, rfl⟩
    rcases hextract 1 1 w3 _ _ r2 hres2 with ⟨t3, r3, hw3, hres3, rfl⟩
    rcases hextract 1 2 w4 _ _ r3 hres3 with ⟨t4, r4, hw4, hres4, rfl⟩
    rcases hextract 1 3 w5 _ _ r4 hres4 with ⟨t5, r5, hw5, hres5, rfl⟩
    rcases hextract 1 4 w6 _ _ r5 hres5 with ⟨t6, r6, hw6, hres6, rfl⟩
    rcases hextract 2 0 w7 _ _ r6 hres6 with ⟨t7, r7, hw7, hres7, rfl⟩
    rcases hextract 2 1 w8 _ _ r7 hres7 with ⟨t8, r8, hw8, hres8, rfl⟩
    rcases hextract 2 2 w9 _ _ r8 hres8 with ⟨t9, r9, hw9, hres9, rfl⟩
    rcases hextract 2 3 w10 _ _ r9 hres9 with ⟨t10, r10, hw10, hres10, rfl⟩
    rcases hextract 2 4 w11 _ _ r10 hres10 with ⟨t11, r11, hw11, hres11, rfl⟩
    simp only [checkOrbShifts, Option.some.injEq] at hres11; subst hres11
    let ts : List Nat := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]
    let wNat : F2 → Nat := fun u => ts.getD (halfShiftIdx u) 0
    let wR : F2 → ℝ := fun u => (wNat u : ℝ) / 10000000
    have hw_eval :
        (wNat (pair 0 1) = t0 ∧ wNat (-pair 0 1) = t0) ∧
        (wNat (pair 0 2) = t1 ∧ wNat (-pair 0 2) = t1) ∧
        (wNat (pair 1 0) = t2 ∧ wNat (-pair 1 0) = t2) ∧
        (wNat (pair 1 1) = t3 ∧ wNat (-pair 1 1) = t3) ∧
        (wNat (pair 1 2) = t4 ∧ wNat (-pair 1 2) = t4) ∧
        (wNat (pair 1 3) = t5 ∧ wNat (-pair 1 3) = t5) ∧
        (wNat (pair 1 4) = t6 ∧ wNat (-pair 1 4) = t6) ∧
        (wNat (pair 2 0) = t7 ∧ wNat (-pair 2 0) = t7) ∧
        (wNat (pair 2 1) = t8 ∧ wNat (-pair 2 1) = t8) ∧
        (wNat (pair 2 2) = t9 ∧ wNat (-pair 2 2) = t9) ∧
        (wNat (pair 2 3) = t10 ∧ wNat (-pair 2 3) = t10) ∧
        (wNat (pair 2 4) = t11 ∧ wNat (-pair 2 4) = t11) := by
      rcases halfShiftIdx_vals with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩,
        ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩, ⟨a9, b9⟩, ⟨a10, b10⟩, ⟨a11, b11⟩⟩
      dsimp only [wNat]
      rw [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11]
      exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
             ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    have hbd_pair : ∀ (dx dy : Nat) (hdx : dx < 5) (hdy : dy < 5) (u : F2)
        (hu : u = pair (dx : ZMod 5) (dy : ZMod 5)) (w wt : Nat),
        checkShiftWit (gridShiftAnd (getOrbGrid oid) dx dy) w = some wt →
        0 < wt ∧
        extraG (gShift ψ u) + (1 / 4 : ℝ) * Bval (gShift ψ u) ≥
          (1 / ((wt : ℝ) / 10000000) - 2) * autocorr ψ u ^ 2 ∧
        extraG (gShift ψ (-u)) + (1 / 4 : ℝ) * Bval (gShift ψ (-u)) ≥
          (1 / ((wt : ℝ) / 10000000) - 2) * autocorr ψ (-u) ^ 2 := by
      intro dx dy hdx hdy u hu w wt hcw
      rw [← hG, gridShiftAnd_ofSet S dx dy hdx hdy, ← hu] at hcw
      rcases checkShiftWit_spec (shiftSet S u) w wt hcw with ⟨hpos, hbd⟩
      have hsupp : ∀ x : F2, x ∉ shiftSet S u → gShift ψ u x = 0 := by
        intro x hx; unfold gShift
        simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
        by_cases hx0 : ψ x = 0
        · simp [hx0]
        · have hx1 : ψ (x + u) = 0 := by
            by_contra hne; exact hx hx0 hne
          simp [hx1]
      have h1 := hbd (gShift ψ u) hsupp
      rw [Aval_gShift] at h1
      have hneg := extraG_Bval_gShift_neg ψ u
      refine ⟨hpos, h1, ?_⟩
      rw [autocorr_neg, hneg.1, hneg.2]; exact h1
    have hb0 := hbd_pair 0 1 (by decide) (by decide) (pair 0 1) (by decide) w0 t0 hw0
    have hb1 := hbd_pair 0 2 (by decide) (by decide) (pair 0 2) (by decide) w1 t1 hw1
    have hb2 := hbd_pair 1 0 (by decide) (by decide) (pair 1 0) (by decide) w2 t2 hw2
    have hb3 := hbd_pair 1 1 (by decide) (by decide) (pair 1 1) (by decide) w3 t3 hw3
    have hb4 := hbd_pair 1 2 (by decide) (by decide) (pair 1 2) (by decide) w4 t4 hw4
    have hb5 := hbd_pair 1 3 (by decide) (by decide) (pair 1 3) (by decide) w5 t5 hw5
    have hb6 := hbd_pair 1 4 (by decide) (by decide) (pair 1 4) (by decide) w6 t6 hw6
    have hb7 := hbd_pair 2 0 (by decide) (by decide) (pair 2 0) (by decide) w7 t7 hw7
    have hb8 := hbd_pair 2 1 (by decide) (by decide) (pair 2 1) (by decide) w8 t8 hw8
    have hb9 := hbd_pair 2 2 (by decide) (by decide) (pair 2 2) (by decide) w9 t9 hw9
    have hb10 := hbd_pair 2 3 (by decide) (by decide) (pair 2 3) (by decide) w10 t10 hw10
    have hb11 := hbd_pair 2 4 (by decide) (by decide) (pair 2 4) (by decide) w11 t11 hw11
    have hsum_wNat : ∑ u ∈ Finset.univ.erase (0 : F2), wNat u =
        2 * (t0 + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + 0)))))))))))) := by
      rw [sum_erase0_f2_nat wNat]
      rw [hw_eval.1.1, hw_eval.1.2, hw_eval.2.1.1, hw_eval.2.1.2,
        hw_eval.2.2.1.1, hw_eval.2.2.1.2, hw_eval.2.2.2.1.1, hw_eval.2.2.2.1.2,
        hw_eval.2.2.2.2.1.1, hw_eval.2.2.2.2.1.2, hw_eval.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.1.2,
        hw_eval.2.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.2.1.2, hw_eval.2.2.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.2.2.1.2,
        hw_eval.2.2.2.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.2.2.2.1.2, hw_eval.2.2.2.2.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.2.2.2.2.1.2,
        hw_eval.2.2.2.2.2.2.2.2.2.2.1.1, hw_eval.2.2.2.2.2.2.2.2.2.2.1.2, hw_eval.2.2.2.2.2.2.2.2.2.2.2.1, hw_eval.2.2.2.2.2.2.2.2.2.2.2.2]
      omega
    refine purity_ge_harmonic_13 ψ hψ (le_of_eq hS13) wR ?_ ?_ ?_
    · intro u hu
      have hpos : 0 < wNat u := by
        rcases f2_nonzero_cases u (Finset.mem_erase.mp hu).1 with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hw_eval.1.1]; exact hb0.1
        · rw [hw_eval.1.2]; exact hb0.1
        · rw [hw_eval.2.1.1]; exact hb1.1
        · rw [hw_eval.2.1.2]; exact hb1.1
        · rw [hw_eval.2.2.1.1]; exact hb2.1
        · rw [hw_eval.2.2.1.2]; exact hb2.1
        · rw [hw_eval.2.2.2.1.1]; exact hb3.1
        · rw [hw_eval.2.2.2.1.2]; exact hb3.1
        · rw [hw_eval.2.2.2.2.1.1]; exact hb4.1
        · rw [hw_eval.2.2.2.2.1.2]; exact hb4.1
        · rw [hw_eval.2.2.2.2.2.1.1]; exact hb5.1
        · rw [hw_eval.2.2.2.2.2.1.2]; exact hb5.1
        · rw [hw_eval.2.2.2.2.2.2.1.1]; exact hb6.1
        · rw [hw_eval.2.2.2.2.2.2.1.2]; exact hb6.1
        · rw [hw_eval.2.2.2.2.2.2.2.1.1]; exact hb7.1
        · rw [hw_eval.2.2.2.2.2.2.2.1.2]; exact hb7.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.1.1]; exact hb8.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.1.2]; exact hb8.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.1.1]; exact hb9.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.1.2]; exact hb9.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.1.1]; exact hb10.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.1.2]; exact hb10.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb11.1
        · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.2.2]; exact hb11.1
      have hposR : (0 : ℝ) < (wNat u : ℝ) := by exact_mod_cast hpos
      exact div_pos hposR (by norm_num)
    · intro u hu
      dsimp only [wR]
      rcases f2_nonzero_cases u (Finset.mem_erase.mp hu).1 with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hw_eval.1.1]; exact hb0.2.1
      · rw [hw_eval.1.2]; exact hb0.2.2
      · rw [hw_eval.2.1.1]; exact hb1.2.1
      · rw [hw_eval.2.1.2]; exact hb1.2.2
      · rw [hw_eval.2.2.1.1]; exact hb2.2.1
      · rw [hw_eval.2.2.1.2]; exact hb2.2.2
      · rw [hw_eval.2.2.2.1.1]; exact hb3.2.1
      · rw [hw_eval.2.2.2.1.2]; exact hb3.2.2
      · rw [hw_eval.2.2.2.2.1.1]; exact hb4.2.1
      · rw [hw_eval.2.2.2.2.1.2]; exact hb4.2.2
      · rw [hw_eval.2.2.2.2.2.1.1]; exact hb5.2.1
      · rw [hw_eval.2.2.2.2.2.1.2]; exact hb5.2.2
      · rw [hw_eval.2.2.2.2.2.2.1.1]; exact hb6.2.1
      · rw [hw_eval.2.2.2.2.2.2.1.2]; exact hb6.2.2
      · rw [hw_eval.2.2.2.2.2.2.2.1.1]; exact hb7.2.1
      · rw [hw_eval.2.2.2.2.2.2.2.1.2]; exact hb7.2.2
      · rw [hw_eval.2.2.2.2.2.2.2.2.1.1]; exact hb8.2.1
      · rw [hw_eval.2.2.2.2.2.2.2.2.1.2]; exact hb8.2.2
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.1.1]; exact hb9.2.1
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.1.2]; exact hb9.2.2
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.1.1]; exact hb10.2.1
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.1.2]; exact hb10.2.2
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.2.1]; exact hb11.2.1
      · rw [hw_eval.2.2.2.2.2.2.2.2.2.2.2.2]; exact hb11.2.2
    · have hle_nat : ∑ u ∈ Finset.univ.erase (0 : F2), wNat u ≤ 114551020 := by
        rw [hsum_wNat]; omega
      have hle_r : ((∑ u ∈ Finset.univ.erase (0 : F2), wNat u : Nat) : ℝ) ≤ (114551020 : ℝ) := by
        exact_mod_cast hle_nat
      dsimp only [wR]; rw [← Finset.sum_div]; push_cast at hle_r
      exact div_le_div_of_nonneg_right hle_r (by norm_num)

private lemma gridNoPar4_ofSet (S : Finset F2)
    (hnp : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ 1) :
    gridNoPar4 (gridOfSet S) = true := by
  have h0 : cntEq5 4 (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 0 r = 4).card := by
    rw [dirCounts_0_ofSet, cntEq5_lineCount]
  have h1 : cntEq5 4 (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 0 1 r = 4).card := by
    rw [dirCounts_1_ofSet, cntEq5_lineCount]
  have h2 : cntEq5 4 (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 1 r = 4).card := by
    rw [dirCounts_2_ofSet, cntEq5_lineCount]
  have h3 : cntEq5 4 (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 3 r = 4).card := by
    rw [dirCounts_3_ofSet, cntEq5_perm_3, cntEq5_lineCount]
  have h4 : cntEq5 4 (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 2 r = 4).card := by
    rw [dirCounts_4_ofSet, cntEq5_perm_2, cntEq5_lineCount]
  have h5 : cntEq5 4 (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 4 r = 4).card := by
    rw [dirCounts_5_ofSet, cntEq5_perm_4, cntEq5_lineCount]
  unfold gridNoPar4; rw [h0, h1, h2, h3, h4, h5]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hnp (1, 0) (by decide), hnp (0, 1) (by decide)⟩, hnp (1, 1) (by decide)⟩,
    hnp (1, 3) (by decide)⟩, hnp (1, 2) (by decide)⟩, hnp (1, 4) (by decide)⟩

private lemma gridFullDiff_ofSet (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    gridFullDiff (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true := by
  have h := filter_nonempty_of_hDiff ψ hDiff
  unfold gridFullDiff
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma runList_elim {α : Type} (f : α → List Nat → Option (List Nat))
    (l : List α) (ws ws' : List Nat) (h : runList f l ws = some ws') :
    ∀ x ∈ l, ∃ w1 w2, f x w1 = some w2 := by
  induction l generalizing ws with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    simp only [runList] at h
    cases ha : f a ws with
    | none => rw [ha] at h; cases h
    | some wmid =>
      rw [ha] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨ws, wmid, ha⟩
      · exact ih wmid h x hm

private lemma runRange_elim (f : Nat → List Nat → Option (List Nat))
    (i k : Nat) (ws ws' : List Nat) (h : runRange f i k ws = some ws') :
    ∀ x, i ≤ x → x < i + k → ∃ w1 w2, f x w1 = some w2 := by
  induction k generalizing i ws with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [runRange] at h
    cases hi : f i ws with
    | none => rw [hi] at h; cases h
    | some wmid =>
      rw [hi] at h
      intro x h1 h2
      by_cases hxi : x = i
      · subst hxi; exact ⟨ws, wmid, hi⟩
      · exact ih (i + 1) wmid h x (by omega) (by omega)

private lemma purity_of_affImage_13 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13 →
      maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4 →
      (∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0) →
      (∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
        4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card) →
      (49 / 625 : ℝ) ≤ purity φ) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv; let b' := -b * detInv; let c' := -c * detInv; let d' := a * detInv
  let tx' := -(a' * tx + b' * ty); let ty' := -(c' * tx + d' * ty)
  have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      dsimp only [a', b', c', d']; linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  let e := affEquiv a b c d tx ty hdet
  let φ : F2 → ℂ := fun y => ψ (e.symm y)
  have hφ_eq : φ = fun y => ψ (affMap a' b' c' d' tx' ty' y) := rfl
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' tx' ty' hdet'
  have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a' b' c' d' tx' ty' hdet'
  have hφ_supp : (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
      affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) := by
    ext y; simp only [φ, affImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      change ψ (e.symm (e x)) ≠ 0
      rw [e.symm_apply_apply]; exact hx
  have hφ_13 : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13 := by
    rw [hφ_supp, card_affImage a b c d tx ty hdet, h13]
  have hφ_ml4 : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4 := by
    rw [hφ_supp, maxLineF_affImage a b c d tx ty hdet]; exact hml4
  have hφ_diff : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0 :=
    full_diff_comp_aff ψ a' b' c' d' tx' ty' hdet' hDiff
  have hφ_no2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card := by
    intro la lb hab
    rcases normalize_dir la lb hab with ⟨s, hs, hmem⟩
    rcases line_pullback a b c d tx ty hdet (s * la, s * lb) hmem with ⟨d0, hd0, σ, hlc⟩
    have hd0_nz : d0.1 ≠ 0 ∨ d0.2 ≠ 0 := dirListF2_ne_zero d0 hd0
    have h4 := hNo2 d0.1 d0.2 hd0_nz
    have hcard_eq :
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card =
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) d0.1 d0.2 r).card := by
      refine Finset.card_bij (fun r _ => σ (s * r)) (fun r hr => ?_)
        (fun r1 _ r2 _ h => mul_left_cancel₀ hs (σ.injective h))
        (fun r hr => ⟨s⁻¹ * σ.symm r, ?_, by rw [mul_inv_cancel_left₀ hs, σ.apply_symm_apply]⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hlc _ (s * r), ← hφ_supp, lineCount_scale _ s la lb r hs]; exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← lineCount_scale _ s la lb (s⁻¹ * σ.symm r) hs, mul_inv_cancel_left₀ hs,
          hφ_supp, hlc, σ.apply_symm_apply]; exact hr
    omega
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_13 hφ_ml4 hφ_diff hφ_no2

private lemma purity_of_stepGrid (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (needNoPar4 : Bool)
    (hnp : needNoPar4 = true → ∀ d ∈ dirListF2,
      (Finset.univ.filter fun r : ZMod 5 =>
        lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) d.1 d.2 r = 4).card ≤ 1)
    (w1 w2 : List Nat)
    (hstep : stepGrid (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) needNoPar4 w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridMaxLine (gridOfSet S) <= 4 &&
      (!needNoPar4 || gridNoPar4 (gridOfSet S)) &&
      gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨by rw [gridMaxLine_ofSet]; exact hml4, ?_⟩, gridNoTwoEmpty_ofSet S hNo2⟩,
      gridFullDiff_ofSet ψ hDiff⟩
    cases needNoPar4
    · exact Or.inl rfl
    · exact Or.inr (gridNoPar4_ofSet S (hnp rfl))
  unfold stepGrid at hstep
  rw [if_pos hcond] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep
    split_ifs at hstep with hok
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hdet_nat, hoid⟩, hsub_g⟩
      let aN := w / 256 % 5; let bN := w / 256 / 5 % 5
      let cN := w / 256 / 5 / 5 % 5; let dN := w / 256 / 5 / 5 / 5 % 5
      let txN := w / 256 / 5 / 5 / 5 / 5 % 5; let tyN := w / 256 / 5 / 5 / 5 / 5 / 5
      have hdet : (aN : ZMod 5) * (dN : ZMod 5) - (bN : ZMod 5) * (cN : ZMod 5) ≠ 0 :=
        detNat_ne_zero aN bN cN dN hdet_nat
      have hsub := gridAffSubset_spec aN bN cN dN txN tyN S (getOrbGrid (w % 256)) hsub_g
      rcases ok_orbs_all (w % 256) hoid with ⟨ws', hchk⟩
      unfold checkOrb at hchk
      have hpop13 : gridPop (getOrbGrid (w % 256)) = 13 :=
        beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hchk).1
      have hcard_eq : (affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
          (txN : ZMod 5) (tyN : ZMod 5) S).card =
          (setOfGrid (getOrbGrid (w % 256))).card := by
        rw [card_affImage _ _ _ _ _ _ hdet, card_setOfGrid, h13, hpop13]
      have hEq : affImage (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
          (txN : ZMod 5) (tyN : ZMod 5) S = setOfGrid (getOrbGrid (w % 256)) :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      refine purity_of_affImage_13 ψ hψ (aN : ZMod 5) (bN : ZMod 5) (cN : ZMod 5) (dN : ZMod 5)
        (txN : ZMod 5) (tyN : ZMod 5) hdet h13 hml4 hDiff hNo2 ?_
      intro φ hφ hSφ _ _ _ _
      have hGφ : gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0) = getOrbGrid (w % 256) := by
        rw [hSφ, show (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = S from rfl, hEq, gridOfSet_setOfGrid]
      exact purity_of_orb_idx (w % 256) hoid φ hφ hGφ

/-! ### Section 7: Incidence double counting, Cases 1 / 0a / 0b canonicalization, and OMA.solution -/

private lemma noPar4_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2)
    (hnp : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S dir.1 dir.2 r = 4).card ≤ 1) :
    ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 =>
      lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = 4).card ≤ 1 := by
  intro dir hdir
  rcases line_pullback a b c d tx ty hdet dir hdir with ⟨d0, hd0, σ, hlc⟩
  have hcard :
      (Finset.univ.filter fun r : ZMod 5 => lineCount (affImage a b c d tx ty S) dir.1 dir.2 r = 4).card =
      (Finset.univ.filter fun r : ZMod 5 => lineCount S d0.1 d0.2 r = 4).card := by
    refine Finset.card_bij (fun r _ => σ r) (fun r hr => ?_) (fun _ _ _ _ h => σ.injective h)
      (fun r hr => ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [← hlc S r]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; rwa [hlc S (σ.symm r), σ.apply_symm_apply]
  rw [hcard]; exact hnp d0 hd0

private lemma rowPop_triples5Rows : ∀ r : Row5, rowPop r = 3 → r ∈ triples5Rows := by decide
private lemma zmod5_triple_trans : ∀ (r : Row5), rowPop r = 3 →
    ∃ c : ZMod 5, rowRot r c.val = row012 ∨ rowRot r c.val = row013 := by decide

private def setBaseC1 : Finset F2 :=
  Finset.univ.filter fun x : F2 => (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ≠ 4

private lemma gridOfSet_setBaseC1 : gridOfSet setBaseC1 = baseC1 := by
  simp [gridOfSet, rowOfSet, setBaseC1, baseC1, row0123, rowEmpty, pair]; decide
private lemma card_setBaseC1 : setBaseC1.card = 8 := by decide

private lemma disp_C1 (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h13f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1)
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))
      (gridRef3 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  have hBsub : ∀ x ∈ setBaseC1, x 0 = 0 ∨ x 0 = 1 := fun x hx => (Finset.mem_filter.mp hx).2.1
  rcases gridOfSet_eq_base_plus_rest Sf setBaseC1 hBsub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseC1, h13f] at hlen
  have hlen5 : rest.length = 5 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen5
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
    have hd' := hbd d (by simp); have he := hbd e (by simp)
    simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseC1] at hgrid
    have hrun : ∀ aLo aLen ws, checkC1Range aLo aLen ws = true → aLo ≤ a → a < aLo + aLen →
        ∃ w1 w2, stepGrid (gridOfSet Sf) false w1 = some w2 := by
      intro aLo aLen ws hchk ha1 ha2
      unfold checkC1Range at hchk
      rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
      rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
      rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
      rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
      rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
      rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
      rw [← hgrid] at he_ok
      have hcond : (rowPop (gridOfSet Sf).2.2.2.2 <= rowPop (gridOfSet Sf).2.2.1 &&
          gridLe (gridOfSet Sf) (gridRef3 (gridOfSet Sf))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h42, hle_ref⟩
      rw [if_pos hcond] at he_ok
      exact ⟨we1, we2, he_ok⟩
    have hex : ∃ w1 w2, stepGrid (gridOfSet Sf) false w1 = some w2 := by
      by_cases ha10 : a = 10
      · exact hrun 10 1 witsC1_10 ok_C1_10 (by omega) (by omega)
      by_cases ha11 : a = 11
      · exact hrun 11 1 witsC1_11 ok_C1_11 (by omega) (by omega)
      by_cases ha12 : a = 12
      · exact hrun 12 1 witsC1_12 ok_C1_12 (by omega) (by omega)
      · exact hrun 13 12 witsC1_13 ok_C1_13 (by omega) (by omega)
    rcases hex with ⟨w1, w2, hst⟩
    exact purity_of_stepGrid φ hφ h13f hml4f hDf hN2f false (by intro h; cases h) w1 w2 hst
  · omega

private lemma disp_C1_preRef (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h13f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13)
    (hml4f : maxLineF (Finset.univ.filter fun x : F2 => φ x ≠ 0) ≤ 4)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseC1))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.2.2 ≤
           rowPop (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0)).2.2.1) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  rcases gridLe_total (gridOfSet Sf) (gridRef3 (gridOfSet Sf)) with hle | hge
  · exact disp_C1 φ hφ h13f hml4f hDf hN2f hmatch h42 hle
  · refine purity_of_affImage_13 φ hφ 1 0 0 4 0 3 zmod5_det_ref h13f hml4f hDf hN2f ?_
    intro ψ' hψ' hS' h13' hml4' hD' hN2'
    refine disp_C1 ψ' hψ' h13' hml4' hD' hN2' ?_ ?_ ?_
    · intro x hx01
      rw [hS', mem_affImage_ref3, hmatch (pair (x 0) (4 * x 1 + 3)) (by simpa [pair] using hx01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, zmod5_ref3_ne4]
    · rw [hS', ← gridRef3_ofSet]
      have hpr : ∀ r : Row5, rowPop (rowRef3 r) = rowPop r := by decide
      simpa only [gridRef3, hpr] using h42
    · rw [hS', ← gridRef3_ofSet, gridRef3_invol]; exact hge

private lemma purity_of_H1_case1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (hpar4 : 2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
      lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 4).card) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  let R4 := Finset.univ.filter fun r : ZMod 5 => lineCount S0 d.1 d.2 r = 4
  have hR4 : 2 ≤ R4.card := hpar4
  rcases Finset.card_pos.mp (by omega : 0 < R4.card) with ⟨r1, hr1⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1]; omega :
      0 < (R4.erase r1).card) with ⟨r2, hr2⟩
  rcases Finset.mem_erase.mp hr2 with ⟨hr21, hr2'⟩
  have hlc1 : lineCount S0 d.1 d.2 r1 = 4 := (Finset.mem_filter.mp hr1).2
  have hlc2 : lineCount S0 d.1 d.2 r2 = 4 := (Finset.mem_filter.mp hr2').2
  rcases exists_line_basis d.1 d.2 (dirListF2_ne_zero d hd) with ⟨lc, ld, hdet0⟩
  let s := (r2 - r1)⁻¹
  have hs : s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr21)
  have hdet1 : (s * d.1) * ld - (s * d.2) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * d.1) * ld - (s * d.2) * lc = s * (d.1 * ld - d.2 * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_13 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r1) 0 hdet1 h13 hml4 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h13_1 hml4_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r1)) = lineCount S0 d.1 d.2 r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 d.1 d.2 lc ld r1 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 4 := by
    have := hrow_map r1; rw [sub_self, mul_zero] at this; exact this.trans hlc1
  have h1_c1 : lineCount S1 1 0 1 = 4 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r2; rw [inv_mul_cancel₀ (sub_ne_zero.mpr hr21)] at this; exact this.trans hlc2
  have hex_miss : ∀ i : ZMod 5, lineCount S1 1 0 i = 4 →
      ∃ m : ZMod 5, ∀ y : ZMod 5, pair i y ∈ S1 ↔ y ≠ m := by
    intro i hi4
    let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S1
    have hY4 : Y.card = 4 := by
      rw [lineCount_row] at hi4; unfold rowPop rowOfSet at hi4
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S1)]; exact hi4
    have hcomp : (Finset.univ \ Y).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    rcases Finset.card_eq_one.mp hcomp with ⟨m, hm⟩
    refine ⟨m, fun y => ?_⟩
    have hy_in : y ∈ Finset.univ \ Y ↔ y = m := by rw [hm, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
    constructor
    · intro h heq; exact (hy_in.mpr heq) h
    · intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
  rcases hex_miss 0 h1_c0 with ⟨m0, hm0⟩
  rcases hex_miss 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * (m0 - m1) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_13 ψ1 hψ1 1 0 (m0 - m1) 1 0 (4 - m0) hdet2 h13_1 hml4_1 hDiff1 hNo2_1 ?_
  intro ψ2 hψ2 hS2_eq h13_2 hml4_2 hDiff2 hNo2_2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S2 ↔ x ∈ setBaseC1) := by
    intro x hx01; dsimp only [S2]; rw [hS2_eq]
    have haff_mem : x ∈ affImage 1 0 (m0 - m1) 1 0 (4 - m0) S1 ↔
        pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)) ∈ S1 := by
      simp only [affImage, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        have h0 : y 0 = x 0 := by
          have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
        have h1 : y 1 = x 1 - (m0 - m1) * x 0 - (4 - m0) := by
          have := congrFun heq 1; change (m0 - m1) * y 0 + 1 * y 1 + (4 - m0) = x 1 at this
          rw [h0] at this; linear_combination this
        rwa [← h1, ← h0, pair_eta]
      · intro hm
        refine ⟨pair (x 0) (x 1 - (m0 - m1) * x 0 - (4 - m0)), hm, ?_⟩
        funext i; fin_cases i
        · change 1 * x 0 + 0 * _ + 0 = x 0; ring
        · change (m0 - m1) * x 0 + 1 * (x 1 - (m0 - m1) * x 0 - (4 - m0)) + (4 - m0) = x 1; ring
    rw [haff_mem]
    simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and, hx01, true_and]
    rcases hx01 with h0 | h1
    · rw [h0, hm0]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    · rw [h1, hm1]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
  by_cases h42 : rowPop (gridOfSet S2).2.2.2.2 ≤ rowPop (gridOfSet S2).2.2.1
  · exact disp_C1_preRef ψ2 hψ2 h13_2 hml4_2 hDiff2 hNo2_2 hmatch2 h42
  · refine purity_of_affImage_13 ψ2 hψ2 4 0 0 1 1 0 zmod5_det_swap h13_2 hml4_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h13_3 hml4_3 hDiff3 hNo2_3
    refine disp_C1_preRef ψ3 hψ3 h13_3 hml4_3 hDiff3 hNo2_3 ?_ ?_
    · intro x hx01
      rw [hS3_eq, mem_affImage_swap01]
      have h01 : 4 * x 0 + 1 = 0 ∨ 4 * x 0 + 1 = 1 := zmod5_swap_01 (x 0) hx01
      rw [hmatch2 (pair (4 * x 0 + 1) (x 1)) (by simpa [pair] using h01)]
      simp only [setBaseC1, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, hx01, h01]
    · have hr4 : rowOfSet (affImage 4 0 0 1 1 0 S2) 4 = rowOfSet S2 2 := by
        have hmem : ∀ y : ZMod 5, pair 4 y ∈ affImage 4 0 0 1 1 0 S2 ↔ pair 2 y ∈ S2 := fun y => by
          rw [mem_affImage_swap01]; simp [pair_zero_apply, pair_one_apply, zmod5_swap_4]
        simp only [rowOfSet, hmem]
      have hr2 : rowOfSet (affImage 4 0 0 1 1 0 S2) 2 = rowOfSet S2 4 := by
        have hmem : ∀ y : ZMod 5, pair 2 y ∈ affImage 4 0 0 1 1 0 S2 ↔ pair 4 y ∈ S2 := fun y => by
          rw [mem_affImage_swap01]; simp [pair_zero_apply, pair_one_apply, zmod5_swap_2]
        simp only [rowOfSet, hmem]
      rw [hS3_eq]
      change rowPop (rowOfSet (affImage 4 0 0 1 1 0 S2) 4) ≤
        rowPop (rowOfSet (affImage 4 0 0 1 1 0 S2) 2)
      rw [hr4, hr2]
      change rowPop (gridOfSet S2).2.2.1 ≤ rowPop (gridOfSet S2).2.2.2.2; omega

/-! ### Incidence double counting for Case 0 (maxLine <= 4, no two parallel 4-lines) -/

private lemma unique_dir_through_pair (x y : F2) (hxy : x ≠ y) :
    ∃! d : ZMod 5 × ZMod 5, d ∈ dirListF2 ∧ d.1 * x 0 + d.2 * x 1 = d.1 * y 0 + d.2 * y 1 := by
  have hdec : ∀ a b c d : ZMod 5, pair a b ≠ pair c d →
      ∃! dir : ZMod 5 × ZMod 5, dir ∈ dirListF2 ∧
        dir.1 * a + dir.2 * b = dir.1 * c + dir.2 * d := by decide
  have := hdec (x 0) (x 1) (y 0) (y 1) (by rwa [pair_eta, pair_eta])
  exact this

private lemma sum_lineCount_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) :
    ∑ r : ZMod 5, lineCount S d.1 d.2 r = S.card := by
  unfold lineCount
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨d.1 * x 0 + d.2 * x 1, hx, rfl⟩⟩
  · intro r1 _ r2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma card_distinct_pairs (A : Finset F2) :
    ((A ×ˢ A).filter fun p : F2 × F2 => p.1 ≠ p.2).card = A.card * (A.card - 1) := by
  have heq : ((A ×ˢ A).filter fun p : F2 × F2 => p.1 ≠ p.2) =
      A.biUnion (fun x => (A.erase x).image (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hne⟩; exact ⟨x, hx, y, ⟨Ne.symm hne, hy⟩, rfl, rfl⟩
    · rintro ⟨a, ha, b, ⟨hba, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, Ne.symm hba⟩
  rw [heq, Finset.card_biUnion]
  · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hsum : ∑ x ∈ A, (A.erase x).card = ∑ _x ∈ A, (A.card - 1) :=
      Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx
    rw [hsum, Finset.sum_const, smul_eq_mul]
  · intro x _ y _ hxy
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
    exact hxy (Prod.mk.inj he).1.symm

private lemma sum_all_lineCount_pairs (S : Finset F2) :
    ∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5, lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) =
      S.card * (S.card - 1) := by
  let P : Finset (F2 × F2) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  have hP_card : P.card = S.card * (S.card - 1) := card_distinct_pairs S
  have hline_pairs : ∀ d : ZMod 5 × ZMod 5, ∀ r : ZMod 5,
      lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) =
      (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r ∧ d.1 * p.2 0 + d.2 * p.2 1 = r).card := by
    intro d r
    let L := S.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r
    have hfilt : (P.filter fun p => d.1 * p.1 0 + d.2 * p.1 1 = r ∧ d.1 * p.2 0 + d.2 * p.2 1 = r) =
        (L ×ˢ L).filter fun p => p.1 ≠ p.2 := by
      ext ⟨x, y⟩; simp only [P, L, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hfilt, card_distinct_pairs L]; rfl
  simp_rw [hline_pairs]
  rw [← hP_card, ← Finset.sum_product']
  rw [← Finset.card_biUnion]
  · congr 1; ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset, Finset.mem_univ,
      and_true, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _⟩; exact hp
    · intro hp
      rcases unique_dir_through_pair x y (Finset.mem_filter.mp hp).2 with ⟨d, ⟨hd, heq⟩, _⟩
      exact ⟨(d, d.1 * x 0 + d.2 * x 1), hd, hp, rfl, heq.symm⟩
  · rintro ⟨d1, r1⟩ h1 ⟨d2, r2⟩ h2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨x, y⟩ hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset, Finset.mem_univ, and_true] at h1 h2
    have hxy : x ≠ y := (Finset.mem_filter.mp hp1.1).2
    rcases unique_dir_through_pair x y hxy with ⟨d0, _, huniq⟩
    have hd1 : d1 = d0 := huniq d1 ⟨h1, hp1.2.1.trans hp1.2.2.symm⟩
    have hd2 : d2 = d0 := huniq d2 ⟨h2, hp2.2.1.trans hp2.2.2.symm⟩
    have hdeq : d1 = d2 := hd1.trans hd2.symm
    subst hdeq
    have hreq : r1 = r2 := hp1.2.1.symm.trans hp2.2.1
    exact hne (Prod.ext rfl hreq)

private lemma dir_score_neg_unless :
    ∀ c0 c1 c2 c3 c4 : Fin 5,
      c0.val + c1.val + c2.val + c3.val + c4.val = 13 →
      (if c0.val > 0 then 1 else 0) + (if c1.val > 0 then 1 else 0) +
        (if c2.val > 0 then 1 else 0) + (if c3.val > 0 then 1 else 0) +
        (if c4.val > 0 then 1 else 0) ≥ 4 →
      (if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
        (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
        (if c4.val = 4 then 1 else 0) ≤ 1 →
      ((c0.val : Int) * (c0.val - 1) - 2 * c0.val) +
      ((c1.val : Int) * (c1.val - 1) - 2 * c1.val) +
      ((c2.val : Int) * (c2.val - 1) - 2 * c2.val) +
      ((c3.val : Int) * (c3.val - 1) - 2 * c3.val) +
      ((c4.val : Int) * (c4.val - 1) - 2 * c4.val) ≥ 0 →
      (((if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
        (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
        (if c4.val = 4 then 1 else 0) = 1) ∧
       ((if c0.val = 0 then 1 else 0) + (if c1.val = 0 then 1 else 0) +
        (if c2.val = 0 then 1 else 0) + (if c3.val = 0 then 1 else 0) +
        (if c4.val = 0 then 1 else 0) = 1) ∧
       ((if c0.val = 3 then 1 else 0) + (if c1.val = 3 then 1 else 0) +
        (if c2.val = 3 then 1 else 0) + (if c3.val = 3 then 1 else 0) +
        (if c4.val = 3 then 1 else 0) = 3)) ∨
      (((if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
        (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
        (if c4.val = 4 then 1 else 0) = 1) ∧
       ((if c0.val = 1 then 1 else 0) + (if c1.val = 1 then 1 else 0) +
        (if c2.val = 1 then 1 else 0) + (if c3.val = 1 then 1 else 0) +
        (if c4.val = 1 then 1 else 0) = 1) ∧
       ((if c0.val = 2 then 1 else 0) + (if c1.val = 2 then 1 else 0) +
        (if c2.val = 2 then 1 else 0) + (if c3.val = 2 then 1 else 0) +
        (if c4.val = 2 then 1 else 0) = 1) ∧
       ((if c0.val = 3 then 1 else 0) + (if c1.val = 3 then 1 else 0) +
        (if c2.val = 3 then 1 else 0) + (if c3.val = 3 then 1 else 0) +
        (if c4.val = 3 then 1 else 0) = 2)) := by decide

private lemma exists_dir_0a_or_0b (S : Finset F2) (h13 : S.card = 13)
    (hml4 : maxLineF S ≤ 4)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S la lb r).card)
    (hnp : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ 1) :
    ∃ d ∈ dirListF2,
      (∃ r4 r0 : ZMod 5, r4 ≠ r0 ∧ lineCount S d.1 d.2 r4 = 4 ∧ lineCount S d.1 d.2 r0 = 0 ∧
        ∀ r : ZMod 5, r ≠ r4 → r ≠ r0 → lineCount S d.1 d.2 r = 3) ∨
      (∃ r4 r1 r2 : ZMod 5, r4 ≠ r1 ∧ r4 ≠ r2 ∧ r1 ≠ r2 ∧
        lineCount S d.1 d.2 r4 = 4 ∧ lineCount S d.1 d.2 r1 = 1 ∧ lineCount S d.1 d.2 r2 = 2 ∧
        ∀ r : ZMod 5, r ≠ r4 → r ≠ r1 → r ≠ r2 → lineCount S d.1 d.2 r = 3) := by
  let score : (ZMod 5 × ZMod 5) → Int := fun d =>
    ∑ r : ZMod 5, ((lineCount S d.1 d.2 r : Int) * ((lineCount S d.1 d.2 r : Int) - 1) -
      2 * (lineCount S d.1 d.2 r : Int))
  have hsum_zero : ∑ d ∈ dirListF2.toFinset, score d = 0 := by
    have h1 := sum_all_lineCount_pairs S
    rw [h13] at h1
    have h2 : ∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5, lineCount S d.1 d.2 r = 78 := by
      have hcard6 : dirListF2.toFinset.card = 6 := by decide
      simp_rw [sum_lineCount_dir, h13, Finset.sum_const, hcard6]; decide
    have h1i : (∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5,
        ((lineCount S d.1 d.2 r : Int) * ((lineCount S d.1 d.2 r : Int) - 1))) = 156 := by
      have hcast : ∀ (d : ZMod 5 × ZMod 5) (r : ZMod 5), ((lineCount S d.1 d.2 r * (lineCount S d.1 d.2 r - 1) : Nat) : Int) =
          (lineCount S d.1 d.2 r : Int) * ((lineCount S d.1 d.2 r : Int) - 1) := by
        intro d r; cases h : lineCount S d.1 d.2 r with
        | zero => simp
        | succ n => push_cast; ring
      have := congrArg (Nat.cast (R := Int)) h1
      simp only [Nat.cast_sum, hcast] at this
      exact this
    have h2i : (∑ d ∈ dirListF2.toFinset, ∑ r : ZMod 5, (lineCount S d.1 d.2 r : Int)) = 78 := by
      have := congrArg (Nat.cast (R := Int)) h2; simpa using this
    dsimp only [score]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1i, h2i]; norm_num
  have hex_ge0 : ∃ d ∈ dirListF2.toFinset, 0 ≤ score d := by
    by_contra hall
    push Not at hall
    have hne : dirListF2.toFinset.Nonempty := ⟨(1, 0), by decide⟩
    have hlt : ∑ d ∈ dirListF2.toFinset, score d < 0 := Finset.sum_neg hall hne
    omega
  rcases hex_ge0 with ⟨d, hd_fs, hge0⟩
  have hd : d ∈ dirListF2 := List.mem_toFinset.mp hd_fs
  have hle4 : ∀ r : ZMod 5, lineCount S d.1 d.2 r < 5 := fun r => by
    have := lineCount_le_maxLineF S d.1 d.2 (dirListF2_ne_zero d hd) r; omega
  let c0 : Fin 5 := ⟨lineCount S d.1 d.2 0, hle4 0⟩
  let c1 : Fin 5 := ⟨lineCount S d.1 d.2 1, hle4 1⟩
  let c2 : Fin 5 := ⟨lineCount S d.1 d.2 2, hle4 2⟩
  let c3 : Fin 5 := ⟨lineCount S d.1 d.2 3, hle4 3⟩
  let c4 : Fin 5 := ⟨lineCount S d.1 d.2 4, hle4 4⟩
  have hsum13 : c0.val + c1.val + c2.val + c3.val + c4.val = 13 := by
    have := sum_lineCount_dir S d; rw [sum_zmod5_eq, h13] at this; exact this
  have hpop5_ite : ∀ a b c d e : Bool, pop5 a b c d e =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
      (if d then 1 else 0) + (if e then 1 else 0) := by decide
  have hnz4 : (if c0.val > 0 then 1 else 0) + (if c1.val > 0 then 1 else 0) +
      (if c2.val > 0 then 1 else 0) + (if c3.val > 0 then 1 else 0) +
      (if c4.val > 0 then 1 else 0) ≥ 4 := by
    have := hNo2 d.1 d.2 (dirListF2_ne_zero d hd)
    rw [sum_zmod5_ite (fun r : ZMod 5 => 0 < lineCount S d.1 d.2 r), hpop5_ite] at this
    simpa only [decide_eq_true_eq, c0, c1, c2, c3, c4] using this
  have hcnt_eq : ∀ k : Nat,
      (if c0.val = k then 1 else 0) + (if c1.val = k then 1 else 0) +
      (if c2.val = k then 1 else 0) + (if c3.val = k then 1 else 0) +
      (if c4.val = k then 1 else 0) =
      (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = k).card := fun k => by
    rw [sum_zmod5_ite (fun r : ZMod 5 => lineCount S d.1 d.2 r = k), hpop5_ite]
    simp only [decide_eq_true_eq, c0, c1, c2, c3, c4]
  have h4le1 : (if c0.val = 4 then 1 else 0) + (if c1.val = 4 then 1 else 0) +
      (if c2.val = 4 then 1 else 0) + (if c3.val = 4 then 1 else 0) +
      (if c4.val = 4 then 1 else 0) ≤ 1 := by
    rw [hcnt_eq 4]; exact hnp d hd
  have hsc_eq : score d =
      ((c0.val : Int) * (c0.val - 1) - 2 * c0.val) +
      ((c1.val : Int) * (c1.val - 1) - 2 * c1.val) +
      ((c2.val : Int) * (c2.val - 1) - 2 * c2.val) +
      ((c3.val : Int) * (c3.val - 1) - 2 * c3.val) +
      ((c4.val : Int) * (c4.val - 1) - 2 * c4.val) := by
    dsimp only [score, c0, c1, c2, c3, c4]
    have hsum_i : ∀ (f : ZMod 5 → Int), ∑ r : ZMod 5, f r = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
      have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [hsum_i]
  rw [hsc_eq] at hge0
  have hcases := dir_score_neg_unless c0 c1 c2 c3 c4 hsum13 hnz4 h4le1 hge0
  refine ⟨d, hd, ?_⟩
  rcases hcases with ⟨hc4, hc0, hc3⟩ | ⟨hc4, hc1, hc2, hc3⟩
  · left
    rw [hcnt_eq 4] at hc4; rw [hcnt_eq 0] at hc0; rw [hcnt_eq 3] at hc3
    rcases Finset.card_eq_one.mp hc4 with ⟨r4, hr4⟩
    rcases Finset.card_eq_one.mp hc0 with ⟨r0, hr0⟩
    have hlc4 : lineCount S d.1 d.2 r4 = 4 :=
      (Finset.mem_filter.mp (show r4 ∈ Finset.univ.filter (fun r : ZMod 5 => lineCount S d.1 d.2 r = 4) by rw [hr4]; exact Finset.mem_singleton_self r4)).2
    have hlc0 : lineCount S d.1 d.2 r0 = 0 :=
      (Finset.mem_filter.mp (show r0 ∈ Finset.univ.filter (fun r : ZMod 5 => lineCount S d.1 d.2 r = 0) by rw [hr0]; exact Finset.mem_singleton_self r0)).2
    have hne : r4 ≠ r0 := fun h => by subst h; omega
    refine ⟨r4, r0, hne, hlc4, hlc0, fun r hr4' hr0' => ?_⟩
    have hsub3 : (Finset.univ.filter fun x : ZMod 5 => lineCount S d.1 d.2 x = 3) ⊆
        (Finset.univ.erase r4).erase r0 := by
      intro x hx; have hx3 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩⟩
    have hcard_er : ((Finset.univ.erase r4).erase r0).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hmem : r ∈ (Finset.univ.erase r4).erase r0 :=
      Finset.mem_erase.mpr ⟨hr0', Finset.mem_erase.mpr ⟨hr4', Finset.mem_univ _⟩⟩
    rw [← heq3] at hmem; exact (Finset.mem_filter.mp hmem).2
  · right
    rw [hcnt_eq 4] at hc4; rw [hcnt_eq 1] at hc1; rw [hcnt_eq 2] at hc2; rw [hcnt_eq 3] at hc3
    rcases Finset.card_eq_one.mp hc4 with ⟨r4, hr4⟩
    rcases Finset.card_eq_one.mp hc1 with ⟨r1, hr1⟩
    rcases Finset.card_eq_one.mp hc2 with ⟨r2, hr2⟩
    have hlc4 : lineCount S d.1 d.2 r4 = 4 :=
      (Finset.mem_filter.mp (show r4 ∈ Finset.univ.filter (fun r : ZMod 5 => lineCount S d.1 d.2 r = 4) by rw [hr4]; exact Finset.mem_singleton_self r4)).2
    have hlc1 : lineCount S d.1 d.2 r1 = 1 :=
      (Finset.mem_filter.mp (show r1 ∈ Finset.univ.filter (fun r : ZMod 5 => lineCount S d.1 d.2 r = 1) by rw [hr1]; exact Finset.mem_singleton_self r1)).2
    have hlc2 : lineCount S d.1 d.2 r2 = 2 :=
      (Finset.mem_filter.mp (show r2 ∈ Finset.univ.filter (fun r : ZMod 5 => lineCount S d.1 d.2 r = 2) by rw [hr2]; exact Finset.mem_singleton_self r2)).2
    have h41 : r4 ≠ r1 := fun h => by subst h; omega
    have h42 : r4 ≠ r2 := fun h => by subst h; omega
    have h12 : r1 ≠ r2 := fun h => by subst h; omega
    refine ⟨r4, r1, r2, h41, h42, h12, hlc4, hlc1, hlc2, fun r hr4' hr1' hr2' => ?_⟩
    have hsub3 : (Finset.univ.filter fun x : ZMod 5 => lineCount S d.1 d.2 x = 3) ⊆
        ((Finset.univ.erase r4).erase r1).erase r2 := by
      intro x hx; have hx3 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
        Finset.mem_erase.mpr ⟨fun h => by subst h; omega,
          Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩⟩⟩
    have hcard_er : (((Finset.univ.erase r4).erase r1).erase r2).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_erase.mpr ⟨Ne.symm h42, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h41, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    have heq3 := Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hmem : r ∈ ((Finset.univ.erase r4).erase r1).erase r2 :=
      Finset.mem_erase.mpr ⟨hr2', Finset.mem_erase.mpr ⟨hr1', Finset.mem_erase.mpr ⟨hr4', Finset.mem_univ _⟩⟩⟩
    rw [← heq3] at hmem; exact (Finset.mem_filter.mp hmem).2

private lemma purity_of_H1_case0a (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hnp : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 =>
      lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) dir.1 dir.2 r = 4).card ≤ 1)
    (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (r4 r0 : ZMod 5) (hr40 : r4 ≠ r0)
    (hlc4 : lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r4 = 4)
    (hlc0 : lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r0 = 0)
    (hlc3 : ∀ r : ZMod 5, r ≠ r4 → r ≠ r0 → lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 3) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases exists_line_basis d.1 d.2 (dirListF2_ne_zero d hd) with ⟨lc, ld, hdet0⟩
  let s : ZMod 5 := 4 * (r0 - r4)⁻¹
  have hs : s ≠ 0 := by
    have h4nz : (4 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact mul_ne_zero h4nz (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hr40)))
  have hdet1 : (s * d.1) * ld - (s * d.2) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * d.1) * ld - (s * d.2) * lc = s * (d.1 * ld - d.2 * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_13 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r4) 0 hdet1 h13 hml4 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h13_1 hml4_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hnp1 : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S1 dir.1 dir.2 r = 4).card ≤ 1 := by
    simpa only [S1, hS1_eq] using noPar4_affImage (s * d.1) (s * d.2) lc ld (-s * r4) 0 hdet1 S0 hnp
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r4)) = lineCount S0 d.1 d.2 r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 d.1 d.2 lc ld r4 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 4 := by
    have := hrow_map r4; rw [sub_self, mul_zero] at this; exact this.trans hlc4
  have h1_c4 : lineCount S1 1 0 4 = 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r0
    have hsr : s * (r0 - r4) = 4 := by
      dsimp only [s]; rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hr40)), mul_one]
    rw [hsr] at this; exact this.trans hlc0
  have h1_c123 : ∀ i : ZMod 5, i ≠ 0 → i ≠ 4 → lineCount S1 1 0 i = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro i hi0 hi4
    let r := s⁻¹ * i + r4
    have hsr : s * (r - r4) = i := by dsimp only [r]; rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]
    have hr4 : r ≠ r4 := fun h => hi0 (by rw [← hsr, h, sub_self, mul_zero])
    have hr0 : r ≠ r0 := fun h => hi4 (by
      rw [← hsr, h]; dsimp only [s]; rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hr40)), mul_one])
    rw [← hsr, hrow_map r]; exact hlc3 r hr4 hr0
  -- Find missing element m0 in Row 0!
  have hex_m0 : ∃ m0 : ZMod 5, ∀ y : ZMod 5, pair 0 y ∈ S1 ↔ y ≠ m0 := by
    let Y := Finset.univ.filter fun y : ZMod 5 => pair 0 y ∈ S1
    have hY4 : Y.card = 4 := by
      rw [lineCount_row] at h1_c0; unfold rowPop rowOfSet at h1_c0
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair 0 y ∈ S1)]; exact h1_c0
    have hcomp : (Finset.univ \ Y).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    rcases Finset.card_eq_one.mp hcomp with ⟨m0, hm0⟩
    refine ⟨m0, fun y => ?_⟩
    have hy_in : y ∈ Finset.univ \ Y ↔ y = m0 := by rw [hm0, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
    constructor
    · intro h heq; exact (hy_in.mpr heq) h
    · intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
  rcases hex_m0 with ⟨m0, hm0⟩
  -- Shift y by +(4 - m0) so Row 0 = {0,1,2,3}, AND shear y -> y - sh*x (fixing Row 0!) so Row 1 becomes row012 or row013!
  have h1_c1 : rowPop (rowOfSet S1 1) = 3 := by rw [← lineCount_row]; exact h1_c123 1 (by decide) (by decide)
  -- First shift y by (4 - m0)
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  refine purity_of_affImage_13 ψ1 hψ1 1 0 0 1 0 (4 - m0) hdet2 h13_1 hml4_1 hDiff1 hNo2_1 ?_
  intro ψ2 hψ2 hS2_eq h13_2 hml4_2 hDiff2 hNo2_2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hnp2 : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S2 dir.1 dir.2 r = 4).card ≤ 1 := by
    simpa only [S2, hS2_eq] using noPar4_affImage 1 0 0 1 0 (4 - m0) hdet2 S1 hnp1
  have hrow_pres2 : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 r := fun r => by
    dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_shearY S1 0 1 (4 - m0) (by decide) r
  have h2_c1 : rowPop (rowOfSet S2 1) = 3 := by
    rw [← lineCount_row, hrow_pres2]; exact h1_c123 1 (by decide) (by decide)
  rcases zmod5_triple_trans (rowOfSet S2 1) h2_c1 with ⟨sh, hsh⟩
  -- Apply shear (x, y) -> (x, y - sh * x) = affMap 1 0 (-sh) 1 0 0!
  have hdet3 : (1 : ZMod 5) * 1 - 0 * (-sh) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_13 ψ2 hψ2 1 0 (-sh) 1 0 0 hdet3 h13_2 hml4_2 hDiff2 hNo2_2 ?_
  intro ψ3 hψ3 hS3_eq h13_3 hml4_3 hDiff3 hNo2_3
  let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
  have hnp3 : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S3 dir.1 dir.2 r = 4).card ≤ 1 := by
    simpa only [S3, hS3_eq] using noPar4_affImage 1 0 (-sh) 1 0 0 hdet3 S2 hnp2
  have hrow_pres3 : ∀ r : ZMod 5, lineCount S3 1 0 r = lineCount S1 1 0 r := fun r => by
    dsimp only [S3]; rw [hS3_eq, lineCount_affImage_shearY S2 (-sh) 1 0 (by decide) r, hrow_pres2]
  have h3_r0 : rowOfSet S3 0 = row0123 := by
    have hmem : ∀ y : ZMod 5, pair 0 y ∈ S3 ↔ y ≠ 4 := fun y => by
      dsimp only [S3]; rw [hS3_eq]
      have h1' : pair 0 y ∈ affImage 1 0 (-sh) 1 0 0 S2 ↔ pair 0 y ∈ S2 := by
        simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = 0 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 0 at this; linear_combination this
          have hz1 : z 1 = y := by have := congrFun heq 1; change (-sh) * z 0 + 1 * z 1 + 0 = y at this; rw [hz0] at this; linear_combination this
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair 0 y, hz, ?_⟩; funext i; fin_cases i <;> simp [affMap, pair]
      rw [h1']; dsimp only [S2]; rw [hS2_eq]
      have h2' : pair 0 y ∈ affImage 1 0 0 1 0 (4 - m0) S1 ↔ pair 0 (y - (4 - m0)) ∈ S1 := by
        simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = 0 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 0 at this; linear_combination this
          have hz1 : z 1 = y - (4 - m0) := by have := congrFun heq 1; change 0 * z 0 + 1 * z 1 + (4 - m0) = y at this; linear_combination this
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair 0 (y - (4 - m0)), hz, ?_⟩; funext i; fin_cases i <;> simp [affMap, pair]
      rw [h2', hm0]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    simp [rowOfSet, row0123, hmem]; decide
  have h3_r1 : rowOfSet S3 1 = rowRot (rowOfSet S2 1) sh.val := by
    rw [rowRot_ofSet S2 1 sh.val (ZMod.val_lt sh), ZMod.natCast_zmod_val]
    have hmem : ∀ y : ZMod 5, pair 1 y ∈ S3 ↔ pair 1 (y + sh) ∈ S2 := fun y => by
      dsimp only [S3]; rw [hS3_eq]; simp only [affImage, Finset.mem_image]
      constructor
      · rintro ⟨z, hz, heq⟩
        have hz0 : z 0 = 1 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 1 at this; linear_combination this
        have hz1 : z 1 = y + sh := by have := congrFun heq 1; change (-sh) * z 0 + 1 * z 1 + 0 = y at this; rw [hz0] at this; linear_combination this
        rwa [← hz0, ← hz1, pair_eta]
      · intro hz; refine ⟨pair 1 (y + sh), hz, ?_⟩; funext i; fin_cases i <;> simp [affMap, pair]
    simp only [rowOfSet, hmem]
  have h3_r1_mem : rowOfSet S3 1 ∈ [row012, row013] := by rw [h3_r1]; simp [hsh]
  have h3_r2_mem : rowOfSet S3 2 ∈ triples5Rows :=
    rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres3]; exact h1_c123 2 (by decide) (by decide))
  have h3_r3_mem : rowOfSet S3 3 ∈ triples5Rows :=
    rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres3]; exact h1_c123 3 (by decide) (by decide))
  have h3_r4 : rowOfSet S3 4 = rowEmpty := by
    have h0 : rowPop (rowOfSet S3 4) = 0 := by rw [← lineCount_row, hrow_pres3]; exact h1_c4
    have huniq : ∀ r : Row5, rowPop r = 0 → r = rowEmpty := by decide
    exact huniq _ h0
  have hG3 : gridOfSet S3 = (row0123, rowOfSet S3 1, rowOfSet S3 2, rowOfSet S3 3, rowEmpty) := by
    unfold gridOfSet; rw [h3_r0, h3_r4]
  have hok : ∃ w1 w2, stepGrid (gridOfSet S3) true w1 = some w2 := by
    have hok_c := ok_C0a
    unfold checkC0a at hok_c
    rcases Option.isSome_iff_exists.mp hok_c with ⟨ws', hsome⟩
    rcases runList_elim _ _ _ ws' hsome (rowOfSet S3 1) h3_r1_mem with ⟨w1a, w2a, h1a⟩
    rcases runList_elim _ _ w1a w2a h1a (rowOfSet S3 2) h3_r2_mem with ⟨w1b, w2b, h1b⟩
    rcases runList_elim _ _ w1b w2b h1b (rowOfSet S3 3) h3_r3_mem with ⟨w1c, w2c, h1c⟩
    rw [← hG3] at h1c; exact ⟨w1c, w2c, h1c⟩
  rcases hok with ⟨w1, w2, hst⟩
  exact purity_of_stepGrid ψ3 hψ3 h13_3 hml4_3 hDiff3 hNo2_3 true (fun _ => hnp3) w1 w2 hst

private lemma purity_of_H1_case0b (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hnp : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 =>
      lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) dir.1 dir.2 r = 4).card ≤ 1)
    (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (r4 r1 r2 : ZMod 5) (h41 : r4 ≠ r1) (h42 : r4 ≠ r2) (h12 : r1 ≠ r2)
    (hlc4 : lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r4 = 4)
    (hlc1 : lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r1 = 1)
    (hlc2 : lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r2 = 2)
    (hlc3 : ∀ r : ZMod 5, r ≠ r4 → r ≠ r1 → r ≠ r2 → lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 3) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases exists_line_basis d.1 d.2 (dirListF2_ne_zero d hd) with ⟨lc, ld, hdet0⟩
  let s : ZMod 5 := (r1 - r4)⁻¹
  have hs : s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm h41))
  have hdet1 : (s * d.1) * ld - (s * d.2) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * d.1) * ld - (s * d.2) * lc = s * (d.1 * ld - d.2 * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_13 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r4) 0 hdet1 h13 hml4 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h13_1 hml4_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hnp1 : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S1 dir.1 dir.2 r = 4).card ≤ 1 := by
    simpa only [S1, hS1_eq] using noPar4_affImage (s * d.1) (s * d.2) lc ld (-s * r4) 0 hdet1 S0 hnp
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r4)) = lineCount S0 d.1 d.2 r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 d.1 d.2 lc ld r4 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 4 := by
    have := hrow_map r4; rw [sub_self, mul_zero] at this; exact this.trans hlc4
  have h1_c1 : lineCount S1 1 0 1 = 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have := hrow_map r1; rw [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h41))] at this; exact this.trans hlc1
  let i2 : ZMod 5 := s * (r2 - r4)
  have h1_ci2 : lineCount S1 1 0 i2 = 2 := (hrow_map r2).trans hlc2
  have hi2_ne0 : i2 ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact mul_ne_zero hs (sub_ne_zero.mpr (Ne.symm h42))
  have hi2_ne1 : i2 ≠ 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro h; have := mul_left_cancel₀ hs (h.trans (inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h41))).symm)
    exact h12 (by linear_combination -this)
  have h1_crest : ∀ i : ZMod 5, i ≠ 0 → i ≠ 1 → i ≠ i2 → lineCount S1 1 0 i = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro i hi0 hi1 hii2
    let r := s⁻¹ * i + r4
    have hsr : s * (r - r4) = i := by dsimp only [r]; rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]
    have hr4 : r ≠ r4 := fun h => hi0 (by rw [← hsr, h, sub_self, mul_zero])
    have hr1 : r ≠ r1 := fun h => hi1 (by rw [← hsr, h]; exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h41)))
    have hr2 : r ≠ r2 := fun h => hii2 (by rw [← hsr, h])
    rw [← hsr, hrow_map r]; exact hlc3 r hr4 hr1 hr2
  -- Find missing m0 in Row 0 and unique y1 in Row 1!
  have hex_m0 : ∃ m0 : ZMod 5, ∀ y : ZMod 5, pair 0 y ∈ S1 ↔ y ≠ m0 := by
    let Y := Finset.univ.filter fun y : ZMod 5 => pair 0 y ∈ S1
    have hY4 : Y.card = 4 := by
      rw [lineCount_row] at h1_c0; unfold rowPop rowOfSet at h1_c0
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair 0 y ∈ S1)]; exact h1_c0
    have hcomp : (Finset.univ \ Y).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), hY4]
      have h5 : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
      omega
    rcases Finset.card_eq_one.mp hcomp with ⟨m0, hm0⟩
    refine ⟨m0, fun y => ?_⟩
    have hy_in : y ∈ Finset.univ \ Y ↔ y = m0 := by rw [hm0, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Y, Finset.mem_filter] at hy_in
    constructor
    · intro h heq; exact (hy_in.mpr heq) h
    · intro hne; by_contra hnot; exact hne (hy_in.mp hnot)
  have hex_y1 : ∃ y1 : ZMod 5, pair 1 y1 ∈ S1 := by
    rcases Finset.card_pos.mp (by unfold lineCount at h1_c1; omega :
        0 < (S1.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 1).card) with ⟨x, hx⟩
    rcases Finset.mem_filter.mp hx with ⟨hxS, hx0⟩
    have hx0' : x 0 = 1 := by simpa using hx0
    exact ⟨x 1, by rw [← hx0', pair_eta]; exact hxS⟩
  rcases hex_m0 with ⟨m0, hm0⟩
  rcases hex_y1 with ⟨y1, hy1_mem⟩
  -- Single shear+shift: (x, y) -> (x, (m0 - 4 - y1) * x + y + (4 - m0)) maps Row 0 -> {0,1,2,3} and (1, y1) -> (1, 0)!
  let mc : ZMod 5 := m0 - 4 - y1
  let ty : ZMod 5 := 4 - m0
  have hdet2 : (1 : ZMod 5) * 1 - 0 * mc ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_13 ψ1 hψ1 1 0 mc 1 0 ty hdet2 h13_1 hml4_1 hDiff1 hNo2_1 ?_
  intro ψ2 hψ2 hS2_eq h13_2 hml4_2 hDiff2 hNo2_2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hnp2 : ∀ dir ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S2 dir.1 dir.2 r = 4).card ≤ 1 := by
    simpa only [S2, hS2_eq] using noPar4_affImage 1 0 mc 1 0 ty hdet2 S1 hnp1
  have hrow_pres2 : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 r := fun r => by
    dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_shearY S1 mc 1 ty (by decide) r
  have h2_r0 : rowOfSet S2 0 = row0123 := by
    have hmem : ∀ y : ZMod 5, pair 0 y ∈ S2 ↔ y ≠ 4 := fun y => by
      dsimp only [S2]; rw [hS2_eq]; simp only [affImage, Finset.mem_image]
      have hiff : (∃ z ∈ S1, affMap 1 0 mc 1 0 ty z = pair 0 y) ↔ pair 0 (y - ty) ∈ S1 := by
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = 0 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 0 at this; linear_combination this
          have hz1 : z 1 = y - ty := by have := congrFun heq 1; change mc * z 0 + 1 * z 1 + ty = y at this; rw [hz0] at this; linear_combination this
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair 0 (y - ty), hz, ?_⟩; funext i; fin_cases i <;> simp [affMap, pair]
      rw [hiff, hm0]; dsimp only [ty]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    simp [rowOfSet, row0123, hmem]; decide
  have h2_r1 : rowOfSet S2 1 = row0 := by
    have h10 : pair 1 0 ∈ S2 := by
      dsimp only [S2]; rw [hS2_eq]; refine Finset.mem_image.mpr ⟨pair 1 y1, hy1_mem, ?_⟩
      funext i; fin_cases i
      · change 1 * 1 + 0 * y1 + 0 = 1; ring
      · change mc * 1 + 1 * y1 + ty = 0; dsimp only [mc, ty]; ring
    exact zmod5_row1_uniq (rowOfSet S2 1) (by rw [← lineCount_row, hrow_pres2]; exact h1_c1) (by simp [rowOfSet, h10])
  have hi2_cases : i2 = 2 ∨ i2 = 3 ∨ i2 = 4 := by
    have hall : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases hall i2 with h | h | h | h | h
    · exact absurd h hi2_ne0
    · exact absurd h hi2_ne1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hok : ∃ w1 w2, stepGrid (gridOfSet S2) true w1 = some w2 := by
    rcases hi2_cases with h2 | h3 | h4
    · have hp2 : rowOfSet S2 2 ∈ pairs5Rows := rowPop_pairs5Rows _ (by rw [← lineCount_row, hrow_pres2, ← h2]; exact h1_ci2)
      have ht3 : rowOfSet S2 3 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 3 (by decide) (by decide) (by rw [h2]; decide))
      have ht4 : rowOfSet S2 4 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 4 (by decide) (by decide) (by rw [h2]; decide))
      have hok_c := ok_C0b_0
      unfold checkC0b at hok_c
      rcases Option.isSome_iff_exists.mp hok_c with ⟨ws', hsome⟩
      rcases runList_elim _ _ _ ws' hsome (rowOfSet S2 2) hp2 with ⟨w1a, w2a, h1a⟩
      rcases runList_elim _ _ w1a w2a h1a (rowOfSet S2 3) ht3 with ⟨w1b, w2b, h1b⟩
      rcases runList_elim _ _ w1b w2b h1b (rowOfSet S2 4) ht4 with ⟨w1c, w2c, h1c⟩
      have hG2 : gridOfSet S2 = (row0123, row0, rowOfSet S2 2, rowOfSet S2 3, rowOfSet S2 4) := by unfold gridOfSet; rw [h2_r0, h2_r1]
      rw [← hG2] at h1c; exact ⟨w1c, w2c, h1c⟩
    · have hp3 : rowOfSet S2 3 ∈ pairs5Rows := rowPop_pairs5Rows _ (by rw [← lineCount_row, hrow_pres2, ← h3]; exact h1_ci2)
      have ht2 : rowOfSet S2 2 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 2 (by decide) (by decide) (by rw [h3]; decide))
      have ht4 : rowOfSet S2 4 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 4 (by decide) (by decide) (by rw [h3]; decide))
      have hok_c := ok_C0b_1
      unfold checkC0b at hok_c
      rcases Option.isSome_iff_exists.mp hok_c with ⟨ws', hsome⟩
      rcases runList_elim _ _ _ ws' hsome (rowOfSet S2 3) hp3 with ⟨w1a, w2a, h1a⟩
      rcases runList_elim _ _ w1a w2a h1a (rowOfSet S2 2) ht2 with ⟨w1b, w2b, h1b⟩
      rcases runList_elim _ _ w1b w2b h1b (rowOfSet S2 4) ht4 with ⟨w1c, w2c, h1c⟩
      have hG2 : gridOfSet S2 = (row0123, row0, rowOfSet S2 2, rowOfSet S2 3, rowOfSet S2 4) := by unfold gridOfSet; rw [h2_r0, h2_r1]
      rw [← hG2] at h1c; exact ⟨w1c, w2c, h1c⟩
    · have hp4 : rowOfSet S2 4 ∈ pairs5Rows := rowPop_pairs5Rows _ (by rw [← lineCount_row, hrow_pres2, ← h4]; exact h1_ci2)
      have ht2 : rowOfSet S2 2 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 2 (by decide) (by decide) (by rw [h4]; decide))
      have ht3 : rowOfSet S2 3 ∈ triples5Rows := rowPop_triples5Rows _ (by rw [← lineCount_row, hrow_pres2]; exact h1_crest 3 (by decide) (by decide) (by rw [h4]; decide))
      have hok_c := ok_C0b_2
      unfold checkC0b at hok_c
      rcases Option.isSome_iff_exists.mp hok_c with ⟨ws', hsome⟩
      rcases runList_elim _ _ _ ws' hsome (rowOfSet S2 4) hp4 with ⟨w1a, w2a, h1a⟩
      rcases runList_elim _ _ w1a w2a h1a (rowOfSet S2 2) ht2 with ⟨w1b, w2b, h1b⟩
      rcases runList_elim _ _ w1b w2b h1b (rowOfSet S2 3) ht3 with ⟨w1c, w2c, h1c⟩
      have hG2 : gridOfSet S2 = (row0123, row0, rowOfSet S2 2, rowOfSet S2 3, rowOfSet S2 4) := by unfold gridOfSet; rw [h2_r0, h2_r1]
      rw [← hG2] at h1c; exact ⟨w1c, w2c, h1c⟩
  rcases hok with ⟨w1, w2, hst⟩
  exact purity_of_stepGrid ψ2 hψ2 h13_2 hml4_2 hDiff2 hNo2_2 true (fun _ => hnp2) w1 w2 hst

private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro ψ hψ h13 _ _ hDiff _ _ hNo2 _ hle4
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hNo2' : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S la lb r).card := by
    intro la lb hab
    have hcard_eq :
        (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S la lb r).card =
        (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r).card := by
      refine Finset.card_bij (fun r _ => r) (fun r hr => ?_) (fun _ _ _ _ h => h) (fun r hr => ⟨r, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases Finset.card_pos.mp hr with ⟨x, hx⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x, hx.1, hx.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases hr with ⟨x, hx1, hx2⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hx2⟩⟩
    rw [hcard_eq]; exact hNo2 la lb hab
  have hml4 : maxLineF S ≤ 4 := by
    rw [maxLineF_le_iff]; intro d hd r
    have hrew : (S.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r) =
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r) := by
      ext x; simp [S, Finset.mem_filter]
    unfold lineCount; rw [hrew]; exact hle4 d.1 d.2 r (dirListF2_ne_zero d hd)
  by_cases hpar4 : ∃ d ∈ dirListF2,
      2 ≤ (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card
  · rcases hpar4 with ⟨d, hd, h2⟩
    exact purity_of_H1_case1 ψ hψ h13 hml4 hDiff hNo2' d hd h2
  · push Not at hpar4
    have hnp : ∀ d ∈ dirListF2,
        (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ 1 := fun d hd => by
      have := hpar4 d hd; omega
    rcases exists_dir_0a_or_0b S h13 hml4 hNo2' hnp with
      ⟨d, hd, ⟨r4, r0, hr40, hlc4, hlc0, hlc3⟩ | ⟨r4, r1, r2, h41, h42, h12, hlc4, hlc1, hlc2, hlc3⟩⟩
    · exact purity_of_H1_case0a ψ hψ h13 hml4 hDiff hNo2' hnp d hd r4 r0 hr40 hlc4 hlc0 hlc3
    · exact purity_of_H1_case0b ψ hψ h13 hml4 hDiff hNo2' hnp d hd r4 r1 r2 h41 h42 h12 hlc4 hlc1 hlc2 hlc3

end Support13H1Proof

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Support13H1Proof.solution_aux
