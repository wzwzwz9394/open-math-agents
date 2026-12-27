import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H1
-- (12 <= |supp psi| <= 13):
-- 1. Proves full AGL(2, 5) affine invariance of stabilizer purity, Gowers-U2 autocorrelation
--    energy Q(psi), difference-set coverage, and the shifted autocorrelation surplus extraG.
-- 2. Proves that Q(psi) < 49/625 forbids two empty parallel lines in every one of the 6
--    affine line directions of (ZMod 5)^2, and transfers the bipartite partial-trace purity
--    constraint 32/125 < subPurity < 13/25 to all invertible linear bases of (ZMod 5)^2.
-- 3. Completely proves and discharges the entire support-size-12 case (|supp psi| = 12)
--    for all complex states via the global harmonic-mean coupling identity
--      sum_{u != 0} B_u = P2^2 - P4 <= (11/12) P2^2
--    paired with per-shift lower bounds extraG(g_u) + (1/4) B_u >= mu(E_u) * A_u^2
--    (universal small-set, 3-collinear, external-point induction, G1 clique-cover,
--    23 exact integer phase-free PF12 SOS certificates, and 2 exact integer diagonally
--    dominant Hermitian degree-(2,2) SOS certificates), closing Case 0 (no 5-line and no
--    parallel 4-lines) by a single linear bound on sum |E_u| = 132 and Cases 1-2 by exact
--    affine canonicalization.
-- 4. Splits the remaining support-size-13 core (with no_two_empty in all 6 directions and
--    all-6-direction bipartite subPurity) into H1 (maxLine(supp psi) <= 4) and
--    H2 (contains a full 5-point affine line).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1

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

/-! ### Section 1b: No two empty parallel lines and all-6-direction subPurity -/

private lemma Q_ge_of_two_empty_rows (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h3 : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, ψ (pair r y) ≠ 0).card ≤ 3) :
    (49 / 625 : ℝ) ≤ Q ψ := by
  classical
  let R : ZMod 5 → ℝ := fun r => ∑ y : ZMod 5, ‖ψ (pair r y)‖ ^ 2
  let Occ := Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, ψ (pair r y) ≠ 0
  have hsumR : ∑ r ∈ Occ, R r = 1 := by
    have htot : ∑ r : ZMod 5, R r = 1 := by
      rw [← hψ, Fintype.sum_equiv f2Equiv (fun x => ‖ψ x‖ ^ 2) (fun p => ‖ψ (pair p.1 p.2)‖ ^ 2)
        (fun x => by simp [f2Equiv, pair_eta]), Fintype.sum_prod_type]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ Occ) fun r _ hr => ?_
    simp only [Occ, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hr
    exact Finset.sum_eq_zero fun y _ => by simp [hr y]
  have hR2 : (1 / 3 : ℝ) ≤ ∑ r : ZMod 5, R r ^ 2 := by
    have hcs : (∑ r ∈ Occ, R r) ^ 2 ≤ (Occ.card : ℝ) * ∑ r ∈ Occ, R r ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hle : ∑ r ∈ Occ, R r ^ 2 ≤ ∑ r : ZMod 5, R r ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Occ) fun _ _ _ => sq_nonneg _
    have hc3 : (Occ.card : ℝ) ≤ 3 := by exact_mod_cast h3
    have hnn : 0 ≤ ∑ r : ZMod 5, R r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsumR, one_pow] at hcs
    nlinarith
  -- Sum of autocorr along the 4 horizontal shifts (0, t), t != 0 equals sum R_r^2 - P2!
  let H4 : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun t => pair 0 t)
  have hH4_sub : H4 ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu
    simp only [H4, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hu
    rcases hu with ⟨t, ht, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun h0 => ht (by have := congrFun h0 1; simpa [pair] using this),
      Finset.mem_univ _⟩
  have hH4_card : H4.card = 4 := by
    have hinj : Function.Injective (fun t : ZMod 5 => pair 0 t) := fun t1 t2 h => by
      have := congrFun h 1; simpa [pair] using this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    decide
  have hH4_sum : ∑ u ∈ H4, autocorr ψ u = (∑ r : ZMod 5, R r ^ 2) - P2 ψ := by
    have hinj : Function.Injective (fun t : ZMod 5 => pair 0 t) := fun t1 t2 h => by
      have := congrFun h 1; simpa [pair] using this
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have htot : ∑ t : ZMod 5, autocorr ψ (pair 0 t) = ∑ r : ZMod 5, R r ^ 2 := by
      have hrew : ∀ t : ZMod 5, autocorr ψ (pair 0 t) =
          ∑ r : ZMod 5, ∑ y : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2 * ‖ψ (pair r y)‖ ^ 2 := by
        intro t; unfold autocorr
        rw [Fintype.sum_equiv f2Equiv
          (fun x => ‖ψ (x + pair 0 t)‖ ^ 2 * ‖ψ x‖ ^ 2)
          (fun p : ZMod 5 × ZMod 5 => ‖ψ (pair p.1 (p.2 + t))‖ ^ 2 * ‖ψ (pair p.1 p.2)‖ ^ 2)
          (fun x => by
            have hx : pair (x 0) (x 1) = x := pair_eta x
            have ha : x + pair 0 t = pair (x 0) (x 1 + t) := by
              conv_lhs => rw [← hx]; rw [pair_add, add_zero]
            simp only [f2Equiv, Equiv.coe_fn_mk, hx, ha]), Fintype.sum_prod_type]
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      calc ∑ y : ZMod 5, ∑ t : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2 * ‖ψ (pair r y)‖ ^ 2
          = ∑ y : ZMod 5, (∑ t : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2) * ‖ψ (pair r y)‖ ^ 2 :=
            Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
        _ = ∑ y : ZMod 5, R r * ‖ψ (pair r y)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            exact Fintype.sum_equiv (Equiv.addLeft y)
              (fun t => ‖ψ (pair r (y + t))‖ ^ 2) (fun z => ‖ψ (pair r z)‖ ^ 2) fun _ => rfl
        _ = R r ^ 2 := by rw [← Finset.mul_sum]; ring
    have h0 : autocorr ψ (pair 0 0) = P2 ψ := by
      rw [pair_zero]; unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t => autocorr ψ (pair 0 t)) (Finset.mem_univ (0 : ZMod 5))
    linarith
  -- Split remaining 20 shifts
  let H20 : Finset F2 := (Finset.univ.erase (0 : F2)) \ H4
  have hH20_card : H20.card = 20 := by
    rw [Finset.card_sdiff_of_subset hH4_sub, card_univ_erase_zero, hH4_card]
  have hsplit1 : ∑ u ∈ H20, autocorr ψ u + ∑ u ∈ H4, autocorr ψ u =
      ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u :=
    Finset.sum_sdiff (f := autocorr ψ) hH4_sub
  have hsplit2 : ∑ u ∈ H20, autocorr ψ u ^ 2 + ∑ u ∈ H4, autocorr ψ u ^ 2 =
      ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2 :=
    Finset.sum_sdiff (f := fun u => autocorr ψ u ^ 2) hH4_sub
  have hsum20 : ∑ u ∈ H20, autocorr ψ u = 1 - ∑ r : ZMod 5, R r ^ 2 := by
    have := sum_autocorr_erase ψ hψ; linarith
  have hcs4 : (∑ u ∈ H4, autocorr ψ u) ^ 2 ≤ 4 * ∑ u ∈ H4, autocorr ψ u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := H4) (f := autocorr ψ)
    rw [hH4_card] at h; norm_num at h ⊢; linarith
  have hcs20 : (∑ u ∈ H20, autocorr ψ u) ^ 2 ≤ 20 * ∑ u ∈ H20, autocorr ψ u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := H20) (f := autocorr ψ)
    rw [hH20_card] at h; norm_num at h ⊢; linarith
  rw [hH4_sum] at hcs4
  rw [hsum20] at hcs20
  -- Lower bound Q(psi) = P2^2 + 2*(sum4 + sum20) >= P2^2 + (S - P2)^2 / 2 + (1 - S)^2 / 10
  set S : ℝ := ∑ r : ZMod 5, R r ^ 2
  set P : ℝ := P2 ψ
  have hQlb : P ^ 2 + (S - P) ^ 2 / 2 + (1 - S) ^ 2 / 10 ≤ Q ψ := by
    unfold Q; linarith
  -- Complete the square in P and S!
  -- P^2 + (S - P)^2 / 2 + (1 - S)^2 / 10 = (3/2)*(P - S/3)^2 + (13/30)*S^2 - (1/5)*S + 1/10!
  -- At S >= 1/3: (13/30)*S^2 - (1/5)*S + 1/10 = (13/30)*(S - 1/3)^2 + (4/45)*(S - 1/3) + 11/135!
  -- And 11/135 = 0.08148... > 49/625 = 0.0784!
  have halg : P ^ 2 + (S - P) ^ 2 / 2 + (1 - S) ^ 2 / 10 - 49 / 625 =
      (3 / 2 : ℝ) * (P - S / 3) ^ 2 + (13 / 30 : ℝ) * (S - 1 / 3) ^ 2 +
        (4 / 45 : ℝ) * (S - 1 / 3) + (11 / 135 - 49 / 625 : ℝ) := by ring
  have hsq1 : 0 ≤ (P - S / 3) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (S - 1 / 3) ^ 2 := sq_nonneg _
  linarith

private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩

private lemma no_two_empty_of_Q_lt (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hQ : Q ψ < (49 / 625 : ℝ)) :
    ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
  classical
  intro a b hab
  by_contra hlt
  have hle3 : (Finset.univ.filter fun r : ZMod 5 =>
      ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 3 := by omega
  rcases exists_line_basis a b hab with ⟨c, d, hdet⟩
  -- Let e be the INVERSE of (x -> (a x0 + b x1, c x0 + d x1)), so phi = psi ∘ e has row r <-> a x0 + b x1 = r!
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv
  let b' := -b * detInv
  let c' := -c * detInv
  let d' := a * detInv
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
      dsimp only [a', b', c', d']
      linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro h0; rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  let φ : F2 → ℂ := fun y => ψ (affMap a' b' c' d' 0 0 y)
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' 0 0 hdet'
  have hφ_Q : Q φ = Q ψ := Q_comp_aff ψ a' b' c' d' 0 0 hdet'
  have hrow_sub : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, φ (pair r y) ≠ 0) ⊆
      Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with ⟨y, hy⟩
    refine ⟨affMap a' b' c' d' 0 0 (pair r y), hy, ?_⟩
    have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    change a * (d * detInv * r + -b * detInv * y + 0) +
      b * (-c * detInv * r + a * detInv * y + 0) = r
    linear_combination r * hinv
  have h3' : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, φ (pair r y) ≠ 0).card ≤ 3 :=
    le_trans (Finset.card_le_card hrow_sub) hle3
  have hge := Q_ge_of_two_empty_rows φ hφ_norm h3'
  linarith

private noncomputable def subPurity (ψ : F2 → ℂ) : ℝ :=
  ∑ a : ZMod 5, ∑ a' : ZMod 5,
    ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2

private lemma parseval_zmod (h : ZMod 5 → ℂ) :
    (∑ v : ZMod 5, ‖∑ a : ZMod 5, h a * ω ^ (v * a).val‖ ^ 2) = 5 * ∑ a : ZMod 5, ‖h a‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ v : ZMod 5, (∑ a : ZMod 5, h a * ω ^ (v * a).val) *
          star (∑ b : ZMod 5, h b * ω ^ (v * b).val))
      = ∑ v : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
          h a * star (h b) * ω ^ (v * (a - b)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul, star_omega_pow]
        have hsub : v * a + -(v * b) = v * (a - b) := by ring
        calc h a * ω ^ (v * a).val * (ω ^ (-(v * b)).val * star (h b))
            = h a * star (h b) * (ω ^ (v * a).val * ω ^ (-(v * b)).val) := by ring
          _ = h a * star (h b) * ω ^ (v * (a - b)).val := by rw [← omega_pow_add, hsub]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (∑ v : ZMod 5, ω ^ (v * (a - b)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (if a - b = 0 then (5 : ℂ) else 0) := by
        simp_rw [sum_omega_zmod]
    _ = 5 * ∑ a : ZMod 5, h a * star (h a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro b _ hne
          have hsub : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          simp [hsub]
        · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum_W_slice1 (ψ : F2 → ℂ) :
    (∑ u0 : ZMod 5, ∑ v0 : ZMod 5, ‖W ψ (pair u0 0) (pair v0 0)‖ ^ 2) = 5 * subPurity ψ := by
  have hinner : ∀ u0 : ZMod 5,
      (∑ v0 : ZMod 5, ‖W ψ (pair u0 0) (pair v0 0)‖ ^ 2) =
        5 * ∑ a : ZMod 5, ‖∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)‖ ^ 2 := by
    intro u0
    have hrew : ∀ v0 : ZMod 5,
        W ψ (pair u0 0) (pair v0 0) =
          ∑ a : ZMod 5, (∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)) *
            ω ^ (v0 * a).val := by
      intro v0; unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair u0 0)) * ω ^ (dot (pair v0 0) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair (p.1 + u0) p.2)) * ω ^ (v0 * p.1).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair u0 0 = pair (x 0 + u0) (x 1) := by
          conv_lhs => rw [← hx]; rw [pair_add, add_zero]
        have hdot : dot (pair v0 0) x = v0 * x 0 := by simp [dot, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]; exact parseval_zmod _
  simp_rw [hinner]; rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ =>
    Fintype.sum_equiv (Equiv.addLeft a)
      (fun u0 => ‖∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)‖ ^ 2)
      (fun a' => ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2) fun _ => rfl

private lemma sum_W_slice2 (ψ : F2 → ℂ) :
    (∑ u1 : ZMod 5, ∑ v1 : ZMod 5, ‖W ψ (pair 0 u1) (pair 0 v1)‖ ^ 2) = 5 * subPurity ψ := by
  have hinner : ∀ u1 : ZMod 5,
      (∑ v1 : ZMod 5, ‖W ψ (pair 0 u1) (pair 0 v1)‖ ^ 2) =
        5 * ∑ b : ZMod 5, ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2 := by
    intro u1
    have hrew : ∀ v1 : ZMod 5,
        W ψ (pair 0 u1) (pair 0 v1) =
          ∑ b : ZMod 5, (∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)) *
            ω ^ (v1 * b).val := by
      intro v1; unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair 0 u1)) * ω ^ (dot (pair 0 v1) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair p.1 (p.2 + u1))) * ω ^ (v1 * p.2).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair 0 u1 = pair (x 0) (x 1 + u1) := by
          conv_lhs => rw [← hx]; rw [pair_add, add_zero]
        have hdot : dot (pair 0 v1) x = v1 * x 1 := by simp [dot, Fin.sum_univ_two, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]; exact parseval_zmod _
  simp_rw [hinner]; rw [← Finset.mul_sum]; congr 1
  have hreindex :
      (∑ u1 : ZMod 5, ∑ b : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ =>
      Fintype.sum_equiv (Equiv.addLeft b)
        (fun u1 => ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2)
        (fun b' => ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2) fun _ => rfl
  rw [hreindex]
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold subPurity; push_cast; simp_rw [hnorm]
  have hexpL :
      (∑ b : ZMod 5, ∑ b' : ZMod 5,
          (∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)) *
            star (∑ a' : ZMod 5, star (ψ (pair a' b')) * ψ (pair a' b))) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => by rw [star_mul, star_star]; ring
  have hexpR :
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
          (∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)) *
            star (∑ b' : ZMod 5, star (ψ (pair a' b')) * ψ (pair a b'))) =
        ∑ a : ZMod 5, ∑ a' : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => by rw [star_mul, star_star]; ring
  rw [hexpL, hexpR]
  calc (∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)))
      = ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ a' : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ a' : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

private lemma W_zero_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : ‖W ψ 0 0‖ = 1 := by
  have hsum : W ψ 0 0 = 1 := by
    have hterm : ∀ x : F2,
        star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hd : dot 0 x = 0 := by simp [dot]
      rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [W]; simp_rw [hterm]; exact_mod_cast hψ
  rw [hsum, norm_one]

private lemma parseval_W (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 * autocorr ψ u := by
  have hrew : ∀ v : F2, W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
    intro v; unfold W; refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hrew]; rw [parseval_F2]; congr 1; unfold autocorr
  refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star, mul_pow]

private lemma sum_W_sq_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 := by
  simp_rw [parseval_W, ← Finset.mul_sum, sum_autocorr_total ψ hψ, mul_one]

private def emb1 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair p.1 0, pair p.2 0)
  inj' p q h := by
    have h1 := congrFun (congrArg Prod.fst h) 0
    have h2 := congrFun (congrArg Prod.snd h) 0
    simp only [pair, ↓reduceIte] at h1 h2; ext <;> assumption

private def emb2 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair 0 p.1, pair 0 p.2)
  inj' p q h := by
    have h1 := congrFun (congrArg Prod.fst h) 1
    have h2 := congrFun (congrArg Prod.snd h) 1
    simp only [pair, Fin.one_eq_zero_iff] at h1 h2
    ext <;> assumption

private lemma emb1_apply (p : ZMod 5 × ZMod 5) : emb1 p = (pair p.1 0, pair p.2 0) := rfl
private lemma emb2_apply (p : ZMod 5 × ZMod 5) : emb2 p = (pair 0 p.1, pair 0 p.2) := rfl

private lemma purity_ge_of_subPurity (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) ≤ purity ψ := by
  let E0 : Finset (ZMod 5 × ZMod 5) := Finset.univ.erase (0, 0)
  let S0 : Finset (F2 × F2) := {(0, 0)}
  let S1 : Finset (F2 × F2) := E0.map emb1
  let S2 : Finset (F2 × F2) := E0.map emb2
  let S12 : Finset (F2 × F2) := S0 ∪ S1 ∪ S2
  let Srest : Finset (F2 × F2) := Finset.univ \ S12
  have hE0_card : E0.card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; decide
  have hS1_card : S1.card = 24 := by rw [Finset.card_map, hE0_card]
  have hS2_card : S2.card = 24 := by rw [Finset.card_map, hE0_card]
  have h0_not_S1 : (0, 0) ∉ S1 := by
    simp only [S1, E0, Finset.mem_map, Finset.mem_erase]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩; rw [emb1_apply] at h; apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 0; simpa [pair] using this
    ext <;> assumption
  have h0_not_S2 : (0, 0) ∉ S2 := by
    simp only [S2, E0, Finset.mem_map, Finset.mem_erase]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩; rw [emb2_apply] at h; apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 1; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 1; simpa [pair] using this
    ext <;> assumption
  have hdisj_S1_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S1, S2, E0, Finset.mem_map, Finset.mem_erase] at hx1 hx2
    rcases hx1 with ⟨⟨a, b⟩, ⟨hne, _⟩, rfl⟩
    rcases hx2 with ⟨⟨c, d⟩, _, h⟩; rw [emb1_apply, emb2_apply] at h; apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa [pair] using this.symm
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 0; simpa [pair] using this.symm
    ext <;> assumption
  have hdisj_0_1 : Disjoint S0 S1 := Finset.disjoint_singleton_left.mpr h0_not_S1
  have hdisj_01_2 : Disjoint (S0 ∪ S1) S2 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr h0_not_S2, hdisj_S1_S2⟩
  have hS12_card : S12.card = 49 := by
    simp only [S12]
    rw [Finset.card_union_of_disjoint hdisj_01_2, Finset.card_union_of_disjoint hdisj_0_1,
      Finset.card_singleton, hS1_card, hS2_card]
  have hSrest_card : Srest.card = 576 := by
    simp only [Srest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      card_F2, hS12_card]
  have hsplit_sum : ∀ f : F2 × F2 → ℝ,
      (∑ p : F2 × F2, f p) = f (0, 0) + (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) + ∑ p ∈ Srest, f p := by
    intro f
    have h1 := Finset.sum_sdiff (f := f) (Finset.subset_univ S12)
    have h2 : ∑ p ∈ S12, f p = f (0, 0) + (∑ p ∈ S1, f p) + ∑ p ∈ S2, f p := by
      simp only [S12]
      rw [Finset.sum_union hdisj_01_2, Finset.sum_union hdisj_0_1, Finset.sum_singleton]
    linarith
  let f2 : F2 × F2 → ℝ := fun p => ‖W ψ p.1 p.2‖ ^ 2
  let f4 : F2 × F2 → ℝ := fun p => ‖W ψ p.1 p.2‖ ^ 4
  have hf00_2 : f2 (0, 0) = 1 := by simp only [f2, W_zero_zero ψ hψ, one_pow]
  have hf00_4 : f4 (0, 0) = 1 := by simp only [f4, W_zero_zero ψ hψ, one_pow]
  have hS1_sum2 : ∑ p ∈ S1, f2 p = 5 * subPurity ψ - 1 := by
    rw [Finset.sum_map]
    have hadd := Finset.add_sum_erase Finset.univ (fun q : ZMod 5 × ZMod 5 => f2 (emb1 q))
      (Finset.mem_univ (0, 0))
    have h0 : f2 (emb1 (0, 0)) = 1 := by
      change f2 (pair 0 0, pair 0 0) = 1; rw [pair_zero]; exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb1 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]; exact sum_W_slice1 ψ
    linarith
  have hS2_sum2 : ∑ p ∈ S2, f2 p = 5 * subPurity ψ - 1 := by
    rw [Finset.sum_map]
    have hadd := Finset.add_sum_erase Finset.univ (fun q : ZMod 5 × ZMod 5 => f2 (emb2 q))
      (Finset.mem_univ (0, 0))
    have h0 : f2 (emb2 (0, 0)) = 1 := by
      change f2 (pair 0 0, pair 0 0) = 1; rw [pair_zero]; exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb2 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]; exact sum_W_slice2 ψ
    linarith
  have htot2 : ∑ p : F2 × F2, f2 p = 25 := by
    rw [Fintype.sum_prod_type]; exact sum_W_sq_total ψ hψ
  have hSrest_sum2 : ∑ p ∈ Srest, f2 p = 26 - 10 * subPurity ψ := by
    have hs := hsplit_sum f2; linarith
  have hpow4 : ∀ p : F2 × F2, f2 p ^ 2 = f4 p := fun p => by simp only [f2, f4]; ring
  have hcs1 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S1, f4 p := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S1) (f := f2)
    simp_rw [hpow4] at hcs; rw [hS1_sum2, hS1_card] at hcs; norm_num at hcs; exact hcs
  have hcs2 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S2, f4 p := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S2) (f := f2)
    simp_rw [hpow4] at hcs; rw [hS2_sum2, hS2_card] at hcs; norm_num at hcs; exact hcs
  have hcsR : (26 - 10 * subPurity ψ) ^ 2 ≤ 576 * ∑ p ∈ Srest, f4 p := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Srest) (f := f2)
    simp_rw [hpow4] at hcs; rw [hSrest_sum2, hSrest_card] at hcs; norm_num at hcs; exact hcs
  have hpurity_eq : purity ψ = (1 / 25 : ℝ) * ∑ p : F2 × F2, f4 p := by
    rw [purity, Fintype.sum_prod_type]
    exact congrArg ((1 / 25 : ℝ) * ·)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [f4, W])
  rw [hpurity_eq, hsplit_sum f4, hf00_4]; linarith

private lemma purity_of_subPurity_outside (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h : subPurity ψ ≤ (32 / 125 : ℝ) ∨ (13 / 25 : ℝ) ≤ subPurity ψ) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_subPurity ψ hψ
  rcases h with hlo | hhi
  · have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
        (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
        (325 * (5 * subPurity ψ - 1 - 7 / 25) ^ 2 - 418 * (5 * subPurity ψ - 1 - 7 / 25) +
          37 / 25) / (625 * 144) := by ring
    have hsq : 0 ≤ (5 * subPurity ψ - 1 - 7 / 25) ^ 2 := sq_nonneg _
    linarith
  · have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
        (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
        (325 * (5 * subPurity ψ - 1 - 8 / 5) ^ 2 + 440 * (5 * subPurity ψ - 1 - 8 / 5) + 16) /
          (625 * 144) := by ring
    have hsq : 0 ≤ (5 * subPurity ψ - 1 - 8 / 5) ^ 2 := sq_nonneg _
    linarith

/-! ### Section 2: Master Harmonic-Mean (mu, 1/4) Theorem for |supp| = 12 -/

private lemma purity_ge_harmonic_12 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 12)
    (w : F2 → ℝ) (hw_pos : ∀ u ∈ Finset.univ.erase (0 : F2), 0 < w u)
    (hshift : ∀ u ∈ Finset.univ.erase (0 : F2),
      extraG (gShift ψ u) + (1 / 4 : ℝ) * Bval (gShift ψ u) ≥
        (1 / w u - 2) * autocorr ψ u ^ 2)
    (hH : ∑ u ∈ Finset.univ.erase (0 : F2), w u ≤ (11457804 / 1000000 : ℝ)) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hP4 : P2 ψ ^ 2 / 12 ≤ P4 ψ := P4_ge_P2_sq_div ψ 12 (by norm_num) h12
  have hBsum : ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) ≤ (11 / 12 : ℝ) * P2 ψ ^ 2 := by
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
  -- Weighted Cauchy-Schwarz: (sum A_u)^2 <= (sum w_u) * (sum (1/w_u) A_u^2)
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
  have hp_lb : (37 / 48 : ℝ) * P2 ψ ^ 2 + Sinv ≤ purity ψ := by
    rw [purity_eq_Q_add_extra]; unfold Q; linarith
  -- Finally, (37/48) P^2 + (1 - P)^2 / H >= (37/48) / ((37/48) * H + 1) >= 49/625!
  have hSinv_lb : (1 - P2 ψ) ^ 2 ≤ (11457804 / 1000000 : ℝ) * Sinv := by
    have hSinv_nn : 0 ≤ Sinv := Finset.sum_nonneg fun u hu =>
      mul_nonneg (div_nonneg zero_le_one (le_of_lt (hw_pos u hu))) (sq_nonneg _)
    nlinarith
  -- Multiply by 11457804/1000000 and complete the square in P2 ψ!
  have hquad :
      (49 / 625 : ℝ) * (11457804 / 1000000 : ℝ) ≤
        (37 / 48 : ℝ) * (11457804 / 1000000 : ℝ) * P2 ψ ^ 2 + (1 - P2 ψ) ^ 2 := by
    have hsq : 0 ≤ ((37 * 11457804 / 48000000 + 1 : ℝ) * P2 ψ - 1) ^ 2 := sq_nonneg _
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
-- and E \ {z} satisfies mu <= 1/4, then E satisfies mu!
private lemma extraG_ext_pt (E : Finset F2) (z : F2) (hz : z ∈ E) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0)
    (huniq : ∀ y ∈ E.erase z, ∀ a ∈ E, ∀ b ∈ E, a - b = z - y → a = z ∧ b = y)
    (mu : ℝ) (hmu : mu ≤ 1 / 4)
    (hsub : ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ E.erase z → g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  classical
  let E' := E.erase z
  let g' : F2 → ℂ := fun x => if x = z then 0 else g x
  have hg'_supp : ∀ x : F2, x ∉ E' → g' x = 0 := by
    intro x hx
    by_cases hxz : x = z
    · simp [g', hxz]
    · have hxE : x ∉ E := fun h => hx (Finset.mem_erase.mpr ⟨hxz, h⟩)
      simp [g', hxz, hsupp x hxE]
  have hA_split : Aval g = Aval g' + ‖g z‖ ^ 2 := by
    unfold Aval
    rw [← Finset.add_sum_erase Finset.univ (fun x => ‖g x‖ ^ 2) (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun x => ‖g' x‖ ^ 2) (Finset.mem_univ z)]
    have h0 : ‖g' z‖ ^ 2 = 0 := by simp [g']
    have heq : ∑ x ∈ Finset.univ.erase z, ‖g x‖ ^ 2 = ∑ x ∈ Finset.univ.erase z, ‖g' x‖ ^ 2 :=
      Finset.sum_congr rfl fun x hx => by
        have hne : x ≠ z := (Finset.mem_erase.mp hx).1
        simp [g', hne]
    linarith
  have hB_split : Bval g = Bval g' + (‖g z‖ ^ 2) ^ 2 := by
    unfold Bval
    rw [← Finset.add_sum_erase Finset.univ (fun x => (‖g x‖ ^ 2) ^ 2) (Finset.mem_univ z),
      ← Finset.add_sum_erase Finset.univ (fun x => (‖g' x‖ ^ 2) ^ 2) (Finset.mem_univ z)]
    have h0 : (‖g' z‖ ^ 2) ^ 2 = 0 := by simp [g']
    have heq : ∑ x ∈ Finset.univ.erase z, (‖g x‖ ^ 2) ^ 2 =
        ∑ x ∈ Finset.univ.erase z, (‖g' x‖ ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by
        have hne : x ≠ z := (Finset.mem_erase.mp hx).1
        simp [g', hne]
    linarith
  -- Disjoint difference sets: Hpos = {z - y | y in E'}, Hneg = {y - z | y in E'}, Hrest = rest!
  -- Wait: Hpos and Hneg could overlap if z - y1 = y2 - z, EXCEPT huniq forbids that!
  -- Because if z - y1 = y2 - z, then a = y2, b = z satisfy a - b = z - y1, so huniq gives y2 = z (contradiction!)!
  let Hpos : Finset F2 := E'.image (fun y => z - y)
  let Hneg : Finset F2 := E'.image (fun y => y - z)
  have hdisj : Disjoint Hpos Hneg := by
    rw [Finset.disjoint_left]; intro h h1 h2
    rcases Finset.mem_image.mp h1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y2, hy2, heq⟩
    have hy2E : y2 ∈ E := (Finset.mem_erase.mp hy2).2
    have h1' := (huniq y1 hy1 y2 hy2E z hz heq).1
    exact (Finset.mem_erase.mp hy2).1 h1'
  have hpos_sub : Hpos ⊆ Finset.univ.erase (0 : F2) := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1),
      Finset.mem_univ _⟩
  have hneg_sub : Hneg ⊆ Finset.univ.erase (0 : F2) := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩
  -- For h not in Hpos ∪ Hneg, ac g h = ac g' h (no term involves z)!
  have hac_rest : ∀ h ∈ (Finset.univ.erase (0 : F2)) \ (Hpos ∪ Hneg), ac g h = ac g' h := by
    intro h hh
    have hnot : h ∉ Hpos ∧ h ∉ Hneg := by
      have := (Finset.mem_sdiff.mp hh).2
      rwa [Finset.mem_union, not_or] at this
    unfold ac
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxz : x = z
    · rw [hxz]
      by_cases hzh : z + h ∈ E
      · have hne : z + h ≠ z := by
          intro h0; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hh).1).1 (by
            have : h = (z + h) - z := by abel
            rw [this, h0, sub_self])
        have hmem : h ∈ Hneg := Finset.mem_image.mpr
          ⟨z + h, Finset.mem_erase.mpr ⟨hne, hzh⟩, by abel⟩
        exact absurd hmem hnot.2
      · simp [g', hsupp _ hzh]
    · by_cases hxhz : x + h = z
      · by_cases hxE : x ∈ E
        · have hmem : h ∈ Hpos := Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hxz, hxE⟩, by rw [← hxhz]; abel⟩
          exact absurd hmem hnot.1
        · simp [g', hsupp _ hxE]
      · simp [g', hxz, hxhz]
  -- For h = z - y in Hpos, ac g h = g z * star (g y), so ‖ac g h‖^2 = ‖g z‖^2 * ‖g y‖^2;
  -- and ac g' h = 0 (since no pair in E' has difference z - y)!
  have hac_pos : ∀ y ∈ E', ‖ac g (z - y)‖ ^ 2 = ‖g z‖ ^ 2 * ‖g y‖ ^ 2 := fun y hy =>
    ac_unique_term E g hsupp z y (Ne.symm (Finset.mem_erase.mp hy).1) (huniq y hy)
  have hac_neg : ∀ y ∈ E', ‖ac g (y - z)‖ ^ 2 = ‖g y‖ ^ 2 * ‖g z‖ ^ 2 := by
    intro y hy
    refine ac_unique_term E g hsupp y z (Finset.mem_erase.mp hy).1 ?_
    intro a ha b hb hab
    have hab' : b - a = z - y := by
      have : -(a - b) = -(y - z) := congrArg Neg.neg hab
      simpa [neg_sub] using this
    have h := huniq y hy b hb a ha hab'
    exact ⟨h.2, h.1⟩
  have hac'_zero_pos : ∀ h ∈ Hpos, ac g' h = 0 := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
    unfold ac
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ E'
    · by_cases hxh : x + (z - y) ∈ E'
      · exfalso
        have h1 := (huniq y hy (x + (z - y)) (Finset.mem_erase.mp hxh).2 x
          (Finset.mem_erase.mp hx).2 (by abel)).1
        exact (Finset.mem_erase.mp hxh).1 h1
      · simp [hg'_supp _ hxh]
    · simp [hg'_supp _ hx]
  have hac'_zero_neg : ∀ h ∈ Hneg, ac g' h = 0 := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
    unfold ac
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ E'
    · by_cases hxh : x + (y - z) ∈ E'
      · exfalso
        have hsub : x - (x + (y - z)) = z - y := by abel
        have h1 := (huniq y hy x (Finset.mem_erase.mp hx).2 (x + (y - z))
          (Finset.mem_erase.mp hxh).2 hsub).1
        exact (Finset.mem_erase.mp hx).1 h1
      · simp [hg'_supp _ hxh]
    · simp [hg'_supp _ hx]
  have hsum_pos : ∑ h ∈ Hpos, ‖ac g h‖ ^ 2 = ‖g z‖ ^ 2 * Aval g' := by
    have hinj : Function.Injective (fun y : F2 => z - y) := fun y1 y2 h => by
      have : z - (z - y1) = z - (z - y2) := congrArg (z - ·) h
      simpa using this
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_congr rfl hac_pos, ← Finset.mul_sum]
    congr 1; unfold Aval
    have hA' : ∑ x ∈ E', ‖g' x‖ ^ 2 = ∑ x : F2, ‖g' x‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ E') fun x _ hx => by simp [hg'_supp x hx]
    rw [← hA']
    exact Finset.sum_congr rfl fun y hy => by simp [g', (Finset.mem_erase.mp hy).1]
  have hsum_neg : ∑ h ∈ Hneg, ‖ac g h‖ ^ 2 = ‖g z‖ ^ 2 * Aval g' := by
    have hinj : Function.Injective (fun y : F2 => y - z) := fun y1 y2 h => by
      have : (y1 - z) + z = (y2 - z) + z := congrArg (· + z) h
      simpa using this
    rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_congr rfl hac_neg]
    have hcomm : ∑ y ∈ E', ‖g y‖ ^ 2 * ‖g z‖ ^ 2 = ‖g z‖ ^ 2 * ∑ y ∈ E', ‖g y‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hcomm]; congr 1; unfold Aval
    have hA' : ∑ x ∈ E', ‖g' x‖ ^ 2 = ∑ x : F2, ‖g' x‖ ^ 2 :=
      Finset.sum_subset (Finset.subset_univ E') fun x _ hx => by simp [hg'_supp x hx]
    rw [← hA']
    exact Finset.sum_congr rfl fun y hy => by simp [g', (Finset.mem_erase.mp hy).1]
  have hex_split : extraG g = extraG g' + 2 * ‖g z‖ ^ 2 * Aval g' := by
    have hu_sub : Hpos ∪ Hneg ⊆ Finset.univ.erase (0 : F2) := Finset.union_subset hpos_sub hneg_sub
    have hs1 := Finset.sum_sdiff (f := fun h => ‖ac g h‖ ^ 2) hu_sub
    have hs2 := Finset.sum_sdiff (f := fun h => ‖ac g' h‖ ^ 2) hu_sub
    have hrest_eq : ∑ h ∈ (Finset.univ.erase (0 : F2)) \ (Hpos ∪ Hneg), ‖ac g h‖ ^ 2 =
        ∑ h ∈ (Finset.univ.erase (0 : F2)) \ (Hpos ∪ Hneg), ‖ac g' h‖ ^ 2 :=
      Finset.sum_congr rfl fun h hh => by rw [hac_rest h hh]
    have hzero' : ∑ h ∈ Hpos ∪ Hneg, ‖ac g' h‖ ^ 2 = 0 := by
      rw [Finset.sum_union hdisj]
      have h1 : ∑ h ∈ Hpos, ‖ac g' h‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun h hh => by simp [hac'_zero_pos h hh]
      have h2 : ∑ h ∈ Hneg, ‖ac g' h‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun h hh => by simp [hac'_zero_neg h hh]
      linarith
    have hunion : ∑ h ∈ Hpos ∪ Hneg, ‖ac g h‖ ^ 2 = 2 * ‖g z‖ ^ 2 * Aval g' := by
      rw [Finset.sum_union hdisj, hsum_pos, hsum_neg]; ring
    unfold extraG; linarith
  have hsub' := hsub g' hg'_supp
  have hA'_nn : 0 ≤ Aval g' := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hgz_nn : 0 ≤ ‖g z‖ ^ 2 := sq_nonneg _
  rw [hex_split, hB_split, hA_split]
  nlinarith [mul_nonneg hA'_nn hgz_nn, sq_nonneg (‖g z‖ ^ 2)]

-- Exact 1-line SOS for the 3-collinear set {(0,0), (0,1), (0,2)}!
private lemma extraG_col3_canon (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ ({pair 0 0, pair 0 1, pair 0 2} : Finset F2) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (5 / 28 : ℝ) * Aval g ^ 2 := by
  let r0 : ℝ := ‖g (pair 0 0)‖
  let r1 : ℝ := ‖g (pair 0 1)‖
  let r2 : ℝ := ‖g (pair 0 2)‖
  let S : Finset F2 := {pair 0 0, pair 0 1, pair 0 2}
  have hA : Aval g = r0 ^ 2 + r1 ^ 2 + r2 ^ 2 := by
    have hsub : ∑ x ∈ S, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub]
    have h01 : pair 0 0 ≠ pair 0 1 := by intro h; have := congrFun h 1; revert this; decide
    have h02 : pair 0 0 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    have h12 : pair 0 1 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  have hB : Bval g = r0 ^ 4 + r1 ^ 4 + r2 ^ 4 := by
    have hsub : ∑ x ∈ S, (‖g x‖ ^ 2) ^ 2 = Bval g :=
      Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub]
    have h01 : pair 0 0 ≠ pair 0 1 := by intro h; have := congrFun h 1; revert this; decide
    have h02 : pair 0 0 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    have h12 : pair 0 1 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  -- 4 distinct nonzero shifts in extraG: (0,1), (0,4), (0,2), (0,3)!
  have hac_neg_norm : ∀ h : F2, ‖ac g (-h)‖ ^ 2 = ‖ac g h‖ ^ 2 := by
    intro h
    have hstar : ac g (-h) = star (ac g h) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-h))
        (fun x => g (x + -h) * star (g x))
        (fun y => star (g (y + h) * star (g y)))
        fun x => by
          change g (x + -h) * star (g x) = star (g (x + -h + h) * star (g (x + -h)))
          rw [neg_add_cancel_right, star_mul, star_star]
    rw [hstar, norm_star]
  have hac2 : ‖ac g (pair 0 2)‖ ^ 2 = r0 ^ 2 * r2 ^ 2 := by
    have hsum : ac g (pair 0 2) = g (pair 0 2) * star (g (pair 0 0)) := by
      unfold ac
      rw [Finset.sum_eq_single (pair 0 0)]
      · rw [pair_add, zero_add, zero_add]
      · intro x _ hx0
        by_cases hxS : x ∈ S
        · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl | rfl
          · exact absurd rfl hx0
          · have h3 : pair 0 1 + pair 0 2 ∉ S := by
              rw [pair_add]; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrFun h 1; revert this; decide)
            simp [hsupp _ h3]
          · have h4 : pair 0 2 + pair 0 2 ∉ S := by
              rw [pair_add]; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrFun h 1; revert this; decide)
            simp [hsupp _ h4]
        · simp [hsupp _ hxS]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, norm_mul, norm_star]; dsimp only [r0, r2]; ring
  have hac1 : (r1 * r0 - r2 * r1) ^ 2 ≤ ‖ac g (pair 0 1)‖ ^ 2 := by
    have hsum : ac g (pair 0 1) =
        g (pair 0 1) * star (g (pair 0 0)) + g (pair 0 2) * star (g (pair 0 1)) := by
      have hsub : ∑ x ∈ S, g (x + pair 0 1) * star (g x) = ac g (pair 0 1) :=
        Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hsupp x hx]
      rw [← hsub]
      have h01 : pair 0 0 ≠ pair 0 1 := by intro h; have := congrFun h 1; revert this; decide
      have h02 : pair 0 0 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
      have h12 : pair 0 1 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
      simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h01, h02, h12,
        or_self, not_false_eq_true, Finset.sum_singleton]
      have h3 : pair 0 2 + pair 0 1 ∉ S := by
        rw [pair_add]; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrFun h 1; revert this; decide)
      have hp1 : pair 0 0 + pair 0 1 = pair 0 1 := by rw [pair_add]; simp
      have hp2 : pair 0 1 + pair 0 1 = pair 0 2 := by rw [pair_add]; rfl
      rw [hp1, hp2, hsupp _ h3, zero_mul, add_zero]
    rw [hsum]
    set z1 := g (pair 0 1) * star (g (pair 0 0))
    set z2 := g (pair 0 2) * star (g (pair 0 1))
    have hz1 : ‖z1‖ = r1 * r0 := by simp [z1, r0, r1]
    have hz2 : ‖z2‖ = r2 * r1 := by simp [z2, r1, r2]
    have htri : |‖z1‖ - ‖z2‖| ≤ ‖z1 + z2‖ := by
      have := abs_norm_sub_norm_le z1 (-z2)
      simpa [sub_neg_eq_add, norm_neg] using this
    rw [hz1, hz2] at htri
    have hsq : |r1 * r0 - r2 * r1| ^ 2 ≤ ‖z1 + z2‖ ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (r1 * r0 - r2 * r1), norm_nonneg (z1 + z2)]) htri
    rwa [sq_abs] at hsq
  let H4 : Finset F2 := {pair 0 1, pair 0 4, pair 0 2, pair 0 3}
  have hH4_sub : H4 ⊆ Finset.univ.erase (0 : F2) := by
    intro h hh; simp only [H4, Finset.mem_insert, Finset.mem_singleton] at hh
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rcases hh with rfl | rfl | rfl | rfl <;> (intro h0; have := congrFun h0 1; revert this; decide)
  have hex_ge : 2 * r0 ^ 2 * r2 ^ 2 + 2 * (r1 * r0 - r2 * r1) ^ 2 ≤ extraG g := by
    have h1 : ∑ h ∈ H4, ‖ac g h‖ ^ 2 ≤ extraG g :=
      Finset.sum_le_sum_of_subset_of_nonneg hH4_sub fun _ _ _ => sq_nonneg _
    have hne14 : pair 0 1 ≠ pair 0 4 := by intro h; have := congrFun h 1; revert this; decide
    have hne12 : pair 0 1 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    have hne13 : pair 0 1 ≠ pair 0 3 := by intro h; have := congrFun h 1; revert this; decide
    have hne42 : pair 0 4 ≠ pair 0 2 := by intro h; have := congrFun h 1; revert this; decide
    have hne43 : pair 0 4 ≠ pair 0 3 := by intro h; have := congrFun h 1; revert this; decide
    have hne23 : pair 0 2 ≠ pair 0 3 := by intro h; have := congrFun h 1; revert this; decide
    simp only [H4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hne14, hne12, hne13, hne42, hne43, hne23, or_self, not_false_eq_true,
      Finset.sum_singleton] at h1
    have hn4 : pair 0 4 = -pair 0 1 := by funext i; fin_cases i <;> decide
    have hn3 : pair 0 3 = -pair 0 2 := by funext i; fin_cases i <;> decide
    rw [hn4, hn3, hac_neg_norm, hac_neg_norm, hac2] at h1
    linarith
  -- Exact 1-line SOS identity!
  have hsos :
      2 * r0 ^ 2 * r2 ^ 2 + 2 * (r1 * r0 - r2 * r1) ^ 2 +
        (1 / 4 : ℝ) * (r0 ^ 4 + r1 ^ 4 + r2 ^ 4) -
        (5 / 28 : ℝ) * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2) ^ 2 =
      (1 / 14 : ℝ) * (r1 ^ 2 - 5 * r0 * r2) ^ 2 +
        (23 / 14 : ℝ) * (r1 * r0 - r1 * r2) ^ 2 +
        (1 / 14 : ℝ) * (r0 ^ 2 - r2 ^ 2) ^ 2 := by ring
  rw [hA, hB]
  nlinarith [sq_nonneg (r1 ^ 2 - 5 * r0 * r2), sq_nonneg (r1 * r0 - r1 * r2),
    sq_nonneg (r0 ^ 2 - r2 ^ 2)]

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

private lemma extraG_neg_norm (g : F2 → ℂ) (h : F2) : ‖ac g (-h)‖ ^ 2 = ‖ac g h‖ ^ 2 := by
  have hstar : ac g (-h) = star (ac g h) := by
    unfold ac; rw [star_sum]
    exact Fintype.sum_equiv (Equiv.addRight (-h))
      (fun x => g (x + -h) * star (g x))
      (fun y => star (g (y + h) * star (g y)))
      fun x => by
        change g (x + -h) * star (g x) = star (g (x + -h + h) * star (g (x + -h)))
        rw [neg_add_cancel_right, star_mul, star_star]
  rw [hstar, norm_star]

private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

private lemma extraG_eq_two_mul_halfShifts (g : F2 → ℂ) :
    extraG g = 2 * (halfShiftsNat.map fun h => ‖ac g (f2OfNat h)‖ ^ 2).sum := by
  let Hpos : Finset F2 := (halfShiftsNat.map f2OfNat).toFinset
  let Hneg : Finset F2 := Hpos.image (-·)
  have hdisj : Disjoint Hpos Hneg := by decide
  have hunion : Hpos ∪ Hneg = Finset.univ.erase (0 : F2) := by decide
  have hnodup : (halfShiftsNat.map f2OfNat).Nodup := by decide
  have hsum_pos : ∑ h ∈ Hpos, ‖ac g h‖ ^ 2 =
      (halfShiftsNat.map fun h => ‖ac g (f2OfNat h)‖ ^ 2).sum := by
    rw [List.sum_toFinset _ hnodup, List.map_map]; rfl
  have hsum_neg : ∑ h ∈ Hneg, ‖ac g h‖ ^ 2 = ∑ h ∈ Hpos, ‖ac g h‖ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun h _ => extraG_neg_norm g h
  unfold extraG
  rw [← hunion, Finset.sum_union hdisj, hsum_neg, hsum_pos]
  ring

/-! ### Section 4a: Fast list helpers, PF12 phase-free SOS checker, and soundness -/

private def getDNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDNat xs n

private def getDInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDInt xs n

private def getDRow : List (List Int) → Nat → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDRow xs n

private def dotAcc (acc : Int) : List Int → List Int → Int
  | x :: xs, y :: ys => dotAcc (acc + x * y) xs ys
  | _, _ => acc

private def dotInt (xs ys : List Int) : Int := dotAcc 0 xs ys

private lemma dotAcc_add (a b : Int) (xs ys : List Int) :
    dotAcc (a + b) xs ys = a + dotAcc b xs ys := by
  induction xs generalizing ys a b with
  | nil => simp [dotAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotAcc]
    | cons y ys =>
      simp only [dotAcc, add_assoc]
      exact ih a (b + x * y) ys

private lemma dotInt_eq_sum_range (xs ys : List Int) (K : Nat)
    (hx : xs.length ≤ K) (hy : ys.length ≤ K) :
    dotInt xs ys = ∑ k ∈ Finset.range K, getDInt xs k * getDInt ys k := by
  unfold dotInt
  induction xs generalizing ys K with
  | nil =>
    simp only [dotAcc, getDInt, zero_mul, Finset.sum_const_zero]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [dotAcc, getDInt, mul_zero, Finset.sum_const_zero]
    | cons y ys =>
      cases K with
      | zero => simp at hx
      | succ K' =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hx hy
        rw [Finset.sum_range_succ']
        simp only [dotAcc, zero_add, getDInt]
        have h1 : dotAcc (x * y + 0) xs ys = x * y + dotAcc 0 xs ys := dotAcc_add (x * y) 0 xs ys
        rw [add_zero] at h1
        rw [h1, ih ys K' hx hy, add_comm]

private lemma dotInt_comm (xs ys : List Int) : dotInt xs ys = dotInt ys xs := by
  let K := max xs.length ys.length
  rw [dotInt_eq_sum_range xs ys K (le_max_left _ _) (le_max_right _ _),
    dotInt_eq_sum_range ys xs K (le_max_right _ _) (le_max_left _ _)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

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

private def pairIdx (m i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * m - a * (a - 1) / 2 + (b - a)

private def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let a1 := min a b; let b1 := max a b
  let c1 := min c d; let d1 := max c d
  let a2 := min a1 c1; let c2 := max a1 c1
  let b2 := min b1 d1; let d2 := max b1 d1
  let b3 := min b2 c2; let c3 := max b2 c2
  (a2, b3, c3, d2)

private def tups4 (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range m).flatMap fun a =>
    (List.range (m - a)).flatMap fun db =>
      let b := a + db
      (List.range (m - b)).flatMap fun dc =>
        let c := b + dc
        (List.range (m - c)).map fun dd => (a, b, c, c + dd)

private def matchPairs (t : Nat × Nat × Nat × Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  let (a, b, c, d) := t
  ([((a, b), (c, d)), ((c, d), (a, b)),
    ((a, c), (b, d)), ((b, d), (a, c)),
    ((a, d), (b, c)), ((b, c), (a, d))]).dedup

private def shiftPairs (pts : List Nat) (h : Nat) : List (Nat × Nat) :=
  let ps := pts.zipIdx
  ps.flatMap fun (pi, i) =>
    (ps.filter fun (pj, _) => subF2Nat pi pj == h).map fun (_, j) => (i, j)

private def allRangeAux (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, k + 1 => if f i then allRangeAux f (i + 1) k else false

private lemma allRangeAux_eq_true (f : Nat → Bool) (i k : Nat) :
    allRangeAux f i k = true ↔ ∀ j < k, f (i + j) = true := by
  induction k generalizing i with
  | zero => simp [allRangeAux]
  | succ k ih =>
    simp only [allRangeAux]
    constructor
    · intro h
      have hfi : f i = true := by
        cases hfi' : f i <;> simp [hfi'] at h ⊢
      rw [if_pos hfi] at h
      have hrest := (ih (i + 1)).mp h
      intro j hj
      cases j with
      | zero => simpa using hfi
      | succ j' =>
        have := hrest j' (Nat.lt_of_succ_lt_succ hj)
        rwa [Nat.add_right_comm] at this
    · intro hall
      have hfi : f i = true := by simpa using hall 0 (Nat.zero_lt_succ k)
      rw [if_pos hfi]
      refine (ih (i + 1)).mpr fun j hj => ?_
      have := hall (j + 1) (Nat.succ_lt_succ hj)
      rwa [Nat.add_right_comm]

private def allTups4 (m : Nat) (f : Nat × Nat × Nat × Nat → Bool) : Bool :=
  allRangeAux (fun a =>
    allRangeAux (fun db =>
      let b := a + db
      allRangeAux (fun dc =>
        let c := b + dc
        allRangeAux (fun dd => f (a, b, c, c + dd)) 0 (m - c))
      0 (m - b))
    0 (m - a)) 0 m

private def pf12Check (pts : List Nat) (p_num q_den S : Nat) (vecs : List (List Int)) : Bool :=
  ptsValid pts && q_den > 0 && S > 0 &&
  let m := pts.length
  let L : Int := 4 * (q_den : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let sps := halfShiftsNat.map (shiftPairs pts)
  allTups4 m fun t =>
    let (a, b, c, d) := t
    let diagC : Int :=
      if a == b && b == c && c == d then (q_den : Int) - 4 * (p_num : Int)
      else if a == b && b < c && c == d then -(8 * (p_num : Int))
      else 0
    let shiftC : Int := sps.foldl (fun acc vp =>
      match vp with
      | [(i, j)] => acc + (if sort4 i i j j == t then 2 * L else 0)
      | [(i, j), (k, l)] =>
          acc + (if sort4 i i j j == t then 2 * L else 0)
              + (if sort4 k k l l == t then 2 * L else 0)
              + (if sort4 i j k l == t then -(4 * L) else 0)
      | _ => acc) 0
    let target : Int := S2 * (diagC + shiftC)
    let sosC : Int := (matchPairs t).foldl (fun acc ((p0, p1), (q0, q1)) =>
      let ip := pairIdx m p0 p1
      let iq := pairIdx m q0 q1
      acc + vecs.foldl (fun a2 v => a2 + getDInt v ip * getDInt v iq) 0) 0
    sosC <= target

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

private lemma mem_tups4_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ tups4 m ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < m := by
  unfold tups4
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, ha, db, hdb, dc, hdc, dd, hdd, heq⟩
    cases heq; dsimp; omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨t.1, by omega, t.2.1 - t.1, by omega, t.2.2.1 - t.2.1, by omega,
      t.2.2.2 - t.2.2.1, by omega, ?_⟩
    rcases t with ⟨a, b, c, d⟩; dsimp only at *
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

private lemma nodup_tups4 (m : Nat) : (tups4 m).Nodup := by
  unfold tups4
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun db _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun dc _ => List.Nodup.map (fun d1 d2 h => by
          have := congrArg (fun x => x.2.2.2) h; dsimp at this; omega) List.nodup_range, ?_⟩
      refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun dc1 _ dc2 _ hne => ?_
      intro t ht1 ht2
      simp only [List.mem_map, List.mem_range] at ht1 ht2
      rcases ht1 with ⟨_, _, rfl⟩; rcases ht2 with ⟨_, _, h⟩
      have := congrArg (fun x => x.2.2.1) h; dsimp at this; omega
    · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun db1 _ db2 _ hne => ?_
      intro t ht1 ht2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ht1 ht2
      rcases ht1 with ⟨_, _, _, _, rfl⟩; rcases ht2 with ⟨_, _, _, _, h⟩
      have := congrArg (fun x => x.2.1) h; dsimp at this; omega
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun a1 _ a2 _ hne => ?_
    intro t ht1 ht2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ht1 ht2
    rcases ht1 with ⟨_, _, _, _, _, _, rfl⟩; rcases ht2 with ⟨_, _, _, _, _, _, h⟩
    have := congrArg Prod.fst h; dsimp at this; exact hne this.symm

private lemma mon4_sort4 (r : Nat → ℝ) (a b c d : Nat) :
    let t := sort4 a b c d
    r t.1 * r t.2.1 * r t.2.2.1 * r t.2.2.2 = r a * r b * r c * r d := by
  dsimp only [sort4]
  simp only [Nat.min_def, Nat.max_def]
  split_ifs <;> ring

private lemma sort4_sorted (a b c d : Nat) :
    let t := sort4 a b c d
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 := by
  dsimp only [sort4]; omega

private lemma sort4_lt (m a b c d : Nat) (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) :
    (sort4 a b c d).2.2.2 < m := by
  dsimp only [sort4]; omega

private lemma sort4_mem_tups4 (m a b c d : Nat) (ha : a < m) (hb : b < m) (hc : c < m)
    (hd : d < m) : sort4 a b c d ∈ tups4 m := by
  rw [mem_tups4_iff]
  have hs := sort4_sorted a b c d
  exact ⟨hs.1, hs.2.1, hs.2.2, sort4_lt m a b c d ha hb hc hd⟩

private lemma mem_matchPairs_iff (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (p0 p1 q0 q1 : Nat) (hp : p0 ≤ p1) (hq : q0 ≤ q1) :
    ((p0, p1), (q0, q1)) ∈ matchPairs (a, b, c, d) ↔ sort4 p0 p1 q0 q1 = (a, b, c, d) := by
  unfold matchPairs
  rw [List.mem_dedup]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
    (unfold sort4; simp only [Prod.mk.injEq]; omega)
  · intro h
    unfold sort4 at h
    have h1 : min p0 p1 = p0 := min_eq_left hp
    have h2 : max p0 p1 = p1 := max_eq_right hp
    have h3 : min q0 q1 = q0 := min_eq_left hq
    have h4 : max q0 q1 = q1 := max_eq_right hq
    rw [h1, h2, h3, h4] at h
    simp only [Nat.min_def, Nat.max_def] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;>
      first | (simp; done)
            | (right; right; right; right; left; exact ⟨by omega, by omega⟩)
            | (right; right; right; right; right; exact ⟨by omega, by omega⟩)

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

private lemma shiftPairs_spec (pts : List Nat) (h : Nat) :
    ∀ p : Nat × Nat, p ∈ shiftPairs pts h ↔
      p.1 < pts.length ∧ p.2 < pts.length ∧ subF2Nat (getDNat pts p.1) (getDNat pts p.2) = h := by
  intro p
  unfold shiftPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨pi, i⟩, hi, ⟨pj, j⟩, ⟨hj, hsub⟩, heq⟩
    cases heq
    rcases (mem_zipIdx_iff pts pi i).mp hi with ⟨hlt_i, hpi⟩
    rcases (mem_zipIdx_iff pts pj j).mp hj with ⟨hlt_j, hpj⟩
    refine ⟨hlt_i, hlt_j, ?_⟩
    rw [getDNat_eq_getElem pts i hlt_i, getDNat_eq_getElem pts j hlt_j, hpi, hpj]
    exact hsub
  · rintro ⟨hi, hj, hsub⟩
    refine ⟨(pts[p.1], p.1), (mem_zipIdx_iff pts _ p.1).mpr ⟨hi, rfl⟩,
      (pts[p.2], p.2), ⟨(mem_zipIdx_iff pts _ p.2).mpr ⟨hj, rfl⟩, ?_⟩, by cases p; rfl⟩
    dsimp only
    rwa [← getDNat_eq_getElem pts p.1 hi, ← getDNat_eq_getElem pts p.2 hj]

private lemma shiftPairs_nodup (pts : List Nat) (h : Nat) : (shiftPairs pts h).Nodup := by
  unfold shiftPairs
  have hnd_z : (pts.zipIdx).Nodup := nodup_zipIdx pts
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · refine List.Nodup.map_on (fun a ha b hb hab => ?_) (hnd_z.filter _)
    rcases a with ⟨pa, ja⟩; rcases b with ⟨pb, jb⟩
    dsimp only at hab
    have h2 : ja = jb := (Prod.mk.inj hab).2
    subst h2
    rcases (mem_zipIdx_iff pts pa ja).mp (List.mem_filter.mp ha).1 with ⟨hlt_a, hpa⟩
    rcases (mem_zipIdx_iff pts pb ja).mp (List.mem_filter.mp hb).1 with ⟨_, hpb⟩
    exact Prod.ext (hpa.symm.trans hpb) rfl
  · refine List.Nodup.pairwise_of_forall_ne hnd_z fun x hx y hy hne => ?_
    intro p hp1 hp2
    simp only [List.mem_map, List.mem_filter] at hp1 hp2
    rcases hp1 with ⟨a, _, rfl⟩; rcases hp2 with ⟨b, _, hEq⟩
    rcases x with ⟨px, ix⟩; rcases y with ⟨py, iy⟩
    dsimp only at hEq
    have h1 : ix = iy := (Prod.mk.inj hEq).1.symm
    subst h1
    rcases (mem_zipIdx_iff pts px ix).mp hx with ⟨_, hpx⟩
    rcases (mem_zipIdx_iff pts py ix).mp hy with ⟨_, hpy⟩
    exact hne (Prod.ext (hpx.symm.trans hpy) rfl)

private lemma ac_eq_sum_shiftPairs (pts : List Nat) (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) (h : Nat) (hh : h < 25) :
    ac g (f2OfNat h) =
      ((shiftPairs pts h).map fun p =>
        g (f2OfNat (getDNat pts p.1)) * star (g (f2OfNat (getDNat pts p.2)))).sum := by
  let S := setOfPts pts
  have hac : ac g (f2OfNat h) = ∑ x ∈ S, g (x + f2OfNat h) * star (g x) := by
    unfold ac
    symm
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by simp [hsupp x hx]
  have h1 : ∑ x ∈ S, g (x + f2OfNat h) * star (g x) =
      ∑ x ∈ S, ∑ y ∈ S, if y - x = f2OfNat h then g y * star (g x) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxh : x + f2OfNat h ∈ S
    · rw [Finset.sum_eq_single (x + f2OfNat h)]
      · rw [if_pos (by abel)]
      · intro y _ hy
        have hne : y - x ≠ f2OfNat h := fun heq => hy (by rw [← heq]; abel)
        rw [if_neg hne]
      · intro hnot; exact absurd hxh hnot
    · rw [hsupp _ hxh, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y - x ≠ f2OfNat h := fun heq => hxh (by
        have : x + f2OfNat h = y := by rw [← heq]; abel
        rwa [this])
      rw [if_neg hne]
  rw [hac, h1]
  dsimp only [S]
  rw [sum_setOfPts pts hnd hlt]
  simp_rw [sum_setOfPts pts hnd hlt]
  rw [Finset.sum_comm]
  have hcond : ∀ i ∈ Finset.range pts.length, ∀ j ∈ Finset.range pts.length,
      (f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = f2OfNat h) ↔
        (subF2Nat (getDNat pts i) (getDNat pts j) = h) := by
    intro i hi j hj
    have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (Finset.mem_range.mp hi))
    have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (Finset.mem_range.mp hj))
    constructor
    · intro heq
      have := congrArg natOfF2 heq
      rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj,
        natOfF2_f2OfNat _ hh] at this
      exact this
    · intro heq
      apply natOfF2_inj
      rw [← subF2Nat_spec, natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj,
        natOfF2_f2OfNat _ hh]
      exact heq
  have hsum_filt :
      (∑ i ∈ Finset.range pts.length, ∑ j ∈ Finset.range pts.length,
        if f2OfNat (getDNat pts i) - f2OfNat (getDNat pts j) = f2OfNat h then
          g (f2OfNat (getDNat pts i)) * star (g (f2OfNat (getDNat pts j)))
        else 0) =
      ∑ p ∈ (shiftPairs pts h).toFinset,
        g (f2OfNat (getDNat pts p.1)) * star (g (f2OfNat (getDNat pts p.2))) := by
    rw [← Finset.sum_product']
    have hsub : (shiftPairs pts h).toFinset =
        (Finset.range pts.length ×ˢ Finset.range pts.length).filter
          fun p => subF2Nat (getDNat pts p.1) (getDNat pts p.2) = h := by
      ext p
      simp only [List.mem_toFinset, shiftPairs_spec, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, and_assoc]
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    by_cases hc : subF2Nat (getDNat pts p.1) (getDNat pts p.2) = h
    · have hc' := (hcond p.1 hp1 p.2 hp2).mpr hc
      simp [hc, hc']
    · have hc' : ¬(f2OfNat (getDNat pts p.1) - f2OfNat (getDNat pts p.2) = f2OfNat h) :=
        fun h' => hc ((hcond p.1 hp1 p.2 hp2).mp h')
      simp [hc, hc']
  rw [hsum_filt, List.sum_toFinset _ (shiftPairs_nodup pts h)]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma allTups4_spec (m : Nat) (f : Nat × Nat × Nat × Nat → Bool)
    (h : allTups4 m f = true) : ∀ t ∈ tups4 m, f t = true := by
  unfold allTups4 at h
  rw [allRangeAux_eq_true] at h
  intro t ht
  rw [mem_tups4_iff] at ht
  rcases t with ⟨a, b, c, d⟩; dsimp only at ht
  have h1 := h a (by omega)
  simp only [Nat.zero_add] at h1
  rw [allRangeAux_eq_true] at h1
  have h2 := h1 (b - a) (by omega)
  simp only [Nat.zero_add] at h2
  rw [allRangeAux_eq_true] at h2
  have h3 := h2 (c - b) (by omega)
  simp only [Nat.zero_add] at h3
  rw [allRangeAux_eq_true] at h3
  have h4 := h3 (d - c) (by omega)
  simp only [Nat.zero_add] at h4
  have hab : a + (b - a) = b := by omega
  have hbc : b + (c - b) = c := by omega
  have hcd : c + (d - c) = d := by omega
  simpa only [hab, hbc, hcd] using h4

private lemma pf12_of_check (pts : List Nat) (p_num q_den S : Nat) (vecs : List (List Int))
    (hchk : pf12Check pts p_num q_den S vecs = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  unfold pf12Check at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hpre, hall0⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hS_b⟩
  rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hvalid, hq_b⟩
  have hq_pos : q_den > 0 := of_decide_eq_true hq_b
  have hS_pos : S > 0 := of_decide_eq_true hS_b
  have hall := allTups4_spec pts.length _ hall0
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let r : Nat → ℝ := fun i => ‖g (f2OfNat (getDNat pts i))‖
  let mon : Nat × Nat × Nat × Nat → ℝ := fun t => r t.1 * r t.2.1 * r t.2.2.1 * r t.2.2.2
  have hr_nn : ∀ i, 0 ≤ r i := fun _ => norm_nonneg _
  have hmon_nn : ∀ t, 0 ≤ mon t := fun t => by
    dsimp only [mon]; exact mul_nonneg (mul_nonneg (mul_nonneg (hr_nn _) (hr_nn _)) (hr_nn _)) (hr_nn _)
  -- Step 1: Express Aval, Bval, and lower-bound extraG as sums of mon t over t in tups4 m
  let E := setOfPts pts
  have hA : Aval g = ∑ i ∈ Finset.range m, r i ^ 2 := by
    have hsub : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt]
  have hB : Bval g = ∑ i ∈ Finset.range m, r i ^ 4 := by
    have hsub : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
      Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
  let L : Int := 4 * (q_den : Int)
  let sps := halfShiftsNat.map (shiftPairs pts)
  let diagC : Nat × Nat × Nat × Nat → Int := fun t =>
    let (a, b, c, d) := t
    if a == b && b == c && c == d then (q_den : Int) - 4 * (p_num : Int)
    else if a == b && b < c && c == d then -(8 * (p_num : Int))
    else 0
  let shiftTerm : List (Nat × Nat) → Nat × Nat × Nat × Nat → Int := fun vp t =>
    match vp with
    | [(i, j)] => if sort4 i i j j == t then 2 * L else 0
    | [(i, j), (k, l)] =>
        (if sort4 i i j j == t then 2 * L else 0) +
        (if sort4 k k l l == t then 2 * L else 0) +
        (if sort4 i j k l == t then -(4 * L) else 0)
    | _ => 0
  let shiftC : Nat × Nat × Nat × Nat → Int := fun t =>
    (sps.map fun vp => shiftTerm vp t).sum
  -- Prove 1) q_den * Bval g - 4 * p_num * Aval g ^ 2 = sum_{t in tups4 m} diagC t * mon t
  have hdiag_eq :
      (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 =
        ((tups4 m).map fun t => (diagC t : ℝ) * mon t).sum := by
    have hA2 : Aval g ^ 2 = (∑ i ∈ Finset.range m, r i ^ 4) +
        2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then r i ^ 2 * r j ^ 2 else 0 := by
      rw [hA, sq, Finset.sum_mul]
      have hexp : (∑ i ∈ Finset.range m, r i ^ 2 * ∑ j ∈ Finset.range m, r j ^ 2) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, r i ^ 2 * r j ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hexp]
      have hsplit : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
          r i ^ 2 * r j ^ 2 =
            (if i = j then r i ^ 4 else 0) +
            (if i < j then r i ^ 2 * r j ^ 2 else 0) +
            (if j < i then r i ^ 2 * r j ^ 2 else 0) := by
        intro i _ j _
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
        · simp; ring
        · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]
      calc ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, r i ^ 2 * r j ^ 2
          = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
              ((if i = j then r i ^ 4 else 0) +
               (if i < j then r i ^ 2 * r j ^ 2 else 0) +
               (if j < i then r i ^ 2 * r j ^ 2 else 0)) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit i hi j hj
        _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then r i ^ 4 else 0) +
            (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then r i ^ 2 * r j ^ 2 else 0) +
            (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then r i ^ 2 * r j ^ 2 else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ i ∈ Finset.range m, r i ^ 4) +
            2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then r i ^ 2 * r j ^ 2 else 0 := by
            have hd : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i = j then r i ^ 4 else 0) =
                ∑ i ∈ Finset.range m, r i ^ 4 :=
              Finset.sum_congr rfl fun i hi => by simp [hi]
            have hsym : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if j < i then r i ^ 2 * r j ^ 2 else 0) =
                ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, if i < j then r i ^ 2 * r j ^ 2 else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                split_ifs <;> ring
            rw [hd, hsym]; ring
    rw [hB, hA2, ← List.sum_toFinset _ (nodup_tups4 m)]
    -- Partition tups4 m into a=b=c=d, a=b<c=d, and rest!
    let T1 : Finset (Nat × Nat × Nat × Nat) :=
      (Finset.range m).image fun i => (i, i, i, i)
    let T2 : Finset (Nat × Nat × Nat × Nat) :=
      ((Finset.range m ×ˢ Finset.range m).filter fun p => p.1 < p.2).image
        fun p => (p.1, p.1, p.2, p.2)
    have hT1_sub : T1 ⊆ (tups4 m).toFinset := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      rw [List.mem_toFinset, mem_tups4_iff]; simp only [Finset.mem_range] at hi; dsimp only; omega
    have hT2_sub : T2 ⊆ (tups4 m).toFinset := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [List.mem_toFinset, mem_tups4_iff]; dsimp only; omega
    have hdisj : Disjoint T1 T2 := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨p, hp, heq⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Prod.mk.injEq] at heq; omega
    have hzero : ∀ t ∈ (tups4 m).toFinset, t ∉ T1 ∪ T2 → (diagC t : ℝ) * mon t = 0 := by
      intro t ht hnot
      rw [List.mem_toFinset, mem_tups4_iff] at ht
      rcases t with ⟨a, b, c, d⟩; dsimp only at ht
      have h1 : ¬(a = b ∧ b = c ∧ c = d) := by
        intro ⟨hab, hbc, hcd⟩; apply hnot; apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), by
          subst hab; subst hbc; subst hcd; rfl⟩
      have h2 : ¬(a = b ∧ b < c ∧ c = d) := by
        intro ⟨hab, hbc, hcd⟩; apply hnot; apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(a, c), ?_, by subst hab; subst hcd; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hd0 : diagC (a, b, c, d) = 0 := by
        dsimp only [diagC]
        split_ifs with c1 c2
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at c1; exact h1 ⟨c1.1.1, c1.1.2, c1.2⟩
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c2
          exact h2 ⟨c2.1.1, c2.1.2, c2.2⟩
        · rfl
      rw [hd0]; simp
    rw [← Finset.sum_subset (Finset.union_subset hT1_sub hT2_sub) hzero, Finset.sum_union hdisj]
    have hsumT1 : ∑ t ∈ T1, (diagC t : ℝ) * mon t =
        ((q_den : ℝ) - 4 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, r i ^ 4 := by
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [diagC, mon]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      push_cast; ring
    have hsumT2 : ∑ t ∈ T2, (diagC t : ℝ) * mon t =
        -(8 * (p_num : ℝ)) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          if i < j then r i ^ 2 * r j ^ 2 else 0 := by
      rw [Finset.sum_image (fun p _ q _ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2.1)]
      rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hne : ¬(i = j) := ne_of_lt hij
        have hd : diagC (i, i, j, j) = -(8 * (p_num : Int)) := by
          dsimp only [diagC]; simp [hne, hij]
        simp only [hij, ↓reduceIte, hd]; dsimp only [mon]; push_cast; ring
      · simp [hij]
    rw [hsumT1, hsumT2]; ring
  -- Prove 2) 4 * q_den * extraG g >= sum_{t in tups4 m} shiftC t * mon t
  have hshift_lb :
      ((tups4 m).map fun t => (shiftC t : ℝ) * mon t).sum ≤ (L : ℝ) * extraG g := by
    -- Swap sums: sum_t (sum_{vp in sps} shiftTerm vp t) * mon t = sum_{vp in sps} sum_t shiftTerm vp t * mon t
    have hswap : ∀ (ls : List (List (Nat × Nat))),
        ((tups4 m).map fun t => ((ls.map fun vp => shiftTerm vp t).sum : ℝ) * mon t).sum =
          (ls.map fun vp => ((tups4 m).map fun t => (shiftTerm vp t : ℝ) * mon t).sum).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons vp ls ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
        rw [← ih]
        have hadd : ∀ (l : List (Nat × Nat × Nat × Nat)) (f1 f2 : Nat × Nat × Nat × Nat → ℝ),
            (l.map fun t => f1 t + f2 t).sum = (l.map f1).sum + (l.map f2).sum := by
          intro l f1 f2; induction l with | nil => simp | cons x l ih2 => simp [ih2]; ring
        exact hadd (tups4 m) _ _
    have hshift_cast : ∀ t, (shiftC t : ℝ) = ((sps.map fun vp => (shiftTerm vp t : ℝ))).sum := by
      intro t; dsimp only [shiftC]
      induction sps with | nil => simp | cons x xs ih => simp [ih]
    have hstep1 : ((tups4 m).map fun t => (shiftC t : ℝ) * mon t).sum =
        (halfShiftsNat.map fun h =>
          ((tups4 m).map fun t => (shiftTerm (shiftPairs pts h) t : ℝ) * mon t).sum).sum := by
      have h1 : ((tups4 m).map fun t => (shiftC t : ℝ) * mon t).sum =
          (sps.map fun vp => ((tups4 m).map fun t => (shiftTerm vp t : ℝ) * mon t).sum).sum := by
        simpa [shiftC] using hswap sps
      rw [h1]; dsimp only [sps]; rw [List.map_map]; rfl
    rw [hstep1, extraG_eq_two_mul_halfShifts]
    have hmul_sum : (L : ℝ) * (2 * (halfShiftsNat.map fun h => ‖ac g (f2OfNat h)‖ ^ 2).sum) =
        (halfShiftsNat.map fun h => (2 * (L : ℝ)) * ‖ac g (f2OfNat h)‖ ^ 2).sum := by
      have haux : ∀ (l : List Nat) (c : ℝ) (f : Nat → ℝ),
          c * (l.map f).sum = (l.map fun x => c * f x).sum := by
        intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, mul_add]
      rw [← mul_assoc, mul_comm (L : ℝ) 2, haux]
    rw [hmul_sum]
    have hlist_le : ∀ (l : List Nat) (f1 f2 : Nat → ℝ),
        (∀ x ∈ l, f1 x ≤ f2 x) → (l.map f1).sum ≤ (l.map f2).sum := by
      intro l f1 f2 hle
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle a (List.mem_cons_self ..)) (ih fun x hx => hle x (List.mem_cons_of_mem _ hx))
    refine hlist_le halfShiftsNat _ _ fun h hh => ?_
    have hh25 : h < 25 := by
      have : ∀ x ∈ halfShiftsNat, x < 25 := by decide
      exact this h hh
    have hsum_ind : ∀ (t0 : Nat × Nat × Nat × Nat), t0 ∈ tups4 m →
        ((tups4 m).map fun t => (if t0 == t then (1 : ℝ) else 0) * mon t).sum = mon t0 := by
      intro t0 ht0
      rw [← List.sum_toFinset _ (nodup_tups4 m)]
      rw [Finset.sum_eq_single t0]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (List.mem_toFinset.mpr ht0) hnot
    have hac_eq := ac_eq_sum_shiftPairs pts hnd hlt g hsupp h hh25
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; positivity
    generalize hvp : shiftPairs pts h = vp at hac_eq ⊢
    cases vp with
    | nil =>
      have : ((tups4 m).map fun t => (shiftTerm [] t : ℝ) * mon t).sum = 0 := by
        simp [shiftTerm]
      rw [this]; positivity
    | cons p1 rest1 =>
      cases rest1 with
      | nil =>
        have hp1 : p1 ∈ shiftPairs pts h := by rw [hvp]; exact List.mem_cons_self ..
        have hp1_lt := (shiftPairs_spec pts h p1).mp hp1
        have ht0 : sort4 p1.1 p1.1 p1.2 p1.2 ∈ tups4 m :=
          sort4_mem_tups4 m p1.1 p1.1 p1.2 p1.2 hp1_lt.1 hp1_lt.1 hp1_lt.2.1 hp1_lt.2.1
        have hval : ((tups4 m).map fun t => (shiftTerm [p1] t : ℝ) * mon t).sum =
            2 * (L : ℝ) * mon (sort4 p1.1 p1.1 p1.2 p1.2) := by
          have hrew : ∀ t, (shiftTerm [p1] t : ℝ) * mon t =
              2 * (L : ℝ) * ((if sort4 p1.1 p1.1 p1.2 p1.2 == t then (1 : ℝ) else 0) * mon t) := by
            intro t; dsimp only [shiftTerm]; split_ifs <;> simp [mul_assoc]
          have hmul : ∀ (l : List (Nat × Nat × Nat × Nat)) (c : ℝ) (f : Nat × Nat × Nat × Nat → ℝ),
              (l.map fun t => c * f t).sum = c * (l.map f).sum := by
            intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, mul_add]
          simp_rw [hrew]; rw [hmul, hsum_ind _ ht0]
        rw [hval]; dsimp only [mon]; rw [mon4_sort4]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hac_eq
        rw [hac_eq, norm_mul, norm_star, mul_pow]
        dsimp only [r]; apply le_of_eq; ring
      | cons p2 rest2 =>
        cases rest2 with
        | nil =>
          have hp1 : p1 ∈ shiftPairs pts h := by rw [hvp]; exact List.mem_cons_self ..
          have hp2 : p2 ∈ shiftPairs pts h := by
            rw [hvp]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hp1_lt := (shiftPairs_spec pts h p1).mp hp1
          have hp2_lt := (shiftPairs_spec pts h p2).mp hp2
          have ht1 : sort4 p1.1 p1.1 p1.2 p1.2 ∈ tups4 m :=
            sort4_mem_tups4 m _ _ _ _ hp1_lt.1 hp1_lt.1 hp1_lt.2.1 hp1_lt.2.1
          have ht2 : sort4 p2.1 p2.1 p2.2 p2.2 ∈ tups4 m :=
            sort4_mem_tups4 m _ _ _ _ hp2_lt.1 hp2_lt.1 hp2_lt.2.1 hp2_lt.2.1
          have ht3 : sort4 p1.1 p1.2 p2.1 p2.2 ∈ tups4 m :=
            sort4_mem_tups4 m _ _ _ _ hp1_lt.1 hp1_lt.2.1 hp2_lt.1 hp2_lt.2.1
          have hval : ((tups4 m).map fun t => (shiftTerm [p1, p2] t : ℝ) * mon t).sum =
              2 * (L : ℝ) * (r p1.1 * r p1.2 - r p2.1 * r p2.2) ^ 2 := by
            have hrew : ∀ t, (shiftTerm [p1, p2] t : ℝ) * mon t =
                2 * (L : ℝ) * ((if sort4 p1.1 p1.1 p1.2 p1.2 == t then (1 : ℝ) else 0) * mon t) +
                2 * (L : ℝ) * ((if sort4 p2.1 p2.1 p2.2 p2.2 == t then (1 : ℝ) else 0) * mon t) +
                -(4 * (L : ℝ)) * ((if sort4 p1.1 p1.2 p2.1 p2.2 == t then (1 : ℝ) else 0) * mon t) := by
              intro t; dsimp only [shiftTerm]; push_cast
              split_ifs <;> simp <;> ring
            have hadd : ∀ (l : List (Nat × Nat × Nat × Nat)) (f1 f2 : Nat × Nat × Nat × Nat → ℝ),
                (l.map fun t => f1 t + f2 t).sum = (l.map f1).sum + (l.map f2).sum := by
              intro l f1 f2; induction l with | nil => simp | cons a l ih => simp [ih]; ring
            have hmul : ∀ (l : List (Nat × Nat × Nat × Nat)) (c : ℝ) (f : Nat × Nat × Nat × Nat → ℝ),
                (l.map fun t => c * f t).sum = c * (l.map f).sum := by
              intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, mul_add]
            simp_rw [hrew]; rw [hadd, hadd, hmul, hmul, hmul,
              hsum_ind _ ht1, hsum_ind _ ht2, hsum_ind _ ht3]
            dsimp only [mon]; rw [mon4_sort4, mon4_sort4, mon4_sort4]; ring
          rw [hval]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hac_eq
          rw [hac_eq]
          set z1 := g (f2OfNat (getDNat pts p1.1)) * star (g (f2OfNat (getDNat pts p1.2)))
          set z2 := g (f2OfNat (getDNat pts p2.1)) * star (g (f2OfNat (getDNat pts p2.2)))
          have hz1 : ‖z1‖ = r p1.1 * r p1.2 := by simp [z1, r]
          have hz2 : ‖z2‖ = r p2.1 * r p2.2 := by simp [z2, r]
          have htri : |‖z1‖ - ‖z2‖| ≤ ‖z1 + z2‖ := by
            have := abs_norm_sub_norm_le z1 (-z2)
            simpa [sub_neg_eq_add, norm_neg] using this
          rw [hz1, hz2] at htri
          have hsq : (r p1.1 * r p1.2 - r p2.1 * r p2.2) ^ 2 ≤ ‖z1 + z2‖ ^ 2 := by
            have hnn1 := abs_nonneg (r p1.1 * r p1.2 - r p2.1 * r p2.2)
            have hnn2 := norm_nonneg (z1 + z2)
            have h1 : |r p1.1 * r p1.2 - r p2.1 * r p2.2| ^ 2 ≤ ‖z1 + z2‖ ^ 2 :=
              sq_le_sq' (by linarith) htri
            rwa [sq_abs] at h1
          nlinarith
        | cons p3 rest3 =>
          have : ((tups4 m).map fun t => (shiftTerm (p1 :: p2 :: p3 :: rest3) t : ℝ) * mon t).sum = 0 := by
            simp [shiftTerm]
          rw [this]; positivity
  -- Step 3: Show sum_{t in tups4 m} sosC t * mon t = sum_{v in vecs} (sum_{p in pairsList m} v[idx p] * r p.1 * r p.2)^2 >= 0!
  let sosC : Nat × Nat × Nat × Nat → Int := fun t =>
    ((matchPairs t).map fun pq =>
      let ip := pairIdx m pq.1.1 pq.1.2
      let iq := pairIdx m pq.2.1 pq.2.2
      (vecs.map fun v => getDInt v ip * getDInt v iq).sum).sum
  have hsos_nn : 0 ≤ ((tups4 m).map fun t => (sosC t : ℝ) * mon t).sum := by
    let F : (Nat × Nat) → (Nat × Nat) → ℝ := fun p q =>
      ((vecs.map fun v => (getDInt v (pairIdx m p.1 p.2) : ℝ) *
        (getDInt v (pairIdx m q.1 q.2) : ℝ)).sum) * (r p.1 * r p.2 * r q.1 * r q.2)
    have hgroup :
        ((tups4 m).map fun t => (sosC t : ℝ) * mon t).sum =
          ∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset, F p q := by
      rw [← List.sum_toFinset _ (nodup_tups4 m)]
      rw [← Finset.sum_product']
      have hfib := (Finset.sum_fiberwise_of_maps_to
        (s := (pairsList m).toFinset ×ˢ (pairsList m).toFinset)
        (t := (tups4 m).toFinset)
        (g := fun pq : (Nat × Nat) × (Nat × Nat) => sort4 pq.1.1 pq.1.2 pq.2.1 pq.2.2)
        (f := fun pq => F pq.1 pq.2)
        (fun pq hpq => by
          simp only [Finset.mem_product, List.mem_toFinset, mem_pairsList_iff] at hpq
          rw [List.mem_toFinset]
          exact sort4_mem_tups4 m _ _ _ _ (by omega) hpq.1.2 (by omega) hpq.2.2)).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [List.mem_toFinset, mem_tups4_iff] at ht
      have hset : ((pairsList m).toFinset ×ˢ (pairsList m).toFinset).filter
          (fun pq => sort4 pq.1.1 pq.1.2 pq.2.1 pq.2.2 = t) = (matchPairs t).toFinset := by
        ext ⟨⟨p0, p1⟩, ⟨q0, q1⟩⟩
        rcases t with ⟨a, b, c, d⟩; dsimp only at ht
        simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, mem_pairsList_iff]
        constructor
        · rintro ⟨⟨⟨hp1, _⟩, ⟨hq1, _⟩⟩, hsort⟩
          exact (mem_matchPairs_iff a b c d ht.1 ht.2.1 ht.2.2.1 p0 p1 q0 q1 hp1 hq1).mpr hsort
        · intro hmem
          have hmem' := hmem
          unfold matchPairs at hmem'
          rw [List.mem_dedup] at hmem'
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
          have hbd : p0 ≤ p1 ∧ p1 < m ∧ q0 ≤ q1 ∧ q1 < m := by
            rcases hmem' with (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
              ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
              ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;> omega
          exact ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩,
            (mem_matchPairs_iff a b c d ht.1 ht.2.1 ht.2.2.1 p0 p1 q0 q1 hbd.1 hbd.2.2.1).mp hmem⟩
      rw [hset, List.sum_toFinset _ (show (matchPairs t).Nodup from List.nodup_dedup _)]
      -- Rewrite RHS: sum_{pq in matchPairs t} F pq.1 pq.2 = (sosC t : ℝ) * mon t
      have hsum_cast : ∀ (l : List ((Nat × Nat) × (Nat × Nat))),
          (∀ pq ∈ l, sort4 pq.1.1 pq.1.2 pq.2.1 pq.2.2 = t) →
          (l.map fun pq => F pq.1 pq.2).sum =
            (((l.map fun pq =>
              (vecs.map fun v => getDInt v (pairIdx m pq.1.1 pq.1.2) *
                getDInt v (pairIdx m pq.2.1 pq.2.2)).sum).sum : Int) : ℝ) * mon t := by
        intro l hl
        induction l with
        | nil => simp
        | cons pq l ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
          rw [ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
          congr 1
          dsimp only [F]
          have hsort := hl pq (List.mem_cons_self ..)
          have hm : r pq.1.1 * r pq.1.2 * r pq.2.1 * r pq.2.2 = mon t := by
            rw [← hsort]; exact (mon4_sort4 r pq.1.1 pq.1.2 pq.2.1 pq.2.2).symm
          rw [hm]
          congr 1
          have hvc : ∀ (vs : List (List Int)),
              (vs.map fun v => (getDInt v (pairIdx m pq.1.1 pq.1.2) : ℝ) *
                (getDInt v (pairIdx m pq.2.1 pq.2.2) : ℝ)).sum =
              (((vs.map fun v => getDInt v (pairIdx m pq.1.1 pq.1.2) *
                getDInt v (pairIdx m pq.2.1 pq.2.2)).sum : Int) : ℝ) := by
            intro vs; induction vs with
            | nil => simp
            | cons v vs ihv => simp [ihv]
          exact hvc vecs
      exact (hsum_cast (matchPairs t) fun pq hpq => by
        have hmem := Finset.mem_filter.mp (hset.symm ▸ List.mem_toFinset.mpr hpq)
        exact hmem.2).symm
    rw [hgroup]
    -- Exchange sum over p, q with sum over v in vecs!
    have hexch : ∀ (vs : List (List Int)),
        (∑ p ∈ (pairsList m).toFinset, ∑ q ∈ (pairsList m).toFinset,
          ((vs.map fun v => (getDInt v (pairIdx m p.1 p.2) : ℝ) *
            (getDInt v (pairIdx m q.1 q.2) : ℝ)).sum) * (r p.1 * r p.2 * r q.1 * r q.2)) =
        (vs.map fun v =>
          (∑ p ∈ (pairsList m).toFinset, (getDInt v (pairIdx m p.1 p.2) : ℝ) * (r p.1 * r p.2)) ^ 2).sum := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
    rw [hexch]
    have hnn_list : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum := by
      intro l h; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.sum_cons]
        exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact hnn_list _ fun x hx => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact sq_nonneg _
  -- Step 4: Combine sosC t <= S^2 * (diagC t + shiftC t) for all t in tups4 m!
  have hle_all :
      ((tups4 m).map fun t => (sosC t : ℝ) * mon t).sum ≤
        (S : ℝ) ^ 2 * ((tups4 m).map fun t => ((diagC t : ℝ) + (shiftC t : ℝ)) * mon t).sum := by
    have hmul : (S : ℝ) ^ 2 * ((tups4 m).map fun t => ((diagC t : ℝ) + (shiftC t : ℝ)) * mon t).sum =
        ((tups4 m).map fun t => ((S : ℝ) ^ 2 * ((diagC t : ℝ) + (shiftC t : ℝ))) * mon t).sum := by
      have haux : ∀ (l : List (Nat × Nat × Nat × Nat)) (c : ℝ) (f : Nat × Nat × Nat × Nat → ℝ),
          c * (l.map f).sum = (l.map fun x => c * f x).sum := by
        intro l c f; induction l with | nil => simp | cons a l ih => simp [ih, mul_add]
      rw [haux]; congr 1; ext t; ring
    rw [hmul]
    have hlist_le : ∀ (l : List (Nat × Nat × Nat × Nat)) (f1 f2 : Nat × Nat × Nat × Nat → ℝ),
        (∀ x ∈ l, f1 x ≤ f2 x) → (l.map f1).sum ≤ (l.map f2).sum := by
      intro l f1 f2 hle; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle a (List.mem_cons_self ..)) (ih fun x hx => hle x (List.mem_cons_of_mem _ hx))
    refine hlist_le (tups4 m) _ _ fun t ht => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hmon_nn t)
    have hchk_t := hall t ht
    -- Rewrite foldls in hchk_t to sosC and shiftC!
    have hs1 : sps.foldl (fun acc vp => match vp with
        | [(i, j)] => acc + (if sort4 i i j j == t then 2 * L else 0)
        | [(i, j), (k, l)] =>
            acc + (if sort4 i i j j == t then 2 * L else 0)
                + (if sort4 k k l l == t then 2 * L else 0)
                + (if sort4 i j k l == t then -(4 * L) else 0)
        | _ => acc) 0 = shiftC t := by
      have hfn : ∀ acc vp, (match vp with
          | [(i, j)] => acc + (if sort4 i i j j == t then 2 * L else 0)
          | [(i, j), (k, l)] =>
              acc + (if sort4 i i j j == t then 2 * L else 0)
                  + (if sort4 k k l l == t then 2 * L else 0)
                  + (if sort4 i j k l == t then -(4 * L) else 0)
          | _ => acc) = acc + shiftTerm vp t := by
        intro acc vp
        cases vp with
        | nil => simp [shiftTerm]
        | cons a r1 => cases r1 with
          | nil => simp [shiftTerm]
          | cons b r2 => cases r2 with
            | nil => simp [shiftTerm]; ring
            | cons c r3 => simp [shiftTerm]
      have hfeq : (fun acc vp => match vp with
          | [(i, j)] => acc + (if sort4 i i j j == t then 2 * L else 0)
          | [(i, j), (k, l)] =>
              acc + (if sort4 i i j j == t then 2 * L else 0)
                  + (if sort4 k k l l == t then 2 * L else 0)
                  + (if sort4 i j k l == t then -(4 * L) else 0)
          | _ => acc) = (fun acc vp => acc + shiftTerm vp t) := funext fun a => funext fun b => hfn a b
      rw [hfeq, foldl_add_eq_sum, zero_add]
    have hs2 : (matchPairs t).foldl (fun acc ((p0, p1), (q0, q1)) =>
        let ip := pairIdx m p0 p1
        let iq := pairIdx m q0 q1
        acc + vecs.foldl (fun a2 v => a2 + getDInt v ip * getDInt v iq) 0) 0 = sosC t := by
      have hinner : ∀ p0 p1 q0 q1,
          vecs.foldl (fun a2 v => a2 + getDInt v (pairIdx m p0 p1) * getDInt v (pairIdx m q0 q1)) 0 =
            (vecs.map fun v => getDInt v (pairIdx m p0 p1) * getDInt v (pairIdx m q0 q1)).sum := by
        intro p0 p1 q0 q1; rw [foldl_add_eq_sum, zero_add]
      have hfeq : (fun acc (pq : (Nat × Nat) × (Nat × Nat)) =>
          let ip := pairIdx m pq.1.1 pq.1.2
          let iq := pairIdx m pq.2.1 pq.2.2
          acc + vecs.foldl (fun a2 v => a2 + getDInt v ip * getDInt v iq) 0) =
          (fun acc pq => acc + (vecs.map fun v =>
            getDInt v (pairIdx m pq.1.1 pq.1.2) * getDInt v (pairIdx m pq.2.1 pq.2.2)).sum) := by
        funext acc pq; exact congrArg (acc + ·) (hinner pq.1.1 pq.1.2 pq.2.1 pq.2.2)
      change (matchPairs t).foldl (fun acc (pq : (Nat × Nat) × (Nat × Nat)) =>
        let ip := pairIdx m pq.1.1 pq.1.2
        let iq := pairIdx m pq.2.1 pq.2.2
        acc + vecs.foldl (fun a2 v => a2 + getDInt v ip * getDInt v iq) 0) 0 = sosC t
      rw [hfeq, foldl_add_eq_sum, zero_add]
    have hint : sosC t ≤ ((S : Int) * (S : Int)) * (diagC t + shiftC t) := by
      have hchk_t' : (matchPairs t).foldl (fun acc ((p0, p1), (q0, q1)) =>
          let ip := pairIdx m p0 p1
          let iq := pairIdx m q0 q1
          acc + vecs.foldl (fun a2 v => a2 + getDInt v ip * getDInt v iq) 0) 0 ≤
          ((S : Int) * (S : Int)) * (diagC t + sps.foldl (fun acc vp => match vp with
            | [(i, j)] => acc + (if sort4 i i j j == t then 2 * L else 0)
            | [(i, j), (k, l)] =>
                acc + (if sort4 i i j j == t then 2 * L else 0)
                    + (if sort4 k k l l == t then 2 * L else 0)
                    + (if sort4 i j k l == t then -(4 * L) else 0)
            | _ => acc) 0) := of_decide_eq_true hchk_t
      rwa [hs1, hs2] at hchk_t'
    have hreal : (sosC t : ℝ) ≤ ((((S : Int) * (S : Int)) * (diagC t + shiftC t) : Int) : ℝ) := by
      exact_mod_cast hint
    push_cast at hreal
    linarith [hreal]
  have hsum_add :
      ((tups4 m).map fun t => ((diagC t : ℝ) + (shiftC t : ℝ)) * mon t).sum =
        ((tups4 m).map fun t => (diagC t : ℝ) * mon t).sum +
        ((tups4 m).map fun t => (shiftC t : ℝ) * mon t).sum := by
    have haux : ∀ (l : List (Nat × Nat × Nat × Nat)) (f1 f2 : Nat × Nat × Nat × Nat → ℝ),
        (l.map fun t => (f1 t + f2 t)).sum = (l.map f1).sum + (l.map f2).sum := by
      intro l f1 f2; induction l with | nil => simp | cons a l ih => simp [ih]; ring
    simp_rw [add_mul]; exact haux (tups4 m) _ _
  have hS_posR : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have hcomb : 0 ≤ ((tups4 m).map fun t => (diagC t : ℝ) * mon t).sum +
      ((tups4 m).map fun t => (shiftC t : ℝ) * mon t).sum := by
    rw [hsum_add] at hle_all; nlinarith
  have hL_eq : (L : ℝ) = 4 * (q_den : ℝ) := by dsimp only [L]; push_cast; ring
  rw [hL_eq] at hshift_lb
  have hfinal : 0 ≤ 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    linarith [hdiag_eq, hshift_lb]
  have hdiv : ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 ≤ extraG g + (1 / 4 : ℝ) * Bval g := by
    have h1 : (p_num : ℝ) * Aval g ^ 2 ≤ (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by
      linarith
    calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
        = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
      _ ≤ ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
      _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
  exact hdiv

/-! ### Section 4b: Exact Hermitian degree-(2,2) diagonally-dominant Cholesky checker and soundness -/

private def hContribPQ (m : Nat) (LH : List (List Int)) (p0 p1 q0 q1 : Nat) : Int :=
  let term (i j k l : Nat) : Int :=
    dotInt (getDRow LH (i * m + j)) (getDRow LH (k * m + l))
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

private def hermCheck (pts : List Nat) (p_num q_den S T : Nat) (LH LG : List (List Int)) : Bool :=
  ptsValid pts && q_den > 0 && S > 0 && T > 0 &&
  let m := pts.length
  let ps := pairsList m
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let psIdx := ps.zipIdx
  psIdx.all fun ((p0, p1), p) =>
    let lgp := getDRow LG p
    let rPP : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 p0 p1 - hContribPQ m LH p0 p1 p0 p1) -
      dotInt lgp lgp
    let offSum : Int := psIdx.foldl (fun acc ((q0, q1), q) =>
      if p == q then acc
      else
        let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p0 p1 q0 q1 - hContribPQ m LH p0 p1 q0 q1) -
          dotInt lgp (getDRow LG q)
        acc + (if rPQ < 0 then -rPQ else rPQ)) 0
    rPP >= offSum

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

private lemma hContribPQ_symm (m : Nat) (LH : List (List Int)) (p0 p1 q0 q1 : Nat) :
    hContribPQ m LH p0 p1 q0 q1 = hContribPQ m LH q0 q1 p0 p1 := by
  unfold hContribPQ
  by_cases hp : p0 = p1 <;> by_cases hq : q0 = q1
  · simp only [hp, hq, beq_self_eq_true, ↓reduceIte]; exact dotInt_comm _ _
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotInt_comm]; ring
  · simp only [hp, hq, beq_self_eq_true, beq_iff_eq, ↓reduceIte, dotInt_comm]; ring
  · simp only [hp, hq, beq_iff_eq, ↓reduceIte, dotInt_comm]; ring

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

private lemma getDRow_length_le_max (L : List (List Int)) (a : Nat) :
    (getDRow L a).length ≤ L.foldl (fun acc r => max acc r.length) 0 := by
  have hgen : ∀ (ls : List (List Int)) (init : Nat),
      (init ≤ ls.foldl (fun acc r => max acc r.length) init) ∧
      (∀ row ∈ ls, row.length ≤ ls.foldl (fun acc r => max acc r.length) init) := by
    intro ls
    induction ls with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons r rs ih =>
      intro init; have h1 := ih (max init r.length)
      refine ⟨le_trans (le_max_left _ _) h1.1, fun row hrow => ?_⟩
      rcases List.mem_cons.mp hrow with rfl | hm
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 row hm
  have hmem_or : ∀ (ls : List (List Int)) (k : Nat), getDRow ls k = [] ∨ getDRow ls k ∈ ls := by
    intro ls; induction ls with
    | nil => intro _; left; rfl
    | cons r rs ih =>
      intro k; cases k with
      | zero => right; exact List.mem_cons_self ..
      | succ k' =>
        rcases ih k' with h0 | hm
        · left; exact h0
        · right; exact List.mem_cons_of_mem _ hm
  rcases hmem_or L a with h0 | hm
  · rw [h0]; simp
  · exact (hgen L 0).2 _ hm

private lemma herm_of_check (pts : List Nat) (p_num q_den S T : Nat) (LH LG : List (List Int))
    (hchk : hermCheck pts p_num q_den S T LH LG = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  simp only [hermCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hvalid, hq_pos⟩, hS_pos⟩, hT_pos⟩, hall⟩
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
      ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
    let KH := LH.foldl (fun acc row => max acc row.length) 0
    have hKH_get : ∀ a, (getDRow LH a).length ≤ KH := getDRow_length_le_max LH
    have hreg :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) =
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
          ((dotInt (getDRow LH (i * m + j)) (getDRow LH (k * m + l)) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l))) := by
      rw [sum_4tuple_regroup m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hv_eq : ∀ i j k l, v (i, j) * star (v (k, l)) = u (i, l) * star (u (j, k)) := by
        intro i j k l; dsimp only [v, u]; rw [star_mul, star_mul, star_star]; ring
      have hu_comm : ∀ a b, u (b, a) = u (a, b) := fun a b => by dsimp only [u]; ring
      simp_rw [hv_eq]
      unfold hContribPQ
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
          ((dotInt (getDRow LH (i * m + j)) (getDRow LH (k * m + l)) : ℝ) : ℂ) *
            (v (i, j) * star (v (k, l)))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            ((getDInt (getDRow LH (i * m + j)) r : ℝ) : ℂ) * v (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ i j k l,
          ((dotInt (getDRow LH (i * m + j)) (getDRow LH (k * m + l)) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KH,
              ((getDInt (getDRow LH (i * m + j)) r : ℝ) : ℂ) *
              ((getDInt (getDRow LH (k * m + l)) r : ℝ) : ℂ) := by
        intro i j k l
        rw [dotInt_eq_sum_range _ _ KH (hKH_get _) (hKH_get _)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      have hswap :
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
            ∑ r ∈ Finset.range KH,
              ((getDInt (getDRow LH (i * m + j)) r : ℝ) : ℂ) *
              ((getDInt (getDRow LH (k * m + l)) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l)))) =
          ∑ r ∈ Finset.range KH,
            ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m,
              ((getDInt (getDRow LH (i * m + j)) r : ℝ) : ℂ) *
              ((getDInt (getDRow LH (k * m + l)) r : ℝ) : ℂ) * (v (i, j) * star (v (k, l))) := by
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
      ((dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re := by
    let KG := LG.foldl (fun acc row => max acc row.length) 0
    have hKG_get : ∀ a, (getDRow LG a).length ≤ KG := getDRow_length_le_max LG
    have hgram :
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Pset, ((getDInt (getDRow LG (pIdx p)) r : ℝ) : ℂ) * u p‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ p q,
          ((dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q)) : ℝ) : ℂ) =
            ∑ r ∈ Finset.range KG,
              ((getDInt (getDRow LG (pIdx p)) r : ℝ) : ℂ) *
              ((getDInt (getDRow LG (pIdx q)) r : ℝ) : ℂ) := by
        intro p q
        rw [dotInt_eq_sum_range _ _ KG (hKG_get _) (hKG_get _)]
        push_cast; rfl
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Pset, ∑ r ∈ Finset.range KG, ∑ q ∈ Pset,
                ((getDInt (getDRow LG (pIdx p)) r : ℝ) : ℂ) *
                ((getDInt (getDRow LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Pset, ∑ q ∈ Pset,
              ((getDInt (getDRow LG (pIdx p)) r : ℝ) : ℂ) *
              ((getDInt (getDRow LG (pIdx q)) r : ℝ) : ℂ) * u p * star (u q) := Finset.sum_comm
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
    T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 - hContribPQ m LH p.1 p.2 q.1 q.2) -
      dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q))
  have hR_nn : 0 ≤ (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    refine diag_dom_herm_nonneg Pset (fun p q => (Rint p q : ℝ)) ?_ ?_ u
    · intro p _ q _
      congr 1; dsimp only [Rint]
      rw [cIntPQ_symm pts p_num q_den p.1 p.2 q.1 q.2,
        hContribPQ_symm m LH p.1 p.2 q.1 q.2, dotInt_comm]
    · intro p hp
      have hchk_p := hall (p, pIdx p) (hpIdx_mem p hp)
      have hfold_eq :
          psIdx.foldl (fun acc ((q0, q1), q) =>
            if pIdx p == q then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                hContribPQ m LH p.1 p.2 q0 q1) - dotInt (getDRow LG (pIdx p)) (getDRow LG q)
              acc + (if rPQ < 0 then -rPQ else rPQ)) 0 =
          ∑ q ∈ Pset.erase p, |Rint p q| := by
        have hstep : ∀ acc (x : (Nat × Nat) × Nat),
            (if pIdx p == x.2 then acc
             else
               let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)
               acc + (if rPQ < 0 then -rPQ else rPQ)) =
            acc + (if pIdx p == x.2 then 0
             else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
               hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)|) := by
          intro acc ⟨⟨q0, q1⟩, q⟩
          by_cases hEq : pIdx p == q
          · simp [hEq]
          · simp only [hEq]
            by_cases hlt0 : T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 q0 q1 -
                hContribPQ m LH p.1 p.2 q0 q1) - dotInt (getDRow LG (pIdx p)) (getDRow LG q) < 0
            · simp [hlt0, abs_of_neg hlt0]
            · simp [hlt0, abs_of_nonneg (not_lt.mp hlt0)]
        have hfeq : (fun acc (x : (Nat × Nat) × Nat) =>
            if pIdx p == x.2 then acc
            else
              let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)
              acc + (if rPQ < 0 then -rPQ else rPQ)) =
            (fun acc (x : (Nat × Nat) × Nat) =>
              acc + (if pIdx p == x.2 then 0
               else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                 hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)|)) :=
          funext fun a => funext fun b => hstep a b
        change psIdx.foldl (fun acc (x : (Nat × Nat) × Nat) =>
          if pIdx p == x.2 then acc
          else
            let rPQ : Int := T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
              hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)
            acc + (if rPQ < 0 then -rPQ else rPQ)) 0 = _
        rw [hfeq, foldl_add_eq_sum, zero_add]
        have hnd_z : psIdx.Nodup := nodup_zipIdx (pairsList m)
        rw [← List.sum_toFinset _ hnd_z]
        have hbij :
            (∑ x ∈ psIdx.toFinset,
              if pIdx p == x.2 then (0 : Int)
              else |T2 * (S2 * cIntPQ pts p_num q_den p.1 p.2 x.1.1 x.1.2 -
                hContribPQ m LH p.1 p.2 x.1.1 x.1.2) - dotInt (getDRow LG (pIdx p)) (getDRow LG x.2)|) =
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
        ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset,
        ((dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)).re +
      (∑ p ∈ Pset, ∑ q ∈ Pset, ((Rint p q : ℝ) : ℂ) * u p * star (u q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)) +
        (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((dotInt (getDRow LG (pIdx p)) (getDRow LG (pIdx q)) : ℝ) : ℂ) * u p * star (u q)) +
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
        ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Pset, ∑ q ∈ Pset,
          ((hContribPQ m LH p.1 p.2 q.1 q.2 : ℝ) : ℂ) * u p * star (u q)).re := by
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

/-! ### Section 4c: Generic Witness-Table Verification Engine -/

private inductive WitKind
  | col (cols : List Nat)
  | aff (tid a b c d tx ty : Nat)
  deriving DecidableEq

private def getDPts : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getDPts xs n

private def validWit (maxC : Nat) (targets : List (List Nat)) (pts : List Nat)
    (w : WitKind) : Bool :=
  match w with
  | WitKind.col cols =>
    maxC > 0 &&
    cols.length == pts.length &&
    cols.all (· < maxC) &&
    let z := pts.zip cols
    z.all fun (px, cx) =>
      z.all fun (py, cy) =>
        if px != py && cx == cy then
          let d := subF2Nat px py
          pts.all fun pa =>
            pts.all fun pb =>
              if subF2Nat pa pb == d then pa == px && pb == py else true
        else true
  | WitKind.aff tid a b c d tx ty =>
    tid < targets.length &&
    detNat a b c d != 0 &&
    let tgt := getDPts targets tid
    pts.all fun p => tgt.contains (affNat a b c d tx ty p)

private def foldOpt {α β : Type*} (f : β → α → Option β) : β → List α → Option β
  | b, [] => some b
  | b, x :: xs =>
    match f b x with
    | none => none
    | some b' => foldOpt f b' xs

private lemma mem_of_foldOpt_some {α β : Type*} {f : β → α → Option β} {P : α → Prop}
    (hstep : ∀ b x b', f b x = some b' → P x) :
    ∀ {l : List α} {b0 b1 : β}, foldOpt f b0 l = some b1 → ∀ x ∈ l, P x := by
  intro l; induction l with
  | nil => intro _ _ _ _ hx; cases hx
  | cons a l ih =>
    intro b0 b1 h x hx
    simp only [foldOpt] at h
    cases hfa : f b0 a with
    | none => rw [hfa] at h; cases h
    | some b' =>
      rw [hfa] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hstep b0 x b' hfa
      · exact ih h x hmem

private def consumeWit (filt : List Nat → Bool) (pred : List Nat → WitKind → Bool)
    (ws : List WitKind) (pts : List Nat) : Option (List WitKind) :=
  if filt pts then
    match ws with
    | [] => none
    | w :: ws' => if pred pts w then some ws' else none
  else some ws

private lemma exists_of_consumeWit {filt : List Nat → Bool} {pred : List Nat → WitKind → Bool}
    {ws ws' : List WitKind} {pts : List Nat}
    (h : consumeWit filt pred ws pts = some ws') (hf : filt pts = true) :
    ∃ w, pred pts w = true := by
  unfold consumeWit at h
  rw [if_pos hf] at h
  cases ws with
  | nil => cases h
  | cons w ws0 =>
    dsimp only at h
    cases hp : pred pts w with
    | false => rw [if_neg (by simp [hp])] at h; cases h
    | true => exact ⟨w, hp⟩

private def checkWit1 (base : List Nat) (xs : List Nat)
    (filt : List Nat → Bool) (pred : List Nat → WitKind → Bool)
    (wits : List WitKind) : Bool :=
  (foldOpt (fun ws a => consumeWit filt pred ws (base ++ [a])) wits xs).isSome

private def checkWit2 (base : List Nat) (xs : List Nat)
    (filt : List Nat → Bool) (pred : List Nat → WitKind → Bool)
    (wits : List WitKind) : Bool :=
  (foldOpt (fun ws a =>
    foldOpt (fun ws b =>
      if a < b then consumeWit filt pred ws (base ++ [a, b]) else some ws) ws xs) wits xs).isSome

private def checkWit3 (base : List Nat) (as xs : List Nat)
    (filt : List Nat → Bool) (pred : List Nat → WitKind → Bool)
    (wits : List WitKind) : Bool :=
  (foldOpt (fun ws a =>
    foldOpt (fun ws b =>
      if a < b then
        foldOpt (fun ws c =>
          if b < c then consumeWit filt pred ws (base ++ [a, b, c]) else some ws) ws xs
      else some ws) ws xs) wits as).isSome

private lemma exists_of_checkWit1 {base xs : List Nat}
    {filt : List Nat → Bool} {pred : List Nat → WitKind → Bool} {wits : List WitKind}
    (h : checkWit1 base xs filt pred wits = true) :
    ∀ a ∈ xs, filt (base ++ [a]) = true → ∃ w, pred (base ++ [a]) w = true := by
  unfold checkWit1 at h
  rcases Option.isSome_iff_exists.mp h with ⟨b1, hb1⟩
  exact mem_of_foldOpt_some (fun ws a ws' hs => exists_of_consumeWit hs) hb1

private lemma exists_of_checkWit2 {base xs : List Nat}
    {filt : List Nat → Bool} {pred : List Nat → WitKind → Bool} {wits : List WitKind}
    (h : checkWit2 base xs filt pred wits = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, a < b → filt (base ++ [a, b]) = true →
      ∃ w, pred (base ++ [a, b]) w = true := by
  unfold checkWit2 at h
  rcases Option.isSome_iff_exists.mp h with ⟨b1, hb1⟩
  refine mem_of_foldOpt_some (P := fun a => ∀ b ∈ xs, a < b →
    filt (base ++ [a, b]) = true → ∃ w, pred (base ++ [a, b]) w = true) (fun ws a ws' ha => ?_) hb1
  refine mem_of_foldOpt_some (fun w1 b w2 hb hab => ?_) ha
  rw [if_pos hab] at hb
  exact exists_of_consumeWit hb

private lemma exists_of_checkWit3 {base as xs : List Nat}
    {filt : List Nat → Bool} {pred : List Nat → WitKind → Bool} {wits : List WitKind}
    (h : checkWit3 base as xs filt pred wits = true) :
    ∀ a ∈ as, ∀ b ∈ xs, a < b → ∀ c ∈ xs, b < c → filt (base ++ [a, b, c]) = true →
      ∃ w, pred (base ++ [a, b, c]) w = true := by
  unfold checkWit3 at h
  rcases Option.isSome_iff_exists.mp h with ⟨b1, hb1⟩
  refine mem_of_foldOpt_some (P := fun a => ∀ b ∈ xs, a < b → ∀ c ∈ xs, b < c →
    filt (base ++ [a, b, c]) = true → ∃ w, pred (base ++ [a, b, c]) w = true)
    (fun ws a ws' ha => ?_) hb1
  refine mem_of_foldOpt_some (P := fun b => a < b → ∀ c ∈ xs, b < c →
    filt (base ++ [a, b, c]) = true → ∃ w, pred (base ++ [a, b, c]) w = true)
    (fun w1 b w2 hb hab => ?_) ha
  rw [if_pos hab] at hb
  refine mem_of_foldOpt_some (fun w3 c w4 hc hbc => ?_) hb
  rw [if_pos hbc] at hc
  exact exists_of_consumeWit hc

private lemma extraG_of_validWit (maxC : Nat) (targets : List (List Nat))
    (pts : List Nat) (_hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < 25)
    (w : WitKind) (hw : validWit maxC targets pts w = true)
    (mu : ℝ)
    (hcol_mu : maxC > 0 → mu ≤ 1 / (4 * (maxC : ℝ)))
    (htgt_mu : ∀ tid < targets.length,
      (∀ p ∈ getDPts targets tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts targets tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  cases w with
  | col cols =>
    simp only [validWit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hw
    rcases hw with ⟨⟨⟨hc_pos, hlen⟩, hlt_c⟩, hall⟩
    -- Build colFn : F2 -> Fin maxC
    let idxOf (x : F2) : Nat := pts.idxOf (natOfF2 x)
    let colFn : F2 → Fin maxC := fun x =>
      if hx : x ∈ setOfPts pts then
        let i := idxOf x
        have hi : i < cols.length := by
          rw [hlen]; exact List.idxOf_lt_length_iff.mpr ((mem_setOfPts_iff pts hlt x).mp hx)
        ⟨cols[i], hlt_c cols[i] (List.getElem_mem hi)⟩
      else ⟨0, hc_pos⟩
    have hmem_zip : ∀ x ∈ setOfPts pts, (natOfF2 x, (colFn x).val) ∈ pts.zip cols := by
      intro x hx
      have hp_mem : natOfF2 x ∈ pts := (mem_setOfPts_iff pts hlt x).mp hx
      have hi : idxOf x < pts.length := List.idxOf_lt_length_iff.mpr hp_mem
      have hi2 : idxOf x < cols.length := by rwa [hlen]
      have hget : pts[idxOf x] = natOfF2 x := List.getElem_idxOf hi
      have hcol : (colFn x).val = cols[idxOf x] := by simp [colFn, hx]
      rw [hcol, ← hget]
      have hlen_z : idxOf x < (pts.zip cols).length := by simp [hi, hi2]
      have hget_z : (pts.zip cols)[idxOf x] = (pts[idxOf x], cols[idxOf x]) :=
        List.getElem_zip
      rw [← hget_z]
      exact List.getElem_mem hlen_z
    have hge := extraG_clique_cover (setOfPts pts) g hsupp maxC hc_pos colFn (by
      intro x hx y hy hxy hcol a ha b hb hab
      have hxz := hmem_zip x hx
      have hyz := hmem_zip y hy
      have hstep := hall (natOfF2 x, (colFn x).val) hxz (natOfF2 y, (colFn y).val) hyz
      have hne_n : natOfF2 x ≠ natOfF2 y := fun h => hxy (natOfF2_inj h)
      have hce : (colFn x).val = (colFn y).val := congrArg Fin.val hcol
      simp only [bne_iff_ne, ne_eq, hne_n, not_false_eq_true, hce, and_self,
        ↓reduceIte, List.all_eq_true] at hstep
      have hstep2 := hstep (natOfF2 a) ((mem_setOfPts_iff pts hlt a).mp ha)
        (natOfF2 b) ((mem_setOfPts_iff pts hlt b).mp hb)
      have hsub_eq : subF2Nat (natOfF2 a) (natOfF2 b) = subF2Nat (natOfF2 x) (natOfF2 y) := by
        rw [subF2Nat_spec, subF2Nat_spec, hab]
      simp only [hsub_eq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hstep2
      exact ⟨natOfF2_inj hstep2.1, natOfF2_inj hstep2.2⟩)
    have hmu := hcol_mu hc_pos
    nlinarith [sq_nonneg (Aval g)]
  | aff tid a b c d tx ty =>
    simp only [validWit, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at hw
    rcases hw with ⟨⟨htid, hdet_n⟩, hmaps⟩
    have hdet : ((a : ZMod 5) * (d : ZMod 5) - (b : ZMod 5) * (c : ZMod 5)) ≠ 0 :=
      detNat_ne_zero a b c d hdet_n
    let e := affEquiv (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)
      (tx : ZMod 5) (ty : ZMod 5) hdet
    let g' : F2 → ℂ := fun y => g (e.symm y)
    have hg_eq : g = fun x => g' (affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)
        (tx : ZMod 5) (ty : ZMod 5) x) := by
      funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
    have hT := htgt_mu tid htid
    have hg'_supp : ∀ y : F2, y ∉ setOfPts (getDPts targets tid) → g' y = 0 := by
      intro y hy
      dsimp only [g']
      apply hsupp (e.symm y)
      intro hmem
      apply hy
      have hp_mem : natOfF2 (e.symm y) ∈ pts := (mem_setOfPts_iff pts hlt _).mp hmem
      have hmap_mem : affNat a b c d tx ty (natOfF2 (e.symm y)) ∈ getDPts targets tid :=
        List.contains_iff_mem.mp (hmaps (natOfF2 (e.symm y)) hp_mem)
      rw [affNat_spec] at hmap_mem
      have hey : affMap (a : ZMod 5) (b : ZMod 5) (c : ZMod 5) (d : ZMod 5)
          (tx : ZMod 5) (ty : ZMod 5) (e.symm y) = y := e.apply_symm_apply y
      rw [hey] at hmap_mem
      exact (mem_setOfPts_iff _ hT.1 y).mpr hmap_mem
    have hbound := hT.2 g' hg'_supp
    rw [hg_eq, extraG_comp_aff _ _ _ _ _ _ _ hdet, Bval_comp_aff _ _ _ _ _ _ _ hdet,
      Aval_comp_aff _ _ _ _ _ _ _ hdet]
    exact hbound


/-! ### Section 5a: Verified PF12 (23) and Hermitian DD-Cholesky (2) certificates -/

private def pf42_0_pts : List Nat := [0,1,5,6]
private def pf42_0_vecs : List (List Int) := [
[0,47,0,0,0,0,0,0,-47,0],[0,0,47,0,0,0,-47,0,0,0],
[0,0,0,47,0,-47,0,0,0,0]
]
private theorem pf42_0_ok : pf12Check pf42_0_pts 1 4 10 pf42_0_vecs = true := by decide
private lemma extraG_pf42_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf42_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf42_0_pts 1 4 10 pf42_0_vecs pf42_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf42_1_pts : List Nat := [0,2,5,6]
private def pf42_1_vecs : List (List Int) := []
private theorem pf42_1_ok : pf12Check pf42_1_pts 1 4 1 pf42_1_vecs = true := by decide
private lemma extraG_pf42_1 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf42_1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf42_1_pts 1 4 1 pf42_1_vecs pf42_1_ok g h
  norm_num at h0 ⊢; exact h0

private def pf42_2_pts : List Nat := [2,3,5,10]
private def pf42_2_vecs : List (List Int) := []
private theorem pf42_2_ok : pf12Check pf42_2_pts 1 4 1 pf42_2_vecs = true := by decide
private lemma extraG_pf42_2 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf42_2_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf42_2_pts 1 4 1 pf42_2_vecs pf42_2_ok g h
  norm_num at h0 ⊢; exact h0

private def pf52_0_pts : List Nat := [1,3,5,6,10]
private def pf52_0_vecs : List (List Int) := [
[0,0,47,0,0,0,0,0,0,0,0,0,0,-47,0],[0,0,0,47,0,0,0,0,0,0,0,-47,0,0,0],
[0,0,0,0,47,0,0,0,0,0,-47,0,0,0,0]
]
private theorem pf52_0_ok : pf12Check pf52_0_pts 1 4 10 pf52_0_vecs = true := by decide
private lemma extraG_pf52_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf52_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf52_0_pts 1 4 10 pf52_0_vecs pf52_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf52_1_pts : List Nat := [1,3,5,10,11]
private def pf52_1_vecs : List (List Int) := []
private theorem pf52_1_ok : pf12Check pf52_1_pts 1 4 1 pf52_1_vecs = true := by decide
private lemma extraG_pf52_1 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf52_1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf52_1_pts 1 4 1 pf52_1_vecs pf52_1_ok g h
  norm_num at h0 ⊢; exact h0

private def pf62_0_pts : List Nat := [1,2,5,7,10,11]
private def pf62_0_vecs : List (List Int) := [
[-66,21,21,21,21,50,-66,21,21,50,21,-66,50,21,21,-66,21,21,-66,21,-66],[0,-51,47,47,-51,0,1,4,4,0,-51,-1,0,4,47,-1,4,47,1,-51,0],[0,21,-56,56,-21,0,0,22,-22,0,-21,0,0,-22,56,0,22,-56,0,21,0],
[0,-59,-24,24,59,0,0,-6,6,0,59,0,0,6,24,0,-6,-24,0,-59,0],[13,-26,-26,-26,-26,77,13,-26,-26,77,-26,13,77,-26,-26,13,-26,-26,13,-26,13],[-125,1,-2,-2,1,0,239,1,1,0,1,-114,0,1,-2,-114,1,-2,239,1,-125],
[1,-25,-31,-31,-25,0,-1,57,57,0,-25,0,0,57,-31,0,57,-31,-1,-25,1],[0,13,-18,18,-13,0,0,-60,60,0,-13,0,0,60,18,0,-60,-18,0,13,0],[0,0,0,0,0,1218,0,0,0,381,0,0,-1600,0,0,0,0,0,0,0,0],
[0,-592,918,716,-1042,0,0,-326,-124,0,1042,0,0,124,-716,0,326,-918,0,592,0],[-204,-2,0,0,-2,0,-7,2,2,0,-2,210,0,2,0,210,2,0,-7,-2,-204],[0,0,0,0,0,-1144,0,0,0,1627,0,0,-483,0,0,0,0,0,0,0,0],
[0,-507,333,-1153,-312,0,0,645,-840,0,312,-1,0,840,1153,1,-645,-333,0,507,0],[0,-1086,-923,-176,-14,0,0,-910,-162,0,14,0,0,162,176,0,910,923,0,1086,0],[102,0,0,0,0,0,-9,0,0,0,0,-118,0,0,0,118,0,0,9,0,-102],
[0,-149,703,314,1166,0,0,-463,-852,0,-1166,0,0,852,-314,0,463,-703,0,149,0],[0,-681,-469,894,255,0,0,1149,-214,0,-255,0,0,214,-894,0,-1149,469,0,681,0],[-113,0,0,0,0,0,-54,0,0,0,0,-94,0,0,0,94,0,0,54,0,113],
[0,-802,628,-380,553,0,0,174,1182,0,-553,0,0,-1182,380,0,-174,-628,0,802,0],
[-36,0,0,0,0,0,146,0,0,0,0,-42,0,0,0,42,0,0,-146,0,36]
]
private theorem pf62_0_ok : pf12Check pf62_0_pts 1 5 300 pf62_0_vecs = true := by decide
private lemma extraG_pf62_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf62_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 5 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf62_0_pts 1 5 300 pf62_0_vecs pf62_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf53_0_pts : List Nat := [0,1,2,5,6]
private def pf53_0_vecs : List (List Int) := [
[20,0,0,0,0,-20,0,0,0,20,0,0,0,0,0],[0,0,57,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-47,0,0,73,0,0,0,-47,0,0,0],[0,0,0,-47,0,0,0,0,73,0,-47,0,0,0,0],[0,0,0,-47,0,0,0,0,0,0,47,0,0,0,0],[0,0,0,0,-47,0,0,0,0,0,0,47,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,-20,0,20]
]
private theorem pf53_0_ok : pf12Check pf53_0_pts 1 8 10 pf53_0_vecs = true := by decide
private lemma extraG_pf53_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf53_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 8 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf53_0_pts 1 8 10 pf53_0_vecs pf53_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf53_1_pts : List Nat := [0,1,3,5,6]
private def pf53_1_vecs : List (List Int) := [
[95,0,0,0,0,-95,0,0,0,0,0,0,0,0,0],[1,583,0,-1,-1,1,0,-1,-1,-93,-1,-1,-1,-540,-1],[-13,-7,47,3,3,-13,47,3,3,-59,-5,-5,3,3,3],[-5,5,-11,-2,-2,-5,-11,-2,-2,-27,63,63,1,10,1],[0,0,0,-18,18,0,0,18,-18,0,0,0,0,0,0],
[116,-12,1,2,2,116,1,2,2,-48,0,0,4,-5,4],[0,0,-600,5,5,0,600,-5,-5,0,0,0,0,0,0],[1,0,-6,-405,-405,-1,6,405,405,0,0,0,0,0,0],[0,0,0,-405,405,0,0,-405,405,0,-1,1,0,0,0],[3,-2,12,-27,-27,3,12,-27,-27,12,4,4,-1,-4,-1],
[0,0,0,1,-1,0,0,1,-1,0,-390,390,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,47,0,-47],[5,86,-2,-7,-7,5,-2,-7,-7,-9,-13,-13,7,94,7],
[-4,-9,-5,-1,-1,-4,-5,-1,-1,6,-1,-1,128,-11,128]
]
private theorem pf53_1_ok : pf12Check pf53_1_pts 1 8 80 pf53_1_vecs = true := by decide
private lemma extraG_pf53_1 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf53_1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 8 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf53_1_pts 1 8 80 pf53_1_vecs pf53_1_ok g h
  norm_num at h0 ⊢; exact h0

private def pf53_2_pts : List Nat := [2,3,5,6,10]
private def pf53_2_vecs : List (List Int) := [
[283,2,2,1,-22,-102,1,0,-8,-102,0,-8,2,0,-279],[2,787,787,6,7,0,-1,-732,165,0,-732,165,2,5,3],[0,-784,784,0,0,1,0,-735,-162,-1,735,162,0,0,0],[1,-2,-2,1076,3,-1,-801,0,1,-1,0,1,-1,-1071,1],
[3,-8,-8,-7,1186,-119,-8,-4,-4,-119,-4,-4,-191,3,-5],[32,-6,-6,-4,27,133,0,-8,-5,133,-8,-5,7,-5,-66],[-8,-3,-3,280,7,-3,778,-3,1,-3,-3,1,2,-300,-2],[79,-7,-7,-15,-3,8,0,-8,-5,8,-8,-5,-30,-15,74],
[13,-169,-169,-1,-1,-2,-2,-97,380,-2,-97,380,0,1,-9],[0,0,0,0,0,-190,0,-1,0,190,1,0,0,0,0],[0,8,-8,0,0,0,0,-10,6,0,10,-6,0,0,0],[0,169,-169,0,0,1,0,-97,-379,-1,97,379,0,0,0],[-7,0,0,93,-20,7,2,0,0,7,0,0,-137,92,-12],
[1,-1,-1,2,0,0,0,-2,-1,0,-2,-1,3,2,1]
]
private theorem pf53_2_ok : pf12Check pf53_2_pts 1 8 150 pf53_2_vecs = true := by decide
private lemma extraG_pf53_2 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf53_2_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 8 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf53_2_pts 1 8 150 pf53_2_vecs pf53_2_ok g h
  norm_num at h0 ⊢; exact h0

private def pf53_3_pts : List Nat := [2,5,6,7,10]
private def pf53_3_vecs : List (List Int) := [
[544,0,1,0,23,-544,-1,-23,0,0,-1,1,-544,0,544],[-11,129,-18,129,-11,-11,-18,-11,129,-57,-18,-18,-11,129,-11],[-35,-7,125,-7,-35,-35,125,-35,-7,-177,125,125,-35,-7,-35],[0,-994,0,994,0,0,0,0,994,0,0,0,0,-994,0],
[376,-4,-3,-4,2460,376,-3,2460,-4,-1279,-3,-3,376,-4,376],[985,-2,-1,-2,-458,985,-1,-458,-2,-603,-1,-1,985,-2,985],[0,0,-180,0,0,0,180,0,0,0,180,-180,0,0,0],[103,0,0,0,-4825,-103,0,4825,0,0,0,0,-103,0,103],
[1,-1721,-3,-5054,0,-1,1,0,5054,0,-1,3,1,1721,-1],[0,3,-1787,-1,0,1,-5478,0,1,0,5478,1787,-1,-3,0],[1,1,-5478,3,0,0,1787,0,-3,0,-1787,5478,0,-1,-1],[-575,0,0,0,0,-548,0,0,0,0,0,0,548,0,575],
[1,-5054,-1,1721,0,1,-3,0,-1721,0,3,1,-1,5054,-1],
[-548,0,0,0,0,575,0,0,0,0,0,0,-575,0,548]
]
private theorem pf53_3_ok : pf12Check pf53_3_pts 27 200 150 pf53_3_vecs = true := by decide
private lemma extraG_pf53_3 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf53_3_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (27 / 200 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf53_3_pts 27 200 150 pf53_3_vecs pf53_3_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_0_pts : List Nat := [0,1,3,5,6,7]
private def pf63_0_vecs : List (List Int) := [
[1633,0,-7,1,0,0,-1633,7,0,0,-1,0,0,0,0,1733,-7,0,0,7,-1733],[1,0,228,0,0,0,-1,-228,0,0,0,0,0,0,0,0,15,0,0,-15,0],[5,6,1,-219,-1693,-219,5,1,-219,-1693,-219,-2,-1693,9316,-1693,5,1,6,-2,1,5],
[4,6,12,4621,-4941,4621,4,12,4621,-4941,4621,7,-4941,-3158,-4941,4,12,6,7,12,4],[1,0,-1,-6265,-4098,-48,-1,1,48,4098,6265,0,-4035,0,4035,0,-1,0,0,1,0],
[0,0,1,1592,-350,-1138,0,-1,1138,350,-1592,0,-2103,0,2103,-1,5,0,0,-5,1],[0,0,0,4647,0,-4647,0,0,-4647,0,4647,0,0,0,0,0,0,0,0,0,0],[-1343,70,-32,0,8,0,-1343,-32,0,8,0,2703,-8,0,-8,1343,32,-70,-2703,32,1343],
[-1,0,5,1138,-2103,1592,1,-5,-1592,2103,-1138,0,350,0,-350,0,-1,0,0,1,0],[0,0,1,-48,4035,6265,0,-1,-6265,-4035,48,0,-4098,0,4098,1,-1,0,0,1,-1],[-17,-18,-10,0,-3269,0,-17,-10,0,-3269,0,4,3269,0,3269,17,10,18,-4,10,17],
[1733,0,-7,0,0,1,-1733,7,-1,0,0,0,0,0,0,-1633,7,0,0,-7,1633],[244,379,-149,-93,-76,-93,244,-149,-93,-76,-93,-481,-76,-65,-76,244,-149,379,-481,-149,244],[-76,123,5,3,2,3,-76,5,3,2,3,15,2,2,2,-76,5,123,15,5,-76],
[0,0,15,0,0,0,0,-15,0,0,0,0,0,0,0,-1,-228,0,0,228,1],
[-42,102,14,0,0,0,-42,14,0,0,0,-44,0,0,0,42,-14,-102,44,-14,42]
]
private theorem pf63_0_ok : pf12Check pf63_0_pts 41 500 150 pf63_0_vecs = true := by decide
private lemma extraG_pf63_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_0_pts 41 500 150 pf63_0_vecs pf63_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_1_pts : List Nat := [1,2,3,5,6,10]
private def pf63_1_vecs : List (List Int) := [
[236,4,-23,-4,-2,1,-346,1,-3,-1,26,278,0,-1,-18,-318,1,-2,321,0,-267],[-7,19,4,-1,2,-1,9,6,5,10,4,7,2,5,4,-6,0,2,9,0,7],[-9,-3,9,33,33,0,57,-11,5,-97,8,25,-18,5,0,-40,-14,33,0,33,-9],
[40,-3,7,-38,-5,2,1,3,25,7,2,225,1,25,-5,107,6,-6,-119,28,-2],[-1,-3,-4,-3,1147,0,-3,-4,110,-6,-2,-1,-2,-124,-1,0,0,-1145,0,1,1],[0,-6,-6,-2,-3,1194,0,210,-2,-35,-1,-5,174,-4,-2,-7,-210,-4,-8,-5,0],
[3,2,0,-1,0,0,3,1,0,1,0,-2,0,0,0,0,-1,0,-2,-1,-4],[-2,-33,0,2,2,-7,14,37,1,12,1,5,2,1,-6,-6,-1,2,6,3,0],[-2,-1,0,-1,-120,-4,1,4,1108,-1,-2,4,5,-1144,0,-5,-6,110,-2,-7,-3],
[7,-16,108,0,2,-3,-26,-4,13,0,106,-20,0,13,-5,19,-23,2,-4,9,-7],[-3,0,-524,1,-2,-3,16,-4,-4,-6,532,-9,2,-5,-11,20,-4,0,-24,-4,11],[1,0,-8,-199,-3,0,8,-1,-16,-5,-5,-36,1,-17,5,-14,2,-1,20,192,-2],
[-2,-1,3,1,-5,-175,-6,-36,-4,-234,-5,0,1226,3,-1,0,20,-6,-7,-12,-2],[2,-2,-2,-42,-37,7,-6,29,83,-61,0,-18,-12,80,0,-6,70,-37,4,-36,3],[20,-113,-3,3,-1,1,-7,-4,0,-1,10,9,0,0,581,-2,-3,-1,-4,-9,-7],
[0,-4,0,-37,37,0,-4,0,-2,-2,0,-1,0,-2,-1,1,0,38,-2,-38,1],[-11,6,9,31,33,17,-23,1,3,46,10,-15,10,3,1,-72,100,33,-91,37,-19],[0,-26,-2,-1,1,7,21,-43,19,24,-2,4,5,18,-5,-7,-3,1,11,0,-2],
[3,13,-29,32,39,-16,-56,22,65,12,-28,-28,2,63,3,19,-73,39,-17,44,1],
[273,2,8,7,3,-3,28,2,-1,3,4,-21,1,-2,-6,-81,-12,3,-28,1,246]
]
private theorem pf63_1_ok : pf12Check pf63_1_pts 41 500 20 pf63_1_vecs = true := by decide
private lemma extraG_pf63_1 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_1_pts 41 500 20 pf63_1_vecs pf63_1_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_2_pts : List Nat := [0,3,4,5,6,10]
private def pf63_2_vecs : List (List Int) := [
[131,-2,-117,4,3,-6,-125,125,2,2,4,8,4,2,5,-2,0,3,-1,2,-4],[-72,1653,-14,3,-23,124,-73,-3,-31,170,267,51,74,-24,-6,257,-4,11,-261,-268,-353],[-17,0,-5,2,2,3,35,47,1,1,-1,16,2,1,2,3,-1,1,-4,1,3],
[-1,0,-1,2313,1,1,1,1,630,6,1,0,-5,-1560,2,7,12,-2154,6,3,2],[0,1,1,1,1851,1,-1,2,-14,1319,0,2,-2289,6,2,-6,-20,2,-13,58,0],[19,-59,-1,-6,5,2383,-89,2,7,-4,177,-23,1,-2,-2,-460,-1,-2,468,-11,33],
[622,252,-6,8,5,-79,615,3,1,4,-267,-577,5,0,37,-299,4,8,295,6,176],[-12,0,-16,0,0,0,0,-2,0,0,0,-12,0,0,0,-1,0,0,1,0,-1],[2,5,3,-761,5,-5,0,1,2003,7,1,2,-9,-1691,0,13,10,994,-2,-4,-2],
[2,8,5,5,-1411,12,-2,1,-5,1401,1,3,-309,-1,1,6,3,10,-3,992,-2],[164,-157,1,-6,-4,-52,195,-7,0,-3,904,-165,-6,0,11,35,-2,-6,-33,-2,-118],[68,-2,-161,25,-36,13,103,-127,9,-26,-4,168,-45,12,-4,20,7,21,-21,-28,17],
[22,-9,-14,44,86,29,13,-28,19,61,-7,-22,107,24,2,64,-22,36,-86,68,58],[0,36,-3,-307,-10,-3,-4,-6,1021,2,0,-1,-12,932,-5,-16,-27,-706,-13,-7,-6],[-24,-1,4,-6,-5,2,-20,-40,0,-5,-4,18,-6,0,1104,1,-2,-5,-4,-3,-11],
[31,-13,-5,-175,-56,55,14,9,-70,-39,-14,-68,-69,-88,1,147,51,-144,-146,-46,155],[-1,-7,41,151,-92,25,-18,28,60,-68,-6,-75,-115,77,2,65,-2,124,-73,-73,64],
[6,0,-3,-17,-12,3,2,-1,-8,-8,-2,-2,-13,-10,0,218,-302,-14,196,-10,18],[-15,307,-2,-11,116,29,-14,2,-5,-976,47,10,-433,-8,-4,44,-12,-7,-55,1405,-69],
[-108,143,0,19,15,-91,-113,0,7,11,172,119,18,8,1,-191,2,17,178,14,556]
]
private theorem pf63_2_ok : pf12Check pf63_2_pts 41 500 40 pf63_2_vecs = true := by decide
private lemma extraG_pf63_2 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_2_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_2_pts 41 500 40 pf63_2_vecs pf63_2_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_3_pts : List Nat := [0,2,5,6,7,10]
private def pf63_3_vecs : List (List Int) := [
[317,-25,-1,10,0,109,-285,-1,0,0,-1,-312,-2,-15,-2,0,-2,-1,284,-1,321],[-69,331,3,2,0,-3,-43,-2,-9,-1,87,-18,-11,235,-1,-74,-10,-11,12,-2,39],[-24,-12,12,-5,4,5,-38,8,-23,10,-18,173,2,-25,2,-73,2,-22,32,6,126],
[-5,-8,-2,806,-5,-1,8,-7,-56,-1,-2,2,-12,-3,-1,-2,-7,-131,-10,-3,-4],[-38,14,1,-2,13,917,114,-5,-1,0,-18,29,-4,11,-2,-38,-3,-1,-119,-13,-38],[75,12,43,-13,-2,-14,81,0,-57,3,1,-19,39,7,16,-17,39,-56,-73,1,51],
[-2,-4,6,3,-545,1,-1,1133,-8,-2,-3,-1,-3,5,-3,-1,4,6,1,-994,0],[0,-1,0,-107,-5,0,-1,7,1160,-1,-2,0,291,-1,-1,0,-291,-1165,-1,-8,0],[42,7,4,0,-7,1,-2,-14,0,14,1,23,-5,5,-4,-9,-5,0,13,-12,-31],
[-23,-532,1,-3,-7,14,1,-1,0,-2,1096,7,0,261,-1,-240,-4,-1,-10,3,7],[14,2,6,0,9,1,-21,17,1,-30,2,10,-1,3,9,6,-1,1,-16,15,-9],[0,4,1,34,3,1,1,3,-290,1,-2,0,1168,1,0,0,-1156,288,1,-2,-1],
[-21,-724,-1,-5,3,-20,-3,-4,-1,0,-665,-1,2,1228,-1,-96,1,0,3,5,18],[-9,-2,-10,-5,-7,1,11,-2,-21,6,-3,-7,-25,-3,136,-11,-26,-21,28,1,-13],[-42,-8,183,1,-25,4,-25,-27,2,-4,-1,-12,-1,-5,5,10,-1,2,22,-15,-14],
[-38,-5,-27,-16,1,11,-60,-1,-81,1,1,1,92,-2,-6,13,93,-79,52,-1,-63],[-3,-3,9,17,14,-8,-46,28,68,57,-32,-48,61,-33,36,-179,62,66,-53,24,-36],[2,4,-6,5,-13,-2,68,-24,23,-121,-7,-1,25,-5,-4,-47,26,23,69,-20,-3],
[3,6,-64,-5,-881,18,4,45,-7,3,-7,1,-5,-1,-60,-14,-8,-6,-2,534,-2],
[0,0,-18,5,-35,0,-33,-61,22,-13,4,11,24,4,30,28,24,22,-44,-50,21]
]
private theorem pf63_3_ok : pf12Check pf63_3_pts 41 500 20 pf63_3_vecs = true := by decide
private lemma extraG_pf63_3 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_3_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_3_pts 41 500 20 pf63_3_vecs pf63_3_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_4_pts : List Nat := [1,2,5,6,7,10]
private def pf63_4_vecs : List (List Int) := [
[2654,0,0,2,-3,-3,-1934,2,-1,-1,0,-1934,-1,0,-1,-713,0,0,2650,-1,2650],[-28,250,250,153,1,1,-14,-3,5,15,-3,-14,5,-3,15,-27,10,10,0,-3,0],[0,-138,138,0,1,-1,-37,0,5,-12,0,37,-5,0,12,0,106,-106,-56,0,56],
[-14,-112,-112,358,0,0,-7,3,2,9,3,-7,2,3,9,-15,4,4,0,3,0],[1,5,5,-4,795,795,-5,250,-4,-11,232,-5,-4,232,-11,-8,-8,-8,-4,249,-4],[0,-3,3,0,-904,904,11,0,3,7,0,-11,-3,0,-7,0,7,-7,-3,0,3],
[-8,-3,-3,0,-4,-4,0,6835,1,0,0,0,1,0,0,0,-1,-1,0,-6834,0],[0,4,-4,0,0,0,39,0,25,-114,0,-39,-25,0,114,0,21,-21,30,0,-30],[0,-5,5,0,-2,2,0,0,0,0,6835,0,0,-6835,0,0,0,0,1,0,-1],
[0,53,-53,0,0,0,-68,0,146,-8,0,68,-146,0,8,0,0,0,-69,0,69],[-11,-19,-19,-34,1,1,-88,0,97,146,1,-88,97,1,146,-177,102,102,-82,0,-82],[-2,3,3,-1,-12,-12,-1,-587,0,-1,675,-1,0,675,-1,-1,0,0,0,-587,0],
[2,0,0,-3,0,0,10,1,-63,148,1,10,-63,1,148,20,-120,-120,9,1,9],[-711,-1,-1,0,-1,-1,-1944,-3,1,1,-2,-1944,1,-2,1,2643,2,2,-707,-2,-707],[0,111,-111,0,0,0,-64,0,-67,-7,0,64,67,0,7,0,128,-128,8,0,-8],
[-7,-2,-2,-4,1,1,2,0,-147,27,0,2,-147,0,27,4,111,111,5,0,5],[0,-11,11,0,-1,1,-34,0,6,-2,0,34,-6,0,2,0,-7,7,38,0,-38],
[-2,18,18,-8,-357,-357,-6,632,-4,-8,544,-6,-4,544,-8,-10,-1,-1,-5,633,-5]
]
private theorem pf63_4_ok : pf12Check pf63_4_pts 41 500 150 pf63_4_vecs = true := by decide
private lemma extraG_pf63_4 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_4_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_4_pts 41 500 150 pf63_4_vecs pf63_4_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_5_pts : List Nat := [0,3,5,6,7,10]
private def pf63_5_vecs : List (List Int) := [
[-3,-2,17,11,12,2,-9,15,16,16,11,-29,24,-11,16,-56,32,14,-30,14,-41],[-3,-4,33,-1,-4,2,-1,-5,-4,-2,0,11,3,-1,32,12,4,-11,-2,-7,-2],[6,3,-2,-6,-171,-2,4,-168,149,29,-2,-2,-8,2,8,-4,-9,10,-6,117,-5],
[-64,-9,16,12,16,-10,53,19,18,18,-14,-23,-45,-14,14,4,-48,17,12,17,-15],[-123,8,0,-1,-5,10,-9,-5,1,-1,23,8,32,6,0,-47,48,-1,-27,0,148],[-16,101,0,1,4,0,1,4,-1,1,21,5,-29,108,-1,33,-23,1,-118,-1,-24],
[0,16,34,-91,-305,1,0,383,453,55,5,-1,-2,-18,-102,3,-1,-126,1,-471,1],[1,4,58,-474,62,1,3,61,19,23,-1,2,7,4,-13,3,5,26,3,123,0],[0,0,-526,-59,-74,0,0,106,-117,519,-1,0,-1,-1,462,0,1,-358,0,51,0],
[38,-105,-2,-4,0,-38,25,-1,-2,-2,406,5,-220,-11,-1,22,86,0,11,0,7],[-8,-10,-5,0,0,1,-6,0,0,0,-2,11,0,-8,-5,7,1,1,-11,1,-7],[0,20,0,1,1,-614,16,2,1,-1,-35,101,55,0,3,-20,53,3,-16,-1,3],
[-22,-562,1,-3,-18,-17,-18,18,6,-1,-47,-10,91,572,-3,-116,-122,-4,10,-9,-19],[0,1,-49,20,63,0,-1,52,97,-170,0,0,0,1,46,0,0,-135,0,94,0],[29,-16,17,11,14,-15,-83,18,18,18,-13,-46,-31,-16,15,20,-34,17,-26,16,47],
[30,-50,3,0,0,27,19,2,3,1,-430,10,-548,124,-4,-27,580,-4,-1,-4,11],[2,2,-263,-80,-58,4,1,-8,45,-273,-4,-1,-4,2,363,-4,-1,446,-2,-159,-1],[24,5,7,9,12,9,4,14,14,13,-2,62,-14,0,5,-35,-19,14,-1,13,15],
[1,10,63,64,-490,1,1,415,-316,-129,0,1,-1,-8,-12,3,5,67,1,313,0],
[-91,59,0,-1,-3,-3,-146,-3,-1,0,19,36,-30,44,0,-31,-9,-1,121,-1,-72]
]
private theorem pf63_5_ok : pf12Check pf63_5_pts 41 500 10 pf63_5_vecs = true := by decide
private lemma extraG_pf63_5 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_5_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_5_pts 41 500 10 pf63_5_vecs pf63_5_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_6_pts : List Nat := [1,3,5,6,7,10]
private def pf63_6_vecs : List (List Int) := [
[258,0,0,0,0,0,-258,0,0,0,0,-250,0,0,0,0,0,0,250,0,0],[-70,393,-2,4,-2,0,-70,-2,4,-2,0,99,4,196,5,-167,4,4,99,5,150],[14,0,21,0,0,0,-14,0,0,-21,0,14,0,0,0,0,0,0,-14,0,0],
[0,0,0,720,0,-1,0,0,-720,0,1,0,0,0,-800,0,0,0,0,800,0],[0,0,3,0,1012,0,0,-1012,0,-3,0,0,-1,0,0,0,1,0,0,0,0],[-22,4,12,-33,1,37,-22,1,-33,12,37,-10,117,9,-36,11,117,2,-10,-36,-19],
[161,161,0,-7,2,-3,161,2,-7,0,-3,-186,-12,147,-9,108,-12,-3,-186,-9,-95],[-1,0,-10,-2,495,-1,-1,495,-2,-10,-1,0,-5,-4,-3,-9,-5,-6,0,-3,8],[-1,-13,0,806,-1,1,-1,-1,806,0,1,1,2,18,-731,1,2,15,1,-731,14],
[19,1,28,4,1,1,19,1,4,28,1,23,3,4,4,11,3,0,23,4,-9],[1,0,2,1,0,-541,-1,0,-1,-2,541,1,-232,0,1,0,232,0,-1,-1,0],[54,0,-71,0,0,0,-54,0,0,71,0,55,0,0,0,0,0,0,-55,0,0],
[1,-3,1,2,1,-836,1,1,2,1,-836,0,266,5,2,15,266,19,0,2,4],[-1,-788,0,-12,1,3,-1,1,-12,0,3,4,-2,1198,11,-217,-2,-3,4,11,248],[-50,2,67,39,2,1,-50,2,39,67,1,-51,4,-2,43,-8,4,-4,-51,43,7],
[-102,27,4,-29,2,-15,-102,2,-29,4,-15,31,-50,69,-32,155,-50,-7,31,-32,-117],[0,0,1,2,-1,503,0,1,-2,-1,-503,1,-1173,0,2,0,1173,0,-1,-2,0],[2,4,-41,43,0,9,2,0,43,-41,9,17,26,13,48,26,26,0,17,48,-27],
[1,0,2,-515,0,-1,-1,0,515,-2,1,1,-2,0,-464,0,2,0,-1,464,0],
[4,1,-3,1,-1,2,4,-1,1,-3,2,0,7,-6,0,90,7,-151,0,0,111]
]
private theorem pf63_6_ok : pf12Check pf63_6_pts 41 500 20 pf63_6_vecs = true := by decide
private lemma extraG_pf63_6 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_6_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_6_pts 41 500 20 pf63_6_vecs pf63_6_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_7_pts : List Nat := [0,4,5,6,7,10]
private def pf63_7_vecs : List (List Int) := [
[332,0,0,-1,1,-1,-332,-1,1,0,1,0,0,0,0,0,0,0,0,0,0],[-2,-3,872,-424,64,2,-2,64,-424,872,2,4,3,-6,-850,1,3,117,4,-850,1],[0,0,770,608,288,-1,0,-288,-608,-770,1,-1,-1,0,-749,0,1,0,1,749,0],
[1,2,-78,-694,761,-4,1,761,-694,-78,-4,4,6,13,315,0,6,-147,4,315,-1],[3,0,0,1,1,856,-3,-1,-1,0,-856,-18,17,0,0,0,-17,0,18,0,0],[103,-153,0,0,0,1,103,0,0,0,1,0,0,-2,0,0,0,0,0,0,-1],
[0,0,-27,6,-2,0,0,2,-6,27,0,1,-1,0,-23,0,1,0,-1,23,0],[-2,0,15,-287,274,0,2,-274,287,-15,0,2,2,0,-112,0,-2,0,-2,112,0],[-1,0,-298,532,741,-2,1,-741,-532,298,2,6,1,0,411,0,-1,0,-6,-411,0],
[-3,8,-3,-4,3,836,-3,3,-4,-3,836,-167,-16,-328,1,176,-16,-6,-167,1,46],[0,1,-8,-3,-2,86,0,-2,-3,-8,86,282,-13,-17,-6,-245,-13,0,282,-6,-277],[0,0,-3,2,2,8,0,2,2,-3,8,-34,139,5,-3,-109,139,4,-34,-3,19],
[-5,-15,-7,13,6,150,-5,6,13,-7,150,-61,-12,838,-21,45,-12,-78,-61,-21,-119],[0,0,14,13,10,1,0,10,13,14,1,4,-1,2,9,-3,-1,10,4,9,9],[0,0,4,-1,0,3,0,0,1,-4,-3,83,-87,0,3,0,87,0,-83,-3,0],
[3,6,-9,-253,-219,17,3,-219,-253,-9,17,-8,-3,85,156,4,-3,807,-8,156,-13],[0,0,47,-5,-23,-9,0,-23,-5,47,-9,-35,11,-16,47,22,11,-33,-35,47,-101],
[0,0,25,-31,-46,7,0,-46,-31,25,7,25,-4,11,34,-20,-4,-57,25,34,72]
]
private theorem pf63_7_ok : pf12Check pf63_7_pts 41 500 20 pf63_7_vecs = true := by decide
private lemma extraG_pf63_7 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_7_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_7_pts 41 500 20 pf63_7_vecs pf63_7_ok g h
  norm_num at h0 ⊢; exact h0

private def pf63_8_pts : List Nat := [2,4,5,6,10,11]
private def pf63_8_vecs : List (List Int) := [
[107,14,-12,-1,13,-21,107,-1,-12,-21,13,-13,-27,-24,-2,-13,-2,-24,134,-22,134],[-10,243,1,-1,-1,-77,-10,-1,1,-77,-1,1,8,1,-1,1,-1,1,-14,25,-14],[-3,-2,5,46,-10,-5,-3,46,5,-5,-10,-76,-10,9,61,-76,61,9,-3,-8,-3],
[41,0,-2,0,881,-2,-41,0,2,2,-881,132,0,-7,0,-132,0,7,67,0,-67],[1,16,-33,6,-1,36,1,6,-33,36,-1,-11,74,-59,7,-11,7,-59,2,61,2],[-133,0,1,5,17,-1,133,-5,-1,1,-17,-12,0,0,-4,12,4,0,-115,0,115],
[2,0,0,-55,10,0,-2,55,0,0,-10,-71,0,0,47,71,-47,0,3,0,-3],[3,0,-420,-3,-1,15,-3,3,420,-15,1,3,0,36,2,-3,-2,-36,-7,0,7],[6,0,-14,1,-1,-376,-6,-1,14,376,1,0,0,1,-1,0,1,-1,-4,0,4],
[-45,-2,-3,-3,893,-4,-45,-3,-3,-4,893,-119,0,-4,0,-119,0,-4,-67,-9,-67],[4,-256,-12,-1,0,-351,4,-1,-12,-351,0,0,171,4,-1,0,-1,4,-5,265,-5],[3,8,-445,2,0,9,3,2,-445,9,0,3,-7,244,3,3,3,244,0,-11,0],
[1,1,1,-814,-2,1,1,-814,1,1,-2,4,5,0,622,4,622,0,0,-8,0],[0,0,2,-878,0,0,0,878,-2,0,0,3,0,10,-1026,-3,1026,-10,-1,0,1],[-2,0,-98,-12,-9,-1,2,12,98,1,9,3,0,-1138,-1,-3,1,1138,-4,0,4],
[-216,0,-6,-1,-10,-6,216,1,6,6,10,6,0,0,1,-6,-1,0,248,0,-248],[1,19,0,-1,7,163,1,-1,0,163,7,3,-1140,2,11,3,11,2,4,1191,4],
[-223,-4,-8,0,1,-11,-223,0,-8,-11,1,1,-14,-12,1,1,1,-12,172,-11,172]
]
private theorem pf63_8_ok : pf12Check pf63_8_pts 41 500 20 pf63_8_vecs = true := by decide
private lemma extraG_pf63_8 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf63_8_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (41 / 500 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf63_8_pts 41 500 20 pf63_8_vecs pf63_8_ok g h
  norm_num at h0 ⊢; exact h0

private def pf73_0_pts : List Nat := [0,1,3,5,6,7,10]
private def pf73_0_vecs : List (List Int) := [
[57,-18,17,-51,96,-20,-8,-8,-25,-123,-64,109,-4,34,-9,-120,-30,8,65,-54,-8,31,21,41,25,77,-85,6],[3,-50,76,-10,1,13,-7,-9,-87,38,-4,2,-18,9,14,0,41,0,-5,18,-34,0,-11,8,-2,6,-9,0],
[0,-75,19,-8,-5,7,3,21,53,-4,2,-5,-1,-6,6,-1,6,0,10,-11,8,1,13,8,-12,-12,0,1],[2,-5,9,-2,2406,49,-8,-1,4,6,-17,-2206,-9,10,-40,-39,8,23,0,-11,-2,240,-5,-12,-11,-3,33,-1],
[2,2,1,0,-58,2551,-14,-1,4,5,-462,43,-8,3,-2469,-31,2,-17,0,-2,1,-1,3,4,4,3,32,3],[-2,-1,30,-11,-5,-2,2040,-5,-191,2,6,-12,140,17,-15,0,1,-36,-3,-258,-47,12,14,-1,-1,-21,-11,-5],
[54,-10,-15,-23,-7,-19,14,719,-7,-6,-1,-11,11,-507,-19,-5,-2,-1,-379,-9,-13,-3,-508,-4,-2,654,-2,535],[-2,-30,3,51,35,-73,13,6,7,13,-150,40,9,-11,-48,20,29,-17,-1,91,46,11,5,-98,-15,-10,16,-2],
[7,9,3,7,2,23,19,-5,48,-99,7,2,-25,15,22,19,18,3,-2,120,-127,1,-14,19,-7,8,40,-3],[-4,9,4,81,-13,-92,-2,-1,23,-23,72,-14,-4,3,-109,-42,149,6,-3,-22,-13,-2,-3,36,26,-2,-35,-1],
[1,-1,270,-9,-1,-5,-144,-5,1,-4,7,-7,1927,9,-11,-7,-4,-17,-5,15,-395,2,-2,-17,-13,-19,-17,-5],[-731,-1,8,-2,-3,4,1,163,5,-3,-22,-5,0,23,7,-8,0,-8,449,-24,-8,-18,-367,-19,-15,290,-4,-507],
[-90,15,22,107,63,36,1,3,-3,-20,-34,70,4,-28,43,-30,-18,21,-92,-3,31,14,-56,119,-54,-120,-24,19],[21,-17,12,54,48,-64,-14,3,-13,23,-7,52,-18,6,-65,115,-65,7,29,-105,-88,0,16,47,-58,26,103,1],
[-33,36,-49,-226,98,4,2,-12,51,42,-6,113,12,-5,5,87,170,5,-52,-23,20,59,-34,37,38,-39,74,-8],[-13,-56,-8,-8,-13,4,41,11,-11,3,13,15,22,0,-16,2,1,2450,5,3,-4,11,2,-422,-2,-6,13,-2],
[283,-12,-6,-16,-16,-8,5,-284,-11,-6,11,-16,-1,-545,-11,9,-4,3,499,8,-8,23,-470,12,38,-286,7,91],[2,-37,-117,56,3,56,-10,16,-42,-9,-27,4,8,-12,63,-1,74,-6,23,-51,-42,5,26,-33,-9,1,1,7],
[4,15,22,34,-93,-3,-5,9,3,21,20,-41,-12,-15,-6,-13,-37,-8,-20,-12,-36,551,8,-33,-34,7,-17,-39],[-17,53,27,-20,-10,-8,-2,67,12,28,-43,-12,-15,-33,0,-18,3,2,31,-15,-57,-7,52,5,19,-49,-23,11],
[39,14,-35,-28,-101,-21,1,-15,-12,-8,-156,-109,17,48,8,22,43,33,26,5,48,3,-17,185,-39,47,23,4],[10,-21,-52,5,14,-8,8,-39,53,112,-13,15,-5,19,-6,-34,-25,4,-18,23,-63,-4,-30,24,11,27,-56,-6],
[14,11,14,16,-31,-22,13,-2,4,537,10,41,14,-1,37,-2259,2,-11,7,5,4,-2,2,3,1,1,2403,-1],
[-74,-23,-59,-41,-6,-32,-2,84,-34,13,46,-2,5,279,-41,-5,-26,-10,148,29,-1,30,-124,-44,-45,-126,-6,293]
]
private theorem pf73_0_ok : pf12Check pf73_0_pts 6 125 80 pf73_0_vecs = true := by decide
private lemma extraG_pf73_0 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf73_0_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (6 / 125 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf73_0_pts 6 125 80 pf73_0_vecs pf73_0_ok g h
  norm_num at h0 ⊢; exact h0

private def pf73_1_pts : List Nat := [0,1,4,5,6,7,10]
private def pf73_1_vecs : List (List Int) := [
[-3,-63,3,-105,298,-80,2,-5,-28,-13,-57,-26,-14,19,13,-78,1,4,-2,-46,-30,-5,-3,24,-27,18,-47,-4],[-2,-27,47,64,-9,-7,0,-80,-6,12,-49,-29,-1,52,134,-7,-7,11,44,20,-6,9,-26,23,11,-6,-8,-7],
[7,-28,74,-27,1,2,-1,-23,-3,-7,41,-9,2,-11,-29,2,1,-2,14,38,-3,8,-14,0,-7,-44,2,0],[-1,-52,19,222,52,18,3,-18,-25,4,-72,-98,-9,10,-184,17,12,5,3,-11,-26,-20,2,30,1,0,5,-3],
[-117,74,-97,73,147,88,-22,-70,40,62,85,50,18,-45,30,84,49,-15,-57,62,43,16,-194,-94,48,-87,21,-25],[62,-3,-2,21,25,4,-14,51,-1,20,-56,-23,1,-62,30,4,-3,-24,90,21,0,-5,62,-180,18,-60,-10,51],
[63,-10,54,-1,-8,-8,1707,-66,-7,-4,-13,10,-6,-105,-10,-6,2,-60,3,-5,-5,0,-215,-221,-4,187,6,12],[-748,-3,19,-1,-12,-12,133,441,2,-4,-1,-17,1,274,2,-10,-1,-122,430,-4,0,0,273,22,-4,-323,0,-620],
[-3,-348,15,5,-10,4,-3,-15,446,7,-45,22,127,0,-24,5,4,2,-16,-204,425,145,16,-30,8,7,7,-12],[-3,59,-18,125,0,-174,-2,10,41,-35,107,56,20,-14,-4,-169,-76,-3,-3,82,45,20,1,-20,-28,0,-81,6],
[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[5,29,8,2,7,11,4,2,-507,-1,-7,-10,2534,2,3,-17,-7,24,3,-230,-314,-5,-8,-12,-3,-6,-7,-1],
[-1,-18,-1,-4,-2,-1,-2,-20,-2,7,-31,74,1,14,-22,-1,-1,2,17,20,-2,-29,-2,-3,7,3,-2,0],[-5,-37,-6,20,6,12,0,40,-1,-74,-25,12,5,-27,33,15,17,-5,-37,57,0,-9,-1,5,-69,0,28,-4],
[2,-2,8,2,229,1201,2,5,-47,-1487,3,5,-16,4,8,-1310,-839,2,-1,6,46,3,2,4,1753,-3,986,-3],[3,-2,6,1,-248,-426,3,-3,-7,-1598,-2,0,6,1,5,457,2216,-1,1,-3,2,3,1,1,1472,1,-1959,-1],
[-61,-6,29,0,-9,-10,77,395,-5,-3,-8,3,-26,30,-8,-9,0,2397,50,-5,0,0,-163,-217,-5,-217,-2,-17],[106,0,85,-4,-8,3,-140,157,14,1,9,-18,4,-579,-11,2,2,5,608,-2,16,-6,-462,127,2,581,4,-379],
[-5,-61,-37,-13,-10,-3,2,21,-11,48,4,-26,4,-5,2,-4,-11,0,-22,67,-10,12,5,8,45,19,-17,-4],[-1,-48,-2,-2,-1,-54,-3,3,-2260,24,-1,-2,-165,0,-2,53,2,-7,-4,-60,2349,0,2,-1,-24,-3,-2,-1],
[-11,76,32,3,0,17,-10,-13,-95,-24,-190,172,-26,3,-85,19,-17,1,-16,36,-91,704,6,-27,-20,29,-13,-27],[-156,6,3,-5,38,167,1,-396,-9,-105,19,-7,-4,-330,20,165,-324,96,-141,-8,-9,-55,385,-99,-56,118,-325,-255],
[7,-109,-11,57,3,9,-2,18,-59,1,109,69,-26,-10,38,8,5,-4,6,-96,-63,17,9,-20,0,0,5,6],[-3,-9,-6,-1,-226,1933,3,-5,-28,723,-6,-7,-22,-4,-3,-1921,1015,-2,2,3,39,7,-1,-6,-1037,-3,-1061,0],
[-47,13,240,12,6,15,-62,89,-3,13,22,-5,-1,206,-8,13,-9,-20,-171,10,-3,-38,-56,-278,12,277,-13,-88],[-99,6,31,2,-28,-225,-11,-267,-19,132,-2,-10,-2,-225,12,-221,449,60,-112,12,-19,8,260,-105,66,81,452,-185],
[-4,14,69,20,-1,-8,3,54,-1,42,-44,32,-3,-65,25,-10,-11,-9,-64,-29,-1,-16,-11,35,39,-41,-18,-9]
]
private theorem pf73_1_ok : pf12Check pf73_1_pts 6 125 80 pf73_1_vecs = true := by decide
private lemma extraG_pf73_1 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf73_1_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (6 / 125 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf73_1_pts 6 125 80 pf73_1_vecs pf73_1_ok g h
  norm_num at h0 ⊢; exact h0

private def pf73_2_pts : List Nat := [1,2,4,7,8,10,15]
private def pf73_2_vecs : List (List Int) := [
[-184,44,62,19,62,44,19,-115,54,62,-14,67,-72,62,-36,17,-14,39,-53,39,-72,69,62,54,-36,-115,62,-53],[-10,-141,-216,-711,-216,-141,-711,12,294,75,636,-572,-111,45,140,-16,636,161,-124,161,-111,658,45,294,140,12,75,-124],
[-1,-119,802,-44,802,-119,-44,8,-779,-295,115,-244,-67,33,140,-46,115,223,3,223,-67,514,33,-779,140,8,-295,3],[0,818,51,192,-51,-818,-192,-27,-59,52,-213,0,97,-142,3,0,213,785,-27,-785,-97,0,142,59,-3,27,-52,27],
[0,27,-804,-100,804,-27,100,1,588,-988,41,0,83,-18,37,0,-41,156,9,-156,-83,0,18,-588,-37,-1,988,-9],[0,797,123,-188,123,797,-188,36,-153,19,216,8,68,-166,-208,97,216,-733,-50,-733,68,213,-166,-153,-208,36,19,-50],
[0,223,74,-796,-74,-223,796,7,47,101,754,0,-101,-40,-130,0,-754,170,152,-170,101,0,40,-47,130,-7,-101,-152],[41,-30,77,-1,77,-30,-1,19,79,-20,-9,-33,-48,-5,-26,4,-9,-38,29,-38,-48,-17,-5,79,-26,19,-20,29],
[0,-19,-21,-1,21,19,1,-12,-8,16,-2,0,71,34,-97,0,2,16,-7,-16,-71,0,-34,8,97,12,-16,7],[-91,-16,36,14,36,-16,14,-5,46,-47,6,-46,106,3,52,-21,6,-31,-57,-31,106,-30,3,46,52,-5,-47,-57],
[-29,11,-43,30,-43,11,30,44,59,-182,-2,198,-25,-102,-16,3,-2,38,-22,38,-25,191,-102,59,-16,44,-182,-22],[0,-55,50,-77,-50,55,77,5,6,98,200,0,1095,-3,809,0,-200,-17,30,17,-1095,0,3,-6,-809,-5,-98,-30],
[18,6,-57,-5,-57,6,-5,18,-13,-127,-2,23,-14,270,-13,-16,-2,-60,34,-60,-14,25,270,-13,-13,18,-127,34],[-300,-38,-12,-23,-12,-38,-23,283,-40,69,-40,-11,-63,12,-25,25,-40,-25,-5,-25,-63,-3,12,-40,-25,283,69,-5],
[11,-201,154,-282,154,-201,-282,20,-50,-48,279,461,355,59,-610,633,279,157,-82,157,355,-398,59,-50,-610,20,-48,-82],[-139,-6,-14,-27,-14,-6,-27,-57,-6,-33,22,-9,22,-33,4,-9,22,-6,186,-6,22,-23,-33,-6,4,-57,-33,186],
[64,-2,58,-271,58,-2,-271,-2,24,60,-270,174,102,22,67,-56,-270,-10,30,-10,102,109,22,24,67,-2,60,30],[0,-3,22,30,-22,3,-30,-25,17,-10,-18,0,9,-1,-14,0,18,-3,240,3,-9,0,1,-17,14,25,10,-240],
[0,-136,-26,122,26,136,-122,-115,8,36,134,0,-47,-10,35,0,-134,148,-10,-148,47,0,10,-8,-35,115,-36,10],[0,-253,72,-244,-72,253,244,88,54,21,-253,0,-18,-41,43,0,253,251,13,-251,18,0,41,-54,-43,-88,-21,-13],
[23,26,-129,218,-129,26,218,-9,45,26,-380,-815,330,2,-533,217,-380,117,86,117,330,698,2,45,-533,-9,26,86],[0,-9,-17,3,17,9,-3,5,-11,7,2,0,14,-103,-21,0,-2,-11,0,11,-14,0,103,11,21,-5,-7,0],
[0,-96,272,-18,-272,96,18,-13,-646,-586,81,0,49,-4,-34,0,-81,92,0,-92,-49,0,4,646,34,13,586,0],[12,-310,-37,109,-37,-310,109,-79,-63,154,59,182,39,-5,41,123,59,-296,12,-296,39,296,-5,-63,41,-79,154,12],
[0,9,91,-12,-91,-9,12,-101,69,-35,-16,0,15,-24,-18,0,16,-20,-27,20,-15,0,24,-69,18,101,35,27],[22,-67,47,33,47,-67,33,48,0,108,140,161,123,17,-291,-931,140,10,12,10,123,57,17,0,-291,48,108,12],
[0,-16,88,61,-88,16,-61,130,73,-29,52,0,16,-8,-32,0,-52,19,-7,-19,-16,0,8,-73,32,-130,29,7]
]
private theorem pf73_2_ok : pf12Check pf73_2_pts 6 125 40 pf73_2_vecs = true := by decide
private lemma extraG_pf73_2 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf73_2_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (6 / 125 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf73_2_pts 6 125 40 pf73_2_vecs pf73_2_ok g h
  norm_num at h0 ⊢; exact h0

private def pf73_3_pts : List Nat := [0,3,6,7,8,10,15]
private def pf73_3_vecs : List (List Int) := [
[54,26,-66,9,-1,42,38,136,19,-62,-109,63,32,-62,15,32,-47,-3,46,3,-4,14,-96,18,74,-53,-69,-59],[3,270,-10,-50,-8,-21,-8,-27,-9,38,-23,8,-107,-16,1,243,38,-11,-58,-24,-10,0,-16,-119,-22,67,-14,-12],
[23,-7,6,51,-10,-24,-7,46,-26,18,32,54,-97,22,-25,-10,24,8,-22,-41,4,-96,-13,17,66,-33,33,26],[-3,48,30,295,23,-60,28,-8,-6,-18,-7,122,558,13,-173,33,88,-18,8,139,-7,-473,16,-426,-77,7,-14,3],
[-22,26,110,3,0,409,-399,14,3,24,-200,424,-34,-8,-145,-65,-3,-69,0,-112,16,42,7,43,-377,-8,176,-4],[-4,1,-3,7,-4,22,18,-24,-37,9,-7,1,-2,1,8,4,9,0,6,12,0,-3,-9,7,0,-16,-4,1],
[-1,1,1,1,0,5,6,1,6,-1,2,-2,-1,33,-4,1,5,1,1,-2,2,1,-1,1,-1,-2,3,-35],[2,-1,1,0,-1,15,20,-5,16,4,5,-10,0,-8,-22,1,3,1,-3,-14,5,0,-14,0,-3,-1,5,6],
[97,-11,-43,36,9,-44,-51,25,34,83,-51,-74,-4,27,37,-1,86,-22,-10,44,16,-18,-82,44,-90,-9,-11,24],[54,-20,-318,17,6,253,-220,17,6,7,560,49,18,8,20,44,16,34,1,-48,-2,-20,-22,-6,-59,6,-459,-4],
[11,-10,-59,-62,-12,-328,224,-13,-6,-24,97,348,-171,-6,-478,-5,-60,-30,0,487,10,127,-13,137,-252,-8,-151,-11],[3,70,87,-479,20,29,-39,14,0,124,4,-6,172,6,-44,43,-33,42,2,40,-3,-344,-2,294,54,3,-29,-23],
[17,-3,1,-39,-20,5,9,57,-27,-8,13,-31,-4,63,-21,23,-24,-4,89,-11,-27,10,12,-43,-35,-48,18,67],[-1,-98,-84,7,14,-169,303,-10,11,49,70,244,61,3,312,114,-147,-5,-18,-303,7,-84,-7,84,-332,26,35,-14],
[-12,-466,48,-47,38,39,-58,-5,4,-242,-54,22,-2,17,-40,502,224,9,-84,40,-13,-5,11,39,43,71,11,48],[-12,222,-44,-104,-11,-41,87,-3,9,-476,28,50,21,15,72,-208,458,29,38,-76,1,-25,18,91,-95,-16,3,90],
[59,-2,342,42,0,-19,-4,10,3,-2,-22,8,-36,6,33,-15,-2,395,2,-27,-27,22,-86,-37,-77,-24,-219,5],[78,-12,-3,4,-14,7,13,-20,-17,0,-19,-10,-19,-30,-23,-8,7,-5,45,-23,-20,-19,59,1,-4,50,-17,-31],
[0,-6,-4,-12,68,3,2,-1,-11,-13,-11,-10,-23,0,0,-7,-12,-2,11,0,65,-16,3,-21,-9,1,-11,1],[9,-5,5,-9,-81,-4,-4,13,-15,-5,2,-3,8,-2,3,1,-3,0,-14,0,80,4,6,-8,-3,4,-2,-3],
[15,-6,-1,-10,-22,7,-10,-50,51,-21,15,16,-27,-7,34,1,-18,7,46,37,3,-26,-33,-21,7,-4,27,-5],[-35,-14,-5,-9,-14,35,29,42,4,8,-11,-9,-30,2,21,-20,6,1,-12,32,-17,-25,1,-21,-16,51,-8,5],
[-33,99,-20,186,-20,44,-30,4,-1,-178,-8,-154,-15,30,-30,80,-193,49,-20,51,3,-109,46,204,-93,34,32,34],[63,2,-37,-16,-11,10,11,-86,7,-28,-79,57,24,163,-13,-35,-61,-12,-59,-31,-5,15,-47,-5,68,104,-68,123],
[19,-1,8,-7,8,-2,-4,9,-31,-12,22,-3,7,-5,-1,-5,-8,-1,-7,3,-6,7,-33,-5,-3,25,25,-10],[-26,-25,-318,-52,-1,-22,-36,-18,-34,45,-70,7,22,-10,-67,-11,16,382,-20,-8,3,17,39,-41,-2,16,161,-13],
[-74,-2,-4,21,-12,-35,-24,-7,-15,17,-9,1,2,-2,-24,6,18,-3,86,-36,15,-2,-49,24,9,58,-19,-3]
]
private theorem pf73_3_ok : pf12Check pf73_3_pts 6 125 20 pf73_3_vecs = true := by decide
private lemma extraG_pf73_3 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts pf73_3_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (6 / 125 : ℝ) * Aval g ^ 2 := by
  have h0 := pf12_of_check pf73_3_pts 6 125 20 pf73_3_vecs pf73_3_ok g h
  norm_num at h0 ⊢; exact h0

private def hm_2x3_pts : List Nat := [0,1,2,5,6,7]
private def hm_2x3_LH : List (List Int) := [
[229],[0,690],[0,0,206],[0,0,0,693],[0,0,0,0,437],[0,0,0,0,0,32],[0,0,0,0,0,0,690],[-211,0,0,0,0,0,0,44],[0,688,0,0,0,0,0,0,48],[0,0,0,0,0,0,0,0,0,437],[0,0,0,485,0,0,0,0,0,0,44],[0,0,0,0,434,0,0,0,0,0,0,51],
[0,0,0,0,0,0,0,0,0,0,0,0,206],[0,0,0,0,0,0,688,0,0,0,0,0,0,48],[224,0,0,0,0,0,0,-23,0,0,0,0,0,0,40],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32],[0,0,0,0,0,0,0,0,0,434,0,0,0,0,0,0,51],[0,0,0,692,0,0,0,0,0,0,17,0,0,0,0,0,0,43],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,693],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,437],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32],[-224,0,0,0,0,0,0,22,0,0,0,0,0,0,-14,0,0,0,0,0,0,37],
[0,688,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,45],[0,0,201,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,437],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,485,0,0,0,0,0,0,44],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,434,0,0,0,0,0,0,51],[0,0,0,0,0,0,688,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,45],[211,0,0,0,0,0,0,-21,0,0,0,0,0,0,13,0,0,0,0,0,0,-9,0,0,0,0,0,0,35],
[0,688,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,41],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,434,0,0,0,0,0,0,51],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,692,0,0,0,0,0,0,17,0,0,0,0,0,0,43],[0,0,0,0,0,0,0,0,0,0,0,0,201,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,45],
[0,0,0,0,0,0,688,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,41],
[-224,0,0,0,0,0,0,22,0,0,0,0,0,0,-14,0,0,0,0,0,0,8,0,0,0,0,0,0,-7,0,0,0,0,0,0,35]
]
private def hm_2x3_LG : List (List Int) := [
[241],[0,324],[0,0,4100],[0,0,0,215],[0,0,0,0,3087],[0,0,0,0,0,4900],[0,0,308,0,0,0,335],[0,0,0,0,0,0,0,354],[0,0,0,0,3064,0,0,0,381],[0,0,0,0,0,3425,0,0,0,422],[0,0,0,0,0,0,0,0,0,0,3088],[0,0,0,0,0,0,0,0,0,0,0,248],
[0,0,0,0,0,4888,0,0,0,119,0,0,307],[0,0,0,0,0,0,0,0,0,0,3063,0,0,391],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,77],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,252],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,330],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4101],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,307,337],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,324],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,253]
]
private theorem hm_2x3_ok : hermCheck hm_2x3_pts 7 50 50 5 hm_2x3_LH hm_2x3_LG = true := by decide
private lemma extraG_hm_2x3 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hm_2x3_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (7 / 50 : ℝ) * Aval g ^ 2 := by
  have h0 := herm_of_check hm_2x3_pts 7 50 50 5 hm_2x3_LH hm_2x3_LG hm_2x3_ok g h
  norm_num at h0 ⊢; exact h0

private def hm_73_pts : List Nat := [0,2,4,5,6,7,10]
private def hm_73_LH : List (List Int) := [
[490],[0,1119],[0,0,1170],[0,0,0,1077],[0,0,0,0,1018],[0,0,0,0,0,983],[0,0,0,0,0,0,50],[0,0,0,0,0,0,0,1119],[-142,0,0,0,0,0,0,0,474],[0,1117,0,0,0,0,0,0,0,71],[0,0,0,0,0,0,0,0,0,0,1121],[0,0,0,0,0,0,0,0,0,0,0,987],
[0,0,0,1117,0,0,0,0,0,0,0,0,103],[0,0,0,0,0,0,0,0,0,0,0,0,0,50],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1170],[0,0,0,0,0,0,0,1117,0,0,0,0,0,0,0,71],[-396,0,0,0,0,0,0,0,-265,0,0,0,0,0,0,0,115],
[0,0,0,0,978,0,0,0,0,0,0,0,0,0,0,0,0,100],[0,0,0,0,0,1012,0,0,0,0,0,0,0,0,0,0,0,0,103],[0,0,0,0,0,0,0,0,0,0,1073,0,0,0,0,0,0,0,0,99],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1077],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1121],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,983],[-360,0,0,0,0,0,0,0,-265,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,173],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1112,0,0,0,0,0,0,0,0,0,0,104],[0,1160,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97],[0,0,0,1098,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1012,0,0,0,0,103],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,987],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1018],
[0,0,1112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104],[-133,0,0,0,0,0,0,0,412,0,0,0,0,0,0,0,-76,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,79],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1112,0,0,0,0,0,0,0,0,0,0,78,0,0,0,0,0,0,0,68],[0,0,0,0,0,0,0,0,0,0,0,1102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,978,0,0,0,0,100],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1073,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99],[0,0,0,0,0,0,0,1160,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97],
[0,0,1112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,78,0,0,0,0,0,0,0,68],[440,0,0,0,0,0,0,0,-26,0,0,0,0,0,0,0,-78,0,0,0,0,0,0,0,-146,0,0,0,0,0,0,0,19,0,0,0,0,0,0,0,92],
[0,0,0,0,0,0,0,0,0,0,1098,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1098,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0,0,0,0,0,62],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1098,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,0,62],
[37,0,0,0,0,0,0,0,37,0,0,0,0,0,0,0,371,0,0,0,0,0,0,0,-58,0,0,0,0,0,0,0,-183,0,0,0,0,0,0,0,-164,0,0,0,0,0,0,0,214]
]
private def hm_73_LG : List (List Int) := [
[211],[0,233],[0,0,341],[0,0,0,1283],[0,0,0,0,1324],[0,0,0,0,0,243],[0,0,0,0,0,0,3058],[0,0,2,0,0,0,0,160],[0,0,0,0,0,0,0,0,219],[0,0,0,0,0,-35,0,0,0,238],[0,0,0,0,0,0,0,0,0,0,91],[0,0,0,0,0,0,0,0,0,0,0,217],
[0,0,0,0,0,0,0,0,0,0,0,0,3065],[0,0,0,0,0,0,0,0,0,0,0,0,0,210],[0,0,0,0,0,0,0,0,0,0,0,-44,0,0,236],[0,0,0,1270,0,0,0,0,0,0,0,0,0,0,0,373],[0,0,0,0,1232,0,0,0,0,0,0,0,0,0,0,0,346],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3058],
[0,0,0,0,0,0,176,0,0,0,0,0,0,0,0,0,0,0,228],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,188],[0,0,0,0,0,0,0,0,0,0,0,0,97,0,0,0,0,0,0,0,291],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71],
[0,0,0,0,0,0,0,0,0,0,0,0,424,0,0,0,0,0,0,0,6,0,166],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,193],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,176,0,0,0,0,0,0,0,228],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73]
]
private theorem hm_73_ok : hermCheck hm_73_pts 6 125 50 2 hm_73_LH hm_73_LG = true := by decide
private lemma extraG_hm_73 (g : F2 → ℂ) (h : ∀ x : F2, x ∉ setOfPts hm_73_pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (6 / 125 : ℝ) * Aval g ^ 2 := by
  have h0 := herm_of_check hm_73_pts 6 125 50 2 hm_73_LH hm_73_LG hm_73_ok g h
  norm_num at h0 ⊢; exact h0

private abbrev K := WitKind.col
private abbrev J := WitKind.aff

/-! ### Section 5b: Canonical orbit witness tables and lockstep kernel verification -/

private def dirListNat : List (Nat × Nat) := [(1,0),(0,1),(1,1),(1,2),(1,3),(1,4)]

private def ptsLineCnt (pts : List Nat) (lx ly r : Nat) : Nat :=
  pts.foldl (fun acc p => if (lx * (p / 5) + ly * (p % 5)) % 5 == r then acc + 1 else acc) 0

private def ptsMaxLine (pts : List Nat) : Nat :=
  dirListNat.foldl (fun best (lx, ly) =>
    (List.range 5).foldl (fun b r => max b (ptsLineCnt pts lx ly r)) best) 0

private def ptsIs2x3 (pts : List Nat) : Bool :=
  pts.length == 6 &&
  (dirListNat.any fun (lx, ly) =>
    ((List.range 5).foldl (fun acc r => if ptsLineCnt pts lx ly r == 3 then acc + 1 else acc) 0) == 2) &&
  (dirListNat.any fun (lx, ly) =>
    ((List.range 5).foldl (fun acc r => if ptsLineCnt pts lx ly r == 2 then acc + 1 else acc) 0) == 3)

private def ptsIs4e4 (pts : List Nat) : Bool :=
  pts.length == 5 && ptsMaxLine pts == 3 &&
  let k1 := halfShiftsNat.foldl (fun acc h =>
    let c := pts.foldl (fun a2 x =>
      pts.foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0
    if c == 1 then acc + 1 else acc) 0
  let k2 := halfShiftsNat.foldl (fun acc h =>
    let c := pts.foldl (fun a2 x =>
      pts.foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0
    if c == 2 then acc + 1 else acc) 0
  k1 == 2 && k2 == 4

private def freeMl2 : List Nat := [6,7,8,9,11,12,13,16,17,19,21,23,24]

private def tgts_ml2_4 : List (List Nat) := [pf42_0_pts,pf42_1_pts,pf42_2_pts]
private def tgts_ml2_5 : List (List Nat) := [pf52_0_pts,pf52_1_pts]
private def tgts_ml2_6 : List (List Nat) := [pf62_0_pts]
private def tgts_ml3_5 : List (List Nat) := [pf53_0_pts,pf53_1_pts,pf53_2_pts,pf53_3_pts]
private def tgts_ml3_5_4e4 : List (List Nat) := [pf53_3_pts]
private def tgts_ml3_6 : List (List Nat) :=
[hm_2x3_pts,pf63_0_pts,pf63_1_pts,pf63_2_pts,pf63_3_pts,pf63_4_pts,
   pf63_5_pts, pf63_6_pts, pf63_7_pts, pf63_8_pts]
private def tgts_ml3_6_2x3 : List (List Nat) := [hm_2x3_pts]
private def tgts_ml3_7 : List (List Nat) :=
[pf73_0_pts,pf73_1_pts,pf73_2_pts,pf73_3_pts,hm_73_pts]

private def range6to24 : List Nat := List.range' 6 19

private def wit_ml2_4 : List WitKind := [
J 0 0 1 1 0 0 0,J 1 1 0 1 2 0 0,J 1 1 0 0 2 0 0,J 0 1 0 1 1 0 0,J 1 0 1 2 1 0 0,J 2 0 1 1 3 0 2,J 1 1 1 1 0 0 0,J 1 0 1 2 0 0 0,J 1 1 1 0 1 0 0,J 2 1 4 0 2 1 0,J 0 0 1 1 1 0 0,J 2 0 2 1 3 0 2,
J 2 3 3 2 3 2 0
]
private theorem wit_ml2_4_ok : checkWit1 [0, 1, 5] freeMl2 (fun pts => ptsMaxLine pts == 2) (validWit 0 tgts_ml2_4) wit_ml2_4 = true := by decide

private def wit_ml2_5 : List WitKind := [
J 0 1 1 0 4 0 1,J 0 1 1 4 0 0 1,J 0 1 4 4 0 1 1,J 0 4 1 0 4 1 1,J 0 0 1 3 2 0 3,J 0 1 0 0 2 0 1,J 1 0 1 2 4 0 1,J 0 1 2 4 4 0 1,J 0 3 3 3 1 2 0,J 0 1 0 3 3 0 3,J 0 1 0 4 2 0 1,J 1 0 2 2 4 0 1,
J 0 4 0 0 4 1 1,J 0 0 2 2 4 0 1,J 0 0 4 1 1 1 0,J 0 0 4 4 0 1 1,J 0 0 1 1 0 1 0,J 0 0 1 4 4 1 1,J 0 0 1 2 0 0 1,J 1 0 2 2 0 0 1,J 0 0 4 4 2 1 1,J 0 3 4 3 0 2 0,J 0 0 1 3 3 0 3,J 0 4 3 0 3 2 0,
J 0 0 2 3 2 0 3,J 0 0 1 2 4 0 1,J 0 0 4 1 3 1 0,J 0 1 1 3 2 0 3,J 0 1 2 3 2 0 3,J 0 1 4 4 2 1 1,J 0 1 0 0 1 1 0,J 0 1 0 4 4 1 1,
J 0 3 4 3 1 2 0
]
private theorem wit_ml2_5_ok : checkWit2 [0, 1, 5] freeMl2 (fun pts => ptsMaxLine pts == 2) (validWit 0 tgts_ml2_5) wit_ml2_5 = true := by decide

private def wit_ml2_6 : List WitKind := [
J 0 0 2 1 4 0 1,J 0 1 1 1 4 0 1,J 0 0 1 1 4 0 1,J 0 1 0 1 2 1 0,J 0 1 0 1 1 0 1,J 0 0 2 1 0 0 1,J 0 0 1 2 1 1 0,J 0 0 1 2 0 1 0,
J 0 0 1 1 1 0 1,J 0 1 2 1 4 0 1
]
private theorem wit_ml2_6_ok : checkWit3 [0, 1, 5] freeMl2 freeMl2 (fun pts => ptsMaxLine pts == 2) (validWit 0 tgts_ml2_6) wit_ml2_6 = true := by decide

private def wit_ml3_5 : List WitKind := [
J 0 1 0 0 1 0 0,J 1 1 0 0 2 0 1,J 1 1 0 1 3 0 0,J 0 1 0 1 1 0 0,K [0,1,0,1,0],K [0,1,0,0,0],K [0,1,0,0,0],K [0,1,0,1,0],K [0,1,0,0,1],K [0,1,0,0,1],K [0,1,0,0,1],K [0,1,0,0,0],
K [0,1,0,1,0],K [0,1,0,0,0],K [0,1,0,1,1],J 2 0 1 1 4 0 2,
J 3 1 0 0 1 1 0,J 2 3 4 3 1 2 0,K [0,1,0,1,1]
]
private theorem wit_ml3_5_ok : checkWit1 [0, 1, 2, 5] range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 2 tgts_ml3_5) wit_ml3_5 = true := by decide

private def wit_ml3_5_4e4 : List WitKind := [
J 0 1 0 0 1 1 0
]
private theorem wit_ml3_5_4e4_ok : checkWit1 [0, 1, 2, 5] range6to24 (fun pts => ptsMaxLine pts == 3 && ptsIs4e4 pts) (validWit 0 tgts_ml3_5_4e4) wit_ml3_5_4e4 = true := by decide

private def wit_ml3_6 : List WitKind := [
J 0 1 0 0 1 0 0,J 1 1 0 2 3 0 0,J 0 1 0 1 1 0 0,K [0,1,2,2,0,1],J 2 1 0 4 1 0 1,J 3 1 0 1 4 0 0,J 3 1 0 2 1 0 3,J 2 1 0 3 4 0 3,K [0,1,2,2,0,1],J 4 0 1 2 0 0 0,K [0,1,2,2,0,0],J 4 4 4 2 0 2 0,
K [0,1,2,2,0,1],J 2 0 1 4 4 0 2,J 5 0 1 4 4 0 2,J 5 4 0 0 4 1 2,J 2 4 4 0 1 2 0,J 8 4 0 3 4 1 2,J 1 1 0 0 2 0 1,J 1 1 0 0 3 0 0,K [0,1,2,1,0,2],K [0,1,2,2,0,1],K [0,1,2,2,1,0],K [0,1,2,1,0,2],
K [0,1,2,2,1,0],K [0,1,2,1,0,2],K [0,1,2,2,0,1],K [0,1,2,1,0,1],K [0,1,2,1,0,0],K [0,1,2,1,0,2],J 4 4 0 0 1 1 0,J 7 4 0 1 1 1 0,J 4 4 0 0 4 1 2,J 6 4 0 3 1 1 0,J 6 4 0 3 4 1 2,J 0 1 0 2 1 0 0,
K [0,1,2,1,2,0],K [0,1,2,0,1,2],K [0,1,2,0,2,1],K [0,1,2,1,2,0],K [0,1,2,0,1,2],K [0,1,2,0,2,1],K [0,1,2,0,1,1],K [0,1,2,0,1,0],K [0,1,2,0,1,2],K [0,1,2,0,1,2],J 6 4 0 0 1 1 0,J 6 4 0 1 4 1 2,
J 4 4 0 2 1 1 0,J 7 4 0 3 1 1 0,J 4 4 0 3 4 1 2,J 3 1 0 0 4 0 0,J 3 1 0 3 1 0 3,J 2 1 0 2 4 0 3,K [0,1,2,0,2,1],J 2 1 0 0 1 0 1,J 4 3 4 2 0 2 0,K [0,1,2,0,2,1],K [0,1,2,0,2,1],J 4 1 1 2 0 0 0,
K [0,1,2,0,2,0],J 8 4 0 0 1 1 0,J 2 1 1 3 4 0 2,J 5 1 1 3 4 0 2,J 5 3 4 1 1 2 0,J 2 3 4 1 1 2 0,K [0,1,2,1,2,0],K [0,1,2,1,2,0],K [0,1,2,1,0,2],J 4 4 4 1 0 2 0,K [0,1,0,1,2,2],K [0,1,0,1,2,2],
J 8 4 4 0 2 2 0,K [0,1,2,2,0,1],J 3 0 1 4 0 0 0,J 4 4 4 0 1 2 0,K [0,1,0,2,1,2],K [0,1,0,1,0,1],K [0,1,2,0,2,0],K [0,1,2,0,2,1],K [0,1,2,0,0,1],J 3 0 1 3 0 0 0,J 4 0 1 3 4 0 2,J 9 0 1 2 4 0 2,
K [0,1,0,0,1,2],K [0,1,0,1,1,2],K [0,1,2,1,0,2],J 6 0 1 3 0 0 0,K [0,1,0,2,1,2],J 9 2 1 1 1 0 4,K [0,1,0,1,2,2],K [0,1,2,1,2,0],K [0,1,2,0,2,1],J 4 3 4 0 1 2 0,J 3 3 4 3 0 2 0,K [0,1,0,1,1,2],
K [0,1,0,0,1,2],J 9 3 4 1 4 2 1,K [0,1,0,1,2,2],J 9 0 4 1 1 2 0,K [0,1,0,2,1,2],J 6 3 4 3 0 2 0,K [0,1,2,1,2,0],J 4 1 1 1 0 0 0,K [0,1,0,1,2,2],K [0,1,2,0,2,1],J 8 1 1 1 3 0 4,K [0,1,0,1,2,2],
K [0,1,0,1,0,1],K [0,1,0,2,1,2],J 4 1 1 3 4 0 2,J 3 3 4 4 0 2 0,K [0,1,0,0,1,1],K [0,1,0,0,1,1],J 6 1 1 1 0 0 0,J 6 4 4 1 0 2 0,K [0,1,0,2,0,1],J 8 1 1 1 0 0 0,J 8 4 4 1 0 2 0,K [0,1,0,2,0,1],
K [0,1,2,1,2,0],K [0,1,2,2,1,0],K [0,1,2,0,1,2],J 3 2 0 0 4 0 0,K [0,1,0,2,1,2],K [0,1,0,2,1,2],J 8 3 4 0 2 2 0,K [0,1,2,0,2,1],J 3 2 0 2 1 0 3,K [0,1,2,2,1,0],K [0,1,2,0,1,2],K [0,1,2,2,0,1],
J 8 0 1 1 3 0 4,K [0,1,0,2,1,2],K [0,1,0,2,1,2],J 2 2 0 4 1 0 1,K [0,1,2,1,2,0],K [0,1,0,1,1,2],J 3 1 1 1 0 0 0,J 4 1 1 0 4 0 2,J 9 1 1 2 1 0 4,K [0,1,0,1,0,2],J 2 2 0 2 4 0 3,K [0,1,0,1,0,1],
J 6 1 1 2 0 0 0,J 6 4 4 2 0 2 0,K [0,1,0,1,0,1],K [0,1,0,1,0,2],J 9 4 4 0 1 2 0,J 4 4 4 2 1 2 0,J 3 4 4 1 0 2 0,K [0,1,0,1,1,2],J 2 0 1 1 4 0 2,J 4 1 0 0 1 1 0,J 6 1 0 0 1 1 0,J 8 1 0 0 1 1 0,
J 5 1 0 0 1 1 0,J 7 1 0 0 1 1 0,J 6 1 0 3 4 1 2,J 5 1 0 3 4 1 2,
J 4 1 0 3 4 1 2,J 2 3 4 3 1 2 0
]
private theorem wit_ml3_6_ok : checkWit2 [0, 1, 2, 5] range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 3 tgts_ml3_6) wit_ml3_6 = true := by decide

private def wit_ml3_6_2x3 : List WitKind := [
J 0 1 0 0 1 0 0,J 0 1 0 1 1 0 0,J 0 1 0 2 1 0 0
]
private theorem wit_ml3_6_2x3_ok : checkWit2 [0, 1, 2, 5] range6to24 (fun pts => ptsMaxLine pts == 3 && ptsIs2x3 pts) (validWit 0 tgts_ml3_6_2x3) wit_ml3_6_2x3 = true := by decide

private def wit_ml4_6 : List WitKind := [
K [0,1,2,3,3,0],K [0,1,2,3,2,1],K [0,1,2,3,1,2],K [0,1,2,3,0,3],K [0,1,2,3,1,0],K [0,1,2,3,0,0],K [0,1,2,3,0,1],K [0,1,2,3,0,1],K [0,1,2,3,0,1],K [0,1,2,3,0,1],K [0,1,2,3,0,1],K [0,1,2,3,0,0],
K [0,1,2,3,0,2],K [0,1,2,3,0,1],K [0,1,2,3,1,1],K [0,1,2,3,2,2],
K [0,1,2,3,3,3],K [0,1,2,3,4,4],K [0,1,2,3,0,0]
]
private theorem wit_ml4_6_ok : checkWit1 [0, 1, 2, 3, 5] range6to24 (fun pts => ptsMaxLine pts == 4) (validWit 5 []) wit_ml4_6 = true := by decide

private def wit_ml3_7_c0 : List WitKind := [
K [0,1,2,3,4,0,1],K [0,1,2,2,3,0,1],K [0,1,2,2,3,4,0],J 1 1 0 1 4 0 1,J 1 1 0 1 1 0 4,K [0,1,2,2,3,0,1],K [0,1,2,2,3,0,4],K [0,1,2,2,3,0,1],
K [0,1,2,2,3,0,4],K [0,1,2,2,3,0,4],K [0,1,2,2,3,4,3],K [0,1,2,2,3,0,3],K [0,1,2,3,4,0,3],J 1 4 0 4 4 1 2,J 1 4 0 4 1 1 0,J 4 1 0 0 2 0 0,K [0,1,2,3,4,1,0],J 0 1 0 2 3 0 0,J 0 1 0 4 2 0 1,K [0,1,2,3,4,1,0],
K [0,1,2,3,4,1,4],K [0,1,2,3,4,1,0],K [0,1,2,3,4,1,0],K [0,1,2,3,4,1,2],K [0,1,2,3,4,1,3],J 0 4 0 0 1 1 0,K [0,1,2,3,4,1,3],K [0,1,2,3,4,1,3],J 0 4 0 4 4 1 2,J 4 4 0 3 4 1 2,K [0,1,2,3,4,2,0],J 1 1 0 0 4 0 1,
J 1 1 0 2 1 0 4,K [0,1,2,3,0,4,1],K [0,1,2,3,0,2,1],K [0,1,2,3,0,2,4],K [0,1,2,3,0,2,4],K [0,1,2,3,0,2,1],K [0,1,2,3,0,2,4],K [0,1,2,3,0,2,1],
J 1 4 0 0 1 1 0,K [0,1,2,3,4,2,3],K [0,1,2,3,0,2,3],K [0,1,2,3,0,4,3],J 1 4 0 3 4 1 2,K [0,1,2,2,3,4,0],K [0,1,2,2,3,1,0],K [0,1,2,3,0,1,2],K [0,1,2,3,0,4,2],J 4 0 1 2 0 0 0,K [0,1,0,2,3,4,2],J 4 4 4 0 2 2 0,
K [0,1,0,2,3,4,4],K [0,1,0,2,3,4,4],K [0,1,0,2,3,0,1],K [0,1,0,2,3,4,2],K [0,1,2,3,4,1,0],K [0,1,2,3,4,0,1],J 0 0 1 1 0 0 0,K [0,1,0,2,3,4,2],
K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,4],J 1 0 1 1 0 0 0,K [0,1,0,2,3,1,2],K [0,1,0,2,3,0,3],K [0,1,0,2,3,1,1],K [0,1,2,3,4,2,0],K [0,1,2,3,4,1,0],
K [0,1,0,2,3,2,3],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,1],K [0,1,0,2,3,4,2],K [0,1,0,2,3,4,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,2],K [0,1,0,2,3,4,3],
K [0,1,0,2,3,3,4],K [0,1,0,2,3,4,3],K [0,1,0,2,3,3,1],K [0,1,0,2,3,3,4],K [0,1,0,2,3,3,2],K [0,1,0,2,3,4,2],K [0,1,0,2,3,1,2],K [0,1,0,2,3,1,4],
K [0,1,0,2,3,4,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,4,3],J 0 4 4 1 0 2 0,K [0,1,0,2,3,0,2],K [0,1,0,2,3,1,3],J 1 4 4 1 0 2 0,
K [0,1,0,2,3,1,1],K [0,1,2,2,0,3,4],K [0,1,2,2,0,3,4],K [0,1,2,2,0,1,3],K [0,1,2,2,0,3,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,2],K [0,1,0,2,3,1,3],
K [0,1,0,2,3,3,1],K [0,1,0,2,3,4,2],K [0,1,2,2,0,3,4],K [0,1,2,2,0,3,1],K [0,1,2,2,3,0,4],K [0,1,0,2,3,4,2],K [0,1,0,2,3,4,2],K [0,1,0,2,3,3,4],
K [0,1,2,2,0,3,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,0,4],K [0,1,2,2,0,3,4],K [0,1,0,2,3,4,2],
K [0,1,0,2,3,4,3],K [0,1,2,3,0,2,4],K [0,1,0,2,3,1,2],K [0,1,0,2,3,1,3],K [0,1,0,2,3,1,4],K [0,1,0,2,3,2,1],K [0,1,0,2,3,3,2],K [0,1,2,3,4,2,3],
K [0,1,2,3,4,3,4],K [0,1,0,2,3,2,3],K [0,1,0,2,3,3,2],K [0,1,2,3,4,3,0],K [0,1,2,3,4,3,1],K [0,1,0,2,3,3,2],K [0,1,2,3,4,3,1],K [0,1,0,2,3,3,2],
K [0,1,2,1,3,4,0],J 0 1 0 1 3 0 0,J 0 1 0 0 2 0 1,K [0,1,2,1,3,4,0],J 4 1 0 1 2 0 0,K [0,1,2,1,3,4,3],K [0,1,2,1,3,4,4],K [0,1,2,1,3,4,0],K [0,1,2,1,3,4,0],K [0,1,2,1,3,4,2],K [0,1,2,1,3,4,3],J 0 4 0 1 4 1 2,
J 4 4 0 0 4 1 2,J 0 4 0 3 1 1 0,K [0,1,2,1,3,4,3],J 0 1 0 0 3 0 0,J 0 1 0 1 2 0 1,K [0,1,2,3,1,4,0],J 4 1 0 1 3 0 4,K [0,1,2,3,1,4,0],K [0,1,2,3,1,4,2],K [0,1,2,3,1,4,4],K [0,1,2,3,1,4,3],K [0,1,2,3,1,4,0],
K [0,1,2,3,1,4,0],J 4 4 0 0 1 1 0,J 0 4 0 1 1 1 0,K [0,1,2,3,1,4,3],K [0,1,2,3,1,4,3],J 0 4 0 3 4 1 2,K [0,1,2,3,0,2,4],K [0,1,2,1,3,2,0],
K [0,1,2,1,0,3,2],K [0,1,2,3,1,0,2],K [0,1,2,1,0,2,3],K [0,1,2,3,1,4,3],K [0,1,2,1,0,3,0],K [0,1,2,3,1,0,4],K [0,1,2,3,0,2,4],K [0,1,2,3,0,1,4],
K [0,1,2,3,1,0,3],K [0,1,2,1,3,0,4],K [0,1,2,2,3,4,0],K [0,1,2,3,0,1,4],K [0,1,2,2,3,0,1],K [0,1,2,2,0,3,4],K [0,1,2,2,0,3,4],K [0,1,2,2,0,3,4],
K [0,1,2,2,3,1,0],K [0,1,2,3,0,1,2],K [0,1,2,2,3,0,3],K [0,1,2,2,0,3,4],K [0,1,2,3,0,2,3],J 3 3 2 3 0 3 0,J 3 3 3 3 0 2 0,K [0,1,2,1,3,2,0],
K [0,1,2,2,1,3,0],K [0,1,2,1,3,4,3],K [0,1,2,2,1,0,3],K [0,1,2,1,3,2,4],K [0,1,2,1,3,2,4],K [0,1,2,1,3,4,4],K [0,1,2,2,3,0,4],K [0,1,2,3,1,2,4],
K [0,1,2,1,3,2,3],K [0,1,2,3,4,2,0],J 2 1 0 1 2 0 2,K [0,1,2,3,0,2,1],K [0,1,2,1,0,3,2],K [0,1,2,3,0,1,3],K [0,1,2,3,0,1,4],K [0,1,2,3,4,0,4],
K [0,1,2,2,3,0,1],J 2 1 0 1 3 0 1,K [0,1,2,2,1,3,0],K [0,1,2,2,3,0,4],K [0,1,2,2,3,1,3],K [0,1,2,3,4,0,3],K [0,1,2,1,0,2,3],K [0,1,2,1,0,3,4],
K [0,1,2,1,0,3,2],K [0,1,2,1,0,3,4],K [0,1,2,2,0,3,4],K [0,1,2,3,1,2,4],K [0,1,2,3,1,1,4],J 2 0 3 4 3 0 2,K [0,1,2,1,0,3,4],K [0,1,2,1,0,3,4],
K [0,1,2,1,0,3,2],K [0,1,2,2,3,4,3],K [0,1,2,2,0,1,3],K [0,1,2,3,0,4,3],K [0,1,2,1,0,3,4],K [0,1,2,1,0,3,4],K [0,1,2,1,3,0,4],K [0,1,2,2,0,3,4],
J 2 0 2 4 2 1 3,K [0,1,2,1,3,1,4],K [0,1,2,1,0,3,4],K [0,1,2,1,3,2,4],J 3 4 0 2 1 1 1,J 3 1 2 3 3 1 2,K [0,1,2,1,3,0,4],J 3 4 0 2 4 1 3,K [0,1,2,3,0,3,4],K [0,1,2,3,1,0,4],J 3 1 3 3 2 0 3,K [0,1,2,2,3,3,4],
K [0,1,2,3,4,4,3],K [0,1,2,3,4,3,4],K [0,1,2,1,3,3,4],K [0,1,2,3,0,3,4],K [0,1,2,3,4,4,3],K [0,1,2,3,4,3,4],K [0,1,2,3,1,3,4],K [0,1,2,3,4,4,3],
K [0,1,2,3,4,3,4]
]
private theorem wit_ml3_7_c0_ok : checkWit3 [0, 1, 2, 5] (List.range' 6 2) range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 5 tgts_ml3_7) wit_ml3_7_c0 = true := by decide

private def wit_ml3_7_c1 : List WitKind := [
J 1 1 0 3 1 0 4,K [0,1,2,0,3,4,1],K [0,1,2,0,2,3,1],K [0,1,2,3,2,4,0],J 1 1 0 4 4 0 1,K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,1],K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,1],J 1 4 0 2 4 1 2,J 1 4 0 1 1 1 0,
K [0,1,2,3,2,4,3],K [0,1,2,0,2,3,3],K [0,1,2,0,3,4,3],K [0,1,2,1,3,2,0],K [0,1,2,3,2,1,0],K [0,1,2,1,2,0,3],K [0,1,2,3,4,0,2],J 2 0 1 3 2 0 1,
K [0,1,2,1,2,3,0],K [0,1,2,3,2,0,1],K [0,1,2,3,4,0,4],K [0,1,2,3,2,0,4],K [0,1,2,3,2,1,3],K [0,1,2,0,3,2,4],K [0,1,2,1,3,2,0],K [0,1,2,0,1,3,2],
K [0,1,2,0,1,2,3],K [0,1,2,1,3,4,3],K [0,1,2,0,1,3,0],K [0,1,2,1,3,0,4],K [0,1,2,1,3,0,3],K [0,1,2,3,1,0,4],K [0,1,2,0,3,2,4],K [0,1,2,0,3,1,4],
K [0,1,2,3,2,4,0],K [0,1,2,0,3,1,4],K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,4],K [0,1,2,3,2,1,0],K [0,1,2,0,3,1,2],K [0,1,2,0,2,3,4],J 3 2 2 3 0 3 0,
J 3 4 3 3 0 2 0,K [0,1,2,3,2,0,3],K [0,1,2,0,2,3,4],K [0,1,2,0,3,2,3],K [0,1,2,3,1,2,0],K [0,1,2,1,2,0,3],K [0,1,2,3,1,2,4],K [0,1,2,1,2,3,2],
K [0,1,2,3,1,4,3],K [0,1,2,1,3,2,4],K [0,1,2,3,1,2,3],K [0,1,2,3,1,4,4],K [0,1,2,3,2,0,4],K [0,1,2,0,3,2,1],K [0,1,2,0,1,3,2],J 2 1 0 0 2 0 2,
K [0,1,2,3,4,0,3],K [0,1,2,0,3,1,3],K [0,1,2,0,3,1,4],K [0,1,2,0,1,3,4],K [0,1,2,0,1,3,4],K [0,1,2,0,1,3,2],K [0,1,2,0,1,3,2],K [0,1,2,3,2,4,3],
K [0,1,2,0,2,1,3],K [0,1,2,0,3,4,3],K [0,1,2,0,1,3,4],K [0,1,2,0,1,3,4],K [0,1,2,0,1,3,4],J 2 0 1 2 3 0 4,K [0,1,2,3,1,1,4],K [0,1,2,3,1,0,4],
K [0,1,2,0,2,3,4],K [0,1,2,0,1,3,4],K [0,1,2,0,1,2,3],J 3 0 2 4 3 1 2,K [0,1,2,3,1,0,4],K [0,1,2,3,1,2,4],J 3 4 0 4 1 1 1,K [0,1,2,0,1,3,4],K [0,1,2,1,3,0,4],J 3 2 3 2 2 0 3,J 3 4 0 0 4 1 3,K [0,1,2,0,3,3,4],
K [0,1,2,1,3,1,4],J 2 1 3 0 3 0 2,K [0,1,2,0,2,3,4],K [0,1,2,1,3,2,4],K [0,1,2,3,4,3,4],K [0,1,2,3,4,3,4],K [0,1,2,3,4,4,3],K [0,1,2,1,3,3,4],
K [0,1,2,3,1,3,4],K [0,1,2,3,4,3,4],K [0,1,2,3,4,4,3],K [0,1,2,3,2,3,4],K [0,1,2,3,4,3,4],K [0,1,2,0,3,3,4],K [0,1,2,3,4,2,0],K [0,1,2,3,4,1,0],
K [0,1,2,3,2,0,1],K [0,1,0,2,3,3,4],K [0,1,0,2,3,4,3],K [0,1,0,2,3,3,2],K [0,1,0,2,3,3,4],K [0,1,0,2,3,3,1],K [0,1,0,2,3,4,4],K [0,1,0,2,3,1,4],
K [0,1,0,2,3,1,2],K [0,1,0,2,3,4,2],K [0,1,0,2,3,2,4],K [0,1,2,0,3,1,4],K [0,1,2,3,4,0,1],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,3],K [0,1,0,2,3,4,2],
K [0,1,0,2,3,2,1],K [0,1,0,2,3,4,3],K [0,1,0,2,3,1,2],K [0,1,0,2,3,1,4],K [0,1,0,2,3,4,4],K [0,1,2,0,3,2,4],K [0,1,2,3,4,1,0],J 0 3 4 1 0 2 0,
K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,4,2],K [0,1,0,2,3,1,1],K [0,1,0,2,3,0,3],K [0,1,0,2,3,1,2],J 1 3 4 1 0 2 0,K [0,1,2,3,2,4,0],
J 4 3 4 2 0 2 0,J 4 1 1 1 3 0 4,K [0,1,0,2,3,4,2],K [0,1,0,2,3,0,1],K [0,1,0,2,3,4,4],K [0,1,0,2,3,4,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,4],J 0 1 1 1 0 0 0,K [0,1,0,2,3,4,3],K [0,1,0,2,3,1,1],J 1 1 1 1 0 0 0,
K [0,1,0,2,3,1,3],K [0,1,0,2,3,0,2],K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,1],K [0,1,2,0,2,3,4],K [0,1,0,2,3,4,2],K [0,1,0,2,3,4,2],K [0,1,0,2,3,4,2],
K [0,1,2,0,3,2,4],K [0,1,2,0,2,3,4],K [0,1,2,0,2,1,3],K [0,1,2,0,2,3,4],K [0,1,0,2,3,3,1],K [0,1,0,2,3,1,3],K [0,1,0,2,3,1,2],K [0,1,0,2,3,1,4],
K [0,1,2,0,2,3,4],K [0,1,2,0,2,3,4],K [0,1,0,2,3,2,1],K [0,1,0,2,3,1,4],K [0,1,0,2,3,1,3],K [0,1,0,2,3,1,2],K [0,1,0,2,3,4,3],K [0,1,2,3,2,0,4],
K [0,1,0,2,3,4,3],K [0,1,0,2,3,4,2],K [0,1,0,2,3,0,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,1,4],K [0,1,0,2,3,2,3],
K [0,1,2,3,4,1,3],K [0,1,2,3,4,1,3],K [0,1,0,2,3,3,2],K [0,1,0,2,3,2,3],K [0,1,2,3,4,2,3],K [0,1,2,3,4,3,4],K [0,1,0,2,3,2,3],K [0,1,2,3,4,3,0],
K [0,1,0,2,3,2,3]
]
private theorem wit_ml3_7_c1_ok : checkWit3 [0, 1, 2, 5] (List.range' 8 2) range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 5 tgts_ml3_7) wit_ml3_7_c1 = true := by decide

private def wit_ml3_7_c2 : List WitKind := [
K [0,1,2,1,2,3,0],K [0,1,2,3,4,3,1],K [0,1,2,2,3,0,4],K [0,1,0,1,2,3,4],K [0,1,0,1,2,3,2],K [0,1,0,1,2,3,3],K [0,1,0,2,3,2,1],J 0 0 1 3 0 0 0,
K [0,1,0,2,3,2,3],K [0,1,0,2,3,2,4],K [0,1,0,1,2,3,4],K [0,1,2,3,1,3,4],K [0,1,2,2,3,1,4],K [0,1,2,2,3,0,3],K [0,1,2,2,3,1,4],K [0,1,2,1,3,1,4],
J 2 0 3 2 3 0 2,K [0,1,2,2,3,0,4],K [0,1,2,3,1,3,4],J 2 3 0 3 2 0 2,K [0,1,2,1,2,3,0],K [0,1,2,3,0,2,4],K [0,1,2,3,4,2,4],K [0,1,2,1,0,2,3],
K [0,1,2,3,0,4,4],K [0,1,2,3,0,1,2],K [0,1,2,3,0,2,4],K [0,1,2,3,1,2,0],K [0,1,0,2,3,4,3],K [0,1,0,2,3,4,3],K [0,1,2,2,0,3,4],K [0,1,0,2,3,4,3],
J 4 4 4 1 0 2 0,K [0,1,0,2,3,4,1],K [0,1,0,1,2,2,3],K [0,1,2,1,3,3,0],K [0,1,2,2,3,3,1],J 1 0 1 1 3 0 4,K [0,1,0,2,3,4,3],K [0,1,0,2,3,3,2],
K [0,1,0,1,2,2,3],K [0,1,2,2,3,3,0],K [0,1,0,2,3,2,3],K [0,1,0,2,3,3,4],K [0,1,0,2,3,4,4],J 1 4 4 2 0 2 0,K [0,1,0,2,3,4,3],J 1 4 4 0 2 2 0,
K [0,1,0,1,2,3,1],K [0,1,0,2,3,1,4],J 4 4 4 0 1 2 0,K [0,1,0,2,3,1,4],K [0,1,0,2,3,3,4],K [0,1,2,3,0,2,3],K [0,1,2,3,0,4,1],K [0,1,0,2,1,3,4],
K [0,1,2,3,0,4,1],K [0,1,0,2,3,2,4],K [0,1,2,0,2,3,4],K [0,1,2,0,3,4,1],K [0,1,0,2,2,3,4],K [0,1,0,2,2,3,4],K [0,1,0,1,2,3,4],K [0,1,0,0,2,3,4],
K [0,1,0,1,2,3,4],K [0,1,0,1,2,3,3],K [0,1,0,2,3,2,4],K [0,1,0,2,2,3,4],K [0,1,0,2,2,3,4],K [0,1,0,1,2,3,2],K [0,1,2,0,1,3,4],K [0,1,2,0,2,3,3],
J 2 1 1 4 3 0 4,K [0,1,2,1,1,3,4],K [0,1,2,0,1,3,4],K [0,1,2,1,3,0,2],J 2 1 1 1 2 0 1,K [0,1,2,3,3,1,4],K [0,1,2,0,2,3,4],K [0,1,2,0,3,1,4],K [0,1,2,2,3,1,4],J 3 2 0 4 1 1 1,J 3 4 2 3 3 1 2,K [0,1,2,2,3,1,4],
K [0,1,2,2,0,1,3],K [0,1,2,0,0,1,3],K [0,1,2,0,3,2,1],K [0,1,0,2,2,3,4],K [0,1,2,2,3,4,0],K [0,1,2,0,3,4,3],K [0,1,0,2,2,3,4],J 1 0 1 2 3 0 4,
K [0,1,0,2,2,3,3],K [0,1,0,2,2,3,4],K [0,1,0,2,3,4,1],K [0,1,0,1,2,3,4],K [0,1,2,1,3,4,0],K [0,1,2,1,3,4,2],J 4 0 1 2 4 0 2,K [0,1,0,2,3,4,2],
K [0,1,0,2,2,3,4],K [0,1,0,0,2,3,2],J 3 3 2 1 0 3 0,K [0,1,0,1,2,3,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,4],K [0,1,0,1,2,3,4],K [0,1,0,1,1,2,3],
K [0,1,0,2,3,3,4],K [0,1,0,2,1,3,4],K [0,1,0,1,2,3,4],K [0,1,0,1,2,3,4],K [0,1,0,2,3,1,4],K [0,1,0,2,1,3,4],K [0,1,0,1,2,3,4],K [0,1,2,2,0,3,4],
K [0,1,2,3,4,2,3],J 2 0 1 3 3 0 4,K [0,1,0,1,2,3,2],K [0,1,0,2,3,4,2],J 3 1 0 4 1 1 1,J 3 1 3 0 2 0 3,K [0,1,0,2,1,2,3],K [0,1,2,3,2,4,1],
K [0,1,0,2,1,3,4]
]
private theorem wit_ml3_7_c2_ok : checkWit3 [0, 1, 2, 5] (List.range' 10 2) range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 5 tgts_ml3_7) wit_ml3_7_c2 = true := by decide

private def wit_ml3_7_c3 : List WitKind := [
K [0,1,2,0,2,3,4],K [0,1,0,1,2,3,4],K [0,1,0,2,2,3,1],K [0,1,0,1,2,3,2],K [0,1,0,1,2,3,3],K [0,1,0,1,2,3,4],K [0,1,0,2,2,3,4],K [0,1,0,2,2,3,3],
J 0 3 4 3 0 2 0,K [0,1,2,0,3,1,4],K [0,1,2,0,3,1,4],J 3 0 3 2 2 0 3,J 3 2 0 2 4 1 3,K [0,1,2,2,3,0,1],K [0,1,2,2,1,3,4],K [0,1,2,0,2,1,3],
K [0,1,2,0,3,1,4],K [0,1,0,2,2,3,4],K [0,1,2,1,3,4,0],K [0,1,2,0,3,4,2],K [0,1,0,1,2,3,4],K [0,1,0,2,2,3,4],K [0,1,0,2,3,4,2],J 4 3 4 0 1 2 0,
K [0,1,0,2,2,3,4],K [0,1,2,0,3,4,3],K [0,1,2,0,3,4,2],K [0,1,0,2,3,4,1],K [0,1,0,2,2,3,4],K [0,1,0,2,2,3,3],J 1 3 4 1 2 2 0,K [0,1,0,1,1,2,3],
J 3 4 3 1 0 2 0,K [0,1,0,1,2,3,4],K [0,1,0,2,1,3,4],K [0,1,0,2,3,1,4],K [0,1,0,1,2,3,4],K [0,1,0,0,2,2,3],K [0,1,0,1,2,3,4],K [0,1,0,2,1,3,4],
K [0,1,0,2,3,3,4],K [0,1,0,1,2,3,4],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,4],K [0,1,0,1,2,3,4],K [0,1,0,2,1,3,4],K [0,1,2,3,0,1,4],J 3 0 2 1 3 1 2,
K [0,1,0,1,2,2,3],K [0,1,0,2,1,3,2],J 3 1 0 2 4 1 3,J 2 2 3 3 3 0 2,K [0,1,0,2,3,2,4],K [0,1,2,3,4,3,0],K [0,1,2,0,2,3,4],K [0,1,0,2,3,4,3],
K [0,1,2,0,2,3,4],K [0,1,0,2,3,4,3],K [0,1,0,2,3,4,1],J 4 1 1 1 0 0 0,K [0,1,0,2,3,4,3],K [0,1,2,0,3,3,1],K [0,1,2,1,3,3,2],K [0,1,0,1,2,2,3],
K [0,1,0,2,3,3,2],K [0,1,0,2,3,4,3],J 1 3 4 0 2 2 0,J 1 1 1 2 0 0 0,K [0,1,2,0,3,2,3],K [0,1,0,2,3,1,4],J 4 1 1 0 4 0 2,K [0,1,0,2,3,1,4],K [0,1,0,1,2,3,2],K [0,1,0,1,2,3,1],J 1 1 1 1 3 0 4,K [0,1,0,2,3,4,3],
K [0,1,0,2,3,4,4],K [0,1,0,2,3,3,4],K [0,1,0,2,3,2,3],K [0,1,0,2,3,2,4],K [0,1,2,3,2,1,4],K [0,1,2,3,0,1,4],K [0,1,0,2,1,3,4],K [0,1,2,3,2,3,0],
K [0,1,0,2,3,3,4],K [0,1,0,0,1,2,3],K [0,1,2,0,3,1,4],K [0,1,0,2,3,3,4],K [0,1,0,2,1,1,3],K [0,1,0,2,1,3,4],K [0,1,0,2,3,3,4],K [0,1,2,2,3,1,4],
K [0,1,0,2,1,3,4],K [0,1,0,2,1,1,3],K [0,1,2,3,4,2,0],K [0,1,0,2,3,4,1],J 1 1 1 2 3 0 4,K [0,1,0,2,3,4,4],K [0,1,0,2,3,4,2],K [0,1,0,2,3,4,2],
K [0,1,0,2,3,4,4],J 1 4 4 1 2 2 0,K [0,1,0,2,3,4,1],K [0,1,0,2,1,2,3],K [0,1,2,3,1,1,4],K [0,1,0,2,0,3,4],K [0,1,2,3,1,2,0],K [0,1,2,3,1,4,1],
K [0,1,0,2,1,3,2]
]
private theorem wit_ml3_7_c3_ok : checkWit3 [0, 1, 2, 5] (List.range' 12 3) range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 5 tgts_ml3_7) wit_ml3_7_c3 = true := by decide

private def wit_ml3_7_c4 : List WitKind := [
K [0,1,2,1,3,4,0],J 4 2 0 0 2 0 0,K [0,1,2,0,3,4,2],J 4 0 1 1 3 0 4,K [0,1,0,2,3,4,2],J 4 3 4 0 2 2 0,K [0,1,2,0,1,3,4],J 0 2 0 0 3 0 0,K [0,1,2,2,1,0,3],K [0,1,2,3,4,1,4],K [0,1,2,0,1,3,3],K [0,1,2,0,3,1,4],
J 1 2 0 1 1 0 4,J 2 0 1 1 2 0 1,K [0,1,2,3,1,2,0],K [0,1,2,0,3,2,1],K [0,1,0,2,3,4,4],K [0,1,0,2,3,2,3],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,1],
K [0,1,0,2,1,2,3],K [0,1,2,3,1,3,0],K [0,1,2,3,2,3,1],K [0,1,0,2,1,2,3],K [0,1,2,3,2,3,0],J 1 3 4 4 0 2 0,J 1 2 0 4 4 0 1,J 0 2 0 4 2 0 1,
K [0,1,0,2,3,2,1],K [0,1,0,2,3,2,4],K [0,1,0,2,3,2,3],K [0,1,0,2,3,4,4],K [0,1,2,0,1,3,4],K [0,1,2,2,3,0,1],K [0,1,2,3,1,0,2],J 2 2 0 3 2 0 2,
K [0,1,2,2,3,1,4],K [0,1,2,2,1,3,3],K [0,1,2,3,4,1,4],K [0,1,2,0,1,2,3],J 1 0 1 4 0 0 0,K [0,1,2,3,0,2,3],K [0,1,2,3,0,1,3],K [0,1,0,2,1,3,2],
K [0,1,2,3,1,2,3],K [0,1,0,2,1,2,3],K [0,1,2,0,2,3,4],K [0,1,0,1,2,3,4],J 0 1 1 2 0 0 0,K [0,1,0,2,3,4,3],K [0,1,0,1,2,3,4],K [0,1,2,1,3,0,2],
K [0,1,2,2,3,0,4],K [0,1,2,3,2,0,4],K [0,1,2,0,2,3,4],K [0,1,2,1,2,3,0],K [0,1,0,2,2,3,4],K [0,1,2,3,1,2,4],J 3 3 2 2 0 3 0,K [0,1,0,1,1,2,3],
K [0,1,0,2,2,3,4],K [0,1,2,3,2,4,0],K [0,1,2,3,0,4,3],K [0,1,0,2,1,3,4],K [0,1,2,3,1,4,0],K [0,1,0,2,0,3,2],K [0,1,0,1,2,3,4],K [0,1,0,2,3,4,4],
J 0 4 4 2 0 2 0,K [0,1,0,1,2,3,4],K [0,1,0,2,3,2,4],K [0,1,2,3,2,1,4],K [0,1,0,1,0,2,3],K [0,1,2,3,4,2,0],K [0,1,2,3,0,4,1],K [0,1,0,2,3,4,2],
K [0,1,0,2,0,2,3],K [0,1,2,3,0,2,4],K [0,1,2,3,0,3,4],K [0,1,0,1,1,2,3],K [0,1,0,2,1,3,4],K [0,1,2,3,0,2,4],J 3 4 3 2 0 2 0,K [0,1,0,2,2,3,4],
K [0,1,2,3,1,4,0],K [0,1,0,2,2,3,4],K [0,1,2,3,2,3,4],J 0 1 0 0 1 1 0,J 1 1 0 0 1 1 0,K [0,1,2,3,1,3,4],J 4 1 0 0 1 1 0,J 1 1 0 3 4 1 2,
K [0,1,2,3,2,3,0],K [0,1,2,3,3,4,1],J 0 1 0 3 4 1 2,K [0,1,2,3,3,4,0]
]
private theorem wit_ml3_7_c4_ok : checkWit3 [0, 1, 2, 5] (List.range' 15 10) range6to24 (fun pts => ptsMaxLine pts == 3) (validWit 5 tgts_ml3_7) wit_ml3_7_c4 = true := by decide



/-! ### Section 5c: Affine line geometry, canonicalization, and universal mu_bound_of_set -/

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
private lemma freeMl2_mem_of :
    ∀ q : Fin 25, q.val / 5 ≠ 0 → q.val % 5 ≠ 0 → (q.val / 5 + q.val % 5) % 5 ≠ 1 →
      q.val ∈ freeMl2 := by decide
private lemma freeMl2_ge6 : ∀ q ∈ freeMl2, 6 ≤ q := by decide
private lemma range6to24_mem_of : ∀ q : Fin 25, 6 ≤ q.val → q.val ∈ range6to24 := by decide
private lemma range6to24_bd : ∀ q ∈ range6to24, 6 ≤ q ∧ q < 25 := by decide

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

private abbrev is2x3F (E : Finset F2) : Prop :=
  E.card = 6 ∧
  (∃ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount E d.1 d.2 r = 3).card = 2) ∧
  (∃ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount E d.1 d.2 r = 2).card = 3)

private def shiftSet (S : Finset F2) (u : F2) : Finset F2 :=
  S.filter fun x => x + u ∈ S

private abbrev is4e4F (E : Finset F2) : Prop :=
  E.card = 5 ∧ maxLineF E = 3 ∧
  ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = 1).card = 4 ∧
  ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = 2).card = 8

private def affImage (a b c d tx ty : ZMod 5) (E : Finset F2) : Finset F2 :=
  E.image (affMap a b c d tx ty)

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

private lemma is2x3F_affImage_mp (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) (h : is2x3F (affImage a b c d tx ty E)) : is2x3F E := by
  rcases h with ⟨hcard, ⟨d3, hd3, hc3⟩, ⟨d2, hd2, hc2⟩⟩
  rw [card_affImage a b c d tx ty hdet] at hcard
  refine ⟨hcard, ?_, ?_⟩
  · rcases line_pullback a b c d tx ty hdet d3 hd3 with ⟨d0, hd0, σ, hlc⟩
    refine ⟨d0, hd0, ?_⟩
    rw [← hc3]
    refine Finset.card_bij (fun r _ => σ.symm r) (fun r hr => ?_)
      (fun r1 _ r2 _ h => σ.symm.injective h) (fun r hr => ⟨σ r, ?_, σ.symm_apply_apply r⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hlc, σ.apply_symm_apply]; exact hr
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← hlc]; exact hr
  · rcases line_pullback a b c d tx ty hdet d2 hd2 with ⟨d0, hd0, σ, hlc⟩
    refine ⟨d0, hd0, ?_⟩
    rw [← hc2]
    refine Finset.card_bij (fun r _ => σ.symm r) (fun r hr => ?_)
      (fun r1 _ r2 _ h => σ.symm.injective h) (fun r hr => ⟨σ r, ?_, σ.symm_apply_apply r⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hlc, σ.apply_symm_apply]; exact hr
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [← hlc]; exact hr

private lemma is2x3F_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : is2x3F (affImage a b c d tx ty E) ↔ is2x3F E := by
  constructor
  · exact is2x3F_affImage_mp a b c d tx ty hdet E
  · intro h
    rcases affImage_inv a b c d tx ty hdet E with ⟨a', b', c', d', tx', ty', hdet', hinv⟩
    exact is2x3F_affImage_mp a' b' c' d' tx' ty' hdet' (affImage a b c d tx ty E) (by rwa [hinv])

private lemma card_shiftSet_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) (h : F2) :
    (shiftSet (affImage a b c d tx ty E) (affMap a b c d 0 0 h)).card = (shiftSet E h).card := by
  let e := affEquiv a b c d tx ty hdet
  unfold shiftSet affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ heq => e.symm.injective heq) (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, ⟨x2, hx2, heq2⟩⟩
    have hsym : e.symm (affMap a b c d tx ty x) = x := e.symm_apply_apply x
    rw [hsym]
    refine ⟨hx, ?_⟩
    have hadd : affMap a b c d tx ty (x + h) = affMap a b c d tx ty x + affMap a b c d 0 0 h :=
      affMap_add_sub a b c d tx ty x h
    have heqx : x2 = x + h := e.injective (heq2.trans hadd.symm)
    rwa [← heqx]
  · simp only [Finset.mem_filter] at hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨x, hx.1, rfl⟩, ⟨x + h, hx.2, ?_⟩⟩
    exact affMap_add_sub a b c d tx ty x h

private lemma is4e4F_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : is4e4F (affImage a b c d tx ty E) ↔ is4e4F E := by
  let eL := affEquiv a b c d 0 0 hdet
  have hbij : ∀ k : Nat,
      ((Finset.univ.erase (0 : F2)).filter fun h =>
        (shiftSet (affImage a b c d tx ty E) h).card = k).card =
      ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = k).card := by
    intro k
    refine Finset.card_bij (fun h _ => eL.symm h) (fun h hh => ?_)
      (fun h1 _ h2 _ heq => eL.symm.injective heq) (fun h hh => ?_)
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hh ⊢
      refine ⟨fun h0 => hh.1 ?_, ?_⟩
      · have := congrArg eL h0
        rw [eL.apply_symm_apply] at this
        exact this.trans (affMap_lin_zero a b c d)
      · rw [← card_shiftSet_affImage a b c d tx ty hdet E (eL.symm h)]
        have heq : affMap a b c d 0 0 (eL.symm h) = h := eL.apply_symm_apply h
        rw [heq]; exact hh.2
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hh
      refine ⟨eL h, ?_, eL.symm_apply_apply h⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h0 => hh.1 (eL.injective (h0.trans (affMap_lin_zero a b c d).symm)), ?_⟩
      exact (card_shiftSet_affImage a b c d tx ty hdet E h).trans hh.2
  unfold is4e4F
  rw [card_affImage a b c d tx ty hdet, maxLineF_affImage a b c d tx ty hdet, hbij 1, hbij 2]

private lemma extraG_of_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) (mu : ℝ)
    (hE' : ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ affImage a b c d tx ty E → g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  let e := affEquiv a b c d tx ty hdet
  let g' : F2 → ℂ := fun y => g (e.symm y)
  have hg_eq : g = fun x => g' (affMap a b c d tx ty x) := by
    funext x; dsimp only [g']; change g x = g (e.symm (e x)); rw [e.symm_apply_apply]
  have hg'_supp : ∀ y : F2, y ∉ affImage a b c d tx ty E → g' y = 0 := by
    intro y hy
    apply hsupp (e.symm y)
    intro hm
    apply hy
    exact Finset.mem_image.mpr ⟨e.symm y, hm, e.apply_symm_apply y⟩
  have hb := hE' g' hg'_supp
  rw [hg_eq, extraG_comp_aff _ _ _ _ _ _ _ hdet, Bval_comp_aff _ _ _ _ _ _ _ hdet,
    Aval_comp_aff _ _ _ _ _ _ _ hdet]
  exact hb

/-! ### Bridge between sortedPtsOfSet E and ptsMaxLine / ptsIs2x3 / ptsIs4e4 -/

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

private lemma sortedPtsOfSet_length (E : Finset F2) : (sortedPtsOfSet E).length = E.card := by
  have h1 : (setOfPts (sortedPtsOfSet E)).card = (sortedPtsOfSet E).length := by
    unfold setOfPts
    have hnd : ((sortedPtsOfSet E).map f2OfNat).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) (sortedPtsOfSet_nodup E)
      have := congrArg natOfF2 hab
      rwa [natOfF2_f2OfNat a (sortedPtsOfSet_lt E a ha),
        natOfF2_f2OfNat b (sortedPtsOfSet_lt E b hb)] at this
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← h1, setOfPts_sortedPtsOfSet]

private lemma foldl_cnt_eq_filter_length {α : Type*} (l : List α) (p : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init = init + (l.filter p).length := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hpa : p a = true
    · rw [if_pos hpa, hpa, if_pos rfl, ih]; simp; omega
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      rw [if_neg hpa, hpf]; simp [ih]

private lemma ptsLineCnt_sortedPtsOfSet (E : Finset F2) (lx ly r : Nat) (hr : r < 5) :
    ptsLineCnt (sortedPtsOfSet E) lx ly r = lineCount E (lx : ZMod 5) (ly : ZMod 5) (r : ZMod 5) := by
  unfold ptsLineCnt lineCount
  rw [foldl_cnt_eq_filter_length, zero_add]
  have hnd : ((sortedPtsOfSet E).filter fun p => (lx * (p / 5) + ly * (p % 5)) % 5 == r).Nodup :=
    (sortedPtsOfSet_nodup E).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun p _ => f2OfNat p) (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
    (fun x hx => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, mem_sortedPtsOfSet, beq_iff_eq] at hp
    simp only [Finset.mem_filter]
    refine ⟨hp.1.2, ?_⟩
    have h0 : (f2OfNat p) 0 = ((p / 5 : Nat) : ZMod 5) := rfl
    have h1 : (f2OfNat p) 1 = ((p % 5 : Nat) : ZMod 5) := rfl
    rw [h0, h1]
    have hcast : (lx : ZMod 5) * ((p / 5 : Nat) : ZMod 5) +
        (ly : ZMod 5) * ((p % 5 : Nat) : ZMod 5) =
        (((lx * (p / 5) + ly * (p % 5) : Nat)) : ZMod 5) := by push_cast; rfl
    rw [hcast, ← ZMod.natCast_mod, hp.2]
  · simp only [List.mem_toFinset, List.mem_filter, mem_sortedPtsOfSet] at hp1 hp2
    have := congrArg natOfF2 h
    rwa [natOfF2_f2OfNat p1 hp1.1.1, natOfF2_f2OfNat p2 hp2.1.1] at this
  · simp only [Finset.mem_filter] at hx
    refine ⟨natOfF2 x, ?_, f2OfNat_natOfF2 x⟩
    simp only [List.mem_toFinset, List.mem_filter, mem_sortedPtsOfSet, beq_iff_eq]
    refine ⟨⟨natOfF2_lt x, by rw [f2OfNat_natOfF2]; exact hx.1⟩, ?_⟩
    have hx0 : (x 0).val < 5 := ZMod.val_lt (x 0)
    have hx1 : (x 1).val < 5 := ZMod.val_lt (x 1)
    have hdiv : natOfF2 x / 5 = (x 0).val := by unfold natOfF2; omega
    have hmod : natOfF2 x % 5 = (x 1).val := by unfold natOfF2; omega
    rw [hdiv, hmod]
    have hcast : (((lx * (x 0).val + ly * (x 1).val : Nat)) : ZMod 5) = (r : ZMod 5) := by
      push_cast; simp [hx.2]
    have hmod_eq := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp hcast
    rwa [Nat.mod_eq_of_lt hr] at hmod_eq

private lemma ptsMaxLine_sortedPtsOfSet (E : Finset F2) :
    ptsMaxLine (sortedPtsOfSet E) = maxLineF E := by
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
  unfold ptsMaxLine maxLineF dirListNat dirListF2 zmod5List
  rw [hr5]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [ptsLineCnt_sortedPtsOfSet E _ _ 0 (by decide),
    ptsLineCnt_sortedPtsOfSet E _ _ 1 (by decide),
    ptsLineCnt_sortedPtsOfSet E _ _ 2 (by decide),
    ptsLineCnt_sortedPtsOfSet E _ _ 3 (by decide),
    ptsLineCnt_sortedPtsOfSet E _ _ 4 (by decide)]
  rfl

private lemma ptsIs2x3_sortedPtsOfSet (E : Finset F2) :
    ptsIs2x3 (sortedPtsOfSet E) = true ↔ is2x3F E := by
  have hcnt_dir : ∀ (lx ly k : Nat),
      ((List.range 5).foldl (fun acc r =>
        if ptsLineCnt (sortedPtsOfSet E) lx ly r == k then acc + 1 else acc) 0) =
      (Finset.univ.filter fun r : ZMod 5 => lineCount E (lx : ZMod 5) (ly : ZMod 5) r = k).card := by
    intro lx ly k
    rw [foldl_cnt_eq_filter_length, zero_add]
    have hnd : ((List.range 5).filter fun r => ptsLineCnt (sortedPtsOfSet E) lx ly r == k).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun r _ => (r : ZMod 5)) (fun r hr => ?_)
      (fun r1 hr1 r2 hr2 h => ?_) (fun r hr => ?_)
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ptsLineCnt_sortedPtsOfSet E lx ly r hr.1]; exact hr.2
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hr1 hr2
      have := (ZMod.natCast_eq_natCast_iff' r1 r2 5).mp h
      rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
      refine ⟨ZMod.val_lt r, ?_⟩
      rw [ptsLineCnt_sortedPtsOfSet E lx ly r.val (ZMod.val_lt r), ZMod.natCast_zmod_val]
      exact hr
  unfold ptsIs2x3 is2x3F
  simp only [Bool.and_eq_true, List.any_eq_true, sortedPtsOfSet_length, Prod.exists]
  simp only [hcnt_dir]
  simp only [beq_iff_eq]
  have hdirs : ∀ P : ZMod 5 × ZMod 5 → Prop,
      (∃ a b, (a, b) ∈ dirListNat ∧ P ((a : ZMod 5), (b : ZMod 5))) ↔
      (∃ d ∈ dirListF2, P d) := by
    intro P; unfold dirListNat dirListF2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hP⟩
      · exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, hP⟩
      · exact ⟨0, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), hP⟩
      · exact ⟨1, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hP⟩
      · exact ⟨1, 2, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hP⟩
      · exact ⟨1, 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), hP⟩
      · exact ⟨1, 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), hP⟩
    · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hP⟩
      · exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, hP⟩
      · exact ⟨0, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), hP⟩
      · exact ⟨1, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hP⟩
      · exact ⟨1, 2, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hP⟩
      · exact ⟨1, 3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), hP⟩
      · exact ⟨1, 4, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), hP⟩
  rw [hdirs (fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount E d.1 d.2 r = 3).card = 2),
    hdirs (fun d => (Finset.univ.filter fun r : ZMod 5 => lineCount E d.1 d.2 r = 2).card = 3),
    and_assoc]
  simp only [Prod.exists]

private lemma card_shiftSet_neg (E : Finset F2) (h : F2) :
    (shiftSet E (-h)).card = (shiftSet E h).card := by
  have hshift : shiftSet E (-h) = (shiftSet E h).image (· + h) := by
    ext y; simp only [shiftSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro ⟨hy1, hy2⟩
      exact ⟨y + -h, ⟨hy2, by simpa using hy1⟩, by abel⟩
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx2, by simpa using hx1⟩
  rw [hshift, Finset.card_image_of_injective _ (add_left_injective h)]

private lemma ptsIs4e4_sortedPtsOfSet (E : Finset F2) :
    ptsIs4e4 (sortedPtsOfSet E) = true ↔ is4e4F E := by
  have hcnt_h : ∀ h ∈ halfShiftsNat,
      ((sortedPtsOfSet E).foldl (fun a2 x =>
        (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0) =
      (shiftSet E (f2OfNat h)).card := by
    intro h hh
    have hh25 : h < 25 := halfShiftsNat_lt25 h hh
    have hinner : ∀ (xs : List Nat) (init : Nat),
        xs.foldl (fun a2 x =>
          (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) init =
        init + (xs.map fun x => ((sortedPtsOfSet E).filter fun y => subF2Nat x y == h).length).sum := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, foldl_cnt_eq_filter_length]
        omega
    rw [hinner, zero_add, ← List.sum_toFinset _ (sortedPtsOfSet_nodup E)]
    have hterm : ∀ x ∈ (sortedPtsOfSet E).toFinset,
        ((sortedPtsOfSet E).filter fun y => subF2Nat x y == h).length =
          if f2OfNat x - f2OfNat h ∈ E then 1 else 0 := by
      intro x hx
      rw [List.mem_toFinset, mem_sortedPtsOfSet] at hx
      have hnd := (sortedPtsOfSet_nodup E).filter (fun y => subF2Nat x y == h)
      rw [← List.toFinset_card_of_nodup hnd]
      by_cases hmem : f2OfNat x - f2OfNat h ∈ E
      · rw [if_pos hmem]
        have heq : ((sortedPtsOfSet E).filter fun y => subF2Nat x y == h).toFinset =
            {natOfF2 (f2OfNat x - f2OfNat h)} := by
          ext y
          simp only [List.mem_toFinset, List.mem_filter, mem_sortedPtsOfSet, beq_iff_eq,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hy25, _⟩, hsub⟩
            have h1 : f2OfNat x - f2OfNat y = f2OfNat h := by
              apply natOfF2_inj
              rw [← subF2Nat_spec, natOfF2_f2OfNat x hx.1, natOfF2_f2OfNat y hy25,
                natOfF2_f2OfNat h hh25, hsub]
            have h2 : f2OfNat y = f2OfNat x - f2OfNat h := by rw [← h1]; abel
            rw [← h2, natOfF2_f2OfNat y hy25]
          · rintro rfl
            refine ⟨⟨natOfF2_lt _, by rw [f2OfNat_natOfF2]; exact hmem⟩, ?_⟩
            have := subF2Nat_spec (f2OfNat x) (f2OfNat x - f2OfNat h)
            rw [natOfF2_f2OfNat x hx.1, sub_sub_cancel, natOfF2_f2OfNat h hh25] at this
            exact this
        rw [heq, Finset.card_singleton]
      · rw [if_neg hmem]
        have heq : ((sortedPtsOfSet E).filter fun y => subF2Nat x y == h).toFinset = ∅ := by
          ext y
          simp only [List.mem_toFinset, List.mem_filter, mem_sortedPtsOfSet, beq_iff_eq,
            Finset.notMem_empty, iff_false, not_and]
          intro ⟨hy25, hyE⟩ hsub
          have h1 : f2OfNat x - f2OfNat y = f2OfNat h := by
            apply natOfF2_inj
            rw [← subF2Nat_spec, natOfF2_f2OfNat x hx.1, natOfF2_f2OfNat y hy25,
              natOfF2_f2OfNat h hh25, hsub]
          have h2 : f2OfNat x - f2OfNat h = f2OfNat y := by rw [← h1]; abel
          exact hmem (h2.symm ▸ hyE)
        rw [heq, Finset.card_empty]
    rw [Finset.sum_congr rfl hterm]
    have hcard_eq : (∑ x ∈ (sortedPtsOfSet E).toFinset, if f2OfNat x - f2OfNat h ∈ E then 1 else 0) =
        (shiftSet E (-f2OfNat h)).card := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun p _ => f2OfNat p) (fun p hp => ?_) (fun p1 hp1 p2 hp2 heq => ?_)
        (fun x hx => ?_)
      · simp only [Finset.mem_filter, List.mem_toFinset, mem_sortedPtsOfSet] at hp
        simp only [shiftSet, Finset.mem_filter]
        exact ⟨hp.1.2, by simpa [sub_eq_add_neg] using hp.2⟩
      · simp only [Finset.mem_filter, List.mem_toFinset, mem_sortedPtsOfSet] at hp1 hp2
        have := congrArg natOfF2 heq
        rwa [natOfF2_f2OfNat p1 hp1.1.1, natOfF2_f2OfNat p2 hp2.1.1] at this
      · simp only [shiftSet, Finset.mem_filter] at hx
        refine ⟨natOfF2 x, ?_, f2OfNat_natOfF2 x⟩
        simp only [Finset.mem_filter, List.mem_toFinset, mem_sortedPtsOfSet, f2OfNat_natOfF2]
        exact ⟨⟨natOfF2_lt x, hx.1⟩, by simpa [sub_eq_add_neg] using hx.2⟩
    rw [hcard_eq, card_shiftSet_neg]
  have hhalf_k : ∀ k : Nat,
      2 * (halfShiftsNat.foldl (fun acc h =>
        let c := (sortedPtsOfSet E).foldl (fun a2 x =>
          (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0
        if c == k then acc + 1 else acc) 0) =
      ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = k).card := by
    intro k
    rw [foldl_cnt_eq_filter_length, zero_add]
    have hfilt_pos : (halfShiftsNat.filter fun h =>
        ((sortedPtsOfSet E).foldl (fun a2 x =>
          (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0) == k).length =
        (HposF2.filter fun h => (shiftSet E h).card = k).card := by
      rw [← List.toFinset_card_of_nodup (halfShiftsNat_nodup.filter _)]
      refine Finset.card_bij (fun h _ => f2OfNat h) (fun h hh => ?_) (fun h1 hh1 h2 hh2 heq => ?_)
        (fun h hh => ?_)
      · simp only [List.mem_toFinset, List.mem_filter] at hh
        simp only [HposF2, Finset.mem_filter, List.mem_toFinset, List.mem_map]
        exact ⟨⟨h, hh.1, rfl⟩, by rw [← hcnt_h h hh.1]; exact beq_iff_eq.mp hh.2⟩
      · simp only [List.mem_toFinset, List.mem_filter] at hh1 hh2
        have hlt1 : h1 < 25 := halfShiftsNat_lt25 h1 hh1.1
        have hlt2 : h2 < 25 := halfShiftsNat_lt25 h2 hh2.1
        have := congrArg natOfF2 heq
        rwa [natOfF2_f2OfNat h1 hlt1, natOfF2_f2OfNat h2 hlt2] at this
      · simp only [HposF2, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hh
        rcases hh.1 with ⟨u, hu, rfl⟩
        refine ⟨u, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter]
        exact ⟨hu, beq_iff_eq.mpr (by rw [hcnt_h u hu]; exact hh.2)⟩
    have hfilt_neg : (HnegF2.filter fun h => (shiftSet E h).card = k).card =
        (HposF2.filter fun h => (shiftSet E h).card = k).card := by
      refine Finset.card_bij (fun h _ => -h) (fun h hh => ?_)
        (fun h1 _ h2 _ heq => neg_injective heq) (fun h hh => ⟨-h, ?_, neg_neg h⟩)
      · simp only [HnegF2, Finset.mem_filter, Finset.mem_image] at hh ⊢
        rcases hh.1 with ⟨u, hu, rfl⟩
        exact ⟨by simpa using hu, by rw [neg_neg, ← card_shiftSet_neg]; exact hh.2⟩
      · simp only [HnegF2, Finset.mem_filter, Finset.mem_image] at hh ⊢
        exact ⟨⟨h, hh.1, rfl⟩, by rw [card_shiftSet_neg]; exact hh.2⟩
    rw [← HposF2_union, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter HposF2_disj), hfilt_neg, hfilt_pos]
    omega
  unfold ptsIs4e4 is4e4F
  dsimp only
  set c1 := halfShiftsNat.foldl (fun acc h =>
    let c := (sortedPtsOfSet E).foldl (fun a2 x =>
      (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0
    if c == 1 then acc + 1 else acc) 0
  set c2 := halfShiftsNat.foldl (fun acc h =>
    let c := (sortedPtsOfSet E).foldl (fun a2 x =>
      (sortedPtsOfSet E).foldl (fun a3 y => if subF2Nat x y == h then a3 + 1 else a3) a2) 0
    if c == 2 then acc + 1 else acc) 0
  have h1 : 2 * c1 = ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = 1).card :=
    hhalf_k 1
  have h2 : 2 * c2 = ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet E h).card = 2).card :=
    hhalf_k 2
  simp only [Bool.and_eq_true, beq_iff_eq, sortedPtsOfSet_length, ptsMaxLine_sortedPtsOfSet]
  omega

/-! ### Structural decomposition of sortedPtsOfSet for canonicalized sets -/

private lemma filter_eq_append_of_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    (k : Nat) :
    l = l.filter (· < k) ++ l.filter (fun x => !(x < k)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    by_cases ha : a < k
    · simp only [List.filter_cons, decide_eq_true ha, Bool.not_true, ↓reduceIte, List.cons_append]
      exact congrArg (a :: ·) (ih hp.2)
    · have hall : ∀ x ∈ l, ¬(x < k) := fun x hx => by have := hp.1 x hx; omega
      have hnil : l.filter (· < k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hall x hx]
      have hfull : l.filter (fun x => !(x < k)) = l := by
        rw [List.filter_eq_self]
        intro x hx; simp [hall x hx]
      simp [ha, hnil, hfull]

private lemma card_le_six_of_maxLine_le_two (E : Finset F2) (hml : maxLineF E ≤ 2) :
    E.card ≤ 6 := by
  by_contra hgt
  have hge7 : 7 ≤ E.card := by omega
  -- If |E| >= 8: pick p in E, the 6 lines through p cover E \ {p}, each has <= 1 other point -> |E| <= 7!
  -- If |E| = 7: every p in E must have EXACTLY 1 other point on every line through p,
  -- in particular every nonempty vertical fiber x 0 = r has size 2, so |E| is EVEN (contradiction)!
  have hcover : ∀ p ∈ E,
      (E.erase p).card ≤
        ∑ d ∈ dirListF2.toFinset, ((E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).erase p).card := by
    intro p hp
    have hsub : E.erase p ⊆ dirListF2.toFinset.biUnion (fun d =>
        (E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).erase p) := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqE⟩
      have hdiff : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
        by_contra h; push Not at h; apply hqp; funext i; fin_cases i
        · exact sub_eq_zero.mp h.1
        · exact sub_eq_zero.mp h.2
      -- Choose orthogonal direction (a, b) = (q 1 - p 1, -(q 0 - p 0)) != (0, 0)
      have horth : q 1 - p 1 ≠ 0 ∨ -(q 0 - p 0) ≠ 0 := by
        rcases hdiff with h0 | h1
        · exact Or.inr (neg_ne_zero.mpr h0)
        · exact Or.inl h1
      rcases normalize_dir (q 1 - p 1) (-(q 0 - p 0)) horth with ⟨s, _, hd_mem⟩
      refine Finset.mem_biUnion.mpr ⟨(s * (q 1 - p 1), s * -(q 0 - p 0)),
        List.mem_toFinset.mpr hd_mem, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqE, ?_⟩⟩⟩
      ring
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hle1 : ∀ p ∈ E, ∀ d ∈ dirListF2.toFinset,
      ((E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).erase p).card ≤ 1 := by
    intro p hp d hd
    have hp_in : p ∈ E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1 :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    rw [Finset.card_erase_of_mem hp_in]
    have hlc : (E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).card ≤ 2 :=
      le_trans (((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) d (List.mem_toFinset.mp hd) _) hml
    omega
  have hle7 : E.card ≤ 7 := by
    rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨p, hp⟩
    have hc := hcover p hp
    rw [Finset.card_erase_of_mem hp] at hc
    have hsum : ∑ d ∈ dirListF2.toFinset,
        ((E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).erase p).card ≤
        ∑ _d ∈ dirListF2.toFinset, 1 := Finset.sum_le_sum fun d hd => hle1 p hp d hd
    have hcard6 : dirListF2.toFinset.card = 6 := dirListF2_toFinset_card
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard6] at hsum
    omega
  have hcard7 : E.card = 7 := by omega
  -- Every vertical fiber x 0 = r has size 0 or 2!
  have hfib_even : ∀ r : ZMod 5, (E.filter fun q => q 0 = r).card = 0 ∨ (E.filter fun q => q 0 = r).card = 2 := by
    intro r
    by_cases hne : (E.filter fun q => q 0 = r).Nonempty
    · right
      rcases hne with ⟨p, hp⟩
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpr⟩
      have hc := hcover p hpE
      rw [Finset.card_erase_of_mem hpE, hcard7] at hc
      have hd10 : ((1 : ZMod 5), (0 : ZMod 5)) ∈ dirListF2.toFinset := dirListF2_mem_10
      let fD : ZMod 5 × ZMod 5 → Nat := fun d =>
        ((E.filter fun q => d.1 * q 0 + d.2 * q 1 = d.1 * p 0 + d.2 * p 1).erase p).card
      have hsplit : fD (1, 0) + ∑ d ∈ dirListF2.toFinset.erase (1, 0), fD d =
          ∑ d ∈ dirListF2.toFinset, fD d :=
        Finset.add_sum_erase dirListF2.toFinset fD hd10
      have hrest : ∑ d ∈ dirListF2.toFinset.erase (1, 0), fD d ≤ 5 := by
        have hs : ∑ d ∈ dirListF2.toFinset.erase (1, 0), fD d ≤
            ∑ _d ∈ dirListF2.toFinset.erase (1, 0), 1 :=
          Finset.sum_le_sum fun d hd => hle1 p hpE d (Finset.mem_of_mem_erase hd)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, dirListF2_erase10_card] at hs
        exact hs
      have hc' : 6 ≤ ∑ d ∈ dirListF2.toFinset, fD d := hc
      have h10_ge1 : 1 ≤ fD (1, 0) := by omega
      have h10_le1 : fD (1, 0) ≤ 1 := hle1 p hpE (1, 0) hd10
      have hfilt_eq : (E.filter fun q => (1 : ZMod 5) * q 0 + 0 * q 1 = 1 * p 0 + 0 * p 1) =
          E.filter fun q => q 0 = r := by
        ext q; simp [hpr]
      have hfD10 : fD (1, 0) = ((E.filter fun q => q 0 = r).erase p).card := by
        dsimp only [fD]; rw [hfilt_eq]
      rw [hfD10] at h10_ge1 h10_le1
      have hp_in : p ∈ E.filter fun q => q 0 = r := Finset.mem_filter.mpr ⟨hpE, hpr⟩
      rw [Finset.card_erase_of_mem hp_in] at h10_ge1 h10_le1
      omega
    · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have htot : E.card = ∑ r : ZMod 5, (E.filter fun q => q 0 = r).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext q; simp
    · intro r1 _ r2 _ hne
      exact Finset.disjoint_left.mpr fun q h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have heven : Even (∑ r : ZMod 5, (E.filter fun q => q 0 = r).card) := by
    have hsum_even : ∀ s : Finset (ZMod 5), Even (∑ r ∈ s, (E.filter fun q => q 0 = r).card) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        rcases hfib_even a with h0 | h2
        · rw [h0, zero_add]; exact ih
        · rw [h2]; exact Even.add ⟨1, rfl⟩ ih
    exact hsum_even Finset.univ
  rw [← htot, hcard7] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-! ### Canonical affine reductions for ml = 2, 3, 4, 5 -/

private lemma zmod5_subset3_aff (S : Finset (ZMod 5)) (h : S.card = 3) :
    ∃ s t : ZMod 5, s ≠ 0 ∧ S.image (fun y => s * y + t) = {0, 1, 2} := by
  revert S h; decide

private lemma zmod5_subset4_aff (S : Finset (ZMod 5)) (h : S.card = 4) :
    ∃ t : ZMod 5, S.image (fun y => y + t) = {0, 1, 2, 3} := by
  revert S h; decide

private lemma canon_ml2 (E : Finset F2) (h3 : 3 ≤ E.card) (hml : maxLineF E = 2) :
    ∃ a b c d tx ty : ZMod 5, a * d - b * c ≠ 0 ∧
      pair 0 0 ∈ affImage a b c d tx ty E ∧
      pair 0 1 ∈ affImage a b c d tx ty E ∧
      pair 1 0 ∈ affImage a b c d tx ty E := by
  rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨p0, hp0⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp0]; omega : 0 < (E.erase p0).card) with ⟨p1, hp1'⟩
  rcases Finset.mem_erase.mp hp1' with ⟨hp10, hp1⟩
  rcases Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp1', Finset.card_erase_of_mem hp0]; omega :
    0 < ((E.erase p0).erase p1).card) with ⟨p2, hp2'⟩
  rcases Finset.mem_erase.mp hp2' with ⟨hp21, hp2''⟩
  rcases Finset.mem_erase.mp hp2'' with ⟨hp20, hp2⟩
  -- Matrix M with columns (p2 - p0) and (p1 - p0): det != 0 because maxLineF E = 2!
  let u := p2 - p0
  let v := p1 - p0
  have hdetM : u 0 * v 1 - v 0 * u 1 ≠ 0 := by
    intro h0
    -- p0, p1, p2 would be collinear!
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hp10; funext i; fin_cases i
      · exact sub_eq_zero.mp h.1
      · exact sub_eq_zero.mp h.2
    have hdir : v 1 ≠ 0 ∨ -v 0 ≠ 0 := by
      rcases hv_nz with h1 | h2
      · exact Or.inr (neg_ne_zero.mpr h1)
      · exact Or.inl h2
    let r0 := v 1 * p0 0 + (-v 0) * p0 1
    have hsub : ({p0, p1, p2} : Finset F2) ⊆ E.filter fun x => v 1 * x 0 + (-v 0) * x 1 = r0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> assumption
      · rcases hx with rfl | rfl | rfl
        · rfl
        · dsimp only [r0, v]; simp only [Pi.sub_apply]; ring
        · dsimp only [r0, u, v] at h0 ⊢; simp only [Pi.sub_apply] at h0 ⊢; linear_combination h0
    have hcard3 : ({p0, p1, p2} : Finset F2).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hp21]
      · simp [Ne.symm hp10, Ne.symm hp20]
    have hlc : 3 ≤ lineCount E (v 1) (-v 0) r0 := by
      rw [← hcard3]; exact Finset.card_le_card hsub
    have hle2 := lineCount_le_maxLineF E (v 1) (-v 0) hdir r0
    omega
  -- Inverse of x -> p0 + x 0 * u + x 1 * v sends p0 -> (0,0), p1 -> (0,1), p2 -> (1,0)!
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (u 0 * v 1 - v 0 * u 1)⁻¹
  let a := v 1 * detInv; let b := -v 0 * detInv
  let c := -u 1 * detInv; let d := u 0 * detInv
  let tx := -(a * p0 0 + b * p0 1); let ty := -(c * p0 0 + d * p0 1)
  have hinv : (u 0 * v 1 - v 0 * u 1) * detInv = 1 := mul_inv_cancel₀ hdetM
  have hdet : a * d - b * c ≠ 0 := by
    have hmul : (u 0 * v 1 - v 0 * u 1) * (a * d - b * c) = 1 := by
      dsimp only [a, b, c, d]; linear_combination ((u 0 * v 1 - v 0 * u 1) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  refine ⟨a, b, c, d, tx, ty, hdet, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨p0, hp0, ?_⟩
    funext i; fin_cases i
    · change a * p0 0 + b * p0 1 + -(a * p0 0 + b * p0 1) = 0; ring
    · change c * p0 0 + d * p0 1 + -(c * p0 0 + d * p0 1) = 0; ring
  · refine Finset.mem_image.mpr ⟨p1, hp1, ?_⟩
    funext i; fin_cases i
    · change a * p1 0 + b * p1 1 + -(a * p0 0 + b * p0 1) = 0
      dsimp only [a, b, v]; simp only [Pi.sub_apply]; ring
    · change c * p1 0 + d * p1 1 + -(c * p0 0 + d * p0 1) = 1
      dsimp only [c, d, u, v] at hinv ⊢; simp only [Pi.sub_apply] at hinv ⊢
      linear_combination hinv
  · refine Finset.mem_image.mpr ⟨p2, hp2, ?_⟩
    funext i; fin_cases i
    · change a * p2 0 + b * p2 1 + -(a * p0 0 + b * p0 1) = 1
      dsimp only [a, b, u, v] at hinv ⊢; simp only [Pi.sub_apply] at hinv ⊢
      linear_combination hinv
    · change c * p2 0 + d * p2 1 + -(c * p0 0 + d * p0 1) = 0
      dsimp only [c, d, u]; simp only [Pi.sub_apply]; ring

private lemma canon_line_to_row0 (E : Finset F2) (k : Nat) (hk : 0 < k) (hml : maxLineF E = k) :
    ∃ a b c d tx ty : ZMod 5, a * d - b * c ≠ 0 ∧
      ((affImage a b c d tx ty E).filter fun x => x 0 = 0).card = k := by
  rcases exists_line_eq_maxLineF E (by omega) with ⟨⟨la, lb⟩, hdir, r, hlc⟩
  have hne : la ≠ 0 ∨ lb ≠ 0 := dirListF2_ne_zero (la, lb) hdir
  rcases exists_line_basis la lb hne with ⟨lc, ld, hdet⟩
  refine ⟨la, lb, lc, ld, -r, 0, hdet, ?_⟩
  rw [← hml, ← hlc]
  let e := affEquiv la lb lc ld (-r) 0 hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => e.symm.injective h) (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hy0⟩
    have hsym : e.symm (affMap la lb lc ld (-r) 0 x) = x := e.symm_apply_apply x
    rw [hsym]
    refine ⟨hx, ?_⟩
    change la * x 0 + lb * x 1 + -r = 0 at hy0
    linear_combination hy0
  · simp only [Finset.mem_filter] at hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change la * x 0 + lb * x 1 + -r = 0
    linear_combination hx.2

private lemma canon_extra_to_10 (E : Finset F2) (w : F2) (_hw : w ∈ E) (hw0 : w 0 ≠ 0) :
    ∃ a b c d : ZMod 5, a * d - b * c ≠ 0 ∧
      (∀ y : ZMod 5, affMap a b c d 0 0 (pair 0 y) = pair 0 y) ∧
      affMap a b c d 0 0 w = pair 1 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a := (w 0)⁻¹; let c := -(w 1 * (w 0)⁻¹)
  have hdet : a * 1 - 0 * c ≠ 0 := by simp [a, inv_ne_zero hw0]
  refine ⟨a, 0, c, 1, hdet, ?_, ?_⟩
  · intro y; funext i; fin_cases i
    · change a * 0 + 0 * y + 0 = 0; ring
    · change c * 0 + 1 * y + 0 = y; ring
  · funext i; fin_cases i
    · change (w 0)⁻¹ * w 0 + 0 * w 1 + 0 = 1; rw [inv_mul_cancel₀ hw0]; ring
    · change -(w 1 * (w 0)⁻¹) * w 0 + 1 * w 1 + 0 = 0
      have h1 : (w 0)⁻¹ * w 0 = 1 := inv_mul_cancel₀ hw0
      linear_combination -w 1 * h1

/-! ### External-point corollaries for (4,3), (5,4), (6,5) and small sets -/

private lemma extraG_ext_row0 (S0 : Finset (ZMod 5)) (mu : ℝ) (hmu : mu ≤ 1 / 4)
    (hS0 : ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ S0.image (fun y => pair 0 y) → g' x = 0) →
      extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ insert (pair 1 0) (S0.image (fun y => pair 0 y)) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  let E := insert (pair 1 0) (S0.image (fun y => pair 0 y))
  have hz : pair 1 0 ∈ E := Finset.mem_insert_self ..
  have hnot : pair 1 0 ∉ S0.image (fun y => pair 0 y) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro y _ h
    have h0 : (0 : ZMod 5) = 1 := congrFun h 0
    exact absurd h0 (by decide)
  have herase : E.erase (pair 1 0) = S0.image (fun y => pair 0 y) :=
    Finset.erase_insert hnot
  refine extraG_ext_pt E (pair 1 0) hz g hsupp ?_ mu hmu (by rwa [herase])
  intro y hy a ha b hb hab
  rw [herase] at hy
  rcases Finset.mem_image.mp hy with ⟨yy, _, rfl⟩
  have h0eq : a 0 - b 0 = 1 := by
    have := congrFun hab 0; simpa [pair] using this
  have ha0 : a 0 = 1 ∨ a 0 = 0 := by
    rcases Finset.mem_insert.mp ha with rfl | hm
    · left; rfl
    · rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩; right; rfl
  have hb0 : b 0 = 1 ∨ b 0 = 0 := by
    rcases Finset.mem_insert.mp hb with rfl | hm
    · left; rfl
    · rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩; right; rfl
  have ha1 : a = pair 1 0 := by
    rcases Finset.mem_insert.mp ha with rfl | hm
    · rfl
    · rcases Finset.mem_image.mp hm with ⟨_, _, rfl⟩
      rcases hb0 with h1 | h0
      · rw [h1] at h0eq; change (0 : ZMod 5) - 1 = 1 at h0eq; exact absurd h0eq (by decide)
      · rw [h0] at h0eq; change (0 : ZMod 5) - 0 = 1 at h0eq; exact absurd h0eq (by decide)
  subst ha1
  have hb_eq : b = pair 0 yy := by
    have : pair 1 0 - (pair 1 0 - b) = pair 1 0 - (pair 1 0 - pair 0 yy) :=
      congrArg (pair 1 0 - ·) hab
    simpa using this
  exact ⟨rfl, hb_eq⟩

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

/-! ### Target-bundle helper lemmas connecting witness tables to PF12/Hermitian bounds -/

private lemma tgts_ml2_4_bound :
    ∀ tid < tgts_ml2_4.length,
      (∀ p ∈ getDPts tgts_ml2_4 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml2_4 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (1 / 4 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf42_0⟩
  | 1 => exact ⟨by decide, extraG_pf42_1⟩
  | 2 => exact ⟨by decide, extraG_pf42_2⟩
  | n + 3 => simp [tgts_ml2_4] at htid

private lemma tgts_ml2_5_bound :
    ∀ tid < tgts_ml2_5.length,
      (∀ p ∈ getDPts tgts_ml2_5 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml2_5 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (1 / 4 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf52_0⟩
  | 1 => exact ⟨by decide, extraG_pf52_1⟩
  | n + 2 => simp [tgts_ml2_5] at htid

private lemma tgts_ml2_6_bound :
    ∀ tid < tgts_ml2_6.length,
      (∀ p ∈ getDPts tgts_ml2_6 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml2_6 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (1 / 5 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf62_0⟩
  | n + 1 => simp [tgts_ml2_6] at htid

private lemma tgts_ml3_5_bound :
    ∀ tid < tgts_ml3_5.length,
      (∀ p ∈ getDPts tgts_ml3_5 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml3_5 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (1 / 8 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf53_0⟩
  | 1 => exact ⟨by decide, extraG_pf53_1⟩
  | 2 => exact ⟨by decide, extraG_pf53_2⟩
  | 3 => exact ⟨by decide, fun g' hg' => by have := extraG_pf53_3 g' hg'; nlinarith [sq_nonneg (Aval g')]⟩
  | n + 4 => simp [tgts_ml3_5] at htid

private lemma tgts_ml3_5_4e4_bound :
    ∀ tid < tgts_ml3_5_4e4.length,
      (∀ p ∈ getDPts tgts_ml3_5_4e4 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml3_5_4e4 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (27 / 200 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf53_3⟩
  | n + 1 => simp [tgts_ml3_5_4e4] at htid

private lemma tgts_ml3_6_bound :
    ∀ tid < tgts_ml3_6.length,
      (∀ p ∈ getDPts tgts_ml3_6 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml3_6 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (41 / 500 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, fun g' hg' => by have := extraG_hm_2x3 g' hg'; nlinarith [sq_nonneg (Aval g')]⟩
  | 1 => exact ⟨by decide, extraG_pf63_0⟩
  | 2 => exact ⟨by decide, extraG_pf63_1⟩
  | 3 => exact ⟨by decide, extraG_pf63_2⟩
  | 4 => exact ⟨by decide, extraG_pf63_3⟩
  | 5 => exact ⟨by decide, extraG_pf63_4⟩
  | 6 => exact ⟨by decide, extraG_pf63_5⟩
  | 7 => exact ⟨by decide, extraG_pf63_6⟩
  | 8 => exact ⟨by decide, extraG_pf63_7⟩
  | 9 => exact ⟨by decide, extraG_pf63_8⟩
  | n + 10 => simp [tgts_ml3_6] at htid

private lemma tgts_ml3_6_2x3_bound :
    ∀ tid < tgts_ml3_6_2x3.length,
      (∀ p ∈ getDPts tgts_ml3_6_2x3 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml3_6_2x3 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (7 / 50 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_hm_2x3⟩
  | n + 1 => simp [tgts_ml3_6_2x3] at htid

private lemma tgts_ml3_7_bound :
    ∀ tid < tgts_ml3_7.length,
      (∀ p ∈ getDPts tgts_ml3_7 tid, p < 25) ∧
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ setOfPts (getDPts tgts_ml3_7 tid) → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ (6 / 125 : ℝ) * Aval g' ^ 2 := by
  intro tid htid
  match tid with
  | 0 => exact ⟨by decide, extraG_pf73_0⟩
  | 1 => exact ⟨by decide, extraG_pf73_1⟩
  | 2 => exact ⟨by decide, extraG_pf73_2⟩
  | 3 => exact ⟨by decide, extraG_pf73_3⟩
  | 4 => exact ⟨by decide, extraG_hm_73⟩
  | n + 5 => simp [tgts_ml3_7] at htid

/-! ### Complete per-size extraG bounds and fIntSet -> mu_bound_of_set -/

private lemma pairwise_lt_eq_of_perm : ∀ {l1 l2 : List Nat},
    l1.Perm l2 → l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l1, b :: l2, hp, h1, h2 => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha_in : a ∈ b :: l2 := hp.subset (List.mem_cons_self ..)
      have hb_in : b ∈ a :: l1 := hp.symm.subset (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha_in with rfl | ha2
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb1
        · rfl
        · have := h2.1 a ha2; have := h1.1 b hb1; omega
    subst hab
    exact congrArg (a :: ·) (pairwise_lt_eq_of_perm ((List.perm_cons a).mp hp) h1.2 h2.2)

private lemma sortedPts_canon_prefix (E : Finset F2) (base : List Nat) (k : Nat) (hk25 : k ≤ 25)
    (hbase_lt : ∀ p ∈ base, p < k) (hbase_pw : base.Pairwise (· < ·))
    (hspec : ∀ p < k, f2OfNat p ∈ E ↔ p ∈ base) :
    ∃ rest : List Nat,
      sortedPtsOfSet E = base ++ rest ∧
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, k ≤ p ∧ p < 25 ∧ f2OfNat p ∈ E) := by
  have hsplit := filter_eq_append_of_lt (sortedPtsOfSet_pairwise_lt E) k
  have hpre : (sortedPtsOfSet E).filter (· < k) = base := by
    refine pairwise_lt_eq_of_perm ?_ ((sortedPtsOfSet_pairwise_lt E).filter _) hbase_pw
    have hnd1 : ((sortedPtsOfSet E).filter (· < k)).Nodup := (sortedPtsOfSet_nodup E).filter _
    have hnd2 : base.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hbase_pw
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun p => ?_
    simp only [List.mem_filter, mem_sortedPtsOfSet, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hpE⟩, hpk⟩; exact (hspec p hpk).mp hpE
    · intro hpb
      have hpk := hbase_lt p hpb
      exact ⟨⟨by omega, (hspec p hpk).mpr hpb⟩, hpk⟩
  refine ⟨(sortedPtsOfSet E).filter (fun x => !(x < k)), ?_, (sortedPtsOfSet_pairwise_lt E).filter _, ?_⟩
  · rw [← hpre]; exact hsplit
  · intro p hp
    simp only [List.mem_filter, mem_sortedPtsOfSet, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    exact ⟨by omega, hp.1.1, hp.1.2⟩

-- Helper: reduce proving a bound on E (with maxLineF E = 3, |E| >= 4) to canonical E' containing {0,1,2,5}!
private lemma extraG_canon_ml3 (E : Finset F2) (h4 : 4 ≤ E.card) (hml : maxLineF E = 3) (mu : ℝ)
    (hcanon : ∀ E' : Finset F2,
      E'.card = E.card → maxLineF E' = 3 →
      (is4e4F E' ↔ is4e4F E) → (is2x3F E' ↔ is2x3F E) →
      pair 0 0 ∈ E' → pair 0 1 ∈ E' → pair 0 2 ∈ E' → pair 1 0 ∈ E' →
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ E' → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  rcases canon_line_to_row0 E 3 (by decide) hml with ⟨a1, b1, c1, d1, tx1, ty1, hdet1, hrow1⟩
  refine extraG_of_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E mu ?_ g hsupp
  let E1 := affImage a1 b1 c1 d1 tx1 ty1 E
  have hE1_card : E1.card = E.card := card_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E
  have hE1_ml : maxLineF E1 = 3 := by rw [maxLineF_affImage a1 b1 c1 d1 tx1 ty1 hdet1, hml]
  have hE1_4e4 : is4e4F E1 ↔ is4e4F E := is4e4F_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E
  have hE1_2x3 : is2x3F E1 ↔ is2x3F E := is2x3F_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E
  -- Map the 3 y-coordinates on row 0 to {0, 1, 2}!
  let S0 : Finset (ZMod 5) := (E1.filter fun x => x 0 = 0).image fun x => x 1
  have hS0_card : S0.card = 3 := by
    rw [← hrow1]
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    funext i; fin_cases i
    · exact hx.2.trans hy.2.symm
    · exact hxy
  rcases zmod5_subset3_aff S0 hS0_card with ⟨s, t, hs, hS0_im⟩
  have hdet2 : (1 : ZMod 5) * s - 0 * 0 ≠ 0 := by simpa using hs
  refine extraG_of_affImage 1 0 0 s 0 t hdet2 E1 mu ?_
  let E2 := affImage 1 0 0 s 0 t E1
  have hE2_card : E2.card = E.card := (card_affImage 1 0 0 s 0 t hdet2 E1).trans hE1_card
  have hE2_ml : maxLineF E2 = 3 := (maxLineF_affImage 1 0 0 s 0 t hdet2 E1).trans hE1_ml
  have hE2_4e4 : is4e4F E2 ↔ is4e4F E := (is4e4F_affImage 1 0 0 s 0 t hdet2 E1).trans hE1_4e4
  have hE2_2x3 : is2x3F E2 ↔ is2x3F E := (is2x3F_affImage 1 0 0 s 0 t hdet2 E1).trans hE1_2x3
  have hmem_row0 : ∀ y ∈ ({0, 1, 2} : Finset (ZMod 5)), pair 0 y ∈ E2 := by
    intro y hy
    rw [← hS0_im] at hy
    rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    rcases Finset.mem_image.mp hy0 with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxE1, hx0⟩
    refine Finset.mem_image.mpr ⟨x, hxE1, ?_⟩
    funext i; fin_cases i
    · change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
    · change 0 * x 0 + s * x 1 + t = s * x 1 + t; ring
  have h00 : pair 0 0 ∈ E2 := hmem_row0 0 (by decide)
  have h01 : pair 0 1 ∈ E2 := hmem_row0 1 (by decide)
  have h02 : pair 0 2 ∈ E2 := hmem_row0 2 (by decide)
  -- Pick w in E2 with w 0 != 0 (exists because |E2| >= 4 > 3 = maxLineF E2)!
  have hex_w : ∃ w ∈ E2, w 0 ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : E2 ⊆ E2.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0 := by
      intro x hx; exact Finset.mem_filter.mpr ⟨hx, by simp [h x hx]⟩
    have hle : E2.card ≤ lineCount E2 1 0 0 := Finset.card_le_card hsub
    have hle3 : lineCount E2 1 0 0 ≤ 3 := by
      rw [← hE2_ml]; exact lineCount_le_maxLineF E2 1 0 (Or.inl (by decide)) 0
    omega
  rcases hex_w with ⟨w, hwE2, hw0⟩
  rcases canon_extra_to_10 E2 w hwE2 hw0 with ⟨a3, b3, c3, d3, hdet3, hfix, hw10⟩
  refine extraG_of_affImage a3 b3 c3 d3 0 0 hdet3 E2 mu ?_
  let E3 := affImage a3 b3 c3 d3 0 0 E2
  refine hcanon E3 ((card_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_card)
    ((maxLineF_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_ml)
    ((is4e4F_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_4e4)
    ((is2x3F_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_2x3)
    (Finset.mem_image.mpr ⟨pair 0 0, h00, hfix 0⟩)
    (Finset.mem_image.mpr ⟨pair 0 1, h01, hfix 1⟩)
    (Finset.mem_image.mpr ⟨pair 0 2, h02, hfix 2⟩)
    (Finset.mem_image.mpr ⟨w, hwE2, hw10⟩)

private lemma extraG_canon_ml4 (E : Finset F2) (h5 : 5 ≤ E.card) (hml : maxLineF E = 4) (mu : ℝ)
    (hcanon : ∀ E' : Finset F2,
      E'.card = E.card → maxLineF E' = 4 →
      pair 0 0 ∈ E' → pair 0 1 ∈ E' → pair 0 2 ∈ E' → pair 0 3 ∈ E' → pair 1 0 ∈ E' →
      ∀ g' : F2 → ℂ, (∀ x : F2, x ∉ E' → g' x = 0) →
        extraG g' + (1 / 4 : ℝ) * Bval g' ≥ mu * Aval g' ^ 2)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2 := by
  rcases canon_line_to_row0 E 4 (by decide) hml with ⟨a1, b1, c1, d1, tx1, ty1, hdet1, hrow1⟩
  refine extraG_of_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E mu ?_ g hsupp
  let E1 := affImage a1 b1 c1 d1 tx1 ty1 E
  have hE1_card : E1.card = E.card := card_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E
  have hE1_ml : maxLineF E1 = 4 := by rw [maxLineF_affImage a1 b1 c1 d1 tx1 ty1 hdet1, hml]
  let S0 : Finset (ZMod 5) := (E1.filter fun x => x 0 = 0).image fun x => x 1
  have hS0_card : S0.card = 4 := by
    rw [← hrow1]
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    funext i; fin_cases i
    · exact hx.2.trans hy.2.symm
    · exact hxy
  rcases zmod5_subset4_aff S0 hS0_card with ⟨t, hS0_im⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  refine extraG_of_affImage 1 0 0 1 0 t hdet2 E1 mu ?_
  let E2 := affImage 1 0 0 1 0 t E1
  have hE2_card : E2.card = E.card := (card_affImage 1 0 0 1 0 t hdet2 E1).trans hE1_card
  have hE2_ml : maxLineF E2 = 4 := (maxLineF_affImage 1 0 0 1 0 t hdet2 E1).trans hE1_ml
  have hmem_row0 : ∀ y ∈ ({0, 1, 2, 3} : Finset (ZMod 5)), pair 0 y ∈ E2 := by
    intro y hy
    rw [← hS0_im] at hy
    rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
    rcases Finset.mem_image.mp hy0 with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxE1, hx0⟩
    refine Finset.mem_image.mpr ⟨x, hxE1, ?_⟩
    funext i; fin_cases i
    · change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
    · change 0 * x 0 + 1 * x 1 + t = x 1 + t; ring
  have h00 : pair 0 0 ∈ E2 := hmem_row0 0 (by decide)
  have h01 : pair 0 1 ∈ E2 := hmem_row0 1 (by decide)
  have h02 : pair 0 2 ∈ E2 := hmem_row0 2 (by decide)
  have h03 : pair 0 3 ∈ E2 := hmem_row0 3 (by decide)
  have hex_w : ∃ w ∈ E2, w 0 ≠ 0 := by
    by_contra h; push Not at h
    have hsub : E2 ⊆ E2.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0 := by
      intro x hx; exact Finset.mem_filter.mpr ⟨hx, by simp [h x hx]⟩
    have hle : E2.card ≤ lineCount E2 1 0 0 := Finset.card_le_card hsub
    have hle4 : lineCount E2 1 0 0 ≤ 4 := by
      rw [← hE2_ml]; exact lineCount_le_maxLineF E2 1 0 (Or.inl (by decide)) 0
    omega
  rcases hex_w with ⟨w, hwE2, hw0⟩
  rcases canon_extra_to_10 E2 w hwE2 hw0 with ⟨a3, b3, c3, d3, hdet3, hfix, hw10⟩
  refine extraG_of_affImage a3 b3 c3 d3 0 0 hdet3 E2 mu ?_
  let E3 := affImage a3 b3 c3 d3 0 0 E2
  refine hcanon E3 ((card_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_card)
    ((maxLineF_affImage a3 b3 c3 d3 0 0 hdet3 E2).trans hE2_ml)
    (Finset.mem_image.mpr ⟨pair 0 0, h00, hfix 0⟩)
    (Finset.mem_image.mpr ⟨pair 0 1, h01, hfix 1⟩)
    (Finset.mem_image.mpr ⟨pair 0 2, h02, hfix 2⟩)
    (Finset.mem_image.mpr ⟨pair 0 3, h03, hfix 3⟩)
    (Finset.mem_image.mpr ⟨w, hwE2, hw10⟩)

-- Helper: prove extraG bound on E with |E| in {4,5,6} and maxLineF E = 2 using wit_ml2_{4,5,6}_ok!
private lemma extraG_of_ml2_canon (E : Finset F2) (hml : maxLineF E = 2)
    (h00 : pair 0 0 ∈ E) (h01 : pair 0 1 ∈ E) (h10 : pair 1 0 ∈ E) :
    ∃ rest : List Nat,
      sortedPtsOfSet E = [0, 1, 5] ++ rest ∧
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, p ∈ freeMl2) := by
  have hforb : ∀ p < 25, f2OfNat p ∈ E → p ≠ 0 → p ≠ 1 → p ≠ 5 → p ∈ freeMl2 := by
    intro p hp25 hpE hp0 hp1 hp5
    have hnot_x0 : p / 5 ≠ 0 := by
      intro hx0
      have hsub : ({pair 0 0, pair 0 1, f2OfNat p} : Finset F2) ⊆
          E.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h00, by decide⟩
        · exact Finset.mem_filter.mpr ⟨h01, by decide⟩
        · refine Finset.mem_filter.mpr ⟨hpE, ?_⟩
          change (1 : ZMod 5) * ((p / 5 : Nat) : ZMod 5) + 0 * ((p % 5 : Nat) : ZMod 5) = 0
          simp [hx0]
      have hne0 : pair 0 0 ≠ f2OfNat p := fun h => hp0 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne1 : pair 0 1 ≠ f2OfNat p := fun h => hp1 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne01 : pair 0 0 ≠ pair 0 1 := by decide
      have hc3 : ({pair 0 0, pair 0 1, f2OfNat p} : Finset F2).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne1]
        · simp [hne01, hne0]
      have hle2 : lineCount E 1 0 0 ≤ 2 := by rw [← hml]; exact lineCount_le_maxLineF E 1 0 (Or.inl (by decide)) 0
      have hge3 : 3 ≤ lineCount E 1 0 0 := by rw [← hc3]; exact Finset.card_le_card hsub
      omega
    have hnot_y0 : p % 5 ≠ 0 := by
      intro hy0
      have hsub : ({pair 0 0, pair 1 0, f2OfNat p} : Finset F2) ⊆
          E.filter fun x => (0 : ZMod 5) * x 0 + 1 * x 1 = 0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h00, by decide⟩
        · exact Finset.mem_filter.mpr ⟨h10, by decide⟩
        · refine Finset.mem_filter.mpr ⟨hpE, ?_⟩
          change (0 : ZMod 5) * ((p / 5 : Nat) : ZMod 5) + 1 * ((p % 5 : Nat) : ZMod 5) = 0
          simp [hy0]
      have hne0 : pair 0 0 ≠ f2OfNat p := fun h => hp0 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne5 : pair 1 0 ≠ f2OfNat p := fun h => hp5 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne05 : pair 0 0 ≠ pair 1 0 := by decide
      have hc3 : ({pair 0 0, pair 1 0, f2OfNat p} : Finset F2).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne5]
        · simp [hne05, hne0]
      have hle2 : lineCount E 0 1 0 ≤ 2 := by rw [← hml]; exact lineCount_le_maxLineF E 0 1 (Or.inr (by decide)) 0
      have hge3 : 3 ≤ lineCount E 0 1 0 := by rw [← hc3]; exact Finset.card_le_card hsub
      omega
    have hnot_sum1 : (p / 5 + p % 5) % 5 ≠ 1 := by
      intro hs1
      have hsub : ({pair 0 1, pair 1 0, f2OfNat p} : Finset F2) ⊆
          E.filter fun x => (1 : ZMod 5) * x 0 + 1 * x 1 = 1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨h01, by decide⟩
        · exact Finset.mem_filter.mpr ⟨h10, by decide⟩
        · refine Finset.mem_filter.mpr ⟨hpE, ?_⟩
          change (1 : ZMod 5) * ((p / 5 : Nat) : ZMod 5) + 1 * ((p % 5 : Nat) : ZMod 5) = 1
          have : (1 : ZMod 5) * ((p / 5 : Nat) : ZMod 5) + 1 * ((p % 5 : Nat) : ZMod 5) =
              (((p / 5 + p % 5 : Nat)) : ZMod 5) := by push_cast; ring
          rw [this, ← ZMod.natCast_mod, hs1]; rfl
      have hne1 : pair 0 1 ≠ f2OfNat p := fun h => hp1 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne5 : pair 1 0 ≠ f2OfNat p := fun h => hp5 (by
        have := congrArg natOfF2 h; rw [natOfF2_f2OfNat p hp25] at this; exact this.symm)
      have hne15 : pair 0 1 ≠ pair 1 0 := by decide
      have hc3 : ({pair 0 1, pair 1 0, f2OfNat p} : Finset F2).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne5]
        · simp [hne15, hne1]
      have hle2 : lineCount E 1 1 1 ≤ 2 := by rw [← hml]; exact lineCount_le_maxLineF E 1 1 (Or.inl (by decide)) 1
      have hge3 : 3 ≤ lineCount E 1 1 1 := by rw [← hc3]; exact Finset.card_le_card hsub
      omega
    exact freeMl2_mem_of ⟨p, hp25⟩ hnot_x0 hnot_y0 hnot_sum1
  rcases sortedPts_canon_prefix E [0, 1, 5] 6 (by decide) (by decide) (by decide) (by
    intro p hp6
    constructor
    · intro hpE
      by_cases h0 : p = 0; · subst h0; decide
      by_cases h1 : p = 1; · subst h1; decide
      by_cases h5 : p = 5; · subst h5; decide
      have hmem := hforb p (by omega) hpE h0 h1 h5
      have := freeMl2_ge6 p hmem; omega
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h10) with ⟨rest, heq, hpw, hrest⟩
  refine ⟨rest, heq, hpw, fun p hp => ?_⟩
  rcases hrest p hp with ⟨hge6, hlt25, hpE⟩
  exact hforb p hlt25 hpE (by omega) (by omega) (by omega)

private lemma extraG_of_ml3_canon (E : Finset F2) (hml : maxLineF E = 3)
    (h00 : pair 0 0 ∈ E) (h01 : pair 0 1 ∈ E) (h02 : pair 0 2 ∈ E) (h10 : pair 1 0 ∈ E) :
    ∃ rest : List Nat,
      sortedPtsOfSet E = [0, 1, 2, 5] ++ rest ∧
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, p ∈ range6to24) := by
  have hnot34 : ∀ y : ZMod 5, y = 3 ∨ y = 4 → pair 0 y ∉ E := by
    intro y hy hmem
    have hsub : ({pair 0 0, pair 0 1, pair 0 2, pair 0 y} : Finset F2) ⊆
        E.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h00, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h01, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h02, by decide⟩
      · exact Finset.mem_filter.mpr ⟨hmem, by change (1 : ZMod 5) * 0 + 0 * y = 0; ring⟩
    have hcard4 : ({pair 0 0, pair 0 1, pair 0 2, pair 0 y} : Finset F2).card = 4 := by
      rcases hy with rfl | rfl <;> decide
    have hge4 : 4 ≤ lineCount E 1 0 0 := by rw [← hcard4]; exact Finset.card_le_card hsub
    have hle3 : lineCount E 1 0 0 ≤ 3 := by rw [← hml]; exact lineCount_le_maxLineF E 1 0 (Or.inl (by decide)) 0
    omega
  rcases sortedPts_canon_prefix E [0, 1, 2, 5] 6 (by decide) (by decide) (by decide) (by
    intro p hp6
    constructor
    · intro hpE
      interval_cases p
      · decide
      · decide
      · decide
      · exact absurd hpE (hnot34 3 (Or.inl rfl))
      · exact absurd hpE (hnot34 4 (Or.inr rfl))
      · decide
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h02
      · exact h10) with ⟨rest, heq, hpw, hrest⟩
  refine ⟨rest, heq, hpw, fun p hp => ?_⟩
  rcases hrest p hp with ⟨hge6, hlt25, _⟩
  exact range6to24_mem_of ⟨p, hlt25⟩ hge6

private lemma extraG_of_ml4_canon (E : Finset F2) (hml : maxLineF E = 4)
    (h00 : pair 0 0 ∈ E) (h01 : pair 0 1 ∈ E) (h02 : pair 0 2 ∈ E) (h03 : pair 0 3 ∈ E)
    (h10 : pair 1 0 ∈ E) :
    ∃ rest : List Nat,
      sortedPtsOfSet E = [0, 1, 2, 3, 5] ++ rest ∧
      rest.Pairwise (· < ·) ∧
      (∀ p ∈ rest, p ∈ range6to24) := by
  have hnot4 : pair 0 4 ∉ E := by
    intro hmem
    have hsub : ({pair 0 0, pair 0 1, pair 0 2, pair 0 3, pair 0 4} : Finset F2) ⊆
        E.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h00, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h01, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h02, by decide⟩
      · exact Finset.mem_filter.mpr ⟨h03, by decide⟩
      · exact Finset.mem_filter.mpr ⟨hmem, by decide⟩
    have hcard5 : ({pair 0 0, pair 0 1, pair 0 2, pair 0 3, pair 0 4} : Finset F2).card = 5 := by decide
    have hge5 : 5 ≤ lineCount E 1 0 0 :=
      le_trans (le_of_eq hcard5.symm) (Finset.card_le_card hsub)
    have hle4 : lineCount E 1 0 0 ≤ 4 := by rw [← hml]; exact lineCount_le_maxLineF E 1 0 (Or.inl (by decide)) 0
    omega
  rcases sortedPts_canon_prefix E [0, 1, 2, 3, 5] 6 (by decide) (by decide) (by decide) (by
    intro p hp6
    constructor
    · intro hpE
      interval_cases p
      · decide
      · decide
      · decide
      · decide
      · exact absurd hpE hnot4
      · decide
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h02
      · exact h03
      · exact h10) with ⟨rest, heq, hpw, hrest⟩
  refine ⟨rest, heq, hpw, fun p hp => ?_⟩
  rcases hrest p hp with ⟨hge6, hlt25, _⟩
  exact range6to24_mem_of ⟨p, hlt25⟩ hge6

private lemma unique_all_tri_nat :
    ∀ x ∈ ([0, 1, 5] : List Nat), ∀ y ∈ ([0, 1, 5] : List Nat), x ≠ y →
      ∀ a ∈ ([0, 1, 5] : List Nat), ∀ b ∈ ([0, 1, 5] : List Nat),
        subF2Nat a b = subF2Nat x y → a = x ∧ b = y := by decide

private lemma unique_all_tri :
    ∀ x ∈ ({pair 0 0, pair 0 1, pair 1 0} : Finset F2),
      ∀ y ∈ ({pair 0 0, pair 0 1, pair 1 0} : Finset F2), x ≠ y →
        ∀ a ∈ ({pair 0 0, pair 0 1, pair 1 0} : Finset F2),
          ∀ b ∈ ({pair 0 0, pair 0 1, pair 1 0} : Finset F2),
            a - b = x - y → a = x ∧ b = y := by
  have hmem : ∀ z : F2, z ∈ ({pair 0 0, pair 0 1, pair 1 0} : Finset F2) →
      natOfF2 z ∈ ([0, 1, 5] : List Nat) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> decide
  intro x hx y hy hxy a ha b hb hab
  have hsub : subF2Nat (natOfF2 a) (natOfF2 b) = subF2Nat (natOfF2 x) (natOfF2 y) := by
    rw [subF2Nat_spec, subF2Nat_spec, hab]
  have hres := unique_all_tri_nat (natOfF2 x) (hmem x hx) (natOfF2 y) (hmem y hy)
    (fun h => hxy (natOfF2_inj h)) (natOfF2 a) (hmem a ha) (natOfF2 b) (hmem b hb) hsub
  exact ⟨natOfF2_inj hres.1, natOfF2_inj hres.2⟩

private lemma extraG_of_card_three (E : Finset F2) (hc : E.card = 3)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    (maxLineF E ≤ 2 → extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2) ∧
    (extraG g + (1 / 4 : ℝ) * Bval g ≥ (5 / 28 : ℝ) * Aval g ^ 2) := by
  have hml_ge2 : 2 ≤ maxLineF E := by
    rcases Finset.card_pos.mp (by omega : 0 < E.card) with ⟨p0, hp0⟩
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp0]; omega : 0 < (E.erase p0).card) with ⟨p1, hp1'⟩
    rcases Finset.mem_erase.mp hp1' with ⟨hp10, hp1⟩
    let v := p1 - p0
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hp10; funext i; fin_cases i
      · exact sub_eq_zero.mp h.1
      · exact sub_eq_zero.mp h.2
    have hdir : v 1 ≠ 0 ∨ -v 0 ≠ 0 := hv.elim (fun h0 => Or.inr (neg_ne_zero.mpr h0)) Or.inl
    let r0 := v 1 * p0 0 + (-v 0) * p0 1
    have hsub : ({p0, p1} : Finset F2) ⊆ E.filter fun x => v 1 * x 0 + (-v 0) * x 1 = r0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp0, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hp1, by dsimp only [r0, v]; simp only [Pi.sub_apply]; ring⟩
    have hc2 : 2 ≤ lineCount E (v 1) (-v 0) r0 :=
      le_trans (le_of_eq (Finset.card_pair (Ne.symm hp10)).symm) (Finset.card_le_card hsub)
    exact le_trans hc2 (lineCount_le_maxLineF E (v 1) (-v 0) hdir r0)
  have hml_le3 : maxLineF E ≤ 3 := by
    rw [maxLineF_le_iff]; intro d _ r
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq hc)
  have hml2_bound : maxLineF E ≤ 2 → extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
    intro hle2
    have hml2 : maxLineF E = 2 := by omega
    rcases canon_ml2 E (by omega) hml2 with ⟨a, b, c, d, tx, ty, hdet, h00, h01, h10⟩
    refine extraG_of_affImage a b c d tx ty hdet E (1 / 4) ?_ g hsupp
    intro g' hg'
    let E' := affImage a b c d tx ty E
    have hcard' : E'.card = 3 := (card_affImage a b c d tx ty hdet E).trans hc
    have hE'_eq : E' = {pair 0 0, pair 0 1, pair 1 0} := by
      have hsub : ({pair 0 0, pair 0 1, pair 1 0} : Finset F2) ⊆ E' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hc3 : ({pair 0 0, pair 0 1, pair 1 0} : Finset F2).card = 3 := by decide
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    change ∀ x ∉ E', g' x = 0 at hg'
    rw [hE'_eq] at hg'
    exact extraG_unique_all {pair 0 0, pair 0 1, pair 1 0} g' hg' unique_all_tri
  refine ⟨hml2_bound, ?_⟩
  by_cases hle2 : maxLineF E ≤ 2
  · have h := hml2_bound hle2; linarith [sq_nonneg (Aval g)]
  · have hml3 : maxLineF E = 3 := by omega
    rcases canon_line_to_row0 E 3 (by decide) hml3 with ⟨a1, b1, c1, d1, tx1, ty1, hdet1, hrow1⟩
    refine extraG_of_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E (5 / 28) ?_ g hsupp
    let E1 := affImage a1 b1 c1 d1 tx1 ty1 E
    have hE1_card : E1.card = 3 := (card_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E).trans hc
    let S0 : Finset (ZMod 5) := (E1.filter fun x => x 0 = 0).image fun x => x 1
    have hS0_card : S0.card = 3 := by
      rw [← hrow1]
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      funext i; fin_cases i
      · exact hx.2.trans hy.2.symm
      · exact hxy
    rcases zmod5_subset3_aff S0 hS0_card with ⟨s, t, hs, hS0_im⟩
    have hdet2 : (1 : ZMod 5) * s - 0 * 0 ≠ 0 := by simpa using hs
    refine extraG_of_affImage 1 0 0 s 0 t hdet2 E1 (5 / 28) ?_
    let E2 := affImage 1 0 0 s 0 t E1
    have hE2_card : E2.card = 3 := (card_affImage 1 0 0 s 0 t hdet2 E1).trans hE1_card
    have hsub : ({pair 0 0, pair 0 1, pair 0 2} : Finset F2) ⊆ E2 := by
      intro p hp
      have hmem_row0 : ∀ y ∈ ({0, 1, 2} : Finset (ZMod 5)), pair 0 y ∈ E2 := by
        intro y hy; rw [← hS0_im] at hy
        rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
        rcases Finset.mem_image.mp hy0 with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxE1, hx0⟩
        refine Finset.mem_image.mpr ⟨x, hxE1, ?_⟩
        funext i; fin_cases i
        · change 1 * x 0 + 0 * x 1 + 0 = 0; rw [hx0]; ring
        · change 0 * x 0 + s * x 1 + t = s * x 1 + t; ring
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hmem_row0 0 (by decide)
      · exact hmem_row0 1 (by decide)
      · exact hmem_row0 2 (by decide)
    have hc3 : ({pair 0 0, pair 0 1, pair 0 2} : Finset F2).card = 3 := by decide
    have hE2_eq : E2 = {pair 0 0, pair 0 1, pair 0 2} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    intro g' hg'
    change ∀ x ∉ E2, g' x = 0 at hg'
    rw [hE2_eq] at hg'
    exact extraG_col3_canon g' hg'

private def fIntSet (E : Finset F2) : Nat :=
  let s := E.card
  let ml := maxLineF E
  if s ≤ 2 then 444445
  else if s = 3 then (if ml ≤ 2 then 444445 else 459017)
  else if s = 4 then (if ml ≤ 2 then 444445 else if ml = 3 then 459017 else 484849)
  else if s = 5 then
    if ml ≤ 2 then 444445
    else if ml = 3 then (if is4e4F E then 468385 else 470589)
    else if ml = 4 then 484849 else 487805
  else if s = 6 then
    if ml ≤ 2 then 454546
    else if is2x3F E then 467290
    else if ml = 3 then 480308 else 487805
  else if s = 7 then (if ml ≤ 3 then 488282 else 491229)
  else if s = 8 then 492308
  else if s = 9 then 493151
  else if s = 10 then 493828
  else if s = 11 then 494383
  else 494846

private lemma fIntSet_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (E : Finset F2) : fIntSet (affImage a b c d tx ty E) = fIntSet E := by
  unfold fIntSet; dsimp only
  have h4eq : (if is4e4F (affImage a b c d tx ty E) then 468385 else 470589) =
      (if is4e4F E then 468385 else 470589) := by
    by_cases h : is4e4F E
    · rw [if_pos ((is4e4F_affImage a b c d tx ty hdet E).mpr h), if_pos h]
    · rw [if_neg (mt (is4e4F_affImage a b c d tx ty hdet E).mp h), if_neg h]
  have h2eq : ∀ v : Nat, (if is2x3F (affImage a b c d tx ty E) then 467290 else v) =
      (if is2x3F E then 467290 else v) := fun v => by
    by_cases h : is2x3F E
    · rw [if_pos ((is2x3F_affImage a b c d tx ty hdet E).mpr h), if_pos h]
    · rw [if_neg (mt (is2x3F_affImage a b c d tx ty hdet E).mp h), if_neg h]
  rw [h4eq, h2eq, card_affImage a b c d tx ty hdet, maxLineF_affImage a b c d tx ty hdet]

private lemma mu_of_fInt_le (fVal : Nat) (mu : ℝ) (g : F2 → ℂ)
    (hmu : extraG g + (1 / 4 : ℝ) * Bval g ≥ mu * Aval g ^ 2)
    (hcmp : 1 / ((fVal : ℝ) / 1000000) - 2 ≤ mu) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / ((fVal : ℝ) / 1000000) - 2) * Aval g ^ 2 := by
  nlinarith [sq_nonneg (Aval g)]

private lemma mu_bound_of_set (E : Finset F2) (hcard : E.card ≤ 12) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / ((fIntSet E : ℝ) / 1000000) - 2) * Aval g ^ 2 := by
  classical
  -- Helper for ml=2 witness dispatch
  have hml2_ge2 : ∀ E0 : Finset F2, 3 ≤ E0.card → maxLineF E0 ≤ 2 → maxLineF E0 = 2 := by
    intro E0 h3 hle2
    have hge2 : 2 ≤ maxLineF E0 := by
      rcases Finset.card_pos.mp (by omega : 0 < E0.card) with ⟨p0, hp0⟩
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp0]; omega : 0 < (E0.erase p0).card) with ⟨p1, hp1'⟩
      rcases Finset.mem_erase.mp hp1' with ⟨hp10, hp1⟩
      let v := p1 - p0
      have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; apply hp10; funext i; fin_cases i
        · exact sub_eq_zero.mp h.1
        · exact sub_eq_zero.mp h.2
      have hdir : v 1 ≠ 0 ∨ -v 0 ≠ 0 := hv.elim (fun h0 => Or.inr (neg_ne_zero.mpr h0)) Or.inl
      let r0 := v 1 * p0 0 + (-v 0) * p0 1
      have hsub : ({p0, p1} : Finset F2) ⊆ E0.filter fun x => v 1 * x 0 + (-v 0) * x 1 = r0 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp0, rfl⟩
        · exact Finset.mem_filter.mpr ⟨hp1, by dsimp only [r0, v]; simp only [Pi.sub_apply]; ring⟩
      exact le_trans (le_trans (le_of_eq (Finset.card_pair (Ne.symm hp10)).symm) (Finset.card_le_card hsub))
        (lineCount_le_maxLineF E0 (v 1) (-v 0) hdir r0)
    omega
  by_cases h2 : E.card ≤ 2
  · unfold fIntSet; rw [if_pos h2]
    exact mu_of_fInt_le 444445 (1 / 4) g (extraG_of_card_le_two E h2 g hsupp) (by norm_num)
  by_cases h3 : E.card = 3
  · unfold fIntSet; rw [if_neg h2, if_pos h3]
    have h3b := extraG_of_card_three E h3 g hsupp
    by_cases hml2 : maxLineF E ≤ 2
    · rw [if_pos hml2]
      exact mu_of_fInt_le 444445 (1 / 4) g (h3b.1 hml2) (by norm_num)
    · rw [if_neg hml2]
      exact mu_of_fInt_le 459017 (5 / 28) g h3b.2 (by norm_num)
  by_cases h4 : E.card = 4
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_pos h4]
    by_cases hml2 : maxLineF E ≤ 2
    · rw [if_pos hml2]
      refine mu_of_fInt_le 444445 (1 / 4) g ?_ (by norm_num)
      have hml := hml2_ge2 E (by omega) hml2
      rcases canon_ml2 E (by omega) hml with ⟨a, b, c, d, tx, ty, hdet, h00, h01, h10⟩
      refine extraG_of_affImage a b c d tx ty hdet E (1 / 4) ?_ g hsupp
      intro g' hg'
      let E' := affImage a b c d tx ty E
      have hE'_card : E'.card = 4 := (card_affImage a b c d tx ty hdet E).trans h4
      have hE'_ml : maxLineF E' = 2 := (maxLineF_affImage a b c d tx ty hdet E).trans hml
      rcases extraG_of_ml2_canon E' hE'_ml h00 h01 h10 with ⟨rest, hpts, _, hrest⟩
      have hlen : rest.length = 1 := by
        have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card] at this
        simp at this; omega
      rcases List.length_eq_one_iff.mp hlen with ⟨a0, rfl⟩
      have ha0 : a0 ∈ freeMl2 := hrest a0 (List.mem_cons_self ..)
      have hfilt : (ptsMaxLine ([0, 1, 5] ++ [a0]) == 2) = true := by
        rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
      rcases exists_of_checkWit1 wit_ml2_4_ok a0 ha0 hfilt with ⟨w, hw⟩
      refine extraG_of_validWit 0 tgts_ml2_4 ([0, 1, 5] ++ [a0])
        (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
        w hw (1 / 4) (fun h => by omega) tgts_ml2_4_bound g' ?_
      rwa [← hpts, setOfPts_sortedPtsOfSet]
    · rw [if_neg hml2]
      by_cases hml3 : maxLineF E = 3
      · rw [if_pos hml3]
        refine mu_of_fInt_le 459017 (5 / 28) g ?_ (by norm_num)
        refine extraG_canon_ml3 E (by omega) hml3 (5 / 28) ?_ g hsupp
        intro E' hE'_card _ _ _ h00 h01 h02 h10 g' hg'
        have hsub : insert (pair 1 0) (({0, 1, 2} : Finset (ZMod 5)).image (fun y => pair 0 y)) ⊆ E' := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hx
          rcases hx with rfl | ⟨y, (rfl | rfl | rfl), rfl⟩ <;> assumption
        have hc4 : (insert (pair 1 0) (({0, 1, 2} : Finset (ZMod 5)).image (fun y => pair 0 y))).card = 4 := by decide
        have hE'_eq : E' = insert (pair 1 0) (({0, 1, 2} : Finset (ZMod 5)).image (fun y => pair 0 y)) :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [hE'_eq] at hg'
        refine extraG_ext_row0 {0, 1, 2} (5 / 28) (by norm_num) ?_ g' hg'
        intro g0 hg0
        have him : ({0, 1, 2} : Finset (ZMod 5)).image (fun y => pair 0 y) =
            {pair 0 0, pair 0 1, pair 0 2} := by decide
        rw [him] at hg0; exact extraG_col3_canon g0 hg0
      · rw [if_neg hml3]
        have ht := extraG_triv E (by omega) g hsupp
        rw [h4] at ht; norm_num at ht
        exact mu_of_fInt_le 484849 (1 / 16) g ht (by norm_num)
  by_cases h5 : E.card = 5
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    by_cases hml2 : maxLineF E ≤ 2
    · rw [if_pos hml2]
      refine mu_of_fInt_le 444445 (1 / 4) g ?_ (by norm_num)
      have hml := hml2_ge2 E (by omega) hml2
      rcases canon_ml2 E (by omega) hml with ⟨a, b, c, d, tx, ty, hdet, h00, h01, h10⟩
      refine extraG_of_affImage a b c d tx ty hdet E (1 / 4) ?_ g hsupp
      intro g' hg'
      let E' := affImage a b c d tx ty E
      have hE'_card : E'.card = 5 := (card_affImage a b c d tx ty hdet E).trans h5
      have hE'_ml : maxLineF E' = 2 := (maxLineF_affImage a b c d tx ty hdet E).trans hml
      rcases extraG_of_ml2_canon E' hE'_ml h00 h01 h10 with ⟨rest, hpts, hpw, hrest⟩
      have hlen : rest.length = 2 := by
        have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card] at this
        simp at this; omega
      rcases List.length_eq_two.mp hlen with ⟨a0, b0, rfl⟩
      have hab : a0 < b0 := by simpa using hpw
      have ha0 : a0 ∈ freeMl2 := hrest a0 (by simp)
      have hb0 : b0 ∈ freeMl2 := hrest b0 (by simp)
      have hfilt : (ptsMaxLine ([0, 1, 5] ++ [a0, b0]) == 2) = true := by
        rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
      rcases exists_of_checkWit2 wit_ml2_5_ok a0 ha0 b0 hb0 hab hfilt with ⟨w, hw⟩
      refine extraG_of_validWit 0 tgts_ml2_5 ([0, 1, 5] ++ [a0, b0])
        (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
        w hw (1 / 4) (fun h => by omega) tgts_ml2_5_bound g' ?_
      rwa [← hpts, setOfPts_sortedPtsOfSet]
    · rw [if_neg hml2]
      by_cases hml3 : maxLineF E = 3
      · rw [if_pos hml3]
        by_cases h4e4 : is4e4F E
        · rw [if_pos h4e4]
          refine mu_of_fInt_le 468385 (27 / 200) g ?_ (by norm_num)
          refine extraG_canon_ml3 E (by omega) hml3 (27 / 200) ?_ g hsupp
          intro E' hE'_card hE'_ml hE'_4e4 _ h00 h01 h02 h10 g' hg'
          rcases extraG_of_ml3_canon E' hE'_ml h00 h01 h02 h10 with ⟨rest, hpts, _, hrest⟩
          have hlen : rest.length = 1 := by
            have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h5] at this
            simp at this; omega
          rcases List.length_eq_one_iff.mp hlen with ⟨a0, rfl⟩
          have ha0 : a0 ∈ range6to24 := hrest a0 (List.mem_cons_self ..)
          have hfilt : (ptsMaxLine ([0, 1, 2, 5] ++ [a0]) == 3 && ptsIs4e4 ([0, 1, 2, 5] ++ [a0])) = true := by
            rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml,
              (ptsIs4e4_sortedPtsOfSet E').mpr (hE'_4e4.mpr h4e4)]; rfl
          rcases exists_of_checkWit1 wit_ml3_5_4e4_ok a0 ha0 hfilt with ⟨w, hw⟩
          refine extraG_of_validWit 0 tgts_ml3_5_4e4 ([0, 1, 2, 5] ++ [a0])
            (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
            w hw (27 / 200) (fun h => by omega) tgts_ml3_5_4e4_bound g' ?_
          rwa [← hpts, setOfPts_sortedPtsOfSet]
        · rw [if_neg h4e4]
          refine mu_of_fInt_le 470589 (1 / 8) g ?_ (by norm_num)
          refine extraG_canon_ml3 E (by omega) hml3 (1 / 8) ?_ g hsupp
          intro E' hE'_card hE'_ml _ _ h00 h01 h02 h10 g' hg'
          rcases extraG_of_ml3_canon E' hE'_ml h00 h01 h02 h10 with ⟨rest, hpts, _, hrest⟩
          have hlen : rest.length = 1 := by
            have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h5] at this
            simp at this; omega
          rcases List.length_eq_one_iff.mp hlen with ⟨a0, rfl⟩
          have ha0 : a0 ∈ range6to24 := hrest a0 (List.mem_cons_self ..)
          have hfilt : (ptsMaxLine ([0, 1, 2, 5] ++ [a0]) == 3) = true := by
            rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
          rcases exists_of_checkWit1 wit_ml3_5_ok a0 ha0 hfilt with ⟨w, hw⟩
          refine extraG_of_validWit 2 tgts_ml3_5 ([0, 1, 2, 5] ++ [a0])
            (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
            w hw (1 / 8) (fun _ => by norm_num) tgts_ml3_5_bound g' ?_
          rwa [← hpts, setOfPts_sortedPtsOfSet]
      · rw [if_neg hml3]
        by_cases hml4 : maxLineF E = 4
        · rw [if_pos hml4]
          refine mu_of_fInt_le 484849 (1 / 16) g ?_ (by norm_num)
          refine extraG_canon_ml4 E (by omega) hml4 (1 / 16) ?_ g hsupp
          intro E' hE'_card _ h00 h01 h02 h03 h10 g' hg'
          have hsub : insert (pair 1 0) (({0, 1, 2, 3} : Finset (ZMod 5)).image (fun y => pair 0 y)) ⊆ E' := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton] at hx
            rcases hx with rfl | ⟨y, (rfl | rfl | rfl | rfl), rfl⟩ <;> assumption
          have hc5 : (insert (pair 1 0) (({0, 1, 2, 3} : Finset (ZMod 5)).image (fun y => pair 0 y))).card = 5 := by decide
          have hE'_eq : E' = insert (pair 1 0) (({0, 1, 2, 3} : Finset (ZMod 5)).image (fun y => pair 0 y)) :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          rw [hE'_eq] at hg'
          refine extraG_ext_row0 {0, 1, 2, 3} (1 / 16) (by norm_num) ?_ g' hg'
          intro g0 hg0
          have hc4 : (({0, 1, 2, 3} : Finset (ZMod 5)).image (fun y => pair 0 y)).card = 4 := by decide
          have ht := extraG_triv _ (by omega) g0 hg0
          rw [hc4] at ht; norm_num at ht; exact ht
        · rw [if_neg hml4]
          have ht := extraG_triv E (by omega) g hsupp
          rw [h5] at ht; norm_num at ht
          exact mu_of_fInt_le 487805 (1 / 20) g ht (by norm_num)
  by_cases h6 : E.card = 6
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
    by_cases hml2 : maxLineF E ≤ 2
    · rw [if_pos hml2]
      refine mu_of_fInt_le 454546 (1 / 5) g ?_ (by norm_num)
      have hml := hml2_ge2 E (by omega) hml2
      rcases canon_ml2 E (by omega) hml with ⟨a, b, c, d, tx, ty, hdet, h00, h01, h10⟩
      refine extraG_of_affImage a b c d tx ty hdet E (1 / 5) ?_ g hsupp
      intro g' hg'
      let E' := affImage a b c d tx ty E
      have hE'_card : E'.card = 6 := (card_affImage a b c d tx ty hdet E).trans h6
      have hE'_ml : maxLineF E' = 2 := (maxLineF_affImage a b c d tx ty hdet E).trans hml
      rcases extraG_of_ml2_canon E' hE'_ml h00 h01 h10 with ⟨rest, hpts, hpw, hrest⟩
      have hlen : rest.length = 3 := by
        have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card] at this
        simp at this; omega
      rcases List.length_eq_three.mp hlen with ⟨a0, b0, c0, rfl⟩
      have hlt3 : a0 < b0 ∧ b0 < c0 := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hpw
        exact ⟨hpw.1.1, hpw.2.1⟩
      have ha0 : a0 ∈ freeMl2 := hrest a0 (by simp)
      have hb0 : b0 ∈ freeMl2 := hrest b0 (by simp)
      have hc0 : c0 ∈ freeMl2 := hrest c0 (by simp)
      have hfilt : (ptsMaxLine ([0, 1, 5] ++ [a0, b0, c0]) == 2) = true := by
        rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
      rcases exists_of_checkWit3 wit_ml2_6_ok a0 ha0 b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt with ⟨w, hw⟩
      refine extraG_of_validWit 0 tgts_ml2_6 ([0, 1, 5] ++ [a0, b0, c0])
        (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
        w hw (1 / 5) (fun h => by omega) tgts_ml2_6_bound g' ?_
      rwa [← hpts, setOfPts_sortedPtsOfSet]
    · rw [if_neg hml2]
      by_cases h2x3 : is2x3F E
      · rw [if_pos h2x3]
        -- Note: is2x3F E implies maxLineF E = 3 (a direction has 3+3=6, so maxLine >= 3; any other direction has <= 3 since 2 lines of size 3 cover all 6 points, wait: 2 lines of size 3 means any line in another direction intersects each of the 2 lines in <= 1 point, so <= 2 points! Wait: therefore maxLineF E = 3 ALWAYS for is2x3F!)
        have hml3 : maxLineF E = 3 := by
          rcases h2x3 with ⟨_, ⟨d3, hd3, hc3⟩, _⟩
          have hge3 : 3 ≤ maxLineF E := by
            rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun r : ZMod 5 => lineCount E d3.1 d3.2 r = 3).card) with ⟨r0, hr0⟩
            have hlc := (Finset.mem_filter.mp hr0).2
            have hle := ((maxLineF_le_iff E (maxLineF E)).mp (le_refl _)) d3 hd3 r0
            omega
          have hle3 : maxLineF E ≤ 3 := by
            rw [maxLineF_le_iff]; intro d' hd' r'
            by_cases hdd : d' = d3
            · subst hdd
              -- Sum of lineCounts in direction d3 = E.card = 6, and two lines already have 3 + 3 = 6!
              let R3 := Finset.univ.filter fun r : ZMod 5 => lineCount E d'.1 d'.2 r = 3
              by_cases hr' : r' ∈ R3
              · exact le_of_eq (Finset.mem_filter.mp hr').2
              · have htot : ∑ r : ZMod 5, lineCount E d'.1 d'.2 r = E.card := by
                  unfold lineCount
                  rw [← Finset.card_biUnion]
                  · congr 1; ext x; simp
                  · intro r1 _ r2 _ hne
                    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
                      hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
                have hsum3 : ∑ r ∈ R3, lineCount E d'.1 d'.2 r = 6 := by
                  rw [Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2]
                  simp [hc3]
                have hsub : insert r' R3 ⊆ Finset.univ := Finset.subset_univ _
                have hle6 : ∑ r ∈ insert r' R3, lineCount E d'.1 d'.2 r ≤ 6 := by
                  rw [← h6, ← htot]; exact Finset.sum_le_sum_of_subset hsub
                rw [Finset.sum_insert hr', hsum3] at hle6; omega
            · -- d' != d3 in dirListF2: every line in direction d' meets each of the two d3-lines in <= 1 point -> <= 2 points!
              have hdet_d : d'.1 * d3.2 - d'.2 * d3.1 ≠ 0 :=
                dirListF2_det_ne_zero d' hd' d3 hd3 hdd
              let R3 := Finset.univ.filter fun r : ZMod 5 => lineCount E d3.1 d3.2 r = 3
              have hE_in_R3 : ∀ x ∈ E, d3.1 * x 0 + d3.2 * x 1 ∈ R3 := by
                intro x hx
                by_contra hnot
                have htot : ∑ r : ZMod 5, lineCount E d3.1 d3.2 r = E.card := by
                  unfold lineCount; rw [← Finset.card_biUnion]
                  · congr 1; ext y; simp
                  · intro r1 _ r2 _ hne
                    exact Finset.disjoint_left.mpr fun y hy1 hy2 =>
                      hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
                have hsum3 : ∑ r ∈ R3, lineCount E d3.1 d3.2 r = 6 := by
                  rw [Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2]; simp [hc3]
                have hpos1 : 1 ≤ lineCount E d3.1 d3.2 (d3.1 * x 0 + d3.2 * x 1) :=
                  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
                have hle6 : ∑ r ∈ insert (d3.1 * x 0 + d3.2 * x 1) R3, lineCount E d3.1 d3.2 r ≤ 6 := by
                  rw [← h6, ← htot]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                rw [Finset.sum_insert hnot, hsum3] at hle6; omega
              -- Map (E.filter d'=r') injectively into R3 (size 2)!
              have hcard_le : lineCount E d'.1 d'.2 r' ≤ R3.card := by
                refine Finset.card_le_card_of_injOn (fun x => d3.1 * x 0 + d3.2 * x 1)
                  (fun x hx => hE_in_R3 x (Finset.mem_filter.mp hx).1) (fun x hx y hy hxy => ?_)
                have hx' := (Finset.mem_filter.mp hx).2
                have hy' := (Finset.mem_filter.mp hy).2
                let e := affEquiv d'.1 d'.2 d3.1 d3.2 0 0 hdet_d
                apply e.injective
                funext i; fin_cases i
                · change d'.1 * x 0 + d'.2 * x 1 + 0 = d'.1 * y 0 + d'.2 * y 1 + 0
                  rw [hx', hy']
                · change d3.1 * x 0 + d3.2 * x 1 + 0 = d3.1 * y 0 + d3.2 * y 1 + 0
                  dsimp only at hxy; rw [hxy]
              have hR3 : R3.card = 2 := hc3
              omega
          omega
        refine mu_of_fInt_le 467290 (7 / 50) g ?_ (by norm_num)
        refine extraG_canon_ml3 E (by omega) hml3 (7 / 50) ?_ g hsupp
        intro E' hE'_card hE'_ml _ hE'_2x3 h00 h01 h02 h10 g' hg'
        rcases extraG_of_ml3_canon E' hE'_ml h00 h01 h02 h10 with ⟨rest, hpts, hpw, hrest⟩
        have hlen : rest.length = 2 := by
          have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h6] at this
          simp at this; omega
        rcases List.length_eq_two.mp hlen with ⟨a0, b0, rfl⟩
        have hab : a0 < b0 := by simpa using hpw
        have ha0 : a0 ∈ range6to24 := hrest a0 (by simp)
        have hb0 : b0 ∈ range6to24 := hrest b0 (by simp)
        have hfilt : (ptsMaxLine ([0, 1, 2, 5] ++ [a0, b0]) == 3 &&
            ptsIs2x3 ([0, 1, 2, 5] ++ [a0, b0])) = true := by
          rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml,
            (ptsIs2x3_sortedPtsOfSet E').mpr (hE'_2x3.mpr h2x3)]; rfl
        rcases exists_of_checkWit2 wit_ml3_6_2x3_ok a0 ha0 b0 hb0 hab hfilt with ⟨w, hw⟩
        refine extraG_of_validWit 0 tgts_ml3_6_2x3 ([0, 1, 2, 5] ++ [a0, b0])
          (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
          w hw (7 / 50) (fun h => by omega) tgts_ml3_6_2x3_bound g' ?_
        rwa [← hpts, setOfPts_sortedPtsOfSet]
      · rw [if_neg h2x3]
        by_cases hml3 : maxLineF E = 3
        · rw [if_pos hml3]
          refine mu_of_fInt_le 480308 (41 / 500) g ?_ (by norm_num)
          refine extraG_canon_ml3 E (by omega) hml3 (41 / 500) ?_ g hsupp
          intro E' hE'_card hE'_ml _ _ h00 h01 h02 h10 g' hg'
          rcases extraG_of_ml3_canon E' hE'_ml h00 h01 h02 h10 with ⟨rest, hpts, hpw, hrest⟩
          have hlen : rest.length = 2 := by
            have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h6] at this
            simp at this; omega
          rcases List.length_eq_two.mp hlen with ⟨a0, b0, rfl⟩
          have hab : a0 < b0 := by simpa using hpw
          have ha0 : a0 ∈ range6to24 := hrest a0 (by simp)
          have hb0 : b0 ∈ range6to24 := hrest b0 (by simp)
          have hfilt : (ptsMaxLine ([0, 1, 2, 5] ++ [a0, b0]) == 3) = true := by
            rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
          rcases exists_of_checkWit2 wit_ml3_6_ok a0 ha0 b0 hb0 hab hfilt with ⟨w, hw⟩
          refine extraG_of_validWit 3 tgts_ml3_6 ([0, 1, 2, 5] ++ [a0, b0])
            (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
            w hw (41 / 500) (fun _ => by norm_num) tgts_ml3_6_bound g' ?_
          rwa [← hpts, setOfPts_sortedPtsOfSet]
        · rw [if_neg hml3]
          refine mu_of_fInt_le 487805 (1 / 20) g ?_ (by norm_num)
          by_cases hml4 : maxLineF E = 4
          · refine extraG_canon_ml4 E (by omega) hml4 (1 / 20) ?_ g hsupp
            intro E' hE'_card hE'_ml h00 h01 h02 h03 h10 g' hg'
            rcases extraG_of_ml4_canon E' hE'_ml h00 h01 h02 h03 h10 with ⟨rest, hpts, _, hrest⟩
            have hlen : rest.length = 1 := by
              have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h6] at this
              simp at this; omega
            rcases List.length_eq_one_iff.mp hlen with ⟨a0, rfl⟩
            have ha0 : a0 ∈ range6to24 := hrest a0 (List.mem_cons_self ..)
            have hfilt : (ptsMaxLine ([0, 1, 2, 3, 5] ++ [a0]) == 4) = true := by
              rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
            rcases exists_of_checkWit1 wit_ml4_6_ok a0 ha0 hfilt with ⟨w, hw⟩
            refine extraG_of_validWit 5 [] ([0, 1, 2, 3, 5] ++ [a0])
              (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
              w hw (1 / 20) (fun _ => by norm_num) (fun _ h => by simp at h) g' ?_
            rwa [← hpts, setOfPts_sortedPtsOfSet]
          · -- maxLineF E = 5 (since <= 5 always on (ZMod 5)^2 and != 2,3,4!)
            have hle5 : maxLineF E ≤ 5 := by
              rw [maxLineF_le_iff]; intro d hd r
              have hne := dirListF2_ne_zero d hd
              rcases exists_line_basis d.1 d.2 hne with ⟨lc, ld, hdet⟩
              have hcard_line : (Finset.univ.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r).card = 5 := by
                let e := affEquiv d.1 d.2 lc ld 0 0 hdet
                refine Finset.card_bij (fun x _ => (e x) 1) (fun _ _ => Finset.mem_univ _)
                  (fun x hx y hy hxy => ?_) (fun b _ => ?_)
                · apply e.injective; funext i; fin_cases i
                  · change d.1 * x 0 + d.2 * x 1 + 0 = d.1 * y 0 + d.2 * y 1 + 0
                    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
                  · exact hxy
                · refine ⟨e.symm (pair r b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · have h0 := congrFun (e.apply_symm_apply (pair r b)) 0
                    change d.1 * (e.symm (pair r b)) 0 + d.2 * (e.symm (pair r b)) 1 + 0 = r at h0
                    simpa using h0
                  · rw [e.apply_symm_apply]; rfl
              exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ E)))
                (le_of_eq hcard_line)
            have hml5 : maxLineF E = 5 := by omega
            rcases canon_line_to_row0 E 5 (by decide) hml5 with ⟨a1, b1, c1, d1, tx1, ty1, hdet1, hrow1⟩
            refine extraG_of_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E (1 / 20) ?_ g hsupp
            let E1 := affImage a1 b1 c1 d1 tx1 ty1 E
            have hE1_card : E1.card = 6 := (card_affImage a1 b1 c1 d1 tx1 ty1 hdet1 E).trans h6
            have hrow1' : (E1.filter fun x => x 0 = 0).card = 5 := hrow1
            have hall_row0 : ∀ y : ZMod 5, pair 0 y ∈ E1 := by
              have hsub : (E1.filter fun x => x 0 = 0) ⊆ Finset.univ.image (fun y : ZMod 5 => pair 0 y) := by
                intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, hx0⟩
                exact Finset.mem_image.mpr ⟨x 1, Finset.mem_univ _, by rw [← hx0]; exact pair_eta x⟩
              have hc5 : (Finset.univ.image (fun y : ZMod 5 => pair 0 y)).card = 5 := by decide
              have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
              intro y
              have hm : pair 0 y ∈ E1.filter fun x => x 0 = 0 := by
                rw [heq]; exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
              exact (Finset.mem_filter.mp hm).1
            have hex_w : ∃ w ∈ E1, w 0 ≠ 0 := by
              by_contra h; push Not at h
              have hsub : E1 ⊆ E1.filter fun x => x 0 = 0 := fun x hx => Finset.mem_filter.mpr ⟨hx, h x hx⟩
              have := Finset.card_le_card hsub; omega
            rcases hex_w with ⟨w, hwE1, hw0⟩
            rcases canon_extra_to_10 E1 w hwE1 hw0 with ⟨a2, b2, c2, d2, hdet2, hfix, hw10⟩
            refine extraG_of_affImage a2 b2 c2 d2 0 0 hdet2 E1 (1 / 20) ?_
            let E2 := affImage a2 b2 c2 d2 0 0 E1
            have hE2_card : E2.card = 6 := (card_affImage a2 b2 c2 d2 0 0 hdet2 E1).trans hE1_card
            have hsub : insert (pair 1 0) ((Finset.univ : Finset (ZMod 5)).image (fun y => pair 0 y)) ⊆ E2 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
              rcases hx with rfl | ⟨y, rfl⟩
              · exact Finset.mem_image.mpr ⟨w, hwE1, hw10⟩
              · exact Finset.mem_image.mpr ⟨pair 0 y, hall_row0 y, hfix y⟩
            have hc6 : (insert (pair 1 0) ((Finset.univ : Finset (ZMod 5)).image (fun y => pair 0 y))).card = 6 := by decide
            have hE2_eq : E2 = insert (pair 1 0) ((Finset.univ : Finset (ZMod 5)).image (fun y => pair 0 y)) :=
              (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            intro g' hg'
            change ∀ x ∉ E2, g' x = 0 at hg'
            rw [hE2_eq] at hg'
            refine extraG_ext_row0 Finset.univ (1 / 20) (by norm_num) ?_ g' hg'
            intro g0 hg0
            have hc5' : ((Finset.univ : Finset (ZMod 5)).image (fun y => pair 0 y)).card = 5 := by decide
            have ht := extraG_triv _ (by omega) g0 hg0
            rw [hc5'] at ht; norm_num at ht; exact ht
  by_cases h7 : E.card = 7
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
    by_cases hml3 : maxLineF E ≤ 3
    · rw [if_pos hml3]
      refine mu_of_fInt_le 488282 (6 / 125) g ?_ (by norm_num)
      have hml_eq3 : maxLineF E = 3 := by
        have hnot2 : ¬(maxLineF E ≤ 2) := fun h => by
          have := card_le_six_of_maxLine_le_two E h; omega
        omega
      refine extraG_canon_ml3 E (by omega) hml_eq3 (6 / 125) ?_ g hsupp
      intro E' hE'_card hE'_ml _ _ h00 h01 h02 h10 g' hg'
      rcases extraG_of_ml3_canon E' hE'_ml h00 h01 h02 h10 with ⟨rest, hpts, hpw, hrest⟩
      have hlen : rest.length = 3 := by
        have := sortedPtsOfSet_length E'; rw [hpts, List.length_append, hE'_card, h7] at this
        simp at this; omega
      rcases List.length_eq_three.mp hlen with ⟨a0, b0, c0, rfl⟩
      have hlt3 : a0 < b0 ∧ b0 < c0 := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hpw
        exact ⟨hpw.1.1, hpw.2.1⟩
      have ha0 : a0 ∈ range6to24 := hrest a0 (by simp)
      have hb0 : b0 ∈ range6to24 := hrest b0 (by simp)
      have hc0 : c0 ∈ range6to24 := hrest c0 (by simp)
      have ha_bd : 6 ≤ a0 ∧ a0 < 25 := range6to24_bd a0 ha0
      have hfilt : (ptsMaxLine ([0, 1, 2, 5] ++ [a0, b0, c0]) == 3) = true := by
        rw [← hpts, ptsMaxLine_sortedPtsOfSet, hE'_ml]; rfl
      have hex_w : ∃ w, validWit 5 tgts_ml3_7 ([0, 1, 2, 5] ++ [a0, b0, c0]) w = true := by
        have hmem_r : ∀ lo len x, lo ≤ x → x < lo + len → x ∈ List.range' lo len := by
          intro lo len x h1 h2; rw [List.mem_range']; exact ⟨x - lo, by omega, by omega⟩
        by_cases hc0' : a0 < 8
        · exact exists_of_checkWit3 wit_ml3_7_c0_ok a0 (hmem_r 6 2 a0 ha_bd.1 hc0') b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt
        by_cases hc1' : a0 < 10
        · exact exists_of_checkWit3 wit_ml3_7_c1_ok a0 (hmem_r 8 2 a0 (by omega) hc1') b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt
        by_cases hc2' : a0 < 12
        · exact exists_of_checkWit3 wit_ml3_7_c2_ok a0 (hmem_r 10 2 a0 (by omega) hc2') b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt
        by_cases hc3' : a0 < 15
        · exact exists_of_checkWit3 wit_ml3_7_c3_ok a0 (hmem_r 12 3 a0 (by omega) hc3') b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt
        · exact exists_of_checkWit3 wit_ml3_7_c4_ok a0 (hmem_r 15 10 a0 (by omega) ha_bd.2) b0 hb0 hlt3.1 c0 hc0 hlt3.2 hfilt
      rcases hex_w with ⟨w, hw⟩
      refine extraG_of_validWit 5 tgts_ml3_7 ([0, 1, 2, 5] ++ [a0, b0, c0])
        (hpts ▸ sortedPtsOfSet_nodup E') (hpts ▸ sortedPtsOfSet_lt E')
        w hw (6 / 125) (fun _ => by norm_num) tgts_ml3_7_bound g' ?_
      rwa [← hpts, setOfPts_sortedPtsOfSet]
    · rw [if_neg hml3]
      have ht := extraG_triv E (by omega) g hsupp
      rw [h7] at ht; norm_num at ht
      exact mu_of_fInt_le 491229 (1 / 28) g ht (by norm_num)
  by_cases h8 : E.card = 8
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]
    have ht := extraG_triv E (by omega) g hsupp; rw [h8] at ht; norm_num at ht
    exact mu_of_fInt_le 492308 (1 / 32) g ht (by norm_num)
  by_cases h9 : E.card = 9
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]
    have ht := extraG_triv E (by omega) g hsupp; rw [h9] at ht; norm_num at ht
    exact mu_of_fInt_le 493151 (1 / 36) g ht (by norm_num)
  by_cases h10 : E.card = 10
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]
    have ht := extraG_triv E (by omega) g hsupp; rw [h10] at ht; norm_num at ht
    exact mu_of_fInt_le 493828 (1 / 40) g ht (by norm_num)
  by_cases h11 : E.card = 11
  · unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]
    have ht := extraG_triv E (by omega) g hsupp; rw [h11] at ht; norm_num at ht
    exact mu_of_fInt_le 494383 (1 / 44) g ht (by norm_num)
  · have h12 : E.card = 12 := by omega
    unfold fIntSet; rw [if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11]
    have ht := extraG_triv E (by omega) g hsupp; rw [h12] at ht; norm_num at ht
    exact mu_of_fInt_le 494846 (1 / 48) g ht (by norm_num)


/-! ### Section 6: Grid5 straight-line engine, bridge to Finset F2, and complete |supp| = 12 proof -/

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
  (rowAnd G.1 (rowRot H.1 dy),
   rowAnd G.2.1 (rowRot H.2.1 dy),
   rowAnd G.2.2.1 (rowRot H.2.2.1 dy),
   rowAnd G.2.2.2.1 (rowRot H.2.2.2.1 dy),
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

private def max5 (c : Counts5) : Nat :=
  max c.1 (max c.2.1 (max c.2.2.1 (max c.2.2.2.1 c.2.2.2.2)))

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def nz5 (c : Counts5) : Nat :=
  pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)

private def cntEq5 (k : Nat) (c : Counts5) : Nat :=
  pop5 (c.1 == k) (c.2.1 == k) (c.2.2.1 == k) (c.2.2.2.1 == k) (c.2.2.2.2 == k)

private def gridMaxLine (G : Grid5) : Nat :=
  max (max5 (dirCounts G 0))
    (max (max5 (dirCounts G 1))
      (max (max5 (dirCounts G 2))
        (max (max5 (dirCounts G 3))
          (max (max5 (dirCounts G 4)) (max5 (dirCounts G 5))))))

private def gridNoTwoEmpty (G : Grid5) : Bool :=
  nz5 (dirCounts G 0) >= 4 && nz5 (dirCounts G 1) >= 4 &&
  nz5 (dirCounts G 2) >= 4 && nz5 (dirCounts G 3) >= 4 &&
  nz5 (dirCounts G 4) >= 4 && nz5 (dirCounts G 5) >= 4

private def gridIs2x3 (G : Grid5) : Bool :=
  let c0 := dirCounts G 0; let c1 := dirCounts G 1; let c2 := dirCounts G 2
  let c3 := dirCounts G 3; let c4 := dirCounts G 4; let c5 := dirCounts G 5
  (cntEq5 3 c0 == 2 || cntEq5 3 c1 == 2 || cntEq5 3 c2 == 2 ||
   cntEq5 3 c3 == 2 || cntEq5 3 c4 == 2 || cntEq5 3 c5 == 2) &&
  (cntEq5 2 c0 == 3 || cntEq5 2 c1 == 3 || cntEq5 2 c2 == 3 ||
   cntEq5 2 c3 == 3 || cntEq5 2 c4 == 3 || cntEq5 2 c5 == 3)

private def gridIs4e4 (G : Grid5) : Bool :=
  let p0 := gridPop (gridShiftAnd G 0 1); let p1 := gridPop (gridShiftAnd G 0 2)
  let p2 := gridPop (gridShiftAnd G 1 0); let p3 := gridPop (gridShiftAnd G 1 1)
  let p4 := gridPop (gridShiftAnd G 1 2); let p5 := gridPop (gridShiftAnd G 1 3)
  let p6 := gridPop (gridShiftAnd G 1 4); let p7 := gridPop (gridShiftAnd G 2 0)
  let p8 := gridPop (gridShiftAnd G 2 1); let p9 := gridPop (gridShiftAnd G 2 2)
  let p10 := gridPop (gridShiftAnd G 2 3); let p11 := gridPop (gridShiftAnd G 2 4)
  let k1 := b2n (p0 == 1) + b2n (p1 == 1) + b2n (p2 == 1) + b2n (p3 == 1) +
            b2n (p4 == 1) + b2n (p5 == 1) + b2n (p6 == 1) + b2n (p7 == 1) +
            b2n (p8 == 1) + b2n (p9 == 1) + b2n (p10 == 1) + b2n (p11 == 1)
  let k2 := b2n (p0 == 2) + b2n (p1 == 2) + b2n (p2 == 2) + b2n (p3 == 2) +
            b2n (p4 == 2) + b2n (p5 == 2) + b2n (p6 == 2) + b2n (p7 == 2) +
            b2n (p8 == 2) + b2n (p9 == 2) + b2n (p10 == 2) + b2n (p11 == 2)
  k1 == 2 && k2 == 4

private def fFastGrid (G : Grid5) : Nat :=
  let s := gridPop G
  if s <= 2 then 444445
  else if s == 3 then
    if gridMaxLine G <= 2 then 444445 else 459017
  else if s == 4 then
    let ml := gridMaxLine G
    if ml <= 2 then 444445 else if ml == 3 then 459017 else 484849
  else if s == 5 then
    let ml := gridMaxLine G
    if ml <= 2 then 444445 else if ml == 3 then 470589 else if ml == 4 then 484849 else 487805
  else if s == 6 then
    let ml := gridMaxLine G
    if ml <= 2 then 454546 else if ml == 3 then 480308 else 487805
  else if s == 7 then
    if gridMaxLine G <= 3 then 488282 else 491229
  else if s == 8 then 492308
  else if s == 9 then 493151
  else if s == 10 then 493828
  else if s == 11 then 494383
  else 494846

private def fIntGrid (G : Grid5) : Nat :=
  let s := gridPop G
  if s <= 2 then 444445
  else if s == 3 then
    if gridMaxLine G <= 2 then 444445 else 459017
  else if s == 4 then
    let ml := gridMaxLine G
    if ml <= 2 then 444445 else if ml == 3 then 459017 else 484849
  else if s == 5 then
    let ml := gridMaxLine G
    if ml <= 2 then 444445
    else if ml == 3 then (if gridIs4e4 G then 468385 else 470589)
    else if ml == 4 then 484849 else 487805
  else if s == 6 then
    let ml := gridMaxLine G
    if ml <= 2 then 454546
    else if gridIs2x3 G then 467290
    else if ml == 3 then 480308 else 487805
  else if s == 7 then
    if gridMaxLine G <= 3 then 488282 else 491229
  else if s == 8 then 492308
  else if s == 9 then 493151
  else if s == 10 then 493828
  else if s == 11 then 494383
  else 494846

private def evalHHalfGrid (G : Grid5) : Nat :=
  fIntGrid (gridShiftAnd G 0 1) + fIntGrid (gridShiftAnd G 0 2) +
  fIntGrid (gridShiftAnd G 1 0) + fIntGrid (gridShiftAnd G 1 1) +
  fIntGrid (gridShiftAnd G 1 2) + fIntGrid (gridShiftAnd G 1 3) +
  fIntGrid (gridShiftAnd G 1 4) + fIntGrid (gridShiftAnd G 2 0) +
  fIntGrid (gridShiftAnd G 2 1) + fIntGrid (gridShiftAnd G 2 2) +
  fIntGrid (gridShiftAnd G 2 3) + fIntGrid (gridShiftAnd G 2 4)

private def checkMaskFast (G : Grid5) (needFilter : Bool) : Bool :=
  let s0 := gridShiftAnd G 0 1; let s1 := gridShiftAnd G 0 2
  let s2 := gridShiftAnd G 1 0; let s3 := gridShiftAnd G 1 1
  let s4 := gridShiftAnd G 1 2; let s5 := gridShiftAnd G 1 3
  let s6 := gridShiftAnd G 1 4; let s7 := gridShiftAnd G 2 0
  let s8 := gridShiftAnd G 2 1; let s9 := gridShiftAnd G 2 2
  let s10 := gridShiftAnd G 2 3; let s11 := gridShiftAnd G 2 4
  let skip := needFilter &&
    (!(gridNonempty s0 && gridNonempty s1 && gridNonempty s2 && gridNonempty s3 &&
       gridNonempty s4 && gridNonempty s5 && gridNonempty s6 && gridNonempty s7 &&
       gridNonempty s8 && gridNonempty s9 && gridNonempty s10 && gridNonempty s11) ||
     !gridNoTwoEmpty G)
  if skip then true
  else
    let hFast := fFastGrid s0 + fFastGrid s1 + fFastGrid s2 + fFastGrid s3 +
                 fFastGrid s4 + fFastGrid s5 + fFastGrid s6 + fFastGrid s7 +
                 fFastGrid s8 + fFastGrid s9 + fFastGrid s10 + fFastGrid s11
    if hFast <= 5728902 then true
    else
      let hFull := fIntGrid s0 + fIntGrid s1 + fIntGrid s2 + fIntGrid s3 +
                   fIntGrid s4 + fIntGrid s5 + fIntGrid s6 + fIntGrid s7 +
                   fIntGrid s8 + fIntGrid s9 + fIntGrid s10 + fIntGrid s11
      hFull <= 5728902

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
private def rowRef2 (r : Row5) : Row5 := (r.2.2.1, r.2.1, r.1, r.2.2.2.2, r.2.2.2.1)

private def gridRef3 (G : Grid5) : Grid5 :=
  (rowRef3 G.1, rowRef3 G.2.1, rowRef3 G.2.2.1, rowRef3 G.2.2.2.1, rowRef3 G.2.2.2.2)

private def gridRef2 (G : Grid5) : Grid5 :=
  (rowRef2 G.1, rowRef2 G.2.1, rowRef2 G.2.2.1, rowRef2 G.2.2.2.1, rowRef2 G.2.2.2.2)

private def rowCmp (a b : Row5) : Ordering :=
  compare a.1 b.1 |>.then (compare a.2.1 b.2.1) |>.then (compare a.2.2.1 b.2.2.1)
    |>.then (compare a.2.2.2.1 b.2.2.2.1) |>.then (compare a.2.2.2.2 b.2.2.2.2)

private def gridLe (A B : Grid5) : Bool :=
  (rowCmp A.1 B.1 |>.then (rowCmp A.2.1 B.2.1) |>.then (rowCmp A.2.2.1 B.2.2.1)
    |>.then (rowCmp A.2.2.2.1 B.2.2.2.1) |>.then (rowCmp A.2.2.2.2 B.2.2.2.2)) != Ordering.gt

private def rowEmpty : Row5 := (false, false, false, false, false)
private def rowFull : Row5 := (true, true, true, true, true)
private def row0123 : Row5 := (true, true, true, true, false)
private def row012 : Row5 := (true, true, true, false, false)
private def row0 : Row5 := (true, false, false, false, false)
private def row01 : Row5 := (true, true, false, false, false)

private def base1a : Grid5 := (rowFull, rowFull, rowEmpty, rowEmpty, rowEmpty)
private def base1b : Grid5 := (rowFull, row0123, rowEmpty, rowEmpty, rowEmpty)
private def base1c : Grid5 := (rowFull, row012, rowEmpty, rowEmpty, rowEmpty)
private def base2 : Grid5 := (row0123, row0123, rowEmpty, rowEmpty, rowEmpty)

private def check1a : Bool :=
  allRangeAux (fun a =>
    allRangeAux (fun b => checkMaskFast (gridSet (gridSet base1a a) b) true) (a + 1) (24 - a)) 10 15

private def check1b (aLo aLen : Nat) : Bool :=
  allRangeAux (fun a =>
    let G1 := gridSet base1b a
    allRangeAux (fun b =>
      let G2 := gridSet G1 b
      allRangeAux (fun c =>
        let G := gridSet G2 c
        if gridLe G (gridRef3 G) then checkMaskFast G true else true) (b + 1) (24 - b)) (a + 1) (24 - a)) aLo aLen

private def check1bB (a bLo bLen : Nat) : Bool :=
  let G1 := gridSet base1b a
  allRangeAux (fun b =>
    let G2 := gridSet G1 b
    allRangeAux (fun c =>
      let G := gridSet G2 c
      if gridLe G (gridRef3 G) then checkMaskFast G true else true) (b + 1) (24 - b)) bLo bLen

private def check1c (aLo aLen : Nat) : Bool :=
  allRangeAux (fun a =>
    let G1 := gridSet base1c a
    allRangeAux (fun b =>
      let G2 := gridSet G1 b
      allRangeAux (fun c =>
        let G3 := gridSet G2 c
        allRangeAux (fun d =>
          let G := gridSet G3 d
          if rowPop G.2.2.1 <= 3 && rowPop G.2.2.2.1 <= 3 && rowPop G.2.2.2.2 <= 3 &&
             gridLe G (gridRef2 G) then checkMaskFast G false else true)
          (c + 1) (24 - c)) (b + 1) (24 - b)) (a + 1) (24 - a)) aLo aLen

private def check1cB (a bLo bLen : Nat) : Bool :=
  let G1 := gridSet base1c a
  allRangeAux (fun b =>
    let G2 := gridSet G1 b
    allRangeAux (fun c =>
      let G3 := gridSet G2 c
      allRangeAux (fun d =>
        let G := gridSet G3 d
        if rowPop G.2.2.1 <= 3 && rowPop G.2.2.2.1 <= 3 && rowPop G.2.2.2.2 <= 3 &&
           gridLe G (gridRef2 G) then checkMaskFast G false else true)
        (c + 1) (24 - c)) (b + 1) (24 - b)) bLo bLen

private def pairs5Rows : List Row5 :=
  [(true, true, false, false, false), (true, false, true, false, false),
   (true, false, false, true, false), (true, false, false, false, true),
   (false, true, true, false, false), (false, true, false, true, false),
   (false, true, false, false, true), (false, false, true, true, false),
   (false, false, true, false, true), (false, false, false, true, true)]

private def check1d : Bool :=
  pairs5Rows.all fun r3 =>
    pairs5Rows.all fun r4 =>
      checkMaskFast (rowFull, row0, row01, r3, r4) false

private def check2 (aLo aLen : Nat) : Bool :=
  allRangeAux (fun a =>
    let G1 := gridSet base2 a
    allRangeAux (fun b =>
      let G2 := gridSet G1 b
      allRangeAux (fun c =>
        let G3 := gridSet G2 c
        allRangeAux (fun d =>
          let G := gridSet G3 d
          if rowPop G.2.2.2.2 <= rowPop G.2.2.1 && gridLe G (gridRef3 G) then checkMaskFast G true else true)
          (c + 1) (24 - c)) (b + 1) (24 - b)) (a + 1) (24 - a)) aLo aLen

private def check2B (a bLo bLen : Nat) : Bool :=
  let G1 := gridSet base2 a
  allRangeAux (fun b =>
    let G2 := gridSet G1 b
    allRangeAux (fun c =>
      let G3 := gridSet G2 c
      allRangeAux (fun d =>
        let G := gridSet G3 d
        if rowPop G.2.2.2.2 <= rowPop G.2.2.1 && gridLe G (gridRef3 G) then checkMaskFast G true else true)
        (c + 1) (24 - c)) (b + 1) (24 - b)) bLo bLen

private theorem ok_1a : check1a = true := by decide
private theorem ok_1b_10_0 : check1bB 10 11 4 = true := by decide
private theorem ok_1b_10_1 : check1bB 10 15 10 = true := by decide
private theorem ok_1b_11 : check1b 11 1 = true := by decide
private theorem ok_1b_12 : check1b 12 1 = true := by decide
private theorem ok_1b_13 : check1b 13 2 = true := by decide
private theorem ok_1b_15 : check1b 15 10 = true := by decide
private theorem ok_1c_10_0 : check1cB 10 11 2 = true := by decide
private theorem ok_1c_10_1 : check1cB 10 13 3 = true := by decide
private theorem ok_1c_10_2 : check1cB 10 16 3 = true := by decide
private theorem ok_1c_10_3 : check1cB 10 19 6 = true := by decide
private theorem ok_1c_11_0 : check1cB 11 12 3 = true := by decide
private theorem ok_1c_11_1 : check1cB 11 15 3 = true := by decide
private theorem ok_1c_11_2 : check1cB 11 18 7 = true := by decide
private theorem ok_1c_12_0a : check1cB 12 13 2 = true := by decide
private theorem ok_1c_12_0b : check1cB 12 15 1 = true := by decide
private theorem ok_1c_12_1 : check1cB 12 16 3 = true := by decide
private theorem ok_1c_12_2 : check1cB 12 19 6 = true := by decide
private theorem ok_1c_13 : check1c 13 1 = true := by decide
private theorem ok_1c_14_0 : check1cB 14 15 2 = true := by decide
private theorem ok_1c_14_1 : check1cB 14 17 8 = true := by decide
private theorem ok_1c_15 : check1c 15 2 = true := by decide
private theorem ok_1c_17 : check1c 17 8 = true := by decide
private theorem ok_1d : check1d = true := by decide
private theorem ok_2_10_0 : check2B 10 11 3 = true := by decide
private theorem ok_2_10_1 : check2B 10 14 11 = true := by decide
private theorem ok_2_11_0 : check2B 11 12 4 = true := by decide
private theorem ok_2_11_1 : check2B 11 16 9 = true := by decide
private theorem ok_2_12_0a : check2B 12 13 2 = true := by decide
private theorem ok_2_12_0b : check2B 12 15 2 = true := by decide
private theorem ok_2_12_1a : check2B 12 17 3 = true := by decide
private theorem ok_2_12_1b : check2B 12 20 5 = true := by decide
private theorem ok_2_13 : check2 13 1 = true := by decide
private theorem ok_2_14 : check2 14 2 = true := by decide
private theorem ok_2_16 : check2 16 9 = true := by decide

/-! ### Section 6b: Grid5 <-> Finset F2 bridge, Case 0 analytic proof, Cases 1-2 dispatch, and |supp| = 12 theorem -/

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

private lemma or6_swap34 {p0 p1 p2 p3 p4 p5 : Prop} :
    (((((p0 ∨ p1) ∨ p2) ∨ p4) ∨ p3) ∨ p5) ↔ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) := by
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h

private lemma gridIs2x3_ofSet (S : Finset F2) (h6 : S.card = 6) :
    gridIs2x3 (gridOfSet S) = true ↔ is2x3F S := by
  have hc0 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 0) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 0 r = k).card :=
    fun k => by rw [dirCounts_0_ofSet, cntEq5_lineCount]
  have hc1 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 1) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 0 1 r = k).card :=
    fun k => by rw [dirCounts_1_ofSet, cntEq5_lineCount]
  have hc2 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 2) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 1 r = k).card :=
    fun k => by rw [dirCounts_2_ofSet, cntEq5_lineCount]
  have hc3 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 3) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 3 r = k).card :=
    fun k => by rw [dirCounts_3_ofSet, cntEq5_perm_3, cntEq5_lineCount]
  have hc4 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 4) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 2 r = k).card :=
    fun k => by rw [dirCounts_4_ofSet, cntEq5_perm_2, cntEq5_lineCount]
  have hc5 : ∀ k, cntEq5 k (dirCounts (gridOfSet S) 5) = (Finset.univ.filter fun r : ZMod 5 => lineCount S 1 4 r = k).card :=
    fun k => by rw [dirCounts_5_ofSet, cntEq5_perm_4, cntEq5_lineCount]
  unfold gridIs2x3 is2x3F dirListF2
  dsimp only
  rw [hc0 3, hc1 3, hc2 3, hc3 3, hc4 3, hc5 3, hc0 2, hc1 2, hc2 2, hc3 2, hc4 2, hc5 2]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, h6, true_and,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [or6_swap34, or6_swap34]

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

private lemma sum_HposF2 (f : F2 → Nat) :
    ∑ u ∈ HposF2, f u =
      f (pair 0 1) + f (pair 0 2) + f (pair 1 0) + f (pair 1 1) +
      f (pair 1 2) + f (pair 1 3) + f (pair 1 4) + f (pair 2 0) +
      f (pair 2 1) + f (pair 2 2) + f (pair 2 3) + f (pair 2 4) := by
  have hnd : (halfShiftsNat.map f2OfNat).Nodup := by decide
  unfold HposF2
  rw [List.sum_toFinset _ hnd]
  unfold halfShiftsNat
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
  rw [h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  omega

private lemma gridIs4e4_ofSet (S : Finset F2) (h5 : S.card = 5) (hml3 : maxLineF S = 3) :
    gridIs4e4 (gridOfSet S) = true ↔ is4e4F S := by
  have hcnt : ∀ k : Nat,
      2 * (∑ u ∈ HposF2, b2n ((shiftSet S u).card == k)) =
        ((Finset.univ.erase (0 : F2)).filter fun h => (shiftSet S h).card = k).card := by
    intro k
    have hpos : ∑ u ∈ HposF2, b2n ((shiftSet S u).card == k) =
        (HposF2.filter fun h => (shiftSet S h).card = k).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold b2n
      by_cases h : (shiftSet S u).card = k <;> simp [h]
    have hneg : (HnegF2.filter fun h => (shiftSet S h).card = k).card =
        (HposF2.filter fun h => (shiftSet S h).card = k).card := by
      refine Finset.card_bij (fun h _ => -h) (fun h hh => ?_)
        (fun h1 _ h2 _ heq => neg_injective heq) (fun h hh => ⟨-h, ?_, neg_neg h⟩)
      · simp only [HnegF2, Finset.mem_filter, Finset.mem_image] at hh ⊢
        rcases hh.1 with ⟨u, hu, rfl⟩
        exact ⟨by simpa using hu, by rw [neg_neg, ← card_shiftSet_neg]; exact hh.2⟩
      · simp only [HnegF2, Finset.mem_filter, Finset.mem_image] at hh ⊢
        exact ⟨⟨h, hh.1, rfl⟩, by rw [card_shiftSet_neg]; exact hh.2⟩
    rw [← HposF2_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter HposF2_disj), hneg, hpos]
    omega
  unfold gridIs4e4 is4e4F
  rw [gridShiftAnd_ofSet S 0 1 (by decide) (by decide), gridShiftAnd_ofSet S 0 2 (by decide) (by decide),
    gridShiftAnd_ofSet S 1 0 (by decide) (by decide), gridShiftAnd_ofSet S 1 1 (by decide) (by decide),
    gridShiftAnd_ofSet S 1 2 (by decide) (by decide), gridShiftAnd_ofSet S 1 3 (by decide) (by decide),
    gridShiftAnd_ofSet S 1 4 (by decide) (by decide), gridShiftAnd_ofSet S 2 0 (by decide) (by decide),
    gridShiftAnd_ofSet S 2 1 (by decide) (by decide), gridShiftAnd_ofSet S 2 2 (by decide) (by decide),
    gridShiftAnd_ofSet S 2 3 (by decide) (by decide), gridShiftAnd_ofSet S 2 4 (by decide) (by decide)]
  simp only [gridPop_ofSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h1 := hcnt 1
  have h2 := hcnt 2
  rw [sum_HposF2] at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq, h5, hml3, true_and]
  omega

private lemma fIntGrid_ofSet (E : Finset F2) : fIntGrid (gridOfSet E) = fIntSet E := by
  unfold fIntGrid fIntSet
  simp only [gridPop_ofSet, gridMaxLine_ofSet]
  by_cases h2 : E.card ≤ 2
  · simp [h2]
  by_cases h3 : E.card = 3
  · simp [h2, h3]
  by_cases h4 : E.card = 4
  · simp [h2, h3, h4, beq_iff_eq]
  by_cases h5 : E.card = 5
  · simp only [h2, h3, h4, h5, ↓reduceIte, beq_self_eq_true, beq_iff_eq]
    by_cases hml2 : maxLineF E ≤ 2
    · simp [hml2]
    by_cases hml3 : maxLineF E = 3
    · simp only [hml2, hml3, ↓reduceIte, gridIs4e4_ofSet E h5 hml3]
    · simp [hml2, hml3]
  by_cases h6 : E.card = 6
  · simp only [h2, h3, h4, h5, h6, ↓reduceIte, beq_self_eq_true, beq_iff_eq]
    by_cases hml2 : maxLineF E ≤ 2
    · simp [hml2]
    · simp only [hml2, ↓reduceIte, gridIs2x3_ofSet E h6]
      by_cases h2x3 : is2x3F E <;> simp [h2x3]
  · simp [h2, h3, h4, h5, h6]

private lemma fIntGrid_le_fFastGrid (G : Grid5) : fIntGrid G ≤ fFastGrid G := by
  unfold fIntGrid fFastGrid
  dsimp only
  generalize gridPop G = s
  generalize gridMaxLine G = ml
  generalize gridIs4e4 G = b4
  generalize gridIs2x3 G = b2
  by_cases h2 : s ≤ 2; · simp [h2]
  by_cases h3 : s = 3; · simp [h2, h3]
  by_cases h4 : s = 4; · simp [h2, h3, h4]
  by_cases h5 : s = 5
  · simp only [h2, h3, h4, h5, ↓reduceIte, beq_self_eq_true]
    by_cases hm2 : ml ≤ 2; · simp [hm2]
    by_cases hm3 : ml = 3; · cases b4 <;> simp [hm2, hm3]
    · simp [hm2, hm3]
  by_cases h6 : s = 6
  · simp only [h2, h3, h4, h5, h6, ↓reduceIte, beq_self_eq_true]
    by_cases hm2 : ml ≤ 2; · simp [hm2]
    by_cases hm3 : ml = 3; · cases b2 <;> simp [hm2, hm3]
    · cases b2 <;> simp [hm2, hm3]
  · simp [h2, h3, h4, h5, h6]

private lemma checkMaskFast_spec (G : Grid5) (needFilter : Bool)
    (hok : checkMaskFast G needFilter = true)
    (hfilt : needFilter = true →
      gridNonempty (gridShiftAnd G 0 1) = true ∧ gridNonempty (gridShiftAnd G 0 2) = true ∧
      gridNonempty (gridShiftAnd G 1 0) = true ∧ gridNonempty (gridShiftAnd G 1 1) = true ∧
      gridNonempty (gridShiftAnd G 1 2) = true ∧ gridNonempty (gridShiftAnd G 1 3) = true ∧
      gridNonempty (gridShiftAnd G 1 4) = true ∧ gridNonempty (gridShiftAnd G 2 0) = true ∧
      gridNonempty (gridShiftAnd G 2 1) = true ∧ gridNonempty (gridShiftAnd G 2 2) = true ∧
      gridNonempty (gridShiftAnd G 2 3) = true ∧ gridNonempty (gridShiftAnd G 2 4) = true ∧
      gridNoTwoEmpty G = true) :
    evalHHalfGrid G ≤ 5728902 := by
  unfold checkMaskFast at hok
  dsimp only at hok
  have hskip : (needFilter &&
      (!(gridNonempty (gridShiftAnd G 0 1) && gridNonempty (gridShiftAnd G 0 2) &&
         gridNonempty (gridShiftAnd G 1 0) && gridNonempty (gridShiftAnd G 1 1) &&
         gridNonempty (gridShiftAnd G 1 2) && gridNonempty (gridShiftAnd G 1 3) &&
         gridNonempty (gridShiftAnd G 1 4) && gridNonempty (gridShiftAnd G 2 0) &&
         gridNonempty (gridShiftAnd G 2 1) && gridNonempty (gridShiftAnd G 2 2) &&
         gridNonempty (gridShiftAnd G 2 3) && gridNonempty (gridShiftAnd G 2 4)) ||
       !gridNoTwoEmpty G)) = false := by
    cases needFilter
    · rfl
    · rcases hfilt rfl with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hno2⟩
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hno2]
  rw [hskip] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  split_ifs at hok with hfast
  · unfold evalHHalfGrid
    have h0 := fIntGrid_le_fFastGrid (gridShiftAnd G 0 1)
    have h1 := fIntGrid_le_fFastGrid (gridShiftAnd G 0 2)
    have h2 := fIntGrid_le_fFastGrid (gridShiftAnd G 1 0)
    have h3 := fIntGrid_le_fFastGrid (gridShiftAnd G 1 1)
    have h4 := fIntGrid_le_fFastGrid (gridShiftAnd G 1 2)
    have h5 := fIntGrid_le_fFastGrid (gridShiftAnd G 1 3)
    have h6 := fIntGrid_le_fFastGrid (gridShiftAnd G 1 4)
    have h7 := fIntGrid_le_fFastGrid (gridShiftAnd G 2 0)
    have h8 := fIntGrid_le_fFastGrid (gridShiftAnd G 2 1)
    have h9 := fIntGrid_le_fFastGrid (gridShiftAnd G 2 2)
    have h10 := fIntGrid_le_fFastGrid (gridShiftAnd G 2 3)
    have h11 := fIntGrid_le_fFastGrid (gridShiftAnd G 2 4)
    omega
  · unfold evalHHalfGrid
    exact decide_eq_true_eq.mp hok

private lemma fIntSet_shiftSet_neg (S : Finset F2) (u : F2) :
    fIntSet (shiftSet S (-u)) = fIntSet (shiftSet S u) := by
  have heq : shiftSet S (-u) = affImage 1 0 0 1 (u 0) (u 1) (shiftSet S u) := by
    ext y
    simp only [shiftSet, affImage, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro ⟨hy1, hy2⟩
      refine ⟨y + -u, ⟨hy2, by simpa using hy1⟩, ?_⟩
      funext i; fin_cases i
      · change 1 * (y + -u) 0 + 0 * (y + -u) 1 + u 0 = y 0; simp
      · change 0 * (y + -u) 0 + 1 * (y + -u) 1 + u 1 = y 1; simp
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have haff : affMap 1 0 0 1 (u 0) (u 1) x = x + u := by
        funext i; fin_cases i
        · change 1 * x 0 + 0 * x 1 + u 0 = x 0 + u 0; ring
        · change 0 * x 0 + 1 * x 1 + u 1 = x 1 + u 1; ring
      rw [haff]
      exact ⟨hx2, by simpa using hx1⟩
  rw [heq]
  exact fIntSet_affImage 1 0 0 1 (u 0) (u 1) (by decide) (shiftSet S u)

private lemma evalHHalfGrid_ofSet (S : Finset F2) :
    2 * evalHHalfGrid (gridOfSet S) = ∑ u ∈ Finset.univ.erase (0 : F2), fIntSet (shiftSet S u) := by
  have hpos : evalHHalfGrid (gridOfSet S) = ∑ u ∈ HposF2, fIntSet (shiftSet S u) := by
    rw [sum_HposF2]
    unfold evalHHalfGrid
    rw [gridShiftAnd_ofSet S 0 1 (by decide) (by decide), gridShiftAnd_ofSet S 0 2 (by decide) (by decide),
      gridShiftAnd_ofSet S 1 0 (by decide) (by decide), gridShiftAnd_ofSet S 1 1 (by decide) (by decide),
      gridShiftAnd_ofSet S 1 2 (by decide) (by decide), gridShiftAnd_ofSet S 1 3 (by decide) (by decide),
      gridShiftAnd_ofSet S 1 4 (by decide) (by decide), gridShiftAnd_ofSet S 2 0 (by decide) (by decide),
      gridShiftAnd_ofSet S 2 1 (by decide) (by decide), gridShiftAnd_ofSet S 2 2 (by decide) (by decide),
      gridShiftAnd_ofSet S 2 3 (by decide) (by decide), gridShiftAnd_ofSet S 2 4 (by decide) (by decide)]
    simp only [fIntGrid_ofSet, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hneg : ∑ u ∈ HnegF2, fIntSet (shiftSet S u) = ∑ u ∈ HposF2, fIntSet (shiftSet S u) := by
    refine Finset.sum_bij (fun u _ => -u) (fun u hu => ?_) (fun _ _ _ _ h => neg_injective h)
      (fun u hu => ⟨-u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, neg_neg u⟩)
      (fun u _ => (fIntSet_shiftSet_neg S u).symm)
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    simpa using hv
  rw [← HposF2_union, Finset.sum_union HposF2_disj, hneg, hpos]
  omega

private lemma fIntSet_pos (E : Finset F2) : 0 < fIntSet E := by
  unfold fIntSet
  dsimp only
  by_cases h2 : E.card ≤ 2; · simp [h2]
  by_cases h3 : E.card = 3; · simp [h2, h3]; split_ifs <;> omega
  by_cases h4 : E.card = 4; · simp [h2, h3, h4]; split_ifs <;> omega
  by_cases h5 : E.card = 5; · simp [h2, h3, h4, h5]; split_ifs <;> omega
  by_cases h6 : E.card = 6; · simp [h2, h3, h4, h5, h6]; split_ifs <;> omega
  by_cases h7 : E.card = 7; · simp [h2, h3, h4, h5, h6, h7]; split_ifs <;> omega
  by_cases h8 : E.card = 8; · simp [h2, h3, h4, h5, h6, h7, h8]
  by_cases h9 : E.card = 9; · simp [h2, h3, h4, h5, h6, h7, h8, h9]
  by_cases h10 : E.card = 10; · simp [h2, h3, h4, h5, h6, h7, h8, h9, h10]
  by_cases h11 : E.card = 11; · simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private lemma purity_of_sum_fIntSet_le (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 12)
    (hsum : ∑ u ∈ Finset.univ.erase (0 : F2),
      fIntSet (shiftSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) u) ≤ 11457804) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  let w : F2 → ℝ := fun u => (fIntSet (shiftSet S u) : ℝ) / 1000000
  refine purity_ge_harmonic_12 ψ hψ h12 w ?_ ?_ ?_
  · intro u _
    dsimp only [w]
    have hp : (0 : ℝ) < (fIntSet (shiftSet S u) : ℝ) := by exact_mod_cast fIntSet_pos _
    positivity
  · intro u _
    have hcard_u : (shiftSet S u).card ≤ 12 :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) h12
    have hsupp_u : ∀ x : F2, x ∉ shiftSet S u → gShift ψ u x = 0 := by
      intro x hx
      unfold gShift
      simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_not] at hx
      by_cases h0 : ψ x = 0
      · simp [h0]
      · simp [hx h0]
    have hb := mu_bound_of_set (shiftSet S u) hcard_u (gShift ψ u) hsupp_u
    rwa [Aval_gShift] at hb
  · have hcast : (∑ u ∈ Finset.univ.erase (0 : F2), (fIntSet (shiftSet S u) : ℝ)) ≤
        (11457804 : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum
    have hdiv : (∑ u ∈ Finset.univ.erase (0 : F2), w u) =
        (∑ u ∈ Finset.univ.erase (0 : F2), (fIntSet (shiftSet S u) : ℝ)) / 1000000 := by
      dsimp only [w]; rw [Finset.sum_div]
    rw [hdiv]; linarith

private lemma purity_of_evalHHalfGrid_le (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 12)
    (hH : evalHHalfGrid (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) ≤ 5728902) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  refine purity_of_sum_fIntSet_le ψ hψ h12 ?_
  rw [← evalHHalfGrid_ofSet]
  omega

/-! ### Grid5 set/reflection/ordering lemmas and allRangeAux extraction -/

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

private lemma mem_affImage_ref2 (S : Finset F2) (x : F2) :
    x ∈ affImage 1 0 0 4 0 2 S ↔ pair (x 0) (4 * x 1 + 2) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = x 0 := by
      have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
    have h1 : y 1 = 4 * x 1 + 2 := by
      have := congrFun heq 1; change 0 * y 0 + 4 * y 1 + 2 = x 1 at this
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h10 : (10 : ZMod 5) = 0 := by decide
      linear_combination 4 * this - y 1 * h16 - h10
    rwa [← h0, ← h1, pair_eta]
  · intro hm
    refine ⟨pair (x 0) (4 * x 1 + 2), hm, ?_⟩
    funext k; fin_cases k
    · change 1 * x 0 + 0 * (4 * x 1 + 2) + 0 = x 0; ring
    · change 0 * x 0 + 4 * (4 * x 1 + 2) + 2 = x 1
      have h16 : (16 : ZMod 5) = 1 := by decide
      have h10 : (10 : ZMod 5) = 0 := by decide
      linear_combination x 1 * h16 + h10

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

private lemma gridRef2_ofSet (S : Finset F2) :
    gridRef2 (gridOfSet S) = gridOfSet (affImage 1 0 0 4 0 2 S) := by
  have hmem : ∀ i y : ZMod 5,
      decide (pair i y ∈ affImage 1 0 0 4 0 2 S) = decide (pair i (4 * y + 2) ∈ S) := fun i y => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simpa [pair] using mem_affImage_ref2 S (pair i y)
  have h0 : (4 : ZMod 5) * 0 + 2 = 2 := by decide
  have h1 : (4 : ZMod 5) * 1 + 2 = 1 := by decide
  have h2 : (4 : ZMod 5) * 2 + 2 = 0 := by decide
  have h3 : (4 : ZMod 5) * 3 + 2 = 4 := by decide
  have h4 : (4 : ZMod 5) * 4 + 2 = 3 := by decide
  simp only [gridRef2, rowRef2, gridOfSet, rowOfSet, hmem, h0, h1, h2, h3, h4]

private lemma gridRef3_invol (G : Grid5) : gridRef3 (gridRef3 G) = G := by
  rcases G with ⟨⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩, ⟨_,_,_,_,_⟩⟩; rfl

private lemma gridRef2_invol (G : Grid5) : gridRef2 (gridRef2 G) = G := by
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
private lemma zmod5_row2_uniq : ∀ r : Row5, rowPop r = 2 → r.1 = true → r.2.1 = true → r = row01 := by decide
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

private lemma allRangeAux_elim {f : Nat → Bool} {i rem : Nat}
    (h : allRangeAux f i rem = true) (k : Nat) (hlo : i ≤ k) (hhi : k < i + rem) :
    f k = true := by
  have h1 := (allRangeAux_eq_true f i rem).mp h (k - i) (by omega)
  rwa [Nat.add_sub_cancel' hlo] at h1

/-! ### Case 0: Analytic linear bound when maxLine <= 4 and no two parallel 4-lines -/

private lemma fIntSet_linear_ml3 (E : Finset F2) (hpos : 1 ≤ E.card) (h12 : E.card ≤ 12)
    (hml : maxLineF E ≤ 3) :
    fIntSet E ≤ 437140 + 7306 * E.card := by
  unfold fIntSet; dsimp only
  by_cases h2 : E.card ≤ 2; · simp [h2]; omega
  by_cases h3 : E.card = 3; · simp [h2, h3]; split_ifs <;> omega
  by_cases h4 : E.card = 4; · simp [h2, h3, h4]; split_ifs <;> omega
  by_cases h5 : E.card = 5; · simp [h2, h3, h4, h5]; split_ifs <;> omega
  by_cases h6 : E.card = 6; · simp [h2, h3, h4, h5, h6]; split_ifs <;> omega
  by_cases h7 : E.card = 7; · simp [h7, hml]
  by_cases h8 : E.card = 8; · simp [h8]
  by_cases h9 : E.card = 9; · simp [h9]
  by_cases h10 : E.card = 10; · simp [h10]
  by_cases h11 : E.card = 11; · simp [h11]
  · have h12' : E.card = 12 := by omega
    simp [h12']

private lemma maxLine_shift_le_three_of_case0 (S : Finset F2) (hml4 : maxLineF S ≤ 4)
    (hnoPar4 : ∀ d ∈ dirListF2, (Finset.univ.filter fun r : ZMod 5 => lineCount S d.1 d.2 r = 4).card ≤ 1)
    (u : F2) (hu : u ≠ 0) :
    maxLineF (shiftSet S u) ≤ 3 := by
  rw [maxLineF_le_iff]
  intro d hd r
  by_contra hgt
  have hge4 : 4 ≤ lineCount (shiftSet S u) d.1 d.2 r := by omega
  let L := (shiftSet S u).filter fun x => d.1 * x 0 + d.2 * x 1 = r
  have hL4 : 4 ≤ L.card := hge4
  have hL_sub : L ⊆ S.filter fun x => d.1 * x 0 + d.2 * x 1 = r := by
    intro x hx
    simp only [L, shiftSet, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  have hSr_le4 : lineCount S d.1 d.2 r ≤ 4 :=
    le_trans (((maxLineF_le_iff S (maxLineF S)).mp (le_refl _)) d hd r) hml4
  have hSr_eq4 : lineCount S d.1 d.2 r = 4 := by
    have := Finset.card_le_card hL_sub; unfold lineCount at *; omega
  by_cases hdu : d.1 * u 0 + d.2 * u 1 = 0
  · have hL_eq_Sr : L = S.filter fun x => d.1 * x 0 + d.2 * x 1 = r :=
      Finset.eq_of_subset_of_card_le hL_sub (by unfold lineCount at hSr_eq4; omega)
    have hclosed : ∀ x ∈ S.filter (fun x => d.1 * x 0 + d.2 * x 1 = r),
        x + u ∈ S.filter (fun x => d.1 * x 0 + d.2 * x 1 = r) := by
      intro x hx
      have hxL : x ∈ L := hL_eq_Sr.symm ▸ hx
      simp only [L, shiftSet, Finset.mem_filter] at hxL
      refine Finset.mem_filter.mpr ⟨hxL.1.2, ?_⟩
      simp only [Pi.add_apply]
      linear_combination hxL.2 + hdu
    rcases Finset.card_pos.mp (by unfold lineCount at hSr_eq4; omega :
        0 < (S.filter fun x => d.1 * x 0 + d.2 * x 1 = r).card) with ⟨x0, hx0⟩
    have hiter : ∀ n : Nat, x0 + (n : ZMod 5) • u ∈ S.filter fun x => d.1 * x 0 + d.2 * x 1 = r := by
      intro n
      induction n with
      | zero => simpa using hx0
      | succ n ih =>
        have hstep := hclosed _ ih
        have hrew : x0 + (n : ZMod 5) • u + u = x0 + ((n + 1 : Nat) : ZMod 5) • u := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        rwa [hrew] at hstep
    have hsub5 : (Finset.univ.image fun t : ZMod 5 => x0 + t • u) ⊆
        S.filter fun x => d.1 * x 0 + d.2 * x 1 = r := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      have := hiter t.val
      rwa [ZMod.natCast_zmod_val] at this
    have hinj : Function.Injective (fun t : ZMod 5 => x0 + t • u) := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      intro t1 t2 h
      have hsub0 : (t1 - t2) • u = 0 := by
        have h1 : t1 • u = t2 • u := add_left_cancel h
        funext i; have := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        linear_combination this
      have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hc; push Not at hc; apply hu; funext i; fin_cases i <;> [exact hc.1; exact hc.2]
      rcases hu_nz with hu0 | hu1
      · have := congrFun hsub0 0; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hu0)
      · have := congrFun hsub0 1; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hu1)
    have hc5 : (Finset.univ.image fun t : ZMod 5 => x0 + t • u).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]; decide
    have hle := Finset.card_le_card hsub5
    unfold lineCount at hSr_eq4
    omega
  · let r2 := r + (d.1 * u 0 + d.2 * u 1)
    have hr_ne : r ≠ r2 := by
      intro heq; apply hdu; dsimp only [r2] at heq; linear_combination -heq
    have hL2_sub : L.image (· + u) ⊆ S.filter fun x => d.1 * x 0 + d.2 * x 1 = r2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [L, shiftSet, Finset.mem_filter] at hx
      refine Finset.mem_filter.mpr ⟨hx.1.2, ?_⟩
      simp only [Pi.add_apply]; dsimp only [r2]; linear_combination hx.2
    have hSr2_le4 : lineCount S d.1 d.2 r2 ≤ 4 :=
      le_trans (((maxLineF_le_iff S (maxLineF S)).mp (le_refl _)) d hd r2) hml4
    have hSr2_ge4 : 4 ≤ lineCount S d.1 d.2 r2 := by
      have hcard_im : (L.image (· + u)).card = L.card :=
        Finset.card_image_of_injective L (add_left_injective u)
      have := Finset.card_le_card hL2_sub
      unfold lineCount; omega
    have hSr2_eq4 : lineCount S d.1 d.2 r2 = 4 := by omega
    have hpair_sub : ({r, r2} : Finset (ZMod 5)) ⊆
        Finset.univ.filter fun t : ZMod 5 => lineCount S d.1 d.2 t = 4 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr_eq4⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSr2_eq4⟩
    have hc2 : ({r, r2} : Finset (ZMod 5)).card = 2 := Finset.card_pair hr_ne
    have hle1 := hnoPar4 d hd
    have hge2 := Finset.card_le_card hpair_sub
    omega

private lemma sum_shiftSet_card (S : Finset F2) :
    ∑ u ∈ Finset.univ.erase (0 : F2), (shiftSet S u).card = S.card * (S.card - 1) := by
  have h1 : ∑ u ∈ Finset.univ.erase (0 : F2), (shiftSet S u).card =
      ∑ x ∈ S, (S.erase x).card := by
    have hrew : ∀ u : F2, (shiftSet S u).card = ∑ x ∈ S, if x + u ∈ S then 1 else 0 := fun u => by
      unfold shiftSet; rw [Finset.card_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun u _ => x + u) (fun u hu => ?_) (fun _ _ _ _ h => add_left_cancel h)
      (fun y hy => ⟨y - x, ?_, add_sub_cancel x y⟩)
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      exact ⟨fun h => hu.1 (by have := add_left_cancel (h.trans (add_zero x).symm); exact this), hu.2⟩
    · simp only [Finset.mem_erase] at hy
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, add_sub_cancel]
      exact ⟨sub_ne_zero.mpr hy.1, hy.2⟩
  rw [h1]
  have hconst : ∀ x ∈ S, (S.erase x).card = S.card - 1 := fun x hx => Finset.card_erase_of_mem hx
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private lemma purity_of_card_12_case0 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4)
    (hnoPar4 : ∀ d ∈ dirListF2,
      (Finset.univ.filter fun r : ZMod 5 =>
        lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 4).card ≤ 1) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S : Finset F2 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  refine purity_of_sum_fIntSet_le ψ hψ (by omega) ?_
  have hle_each : ∀ u ∈ Finset.univ.erase (0 : F2),
      fIntSet (shiftSet S u) ≤ 437140 + 7306 * (shiftSet S u).card := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rcases hDiff u hu0 with ⟨x, hx1, hx2⟩
    have hpos : 1 ≤ (shiftSet S u).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩⟩
    have hle12 : (shiftSet S u).card ≤ 12 :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq h12)
    have hml3 := maxLine_shift_le_three_of_case0 S hml4 hnoPar4 u hu0
    exact fIntSet_linear_ml3 (shiftSet S u) hpos hle12 hml3
  have hsum_le := Finset.sum_le_sum hle_each
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ_erase_zero, smul_eq_mul,
    ← Finset.mul_sum, sum_shiftSet_card, h12] at hsum_le
  exact le_trans hsum_le (by omega)

/-! ### Helper: affine transport of full state hypotheses & Grid5 canonical decomposition -/

private lemma purity_of_affImage_12 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12 →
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
      dsimp only [a', b', c', d']
      linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro hz; rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
  let e := affEquiv a b c d tx ty hdet
  let φ : F2 → ℂ := fun y => ψ (affMap a' b' c' d' tx' ty' y)
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' tx' ty' hdet'
  have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a' b' c' d' tx' ty' hdet'
  have hφ_supp : (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
      affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) := by
    ext y
    simp only [φ, affImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      have hsym : affMap a' b' c' d' tx' ty' (affMap a b c d tx ty x) = x := e.left_inv x
      rwa [hsym]
  have hφ_12 : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12 := by
    rw [hφ_supp, card_affImage a b c d tx ty hdet, h12]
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
        rw [← hlc _ (s * r), ← hφ_supp, lineCount_scale _ s la lb r hs]
        exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← lineCount_scale _ s la lb (s⁻¹ * σ.symm r) hs, mul_inv_cancel_left₀ hs,
          hφ_supp, hlc, σ.apply_symm_apply]
        exact hr
    omega
  rw [← hφ_pur]
  exact hgoal φ hφ_norm hφ_supp hφ_12 hφ_diff hφ_no2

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

/-! ### Base sets and modular dispatchers for Cases 1a, 1b, 1c, 1d, 2 -/

private def setBase1a : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 ∨ x 0 = 1

private def setBase1b : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 ∨ (x 0 = 1 ∧ x 1 ≠ 4)

private def setBase1c : Finset F2 :=
  Finset.univ.filter fun x : F2 => x 0 = 0 ∨ (x 0 = 1 ∧ (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2))

private def setBase2 : Finset F2 :=
  Finset.univ.filter fun x : F2 => (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ≠ 4

private lemma gridOfSet_base1a : gridOfSet setBase1a = base1a := by
  simp [gridOfSet, rowOfSet, setBase1a, base1a, rowFull, rowEmpty, pair]; decide
private lemma gridOfSet_base1b : gridOfSet setBase1b = base1b := by
  simp [gridOfSet, rowOfSet, setBase1b, base1b, rowFull, row0123, rowEmpty, pair]; decide
private lemma gridOfSet_base1c : gridOfSet setBase1c = base1c := by
  simp [gridOfSet, rowOfSet, setBase1c, base1c, rowFull, row012, rowEmpty, pair]; decide
private lemma gridOfSet_base2 : gridOfSet setBase2 = base2 := by
  simp [gridOfSet, rowOfSet, setBase2, base2, row0123, rowEmpty, pair]; decide
private lemma card_setBase1a : setBase1a.card = 10 := by decide
private lemma card_setBase1b : setBase1b.card = 9 := by decide
private lemma card_setBase1c : setBase1c.card = 8 := by decide
private lemma card_setBase2 : setBase2.card = 8 := by decide

private lemma setBase1a_sub : ∀ x ∈ setBase1a, x 0 = 0 ∨ x 0 = 1 := fun _ hx =>
  (Finset.mem_filter.mp hx).2
private lemma setBase1b_sub : ∀ x ∈ setBase1b, x 0 = 0 ∨ x 0 = 1 := fun _ hx =>
  (Finset.mem_filter.mp hx).2.imp id And.left
private lemma setBase1c_sub : ∀ x ∈ setBase1c, x 0 = 0 ∨ x 0 = 1 := fun _ hx =>
  (Finset.mem_filter.mp hx).2.imp id And.left
private lemma setBase2_sub : ∀ x ∈ setBase2, x 0 = 0 ∨ x 0 = 1 := fun _ hx =>
  (Finset.mem_filter.mp hx).2.1

private lemma row_eq_full_of_card5 (S : Finset F2) (i : ZMod 5) (h5 : lineCount S 1 0 i = 5) :
    ∀ y : ZMod 5, pair i y ∈ S := by
  have hsub : (Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S) ⊆ Finset.univ := Finset.subset_univ _
  have hc : (Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S).card = 5 := by
    rw [lineCount_row] at h5
    unfold rowPop rowOfSet at h5
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]
    exact h5
  have h5u : (Finset.univ : Finset (ZMod 5)).card = 5 := by decide
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro y
  have hy : y ∈ Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S := by rw [heq]; exact Finset.mem_univ y
  exact (Finset.mem_filter.mp hy).2

private lemma disp_1b (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h12f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      ((x ∈ Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBase1b))
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))
      (gridRef3 (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun z : F2 => φ z ≠ 0
  rcases gridOfSet_eq_base_plus_rest Sf setBase1b setBase1b_sub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBase1b, h12f] at hlen
  rcases List.length_eq_three.mp (by omega : rest.length = 3) with ⟨a, b, c, rfl⟩
  have hlt : a < b ∧ b < c := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    exact ⟨hpw.1.1, hpw.2.1⟩
  have ha : 10 ≤ a ∧ a < 25 := hbd a (by simp)
  have hb : 10 ≤ b ∧ b < 25 := hbd b (by simp)
  have hc : 10 ≤ c ∧ c < 25 := hbd c (by simp)
  rw [gridOfSet_base1b] at hgrid
  simp only [List.foldl_cons, List.foldl_nil] at hgrid
  have hok : checkMaskFast (gridOfSet Sf) true = true := by
    have hstep : ∀ (G : Grid5), (if gridLe G (gridRef3 G) then checkMaskFast G true else true) = true →
        G = gridOfSet Sf → checkMaskFast (gridOfSet Sf) true = true := by
      intro G hif rfl; rw [if_pos hle_ref] at hif; exact hif
    refine hstep (gridSet (gridSet (gridSet base1b a) b) c) ?_ hgrid.symm
    by_cases ha10 : a = 10
    · subst ha10
      by_cases hb15 : b < 15
      · exact allRangeAux_elim (allRangeAux_elim ok_1b_10_0 b (by omega) (by omega)) c (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim ok_1b_10_1 b (by omega) (by omega)) c (by omega) (by omega)
    by_cases ha11 : a = 11
    · subst ha11
      exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1b_11 11 (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)
    by_cases ha12 : a = 12
    · subst ha12
      exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1b_12 12 (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)
    by_cases ha15 : a < 15
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1b_13 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1b_15 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)
  have hH := checkMaskFast_spec (gridOfSet Sf) true hok (fun _ =>
    let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := filter_nonempty_of_hDiff φ hDf
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, gridNoTwoEmpty_ofSet Sf hN2f⟩)
  exact purity_of_evalHHalfGrid_le φ hφ (by omega) hH

private lemma disp_1c (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h12f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      ((x ∈ Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBase1c))
    (hle3f : ∀ r : ZMod 5, r ≠ 0 → lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) 1 0 r ≤ 3)
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))
      (gridRef2 (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun z : F2 => φ z ≠ 0
  rcases gridOfSet_eq_base_plus_rest Sf setBase1c setBase1c_sub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBase1c, h12f] at hlen
  rcases List.length_eq_four.mp (by omega : rest.length = 4) with ⟨a, b, c, d, rfl⟩
  have hlt : a < b ∧ b < c ∧ c < d := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    exact ⟨hpw.1.1, hpw.2.1.1, hpw.2.2.1⟩
  have ha : 10 ≤ a ∧ a < 25 := hbd a (by simp)
  have hb : 10 ≤ b ∧ b < 25 := hbd b (by simp)
  have hc : 10 ≤ c ∧ c < 25 := hbd c (by simp)
  have hd : 10 ≤ d ∧ d < 25 := hbd d (by simp)
  rw [gridOfSet_base1c] at hgrid
  simp only [List.foldl_cons, List.foldl_nil] at hgrid
  have hrp2 : rowPop (gridOfSet Sf).2.2.1 ≤ 3 := by
    have := hle3f 2 (by decide); rw [lineCount_row] at this; exact this
  have hrp3 : rowPop (gridOfSet Sf).2.2.2.1 ≤ 3 := by
    have := hle3f 3 (by decide); rw [lineCount_row] at this; exact this
  have hrp4 : rowPop (gridOfSet Sf).2.2.2.2 ≤ 3 := by
    have := hle3f 4 (by decide); rw [lineCount_row] at this; exact this
  have hok : checkMaskFast (gridOfSet Sf) false = true := by
    have hstep : ∀ (G : Grid5),
        (if rowPop G.2.2.1 <= 3 && rowPop G.2.2.2.1 <= 3 && rowPop G.2.2.2.2 <= 3 &&
            gridLe G (gridRef2 G) then checkMaskFast G false else true) = true →
        G = gridOfSet Sf → checkMaskFast (gridOfSet Sf) false = true := by
      intro G hif rfl
      have hcond : (rowPop (gridOfSet Sf).2.2.1 <= 3 && rowPop (gridOfSet Sf).2.2.2.1 <= 3 &&
          rowPop (gridOfSet Sf).2.2.2.2 <= 3 && gridLe (gridOfSet Sf) (gridRef2 (gridOfSet Sf))) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨⟨⟨hrp2, hrp3⟩, hrp4⟩, hle_ref⟩
      rw [if_pos hcond] at hif; exact hif
    refine hstep (gridSet (gridSet (gridSet (gridSet base1c a) b) c) d) ?_ hgrid.symm
    by_cases ha10 : a = 10
    · subst ha10
      by_cases hb13 : b < 13
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_10_0 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      by_cases hb16 : b < 16
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_10_1 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      by_cases hb19 : b < 19
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_10_2 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_10_3 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    by_cases ha11 : a = 11
    · subst ha11
      by_cases hb15 : b < 15
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_11_0 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      by_cases hb18 : b < 18
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_11_1 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_11_2 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    by_cases ha12 : a = 12
    · subst ha12
      by_cases hb15 : b < 15
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_12_0a b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      by_cases hb16 : b < 16
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_12_0b b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      by_cases hb19 : b < 19
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_12_1 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_12_2 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    by_cases ha13 : a = 13
    · subst ha13
      exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_13 13 (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    by_cases ha14 : a = 14
    · subst ha14
      by_cases hb17 : b < 17
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_14_0 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_14_1 b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    by_cases ha17 : a < 17
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_15 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_1c_17 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d (by omega) (by omega)
  have hH := checkMaskFast_spec (gridOfSet Sf) false hok (by simp)
  exact purity_of_evalHHalfGrid_le φ hφ (by omega) hH

private lemma disp_2 (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h12f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      ((x ∈ Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBase2))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0)).2.2.2.2 ≤
      rowPop (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0)).2.2.1)
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))
      (gridRef3 (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun z : F2 => φ z ≠ 0
  rcases gridOfSet_eq_base_plus_rest Sf setBase2 setBase2_sub hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBase2, h12f] at hlen
  rcases List.length_eq_four.mp (by omega : rest.length = 4) with ⟨a, b, c, d', rfl⟩
  have hlt : a < b ∧ b < c ∧ c < d' := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    exact ⟨hpw.1.1, hpw.2.1.1, hpw.2.2.1⟩
  have ha : 10 ≤ a ∧ a < 25 := hbd a (by simp)
  have hb : 10 ≤ b ∧ b < 25 := hbd b (by simp)
  have hc : 10 ≤ c ∧ c < 25 := hbd c (by simp)
  have hd' : 10 ≤ d' ∧ d' < 25 := hbd d' (by simp)
  rw [gridOfSet_base2] at hgrid
  simp only [List.foldl_cons, List.foldl_nil] at hgrid
  have hok : checkMaskFast (gridOfSet Sf) true = true := by
    have hstep : ∀ (G : Grid5),
        (if rowPop G.2.2.2.2 <= rowPop G.2.2.1 && gridLe G (gridRef3 G) then checkMaskFast G true else true) = true →
        G = gridOfSet Sf → checkMaskFast (gridOfSet Sf) true = true := by
      intro G hif rfl
      have hcond : (rowPop (gridOfSet Sf).2.2.2.2 <= rowPop (gridOfSet Sf).2.2.1 &&
          gridLe (gridOfSet Sf) (gridRef3 (gridOfSet Sf))) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h42, hle_ref⟩
      rw [if_pos hcond] at hif; exact hif
    refine hstep (gridSet (gridSet (gridSet (gridSet base2 a) b) c) d') ?_ hgrid.symm
    by_cases ha10 : a = 10
    · subst ha10
      by_cases hb14 : b < 14
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_10_0 b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_10_1 b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
    by_cases ha11 : a = 11
    · subst ha11
      by_cases hb16 : b < 16
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_11_0 b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_11_1 b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
    by_cases ha12 : a = 12
    · subst ha12
      by_cases hb15 : b < 15
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_12_0a b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
      by_cases hb17 : b < 17
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_12_0b b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
      by_cases hb20 : b < 20
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_12_1a b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
      · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_12_1b b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
    by_cases ha13 : a = 13
    · subst ha13
      exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_13 13 (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
    by_cases ha16 : a < 16
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_14 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
    · exact allRangeAux_elim (allRangeAux_elim (allRangeAux_elim (allRangeAux_elim ok_2_16 a (by omega) (by omega)) b (by omega) (by omega)) c (by omega) (by omega)) d' (by omega) (by omega)
  have hH := checkMaskFast_spec (gridOfSet Sf) true hok (fun _ =>
    let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := filter_nonempty_of_hDiff φ hDf
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, gridNoTwoEmpty_ofSet Sf hN2f⟩)
  exact purity_of_evalHHalfGrid_le φ hφ (by omega) hH

private lemma disp_2_preRef (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h12f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 12)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      ((x ∈ Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBase2))
    (h42 : rowPop (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0)).2.2.2.2 ≤
      rowPop (gridOfSet (Finset.univ.filter fun z : F2 => φ z ≠ 0)).2.2.1) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun z : F2 => φ z ≠ 0
  rcases gridLe_total (gridOfSet Sf) (gridRef3 (gridOfSet Sf)) with hle | hge
  · exact disp_2 φ hφ h12f hDf hN2f hmatch h42 hle
  · refine purity_of_affImage_12 φ hφ 1 0 0 4 0 3 zmod5_det_ref h12f hDf hN2f ?_
    intro φ' hφ' hSf'_eq h12f' hDf' hN2f'
    refine disp_2 φ' hφ' h12f' hDf' hN2f' ?_ ?_ ?_
    · intro x hx01
      rw [hSf'_eq, mem_affImage_ref3, hmatch (pair (x 0) (4 * x 1 + 3)) (by simpa [pair] using hx01)]
      simp only [setBase2, Finset.mem_filter, Finset.mem_univ, true_and,
        pair_zero_apply, pair_one_apply, zmod5_ref3_ne4]
    · rw [hSf'_eq, ← gridRef3_ofSet]
      change rowPop (rowRef3 (gridOfSet Sf).2.2.2.2) ≤ rowPop (rowRef3 (gridOfSet Sf).2.2.1)
      rw [rowPop_rowRef3, rowPop_rowRef3]; exact h42
    · rw [hSf'_eq, ← gridRef3_ofSet, gridRef3_invol]; exact hge

/-! ### Case 1 (maxLineF S = 5): Subcases 1a, 1b, 1c, 1d -/

private lemma purity_of_card_12_case1 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hml5 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = 5) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases canon_line_to_row0 S0 5 (by decide) hml5 with ⟨a1, b1, c1, d1, tx1, ty1, hdet1, hrow0⟩
  refine purity_of_affImage_12 ψ hψ a1 b1 c1 d1 tx1 ty1 hdet1 h12 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h12_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow0_1 : lineCount S1 1 0 0 = 5 := by
    have hrew : (S1.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 0) = S1.filter fun x => x 0 = 0 := by
      ext x; simp
    unfold lineCount; rw [hrew]; dsimp only [S1]; rw [hS1_eq]; exact hrow0
  have hsum_rows : lineCount S1 1 0 1 + lineCount S1 1 0 2 + lineCount S1 1 0 3 + lineCount S1 1 0 4 = 7 := by
    have htot := lineCount_sum_univ S1 1 0
    rw [sum_zmod5_eq] at htot
    have hc : S1.card = 12 := h12_1
    omega
  have hmax_ex : ∃ i0 : ZMod 5, i0 ≠ 0 ∧ ∀ i : ZMod 5, i ≠ 0 → lineCount S1 1 0 i ≤ lineCount S1 1 0 i0 := by
    let nz : Finset (ZMod 5) := Finset.univ.erase 0
    have hne : nz.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩
    rcases Finset.exists_max_image nz (fun i => lineCount S1 1 0 i) hne with ⟨i0, hi0, hmax⟩
    exact ⟨i0, (Finset.mem_erase.mp hi0).1, fun i hi => hmax i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)⟩
  rcases hmax_ex with ⟨i0, hi0_nz, hi0_max⟩
  have hge2 : 2 ≤ lineCount S1 1 0 i0 := by
    have h1 := hi0_max 1 (by decide); have h2 := hi0_max 2 (by decide)
    have h3 := hi0_max 3 (by decide); have h4 := hi0_max 4 (by decide)
    omega
  have hle5 : lineCount S1 1 0 i0 ≤ 5 := by
    rw [lineCount_row]; unfold rowPop; rw [pop5_eq_sum]; unfold b2n; split_ifs <;> omega
  have hdet_i0 : i0⁻¹ * 1 - (0 : ZMod 5) * 0 ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; simp [inv_ne_zero hi0_nz]
  by_cases hm5 : lineCount S1 1 0 i0 = 5
  · -- Subcase 1a
    refine purity_of_affImage_12 ψ1 hψ1 i0⁻¹ 0 0 1 0 0 hdet_i0 h12_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h12_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hrow_scale : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 (i0 * r) := fun r => by
      dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_scaleX S1 i0 hi0_nz r
    have h2_r0 : ∀ y : ZMod 5, pair 0 y ∈ S2 := row_eq_full_of_card5 S2 0 (by rw [hrow_scale, mul_zero]; exact hrow0_1)
    have h2_r1 : ∀ y : ZMod 5, pair 1 y ∈ S2 := row_eq_full_of_card5 S2 1 (by rw [hrow_scale, mul_one]; exact hm5)
    rcases gridOfSet_eq_base_plus_rest S2 setBase1a setBase1a_sub
      (fun x hx => by
        simp only [setBase1a, Finset.mem_filter, Finset.mem_univ, true_and, hx, iff_true]
        rw [← pair_eta x]
        rcases hx with h0 | h1
        · rw [h0]; exact h2_r0 _
        · rw [h1]; exact h2_r1 _) with
      ⟨rest, hpw, hbd, hlen, hgrid⟩
    rw [card_setBase1a, h12_2] at hlen
    rcases List.length_eq_two.mp (by omega : rest.length = 2) with ⟨a, b, rfl⟩
    have hab : a < b := by simpa using hpw
    have ha : 10 ≤ a ∧ a < 25 := hbd a (by simp)
    have hb : 10 ≤ b ∧ b < 25 := hbd b (by simp)
    rw [gridOfSet_base1a] at hgrid
    simp only [List.foldl_cons, List.foldl_nil] at hgrid
    have hok1 := allRangeAux_elim ok_1a a ha.1 (by omega)
    have hok2 := allRangeAux_elim hok1 b (by omega) (by omega)
    rw [← hgrid] at hok2
    have hH := checkMaskFast_spec (gridOfSet S2) true hok2 (fun _ =>
      let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := filter_nonempty_of_hDiff ψ2 hDiff2
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, gridNoTwoEmpty_ofSet S2 hNo2_2⟩)
    exact purity_of_evalHHalfGrid_le ψ2 hψ2 (by omega) hH
  by_cases hm4 : lineCount S1 1 0 i0 = 4
  · -- Subcase 1b
    refine purity_of_affImage_12 ψ1 hψ1 i0⁻¹ 0 0 1 0 0 hdet_i0 h12_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h12_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hrow_scale : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 (i0 * r) := fun r => by
      dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_scaleX S1 i0 hi0_nz r
    have h2_r0 : ∀ y : ZMod 5, pair 0 y ∈ S2 := row_eq_full_of_card5 S2 0 (by rw [hrow_scale, mul_zero]; exact hrow0_1)
    let Y1 : Finset (ZMod 5) := Finset.univ.filter fun y : ZMod 5 => pair 1 y ∈ S2
    have hY1_4 : Y1.card = 4 := by
      have h4 : lineCount S2 1 0 1 = 4 := by rw [hrow_scale, mul_one]; exact hm4
      rw [lineCount_row] at h4; unfold rowPop rowOfSet at h4
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair 1 y ∈ S2)]; exact h4
    rcases zmod5_subset4_aff Y1 hY1_4 with ⟨ty, hY1_im⟩
    refine purity_of_affImage_12 ψ2 hψ2 1 0 0 1 0 ty zmod5_det_id h12_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h12_3 hDiff3 hNo2_3
    let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
    have hmatch3 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S3 ↔ x ∈ setBase1b) := by
      intro x hx01
      dsimp only [S3]; rw [hS3_eq]
      have haff_mem : x ∈ affImage 1 0 0 1 0 ty S2 ↔ pair (x 0) (x 1 - ty) ∈ S2 := by
        simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, heq⟩
          have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
          have h1 : y 1 = x 1 - ty := by have := congrFun heq 1; change 0 * y 0 + 1 * y 1 + ty = x 1 at this; linear_combination this
          rwa [← h0, ← h1, pair_eta]
        · intro hm
          refine ⟨pair (x 0) (x 1 - ty), hm, ?_⟩
          funext i; fin_cases i
          · change 1 * x 0 + 0 * (x 1 - ty) + 0 = x 0; ring
          · change 0 * x 0 + 1 * (x 1 - ty) + ty = x 1; ring
      rw [haff_mem]
      simp only [setBase1b, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx01 with h0 | h1
      · rw [h0]; simp [h2_r0]
      · rw [h1]; simp only [show (1 : ZMod 5) ≠ 0 by decide, true_and, false_or]
        have hmem_im : x 1 ∈ ({0, 1, 2, 3} : Finset (ZMod 5)) ↔ x 1 ≠ 4 := by
          generalize x 1 = z; revert z; decide
        rw [← hmem_im, ← hY1_im, Finset.mem_image]
        constructor
        · intro hm; exact ⟨x 1 - ty, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, by ring⟩
        · rintro ⟨y0, hy0, heq⟩
          have hy_eq : y0 = x 1 - ty := by linear_combination heq
          rw [← hy_eq]; exact (Finset.mem_filter.mp hy0).2
    rcases gridLe_total (gridOfSet S3) (gridRef3 (gridOfSet S3)) with hle | hge
    · exact disp_1b ψ3 hψ3 h12_3 hDiff3 hNo2_3 hmatch3 hle
    · refine purity_of_affImage_12 ψ3 hψ3 1 0 0 4 0 3 zmod5_det_ref h12_3 hDiff3 hNo2_3 ?_
      intro ψ4 hψ4 hS4_eq h12_4 hDiff4 hNo2_4
      refine disp_1b ψ4 hψ4 h12_4 hDiff4 hNo2_4 ?_ ?_
      · intro x hx01
        rw [hS4_eq, mem_affImage_ref3, hmatch3 (pair (x 0) (4 * x 1 + 3)) (by simpa [pair] using hx01)]
        simp only [setBase1b, Finset.mem_filter, Finset.mem_univ, true_and,
          pair_zero_apply, pair_one_apply, zmod5_ref3_ne4]
      · rw [hS4_eq, ← gridRef3_ofSet, gridRef3_invol]; exact hge
  by_cases hm3 : lineCount S1 1 0 i0 = 3
  · -- Subcase 1c
    refine purity_of_affImage_12 ψ1 hψ1 i0⁻¹ 0 0 1 0 0 hdet_i0 h12_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h12_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hrow_scale : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 (i0 * r) := fun r => by
      dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_scaleX S1 i0 hi0_nz r
    have h2_r0 : ∀ y : ZMod 5, pair 0 y ∈ S2 := row_eq_full_of_card5 S2 0 (by rw [hrow_scale, mul_zero]; exact hrow0_1)
    have h2_le3 : ∀ r : ZMod 5, r ≠ 0 → lineCount S2 1 0 r ≤ 3 := fun r hr => by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [hrow_scale, ← hm3]; exact hi0_max (i0 * r) (mul_ne_zero hi0_nz hr)
    let Y1 : Finset (ZMod 5) := Finset.univ.filter fun y : ZMod 5 => pair 1 y ∈ S2
    have hY1_3 : Y1.card = 3 := by
      have h3 : lineCount S2 1 0 1 = 3 := by rw [hrow_scale, mul_one]; exact hm3
      rw [lineCount_row] at h3; unfold rowPop rowOfSet at h3
      rw [sum_zmod5_ite (fun y : ZMod 5 => pair 1 y ∈ S2)]; exact h3
    rcases zmod5_subset3_aff Y1 hY1_3 with ⟨sy, ty, hsy, hY1_im⟩
    have hdet3 : (1 : ZMod 5) * sy - 0 * 0 ≠ 0 := by simpa using hsy
    refine purity_of_affImage_12 ψ2 hψ2 1 0 0 sy 0 ty hdet3 h12_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h12_3 hDiff3 hNo2_3
    let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
    have h3_le3 : ∀ r : ZMod 5, r ≠ 0 → lineCount S3 1 0 r ≤ 3 := fun r hr => by
      dsimp only [S3]; rw [hS3_eq, lineCount_affImage_shearY S2 0 sy ty hsy r]; exact h2_le3 r hr
    have hmatch3 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S3 ↔ x ∈ setBase1c) := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      intro x hx01
      dsimp only [S3]; rw [hS3_eq]
      have haff_mem : x ∈ affImage 1 0 0 sy 0 ty S2 ↔ pair (x 0) (sy⁻¹ * (x 1 - ty)) ∈ S2 := by
        simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, heq⟩
          have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
          have h1 : y 1 = sy⁻¹ * (x 1 - ty) := by
            have := congrFun heq 1; change 0 * y 0 + sy * y 1 + ty = x 1 at this
            have hinv : sy⁻¹ * sy = 1 := inv_mul_cancel₀ hsy
            linear_combination sy⁻¹ * this - y 1 * hinv
          rwa [← h0, ← h1, pair_eta]
        · intro hm
          refine ⟨pair (x 0) (sy⁻¹ * (x 1 - ty)), hm, ?_⟩
          funext i; fin_cases i
          · change 1 * x 0 + 0 * (sy⁻¹ * (x 1 - ty)) + 0 = x 0; ring
          · change 0 * x 0 + sy * (sy⁻¹ * (x 1 - ty)) + ty = x 1
            have hinv : sy * sy⁻¹ = 1 := mul_inv_cancel₀ hsy
            linear_combination (x 1 - ty) * hinv
      rw [haff_mem]
      simp only [setBase1c, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx01 with h0 | h1
      · rw [h0]; simp [h2_r0]
      · rw [h1]; simp only [one_ne_zero, true_and, false_or]
        have hmem_im : x 1 ∈ ({0, 1, 2} : Finset (ZMod 5)) ↔ (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [← hmem_im, ← hY1_im, Finset.mem_image]
        constructor
        · intro hm
          refine ⟨sy⁻¹ * (x 1 - ty), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
          have hinv : sy * sy⁻¹ = 1 := mul_inv_cancel₀ hsy
          linear_combination (x 1 - ty) * hinv
        · rintro ⟨y0, hy0, heq⟩
          have hy_eq : y0 = sy⁻¹ * (x 1 - ty) := by
            have hinv : sy⁻¹ * sy = 1 := inv_mul_cancel₀ hsy
            linear_combination sy⁻¹ * heq - y0 * hinv
          rw [← hy_eq]; exact (Finset.mem_filter.mp hy0).2
    rcases gridLe_total (gridOfSet S3) (gridRef2 (gridOfSet S3)) with hle | hge
    · exact disp_1c ψ3 hψ3 h12_3 hmatch3 h3_le3 hle
    · refine purity_of_affImage_12 ψ3 hψ3 1 0 0 4 0 2 zmod5_det_ref h12_3 hDiff3 hNo2_3 ?_
      intro ψ4 hψ4 hS4_eq h12_4 _ _
      refine disp_1c ψ4 hψ4 h12_4 ?_ ?_ ?_
      · intro x hx01
        rw [hS4_eq, mem_affImage_ref2, hmatch3 (pair (x 0) (4 * x 1 + 2)) (by simpa [pair] using hx01)]
        simp only [setBase1c, Finset.mem_filter, Finset.mem_univ, true_and,
          pair_zero_apply, pair_one_apply, zmod5_ref2_012]
      · intro r hr; rw [hS4_eq, lineCount_affImage_shearY S3 0 4 2 (by decide) r]; exact h3_le3 r hr
      · rw [hS4_eq, ← gridRef2_ofSet, gridRef2_invol]; exact hge
  · -- Subcase 1d: m = 2, rows {1,2,3,4} have counts {1, 2, 2, 2}
    have hm2 : lineCount S1 1 0 i0 = 2 := by omega
    have hle2_all : ∀ r : ZMod 5, r ≠ 0 → lineCount S1 1 0 r ≤ 2 := fun r hr => by
      rw [← hm2]; exact hi0_max r hr
    have hex1 : ∃ i1 : ZMod 5, i1 ≠ 0 ∧ lineCount S1 1 0 i1 = 1 ∧
        ∀ r : ZMod 5, r ≠ 0 → r ≠ i1 → lineCount S1 1 0 r = 2 := by
      have c1 := hle2_all 1 (by decide); have c2 := hle2_all 2 (by decide)
      have c3 := hle2_all 3 (by decide); have c4 := hle2_all 4 (by decide)
      have hr_cases : ∀ r : ZMod 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by decide
      by_cases h1 : lineCount S1 1 0 1 = 1
      · refine ⟨1, by decide, h1, fun r hr0 hr1 => ?_⟩
        rcases hr_cases r with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hr0 | exact absurd rfl hr1 | omega
      by_cases h2 : lineCount S1 1 0 2 = 1
      · refine ⟨2, by decide, h2, fun r hr0 hr2 => ?_⟩
        rcases hr_cases r with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hr0 | exact absurd rfl hr2 | omega
      by_cases h3 : lineCount S1 1 0 3 = 1
      · refine ⟨3, by decide, h3, fun r hr0 hr3 => ?_⟩
        rcases hr_cases r with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hr0 | exact absurd rfl hr3 | omega
      · refine ⟨4, by decide, by omega, fun r hr0 hr4 => ?_⟩
        rcases hr_cases r with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hr0 | exact absurd rfl hr4 | omega
    rcases hex1 with ⟨i1, hi1_nz, hi1_eq1, hi1_rest2⟩
    have hdet_i1 : i1⁻¹ * 1 - (0 : ZMod 5) * 0 ≠ 0 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩; simp [inv_ne_zero hi1_nz]
    refine purity_of_affImage_12 ψ1 hψ1 i1⁻¹ 0 0 1 0 0 hdet_i1 h12_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h12_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hrow_scale : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 (i1 * r) := fun r => by
      dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_scaleX S1 i1 hi1_nz r
    have hmul_ne : ∀ c : ZMod 5, c ≠ 0 → c ≠ 1 → i1 * c ≠ 0 ∧ i1 * c ≠ i1 := fun c hc0 hc1 => by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      refine ⟨mul_ne_zero hi1_nz hc0, fun h => hc1 (mul_left_cancel₀ hi1_nz (h.trans (mul_one i1).symm))⟩
    have h2_c0 : lineCount S2 1 0 0 = 5 := by rw [hrow_scale, mul_zero]; exact hrow0_1
    have h2_c1 : lineCount S2 1 0 1 = 1 := by rw [hrow_scale, mul_one]; exact hi1_eq1
    have h2_c2 : lineCount S2 1 0 2 = 2 := by
      have hm := hmul_ne 2 (by decide) (by decide); rw [hrow_scale]; exact hi1_rest2 _ hm.1 hm.2
    have h2_c3 : lineCount S2 1 0 3 = 2 := by
      have hm := hmul_ne 3 (by decide) (by decide); rw [hrow_scale]; exact hi1_rest2 _ hm.1 hm.2
    have h2_c4 : lineCount S2 1 0 4 = 2 := by
      have hm := hmul_ne 4 (by decide) (by decide); rw [hrow_scale]; exact hi1_rest2 _ hm.1 hm.2
    have hex_y1 : ∃ y1 : ZMod 5, pair 1 y1 ∈ S2 := by
      rcases Finset.card_pos.mp (by unfold lineCount at h2_c1; omega :
          0 < (S2.filter fun x => (1 : ZMod 5) * x 0 + 0 * x 1 = 1).card) with ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨hxS, hx0⟩
      have hx0' : x 0 = 1 := by simpa using hx0
      exact ⟨x 1, by rw [← hx0', pair_eta]; exact hxS⟩
    rcases hex_y1 with ⟨y1, hy1_mem⟩
    have hex_y2 : ∃ ya yb : ZMod 5, ya ≠ yb ∧ pair 2 ya ∈ S2 ∧ pair 2 yb ∈ S2 := by
      let Y2 := Finset.univ.filter fun y : ZMod 5 => pair 2 y ∈ S2
      have hY2_card : Y2.card = 2 := by
        rw [lineCount_row] at h2_c2; unfold rowPop rowOfSet at h2_c2
        rw [sum_zmod5_ite (fun y : ZMod 5 => pair 2 y ∈ S2)]; exact h2_c2
      rcases Finset.card_pos.mp (by omega : 0 < Y2.card) with ⟨ya, hya⟩
      rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hya]; omega :
          0 < (Y2.erase ya).card) with ⟨yb, hyb⟩
      rcases Finset.mem_erase.mp hyb with ⟨hne, hyb'⟩
      exact ⟨ya, yb, Ne.symm hne, (Finset.mem_filter.mp hya).2, (Finset.mem_filter.mp hyb').2⟩
    rcases hex_y2 with ⟨ya, yb, hyab, hya_mem, hyb_mem⟩
    let s := (yb - ya)⁻¹
    have hs : s ≠ 0 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr (Ne.symm hyab))
    let mc := -s * (ya - y1)
    let ty := s * (ya - 2 * y1)
    have hdet3 : (1 : ZMod 5) * s - 0 * mc ≠ 0 := by simpa using hs
    refine purity_of_affImage_12 ψ2 hψ2 1 0 mc s 0 ty hdet3 h12_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h12_3 _ _
    let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
    have hrow_pres3 : ∀ r : ZMod 5, lineCount S3 1 0 r = lineCount S2 1 0 r := fun r => by
      dsimp only [S3]; rw [hS3_eq]; exact lineCount_affImage_shearY S2 mc s ty hs r
    have h3_c0 : lineCount S3 1 0 0 = 5 := (hrow_pres3 0).trans h2_c0
    have h3_c1 : lineCount S3 1 0 1 = 1 := (hrow_pres3 1).trans h2_c1
    have h3_c2 : lineCount S3 1 0 2 = 2 := (hrow_pres3 2).trans h2_c2
    have h3_c3 : lineCount S3 1 0 3 = 2 := (hrow_pres3 3).trans h2_c3
    have h3_c4 : lineCount S3 1 0 4 = 2 := (hrow_pres3 4).trans h2_c4
    have h10_in : pair 1 0 ∈ S3 := by
      dsimp only [S3]; rw [hS3_eq]; refine Finset.mem_image.mpr ⟨pair 1 y1, hy1_mem, ?_⟩
      funext i; fin_cases i
      · change 1 * 1 + 0 * y1 + 0 = 1; ring
      · change mc * 1 + s * y1 + ty = 0; dsimp only [mc, ty]; ring
    have h20_in : pair 2 0 ∈ S3 := by
      dsimp only [S3]; rw [hS3_eq]; refine Finset.mem_image.mpr ⟨pair 2 ya, hya_mem, ?_⟩
      funext i; fin_cases i
      · change 1 * 2 + 0 * ya + 0 = 2; ring
      · change mc * 2 + s * ya + ty = 0; dsimp only [mc, ty]; ring
    have h21_in : pair 2 1 ∈ S3 := by
      dsimp only [S3]; rw [hS3_eq]; refine Finset.mem_image.mpr ⟨pair 2 yb, hyb_mem, ?_⟩
      funext i; fin_cases i
      · change 1 * 2 + 0 * yb + 0 = 2; ring
      · change mc * 2 + s * yb + ty = 1
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        have hinv : (yb - ya)⁻¹ * (yb - ya) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hyab))
        dsimp only [mc, ty, s]; linear_combination hinv
    have hr0_eq : rowOfSet S3 0 = rowFull := by
      have hf := row_eq_full_of_card5 S3 0 h3_c0
      simp [rowOfSet, rowFull, hf]
    have hr1_eq : rowOfSet S3 1 = row0 :=
      zmod5_row1_uniq (rowOfSet S3 1) (by rw [← lineCount_row]; exact h3_c1) (by simp [rowOfSet, h10_in])
    have hr2_eq : rowOfSet S3 2 = row01 :=
      zmod5_row2_uniq (rowOfSet S3 2) (by rw [← lineCount_row]; exact h3_c2)
        (by simp [rowOfSet, h20_in]) (by simp [rowOfSet, h21_in])
    have hr3_mem : rowOfSet S3 3 ∈ pairs5Rows :=
      rowPop_pairs5Rows _ (by rw [← lineCount_row]; exact h3_c3)
    have hr4_mem : rowOfSet S3 4 ∈ pairs5Rows :=
      rowPop_pairs5Rows _ (by rw [← lineCount_row]; exact h3_c4)
    have hok1d : checkMaskFast (rowFull, row0, row01, rowOfSet S3 3, rowOfSet S3 4) false = true := by
      have h1 := List.all_eq_true.mp ok_1d (rowOfSet S3 3) hr3_mem
      exact List.all_eq_true.mp h1 (rowOfSet S3 4) hr4_mem
    have hG_eq : gridOfSet S3 = (rowFull, row0, row01, rowOfSet S3 3, rowOfSet S3 4) := by
      unfold gridOfSet; rw [hr0_eq, hr1_eq, hr2_eq]
    rw [← hG_eq] at hok1d
    have hH := checkMaskFast_spec (gridOfSet S3) false hok1d (by simp)
    exact purity_of_evalHHalfGrid_le ψ3 hψ3 (by omega) hH

/-! ### Case 2 (maxLineF S = 4 with two parallel 4-lines) -/

private lemma purity_of_card_12_case2 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12)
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
  have hR4_ge2 : 2 ≤ R4.card := hpar4
  rcases Finset.card_pos.mp (by omega : 0 < R4.card) with ⟨r1, hr1⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1]; omega :
      0 < (R4.erase r1).card) with ⟨r2, hr2⟩
  rcases Finset.mem_erase.mp hr2 with ⟨hr21, hr2'⟩
  have hlc1 : lineCount S0 d.1 d.2 r1 = 4 := (Finset.mem_filter.mp hr1).2
  have hlc2 : lineCount S0 d.1 d.2 r2 = 4 := (Finset.mem_filter.mp hr2').2
  have hd_nz : d.1 ≠ 0 ∨ d.2 ≠ 0 := dirListF2_ne_zero d hd
  rcases exists_line_basis d.1 d.2 hd_nz with ⟨lc, ld, hdet0⟩
  let s := (r2 - r1)⁻¹
  have hs : s ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr21)
  have hdet1 : (s * d.1) * ld - (s * d.2) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * d.1) * ld - (s * d.2) * lc = s * (d.1 * ld - d.2 * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_12 ψ hψ (s * d.1) (s * d.2) lc ld (-s * r1) 0 hdet1 h12 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h12_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r1)) = lineCount S0 d.1 d.2 r := fun r => by
    dsimp only [S1]; rw [hS1_eq]
    exact lineCount_affImage_mapRow S0 d.1 d.2 lc ld r1 s hs hdet1 r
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
    tauto
  rcases hex_miss 0 h1_c0 with ⟨m0, hm0⟩
  rcases hex_miss 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * (m0 - m1) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  refine purity_of_affImage_12 ψ1 hψ1 1 0 (m0 - m1) 1 0 (4 - m0) hdet2 h12_1 hDiff1 hNo2_1 ?_
  intro ψ2 hψ2 hS2_eq h12_2 hDiff2 hNo2_2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hmatch2 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S2 ↔ x ∈ setBase2) := by
    intro x hx01
    dsimp only [S2]; rw [hS2_eq]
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
    simp only [setBase2, Finset.mem_filter, Finset.mem_univ, true_and, hx01, true_and]
    rcases hx01 with h0 | h1
    · rw [h0, hm0]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    · rw [h1, hm1]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
  by_cases h42 : rowPop (gridOfSet S2).2.2.2.2 ≤ rowPop (gridOfSet S2).2.2.1
  · exact disp_2_preRef ψ2 hψ2 h12_2 hDiff2 hNo2_2 hmatch2 h42
  · refine purity_of_affImage_12 ψ2 hψ2 4 0 0 1 1 0 zmod5_det_swap h12_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h12_3 hDiff3 hNo2_3
    refine disp_2_preRef ψ3 hψ3 h12_3 hDiff3 hNo2_3 ?_ ?_
    · intro x hx01
      rw [hS3_eq, mem_affImage_swap01]
      have h01 : 4 * x 0 + 1 = 0 ∨ 4 * x 0 + 1 = 1 := zmod5_swap_01 (x 0) hx01
      rw [hmatch2 (pair (4 * x 0 + 1) (x 1)) (by simpa [pair] using h01)]
      simp only [setBase2, Finset.mem_filter, Finset.mem_univ, true_and,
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
      change rowPop (gridOfSet S2).2.2.1 ≤ rowPop (gridOfSet S2).2.2.2.2
      omega

/-! ### Complete |supp| = 12 theorem -/

private lemma lineCount_le_five (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (r : ZMod 5) : lineCount S d.1 d.2 r ≤ 5 := by
  have hne := dirListF2_ne_zero d hd
  rcases exists_line_basis d.1 d.2 hne with ⟨lc, ld, hdet⟩
  have hcard_line : (Finset.univ.filter fun x : F2 => d.1 * x 0 + d.2 * x 1 = r).card = 5 := by
    let e := affEquiv d.1 d.2 lc ld 0 0 hdet
    refine Finset.card_bij (fun x _ => (e x) 1) (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy hxy => ?_) (fun b _ => ?_)
    · apply e.injective; funext i; fin_cases i
      · change d.1 * x 0 + d.2 * x 1 + 0 = d.1 * y 0 + d.2 * y 1 + 0
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
      · exact hxy
    · refine ⟨e.symm (pair r b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have h0 := congrFun (e.apply_symm_apply (pair r b)) 0
        change d.1 * (e.symm (pair r b)) 0 + d.2 * (e.symm (pair r b)) 1 + 0 = r at h0
        simpa using h0
      · rw [e.apply_symm_apply]; rfl
  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S)))
    (le_of_eq hcard_line)

private lemma purity_of_card_12 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r).card) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have hNo2' : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card := by
    intro la lb hab
    have hcard_eq :
        (Finset.univ.filter fun r : ZMod 5 =>
          0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card =
        (Finset.univ.filter fun r : ZMod 5 =>
          ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r).card := by
      refine Finset.card_bij (fun r _ => r) (fun r hr => ?_) (fun _ _ _ _ h => h) (fun r hr => ⟨r, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases Finset.card_pos.mp hr with ⟨x, hx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x, hx.1, hx.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rcases hr with ⟨x, hx1, hx2⟩
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hx2⟩⟩
    rw [hcard_eq]; exact hNo2 la lb hab
  have hml_le5 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 5 := by
    rw [maxLineF_le_iff]; intro d hd r; exact lineCount_le_five _ d hd r
  by_cases hml5 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = 5
  · exact purity_of_card_12_case1 ψ hψ h12 hDiff hNo2' hml5
  · have hml4 : maxLineF (Finset.univ.filter fun x : F2 => ψ x ≠ 0) ≤ 4 := by omega
    by_cases hpar4 : ∃ d ∈ dirListF2,
        2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 4).card
    · rcases hpar4 with ⟨d, hd, h2⟩
      exact purity_of_card_12_case2 ψ hψ h12 hDiff hNo2' d hd h2
    · push Not at hpar4
      have hnoPar4 : ∀ d ∈ dirListF2,
          (Finset.univ.filter fun r : ZMod 5 =>
            lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) d.1 d.2 r = 4).card ≤ 1 := fun d hd => by
        have := hpar4 d hd; omega
      exact purity_of_card_12_case0 ψ hψ h12 hDiff hml4 hnoPar4

/-! ### Section 7: Public subgoals H1 (|supp| = 13, maxLine <= 4) and H2 (|supp| = 13, maxLine = 5), and theorem main -/

open Classical in
/-- Support 13 core with maxLine <= 4: full difference cover, autocorrelation energy < 49/625,
no two empty parallel lines in any of the 6 directions, all-26-MUB flat with tight variance < 576/25,
and intermediate bipartite partial-trace purity 32/125 < subPurity < 13/25 in every linear basis. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b c d : ZMod 5, a * d - b * c ≠ 0 →
      (32 / 125 : ℝ) <
        (∑ u : ZMod 5, ∑ u' : ZMod 5,
          ‖∑ v : ZMod 5,
            star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
            ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) ∧
      (∑ u : ZMod 5, ∑ u' : ZMod 5,
        ‖∑ v : ZMod 5,
          star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
          ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) < (13 / 25 : ℝ)) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 13 core containing a full 5-point affine line: full difference cover, autocorrelation
energy < 49/625, no two empty parallel lines in any of the 6 directions, all-26-MUB flat with
tight variance < 576/25, and intermediate bipartite partial-trace purity in every linear basis. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b c d : ZMod 5, a * d - b * c ≠ 0 →
      (32 / 125 : ℝ) <
        (∑ u : ZMod 5, ∑ u' : ZMod 5,
          ‖∑ v : ZMod 5,
            star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
            ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) ∧
      (∑ u : ZMod 5, ∑ u' : ZMod 5,
        ‖∑ v : ZMod 5,
          star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
          ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) < (13 / 25 : ℝ)) →
    (∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 ψ hψ h12 h13 hP2 hQ hDiff hMub hVar _ _
  have hQ' : Q ψ < (49 / 625 : ℝ) := hQ
  have hNo2 := no_two_empty_of_Q_lt ψ hψ hQ'
  by_cases hcard12 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 12
  · exact purity_of_card_12 ψ hψ hcard12 hDiff hNo2
  · have hcard13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13 := by omega
    by_cases hSub : ∀ a b c d : ZMod 5, a * d - b * c ≠ 0 →
        (32 / 125 : ℝ) <
          (∑ u : ZMod 5, ∑ u' : ZMod 5,
            ‖∑ v : ZMod 5,
              star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
              ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) ∧
        (∑ u : ZMod 5, ∑ u' : ZMod 5,
          ‖∑ v : ZMod 5,
            star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
            ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2) < (13 / 25 : ℝ)
    · by_cases hline5 : ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card = 5
      · exact h2 ψ hψ hcard13 hP2 hQ hDiff hMub hVar hNo2 hSub hline5
      · push Not at hline5
        have hle4 : ∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4 := by
          intro a b r hab
          have hne5 := hline5 a b r hab
          rcases normalize_dir a b hab with ⟨s, hs, hmem⟩
          have hle5 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 5 := by
            have hrew : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r) =
                ((Finset.univ.filter fun x : F2 => ψ x ≠ 0).filter fun x => a * x 0 + b * x 1 = r) := by
              ext x; simp [Finset.mem_filter]
            rw [hrew]
            change lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) a b r ≤ 5
            rw [← lineCount_scale _ s a b r hs]
            exact lineCount_le_five _ (s * a, s * b) hmem (s * r)
          omega
        exact h1 ψ hψ hcard13 hP2 hQ hDiff hMub hVar hNo2 hSub hle4
    · push Not at hSub
      rcases hSub with ⟨a, b, c, d, hdet, hfail⟩
      let φ : F2 → ℂ := fun x => ψ (affMap a b c d 0 0 x)
      have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a b c d 0 0 hdet
      have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a b c d 0 0 hdet
      have hsub_eq : subPurity φ =
          ∑ u : ZMod 5, ∑ u' : ZMod 5,
            ‖∑ v : ZMod 5,
              star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
              ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2 := by
        unfold subPurity
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        congr 2; refine Finset.sum_congr rfl fun v _ => ?_
        have h1 : affMap a b c d 0 0 (pair u' v) =
            (fun i => if i = 0 then a * u' + b * v else c * u' + d * v) := by
          funext i; fin_cases i <;> simp [affMap, pair]
        have h2 : affMap a b c d 0 0 (pair u v) =
            (fun i => if i = 0 then a * u + b * v else c * u + d * v) := by
          funext i; fin_cases i <;> simp [affMap, pair]
        dsimp only [φ]; rw [h1, h2]
      rw [← hφ_pur]
      refine purity_of_subPurity_outside φ hφ_norm ?_
      rw [hsub_eq]
      by_cases hlo : (32 / 125 : ℝ) <
          ∑ u : ZMod 5, ∑ u' : ZMod 5,
            ‖∑ v : ZMod 5,
              star (ψ fun i => if i = 0 then a * u' + b * v else c * u' + d * v) *
              ψ (fun i => if i = 0 then a * u + b * v else c * u + d * v)‖ ^ 2
      · exact Or.inr (hfail hlo)
      · exact Or.inl (le_of_not_gt hlo)

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1
