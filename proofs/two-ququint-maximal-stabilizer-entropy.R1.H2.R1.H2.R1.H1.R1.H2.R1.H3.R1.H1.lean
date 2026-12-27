import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
namespace Support13H2Proof
open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators
private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b
private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl
private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl
private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl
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
private lemma phi_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (hvalid : ptsValid pts = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    ((4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ (pairsList pts.length).toFinset, ∑ q ∈ (pairsList pts.length).toFinset,
        ((cIntPQ pts p_num q_den p.1 p.2 q.1 q.2 : ℝ) : ℂ) *
          (g (f2OfNat (getDNat pts p.1)) * g (f2OfNat (getDNat pts p.2))) *
          star (g (f2OfNat (getDNat pts q.1)) * g (f2OfNat (getDNat pts q.2))) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let L : Int := 4 * (q_den : Int)
  let E := setOfPts pts
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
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
  have hPhi_eq := phi_eq_cIntPQ pts p_num q_den hvalid g hsupp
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
private abbrev h1c := @spHermCheckSlice
private lemma sum_zmod5_fourth_two (z0 z1 : ℂ) :
    (∑ a : ZMod 5, ‖z0 + ω ^ a.val * z1‖ ^ 4) =
      5 * (‖z0‖ ^ 2 + ‖z1‖ ^ 2) ^ 2 + 10 * ‖z0‖ ^ 2 * ‖z1‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : ∀ w : ℂ, ((‖w‖ ^ 4 : ℝ) : ℂ) = (w * star w) ^ 2 := fun w => by
    have : ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
    rw [this, Complex.ofReal_pow, hnorm]
  have hsq : ∀ a : ZMod 5, (z0 + ω ^ a.val * z1) * star (z0 + ω ^ a.val * z1) =
      (z0 * star z0 + z1 * star z1) + ω ^ a.val * (z1 * star z0) + ω ^ (-a).val * (z0 * star z1) := by
    intro a
    rw [star_add, star_mul, star_omega_pow]
    have h1 : ω ^ a.val * ω ^ (-a).val = 1 := by
      rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
    linear_combination (z1 * star z1) * h1
  have hexp : ∀ a : ZMod 5, ((z0 + ω ^ a.val * z1) * star (z0 + ω ^ a.val * z1)) ^ 2 =
      ((z0 * star z0 + z1 * star z1) ^ 2 + 2 * (z0 * star z0) * (z1 * star z1)) +
      ω ^ (a * 1).val * (2 * (z0 * star z0 + z1 * star z1) * (z1 * star z0)) +
      ω ^ (a * (-1)).val * (2 * (z0 * star z0 + z1 * star z1) * (z0 * star z1)) +
      ω ^ (a * 2).val * (z1 * star z0) ^ 2 +
      ω ^ (a * (-2)).val * (z0 * star z1) ^ 2 := by
    intro a
    rw [hsq a]
    have h1 : ω ^ (a * 1).val = ω ^ a.val := by rw [mul_one]
    have hm1 : ω ^ (a * (-1)).val = ω ^ (-a).val := by congr 2; ring
    have h2 : ω ^ (a * 2).val = ω ^ a.val * ω ^ a.val := by
      have : a * 2 = a + a := by ring
      rw [this, omega_pow_add]
    have hm2 : ω ^ (a * (-2)).val = ω ^ (-a).val * ω ^ (-a).val := by
      have : a * (-2) = (-a) + (-a) := by ring
      rw [this, omega_pow_add]
    have h0 : ω ^ a.val * ω ^ (-a).val = 1 := by
      rw [← omega_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]
    rw [h1, hm1, h2, hm2]
    linear_combination 2 * (z1 * star z0) * (z0 * star z1) * h0
  rw [Complex.ofReal_sum]
  simp_rw [h4, hexp, Finset.sum_add_distrib, ← Finset.sum_mul, sum_omega_zmod]
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have hm1 : (-1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
  simp only [h1, hm1, h2, hm2, ↓reduceIte, zero_mul, add_zero, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast; simp_rw [← Complex.ofReal_pow, hnorm]; ring
private lemma parseval_1d (f : ZMod 5 → ℂ) :
    (∑ k : ZMod 5, ‖∑ y : ZMod 5, f y * ω ^ (k * y).val‖ ^ 2) = 5 * ∑ y : ZMod 5, ‖f y‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; simp_rw [hnorm]
  calc (∑ k : ZMod 5, (∑ y : ZMod 5, f y * ω ^ (k * y).val) * star (∑ z : ZMod 5, f z * ω ^ (k * z).val))
      = ∑ k : ZMod 5, ∑ y : ZMod 5, ∑ z : ZMod 5, f y * star (f z) * ω ^ (k * (y - z)).val := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [star_mul, star_omega_pow]
        have hsub : k * y + -(k * z) = k * (y - z) := by ring
        calc f y * ω ^ (k * y).val * (ω ^ (-(k * z)).val * star (f z))
            = f y * star (f z) * (ω ^ (k * y).val * ω ^ (-(k * z)).val) := by ring
          _ = f y * star (f z) * ω ^ (k * (y - z)).val := by rw [← omega_pow_add, hsub]
    _ = ∑ y : ZMod 5, ∑ z : ZMod 5, f y * star (f z) * (∑ k : ZMod 5, ω ^ (k * (y - z)).val) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    _ = ∑ y : ZMod 5, ∑ z : ZMod 5, f y * star (f z) * (if y - z = 0 then (5 : ℂ) else 0) := by
        simp_rw [sum_omega_zmod]
    _ = 5 * ∑ y : ZMod 5, f y * star (f y) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single y]
        · simp [mul_comm]
        · intro z _ hne; simp [sub_ne_zero.mpr (Ne.symm hne)]
        · intro hy; exact absurd (Finset.mem_univ y) hy
private lemma extraG_5plus2 (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x 0 ≠ 0 → (x 0 ≠ 1 ∨ (x 1 ≠ 0 ∧ x 1 ≠ 1)) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 20 : ℝ) * Aval g ^ 2 := by
  let g0 : ZMod 5 → ℂ := fun y => g (pair 0 y)
  let g1 : ZMod 5 → ℂ := fun y => g (pair 1 y)
  have hg_other : ∀ a y : ZMod 5, a ≠ 0 → a ≠ 1 → g (pair a y) = 0 := fun a y h0 h1 =>
    hsupp (pair a y) h0 (Or.inl h1)
  have hg1_other : ∀ y : ZMod 5, y ≠ 0 → y ≠ 1 → g1 y = 0 := fun y h0 h1 =>
    hsupp (pair 1 y) (by change (1 : ZMod 5) ≠ 0; decide) (Or.inr ⟨h0, h1⟩)
  let ghat0 : ZMod 5 → ℂ := fun k => ∑ y : ZMod 5, g0 y * ω ^ (k * y).val
  let ghat1 : ZMod 5 → ℂ := fun k => ∑ y : ZMod 5, g1 y * ω ^ (k * y).val
  let u : ZMod 5 → ℝ := fun k => ‖ghat0 k‖ ^ 2
  let v : ZMod 5 → ℝ := fun k => ‖ghat1 k‖ ^ 2
  let A0 : ℝ := ∑ y : ZMod 5, ‖g0 y‖ ^ 2
  let A1 : ℝ := ∑ y : ZMod 5, ‖g1 y‖ ^ 2
  let B0 : ℝ := ∑ y : ZMod 5, (‖g0 y‖ ^ 2) ^ 2
  let B1 : ℝ := ∑ y : ZMod 5, (‖g1 y‖ ^ 2) ^ 2
  have hsum_F2 : ∀ f : F2 → ℝ, (∀ x : F2, x 0 ≠ 0 → x 0 ≠ 1 → f x = 0) →
      ∑ x : F2, f x = (∑ y : ZMod 5, f (pair 0 y)) + ∑ y : ZMod 5, f (pair 1 y) := by
    intro f hf
    rw [Fintype.sum_equiv f2Equiv f (fun p => f (pair p.1 p.2)) (fun x => by simp [f2Equiv, pair_eta]),
      Fintype.sum_prod_type]
    have hsub2 : ∑ a : ZMod 5, (∑ y : ZMod 5, f (pair a y)) =
        ∑ a ∈ ({0, 1} : Finset (ZMod 5)), ∑ y : ZMod 5, f (pair a y) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact Finset.sum_eq_zero fun y _ => hf (pair a y) ha.1 ha.2
    rw [hsub2, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hA_eq : Aval g = A0 + A1 := hsum_F2 _ fun x h0 h1 => by simp [hsupp x h0 (Or.inl h1)]
  have hB_eq : Bval g = B0 + B1 := hsum_F2 _ fun x h0 h1 => by simp [hsupp x h0 (Or.inl h1)]
  have hft : ∀ a k : ZMod 5,
      (∑ x : F2, g x * ω ^ (dot (pair a k) x).val) = ghat0 k + ω ^ a.val * ghat1 k := by
    intro a k
    rw [Fintype.sum_equiv f2Equiv (fun x => g x * ω ^ (dot (pair a k) x).val)
      (fun p => g (pair p.1 p.2) * ω ^ (dot (pair a k) (pair p.1 p.2)).val)
      (fun x => by simp [f2Equiv, pair_eta]), Fintype.sum_prod_type]
    have hsub2 : ∑ r : ZMod 5, (∑ y : ZMod 5, g (pair r y) * ω ^ (dot (pair a k) (pair r y)).val) =
        ∑ r ∈ ({0, 1} : Finset (ZMod 5)), ∑ y : ZMod 5, g (pair r y) * ω ^ (dot (pair a k) (pair r y)).val := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact Finset.sum_eq_zero fun y _ => by rw [hg_other r y hr.1 hr.2, zero_mul]
    rw [hsub2, Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : (∑ y : ZMod 5, g (pair 0 y) * ω ^ (dot (pair a k) (pair 0 y)).val) = ghat0 k := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hd : dot (pair a k) (pair 0 y) = k * y := by simp [dot, Fin.sum_univ_two, pair]
      rw [hd]
    have h1 : (∑ y : ZMod 5, g (pair 1 y) * ω ^ (dot (pair a k) (pair 1 y)).val) = ω ^ a.val * ghat1 k := by
      dsimp only [ghat1]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hd : dot (pair a k) (pair 1 y) = a + k * y := by simp [dot, Fin.sum_univ_two, pair]
      rw [hd, omega_pow_add]; ring
    rw [h0, h1]
  have hex_eq : 25 * (Aval g ^ 2 + extraG g) =
      ∑ k : ZMod 5, (5 * (u k + v k) ^ 2 + 10 * u k * v k) := by
    have h1 := fourier_fourth_eq_sum_ac_sq g
    rw [← Finset.add_sum_erase Finset.univ (fun h => ‖ac g h‖ ^ 2) (Finset.mem_univ (0 : F2)),
      ac_zero] at h1
    change (∑ w : F2, ‖∑ x : F2, g x * ω ^ (dot w x).val‖ ^ 4) = 25 * (Aval g ^ 2 + extraG g) at h1
    rw [← h1]
    rw [Fintype.sum_equiv f2Equiv (fun w => ‖∑ x : F2, g x * ω ^ (dot w x).val‖ ^ 4)
      (fun p => ‖∑ x : F2, g x * ω ^ (dot (pair p.1 p.2) x).val‖ ^ 4)
      (fun w => by simp [f2Equiv, pair_eta]), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hft _ k]
    exact sum_zmod5_fourth_two (ghat0 k) (ghat1 k)
  have hsum_u : ∑ k : ZMod 5, u k = 5 * A0 := parseval_1d g0
  have hsum_v : ∑ k : ZMod 5, v k = 5 * A1 := parseval_1d g1
  have hA1_2 : A1 = ‖g1 0‖ ^ 2 + ‖g1 1‖ ^ 2 := by
    dsimp only [A1]
    have hsub : ∑ y : ZMod 5, ‖g1 y‖ ^ 2 = ∑ y ∈ ({0, 1} : Finset (ZMod 5)), ‖g1 y‖ ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [hg1_other y hy.1 hy.2]
    rw [hsub, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hB1_2 : B1 = (‖g1 0‖ ^ 2) ^ 2 + (‖g1 1‖ ^ 2) ^ 2 := by
    dsimp only [B1]
    have hsub : ∑ y : ZMod 5, (‖g1 y‖ ^ 2) ^ 2 = ∑ y ∈ ({0, 1} : Finset (ZMod 5)), (‖g1 y‖ ^ 2) ^ 2 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [hg1_other y hy.1 hy.2]
    rw [hsub, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum_v2 : ∑ k : ZMod 5, v k ^ 2 = 5 * (2 * A1 ^ 2 - B1) := by
    have hgh1 : ∀ k : ZMod 5, ghat1 k = g1 0 + ω ^ k.val * g1 1 := by
      intro k; dsimp only [ghat1]
      have hsub : ∑ y : ZMod 5, g1 y * ω ^ (k * y).val =
          ∑ y ∈ ({0, 1} : Finset (ZMod 5)), g1 y * ω ^ (k * y).val := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [hg1_other y hy.1 hy.2, zero_mul]
      rw [hsub, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [mul_comm]
    have hv2 : ∀ k : ZMod 5, v k ^ 2 = ‖g1 0 + ω ^ k.val * g1 1‖ ^ 4 := fun k => by
      dsimp only [v]; rw [hgh1 k]; ring
    simp_rw [hv2]
    rw [sum_zmod5_fourth_two (g1 0) (g1 1), hA1_2, hB1_2]; ring
  have hpt : ∀ k : ZMod 5,
      (1 / 50 : ℝ) * v k * Aval g - (41 / 2000 : ℝ) * v k ^ 2 ≤
        (1 / 5 : ℝ) * (u k + v k - Aval g) ^ 2 + (2 / 5 : ℝ) * u k * v k := by
    intro k
    have hu_nn : 0 ≤ u k := sq_nonneg _
    have hv_nn : 0 ≤ v k := sq_nonneg _
    have hsq_nn : 0 ≤ (u k + (21 / 20 : ℝ) * v k - Aval g) ^ 2 := sq_nonneg _
    have huv_nn : 0 ≤ u k * v k := mul_nonneg hu_nn hv_nn
    linarith
  have hsum_pt := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (ZMod 5))) => hpt k
  have hLHS_sum : ∑ k : ZMod 5, ((1 / 50 : ℝ) * v k * Aval g - (41 / 2000 : ℝ) * v k ^ 2) =
      (1 / 10 : ℝ) * A1 * Aval g - (41 / 200 : ℝ) * A1 ^ 2 + (41 / 400 : ℝ) * B1 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_v, hsum_v2]; ring
  have hRHS_sum : ∑ k : ZMod 5, ((1 / 5 : ℝ) * (u k + v k - Aval g) ^ 2 + (2 / 5 : ℝ) * u k * v k) =
      extraG g := by
    have hexp2 : ∀ k : ZMod 5,
        (1 / 5 : ℝ) * (u k + v k - Aval g) ^ 2 + (2 / 5 : ℝ) * u k * v k =
          (1 / 25 : ℝ) * (5 * (u k + v k) ^ 2 + 10 * u k * v k) -
          (2 / 5 : ℝ) * Aval g * (u k + v k) + (1 / 5 : ℝ) * Aval g ^ 2 := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => hexp2 k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← hex_eq, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, hsum_u, hsum_v, hA_eq]
    push_cast; ring
  rw [hLHS_sum, hRHS_sum] at hsum_pt
  have hB0_cs : A0 ^ 2 ≤ 5 * B0 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod 5))) (f := fun y => ‖g0 y‖ ^ 2)
    simpa [A0, B0] using h
  have hB1_cs : A1 ^ 2 ≤ 2 * B1 := by
    rw [hA1_2, hB1_2]; nlinarith [sq_nonneg (‖g1 0‖ ^ 2 - ‖g1 1‖ ^ 2)]
  have hA1_sq : 0 ≤ A1 ^ 2 := sq_nonneg _
  rw [hA_eq] at hsum_pt ⊢
  rw [hB_eq]
  linarith
private lemma extraG_5plus2_set (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ setOfPts [0, 1, 2, 3, 4, 5, 6] → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (50 / 1000 : ℝ) * Aval g ^ 2 := by
  have h1 := extraG_5plus2 g fun x h0 h1 => by
    apply hsupp x
    rw [mem_setOfPts_iff _ (by decide)]
    have hbad : ∀ a b : ZMod 5, a ≠ 0 → (a ≠ 1 ∨ (b ≠ 0 ∧ b ≠ 1)) →
        5 * a.val + b.val ∉ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by decide
    exact hbad (x 0) (x 1) h0 h1
  linarith
private def get3H (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD k []
private def get3G (L : List (List (List (List (Nat × Int))))) (i j k : Nat) : List (Nat × Int) :=
  ((L.getD i []).getD (j - i) []).getD (k - j) []
private def spSortedFrom (lo : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (k, _) :: rest => decide (lo ≤ k) && spSortedFrom (k + 1) rest
private lemma evalSp_eq_zero_of_lt {lo k : Nat} {xs : List (Nat × Int)}
    (hs : spSortedFrom lo xs = true) (hk : k < lo) : evalSp xs k = 0 := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih =>
    simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [evalSp_cons, if_neg (by omega), zero_add]
    exact ih hs.2 (by omega)
private def dotSpFuel : Nat → List (Nat × Int) → List (Nat × Int) → Int → Int
  | 0, _, _, acc => acc
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | n + 1, (i, a) :: xs, (j, b) :: ys, acc =>
    if i == j then dotSpFuel n xs ys (acc + a * b)
    else if i < j then dotSpFuel n xs ((j, b) :: ys) acc
    else dotSpFuel n ((i, a) :: xs) ys acc
private def dotSpM (xs ys : List (Nat × Int)) : Int :=
  match xs, ys with
  | [], _ => 0
  | _, [] => 0
  | _, _ => dotSpFuel (xs.length + ys.length) xs ys 0
private lemma dotSpFuel_eq_sum_range (n : Nat) (xs ys : List (Nat × Int)) (acc : Int)
    (lo K : Nat) (hn : xs.length + ys.length ≤ n)
    (hxs : spSortedFrom lo xs = true) (hys : spSortedFrom lo ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpFuel n xs ys acc = acc + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  induction n generalizing xs ys acc lo with
  | zero =>
    have hxl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxl; simp [dotSpFuel, evalSp]
  | succ n ih =>
    cases xs with
    | nil => simp [dotSpFuel, evalSp]
    | cons p xs =>
      cases ys with
      | nil => simp [dotSpFuel, evalSp]
      | cons q ys =>
        rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
        simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hxs hys
        simp only [List.length_cons] at hn
        dsimp only [dotSpFuel]
        by_cases hij : i = j
        · subst hij
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih xs ys (acc + a * b) (i + 1) (by omega) hxs.2 hys.2
            (fun r hr => hxK r (List.mem_cons_of_mem _ hr))
            (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
          have hiK : i ∈ Finset.range K := Finset.mem_range.mpr (hxK (i, a) (List.mem_cons_self ..))
          have hsplit : ∑ r ∈ Finset.range K, evalSp ((i, a) :: xs) r * evalSp ((i, b) :: ys) r =
              a * b + ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
            rw [← Finset.add_sum_erase _ _ hiK, ← Finset.add_sum_erase (Finset.range K) (fun r => evalSp xs r * evalSp ys r) hiK]
            have hxi := evalSp_eq_zero_of_lt hxs.2 (Nat.lt_succ_self i)
            have hyi := evalSp_eq_zero_of_lt hys.2 (Nat.lt_succ_self i)
            rw [evalSp_cons, evalSp_cons, if_pos rfl, if_pos rfl, hxi, hyi, add_zero, add_zero, zero_mul, zero_add]
            congr 1; refine Finset.sum_congr rfl fun r hr => ?_
            have hne : i ≠ r := Ne.symm (Finset.mem_erase.mp hr).1
            rw [evalSp_cons, evalSp_cons, if_neg hne, if_neg hne, zero_add, zero_add]
          rw [hsplit]; ring
        · have hbeq : (i == j) = false := beq_false_of_ne hij
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte]
            have hys' : spSortedFrom (i + 1) ((j, b) :: ys) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hys.2⟩
            rw [ih xs ((j, b) :: ys) acc (i + 1) (by simp only [List.length_cons]; omega) hxs.2 hys'
              (fun r hr => hxK r (List.mem_cons_of_mem _ hr)) hyK]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (i, a) xs r]
            by_cases hri : i = r
            · subst hri; rw [evalSp_eq_zero_of_lt hys' (Nat.lt_succ_self i)]; ring
            · dsimp only; rw [if_neg hri, zero_add]
          · simp only [hlt, ↓reduceIte]
            have hgt : j < i := by omega
            have hxs' : spSortedFrom (j + 1) ((i, a) :: xs) = true := by
              simp only [spSortedFrom, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by omega, hxs.2⟩
            rw [ih ((i, a) :: xs) ys acc (j + 1) (by simp only [List.length_cons]; omega) hxs' hys.2 hxK
              (fun r hr => hyK r (List.mem_cons_of_mem _ hr))]
            congr 1; refine Finset.sum_congr rfl fun r _ => ?_
            rw [evalSp_cons (j, b) ys r]
            by_cases hrj : j = r
            · subst hrj; rw [evalSp_eq_zero_of_lt hxs' (Nat.lt_succ_self j)]; ring
            · dsimp only; rw [if_neg hrj, zero_add]
private lemma dotSpM_eq_sum_range (xs ys : List (Nat × Int)) (K : Nat)
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true)
    (hxK : ∀ p ∈ xs, p.1 < K) (hyK : ∀ p ∈ ys, p.1 < K) :
    dotSpM xs ys = ∑ r ∈ Finset.range K, evalSp xs r * evalSp ys r := by
  cases xs with
  | nil => simp [dotSpM, evalSp]
  | cons p xs =>
    cases ys with
    | nil => simp [dotSpM, evalSp]
    | cons q ys =>
      change dotSpFuel ((p :: xs).length + (q :: ys).length) (p :: xs) (q :: ys) 0 = _
      rw [dotSpFuel_eq_sum_range _ _ _ 0 0 K (le_refl _) hxs hys hxK hyK, zero_add]
private lemma dotSpM_comm (xs ys : List (Nat × Int))
    (hxs : spSortedFrom 0 xs = true) (hys : spSortedFrom 0 ys = true) :
    dotSpM xs ys = dotSpM ys xs := by
  let K := max (xs.foldl (fun acc q => max acc (q.1 + 1)) 0)
               (ys.foldl (fun acc q => max acc (q.1 + 1)) 0)
  have hxK : ∀ p ∈ xs, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec xs p hp) (le_max_left _ _)
  have hyK : ∀ p ∈ ys, p.1 < K := fun p hp => Nat.lt_of_lt_of_le (maxKeySp_spec ys p hp) (le_max_right _ _)
  rw [dotSpM_eq_sum_range xs ys K hxs hys hxK hyK, dotSpM_eq_sum_range ys xs K hys hxs hyK hxK]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
private def sp4Sorted (L : List (List (List (List (Nat × Int))))) : Bool :=
  L.all fun a => a.all fun b => b.all fun c => spSortedFrom 0 c
private def maxKeySp4 (L : List (List (List (List (Nat × Int))))) : Nat :=
  L.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) 0
private lemma getD_mem_or_eq {α : Type} (l : List α) (k : Nat) (d : α) :
    l.getD k d = d ∨ l.getD k d ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => left; rfl
  | some x => right; exact List.mem_of_getElem? h
private lemma sp4Sorted_get (L : List (List (List (List (Nat × Int))))) (hs : sp4Sorted L = true)
    (a b c : Nat) : spSortedFrom 0 (((L.getD a []).getD b []).getD c []) = true := by
  rcases getD_mem_or_eq L a [] with ha | ha
  · rw [ha]; rfl
  · rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    · rw [hb]; rfl
    · rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      · rw [hc]; rfl
      · unfold sp4Sorted at hs
        exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hs _ ha) _ hb) _ hc
private lemma maxKeySp4_spec (L : List (List (List (List (Nat × Int))))) (a b c : Nat) :
    ∀ p ∈ (((L.getD a []).getD b []).getD c []), p.1 < maxKeySp4 L := by
  have h1 : ∀ (l : List (Nat × Int)) (init : Nat),
      init ≤ l.foldl (fun acc q => max acc (q.1 + 1)) init ∧
      ∀ p ∈ l, p.1 < l.foldl (fun acc q => max acc (q.1 + 1)) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hr := ih (max init (x.1 + 1))
      refine ⟨le_trans (le_max_left _ _) hr.1, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hr.1)
      · exact hr.2 p hm
  have h2 : ∀ (l : List (List (Nat × Int))) (init : Nat),
      init ≤ l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init ∧
      ∀ d ∈ l, ∀ p ∈ d, p.1 < l.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h1 x init; have hxs := ih (x.foldl (fun a3 q => max a3 (q.1 + 1)) init)
      refine ⟨le_trans hx.1 hxs.1, fun d hd p hp => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 p hp) hxs.1
      · exact hxs.2 d hm p hp
  have h3 : ∀ (l : List (List (List (Nat × Int)))) (init : Nat),
      init ≤ l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init ∧
      ∀ c ∈ l, ∀ d ∈ c, ∀ p ∈ d, p.1 < l.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h2 x init
      have hxs := ih (x.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) init)
      refine ⟨le_trans hx.1 hxs.1, fun c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 d hd p hp) hxs.1
      · exact hxs.2 c hm d hd p hp
  have h4 : ∀ (l : List (List (List (List (Nat × Int))))) (init : Nat),
      init ≤ l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init ∧
      ∀ b ∈ l, ∀ c ∈ b, ∀ d ∈ c, ∀ p ∈ d,
        p.1 < l.foldl (fun a0 b => b.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) a0) init := by
    intro l; induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init; have hx := h3 x init
      have hxs := ih (x.foldl (fun a1 c => c.foldl (fun a2 d => d.foldl (fun a3 q => max a3 (q.1 + 1)) a2) a1) init)
      refine ⟨le_trans hx.1 hxs.1, fun b hb c hc d hd p hp => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hm
      · exact Nat.lt_of_lt_of_le (hx.2 c hc d hd p hp) hxs.1
      · exact hxs.2 b hm c hc d hd p hp
  rcases getD_mem_or_eq L a [] with ha | ha
  · rw [ha]; intro p hp; simp at hp
  · rcases getD_mem_or_eq (L.getD a []) b [] with hb | hb
    · rw [hb]; intro p hp; simp at hp
    · rcases getD_mem_or_eq ((L.getD a []).getD b []) c [] with hc | hc
      · rw [hc]; intro p hp; simp at hp
      · exact (h4 L 0).2 _ ha _ hb _ hc
private def mkDiffTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => subF2Nat x y
private def getDiff (dt : List (List Nat)) (i j : Nat) : Nat :=
  (dt.getD i []).getD j 0
private lemma getDiff_mkDiffTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    getDiff (mkDiffTbl pts) i j = subF2Nat (getDNat pts i) (getDNat pts j) := by
  unfold getDiff mkDiffTbl
  have hi' : i < (pts.map fun x => pts.map fun y => subF2Nat x y).length := by simp [hi]
  have hj' : j < (pts.map fun y => subF2Nat pts[i] y).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def sumRangeInt : Nat → Nat → (Nat → Int) → Int → Int
  | 0, _, _, acc => acc
  | k + 1, i, f, acc => sumRangeInt k (i + 1) f (acc + f i)
private def allRangeBool : Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _ => true
  | k + 1, i, f => f i && allRangeBool k (i + 1) f
private lemma sumRangeInt_eq (k i : Nat) (f : Nat → Int) (acc : Int) :
    sumRangeInt k i f acc = acc + ∑ d ∈ Finset.range k, f (i + d) := by
  induction k generalizing i acc with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt, ih (i + 1) (acc + f i), Finset.sum_range_succ']
    have hshift : ∀ d, i + 1 + d = i + (d + 1) := fun d => by omega
    simp_rw [hshift]; simp only [add_zero]; ring
private lemma allRangeBool_iff (k i : Nat) (f : Nat → Bool) :
    allRangeBool k i f = true ↔ ∀ x, i ≤ x → x < i + k → f x = true := by
  induction k generalizing i with
  | zero => simp [allRangeBool]; omega
  | succ k ih =>
    simp only [allRangeBool, Bool.and_eq_true, ih (i + 1)]
    constructor
    · rintro ⟨h0, hr⟩ x hge hlt
      by_cases hx : x = i
      · subst hx; exact h0
      · exact hr x (by omega) (by omega)
    · intro h; exact ⟨h i (le_refl _) (by omega), fun x h1 h2 => h x (by omega) (by omega)⟩
private def cIntFast (dt : List (List Nat)) (L q_den4p q_den8p : Int) (p0 p1 q0 q1 : Nat) : Int :=
  let hit (i j k l : Nat) : Int :=
    let d1 := getDiff dt i j
    if d1 != 0 && d1 == getDiff dt k l then L else 0
  let ex : Int :=
    if p0 == p1 then
      if q0 == q1 then hit p0 q0 q0 p0
      else hit p0 q0 q1 p0 + hit p0 q1 q0 p0
    else
      if q0 == q1 then hit p0 q0 q0 p1 + hit p1 q0 q0 p0
      else hit p0 q0 q1 p1 + hit p0 q1 q0 p1 + hit p1 q0 q1 p0 + hit p1 q1 q0 p0
  if p0 == q0 && p1 == q1 then
    if p0 == p1 then ex + q_den4p else ex - q_den8p
  else ex
private lemma cIntFast_eq_cIntPQ (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 q0 q1 : Nat) (hp0 : p0 < pts.length) (hp1 : p1 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) :
    cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) p0 p1 q0 q1 = cIntPQ pts p_num q_den p0 p1 q0 q1 := by
  unfold cIntFast cIntPQ
  have hd : ∀ a b, a < pts.length → b < pts.length →
      getDiff (mkDiffTbl pts) a b = subF2Nat (getDNat pts a) (getDNat pts b) :=
    fun a b ha hb => getDiff_mkDiffTbl pts a b ha hb
  dsimp only
  simp only [hd p0 q0 hp0 hq0, hd q0 p0 hq0 hp0, hd p0 q1 hp0 hq1, hd q1 p0 hq1 hp0,
    hd p1 q0 hp1 hq0, hd q0 p1 hq0 hp1, hd p1 q1 hp1 hq1, hd q1 p1 hq1 hp1]
  split_ifs <;> ring
private def c3IntFast (dt : List (List Nat)) (L q_den4p q_den8p : Int)
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (s a0 a1 : Nat) : Int :=
    let r0 := if s == q0 then cIntFast dt L q_den4p q_den8p a0 a1 q1 q2 else 0
    let r1 := if q1 != q0 && s == q1 then cIntFast dt L q_den4p q_den8p a0 a1 q0 q2 else 0
    let r2 := if q2 != q1 && s == q2 then cIntFast dt L q_den4p q_den8p a0 a1 q0 q1 else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spH2Fast (LH : List (List (List (List (Nat × Int)))))
    (p0 p1 p2 q0 q1 q2 : Nat) : Int :=
  let one (k x y : Nat) : Int :=
    let r0 := dotSpM (get3H LH q1 q2 k) (get3H LH x y q0)
    let r1 := if q1 != q0 then dotSpM (get3H LH q0 q2 k) (get3H LH x y q1) else 0
    let r2 := if q2 != q1 then dotSpM (get3H LH q0 q1 k) (get3H LH x y q2) else 0
    r0 + r1 + r2
  let t0 := one p0 p1 p2
  let t1 := if p1 != p0 then one p1 p0 p2 else 0
  let t2 := if p2 != p1 then one p2 p0 p1 else 0
  t0 + t1 + t2
private def spHerm2CheckOne (dt : List (List Nat)) (m : Nat) (L q_den4p q_den8p S2 T2 : Int)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 p2 : Nat) : Bool :=
  let lgp := get3G LG p0 p1 p2
  let rPP : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p0 p1 p2 p0 p1 p2 - spH2Fast LH p0 p1 p2 p0 p1 p2) - dotSpM lgp lgp
  let offSum : Int :=
    sumRangeInt m 0 (fun q0 =>
      sumRangeInt (m - q0) q0 (fun q1 =>
        sumRangeInt (m - q1) q1 (fun q2 =>
          if p0 == q0 && p1 == q1 && p2 == q2 then 0
          else
            let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p0 p1 p2 q0 q1 q2 - spH2Fast LH p0 p1 p2 q0 q1 q2) - dotSpM lgp (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ) 0) 0) 0
  rPP >= offSum
private def h2c (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int))))) (p0 p1 : Nat) : Bool :=
  ptsValid pts && !pts.isEmpty && q_den > 0 && S > 0 && T > 0 &&
  let dt := mkDiffTbl pts
  let m := pts.length
  let L : Int := 4 * (q_den : Int)
  let q_den4p : Int := (q_den : Int) - 4 * (p_num : Int)
  let q_den8p : Int := 8 * (p_num : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  allRangeBool (m - p1) p1 (fun p2 =>
    spHerm2CheckOne dt m L q_den4p q_den8p S2 T2 LH LG p0 p1 p2)
private def triplesSet (m : Nat) : Finset (Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2
private def sort3 (s a b : Nat) : Nat × Nat × Nat :=
  if s ≤ a then (s, a, b)
  else if s ≤ b then (a, s, b)
  else (a, b, s)
private lemma mem_triplesSet_iff (m : Nat) (t : Nat × Nat × Nat) :
    t ∈ triplesSet m ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < m := by
  unfold triplesSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma sum_triplesSet_eq {M : Type*} [AddCommMonoid M] (m : Nat)
    (F : Nat → Nat → Nat → M) :
    ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ d1 ∈ Finset.range (m - q0), ∑ d2 ∈ Finset.range (m - (q0 + d1)),
        F q0 (q0 + d1) (q0 + d1 + d2) := by
  have h1 : ∑ t ∈ triplesSet m, F t.1 t.2.1 t.2.2 =
      ∑ q0 ∈ Finset.range m, ∑ q1 ∈ Finset.range m, ∑ q2 ∈ Finset.range m,
        if q0 ≤ q1 ∧ q1 ≤ q2 then F q0 q1 q2 else 0 := by
    unfold triplesSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q0 _ => by rw [Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun q0 hq0 => ?_
  have hq0m : q0 < m := Finset.mem_range.mp hq0
  have hinner : ∀ q1 ∈ Finset.range m,
      (∑ q2 ∈ Finset.range m, if q0 ≤ q1 ∧ q1 ≤ q2 then F q0 q1 q2 else 0) =
      if q0 ≤ q1 then ∑ d2 ∈ Finset.range (m - q1), F q0 q1 (q1 + d2) else 0 := by
    intro q1 hq1
    have hq1m : q1 < m := Finset.mem_range.mp hq1
    by_cases h01 : q0 ≤ q1
    · simp only [h01, true_and, ↓reduceIte]
      have hfil : (∑ q2 ∈ Finset.range m, if q1 ≤ q2 then F q0 q1 q2 else 0) =
          ∑ q2 ∈ (Finset.range m).filter (fun q2 => q1 ≤ q2), F q0 q1 q2 := (Finset.sum_filter _ _).symm
      rw [hfil]
      refine Finset.sum_bij (fun q2 _ => q2 - q1) (fun q2 hq2 => ?_) (fun a ha b hb h => ?_)
        (fun d hd => ⟨q1 + d, ?_, by omega⟩) (fun q2 hq2 => ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hq2 ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hq2; congr 1; omega
    · simp only [h01, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun q1 _ => q1 - q0) (fun q1 hq1 => ?_) (fun a ha b hb h => ?_)
    (fun d hd => ⟨q0 + d, ?_, by omega⟩) (fun q1 hq1 => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hq1 ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
  · simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hq1
    have hqeq : q0 + (q1 - q0) = q1 := by omega
    rw [hqeq]
private lemma sum_s_pair_regroup {M : Type*} [AddCommMonoid M] (m : Nat)
    (G : Nat → Nat → Nat → M) :
    (∑ s ∈ Finset.range m, ∑ p ∈ (pairsList m).toFinset, G s p.1 p.2) =
    ∑ t ∈ triplesSet m,
      (G t.1 t.2.1 t.2.2 +
       (if t.2.1 ≠ t.1 then G t.2.1 t.1 t.2.2 else 0) +
       (if t.2.2 ≠ t.2.1 then G t.2.2 t.1 t.2.1 else 0)) := by
  have hPset : (pairsList m).toFinset = (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 ≤ p.2 := by
    ext p; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [hPset]
  let P := (Finset.range m ×ˢ Finset.range m).filter fun p : Nat × Nat => p.1 ≤ p.2
  rw [← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range m ×ˢ P, sort3 x.1 x.2.1 x.2.2 ∈ triplesSet m := by
    intro x hx; rcases x with ⟨s, ⟨a, b⟩⟩
    simp only [Finset.mem_product, Finset.mem_range, P, Finset.mem_filter] at hx
    rw [mem_triplesSet_iff]; dsimp only [sort3]; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
  rw [mem_triplesSet_iff] at hp; dsimp only at hp
  rcases hp with ⟨h01, h12, h2m⟩
  have hmem_fib : ∀ s a b, (s, (a, b)) ∈ (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) ↔
      (s = p0 ∧ a = p1 ∧ b = p2) ∨ (s = p1 ∧ a = p0 ∧ b = p2) ∨ (s = p2 ∧ a = p0 ∧ b = p1) := by
    intro s a b
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    · rintro ⟨⟨hs, ⟨ha, hb⟩, hab⟩, hsort⟩
      unfold sort3 at hsort
      split_ifs at hsort with h1 h2
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · rcases Prod.mk.inj hsort with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, h12⟩, ?_⟩; unfold sort3; simp [h01]
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, by omega⟩, ?_⟩; unfold sort3
        by_cases heq : s = a
        · rw [heq]; simp
        · have hlt : ¬(s ≤ a) := by omega
          simp [hlt, h12]
      · refine ⟨⟨by omega, ⟨by omega, by omega⟩, h01⟩, ?_⟩; unfold sort3
        by_cases h1 : s ≤ a
        · have e1 : a = b := by omega
          have e2 : b = s := by omega
          rw [e1, e2]; simp
        · by_cases h2 : s ≤ b
          · have e2 : b = s := by omega
            rw [e2]; simp [h1]
          · simp [h1, h2]
  by_cases e01 : p1 = p0 <;> by_cases e12 : p2 = p1
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) = {(p0, (p1, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12, e01]; tauto
    rw [hfib, Finset.sum_singleton]; simp [e12, e01]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e01]; tauto
    have hne : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (by have := (Prod.mk.inj h).1; omega)
    have he20 : p2 ≠ p0 := by omega
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, he20]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2))} := by
      ext ⟨s, ⟨a, b⟩⟩; rw [hmem_fib, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      rw [e12]; tauto
    have hne : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]; simp [e01, e12]
  · have hfib : (Finset.range m ×ˢ P).filter (fun x => sort3 x.1 x.2.1 x.2.2 = (p0, p1, p2)) =
        {(p0, (p1, p2)), (p1, (p0, p2)), (p2, (p0, p1))} := by
      ext ⟨s, ⟨a, b⟩⟩
      rw [hmem_fib, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    have hne1 : (p0, (p1, p2)) ≠ (p1, (p0, p2)) := fun h => e01 (Prod.mk.inj h).1.symm
    have hne2 : (p0, (p1, p2)) ≠ (p2, (p0, p1)) := fun h => by have := (Prod.mk.inj h).1; omega
    have hne3 : (p1, (p0, p2)) ≠ (p2, (p0, p1)) := fun h => e12 (Prod.mk.inj h).1.symm
    rw [hfib, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    simp only [e01, e12, ne_eq, not_false_eq_true, ↓reduceIte, add_assoc]
private lemma sum3x3_symm (F : Nat → Nat → Nat → Nat → Nat → Nat → Int)
    (hs : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1)
    (p0 p1 p2 q0 q1 q2 : Nat) :
    let row (s a0 a1 : Nat) : Int :=
      F s a0 a1 q0 q1 q2 +
      (if (q1 != q0) = true then F s a0 a1 q1 q0 q2 else 0) +
      (if (q2 != q1) = true then F s a0 a1 q2 q0 q1 else 0)
    let col (r b0 b1 : Nat) : Int :=
      F r b0 b1 p0 p1 p2 +
      (if (p1 != p0) = true then F r b0 b1 p1 p0 p2 else 0) +
      (if (p2 != p1) = true then F r b0 b1 p2 p0 p1 else 0)
    row p0 p1 p2 + (if (p1 != p0) = true then row p1 p0 p2 else 0) +
      (if (p2 != p1) = true then row p2 p0 p1 else 0) =
    col q0 q1 q2 + (if (q1 != q0) = true then col q1 q0 q2 else 0) +
      (if (q2 != q1) = true then col q2 q0 q1 else 0) := by
  dsimp only
  rw [hs p0 p1 p2 q0 q1 q2, hs p0 p1 p2 q1 q0 q2, hs p0 p1 p2 q2 q0 q1,
    hs p1 p0 p2 q0 q1 q2, hs p1 p0 p2 q1 q0 q2, hs p1 p0 p2 q2 q0 q1,
    hs p2 p0 p1 q0 q1 q2, hs p2 p0 p1 q1 q0 q2, hs p2 p0 p1 q2 q0 q1]
  by_cases hp1 : (p1 != p0) = true <;> by_cases hp2 : (p2 != p1) = true <;>
    by_cases hq1 : (q1 != q0) = true <;> by_cases hq2 : (q2 != q1) = true <;>
    simp only [hp1, hp2, hq1, hq2, Bool.false_eq_true, ↓reduceIte] <;> ring
private lemma c3IntFast_symm (pts : List Nat) (p_num q_den : Nat)
    (p0 p1 p2 q0 q1 q2 : Nat)
    (hp0 : p0 < pts.length) (hp1 : p1 < pts.length) (hp2 : p2 < pts.length)
    (hq0 : q0 < pts.length) (hq1 : q1 < pts.length) (hq2 : q2 < pts.length) :
    c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) p0 p1 p2 q0 q1 q2 =
    c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
      (8 * (p_num : Int)) q0 q1 q2 p0 p1 p2 := by
  let F : Nat → Nat → Nat → Nat → Nat → Nat → Int := fun s a0 a1 r b0 b1 =>
    if s == r then cIntPQ pts p_num q_den a0 a1 b0 b1 else 0
  have hF_sym : ∀ s a0 a1 r b0 b1, F s a0 a1 r b0 b1 = F r b0 b1 s a0 a1 := fun s a0 a1 r b0 b1 => by
    dsimp only [F]
    by_cases hsr : s = r
    · subst hsr; simp [cIntPQ_symm]
    · have h1 : (s == r) = false := beq_false_of_ne hsr
      have h2 : (r == s) = false := beq_false_of_ne (Ne.symm hsr)
      simp [h1, h2]
  have heq_side : ∀ a0 a1 a2 b0 b1 b2,
      a0 < pts.length → a1 < pts.length → a2 < pts.length →
      b0 < pts.length → b1 < pts.length → b2 < pts.length →
      c3IntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int))
        (8 * (p_num : Int)) a0 a1 a2 b0 b1 b2 =
      (F a0 a1 a2 b0 b1 b2 + (if (b1 != b0) = true then F a0 a1 a2 b1 b0 b2 else 0) +
        (if (b2 != b1) = true then F a0 a1 a2 b2 b0 b1 else 0)) +
      (if (a1 != a0) = true then
        F a1 a0 a2 b0 b1 b2 + (if (b1 != b0) = true then F a1 a0 a2 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a1 a0 a2 b2 b0 b1 else 0) else 0) +
      (if (a2 != a1) = true then
        F a2 a0 a1 b0 b1 b2 + (if (b1 != b0) = true then F a2 a0 a1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F a2 a0 a1 b2 b0 b1 else 0) else 0) := by
    intro a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have hone : ∀ s x0 x1, x0 < pts.length → x1 < pts.length →
        (if (s == b0) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b1 b2 else 0) +
        (if (b1 != b0 && s == b1) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b0 b2 else 0) +
        (if (b2 != b1 && s == b2) = true then cIntFast (mkDiffTbl pts) (4 * (q_den : Int)) ((q_den : Int) - 4 * (p_num : Int)) (8 * (p_num : Int)) x0 x1 b0 b1 else 0) =
        F s x0 x1 b0 b1 b2 + (if (b1 != b0) = true then F s x0 x1 b1 b0 b2 else 0) +
          (if (b2 != b1) = true then F s x0 x1 b2 b0 b1 else 0) := by
      intro s x0 x1 hx0 hx1
      rw [cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b1 b2 hx0 hx1 hb1 hb2,
        cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b0 b2 hx0 hx1 hb0 hb2,
        cIntFast_eq_cIntPQ pts p_num q_den x0 x1 b0 b1 hx0 hx1 hb0 hb1]
      dsimp only [F]
      by_cases h1 : (b1 != b0) = true <;> by_cases h2 : (b2 != b1) = true <;>
        simp [h1, h2]
    unfold c3IntFast; dsimp only
    rw [hone a0 a1 a2 ha1 ha2, hone a1 a0 a2 ha0 ha2, hone a2 a0 a1 ha0 ha1]
  rw [heq_side p0 p1 p2 q0 q1 q2 hp0 hp1 hp2 hq0 hq1 hq2,
    heq_side q0 q1 q2 p0 p1 p2 hq0 hq1 hq2 hp0 hp1 hp2]
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spH2Fast_symm (LH : List (List (List (List (Nat × Int)))))
    (hs : sp4Sorted LH = true) (p0 p1 p2 q0 q1 q2 : Nat) :
    spH2Fast LH p0 p1 p2 q0 q1 q2 = spH2Fast LH q0 q1 q2 p0 p1 p2 := by
  let F : Nat → Nat → Nat → Nat → Nat → Nat → Int := fun k x y s i j =>
    dotSpM (get3H LH i j k) (get3H LH x y s)
  have hF_sym : ∀ k x y s i j, F k x y s i j = F s i j k x y := fun k x y s i j =>
    dotSpM_comm _ _ (sp4Sorted_get LH hs i (j - i) k) (sp4Sorted_get LH hs x (y - x) s)
  exact sum3x3_symm F hF_sym p0 p1 p2 q0 q1 q2
private lemma spHerm2_of_allIJ (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int)))))
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ p0 < pts.length, ∀ p1, p0 ≤ p1 → p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  have hA_nn : 0 ≤ Aval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : Aval g = 0
  · rw [hA0]; have hB_nn : 0 ≤ Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_nn : 0 ≤ extraG g := extraG_nonneg g; linarith
  have hA_pos : 0 < Aval g := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hne_pts : pts.length > 0 := by
    by_contra h0; push Not at h0
    have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply hA0; unfold Aval; refine Finset.sum_eq_zero fun x _ => ?_
    have : g x = 0 := hsupp x (by simp [hnil, setOfPts])
    simp [this]
  have h00 := hall 0 hne_pts 0 (le_refl _) hne_pts
  simp only [h2c, Bool.and_eq_true, decide_eq_true_eq] at h00
  rcases h00 with ⟨⟨⟨⟨⟨hvalid, _⟩, hq_pos⟩, hS_pos⟩, hT_pos⟩, _⟩
  simp only [Bool.and_eq_true] at hsort
  rcases hsort with ⟨hsLH, hsLG⟩
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let m := pts.length
  let dt := mkDiffTbl pts
  let L : Int := 4 * (q_den : Int)
  let q_den4p : Int := (q_den : Int) - 4 * (p_num : Int)
  let q_den8p : Int := 8 * (p_num : Int)
  let S2 : Int := (S : Int) * (S : Int)
  let T2 : Int := (T : Int) * (T : Int)
  let z : Nat → ℂ := fun i => g (f2OfNat (getDNat pts i))
  let u2 : Nat × Nat → ℂ := fun p => z p.1 * z p.2
  let u3 : Nat × Nat × Nat → ℂ := fun t => z t.1 * z t.2.1 * z t.2.2
  let Pset : Finset (Nat × Nat) := (pairsList m).toFinset
  let Tset : Finset (Nat × Nat × Nat) := triplesSet m
  have hPhi_eq := phi_eq_cIntPQ pts p_num q_den hvalid g hsupp
  have hAval_C : ((Aval g : ℝ) : ℂ) = ∑ s ∈ Finset.range m, z s * star (z s) := by
    have hsub : ∑ x ∈ setOfPts pts, ‖g x‖ ^ 2 = Aval g :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPhi3_eq :
      ((Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) : ℝ) : ℂ) =
        ∑ p ∈ Tset, ∑ q ∈ Tset,
          ((c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q) := by
    rw [Complex.ofReal_mul, hAval_C, hPhi_eq, Finset.sum_mul]
    have hstep1 :
        (∑ s ∈ Finset.range m, z s * star (z s) *
          ∑ p' ∈ Pset, ∑ q' ∈ Pset, ((cIntPQ pts p_num q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) * u2 p' * star (u2 q')) =
        ∑ s ∈ Finset.range m, ∑ p' ∈ Pset, ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntPQ pts p_num q_den p'.1 p'.2 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            (z s * u2 (p'.1, p'.2)) * star (z r * u2 q') := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Finset.sum_eq_single s]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' _ => ?_
        dsimp only [u2]; rw [if_pos rfl, star_mul, star_mul, star_mul]; ring
      · intro r _ hrs; refine Finset.sum_eq_zero fun q' _ => by rw [if_neg hrs.symm]; ring
      · intro hn; exact absurd hs hn
    rw [hstep1]
    rw [sum_s_pair_regroup m (fun s a0 a1 =>
      ∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
          (z s * u2 (a0, a1)) * star (z r * u2 q'))]
    refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
    rw [mem_triplesSet_iff] at hp; dsimp only at hp
    have hu3_p : ∀ s a0 a1, (s = p0 ∧ a0 = p1 ∧ a1 = p2) ∨ (s = p1 ∧ a0 = p0 ∧ a1 = p2) ∨ (s = p2 ∧ a0 = p0 ∧ a1 = p1) →
        z s * u2 (a0, a1) = u3 (p0, p1, p2) := by
      rintro s a0 a1 (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> dsimp only [u2, u3] <;> ring
    have hreg_q : ∀ s a0 a1, a0 < m → a1 < m →
        (∑ r ∈ Finset.range m, ∑ q' ∈ Pset,
          (if s = r then ((cIntPQ pts p_num q_den a0 a1 q'.1 q'.2 : ℝ) : ℂ) else 0) *
            u3 (p0, p1, p2) * star (z r * u2 q')) =
        ∑ q ∈ Tset,
          (((if s == q.1 then cIntFast dt L q_den4p q_den8p a0 a1 q.2.1 q.2.2 else 0) +
            (if q.2.1 != q.1 && s == q.2.1 then cIntFast dt L q_den4p q_den8p a0 a1 q.1 q.2.2 else 0) +
            (if q.2.2 != q.2.1 && s == q.2.2 then cIntFast dt L q_den4p q_den8p a0 a1 q.1 q.2.1 else 0) : Int) : ℝ) *
            u3 (p0, p1, p2) * star (u3 q) := by
      intro s a0 a1 ha0 ha1
      have hq_eta : ∀ r q', star (z r * u2 q') = star (z r * u2 (q'.1, q'.2)) := fun _ _ => rfl
      simp_rw [hq_eta]
      rw [sum_s_pair_regroup m (fun r b0 b1 =>
        (if s = r then ((cIntPQ pts p_num q_den a0 a1 b0 b1 : ℝ) : ℂ) else 0) *
          u3 (p0, p1, p2) * star (z r * u2 (b0, b1)))]
      refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ hq => ?_
      rw [mem_triplesSet_iff] at hq; dsimp only at hq
      have hq_0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      have hq_2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
      rw [hq_0, hq_1, hq_2,
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q1 q2 ha0 ha1 (by omega) (by omega),
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q0 q2 ha0 ha1 (by omega) (by omega),
        cIntFast_eq_cIntPQ pts p_num q_den a0 a1 q0 q1 ha0 ha1 (by omega) (by omega)]
      have hq_case : ∀ (x y z : Int) (u : ℂ),
          ((if s = q0 then ((x : ℝ) : ℂ) else 0) * u +
           (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) +
           (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0)) =
          (((if s == q0 then x else 0) + (if q1 != q0 && s == q1 then y else 0) +
            (if q2 != q1 && s == q2 then z else 0) : Int) : ℝ) * u := by
        intro x y z u
        have h1 : (if s = q0 then ((x : ℝ) : ℂ) else 0) * u =
            (((if s == q0 then x else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases e0 : s = q0 <;> simp [e0]
        have h2 : (if q1 ≠ q0 then (if s = q1 then ((y : ℝ) : ℂ) else 0) * u else 0) =
            (((if q1 != q0 && s == q1 then y else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d01 : q1 = q0 <;> by_cases e1 : s = q1 <;> simp [d01, e1]
        have h3 : (if q2 ≠ q1 then (if s = q2 then ((z : ℝ) : ℂ) else 0) * u else 0) =
            (((if q2 != q1 && s == q2 then z else 0 : Int) : ℝ) : ℂ) * u := by
          by_cases d12 : q2 = q1 <;> by_cases e2 : s = q2 <;> simp [d12, e2]
        rw [h1, h2, h3]; push_cast; ring
      have hmul_assoc : ∀ (a b c : ℂ), a * b * c = a * (b * c) := fun _ _ _ => mul_assoc _ _ _
      simp_rw [hmul_assoc]
      exact hq_case (cIntPQ pts p_num q_den a0 a1 q1 q2) (cIntPQ pts p_num q_den a0 a1 q0 q2)
        (cIntPQ pts p_num q_den a0 a1 q0 q1) (u3 (p0, p1, p2) * star (u3 (q0, q1, q2)))
    have h0' : ∀ r q', (if p0 = r then ((cIntPQ pts p_num q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p0 * u2 (p1, p2)) * star (z r * u2 q') =
        (if p0 = r then ((cIntPQ pts p_num q_den p1 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p0 p1 p2 (Or.inl ⟨rfl, rfl, rfl⟩)]
    have h1' : ∀ r q', (if p1 = r then ((cIntPQ pts p_num q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p1 * u2 (p0, p2)) * star (z r * u2 q') =
        (if p1 = r then ((cIntPQ pts p_num q_den p0 p2 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p1 p0 p2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))]
    have h2' : ∀ r q', (if p2 = r then ((cIntPQ pts p_num q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * (z p2 * u2 (p0, p1)) * star (z r * u2 q') =
        (if p2 = r then ((cIntPQ pts p_num q_den p0 p1 q'.1 q'.2 : ℝ) : ℂ) else 0) * u3 (p0, p1, p2) * star (z r * u2 q') :=
      fun _ _ => by rw [hu3_p p2 p0 p1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))]
    simp_rw [h0', h1', h2']
    rw [hreg_q p0 p1 p2 (by omega) (by omega)]
    by_cases d01 : p1 = p0
    · by_cases d12 : p2 = p1
      · subst d01; subst d12
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      · have d20 : p2 ≠ p0 := by omega
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_neg (by simp [d01]), add_zero, if_pos d12, hr2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
    · by_cases d12 : p2 = p1
      · have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        rw [if_pos d01, if_neg (by simp [d12]), add_zero, hr1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      · have hr1 := hreg_q p1 p0 p2 (by omega) (by omega)
        have hr2 := hreg_q p2 p0 p1 (by omega) (by omega)
        rw [if_pos d01, if_pos d12, hr1, hr2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_; unfold c3IntFast
        simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
  have hLH_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KH := maxKeySp4 LH
    let v3 : Nat × Nat → Nat → ℂ := fun ab k => star (z ab.1) * star (z ab.2) * z k
    have hreg :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s)) := by
      have hv3_eq : ∀ ij xy : Nat × Nat, ∀ k s : Nat,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (v3 ij k * star (v3 xy s)) =
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) * (z k * u2 (xy.1, xy.2)) * star (z s * u2 (ij.1, ij.2)) := fun ij xy k s => by
        dsimp only [v3, u2]; rw [star_mul, star_mul, star_mul, star_mul, star_star, star_star]; ring
      simp_rw [hv3_eq]
      symm
      rw [sum_s_pair_regroup m (fun k x y =>
        ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
            (z k * u2 (x, y)) * star (z s * u2 (ij.1, ij.2)))]
      refine Finset.sum_congr rfl fun ⟨p0, p1, p2⟩ hp => ?_
      rw [mem_triplesSet_iff] at hp; dsimp only at hp
      have hreg_q : ∀ k x y,
          (∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
            ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH x y s) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (z s * u2 (ij.1, ij.2))) =
          ∑ q ∈ Tset,
            (((dotSpM (get3H LH q.2.1 q.2.2 k) (get3H LH x y q.1) +
               (if q.2.1 != q.1 then dotSpM (get3H LH q.1 q.2.2 k) (get3H LH x y q.2.1) else 0) +
               (if q.2.2 != q.2.1 then dotSpM (get3H LH q.1 q.2.1 k) (get3H LH x y q.2.2) else 0) : Int) : ℝ) : ℂ) *
              u3 (p0, p1, p2) * star (u3 q) := by
        intro k x y
        rw [sum_s_pair_regroup m (fun s i j =>
          ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) *
            u3 (p0, p1, p2) * star (z s * u2 (i, j)))]
        refine Finset.sum_congr rfl fun ⟨q0, q1, q2⟩ _ => ?_
        have hq0 : z q0 * u2 (q1, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq1 : z q1 * u2 (q0, q2) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        have hq2 : z q2 * u2 (q0, q1) = u3 (q0, q1, q2) := by dsimp only [u2, u3]; ring
        rw [hq0, hq1, hq2]
        by_cases d12 : q2 = q1
        · subst d12
          simp only [ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases d01 : q2 = q0
          · subst d01; simp only [not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          · simp only [d01, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]; push_cast; ring
        · simp only [d12, ne_eq, not_false_eq_true, bne_iff_ne, ↓reduceIte]
          by_cases d01 : q1 = q0
          · simp only [d01, not_true_eq_false, ↓reduceIte, add_zero]; push_cast; ring
          · simp only [d01, not_false_eq_true, ↓reduceIte]; push_cast; ring
      have hp0 : z p0 * u2 (p1, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp1 : z p1 * u2 (p0, p2) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      have hp2 : z p2 * u2 (p0, p1) = u3 (p0, p1, p2) := by dsimp only [u2, u3]; ring
      simp_rw [hp0, hp1, hp2]
      rw [hreg_q p0 p1 p2]
      by_cases d01 : p1 = p0
      · by_cases d12 : p2 = p1
        · subst d01; subst d12
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        · have d20 : p2 ≠ p0 := by omega
          rw [if_neg (by simp [d01]), add_zero, if_pos d12, hreg_q p2 p0 p1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d20, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
      · by_cases d12 : p2 = p1
        · rw [if_pos d01, if_neg (by simp [d12]), add_zero, hreg_q p1 p0 p2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]; push_cast; ring
        · rw [if_pos d01, if_pos d12, hreg_q p1 p0 p2, hreg_q p2 p0 p1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_; unfold spH2Fast
          simp only [bne_iff_ne, ne_eq, d01, d12, not_false_eq_true, ↓reduceIte]; push_cast; ring
    rw [hreg]
    have hdot : ∀ i j k x y s,
        ((dotSpM (get3H LH i j k) (get3H LH x y s) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KH,
            ((evalSp (get3H LH i j k) r : ℝ) : ℂ) * ((evalSp (get3H LH x y s) r : ℝ) : ℂ) := by
      intro i j k x y s; unfold get3H
      rw [dotSpM_eq_sum_range _ _ KH (sp4Sorted_get LH hsLH i (j - i) k)
        (sp4Sorted_get LH hsLH x (y - x) s) (maxKeySp4_spec LH i (j - i) k) (maxKeySp4_spec LH x (y - x) s)]
      push_cast; rfl
    have hgram :
        (∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
          ((dotSpM (get3H LH ij.1 ij.2 k) (get3H LH xy.1 xy.2 s) : ℝ) : ℂ) *
            (v3 ij k * star (v3 xy s))) =
        ∑ r ∈ Finset.range KH,
          ((‖∑ k ∈ Finset.range m, ∑ ij ∈ Pset,
            ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ r ∈ Finset.range KH, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range KH, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KH, ∑ k ∈ Finset.range m, ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            have hsw : (∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                  star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s)) =
              ∑ xy ∈ Pset, ∑ s ∈ Finset.range m, ∑ ij ∈ Pset,
                ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                  (v3 ij k * star (v3 xy s)) := by
              have h1 : ∀ ij ∈ Pset,
                  ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * v3 ij k *
                    star (∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) * v3 xy s) =
                  ∑ s ∈ Finset.range m, ∑ xy ∈ Pset,
                    ((evalSp (get3H LH ij.1 ij.2 k) r : ℝ) : ℂ) * ((evalSp (get3H LH xy.1 xy.2 s) r : ℝ) : ℂ) *
                      (v3 ij k * star (v3 xy s)) := by
                intro ij _; rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
                rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => ?_
                rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              calc _ = ∑ s ∈ Finset.range m, ∑ xy ∈ Pset, ∑ ij ∈ Pset, _ :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
            exact hsw
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  have hLG_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset,
      ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    let KG := maxKeySp4 LG
    have hdot : ∀ p q : Nat × Nat × Nat,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range KG,
            ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) *
            ((evalSp (get3G LG q.1 q.2.1 q.2.2) r : ℝ) : ℂ) := by
      intro p q; unfold get3G
      rw [dotSpM_eq_sum_range _ _ KG (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
        (maxKeySp4_spec LG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
        (maxKeySp4_spec LG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))]
      push_cast; rfl
    have hgram :
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) =
        ∑ r ∈ Finset.range KG,
          ((‖∑ p ∈ Tset, ((evalSp (get3G LG p.1 p.2.1 p.2.2) r : ℝ) : ℂ) * u3 p‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hdot, Finset.sum_mul]
      calc _ = ∑ p ∈ Tset, ∑ r ∈ Finset.range KG, ∑ q ∈ Tset, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KG, ∑ p ∈ Tset, ∑ q ∈ Tset, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            symm; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hgram, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => by rw [Complex.ofReal_re]; exact sq_nonneg _
  let R3 : Nat × Nat × Nat → Nat × Nat × Nat → Int := fun p q =>
    T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 -
      spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2) -
      dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2)
  have hR_nn : 0 ≤ (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    refine diag_dom_herm_nonneg Tset (fun p q => (R3 p q : ℝ)) ?_ ?_ u3
    · intro p hp q hq
      rw [mem_triplesSet_iff] at hp hq
      congr 1; dsimp only [R3, dt, L, q_den4p, q_den8p]
      rw [c3IntFast_symm pts p_num q_den p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        spH2Fast_symm LH hsLH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2]
      congr 1; unfold get3G
      exact dotSpM_comm _ _ (sp4Sorted_get LG hsLG p.1 (p.2.1 - p.1) (p.2.2 - p.2.1))
          (sp4Sorted_get LG hsLG q.1 (q.2.1 - q.1) (q.2.2 - q.2.1))
    · intro p hp
      rw [mem_triplesSet_iff] at hp
      have hij := hall p.1 (by omega) p.2.1 hp.1 (by omega)
      simp only [h2c, Bool.and_eq_true, decide_eq_true_eq] at hij
      have hone := (allRangeBool_iff (m - p.2.1) p.2.1 _).mp hij.2 p.2.2 hp.2.1 (by omega)
      simp only [spHerm2CheckOne, decide_eq_true_eq] at hone
      have hoff_eq :
          sumRangeInt m 0 (fun q0 =>
            sumRangeInt (m - q0) q0 (fun q1 =>
              sumRangeInt (m - q1) q1 (fun q2 =>
                if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then 0
                else
                  let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q0 q1 q2 -
                    spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
                  if rPQ < 0 then -rPQ else rPQ) 0) 0) 0 =
          ∑ q ∈ Tset.erase p, |R3 p q| := by
        simp_rw [sumRangeInt_eq, zero_add]
        rw [← sum_triplesSet_eq m (fun q0 q1 q2 =>
          if p.1 == q0 && p.2.1 == q1 && p.2.2 == q2 then (0 : Int)
          else
            let rPQ : Int := T2 * (S2 * c3IntFast dt L q_den4p q_den8p p.1 p.2.1 p.2.2 q0 q1 q2 -
              spH2Fast LH p.1 p.2.1 p.2.2 q0 q1 q2) - dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q0 q1 q2)
            if rPQ < 0 then -rPQ else rPQ)]
        rw [← Finset.add_sum_erase Tset _ (mem_triplesSet_iff m p |>.mpr hp)]
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hbf : (p.1 == q.1 && p.2.1 == q.2.1 && p.2.2 == q.2.2) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          by_contra hc; push Not at hc
          exact hne (Prod.ext hc.1.1.symm (Prod.ext hc.1.2.symm hc.2.symm))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : R3 p q < 0
        · dsimp only [R3] at hneg ⊢; rw [if_pos hneg, abs_of_neg hneg]
        · dsimp only [R3] at hneg ⊢; rw [if_neg hneg, abs_of_nonneg (not_lt.mp hneg)]
      have hint : (∑ q ∈ Tset.erase p, |R3 p q|) ≤ R3 p p := by
        dsimp only [m, dt, L, q_den4p, q_den8p, S2, T2, R3] at hoff_eq hone ⊢
        rwa [hoff_eq] at hone
      have hreal : ((∑ q ∈ Tset.erase p, |R3 p q| : Int) : ℝ) ≤ (R3 p p : ℝ) := by exact_mod_cast hint
      simpa only [Int.cast_sum, Int.cast_abs] using hreal
  have hident :
      (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) =
      (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)).re +
      (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
    have hC :
        (((T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
          (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) : ℝ) : ℂ) =
        ((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((dotSpM (get3G LG p.1 p.2.1 p.2.2) (get3G LG q.1 q.2.1 q.2.2) : ℝ) : ℂ) * u3 p * star (u3 q)) +
        (∑ p ∈ Tset, ∑ q ∈ Tset, ((R3 p q : ℝ) : ℂ) * u3 p * star (u3 q)) := by
      rw [Complex.ofReal_mul, hPhi3_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [R3, S2, T2]; push_cast; ring
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, Complex.add_re, Complex.add_re] at hre
    have hTre : (((T : ℝ) ^ 2 : ℂ) * (∑ p ∈ Tset, ∑ q ∈ Tset,
        ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q))).re =
        (T : ℝ) ^ 2 * (∑ p ∈ Tset, ∑ q ∈ Tset,
          ((spH2Fast LH p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 : ℝ) : ℂ) * u3 p * star (u3 q)).re := by
      have : ((T : ℝ) ^ 2 : ℂ) = (((T : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.re_ofReal_mul]
    rw [hTre] at hre; exact hre
  have hTS_pos : (0 : ℝ) < (T : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
  have hT2_nn : (0 : ℝ) ≤ (T : ℝ) ^ 2 := sq_nonneg _
  have hPhi3_nn : 0 ≤ Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2) := by
    have hprod_nn : 0 ≤ (T : ℝ) ^ 2 * (S : ℝ) ^ 2 *
        (Aval g * (4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2)) := by
      rw [hident]; nlinarith
    nlinarith
  have hPhi_nn : 0 ≤ 4 * (q_den : ℝ) * extraG g + (q_den : ℝ) * Bval g - 4 * (p_num : ℝ) * Aval g ^ 2 := by
    nlinarith
  have hq_posR : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq_pos
  have h1 : (p_num : ℝ) * Aval g ^ 2 ≤ (q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g) := by linarith
  calc ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2
      = ((p_num : ℝ) * Aval g ^ 2) / (q_den : ℝ) := by ring
    _ ≤ ((q_den : ℝ) * (extraG g + (1 / 4 : ℝ) * Bval g)) / (q_den : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hq_posR)
    _ = extraG g + (1 / 4 : ℝ) * Bval g := by field_simp [ne_of_gt hq_posR]
private def halfShiftsNat : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def hshiftOfDiff (d : Nat) : Nat :=
  match d with
  | 1 | 4 => 0 | 2 | 3 => 1 | 5 | 20 => 2 | 6 | 24 => 3 | 7 | 23 => 4 | 8 | 22 => 5
  | 9 | 21 => 6 | 10 | 15 => 7 | 11 | 19 => 8 | 12 | 18 => 9 | 13 | 17 => 10 | _ => 11
private lemma hshiftOfDiff_symm (a b : Nat) (ha : a < 25) (hb : b < 25) :
    hshiftOfDiff (subF2Nat a b) = hshiftOfDiff (subF2Nat b a) := by
  have h : ∀ x y : Fin 25, hshiftOfDiff (subF2Nat x.val y.val) = hshiftOfDiff (subF2Nat y.val x.val) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩
private lemma hshiftOfDiff_lt (d : Nat) : hshiftOfDiff d < 12 := by
  unfold hshiftOfDiff; split <;> omega
private lemma hshiftOfDiff_spec (x y : F2) (hxy : x ≠ y) (k : Nat) (hk : k < 12) :
    hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k ↔
      y = x + f2OfNat (getDNat halfShiftsNat k) ∨ x = y + f2OfNat (getDNat halfShiftsNat k) := by
  have h : ∀ a b : Fin 25, ∀ c : Fin 12, a ≠ b →
      ((hshiftOfDiff (subF2Nat a.val b.val) == c.val) =
       (b.val == addF2Nat a.val (getDNat halfShiftsNat c.val) ||
        a.val == addF2Nat b.val (getDNat halfShiftsNat c.val))) := by decide
  have hne : (⟨natOfF2 x, natOfF2_lt x⟩ : Fin 25) ≠ ⟨natOfF2 y, natOfF2_lt y⟩ := fun heq =>
    hxy (natOfF2_inj (Fin.mk.inj heq))
  have h0 := h ⟨natOfF2 x, natOfF2_lt x⟩ ⟨natOfF2 y, natOfF2_lt y⟩ ⟨k, hk⟩ hne
  have hk25 : getDNat halfShiftsNat k < 25 := by
    have : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25 := by decide
    exact this ⟨k, hk⟩
  have h1 : natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ↔ y = x + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) = natOfF2 (x + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec x (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have h2 : natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) ↔ x = y + f2OfNat (getDNat halfShiftsNat k) := by
    have hadd : addF2Nat (natOfF2 y) (getDNat halfShiftsNat k) = natOfF2 (y + f2OfNat (getDNat halfShiftsNat k)) := by
      conv_lhs => rw [← natOfF2_f2OfNat (getDNat halfShiftsNat k) hk25]
      exact addF2Nat_spec y (f2OfNat (getDNat halfShiftsNat k))
    rw [hadd]; exact ⟨fun heq => natOfF2_inj heq, congrArg natOfF2⟩
  have hiff : (hshiftOfDiff (subF2Nat (natOfF2 x) (natOfF2 y)) = k) ↔
      (natOfF2 y = addF2Nat (natOfF2 x) (getDNat halfShiftsNat k) ∨
       natOfF2 x = addF2Nat (natOfF2 y) (getDNat halfShiftsNat k)) :=
    iff_of_eq (by simpa only [beq_iff_eq, Bool.or_eq_true] using congrArg (fun b => b = true) h0)
  rw [hiff, h1, h2]
private lemma sum_erase_zero_eq_two_halfShifts (f : F2 → ℝ) (hneg : ∀ u : F2, f (-u) = f u) :
    (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      2 * ∑ k ∈ Finset.range 12, f (f2OfNat (getDNat halfShiftsNat k)) := by
  have hsub25 : ∀ a : Fin 25, subF2Nat 0 a.val < 25 := by decide
  have hhs25 : ∀ k : Nat, k < 12 → getDNat halfShiftsNat k < 25 := fun k hk =>
    (by decide : ∀ c : Fin 12, getDNat halfShiftsNat c.val < 25) ⟨k, hk⟩
  have hfin : ∀ g : Fin 25 → ℝ, (∀ i : Fin 25, g ⟨subF2Nat 0 i.val, hsub25 i⟩ = g i) →
      (∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, g i) =
      2 * ∑ k : Fin 12, g ⟨getDNat halfShiftsNat k.val, hhs25 k.val k.isLt⟩ := by
    intro g hg
    have h24 : ((Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩) =
        {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨5, by decide⟩, ⟨20, by decide⟩, ⟨6, by decide⟩, ⟨24, by decide⟩,
         ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨8, by decide⟩, ⟨22, by decide⟩,
         ⟨9, by decide⟩, ⟨21, by decide⟩, ⟨10, by decide⟩, ⟨15, by decide⟩,
         ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨12, by decide⟩, ⟨18, by decide⟩,
         ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩} := by decide
    have hpair : ∀ a b : Fin 25, subF2Nat 0 a.val = b.val → g b = g a := fun a b hab => by
      have hfin_eq : (⟨subF2Nat 0 a.val, hsub25 a⟩ : Fin 25) = b := Fin.ext hab
      rw [← hfin_eq]; exact hg a
    have h4 : g ⟨4, by decide⟩ = g ⟨1, by decide⟩ := hpair ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h3 : g ⟨3, by decide⟩ = g ⟨2, by decide⟩ := hpair ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h20 : g ⟨20, by decide⟩ = g ⟨5, by decide⟩ := hpair ⟨5, by decide⟩ ⟨20, by decide⟩ (by decide)
    have h24' : g ⟨24, by decide⟩ = g ⟨6, by decide⟩ := hpair ⟨6, by decide⟩ ⟨24, by decide⟩ (by decide)
    have h23 : g ⟨23, by decide⟩ = g ⟨7, by decide⟩ := hpair ⟨7, by decide⟩ ⟨23, by decide⟩ (by decide)
    have h22 : g ⟨22, by decide⟩ = g ⟨8, by decide⟩ := hpair ⟨8, by decide⟩ ⟨22, by decide⟩ (by decide)
    have h21 : g ⟨21, by decide⟩ = g ⟨9, by decide⟩ := hpair ⟨9, by decide⟩ ⟨21, by decide⟩ (by decide)
    have h15 : g ⟨15, by decide⟩ = g ⟨10, by decide⟩ := hpair ⟨10, by decide⟩ ⟨15, by decide⟩ (by decide)
    have h19 : g ⟨19, by decide⟩ = g ⟨11, by decide⟩ := hpair ⟨11, by decide⟩ ⟨19, by decide⟩ (by decide)
    have h18 : g ⟨18, by decide⟩ = g ⟨12, by decide⟩ := hpair ⟨12, by decide⟩ ⟨18, by decide⟩ (by decide)
    have h17 : g ⟨17, by decide⟩ = g ⟨13, by decide⟩ := hpair ⟨13, by decide⟩ ⟨17, by decide⟩ (by decide)
    have h16 : g ⟨16, by decide⟩ = g ⟨14, by decide⟩ := hpair ⟨14, by decide⟩ ⟨16, by decide⟩ (by decide)
    rw [h24, Fin.sum_univ_def]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, List.finRange,
      List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    dsimp only [Fin.succ, Fin.val_zero, Fin.val_succ, halfShiftsNat, getDNat] at *
    linarith
  have hbij : (∑ u ∈ Finset.univ.erase (0 : F2), f u) =
      ∑ i ∈ (Finset.univ : Finset (Fin 25)).erase ⟨0, by decide⟩, f (f2OfNat i.val) := by
    refine Finset.sum_bij (fun u _ => ⟨natOfF2 u, natOfF2_lt u⟩) (fun u hu => ?_) (fun u1 _ u2 _ h => ?_)
      (fun i hi => ⟨f2OfNat i.val, ?_, ?_⟩) (fun u _ => by rw [f2OfNat_natOfF2])
    · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hu).1 ?_, Finset.mem_univ _⟩
      apply natOfF2_inj; have h0' := Fin.mk.inj h0; exact h0'.trans (by decide : (0 : Nat) = natOfF2 0)
    · exact natOfF2_inj (Fin.mk.inj h)
    · refine Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      apply Fin.ext; rw [← natOfF2_f2OfNat i.val i.isLt, h0]; decide
    · apply Fin.ext; exact natOfF2_f2OfNat i.val i.isLt
  rw [hbij, ← Fin.sum_univ_eq_sum_range (fun k => f (f2OfNat (getDNat halfShiftsNat k))) 12]
  refine hfin (fun i => f (f2OfNat i.val)) fun i => ?_
  have hsub : f2OfNat (subF2Nat 0 i.val) = -(f2OfNat i.val) := by
    have : ∀ a : Fin 25, f2OfNat (subF2Nat 0 a.val) = -(f2OfNat a.val) := by decide
    exact this i
  rw [hsub, hneg]
private lemma Bval_gShift_neg (ψ : F2 → ℂ) (u : F2) :
    Bval (gShift ψ (-u)) = Bval (gShift ψ u) := by
  unfold Bval gShift
  exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma extraG_gShift_neg (ψ : F2 → ℂ) (u : F2) :
    extraG (gShift ψ (-u)) = extraG (gShift ψ u) := by
  have hrel : ∀ x : F2, gShift ψ (-u) x = star (gShift ψ u (x + -u)) := fun x => by
    unfold gShift; rw [neg_add_cancel_right, star_mul, star_star, mul_comm]
  have hac : ∀ h : F2, ‖ac (gShift ψ (-u)) h‖ ^ 2 = ‖ac (gShift ψ u) h‖ ^ 2 := fun h => by
    have hst : ac (gShift ψ (-u)) h = star (ac (gShift ψ u) h) := by
      unfold ac; rw [star_sum]
      exact Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => by
        change gShift ψ (-u) (x + h) * star (gShift ψ (-u) x) =
          star (gShift ψ u ((x + -u) + h) * star (gShift ψ u (x + -u)))
        rw [hrel (x + h), hrel x, star_mul, star_star, add_right_comm, mul_comm]
    rw [hst, norm_star]
  unfold extraG; exact Finset.sum_congr rfl fun h _ => hac h
private lemma purity_eq_halfShifts (ψ : F2 → ℂ) :
    purity ψ = P4 ψ + 2 * ∑ k ∈ Finset.range 12,
      (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
       2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
       extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
  rw [purity_eq_Q_add_extra]
  unfold Q
  have hP2 : P2 ψ ^ 2 = P4 ψ + ∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u) := by
    linarith [sum_Bval_gShift ψ]
  rw [hP2]
  have hcomb :
      (∑ u ∈ Finset.univ.erase (0 : F2), Bval (gShift ψ u)) +
      2 * (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2) +
      (∑ u ∈ Finset.univ.erase (0 : F2), extraG (gShift ψ u)) =
      ∑ u ∈ Finset.univ.erase (0 : F2), (Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hneg : ∀ u : F2,
      Bval (gShift ψ (-u)) + 2 * autocorr ψ (-u) ^ 2 + extraG (gShift ψ (-u)) =
      Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u) := fun u => by
    rw [Bval_gShift_neg, autocorr_neg, extraG_gShift_neg]
  linarith [hcomb, sum_erase_zero_eq_two_halfShifts
    (fun u => Bval (gShift ψ u) + 2 * autocorr ψ u ^ 2 + extraG (gShift ψ u)) hneg]
private def mkShTbl (pts : List Nat) : List (List Nat) :=
  pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)
private lemma getSh_mkShTbl (pts : List Nat) (i j : Nat)
    (hi : i < pts.length) (hj : j < pts.length) :
    ((mkShTbl pts).getD i []).getD j 0 = hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) := by
  unfold mkShTbl
  have hi' : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hi]
  have hj' : j < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hj',
    List.getElem_map, getDNat_eq_getElem pts i hi, getDNat_eq_getElem pts j hj]
private def mkEkCnt (shTbl : List (List Nat)) : List Nat :=
  (List.range 12).map fun k =>
    (List.range 13).foldl (fun acc i =>
      (List.range (13 - (i + 1))).foldl (fun acc2 d =>
        let j := i + 1 + d
        if (shTbl.getD i []).getD j 99 == k then acc2 + 1 else acc2) acc) 0
private def mkDegTbl (shTbl : List (List Nat)) : List (List Nat) :=
  (List.range 12).map fun k =>
    (List.range 13).map fun i =>
      (List.range 13).foldl (fun acc j =>
        if i != j && (shTbl.getD i []).getD j 99 == k then acc + 1 else acc) 0
private lemma foldl_nat_add_eq_sum {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
private lemma mkDegTbl_spec (pts : List Nat) (hlen : pts.length = 13) (k i : Nat)
    (hk : k < 12) (hi : i < 13) :
    ((mkDegTbl (mkShTbl pts)).getD k []).getD i 0 =
      ∑ j ∈ Finset.range 13,
        if i ≠ j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then 1 else 0 := by
  unfold mkDegTbl
  have hk' : k < ((List.range 12).map fun k => (List.range 13).map fun i =>
      (List.range 13).foldl (fun acc j => if i != j && ((mkShTbl pts).getD i []).getD j 99 == k then acc + 1 else acc) 0).length := by simp [hk]
  have hi' : i < ((List.range 13).map fun i =>
      (List.range 13).foldl (fun acc j => if i != j && ((mkShTbl pts).getD i []).getD j 99 == k then acc + 1 else acc) 0).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hk', List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range]
  have hfeq : (fun acc j => if i != j && ((mkShTbl pts).getD i []).getD j 99 == k then acc + 1 else acc) =
      (fun acc j => acc + (if i != j && ((mkShTbl pts).getD i []).getD j 99 == k then 1 else 0)) :=
    funext fun a => funext fun b => by split_ifs <;> omega
  rw [hfeq, foldl_nat_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj13 : j < 13 := Finset.mem_range.mp hj
  have hget : ((mkShTbl pts).getD i []).getD j 99 = hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) := by
    have h1 := getSh_mkShTbl pts i j (by omega) (by omega)
    have h2 : ((mkShTbl pts).getD i []).getD j 99 = ((mkShTbl pts).getD i []).getD j 0 := by
      unfold mkShTbl
      have hi1 : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hlen, hi]
      have hj1 : j < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hlen, hj13]
      rw [List.getD_eq_getElem _ _ hi1, List.getElem_map, List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj1]
    rw [h2, h1]
  rw [hget]
  by_cases h1 : i = j <;> by_cases h2 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k <;> simp [h1, h2]
private lemma mkEkCnt_spec (pts : List Nat) (hlen : pts.length = 13) (k : Nat) (hk : k < 12) :
    getDNat (mkEkCnt (mkShTbl pts)) k =
      ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
        if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then 1 else 0 := by
  rw [getDNat_eq_getElem _ k (by simp [mkEkCnt, hk])]
  unfold mkEkCnt
  rw [List.getElem_map, List.getElem_range]
  have hinner : ∀ i acc,
      (List.range (13 - (i + 1))).foldl (fun acc2 d =>
        if ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 == k then acc2 + 1 else acc2) acc =
      acc + ∑ d ∈ Finset.range (13 - (i + 1)),
        if ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 == k then 1 else 0 := by
    intro i acc
    have hfeq : (fun acc2 d => if ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 == k then acc2 + 1 else acc2) =
        (fun acc2 d => acc2 + if ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 == k then 1 else 0) :=
      funext fun a => funext fun d => by split_ifs <;> omega
    rw [hfeq, foldl_nat_add_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp_rw [hinner]
  rw [foldl_nat_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi13 : i < 13 := Finset.mem_range.mp hi
  have hfil : (∑ j ∈ Finset.range 13, if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then 1 else 0) =
      ∑ j ∈ (Finset.range 13).filter (fun j => i < j),
        if hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then 1 else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => by by_cases h1 : i < j <;> simp [h1]
  rw [hfil]
  refine Finset.sum_bij (fun d _ => i + 1 + d) (fun d hd => ?_) (fun a _ b _ h => by omega)
    (fun j hj => ⟨j - (i + 1), ?_, by simp only [Finset.mem_filter, Finset.mem_range] at hj; omega⟩)
    (fun d hd => ?_)
  · simp only [Finset.mem_range] at hd; simp only [Finset.mem_filter, Finset.mem_range]; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · have hdlt : i + 1 + d < 13 := by have := Finset.mem_range.mp hd; omega
    have hget : ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 =
        hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts (i + 1 + d))) := by
      have h1 := getSh_mkShTbl pts i (i + 1 + d) (by omega) (by omega)
      have h2 : ((mkShTbl pts).getD i []).getD (i + 1 + d) 99 = ((mkShTbl pts).getD i []).getD (i + 1 + d) 0 := by
        unfold mkShTbl
        have hi1 : i < (pts.map fun x => pts.map fun y => hshiftOfDiff (subF2Nat x y)).length := by simp [hlen, hi13]
        have hj1 : i + 1 + d < (pts.map fun y => hshiftOfDiff (subF2Nat pts[i] y)).length := by simp [hlen, hdlt]
        rw [List.getD_eq_getElem _ _ hi1, List.getElem_map, List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj1]
      rw [h2, h1]
    rw [hget]; by_cases he : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts (i + 1 + d))) = k <;> simp [he]
private lemma autocorr_and_Bval_on_pts (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 13)
    (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (k : Nat) (hk : k < 12) :
    (autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
        if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2 * ‖ψ (f2OfNat (getDNat pts j))‖ ^ 2 else 0) ∧
    (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
        if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
          (‖ψ (f2OfNat (getDNat pts i))‖ ^ 2) ^ 2 * (‖ψ (f2OfNat (getDNat pts j))‖ ^ 2) ^ 2 else 0) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let u := f2OfNat (getDNat halfShiftsNat k)
  have hu_ne : u ≠ 0 := by
    have : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ 0 := by decide
    exact this ⟨k, hk⟩
  have h2u_ne : u ≠ -u := by
    have : ∀ c : Fin 12, f2OfNat (getDNat halfShiftsNat c.val) ≠ -(f2OfNat (getDNat halfShiftsNat c.val)) := by decide
    exact this ⟨k, hk⟩
  have hgen : ∀ (f : F2 → ℝ), (∀ x : F2, x ∉ setOfPts pts → f x = 0) →
      (∑ x : F2, f (x + u) * f x) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
    intro f hf
    let E := setOfPts pts
    have h1 : (∑ x : F2, f (x + u) * f x) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by
      have hsub : ∑ x : F2, f (x + u) * f x = ∑ x ∈ E, f (x + u) * f x := by
        symm; exact Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hf x hx]
      rw [hsub]; refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxu : x + u ∈ E
      · rw [Finset.sum_eq_single (x + u)]
        · simp
        · intro y _ hy; rw [if_neg hy]
        · intro hn; exact absurd hxu hn
      · rw [hf _ hxu, zero_mul]; symm
        exact Finset.sum_eq_zero fun y hy => by rw [if_neg (fun heq => hxu (by rw [← heq]; exact hy))]
    have h2 : 2 * (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
        ∑ x ∈ E, ∑ y ∈ E, if y = x + u ∨ x = y + u then f x * f y else 0 := by
      have hswap : (∑ x ∈ E, ∑ y ∈ E, if x = y + u then f x * f y else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0 := by rw [Finset.sum_comm]
      have hcomm : (∑ x ∈ E, ∑ y ∈ E, if y = x + u then f y * f x else 0) =
          ∑ x ∈ E, ∑ y ∈ E, if y = x + u then f x * f y else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      have hdisj : ∀ x y : F2, (if y = x + u ∨ x = y + u then f x * f y else 0) =
          (if y = x + u then f x * f y else 0) + (if x = y + u then f x * f y else 0) := by
        intro x y
        by_cases h1' : y = x + u <;> by_cases h2' : x = y + u
        · exfalso; apply h2u_ne
          have : u + u = 0 := by
            have := congrArg (· - x) h2'; rw [h1'] at this; simpa [add_assoc] using this.symm
          exact eq_neg_of_add_eq_zero_left this
        · rw [if_pos (Or.inl h1'), if_pos h1', if_neg h2', add_zero]
        · rw [if_pos (Or.inr h2'), if_neg h1', if_pos h2', zero_add]
        · simp only [h1', h2', or_self, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hdisj x y]
      simp_rw [Finset.sum_add_distrib, hswap, hcomm]; ring
    have h3 : (∑ x ∈ E, ∑ y ∈ E, if y = x + u ∨ x = y + u then f x * f y else 0) =
        2 * ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then
            f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
      dsimp only [E]
      rw [sum_setOfPts pts hnd hlt]
      simp_rw [sum_setOfPts pts hnd hlt, hlen]
      have hiff : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13,
          (if f2OfNat (getDNat pts j) = f2OfNat (getDNat pts i) + u ∨
              f2OfNat (getDNat pts i) = f2OfNat (getDNat pts j) + u
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          (if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) +
          (if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
           then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) := by
        intro i hi j hj
        have hi13 : i < 13 := Finset.mem_range.mp hi
        have hj13 : j < 13 := Finset.mem_range.mp hj
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by omega))
        by_cases hij : i = j
        · subst hij
          have hno : ¬(f2OfNat (getDNat pts i) = f2OfNat (getDNat pts i) + u) := fun h =>
            hu_ne (by have := congrArg (· - f2OfNat (getDNat pts i)) h; simpa using this.symm)
          simp [hno]
        · have hneF : f2OfNat (getDNat pts i) ≠ f2OfNat (getDNat pts j) := fun heq => by
            have := congrArg natOfF2 heq
            rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj, getDNat_eq_getElem pts i (by omega),
              getDNat_eq_getElem pts j (by omega)] at this
            exact hij ((List.Nodup.getElem_inj_iff hnd).mp this)
          have hsp := hshiftOfDiff_spec (f2OfNat (getDNat pts i)) (f2OfNat (getDNat pts j)) hneF k hk
          rw [natOfF2_f2OfNat _ hli, natOfF2_f2OfNat _ hlj] at hsp
          rcases lt_trichotomy i j with hlt' | rfl | hgt'
          · rw [if_neg (by omega : ¬(j < i ∧ _)), add_zero]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            · rw [if_pos (hsp.mp hsh), if_pos ⟨hlt', hsh⟩]
            · rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
          · exact absurd rfl hij
          · rw [if_neg (by omega : ¬(i < j ∧ _)), zero_add]
            by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
            · rw [if_pos (hsp.mp hsh), if_pos ⟨hgt', hsh⟩]
            · rw [if_neg (fun hc => hsh (hsp.mpr hc)), if_neg (fun hc => hsh hc.2)]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hiff i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw2 : (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0) =
          ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          then f (f2OfNat (getDNat pts i)) * f (f2OfNat (getDNat pts j)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli : getDNat pts i < 25 := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj : getDNat pts j < 25 := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]; split_ifs <;> ring
      rw [hsw2]; ring
    linarith
  refine ⟨?_, ?_⟩
  · exact hgen (fun x => ‖ψ x‖ ^ 2) fun x hx => by simp [hsupp x hx]
  · have hB : Bval (gShift ψ u) = ∑ x : F2, (‖ψ (x + u)‖ ^ 2) ^ 2 * (‖ψ x‖ ^ 2) ^ 2 := by
      unfold Bval gShift; refine Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]; ring
    rw [hB]
    exact hgen (fun x => (‖ψ x‖ ^ 2) ^ 2) fun x hx => by simp [hsupp x hx]
private def dotDense : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => a * b + dotDense xs ys
private lemma dotDense_comm (xs ys : List Int) : dotDense xs ys = dotDense ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih => cases ys with | nil => rfl | cons b ys => simp only [dotDense, ih ys, mul_comm]
private lemma dotDense_eq_sum_range (xs ys : List Int) (K : Nat)
    (hx : xs.length ≤ K) (hy : ys.length ≤ K) :
    dotDense xs ys = ∑ r ∈ Finset.range K, xs.getD r 0 * ys.getD r 0 := by
  induction K generalizing xs ys with
  | zero => have h1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h1; simp [dotDense]
  | succ K ih =>
    cases xs with
    | nil => simp [dotDense]
    | cons a xs =>
      cases ys with
      | nil => simp [dotDense]
      | cons b ys =>
        simp only [List.length_cons] at hx hy
        simp only [dotDense, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
          ih xs ys (by omega) (by omega), add_comm]
private lemma copos_diag_dom_nonneg (n : Nat) (R : Nat → Nat → ℝ)
    (hsym : ∀ a < n, ∀ b < n, R a b = R b a)
    (hdd : ∀ a < n, ∑ b ∈ (Finset.range n).erase a, (if R a b < 0 then -R a b else 0) ≤ R a a)
    (q : Nat → ℝ) (hq : ∀ a < n, 0 ≤ q a) :
    0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, R a b * q a * q b := by
  have hterm : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n,
      (if a = b then R a a * q a ^ 2
       else -((if R a b < 0 then -R a b else 0) * (q a ^ 2 + q b ^ 2) / 2)) ≤ R a b * q a * q b := by
    intro a ha b hb
    have hqa : 0 ≤ q a := hq a (Finset.mem_range.mp ha)
    have hqb : 0 ≤ q b := hq b (Finset.mem_range.mp hb)
    by_cases hab : a = b
    · subst hab; simp [sq]; linarith
    · simp only [hab, ↓reduceIte]
      by_cases hneg : R a b < 0
      · simp only [hneg, ↓reduceIte]; nlinarith [sq_nonneg (q a - q b)]
      · simp only [hneg, ↓reduceIte, zero_mul, zero_div, neg_zero]
        have hpos : 0 ≤ R a b := not_lt.mp hneg; positivity
  have hsum_le := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm a ha b hb
  have hsplit :
      (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
        if a = b then R a a * q a ^ 2
        else -((if R a b < 0 then -R a b else 0) * (q a ^ 2 + q b ^ 2) / 2)) =
      ∑ a ∈ Finset.range n, (R a a - ∑ b ∈ (Finset.range n).erase a, (if R a b < 0 then -R a b else 0)) * q a ^ 2 := by
    let negR : Nat → Nat → ℝ := fun a b => if R a b < 0 then -R a b else 0
    have hneg_sym : ∀ a ∈ Finset.range n, ∀ b ∈ Finset.range n, negR a b = negR b a := fun a ha b hb => by
      dsimp only [negR]; rw [hsym a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)]
    have hinner : ∀ a ∈ Finset.range n,
        (∑ b ∈ Finset.range n, if a = b then R a a * q a ^ 2 else -(negR a b * (q a ^ 2 + q b ^ 2) / 2)) =
        R a a * q a ^ 2 - (1 / 2 : ℝ) * (∑ b ∈ (Finset.range n).erase a, negR a b) * q a ^ 2 -
          (1 / 2 : ℝ) * ∑ b ∈ (Finset.range n).erase a, negR a b * q b ^ 2 := by
      intro a ha
      rw [← Finset.add_sum_erase (Finset.range n) _ ha, if_pos rfl]
      have hrest : ∑ b ∈ (Finset.range n).erase a,
          (if a = b then R a a * q a ^ 2 else -(negR a b * (q a ^ 2 + q b ^ 2) / 2)) =
          ∑ b ∈ (Finset.range n).erase a, (-(1 / 2 : ℝ) * (negR a b * q a ^ 2) + -(1 / 2 : ℝ) * (negR a b * q b ^ 2)) :=
        Finset.sum_congr rfl fun b hb => by simp only [Ne.symm (Finset.mem_erase.mp hb).1, ↓reduceIte]; ring
      rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hsym_sum :
        (∑ a ∈ Finset.range n, (1 / 2 : ℝ) * ∑ b ∈ (Finset.range n).erase a, negR a b * q b ^ 2) =
          ∑ a ∈ Finset.range n, (1 / 2 : ℝ) * (∑ b ∈ (Finset.range n).erase a, negR a b) * q a ^ 2 := by
      have h1 : ∀ a ∈ Finset.range n, (∑ b ∈ (Finset.range n).erase a, negR a b * q b ^ 2) =
          ∑ b ∈ Finset.range n, if a ≠ b then negR a b * q b ^ 2 else 0 := by
        intro a ha; rw [← Finset.add_sum_erase (Finset.range n) _ ha]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun b hb => by simp [Ne.symm (Finset.mem_erase.mp hb).1]
      rw [← Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range n, (if a ≠ b then negR a b * q b ^ 2 else 0) =
          ∑ b ∈ Finset.range n, (∑ a ∈ (Finset.range n).erase b, negR b a) * q b ^ 2 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.add_sum_erase (Finset.range n) _ hb]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha => by
          have hne := (Finset.mem_erase.mp ha).1; simp only [hne, not_false_eq_true, ↓reduceIte]
          rw [hneg_sym a (Finset.mem_erase.mp ha).2 b hb]
      rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsym_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hnn : 0 ≤ ∑ a ∈ Finset.range n, (R a a - ∑ b ∈ (Finset.range n).erase a, (if R a b < 0 then -R a b else 0)) * q a ^ 2 :=
    Finset.sum_nonneg fun a ha => mul_nonneg (sub_nonneg.mpr (hdd a (Finset.mem_range.mp ha))) (sq_nonneg _)
  linarith
private def q25Base (p1000 th tk : List Nat) (Sm : Nat)
    (ekCnt : List Nat) (shTbl : List (List Nat)) (a b : Nat) : Int :=
  let oneA : Int := if a < 13 then 1 else 2
  let oneB : Int := if b < 13 then 1 else 2
  let smI : Int := (Sm : Int)
  (-196) * smI * oneA * oneB +
    (if a == b then
      if a < 13 then 2500 * smI
      else
        (let k := a - 13
         10000 * smI + 5 * (getDNat th k : Int) * (getDNat p1000 k : Int) + 2 * (getDNat tk k : Int))
    else if a < 13 && b < 13 then
      (let k := (shTbl.getD a []).getD b 0
       2500 * smI - 625 * (getDNat th k : Int) - (getDNat tk k : Int) * (getDNat ekCnt k : Int))
    else 0)
private def sumU25 (degTbl : List (List Nat)) (a b : Nat) : List (Nat × Nat × Nat) → Int
  | [] => 0
  | (r, k, u) :: rest =>
    if a == r || b == r then
      let ui : Int := (u : Int)
      let add1 : Int :=
        if a == r then
          if b < 13 then -(ui * ((degTbl.getD k []).getD b 0 : Int))
          else if b == 13 + k then 2 * ui else 0
        else 0
      let add2 : Int :=
        if b == r then
          if a < 13 then -(ui * ((degTbl.getD k []).getD a 0 : Int))
          else if a == 13 + k then 2 * ui else 0
        else 0
      (add1 + add2) + sumU25 degTbl a b rest
    else sumU25 degTbl a b rest
private def q25Entry (p1000 th tk : List Nat) (U : List (Nat × Nat × Nat)) (Sm : Nat)
    (ekCnt : List Nat) (degTbl : List (List Nat)) (shTbl : List (List Nat)) (a b : Nat) : Int :=
  q25Base p1000 th tk Sm ekCnt shTbl a b + sumU25 degTbl a b U
private lemma q25Entry_eq_foldl (p1000 th tk : List Nat) (U : List (Nat × Nat × Nat)) (Sm : Nat)
    (ekCnt : List Nat) (degTbl shTbl : List (List Nat)) (a b : Nat) :
    q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b =
    U.foldl (fun acc (r, k, u) =>
      let ui : Int := (u : Int)
      let add1 : Int := if a == r then if b < 13 then -(ui * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * ui else 0 else 0
      let add2 : Int := if b == r then if a < 13 then -(ui * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * ui else 0 else 0
      acc + add1 + add2) (q25Base p1000 th tk Sm ekCnt shTbl a b) := by
  have haux : ∀ (l : List (Nat × Nat × Nat)) (init : Int),
      init + sumU25 degTbl a b l =
      l.foldl (fun acc (r, k, u) =>
        let ui : Int := (u : Int)
        let add1 : Int := if a == r then if b < 13 then -(ui * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * ui else 0 else 0
        let add2 : Int := if b == r then if a < 13 then -(ui * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * ui else 0 else 0
        acc + add1 + add2) init := by
    intro l; induction l with
    | nil => intro init; simp [sumU25]
    | cons x xs ih =>
      intro init; rcases x with ⟨r, k, u⟩
      simp only [List.foldl_cons, sumU25]
      by_cases hab : (a == r || b == r) = true
      · rw [if_pos hab, ← add_assoc, ih]; congr 1; ring
      · have hf : (a == r || b == r) = false := Bool.eq_false_iff.mpr hab
        simp only [Bool.or_eq_false_iff] at hf
        rw [if_neg hab, hf.1, hf.2]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih init
  exact haux U _
private def q25c (pts p1000 th tk : List Nat) (U : List (Nat × Nat × Nat)) (Sm SL : Nat)
    (L : List (List Int)) : Bool :=
  ptsValid pts && pts.length == 13 && Sm > 0 && SL > 0 &&
  th.length == 12 && th.all (fun x => x <= Sm) &&
  U.all (fun (r, k, _) => r < 25 && k < 12) &&
  let shTbl := mkShTbl pts
  let ekCnt := mkEkCnt shTbl
  let degTbl := mkDegTbl shTbl
  let SL2 : Int := (SL : Int) * (SL : Int)
  allRangeBool 25 0 fun a =>
    let la := L.getD a []
    let diag : Int := SL2 * q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a a - dotDense la la
    let negOff : Int := sumRangeInt 25 0 (fun b =>
      if a == b then 0
      else
        let r : Int := SL2 * q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b - dotDense la (L.getD b [])
        if r < 0 then -r else 0) 0
    diag >= negOff
private lemma q25Entry_symm (pts p1000 th tk : List Nat) (U : List (Nat × Nat × Nat)) (Sm : Nat)
    (hvalid : ptsValid pts = true) (hlen : pts.length = 13) (a b : Nat) (ha : a < 25) (hb : b < 25) :
    let shTbl := mkShTbl pts
    q25Entry p1000 th tk U Sm (mkEkCnt shTbl) (mkDegTbl shTbl) shTbl a b =
    q25Entry p1000 th tk U Sm (mkEkCnt shTbl) (mkDegTbl shTbl) shTbl b a := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, _⟩
  dsimp only; rw [q25Entry_eq_foldl, q25Entry_eq_foldl]
  have hbase : q25Base p1000 th tk Sm (mkEkCnt (mkShTbl pts)) (mkShTbl pts) a b =
      q25Base p1000 th tk Sm (mkEkCnt (mkShTbl pts)) (mkShTbl pts) b a := by
    unfold q25Base; dsimp only
    by_cases hab : a = b
    · subst hab; rfl
    · have hne1 : (a == b) = false := beq_false_of_ne hab
      have hne2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
      by_cases ha13 : a < 13 <;> by_cases hb13 : b < 13
      · simp only [ha13, hb13, decide_true, Bool.and_self, ↓reduceIte]
        rw [getSh_mkShTbl pts a b (by omega) (by omega), getSh_mkShTbl pts b a (by omega) (by omega),
          hshiftOfDiff_symm _ _ (hlt _ (getDNat_mem pts a (by omega))) (hlt _ (getDNat_mem pts b (by omega)))]
      · simp [ha13, hb13]
      · simp [ha13, hb13]
      · simp [ha13, hb13]
  have hfold : ∀ (l : List (Nat × Nat × Nat)) (i1 i2 : Int), i1 = i2 →
      l.foldl (fun acc (r, k, u) =>
        let ui : Int := (u : Int)
        let add1 : Int := if a == r then if b < 13 then -(ui * (((mkDegTbl (mkShTbl pts)).getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * ui else 0 else 0
        let add2 : Int := if b == r then if a < 13 then -(ui * (((mkDegTbl (mkShTbl pts)).getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * ui else 0 else 0
        acc + add1 + add2) i1 =
      l.foldl (fun acc (r, k, u) =>
        let ui : Int := (u : Int)
        let add1 : Int := if b == r then if a < 13 then -(ui * (((mkDegTbl (mkShTbl pts)).getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * ui else 0 else 0
        let add2 : Int := if a == r then if b < 13 then -(ui * (((mkDegTbl (mkShTbl pts)).getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * ui else 0 else 0
        acc + add1 + add2) i2 := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons x xs ih =>
      intro i1 i2 heq; rcases x with ⟨r, k, u⟩
      simp only [List.foldl_cons]; apply ih; subst heq; ring
  exact hfold U _ _ hbase
private lemma q25_U_le (degTbl : List (List Nat)) (p Ak : Nat → ℝ)
    (hAMGM : ∀ k < 12, (∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2) - 2 * Ak k ≥ 0)
    (hAk_nn : ∀ k < 12, 0 ≤ Ak k)
    (l : List (Nat × Nat × Nat)) (init : Nat → Nat → Int)
    (hl : ∀ x ∈ l, x.1 < 25 ∧ x.2.1 < 12) :
    let q : Nat → ℝ := fun a => if a < 13 then p a ^ 2 else Ak (a - 13)
    (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
      ((l.foldl (fun acc (r, k, u) =>
        let ui : Int := (u : Int)
        let add1 : Int := if a == r then if b < 13 then -(ui * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * ui else 0 else 0
        let add2 : Int := if b == r then if a < 13 then -(ui * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * ui else 0 else 0
        acc + add1 + add2) (init a b) : Int) : ℝ) * q a * q b) ≤
    ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((init a b : Int) : ℝ) * q a * q b := by
  intro q
  have hq_nn : ∀ a < 25, 0 ≤ q a := fun a ha => by
    dsimp only [q]; split_ifs with h13
    · exact sq_nonneg _
    · exact hAk_nn (a - 13) (by omega)
  induction l generalizing init with
  | nil => exact le_refl _
  | cons x xs ih =>
    rcases x with ⟨r, k, u⟩
    have hrk := hl (r, k, u) (List.mem_cons_self ..)
    have h1 := ih (fun a b => init a b +
      (if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0) +
      (if b == r then if a < 13 then -((u : Int) * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * (u : Int) else 0 else 0))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine le_trans h1 ?_
    have hhalf :
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) =
        -(u : ℝ) * q r * ((∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2) - 2 * Ak k) := by
      have hpull : ∀ a ∈ Finset.range 25,
          (∑ b ∈ Finset.range 25,
            ((if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) =
          if a = r then
            q r * ∑ b ∈ Finset.range 25,
              ((if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 : Int) : ℝ) * q b
          else 0 := by
        intro a _
        by_cases har : a = r
        · subst har; simp only [beq_self_eq_true, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        · simp [har]
      rw [Finset.sum_congr rfl hpull, Finset.sum_ite_eq' (Finset.range 25) r,
        if_pos (Finset.mem_range.mpr hrk.1), show (25 : Nat) = 13 + 12 by rfl, Finset.sum_range_add]
      have hleft : (∑ b ∈ Finset.range 13,
          ((if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 : Int) : ℝ) * q b) =
          -(u : ℝ) * ∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hi13 : i < 13 := Finset.mem_range.mp hi
        simp only [hi13, ↓reduceIte, q]; push_cast; ring
      have hright : (∑ j ∈ Finset.range 12,
          ((if 13 + j < 13 then -((u : Int) * ((degTbl.getD k []).getD (13 + j) 0 : Int)) else if 13 + j == 13 + k then 2 * (u : Int) else 0 : Int) : ℝ) * q (13 + j)) =
          2 * (u : ℝ) * Ak k := by
        rw [Finset.sum_eq_single k]
        · have hge : ¬(13 + k < 13) := by omega
          simp only [hge, ↓reduceIte, beq_self_eq_true, q, Nat.add_sub_cancel_left]; push_cast; ring
        · intro j _ hjk
          have hge : ¬(13 + j < 13) := by omega
          have hne : (13 + j == 13 + k) = false := beq_false_of_ne (by omega)
          simp [hge, hne]
        · intro hn; exact absurd (Finset.mem_range.mpr hrk.2) hn
      rw [hleft, hright]; ring
    have hsym2 :
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((if b == r then if a < 13 then -((u : Int) * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) =
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hexp :
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((init a b +
            (if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0) +
            (if b == r then if a < 13 then -((u : Int) * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * (u : Int) else 0 else 0) : Int) : ℝ) * q a * q b) =
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((init a b : Int) : ℝ) * q a * q b) +
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((if a == r then if b < 13 then -((u : Int) * ((degTbl.getD k []).getD b 0 : Int)) else if b == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) +
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((if b == r then if a < 13 then -((u : Int) * ((degTbl.getD k []).getD a 0 : Int)) else if a == 13 + k then 2 * (u : Int) else 0 else 0 : Int) : ℝ) * q a * q b) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    have hprod : 0 ≤ (u : ℝ) * q r * ((∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2) - 2 * Ak k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg u) (hq_nn r hrk.1)) (hAMGM k hrk.2)
    rw [hexp, hsym2, hhalf]; linarith
private lemma q25_base_eval (pts p1000 th tk : List Nat) (Sm : Nat)
    (hvalid : ptsValid pts = true) (hlen : pts.length = 13)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let shTbl := mkShTbl pts
    let ekCnt := mkEkCnt shTbl
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    let Ak : Nat → ℝ := fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k))
    let Bk : Nat → ℝ := fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))
    let q : Nat → ℝ := fun a => if a < 13 then p a ^ 2 else Ak (a - 13)
    (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((q25Base p1000 th tk Sm ekCnt shTbl a b : Int) : ℝ) * q a * q b) =
    -196 * (Sm : ℝ) + 2500 * (Sm : ℝ) * P4 ψ +
    ∑ k ∈ Finset.range 12,
      ((10000 * (Sm : ℝ) + 5 * (getDNat th k : ℝ) * (getDNat p1000 k : ℝ) + 2 * (getDNat tk k : ℝ)) * Ak k ^ 2 +
       (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl ekCnt p Ak Bk q
  have hP2_pts : P2 ψ = ∑ i ∈ Finset.range 13, p i ^ 2 := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 2 = P2 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  have hP4_pts : P4 ψ = ∑ i ∈ Finset.range 13, (p i ^ 2) ^ 2 := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [p]; ring
  have hone_q : ∑ a ∈ Finset.range 25, (if a < 13 then (1 : ℝ) else 2) * q a = 1 := by
    have h1 : (∑ i ∈ Finset.range 13, (if i < 13 then (1 : ℝ) else 2) * q i) = ∑ i ∈ Finset.range 13, p i ^ 2 :=
      Finset.sum_congr rfl fun i hi => by have h := Finset.mem_range.mp hi; simp [q, h]
    have h2 : (∑ k ∈ Finset.range 12, (if 13 + k < 13 then (1 : ℝ) else 2) * q (13 + k)) =
        2 * ∑ k ∈ Finset.range 12, Ak k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
        have hge : ¬(13 + k < 13) := by omega
        simp [q, hge]
    rw [show (25 : Nat) = 13 + 12 by rfl, Finset.sum_range_add, h1, h2, ← hP2_pts,
      ← sum_erase_zero_eq_two_halfShifts (autocorr ψ) (autocorr_neg ψ), sum_autocorr_erase ψ hψ]
    ring
  have hterm : ∀ a ∈ Finset.range 25, ∀ b ∈ Finset.range 25,
      ((q25Base p1000 th tk Sm ekCnt shTbl a b : Int) : ℝ) * q a * q b =
      (-196 * (Sm : ℝ)) * (((if a < 13 then (1 : ℝ) else 2) * q a) * ((if b < 13 then (1 : ℝ) else 2) * q b)) +
      (if a = b then
        ((if a < 13 then 2500 * (Sm : Int)
          else 10000 * (Sm : Int) + 5 * (getDNat th (a - 13) : Int) * (getDNat p1000 (a - 13) : Int) + 2 * (getDNat tk (a - 13) : Int) : Int) : ℝ) * q a ^ 2
       else 0) +
      (if a ≠ b ∧ a < 13 ∧ b < 13 then
        ((2500 * (Sm : Int) - 625 * (getDNat th ((shTbl.getD a []).getD b 0) : Int) -
          (getDNat tk ((shTbl.getD a []).getD b 0) : Int) * (getDNat ekCnt ((shTbl.getD a []).getD b 0) : Int) : Int) : ℝ) * q a * q b
       else 0) := by
    intro a _ b _
    unfold q25Base; dsimp only
    rw [Int.cast_add]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a < 13 <;> simp only [ha, beq_self_eq_true, ne_eq, not_true_eq_false, false_and, ↓reduceIte] <;> push_cast <;> ring
    · have hbf : (a == b) = false := beq_false_of_ne hab
      by_cases ha : a < 13 <;> by_cases hb : b < 13 <;>
        simp only [hab, hbf, ha, hb, ne_eq, not_false_eq_true, decide_true, decide_false,
          Bool.false_eq_true, Bool.and_self, Bool.and_false, Bool.false_and, and_self, and_false, false_and, ↓reduceIte] <;>
        push_cast <;> ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
  simp_rw [Finset.sum_add_distrib]
  have hconst :
      (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
        (-196 * (Sm : ℝ)) * (((if a < 13 then (1 : ℝ) else 2) * q a) * ((if b < 13 then (1 : ℝ) else 2) * q b))) =
      -196 * (Sm : ℝ) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hone_q]; ring
  have hdiag :
      (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
        if a = b then
          ((if a < 13 then 2500 * (Sm : Int)
            else 10000 * (Sm : Int) + 5 * (getDNat th (a - 13) : Int) * (getDNat p1000 (a - 13) : Int) + 2 * (getDNat tk (a - 13) : Int) : Int) : ℝ) * q a ^ 2
        else 0) =
      2500 * (Sm : ℝ) * P4 ψ +
        ∑ k ∈ Finset.range 12, (10000 * (Sm : ℝ) + 5 * (getDNat th k : ℝ) * (getDNat p1000 k : ℝ) + 2 * (getDNat tk k : ℝ)) * Ak k ^ 2 := by
    have hd1 : (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
        if a = b then
          ((if a < 13 then 2500 * (Sm : Int)
            else 10000 * (Sm : Int) + 5 * (getDNat th (a - 13) : Int) * (getDNat p1000 (a - 13) : Int) + 2 * (getDNat tk (a - 13) : Int) : Int) : ℝ) * q a ^ 2
        else 0) =
        ∑ a ∈ Finset.range 25,
          ((if a < 13 then 2500 * (Sm : Int)
            else 10000 * (Sm : Int) + 5 * (getDNat th (a - 13) : Int) * (getDNat p1000 (a - 13) : Int) + 2 * (getDNat tk (a - 13) : Int) : Int) : ℝ) * q a ^ 2 :=
      Finset.sum_congr rfl fun a ha => by simp [ha]
    rw [hd1, show (25 : Nat) = 13 + 12 by rfl, Finset.sum_range_add]
    congr 1
    · rw [hP4_pts, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.mp hi; simp only [this, ↓reduceIte, q]; push_cast; ring
    · refine Finset.sum_congr rfl fun k _ => by
        have hge : ¬(13 + k < 13) := by omega
        simp only [hge, ↓reduceIte, q, Nat.add_sub_cancel_left]; push_cast; ring
  have hoff :
      (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
        if a ≠ b ∧ a < 13 ∧ b < 13 then
          ((2500 * (Sm : Int) - 625 * (getDNat th ((shTbl.getD a []).getD b 0) : Int) -
            (getDNat tk ((shTbl.getD a []).getD b 0) : Int) * (getDNat ekCnt ((shTbl.getD a []).getD b 0) : Int) : Int) : ℝ) * q a * q b
        else 0) =
      ∑ k ∈ Finset.range 12,
        (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k := by
    have hsub13 : ∀ f : Nat → Nat → ℝ,
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, if a ≠ b ∧ a < 13 ∧ b < 13 then f a b else 0) =
        ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, if a ≠ b then f a b else 0 := by
      intro f
      rw [show (25 : Nat) = 13 + 12 by rfl, Finset.sum_range_add]
      have hz1 : (∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range (13 + 12), if 13 + a ≠ b ∧ 13 + a < 13 ∧ b < 13 then f (13 + a) b else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega)]
      rw [hz1, add_zero]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha13 : a < 13 := Finset.mem_range.mp ha
      rw [Finset.sum_range_add]
      have hz2 : (∑ b ∈ Finset.range 12, if a ≠ 13 + b ∧ a < 13 ∧ 13 + b < 13 then f a (13 + b) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [if_neg (by omega)]
      rw [hz2, add_zero]
      refine Finset.sum_congr rfl fun b hb => by have hb13 : b < 13 := Finset.mem_range.mp hb; simp [ha13, hb13]
    rw [hsub13]
    let cB : Nat → Nat → ℝ := fun a b =>
      ((2500 * (Sm : Int) - 625 * (getDNat th ((shTbl.getD a []).getD b 0) : Int) -
        (getDNat tk ((shTbl.getD a []).getD b 0) : Int) * (getDNat ekCnt ((shTbl.getD a []).getD b 0) : Int) : Int) : ℝ)
    have hsp : ∀ a ∈ Finset.range 13, ∀ b ∈ Finset.range 13,
        (if a ≠ b then cB a b * q a * q b else 0) =
        (if a < b then cB a b * (p a ^ 2 * p b ^ 2) else 0) +
        (if b < a then cB a b * (p a ^ 2 * p b ^ 2) else 0) := by
      intro a ha b hb
      have ha13 := Finset.mem_range.mp ha; have hb13 := Finset.mem_range.mp hb
      rcases lt_trichotomy a b with hlt' | rfl | hgt'
      · rw [if_pos (ne_of_lt hlt'), if_pos hlt', if_neg (not_lt_of_gt hlt'), add_zero]
        dsimp only [q]; rw [if_pos ha13, if_pos hb13]; ring
      · simp
      · rw [if_pos (ne_of_gt hgt'), if_neg (not_lt_of_gt hgt'), if_pos hgt', zero_add]
        dsimp only [q]; rw [if_pos ha13, if_pos hb13]; ring
    have hsw : (∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, if b < a then cB a b * (p a ^ 2 * p b ^ 2) else 0) =
        ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, if a < b then cB a b * (p a ^ 2 * p b ^ 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      have ha13 := Finset.mem_range.mp ha; have hb13 := Finset.mem_range.mp hb
      have hsym_sh : (shTbl.getD b []).getD a 0 = (shTbl.getD a []).getD b 0 := by
        dsimp only [shTbl]
        rw [getSh_mkShTbl pts b a (by omega) (by omega), getSh_mkShTbl pts a b (by omega) (by omega),
          hshiftOfDiff_symm _ _ (hlt _ (getDNat_mem pts b (by omega))) (hlt _ (getDNat_mem pts a (by omega)))]
      dsimp only [cB]; rw [hsym_sh]; split_ifs <;> ring
    have hr13 : (∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, if a ≠ b then cB a b * q a * q b else 0) =
        2 * ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13, if a < b then cB a b * (p a ^ 2 * p b ^ 2) else 0 := by
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsp a ha b hb]
      simp_rw [Finset.sum_add_distrib]; rw [hsw]; ring
    rw [hr13]
    symm
    have hBk_exp : ∀ k ∈ Finset.range 12,
        (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k =
        ∑ a ∈ Finset.range 13, ∑ b ∈ Finset.range 13,
          if a < b ∧ (shTbl.getD a []).getD b 0 = k then
            2 * ((2500 * (Sm : Int) - 625 * (getDNat th k : Int) - (getDNat tk k : Int) * (getDNat ekCnt k : Int) : Int) : ℝ) * (p a ^ 2 * p b ^ 2)
          else 0 := by
      intro k hk
      dsimp only [Bk]; rw [(autocorr_and_Bval_on_pts pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have ha13 := Finset.mem_range.mp ha; have hb13 := Finset.mem_range.mp hb
      dsimp only [shTbl]; rw [getSh_mkShTbl pts a b (by omega) (by omega)]
      split_ifs <;> [push_cast; skip] <;> ring
    rw [Finset.sum_congr rfl hBk_exp, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha13 := Finset.mem_range.mp ha; have hb13 := Finset.mem_range.mp hb
    have hsh_lt : (shTbl.getD a []).getD b 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts a b (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD a []).getD b 0)]
    · by_cases hab : a < b
      · simp [hab, cB]; ring
      · simp [hab]
    · intro k _ hkne; rw [if_neg (fun hc => hkne hc.2.symm)]
    · intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hconst, hdiag, hoff]
  have hsum :
      (∑ k ∈ Finset.range 12, (10000 * (Sm : ℝ) + 5 * (getDNat th k : ℝ) * (getDNat p1000 k : ℝ) + 2 * (getDNat tk k : ℝ)) * Ak k ^ 2) +
      (∑ k ∈ Finset.range 12, (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k) =
      ∑ k ∈ Finset.range 12,
        ((10000 * (Sm : ℝ) + 5 * (getDNat th k : ℝ) * (getDNat p1000 k : ℝ) + 2 * (getDNat tk k : ℝ)) * Ak k ^ 2 +
         (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k) := by
    rw [← Finset.sum_add_distrib]
  linarith
private lemma q25_sound (pts p1000 th tk : List Nat) (U : List (Nat × Nat × Nat)) (Sm SL : Nat)
    (L : List (List Int)) (hchk : q25c pts p1000 th tk U Sm SL L = true)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (hshift : ∀ k < 12,
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  simp only [q25c, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hvalid, hlen⟩, hSm_pos⟩, hSL_pos⟩, hth_len⟩, hth_le⟩, hU_ok⟩, hall_a⟩
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let shTbl := mkShTbl pts
  let ekCnt := mkEkCnt shTbl
  let degTbl := mkDegTbl shTbl
  let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  let Ak : Nat → ℝ := fun k => autocorr ψ (f2OfNat (getDNat halfShiftsNat k))
  let Bk : Nat → ℝ := fun k => Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))
  let Exk : Nat → ℝ := fun k => extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))
  let q : Nat → ℝ := fun a => if a < 13 then p a ^ 2 else Ak (a - 13)
  have hAk_nn : ∀ k < 12, 0 ≤ Ak k := fun k _ => Finset.sum_nonneg fun _ _ => by positivity
  have hq_nn : ∀ a < 25, 0 ≤ q a := fun a ha => by
    dsimp only [q]; split_ifs
    · exact sq_nonneg _
    · exact hAk_nn (a - 13) (by omega)
  have hCS_k : ∀ k < 12, (getDNat ekCnt k : ℝ) * Bk k ≥ Ak k ^ 2 := by
    intro k hk
    have hAB := autocorr_and_Bval_on_pts pts hvalid hlen ψ hsupp k hk
    let Ek := ((Finset.range 13 ×ˢ Finset.range 13).filter fun ij : Nat × Nat =>
      ij.1 < ij.2 ∧ hshiftOfDiff (subF2Nat (getDNat pts ij.1) (getDNat pts ij.2)) = k)
    have hAk_eq : Ak k = ∑ ij ∈ Ek, p ij.1 * p ij.2 := by
      dsimp only [Ak, Ek]; rw [hAB.1, Finset.sum_filter, Finset.sum_product]
    have hBk_eq : Bk k = ∑ ij ∈ Ek, (p ij.1 * p ij.2) ^ 2 := by
      dsimp only [Bk, Ek]; rw [hAB.2, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hcard_eq : (getDNat ekCnt k : ℝ) = (Ek.card : ℝ) := by
      dsimp only [ekCnt, shTbl]; rw [mkEkCnt_spec pts hlen k hk]
      have hNat : (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then 1 else 0) = Ek.card := by
        dsimp only [Ek]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact_mod_cast hNat
    rw [hAk_eq, hBk_eq, hcard_eq]; exact sq_sum_le_card_mul_sum_sq
  have hAMGM_k : ∀ k < 12,
      (∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2) - 2 * Ak k ≥ 0 := by
    intro k hk
    have hAB := autocorr_and_Bval_on_pts pts hvalid hlen ψ hsupp k hk
    have hdeg_sum : (∑ i ∈ Finset.range 13, (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 + p j ^ 2 else 0 := by
      have h1 : ∀ i ∈ Finset.range 13,
          (((degTbl.getD k []).getD i 0 : Nat) : ℝ) * p i ^ 2 =
          ∑ j ∈ Finset.range 13,
            if i ≠ j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 else 0 := by
        intro i hi; dsimp only [degTbl, shTbl]
        rw [mkDegTbl_spec pts hlen k i hk (Finset.mem_range.mp hi), Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1]
      have hsp : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13,
          (if i ≠ j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 else 0) =
          (if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 else 0) +
          (if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 else 0) := by
        intro i _ j _
        rcases lt_trichotomy i j with hlt' | rfl | hgt'
        · by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          · simp [ne_of_lt hlt', hlt', not_lt_of_gt hlt', hsh]
          · simp [hsh]
        · simp
        · by_cases hsh : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
          · simp [ne_of_gt hgt', hgt', not_lt_of_gt hgt', hsh]
          · simp [hsh]
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]
      simp_rw [Finset.sum_add_distrib]
      have hsw : (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if j < i ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 else 0) =
          ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p j ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        have hli := hlt _ (getDNat_mem pts i (by have := Finset.mem_range.mp hi; omega))
        have hlj := hlt _ (getDNat_mem pts j (by have := Finset.mem_range.mp hj; omega))
        rw [hshiftOfDiff_symm _ _ hlj hli]
      rw [hsw, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hdeg_sum]; dsimp only [Ak]; rw [hAB.1, Finset.mul_sum]
    have hsub : (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i ^ 2 + p j ^ 2 else 0) -
        (∑ i ∈ Finset.range 13, 2 * ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then p i * p j else 0) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j ∧ hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k then (p i - p j) ^ 2 else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsub]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_refl 0]
  have hQ_le : (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
      ((q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b : Int) : ℝ) * q a * q b) ≤
      2500 * (Sm : ℝ) * (purity ψ - 49 / 625) := by
    simp_rw [q25Entry_eq_foldl]
    have h1 := q25_U_le degTbl p Ak hAMGM_k hAk_nn U (q25Base p1000 th tk Sm ekCnt shTbl) (fun x hx => hU_ok x hx)
    refine le_trans h1 ?_
    rw [q25_base_eval pts p1000 th tk Sm hvalid hlen ψ hψ hsupp, purity_eq_halfShifts ψ]
    have hsum_k_le :
        (∑ k ∈ Finset.range 12,
          ((10000 * (Sm : ℝ) + 5 * (getDNat th k : ℝ) * (getDNat p1000 k : ℝ) + 2 * (getDNat tk k : ℝ)) * Ak k ^ 2 +
           (5000 * (Sm : ℝ) - 1250 * (getDNat th k : ℝ) - 2 * (getDNat tk k : ℝ) * (getDNat ekCnt k : ℝ)) * Bk k)) ≤
        ∑ k ∈ Finset.range 12, 5000 * (Sm : ℝ) * (Bk k + 2 * Ak k ^ 2 + Exk k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk12 : k < 12 := Finset.mem_range.mp hk
      have hth_kR : (getDNat th k : ℝ) ≤ (Sm : ℝ) := by exact_mod_cast hth_le _ (getDNat_mem th k (by omega))
      have hth_nn : (0 : ℝ) ≤ (getDNat th k : ℝ) := Nat.cast_nonneg _
      have htk_nn : (0 : ℝ) ≤ (getDNat tk k : ℝ) := Nat.cast_nonneg _
      have hsh_k := hshift k hk12
      have hex_nn : 0 ≤ Exk k := extraG_nonneg _
      have hcs := hCS_k k hk12
      have hcomb1 : (getDNat th k : ℝ) * (5000 * Exk k + 1250 * Bk k - 5 * (getDNat p1000 k : ℝ) * Ak k ^ 2) ≥ 0 :=
        mul_nonneg hth_nn (by dsimp only [Exk, Bk, Ak]; linarith)
      have hcomb2 : ((Sm : ℝ) - (getDNat th k : ℝ)) * (5000 * Exk k) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr hth_kR) (by linarith)
      have hcomb3 : 2 * (getDNat tk k : ℝ) * ((getDNat ekCnt k : ℝ) * Bk k - Ak k ^ 2) ≥ 0 :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    rw [← Finset.mul_sum] at hsum_k_le
    dsimp only [Bk, Ak, Exk] at hsum_k_le
    linarith
  let KL : Nat := (List.range 25).foldl (fun acc a => max acc (L.getD a []).length) 0
  have hKL_ge : ∀ a < 25, (L.getD a []).length ≤ KL := by
    have hgen : ∀ (l : List Nat) (init : Nat),
        init ≤ l.foldl (fun acc a => max acc (L.getD a []).length) init ∧
        ∀ a ∈ l, (L.getD a []).length ≤ l.foldl (fun acc a => max acc (L.getD a []).length) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init; have hr := ih (max init (L.getD x []).length)
        refine ⟨le_trans (le_max_left _ _) hr.1, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · exact le_trans (le_max_right _ _) hr.1
        · exact hr.2 a hm
    intro a ha; exact (hgen (List.range 25) 0).2 a (List.mem_range.mpr ha)
  have hL_nn : 0 ≤ ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
      ((dotDense (L.getD a []) (L.getD b []) : Int) : ℝ) * q a * q b := by
    have hgram :
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((dotDense (L.getD a []) (L.getD b []) : Int) : ℝ) * q a * q b) =
        ∑ r ∈ Finset.range KL, (∑ a ∈ Finset.range 25, (((L.getD a []).getD r 0 : Int) : ℝ) * q a) ^ 2 := by
      have hdot : ∀ a ∈ Finset.range 25, ∀ b ∈ Finset.range 25,
          ((dotDense (L.getD a []) (L.getD b []) : Int) : ℝ) * q a * q b =
          ∑ r ∈ Finset.range KL,
            ((((L.getD a []).getD r 0 : Int) : ℝ) * q a) * ((((L.getD b []).getD r 0 : Int) : ℝ) * q b) := by
        intro a ha b hb
        rw [dotDense_eq_sum_range _ _ KL (hKL_ge a (Finset.mem_range.mp ha)) (hKL_ge b (Finset.mem_range.mp hb)),
          Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hdot a ha b hb]
      calc _ = ∑ a ∈ Finset.range 25, ∑ r ∈ Finset.range KL, ∑ b ∈ Finset.range 25, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Finset.range KL, ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun r _ => by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let SL2 : Int := (SL : Int) * (SL : Int)
  let Rq : Nat → Nat → Int := fun a b =>
    SL2 * q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b - dotDense (L.getD a []) (L.getD b [])
  have hR_nn : 0 ≤ ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((Rq a b : Int) : ℝ) * q a * q b := by
    refine copos_diag_dom_nonneg 25 (fun a b => (Rq a b : ℝ)) ?_ ?_ q hq_nn
    · intro a ha b hb; congr 1; dsimp only [Rq, ekCnt, degTbl, shTbl]
      rw [q25Entry_symm pts p1000 th tk U Sm hvalid hlen a b ha hb, dotDense_comm]
    · intro a ha
      have ha_chk := (allRangeBool_iff 25 0 _).mp hall_a a (Nat.zero_le _) (by omega)
      simp only [decide_eq_true_eq] at ha_chk
      have hoff_eq :
          sumRangeInt 25 0 (fun b =>
            if a = b then 0
            else
              let r : Int := SL2 * q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b - dotDense (L.getD a []) (L.getD b [])
              if r < 0 then -r else 0) 0 =
          ∑ b ∈ (Finset.range 25).erase a, if Rq a b < 0 then -Rq a b else 0 := by
        rw [sumRangeInt_eq, zero_add, ← Finset.add_sum_erase (Finset.range 25) _ (Finset.mem_range.mpr ha)]
        simp only [zero_add, ↓reduceIte]
        refine Finset.sum_congr rfl fun b hb => by
          have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
          simp only [hne, ↓reduceIte]; rfl
      have hint : (∑ b ∈ (Finset.range 25).erase a, if Rq a b < 0 then -Rq a b else 0) ≤ Rq a a := by
        have ha_le : sumRangeInt 25 0 (fun b =>
            if a = b then 0
            else
              let r : Int := SL2 * q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b - dotDense (L.getD a []) (L.getD b [])
              if r < 0 then -r else 0) 0 ≤ Rq a a := ha_chk
        rwa [hoff_eq] at ha_le
      have hreal : ((∑ b ∈ (Finset.range 25).erase a, if Rq a b < 0 then -Rq a b else 0 : Int) : ℝ) ≤ (Rq a a : ℝ) := by
        exact_mod_cast hint
      have hcast : ((∑ b ∈ (Finset.range 25).erase a, if Rq a b < 0 then -Rq a b else 0 : Int) : ℝ) =
          ∑ b ∈ (Finset.range 25).erase a, if (Rq a b : ℝ) < 0 then -(Rq a b : ℝ) else 0 := by
        rw [Int.cast_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hneg : Rq a b < 0
        · have hnegR : (Rq a b : ℝ) < 0 := by exact_mod_cast hneg
          simp [hneg, hnegR]
        · have hnnR : ¬((Rq a b : ℝ) < 0) := by exact_mod_cast hneg
          simp [hneg, hnnR]
      rwa [hcast] at hreal
  have hM_nn : 0 ≤ (SL : ℝ) ^ 2 * ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
      ((q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b : Int) : ℝ) * q a * q b := by
    have hident :
        (SL : ℝ) ^ 2 * (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
          ((q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b : Int) : ℝ) * q a * q b) =
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((dotDense (L.getD a []) (L.getD b []) : Int) : ℝ) * q a * q b) +
        (∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25, ((Rq a b : Int) : ℝ) * q a * q b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by dsimp only [Rq, SL2]; push_cast; ring
    linarith
  have hSL2_pos : (0 : ℝ) < (SL : ℝ) ^ 2 := by positivity
  have hSm_posR : (0 : ℝ) < 2500 * (Sm : ℝ) := by positivity
  have hQ_nn : 0 ≤ ∑ a ∈ Finset.range 25, ∑ b ∈ Finset.range 25,
      ((q25Entry p1000 th tk U Sm ekCnt degTbl shTbl a b : Int) : ℝ) * q a * q b :=
    nonneg_of_mul_nonneg_right hM_nn hSL2_pos
  have hdiff_nn : 0 ≤ purity ψ - 49 / 625 :=
    nonneg_of_mul_nonneg_right (le_trans hQ_nn hQ_le) hSm_posR
  linarith
private def get2DL (L : List (List (List (List Int)))) (u : Nat) : List (List Int) :=
  (L.getD (u / 13) []).getD (u % 13) []
private def dotDense2D : List (List Int) → List (List Int) → Int
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => dotDense a b + dotDense2D xs ys
private lemma dotDense2D_comm (x y : List (List Int)) : dotDense2D x y = dotDense2D y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih => cases y with | nil => rfl | cons b ys => simp only [dotDense2D, dotDense_comm, ih]
private lemma dotDense2D_eq_sum_range (xs ys : List (List Int)) (C J : Nat)
    (hxc : xs.length ≤ C) (hyc : ys.length ≤ C)
    (hxj : ∀ r ∈ xs, r.length ≤ J) (hyj : ∀ r ∈ ys, r.length ≤ J) :
    dotDense2D xs ys =
      ∑ c ∈ Finset.range C, ∑ j ∈ Finset.range J,
        (xs.getD c []).getD j 0 * (ys.getD c []).getD j 0 := by
  induction C generalizing xs ys with
  | zero => have h1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h1; simp [dotDense2D]
  | succ C ih =>
    cases xs with
    | nil => simp [dotDense2D]
    | cons a xs =>
      cases ys with
      | nil => simp [dotDense2D]
      | cons b ys =>
        simp only [List.length_cons] at hxc hyc
        simp only [dotDense2D, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
        rw [dotDense_eq_sum_range a b J (hxj a (List.mem_cons_self ..)) (hyj b (List.mem_cons_self ..)),
          ih xs ys (by omega) (by omega)
            (fun r hr => hxj r (List.mem_cons_of_mem _ hr))
            (fun r hr => hyj r (List.mem_cons_of_mem _ hr)), add_comm]
private def m2Idx (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * 13 - a * (a - 1) / 2 + (b - a)
private def normP (x0 x1 y0 y1 : Nat) : (Nat × Nat) × (Nat × Nat) :=
  if x0 < y0 || (x0 == y0 && x1 <= y1) then ((x0, x1), (y0, y1)) else ((y0, y1), (x0, x1))
private def merge22 (u0 u1 v0 v1 : Nat) : Nat × Nat × Nat × Nat :=
  if u0 ≤ v0 then
    if u1 ≤ v0 then (u0, u1, v0, v1)
    else if u1 ≤ v1 then (u0, v0, u1, v1)
    else (u0, v0, v1, u1)
  else
    if v1 ≤ u0 then (v0, v1, u0, u1)
    else if v1 ≤ u1 then (v0, u0, v1, u1)
    else (v0, u0, u1, v1)
private def sos91Term (shTbl : List (List Nat)) (p1000 : List Nat) (lamMask : Nat)
    (L : List (List (List (List Int)))) (K2 : Int) (a b c d : Nat) : Bool :=
  let sh (i j : Nat) : Nat := (shTbl.getD i []).getD j 0
  let wK (k : Nat) : Int := if (lamMask >>> k) &&& 1 == 1 then 10000 + 5 * (getDNat p1000 k : Int) else 10000
  let bK (k : Nat) : Int := if (lamMask >>> k) &&& 1 == 1 then 3750 else 5000
  let p1 := normP a b c d
  let p2 := normP a c b d
  let p3 := normP a d b c
  let evalPair (P : (Nat × Nat) × (Nat × Nat)) : Int × Int :=
    let ((x0, x1), (y0, y1)) := P
    let mult : Int := if x0 == y0 && x1 == y1 then 1 else 2
    let qv : Int := mult * dotDense2D (get2DL L (m2Idx x0 x1)) (get2DL L (m2Idx y0 y1))
    let gv : Int :=
      if x0 != x1 && y0 != y1 && sh x0 x1 == sh y0 y1 then mult * wK (sh x0 x1) else 0
    (gv, qv)
  let (g1, q1) := evalPair p1
  let (g2, q2) := if p2 == p1 then (0, 0) else evalPair p2
  let (g3, q3) := if p3 == p1 || p3 == p2 then (0, 0) else evalPair p3
  let gDiag : Int :=
    if a == b && b == c && c == d then 2500
    else if a == b && c == d then bK (sh a c)
    else 0
  let multinom : Int :=
    if a == b then
      if b == c then (if c == d then 1 else 4)
      else (if c == d then 6 else 12)
    else
      if b == c then (if c == d then 4 else 12)
      else (if c == d then 12 else 24)
  let gTot : Int := g1 + g2 + g3 + gDiag - 196 * multinom
  let qTot : Int := q1 + q2 + q3
  qTot <= K2 * gTot
private def s91c (pts p1000 : List Nat) (lamMask K : Nat)
    (L : List (List (List (List Int)))) (a : Nat) : Bool :=
  ptsValid pts && pts.length == 13 && K > 0 &&
  let shTbl := mkShTbl pts
  let K2 : Int := (K : Int) * (K : Int)
  allRangeBool (13 - a) a fun b =>
    allRangeBool (13 - b) b fun c =>
      allRangeBool (13 - c) c fun d =>
        sos91Term shTbl p1000 lamMask L K2 a b c d
private def quadsSet (m : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  (Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m ×ˢ Finset.range m).filter
    fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2
private def quadsSet13 : Finset (Nat × Nat × Nat × Nat) := quadsSet 13
private lemma mem_quadsSet_iff (m : Nat) (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet m ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < m := by
  unfold quadsSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private lemma mem_quadsSet13_iff (t : Nat × Nat × Nat × Nat) :
    t ∈ quadsSet13 ↔ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.2.2 < 13 :=
  mem_quadsSet_iff 13 t
private lemma normP_eq_iff (u0 u1 v0 v1 p0 p1 q0 q1 : Nat) :
    normP u0 u1 v0 v1 = normP p0 p1 q0 q1 ↔
      ((u0 = p0 ∧ u1 = p1 ∧ v0 = q0 ∧ v1 = q1) ∨ (u0 = q0 ∧ u1 = q1 ∧ v0 = p0 ∧ v1 = p1)) := by
  unfold normP
  by_cases h1 : u0 < v0 ∨ (u0 = v0 ∧ u1 ≤ v1) <;> by_cases h2 : p0 < q0 ∨ (p0 = q0 ∧ p1 ≤ q1)
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_pos hb1, if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    · intro h; left; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h1]
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_pos hb1, if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    · intro h; right; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = true := by simp [h2]
    rw [if_neg (by rw [hb1]; decide), if_pos hb2]; simp only [Prod.mk.injEq]; constructor
    · intro h; right; omega
    · rintro (h | h) <;> omega
  · have hb1 : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    have hb2 : (p0 < q0 || (p0 == q0 && p1 <= q1)) = false := by simp; omega
    rw [if_neg (by rw [hb1]; decide), if_neg (by rw [hb2]; decide)]; simp only [Prod.mk.injEq]; constructor
    · intro h; left; omega
    · rintro (h | h) <;> omega
private lemma merge22_m2_fiber_mem (a b c d x0 x1 y0 y1 : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
    merge22 x0 x1 y0 y1 = (a, b, c, d) ↔
      normP x0 x1 y0 y1 = normP a b c d ∨
      normP x0 x1 y0 y1 = normP a c b d ∨
      normP x0 x1 y0 y1 = normP a d b c := by
  rw [normP_eq_iff, normP_eq_iff, normP_eq_iff]
  unfold merge22
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega
private def mkPairs2 (P : (Nat × Nat) × (Nat × Nat)) : Finset ((Nat × Nat) × (Nat × Nat)) :=
  {P, (P.2, P.1)}
private lemma normP_ord (u0 u1 v0 v1 : Nat) :
    (normP u0 u1 v0 v1).1.1 < (normP u0 u1 v0 v1).2.1 ∨
    ((normP u0 u1 v0 v1).1.1 = (normP u0 u1 v0 v1).2.1 ∧ (normP u0 u1 v0 v1).1.2 ≤ (normP u0 u1 v0 v1).2.2) := by
  unfold normP
  by_cases h : u0 < v0 ∨ (u0 = v0 ∧ u1 ≤ v1)
  · have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = true := by simp [h]
    rw [if_pos hb]; exact h
  · have hb : (u0 < v0 || (u0 == v0 && u1 <= v1)) = false := by simp; omega
    rw [if_neg (by rw [hb]; decide)]; dsimp only; omega
private lemma mem_mkPairs2_iff (P : (Nat × Nat) × (Nat × Nat)) (u v : Nat × Nat)
    (hord : P.1.1 < P.2.1 ∨ (P.1.1 = P.2.1 ∧ P.1.2 ≤ P.2.2)) :
    (u, v) ∈ mkPairs2 P ↔ normP u.1 u.2 v.1 v.2 = P := by
  rcases P with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩; rcases u with ⟨x0, x1⟩; rcases v with ⟨y0, y1⟩
  dsimp only at hord ⊢
  have hnormP : normP a0 a1 b0 b1 = ((a0, a1), (b0, b1)) := by
    unfold normP; have hb : (a0 < b0 || (a0 == b0 && a1 <= b1)) = true := by simp [hord]
    rw [if_pos hb]
  simp only [mkPairs2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact hnormP
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨e1, e2⟩; rcases Prod.mk.inj h2 with ⟨e3, e4⟩
      subst x0; subst x1; subst y0; subst y1
      unfold normP
      by_cases h1 : b0 < a0 ∨ (b0 = a0 ∧ b1 ≤ a1)
      · have e0 : a0 = b0 := by omega
        have e1 : a1 = b1 := by omega
        subst e0; subst e1; simp
      · have hb : (b0 < a0 || (b0 == a0 && b1 <= a1)) = false := by simp; omega
        rw [if_neg (by rw [hb]; decide)]
  · intro h
    unfold normP at h
    split_ifs at h
    · exact Or.inl h
    · rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Or.inr (Prod.ext h2 h1)
private lemma sum_mkPairs2 (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u) (P : (Nat × Nat) × (Nat × Nat)) :
    ∑ uv ∈ mkPairs2 P, F uv.1 uv.2 = (if P.1 = P.2 then 1 else 2) * F P.1 P.2 := by
  rcases P with ⟨u, v⟩
  by_cases huv : u = v
  · subst huv; simp [mkPairs2]
  · have hne : (u, v) ≠ (v, u) := fun h => huv (Prod.mk.inj h).1
    dsimp only [mkPairs2]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, if_neg huv, hsym v u]; ring
private lemma disjoint_mkPairs2 (P Q : (Nat × Nat) × (Nat × Nat))
    (hP : P.1.1 < P.2.1 ∨ (P.1.1 = P.2.1 ∧ P.1.2 ≤ P.2.2))
    (hQ : Q.1.1 < Q.2.1 ∨ (Q.1.1 = Q.2.1 ∧ Q.1.2 ≤ Q.2.2))
    (hne : P ≠ Q) : Disjoint (mkPairs2 P) (mkPairs2 Q) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ hu hv
  rw [mem_mkPairs2_iff P u v hP] at hu; rw [mem_mkPairs2_iff Q u v hQ] at hv
  exact hne (hu.symm.trans hv)
private lemma normP_eq_bounds (m u0 u1 v0 v1 x0 x1 y0 y1 : Nat)
    (h : normP u0 u1 v0 v1 = normP x0 x1 y0 y1)
    (hx : x0 ≤ x1 ∧ x1 < m) (hy : y0 ≤ y1 ∧ y1 < m) :
    u0 ≤ u1 ∧ u1 < m ∧ v0 ≤ v1 ∧ v1 < m := by
  rw [normP_eq_iff] at h; rcases h with h | h <;> omega
private lemma sum_union3_mkPairs2 (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u)
    (p1 p2 p3 : (Nat × Nat) × (Nat × Nat))
    (hp1o : p1.1.1 < p1.2.1 ∨ (p1.1.1 = p1.2.1 ∧ p1.1.2 ≤ p1.2.2))
    (hp2o : p2.1.1 < p2.2.1 ∨ (p2.1.1 = p2.2.1 ∧ p2.1.2 ≤ p2.2.2))
    (hp3o : p3.1.1 < p3.2.1 ∨ (p3.1.1 = p3.2.1 ∧ p3.1.2 ≤ p3.2.2)) :
    ∑ x ∈ mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3, F x.1 x.2 =
      (if p1.1 = p1.2 then 1 else 2) * F p1.1 p1.2 +
      (if p2 = p1 then 0 else (if p2.1 = p2.2 then 1 else 2) * F p2.1 p2.2) +
      (if p3 = p1 ∨ p3 = p2 then 0 else (if p3.1 = p3.2 then 1 else 2) * F p3.1 p3.2) := by
  by_cases h21 : p2 = p1 <;> by_cases h31 : p3 = p1 <;> by_cases h32 : p3 = p2
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 := by rw [h21, h31]; ext x; simp
    rw [hu, sum_mkPairs2 F hsym]; simp [h21, h31]
  · exact absurd (h31.trans h21.symm) h32
  · exact absurd (h32.trans h21) h31
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p3 := by rw [h21]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  · exact absurd (h32.symm.trans h31) h21
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h31]; ext x; simp; tauto
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h31]
  · have hu : mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 = mkPairs2 p1 ∪ mkPairs2 p2 := by rw [h32]; ext x; simp
    rw [hu, Finset.sum_union (disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)),
      sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]; simp [h21, h32]
  · have hd12 := disjoint_mkPairs2 p1 p2 hp1o hp2o (Ne.symm h21)
    have hd13 := disjoint_mkPairs2 p1 p3 hp1o hp3o (Ne.symm h31)
    have hd23 := disjoint_mkPairs2 p2 p3 hp2o hp3o (Ne.symm h32)
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.sum_union hd12, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym, sum_mkPairs2 F hsym]
    simp [h21, h31, h32]
private lemma sum_m2_pair_regroup_gen (m : Nat) (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList m).toFinset, ∑ v ∈ (pairsList m).toFinset, F u v) =
    ∑ t ∈ quadsSet m,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 ∨ p3 = p2 then 0 else ev p3) := by
  let Pm := (pairsList m).toFinset
  rw [← Finset.sum_product']
  have hmaps : ∀ uv ∈ Pm ×ˢ Pm, merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 ∈ quadsSet m := by
    intro uv huv
    simp only [Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff] at huv
    rw [mem_quadsSet_iff]; unfold merge22; split_ifs <;> dsimp only <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet_iff] at ht; dsimp only at ht
  rcases ht with ⟨hab, hbc, hcd, hdm⟩
  let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
  have hfib_eq : (Pm ×ˢ Pm).filter (fun uv => merge22 uv.1.1 uv.1.2 uv.2.1 uv.2.2 = (a, b, c, d)) =
      mkPairs2 p1 ∪ mkPairs2 p2 ∪ mkPairs2 p3 := by
    ext ⟨⟨u0, u1⟩, ⟨v0, v1⟩⟩
    simp only [Finset.mem_filter, Finset.mem_product, Pm, List.mem_toFinset, mem_pairsList_iff,
      Finset.mem_union, mem_mkPairs2_iff p1 (u0, u1) (v0, v1) (normP_ord a b c d),
      mem_mkPairs2_iff p2 (u0, u1) (v0, v1) (normP_ord a c b d),
      mem_mkPairs2_iff p3 (u0, u1) (v0, v1) (normP_ord a d b c)]
    constructor
    · rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hm⟩
      have hm' := (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd hu1 hv1).mp hm
      tauto
    · intro hor
      have huv_in : u0 ≤ u1 ∧ u1 < m ∧ v0 ≤ v1 ∧ v1 < m := by
        rcases hor with (h | h) | h
        · exact normP_eq_bounds m u0 u1 v0 v1 a b c d h ⟨hab, by omega⟩ ⟨hcd, hdm⟩
        · exact normP_eq_bounds m u0 u1 v0 v1 a c b d h ⟨by omega, by omega⟩ ⟨by omega, hdm⟩
        · exact normP_eq_bounds m u0 u1 v0 v1 a d b c h ⟨by omega, hdm⟩ ⟨hbc, by omega⟩
      refine ⟨⟨⟨huv_in.1, huv_in.2.1⟩, ⟨huv_in.2.2.1, huv_in.2.2.2⟩⟩, ?_⟩
      exact (merge22_m2_fiber_mem a b c d u0 u1 v0 v1 hab hbc hcd huv_in.1 huv_in.2.2.1).mpr (by tauto)
  rw [hfib_eq]
  exact sum_union3_mkPairs2 F hsym p1 p2 p3 (normP_ord a b c d) (normP_ord a c b d) (normP_ord a d b c)
private lemma sum_m2_pair_regroup (F : (Nat × Nat) → (Nat × Nat) → ℝ)
    (hsym : ∀ u v, F u v = F v u) :
    (∑ u ∈ (pairsList 13).toFinset, ∑ v ∈ (pairsList 13).toFinset, F u v) =
    ∑ t ∈ quadsSet13,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let ev (P : (Nat × Nat) × (Nat × Nat)) : ℝ :=
        (if P.1 = P.2 then 1 else 2) * F P.1 P.2
      ev p1 + (if p2 = p1 then 0 else ev p2) + (if p3 = p1 ∨ p3 = p2 then 0 else ev p3) :=
  sum_m2_pair_regroup_gen 13 F hsym
private lemma normP_ordered_1 (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    normP a b c d = ((a, b), (c, d)) := by
  unfold normP; have hb : (a < c || (a == c && b <= d)) = true := by
    by_cases h : a < c <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_2 (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    normP a c b d = ((a, c), (b, d)) := by
  unfold normP; have hb : (a < b || (a == b && c <= d)) = true := by
    by_cases h : a < b <;> simp [h]; omega
  rw [if_pos hb]
private lemma normP_ordered_3 (a b c d : Nat) (hab : a ≤ b) :
    normP a d b c = if a = b ∧ c < d then ((b, c), (a, d)) else ((a, d), (b, c)) := by
  unfold normP
  by_cases h : a = b ∧ c < d
  · have hb : (a < b || (a == b && d <= c)) = false := by simp; omega
    rw [if_pos h, if_neg (by rw [hb]; decide)]
  · have hb : (a < b || (a == b && d <= c)) = true := by
      by_cases hlt : a < b <;> simp [hlt]; omega
    rw [if_neg h, if_pos hb]
private lemma multinom_coeff_eq (a b c d : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let w (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
    w p1 + (if p2 = p1 then 0 else w p2) + (if p3 = p1 ∨ p3 = p2 then 0 else w p3) =
      if a = b then
        if b = c then (if c = d then 1 else 4) else (if c = d then 6 else 12)
      else
        if b = c then (if c = d then 4 else 12) else (if c = d then 12 else 24) := by
  dsimp only
  rw [normP_ordered_1 a b c d hab hbc hcd, normP_ordered_2 a b c d hab hcd, normP_ordered_3 a b c d hab]
  by_cases eab : a = b <;> by_cases ebc : b = c <;> by_cases ecd : c = d
  · subst eab; subst ebc; subst ecd; simp
  · subst eab; subst ebc
    have hlt : a < d := by omega
    simp [hlt, ne_of_lt hlt]
  · subst eab; subst ecd
    have hlt : a < c := by omega
    simp [ne_of_lt hlt, ne_of_gt hlt]
  · subst eab
    have h1 : a < c := by omega
    have h2 : c < d := by omega
    have h3 : a < d := by omega
    simp [h2, ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h1]
  · subst ebc; subst ecd
    have h1 : a < b := by omega
    simp [ne_of_lt h1]
  · subst ebc
    have h1 : a < b := by omega
    have h2 : b < d := by omega
    have h3 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  · subst ecd
    have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : a < c := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_gt h2]
  · have h1 : a < b := by omega
    have h2 : b < c := by omega
    have h3 : c < d := by omega
    have h4 : a < c := by omega
    have h5 : b < d := by omega
    have h6 : a < d := by omega
    simp [ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5, ne_of_lt h6,
      ne_of_gt h2, ne_of_gt h3]
private lemma normP_prod4 (p : Nat → ℝ) (u0 u1 v0 v1 : Nat) :
    p (normP u0 u1 v0 v1).1.1 * p (normP u0 u1 v0 v1).1.2 *
    p (normP u0 u1 v0 v1).2.1 * p (normP u0 u1 v0 v1).2.2 = p u0 * p u1 * p v0 * p v1 := by
  unfold normP; split_ifs <;> ring
private lemma pow4_sum_eq_quadsSet13 (p : Nat → ℝ) :
    (∑ i ∈ Finset.range 13, p i) ^ 4 =
    ∑ t ∈ quadsSet13,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      ((if a == b then
          if b == c then (if c == d then 1 else 4)
          else (if c == d then 6 else 12)
        else
          if b == c then (if c == d then 4 else 12)
          else (if c == d then 12 else 24) : Int) : ℝ) * (p a * p b * p c * p d) := by
  have hsq : (∑ i ∈ Finset.range 13, p i) ^ 2 =
      ∑ u ∈ (pairsList 13).toFinset, (if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2) := by
    have hset : (pairsList 13).toFinset = (Finset.range 13 ×ˢ Finset.range 13).filter fun u : Nat × Nat => u.1 ≤ u.2 := by
      ext u; simp only [List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter, Finset.sum_product, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsp : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13,
        p i * p j = (if i = j then p i * p j else 0) + (if i < j then p i * p j else 0) + (if j < i then p i * p j else 0) := by
      intro i _ j _
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, ne_of_lt h, not_lt_of_gt h]
      · simp
      · simp [h, ne_of_gt h, not_lt_of_gt h]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsp i hi j hj]
    simp_rw [Finset.sum_add_distrib]
    have hsw : (∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13, if j < i then p i * p j else 0) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13, if i < j then p i * p j else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [le_of_lt h, ne_of_lt h, h]; ring
    · simp
    · simp [not_le_of_gt h, ne_of_gt h, not_lt_of_gt h]
  have h4 : (∑ i ∈ Finset.range 13, p i) ^ 4 = ((∑ i ∈ Finset.range 13, p i) ^ 2) ^ 2 := by ring
  rw [h4, hsq, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sum_m2_pair_regroup (fun u v => ((if u.1 = u.2 then (1 : ℝ) else 2) * (p u.1 * p u.2)) *
      ((if v.1 = v.2 then (1 : ℝ) else 2) * (p v.1 * p v.2))) (fun u v => by ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet13_iff] at ht; dsimp only at ht
  rcases ht with ⟨hab, hbc, hcd, _⟩
  let w : (Nat × Nat) × (Nat × Nat) → Int := fun P =>
    (if P.1 = P.2 then 1 else 2) * (if P.1.1 = P.1.2 then 1 else 2) * (if P.2.1 = P.2.2 then 1 else 2)
  have hw_term : ∀ u0 u1 v0 v1,
      let P := normP u0 u1 v0 v1
      (if P.1 = P.2 then (1 : ℝ) else 2) * (((if P.1.1 = P.1.2 then (1 : ℝ) else 2) * (p P.1.1 * p P.1.2)) *
        ((if P.2.1 = P.2.2 then (1 : ℝ) else 2) * (p P.2.1 * p P.2.2))) =
      (w P : ℝ) * (p u0 * p u1 * p v0 * p v1) := fun u0 u1 v0 v1 => by
    dsimp only [w]; rw [← normP_prod4 p u0 u1 v0 v1]; split_ifs <;> push_cast <;> ring
  have hmc := multinom_coeff_eq a b c d hab hbc hcd
  have hc_real : ((w (normP a b c d) +
      (if normP a c b d = normP a b c d then 0 else w (normP a c b d)) +
      (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0 else w (normP a d b c)) : Int) : ℝ) =
      ((if a == b then if b == c then if c == d then 1 else 4 else if c == d then 6 else 12
        else if b == c then if c == d then 4 else 12 else if c == d then 12 else 24 : Int) : ℝ) := by
    have hbeq : (if a == b then if b == c then if c == d then (1 : Int) else 4 else if c == d then 6 else 12
        else if b == c then if c == d then 4 else 12 else if c == d then 12 else 24) =
        (if a = b then if b = c then if c = d then (1 : Int) else 4 else if c = d then 6 else 12
        else if b = c then if c = d then 4 else 12 else if c = d then 12 else 24) := by
      simp only [beq_iff_eq]
    rw [hbeq]; exact congrArg (Int.cast : Int → ℝ) hmc
  dsimp only
  rw [← hc_real, hw_term a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;>
    by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  · simp [h21, h31]
  · exact absurd (h31.trans h21.symm) h32
  · exact absurd (h32.trans h21) h31
  · rw [hw_term a d b c]; simp only [h21, h31, or_self, ↓reduceIte, add_zero]; push_cast; ring
  · exact absurd (h32.symm.trans h31) h21
  · rw [hw_term a c b d]; simp only [h21, h31, true_or, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hw_term a c b d]; simp only [h21, h32, or_true, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hw_term a c b d, hw_term a d b c]; simp only [h21, h31, h32, or_self, ↓reduceIte]; push_cast; ring
private lemma sos91_Ak2_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 13)
    (wK : Nat → Int) (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    (∑ k ∈ Finset.range 12, (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
    ∑ t ∈ quadsSet13,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let gv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
        if P.1.1 != P.1.2 && P.2.1 != P.2.2 && (shTbl.getD P.1.1 []).getD P.1.2 0 == (shTbl.getD P.2.1 []).getD P.2.2 0
        then (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) * wK ((shTbl.getD P.1.1 []).getD P.1.2 0) else 0
      ((gv p1 + (if p2 == p1 then 0 else gv p2) + (if p3 == p1 || p3 == p2 then 0 else gv p3) : Int) : ℝ) *
        (p a * p b * p c * p d) := by
  intro shTbl p
  let P13 := (pairsList 13).toFinset
  have hP13 : P13 = (Finset.range 13 ×ˢ Finset.range 13).filter fun u : Nat × Nat => u.1 ≤ u.2 := by
    ext u; simp only [P13, List.mem_toFinset, mem_pairsList_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hAk_P13 : ∀ k < 12, autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) =
      ∑ u ∈ P13, if u.1 ≠ u.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k then p u.1 * p u.2 else 0 := by
    intro k hk
    rw [(autocorr_and_Bval_on_pts pts hvalid hlen ψ hsupp k hk).1, hP13, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi13 := Finset.mem_range.mp hi; have hj13 := Finset.mem_range.mp hj
    dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases h4 : hshiftOfDiff (subF2Nat (getDNat pts i) (getDNat pts j)) = k
      · simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4, p]
      · simp [hlt, le_of_lt hlt, ne_of_lt hlt, h4]
    · simp
    · simp [not_lt_of_gt hgt, not_le_of_gt hgt]
  have hstep : ∀ k ∈ Finset.range 12,
      (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 =
      ∑ u ∈ P13, ∑ v ∈ P13,
        if u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k ∧ (shTbl.getD v.1 []).getD v.2 0 = k
        then (wK k : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) else 0 := by
    intro k hk
    rw [hAk_P13 k (Finset.mem_range.mp hk), sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : u.1 ≠ u.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = k <;>
      by_cases hv : v.1 ≠ v.2 ∧ (shTbl.getD v.1 []).getD v.2 0 = k
    · rw [if_pos hu, if_pos hv, if_pos ⟨hu.1, hv.1, hu.2, hv.2⟩]; ring
    · rw [if_pos hu, if_neg hv, mul_zero, mul_zero, if_neg (fun hc => hv ⟨hc.2.1, hc.2.2.2⟩)]
    · rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
    · rw [if_neg hu, zero_mul, mul_zero, if_neg (fun hc => hu ⟨hc.1, hc.2.2.1⟩)]
  have hAk2_sum :
      (∑ k ∈ Finset.range 12, (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) =
      ∑ u ∈ P13, ∑ v ∈ P13,
        (if u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
         then (wK ((shTbl.getD u.1 []).getD u.2 0) : ℝ) else 0) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu13 : u.1 < 13 ∧ u.2 < 13 := by
      simp only [P13, List.mem_toFinset, mem_pairsList_iff] at hu; omega
    have hsh_lt : (shTbl.getD u.1 []).getD u.2 0 < 12 := by
      dsimp only [shTbl]; rw [getSh_mkShTbl pts u.1 u.2 (by omega) (by omega)]; exact hshiftOfDiff_lt _
    rw [Finset.sum_eq_single ((shTbl.getD u.1 []).getD u.2 0)]
    · by_cases hc : u.1 ≠ u.2 ∧ v.1 ≠ v.2 ∧ (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
      · rw [if_pos ⟨hc.1, hc.2.1, rfl, hc.2.2.symm⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1.trans h.2.2.2.symm⟩), if_neg hc, zero_mul]
    · intro k _ hkne; rw [if_neg (fun h => hkne h.2.2.1.symm)]
    · intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
  rw [hAk2_sum, sum_m2_pair_regroup _ (fun u v => by
    by_cases h1 : u.1 = u.2 <;> by_cases h2 : v.1 = v.2 <;>
      by_cases h3 : (shTbl.getD u.1 []).getD u.2 0 = (shTbl.getD v.1 []).getD v.2 0
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [h3]; simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; ring
    · rw [if_neg (fun hc => h3 hc.2.2), if_neg (fun hc => h3 hc.2.2.symm)]; ring)]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ => ?_
  let gv : (Nat × Nat) × (Nat × Nat) → Int := fun P =>
    if P.1.1 != P.1.2 && P.2.1 != P.2.2 && (shTbl.getD P.1.1 []).getD P.1.2 0 == (shTbl.getD P.2.1 []).getD P.2.2 0
    then (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) * wK ((shTbl.getD P.1.1 []).getD P.1.2 0) else 0
  have hev : ∀ P : (Nat × Nat) × (Nat × Nat),
      (if P.1 = P.2 then (1 : ℝ) else 2) *
        ((if P.1.1 ≠ P.1.2 ∧ P.2.1 ≠ P.2.2 ∧ (shTbl.getD P.1.1 []).getD P.1.2 0 = (shTbl.getD P.2.1 []).getD P.2.2 0
          then (wK ((shTbl.getD P.1.1 []).getD P.1.2 0) : ℝ) else 0) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
      (gv P : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
    intro ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩
    dsimp only [gv]
    by_cases hc : x0 ≠ x1 ∧ y0 ≠ y1 ∧ (shTbl.getD x0 []).getD x1 0 = (shTbl.getD y0 []).getD y1 0
    · have hbc : (x0 != x1 && y0 != y1 && ((shTbl.getD x0 []).getD x1 0 == (shTbl.getD y0 []).getD y1 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩
      rw [if_pos hc, if_pos hbc]
      by_cases e4 : x0 = y0 <;> by_cases e5 : x1 = y1 <;>
        simp only [e4, e5, Prod.mk.injEq, beq_iff_eq, Bool.and_eq_true, and_self, and_false, false_and, ↓reduceIte] <;>
        push_cast <;> ring
    · have hbc : ¬((x0 != x1 && y0 != y1 && ((shTbl.getD x0 []).getD x1 0 == (shTbl.getD y0 []).getD y1 0)) = true) := by
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact fun h => hc ⟨h.1.1, h.1.2, h.2⟩
      rw [if_neg hc, if_neg hbc]; simp
  change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * _ +
      (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then 1 else 2) * _) +
      (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then 1 else 2) * _) =
    ((gv (normP a b c d) + (if normP a c b d == normP a b c d then 0 else gv (normP a c b d)) +
      (if normP a d b c == normP a b c d || normP a d b c == normP a c b d then 0 else gv (normP a d b c)) : Int) : ℝ) *
      (p a * p b * p c * p d)
  rw [hev (normP a b c d), normP_prod4 p a b c d]
  by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
    by_cases h32 : normP a d b c = normP a c b d
  · simp [h21, h31]
  · exact absurd (h31.trans h21.symm) h32
  · exact absurd (h32.trans h21) h31
  · rw [hev (normP a d b c), normP_prod4 p a d b c]
    simp only [h21, h31, beq_iff_eq, Bool.or_eq_true, or_self, ↓reduceIte, add_zero]; push_cast; ring
  · exact absurd (h32.symm.trans h31) h21
  · rw [hev (normP a c b d), normP_prod4 p a c b d]
    simp only [h21, h31, beq_iff_eq, Bool.or_eq_true, true_or, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hev (normP a c b d), normP_prod4 p a c b d]
    simp only [h21, h32, beq_iff_eq, Bool.or_eq_true, or_true, ↓reduceIte, add_zero]; push_cast; ring
  · rw [hev (normP a c b d), normP_prod4 p a c b d, hev (normP a d b c), normP_prod4 p a d b c]
    simp only [h21, h31, h32, beq_iff_eq, Bool.or_eq_true, or_self, ↓reduceIte]; push_cast; ring
private lemma sos91_Diag_reg (pts : List Nat) (hvalid : ptsValid pts = true) (hlen : pts.length = 13)
    (bK : Nat → Int) (ψ : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0) :
    let shTbl := mkShTbl pts
    let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
    2500 * P4 ψ + ∑ k ∈ Finset.range 12, (bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
    ∑ t ∈ quadsSet13,
      ((if t.1 == t.2.1 && t.2.1 == t.2.2.1 && t.2.2.1 == t.2.2.2 then (2500 : Int)
        else if t.1 == t.2.1 && t.2.2.1 == t.2.2.2 then bK ((shTbl.getD t.1 []).getD t.2.2.1 0)
        else 0 : Int) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) := by
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  intro shTbl p
  have hP4_q : 2500 * P4 ψ =
      ∑ t ∈ quadsSet13, (if t.1 = t.2.1 ∧ t.2.1 = t.2.2.1 ∧ t.2.2.1 = t.2.2.2 then (2500 : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0) := by
    have hsub : ∑ x ∈ setOfPts pts, (‖ψ x‖ ^ 2) ^ 4 = P4 ψ :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen, Finset.mul_sum]
    symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => t.1) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun i hi => ⟨(i, i, i, i), ?_, rfl⟩) (fun t ht => ?_)
    · simp only [Finset.mem_filter, mem_quadsSet13_iff, Finset.mem_range] at ht ⊢; omega
    · simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
      dsimp only at h ht1 ht2; subst h; simp_all
    · simp only [Finset.mem_range] at hi; simp only [Finset.mem_filter, mem_quadsSet13_iff]
      exact ⟨⟨le_refl i, le_refl i, le_refl i, hi⟩, trivial, trivial, trivial⟩
    · simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, e2, e3⟩
      rw [← e3, ← e2, ← e1]; dsimp only [p]; ring
  have hBk_q : ∑ k ∈ Finset.range 12, (bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
      ∑ t ∈ quadsSet13,
        if t.1 = t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 = t.2.2.2 then
          (bK ((shTbl.getD t.1 []).getD t.2.2.1 0) : ℝ) * (p t.1 * p t.2.1 * p t.2.2.1 * p t.2.2.2) else 0 := by
    have h1 : (∑ k ∈ Finset.range 12, (bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) =
        ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          if i < j then (bK ((shTbl.getD i []).getD j 0) : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
      have hk_e : ∀ k ∈ Finset.range 12,
          (bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) =
          ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
            if i < j ∧ (shTbl.getD i []).getD j 0 = k then (bK k : ℝ) * (p i ^ 2 * p j ^ 2) else 0 := by
        intro k hk
        rw [(autocorr_and_Bval_on_pts pts hvalid hlen ψ hsupp k (Finset.mem_range.mp hk)).2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hi13 := Finset.mem_range.mp hi; have hj13 := Finset.mem_range.mp hj
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hk_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi13 := Finset.mem_range.mp hi; have hj13 := Finset.mem_range.mp hj
      have hsh_lt : (shTbl.getD i []).getD j 0 < 12 := by
        dsimp only [shTbl]; rw [getSh_mkShTbl pts i j (by omega) (by omega)]; exact hshiftOfDiff_lt _
      rw [Finset.sum_eq_single ((shTbl.getD i []).getD j 0)]
      · by_cases hij : i < j <;> simp [hij]
      · intro k _ hkne; rw [if_neg (fun h => hkne h.2.symm)]
      · intro hn; exact absurd (Finset.mem_range.mpr hsh_lt) hn
    rw [h1, ← Finset.sum_product', ← Finset.sum_filter]
    symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_)
      (fun ij hij => ⟨(ij.1, ij.1, ij.2, ij.2), ?_, rfl⟩) (fun t ht => ?_)
    · simp only [Finset.mem_filter, mem_quadsSet13_iff, Finset.mem_product, Finset.mem_range] at ht ⊢; omega
    · simp only [Finset.mem_filter] at ht1 ht2
      rcases t1 with ⟨a1, b1, c1, d1⟩; rcases t2 with ⟨a2, b2, c2, d2⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp_all
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
      rw [mem_quadsSet13_iff]; exact ⟨⟨le_refl ij.1, le_of_lt hij.2, le_refl ij.2, hij.1.2⟩, trivial, hij.2, trivial⟩
    · simp only [Finset.mem_filter] at ht; rcases ht.2 with ⟨e1, _, e3⟩
      rw [← e1, ← e3]; ring
  rw [hP4_q, hBk_q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ ht => ?_
  rw [mem_quadsSet13_iff] at ht; dsimp only at ht
  by_cases e1 : a = b <;> by_cases e2 : b = c <;> by_cases e3 : c = d
  · subst e1; subst e2; subst e3; simp
  · subst e1; subst e2; simp [e3]
  · subst e1; subst e3; have hlt' : a < c := by omega
    simp [hlt', ne_of_lt hlt']
  · simp [e1, e3]
  · simp [e1]
  · simp [e1]
  · simp [e1]
  · simp [e1]
private lemma sos91_Q_nonneg_and_reg (L : List (List (List (List Int)))) (p : Nat → ℝ) :
    0 ≤ ∑ t ∈ quadsSet13,
      let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
      let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
      let qv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
        (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) *
          dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2))
      ((qv p1 + (if p2 == p1 then 0 else qv p2) + (if p3 == p1 || p3 == p2 then 0 else qv p3) : Int) : ℝ) *
        (p a * p b * p c * p d) := by
  let P13 := (pairsList 13).toFinset
  let Cmax : Nat := (List.range 91).foldl (fun acc u => max acc (get2DL L u).length) 0
  let Jmax : Nat := (List.range 91).foldl (fun acc u => (get2DL L u).foldl (fun acc2 r => max acc2 r.length) acc) 0
  have hC_ge : ∀ u < 91, (get2DL L u).length ≤ Cmax := by
    have hgen : ∀ (l : List Nat) (init : Nat),
        init ≤ l.foldl (fun acc u => max acc (get2DL L u).length) init ∧
        ∀ u ∈ l, (get2DL L u).length ≤ l.foldl (fun acc u => max acc (get2DL L u).length) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init; have hr := ih (max init (get2DL L x).length)
        refine ⟨le_trans (le_max_left _ _) hr.1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hm
        · exact le_trans (le_max_right _ _) hr.1
        · exact hr.2 u hm
    intro u hu; exact (hgen (List.range 91) 0).2 u (List.mem_range.mpr hu)
  have hJ_ge : ∀ u < 91, ∀ r ∈ get2DL L u, r.length ≤ Jmax := by
    have h1 : ∀ (l : List (List Int)) (init : Nat),
        init ≤ l.foldl (fun acc2 r => max acc2 r.length) init ∧
        ∀ r ∈ l, r.length ≤ l.foldl (fun acc2 r => max acc2 r.length) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init; have hr := ih (max init x.length)
        refine ⟨le_trans (le_max_left _ _) hr.1, fun r hr' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hm
        · exact le_trans (le_max_right _ _) hr.1
        · exact hr.2 r hm
    have h2 : ∀ (l : List Nat) (init : Nat),
        init ≤ l.foldl (fun acc u => (get2DL L u).foldl (fun acc2 r => max acc2 r.length) acc) init ∧
        ∀ u ∈ l, ∀ r ∈ get2DL L u, r.length ≤ l.foldl (fun acc u => (get2DL L u).foldl (fun acc2 r => max acc2 r.length) acc) init := by
      intro l; induction l with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init; have hx := h1 (get2DL L x) init
        have hxs := ih ((get2DL L x).foldl (fun acc2 r => max acc2 r.length) init)
        refine ⟨le_trans hx.1 hxs.1, fun u hu r hr => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hm
        · exact le_trans (hx.2 r hr) hxs.1
        · exact hxs.2 u hm r hr
    intro u hu; exact (h2 (List.range 91) 0).2 u (List.mem_range.mpr hu)
  have hm2Idx_lt : ∀ u ∈ P13, m2Idx u.1 u.2 < 91 := by
    intro ⟨i, j⟩ hu
    simp only [P13, List.mem_toFinset, mem_pairsList_iff] at hu
    have h : ∀ a b : Fin 13, a.val ≤ b.val → m2Idx a.val b.val < 91 := by decide
    exact h ⟨i, by omega⟩ ⟨j, by omega⟩ hu.1
  have hQ_nn : 0 ≤ ∑ u ∈ P13, ∑ v ∈ P13,
      ((dotDense2D (get2DL L (m2Idx u.1 u.2)) (get2DL L (m2Idx v.1 v.2)) : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) := by
    have hgram :
        (∑ u ∈ P13, ∑ v ∈ P13,
          ((dotDense2D (get2DL L (m2Idx u.1 u.2)) (get2DL L (m2Idx v.1 v.2)) : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
        ∑ c ∈ Finset.range Cmax, ∑ j ∈ Finset.range Jmax,
          (∑ u ∈ P13, ((((get2DL L (m2Idx u.1 u.2)).getD c []).getD j 0 : Int) : ℝ) * (p u.1 * p u.2)) ^ 2 := by
      have hdot : ∀ u ∈ P13, ∀ v ∈ P13,
          ((dotDense2D (get2DL L (m2Idx u.1 u.2)) (get2DL L (m2Idx v.1 v.2)) : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2) =
          ∑ c ∈ Finset.range Cmax, ∑ j ∈ Finset.range Jmax,
            (((((get2DL L (m2Idx u.1 u.2)).getD c []).getD j 0 : Int) : ℝ) * (p u.1 * p u.2)) *
            (((((get2DL L (m2Idx v.1 v.2)).getD c []).getD j 0 : Int) : ℝ) * (p v.1 * p v.2)) := by
        intro u hu v hv
        rw [dotDense2D_eq_sum_range _ _ Cmax Jmax (hC_ge _ (hm2Idx_lt u hu)) (hC_ge _ (hm2Idx_lt v hv))
          (hJ_ge _ (hm2Idx_lt u hu)) (hJ_ge _ (hm2Idx_lt v hv)), Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Int.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hdot u hu v hv]
      calc _ = ∑ u ∈ P13, ∑ c ∈ Finset.range Cmax, ∑ v ∈ P13, ∑ j ∈ Finset.range Jmax, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c ∈ Finset.range Cmax, ∑ u ∈ P13, ∑ v ∈ P13, ∑ j ∈ Finset.range Jmax, _ := Finset.sum_comm
        _ = ∑ c ∈ Finset.range Cmax, ∑ u ∈ P13, ∑ j ∈ Finset.range Jmax, ∑ v ∈ P13, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c ∈ Finset.range Cmax, ∑ j ∈ Finset.range Jmax, ∑ u ∈ P13, ∑ v ∈ P13, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hgram]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_reg :
      (∑ u ∈ P13, ∑ v ∈ P13,
        ((dotDense2D (get2DL L (m2Idx u.1 u.2)) (get2DL L (m2Idx v.1 v.2)) : Int) : ℝ) * (p u.1 * p u.2 * p v.1 * p v.2)) =
      ∑ t ∈ quadsSet13,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
        let qv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
          (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) *
            dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2))
        ((qv p1 + (if p2 == p1 then 0 else qv p2) + (if p3 == p1 || p3 == p2 then 0 else qv p3) : Int) : ℝ) *
          (p a * p b * p c * p d) := by
    rw [sum_m2_pair_regroup _ (fun u v => by rw [dotDense2D_comm]; ring)]
    refine Finset.sum_congr rfl fun ⟨a, b, c, d⟩ _ => ?_
    let qv : (Nat × Nat) × (Nat × Nat) → Int := fun P =>
      (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) *
        dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2))
    have hev : ∀ P : (Nat × Nat) × (Nat × Nat),
        (if P.1 = P.2 then (1 : ℝ) else 2) * (((dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2)) : Int) : ℝ) *
          (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2)) =
        (qv P : ℝ) * (p P.1.1 * p P.1.2 * p P.2.1 * p P.2.2) := by
      intro ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩; dsimp only [qv]
      by_cases h1 : x0 = y0 <;> by_cases h2 : x1 = y1 <;> simp [h1, h2] <;> ring
    change (if (normP a b c d).1 = (normP a b c d).2 then (1 : ℝ) else 2) * _ +
        (if normP a c b d = normP a b c d then 0 else (if (normP a c b d).1 = (normP a c b d).2 then 1 else 2) * _) +
        (if normP a d b c = normP a b c d ∨ normP a d b c = normP a c b d then 0 else (if (normP a d b c).1 = (normP a d b c).2 then 1 else 2) * _) =
      ((qv (normP a b c d) + (if normP a c b d == normP a b c d then 0 else qv (normP a c b d)) +
        (if normP a d b c == normP a b c d || normP a d b c == normP a c b d then 0 else qv (normP a d b c)) : Int) : ℝ) *
        (p a * p b * p c * p d)
    rw [hev (normP a b c d), normP_prod4 p a b c d]
    by_cases h21 : normP a c b d = normP a b c d <;> by_cases h31 : normP a d b c = normP a b c d <;>
      by_cases h32 : normP a d b c = normP a c b d
    · simp [h21, h31]
    · exact absurd (h31.trans h21.symm) h32
    · exact absurd (h32.trans h21) h31
    · rw [hev (normP a d b c), normP_prod4 p a d b c]
      simp only [h21, h31, beq_iff_eq, Bool.or_eq_true, or_self, ↓reduceIte, add_zero]; push_cast; ring
    · exact absurd (h32.symm.trans h31) h21
    · rw [hev (normP a c b d), normP_prod4 p a c b d]
      simp only [h21, h31, beq_iff_eq, Bool.or_eq_true, true_or, ↓reduceIte, add_zero]; push_cast; ring
    · rw [hev (normP a c b d), normP_prod4 p a c b d]
      simp only [h21, h32, beq_iff_eq, Bool.or_eq_true, or_true, ↓reduceIte, add_zero]; push_cast; ring
    · rw [hev (normP a c b d), normP_prod4 p a c b d, hev (normP a d b c), normP_prod4 p a d b c]
      simp only [h21, h31, h32, beq_iff_eq, Bool.or_eq_true, or_self, ↓reduceIte]; push_cast; ring
  rwa [← hQ_reg]
private lemma sos91Term_spec (shTbl : List (List Nat)) (p1000 : List Nat) (lamMask : Nat)
    (L : List (List (List (List Int)))) (K2 : Int) (a b c d : Nat)
    (h : sos91Term shTbl p1000 lamMask L K2 a b c d = true) :
    let wK (k : Nat) : Int := if (lamMask >>> k) &&& 1 == 1 then 10000 + 5 * (getDNat p1000 k : Int) else 10000
    let bK (k : Nat) : Int := if (lamMask >>> k) &&& 1 == 1 then 3750 else 5000
    let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
    let qv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) *
        dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2))
    let gv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
      if P.1.1 != P.1.2 && P.2.1 != P.2.2 && (shTbl.getD P.1.1 []).getD P.1.2 0 == (shTbl.getD P.2.1 []).getD P.2.2 0
      then (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) * wK ((shTbl.getD P.1.1 []).getD P.1.2 0) else 0
    qv p1 + (if p2 == p1 then 0 else qv p2) + (if p3 == p1 || p3 == p2 then 0 else qv p3) ≤
    K2 * (gv p1 + (if p2 == p1 then 0 else gv p2) + (if p3 == p1 || p3 == p2 then 0 else gv p3) +
      (if a == b && b == c && c == d then 2500 else if a == b && c == d then bK ((shTbl.getD a []).getD c 0) else 0) -
      196 * (if a == b then if b == c then if c == d then 1 else 4 else if c == d then 6 else 12
             else if b == c then if c == d then 4 else 12 else if c == d then 12 else 24)) := by
  unfold sos91Term at h
  simp only [decide_eq_true_eq] at h
  dsimp only at h ⊢
  by_cases h21 : (normP a c b d == normP a b c d) = true <;>
    by_cases h3 : (normP a d b c == normP a b c d || normP a d b c == normP a c b d) = true <;>
    simp only [h21, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h
private lemma sos91_sound (pts p1000 : List Nat) (lamMask K : Nat)
    (L : List (List (List (List Int))))
    (hall : ∀ a < 13, s91c pts p1000 lamMask K L a = true)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hsupp : ∀ x : F2, x ∉ setOfPts pts → ψ x = 0)
    (hshift : ∀ k < 12,
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat p1000 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  have h0 := hall 0 (by omega)
  simp only [s91c, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
  rcases h0 with ⟨⟨⟨hvalid, hlen⟩, hK_pos⟩, _⟩
  rcases ptsValid_spec pts hvalid with ⟨hlt, hnd⟩
  let shTbl := mkShTbl pts
  let p : Nat → ℝ := fun i => ‖ψ (f2OfNat (getDNat pts i))‖ ^ 2
  have hsum_p : ∑ i ∈ Finset.range 13, p i = 1 := by
    have hsub : ∑ x ∈ setOfPts pts, ‖ψ x‖ ^ 2 = 1 := by
      rw [← hψ]; exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by simp [hsupp x hx]
    rw [← hsub, sum_setOfPts pts hnd hlt, hlen]
  let wK : Nat → Int := fun k => if (lamMask >>> k) &&& 1 == 1 then 10000 + 5 * (getDNat p1000 k : Int) else 10000
  let bK : Nat → Int := fun k => if (lamMask >>> k) &&& 1 == 1 then 3750 else 5000
  have hpur_lb :
      2500 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) -
      196 * (∑ i ∈ Finset.range 13, p i) ^ 4 ≤
      2500 * (purity ψ - 49 / 625) := by
    rw [hsum_p, one_pow, mul_one, purity_eq_halfShifts ψ]
    have hsum_k :
        (∑ k ∈ Finset.range 12, ((bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) ≤
        ∑ k ∈ Finset.range 12, 5000 * (Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          2 * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 +
          extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k)))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk12 := Finset.mem_range.mp hk
      dsimp only [bK, wK]
      by_cases hbit : ((lamMask >>> k) &&& 1 == 1) = true
      · simp only [hbit, ↓reduceIte]; push_cast
        have hsh := hshift k hk12; linarith
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]; push_cast
        have hex := extraG_nonneg (gShift ψ (f2OfNat (getDNat halfShiftsNat k))); linarith
    rw [← Finset.mul_sum] at hsum_k; linarith
  have hQ_nn := sos91_Q_nonneg_and_reg L p
  have hterm_le :
      (∑ t ∈ quadsSet13,
        let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2
        let p1 := normP a b c d; let p2 := normP a c b d; let p3 := normP a d b c
        let qv (P : (Nat × Nat) × (Nat × Nat)) : Int :=
          (if P.1.1 == P.2.1 && P.1.2 == P.2.2 then 1 else 2) *
            dotDense2D (get2DL L (m2Idx P.1.1 P.1.2)) (get2DL L (m2Idx P.2.1 P.2.2))
        ((qv p1 + (if p2 == p1 then 0 else qv p2) + (if p3 == p1 || p3 == p2 then 0 else qv p3) : Int) : ℝ) *
          (p a * p b * p c * p d)) ≤
      (K : ℝ) ^ 2 *
        (2500 * P4 ψ +
         (∑ k ∈ Finset.range 12, ((bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
           (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) -
         196 * (∑ i ∈ Finset.range 13, p i) ^ 4) := by
    rw [Finset.sum_add_distrib, ← add_assoc, sos91_Diag_reg pts hvalid hlen bK ψ hsupp,
      sos91_Ak2_reg pts hvalid hlen wK ψ hsupp, pow4_sum_eq_quadsSet13 p,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨a, b, c, d⟩ ht => ?_
    rw [mem_quadsSet13_iff] at ht; dsimp only at ht
    rcases ht with ⟨hab, hbc, hcd, hd13⟩
    have ha_chk := hall a (by omega)
    simp only [s91c, Bool.and_eq_true, decide_eq_true_eq] at ha_chk
    have hb_chk := (allRangeBool_iff (13 - a) a _).mp ha_chk.2 b hab (by omega)
    have hc_chk := (allRangeBool_iff (13 - b) b _).mp hb_chk c hbc (by omega)
    have hd_chk := (allRangeBool_iff (13 - c) c _).mp hc_chk d hcd (by omega)
    have hint := sos91Term_spec shTbl p1000 lamMask L ((K : Int) * (K : Int)) a b c d hd_chk
    have hreal : ((_ : Int) : ℝ) ≤ ((_ : Int) : ℝ) := Int.cast_le.mpr hint
    have hp4_nn : 0 ≤ p a * p b * p c * p d := by dsimp only [p]; positivity
    have hmul := mul_le_mul_of_nonneg_right hreal hp4_nn
    dsimp only [shTbl, wK, bK] at hmul ⊢
    push_cast at hmul ⊢
    linarith
  have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hG_nn : 0 ≤ 2500 * P4 ψ +
      (∑ k ∈ Finset.range 12, ((bK k : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (wK k : ℝ) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2)) -
      196 * (∑ i ∈ Finset.range 13, p i) ^ 4 :=
    nonneg_of_mul_nonneg_right (le_trans hQ_nn hterm_le) hK2_pos
  linarith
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
private def nz5 (c : Counts5) : Nat := pop5 (c.1 > 0) (c.2.1 > 0) (c.2.2.1 > 0) (c.2.2.2.1 > 0) (c.2.2.2.2 > 0)
private def gridNoTwoEmpty (G : Grid5) : Bool :=
  nz5 (dirCounts G 0) >= 4 && nz5 (dirCounts G 1) >= 4 && nz5 (dirCounts G 2) >= 4 &&
  nz5 (dirCounts G 3) >= 4 && nz5 (dirCounts G 4) >= 4 && nz5 (dirCounts G 5) >= 4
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
private def row0123 : Row5 := (true, true, true, true, false)
private def pairs5Rows : List Row5 := [
  (true,true,false,false,false), (true,false,true,false,false), (true,false,false,true,false),
  (true,false,false,false,true), (false,true,true,false,false), (false,true,false,true,false),
  (false,true,false,false,true), (false,false,true,true,false), (false,false,true,false,true),
  (false,false,false,true,true)]
private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def runList {α : Type} (f : α → List Nat → Option (List Nat)) : List α → List Nat → Option (List Nat)
  | [], ws => some ws
  | x :: xs, ws => match f x ws with | none => none | some ws' => runList f xs ws'
private def rowFull : Row5 := (true, true, true, true, true)
private def row01 : Row5 := (true, true, false, false, false)
private def single5Rows : List Row5 := [
  (true,false,false,false,false), (false,true,false,false,false),
  (false,false,true,false,false), (false,false,false,true,false),
  (false,false,false,false,true)]
private def grid52 : Grid5 := (rowFull, row01, rowEmpty, rowEmpty, rowEmpty)
private abbrev LN := List Nat
private abbrev L1M := List (List (List (Nat × Int)))
private abbrev L2M := List (List (List (List (Nat × Int))))
private def rowOfMask (m : Nat) : Row5 :=
  (m % 2 == 1, m / 2 % 2 == 1, m / 4 % 2 == 1, m / 8 % 2 == 1, m / 16 % 2 == 1)
private def gridOfMask (m : Nat) : Grid5 :=
  (rowOfMask m, rowOfMask (m / 32), rowOfMask (m / 1024), rowOfMask (m / 32768), rowOfMask (m / 1048576))
private def h2cSlice (pts : List Nat) (p_num q_den S T : Nat)
    (LH LG : List (List (List (List (Nat × Int))))) (lo len : Nat) : Bool :=
  (((pairsList pts.length).drop lo).take len).all fun p => h2c pts p_num q_den S T LH LG p.1 p.2
private def p1000Weight (p : Nat) : Nat := 10000000000 / (2000 + p) + 1
private def aP0 : LN := [0,1,2,3,4,5,10,15]
private def aH0 : L1M := [[[(16,58),(17,459)],[(13,1013),(24,52)],[(12,1013),(26,-52)],[(15,1013),(25,52)],[(14,1013),(27,-52)],[(2,973),(22,109)],[(1,1058)],[(0,969)]],[[(14,1013),(27,52)],[(16,92),(17,-110),(18,-126),(19,-234),(20,351)],[(13,1009),(24,44)],[(12,1009),(26,44)],[(15,1015)],[],[(5,990)],[(8,1017)]],[[(15,1013),(25,-52)],[(14,1009),(27,44)],[(16,92),(17,-110),(18,-188),(19,-188),(20,-351)],[(13,1015)],[(12,1009),(26,-44)],[],[(10,990)],[(9,1017)]],[[(12,1013),(26,52)],[(15,1009),(25,44)],[(14,1015)],[(16,92),(17,-110),(18,440)],[(13,1009),(24,-44)],[],[(7,990)],[(4,1017)]],[[(13,1013),(24,-52)],[(12,1015)],[(15,1009),(25,-44)],[(14,1009),(27,-44)],[(16,92),(17,-110),(18,-126),(19,422)],[],[(11,990)],[(6,1017)]],[[(3,973),(23,109)],[],[],[],[],[(16,464)],[(2,1053)],[(1,1057)]],[[(0,1058)],[(6,990)],[(4,990)],[(9,990)],[(8,990)],[(3,1053)],[(16,-265),(17,-260),(21,-225)],[(2,952),(22,34)]],[[(1,969)],[(11,1017)],[(7,1017)],[(10,1017)],[(5,1017)],[(0,1057)],[(3,952),(23,34)],[(16,-369),(17,148),(21,237)]]]
private def aG0 : L1M := [[[(4,-50),(11,231),(16,269),(34,403)],[(7,634)],[(8,634)],[(9,634)],[(10,634)],[(22,-57),(33,410)],[(21,531)],[(32,418)]],[[(8,-82),(24,511)],[(9,-5),(26,-35),(28,479)],[(10,-5),(25,-35),(30,468)],[(4,1434),(11,607)],[(0,10993)],[(17,570)],[(12,598)],[(10,-82),(25,507)]],[[(4,1434),(11,-74),(16,586)],[(7,-5),(23,-34),(27,495)],[(1,10993)],[(18,570)],[(13,598)],[(7,-82),(23,525)],[(8,-5),(24,-35),(29,468)],[(2,10993)]],[[(19,570)],[(14,598)],[(9,-82),(26,503)],[(3,10993)],[(20,570)],[(15,598)],[(21,-137),(31,438)],[(32,-94),(35,347)]],[[(5,2286)],[(5,1206),(6,688)],[(4,3066)],[(22,527)]]]
private theorem ok1_0_0 : h1c aP0 9 250 32 8 aH0 aG0 0 6 = true := by decide
private theorem ok1_0_6 : h1c aP0 9 250 32 8 aH0 aG0 6 6 = true := by decide
private theorem ok1_0_12 : h1c aP0 9 250 32 8 aH0 aG0 12 6 = true := by decide
private theorem ok1_0_18 : h1c aP0 9 250 32 8 aH0 aG0 18 6 = true := by decide
private theorem ok1_0_24 : h1c aP0 9 250 32 8 aH0 aG0 24 6 = true := by decide
private theorem ok1_0_30 : h1c aP0 9 250 32 8 aH0 aG0 30 6 = true := by decide
private def aP1 : LN := [0,1,2,3,5,10]
private def aH1 : L1M := [[[(6,436)],[(1,1012)],[(3,1012)],[(0,1012)],[(4,967),(9,106)],[]],[[(2,1012)],[(6,-145),(7,-206),(8,356)],[(1,1012)],[(3,1012)],[],[]],[[(0,1012)],[(2,1012)],[(6,-145),(7,-206),(8,-356)],[(1,1012)],[],[]],[[(3,1012)],[(0,1012)],[(2,1012)],[(6,-145),(7,411)],[],[]],[[(5,967),(10,106)],[],[],[],[],[(4,973)]],[[],[],[],[],[(5,973)],[(6,11),(7,4),(11,104)]]]
private def aG1 : L1M := [[[(12,455)],[(11,-40),(18,252)],[(13,-41),(19,251)],[(17,-137),(20,214)],[(9,1391)],[(6,11066)],[(13,447)],[(17,268)]],[[(14,-41),(16,342)],[(2,11093)],[(0,11107)],[(14,447)],[(12,-41),(15,342)],[(3,11093)],[(1,11107)],[(11,465)]],[[(4,11093)],[(5,11093)],[(6,961),(8,3384)],[(10,1372)],[(7,3416)]]]
private theorem ok1_1_0 : h1c aP1 61 1000 16 8 aH1 aG1 0 21 = true := by decide
private def aP2 : LN := [0,5,6,7,8,10]
private def aH2 : L1M := [[[(10,-146),(11,-206),(12,-354)],[(8,1011)],[],[(4,1011)],[(6,1012)],[]],[[(9,1011)],[(10,-146),(11,-205),(12,356)],[(2,1012)],[(0,1012)],[(1,1012)],[(8,1011)]],[[],[(3,1012)],[(10,-145),(11,-206),(12,-356)],[(2,1012)],[(0,1012)],[]],[[(5,1011)],[(1,1012)],[(3,1012)],[(10,436)],[(2,1012)],[(6,1011)]],[[(7,1012)],[(0,1012)],[(1,1012)],[(3,1012)],[(10,-145),(11,411)],[(4,1012)]],[[],[(9,1011)],[],[(7,1011)],[(5,1012)],[(10,-146),(11,-206),(12,-354)]]]
private def aG2 : L1M := [[[(5,526)],[(7,482)],[(1,9940)],[(3,619)],[(15,323)],[(0,9943)],[(0,24),(10,460)],[(9,-39),(17,287)]],[[(12,-41),(13,351)],[(18,-141),(20,178)],[(8,482)],[(12,452)],[(18,262)],[(11,-40),(14,348)],[(2,9940)],[(11,459)]],[[(0,22),(10,-41),(19,258)],[(4,619)],[(9,469)],[(16,323)],[(6,526)]]]
private theorem ok1_2_0 : h1c aP2 61 1000 16 8 aH2 aG2 0 21 = true := by decide
private def aP3 : LN := [3,5,6,7,8,10]
private def aH3 : L1M := [[[(13,-438)],[(8,981)],[(10,981)],[(4,981)],[(6,981)],[]],[[(9,981)],[(12,-125),(14,420)],[(1,1009)],[(3,1009)],[(0,1015)],[(6,981)]],[[(11,981)],[(2,1009)],[(12,438)],[(1,1015)],[(3,1009)],[(4,981)]],[[(5,981)],[(0,1009)],[(2,1015)],[(12,-187),(14,-187),(15,349)],[(1,1009)],[(10,981)]],[[(7,981)],[(3,1015)],[(0,1009)],[(2,1009)],[(12,-125),(14,-233),(15,-349)],[(8,981)]],[[],[(7,981)],[(5,981)],[(11,981)],[(9,981)],[(13,438)]]]
private def aG3 : L1M := [[[(4,959)],[(9,767)],[(10,767)],[(11,767)],[(12,767)],[(0,24322)],[(7,935)],[(2,-71),(19,296)]],[[(5,-72),(17,547)],[(0,2595),(1,1101)],[(13,767)],[(5,959)],[(0,2595),(1,-612),(8,818)],[(3,-71),(20,295)],[(14,767)],[(3,973)]],[[(7,-74),(18,375)],[(15,767)],[(2,976)],[(16,767)],[(6,959)]]]
private theorem ok1_3_0 : h1c aP3 59 1000 16 16 aH3 aG3 0 21 = true := by decide
private def aP4 : LN := [0,1,2,4,6,10,15]
private def aH4 : L1M := [[[(14,-143),(15,-109),(16,345)],[(7,902)],[(8,902)],[(6,908)],[],[(4,894)],[(5,912)]],[[(6,902)],[(14,-116),(15,-267),(16,-261)],[(7,909)],[(9,902)],[(10,907)],[(1,929)],[(13,886)]],[[(9,902)],[(6,909)],[(14,-145),(15,354),(16,-78)],[(8,908)],[(2,929)],[],[]],[[(7,908)],[(8,902)],[(9,908)],[(14,390)],[],[(12,892)],[(0,910)]],[[],[(11,907)],[(3,929)],[],[(14,191),(15,-132),(16,256)],[(2,773)],[(1,936)]],[[(5,894)],[(0,929)],[],[(13,892)],[(3,773)],[(14,-70),(15,384)],[(10,781)]],[[(4,912)],[(12,886)],[],[(1,910)],[(0,936)],[(11,781)],[(14,-151),(15,324),(16,-143)]]]
private def aG4 : L1M := [[[(5,277),(15,419)],[(9,-147),(27,242)],[(18,-233),(26,279)],[(14,55),(21,385)],[(1,9428)],[(6,564)],[(19,390)],[(18,395)]],[[(10,52),(24,342)],[(5,193),(15,-72),(20,389)],[(23,350)],[(16,399)],[(4,1408),(22,370)],[(14,429)],[(9,501)],[(17,396)]],[[(2,8936)],[(3,8924)],[(10,453)],[(0,9434)],[(12,440)],[(25,292)],[(2,1448),(11,446)],[(4,5501)]],[[(8,506)],[(13,434)],[(5,1786)],[(0,-442),(7,508)]]]
private theorem ok1_4_0 : h1c aP4 3 50 64 8 aH4 aG4 0 7 = true := by decide
private theorem ok1_4_7 : h1c aP4 3 50 64 8 aH4 aG4 7 7 = true := by decide
private theorem ok1_4_14 : h1c aP4 3 50 64 8 aH4 aG4 14 7 = true := by decide
private theorem ok1_4_21 : h1c aP4 3 50 64 8 aH4 aG4 21 7 = true := by decide
private def aP5 : LN := [0,1,2,3,5]
private def aH5 : L1M := [[[(4,-145),(5,-206),(6,-356)],[(1,1012)],[(3,1012)],[(0,1012)],[]],[[(2,1012)],[(4,-145),(5,411)],[(1,1012)],[(3,1012)],[]],[[(0,1012)],[(2,1012)],[(4,436)],[(1,1012)],[]],[[(3,1012)],[(0,1012)],[(2,1012)],[(4,-145),(5,-206),(6,356)],[]],[[],[],[],[],[]]]
private def aG5 : L1M := [[[(7,447)],[(8,-41),(10,342)],[(5,-40),(12,252)],[(11,268)],[(0,11093)],[(5,465)],[(11,-137),(14,214)],[(6,-41),(9,342)]],[[(1,11093)],[(6,455)],[(7,-41),(13,251)],[(2,11093)],[(8,447)],[(3,11093)],[(4,3518)]]]
private theorem ok1_5_0 : h1c aP5 61 1000 16 8 aH5 aG5 0 15 = true := by decide
private def aP6 : LN := [0,2,3,4,6,10,15]
private def aH6 : L1M := [[[(14,-292),(15,-409),(16,713)],[(7,2023)],[(6,2024)],[(9,2023)],[],[(12,2020)],[(13,2017)]],[[(6,2023)],[(14,-289),(15,823)],[(8,2023)],[(7,2024)],[(2,1989)],[(5,2026)],[(11,2014)]],[[(7,2024)],[(9,2023)],[(14,872)],[(8,2024)],[],[(10,2023)],[(4,2022)]],[[(8,2023)],[(6,2024)],[(9,2024)],[(14,-292),(15,-413),(16,-711)],[],[],[(0,1773)]],[[],[(3,1989)],[],[],[(14,410),(16,569)],[(2,2059)],[(1,2079)]],[[(13,2020)],[(4,2026)],[(11,2023)],[],[(3,2059)],[(14,-290),(15,-426),(16,-702)],[]],[[(12,2017)],[(10,2014)],[(5,2022)],[(1,1773)],[(0,2079)],[],[(14,-286),(15,-365),(16,-647)]]]
private def aG6 : L1M := [[[(3,138),(19,866)],[(23,818)],[(20,215),(26,643)],[(17,211),(22,834)],[(1,21345)],[(14,930)],[(21,859)],[(17,880)]],[[(3,134),(19,192),(24,767)],[(16,207),(25,728)],[(9,1006)],[(5,20),(11,990)],[(13,952)],[(16,896)],[(23,453),(27,505)],[(2,21130)]],[[(18,869)],[(15,909)],[(20,861)],[(0,23650)],[(4,19874)],[(10,995)],[(5,4241)],[(6,3990)]],[[(8,1056)],[(12,965)],[(3,20089)],[(0,2219),(7,1998)]]]
private theorem ok1_6_0 : h1c aP6 61 1000 32 8 aH6 aG6 0 7 = true := by decide
private theorem ok1_6_7 : h1c aP6 61 1000 32 8 aH6 aG6 7 7 = true := by decide
private theorem ok1_6_14 : h1c aP6 61 1000 32 8 aH6 aG6 14 7 = true := by decide
private theorem ok1_6_21 : h1c aP6 61 1000 32 8 aH6 aG6 21 7 = true := by decide
private def aP7 : LN := [2,3,5,10]
private def aH7 : L1M := [[[],[],[],[]],[[],[],[],[]],[[],[],[],[]],[[],[],[],[]]]
private def aG7 : L1M := [[[(6,107)],[(0,3509)],[(1,3509)],[(2,3509)],[(7,107)],[(3,3509)],[(4,3509)],[(8,107)]],[[(5,3509)],[(9,107)]]]
private theorem ok1_7_0 : h1c aP7 31 125 16 8 aH7 aG7 0 10 = true := by decide
private def aP8 : LN := [1,2,3,5,10]
private def aH8 : L1M := [[[(2,95)],[(0,329)],[],[],[]],[[(1,329)],[(2,-30),(3,-15)],[(0,329)],[],[]],[[],[(1,329)],[(2,58),(3,75)],[],[]],[[],[],[],[],[]],[[],[],[],[],[]]]
private def aG8 : L1M := [[[(12,319)],[(14,170)],[(7,7153)],[(0,7348)],[(1,7348)],[(7,1414),(10,352)],[(13,192)],[(2,7348)]],[[(3,7348)],[(11,333)],[(4,7348)],[(5,7348)],[(8,1553)],[(6,7348)],[(9,1553)]]]
private theorem ok1_8_0 : h1c aP8 22 125 16 16 aH8 aG8 0 15 = true := by decide
private def aP9 : LN := [0,1,2,3,6,10,15]
private def aH9 : L1M := [[[(16,-130),(17,368)],[(12,905)],[(10,905)],[(11,905)],[],[(8,907)],[(9,903)]],[[(13,905)],[(16,390)],[(12,905)],[(10,905)],[(0,932)],[(2,786)],[]],[[(11,905)],[(13,905)],[(16,-131),(17,-184),(18,-318)],[(12,905)],[(4,918)],[(15,894)],[(6,907)]],[[(10,905)],[(11,905)],[(13,905)],[(16,-131),(17,-183),(18,319)],[],[(7,913)],[(14,905)]],[[],[(1,932)],[(5,918)],[],[(16,-258),(17,130),(18,263)],[(4,893)],[(2,930)]],[[(9,907)],[(3,786)],[(14,894)],[(6,913)],[(5,893)],[(16,386),(17,-10),(18,-54)],[(0,725)]],[[(8,903)],[],[(7,907)],[(15,905)],[(3,930)],[(1,725)],[(16,390),(17,10),(18,8)]]]
private def aG9 : L1M := [[[(3,7),(18,431)],[(14,440)],[(12,50),(17,435)],[(8,91),(24,369)],[(0,9387)],[(25,366)],[(19,431)],[(12,447)]],[[(8,494)],[(9,494)],[(10,485)],[(15,438)],[(2,8892)],[(9,45),(13,442)],[(3,46),(18,51),(21,421)],[(26,334)]],[[(6,525)],[(4,584)],[(14,51),(20,422)],[(1,9302)],[(5,534)],[(22,389)],[(6,-140),(23,383)],[(2,3336),(27,267)]],[[(7,525)],[(11,454)],[(3,3473)],[(16,436)]]]
private theorem ok1_9_0 : h1c aP9 3 50 64 8 aH9 aG9 0 7 = true := by decide
private theorem ok1_9_7 : h1c aP9 3 50 64 8 aH9 aG9 7 7 = true := by decide
private theorem ok1_9_14 : h1c aP9 3 50 64 8 aH9 aG9 14 7 = true := by decide
private theorem ok1_9_21 : h1c aP9 3 50 64 8 aH9 aG9 21 7 = true := by decide
private def aP10 : LN := [1,3,5,6,10]
private def aH10 : L1M := [[[],[],[(0,305)],[(1,305)],[]],[[],[],[],[],[]],[[(2,305)],[],[],[],[(1,301),(4,48)]],[[(3,305)],[],[],[],[(0,301),(5,48)]],[[],[],[(3,301),(6,48)],[(2,301),(7,48)],[]]]
private def aG10 : L1M := [[[(10,107)],[(0,3509)],[(8,639)],[(9,639)],[(1,3509)],[(11,107)],[(2,3509)],[(3,3509)]],[[(4,3509)],[(12,107)],[(1,2640),(5,2312)],[(6,651)],[(13,107)],[(7,651)],[(14,107)]]]
private theorem ok1_10_0 : h1c aP10 31 125 16 8 aH10 aG10 0 15 = true := by decide
private def aP11 : LN := [0,1,3,4,6,10,15]
private def aH11 : L1M := [[[(12,-67),(13,-95),(14,-156)],[(6,453)],[(9,452)],[(7,452)],[],[(4,451)],[(5,454)]],[[(7,453)],[(12,195)],[(8,453)],[(9,452)],[(0,466)],[(3,456)],[(11,449)]],[[(8,452)],[(9,453)],[(12,-68),(13,183),(14,-4)],[(6,453)],[],[],[]],[[(6,452)],[(8,452)],[(7,453)],[(12,-63),(13,-92),(14,161)],[],[(10,452)],[(2,453)]],[[],[(1,466)],[],[],[(12,-130),(13,-145)],[],[(3,460)]],[[(5,451)],[(2,456)],[],[(11,452)],[],[(12,-80),(13,178),(14,-3)],[(0,385)]],[[(4,454)],[(10,449)],[],[(3,453)],[(2,460)],[(1,385)],[(12,-58),(13,186)]]]
private def aG11 : L1M := [[[(6,26),(10,1035)],[(18,102),(19,852)],[(15,911)],[(9,167),(20,836)],[(3,18660)],[(24,615)],[(25,593)],[(11,90),(14,940)]],[[(9,1066)],[(6,47),(10,86),(13,992)],[(8,1196)],[(26,586)],[(1,2028),(23,649)],[(18,886)],[(11,1003)],[(0,20748)]],[[(5,17787)],[(4,17789)],[(15,99),(22,738)],[(2,18712)],[(27,197)],[(7,1242)],[(12,997)],[(1,20635)]],[[(21,827)],[(16,907)],[(6,3657)],[(2,-392),(17,897)]]]
private theorem ok1_11_0 : h1c aP11 3 50 32 32 aH11 aG11 0 7 = true := by decide
private theorem ok1_11_7 : h1c aP11 3 50 32 32 aH11 aG11 7 7 = true := by decide
private theorem ok1_11_14 : h1c aP11 3 50 32 32 aH11 aG11 14 7 = true := by decide
private theorem ok1_11_21 : h1c aP11 3 50 32 32 aH11 aG11 21 7 = true := by decide
private def l1Grids : List (Nat × Nat) := [(33855,36),(1071,61),(1505,61),(1512,59),(33879,60),(47,61),(33885,61),(1068,248),(1070,176),(33871,60),(1130,248),(33883,60)]
private def l1Pts : List LN := [aP0,aP1,aP2,aP3,aP4,aP5,aP6,aP7,aP8,aP9,aP10,aP11]
private def bP0 : LN := [2,3,5,6,10]
private def bH0 : L2M := [[[[(2,22),(26,10),(27,-6),(33,-3),(36,46)],[(7,210)],[(8,210)],[(16,-15),(21,171)],[]],[[(1,121),(29,-40),(35,-64)],[(2,104),(26,-15),(27,57),(33,98)],[(20,164)],[(8,153),(18,93)],[]],[[(0,121),(28,-40),(34,-64)],[(19,164)],[(2,104),(26,-15),(27,57),(33,-97),(36,-15)],[(7,153),(17,93)],[]],[[(3,92),(6,24),(25,159)],[(0,289)],[(1,289)],[(2,92),(26,143),(27,-25),(36,-9)],[(16,-15),(21,171)]],[[(11,120),(32,101)],[(4,39),(10,-27),(13,202)],[(5,39),(9,-27),(12,202)],[(3,109),(6,210)],[(2,77),(26,64),(27,134)]]],[[[(15,195)],[(1,16)],[],[(20,182)],[]],[[(3,259)],[(0,85),(28,113)],[(1,85),(29,113)],[(2,262)],[(16,192)]],[[(5,9),(9,210)],[(3,95),(6,24),(25,-74),(30,-4),(31,-105)],[(15,149)],[(1,125),(29,-11),(35,67)],[(8,-50),(18,183)]],[[(23,170)],[(11,123),(32,28),(37,-7),(40,28)],[],[(5,217)],[(1,104),(29,25),(35,-20),(39,32)]]],[[[(14,195)],[],[(0,16)],[(19,182)],[]],[[(4,9),(10,210)],[(14,149)],[(3,95),(6,24),(25,-74),(30,-4),(31,105)],[(0,125),(28,-11),(34,67)],[(7,-50),(17,183)]],[[(22,170)],[],[(11,123),(32,28),(37,-7),(40,28)],[(4,217)],[(0,104),(28,25),(34,-20),(38,32)]]],[[[(11,207)],[(4,-69),(10,165),(13,67),(42,26)],[(5,-69),(9,165),(12,67),(41,26)],[(3,-7),(6,20),(25,-11),(30,-22)],[(2,111),(26,158)]],[[(24,159)],[(22,156),(44,12)],[(23,156),(43,12)],[(11,177),(32,-18),(37,-7)],[(3,51),(6,85),(25,-102),(30,111)]]],[[[],[],[],[(24,159)],[(11,36),(32,-8),(37,37)]]]]
private def bG0 : L2M := [[[[(30,131)],[(21,449)],[(20,464)],[(5,2),(28,166)],[(9,240),(10,1640)]],[[(18,555)],[(5,1774)],[(6,874),(26,295)],[(11,1609)]],[[(19,553)],[(7,874),(27,264)],[(12,1609)]],[[(9,47),(10,326),(31,130)],[(0,89),(8,1719)]],[[(13,1509)]]],[[[(22,420)],[(6,1751)],[(14,686)],[(1,1798)]],[[(7,1751)],[(9,1678)],[(0,2342)]],[[(11,564),(16,660)],[(24,335)]],[[(3,1786)]]],[[[(23,420)],[(15,686)],[(2,1798)]],[[(12,564),(17,660)],[(25,335)]],[[(4,1786)]]],[[[(0,24),(8,335),(33,112)],[(13,302),(34,95)]],[[(32,127)]]],[[[(29,135)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 7 40 16 8 bH0 bG0 0 5 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 7 40 16 8 bH0 bG0 5 5 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 7 40 16 8 bH0 bG0 10 5 = true := by decide
private def bP1 : LN := [1,2,3,5,6,10]
private def bH1 : L2M := [[[[(2,94),(23,119),(44,-11),(48,148),(59,-44),(65,154)],[(21,-109),(33,942)],[],[(32,973)],[(27,619),(78,45)],[]],[[(5,-25),(10,509),(16,397),(42,23),(49,17),(54,526),(64,40)],[(2,51),(23,929),(44,38),(48,-173),(59,8),(65,-30)],[(21,-109),(33,942)],[(15,224),(17,-385),(39,900)],[(32,801),(38,515),(72,96)],[]],[[(0,864),(47,764)],[(5,718),(10,224),(16,1106)],[(2,449),(23,522),(44,-187),(48,743)],[(28,1020)],[(15,1116)],[(58,488)]],[[(4,-88),(11,604),(45,547),(46,91),(50,191),(67,140)],[(20,1077)],[],[(2,549),(23,-15),(44,-565),(48,-142),(59,-70),(65,-51),(68,131)],[(21,550),(33,741),(75,89)],[(27,1022)]],[[(3,328),(6,239),(29,219),(43,169),(52,111),(53,623)],[(4,991),(11,501),(45,785)],[(20,96),(25,1040)],[(5,600),(10,1212)],[(2,597),(23,-61),(44,833)],[(32,904),(38,47),(72,71)]],[[(1,408),(51,230),(55,609)],[(9,123),(12,288),(14,1135)],[(19,-19),(37,915)],[(3,624),(6,467),(29,1011)],[(4,575),(11,1207)],[(2,419),(23,281),(44,6),(48,223),(59,438)]]],[[[(0,809),(47,-295),(56,-31),(57,-513),(82,30)],[(5,37),(10,-7),(16,128),(42,-46),(49,20),(54,-220),(64,-8)],[(2,157),(23,1053)],[(22,631),(28,-492),(77,-38)],[(15,-203),(17,-111),(39,872),(70,116)],[]],[[(34,938)],[(0,620),(47,-469),(56,-65),(57,-495),(82,26)],[(5,551),(10,-249),(16,51),(42,214),(49,-121),(54,610)],[(31,579)],[(22,1054)],[]],[[(3,660),(6,737),(29,-217),(43,861)],[(4,560),(11,-101),(45,117),(46,774)],[(20,871),(25,-197),(73,26)],[(5,429),(10,280),(16,-141),(42,25),(49,709)],[(2,968),(23,943),(44,-23),(48,-10),(59,-30),(68,-30)],[(32,-290),(38,909)]],[[(7,432),(8,26),(13,1139)],[(3,348),(6,251),(29,-405),(43,-313),(52,675)],[(4,1393)],[(0,1559)],[(5,407),(10,502),(16,-383),(42,-226),(49,-595),(54,-262),(64,158)],[(15,-203),(17,-111),(39,872),(70,116)]],[[(24,149),(36,916)],[(1,786),(51,692)],[(9,110),(12,1202)],[(7,-499),(8,-149),(13,577),(35,796),(74,88)],[(3,260),(6,1335)],[(5,488),(10,544),(16,38),(42,877)]]],[[[],[(34,938)],[(0,114),(47,135),(56,174),(57,-93),(82,23)],[],[(31,1001)],[]],[[(7,-52),(8,1253)],[(3,1408)],[(4,450),(11,60),(45,180),(46,38),(50,696)],[(0,492),(47,-149),(56,64),(57,543)],[(5,1371)],[(15,114),(17,1103)]],[[(41,525),(83,23)],[(7,1262)],[(3,453),(6,251),(29,9),(43,-139),(52,-554),(53,304),(60,-14),(66,-84)],[(34,765)],[(0,596),(47,141),(56,-188),(57,211),(82,-24)],[(22,568),(28,717),(77,68)]],[[],[(24,496),(36,683),(61,429)],[(1,621),(51,25),(55,230),(62,370)],[(41,883)],[(7,232),(8,334),(13,-499),(35,937)],[(0,659),(47,54),(56,577)]]],[[[(9,743),(12,-390),(14,-310),(18,414),(71,105)],[(19,461),(37,-149),(80,33)],[],[(4,152),(11,108),(45,12),(46,36),(50,-65),(67,-53),(76,86)],[(20,780),(25,-290),(73,93)],[(21,1057)]],[[(1,1549)],[(9,267),(12,-270),(14,-95),(18,1092)],[(19,1084)],[(3,495),(6,-132),(29,204),(43,469),(52,-184),(53,-425),(60,-32),(66,144)],[(4,537),(11,-23),(45,-125),(46,-630),(50,-246),(67,82),(76,-9)],[(2,1416)]],[[(40,884)],[(26,478)],[],[(1,525),(51,-95),(55,-194),(62,-269),(63,207)],[(9,1235)],[(4,371),(11,413),(45,-283),(46,411),(50,310),(67,-102),(76,30),(84,3)]]],[[[(24,524),(36,-411),(61,-76),(81,31)],[(1,905),(51,-117),(55,-133),(62,145),(63,-73),(69,126)],[(9,-429),(12,213),(14,-95),(18,954),(71,14)],[(7,736),(8,-317),(13,382),(35,-148),(74,92)],[(3,-30),(6,122),(29,-5),(43,150),(52,-126),(53,17),(60,-83)],[(5,509),(10,606),(16,-350),(42,-65),(49,-591),(54,-305),(64,156)]],[[(30,627)],[(40,865),(79,40)],[(26,1029)],[(24,1048)],[(1,720),(51,-277),(55,-129),(62,116),(63,-73),(69,125)],[(3,65),(6,456),(29,429),(43,-460),(52,-26),(53,-86),(60,431)]]],[[[],[],[],[(30,1008)],[(40,865),(79,40)],[(1,171),(51,137),(55,-24),(62,148)]]]]
private def bG1 : L2M := [[[[(50,675)],[(49,675)],[(41,742)],[(26,1342)],[(9,6282),(22,1763)],[(6,8033)]],[[(41,-5),(45,708)],[(39,-124),(53,606)],[(9,7518)],[(8,6229),(18,2146),(25,1456)],[(1,2460),(13,6612)]],[[(17,4433)],[(8,7605)],[(5,5166),(31,964)],[(7,7943)]],[[(24,1588)],[(6,4801),(15,4592),(20,2428)],[(10,7450)]],[[(1,-1381),(13,-1809),(19,2025),(23,1637)],[(2,8451)]],[[(3,8398)]]],[[[(39,759)],[(17,813),(38,759)],[(8,1985),(18,2700)],[(5,-11),(31,119),(47,687)],[(7,-3114),(14,6017)]],[[(54,594)],[(5,8037)],[(4,4684),(32,876)],[(16,4920)]],[[(6,1861),(15,5594)],[(1,4443),(13,504),(19,2615)],[(2,4602),(29,181),(33,873)]],[[(7,-616),(14,1148),(28,211),(44,723)],[(0,3540),(34,852)]],[[(42,121),(43,724)]]],[[[(51,675)],[(4,8213)],[(52,674)],[(11,7287)]],[[(1,8549)],[(7,404),(14,5304),(28,1279)],[(0,8984)]],[[(16,-918),(35,779)],[(40,757)]],[[(12,6615)]]],[[[(27,1318)],[(10,2880),(21,1768)],[(30,1021)]],[[(2,1758),(29,1186)],[(3,3369),(55,429)]],[[(46,696)]]],[[[(0,687),(34,-33),(37,761)],[(42,736)]],[[(36,765)]]],[[[(48,683)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 173 1000 16 8 bH1 bG1 0 3 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 173 1000 16 8 bH1 bG1 3 3 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 173 1000 16 8 bH1 bG1 6 3 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 173 1000 16 8 bH1 bG1 9 3 = true := by decide
private theorem ok2_1_4 : h2cSlice bP1 173 1000 16 8 bH1 bG1 12 3 = true := by decide
private theorem ok2_1_5 : h2cSlice bP1 173 1000 16 8 bH1 bG1 15 3 = true := by decide
private theorem ok2_1_6 : h2cSlice bP1 173 1000 16 8 bH1 bG1 18 3 = true := by decide
private def bP2 : LN := [0,1,2,5,6]
private def bH2 : L2M := [[[[(0,34),(31,11),(36,6),(39,3),(41,7),(42,84)],[(22,323)],[],[(17,360)],[]],[[(4,44),(5,141),(8,68),(29,261)],[(0,220),(31,242)],[(22,323)],[(6,381)],[(17,244)]],[[(1,236),(32,-47),(35,215)],[(4,222),(5,143),(8,374)],[(0,236),(31,-47),(36,215)],[(7,101),(23,298)],[(6,101),(24,298)]],[[(2,171),(19,-19),(33,221)],[(10,13),(14,227),(26,281)],[],[(0,181),(31,-140),(36,-37),(39,140)],[(22,272),(55,29)]],[[(3,171),(20,-19),(34,221)],[(2,479)],[(10,372)],[(4,192),(5,422)],[(0,181),(31,-140),(36,-37),(39,-93),(41,105)]]],[[[(1,273),(32,235),(35,44),(43,17)],[(4,6),(5,4),(8,47),(29,-60),(30,-51)],[(0,273),(31,235),(36,44),(42,17)],[(7,216),(23,-119),(49,54)],[(6,216),(24,-119),(50,54)]],[[(21,323)],[(1,220),(32,242)],[(4,147),(5,-18),(8,68),(29,41),(30,258)],[(18,244)],[(7,381)]],[[(3,479)],[(2,105),(19,46),(27,266)],[(10,13),(14,361)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,179)],[(0,495)]],[[(9,13),(15,227),(25,281)],[(3,105),(20,46),(28,266)],[(2,325),(19,351)],[(1,495)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,-159),(44,83)]]],[[[],[(21,323)],[(1,34),(32,11),(35,6),(38,3),(40,7),(43,84)],[],[(18,360)]],[[(9,372)],[(3,325),(20,351)],[(2,102),(19,138),(33,221)],[(1,181),(32,-140),(35,-37),(38,140)],[(4,464)]],[[],[(9,13),(15,361)],[(3,102),(20,138),(34,221)],[(21,272),(54,29)],[(1,181),(32,-140),(35,-37),(38,-93),(40,105)]]],[[[(13,-25),(16,361)],[(11,251),(52,32)],[],[(2,10),(19,4)],[(10,-95),(14,277),(26,132),(47,55)]],[[(12,365)],[(13,213),(16,229),(51,52)],[(11,365)],[(3,166),(20,72),(28,-180),(34,-140),(45,55)],[(2,166),(19,72),(27,-180),(33,-140),(46,55)]]],[[[],[(12,251),(53,32)],[(13,362)],[(9,-95),(15,277),(25,132),(48,55)],[(3,10),(20,4)]]]]
private def bG2 : L2M := [[[[(29,240)],[(28,265)],[(8,2511)],[(27,408)],[(7,2908)]],[[(8,507),(33,193)],[(19,937)],[(7,1930),(25,671)],[(1,3107)]],[[(9,2511)],[(1,782),(11,2440)],[(0,778),(10,2442)]],[[(20,903)],[(3,3035)]],[[(4,-197),(5,3025)]]],[[[(19,181),(34,150)],[(9,504),(32,193)],[(1,1694),(11,-887),(18,1010)],[(0,1693),(10,-883),(17,1015)]],[[(31,234)],[(0,3113)],[(6,1937),(24,676)]],[[(3,1929),(15,1194)],[(4,1638),(5,1740),(12,1511)]],[[(2,1941),(16,1170)]]],[[[(30,240)],[(6,2910)],[(26,415)]],[[(4,3034)],[(2,3038)]],[[(21,901)]]],[[[(22,768)],[(13,1198)]],[[(14,1198)]]],[[[(23,768)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 22 125 16 8 bH2 bG2 0 5 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 22 125 16 8 bH2 bG2 5 5 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 22 125 16 8 bH2 bG2 10 5 = true := by decide
private def bP3 : LN := [0,2,3,5,10]
private def bH3 : L2M := [[[[(1,20),(6,15),(15,-40),(17,-52)],[(4,361)],[(3,361)],[(5,309)],[]],[[(3,315),(27,-41),(38,-14)],[(1,151),(6,-38),(15,-74),(17,263)],[(9,295)],[(20,227)],[]],[[(4,315),(28,-41),(37,-14)],[(10,295)],[(1,151),(6,-38),(15,274)],[(21,227)],[]],[[(0,148),(7,298)],[(11,154),(22,-164),(35,104)],[(12,154),(23,-164),(34,104)],[(1,145),(6,275),(15,5),(17,7),(29,-41)],[(5,309)]],[[(2,172),(26,217)],[(13,281)],[(14,281)],[(0,424)],[(1,148),(6,105),(15,14),(17,19),(29,205)]]],[[[(9,295)],[(3,56),(27,-3),(38,73)],[],[],[]],[[(1,402)],[(4,174),(28,208)],[(3,174),(27,208)],[(5,41),(18,248)],[(16,268)]],[[(12,283)],[(0,131),(7,-4),(19,-12),(40,69)],[],[(3,136),(27,25),(38,-10),(41,58),(44,17)],[(20,195),(33,116)]],[[(14,139),(24,-165),(31,117)],[(2,115),(26,34),(36,74)],[],[(12,96),(23,224)],[(3,129),(27,28),(38,-7),(41,67)]]],[[[(10,295)],[],[(4,56),(28,-3),(37,73)],[],[]],[[(11,283)],[],[(0,131),(7,-4),(19,-12),(40,69)],[(4,136),(28,25),(37,-10),(42,58),(43,17)],[(21,195),(32,116)]],[[(13,139),(25,-165),(30,117)],[],[(2,115),(26,34),(36,74)],[(11,96),(22,224)],[(4,129),(28,28),(37,-7),(42,67)]]],[[[(2,361)],[(13,99),(25,222)],[(14,99),(24,222)],[(0,24),(7,-37),(19,-49)],[(1,178),(6,299)]],[[(8,295)],[],[],[(2,316),(26,-41),(39,-14)],[(0,153),(7,-113),(19,247)]]],[[[],[],[],[(8,295)],[(2,58),(26,-12),(36,-10),(39,70)]]]]
private def bG3 : L2M := [[[[(21,509),(33,159)],[(16,563),(31,173)],[(17,563),(25,248)],[(0,-4),(22,278)],[(1,316),(14,2951)]],[[(26,243)],[(21,2580)],[(7,4334)],[(5,4493)]],[[(30,177)],[(6,4336)],[(4,4495)]],[[(1,68),(14,592),(24,252)],[(20,2740)]],[[(15,2885)]]],[[[(27,240)],[(16,2868)],[(12,3437)],[(10,3461)]],[[(17,2868)],[(0,5122)],[(1,5111)]],[[(5,629),(19,2822)],[(2,4883)]],[[(8,3462)]]],[[[(28,240)],[(13,3437)],[(11,3461)]],[[(4,629),(18,2822)],[(3,4883)]],[[(9,3462)]]],[[[(20,554),(34,123)],[(15,564),(23,257)]],[[(32,165)]]],[[[(29,236)]]]]
private theorem ok2s_3 : (sp4Sorted bH3 && sp4Sorted bG3) = true := by decide
private theorem ok2_3_0 : h2cSlice bP3 22 125 16 8 bH3 bG3 0 5 = true := by decide
private theorem ok2_3_1 : h2cSlice bP3 22 125 16 8 bH3 bG3 5 5 = true := by decide
private theorem ok2_3_2 : h2cSlice bP3 22 125 16 8 bH3 bG3 10 5 = true := by decide
private def bP4 : LN := [0,1,3,5,6]
private def bH4 : L2M := [[[[(3,31),(20,5),(29,17),(33,-12),(37,-33),(45,16)],[(5,6)],[(10,-7),(15,182)],[(12,184)],[]],[[(4,104),(19,19),(30,132)],[(3,104),(20,19),(29,132)],[(2,259)],[(13,174),(22,47)],[(12,174),(23,47)]],[[(2,97),(25,-54),(28,142)],[(10,-7),(15,182)],[(3,73),(20,166),(29,-29),(37,6),(45,-3)],[(21,157)],[]],[[(0,116),(32,-27),(36,-67),(42,-9)],[(7,141)],[(26,150)],[(3,98),(20,8),(29,-45),(33,89)],[(5,208)]],[[(1,116),(31,-27),(35,-67),(43,-9)],[(0,275)],[(9,189)],[(4,259)],[(3,98),(20,8),(29,-45),(33,-67),(37,58)]]],[[[(6,6)],[(4,31),(19,5),(30,17),(34,-12),(38,-33),(44,16)],[(11,-7),(14,182)],[],[(13,184)]],[[(11,-7),(14,182)],[(2,97),(25,152)],[(4,73),(19,166),(30,-29),(38,6),(44,-3)],[],[(21,157)]],[[(1,275)],[(0,116),(32,-27),(36,67)],[(9,69),(18,-89),(24,152)],[(4,98),(19,8),(30,-45),(34,89)],[(3,259)]],[[(8,141)],[(1,116),(31,-27),(35,67)],[(27,150)],[(6,208)],[(4,98),(19,8),(30,-45),(34,-67),(38,58)]]],[[[(4,100),(19,170)],[(3,100),(20,170)],[(2,13),(25,-19),(28,-28)],[(13,-33),(22,152)],[(12,-33),(23,152)]],[[(9,-66),(18,92),(24,152)],[(26,144),(39,42)],[(0,97),(32,13),(42,28)],[(2,95),(25,-3),(28,-4),(41,36)],[(10,184)]],[[(27,144),(40,42)],[(9,55),(18,181)],[(1,97),(31,13),(43,28)],[(11,184)],[(2,95),(25,-3),(28,-4),(41,36)]]],[[[(16,182)],[],[],[(0,14)],[(7,191)]],[[(17,156)],[(16,156)],[],[(1,92),(31,102)],[(0,92),(32,102)]]],[[[],[(17,182)],[],[(8,191)],[(1,14)]]]]
private def bG4 : L2M := [[[[(29,273)],[(14,2811)],[(31,263)],[(19,1994)],[(7,3559)]],[[(15,2811)],[(11,3169)],[(7,2288),(12,491),(16,2046)],[(8,2288),(13,497),(17,2044)]],[[(14,550),(33,205)],[(3,3957)],[(0,1342),(1,4477)]],[[(21,1937)],[(10,2094),(25,1413)]],[[(9,3500)]]],[[[(30,273)],[(32,251)],[(8,3559)],[(18,2005)]],[[(15,550),(34,101)],[(0,4680)],[(4,3926)]],[[(10,3497)],[(9,2092),(24,1415)]],[[(20,1941)]]],[[[(11,607),(28,279)],[(7,-436),(12,2886)],[(8,-448),(13,2884)]],[[(5,3839)],[(2,4333)]],[[(6,3839)]]],[[[(26,856)],[(22,1804)]],[[(23,1804)]]],[[[(27,856)]]]]
private theorem ok2s_4 : (sp4Sorted bH4 && sp4Sorted bG4) = true := by decide
private theorem ok2_4_0 : h2cSlice bP4 7 40 16 16 bH4 bG4 0 5 = true := by decide
private theorem ok2_4_1 : h2cSlice bP4 7 40 16 16 bH4 bG4 5 5 = true := by decide
private theorem ok2_4_2 : h2cSlice bP4 7 40 16 16 bH4 bG4 10 5 = true := by decide
private def bP5 : LN := [0,3,5,6,7,10]
private def bH5 : L2M := [[[[(0,123),(52,65),(57,-23),(71,-9),(73,152)],[(9,-120),(15,11),(24,736)],[(21,-103),(50,559)],[(46,18),(63,424)],[(27,732)],[]],[[(1,434),(7,-22),(64,83),(68,335)],[(0,415),(52,-219),(57,18),(71,-254),(73,-118),(80,-63)],[(27,517),(61,445)],[(41,524)],[(22,751)],[]],[[(4,265),(32,98),(51,597)],[(3,1011)],[(0,315),(52,547),(57,-76),(71,-5),(73,-25),(80,73)],[(12,-336),(25,-82),(35,457),(58,509)],[(1,1068)],[(21,-89),(50,599)]],[[(5,484),(8,149),(56,55),(59,-5),(65,-275),(78,-42)],[(6,-127),(14,775)],[(16,770)],[(0,532),(52,258),(57,-60),(71,-133),(73,35),(80,-19)],[(12,337),(25,-39),(35,694)],[(22,153),(49,600)]],[[(3,402),(13,34),(53,166),(60,103),(70,307)],[(17,768)],[(9,212),(15,-238),(24,579),(39,154)],[(16,376),(38,177),(48,-461)],[(0,386),(52,-146),(57,-82),(71,303)],[(41,665)]],[[(2,399),(54,232),(69,331)],[(20,141),(30,723)],[(4,419),(32,709)],[(11,811)],[(6,115),(14,258),(29,728)],[(0,373),(52,103),(57,516)]]],[[[(16,20),(38,689)],[(1,103),(7,70),(64,-34),(68,68),(74,147)],[(22,510),(49,-448)],[(21,591),(50,-56)],[(46,546),(63,-246)],[]],[[(6,68),(14,-35),(29,-52),(34,705)],[(4,339),(32,139),(51,-99),(55,-10),(62,427)],[(1,440),(7,-59),(64,-48),(68,-252),(74,-82)],[(9,270),(15,771)],[(16,-196),(38,603),(48,138)],[(27,-80),(61,390)]],[[(11,208),(17,-83),(23,747)],[(5,375),(8,163),(56,-118),(59,504)],[(12,802)],[(1,263),(7,426),(64,47),(68,127),(74,-33),(84,-33)],[(9,-154),(15,291),(24,10),(39,674)],[(46,619)]],[[(4,1010)],[(3,167),(13,273),(53,-220),(60,-398),(70,147),(75,119)],[(0,1092)],[(12,207),(25,553),(35,-213),(58,333)],[(1,223),(7,236),(64,-189),(68,-89),(74,19),(84,38)],[(21,752)]],[[(18,52),(26,277),(42,656)],[(2,362),(54,185),(69,-135),(72,253)],[(6,874)],[(3,494),(13,797)],[(5,523),(8,850)],[(1,273),(7,176),(64,415)]]],[[[(2,489),(54,560)],[(20,758)],[(4,-12),(32,61),(51,-69),(55,-92),(62,-8),(76,-60),(79,77)],[(11,-103),(17,-75),(23,-63),(28,730)],[(6,-301),(14,-252),(29,263),(34,443),(37,20),(83,43)],[(0,392),(52,575)]],[[(36,280),(45,-35),(67,341)],[(18,446),(26,473),(42,-244)],[(5,381),(8,97),(56,58),(59,-58),(65,411)],[(4,328),(32,258),(51,-195),(55,211),(62,81),(66,348),(76,-51),(79,-53)],[(11,-82),(17,-121),(23,-8),(28,616),(81,-56)],[(16,75),(38,134),(48,609)]],[[(20,652),(30,-167),(43,286)],[(10,130),(19,-64),(31,664)],[(3,468),(13,-31),(53,21),(60,33),(70,-292),(75,8)],[(5,1009)],[(4,446),(32,86),(51,-126),(55,-154),(62,-324),(66,83),(76,105)],[(9,821)]],[[(47,618)],[(40,555)],[(2,405),(54,497),(69,-73),(72,-7),(77,90)],[(10,814)],[(18,-217),(26,732)],[(4,241),(32,216),(51,-169),(55,550)]]],[[[(20,62),(30,-69),(43,-358)],[(10,-318),(19,568),(31,52)],[(3,276),(13,330),(53,563)],[(5,92),(8,-62),(56,39),(59,84),(65,-56),(78,85)],[(4,433),(32,291),(51,-266),(55,179),(62,4),(66,374)],[(9,17),(15,-272),(24,-146),(39,646)]],[[(18,764)],[(2,1044)],[(6,-51),(14,-46),(29,-9),(34,-73),(37,690)],[(3,151),(13,325),(53,542),(60,-24),(70,74),(75,-80)],[(5,236),(8,183),(56,-254),(59,-335),(65,-174),(78,-84)],[(1,527),(7,868)]],[[],[(33,557)],[(36,694)],[(2,466),(54,-207),(69,89),(72,72),(77,-61),(82,54)],[(10,78),(19,759)],[(5,316),(8,129),(56,535)]]],[[[(10,-136),(19,-32),(31,718)],[(36,-131),(45,538),(67,238)],[(11,-251),(17,379),(23,326),(28,33),(81,60)],[(6,-55),(14,-107),(29,20),(34,-146),(37,597),(83,-31)],[(3,64),(13,102),(53,48),(60,17),(70,-33),(75,19)],[(12,-46),(25,734)]],[[(40,667)],[(44,582)],[(20,-232),(30,273),(43,655)],[(36,251),(45,626)],[(2,440),(54,14),(69,-124),(72,-234),(77,-11),(82,-54)],[(3,211),(13,314),(53,-99),(60,446)]]],[[[],[],[(47,541)],[(44,647)],[(33,708)],[(2,110),(54,103),(69,135),(72,34),(77,27),(82,-19)]]]]
private def bG5 : L2M := [[[[(50,447)],[(53,418)],[(36,536)],[(14,3676)],[(51,446)],[(3,5682)]],[[(41,513)],[(11,4217)],[(55,370)],[(36,-51),(42,509)],[(0,6533)]],[[(3,1001),(15,267),(20,94),(31,587)],[(1,-2046),(10,4735)],[(9,1620),(23,-77),(38,527)],[(4,1549),(8,4921)]],[[(9,-4340),(23,677)],[(0,1253),(29,610)],[(6,5176)]],[[(17,1733)],[(7,4996)]],[[(12,4137)]]],[[[(49,459)],[(14,2375),(30,603)],[(51,-42),(54,410)],[(11,2717),(40,514)],[(1,6239)]],[[(0,1641),(29,215),(44,500)],[(17,1266),(24,668)],[(3,-1360),(15,3155)],[(5,5285)]],[[(3,-295),(15,2189),(20,812)],[(1,1414),(10,2991),(18,899)],[(13,4036)]],[[(9,4780)],[(4,5474)]],[[(2,5836)]]],[[[(4,127),(8,889),(22,30),(25,664)],[(6,819),(28,632)],[(7,2939),(26,656)],[(12,1835),(39,524)]],[[(7,559),(26,100),(35,550)],[(5,3315),(19,815)],[(34,557)]],[[(13,-2965),(21,731)],[(16,1842)]],[[(46,491)]]],[[[(5,782),(19,-51),(32,584)],[(13,-545),(21,-150),(43,509)],[(16,1278),(27,638)]],[[(4,2035),(8,-820),(22,689)],[(2,2590),(33,564)]],[[(47,480)]]],[[[(6,1217),(28,64),(37,534)],[(45,495)]],[[(48,477)]]],[[[(52,439)]]]]
private theorem ok2s_5 : (sp4Sorted bH5 && sp4Sorted bG5) = true := by decide
private theorem ok2_5_0 : h2cSlice bP5 79 500 16 8 bH5 bG5 0 3 = true := by decide
private theorem ok2_5_1 : h2cSlice bP5 79 500 16 8 bH5 bG5 3 3 = true := by decide
private theorem ok2_5_2 : h2cSlice bP5 79 500 16 8 bH5 bG5 6 3 = true := by decide
private theorem ok2_5_3 : h2cSlice bP5 79 500 16 8 bH5 bG5 9 3 = true := by decide
private theorem ok2_5_4 : h2cSlice bP5 79 500 16 8 bH5 bG5 12 3 = true := by decide
private theorem ok2_5_5 : h2cSlice bP5 79 500 16 8 bH5 bG5 15 3 = true := by decide
private theorem ok2_5_6 : h2cSlice bP5 79 500 16 8 bH5 bG5 18 3 = true := by decide
private def bP6 : LN := [1,2,3,4,6,10,15]
private def bH6 : L2M := [[[[(4,26),(9,87),(32,219),(49,131),(91,-66),(110,-111),(125,-165),(132,73),(140,5),(153,-137)],[(10,550),(18,404),(58,-233),(103,-560),(124,-154),(144,-159)],[(2,755),(13,14),(39,-281),(102,25),(109,-412),(119,163),(129,274)],[(5,320),(7,124),(52,649),(96,244),(100,159),(115,-390),(128,99),(137,105),(149,149)],[(28,999)],[(26,676),(36,-126),(41,181),(67,-544),(94,-303),(150,142)],[(25,617),(31,-413),(44,234),(76,-327),(156,129)]],[[(6,485),(8,-14),(57,165),(82,147),(105,-63),(112,524)],[(4,359),(9,130),(32,32),(49,623),(91,117),(110,-382),(125,309)],[(10,1129)],[(2,1236)],[(23,1025)],[(17,1068)],[(30,439),(50,-241),(73,108),(83,762)]],[[(5,266),(7,172),(52,627),(96,335),(100,279),(115,-333),(128,117),(137,-54),(149,4),(178,-23)],[(6,1227)],[(4,192),(9,465),(32,-147),(49,162),(91,9),(110,546)],[(10,347),(18,1065)],[(22,141),(43,8),(45,941)],[(16,267),(19,379),(27,285),(66,-14),(68,279),(77,807)],[(37,-9),(53,912)]],[[(2,582),(13,-23),(39,-257),(102,-45),(109,-476),(119,58),(129,131),(133,-59),(152,-138)],[(5,521),(7,567),(52,915)],[(6,687),(8,321),(57,903)],[(4,168),(9,568),(32,31),(49,-267),(91,21),(110,-477),(125,36),(132,134),(140,-5),(153,137)],[(15,364),(21,33),(34,969)],[(3,450),(12,1103)],[(1,759),(14,495),(79,785)]],[[(0,487),(24,89),(107,-93),(108,551)],[(40,172),(61,895)],[(46,295),(75,-379),(89,304),(113,520)],[(29,267),(63,343),(72,6),(92,671)],[(4,597),(9,23),(32,-57),(49,4),(91,99),(110,24),(125,5),(127,-78),(132,-5),(140,181)],[(23,108),(70,-45),(74,791),(97,74),(138,187)],[(26,580),(36,-55),(41,118),(67,-425),(94,-302),(150,-47),(177,24)]],[[(1,472),(14,16),(79,322),(80,-161),(104,-261),(118,120),(126,292)],[(37,-34),(53,569),(85,327),(95,-256),(122,395)],[(30,985)],[(25,1017)],[(40,954)],[(4,550),(9,-16),(32,126),(49,-76),(91,-368),(110,72),(125,4),(127,283)],[(28,516),(64,621),(111,-54),(145,158)]],[[(3,340),(12,491),(47,-229),(54,-59),(117,-158),(120,98),(123,-329),(141,179)],[(16,1071)],[(17,159),(20,1054)],[(26,1008)],[(1,1247)],[(0,1254)],[(4,396),(9,104),(32,107),(49,-57),(91,689)]]],[[[(5,160),(7,726),(52,-266),(96,244),(100,159),(115,-390),(128,99),(137,105),(149,149)],[(6,119),(8,154),(57,104),(82,-138),(105,-84),(112,-122),(116,-159),(134,69),(154,137)],[(4,308),(9,103),(32,135),(49,649),(91,81),(110,-423),(125,180),(132,207)],[(10,567),(18,-395),(58,236),(103,513),(124,309)],[(22,-225),(43,948)],[(16,-113),(19,-217),(27,-243),(66,-13),(68,868)],[(37,959)]],[[(2,691),(13,233),(39,954)],[(5,140),(7,574),(52,-267),(96,132),(100,32),(115,-426),(128,39),(137,189)],[(6,585),(8,-55),(57,-258),(82,-107),(105,95),(112,-431),(116,69),(134,121),(154,-94),(159,-47),(164,-81)],[(4,433),(9,571),(32,208),(49,926)],[(15,1080)],[(3,566),(12,549),(47,-122),(54,909)],[(1,487),(14,1088)]],[[(10,345),(18,-563),(58,901)],[(2,499),(13,-67),(39,160),(102,93),(109,547)],[(5,361),(7,1169)],[(6,242),(8,129),(57,650),(82,107),(105,228),(112,-375),(116,305),(134,6),(154,-43),(159,47),(164,81)],[(42,-94),(84,755)],[(38,-4),(65,883)],[(11,351),(35,396),(56,-155),(59,352),(60,138),(87,718)]],[[(33,971)],[(0,350),(24,423),(107,-330),(108,93),(121,415)],[(40,-72),(61,396),(99,302),(114,517)],[(46,217),(75,-289),(89,710)],[(6,301),(8,273),(57,50),(82,667),(105,-81),(112,4),(116,25),(134,26),(154,-43),(159,129)],[(22,74),(43,716),(45,-148),(78,-170),(131,219)],[(17,556),(20,-257),(55,125),(69,676),(71,38),(157,129)]],[[(11,1121)],[(1,218),(14,515),(79,38),(80,4),(104,-59),(118,448)],[(37,670),(53,-122),(85,610),(95,-139),(122,176),(175,31)],[(30,310),(50,271),(73,853)],[(0,624),(24,1020)],[(6,299),(8,299),(57,-12),(82,310),(105,586)],[(23,145),(70,861)]],[[(38,-399),(65,182),(90,690)],[(3,304),(12,264),(54,467),(117,-44),(120,428)],[(16,268),(19,-170),(27,142),(66,29),(68,690),(77,-499),(147,-34),(176,30)],[(17,412),(20,37),(55,906)],[(11,338),(35,968)],[(33,162),(48,-175),(51,695),(81,-78),(93,295),(179,13)],[(6,330),(8,366),(57,19),(82,244),(105,-278),(112,-127),(116,462)]]],[[[(10,-214),(18,653),(58,235),(103,610)],[(2,211),(13,247),(39,674),(102,25),(109,-412),(119,163),(129,274)],[(5,162),(7,75),(52,108),(96,-138),(100,-180),(115,-144),(128,-56),(137,-30),(149,146),(178,23)],[(6,744),(8,-108),(57,-241),(82,8),(105,176),(112,-404),(116,214),(134,196)],[(42,47),(84,97),(88,716)],[(38,954)],[(11,-329),(35,34),(56,-101),(59,-30),(60,896)]],[[(4,437),(9,1147)],[(10,-437),(18,502),(58,901)],[(2,261),(13,212),(39,623),(102,90),(109,-352),(119,242),(129,187),(133,-143),(152,138)],[(5,113),(7,471),(52,182),(96,-84),(100,29),(115,514)],[(28,12),(64,123),(111,543)],[(26,-195),(36,-108),(41,952)],[(25,-204),(31,207),(44,943)]],[[(29,992)],[(33,210),(48,936)],[(0,521),(24,399),(107,-45),(108,91),(121,-155),(136,-45),(155,-4),(165,4),(167,43)],[(40,70),(61,295),(99,637)],[(5,636),(7,163),(52,-31),(96,-78),(100,25),(115,-164),(128,280)],[(15,256),(21,-217),(34,-233),(62,518),(86,718)],[(16,-128),(19,1056)]],[[(25,267),(31,204),(44,389),(76,817)],[(11,120),(35,-285),(56,38),(59,231),(60,721),(87,-414),(135,-13),(174,32)],[(1,265),(14,558),(79,7),(80,19),(104,-95),(118,-423),(126,-23),(148,-72),(151,14),(169,-7),(173,32)],[(37,-412),(53,196),(85,726)],[(33,-315),(48,468),(51,-33),(81,-306),(93,667)],[(5,467),(7,198),(96,643)],[(22,16),(43,108),(45,133),(78,798)]],[[(26,262),(36,-131),(41,222),(67,335),(94,648)],[(38,598),(65,-157),(90,604),(106,314),(172,33)],[(3,250),(12,314),(47,-65),(54,490),(117,-79),(120,-406),(123,-21),(141,-82),(142,-32),(143,-8),(171,35)],[(16,26),(19,280),(27,1003)],[(25,-154),(31,-186),(44,501),(76,574),(156,-123),(182,6)],[(29,71),(63,14),(72,794),(92,-185),(160,24),(180,11)],[(5,456),(7,232),(52,-6),(96,-92),(100,627)]]],[[[(6,205),(8,214),(57,662),(82,8),(105,176),(112,-404),(116,214),(134,196)],[(4,312),(9,679),(32,-74),(49,-278),(91,81),(110,-423),(125,180),(132,207)],[(10,-211),(18,-160),(58,663),(103,-563),(124,-155),(144,159)],[(2,104),(13,125),(39,148),(102,-113),(109,-131),(119,-138),(129,-43),(133,202)],[(23,-36),(70,-24),(74,-123),(97,640)],[(17,-30),(20,-290),(55,7),(69,-99),(71,856)],[(30,-235),(50,748),(73,-329),(83,357),(98,-63),(161,-9),(168,42)]],[[(46,938)],[(29,96),(63,892)],[(33,182),(48,148),(51,59),(81,770)],[(0,636),(24,-65),(107,158),(108,144),(121,121),(136,194)],[(2,367),(13,497),(39,-22),(102,-50),(109,-37),(119,-49),(129,33),(133,5),(139,187)],[(42,293),(84,362),(88,-138),(101,626)],[(3,566),(12,351),(47,937)]],[[(30,186),(50,922)],[(25,140),(31,984)],[(11,38),(35,-130),(56,-66),(59,898)],[(1,276),(14,347),(79,458),(80,152),(104,136),(118,-159),(126,-181),(148,150)],[(29,34),(63,230),(72,-28),(92,-635),(160,118)],[(2,403),(13,415),(39,21),(102,-293),(109,104),(119,431)],[(15,-145),(21,441),(34,127),(62,-452),(86,596),(130,139),(158,129)]],[[(17,-235),(20,239),(55,435),(69,-115),(71,753),(157,16),(170,36)],[(26,172),(36,-85),(41,319),(67,869)],[(38,-99),(65,508),(90,369),(106,568)],[(3,134),(12,569),(47,202),(54,72),(117,100),(120,-171),(123,378)],[(30,-337),(50,526),(73,-296),(83,521),(98,60),(161,116)],[(46,350),(75,826)],[(2,265),(13,550),(39,-71),(102,614)]]],[[[(11,102),(35,-265),(56,904)],[(1,399),(14,307),(79,41),(80,779)],[(37,-86),(53,-123),(85,79),(95,646)],[(30,-160),(50,-41),(73,144),(83,78),(98,640)],[(0,42),(24,68),(107,-9),(108,-9),(136,-14),(155,-20),(165,30),(167,14)],[(6,392),(8,310),(57,85),(82,763)],[(23,-343),(70,56),(74,829)]],[[(3,1233)],[(16,33),(19,39),(27,-219),(66,878)],[(17,-268),(20,214),(55,-110),(69,868)],[(26,7),(36,959)],[(1,330),(14,129),(79,18),(80,718),(104,-3),(118,-54),(126,8),(148,-28),(151,140)],[(0,330),(24,235),(107,563)],[(4,1229)]],[[(42,950)],[(15,-260),(21,286),(34,34),(62,893)],[(22,1025)],[(23,-201),(70,17),(74,699),(97,223),(138,55),(146,154)],[(3,617),(12,-110),(47,146),(54,64),(117,-243),(120,-138),(123,156),(141,61),(143,163)],[(11,-255),(35,317),(56,777),(59,29),(60,79),(87,9),(135,196)],[(0,613),(24,-13),(107,-262),(108,-441),(121,-41),(136,-133),(155,134)]]],[[[(15,-203),(21,606),(34,-303),(62,-358),(86,467),(130,221)],[(22,170),(43,29),(45,-136),(78,777),(131,153)],[(23,-71),(70,832),(74,-68),(97,176),(138,-3),(146,68),(181,8)],[(28,-145),(64,884)],[(16,-167),(19,-74),(27,-52),(66,638),(68,-3),(77,171),(147,154)],[(1,166),(14,119),(79,56),(80,46),(118,-8),(126,20),(148,23),(151,-27),(169,36)],[(40,589),(61,-206),(99,12),(114,29)]],[[(2,326),(13,1101)],[(5,1227)],[(6,385),(8,1160)],[(4,701),(9,91),(32,976)],[(15,160),(21,1031)],[(3,347),(12,60),(47,-194),(54,72),(117,455)],[(1,188),(14,165),(79,-125),(80,-45),(104,610)]]],[[[(46,-16),(75,550),(89,268),(113,145),(163,86)],[(29,-253),(63,141),(72,853)],[(33,-83),(48,-84),(51,920)],[(0,749),(24,-84),(107,-174),(108,-415),(121,-4),(136,-78),(155,107),(165,68)],[(2,246),(13,705),(39,-139),(102,519),(109,-33),(119,19),(129,-8),(133,5),(139,39),(152,-12),(166,64)],[(42,485),(84,-61),(88,-97),(101,-253),(162,97)],[(3,99),(12,97),(47,95),(54,36),(117,-17),(123,-64),(141,20),(142,176)]]]]
private def bG6 : L2M := [[[[(4,-170),(62,892)],[(11,1839),(63,288),(69,755)],[(57,-665),(58,-76),(73,718)],[(2,1946),(27,-535),(59,-286),(65,249),(71,725)],[(0,1176),(34,2831)],[(12,2289),(40,2349)],[(16,3764),(28,2315),(38,2433)]],[[(57,31),(58,-603),(73,23),(75,700)],[(2,1611),(27,-564),(59,259),(65,781)],[(3,1705),(31,-63),(60,301),(67,770)],[(22,3623),(46,1868)],[(14,6807)],[(9,3910),(23,5739)]],[[(3,1702),(31,-46),(60,270),(67,371),(70,-87),(80,637)],[(4,1898),(62,344),(66,325),(74,30),(82,632)],[(15,6500)],[(21,5860)],[(10,7107)]],[[(11,2112),(63,-231),(69,247),(81,633)],[(6,1579),(19,6165)],[(7,4582),(24,-557),(37,2496)],[(5,4482),(8,2636),(49,1662)]],[[(14,4340),(48,1752)],[(16,6367)],[(20,6032)]],[[(45,1998)],[(2,8227)]],[[(6,2998),(19,-4185),(44,25),(47,1803)]]],[[[(2,-332),(27,-37),(59,948)],[(3,2038),(31,-83),(60,-220),(67,216),(70,731)],[(4,1904),(62,298),(66,772)],[(15,2594),(35,124),(43,2116)],[(21,4508),(41,25),(68,769)],[(10,2876),(29,-966),(77,665)]],[[(4,2064),(62,-84),(66,111),(74,706)],[(11,1842),(63,207),(69,407),(81,-13),(83,590)],[(6,3904),(19,5222),(44,2000)],[(7,3471),(24,853),(37,8),(76,683)],[(5,3926),(8,-277),(49,-31),(72,722)]],[[(57,1042)],[(1,9893)],[(13,1510),(18,6253)],[(17,6264)]],[[(21,1105),(41,2308)],[(9,7138)],[(30,3628)]],[[(20,-1143),(32,3466)],[(3,8146)]],[[(1,712),(26,2643),(64,788)]]],[[[(11,-266),(63,861)],[(57,-5),(58,984)],[(1,1849),(26,5032)],[(13,-336),(18,3482),(52,-74),(61,894)],[(17,3555),(79,657)]],[[(2,1618),(27,-571),(59,347),(65,213),(71,91),(78,665)],[(0,11540)],[(12,7058)],[(16,3577),(28,4330)]],[[(7,-2483),(24,5701)],[(10,3749),(29,4144)],[(42,2137)]],[[(30,1603),(54,1168)],[(4,7956)]],[[(0,811),(34,825),(53,1279)]]],[[[(3,-320),(31,7),(60,902)],[(22,5842)],[(14,3634),(48,113),(56,1073)],[(9,678),(23,3537),(33,-32),(50,1448)]],[[(13,7031)],[(5,-308),(8,7299)],[(25,5698)]],[[(42,-8),(51,1446)],[(11,7098)]],[[(22,64),(46,7),(55,1077)]]],[[[(9,858),(23,264),(33,2922)],[(20,1163),(32,1183),(36,2503)],[(3,2205),(31,3566)]],[[(2,3096),(27,4845)],[(6,7425)]],[[(13,769),(18,-13),(52,1416)]]],[[[(15,85),(35,2582)],[(7,7361)]],[[(5,7535)]]],[[[(25,-403),(39,2352)]]]]
private theorem ok2s_6 : (sp4Sorted bH6 && sp4Sorted bG6) = true := by decide
private theorem ok2_6_0 : h2cSlice bP6 3 50 64 8 bH6 bG6 0 3 = true := by decide
private theorem ok2_6_1 : h2cSlice bP6 3 50 64 8 bH6 bG6 3 3 = true := by decide
private theorem ok2_6_2 : h2cSlice bP6 3 50 64 8 bH6 bG6 6 3 = true := by decide
private theorem ok2_6_3 : h2cSlice bP6 3 50 64 8 bH6 bG6 9 3 = true := by decide
private theorem ok2_6_4 : h2cSlice bP6 3 50 64 8 bH6 bG6 12 3 = true := by decide
private theorem ok2_6_5 : h2cSlice bP6 3 50 64 8 bH6 bG6 15 3 = true := by decide
private theorem ok2_6_6 : h2cSlice bP6 3 50 64 8 bH6 bG6 18 3 = true := by decide
private theorem ok2_6_7 : h2cSlice bP6 3 50 64 8 bH6 bG6 21 3 = true := by decide
private theorem ok2_6_8 : h2cSlice bP6 3 50 64 8 bH6 bG6 24 3 = true := by decide
private theorem ok2_6_9 : h2cSlice bP6 3 50 64 8 bH6 bG6 27 3 = true := by decide
private def l2Grids : List (Nat × Nat) := [(1132,175),(1134,173),(103,176),(1069,176),(107,175),(1257,158),(33886,60)]
private def l2Pts : List LN := [bP0,bP1,bP2,bP3,bP4,bP5,bP6]
private def qP0 : List Nat := [0,1,2,3,4,5,8,10,11,12,13,15,20]
private def qB0 : List Nat := [31,27,50,248,158,158,176,36,61,60,60,61]
private def qTh0 : List Nat := [11,8,14,16,16,16,16,10,16,13,14,15]
private def qTk0 : List Nat := [0,0,0,36,0,0,0,0,0,0,0,0]
private def qU0 : List (Nat × Nat × Nat) := [(0,3,22),(1,3,13),(2,3,1),(4,3,2),(6,3,2),(7,3,13),(8,3,1),(9,3,12),(10,3,13),(11,3,19),(12,3,1),(13,3,13),(14,3,13),(15,3,13),(16,3,12),(17,3,12),(18,3,12),(19,3,12),(20,3,13),(21,3,12),(22,3,13),(23,3,13),(24,3,13),(1,8,1),(2,8,20),(3,8,16),(4,8,12),(5,8,100),(6,8,21),(8,8,26),(9,8,1),(10,8,1),(11,8,1),(12,8,36),(13,8,20),(14,8,20),(15,8,20),(16,8,16),(17,8,19),(18,8,19),(19,8,19),(20,8,20),(21,8,22),(22,8,20),(23,8,20),(24,8,20)]
private def qL0 : List (List Int) := [[12281],[9995,7127],[10614,2319,5711],[10622,3398,376,5128],[9991,4279,2523,225,5114],[9329,2227,952,588,734,7552],[8946,2861,1360,1930,870,4979,5609],[10211,1471,566,775,4,2001,377,6271],[8944,5013,1023,520,790,1664,752,3090,5536],[9585,1989,3312,529,451,1574,840,3821,1427,4869],[9377,3358,453,2759,523,1606,1272,3786,2171,394,4486],[10210,1108,1158,474,525,3356,604,207,803,-430,-12,5566],[9358,2184,962,556,877,4150,245,2720,60,-35,583,78,5607],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,24600],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,24439],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,24508],[-2083,-694,-365,-209,-204,-555,-225,-287,-193,-97,-49,-138,-159,-2311,-2546,-2803,25696],[-2098,-691,-341,-181,-195,-543,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2981,24926],[-2098,-691,-341,-181,-195,-543,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2981,-3435,24689],[-2098,-691,-341,-181,-195,-543,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2981,-3435,-3946,24492],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2980,-3435,-3946,-4614,22984],[-2099,-692,-312,-155,-191,-439,-309,-325,-155,-136,-85,-224,-158,-2308,-2542,-2800,-2971,-3424,-3933,-4599,-5823,22536],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2980,-3435,-3946,-4614,-5843,-7449,21148],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2980,-3435,-3946,-4614,-5843,-7449,-10588,18340],[-2099,-692,-341,-179,-195,-544,-233,-290,-183,-113,-69,-157,-149,-2316,-2551,-2809,-2980,-3435,-3946,-4614,-5843,-7449,-10588,-18321,1496]]
private theorem okq_0 : q25c qP0 qB0 qTh0 qTk0 qU0 16 64 qL0 = true := by decide
private def qP1 : List Nat := [0,1,2,3,4,5,9,10,11,12,13,15,20]
private def qB1 : List Nat := [27,31,50,248,173,173,176,36,61,61,59,60]
private def qTh1 : List Nat := [13,14,15,16,16,16,16,14,16,16,16,15]
private def qTk1 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0]
private def qU1 : List (Nat × Nat × Nat) := []
private def qL1 : List (List Int) := [[12283],[9584,7682],[9375,3627,7058],[9375,3294,2532,6761],[9584,3034,2026,1885,6493],[9167,2887,1930,1434,1049,7185],[8958,3147,2073,1543,1553,2598,6698],[9375,2961,1615,1227,865,1715,849,6759],[8958,3814,2093,1211,937,1412,962,2000,6513],[8958,3147,2798,1650,901,1408,966,1670,1612,6406],[8958,3147,2073,2300,1333,1410,940,1673,1272,1408,6330],[9375,2627,1786,1325,1333,2071,683,1054,575,488,396,6538],[9167,2887,1930,1434,1049,2214,1163,1494,840,316,300,705,6461],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,24603],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,24528],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,24528],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,25683],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,25021],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,24785],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,24490],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,-4620,23045],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,-4620,-5837,22509],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,-4620,-5837,-7489,21227],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,-4620,-5837,-7489,-10584,18382],[-2092,-735,-484,-360,-271,-370,-254,-236,-185,-154,-133,-157,-130,-2321,-2548,-2813,-2994,-3432,-3939,-4620,-5837,-7489,-10584,-18315,1246]]
private theorem okq_1 : q25c qP1 qB1 qTh1 qTk1 qU1 16 64 qL1 = true := by decide
private def q25Meta : List (List Nat × List Nat) := [(qP0,qB0),(qP1,qB1)]
private def sP0 : List Nat := [0,1,2,3,4,5,6,10,11,12,13,15,20]
private def sB0 : List Nat := [27,31,50,175,173,176,176,36,61,61,59,60]
private def sL0_0 : List (List (List Int)) := [[[5545,-352,-2719,-1631,216,-2345,-2391,-1543,-2477,-2241,-1918,-2335,-2761,-1082,8342,1770],[-2698,-354,3545,-6482,-2812,246,-4223,201,18,3578,-2630,-4226,-3081,350,34,1950],[-7892,-2007,4223,426,-2813,-437,4386,312,897,4356,-1103,5178,422,-1621,-3377,2472],[-2770,892,836,1065,-649,-6863,-1464,-1442,3171,3349,-4088,461,2374,-2221,-48,1249],[1504,-503,-1924,681,808,399,-441,310,-127,484,-1004,261,1344,-1232,369,-1793],[460,-59]],[[13252,-3221,38991,384,-115,-9008,3499,-227,-4803,810,611,192,11004,11812,959,-1909],[-1517,502,2084,-4206,-2500,1984,-10334,-322,-1696,-688,-1582,34392]],[[-299,-7651,116,-9641,8604,-1628,33148,-1430,-3512,-2402,-5260,-2273,-610,-12211,13763,7816],[5728,-4671,2425,18548,-661,3735,3357,-4176,-3275,2369,34916]],[[-7681,-1959,-3284,-9034,-1423,-8209,30169,-6439,-4452,-3223,-5899,-6260,-4337,-6636,16877,-448],[-4248,-5250,2069,40959]],[[-4546,-728,32563,-140,-2773,-10618,3280,-2725,-9101,-5285,1944,-8168,3464,46768]],[[3637,-1771,1772,-692,-3915,-2602,-2924,-5638,56964]],[[-3476,-3487,-4194,59073]],[[-4290,-1885,-1131,-8409,-2837,33573,-1807,10818,-3586,11424,2092,-2003,26698,106,4491,-719],[-12562,12524,4580,1873,7640,1385,5152,1390,8990,3335,-3106,682,-658,-2308,-169,10282],[-4473,-3444,1817,5084,-3787,-2633,3672,1019,-3970,-1954,1908,4450,-4530,-9,20163]],[[-4430,-4416,-8178,-5777,-6686,-10450,-6222,31994,-1673,-15562,-5477,-4739,13589,-4644,-3607,-5076],[5314,-11480,-3562,-5685,-12819,-9482,-8591,2224,-9089,-6616,2656,-3134,-6780,-3770,4083,1758],[4871,-1818,-5536,-555,-6927,-537,-4336,-2976,-460,-2297,-6142,-8296,-818,-1310,-3293,-1145],[2153,-5524,2003,-711,363,2379,-1344,386,166,-2275,12675]],[[-3120,3502,-3451,-6424,-6203,-3690,-9225,-12199,-6880,-4812,27015,-7884,-2656,-11208,623,-8204],[21227,-3717,1798,-2601,-2131,2394,-1638,-4884,19837,-3397,4666,1588,-4258,270,-529,14925],[6704,5193,-3402,-6830,2581,-55,-5146,1025,4326,4075,-2236,1887,-3577,2367,-1682,8469],[-3802,-2174,1805,2465,3696,15118]],[[-6743,-7052,-3239,-8924,-5848,-7820,-4367,-8192,-10105,-9132,-7726,29838,-5983,-2163,-6459,-9211],[-4062,459,1238,-4248,40418]],[[-7598,-1533,-3207,-6222,-7280,34332,1061,-6029,-941,-3182,-3954,-3151,13923,249,984,-2432],[-7579,42309]],[[-11144,-7133,8401,-9288,-6434,7304,-4193,-2039,37757,3289,-359,-2245,-11492,-4604,-1362,-205],[-7463,-9911,-175,-5492,-7401,17359,3076,-2020,-5208,4799,-2276,-7566,-441,-2041,-3489,3303],[-349,-10547,4343,-2119,3762,-1578,-4208,-2100,-3645,-4246,-3102,-6033,-935,6263,2857,-4836],[1829,-3051,-755,573,-2976,-1447,3428,1577,-4786,5785,3122,2313,875,1495,-4452,-1266],[-3013,421,-43,-719,-2567,1314,-397,-9,-750,2252,-399,-397,-1148,-539,163,2481]]]
private def sL0_1 : List (List (List Int)) := [[[1278,-4440,-741,-550,6367,-1049,-2077,-2703,-1660,-4480,-1832,-3363,-3410,-6247,-1171,5116],[228,165,-582,295,-3166,-1814,-1525,-455,-4053,-3843,5622,-170,-414,-434,-6315,187],[-4813,200,-550,3469,-624,1297,797,1839,1091,-1393,-448,1016,-4850,302,-8180,1855],[4931,-1416,1558,-1348,-7273,810,-757,-5120,993,-3006,436,-1044,-694,-2278,1755,652],[104,977,493,-950,365,168,2184,381,-1322,599,2720,-401,-737,139,-170,1027],[1668,-104]],[[-5884,4653,39146,-3186,-786,-9814,-1299,-2462,-7086,-1038,-1925,-5109,-296,11031,-4054,-5427],[-543,1432,5124,15535,1526,-7257,-2245,-10054,1325,-3034,-3658,8936,10699,1698,-3837,5143],[2920,-4618,28702]],[[-5005,-6882,-423,-1306,-2536,-4434,36357,652,-1040,-5035,-8,-4702,271,7492,16360,10506],[-760,-3248,3690,13136,3016,-107,2675,-5090,-1301,-10125,5685,-13894,3329,2978,1258,-7789],[-5283,3144,-10314,835,3732,5611,4015,-2806,-2390,8627,-4855,-3160,-1471,-3820,285,-1129],[-9608,3757,-2576,2357,2448,74,-871,13572]],[[1378,-3805,-7839,-5825,-5344,-5776,35316,-1505,-1807,77,-2671,-5346,930,556,44911]],[[36817,-3454,-3600,11225,-3048,999,1510,-1281,-3269,4019,-7643,1283,-1543,1261,-10877,1065],[1935,3621,-9423,5008,-3192,-8186,19671,841,9273,-8216,-1049,-9380,-1036,-3898,1000,-5310],[1059,10365,-4766,-2573,-348,-9019,-11685,836,4369,-4850,-1548,-1672,5001,2633,6255,1473],[-6598,-5193,-1267,-1326,-1468,-5030,4738,1617,-329,-1664,3163,2592,-338,10827]],[[-5018,-3001,2469,-930,-661,-4658,-6667,-3260,33378,3620,-6994,1458,-8621,2507,1857,-7979],[-10509,-489,-8361,-3423,4918,19379,2175,13205,2288,-5964,5974,-4132,-5447,-10275,-7214,7578],[-818,-11094,1815,-2498,3821,-6486,-1080,-2923,3665,-7467,-2658,-2306,2963,5607,8689,-3022],[2956,-4361,1443,-856,-1779,1196,8221,-810,-3388,3950,-606,4027,179,1964,-1089,646],[2343,8773]],[[-4522,-5309,-3325,-7705,-7853,-9822,-6937,1445,-4465,36056,-7252,855,14997,-1298,-8310,-2623],[11779,-6599,7476,1847,-11979,-1116,-5239,-47,-6656,-108,-949,-1709,-1549,2810,1267,-7293],[7318,-5899,-11119,-2210,-509,3263,9641,-4337,-2992,-1008,-4459,-1277,-1758,706,-1546,4699],[5541,481,-596,-2186,-2049,853,-1112,3058,3807,-33,6252,3576,623,-1757,381,-2584],[-736,-486,8677]],[[-7003,385,-6664,-6571,-6454,32820,-2415,-8903,470,-5912,-9105,-6218,20292,1528,1161,-3515],[17637,10281,5005,2283,5685,-3254,4503,-5017,6497,-283,4220,2419,-4549,-1016,2007,30690]],[[-3563,-6041,-4473,-4210,-8327,-1937,-3356,28190,-2630,-17242,-4971,-3012,-15633,-4717,-5748,-7847],[10459,-1091,-1058,-58,10069,-4954,-4831,-1931,-6981,-9131,-2848,3231,-4659,375,31332]],[[-3398,1267,-5011,-5992,-6334,-4146,-6322,-4988,-4310,-482,54703]],[[-2617,-4381,-1175,-5388,-8390,-6891,-3580,29880,-922,-18831,-4063,-11061,-5996,-12301,-6201,-5612],[3904,3771,-4802,-7882,-3224,549,-6445,2453,-14407,3274,1625,-2519,-3874,-3376,8395,-1775],[12114,7002,-813,4519,1683,-4771,3042,3872,-4031,-421,784,2148,9103,-4714,2355,3638],[-3893,-1901,-1648,2204,15724]],[[-3337,-948,-3790,37174,-3632,3058,-2503,-3676,-809,-3146,-3743,-4366,-3543,-3403,-3728,-3723],[-3365,-12627,10631,2671,-1458,-378,-6900,-5500,385,36095]],[[-1867,-2518,-232,2647,1913,2415,-1079,-1629,-2188,-2712,-384,-1973,-5114,4488,2504,5145],[-493,-1605,3053,-2006,-1029,-2245,-1321,-4206,2597,-5227,-2275,-6731,-5843,647,-362,-9846],[-2083,-1430,-237,1635,-812,2077,-273,-2608,-1563,1092,-732,-508,-911,-3890,-1446,860],[-2663,1897,-6695,-1925,1637,1415,-1344,-1047,-4356,-2925,-476,-3334,14,863,-910,-3784],[-4704,136,-1276,-2839,343,471,-148,1228,41,-863,-3771,-838,-1099,1496,799,846],[-503,195]]]
private def sL0_2 : List (List (List Int)) := [[[-1542,-6619,28383,-563,-700,-14789,-98,-1793,-1666,-2467,623,-7845,8214,21773,13343,7424],[-2634,5937,-4880,-8723,5187,-8603,2966,-4336,-2463,4847,-3723,14778,8103,-10413,-2574,7029],[-2565,2807,9995,-2863,-7507,-5080,-1637,5297,-1385,-91,536,-869,-2935,11224,-59,-3957],[3433,-5151,-9148,-2625,3189,915,3702,-1348,1876,3154,-2219,527,808,1253,-1437,750],[-5299,-326,-3472,2546,-1799,-671,379,3221,-356,56,-476,4454]],[[13403,-6086,1832,-3345,-705,-4717,39317,-574,-4314,155,-2285,1019,3648,-11852,15343,1190],[887,-2542,-1059,5681,-1401,3418,-15896,-4054,1240,3547,6566,6411,1365,4296,1684,-2172],[-1289,892,-11076,-754,3599,6177,-656,-3177,1833,-5898,116,4277,-3515,1077,-1945,3231],[-3208,1206,-6979,1251,-3879,-1246,829,1961,2146,30,4041,3288,2459,218,10301]],[[-6858,-4270,-2913,-1915,39524,-4484,-5695,-6350,-2894,-2935,-703,525,2663,757,-5730,-8120],[-10721,61,-4496,-1258,-2183,-4802,855,37206]],[[36128,6301,1952,-1968,-8976,609,1608,-8430,-6634,-3190,-3869,-1286,-4158,-976,-8074,-8640],[-5245,-2279,-2909,-2351,-10340,-3806,15632,3382,5800,-5555,-7077,-11236,-7070,-1462,-2344,2140],[2645,11437,5810,-1223,-1752,446,3872,-6846,971,-5043,-4711,2498,1804,946,1288,2204],[-1294,-1595,17353]],[[-5490,-3810,-4109,-3039,-5830,-6414,-5831,-6299,-6446,-9182,-13075,33040,2946,-2599,-3811,-4433],[12872,398,856,-2329,14696,1265,851,-4134,1664,-2669,1851,-602,-763,1493,-8675,8474],[1191,-894,-5075,1952,511,-1730,-10582,-410,-2361,23745]],[[-6580,-7580,-4836,-4702,-4537,-7222,-4690,-6330,-2773,32080,-2003,-1175,-8972,947,-5507,-7947],[22229,2981,5174,-2726,7617,-7779,2455,-5293,-7560,-3452,-2325,1306,1695,-542,17469,-7913],[-639,1353,-1369,1707,657,1054,5698,-4107,4693,-5975,-1912,-2319,4869,-1134,872,4634],[4967,-1253,3648,2253,-6172,-1269,-2033,3131,1853,1407,4881,2275,-1231,1384,-610,3752],[2717,-427,-1032,7811]],[[-5623,-4832,-5922,-6403,-8594,35826,-651,-6550,6116,-1580,10539,-1757,16564,7031,-1076,1937],[-6550,10141,-1514,8857,7280,-13036,-3199,6314,-12825,5102,-555,1745,-728,2672,3470,4428],[-831,4982,-314,14605,-4434,-831,-5617,-2502,299,-2175,5135,7310,2978,186,5228,3144],[622,908,-3530,-984,1222,-534,-5604,1764,3964,95,2025,-805,-3856,1376,-227,1626],[-2287,654,3216,382,94,-2558,643,74,2073,-1024,4735]],[[447,-3494,-4030,-4819,-4527,-1236,-5371,57248]],[[-5711,-3044,-4155,-833,-7570,-4549,-4680,-7293,-7902,-5336,32715,-4375,-320,-7048,-4719,-5463],[4844,-434,-3660,-2853,-7515,18020,1249,-7878,13799,-7670,1040,-1265,5000,820,-1077,3760],[-2583,7520,-3045,-3517,5556,1035,-397,24980]],[[-2741,39599,-1931,-2213,209,2184,1277,-4080,-3247,-3647,-4859,-3121,3047,-1919,-4937,21349],[1523,-4474,-4814,-5589,2714,2380,2093,1858,-4239,753,-3895,-16,6472,-1770,3904,-7045],[4955,-10366,-10360,-4015,9382,-8365,-1309,4859,181,-3066,1823,-4407,4454,-3035,-274,-3266],[2294,4864,918,2156,-2255,-1671,3970,-1220,1914,1650,-2060,3081,377,363,-1481,400],[9683]],[[5992,-1970,1254,1792,1398,1458,-1294,-3835,-3698,-1089,-3979,-2596,-3114,-5530,-1259,-902],[-152,-821,-2538,-2467,-485,2298,-7649,1083,-1542,-2263,-2197,4301,-2206,-5994,-837,-4575],[-6050,1536,-5183,-141,-2080,2126,-2778,393,-6539,853,-4353,4453,-3178,-1161,-3606,1189],[-3101,-233,-940,-2904,178,-1065,-2721,-1105,-2666,-3028,1636,2637,-1246,-3066,-159,-1190],[-1450,-1729,-183,-822,722,1025,816,-718,-2504,-45,-1526,825,268,-57,3299]],[[-110,-5050,37238,-3312,12653,-8832,-1815,-1938,-8426,-3675,1698,-4814,2325,14044,-4350,6032],[5145,4471,2739,3057,1292,-3156,-5635,-8678,-1733,4657,15679,6882,7334,-6422,475,9044],[3744,478,8302,583,6789,-3077,-2862,1996,-5081,-17,-5556,803,4941,3975,2244,2583],[18458]],[[2775,60776]]]
private def sL0_3 : List (List (List Int)) := [[[-3335,-2449,-7044,-3540,39686,-1500,1837,-1844,-380,-1711,-239,-5727,-2282,1180,-3633,-5318],[-7464,1600,6585,-12899,-5165,-9531,-1235,9895,-737,-3668,-6809,-2919,-680,31506]],[[-2044,-3641,-3071,-3297,-6826,-2201,-5705,-11027,-8119,-6114,33843,-5390,-4513,-8857,-6032,-6772],[10483,576,-1932,3234,10500,6378,-2847,-2784,18104,-5275,-3440,3242,2595,-2790,10952,-162],[-4720,-4657,390,-2417,1081,743,3913,3205,24260]],[[-4306,-3986,-3668,-7058,-6855,-4813,-5556,-3700,-6162,-4400,4296,33631,-3367,1251,-1396,2546],[-8379,125,-5127,-4474,18868,-10041,-5344,3075,-8726,-1165,8433,-5086,-4265,-1164,-9346,1139],[6077,-1255,1212,17001,-941,350,-6773,-5994,-4327,9953,3424,3899,195,-7121,129,-3592],[-1384,3462,1652,1159,-3280,-747,-1102,-109,2412,5122,-3065,153,674,2571,-2077,9766]],[[-1853,-4031,-3326,-4267,-6320,-4004,-5032,12378,-7467,55200]],[[-6043,-7924,-6078,-5023,-5475,29362,-3050,-5919,1822,-5043,-3829,-4284,49074]],[[-6597,-5451,-2456,-4249,-2277,-7001,-7685,-6683,-3091,-8351,-8134,53412]],[[-9037,-5315,-6414,-5829,35518,2153,10353,-1275,-912,-3363,65,-1738,-7113,1905,-11889,-2667],[-1452,1898,-3072,-9430,-7367,-4870,4725,14591,3394,-47,-17076,5476,-3872,5678,-3923,365],[6820,-3411,2104,-5172,-5240,5430,3359,1092,2312,1114,23476]],[[-1119,-1580,1717,3607,2500,1118,-887,133,-1976,-481,-2157,-685,-5528,-3112,-627,3337],[-1735,-172,-6470,6004,-2546,19,-4877,-2124,-1374,-4889,-2873,-9026,-401,154,-2395,-578],[166,486,3559,-7404,-4286,893,-1159,-2567,-1323,1453,-1221,896,-655,-5850,1775,-2177],[-2441,-183,1992,1044,1768,1357,-4683,-2557,-5202,-3827,156,-226,812,-950,-1296,-3519],[-1930,-1138,2058,1147,-356,-692,54,-2072,2178,353,-2097,1167,-1765,-433,1164,-355],[-196,375]],[[-4198,-3894,-7569,36213,2741,-4183,-2729,1202,-1352,-8002,-3781,-7072,1164,-1893,-5115,-1835],[-7948,-6801,41344]],[[-3567,41233,-2089,-4915,-644,4090,-1793,1970,9987,-1225,-5458,-1282,-347,-6505,-1223,16960],[126,-1164,4618,-584,7820,-5326,1470,-1286,-3393,-2463,-5676,8542,16650,-3574,-768,-9625],[3997,10384,2292,-6937,287,-3027,-5214,5559,9908,582,376,-1024,-737,284,-1053,-473],[-1987,4098,4614,-114,-1362,-685,5617,1486,-2549,-306,-1353,-1659,-4548,2057,-2445,2574],[4878,1525,1609,1903,-1060,-612,-789,5903]],[[-1273,-1086,-7379,-6069,-7221,-3270,-4134,32252,-1630,-11767,10628,-1798,-9005,2071,-2512,-4574],[4291,-1837,-9595,3800,-287,-2675,-5836,4318,-16886,2211,5349,-4768,-7208,-1878,6261,-855],[2467,-3937,2952,28325]],[[-4458,2720,-381,-7704,-1580,1609,-6837,9729,-8813,12371,33059,-705,4756,-8953,5219,-5248],[-10883,-519,-3141,1355,655,4124,252,-2091,37144]],[[-6788,-792,-5988,-6740,-5148,-11397,-4402,-2784,-7865,-4204,-8620,32197,18250,-1236,-5385,-4568],[-11619,-6005,-3225,-6854,7292,-4862,-7685,-4907,925,-2945,2281,-5109,-12735,-594,-9583,-693],[3277,-8491,-3970,-2159,-3830,-6388,-7411,-5382,-4144,8389,-1664,-2248,2462,4714,-6670,1270],[2102,1462,-1243,-686,-706,-1416,-754,-388,13447]]]
private def sL0_4 : List (List (List Int)) := [[[-2893,-6108,-7400,-3540,-4590,-8830,-8810,-7534,-4304,30662,-9309,-5746,-2521,1158,-2083,-9136],[43314]],[[-4529,-851,-6631,-6678,-7556,-12590,-5672,-8376,1240,36962,-3572,-69,-2674,291,-8906,6053],[14339,8015,4161,5875,-6830,-9611,-2180,4965,-7409,-152,-1320,702,206,1978,9096,-2264],[-1212,1350,-4883,1890,626,5079,26531]],[[33803,-6191,-487,82,-9545,3190,339,-3965,-6200,-4750,-5043,1987,-7050,-4726,-9545,53],[-2489,-5798,-4217,-1173,-9318,-5446,38357]],[[-1241,-1639,-4279,-1550,25,-1535,-4238,6205,-1338,3678,2387,-1367,2185,-1183,-2159,3694],[-4552,-3324,-3804,-1817,3606,-2322,5953,-4863,3075,1279,3436,-313,-4257,1738,-5534,-2885],[-2933,-1373,4240,-1637,703,-2136,5715,-1251,-2923,2094,1664,514,294,-92,-310,-3314],[4701,2265,5163,-4014,954,1462,-2512,-3853,397,78,-2299,-1759,-4526,-2071,340,-3492],[-1761,1579,-562,-373,-1464,-320,279,-210,521,1225,-592,2463,-798,2514,-853,109],[667,240]],[[-7546,-4971,37008,-1820,-4387,-14125,2958,665,-5876,-2075,-1423,-256,27051,13188,-5167,2864],[5964,-7259,-761,-3417,-2633,-5568,-377,-7635,4048,-2166,-9340,6015,-3976,928,1370,4976],[8242,-10706,5943,-552,-3563,-8501,-4823,-143,-1522,-1009,-4866,-1931,-5097,6738,-2503,1116],[255,-2610,-4739,-3972,-1222,1616,5148,409,2354,-330,1334,12338]],[[-6091,-4057,3207,-6135,-6316,-4982,-8050,-5616,36186,-5755,-8713,-8099,-5191,-836,2299,-4610],[-7972,14287,-6868,-1245,-249,12342,1050,-4495,1555,3559,2948,-2094,-4447,-902,-4220,174],[-1521,-9562,-7588,-12839,-1062,3558,1109,-6916,3738,-4746,-1894,-999,4598,-7327,-630,589],[-1900,158,195,16309]],[[-7519,-6946,-7444,36605,-3708,-2339,-4289,911,-6635,-7047,-1894,-12551,-6939,-2983,-1174,1514],[-5386,-1720,11230,1653,-1169,11038,-2128,-3037,-4079,12579,-7437,-1739,-553,-392,-6638,1532],[29858]],[[1891,35991,-6236,-6510,-2051,-3444,-4527,-3195,-3521,-1134,-2653,133,-131,4001,-5344,17083],[-1808,-2143,-7113,-4818,-163,17872,-620,2217,2307,5705,-3311,4467,33577]],[[-4073,-6015,-5878,-7092,38400,-2513,-5127,-4709,-4909,-2423,-4133,8803,-3551,155,-3945,774],[-9204,1931,-5814,-4319,-13465,-1238,-993,7009,-962,6379,-15521,2228,-3558,8053,6145,-923],[-2488,-333,-1289,819,-2917,27286]],[[-8312,-3332,8106,-3649,-3334,58422]],[[3487,-5222,-9387,-6353,-1479,36401,-515,-5541,-4165,952,-5561,-7190,13387,8848,17048,2021],[-2746,12608,-2178,2402,8845,1732,-9518,-1427,-6851,-1282,-5280,11692,-4502,-1201,-2865,14800],[-2959,4296,7218,3511,-8703,-8642,2270,4429,-1344,-4781,2444,2867,346,-706,3799,-5457],[-680,1400,-2892,-1838,-31,-1787,5635,648,-1970,13157]],[[-656,598,-1578,-1857,638,1141,-4109,-1788,-1775,-5308,-28,-2387,-3066,2617,276,-3716],[7637,11,4413,-1736,-2968,-2902,185,-557,-1544,1373,2479,-5376,-2608,-7025,-5430,-4107],[-392,-7535,-5147,-2852,-1387,2531,-5311,-520,-1415,922,1146,-358,-6063,-2278,-2016,-2704],[-810,3358,-2669,601,2183,3359,-1469,969,-1675,-121,955,-2639,-2780,2561,1728,436],[-63,-1999,1327,-1145,-1142,-864,-1820,271,325,-226,-872,-177,-1063,459,287,-79],[-501,-131]],[[35815,-4115,-4203,734,-7698,-1818,-2382,-7082,-10927,-4601,-5335,-10058,-4003,-1817,-4193,297],[-5659,3228,-6065,-2392,-6052,221,18142,-7860,-4072,-4596,-4657,-10237,-1329,-2800,-4579,1039],[10528,10788,2239,348,-3601,-3675,-392,-5469,-7244,-6292,1677,1095,20794]]]
private def sL0_5 : List (List (List Int)) := [[[-4643,-4366,4334,-9875,-4592,-1903,-5262,-6527,34380,-2776,-1522,-5972,-10758,5197,-4129,-4852],[-7475,-4412,-2308,-2383,-1313,39741]],[[-6230,-3268,-5720,37097,525,-1116,-5550,-1407,-3263,-7459,-2731,6411,-4603,2065,-3274,-2255],[-6091,-1252,10308,7307,-8497,5386,-355,-9535,6077,16198,-4639,6900,2462,4453,682,-2857],[3178,-1208,3413,2430,-9099,6646,11048,-3806,-884,794,-6525,-3669,-5268,220,-620,-6101],[2980,-3223,2416,-2850,-6846,-2939,4255,-4165,-1530,-1418,-5342,1620,-4620,-5630,-2665,-775],[2203,89,730,1759,-2489,-2047,-1092,-4049,-194,-1584,-76,-416,-2029,-29,-1399,-2099],[564,190]],[[-2503,34886,-7067,-2867,-26,-5183,-8325,-2829,-1900,2796,-7338,-1036,-1487,-2272,2681,44638]],[[-4744,-7970,-4813,-6273,-11379,-3777,-5277,-5470,-685,35932,-2913,-6673,-6342,-2276,-5618,-7945],[10618,-10809,-2772,-5922,118,-13008,-3391,3244,-7626,17547,-2864,2586,10439,-1376,3268,-7808],[-1293,4392,-5131,-1165,5465,-147,6816,-1255,2436,2863,6829,-4743,4478,5204,-4167,5545],[4324,-1197,-1337,886,-426,-4583,-3939,-284,3685,-969,-513,-4879,6182,-3191,-2885,-1726],[-1125,-1073,-1416,1377,-37,4455,155,-319,-1503,1487,1578,36,3847]],[[11706,-3580,-2588,-5342,-4369,-4710,-7574,34942,-3026,-10298,-3012,-6055,-519,-8056,1768,-3910],[773,-5176,-6921,4635,1400,1637,-16404,-426,-9435,-683,2642,8328,-968,-824,17819,4004],[-6314,-4006,186,5845,-2701,405,2444,1468,-2316,-3079,-646,4107,1777,-8301,-2133,-82],[-1495,1270,-5258,2347,3597,-1338,-2542,653,2129,-2140,4885,3710,-362,-694,3522,308],[445,-616,-706,-1516,7354]],[[-4544,-2381,596,1290,-1350,3931,-2066,-1606,-1016,-2231,-884,486,-4699,-2887,645,1470],[-2912,-9209,71,-4897,-7016,1745,3454,-1277,1524,-2745,2456,-7363,-864,2030,-343,-4436],[-6615,2778,-634,-1647,-2119,617,-349,4319,-3219,-1574,2150,841,-7952,765,582,-2829],[-344,-355,39,-1761,3288,388,-1573,-273,303,-652,-1999,1728,1134,409,1879,-2388],[-1849,-101,-1371,3201,-2002,-849,1080,-1224,1645,887,60,263,-433,92,-908,-910],[-977,412]],[[-3120,563,35526,340,-5897,-6898,-3207,-9069,-1913,-4193,-2189,-2989,5107,12362,3800,-5540],[3355,-6243,-2276,1152,-6323,-13776,-9753,-1662,-2152,15842,-1338,9127,6851,-2976,-152,6558],[-3530,-1029,10957,-1978,5987,-1824,342,8427,-1338,2677,-1344,-5129,761,20382]],[[-1373,-2055,-4133,-2785,-3778,-4293,37675,-3932,-3377,-1525,-4152,-2522,-2556,-7958,19681,7530],[4787,307,4186,4573,2342,-1846,-807,5067,147,4669,10384,2217,-2166,-2685,929,-918],[-5570,-2893,-5413,-3138,27938]],[[-6492,-2296,-8748,-1484,-802,-3214,57755]],[[515,-5470,-4942,-4283,-4366,-6012,-4832,-3791,34276,2698,-5207,-8970,-2183,8170,11861,-6014],[-10778,551,-6643,-4737,34,15842,-2060,1354,-6127,-7029,-1253,10436,-3336,-1357,-275,6315],[-2270,-14138,7556,-4561,-3356,-5856,-3684,-2375,-2079,-9720,-6305,-741,-2823,2139,-551,-3748],[-5978,-7733,-1677,5692,-4887,-2495,4747,-2142,-2163,2766,544,1047,1684,3031,230,2659],[3478,-338,-1602,864,3495,577,1896,1261,5281]],[[-3017,-835,-2427,-2070,527,38448,-5120,-1024,11457,2783,1467,1830,15269,4943,6892,3839],[-2705,12168,6345,10595,5122,-6848,1682,-2062,2381,506,4401,4203,3476,-2126,2016,4705],[3343,29100]],[[-1681,1299,-2329,3051,644,2993,365,1079,-5810,-2511,-2209,-1233,-8218,677,-3406,2700],[-787,-853,-2065,-5554,964,389,-399,2193,548,-164,1733,-561,-4659,2781,-2165,-795],[-11180,-2370,639,-1731,6486,965,3959,3050,488,-3346,-1594,384,2740,-155,2021,-2168],[-4105,-3447,-1075,98,3344,1148,-1726,1468,367,-1522,-412,-278,593,171,1510,-1746],[-2308,2433,-3042,-401,935,7027]],[[-5418,338,30712,-2671,-2652,-11503,11867,-3228,-2867,-4750,4980,-3645,4976,22298,-8407,-5377],[-3287,2795,-2229,-3884,-962,-13968,2543,3651,458,1068,-10107,19046,-2461,-518,-2056,-3328],[4038,-1416,10780,-529,2005,2083,-349,6566,43,-3284,2282,-1207,2370,3867,2609,659],[7731,-2435,2222,-1517,4085,-2632,14547]]]
private def sL0_6 : List (List (List Int)) := [[[-2694,-4097,-3012,-3925,-6021,-5127,34304,-2444,-1682,-2123,321,3073,-4314,-8892,19788,3715],[1625,743,2346,12155,-8348,-5223,18755,1779,-2606,1836,12227,-276,6532,644,-5257,-2448],[-7164,-3351,-4405,-4352,-6361,-3762,-5402,-966,-1331,7053,-3270,22153]],[[61289]],[[-3724,-10097,-5503,6041,-4206,-7505,-5776,-5913,-2079,35679,-5871,5172,3660,2857,-354,-4619],[12159,2610,-2706,6089,-1390,-4590,-1031,960,-11913,-6815,-2244,-3977,8123,-3940,10898,-11630],[-2927,4127,-3874,-7257,4375,-2296,12639,-1480,4253,-5055,-2230,-7690,-575,4755,823,7357],[-1324,2416,-2195,1680,-2524,-2592,-1056,1826,-3109,-5185,833,1006,550,-436,-2532,-4325],[1540,288,1014,827,1813,3058,2835,1921,-72,5028]],[[73,-3003,-1729,2013,-2025,-557,-1569,-261,-4591,-3011,-1914,-1925,-3443,-936,-45,1214],[76,1006,-2197,-2249,-4969,-3156,10010,3804,-2943,-3903,2862,-4340,1137,4033,-6596,-1877],[-4746,-3229,741,-384,-4415,2683,-2355,3620,2853,-1274,275,2363,-386,-3409,-2847,-1286],[-1526,3902,-1444,353,4872,-349,-727,1302,-2040,3156,-3346,-935,1285,2170,4630,-377],[-1780,774,581,-3417,-232,1354,-734,-46,70,529,193,-2473,1848,-1732,-1263,2048],[-400,-194]],[[-6301,-629,60475]],[[-773,-6380,-5793,-6784,58538]],[[-4538,-5043,-3333,-1496,-3340,-9302,-5784,-6196,-3758,-9610,-5793,32856,633,1540,-490,-3357],[-627,-530,-897,-4593,15757,1332,-6297,10287,-2539,-7163,2056,-5142,-3492,-12462,-15431,1471],[4572,6345,105,4069,6221,-3508,4822,-48,-5868,10124,1916,-1894,-1690,-3076,5724,4201],[-1136,-3530,-1299,-2958,-920,-3510,-4260,-397,274,-1599,1334,-672,10942]],[[-979,-267,-1810,2626,-797,803,-2079,-1956,-4172,-22,-2598,-4011,-3556,-4536,431,-3765],[-5613,-193,-2652,-914,-3625,-4014,-4033,-2532,-3194,4515,2808,-1184,3573,57,-978,-3519],[55,-1323,-3792,700,6303,-5862,599,1005,-2353,4086,6967,-5314,2981,4431,-945,-5574],[-80,-2250,104,-1278,-2461,1066,820,-2101,3507,799,-398,-3155,1377,1490,-2105,-559],[-1198,-991,-3323,-397,400,2407,701,-55,21,159,478,1400,-51,3574]],[[-3703,40133,-4221,-3362,316,-3005,-2519,-3675,-1191,-3208,-11531,-6180,1505,6004,-6492,11477],[-3459,-6931,-4886,18813,-66,-1909,-5403,-4501,3363,-9183,-1372,-82,14067,-457,-566,-2880],[6871,-4977,7890,-3088,-3680,-3014,-6921,6560,1832,-7991,27,-741,-1280,-9097,-196,718],[-468,17514]],[[-364,11279,-4583,-2564,-854,-2571,-3244,-8636,-5657,-1585,33557,-7199,-3641,-4837,-285,-12804],[-5058,2991,-3123,-5358,-4789,3257,-5803,-5205,22048,-8398,7581,-2062,-5514,-4742,1963,124],[407,6162,2734,1624,1389,-65,5131,7838,8186,2302,-5480,-1556,-4055,1703,-2400,19444]],[[-1681,475,-2174,4891,-1379,-1447,-3149,-1435,3609,-4193,1263,-2935,-225,-2209,3604,5675],[-951,-1530,3507,-2628,2693,-2746,-300,-420,914,-4084,-1798,-850,-3628,1718,1164,-4964],[-1137,8923,-3111,789,-5007,2464,-1409,-6262,2985,3726,3311,-1676,-1199,-2333,-4979,1821],[3411,-2331,-940,-2586,-6796,-1254,-2406,-344,1766,-202,1586,935,-849,1355,2366,1723],[-545,-602,-249,692,-940,-4221,-480,-1638,-1471,297,793,-483,-1041,-1339,-198,465],[1896]],[[-3108,-3113,-1311,-4958,-7086,-4122,-4659,10037,33167,11001,-1369,-3461,4977,6299,-1588,-6068],[-7869,-4317,-538,-4892,3550,16280,6012,2202,10259,-3927,-227,1261,-7534,2533,-5229,7855],[-6033,-13842,446,-2503,1643,3892,-8862,-12970,1646,-6,-7415,-797,-4234,3501,5435,-7577],[-1655,-3824,5517,2091,-1383,4794,2907,1517,-4848,-3053,-716,213,-1796,-1360,-2431,-1301],[-528,3115,2628,-113,-2025,1755,6482]],[[-1908,-3364,-2703,1044,-685,-730,-5219,-2715,-2927,-4052,-742,-1948,-4255,-1562,-515,1363],[-327,8652,1896,-1442,-229,642,-2561,-2509,-726,-4693,789,-6676,2386,6778,-2093,-6346],[-4549,-390,-2972,612,-491,2423,-5578,-1241,-1593,-3507,-1271,2683,1460,657,-1774,-6243],[-1908,512,2158,-111,1263,1714,-2788,-1527,535,-786,-3284,-4535,-3020,-484,872,1853],[-753,-2161,-2313,68,-1375,-1411,-2467,-303,-140,-1578,263,-602,1007,-302,-633,-599],[-477,-146]]]
private def sL0 : List (List (List (List Int))) := [sL0_0,sL0_1,sL0_2,sL0_3,sL0_4,sL0_5,sL0_6]
private theorem oks_0_0 : s91c sP0 sB0 3964 512 sL0 0 = true := by decide
private theorem oks_0_1 : s91c sP0 sB0 3964 512 sL0 1 = true := by decide
private theorem oks_0_2 : s91c sP0 sB0 3964 512 sL0 2 = true := by decide
private theorem oks_0_3 : s91c sP0 sB0 3964 512 sL0 3 = true := by decide
private theorem oks_0_4 : s91c sP0 sB0 3964 512 sL0 4 = true := by decide
private theorem oks_0_5 : s91c sP0 sB0 3964 512 sL0 5 = true := by decide
private theorem oks_0_6 : s91c sP0 sB0 3964 512 sL0 6 = true := by decide
private theorem oks_0_7 : s91c sP0 sB0 3964 512 sL0 7 = true := by decide
private theorem oks_0_8 : s91c sP0 sB0 3964 512 sL0 8 = true := by decide
private theorem oks_0_9 : s91c sP0 sB0 3964 512 sL0 9 = true := by decide
private theorem oks_0_10 : s91c sP0 sB0 3964 512 sL0 10 = true := by decide
private theorem oks_0_11 : s91c sP0 sB0 3964 512 sL0 11 = true := by decide
private theorem oks_0_12 : s91c sP0 sB0 3964 512 sL0 12 = true := by decide
private def sP1 : List Nat := [0,1,2,3,4,5,7,10,11,12,13,15,20]
private def sB1 : List Nat := [31,27,50,176,175,158,176,36,61,61,60,61]
private def sL1_0 : List (List (List Int)) := [[[-686,2162,-957,-485,-713,-1534,-555,-1084,-283,-1279,-285,-659,-3381,-1338,-1722,-3227],[21,-1577,678,302,-223,1531,-509,-1566,-17,-1694,68,48,1026,-1179,214,-3188],[-1254,-860,43,639,-423,-1997,-3764,-1373,846,-1753,757,-620,-965,-360,-1749,-3017],[-1532,-1186,-2053,587,-688,-2133,-2945,-3147,1232,-153,-348,-397,157,901,-964,-1073],[1037,-1563,228,991,56,346,145,432,1832,-561,-994,-294,401,-127,-459]],[[270,54,-2089,-685,-1002,-2126,-538,-2455,-2489,27946]],[[14859,1311,-859,-857,-638,-1091,542,932,-566,-3278,-3014,-1050,-4536,9987,-1192,-432],[1802,-2867,11165,5254,6972,-1437,-1036,-1352,417,542,1186,-5207,3002,2233,-291,-1033],[1287,3908,702,-2474,-1251,-2418,2434,3052,113,-1627,1220,2655,1505,1801,-231,10941]],[[15852,57,-241,-530,-2391,-1757,-1595,-2192,-1405,-2962,376,-2199,-1098,24201]],[[-2797,-933,-4009,-573,-1699,-5704,-4712,-4765,-3454,17728,-2214,-3383,-1250,-2156,-1107,-2775],[3935,-165,-1038,-1850,3581,-1890,300,-4108,-3331,2154,-1831,-3335,-3147,2394,-127,-3627],[2481,-1463,2850,-118,-2780,-1925,14146]],[[-1958,-2255,-1325,831,-1088,-4313,-993,28650]],[[-2067,-2785,-1279,-4288,-1759,-4111,-4787,-3105,-4605,-4649,15566,-2992,653,-2997,4392,-1229],[1523,-1272,1293,-3047,-599,-2867,-74,6099,-973,8776,-1297,1039,-863,-2621,-1016,4827],[7642,-243,-1021,-1055,1195,-3113,-1773,-1354,-4894,-441,-3394,-2235,1980,-891,-1137,-741],[-393,-1565,210,2113,9678]],[[58,16951,-1135,-635,-623,8219,-586,-653,-448,417,2827,6486,10874,-944,-1279,5595],[-2472,-2500,555,-674,-596,-718,33,572,-2573,263,-2682,2157,333,-2382,1425,518],[824,-1130,15783]],[[-2458,-2052,-3584,-2062,-1066,-3391,-3003,-4770,-5318,-3611,-4514,14149,-2371,-449,-2228,11169],[389,-479,-2323,-4195,780,-994,-1091,-3351,2669,-2724,-1605,-2895,202,-2415,-2417,216],[105,2573,-8172,2217,-375,1092,-995,4749,2073,14,-1563,720,-2665,-369,11297]],[[7619,-3309,-1400,17657,1920,2005,54,-2668,-810,-2772,-5454,488,1012,-6320,5812,-447],[3087,-1011,3564,299,-7430,773,-904,1127,2116,289,1004,4346,-2210,1524,-156,-1725],[-1790,-6904,257,2233,-332,1193,1922,-2151,138,-1210,-988,741,1636,-4257,-765,-700],[5393,-495,622,-1823,-674,1,2853,775,738,592,-2128,-723,113,-918,765,838],[-720,884,-2096,-1162,1768,974,-2398,1331,1685,-65,-283,-145,1050,-317,579]],[[-4371,-3733,16835,-1490,-2262,-364,-3619,-1234,-4870,-1028,-4589,-209,215,1116,-1881,904],[-752,9350,550,6392,-575,-4727,4712,2474,-3197,651,-1303,7335,-121,-2611,193,617],[-5249,1683,2419,-459,958,1927,591,-1421,3714,349,82,6004,1982,-1196,-3966,1494],[-2773,-819,5774,1050,-1655,-2812,-360,-707,352,563,157,1423,-659,424,-283,-1933],[2153,-762,-685,1515,1794,1280,785,1804,-130,1057,-215,272,-302,357,-284]],[[-3665,16192,2298,1344,408,-959,93,-490,6268,-2434,-222,-1217,11070,1085,1503,5450],[906,-9,635,-4541,-636,-3165,-6365,859,1143,-1391,337,-1235,2323,3821,-1406,1242],[774,-382,7199,3795,-5152,837,203,23,-1644,-575,3114,17,-2963,11576]],[[-1981,-1916,-3059,-2660,-1887,-3669,-4183,16709,-2375,-2614,-3784,-6,7753,-273,-2020,-4314],[-393,-2338,-1217,1114,-408,12228,-360,-291,-2472,6,-3416,4513,-2100,-2203,-174,-20],[-44,1354,-2726,3227,-605,3162,1339,-1911,1286,2578,-3091,-4665,-991,156,984,3074],[1494,1947,-1117,-4425,-3791,-887,2206,1221,863,-3748,74,1026,-1389,1073,722,-223],[521,5691]]]
private def sL1_1 : List (List (List Int)) := [[[-981,-316,-421,-975,-241,-507,-1067,-2329,-939,-1324,-615,-1578,330,-2650,-1886,-3274],[-718,-1044,5886,-370,138,1575,-121,-1699,-1432,644,2341,-3368,2225,592,1618,425],[-1038,731,-2098,975,-1255,-125,-2498,1146,-381,843,488,-1394,2175,-664,-387,788],[-502,-1032,-1500,-1042,547,-1766,-1116,52,-16,-1114,158,-1304,7,693,-722,862],[-1290,213,452,-519,346,715,-18,1336,-200,-759,641,-512,764,-82,-220]],[[-1672,-2799,-1023,-1391,-2206,-1804,-3899,-4158,-3417,17307,1631,-2810,3267,9256,-318,-2792],[8274,333,391,-5174,-3981,-775,392,-1814,-3582,-586,-1018,857,-1434,-1318,-264,-4732],[-343,-6181,-202,-521,-3601,-5241,57,-704,71,-1809,-3826,-1185,-475,2136,1814,-705],[158,-104,1521,-1182,1033,752,-2238,-1518,-2129,286,-1493,-1863,-415,-161,6362]],[[13666,-1909,-4690,-1569,-2502,-2772,-1527,-893,-1192,-1550,-4472,-2481,-2778,10239,19,-848],[-4044,-2301,-898,3735,9776,-4812,-1542,-2969,-5359,1849,-1357,-1792,-2142,3355,194,-2601],[1940,4205,3196,-1875,343,-604,5143,2184,-1179,-1249,12835]],[[17145,6483,-1135,62,926,-858,47,3801,-387,-2343,-2072,466,-7483,10882,-1872,-4665],[448,340,-1159,5991,7072,-2392,-2560,-997,-3121,518,2168,960,625,1100,-4368,40],[801,1726,-228,-4945,-2116,-619,-1500,2141,-4916,-345,-2600,-541,2735,916,730,233],[-3201,3846,-2668,-746,707,-460,-1946,-1638,-1675,409,-905,-1221,3153,347,-775,230],[2462,-992,2714,-692,4121]],[[-3198,-2593,378,-1441,-3043,1370,29073]],[[-1104,-3525,-3999,7586,-2477,-648,-1855,-2501,18983,-2657,7795,1548,1053,-1287,-3482,-1377],[1184,-3458,-6643,-1714,986,-1794,6138,-4030,-3589,-1593,-1987,-1760,888,-1041,1413,-502],[-2636,464,-2400,-4541,2436,9,1977,-3353,121,-102,-2664,1104,3897,-364,-3831,-45],[-5647,-1444,116,1186,-1121,-132,195,-1572,-55,602,-85,1461,298,-379,378,-1167],[-1577,714,847,-1518,-556,-1068,151,784,-1077,1413,477,1760]],[[-1990,-2732,-2005,-2571,-2137,15095,-2659,631,-1290,337,-878,-6821,-2898,-580,-2303,14063],[-248,5584,-1354,-1350,1962,529,-1023,-3988,490,-103,-363,-5603,894,1748,-1403,-555],[1256,2615,-4063,666,3269,1235,304,1462,3207,3527,-1658,-787,-2807,-632,2749,-703],[462,10413]],[[9170,16062,710,941,-1253,-1373,-615,1117,939,-2289,322,-150,8591,-7529,-4361,5750],[1240,1346,595,-3871,-6264,-2976,869,1422,584,-2031,3861,418,646,884,3034,-522],[614,-5314,6418,2726,-1711,-56,3693,-624,-589,-1040,1360,141,-515,-1102,1514,-1282],[10668]],[[-2165,-2217,-2755,-1957,-2733,-4439,-3305,-4711,-2132,-3667,-6298,14707,-2462,648,-5370,365],[-2071,12107,-834,-3957,-867,-4081,1467,269,2558,-4072,-2044,5686,-954,-1716,338,578],[103,2018,-2397,4674,-3679,121,-1853,3010,-222,1236,-2306,383,-2064,184,3581,2327],[372,-2186,-427,9934]],[[-1240,-2325,-3074,14966,27,511,-1708,-2624,-4292,-1653,-6017,-1665,-507,-3626,23399]],[[-3273,-4026,-4772,-4842,-2279,-4928,-4419,-3166,-3898,-3118,-5011,16144,-545,735,-2945,1066],[-3058,111,-2178,-5603,663,-2170,-1138,-1377,19568]],[[-441,-1988,-2961,-776,-1860,-3284,-2668,-2646,17043,-2353,632,-1963,1450,-1618,-12,-1744],[8577,-913,-4289,1368,1758,1066,8325,1636,3767,-3023,937,-1965,1761,-4856,-24,1103],[-4185,1652,-1806,-1260,14770]],[[-2223,-1002,-1162,-166,634,-1951,-756,-1436,-1550,-801,-1279,-1234,-265,-2988,-1146,-2570],[-2443,-995,-309,-1725,792,107,-80,-2947,-468,867,-895,-2483,-1877,2639,359,-2925],[-1478,2435,-316,-2780,-1202,-1981,1839,-2116,-959,230,3138,-1596,-1360,-1237,-793,63],[123,-628,-847,219,1140,-1089,-338,-2112,-205,-280,775,1083,-1480,451,-1510,-182],[-869,-718,453,671,355,-15,-152,507,-607,511,1474,-346,183,-351,-550]]]
private def sL1_2 : List (List (List Int)) := [[[-726,6250,-2670,-327,-2581,-2498,-3703,256,-3834,15874,-2384,-303,-8325,413,-1503,-5169],[9459,-1132,-943,1710,-994,-2664,-793,-1828,-2598,-1245,-414,-481,804,-949,-981,-1791],[-1517,-7743,1477,-3777,-1784,-1796,1458,-2638,-1196,-1404,-4958,810,186,3215,899,427],[-3178,3397,-4457,-436,-1401,1619,-4495,835,758,1262,-1563,1101,1758,-122,3185,-1102],[2696,1527,1438,-724,1084,-1023,-1447,3096]],[[16966,135,49,177,-737,-1070,2322,-667,91,5238,-362,-937,873,10921,107,-1663],[-4610,1779,22,806,7918,-312,-1095,1518,994,572,598,-1435,363,-619,-2853,1661],[767,16060]],[[-1610,-3073,-1056,-6559,17912,-1026,269,-172,2165,-371,2327,-1697,-1976,236,3291,1864],[1953,-3765,1859,437,-6793,-2325,-25,-2752,-2440,7803,663,1673,-1019,2629,1117,16400]],[[-951,-220,-2218,-2315,-2143,-3526,-2326,16537,-1984,-2192,-2334,-939,-4723,-94,-2274,90],[-3037,-5793,-3534,-2194,1175,7366,5777,-2675,-212,2953,-4335,5705,-1257,-2497,-2303,130],[-729,1,-1195,15490]],[[7521,-2701,18388,-1311,-2533,-211,-2232,-1593,-898,-1817,199,1370,-625,-6105,-407,195],[-508,422,-1017,4064,-6114,-1230,-195,-1289,-352,4906,1373,1217,-2108,-997,1484,-3455],[-3950,-5060,1694,-1485,-403,1520,2110,-125,6544,-290,-1358,3077,-810,1391,-1099,-243],[3694,-1336,3790,-1388,334,-1425,1027,-511,8036]],[[-2042,-2592,-2456,-3052,-1442,13568,-612,230,229,-1930,-3040,-6160,-3219,-558,-5543,2715],[501,22477]],[[1020,17140,533,-507,547,-3100,-222,1257,-1335,-1417,-180,-2305,10403,-3571,8327,4675],[-329,2408,-4055,-1519,-966,-2357,-1532,-1047,2997,-4460,-3910,-5308,3119,193,349,1888],[-3423,-2251,5798,899,124,-3678,1978,4628,675,-297,572,-551,932,-211,887,1321],[1137,332,3066,-1470,-297,-510,1658,3065,-920,-808,916,4,-586,6516]],[[-1608,-83,-4576,-3279,-2703,7503,-2953,-2464,-1917,-2491,-2540,26675]],[[-971,-2932,-3814,17467,2139,-35,-1888,-1144,-3375,-2481,-5542,-2144,-1302,-1921,4179,2157],[894,-3152,3749,-1700,-571,-266,-1325,9153,318,480,-288,2423,2365,2874,1262,-2283],[-803,-2367,-3472,-478,-980,14532]],[[-3007,-3421,-2555,-1987,-2520,-3413,-2713,-4748,-5360,-3095,15659,-3241,1834,-3103,-748,-1621],[-2202,-2145,438,7981,-274,1002,-2720,7291,2328,-4877,-1117,1428,-1682,-2352,321,-270],[16165]],[[317,770,-748,-669,-914,-1092,1256,-2876,-1657,2423,-1145,-535,23,-1473,-1116,-2081],[-2524,50,444,-1060,-1995,1449,-173,821,3166,861,-2074,-1865,183,44,281,1145],[-430,3120,-555,124,934,2532,-1036,-3763,1548,1459,1014,-2383,264,-2036,-681,-1513],[743,1072,-1911,-161,1961,-334,1052,-83,-1560,624,-1002,-1332,-845,-220,-1312,-246],[-1274,790,1858,834,-446,-430,1753,-1485,53,-646,256,-29,1667]],[[-1109,-691,-2988,-1562,-3436,-3367,-2364,-4434,-3764,14801,-3060,-1846,-458,-3291,-1530,-4185],[8656,-1877,11438,221,-1092,-2110,-1163,-4966,-1479,1096,416,-4770,-2644,566,-231,380],[914,-3921,315,519,-1792,-2037,5376,2005,-1540,-2670,-3280,4022,59,4768,-650,4196],[-507,259,1033,553,-1651,-239,-4163,-1340,2402,-1283,-117,1006,-1364,1507,1468,-1206],[198,1185,-502,-783,2003,335,-1759,302,2996]],[[-2698,-2886,-3379,6027,-3086,-3795,-3745,-2682,-3489,-2366,27238]]]
private def sL1_3 : List (List (List Int)) := [[[-2721,-2333,-2105,-498,-3376,-2853,18051,7871,-256,1488,-1284,130,240,-486,-496,3],[-2827,2104,-3665,-604,1259,-6668,-2284,3436,1166,-574,18528]],[[-2860,-2310,-1816,15638,-362,-281,-2080,-5160,-1937,-2286,-5745,-670,-216,-1323,4218,400],[779,9787,4783,-22,-50,-791,810,3066,-1198,334,-3623,18143]],[[-204,-1471,16059,-2606,-2230,-886,-2426,-2048,-2489,-1958,-3461,-2571,-445,-3983,11516,-1292],[-1677,405,-6052,7149,-1406,-1557,-435,-1223,879,2545,-2845,-5352,2026,-1999,1282,2851],[-5026,-1129,532,-2307,-4443,46,-1362,3406,6499,2426,-1418,3807,636,556,487,1031],[-2266,-616,10175]],[[-1813,-479,-1988,-4436,-2889,29219]],[[-676,15089,-811,-45,-465,-3983,-1242,41,-458,-21,-1256,-1947,8085,-1107,-1240,22727]],[[-1585,-3561,30111]],[[-760,-2732,-1206,-3834,29407]],[[-1722,-1135,-1290,-2317,-1088,-336,-966,-2161,-1018,-216,955,-473,104,1699,-1333,-2136],[-571,-701,-228,-1328,-1903,-623,-1532,1372,865,1400,-202,-574,-406,701,-2266,-2977],[-3152,-456,-707,-2199,1181,1367,-3538,-1988,-962,-2043,313,-2180,-1660,-2938,1264,-2564],[1549,-360,786,-110,1103,-1376,-328,-2009,-998,425,295,-1505,-1732,237,647,-1246],[-374,142,574,739,387,1474,-1982,-446,-82,-120,-283,-982,219,-249,454]],[[-1456,-3002,-3302,256,-2379,-2351,-1657,-1890,16146,-2472,-47,-823,-3413,-1067,-3419,-90],[-3303,-3763,-2511,-160,2548,-714,21111]],[[-2178,-2268,-2874,-3047,17871,1903,6875,-262,-339,-1068,294,-813,-561,1880,-756,-1887],[2617,-1309,-1085,-603,-5448,-1844,1322,-220,-93,-267,-4760,964,1469,5896,-2969,7659],[887,2440,876,191,396,638,-4385,-1959,2823,-4770,3322,5576,788,1539,-756,2417],[-296,851,610,-88,-2757,1391,294,8313]],[[-371,-1935,-3104,-1909,-1277,-4222,-4069,-2297,-4615,-4644,-5351,14202,-438,-1813,8329,693],[-662,2636,-6764,-4043,-1620,-2572,1482,-2780,5694,-2448,-1433,-7119,-157,-2793,2473,549],[-1318,514,-4281,1644,-2096,-1862,-450,13889]],[[-1485,-588,-2888,17164,-39,12232,-1372,-1362,-2285,-512,-1712,5918,1586,236,8021,-1197],[62,-3383,6392,1017,1391,-1423,-1971,3649,-2925,1687,644,6158,-1601,-5279,-2309,944],[-570,-3148,2901,-3651,652,1125,304,-3054,-438,1260,482,-1656,-699,-2893,-1367,-587],[329,-803,-714,1920,-2228,1711,3768,-2986,940,-2704,-3406,1639,85,-221,219,-302],[-421,-312,-2028,-184,142,-1456,1690,-948,1315,321,-201,759,-236,664]],[[-2793,-1479,16982,160,-369,-1101,-2260,-901,-3786,-8,-3,-465,-3569,-449,542,10290],[-958,-197,-2282,6608,979,-2983,-4518,-3166,-2663,3675,-900,-2618,1360,-3282,-2338,1393],[-2999,1969,-4902,-2175,1751,1,181,-921,13540]]]
private def sL1_4 : List (List (List Int)) := [[[9903,-3869,-1540,-1804,-2362,14684,-782,836,-1115,-2180,113,-6279,-1984,-10007,-4143,2535],[848,8849,-1572,-1734,-5888,1103,993,-1951,4153,-2476,3316,-1734,-943,5118,2281,-4089],[1161,-4337,-1845,-370,-506,-437,1692,2082,90,-26,-628,-564,390,-783,-1725,1044],[1864,-541,-30,-1101,1721,1161,-2499,279,746,2267,-1707,-1316,535,-1528,-1374,5900]],[[-2366,-4177,-2426,-2543,-1911,14202,-1901,2027,-2352,-1114,-279,-8271,-4151,64,-1448,3327],[-164,9497,-1167,-2440,1443,7016,-1431,-2084,2203,711,364,-5442,-179,4718,16622]],[[-1647,-3518,1980,-4432,-2848,-3679,20880,-3037,17,-772,-506,-1327,2234,-70,2127,-631],[-1089,-266,-1212,-4166,1011,1321,-1751,-2554,-1710,-1614,6131,4141,4150,-510,1295,-2317],[953,-6599,-46,1311,1692,128,1301,-784,-2806,13015]],[[-839,-911,-833,-368,-38,4283,-1273,-457,125,-1797,-915,3206,-436,-1071,-1710,-228],[-935,-1572,-1015,1618,-840,161,-2215,-621,-2386,-164,2035,930,1386,-2014,2091,-1760],[684,-748,1232,-933,1479,-1812,-219,-2763,-563,683,2713,-139,-946,-1217,-891,-2798],[1153,-1638,1310,1089,606,380,2305,65,636,391,516,-2650,-1296,-750,-560,-442],[-1193,1276,1121,300,304,1105,-291,-1271,1635,923,475,-774,1239,254,157]],[[30717]],[[-2218,-2431,-653,-531,-3899,-6028,-3679,16132,5963,-1448,-2569,-1831,-994,203,-1765,2570],[-3026,-2230,2103,-3142,-940,6203,-8642,599,-1582,-2354,-4039,2100,1767,-1583,-5577,-2547],[2376,592,1733,7196,-3599,1323,2087,-217,-1132,1470,-1824,-397,-2155,4458,800,-344],[-2131,-3825,-30,171,-1809,4173,283,2069,248,657,2006,-856,3268,1076,742,-258],[5855]],[[-2859,-2917,-3541,355,-2709,-4421,-3874,-4289,16997,-1952,-2723,1506,-682,-180,-2003,-3116],[-2775,-1771,-3822,-632,179,600,7656,1243,8035,-864,-1021,-3284,-141,1084,-3282,-2895],[-1631,664,1489,-1069,6993,-564,-2015,-1388,215,-729,-2323,-1082,12158]],[[-2305,-3136,-3329,-1168,-2606,-3429,-3767,-5169,-5194,-2044,15185,-3621,-2017,-530,3662,-2033],[-1954,-2298,-76,-1178,-3453,2333,-2693,19897]],[[-2317,-2597,7628,-4899,17808,1773,-755,-1577,1765,-35,2334,-861,-3587,2224,1476,-1123],[-412,-5996,1194,-4703,-3138,1729,-5040,-1403,609,-7055,2066,136,-4759,601,159,7643],[1078,3429,2197,-2080,-656,1183,652,1275,-1686,-1302,3533,6077,710,-335,921,115],[-839,2499,-1821,-1068,-2950,2025,781,1894,-2854,239,-1776,7007]],[[-4188,15399,-1115,-1722,1581,-1219,-2125,-582,-1421,-3170,-1418,-3316,24573]],[[-2346,30451]],[[-840,-510,-856,-1149,245,-2086,-1549,-941,-1393,-3856,-836,-2423,1347,594,2741,-3417],[-1543,2166,-1501,-306,-592,-1358,36,-1888,3097,-1604,-880,-1998,309,-86,-513,-2407],[-2167,-1893,-1906,-839,-280,-1302,-925,1097,2185,680,248,-688,-1259,-1787,917,-1516],[1693,258,1067,-610,-2327,-2025,-808,-1302,-1394,-285,402,215,1691,-791,565,333],[-377,330,-1165,975,269,-335,416,-228,-920,319,-143,-65,-187,194,158]],[[-1163,-1690,-2845,-4809,18410,-1042,-840,-2265,-421,255,-676,-3338,-3270,1352,243,-2149],[-4374,-3676,-1141,-388,-8173,229,-1634,8973,-1972,-1675,-1293,-70,823,1838,4083,5347],[-3544,2269,-1180,-2868,-2260,5194,-19,-1444,-555,58,719,5734,1635,2389,258,1159],[306,529,-656,8,-337,8894]]]
private def sL1_5 : List (List (List Int)) := [[[-3868,-2342,8388,-2947,-2076,-665,15787,-833,-2401,920,-258,-1395,-190,413,-1715,-3157],[-4942,-3075,234,-9124,-304,-1038,-1363,-723,-1085,-7324,11646,1838,-5262,-3043,-635,-1658],[-283,173,-1263,-3428,4324,316,665,1384,-2027,3471,1663,-1126,2350,-655,-1330,915],[-1921,2787,-2220,-2396,-1818,866,-335,967,1258,1121,43,-769,-4182,38,-27,-44],[-1292,-42,1077,-2233,-2053,1807,-1796,-705,128,-1103,729,-481,622,-251,78]],[[-2832,-125,-972,-1373,-2804,-2633,-2146,16124,-2319,-2553,-2304,-1261,-3866,1694,-1952,1261],[1489,-49,-1887,-2330,-96,21394]],[[-1576,-542,-1191,-546,-4372,-3667,-2279,-212,28393]],[[-4527,-2864,16703,-2123,-2150,574,-946,-1669,-4167,-2507,-976,-419,286,-3432,-4461,3862],[-1011,-2295,552,22157]],[[-2071,-2344,-2705,15958,-723,781,-961,-1326,-1771,-1942,-7383,583,-3740,-2007,5214,968],[-2686,-1870,22205]],[[-1291,-2051,-674,-771,669,-561,-1453,-1054,-1526,-2627,-2477,83,4110,-1096,-3886,-1538],[-495,-2365,539,-963,3,1592,96,-1690,-674,1168,1695,-341,-901,-1087,1338,-476],[425,-325,-1986,-1666,478,-356,566,-3105,-787,-1889,1322,-3776,262,-1580,-400,-1761],[-939,405,-624,235,-104,-1762,-644,946,-1145,763,-149,974,113,-368,438,279],[672,81,2746,-981,-21,-1404,399,-1842,-28,-92,688,218,-205,-148,-319]],[[-840,-844,-832,-582,-2750,-5370,-876,-3164,-1420,15497,-370,-2114,2281,-317,-603,-1010],[22643]],[[15484,-628,248,1097,-1684,-2223,-149,327,-2333,164,-59,-2990,292,9228,18,-2110],[-2841,-329,386,12289,7044,80,-995,-1771,4690,-2054,1177,-716,-988,1739,2060,1789],[6619,3828,953,2610,-1959,-604,-1394,1247,-5753,-2697,-2845,752,-2227,-123,-1631,3424],[1004,925,-995,-1431,-372,-1587,978,3335,1290,-1999,-2547,1348,-748,665,-484,-388],[878,841,5276]],[[15164,-1265,-1096,-1310,7307,-54,993,972,-296,-1052,663,-464,1265,10106,1078,-1028],[-1220,1823,746,2924,21540]],[[-1198,7542,-1436,-1372,-2803,-1444,-1448,17234,-2623,-1314,-3089,-540,-8053,-132,-508,-6103],[1403,-2968,249,-367,-1245,10691,727,-1537,-2525,1205,-2622,2973,-1516,-1899,-8710,-1088],[-810,-1714,-799,4212,-1885,-275,235,-896,-667,725,-1611,-119,1476,-65,-468,2837],[-449,-3830,-1590,829,-2656,-1189,3863,-263,-1247,235,186,1245,6842]],[[-5049,15880,1588,2169,-591,-1383,860,7299,1251,1746,2263,561,10478,1789,-1408,5629],[-1379,1755,-2307,-2543,487,-8715,-559,2742,1804,-531,3286,-3015,433,4065,2518,2117],[-653,-1203,6137,-2015,399,-1288,-213,-1681,-62,-5021,3569,-464,-720,-1132,1483,1298],[4838,-4117,-73,-733,895,-1099,-322,-1550,-2902,-1680,905,-2224,-2396,962,-941,1795],[1470,784,-1163,-1200,-1637,1033,3515]],[[-1067,-658,-460,-1108,-440,-1265,383,-2461,488,-1158,-901,230,-1061,-1778,-2071,-2905],[-1205,-1242,740,4873,-983,1103,627,153,-479,-425,-168,-782,-910,313,2043,-1081],[1263,46,-152,1308,-1295,-419,-371,598,-2092,-2561,1935,-1416,-5148,-384,-1570,-3339],[-545,-468,-1542,1579,-633,569,1129,658,-784,-108,-931,457,-992,359,-720,598],[-115,-1386,-210,379,-1641,-1451,127,-401,156,287,82,-812,-952,-394,237]],[[-2782,-1247,-1347,-1599,6033,-2562,-4476,-2273,-979,15709,-307,-342,-1089,339,289,-1862],[11276,1974,-3698,-921,9492,-3267,546,-1542,-1644,-1669,-278,592,-3346,-4029,-817,-3222],[-713,-6087,2566,-519,-5370,2494,3158,-1318,-867,2204,-1213,-1300,-2349,3988,-2624,1019],[-1214,-230,-1910,-709,795,427,-1695,-895,-540,7406]]]
private def sL1_6 : List (List (List Int)) := [[[15151,-2940,-2232,-2724,-1516,-1291,1973,-1263,-1725,-1792,-2808,-3192,1439,9725,-385,-1433],[-1070,-3748,1607,2521,8870,-2315,-2038,-2968,-1029,1914,1485,488,18063]],[[159,3610,-757,-446,-2766,-2837,19048,148,119,8106,1451,437,-2824,28,2551,-568],[-7736,1455,-2090,-2417,-1418,-214,137,-94,-1265,2575,7107,2166,-4989,-2764,2980,32],[-168,5989,-3868,-1345,4480,717,-2479,-648,213,5393,-264,-993,326,-2231,1673,-1369],[-3223,750,86,-217,461,398,-985,364,770,792,7293]],[[-1236,-3178,-3061,-2170,-3181,16507,5075,786,-352,-1719,572,-5019,-4409,-690,-2651,4596],[4051,7256,-3799,-505,450,2087,-1523,-397,1714,1021,-4496,-1920,-166,17330]],[[-2096,-800,-1440,-1344,-924,-1419,-17,-2315,-992,-1270,-1016,-1835,-1126,-1242,233,-1660],[-1137,-1383,-997,671,-84,-594,-823,-3554,-1067,-1907,-973,1430,3504,315,57,-1172],[664,-1421,-1825,-1365,211,-644,-1161,-825,-2373,-870,1567,-3800,-838,-847,605,-2940],[-1733,546,1161,-2264,-283,-938,-177,-108,242,-1835,708,-92,642,-1809,1309,1105],[601,-562,-53,955,-334,3785]],[[-940,-3919,-2285,-3713,-2116,-2192,-3244,-1506,-3730,16740,-2588,-3196,10618,-1165,-2950,-5416],[9583,-2182,1828,-708,137,-665,-1787,-1404,-969,1650,-2515,98,-5935,-1350,1212,-708],[254,-2960,751,-146,-4324,3566,2696,-1902,3618,-1795,-4675,-3297,1049,3924,481,2450],[-2282,2487,-2549,-2157,307,1133,-2059,-267,986,-57,-174,359,1721,849,1321,-1511],[-507,-420,-372,-1401,-724,-1057,-89,-635,-9,2489]],[[-1276,-917,-1577,-4515,15332,-740,558,-166,1647,-1129,964,-869,-4588,-1071,-283,-2803],[-815,-3729,12005,-565,-6163,-2464,-839,-4823,-4048,-987,-2472,-3325,124,2291,-2574,5622],[177,4193,1935,-441,1369,-636,366,2478,-2687,-403,2169,12565]],[[-3315,-2528,17774,-2740,-804,-1609,-3536,691,-1463,-1310,-1980,-278,-2858,-1275,-25,2654],[-2194,-151,-2422,7522,-1723,-4594,-781,-511,-1127,19430]],[[-1420,1807,72,-681,-72,-607,-157,-2895,-1087,-1434,1080,-1348,-1175,-1866,-1310,-2310],[2477,15,-2179,957,869,1091,1671,-2210,1664,365,-1950,-572,280,13,106,386],[-1730,1476,180,-1475,3365,889,-2374,-226,-3158,-485,457,-1485,641,1206,1195,-653],[1064,-1769,-1310,2264,118,-258,3144,-1366,-300,-394,1300,-1444,-457,-1018,-1028,-1503],[-1629,-1551,-905,-1989,-854,-716,6,-1382,-223,-851,-956,799,-1007,-149,301]],[[-3928,222,-3048,-946,-2758,-354,-3686,-6313,-5189,-4216,16060,-2781,-3380,6994,-1381,-1984],[-197,-2782,514,-3504,-3507,-2137,795,8450,-2866,3164,-4374,-611,-1184,-3864,-3560,-2486],[6092,-2116,-2011,2158,-1007,-6523,-584,-825,1926,1013,-690,-3116,-920,-1984,-1186,-981],[-467,-1753,5366,-1388,4283,-2301,-1506,2040,421,93,1112,-1013,950,-490,1854,390],[668,2393,-972,4505]],[[-2554,-4964,-1004,29943]],[[-1941,-647,-1037,-1685,-1229,-1779,-795,918,-167,-1244,-384,-479,-1455,-3166,-861,599],[-1524,354,-2622,-1979,1333,-3523,565,-74,-4599,-145,618,431,841,1463,-1068,-818],[-1305,152,394,-1484,517,-677,226,470,-583,-2769,1065,-2101,-853,-1731,322,9],[548,1417,-2239,131,-562,1034,-2272,-1863,61,-2196,-3036,-50,-2237,468,-1776,-843],[131,-756,283,-1124,40,-773,556,458,-309,-907,-55,-271,168,104,-314]],[[1568,-3012,-2001,-2029,-3395,5608,-2442,16517,-602,-986,-828,5938,663,-685,3830,-160],[-2201,-5608,-2122,1086,-1557,8185,561,574,-6446,-4328,-2678,4501,-2960,-5514,-4997,-1043],[-1542,309,3716,3933,-3090,155,-1582,-2931,3147,692,-995,-2250,-1213,1546,-2306,-232],[3355,-2599,3603,-1086,-1119,-1587,8482]],[[-347,-873,60,-1033,-1098,-2077,-793,-1261,2278,-2008,-264,-1604,670,-2190,-2723,462],[-2016,-89,-365,-3312,-1461,577,-2105,-1764,-820,-1306,241,653,-663,-428,413,1761],[-2032,-171,-749,140,-4223,-66,-1414,602,83,-3599,147,970,-315,-135,-656,-2220],[-2408,-370,-1208,858,-453,1936,-401,1480,-135,1793,153,1100,510,-24,209,2115],[-327,-2355,-674,83,6,-311,-1390,1924,-610,-686,1945]]]
private def sL1 : List (List (List (List Int))) := [sL1_0,sL1_1,sL1_2,sL1_3,sL1_4,sL1_5,sL1_6]
private theorem oks_1_0 : s91c sP1 sB1 120 256 sL1 0 = true := by decide
private theorem oks_1_1 : s91c sP1 sB1 120 256 sL1 1 = true := by decide
private theorem oks_1_2 : s91c sP1 sB1 120 256 sL1 2 = true := by decide
private theorem oks_1_3 : s91c sP1 sB1 120 256 sL1 3 = true := by decide
private theorem oks_1_4 : s91c sP1 sB1 120 256 sL1 4 = true := by decide
private theorem oks_1_5 : s91c sP1 sB1 120 256 sL1 5 = true := by decide
private theorem oks_1_6 : s91c sP1 sB1 120 256 sL1 6 = true := by decide
private theorem oks_1_7 : s91c sP1 sB1 120 256 sL1 7 = true := by decide
private theorem oks_1_8 : s91c sP1 sB1 120 256 sL1 8 = true := by decide
private theorem oks_1_9 : s91c sP1 sB1 120 256 sL1 9 = true := by decide
private theorem oks_1_10 : s91c sP1 sB1 120 256 sL1 10 = true := by decide
private theorem oks_1_11 : s91c sP1 sB1 120 256 sL1 11 = true := by decide
private theorem oks_1_12 : s91c sP1 sB1 120 256 sL1 12 = true := by decide
private def s91Meta : List (List Nat × List Nat) := [(sP0,sB0),(sP1,sB1)]
private def orbGrids : List (List Nat) := [
  [1096831,1096895,1097023,1097279]]
private def orbWits : List (List (Nat × List Nat)) := [
  [(2,[0,0,121,1998851,1419271,2699275,6217743,15362,194054,5364234,577038,5107730]),(6,[0,0,161,5997067,4894739,6714903,3154959,15362,193046,3342874,4979739,6874634]),(1,[0,0,141,33310,6520343,2001943,2825250,15362,193046,5043750,3406875,6874634]),(5,[0,0,181,3325482,2756103,1475591,689698,15362,4980230,5364234,577038,3278894])]]
private def witsH3 : List Nat := [
  32512,32513,941313,32514,1690115,32515,3315714,941312,1690112,3315712,1690114,941315,3315715,941314,1690113,3315713,
  1696513,3277313,858114,3277315,3277312,147715,3277314,1696514,858115,1696512,1696515,147714,858112,147713,858113,147712,
  3354112,864512,109312,1651712,3354115,864514,3354114,109315,3354113,1651713,864513,109313,1651714,864515,1651715,109314,
  2522114,2445315,2522112,2522115,2528514,2483713,2522113,2445312,2528513,2445313,2483715,2445314,2528512,2483712,2483714,2528515,
  1734915,70914,902915,1734914,1734913,3238913,1734912,902913,70913,3238914,70915,70912,902914,3238915,902912,3238912]
private def elemP1000 (Eu : Grid5) : Nat := 250 / gridPop Eu
private def getOrbGrid (oid : Nat) : Grid5 :=
  gridOfMask ((orbGrids.getD (oid / 16) []).getD (oid % 16) 0)
private def checkShiftP1000 (Eu : Grid5) (w : Nat) : Option Nat :=
  if w == 0 then some (elemP1000 Eu)
  else
    let tp := w % 4
    let v := w / 4
    if tp == 1 then
      let a := v % 5; let m := v / 5
      let b := m % 5; let m := m / 5
      let c := m % 5; let m := m / 5
      let d := m % 5; let m := m / 5
      let tx := m % 5; let ty := m / 5
      if detNat a b c d != 0 && gridAffSubset a b c d tx ty Eu grid52 then some 50 else none
    else if tp == 2 then
      let tid := v % 128
      let m := v / 128
      let a := m % 5; let m := m / 5
      let b := m % 5; let m := m / 5
      let c := m % 5; let m := m / 5
      let d := m % 5; let m := m / 5
      let tx := m % 5; let ty := m / 5
      if detNat a b c d != 0 && tid < 12 then
        let tc := l1Grids.getD tid (0, 0)
        if gridAffSubset a b c d tx ty Eu (gridOfMask tc.1) then some tc.2 else none
      else none
    else
      let tid := v % 128
      let m := v / 128
      let a := m % 5; let m := m / 5
      let b := m % 5; let m := m / 5
      let c := m % 5; let m := m / 5
      let d := m % 5; let m := m / 5
      let tx := m % 5; let ty := m / 5
      if detNat a b c d != 0 && tid < 7 then
        let tc := l2Grids.getD tid (0, 0)
        if gridAffSubset a b c d tx ty Eu (gridOfMask tc.1) then some tc.2 else none
      else none
private def halfShifts2 : List (Nat × Nat) :=
  [(0,1),(0,2),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4)]
private def checkOrbP1000s (G : Grid5) : List (Nat × Nat) → List Nat → Option (List Nat)
  | [], [] => some []
  | (dx, dy) :: hs, w :: ws =>
    match checkShiftP1000 (gridShiftAnd G dx dy) w with
    | none => none
    | some p =>
      match checkOrbP1000s G hs ws with
      | none => none
      | some rest => some (p :: rest)
  | _, _ => none
private def sumHarmW : List Nat → Nat
  | [] => 0
  | p :: ps => p1000Weight p + sumHarmW ps
private def allGe12 : List Nat → List Nat → Bool
  | [], [] => true
  | p :: ps, b :: bs => p >= b && allGe12 ps bs
  | _, _ => false
private def checkOrb (G : Grid5) (tag : Nat) (ws : List Nat) : Bool :=
  gridPop G == 13 &&
  match checkOrbP1000s G halfShifts2 ws with
  | none => false
  | some ps =>
    if tag % 4 == 0 then sumHarmW ps <= 57275510
    else if tag % 4 == 1 then
      let qid := tag / 4
      qid < 2 &&
      let m := q25Meta.getD qid ([], [])
      G == gridOfPts m.1 && allGe12 ps m.2
    else if tag % 4 == 2 then
      let sid := tag / 4
      sid < 2 &&
      let m := s91Meta.getD sid ([], [])
      G == gridOfPts m.1 && allGe12 ps m.2
    else false
private def checkOrbBlock (k : Nat) : Bool :=
  let gs := orbGrids.getD k []
  let wss := orbWits.getD k []
  gs.length == wss.length && (gs.zip wss).all fun (m, (tag, ws)) => checkOrb (gridOfMask m) tag ws
private theorem l1Grids_match :
    (List.range 12).all (fun i => gridOfMask (l1Grids.getD i (0, 0)).1 == gridOfPts (l1Pts.getD i [])) = true := by decide
private theorem l2Grids_match :
    (List.range 7).all (fun i => gridOfMask (l2Grids.getD i (0, 0)).1 == gridOfPts (l2Pts.getD i [])) = true := by decide
private theorem ok_orbs_0 : checkOrbBlock 0 = true := by decide
private def has5Row (c : Counts5) : Bool :=
  (c.1 == 5) || (c.2.1 == 5) || (c.2.2.1 == 5) || (c.2.2.2.1 == 5) || (c.2.2.2.2 == 5)
private def gridHasNonRow5 (G : Grid5) : Bool :=
  has5Row (dirCounts G 1) || has5Row (dirCounts G 2) || has5Row (dirCounts G 3) ||
  has5Row (dirCounts G 4) || has5Row (dirCounts G 5)
private def stepGridH (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridNoTwoEmpty G && gridFullDiff G && gridHasNonRow5 G then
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
      if detNat a b c d != 0 && oid < 4 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
        some rest
      else none
  else some ws
private def checkH3 (ws : List Nat) : Bool :=
  (runList (fun r2 =>
    runList (fun r3 =>
      runList (fun r4 => stepGridH (rowFull, row0123, r2, r3, r4)) single5Rows) pairs5Rows)
    single5Rows ws).isSome
private theorem ok_H3 : checkH3 witsH3 = true := by decide
private def b2n (b : Bool) : Nat := if b then 1 else 0
private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩
private def dirListF2 : List (ZMod 5 × ZMod 5) :=
  [(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)]
private def HposF2 : Finset F2 := (halfShiftsNat.map f2OfNat).toFinset
private def HnegF2 : Finset F2 := HposF2.image (-·)
private lemma dirListF2_ne_zero : ∀ p ∈ dirListF2, p.1 ≠ 0 ∨ p.2 ≠ 0 := by decide
private lemma dirListF2_mem_01 : ((0 : ZMod 5), (1 : ZMod 5)) ∈ dirListF2 := by decide
private lemma dirListF2_mem_1 : ∀ y : ZMod 5, ((1 : ZMod 5), y) ∈ dirListF2 := by decide
private lemma HposF2_disj : Disjoint HposF2 HnegF2 := by decide
private lemma HposF2_union : HposF2 ∪ HnegF2 = Finset.univ.erase (0 : F2) := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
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
private lemma nz5_perm_3 (a b c d e : Nat) :
    nz5 (a, d, b, e, c) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_perm_2 (a b c d e : Nat) :
    nz5 (a, c, e, b, d) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_perm_4 (a b c d e : Nat) :
    nz5 (a, e, d, c, b) = nz5 (a, b, c, d, e) := by
  unfold nz5; dsimp only; simp only [pop5_eq_sum]; omega
private lemma nz5_lineCount (S : Finset F2) (a b : ZMod 5) :
    nz5 (lineCount S a b 0, lineCount S a b 1, lineCount S a b 2, lineCount S a b 3, lineCount S a b 4) =
      (Finset.univ.filter fun r : ZMod 5 => 0 < lineCount S a b r).card := by
  rw [sum_zmod5_ite (fun r : ZMod 5 => 0 < lineCount S a b r)]
  rfl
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
private lemma rowPop_pairs5Rows : ∀ r : Row5, rowPop r = 2 → r ∈ pairs5Rows := by decide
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
private lemma spHerm_of_steps (pts : List Nat) (p_num q_den S T step n : Nat)
    (LH LG : List (List (List (Nat × Int))))
    (hstep : step > 0) (hn : n > 0)
    (hlen : (pairsList pts.length).length ≤ n * step)
    (hall : ∀ j < n, h1c pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ setOfPts pts → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p_num : ℝ) / (q_den : ℝ)) * Aval g ^ 2 := by
  have h0 := hall 0 hn
  simp only [h1c, spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0
  rcases h0 with ⟨⟨⟨⟨hv, hq⟩, hS⟩, hT⟩, _⟩
  refine spHerm_of_allRows pts p_num q_den S T LH LG hv hq hS hT (fun x hx => ?_) g hsupp
  let L := (pairsList pts.length).zipIdx
  rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
  have hkL : k < (pairsList pts.length).length := by simpa [L] using hk
  have hj : k / step < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hkL hlen)
  have hslice := hall (k / step) hj
  simp only [h1c, spHermCheckSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hslice
  have hcm := Nat.mul_comm (k / step) step
  have hdm := Nat.div_add_mod k step
  have hmod := Nat.mod_lt k hstep
  have hk' : k % step < ((L.drop (k / step * step)).take step).length := by
    simp only [List.length_take, List.length_drop, L, List.length_zipIdx]; omega
  have heq : ((L.drop (k / step * step)).take step)[k % step]'hk' = L[k]'hk := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  rw [← heq]; exact hslice.2 _ (List.getElem_mem hk')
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
  unfold gridOfSet rowOfSet; simp only [hmem]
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
  have hempty : gridEmpty = gridOfSet ∅ := by simp [gridEmpty, gridOfSet, rowOfSet, rowEmpty]
  unfold gridOfPts; rw [hempty, hfold pts ∅ hlt, Finset.empty_union]
private lemma setOfGrid_gridOfPts (pts : List Nat) (hlt : ∀ p ∈ pts, p < 25) :
    setOfGrid (gridOfPts pts) = setOfPts pts := by
  rw [gridOfPts_eq pts hlt, setOfGrid_gridOfSet]
private lemma rowAffSub_spec (a b c d tx ty x : Nat) (r : Row5) (T : Grid5)
    (h : rowAffSub a b c d tx ty r x T = true) (iy : Nat) (hiy : iy < 5)
    (hg : rowGet r iy = true) :
    gridGet T ((a * x + b * iy + tx) % 5) ((c * x + d * iy + ty) % 5) = true := by
  unfold rowAffSub at h; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  interval_cases iy <;> simp only [rowGet] at hg
  · simpa [Nat.mul_zero, Nat.add_zero] using h.1.1.1.1.resolve_left (by simp [hg])
  · simpa [Nat.mul_one] using h.1.1.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.1.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.1.2.resolve_left (by simp [hg])
  · simpa [Nat.mul_comm] using h.2.resolve_left (by simp [hg])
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
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, pair_eta, decide_eq_true_eq]; exact hx
  have hcheck : ∀ (G : Grid5) (ix iy : Nat), ix < 5 → iy < 5 →
      gridAffSubset a b c d tx ty G T = true →
      gridGet G ix iy = true →
      gridGet T ((a * ix + b * iy + tx) % 5) ((c * ix + d * iy + ty) % 5) = true := by
    intro G ix iy hix hiy hab hget
    unfold gridAffSubset at hab; simp only [Bool.and_eq_true] at hab
    interval_cases ix <;> simp only [gridGet] at hget
    · exact rowAffSub_spec a b c d tx ty 0 G.1 T hab.1.1.1.1 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 1 G.2.1 T hab.1.1.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 2 G.2.2.1 T hab.1.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 3 G.2.2.2.1 T hab.1.2 iy hiy hget
    · exact rowAffSub_spec a b c d tx ty 4 G.2.2.2.2 T hab.2 iy hiy hget
  exact hcheck (gridOfSet E) (x 0).val (x 1).val (ZMod.val_lt (x 0)) (ZMod.val_lt (x 1)) h hx_mem
private lemma l1_bound_core (G : Grid5) (pts : List Nat) (p_num q_den S T step n p1000 : Nat)
    (LH LG : L1M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) ∧ step > 0 ∧ n > 0 ∧ q_den > 0 ∧
      (pairsList pts.length).length ≤ n * step ∧ p1000 * q_den ≤ p_num * 1000)
    (hall : ∀ j < n, h1c pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p1000 : ℝ) / 1000) * Aval g ^ 2 := by
  rcases hmeta with ⟨hlt, hstep, hn, hq, hlen, hmul⟩
  have hset : setOfGrid G = setOfPts pts := by rw [hgrid]; exact setOfGrid_gridOfPts pts hlt
  have hb := spHerm_of_steps pts p_num q_den S T step n LH LG hstep hn hlen hall g (fun x hx => hg x (by rwa [hset]))
  have hq_pos : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq
  have hrat : ((p1000 : ℝ) / 1000) ≤ ((p_num : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hmul
  have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; nlinarith
private lemma l1_bound_1 (G : Grid5) (pts : List Nat) (p_num q_den S T step p1000 : Nat)
    (LH LG : L1M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) ∧ step > 0 ∧ q_den > 0 ∧
      (pairsList pts.length).length ≤ 1 * step ∧ p1000 * q_den ≤ p_num * 1000)
    (h0 : h1c pts p_num q_den S T LH LG 0 step = true)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p1000 : ℝ) / 1000) * Aval g ^ 2 :=
  l1_bound_core G pts p_num q_den S T step 1 p1000 LH LG hgrid
    ⟨hmeta.1, hmeta.2.1, by decide, hmeta.2.2.1, hmeta.2.2.2.1, hmeta.2.2.2.2⟩
    (fun j hj => match j with | 0 => by simpa only [Nat.zero_mul] using h0 | _ + 1 => by omega) g hg
private lemma l1_bound_of_idx (tid : Nat) (htid : tid < 12)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l1Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l1Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l1Grids.getD tid (0, 0)).1 = gridOfPts (l1Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l1Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l1_bound_core _ aP0 9 250 32 8 6 6 36 aH0 aG0 hgrid (by decide) (fun j hj => match j with | 0 => ok1_0_0 | 1 => ok1_0_6 | 2 => ok1_0_12 | 3 => ok1_0_18 | 4 => ok1_0_24 | 5 => ok1_0_30 | _ + 6 => by omega) g hg
  | 1 => exact l1_bound_1 _ aP1 61 1000 16 8 21 61 aH1 aG1 hgrid (by decide) ok1_1_0 g hg
  | 2 => exact l1_bound_1 _ aP2 61 1000 16 8 21 61 aH2 aG2 hgrid (by decide) ok1_2_0 g hg
  | 3 => exact l1_bound_1 _ aP3 59 1000 16 16 21 59 aH3 aG3 hgrid (by decide) ok1_3_0 g hg
  | 4 => exact l1_bound_core _ aP4 3 50 64 8 7 4 60 aH4 aG4 hgrid (by decide) (fun j hj => match j with | 0 => ok1_4_0 | 1 => ok1_4_7 | 2 => ok1_4_14 | 3 => ok1_4_21 | _ + 4 => by omega) g hg
  | 5 => exact l1_bound_1 _ aP5 61 1000 16 8 15 61 aH5 aG5 hgrid (by decide) ok1_5_0 g hg
  | 6 => exact l1_bound_core _ aP6 61 1000 32 8 7 4 61 aH6 aG6 hgrid (by decide) (fun j hj => match j with | 0 => ok1_6_0 | 1 => ok1_6_7 | 2 => ok1_6_14 | 3 => ok1_6_21 | _ + 4 => by omega) g hg
  | 7 => exact l1_bound_1 _ aP7 31 125 16 8 10 248 aH7 aG7 hgrid (by decide) ok1_7_0 g hg
  | 8 => exact l1_bound_1 _ aP8 22 125 16 16 15 176 aH8 aG8 hgrid (by decide) ok1_8_0 g hg
  | 9 => exact l1_bound_core _ aP9 3 50 64 8 7 4 60 aH9 aG9 hgrid (by decide) (fun j hj => match j with | 0 => ok1_9_0 | 1 => ok1_9_7 | 2 => ok1_9_14 | 3 => ok1_9_21 | _ + 4 => by omega) g hg
  | 10 => exact l1_bound_1 _ aP10 31 125 16 8 15 248 aH10 aG10 hgrid (by decide) ok1_10_0 g hg
  | 11 => exact l1_bound_core _ aP11 3 50 32 32 7 4 60 aH11 aG11 hgrid (by decide) (fun j hj => match j with | 0 => ok1_11_0 | 1 => ok1_11_7 | 2 => ok1_11_14 | 3 => ok1_11_21 | _ + 4 => by omega) g hg
  | n + 12 => omega
private lemma l2_bound_core (G : Grid5) (pts : List Nat) (p_num q_den S T step n p1000 : Nat)
    (LH LG : L2M) (hgrid : G = gridOfPts pts)
    (hmeta : (∀ p ∈ pts, p < 25) ∧ step > 0 ∧ q_den > 0 ∧
      (pairsList pts.length).length ≤ n * step ∧ p1000 * q_den ≤ p_num * 1000)
    (hsort : (sp4Sorted LH && sp4Sorted LG) = true)
    (hall : ∀ j < n, h2cSlice pts p_num q_den S T LH LG (j * step) step = true)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid G → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p1000 : ℝ) / 1000) * Aval g ^ 2 := by
  rcases hmeta with ⟨hlt, hstep, hq, hlen, hmul⟩
  have hset : setOfGrid G = setOfPts pts := by rw [hgrid]; exact setOfGrid_gridOfPts pts hlt
  have hallIJ : ∀ p0 < pts.length, ∀ p1, p0 ≤ p1 → p1 < pts.length →
      h2c pts p_num q_den S T LH LG p0 p1 = true := by
    intro p0 hp0 p1 h01 hp1
    have hmem : (p0, p1) ∈ pairsList pts.length := (mem_pairsList_iff pts.length (p0, p1)).mpr ⟨h01, hp1⟩
    rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
    have hj : k / step < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hk hlen)
    have hslice := hall (k / step) hj
    unfold h2cSlice at hslice; rw [List.all_eq_true] at hslice
    have hcm := Nat.mul_comm (k / step) step
    have hdm := Nat.div_add_mod k step
    have hmod := Nat.mod_lt k hstep
    have hk' : k % step < (((pairsList pts.length).drop (k / step * step)).take step).length := by
      simp only [List.length_take, List.length_drop]; omega
    have heq : (((pairsList pts.length).drop (k / step * step)).take step)[k % step]'hk' = (p0, p1) := by
      rw [List.getElem_take, List.getElem_drop, ← hget]; congr 1; omega
    have hres := hslice _ (List.getElem_mem hk')
    rwa [heq] at hres
  have hb := spHerm2_of_allIJ pts p_num q_den S T LH LG hsort hallIJ g (fun x hx => hg x (by rwa [hset]))
  have hq_pos : (0 : ℝ) < (q_den : ℝ) := by exact_mod_cast hq
  have hrat : ((p1000 : ℝ) / 1000) ≤ ((p_num : ℝ) / (q_den : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hq_pos]; exact_mod_cast hmul
  have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; nlinarith
private lemma l2_bound_of_idx (tid : Nat) (htid : tid < 7)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l2Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l2Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l2Grids.getD tid (0, 0)).1 = gridOfPts (l2Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l2Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l2_bound_core _ bP0 7 40 16 8 5 3 175 bH0 bG0 hgrid (by decide) ok2s_0 (fun j hj => match j with | 0 => ok2_0_0 | 1 => ok2_0_1 | 2 => ok2_0_2 | _ + 3 => by omega) g hg
  | 1 => exact l2_bound_core _ bP1 173 1000 16 8 3 7 173 bH1 bG1 hgrid (by decide) ok2s_1 (fun j hj => match j with | 0 => ok2_1_0 | 1 => ok2_1_1 | 2 => ok2_1_2 | 3 => ok2_1_3 | 4 => ok2_1_4 | 5 => ok2_1_5 | 6 => ok2_1_6 | _ + 7 => by omega) g hg
  | 2 => exact l2_bound_core _ bP2 22 125 16 8 5 3 176 bH2 bG2 hgrid (by decide) ok2s_2 (fun j hj => match j with | 0 => ok2_2_0 | 1 => ok2_2_1 | 2 => ok2_2_2 | _ + 3 => by omega) g hg
  | 3 => exact l2_bound_core _ bP3 22 125 16 8 5 3 176 bH3 bG3 hgrid (by decide) ok2s_3 (fun j hj => match j with | 0 => ok2_3_0 | 1 => ok2_3_1 | 2 => ok2_3_2 | _ + 3 => by omega) g hg
  | 4 => exact l2_bound_core _ bP4 7 40 16 16 5 3 175 bH4 bG4 hgrid (by decide) ok2s_4 (fun j hj => match j with | 0 => ok2_4_0 | 1 => ok2_4_1 | 2 => ok2_4_2 | _ + 3 => by omega) g hg
  | 5 => exact l2_bound_core _ bP5 79 500 16 8 3 7 158 bH5 bG5 hgrid (by decide) ok2s_5 (fun j hj => match j with | 0 => ok2_5_0 | 1 => ok2_5_1 | 2 => ok2_5_2 | 3 => ok2_5_3 | 4 => ok2_5_4 | 5 => ok2_5_5 | 6 => ok2_5_6 | _ + 7 => by omega) g hg
  | 6 => exact l2_bound_core _ bP6 3 50 64 8 3 10 60 bH6 bG6 hgrid (by decide) ok2s_6 (fun j hj => match j with | 0 => ok2_6_0 | 1 => ok2_6_1 | 2 => ok2_6_2 | 3 => ok2_6_3 | 4 => ok2_6_4 | 5 => ok2_6_5 | 6 => ok2_6_6 | 7 => ok2_6_7 | 8 => ok2_6_8 | 9 => ok2_6_9 | _ + 10 => by omega) g hg
  | n + 7 => omega
private lemma elemP1000_spec (E : Finset F2) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((elemP1000 (gridOfSet E) : ℝ) / 1000) * Aval g ^ 2 := by
  unfold elemP1000; rw [gridPop_ofSet]
  by_cases h0 : E.card = 0
  · rw [h0]; have hA0 : Aval g = 0 := by
      unfold Aval; refine Finset.sum_eq_zero fun x _ => ?_
      have hx : x ∉ E := by intro hm; have := Finset.card_pos.mpr ⟨x, hm⟩; omega
      simp [hsupp x hx]
    rw [hA0]; have := extraG_nonneg g; have : 0 ≤ Bval g := Finset.sum_nonneg fun _ _ => sq_nonneg _; linarith
  · have hb := extraG_triv E (by omega) g hsupp
    have hdiv_nat : (250 / E.card) * E.card ≤ 250 := Nat.div_mul_le_self 250 E.card
    have hdiv_r : ((250 / E.card : Nat) : ℝ) * (E.card : ℝ) ≤ 250 := by exact_mod_cast hdiv_nat
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast (show 0 < E.card by omega)
    have hrat : ((250 / E.card : Nat) : ℝ) / 1000 ≤ 1 / (4 * (E.card : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _
    nlinarith
private lemma setOfGrid_grid52 : setOfGrid grid52 = setOfPts [0, 1, 2, 3, 4, 5, 6] := by
  rw [show grid52 = gridOfPts [0, 1, 2, 3, 4, 5, 6] from rfl]
  exact setOfGrid_gridOfPts [0, 1, 2, 3, 4, 5, 6] (by decide)
private lemma checkShiftP1000_spec (E : Finset F2) (w p : Nat)
    (h : checkShiftP1000 (gridOfSet E) w = some p)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((p : ℝ) / 1000) * Aval g ^ 2 := by
  unfold checkShiftP1000 at h
  by_cases hw0 : w = 0
  · subst hw0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [← h]; exact elemP1000_spec E g hg
  · have hbf : (w == 0) = false := beq_false_of_ne hw0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht1 : w % 4 = 1
    · have h1 : (w % 4 == 1) = true := by simp [ht1]
      rw [if_pos h1] at h
      split_ifs at h with hok
      · injection h with hp; rw [← hp]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        have hdet := detNat_ne_zero _ _ _ _ hok.1
        have hsub := gridAffSubset_spec _ _ _ _ _ _ E grid52 hok.2
        refine extraG_of_affImage_subset _ _ _ _ _ _ hdet E (setOfGrid grid52) hsub (50 / 1000) ?_ g hg
        intro f hf
        exact extraG_5plus2_set f fun x hx => hf x (by rwa [setOfGrid_grid52])
    · have h1f : (w % 4 == 1) = false := beq_false_of_ne ht1
      rw [if_neg (by rw [h1f]; decide)] at h
      by_cases ht2 : w % 4 = 2
      · have h2 : (w % 4 == 2) = true := by simp [ht2]
        rw [if_pos h2] at h
        split_ifs at h with hok hsub_g
        · injection h with hp; rw [← hp]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
          have hdet := detNat_ne_zero _ _ _ _ hok.1
          have hsub := gridAffSubset_spec _ _ _ _ _ _ E (gridOfMask (l1Grids.getD (w / 4 % 128) (0, 0)).1) hsub_g
          exact extraG_of_affImage_subset _ _ _ _ _ _ hdet E _ hsub _ (l1_bound_of_idx (w / 4 % 128) hok.2) g hg
      · have h2f : (w % 4 == 2) = false := beq_false_of_ne ht2
        rw [if_neg (by rw [h2f]; decide)] at h
        split_ifs at h with hok hsub_g
        · injection h with hp; rw [← hp]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
          have hdet := detNat_ne_zero _ _ _ _ hok.1
          have hsub := gridAffSubset_spec _ _ _ _ _ _ E (gridOfMask (l2Grids.getD (w / 4 % 128) (0, 0)).1) hsub_g
          exact extraG_of_affImage_subset _ _ _ _ _ _ hdet E _ hsub _ (l2_bound_of_idx (w / 4 % 128) hok.2) g hg
private lemma p1000Weight_spec (p : Nat) :
    0 < p1000Weight p ∧
    (1 / ((p1000Weight p : ℝ) / 10000000) - 2 : ℝ) ≤ (p : ℝ) / 1000 := by
  unfold p1000Weight
  refine ⟨Nat.succ_pos _, ?_⟩
  have hpos : (0 : ℝ) < ((10000000000 / (2000 + p) + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos (10000000000 / (2000 + p))
  have hmul_nat : 10000000000 ≤ (10000000000 / (2000 + p) + 1) * (2000 + p) := by
    have hdiv := Nat.div_add_mod 10000000000 (2000 + p)
    have hmod := Nat.mod_lt 10000000000 (show 0 < 2000 + p by omega)
    nlinarith
  have hmul_r : (10000000000 : ℝ) ≤ ((10000000000 / (2000 + p) + 1 : Nat) : ℝ) * (2000 + (p : ℝ)) := by
    exact_mod_cast hmul_nat
  rw [show (1 / (((10000000000 / (2000 + p) + 1 : Nat) : ℝ) / 10000000) - 2 : ℝ) =
      (10000000 - 2 * ((10000000000 / (2000 + p) + 1 : Nat) : ℝ)) / ((10000000000 / (2000 + p) + 1 : Nat) : ℝ) by field_simp]
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith
private lemma allGe12_spec (ps bs : List Nat) (h : allGe12 ps bs = true) :
    ∀ k < ps.length, getDNat bs k ≤ getDNat ps k := by
  induction ps generalizing bs with
  | nil => intro k hk; simp at hk
  | cons p ps ih =>
    cases bs with
    | nil => simp [allGe12] at h
    | cons b bs =>
      simp only [allGe12, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k hk; cases k with
      | zero => exact h.1
      | succ k => exact ih bs h.2 k (by simp at hk; omega)
private lemma q25_sound_of_idx (qid : Nat) (hqid : qid < 2) (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts (q25Meta.getD qid ([], [])).1)
    (hsh : ∀ k < 12,
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat (q25Meta.getD qid ([], [])).2 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  match qid with
  | 0 =>
    have hlt : ∀ p ∈ qP0, p < 25 := by decide
    have hGq : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts qP0 := hG
    have hsupp : ∀ x : F2, x ∉ setOfPts qP0 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hGq, setOfGrid_gridOfPts qP0 hlt] at hm; exact hx hm
    exact q25_sound qP0 qB0 qTh0 qTk0 qU0 16 64 qL0 okq_0 ψ hψ hsupp hsh
  | 1 =>
    have hlt : ∀ p ∈ qP1, p < 25 := by decide
    have hGq : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts qP1 := hG
    have hsupp : ∀ x : F2, x ∉ setOfPts qP1 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hGq, setOfGrid_gridOfPts qP1 hlt] at hm; exact hx hm
    exact q25_sound qP1 qB1 qTh1 qTk1 qU1 16 64 qL1 okq_1 ψ hψ hsupp hsh
  | n + 2 => omega
private lemma s91_sound_of_idx (sid : Nat) (hsid : sid < 2) (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts (s91Meta.getD sid ([], [])).1)
    (hsh : ∀ k < 12,
      extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
        (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
      ((getDNat (s91Meta.getD sid ([], [])).2 k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  match sid with
  | 0 =>
    have hlt : ∀ p ∈ sP0, p < 25 := by decide
    have hGs : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts sP0 := hG
    have hsupp : ∀ x : F2, x ∉ setOfPts sP0 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hGs, setOfGrid_gridOfPts sP0 hlt] at hm; exact hx hm
    exact sos91_sound sP0 sB0 3964 512 sL0 (fun a ha => match a with | 0 => oks_0_0 | 1 => oks_0_1 | 2 => oks_0_2 | 3 => oks_0_3 | 4 => oks_0_4 | 5 => oks_0_5 | 6 => oks_0_6 | 7 => oks_0_7 | 8 => oks_0_8 | 9 => oks_0_9 | 10 => oks_0_10 | 11 => oks_0_11 | 12 => oks_0_12 | _ + 13 => by omega) ψ hψ hsupp hsh
  | 1 =>
    have hlt : ∀ p ∈ sP1, p < 25 := by decide
    have hGs : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = gridOfPts sP1 := hG
    have hsupp : ∀ x : F2, x ∉ setOfPts sP1 → ψ x = 0 := by
      intro x hx; by_contra hne
      have hm : x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0) := by simp [hne]
      rw [← setOfGrid_gridOfSet (Finset.univ.filter fun z : F2 => ψ z ≠ 0), hGs, setOfGrid_gridOfPts sP1 hlt] at hm; exact hx hm
    exact sos91_sound sP1 sB1 120 256 sL1 (fun a ha => match a with | 0 => oks_1_0 | 1 => oks_1_1 | 2 => oks_1_2 | 3 => oks_1_3 | 4 => oks_1_4 | 5 => oks_1_5 | 6 => oks_1_6 | 7 => oks_1_7 | 8 => oks_1_8 | 9 => oks_1_9 | 10 => oks_1_10 | 11 => oks_1_11 | 12 => oks_1_12 | _ + 13 => by omega) ψ hψ hsupp hsh
  | n + 2 => omega
private lemma ok_orbs_all (oid : Nat) (hoid : oid < 4) :
    ∃ tag ws, checkOrb (getOrbGrid oid) tag ws = true := by
  have hblk : checkOrbBlock (oid / 16) = true := by
    have hk : oid / 16 < 1 := by omega
    interval_cases (oid / 16)
    · exact ok_orbs_0
  unfold checkOrbBlock at hblk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk
  rcases hblk with ⟨hlen, hall⟩
  have hmem_len : oid % 16 < (orbGrids.getD (oid / 16) []).length := by
    have hlt_all : ∀ k < 1, (orbGrids.getD k []).length = if k < 0 then 16 else 4 := by decide
    have hk := hlt_all (oid / 16) (by omega)
    rw [hk]; split_ifs <;> omega
  let gs := orbGrids.getD (oid / 16) []
  let wss := orbWits.getD (oid / 16) []
  have hmem_w : oid % 16 < wss.length := by dsimp only [wss]; rw [← hlen]; exact hmem_len
  have hlt_z : oid % 16 < (gs.zip wss).length := by
    rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hmem_len, hmem_w⟩
  have hpair := hall (gs.zip wss)[oid % 16] (List.getElem_mem hlt_z)
  have hget_g : getOrbGrid oid = gridOfMask (gs[oid % 16]'hmem_len) := by
    unfold getOrbGrid; dsimp only [gs]; rw [List.getD_eq_getElem _ _ hmem_len]
  have hzip_eq : (gs.zip wss)[oid % 16]'hlt_z = (gs[oid % 16]'hmem_len, wss[oid % 16]'hmem_w) :=
    List.getElem_zip
  rw [hzip_eq] at hpair; dsimp only at hpair; rw [← hget_g] at hpair
  exact ⟨(wss[oid % 16]'hmem_w).1, (wss[oid % 16]'hmem_w).2, hpair⟩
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
private lemma sum_HposF2_nat (g : F2 → Nat) :
    ∑ u ∈ HposF2, g u =
      g (pair 0 1) + g (pair 0 2) + g (pair 1 0) + g (pair 1 1) +
      g (pair 1 2) + g (pair 1 3) + g (pair 1 4) + g (pair 2 0) +
      g (pair 2 1) + g (pair 2 2) + g (pair 2 3) + g (pair 2 4) := by
  have hnd : (halfShiftsNat.map f2OfNat).Nodup := by decide
  unfold HposF2; rw [List.sum_toFinset _ hnd]; unfold halfShiftsNat
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show f2OfNat 1 = pair 0 1 by decide, show f2OfNat 2 = pair 0 2 by decide,
    show f2OfNat 5 = pair 1 0 by decide, show f2OfNat 6 = pair 1 1 by decide,
    show f2OfNat 7 = pair 1 2 by decide, show f2OfNat 8 = pair 1 3 by decide,
    show f2OfNat 9 = pair 1 4 by decide, show f2OfNat 10 = pair 2 0 by decide,
    show f2OfNat 11 = pair 2 1 by decide, show f2OfNat 12 = pair 2 2 by decide,
    show f2OfNat 13 = pair 2 3 by decide, show f2OfNat 14 = pair 2 4 by decide]; omega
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
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h), sum_HposF2_nat, sum_HposF2_nat]; omega
private lemma extraG_Bval_gShift_neg_pair (ψ : F2 → ℂ) (u : F2) :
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
    unfold extraG; exact Finset.sum_congr rfl fun h _ => by rw [hac_eq h, norm_star]
  · unfold Bval gShift
    refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
    change (‖star (ψ (x + -u)) * ψ x‖ ^ 2) ^ 2 = (‖star (ψ (x + -u + u)) * ψ (x + -u)‖ ^ 2) ^ 2
    rw [neg_add_cancel_right, norm_mul, norm_mul, norm_star, norm_star]; ring
private lemma halfShiftIdx_spec : ∀ u : F2, u ≠ 0 →
    halfShiftIdx u < 12 ∧
    (u = f2OfNat (getDNat halfShiftsNat (halfShiftIdx u)) ∨
     u = -f2OfNat (getDNat halfShiftsNat (halfShiftIdx u))) := by decide
private lemma halfShifts2_spec : ∀ k : Fin 12,
    (halfShifts2.getD k.val (0, 0)).1 < 5 ∧ (halfShifts2.getD k.val (0, 0)).2 < 5 ∧
    f2OfNat (getDNat halfShiftsNat k.val) =
      pair ((halfShifts2.getD k.val (0, 0)).1 : ZMod 5) ((halfShifts2.getD k.val (0, 0)).2 : ZMod 5) := by decide
private lemma checkOrbP1000s_spec (G : Grid5) : ∀ (hs : List (Nat × Nat)) (ws ps : List Nat),
    checkOrbP1000s G hs ws = some ps →
    ps.length = hs.length ∧ ∀ k < hs.length, ∃ w,
      checkShiftP1000 (gridShiftAnd G (hs.getD k (0, 0)).1 (hs.getD k (0, 0)).2) w = some (getDNat ps k)
  | [], [], ps, h => by simp [checkOrbP1000s] at h; subst h; exact ⟨rfl, fun k hk => by simp at hk⟩
  | [], _ :: _, _, h => by simp [checkOrbP1000s] at h
  | _ :: _, [], _, h => by simp [checkOrbP1000s] at h
  | (dx, dy) :: hs, w :: ws, ps, h => by
    simp only [checkOrbP1000s] at h
    cases h1 : checkShiftP1000 (gridShiftAnd G dx dy) w with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      cases h2 : checkOrbP1000s G hs ws with
      | none => rw [h2] at h; cases h
      | some rest =>
        rw [h2] at h; injection h with hps; subst hps
        rcases checkOrbP1000s_spec G hs ws rest h2 with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => exact ⟨w, h1⟩
        | succ k => exact hall k (by simp at hk; omega)
private lemma sum_erase0_eq_two_sumHarmW (ps : List Nat) (h12 : ps.length = 12) :
    ∑ u ∈ Finset.univ.erase (0 : F2), p1000Weight (getDNat ps (halfShiftIdx u)) = 2 * sumHarmW ps := by
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5,
    _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | ⟨p10, _ | ⟨p11, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h12; done)
  rw [sum_erase0_f2_nat]
  rcases halfShiftIdx_vals with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩,
    ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩, ⟨a9, b9⟩, ⟨a10, b10⟩, ⟨a11, b11⟩⟩
  rw [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11]
  simp only [getDNat, sumHarmW]; omega
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 4)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hG : gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = getOrbGrid oid) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rcases ok_orbs_all oid hoid with ⟨tag, ws, hchk⟩
  unfold checkOrb at hchk
  rcases (Bool.and_eq_true _ _).mp hchk with ⟨hpop13', hrest⟩
  have hpop13 : gridPop (getOrbGrid oid) = 13 := beq_iff_eq.mp hpop13'
  have hS13 : S.card = 13 := by rw [← gridPop_ofSet, hG]; exact hpop13
  cases hres : checkOrbP1000s (getOrbGrid oid) halfShifts2 ws with
  | none => rw [hres] at hrest; simp at hrest
  | some ps =>
    rw [hres] at hrest; dsimp only at hrest
    rcases checkOrbP1000s_spec (getOrbGrid oid) halfShifts2 ws ps hres with ⟨hps12, hall_w⟩
    have hshift_p : ∀ k < 12,
        extraG (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) +
          (1 / 4 : ℝ) * Bval (gShift ψ (f2OfNat (getDNat halfShiftsNat k))) ≥
        ((getDNat ps k : ℝ) / 1000) * autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := by
      intro k hk
      rcases hall_w k hk with ⟨w, hcw⟩
      rcases halfShifts2_spec ⟨k, hk⟩ with ⟨hdx, hdy, hu⟩
      rw [← hG, gridShiftAnd_ofSet S _ _ hdx hdy, ← hu] at hcw
      have hsupp : ∀ x : F2, x ∉ shiftSet S (f2OfNat (getDNat halfShiftsNat k)) →
          gShift ψ (f2OfNat (getDNat halfShiftsNat k)) x = 0 := by
        intro x hx; unfold gShift
        simp only [shiftSet, S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
        by_cases hx0 : ψ x = 0
        · simp [hx0]
        · have hx1 : ψ (x + f2OfNat (getDNat halfShiftsNat k)) = 0 := by by_contra hne; exact hx hx0 hne
          simp [hx1]
      have h1 := checkShiftP1000_spec (shiftSet S _) w _ hcw (gShift ψ _) hsupp
      rwa [Aval_gShift] at h1
    by_cases hm0 : tag % 4 = 0
    · have h0' : (tag % 4 == 0) = true := by simp [hm0]
      rw [if_pos h0', decide_eq_true_eq] at hrest
      let wNat : F2 → Nat := fun u => p1000Weight (getDNat ps (halfShiftIdx u))
      let wR : F2 → ℝ := fun u => (wNat u : ℝ) / 10000000
      refine purity_ge_harmonic_13 ψ hψ (le_of_eq hS13) wR ?_ ?_ ?_
      · intro u _
        have hpos : (0 : ℝ) < (wNat u : ℝ) := by exact_mod_cast (p1000Weight_spec _).1
        exact div_pos hpos (by norm_num)
      · intro u hu
        rcases halfShiftIdx_spec u (Finset.mem_erase.mp hu).1 with ⟨hk, hueq | hueq⟩
        · have hb := hshift_p (halfShiftIdx u) hk
          rw [← hueq] at hb
          have hr := (p1000Weight_spec (getDNat ps (halfShiftIdx u))).2
          have hA2 : 0 ≤ autocorr ψ u ^ 2 := sq_nonneg _
          dsimp only [wR, wNat]; nlinarith
        · have hb := hshift_p (halfShiftIdx u) hk
          have hneg := extraG_Bval_gShift_neg_pair ψ (f2OfNat (getDNat halfShiftsNat (halfShiftIdx u)))
          rw [← hneg.1, ← hneg.2, ← autocorr_neg, ← hueq] at hb
          have hr := (p1000Weight_spec (getDNat ps (halfShiftIdx u))).2
          have hA2 : 0 ≤ autocorr ψ u ^ 2 := sq_nonneg _
          dsimp only [wR, wNat]; nlinarith
      · have hle_nat : ∑ u ∈ Finset.univ.erase (0 : F2), wNat u ≤ 114551020 := by
          dsimp only [wNat]; rw [sum_erase0_eq_two_sumHarmW ps hps12]; omega
        have hle_r : ((∑ u ∈ Finset.univ.erase (0 : F2), wNat u : Nat) : ℝ) ≤ (114551020 : ℝ) := by exact_mod_cast hle_nat
        dsimp only [wR]; rw [← Finset.sum_div]; push_cast at hle_r
        exact div_le_div_of_nonneg_right hle_r (by norm_num)
    · have hm0' : ¬((tag % 4 == 0) = true) := by simp [hm0]
      by_cases hm1 : tag % 4 = 1
      · have h1' : (tag % 4 == 1) = true := by simp [hm1]
        rw [if_neg hm0', if_pos h1'] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        rcases hrest with ⟨hqid, hGeq, hge⟩
        refine q25_sound_of_idx (tag / 4) hqid ψ hψ (hG.trans hGeq) (fun k hk => ?_)
        have hgk := allGe12_spec ps (q25Meta.getD (tag / 4) ([], [])).2 hge k (hps12 ▸ hk)
        have hbk := hshift_p k hk
        have hle : ((getDNat (q25Meta.getD (tag / 4) ([], [])).2 k : ℝ) / 1000) ≤ ((getDNat ps k : ℝ) / 1000) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hgk) (by norm_num)
        have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
        nlinarith
      by_cases hm2 : tag % 4 = 2
      · have h1' : (tag % 4 == 1) = false := by simp [hm1]
        have h2' : (tag % 4 == 2) = true := by simp [hm2]
        rw [if_neg hm0', if_neg (by rw [h1']; decide), if_pos h2'] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
        rcases hrest with ⟨hsid, hGeq, hge⟩
        refine s91_sound_of_idx (tag / 4) hsid ψ hψ (hG.trans hGeq) (fun k hk => ?_)
        have hgk := allGe12_spec ps (s91Meta.getD (tag / 4) ([], [])).2 hge k (hps12 ▸ hk)
        have hbk := hshift_p k hk
        have hle : ((getDNat (s91Meta.getD (tag / 4) ([], [])).2 k : ℝ) / 1000) ≤ ((getDNat ps k : ℝ) / 1000) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hgk) (by norm_num)
        have hA2 : 0 ≤ autocorr ψ (f2OfNat (getDNat halfShiftsNat k)) ^ 2 := sq_nonneg _
        nlinarith
      · exfalso
        have h1f : (tag % 4 == 1) = false := beq_false_of_ne hm1
        have h2f : (tag % 4 == 2) = false := beq_false_of_ne hm2
        rw [if_neg hm0', if_neg (by rw [h1f]; decide), if_neg (by rw [h2f]; decide)] at hrest
        cases hrest
private lemma gridFullDiff_ofSet (ψ : F2 → ℂ)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) :
    gridFullDiff (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true := by
  have h := filter_nonempty_of_hDiff ψ hDiff
  unfold gridFullDiff; simp only [Bool.and_eq_true]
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
      rw [ha] at h; intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨ws, wmid, ha⟩
      · exact ih wmid h x hm
private lemma purity_of_affImage_13 (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hgoal : ∀ φ : F2 → ℂ, IsNormalized φ →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
        affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) →
      (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13 →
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
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' tx' ty' hdet'
  have hφ_pur : purity φ = purity ψ := purity_comp_aff ψ a' b' c' d' tx' ty' hdet'
  have hφ_supp : (Finset.univ.filter fun x : F2 => φ x ≠ 0) =
      affImage a b c d tx ty (Finset.univ.filter fun x : F2 => ψ x ≠ 0) := by
    ext y; simp only [φ, affImage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; change ψ (e.symm (e x)) ≠ 0; rw [e.symm_apply_apply]; exact hx
  have hφ_13 : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13 := by
    rw [hφ_supp, card_affImage a b c d tx ty hdet, h13]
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
  exact hgoal φ hφ_norm hφ_supp hφ_13 hφ_diff hφ_no2
private lemma purity_of_stepGridH_body (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (w : Nat) (hdet_nat : detNat (w / 256 % 5) (w / 256 / 5 % 5) (w / 256 / 5 / 5 % 5) (w / 256 / 5 / 5 / 5 % 5) ≠ 0)
    (hoid : w % 256 < 4)
    (hsub_g : gridAffSubset (w / 256 % 5) (w / 256 / 5 % 5) (w / 256 / 5 / 5 % 5) (w / 256 / 5 / 5 / 5 % 5)
      (w / 256 / 5 / 5 / 5 / 5 % 5) (w / 256 / 5 / 5 / 5 / 5 / 5)
      (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) (getOrbGrid (w % 256)) = true) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  let aN := w / 256 % 5; let bN := w / 256 / 5 % 5
  let cN := w / 256 / 5 / 5 % 5; let dN := w / 256 / 5 / 5 / 5 % 5
  let txN := w / 256 / 5 / 5 / 5 / 5 % 5; let tyN := w / 256 / 5 / 5 / 5 / 5 / 5
  have hdet : (aN : ZMod 5) * (dN : ZMod 5) - (bN : ZMod 5) * (cN : ZMod 5) ≠ 0 :=
    detNat_ne_zero aN bN cN dN hdet_nat
  have hsub := gridAffSubset_spec aN bN cN dN txN tyN S (getOrbGrid (w % 256)) hsub_g
  rcases ok_orbs_all (w % 256) hoid with ⟨tag', ws', hchk⟩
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
    (txN : ZMod 5) (tyN : ZMod 5) hdet h13 hDiff hNo2 ?_
  intro φ hφ hSφ _ _ _
  have hGφ : gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0) = getOrbGrid (w % 256) := by
    rw [hSφ, show (Finset.univ.filter fun x : F2 => ψ x ≠ 0) = S from rfl, hEq, gridOfSet_setOfGrid]
  exact purity_of_orb_idx (w % 256) hoid φ hφ hGφ
private lemma hNo2_conv (ψ : F2 → ℂ)
    (hNo2 : ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) :
    ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card := by
  intro la lb hab
  have heq : (Finset.univ.filter fun r : ZMod 5 =>
      0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r) =
      (Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ la * x 0 + lb * x 1 = r) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lineCount, Finset.card_pos]
    constructor
    · rintro ⟨x, hx⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by simp [hx]⟩
  rw [heq]; exact hNo2 la lb hab
private lemma lineCount_filter_eq (ψ : F2 → ℂ) (a b r : ZMod 5) :
    lineCount (Finset.univ.filter fun x : F2 => ψ x ≠ 0) a b r =
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
  unfold lineCount; congr 1; ext x; simp [Finset.mem_filter]
private lemma rowPop_eq_5_iff (r : Row5) : rowPop r = 5 ↔ r = rowFull := by
  revert r; decide
private lemma rowPop_single5Rows : ∀ r : Row5, rowPop r = 1 → r ∈ single5Rows := by decide
private lemma row_of_card_4_miss (S : Finset F2) (i : ZMod 5) (h4 : lineCount S 1 0 i = 4) :
    ∃ m : ZMod 5, ∀ y : ZMod 5, pair i y ∈ S ↔ y ≠ m := by
  let Y := Finset.univ.filter fun y : ZMod 5 => pair i y ∈ S
  have hY4 : Y.card = 4 := by
    rw [lineCount_row] at h4; unfold rowPop rowOfSet at h4
    rw [sum_zmod5_ite (fun y : ZMod 5 => pair i y ∈ S)]; exact h4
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
private lemma has5Row_iff (c0 c1 c2 c3 c4 : Nat) :
    has5Row (c0, c1, c2, c3, c4) = true ↔ c0 = 5 ∨ c1 = 5 ∨ c2 = 5 ∨ c3 = 5 ∨ c4 = 5 := by
  simp [has5Row, Bool.or_eq_true, beq_iff_eq, or_assoc]
private lemma lineCount_affImage_general (S : Finset F2) (A B C D tx ty : ZMod 5)
    (hdet : A * D - B * C ≠ 0) (u v r : ZMod 5) :
    lineCount (affImage A B C D tx ty S) u v r =
      lineCount S (u * A + v * C) (u * B + v * D) (r - (u * tx + v * ty)) := by
  let e := affEquiv A B C D tx ty hdet
  unfold lineCount affImage
  refine Finset.card_bij (fun y _ => e.symm y) (fun y hy => ?_)
    (fun y1 _ y2 _ h => e.symm.injective h) (fun x hx => ⟨e x, ?_, e.symm_apply_apply x⟩)
  · simp only [Finset.mem_filter, Finset.mem_image] at hy ⊢
    rcases hy with ⟨⟨x, hx, rfl⟩, hline⟩
    have hinv : e.symm (affMap A B C D tx ty x) = x := e.symm_apply_apply x
    rw [hinv]; refine ⟨hx, ?_⟩
    change u * (A * x 0 + B * x 1 + tx) + v * (C * x 0 + D * x 1 + ty) = r at hline
    linear_combination hline
  · simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    change u * (A * x 0 + B * x 1 + tx) + v * (C * x 0 + D * x 1 + ty) = r
    linear_combination hx.2
private lemma gridHasNonRow5_ofSet_iff (S : Finset F2) :
    gridHasNonRow5 (gridOfSet S) = true ↔
      ∃ u v r : ZMod 5, v ≠ 0 ∧ lineCount S u v r = 5 := by
  have hall_r : ∀ t : ZMod 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
  have h1ne : (1 : ZMod 5) ≠ 0 := by decide
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have h3ne : (3 : ZMod 5) ≠ 0 := by decide
  have h4ne : (4 : ZMod 5) ≠ 0 := by decide
  unfold gridHasNonRow5
  rw [dirCounts_1_ofSet, dirCounts_2_ofSet, dirCounts_3_ofSet, dirCounts_4_ofSet, dirCounts_5_ofSet]
  simp only [Bool.or_eq_true, has5Row_iff]
  constructor
  · intro h
    rcases h with (((h1 | h2) | h3) | h4) | h5
    · rcases h1 with h | h | h | h | h <;> exact ⟨0, 1, _, h1ne, h⟩
    · rcases h2 with h | h | h | h | h <;> exact ⟨1, 1, _, h1ne, h⟩
    · rcases h3 with h | h | h | h | h <;> exact ⟨1, 3, _, h3ne, h⟩
    · rcases h4 with h | h | h | h | h <;> exact ⟨1, 2, _, h2ne, h⟩
    · rcases h5 with h | h | h | h | h <;> exact ⟨1, 4, _, h4ne, h⟩
  · rintro ⟨u, v, r, hv, hc⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rcases normalize_dir u v (Or.inr hv) with ⟨sc, hsc, hmem⟩
    have hc' : lineCount S (sc * u) (sc * v) (sc * r) = 5 := by
      rw [lineCount_scale S sc u v r hsc]; exact hc
    have hsv : sc * v ≠ 0 := mul_ne_zero hsc hv
    simp only [dirListF2, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h0 | h1 | h2 | h3 | h4 | h5
    · exact absurd (congrArg Prod.snd h0) hsv
    · rcases Prod.mk.inj h1 with ⟨hu', hv'⟩; rw [hu', hv'] at hc'
      rcases hall_r (sc * r) with ht | ht | ht | ht | ht <;> rw [ht] at hc' <;> simp only [hc', true_or, or_true]
    · rcases Prod.mk.inj h2 with ⟨hu', hv'⟩; rw [hu', hv'] at hc'
      rcases hall_r (sc * r) with ht | ht | ht | ht | ht <;> rw [ht] at hc' <;> simp only [hc', true_or, or_true]
    · rcases Prod.mk.inj h3 with ⟨hu', hv'⟩; rw [hu', hv'] at hc'
      rcases hall_r (sc * r) with ht | ht | ht | ht | ht <;> rw [ht] at hc' <;> simp only [hc', true_or, or_true]
    · rcases Prod.mk.inj h4 with ⟨hu', hv'⟩; rw [hu', hv'] at hc'
      rcases hall_r (sc * r) with ht | ht | ht | ht | ht <;> rw [ht] at hc' <;> simp only [hc', true_or, or_true]
    · rcases Prod.mk.inj h5 with ⟨hu', hv'⟩; rw [hu', hv'] at hc'
      rcases hall_r (sc * r) with ht | ht | ht | ht | ht <;> rw [ht] at hc' <;> simp only [hc', true_or, or_true]
private lemma purity_of_stepGridH (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hnr5 : gridHasNonRow5 (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) = true)
    (w1 w2 : List Nat)
    (hstep : stepGridH (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S) && gridHasNonRow5 (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true]; exact ⟨⟨gridNoTwoEmpty_ofSet S hNo2, gridFullDiff_ofSet ψ hDiff⟩, hnr5⟩
  unfold stepGridH at hstep; rw [if_pos hcond] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep; split_ifs at hstep with hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    exact purity_of_stepGridH_body ψ hψ h13 hDiff hNo2 w hok.1.1 hok.1.2 hok.2
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro ψ hψ h13 hDiff hNo2_raw ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_4, hc3, h5extra⟩
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rw [← lineCount_filter_eq] at hc0 hc1_4 hc3
  have hne' : ∀ r : ZMod 5, 1 ≤ lineCount S0 a b r := fun r => by rw [lineCount_filter_eq]; exact hne r
  rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
  let s : ZMod 5 := (r1 - r0)⁻¹
  have hs : s ≠ 0 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_ne_zero (sub_ne_zero.mpr hr10)
  have hdet1 : (s * a) * ld - (s * b) * lc ≠ 0 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hfac : (s * a) * ld - (s * b) * lc = s * (a * ld - b * lc) := by ring
    rw [hfac]; exact mul_ne_zero hs hdet0
  refine purity_of_affImage_13 ψ hψ (s * a) (s * b) lc ld (-s * r0) 0 hdet1 h13 hDiff hNo2 ?_
  intro ψ1 hψ1 hS1_eq h13_1 hDiff1 hNo2_1
  let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
  have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r0)) = lineCount S0 a b r := fun r => by
    dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 s hs hdet1 r
  have h1_c0 : lineCount S1 1 0 0 = 5 := by have := hrow_map r0; rw [sub_self, mul_zero] at this; exact this.trans hc0
  have hsr1 : s * (r1 - r0) = 1 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_mul_cancel₀ (sub_ne_zero.mpr hr10)
  have hsr3 : s * ((3 * r1 - 2 * r0) - r0) = 3 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h : (3 * r1 - 2 * r0) - r0 = 3 * (r1 - r0) := by ring
    rw [h, ← mul_assoc, mul_comm s 3, mul_assoc, hsr1, mul_one]
  have h1_c1 : lineCount S1 1 0 1 = 4 := by have := hrow_map r1; rw [hsr1] at this; exact this.trans hc1_4
  have h1_c3 : lineCount S1 1 0 3 = 2 := by have := hrow_map (3 * r1 - 2 * r0); rw [hsr3] at this; exact this.trans hc3
  have h1_ne : ∀ i : ZMod 5, 1 ≤ lineCount S1 1 0 i := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro i; let r := s⁻¹ * i + r0
    have hsr : s * (r - r0) = i := by dsimp only [r]; rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]
    rw [← hsr, hrow_map r]; exact hne' r
  rcases row_of_card_4_miss S1 1 h1_c1 with ⟨m1, hm1⟩
  have hdet2 : (1 : ZMod 5) * 1 - 0 * 0 ≠ 0 := by decide
  refine purity_of_affImage_13 ψ1 hψ1 1 0 0 1 0 (4 - m1) hdet2 h13_1 hDiff1 hNo2_1 ?_
  intro ψ2 hψ2 hS2_eq h13_2 hDiff2 hNo2_2
  let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
  have hrow_pres2 : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 r := fun r => by
    dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_shearY S1 0 1 (4 - m1) (by decide) r
  have h2_r0 : rowOfSet S2 0 = rowFull := (rowPop_eq_5_iff _).mp (by rw [← lineCount_row, hrow_pres2]; exact h1_c0)
  have h2_r1 : rowOfSet S2 1 = row0123 := by
    have hmem : ∀ y : ZMod 5, pair 1 y ∈ S2 ↔ y ≠ 4 := fun y => by
      dsimp only [S2]; rw [hS2_eq]; simp only [affImage, Finset.mem_image]
      have hiff : (∃ z ∈ S1, affMap 1 0 0 1 0 (4 - m1) z = pair 1 y) ↔ pair 1 (y - (4 - m1)) ∈ S1 := by
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = 1 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 1 at this; linear_combination this
          have hz1 : z 1 = y - (4 - m1) := by have := congrFun heq 1; change 0 * z 0 + 1 * z 1 + (4 - m1) = y at this; linear_combination this
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair 1 (y - (4 - m1)), hz, ?_⟩; funext i; fin_cases i <;> simp [affMap, pair]
      rw [hiff, hm1]; constructor <;> intro h heq <;> apply h <;> linear_combination heq
    simp [rowOfSet, row0123, hmem]; decide
  have h2_p0 : rowPop (rowOfSet S2 0) = 5 := by rw [h2_r0]; decide
  have h2_p1 : rowPop (rowOfSet S2 1) = 4 := by rw [h2_r1]; decide
  have h2_p3 : rowPop (rowOfSet S2 3) = 2 := by rw [← lineCount_row, hrow_pres2]; exact h1_c3
  have h2_n2 : 1 ≤ rowPop (rowOfSet S2 2) := by rw [← lineCount_row, hrow_pres2]; exact h1_ne 2
  have h2_n4 : 1 ≤ rowPop (rowOfSet S2 4) := by rw [← lineCount_row, hrow_pres2]; exact h1_ne 4
  have hsum2 : rowPop (rowOfSet S2 0) + rowPop (rowOfSet S2 1) + rowPop (rowOfSet S2 2) +
      rowPop (rowOfSet S2 3) + rowPop (rowOfSet S2 4) = 13 := by
    have h := gridPop_ofSet S2; unfold gridPop gridOfSet at h; rw [h13_2] at h; omega
  have hr2 : rowOfSet S2 2 ∈ single5Rows := rowPop_single5Rows _ (by omega)
  have hr3 : rowOfSet S2 3 ∈ pairs5Rows := rowPop_pairs5Rows _ h2_p3
  have hr4 : rowOfSet S2 4 ∈ single5Rows := rowPop_single5Rows _ (by omega)
  have hnr5 : gridHasNonRow5 (gridOfSet S2) = true := by
    rcases h5extra with ⟨a', b', r', _, hnp, hc5'⟩
    rw [← lineCount_filter_eq] at hc5'
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let u : ZMod 5 := (ld * a' - lc * b') * (s * (a * ld - b * lc))⁻¹
    let v : ZMod 5 := (a * b' - b * a') * (a * ld - b * lc)⁻¹
    have hv : v ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hnp) (inv_ne_zero hdet0)
    have hu_eq : u * (s * a) + v * lc = a' := by
      have h2 : (a * ld - b * lc) * (a * ld - b * lc)⁻¹ = 1 := mul_inv_cancel₀ hdet0
      have h3 : u * (s * a) = (ld * a' - lc * b') * a * (a * ld - b * lc)⁻¹ := by
        dsimp only [u]; rw [mul_inv]; field_simp [hs, hdet0]
      rw [h3]; dsimp only [v]; linear_combination a' * h2
    have hv_eq : u * (s * b) + v * ld = b' := by
      have h2 : (a * ld - b * lc) * (a * ld - b * lc)⁻¹ = 1 := mul_inv_cancel₀ hdet0
      have h3 : u * (s * b) = (ld * a' - lc * b') * b * (a * ld - b * lc)⁻¹ := by
        dsimp only [u]; rw [mul_inv]; field_simp [hs, hdet0]
      rw [h3]; dsimp only [v]; linear_combination b' * h2
    rw [gridHasNonRow5_ofSet_iff]
    refine ⟨u, v, r' + u * (-s * r0) + v * (4 - m1), hv, ?_⟩
    dsimp only [S2]; rw [hS2_eq, lineCount_affImage_general S1 1 0 0 1 0 (4 - m1) hdet2]
    have hs1 : u * 1 + v * 0 = u := by ring
    have hs2 : u * 0 + v * 1 = v := by ring
    have hs3 : r' + u * (-s * r0) + v * (4 - m1) - (u * 0 + v * (4 - m1)) = r' + u * (-s * r0) := by ring
    rw [hs1, hs2, hs3]; dsimp only [S1]; rw [hS1_eq, lineCount_affImage_general S0 (s * a) (s * b) lc ld (-s * r0) 0 hdet1]
    have hs4 : r' + u * (-s * r0) - (u * (-s * r0) + v * 0) = r' := by ring
    rw [hu_eq, hv_eq, hs4]; exact hc5'
  have hG2 : gridOfSet S2 = (rowFull, row0123, rowOfSet S2 2, rowOfSet S2 3, rowOfSet S2 4) := by
    unfold gridOfSet; rw [h2_r0, h2_r1]
  have hchk := ok_H3; unfold checkH3 at hchk
  rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
  rcases runList_elim _ _ _ ws' hsome (rowOfSet S2 2) hr2 with ⟨w1a, w2a, h1a⟩
  rcases runList_elim _ _ w1a w2a h1a (rowOfSet S2 3) hr3 with ⟨w1b, w2b, h1b⟩
  rcases runList_elim _ _ w1b w2b h1b (rowOfSet S2 4) hr4 with ⟨w1c, w2c, h1c⟩
  rw [← hG2] at h1c; exact purity_of_stepGridH ψ2 hψ2 h13_2 hDiff2 hNo2_2 hnr5 w1c w2c h1c
end Support13H2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 :=
  Support13H2Proof.solution_aux
