import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private lemma extraG_unique_all (E : Finset F2) (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0)
    (huniq : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ a ∈ E, ∀ b ∈ E, a - b = x - y → a = x ∧ b = y) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  classical
  let P : Finset (F2 × F2) := (E ×ˢ E).filter fun p => p.1 ≠ p.2
  have hsub : P.image (fun p => p.1 - p.2) ⊆ Finset.univ.erase (0 : F2) := by
    intro h hh; rcases Finset.mem_image.mp hh with ⟨p, hp, rfl⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hp.2, Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun p : F2 × F2 => p.1 - p.2) P := by
    intro p1 hp1 p2 hp2 heq; simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    have := huniq p2.1 hp2.1.1 p2.2 hp2.1.2 hp2.2 p1.1 hp1.1.1 p1.2 hp1.1.2 heq; exact Prod.ext this.1 this.2
  have hex : ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2 ≤ extraG g := by
    calc ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2
        = ∑ p ∈ P, ‖ac g (p.1 - p.2)‖ ^ 2 := Finset.sum_congr rfl fun p hp => by
            simp only [P, Finset.mem_filter, Finset.mem_product] at hp
            exact (ac_unique_term E g hsupp p.1 p.2 hp.2 (huniq p.1 hp.1.1 p.2 hp.1.2 hp.2)).symm
      _ = ∑ h ∈ P.image (fun p => p.1 - p.2), ‖ac g h‖ ^ 2 := (Finset.sum_image (f := fun h => ‖ac g h‖ ^ 2) hinj).symm
      _ ≤ extraG g := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hA : ∑ x ∈ E, ‖g x‖ ^ 2 = Aval g :=
    Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
  have hB : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = Bval g :=
    Finset.sum_subset (Finset.subset_univ E) fun x _ hx => by simp [hsupp x hx]
  have hP : ∑ p ∈ P, ‖g p.1‖ ^ 2 * ‖g p.2‖ ^ 2 = Aval g ^ 2 - Bval g := by
    rw [← hA, ← hB, sq, Finset.sum_mul]
    simp only [P, Finset.sum_filter, Finset.sum_product]
    have hdiag : ∑ x ∈ E, (‖g x‖ ^ 2) ^ 2 = ∑ x ∈ E, ∑ y ∈ E, if x = y then ‖g x‖ ^ 2 * ‖g y‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun x hx => by rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (fun h => absurd hx h)]; simp [sq]
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by by_cases hxy : x = y <;> simp [hxy]
  have hBA : Bval g ≤ Aval g ^ 2 := by rw [← hA, ← hB]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _
  linarith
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
  ·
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
private def gridMaxLine (G : Grid5) : Nat :=
  max (max5 (dirCounts G 0)) (max (max5 (dirCounts G 1)) (max (max5 (dirCounts G 2))
    (max (max5 (dirCounts G 3)) (max (max5 (dirCounts G 4)) (max5 (dirCounts G 5))))))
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
private def aP0 : LN := [0,5,6,7,8,9,10]
private def aH0 : L1M := [[[(14,21),(15,-374),(16,50),(17,74),(18,128)],[(4,902)],[(6,879)],[(10,879)],[(8,879)],[(12,879)],[]],[[(5,902)],[(14,-102),(15,-77),(16,-123),(17,-184),(18,-315)],[(0,906),(19,-42)],[(1,906),(20,-42)],[(2,906),(21,-42)],[(3,906),(22,42)],[(4,902)]],[[(7,879)],[(3,906),(22,-42)],[(14,-88),(15,25),(16,-152),(17,-180),(18,318)],[(0,903),(19,-30)],[(1,903),(20,30)],[(2,907)],[(12,879)]],[[(11,879)],[(2,906),(21,42)],[(3,903),(22,-30)],[(14,406)],[(0,907)],[(1,903),(20,-30)],[(8,879)]],[[(9,879)],[(1,906),(20,42)],[(2,903),(21,-30)],[(3,907)],[(14,-127),(15,27),(16,-120),(17,365)],[(0,903),(19,30)],[(10,879)]],[[(13,879)],[(0,906),(19,42)],[(1,907)],[(2,903),(21,30)],[(3,903),(22,30)],[(14,-88),(15,25),(16,395)],[(6,879)]],[[],[(5,902)],[(13,879)],[(9,879)],[(11,879)],[(7,879)],[(14,21),(15,405)]]]
private def aG0 : L1M := [[[(11,414)],[(1,490)],[(25,324)],[(22,336)],[(15,385)],[(24,331)],[(0,10929)],[(0,66),(2,-116),(4,-113),(14,387)]],[[(6,-59),(9,-46),(27,301)],[(12,-63),(16,-50),(26,322)],[(5,-52),(8,-53),(21,345)],[(10,-62),(13,-49),(20,345)],[(3,476)],[(12,56),(16,385)],[(5,53),(8,430)],[(10,415)]],[[(0,1091),(2,477)],[(18,380)],[(10,55),(13,398)],[(0,1091),(2,24),(4,461)],[(6,433)],[(23,336)],[(6,53),(9,426)],[(12,406)]],[[(17,382)],[(5,436)],[(19,380)],[(7,430)]]]
private theorem ok1_0_0 : h1c aP0 9 200 32 8 aH0 aG0 0 7 = true := by decide
private theorem ok1_0_7 : h1c aP0 9 200 32 8 aH0 aG0 7 7 = true := by decide
private theorem ok1_0_14 : h1c aP0 9 200 32 8 aH0 aG0 14 7 = true := by decide
private theorem ok1_0_21 : h1c aP0 9 200 32 8 aH0 aG0 21 7 = true := by decide
private def aP1 : LN := [0,1,5,6]
private def aH1 : L1M := [[[],[(0,305)],[(1,305)],[]],[[(2,305)],[],[],[(1,301),(4,48)]],[[(3,305)],[],[],[(0,301),(5,48)]],[[],[(3,301),(6,48)],[(2,301),(7,48)],[]]]
private def aG1 : L1M := [[[(6,107)],[(4,639)],[(5,639)],[(0,3509)],[(7,107)],[(0,2640),(1,2312)],[(2,651)],[(8,107)]],[[(3,651)],[(9,107)]]]
private theorem ok1_1_0 : h1c aP1 31 125 16 8 aH1 aG1 0 10 = true := by decide
private def aP2 : LN := [0,1,2,3,4,6,10,15]
private def aH2 : L1M := [[[(18,328),(19,-240),(20,-410),(21,-55)],[(10,1283),(22,-87)],[(8,1282),(25,90)],[(9,1283),(24,-83)],[(11,1283),(23,94)],[],[(7,1262)],[(6,1297)]],[[(11,1283),(23,-87)],[(18,-306),(19,-145),(20,-12),(21,471)],[(10,1273),(22,-69)],[(8,1273),(25,-68)],[(9,1287)],[(4,1322)],[(1,1371)],[(17,1121)]],[[(9,1282),(24,90)],[(11,1273),(23,-69)],[(18,-419),(19,8),(20,-81),(21,-393)],[(10,1287)],[(8,1273),(25,76)],[(2,1346)],[(13,1206)],[(14,1241)]],[[(8,1283),(25,-83)],[(9,1273),(24,-68)],[(11,1287)],[(18,244),(19,-166),(20,498)],[(10,1273),(22,73)],[],[(15,1246)],[(12,1277)]],[[(10,1283),(22,94)],[(8,1287)],[(9,1273),(24,76)],[(11,1273),(23,73)],[(18,149),(19,561)],[],[(16,1172)],[(0,1315)]],[[],[(5,1322)],[(3,1346)],[],[],[(18,581)],[(2,1217)],[(1,1343)]],[[(6,1262)],[(0,1371)],[(12,1206)],[(14,1246)],[(17,1172)],[(3,1217)],[(18,152),(19,308),(20,62),(21,-464)],[(4,1087)]],[[(7,1297)],[(16,1121)],[(15,1241)],[(13,1277)],[(1,1315)],[(0,1343)],[(5,1087)],[(18,-403),(19,-180),(20,16),(21,346)]]]
private def aG2 : L1M := [[[(3,22),(4,94),(8,14),(19,637)],[(6,810)],[(5,810)],[(10,-51),(16,673)],[(14,-249),(20,-83),(29,569)],[(2,13299)],[(15,674)],[(7,767)]],[[(5,-136),(23,612)],[(10,717)],[(14,683)],[(3,2218),(4,34),(8,746)],[(30,546)],[(21,624)],[(17,659)],[(14,9),(20,628)]],[[(3,2639),(4,829)],[(6,15),(12,703)],[(11,711)],[(28,70),(35,459)],[(33,506)],[(6,-80),(12,11),(13,697)],[(5,-217),(23,-38),(26,594)],[(1,13531)]],[[(24,607)],[(34,504)],[(10,9),(16,-327),(32,518)],[(0,13790)],[(18,641)],[(9,718)],[(28,578)],[(17,-285),(31,530)]],[[(27,590)],[(25,603)],[(3,9239)],[(0,-1185),(22,623)]]]
private theorem ok1_2_0 : h1c aP2 1 25 128 8 aH2 aG2 0 6 = true := by decide
private theorem ok1_2_6 : h1c aP2 1 25 128 8 aH2 aG2 6 6 = true := by decide
private theorem ok1_2_12 : h1c aP2 1 25 128 8 aH2 aG2 12 6 = true := by decide
private theorem ok1_2_18 : h1c aP2 1 25 128 8 aH2 aG2 18 6 = true := by decide
private theorem ok1_2_24 : h1c aP2 1 25 128 8 aH2 aG2 24 6 = true := by decide
private theorem ok1_2_30 : h1c aP2 1 25 128 8 aH2 aG2 30 6 = true := by decide
private def aP3 : LN := [0,1,2,5]
private def aH3 : L1M := [[[(2,160),(3,212)],[(0,930)],[],[]],[[(1,930)],[(2,-85),(3,-42)],[(0,930)],[]],[[],[(1,930)],[(2,266)],[]],[[],[],[],[]]]
private def aG3 : L1M := [[[(5,506)],[(9,179)],[(3,10120)],[(0,10385)],[(3,2012),(7,382)],[(8,213)],[(1,10385)],[(6,492)]],[[(2,10385)],[(4,2184)]]]
private theorem ok1_3_0 : h1c aP3 177 1000 16 8 aH3 aG3 0 10 = true := by decide
private def l1Grids : List (Nat × Nat) := [(2017,45),(99,248),(33887,40),(39,177)]
private def l1Pts : List LN := [aP0,aP1,aP2,aP3]
private def bP0 : LN := [0,1,2,5,6]
private def bH0 : L2M := [[[[(0,34),(31,11),(36,6),(39,3),(41,7),(42,84)],[(22,323)],[],[(17,360)],[]],[[(4,44),(5,141),(8,68),(29,261)],[(0,220),(31,242)],[(22,323)],[(6,381)],[(17,244)]],[[(1,236),(32,-47),(35,215)],[(4,222),(5,143),(8,374)],[(0,236),(31,-47),(36,215)],[(7,101),(23,298)],[(6,101),(24,298)]],[[(2,171),(19,-19),(33,221)],[(10,13),(14,227),(26,281)],[],[(0,181),(31,-140),(36,-37),(39,140)],[(22,272),(55,29)]],[[(3,171),(20,-19),(34,221)],[(2,479)],[(10,372)],[(4,192),(5,422)],[(0,181),(31,-140),(36,-37),(39,-93),(41,105)]]],[[[(1,273),(32,235),(35,44),(43,17)],[(4,6),(5,4),(8,47),(29,-60),(30,-51)],[(0,273),(31,235),(36,44),(42,17)],[(7,216),(23,-119),(49,54)],[(6,216),(24,-119),(50,54)]],[[(21,323)],[(1,220),(32,242)],[(4,147),(5,-18),(8,68),(29,41),(30,258)],[(18,244)],[(7,381)]],[[(3,479)],[(2,105),(19,46),(27,266)],[(10,13),(14,361)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,179)],[(0,495)]],[[(9,13),(15,227),(25,281)],[(3,105),(20,46),(28,266)],[(2,325),(19,351)],[(1,495)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,-159),(44,83)]]],[[[],[(21,323)],[(1,34),(32,11),(35,6),(38,3),(40,7),(43,84)],[],[(18,360)]],[[(9,372)],[(3,325),(20,351)],[(2,102),(19,138),(33,221)],[(1,181),(32,-140),(35,-37),(38,140)],[(4,464)]],[[],[(9,13),(15,361)],[(3,102),(20,138),(34,221)],[(21,272),(54,29)],[(1,181),(32,-140),(35,-37),(38,-93),(40,105)]]],[[[(13,-25),(16,361)],[(11,251),(52,32)],[],[(2,10),(19,4)],[(10,-95),(14,277),(26,132),(47,55)]],[[(12,365)],[(13,213),(16,229),(51,52)],[(11,365)],[(3,166),(20,72),(28,-180),(34,-140),(45,55)],[(2,166),(19,72),(27,-180),(33,-140),(46,55)]]],[[[],[(12,251),(53,32)],[(13,362)],[(9,-95),(15,277),(25,132),(48,55)],[(3,10),(20,4)]]]]
private def bG0 : L2M := [[[[(29,240)],[(28,265)],[(8,2511)],[(27,408)],[(7,2908)]],[[(8,507),(33,193)],[(19,937)],[(7,1930),(25,671)],[(1,3107)]],[[(9,2511)],[(1,782),(11,2440)],[(0,778),(10,2442)]],[[(20,903)],[(3,3035)]],[[(4,-197),(5,3025)]]],[[[(19,181),(34,150)],[(9,504),(32,193)],[(1,1694),(11,-887),(18,1010)],[(0,1693),(10,-883),(17,1015)]],[[(31,234)],[(0,3113)],[(6,1937),(24,676)]],[[(3,1929),(15,1194)],[(4,1638),(5,1740),(12,1511)]],[[(2,1941),(16,1170)]]],[[[(30,240)],[(6,2910)],[(26,415)]],[[(4,3034)],[(2,3038)]],[[(21,901)]]],[[[(22,768)],[(13,1198)]],[[(14,1198)]]],[[[(23,768)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 22 125 16 8 bH0 bG0 0 5 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 22 125 16 8 bH0 bG0 5 5 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 22 125 16 8 bH0 bG0 10 5 = true := by decide
private def l2Grids : List (Nat × Nat) := [(103,176)]
private def l2Pts : List LN := [bP0]
private def qP0 : List Nat := [0,1,2,3,4,5,6,7,8,9,11,15,20]
private def qB0 : List Nat := [25,25,40,45,45,45,40,177,177,177,177,176]
private def qTh0 : List Nat := [14,14,14,15,15,15,14,16,16,16,16,16]
private def qTk0 : List Nat := [0,0,0,0,0,0,0,0,7,7,0,0]
private def qU0 : List (Nat × Nat × Nat) := []
private def qL0 : List (List Int) := [[12281],[9377,7931],[9377,3434,7149],[9377,3434,2160,6815],[9377,3434,2160,1581,6629],[9377,3434,1802,1319,1041,6711],[9168,3680,2315,1319,1041,1424,6558],[9168,3357,2470,1808,1041,1451,1142,6452],[9168,3357,2112,1922,1517,1451,1170,947,6377],[9377,3111,1957,1433,1517,1424,1176,981,813,6325],[8950,3292,2071,1516,1180,1550,1639,1369,775,681,6623],[8960,3267,2055,1521,1201,1169,944,786,655,576,1645,6749],[9377,3111,1957,1433,1517,661,543,453,378,303,728,1437,6424],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,24602],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,24493],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,24448],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,24333],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,24127],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,23856],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,23436],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,-5011,23888],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,-5011,-5967,23132],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,-5011,-5967,-7701,21813],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,-5011,-5967,-7701,-10885,18901],[-2092,-766,-482,-353,-279,-271,-219,-183,-157,-138,-202,-208,-139,-2320,-2550,-2821,-3161,-3603,-4187,-5011,-5967,-7701,-10885,-18831,1529]]
private theorem okq_0 : q25c qP0 qB0 qTh0 qTk0 qU0 16 64 qL0 = true := by decide
private def q25Meta : List (List Nat × List Nat) := [(qP0,qB0)]
private def orbGrids : List (List Nat) := [
  [1083391,1084415]]
private def orbWits : List (List (Nat × List Nat)) := [
  [(0,[0,0,0,2061314,1997314,2189314,2125314,0,3663366,3281926,3793926,3407366]),(1,[0,0,6580234,384514,2061314,1997314,4967946,6492174,3415054,1548302,7158286,1353731])]]
private def witsH2a : List Nat := [
  32256,2457857,2521857,2489857,2553857,1677057,928257,2534656,51457,3302657,1645057,115457,864257,3334657,2470656,1741057,
  2502656,3238657,896257,83457,1709057,3270657,147457,2438656,832257,32257,3309057,1670657,947457,1638656,3353857,3232256,
  1657857,121857,889857,902657,77057,1728257,3334656,3251457,870656,845057,1715457,3264257,134657,2483457,2541057,102656,
  2438657,2496257,96257,883457,3341057,1702656,1638657,838656,3232257,909057,70657,1747457,3289857,153857,2432256,857857,
  1721857,2451457,2502657,2477057,2528257,134656,934657,3270656,45057,3315457,1664257,64257,1734657,1670656,3245057,915457,
  838657,1696257,3283457,141057,3302656,2547457,38656,2432257,2509057,2470657,3321857,1689857,953857,1632256,57857,934656,
  1651457,102657,877057,3328257,128257,1734656,851457,1702657,3277057,2515457,2464257,2534657,70656,2445057,902656,38657,
  3296257,1683457,941057,870657,3347457,3238656,1632257,109057,3257857,921857,89857,1753857,832256]
private def elemP1000 (Eu : Grid5) : Nat :=
  let s := gridPop Eu
  if s <= 2 then 250
  else if s == 3 then (if gridMaxLine Eu <= 2 then 250 else 178)
  else 250 / s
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
      if detNat a b c d != 0 && tid < 4 then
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
      if detNat a b c d != 0 && tid < 1 then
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
      qid < 1 &&
      let m := q25Meta.getD qid ([], [])
      G == gridOfPts m.1 && allGe12 ps m.2
    else if tag % 4 == 2 then false
    else false
private def checkOrbBlock (k : Nat) : Bool :=
  let gs := orbGrids.getD k []
  let wss := orbWits.getD k []
  gs.length == wss.length && (gs.zip wss).all fun (m, (tag, ws)) => checkOrb (gridOfMask m) tag ws
private theorem l1Grids_match :
    (List.range 4).all (fun i => gridOfMask (l1Grids.getD i (0, 0)).1 == gridOfPts (l1Pts.getD i [])) = true := by decide
private theorem l2Grids_match :
    (List.range 1).all (fun i => gridOfMask (l2Grids.getD i (0, 0)).1 == gridOfPts (l2Pts.getD i [])) = true := by decide
private theorem ok_orbs_0 : checkOrbBlock 0 = true := by decide
private def stepGridH (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridNoTwoEmpty G && gridFullDiff G then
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
      if detNat a b c d != 0 && oid < 2 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
        some rest
      else none
  else some ws
private def checkH2a (ws : List Nat) : Bool :=
  (runList (fun r2 =>
    runList (fun r3 =>
      runList (fun r4 => stepGridH (rowFull, rowFull, r2, r3, r4)) single5Rows) single5Rows)
    single5Rows ws).isSome
private theorem ok_H2a : checkH2a witsH2a = true := by decide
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
private lemma HposF2_disj : Disjoint HposF2 HnegF2 := by decide
private lemma HposF2_union : HposF2 ∪ HnegF2 = Finset.univ.erase (0 : F2) := by decide
private def lineCount (E : Finset F2) (a b r : ZMod 5) : Nat :=
  (E.filter fun x => a * x 0 + b * x 1 = r).card
private def maxLineF (E : Finset F2) : Nat :=
  dirListF2.foldl (fun best d =>
    zmod5List.foldl (fun b r => max b (lineCount E d.1 d.2 r)) best) 0
private lemma foldl_max_le_iff {α : Type*} (l : List α) (f : α → Nat) (init k : Nat) :
    l.foldl (fun b x => max b (f x)) init ≤ k ↔ init ≤ k ∧ ∀ x ∈ l, f x ≤ k := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto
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
private lemma extraG_of_card_three_noncol (E : Finset F2) (hc : E.card = 3)
    (hml2 : maxLineF E ≤ 2) (g : F2 → ℂ) (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (1 / 4 : ℝ) * Aval g ^ 2 := by
  classical
  rcases Finset.card_eq_three.mp hc with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h2ne : ∀ v : F2, (2 : ZMod 5) • v = 0 → v = 0 := by
    have h2z : (2 : ZMod 5) ≠ 0 := by decide
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro v hv; funext i; have hi := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left h2z
  have hno_ap : ∀ a b c : F2, a ∈ ({x, y, z} : Finset F2) → b ∈ ({x, y, z} : Finset F2) →
      c ∈ ({x, y, z} : Finset F2) → a ≠ b → a ≠ c → b ≠ c → b - a ≠ c - b := by
    intro a b c ha hb hc' hab hac hbc hap
    have hdec : ∀ p q : F2, p ≠ q → ∃ d ∈ dirListF2, d.1 * p 0 + d.2 * p 1 = d.1 * q 0 + d.2 * q 1 := by decide
    rcases hdec a b hab with ⟨d, hd, hdab⟩
    let r := d.1 * a 0 + d.2 * a 1
    have hdc : d.1 * c 0 + d.2 * c 1 = r := by
      have h0 := congrFun hap 0; have h1 := congrFun hap 1
      simp only [Pi.sub_apply] at h0 h1
      dsimp only [r]; linear_combination -d.1 * h0 - d.2 * h1 - 2 * hdab
    have hsub : ({a, b, c} : Finset F2) ⊆ ({x, y, z} : Finset F2).filter fun w => d.1 * w 0 + d.2 * w 1 = r := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter]
      rcases hw with rfl | rfl | rfl
      · exact ⟨ha, rfl⟩
      · exact ⟨hb, hdab.symm⟩
      · exact ⟨hc', hdc⟩
    have hcard3 : ({a, b, c} : Finset F2).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    have hml := lineCount_le_maxLineF {x, y, z} d.1 d.2 (dirListF2_ne_zero d hd) r
    unfold lineCount at hml; omega
  have hap1 : y - x ≠ z - y := hno_ap x y z (by simp) (by simp) (by simp) hxy hxz hyz
  have hap2 : x - y ≠ z - x := hno_ap y x z (by simp) (by simp) (by simp) (Ne.symm hxy) hyz hxz
  have hap3 : z - y ≠ x - z := hno_ap y z x (by simp) (by simp) (by simp) hyz (Ne.symm hxy) (Ne.symm hxz)
  refine extraG_unique_all {x, y, z} g hsupp ?_
  intro u hu v hv huv a ha b hb hab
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
private lemma l1_bound_of_idx (tid : Nat) (htid : tid < 4)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l1Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l1Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l1Grids.getD tid (0, 0)).1 = gridOfPts (l1Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l1Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l1_bound_core _ aP0 9 200 32 8 7 4 45 aH0 aG0 hgrid (by decide) (fun j hj => match j with | 0 => ok1_0_0 | 1 => ok1_0_7 | 2 => ok1_0_14 | 3 => ok1_0_21 | _ + 4 => by omega) g hg
  | 1 => exact l1_bound_1 _ aP1 31 125 16 8 10 248 aH1 aG1 hgrid (by decide) ok1_1_0 g hg
  | 2 => exact l1_bound_core _ aP2 1 25 128 8 6 6 40 aH2 aG2 hgrid (by decide) (fun j hj => match j with | 0 => ok1_2_0 | 1 => ok1_2_6 | 2 => ok1_2_12 | 3 => ok1_2_18 | 4 => ok1_2_24 | 5 => ok1_2_30 | _ + 6 => by omega) g hg
  | 3 => exact l1_bound_1 _ aP3 177 1000 16 8 10 177 aH3 aG3 hgrid (by decide) ok1_3_0 g hg
  | n + 4 => omega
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
private lemma l2_bound_of_idx (tid : Nat) (htid : tid < 1)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l2Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l2Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l2Grids.getD tid (0, 0)).1 = gridOfPts (l2Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l2Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l2_bound_core _ bP0 22 125 16 8 5 3 176 bH0 bG0 hgrid (by decide) ok2s_0 (fun j hj => match j with | 0 => ok2_0_0 | 1 => ok2_0_1 | 2 => ok2_0_2 | _ + 3 => by omega) g hg
  | n + 1 => omega
private lemma elemP1000_spec (E : Finset F2) (g : F2 → ℂ)
    (hsupp : ∀ x : F2, x ∉ E → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ ((elemP1000 (gridOfSet E) : ℝ) / 1000) * Aval g ^ 2 := by
  unfold elemP1000; rw [gridPop_ofSet, gridMaxLine_ofSet]
  by_cases h2 : E.card ≤ 2
  · simp only [h2, ↓reduceIte]
    have hb := extraG_of_card_le_two E h2 g hsupp
    have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; norm_num; linarith
  by_cases h3 : E.card = 3
  · simp only [h3, beq_self_eq_true, ↓reduceIte]
    by_cases hml : maxLineF E ≤ 2
    · simp only [hml, ↓reduceIte]
      have hb := extraG_of_card_three_noncol E h3 hml g hsupp
      have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; norm_num; linarith
    · simp only [hml, ↓reduceIte]
      have hb := extraG_of_card_three E h3 g hsupp
      have hA2 : 0 ≤ Aval g ^ 2 := sq_nonneg _; norm_num; linarith
  · have hge4 : 4 ≤ E.card := by omega
    have h3f : (E.card == 3) = false := beq_false_of_ne h3
    simp only [h2, h3f, Bool.false_eq_true, ↓reduceIte]
    have hb := extraG_triv E (by omega) g hsupp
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
private lemma q25_sound_of_idx (qid : Nat) (hqid : qid < 1) (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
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
  | n + 1 => omega
private lemma ok_orbs_all (oid : Nat) (hoid : oid < 2) :
    ∃ tag ws, checkOrb (getOrbGrid oid) tag ws = true := by
  have hblk : checkOrbBlock (oid / 16) = true := by
    have hk : oid / 16 < 1 := by omega
    interval_cases (oid / 16)
    · exact ok_orbs_0
  unfold checkOrbBlock at hblk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk
  rcases hblk with ⟨hlen, hall⟩
  have hmem_len : oid % 16 < (orbGrids.getD (oid / 16) []).length := by
    have hlt_all : ∀ k < 1, (orbGrids.getD k []).length = if k < 0 then 16 else 2 := by decide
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 2)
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
      · exfalso
        have h1' : (tag % 4 == 1) = false := by simp [hm1]
        have h2' : (tag % 4 == 2) = true := by simp [hm2]
        rw [if_neg hm0', if_neg (by rw [h1']; decide), if_pos h2'] at hrest; cases hrest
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
    (hoid : w % 256 < 2)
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
private lemma purity_of_stepGridH (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (w1 w2 : List Nat)
    (hstep : stepGridH (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true]; exact ⟨gridNoTwoEmpty_ofSet S hNo2, gridFullDiff_ofSet ψ hDiff⟩
  unfold stepGridH at hstep; rw [if_pos hcond] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep; split_ifs at hstep with hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    exact purity_of_stepGridH_body ψ hψ h13 hDiff hNo2 w hok.1.1 hok.1.2 hok.2
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ψ hψ h13 hDiff hNo2_raw ⟨a, b, r0, r1, hab, hr10, hc0, hne, hc1_5⟩
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rw [← lineCount_filter_eq] at hc0 hc1_5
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
  have hsr1 : s * (r1 - r0) = 1 := by have : Fact (Nat.Prime 5) := ⟨by decide⟩; exact inv_mul_cancel₀ (sub_ne_zero.mpr hr10)
  have h1_c0 : lineCount S1 1 0 0 = 5 := by have := hrow_map r0; rw [sub_self, mul_zero] at this; exact this.trans hc0
  have h1_c1 : lineCount S1 1 0 1 = 5 := by have := hrow_map r1; rw [hsr1] at this; exact this.trans hc1_5
  have h1_r0 : rowOfSet S1 0 = rowFull := (rowPop_eq_5_iff _).mp (by rw [← lineCount_row]; exact h1_c0)
  have h1_r1 : rowOfSet S1 1 = rowFull := (rowPop_eq_5_iff _).mp (by rw [← lineCount_row]; exact h1_c1)
  have h1_ne : ∀ i : ZMod 5, 1 ≤ lineCount S1 1 0 i := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro i; let r := s⁻¹ * i + r0
    have hsr : s * (r - r0) = i := by dsimp only [r]; rw [add_sub_cancel_right, mul_inv_cancel_left₀ hs]
    rw [← hsr, hrow_map r]; exact hne' r
  have hsum1 : rowPop (rowOfSet S1 0) + rowPop (rowOfSet S1 1) + rowPop (rowOfSet S1 2) +
      rowPop (rowOfSet S1 3) + rowPop (rowOfSet S1 4) = 13 := by
    have h := gridPop_ofSet S1; unfold gridPop gridOfSet at h; rw [h13_1] at h; omega
  have h1_p0 : rowPop (rowOfSet S1 0) = 5 := by rw [← lineCount_row]; exact h1_c0
  have h1_p1 : rowPop (rowOfSet S1 1) = 5 := by rw [← lineCount_row]; exact h1_c1
  have h1_n2 : 1 ≤ rowPop (rowOfSet S1 2) := by rw [← lineCount_row]; exact h1_ne 2
  have h1_n3 : 1 ≤ rowPop (rowOfSet S1 3) := by rw [← lineCount_row]; exact h1_ne 3
  have h1_n4 : 1 ≤ rowPop (rowOfSet S1 4) := by rw [← lineCount_row]; exact h1_ne 4
  have hr2 : rowOfSet S1 2 ∈ single5Rows := rowPop_single5Rows _ (by omega)
  have hr3 : rowOfSet S1 3 ∈ single5Rows := rowPop_single5Rows _ (by omega)
  have hr4 : rowOfSet S1 4 ∈ single5Rows := rowPop_single5Rows _ (by omega)
  have hG1 : gridOfSet S1 = (rowFull, rowFull, rowOfSet S1 2, rowOfSet S1 3, rowOfSet S1 4) := by
    unfold gridOfSet; rw [h1_r0, h1_r1]
  have hchk := ok_H2a; unfold checkH2a at hchk
  rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
  rcases runList_elim _ _ _ ws' hsome (rowOfSet S1 2) hr2 with ⟨w1a, w2a, h1a⟩
  rcases runList_elim _ _ w1a w2a h1a (rowOfSet S1 3) hr3 with ⟨w1b, w2b, h1b⟩
  rcases runList_elim _ _ w1b w2b h1b (rowOfSet S1 4) hr4 with ⟨w1c, w2c, h1c⟩
  rw [← hG1] at h1c; exact purity_of_stepGridH ψ1 hψ1 h13_1 hDiff1 hNo2_1 w1c w2c h1c
end Support13H2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  Support13H2Proof.solution_aux
