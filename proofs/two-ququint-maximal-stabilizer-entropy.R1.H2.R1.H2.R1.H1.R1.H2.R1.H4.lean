import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private lemma subF2Nat_spec (x y : F2) :
    subF2Nat (natOfF2 x) (natOfF2 y) = natOfF2 (x - y) := by
  have h : ∀ a b c d : ZMod 5,
      subF2Nat (5 * a.val + b.val) (5 * c.val + d.val) =
        5 * (a - c).val + (b - d).val := by decide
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
private def row012 : Row5 := (true, true, true, false, false)
private def pairs5Rows : List Row5 := [
  (true,true,false,false,false), (true,false,true,false,false), (true,false,false,true,false),
  (true,false,false,false,true), (false,true,true,false,false), (false,true,false,true,false),
  (false,true,false,false,true), (false,false,true,true,false), (false,false,true,false,true),
  (false,false,false,true,true)]
private def gridOfPts (pts : List Nat) : Grid5 := pts.foldl gridSet gridEmpty
private def runList {α : Type} (f : α → List Nat → Option (List Nat)) : List α → List Nat → Option (List Nat)
  | [], ws => some ws
  | x :: xs, ws => match f x ws with | none => none | some ws' => runList f xs ws'
private def runRange (f : Nat → List Nat → Option (List Nat)) : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, ws => some ws
  | i, k + 1, ws => match f i ws with | none => none | some ws' => runRange f (i + 1) k ws'
private def rowFull : Row5 := (true, true, true, true, true)
private def row01 : Row5 := (true, true, false, false, false)
private def row02 : Row5 := (true, false, true, false, false)
private def pairs0Rows : List Row5 := [row01, row02]
private def rowRef2 (r : Row5) : Row5 := (r.2.2.1, r.2.1, r.1, r.2.2.2.2, r.2.2.2.1)
private def gridRef2 (G : Grid5) : Grid5 :=
  (rowRef2 G.1, rowRef2 G.2.1, rowRef2 G.2.2.1, rowRef2 G.2.2.2.1, rowRef2 G.2.2.2.2)
private def baseFull3 : Grid5 := (rowFull, row012, rowEmpty, rowEmpty, rowEmpty)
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
private def aP0 : LN := [0,1,2,3,4,5,10]
private def aH0 : L1M := [[[(6,-159),(7,617)],[(0,1431)],[(1,1431)],[(2,1431)],[(3,1431)],[(4,1374)],[]],[[(3,1431)],[(6,-159),(7,-206),(8,582)],[(0,1431)],[(1,1431)],[(2,1431)],[],[]],[[(2,1431)],[(3,1431)],[(6,-159),(7,-206),(8,-291),(9,-504)],[(0,1431)],[(1,1431)],[],[]],[[(1,1431)],[(2,1431)],[(3,1431)],[(6,637)],[(0,1431)],[],[]],[[(0,1431)],[(1,1431)],[(2,1431)],[(3,1431)],[(6,-159),(7,-206),(8,-291),(9,504)],[],[]],[[(5,1374)],[],[],[],[],[],[(4,1359),(10,167)]],[[],[],[],[],[],[(5,1359),(11,167)],[(6,-3),(7,13),(12,116)]]]
private def aG0 : L1M := [[[(14,620)],[(13,49),(17,606)],[(15,608)],[(18,51),(22,100),(27,537)],[(16,608)],[(12,2793)],[(8,15760)],[(15,50),(20,593)]],[[(18,51),(22,587)],[(16,101),(19,43),(24,538)],[(14,49),(21,587)],[(4,15794)],[(0,15803)],[(16,50),(19,594)],[(14,49),(21,100),(26,537)],[(13,49),(17,97),(23,576)]],[[(5,15794)],[(1,15803)],[(13,630)],[(15,101),(20,43),(25,538)],[(6,15794)],[(3,15802)],[(18,596)],[(7,15794)]],[[(2,15803)],[(8,1468),(10,4920)],[(11,3079)],[(9,5049)]]]
private theorem ok1_0_0 : h1c aP0 6 125 64 8 aH0 aG0 0 7 = true := by decide
private theorem ok1_0_7 : h1c aP0 6 125 64 8 aH0 aG0 7 7 = true := by decide
private theorem ok1_0_14 : h1c aP0 6 125 64 8 aH0 aG0 14 7 = true := by decide
private theorem ok1_0_21 : h1c aP0 6 125 64 8 aH0 aG0 21 7 = true := by decide
private def aP1 : LN := [0,1,2,5]
private def aH1 : L1M := [[[(2,160),(3,212)],[(0,930)],[],[]],[[(1,930)],[(2,-85),(3,-42)],[(0,930)],[]],[[],[(1,930)],[(2,266)],[]],[[],[],[],[]]]
private def aG1 : L1M := [[[(5,506)],[(9,179)],[(3,10120)],[(0,10385)],[(3,2012),(7,382)],[(8,213)],[(1,10385)],[(6,492)]],[[(2,10385)],[(4,2184)]]]
private theorem ok1_1_0 : h1c aP1 177 1000 16 8 aH1 aG1 0 10 = true := by decide
private def aP2 : LN := [0,1,2,5,10]
private def aH2 : L1M := [[[(4,95)],[(2,329)],[],[(0,329)],[]],[[(3,329)],[(4,-30),(5,-15)],[(2,329)],[],[]],[[],[(3,329)],[(4,58),(5,75)],[],[]],[[(1,329)],[],[],[(4,-30),(5,-10),(6,-11)],[(0,329)]],[[],[],[],[(1,329)],[(4,58),(5,50),(6,56)]]]
private def aG2 : L1M := [[[(10,319)],[(13,170)],[(3,7153)],[(14,170)],[(4,7153)],[(3,1414),(7,352)],[(11,192)],[(2,7311)]],[[(0,7434)],[(8,333)],[(1,7434)],[(5,7096)],[(4,1414),(6,354)],[(12,179)],[(9,329)]]]
private theorem ok1_2_0 : h1c aP2 22 125 16 16 aH2 aG2 0 15 = true := by decide
private def aP3 : LN := [2,3,4,5,6,10,11]
private def aH3 : L1M := [[[(12,-6),(13,253)],[(0,659)],[],[(4,616)],[(9,541)],[(14,156)],[]],[[(1,659)],[(12,6),(13,-245)],[(0,659)],[(6,546)],[(4,546)],[(16,151)],[(14,151)]],[[],[(1,659)],[(12,-6),(13,253)],[(8,541)],[(6,616)],[],[(16,156)]],[[(5,616)],[(7,546)],[(11,541)],[(12,82),(13,-26),(18,-49)],[(0,617)],[(2,626)],[(8,576)]],[[(10,541)],[(5,546)],[(7,616)],[(1,617)],[(12,-80),(13,-29),(18,49)],[(9,576)],[(2,626)]],[[(15,156)],[(17,151)],[],[(3,626)],[(10,576)],[(12,-253),(13,-11)],[(0,660)]],[[],[(15,151)],[(17,156)],[(11,576)],[(3,626)],[(1,660)],[(12,253)]]]
private def aG3 : L1M := [[[(16,601)],[(21,472)],[(4,12571)],[(25,398)],[(6,6669)],[(3,13379)],[(0,13842)],[(4,-1005),(14,608)]],[[(22,472)],[(6,5855),(13,628)],[(5,5847),(9,774)],[(0,13342),(12,728)],[(1,13347),(19,484)],[(17,601)],[(5,6677)],[(27,222)]],[[(1,13837)],[(2,13384)],[(2,3748),(23,444)],[(26,330)],[(8,809)],[(7,3188),(24,406)],[(3,3750),(20,478)],[(7,3229)]],[[(11,736)],[(18,582)],[(10,752)],[(15,608)]]]
private theorem ok1_3_0 : h1c aP3 9 100 32 16 aH3 aG3 0 7 = true := by decide
private theorem ok1_3_7 : h1c aP3 9 100 32 16 aH3 aG3 7 7 = true := by decide
private theorem ok1_3_14 : h1c aP3 9 100 32 16 aH3 aG3 14 7 = true := by decide
private theorem ok1_3_21 : h1c aP3 9 100 32 16 aH3 aG3 21 7 = true := by decide
private def aP4 : LN := [0,1,3,5,6,10,11]
private def aH4 : L1M := [[[(12,476)],[(0,1140)],[(5,1329)],[(2,1411)],[(8,717)],[(10,704)],[]],[[(1,1140)],[(12,-476)],[(4,1329)],[(6,717)],[(2,1411)],[],[(10,704)]],[[(4,1329)],[(5,1329)],[],[],[],[],[]],[[(3,1411)],[(7,717)],[],[(12,-470)],[(0,945)],[(2,1411)],[(8,877)]],[[(9,717)],[(3,1411)],[],[(1,945)],[(12,470)],[(6,877)],[(2,1411)]],[[(11,704)],[],[],[(3,1411)],[(7,877)],[(12,476)],[(0,1411)]],[[],[(11,704)],[],[(9,877)],[(3,1411)],[(1,1411)],[(12,-476)]]]
private def aG4 : L1M := [[[(15,595)],[(9,9437)],[(19,571)],[(24,451)],[(7,11488)],[(5,11574)],[(0,15981)],[(16,595)]],[[(20,571)],[(7,11452),(12,905)],[(25,451)],[(0,15953),(11,949)],[(6,11574)],[(9,3822),(23,500)],[(1,15047)],[(2,15047)]],[[(3,15047)],[(4,15047)],[(5,631),(21,565)],[(0,11824),(11,351),(14,668)],[(26,451)],[(8,9966)],[(6,631),(22,565)],[(8,9911),(10,1043)]],[[(27,451)],[(17,595)],[(13,754)],[(18,595)]]]
private theorem ok1_4_0 : h1c aP4 17 125 64 8 aH4 aG4 0 7 = true := by decide
private theorem ok1_4_7 : h1c aP4 17 125 64 8 aH4 aG4 7 7 = true := by decide
private theorem ok1_4_14 : h1c aP4 17 125 64 8 aH4 aG4 14 7 = true := by decide
private theorem ok1_4_21 : h1c aP4 17 125 64 8 aH4 aG4 21 7 = true := by decide
private def aP5 : LN := [0,2,3,5,6,10]
private def aH5 : L1M := [[[(10,-242)],[(4,979)],[(5,979)],[(2,903)],[],[]],[[(5,979)],[(10,328)],[(8,771)],[(0,981)],[(6,877)],[]],[[(4,979)],[(9,771)],[(10,328)],[],[(0,965)],[]],[[(3,903)],[(1,981)],[],[(10,-260)],[(8,914)],[(2,981)]],[[],[(7,877)],[(1,965)],[(9,914)],[(10,-164)],[(6,965)]],[[],[],[],[(3,981)],[(7,965)],[(10,328)]]]
private def aG5 : L1M := [[[(5,1761),(8,523)],[(19,222)],[(20,222)],[(17,379)],[(2,10368)],[(1,11078)],[(12,487)],[(5,4766)]],[[(6,551)],[(0,4569),(18,365)],[(3,9940)],[(13,487)],[(0,11112)],[(9,508)],[(4,9940)],[(1,1596),(11,498)]],[[(15,426)],[(7,551)],[(3,2288),(16,406)],[(10,508)],[(14,487)]]]
private theorem ok1_5_0 : h1c aP5 141 1000 16 8 aH5 aG5 0 21 = true := by decide
private def aP6 : LN := [1,2,3,5,10]
private def aH6 : L1M := [[[(2,95)],[(0,329)],[],[],[]],[[(1,329)],[(2,-30),(3,-15)],[(0,329)],[],[]],[[],[(1,329)],[(2,58),(3,75)],[],[]],[[],[],[],[],[]],[[],[],[],[],[]]]
private def aG6 : L1M := [[[(12,319)],[(14,170)],[(7,7153)],[(0,7348)],[(1,7348)],[(7,1414),(10,352)],[(13,192)],[(2,7348)]],[[(3,7348)],[(11,333)],[(4,7348)],[(5,7348)],[(8,1553)],[(6,7348)],[(9,1553)]]]
private theorem ok1_6_0 : h1c aP6 22 125 16 16 aH6 aG6 0 15 = true := by decide
private def aP7 : LN := [0,1,2,5,6,10]
private def aH7 : L1M := [[[(6,90),(7,217)],[(0,684)],[],[(4,684)],[],[]],[[(1,684)],[(6,77),(7,-161),(8,-121)],[(0,684)],[(2,610)],[(4,610)],[]],[[],[(1,684)],[(6,90),(7,60),(8,209)],[],[(2,684)],[]],[[(5,684)],[(3,610)],[],[(6,-119),(7,-79),(8,161)],[(0,610)],[(4,684)]],[[],[(5,610)],[(3,684)],[(1,610)],[(6,-119),(7,133),(8,-121)],[(2,684)]],[[],[],[],[(5,684)],[(3,684)],[(6,235)]]]
private def aG7 : L1M := [[[(12,725)],[(8,859)],[(3,14667)],[(11,812)],[(1,14719)],[(4,14667)],[(3,1541),(16,614)],[(6,863)]],[[(1,6592),(19,345)],[(2,6593),(18,346)],[(0,14720)],[(14,690)],[(2,14718)],[(7,863)],[(5,14667)],[(4,1541),(15,648)]],[[(0,6592),(20,274)],[(9,847)],[(5,1541),(17,614)],[(10,847)],[(13,718)]]]
private theorem ok1_7_0 : h1c aP7 69 500 16 16 aH7 aG7 0 21 = true := by decide
private def aP8 : LN := [0,3,4,5,6,10]
private def aH8 : L1M := [[[(8,344)],[],[(3,1003)],[(4,825)],[(1,1003)],[]],[[],[(8,343)],[(2,1003)],[(6,918)],[],[]],[[(2,1003)],[(3,1003)],[(8,-342)],[(1,852)],[(6,678)],[]],[[(5,825)],[(7,918)],[(0,852)],[(8,131)],[(2,966)],[(4,966)]],[[(0,1003)],[],[(7,678)],[(3,966)],[(8,-344)],[]],[[],[],[],[(5,966)],[],[(8,-343)]]]
private def aG8 : L1M := [[[(14,426)],[(4,9938)],[(18,384)],[(6,4547),(7,544)],[(9,485)],[(0,11356)],[(10,475)],[(20,322)]],[[(8,488)],[(1,11356)],[(2,11354)],[(4,232),(12,464)],[(1,5148),(16,422)],[(6,6321)],[(3,9942)],[(0,2559),(19,328)]],[[(13,427)],[(17,407)],[(15,426)],[(5,9938)],[(11,475)]]]
private theorem ok1_8_0 : h1c aP8 131 1000 16 8 aH8 aG8 0 21 = true := by decide
private def aP9 : LN := [0,2,5,6,7,10]
private def aH9 : L1M := [[[(10,-700),(11,888)],[(8,3599)],[(0,3795)],[],[],[]],[[(9,3599)],[(10,-1117),(11,-178)],[(6,1581)],[(4,3647)],[(0,3852)],[]],[[(1,3795)],[(7,1581)],[(10,235),(11,-745)],[(2,3707)],[(8,1518)],[(0,3766)]],[[],[(5,3647)],[(3,3707)],[(10,-265),(11,134)],[(2,3725)],[(4,3686)]],[[],[(1,3852)],[(9,1518)],[(3,3725)],[(10,1131)],[(6,3599)]],[[],[],[(1,3766)],[(5,3686)],[(7,3599)],[(10,548),(11,989)]]]
private def aG9 : L1M := [[[(10,992)],[(18,839)],[(17,888)],[(2,41225)],[(0,42893)],[(3,40929)],[(15,965)],[(0,37858),(4,1405)]],[[(7,1095)],[(11,983)],[(1,42888)],[(3,6543),(12,975)],[(19,553)],[(1,37519),(5,1358)],[(13,973)],[(1,8778),(5,231),(20,251)]],[[(16,892)],[(8,1026)],[(14,972)],[(6,1105)],[(9,996)]]]
private theorem ok1_9_0 : h1c aP9 171 1000 64 8 aH9 aG9 0 21 = true := by decide
private def aP10 : LN := [1,2,3,5,6,10,11]
private def aH10 : L1M := [[[(10,-364),(13,13)],[(4,1016)],[],[(0,1018)],[(6,823)],[(11,157)],[]],[[(5,1016)],[(10,356),(13,74)],[(4,1016)],[(8,721)],[(0,883)],[(2,285)],[(11,317)]],[[],[(5,1016)],[(10,-364),(13,5)],[],[(8,919)],[],[(2,1017)]],[[(1,1018)],[(9,721)],[],[(10,365)],[(4,928)],[(6,1006)],[]],[[(7,823)],[(1,883)],[(9,919)],[(5,928)],[(10,-161),(13,-118)],[(0,926)],[(6,977)]],[[(12,157)],[(3,285)],[],[(7,1006)],[(1,926)],[(10,-302),(13,203)],[(4,1010)]],[[],[(12,317)],[(3,1017)],[],[(7,977)],[(5,1010)],[(10,361),(13,-47)]]]
private def aG10 : L1M := [[[(17,452)],[(27,224)],[(4,9937)],[(26,268)],[(6,4628),(10,542)],[(5,9907)],[(1,11516)],[(4,-106),(13,471)]],[[(24,355)],[(6,5705)],[(0,4917),(18,438)],[(1,10805),(7,644)],[(2,9299),(8,608)],[(15,462)],[(0,11520)],[(19,431)]],[[(2,10075)],[(20,419)],[(22,410)],[(5,3584),(23,401)],[(11,533)],[(3,9942)],[(1,2445),(7,-2),(21,411)],[(3,1646),(25,302)]],[[(12,515)],[(14,469)],[(9,564)],[(16,461)]]]
private theorem ok1_10_0 : h1c aP10 117 1000 16 8 aH10 aG10 0 7 = true := by decide
private theorem ok1_10_7 : h1c aP10 117 1000 16 8 aH10 aG10 7 7 = true := by decide
private theorem ok1_10_14 : h1c aP10 117 1000 16 8 aH10 aG10 14 7 = true := by decide
private theorem ok1_10_21 : h1c aP10 117 1000 16 8 aH10 aG10 21 7 = true := by decide
private def aP11 : LN := [0,1,3,5,6,10]
private def aH11 : L1M := [[[(8,296)],[(6,568)],[(5,951)],[(0,966)],[],[]],[[(7,568)],[(8,296)],[(4,951)],[(2,555)],[(0,972)],[]],[[(4,951)],[(5,951)],[(8,-158)],[],[],[]],[[(1,966)],[(3,555)],[],[(8,-257)],[(6,599)],[(0,966)]],[[],[(1,972)],[],[(7,599)],[(8,-295)],[(2,972)]],[[],[],[],[(1,966)],[(3,972)],[(8,295)]]]
private def aG11 : L1M := [[[(14,426)],[(6,7577)],[(17,385)],[(11,468)],[(0,11005)],[(4,9937)],[(15,426)],[(18,385)]],[[(0,8942),(8,518)],[(16,413)],[(5,9937)],[(6,2020),(20,331)],[(2,10234)],[(3,10196)],[(1,10765)],[(4,1170),(12,439)]],[[(5,7337),(7,683)],[(13,431)],[(9,468)],[(19,364)],[(10,468)]]]
private theorem ok1_11_0 : h1c aP11 161 1000 16 8 aH11 aG11 0 21 = true := by decide
private def aP12 : LN := [0,2,3,5,10,11]
private def aH12 : L1M := [[[(8,-81)],[(2,662)],[(3,662)],[(4,653)],[],[]],[[(3,662)],[(8,192)],[(6,171)],[],[(0,677)],[]],[[(2,662)],[(7,171)],[(8,192)],[],[],[(0,677)]],[[(5,653)],[],[],[(8,55)],[(4,658)],[]],[[],[(1,677)],[],[(5,658)],[(8,-192)],[(6,620)]],[[],[],[(1,677)],[],[(7,620)],[(8,-192)]]]
private def aG12 : L1M := [[[(6,2794),(16,675)],[(18,306)],[(19,306)],[(15,687)],[(4,14441)],[(5,14441)],[(11,711)],[(6,13515)]],[[(2,14529)],[(8,850)],[(0,15342)],[(12,711)],[(3,14529)],[(0,15339),(20,299)],[(9,850)],[(4,2919),(10,805)]],[[(17,491)],[(1,14897)],[(13,711)],[(7,908)],[(14,711)]]]
private theorem ok1_12_0 : h1c aP12 87 500 16 16 aH12 aG12 0 21 = true := by decide
private def aP13 : LN := [0,5,6,7,8,9,10]
private def aH13 : L1M := [[[(14,21),(15,-374),(16,50),(17,74),(18,128)],[(4,902)],[(6,879)],[(10,879)],[(8,879)],[(12,879)],[]],[[(5,902)],[(14,-102),(15,-77),(16,-123),(17,-184),(18,-315)],[(0,906),(19,-42)],[(1,906),(20,-42)],[(2,906),(21,-42)],[(3,906),(22,42)],[(4,902)]],[[(7,879)],[(3,906),(22,-42)],[(14,-88),(15,25),(16,-152),(17,-180),(18,318)],[(0,903),(19,-30)],[(1,903),(20,30)],[(2,907)],[(12,879)]],[[(11,879)],[(2,906),(21,42)],[(3,903),(22,-30)],[(14,406)],[(0,907)],[(1,903),(20,-30)],[(8,879)]],[[(9,879)],[(1,906),(20,42)],[(2,903),(21,-30)],[(3,907)],[(14,-127),(15,27),(16,-120),(17,365)],[(0,903),(19,30)],[(10,879)]],[[(13,879)],[(0,906),(19,42)],[(1,907)],[(2,903),(21,30)],[(3,903),(22,30)],[(14,-88),(15,25),(16,395)],[(6,879)]],[[],[(5,902)],[(13,879)],[(9,879)],[(11,879)],[(7,879)],[(14,21),(15,405)]]]
private def aG13 : L1M := [[[(11,414)],[(1,490)],[(25,324)],[(22,336)],[(15,385)],[(24,331)],[(0,10929)],[(0,66),(2,-116),(4,-113),(14,387)]],[[(6,-59),(9,-46),(27,301)],[(12,-63),(16,-50),(26,322)],[(5,-52),(8,-53),(21,345)],[(10,-62),(13,-49),(20,345)],[(3,476)],[(12,56),(16,385)],[(5,53),(8,430)],[(10,415)]],[[(0,1091),(2,477)],[(18,380)],[(10,55),(13,398)],[(0,1091),(2,24),(4,461)],[(6,433)],[(23,336)],[(6,53),(9,426)],[(12,406)]],[[(17,382)],[(5,436)],[(19,380)],[(7,430)]]]
private theorem ok1_13_0 : h1c aP13 9 200 32 8 aH13 aG13 0 7 = true := by decide
private theorem ok1_13_7 : h1c aP13 9 200 32 8 aH13 aG13 7 7 = true := by decide
private theorem ok1_13_14 : h1c aP13 9 200 32 8 aH13 aG13 14 7 = true := by decide
private theorem ok1_13_21 : h1c aP13 9 200 32 8 aH13 aG13 21 7 = true := by decide
private def aP14 : LN := [0,1,4,5,6,7,10]
private def aH14 : L1M := [[[(14,-115),(15,-312)],[(2,926)],[(3,928)],[(4,803)],[(1,852)],[(10,799)],[]],[[(3,926)],[(14,-34),(15,361)],[(9,712)],[(12,764)],[(4,827)],[(1,906)],[]],[[(2,928)],[(8,712)],[(14,235),(15,277)],[(1,929)],[(10,763)],[(6,790)],[]],[[(5,803)],[(13,764)],[(0,929)],[(14,-302),(15,-160)],[(2,883)],[(8,802)],[(4,926)]],[[(0,852)],[(5,827)],[(11,763)],[(3,883)],[(14,306),(15,194)],[(2,928)],[(12,798)]],[[(11,799)],[(0,906)],[(7,790)],[(9,802)],[(3,928)],[(14,-227),(15,-224)],[(6,911)]],[[],[],[],[(5,926)],[(13,798)],[(7,911)],[(14,363)]]]
private def aG14 : L1M := [[[(4,-1171),(24,418)],[(27,274)],[(17,453)],[(5,1525),(13,468)],[(3,3865),(7,560)],[(6,1383)],[(0,10063)],[(16,455)]],[[(4,4387)],[(3,5205),(7,-119),(25,413)],[(6,663),(8,549)],[(15,460)],[(1,9874)],[(23,420)],[(19,451)],[(5,2305)]],[[(3,5550)],[(2,9219)],[(0,962),(12,470)],[(1,3408),(9,548)],[(11,472)],[(20,437)],[(11,-61),(14,466)],[(26,371)]],[[(22,432)],[(2,1382),(18,452)],[(10,483)],[(21,434)]]]
private theorem ok1_14_0 : h1c aP14 17 200 32 8 aH14 aG14 0 7 = true := by decide
private theorem ok1_14_7 : h1c aP14 17 200 32 8 aH14 aG14 7 7 = true := by decide
private theorem ok1_14_14 : h1c aP14 17 200 32 8 aH14 aG14 14 7 = true := by decide
private theorem ok1_14_21 : h1c aP14 17 200 32 8 aH14 aG14 21 7 = true := by decide
private def aP15 : LN := [0,2,5,6]
private def aH15 : L1M := [[[],[],[],[]],[[],[],[],[]],[[],[],[],[]],[[],[],[],[]]]
private def aG15 : L1M := [[[(6,107)],[(0,3509)],[(1,3509)],[(2,3509)],[(7,107)],[(3,3509)],[(4,3509)],[(8,107)]],[[(5,3509)],[(9,107)]]]
private theorem ok1_15_0 : h1c aP15 31 125 16 8 aH15 aG15 0 10 = true := by decide
private def aP16 : LN := [0,1,5,6,7,8,9,10]
private def aH16 : L1M := [[[(14,-225),(15,-39),(16,60),(17,-208),(19,72)],[(1,750)],[(4,712)],[(12,700)],[(6,684)],[(8,694)],[(11,704)],[]],[[(0,750)],[(14,323)],[(11,694)],[(4,684)],[(12,700)],[(6,712)],[(8,704)],[]],[[(5,712)],[(10,694)],[(14,24),(15,321)],[(1,716)],[(3,714)],[(2,716)],[(0,714)],[(4,709)]],[[(13,700)],[(5,684)],[(0,716)],[(14,67),(15,-96),(16,-89),(17,5),(18,-144),(19,242)],[(1,713)],[(3,714)],[(2,714)],[(11,701)]],[[(7,684)],[(13,700)],[(2,714)],[(0,713)],[(15,-74),(16,309)],[(1,716)],[(3,714)],[(8,701)]],[[(9,694)],[(7,712)],[(3,716)],[(2,714)],[(0,716)],[(14,-55),(15,-81),(16,-114),(17,-78),(18,-136),(19,-237)],[(1,714)],[(6,709)]],[[(10,704)],[(9,704)],[(1,714)],[(3,714)],[(2,714)],[(0,714)],[(14,-21),(15,-70),(16,-103),(17,40),(18,285)],[(12,687)]],[[],[],[(5,709)],[(10,701)],[(9,701)],[(7,709)],[(13,687)],[(14,-114),(15,-32),(16,-14),(17,301)]]]
private def aG16 : L1M := [[[(22,366)],[(32,269)],[(13,-22),(15,418)],[(23,-3),(31,295)],[(20,377)],[(26,340)],[(10,483)],[(1,8213)]],[[(24,354)],[(23,358)],[(20,-255),(34,223)],[(26,-3),(33,224)],[(10,-20),(19,393)],[(13,447)],[(0,8215)],[(1,112),(9,23),(11,14),(17,397)]],[[(0,819),(8,40),(12,466)],[(4,746)],[(2,804)],[(3,261),(6,623)],[(30,303)],[(4,256),(5,327),(16,412)],[(2,246),(7,327),(21,377)],[(3,760)]],[[(1,773),(9,541)],[(27,321)],[(3,251),(6,347),(18,397)],[(1,819),(9,42),(11,468)],[(0,773),(8,574)],[(25,348)],[(0,112),(8,22),(12,14),(14,419)],[(4,266),(5,655)]],[[(29,306)],[(2,351),(7,598)],[(35,198)],[(28,307)]]]
private theorem ok1_16_0 : h1c aP16 21 500 16 8 aH16 aG16 0 6 = true := by decide
private theorem ok1_16_6 : h1c aP16 21 500 16 8 aH16 aG16 6 6 = true := by decide
private theorem ok1_16_12 : h1c aP16 21 500 16 8 aH16 aG16 12 6 = true := by decide
private theorem ok1_16_18 : h1c aP16 21 500 16 8 aH16 aG16 18 6 = true := by decide
private theorem ok1_16_24 : h1c aP16 21 500 16 8 aH16 aG16 24 6 = true := by decide
private theorem ok1_16_30 : h1c aP16 21 500 16 8 aH16 aG16 30 6 = true := by decide
private def aP17 : LN := [0,2,3,5,6,7,10]
private def aH17 : L1M := [[[(12,156),(13,-163),(14,-118),(15,358)],[(2,1002)],[(3,1022)],[(6,1017)],[],[(10,1010)],[]],[[(3,1002)],[(12,100),(13,33),(14,427)],[(0,1056)],[(4,974)],[(8,1014)],[(6,980)],[]],[[(2,1022)],[(1,1056)],[(12,-128),(13,70),(14,-331),(15,-249)],[(10,966)],[(4,1011)],[(8,967)],[]],[[(7,1017)],[(5,974)],[(11,966)],[(12,3),(13,438)],[(0,1008)],[(2,1049)],[(6,981)]],[[],[(9,1014)],[(5,1011)],[(1,1008)],[(12,94),(13,-119),(14,-165),(15,371)],[(0,1011)],[(8,960)]],[[(11,1010)],[(7,980)],[(9,967)],[(3,1049)],[(1,1011)],[(12,-171),(13,-336),(14,70),(15,-214)],[(4,1019)]],[[],[],[],[(7,981)],[(9,960)],[(5,1019)],[(12,440)]]]
private def aG17 : L1M := [[[(13,-11),(14,503)],[(24,431)],[(8,539)],[(16,497)],[(3,9985)],[(15,502)],[(2,10713)],[(19,475)]],[[(13,503)],[(15,62),(17,484)],[(10,515)],[(4,639)],[(1,10859)],[(12,512)],[(10,-289),(26,393)],[(4,-31),(25,406)]],[[(16,68),(21,464)],[(0,11435)],[(2,315),(18,477)],[(27,369)],[(1,1109),(5,615)],[(23,454)],[(1,596),(5,-53),(20,473)],[(0,1001),(6,550)]],[[(7,546)],[(11,513)],[(9,527)],[(22,463)]]]
private theorem ok1_17_0 : h1c aP17 57 1000 16 8 aH17 aG17 0 7 = true := by decide
private theorem ok1_17_7 : h1c aP17 57 1000 16 8 aH17 aG17 7 7 = true := by decide
private theorem ok1_17_14 : h1c aP17 57 1000 16 8 aH17 aG17 14 7 = true := by decide
private theorem ok1_17_21 : h1c aP17 57 1000 16 8 aH17 aG17 21 7 = true := by decide
private def aP18 : LN := [2,5,6,7,10]
private def aH18 : L1M := [[[(12,183),(13,34),(14,35)],[(6,616)],[(0,659)],[(4,516),(8,336)],[]],[[(7,616)],[(12,189)],[(1,659)],[],[(4,616)]],[[(2,659)],[(3,659)],[(12,-73),(13,-14)],[(1,659)],[(0,659)]],[[(5,516),(9,336)],[],[(3,659)],[(12,177),(13,68)],[(6,516),(10,336)]],[[],[(5,616)],[(2,659)],[(7,516),(11,336)],[(12,183),(13,34),(14,-35)]]]
private def aG18 : L1M := [[[(10,701)],[(3,1998)],[(6,845)],[(1,2022)],[(0,14102)],[(9,728)],[(8,833)],[(0,14097),(13,25),(14,341)]],[[(4,1998)],[(0,2822),(13,546)],[(5,856)],[(7,845)],[(12,686)],[(2,2022)],[(11,701)]]]
private theorem ok1_18_0 : h1c aP18 22 125 32 16 aH18 aG18 0 15 = true := by decide
private def aP19 : LN := [2,3,5,10]
private def aH19 : L1M := [[[],[],[],[]],[[],[],[],[]],[[],[],[],[]],[[],[],[],[]]]
private def aG19 : L1M := [[[(6,107)],[(0,3509)],[(1,3509)],[(2,3509)],[(7,107)],[(3,3509)],[(4,3509)],[(8,107)]],[[(5,3509)],[(9,107)]]]
private theorem ok1_19_0 : h1c aP19 31 125 16 8 aH19 aG19 0 10 = true := by decide
private def aP20 : LN := [1,2,3,5,10,11]
private def aH20 : L1M := [[[(6,72),(7,-10),(8,61)],[(0,327),(9,39)],[],[],[(4,326)],[]],[[(1,327),(10,39)],[(6,-33),(8,-12)],[(0,327),(9,39)],[],[(2,231),(13,23)],[(4,231),(11,23)]],[[],[(1,327),(10,39)],[(6,95)],[],[],[(2,326)]],[[],[],[],[],[],[]],[[(5,326)],[(3,231),(14,23)],[],[],[(6,-14),(7,86)],[(0,332)]],[[],[(5,231),(12,23)],[(3,326)],[],[(1,332)],[(6,-20),(7,-84),(8,-12),(15,5)]]]
private def aG20 : L1M := [[[(17,158)],[(20,108)],[(7,3552)],[(2,3674)],[(13,362)],[(0,3697)],[(7,704),(16,162)],[(19,123)]],[[(3,3674)],[(0,2498),(9,548)],[(1,2498),(11,507)],[(18,154)],[(4,3674)],[(1,3697)],[(12,368)],[(8,775)]],[[(5,3674)],[(6,3674)],[(14,340)],[(10,525)],[(15,336)]]]
private theorem ok1_20_0 : h1c aP20 22 125 16 8 aH20 aG20 0 21 = true := by decide
private def aP21 : LN := [1,3,5,6,10]
private def aH21 : L1M := [[[],[],[(0,305)],[(1,305)],[]],[[],[],[],[],[]],[[(2,305)],[],[],[],[(1,301),(4,48)]],[[(3,305)],[],[],[],[(0,301),(5,48)]],[[],[],[(3,301),(6,48)],[(2,301),(7,48)],[]]]
private def aG21 : L1M := [[[(10,107)],[(0,3509)],[(8,639)],[(9,639)],[(1,3509)],[(11,107)],[(2,3509)],[(3,3509)]],[[(4,3509)],[(12,107)],[(1,2640),(5,2312)],[(6,651)],[(13,107)],[(7,651)],[(14,107)]]]
private theorem ok1_21_0 : h1c aP21 31 125 16 8 aH21 aG21 0 15 = true := by decide
private def aP22 : LN := [1,2,3,5,6,7,10]
private def aH22 : L1M := [[[(10,512)],[(2,1437)],[(8,803)],[(0,1437)],[(6,1157)],[],[]],[[(3,1437)],[(10,-512)],[(2,1437)],[(4,1083)],[(0,1285)],[(6,1083)],[]],[[(9,803)],[(3,1437)],[(10,512)],[],[(4,1157)],[(0,1437)],[]],[[(1,1437)],[(5,1083)],[],[(10,-512)],[(2,1361)],[(8,-42),(11,209)],[(6,1241)]],[[(7,1157)],[(1,1285)],[(5,1157)],[(3,1361)],[(10,451)],[(2,1361)],[(0,1426)]],[[],[(7,1083)],[(1,1437)],[(9,-42),(12,209)],[(3,1361)],[(10,-512)],[(4,1241)]],[[],[],[],[(7,1241)],[(1,1426)],[(5,1241)],[(10,-512)]]]
private def aG22 : L1M := [[[(14,647)],[(23,587)],[(4,10725)],[(24,587)],[(5,5459),(19,633)],[(0,16268)],[(1,16268)],[(4,-203),(21,615)]],[[(25,587)],[(5,6886)],[(0,6981),(8,185),(9,737)],[(6,6886)],[(3,14055)],[(15,647)],[(0,16246),(8,862)],[(6,5459),(20,633)]],[[(26,587)],[(2,16268)],[(16,647)],[(1,4807),(10,674)],[(3,12822),(7,5227)],[(12,649)],[(3,1963),(7,-25),(27,569)],[(2,4807),(11,674)]],[[(22,615)],[(17,647)],[(13,649)],[(18,647)]]]
private theorem ok1_22_0 : h1c aP22 59 500 32 8 aH22 aG22 0 7 = true := by decide
private theorem ok1_22_7 : h1c aP22 59 500 32 8 aH22 aG22 7 7 = true := by decide
private theorem ok1_22_14 : h1c aP22 59 500 32 8 aH22 aG22 14 7 = true := by decide
private theorem ok1_22_21 : h1c aP22 59 500 32 8 aH22 aG22 21 7 = true := by decide
private def aP23 : LN := [0,1,5,6]
private def aH23 : L1M := [[[],[(0,305)],[(1,305)],[]],[[(2,305)],[],[],[(1,301),(4,48)]],[[(3,305)],[],[],[(0,301),(5,48)]],[[],[(3,301),(6,48)],[(2,301),(7,48)],[]]]
private def aG23 : L1M := [[[(6,107)],[(4,639)],[(5,639)],[(0,3509)],[(7,107)],[(0,2640),(1,2312)],[(2,651)],[(8,107)]],[[(3,651)],[(9,107)]]]
private theorem ok1_23_0 : h1c aP23 31 125 16 8 aH23 aG23 0 10 = true := by decide
private def aP24 : LN := [0,1,2,3,4,5,10,15]
private def aH24 : L1M := [[[(16,58),(17,459)],[(13,1013),(24,52)],[(12,1013),(26,-52)],[(15,1013),(25,52)],[(14,1013),(27,-52)],[(2,973),(22,109)],[(1,1058)],[(0,969)]],[[(14,1013),(27,52)],[(16,92),(17,-110),(18,-126),(19,-234),(20,351)],[(13,1009),(24,44)],[(12,1009),(26,44)],[(15,1015)],[],[(5,990)],[(8,1017)]],[[(15,1013),(25,-52)],[(14,1009),(27,44)],[(16,92),(17,-110),(18,-188),(19,-188),(20,-351)],[(13,1015)],[(12,1009),(26,-44)],[],[(10,990)],[(9,1017)]],[[(12,1013),(26,52)],[(15,1009),(25,44)],[(14,1015)],[(16,92),(17,-110),(18,440)],[(13,1009),(24,-44)],[],[(7,990)],[(4,1017)]],[[(13,1013),(24,-52)],[(12,1015)],[(15,1009),(25,-44)],[(14,1009),(27,-44)],[(16,92),(17,-110),(18,-126),(19,422)],[],[(11,990)],[(6,1017)]],[[(3,973),(23,109)],[],[],[],[],[(16,464)],[(2,1053)],[(1,1057)]],[[(0,1058)],[(6,990)],[(4,990)],[(9,990)],[(8,990)],[(3,1053)],[(16,-265),(17,-260),(21,-225)],[(2,952),(22,34)]],[[(1,969)],[(11,1017)],[(7,1017)],[(10,1017)],[(5,1017)],[(0,1057)],[(3,952),(23,34)],[(16,-369),(17,148),(21,237)]]]
private def aG24 : L1M := [[[(4,-50),(11,231),(16,269),(34,403)],[(7,634)],[(8,634)],[(9,634)],[(10,634)],[(22,-57),(33,410)],[(21,531)],[(32,418)]],[[(8,-82),(24,511)],[(9,-5),(26,-35),(28,479)],[(10,-5),(25,-35),(30,468)],[(4,1434),(11,607)],[(0,10993)],[(17,570)],[(12,598)],[(10,-82),(25,507)]],[[(4,1434),(11,-74),(16,586)],[(7,-5),(23,-34),(27,495)],[(1,10993)],[(18,570)],[(13,598)],[(7,-82),(23,525)],[(8,-5),(24,-35),(29,468)],[(2,10993)]],[[(19,570)],[(14,598)],[(9,-82),(26,503)],[(3,10993)],[(20,570)],[(15,598)],[(21,-137),(31,438)],[(32,-94),(35,347)]],[[(5,2286)],[(5,1206),(6,688)],[(4,3066)],[(22,527)]]]
private theorem ok1_24_0 : h1c aP24 9 250 32 8 aH24 aG24 0 6 = true := by decide
private theorem ok1_24_6 : h1c aP24 9 250 32 8 aH24 aG24 6 6 = true := by decide
private theorem ok1_24_12 : h1c aP24 9 250 32 8 aH24 aG24 12 6 = true := by decide
private theorem ok1_24_18 : h1c aP24 9 250 32 8 aH24 aG24 18 6 = true := by decide
private theorem ok1_24_24 : h1c aP24 9 250 32 8 aH24 aG24 24 6 = true := by decide
private theorem ok1_24_30 : h1c aP24 9 250 32 8 aH24 aG24 30 6 = true := by decide
private def aP25 : LN := [0,1,2,3,4,6,10,15]
private def aH25 : L1M := [[[(18,328),(19,-240),(20,-410),(21,-55)],[(10,1283),(22,-87)],[(8,1282),(25,90)],[(9,1283),(24,-83)],[(11,1283),(23,94)],[],[(7,1262)],[(6,1297)]],[[(11,1283),(23,-87)],[(18,-306),(19,-145),(20,-12),(21,471)],[(10,1273),(22,-69)],[(8,1273),(25,-68)],[(9,1287)],[(4,1322)],[(1,1371)],[(17,1121)]],[[(9,1282),(24,90)],[(11,1273),(23,-69)],[(18,-419),(19,8),(20,-81),(21,-393)],[(10,1287)],[(8,1273),(25,76)],[(2,1346)],[(13,1206)],[(14,1241)]],[[(8,1283),(25,-83)],[(9,1273),(24,-68)],[(11,1287)],[(18,244),(19,-166),(20,498)],[(10,1273),(22,73)],[],[(15,1246)],[(12,1277)]],[[(10,1283),(22,94)],[(8,1287)],[(9,1273),(24,76)],[(11,1273),(23,73)],[(18,149),(19,561)],[],[(16,1172)],[(0,1315)]],[[],[(5,1322)],[(3,1346)],[],[],[(18,581)],[(2,1217)],[(1,1343)]],[[(6,1262)],[(0,1371)],[(12,1206)],[(14,1246)],[(17,1172)],[(3,1217)],[(18,152),(19,308),(20,62),(21,-464)],[(4,1087)]],[[(7,1297)],[(16,1121)],[(15,1241)],[(13,1277)],[(1,1315)],[(0,1343)],[(5,1087)],[(18,-403),(19,-180),(20,16),(21,346)]]]
private def aG25 : L1M := [[[(3,22),(4,94),(8,14),(19,637)],[(6,810)],[(5,810)],[(10,-51),(16,673)],[(14,-249),(20,-83),(29,569)],[(2,13299)],[(15,674)],[(7,767)]],[[(5,-136),(23,612)],[(10,717)],[(14,683)],[(3,2218),(4,34),(8,746)],[(30,546)],[(21,624)],[(17,659)],[(14,9),(20,628)]],[[(3,2639),(4,829)],[(6,15),(12,703)],[(11,711)],[(28,70),(35,459)],[(33,506)],[(6,-80),(12,11),(13,697)],[(5,-217),(23,-38),(26,594)],[(1,13531)]],[[(24,607)],[(34,504)],[(10,9),(16,-327),(32,518)],[(0,13790)],[(18,641)],[(9,718)],[(28,578)],[(17,-285),(31,530)]],[[(27,590)],[(25,603)],[(3,9239)],[(0,-1185),(22,623)]]]
private theorem ok1_25_0 : h1c aP25 1 25 128 8 aH25 aG25 0 6 = true := by decide
private theorem ok1_25_6 : h1c aP25 1 25 128 8 aH25 aG25 6 6 = true := by decide
private theorem ok1_25_12 : h1c aP25 1 25 128 8 aH25 aG25 12 6 = true := by decide
private theorem ok1_25_18 : h1c aP25 1 25 128 8 aH25 aG25 18 6 = true := by decide
private theorem ok1_25_24 : h1c aP25 1 25 128 8 aH25 aG25 24 6 = true := by decide
private theorem ok1_25_30 : h1c aP25 1 25 128 8 aH25 aG25 30 6 = true := by decide
private def aP26 : LN := [1,2,4,5,7,10,11]
private def aH26 : L1M := [[[(18,-22),(19,269)],[(6,350),(16,355)],[(4,712)],[(9,467)],[(3,707)],[(12,632)],[]],[[(7,350),(17,355)],[(18,270)],[(5,712)],[(1,707)],[(8,467)],[],[(12,429),(14,464)]],[[(5,712)],[(4,712)],[(18,-183),(19,-199)],[(3,630)],[(1,630)],[],[]],[[(11,467)],[(2,707)],[(0,630)],[(18,-153),(19,187)],[(5,651)],[(8,633)],[(3,722)]],[[(0,707)],[(10,467)],[(2,630)],[(4,651)],[(18,199),(19,-137)],[(1,722)],[(9,633)]],[[(13,632)],[],[],[(10,633)],[(2,722)],[(18,-250),(19,101)],[(6,649)]],[[],[(13,429),(15,464)],[],[(0,722)],[(11,633)],[(7,649)],[(18,121),(19,-241)]]]
private def aG26 : L1M := [[[(17,684)],[(3,10519)],[(9,807)],[(4,9784)],[(27,219)],[(8,3692)],[(0,16399),(15,705)],[(18,673)]],[[(10,777)],[(24,297)],[(5,9782)],[(0,16414)],[(7,3698)],[(3,246),(21,587)],[(5,6023),(25,293)],[(4,6022),(26,258)]],[[(1,14891)],[(2,14888)],[(2,1965),(23,556)],[(0,6798),(15,147),(20,588)],[(19,673)],[(12,718)],[(1,1965),(22,560)],[(11,721)]],[[(16,689)],[(13,710)],[(6,6867)],[(14,706)]]]
private theorem ok1_26_0 : h1c aP26 13 125 32 16 aH26 aG26 0 7 = true := by decide
private theorem ok1_26_7 : h1c aP26 13 125 32 16 aH26 aG26 7 7 = true := by decide
private theorem ok1_26_14 : h1c aP26 13 125 32 16 aH26 aG26 14 7 = true := by decide
private theorem ok1_26_21 : h1c aP26 13 125 32 16 aH26 aG26 21 7 = true := by decide
private def aP27 : LN := [1,3,4,5,6,10]
private def aH27 : L1M := [[[(10,-114)],[(7,936)],[(6,936)],[(2,902)],[(4,902)],[]],[[(6,936)],[(10,273)],[(8,258)],[(0,959)],[],[]],[[(7,936)],[(9,258)],[(10,273)],[],[(0,959)],[]],[[(3,902)],[(1,959)],[],[(10,-273)],[(8,809)],[(4,959)]],[[(5,902)],[],[(1,959)],[(9,809)],[(10,-273)],[(2,959)]],[[],[],[],[(5,959)],[(3,959)],[(10,273)]]]
private def aG27 : L1M := [[[(4,1993),(14,423)],[(15,418)],[(16,418)],[(12,454)],[(13,454)],[(1,10598)],[(7,460)],[(4,9501)]],[[(17,390)],[(0,10857)],[(2,9939)],[(8,460)],[(0,10842),(5,570)],[(18,390)],[(3,9939)],[(9,460)]],[[(1,3840),(6,520)],[(19,390)],[(10,460)],[(20,390)],[(11,460)]]]
private theorem ok1_27_0 : h1c aP27 173 1000 16 8 aH27 aG27 0 21 = true := by decide
private def aP28 : LN := [0,2,4,5,10,11]
private def aH28 : L1M := [[[(10,192)],[(2,661)],[(9,171)],[(6,649)],[],[(1,677)]],[[(3,661)],[(10,-80)],[(2,661)],[],[],[]],[[(8,171)],[(3,661)],[(10,192)],[(4,649)],[(1,677)],[]],[[(7,649)],[],[(5,649)],[],[(6,649),(13,11)],[(4,649),(11,11)]],[[],[],[(0,677)],[(7,649),(14,11)],[(10,-192)],[(8,620)]],[[(0,677)],[],[],[(5,649),(12,11)],[(9,620)],[(10,-192)]]]
private def aG28 : L1M := [[[(15,711)],[(13,820)],[(4,13515)],[(5,926)],[(0,15342)],[(11,850)],[(4,2844),(19,463)],[(14,820)]],[[(1,14714)],[(2,14445)],[(3,14445)],[(16,711)],[(6,926)],[(12,850)],[(0,15339),(10,10),(20,299)],[(0,3030),(10,872)]],[[(8,892)],[(9,892)],[(17,711)],[(7,908)],[(18,711)]]]
private theorem ok1_28_0 : h1c aP28 87 500 16 16 aH28 aG28 0 21 = true := by decide
private def aP29 : LN := [0,4,5,6,7,10,11]
private def aH29 : L1M := [[[(12,13),(13,181)],[(0,469)],[(3,405)],[(5,436)],[(7,416)],[],[]],[[(1,469)],[(12,-16),(13,-181)],[(5,458)],[(7,403)],[(10,401)],[],[]],[[(4,405)],[(2,458)],[(12,125),(13,116)],[(1,448)],[],[(3,458)],[(5,405)]],[[(2,436)],[(6,403)],[(0,448)],[(12,-133),(13,-123)],[(1,454)],[(8,403)],[(3,436)]],[[(6,416)],[(11,401)],[],[(0,454)],[(12,78),(13,73)],[(10,401)],[(8,416)]],[[],[],[(4,458)],[(9,403)],[(11,401)],[(12,-181),(13,-3)],[(1,469)]],[[],[],[(2,405)],[(4,436)],[(9,416)],[(0,469)],[(12,181)]]]
private def aG29 : L1M := [[[(20,226)],[(21,217)],[(9,302)],[(4,1621),(8,303)],[(27,99)],[(0,4935)],[(1,4866)],[(23,213)]],[[(13,275)],[(9,-85),(15,254)],[(4,2291)],[(2,4852)],[(0,4919),(6,397)],[(0,501),(6,20),(22,215)],[(1,1485),(24,206)],[(3,4653)]],[[(14,270)],[(10,301)],[(3,39),(19,238)],[(12,276)],[(10,-85),(18,241)],[(5,1624),(7,307)],[(2,1161),(11,284)],[(5,2288)]],[[(25,154)],[(17,247)],[(26,143)],[(16,249)]]]
private theorem ok1_29_0 : h1c aP29 17 200 16 8 aH29 aG29 0 7 = true := by decide
private theorem ok1_29_7 : h1c aP29 17 200 16 8 aH29 aG29 7 7 = true := by decide
private theorem ok1_29_14 : h1c aP29 17 200 16 8 aH29 aG29 14 7 = true := by decide
private theorem ok1_29_21 : h1c aP29 17 200 16 8 aH29 aG29 21 7 = true := by decide
private def aP30 : LN := [1,4,5,6,7,10,11]
private def aH30 : L1M := [[[(12,15),(13,401)],[(6,998)],[(8,875)],[(4,981)],[(2,983)],[],[]],[[(7,998)],[(12,41),(13,-162),(14,365)],[(2,1025)],[],[(10,897)],[],[]],[[(9,875)],[(3,1025)],[(12,-159),(14,-311)],[(0,987)],[(7,870)],[(4,998)],[(2,863)]],[[(5,981)],[],[(1,987)],[(12,16),(13,-78),(14,358)],[(0,995)],[(8,928)],[(4,931)]],[[(3,983)],[(11,897)],[(6,870)],[(1,995)],[(12,68),(13,-88),(14,-186)],[(10,885)],[(8,983)]],[[],[],[(5,998)],[(9,928)],[(11,885)],[(12,402)],[(0,1044)]],[[],[],[(3,863)],[(5,931)],[(9,983)],[(1,1044)],[(12,-393),(13,84)]]]
private def aG30 : L1M := [[[(11,468)],[(22,358)],[(5,4605),(8,691)],[(17,413)],[(25,285)],[(1,10891)],[(3,10762)],[(13,460)]],[[(10,514)],[(4,10048)],[(5,4785)],[(2,10829)],[(0,11099)],[(0,1608),(21,362)],[(1,3020),(20,377)],[(3,4038),(15,119),(19,392)]],[[(26,270)],[(6,4006)],[(3,1316),(15,428)],[(18,403)],[(6,2825),(9,585)],[(7,3141),(12,464)],[(2,2720),(23,344)],[(7,3953)]],[[(27,249)],[(16,427)],[(24,301)],[(14,434)]]]
private theorem ok1_30_0 : h1c aP30 89 1000 16 8 aH30 aG30 0 7 = true := by decide
private theorem ok1_30_7 : h1c aP30 89 1000 16 8 aH30 aG30 7 7 = true := by decide
private theorem ok1_30_14 : h1c aP30 89 1000 16 8 aH30 aG30 14 7 = true := by decide
private theorem ok1_30_21 : h1c aP30 89 1000 16 8 aH30 aG30 21 7 = true := by decide
private def aP31 : LN := [0,1,5,6,8,10,11]
private def aH31 : L1M := [[[(14,454)],[(0,1397)],[(2,1395)],[(12,879)],[(8,1237),(17,411)],[(15,438)],[]],[[(1,1397)],[(14,-454)],[(10,879)],[(2,1395)],[(6,1303)],[],[(15,438)]],[[(3,1395)],[(11,879)],[(14,-439)],[(0,985)],[(4,1320)],[(2,1395)],[(12,879)]],[[(13,879)],[(3,1395)],[(1,985)],[(14,439)],[(5,1319),(21,46)],[(10,879)],[(2,1395)]],[[(9,1237),(18,411)],[(7,1303)],[(5,1320)],[(4,1319),(22,46)],[],[(6,1237),(19,411)],[(8,1303)]],[[(16,438)],[],[(3,1395)],[(11,879)],[(7,1237),(20,411)],[(14,454)],[(0,1397)]],[[],[(16,438)],[(13,879)],[(3,1395)],[(9,1303)],[(1,1397)],[(14,-454)]]]
private def aG31 : L1M := [[[(17,652)],[(15,657)],[(23,525)],[(3,9972)],[(7,2524)],[(1,13150)],[(0,15819)],[(18,652)]],[[(3,9934),(12,875)],[(24,525)],[(5,2557)],[(0,15799),(9,65),(14,787)],[(2,13150)],[(1,993),(21,544)],[(0,11145),(9,-46),(14,283),(27,214)],[(11,910)]],[[(25,525)],[(4,9972)],[(2,993),(22,544)],[(10,946)],[(4,9934),(13,875)],[(26,525)],[(0,3529),(9,1076)],[(8,2524)]],[[(6,2557)],[(19,652)],[(16,657)],[(20,652)]]]
private theorem ok1_31_0 : h1c aP31 73 500 32 8 aH31 aG31 0 7 = true := by decide
private theorem ok1_31_7 : h1c aP31 73 500 32 8 aH31 aG31 7 7 = true := by decide
private theorem ok1_31_14 : h1c aP31 73 500 32 8 aH31 aG31 14 7 = true := by decide
private theorem ok1_31_21 : h1c aP31 73 500 32 8 aH31 aG31 21 7 = true := by decide
private def aP32 : LN := [1,3,5,6,7,10]
private def aH32 : L1M := [[[(10,-78),(11,213)],[(6,652)],[(0,698)],[(2,656)],[],[]],[[(7,652)],[(10,-224),(11,-32)],[],[(4,656)],[(0,698)],[]],[[(1,698)],[],[(10,107),(11,-200)],[(8,642)],[(6,127)],[(2,693)]],[[(3,656)],[(5,656)],[(9,642)],[(10,-32),(11,19)],[(8,642)],[(0,654)]],[[],[(1,698)],[(7,127)],[(9,642)],[(10,227)],[(4,693)]],[[],[],[(3,693)],[(1,654)],[(5,693)],[(10,-194),(11,116)]]]
private def aG32 : L1M := [[[(13,653)],[(5,854)],[(10,688)],[(17,395)],[(0,15261)],[(2,14263)],[(9,701)],[(0,15231),(4,920)]],[[(18,383)],[(14,651)],[(1,14265)],[(12,654)],[(2,4053),(20,290)],[(3,14253)],[(11,676)],[(3,3586),(16,618)]],[[(1,4052),(19,329)],[(6,735)],[(15,638)],[(8,705)],[(7,720)]]]
private theorem ok1_32_0 : h1c aP32 73 500 16 16 aH32 aG32 0 21 = true := by decide
private def aP33 : LN := [2,4,5,6,10,11]
private def aH33 : L1M := [[[(8,-171)],[],[],[(6,480)],[],[]],[[],[(8,171)],[(4,480)],[],[],[]],[[],[(5,480)],[(8,-48)],[(0,473)],[(2,480)],[(4,411)]],[[(7,480)],[],[(1,473)],[(8,48)],[(6,411)],[(2,480)]],[[],[],[(3,480)],[(7,411)],[(8,171)],[(0,501)]],[[],[],[(5,411)],[(3,480)],[(1,501)],[(8,-171)]]]
private def aG33 : L1M := [[[(10,1980)],[(0,45385)],[(3,41869)],[(17,303)],[(1,45385)],[(5,39759)],[(11,1980)],[(18,303)]],[[(4,41869)],[(6,39759)],[(2,45385)],[(2,10599),(15,1385)],[(9,2525)],[(19,303)],[(7,19216)],[(1,10599),(16,1385)]],[[(7,19025),(8,2700)],[(20,303)],[(12,1980)],[(14,1905)],[(13,1980)]]]
private theorem ok1_33_0 : h1c aP33 33 250 16 64 aH33 aG33 0 21 = true := by decide
private def aP34 : LN := [0,1,4,5,10,11,12]
private def aH34 : L1M := [[[(12,442)],[(3,1396)],[(2,1396)],[(4,1321)],[(9,821)],[(1,913)],[(11,821)]],[[(2,1396)],[(12,-455)],[(14,436)],[],[],[(9,821)],[(1,1398)]],[[(3,1396)],[(13,436)],[(12,-455)],[(5,1321)],[(1,1397)],[(11,821)],[]],[[(6,1321)],[],[(7,1321)],[],[(4,1321)],[(5,1321)],[]],[[(10,821)],[],[(0,1397)],[(6,1321)],[(12,455)],[(3,1396)],[(13,436)]],[[(0,913)],[(10,821)],[(8,821)],[(7,1321)],[(2,1396)],[(12,-442)],[(3,1396)]],[[(8,821)],[(0,1398)],[],[],[(14,436)],[(2,1396)],[(12,455)]]]
private def aG34 : L1M := [[[(3,965),(20,429)],[(23,390)],[(24,390)],[(11,702)],[(5,10575)],[(0,11917),(7,331),(27,196)],[(6,10575)],[(15,608)]],[[(3,13154)],[(1,14962)],[(0,15823)],[(6,10540),(8,866)],[(19,440)],[(16,608)],[(12,702)],[(9,743)]],[[(5,10551),(10,718)],[(0,15798),(7,879)],[(5,3667),(10,125),(22,396)],[(13,702)],[(14,702)],[(2,14962)],[(17,608)],[(25,390)]],[[(4,13154)],[(4,965),(21,429)],[(26,390)],[(18,608)]]]
private theorem ok1_34_0 : h1c aP34 73 500 32 8 aH34 aG34 0 7 = true := by decide
private theorem ok1_34_7 : h1c aP34 73 500 32 8 aH34 aG34 7 7 = true := by decide
private theorem ok1_34_14 : h1c aP34 73 500 32 8 aH34 aG34 14 7 = true := by decide
private theorem ok1_34_21 : h1c aP34 73 500 32 8 aH34 aG34 21 7 = true := by decide
private def aP35 : LN := [0,3,5,6,7,8,10]
private def aH35 : L1M := [[[(12,-232),(13,-21),(14,371)],[(2,1034)],[(6,1028)],[],[(4,1031)],[(1,970)],[]],[[(3,1034)],[(12,353),(13,131),(14,-222)],[(4,979)],[(1,1063)],[(10,898)],[(6,975)],[]],[[(7,1028)],[(5,979)],[(12,-125),(13,-232),(14,-350)],[(8,1009)],[(3,1005),(15,86)],[(2,1011),(16,86)],[(6,986)]],[[],[(0,1063)],[(9,1009)],[(12,-188),(13,-187),(14,349)],[(8,1015)],[(3,1005),(15,86)],[(10,890)]],[[(5,1031)],[(11,898)],[(2,1005),(16,86)],[(9,1015)],[(12,438)],[(8,1009)],[(1,1056)]],[[(0,970)],[(7,975)],[(3,1011),(15,86)],[(2,1005),(16,86)],[(9,1009)],[(12,-126),(13,420)],[(4,984)]],[[],[],[(7,986)],[(11,890)],[(0,1056)],[(5,984)],[(12,-350),(13,-119),(14,234)]]]
private def aG35 : L1M := [[[(15,935)],[(3,5603)],[(4,1164)],[(2,20066)],[(9,1039)],[(7,1047)],[(1,20149)],[(8,1045)]],[[(7,159),(13,954)],[(11,966)],[(4,-228),(6,1093)],[(2,-568),(16,920)],[(0,24313)],[(1,264),(20,891)],[(21,318),(26,475)],[(19,-76),(25,628)]],[[(0,2597),(5,1121)],[(12,960)],[(19,906)],[(0,2659),(5,-451),(22,837)],[(14,-73),(24,669)],[(17,915)],[(14,944)],[(1,233),(20,246),(27,414)]],[[(18,910)],[(21,883)],[(23,743)],[(10,1000)]]]
private theorem ok1_35_0 : h1c aP35 59 1000 16 16 aH35 aG35 0 7 = true := by decide
private theorem ok1_35_7 : h1c aP35 59 1000 16 16 aH35 aG35 7 7 = true := by decide
private theorem ok1_35_14 : h1c aP35 59 1000 16 16 aH35 aG35 14 7 = true := by decide
private theorem ok1_35_21 : h1c aP35 59 1000 16 16 aH35 aG35 21 7 = true := by decide
private def aP36 : LN := [0,1,2,3,5,6]
private def aH36 : L1M := [[[(10,436)],[(5,1012)],[(7,1012)],[(4,1012)],[(0,1018)],[]],[[(6,1012)],[(10,-145),(11,-206),(12,-356)],[(5,1012)],[(7,1012)],[(8,856)],[(0,723),(18,94)]],[[(4,1012)],[(6,1012)],[(10,-145),(11,-206),(12,356)],[(5,1012)],[(2,723),(16,94)],[(8,854),(20,49)]],[[(7,1012)],[(4,1012)],[(6,1012)],[(10,-145),(11,411)],[],[(2,1018)]],[[(1,1018)],[(9,856)],[(3,723),(17,94)],[],[(10,-203),(11,143),(12,65),(15,97)],[(5,913),(13,154)]],[[],[(1,723),(19,94)],[(9,854),(21,49)],[(3,1018)],[(6,913),(14,154)],[(10,202),(11,-144),(12,-65),(15,-96),(22,8)]]]
private def aG36 : L1M := [[[(12,455)],[(11,-40),(18,252)],[(13,-41),(19,251)],[(17,-137),(20,214)],[(9,1320)],[(0,10573)],[(13,447)],[(17,268)]],[[(14,-41),(16,342)],[(0,4698),(5,3189)],[(2,6972),(8,1845)],[(14,447)],[(12,-41),(15,342)],[(2,7216)],[(1,4698),(4,3201)],[(11,465)]],[[(1,10572)],[(10,1318)],[(7,2748)],[(3,4790)],[(6,2751)]]]
private theorem ok1_36_0 : h1c aP36 61 1000 16 8 aH36 aG36 0 21 = true := by decide
private def aP37 : LN := [0,3,4,6,7,10,15]
private def aH37 : L1M := [[[(14,163),(15,-32)],[],[(3,502)],[],[(11,451)],[(4,500)],[(5,471)]],[[],[(14,177)],[(2,501)],[(0,505)],[(12,362)],[],[(9,471)]],[[(2,502)],[(3,501)],[(14,-156),(15,83)],[(11,374)],[(0,437)],[],[(7,475)]],[[],[(1,505)],[(10,374)],[(14,-174),(15,-30)],[(2,450)],[(12,450)],[(6,475)]],[[(10,451)],[(13,362)],[(1,437)],[(3,450)],[(14,113),(15,-53)],[(0,495)],[(8,472)]],[[(5,500)],[],[],[(13,450)],[(1,495)],[(14,-139),(15,110)],[]],[[(4,471)],[(8,471)],[(6,475)],[(7,475)],[(9,472)],[],[(14,11)]]]
private def aG37 : L1M := [[[(2,3905),(15,1944)],[(3,40009)],[(24,1637)],[(0,45404)],[(9,2448)],[(19,1864)],[(10,2241)],[(17,1930)]],[[(7,2652)],[(27,408)],[(5,24488)],[(1,45151)],[(16,1940)],[(3,921),(21,1818)],[(5,22034),(11,244),(18,1913)],[(0,21187),(14,2047)]],[[(4,39807)],[(22,1665)],[(13,2086)],[(1,17985),(23,1656)],[(6,2656)],[(12,2096)],[(4,8167),(26,1243)],[(8,2494)]],[[(25,1343)],[(20,1830)],[(2,43007)],[(5,11270),(11,2133)]]]
private theorem ok1_37_0 : h1c aP37 31 250 16 64 aH37 aG37 0 7 = true := by decide
private theorem ok1_37_7 : h1c aP37 31 250 16 64 aH37 aG37 7 7 = true := by decide
private theorem ok1_37_14 : h1c aP37 31 250 16 64 aH37 aG37 14 7 = true := by decide
private theorem ok1_37_21 : h1c aP37 31 250 16 64 aH37 aG37 21 7 = true := by decide
private def aP38 : LN := [0,3,4,6,10,15]
private def aH38 : L1M := [[[(6,4),(7,-12)],[],[(4,184)],[],[(2,185)],[(3,184)]],[[],[(6,54)],[(1,185)],[],[],[]],[[(1,184)],[(4,185)],[(6,-12),(7,2)],[],[],[(0,184)]],[[],[],[],[(6,-27),(7,-47)],[],[(5,185)]],[[(3,185)],[],[],[],[(6,-27),(7,47)],[]],[[(2,184)],[],[(5,184)],[(0,185)],[],[(6,8),(7,9)]]]
private def aG38 : L1M := [[[(3,1709),(17,238)],[(4,8292)],[(20,107)],[(8,8262)],[(9,696)],[(19,140)],[(12,393)],[(10,660)]],[[(1,8496)],[(2,8496)],[(7,8265)],[(4,1709),(16,261)],[(5,8290)],[(6,8267)],[(18,154)],[(13,364)]],[[(0,8499)],[(11,646)],[(14,364)],[(3,8293)],[(5,1709),(15,265)]]]
private theorem ok1_38_0 : h1c aP38 7 40 16 32 aH38 aG38 0 21 = true := by decide
private def aP39 : LN := [0,1,2,3,5,6,10]
private def aH39 : L1M := [[[(10,-145),(11,-206),(12,-356)],[(1,1012)],[(3,1012)],[(0,1012)],[(6,991)],[],[]],[[(2,1012)],[(10,436)],[(1,1012)],[(3,1012)],[(4,973),(20,109)],[(6,872),(16,24),(25,59)],[]],[[(0,1012)],[(2,1012)],[(10,-145),(11,411)],[(1,1012)],[(8,785),(22,94)],[(4,926),(13,137)],[]],[[(3,1012)],[(0,1012)],[(2,1012)],[(10,-145),(11,-206),(12,356)],[],[(8,966)],[]],[[(7,991)],[(5,973),(21,109)],[(9,785),(23,94)],[],[(10,-236),(11,77),(12,203),(15,132)],[(1,942),(18,109)],[(6,968),(16,112)]],[[],[(7,872),(17,24),(26,59)],[(5,926),(14,137)],[(9,966)],[(2,942),(19,109)],[(10,15),(11,-220),(12,-85),(15,-64),(24,-37),(27,30)],[(4,1007)]],[[],[],[],[],[(7,968),(17,112)],[(5,1007)],[(10,234),(11,345),(12,38),(15,24),(24,86)]]]
private def aG39 : L1M := [[[(20,447)],[(21,-41),(26,251)],[(19,-41),(22,342)],[(24,268)],[(12,2063)],[(2,10661)],[(0,11757)],[(19,455)]],[[(24,-137),(27,214)],[(18,-40),(25,252)],[(2,2768),(11,2423)],[(6,4214),(8,2574)],[(4,10488)],[(18,465)],[(20,-41),(23,342)],[(6,5884)]],[[(3,4078),(10,2475)],[(5,10453)],[(21,447)],[(3,10558)],[(16,1404)],[(1,11609)],[(0,705),(13,2045)],[(4,2702),(9,2563)]],[[(14,1948)],[(5,1121),(7,2671)],[(15,1884)],[(17,805)]]]
private theorem ok1_39_0 : h1c aP39 61 1000 16 8 aH39 aG39 0 7 = true := by decide
private theorem ok1_39_7 : h1c aP39 61 1000 16 8 aH39 aG39 7 7 = true := by decide
private theorem ok1_39_14 : h1c aP39 61 1000 16 8 aH39 aG39 14 7 = true := by decide
private theorem ok1_39_21 : h1c aP39 61 1000 16 8 aH39 aG39 21 7 = true := by decide
private def aP40 : LN := [0,1,5,6,7,8,10]
private def aH40 : L1M := [[[(14,158),(15,-49),(16,53),(17,257)],[(0,757)],[(4,683)],[(12,657)],[(6,705)],[(8,691)],[]],[[(1,757)],[(14,-217),(15,25),(16,-14),(17,-214),(18,-49)],[(10,691)],[(4,705)],[(12,657)],[(6,683)],[]],[[(5,683)],[(11,691)],[(14,-123),(15,-48),(16,-141),(17,154),(18,-179)],[(0,717)],[(3,714)],[(2,713)],[(4,709)]],[[(13,657)],[(5,705)],[(1,717)],[(14,310)],[(0,714)],[(3,714)],[(10,680)]],[[(7,705)],[(13,657)],[(2,714)],[(1,714)],[(14,-93),(15,80),(16,-149),(17,-159),(18,184)],[(0,717)],[(8,680)]],[[(9,691)],[(7,683)],[(3,713)],[(2,714)],[(1,717)],[(14,-93),(15,-54),(16,286)],[(6,709)]],[[],[],[(5,709)],[(11,680)],[(9,680)],[(7,709)],[(14,60),(15,304)]]]
private def aG40 : L1M := [[[(18,707)],[(24,475)],[(23,610)],[(4,908)],[(2,5189)],[(3,918)],[(1,15801)],[(17,727)]],[[(4,-160),(7,855)],[(2,5116),(8,833)],[(3,-158),(11,804)],[(20,687)],[(0,15801)],[(1,899),(19,705)],[(0,1759),(22,-134),(26,323)],[(12,802)]],[[(9,73),(27,281)],[(6,885)],[(12,40),(16,727)],[(9,807)],[(10,807)],[(13,796)],[(10,39),(21,675)],[(1,1759),(19,-124),(25,432)]],[[(14,750)],[(0,899),(22,651)],[(5,892)],[(15,743)]]]
private theorem ok1_40_0 : h1c aP40 29 500 16 16 aH40 aG40 0 7 = true := by decide
private theorem ok1_40_7 : h1c aP40 29 500 16 16 aH40 aG40 7 7 = true := by decide
private theorem ok1_40_14 : h1c aP40 29 500 16 16 aH40 aG40 14 7 = true := by decide
private theorem ok1_40_21 : h1c aP40 29 500 16 16 aH40 aG40 21 7 = true := by decide
private def aP41 : LN := [1,2,4,5,6,10,15]
private def aH41 : L1M := [[[(12,209)],[(10,440)],[(1,482)],[(2,508)],[(6,519)],[(5,501)],[(8,445)]],[[(11,440)],[(12,190),(13,87)],[(0,528)],[],[(2,527)],[],[]],[[(0,482)],[(1,528)],[(12,-194),(13,-70)],[],[],[(9,483)],[(4,514)]],[[(3,508)],[],[],[(12,-107),(13,-179)],[(10,440)],[(6,511)],[]],[[(7,519)],[(3,527)],[],[(11,440)],[(12,-206),(13,-29)],[(2,473)],[(5,520)]],[[(4,501)],[],[(8,483)],[(7,511)],[(3,473)],[(12,-84),(13,189)],[(6,484)]],[[(9,445)],[],[(5,514)],[],[(4,520)],[(7,484)],[(12,180),(13,-99)]]]
private def aG41 : L1M := [[[(21,219)],[(8,638)],[(6,2392)],[(11,317)],[(0,1099),(13,310)],[(7,588),(22,208)],[(10,105),(12,311)],[(20,221)]],[[(14,289)],[(0,5905)],[(18,232)],[(2,5496)],[(3,5196)],[(8,302),(25,174)],[(4,5100)],[(5,4990)]],[[(27,130)],[(24,190)],[(16,245)],[(7,1416)],[(26,164)],[(1,5520)],[(2,157),(19,222)],[(10,346)]],[[(23,195)],[(1,201),(15,256)],[(6,2116),(9,371)],[(5,-289),(17,243)]]]
private theorem ok1_41_0 : h1c aP41 19 250 16 8 aH41 aG41 0 7 = true := by decide
private theorem ok1_41_7 : h1c aP41 19 250 16 8 aH41 aG41 7 7 = true := by decide
private theorem ok1_41_14 : h1c aP41 19 250 16 8 aH41 aG41 14 7 = true := by decide
private theorem ok1_41_21 : h1c aP41 19 250 16 8 aH41 aG41 21 7 = true := by decide
private def aP42 : LN := [1,4,5,6,7,10,15]
private def aH42 : L1M := [[[(16,-710),(17,-513),(18,25)],[(10,1965)],[(14,1720)],[(0,2114)],[(3,1955)],[(5,1977)],[(13,1887)]],[[(11,1965)],[(16,854),(17,-178),(18,78)],[(3,2136)],[],[(8,1992)],[(12,1774)],[(4,2126)]],[[(15,1720)],[(2,2136)],[(16,-811),(17,-21),(18,-329)],[(6,1971)],[(11,1851)],[(0,2148)],[]],[[(1,2114)],[],[(7,1971)],[(16,876)],[(6,2077)],[(14,1772)],[(5,2109)]],[[(2,1955)],[(9,1992)],[(10,1851)],[(7,2077)],[(16,-535),(17,693)],[(8,2056)],[]],[[(4,1977)],[(13,1774)],[(1,2148)],[(15,1772)],[(9,2056)],[(16,805),(17,72),(18,336)],[(0,1903)]],[[(12,1887)],[(5,2126)],[],[(4,2109)],[],[(1,1903)],[(16,-685),(17,383),(18,-234)]]]
private def aG42 : L1M := [[[(21,848)],[(3,7947),(6,1200)],[(5,6287),(12,958)],[(20,854)],[(15,903)],[(4,8287),(8,995)],[(7,1008)],[(18,878)]],[[(25,780)],[(2,19935)],[(5,7714)],[(17,64),(24,781)],[(26,740)],[(16,903)],[(4,9318)],[(11,960)]],[[(27,692)],[(0,20328)],[(11,298),(22,815)],[(10,977)],[(7,-55),(9,983)],[(23,793)],[(17,900)],[(14,903)]],[[(1,20304)],[(0,53),(13,912)],[(3,10331)],[(2,-2490),(19,862)]]]
private theorem ok1_42_0 : h1c aP42 59 1000 32 8 aH42 aG42 0 7 = true := by decide
private theorem ok1_42_7 : h1c aP42 59 1000 32 8 aH42 aG42 7 7 = true := by decide
private theorem ok1_42_14 : h1c aP42 59 1000 32 8 aH42 aG42 14 7 = true := by decide
private theorem ok1_42_21 : h1c aP42 59 1000 32 8 aH42 aG42 21 7 = true := by decide
private def aP43 : LN := [2,3,4,5,6,10,15]
private def aH43 : L1M := [[[(16,290)],[(0,667)],[],[(8,694)],[(6,659)],[(14,582)],[(3,731)]],[[(1,667)],[(16,-238),(17,-158)],[(0,735)],[(10,502)],[(8,604)],[(2,715)],[(15,657)]],[[],[(1,735)],[(16,290),(17,13)],[],[(10,684)],[],[(4,730)]],[[(9,694)],[(11,502)],[],[(16,-42),(17,287)],[(0,704)],[(12,678)],[]],[[(7,659)],[(9,604)],[(11,684)],[(1,704)],[(16,-127),(17,-113)],[(6,702)],[(5,672)]],[[(15,582)],[(3,715)],[],[(13,678)],[(7,702)],[(16,142),(17,52)],[(12,585)]],[[(2,731)],[(14,657)],[(5,730)],[],[(4,672)],[(13,585)],[(16,-225),(17,103)]]]
private def aG43 : L1M := [[[(19,334)],[(5,3426),(8,548)],[(3,7028)],[(26,247)],[(4,3041),(27,179)],[(6,3395)],[(21,324)],[(3,396),(18,338)]],[[(23,316)],[(4,5694)],[(0,2669),(12,418)],[(24,303)],[(15,359)],[(22,318)],[(0,7825)],[(7,2273)]],[[(2,7402)],[(16,347)],[(20,331)],[(9,425)],[(13,406)],[(1,7427)],[(6,1862),(11,422)],[(14,365)]],[[(10,425)],[(1,1988),(25,278)],[(5,4444)],[(7,1207),(17,344)]]]
private theorem ok1_43_0 : h1c aP43 41 500 16 8 aH43 aG43 0 7 = true := by decide
private theorem ok1_43_7 : h1c aP43 41 500 16 8 aH43 aG43 7 7 = true := by decide
private theorem ok1_43_14 : h1c aP43 41 500 16 8 aH43 aG43 14 7 = true := by decide
private theorem ok1_43_21 : h1c aP43 41 500 16 8 aH43 aG43 21 7 = true := by decide
private def aP44 : LN := [0,1,2,3,5,6,7]
private def aH44 : L1M := [[[(14,-333),(15,-114),(16,-239),(17,-140)],[(2,1054)],[(1,968)],[(0,1058)],[(4,833)],[(12,791)],[(9,794)]],[[(3,1054)],[(14,75),(15,161),(16,410)],[(2,971)],[(1,968)],[(6,809)],[(4,856)],[(12,755)]],[[(0,968)],[(3,971)],[(14,-316),(15,78),(16,91),(17,293)],[(2,1054)],[(10,755)],[(6,856)],[(4,809)]],[[(1,1058)],[(0,968)],[(3,1054)],[(14,447)],[(9,794)],[(10,791)],[(6,833)]],[[(5,833)],[(7,809)],[(11,755)],[(8,794)],[(14,-62),(15,443)],[(2,1018),(18,-114)],[(1,1051)]],[[(13,791)],[(5,856)],[(7,856)],[(11,791)],[(3,1018),(19,-114)],[(14,160),(15,-159),(16,-334),(17,-195)],[(2,1018),(18,114)]],[[(8,794)],[(13,755)],[(5,809)],[(7,833)],[(0,1051)],[(3,1018),(19,114)],[(14,-67),(15,-316),(16,267),(17,156)]]]
private def aG44 : L1M := [[[(14,-36),(20,443)],[(12,523)],[(15,142),(25,356)],[(8,13),(23,396)],[(2,6232),(5,740)],[(4,5923)],[(0,6849),(11,526)],[(15,509)]],[[(8,591)],[(18,150),(24,360)],[(4,5661),(27,149)],[(0,7061)],[(1,6653),(9,161),(13,519)],[(18,482)],[(14,515)],[(0,6653),(11,184),(21,439)]],[[(1,7061)],[(3,5657),(26,306)],[(12,-35),(16,498)],[(1,6849),(9,567)],[(3,5928)],[(2,6277)],[(19,480)],[(7,596)]],[[(6,617)],[(6,140),(22,433)],[(10,565)],[(17,488)]]]
private theorem ok1_44_0 : h1c aP44 51 1000 16 8 aH44 aG44 0 7 = true := by decide
private theorem ok1_44_7 : h1c aP44 51 1000 16 8 aH44 aG44 7 7 = true := by decide
private theorem ok1_44_14 : h1c aP44 51 1000 16 8 aH44 aG44 14 7 = true := by decide
private theorem ok1_44_21 : h1c aP44 51 1000 16 8 aH44 aG44 21 7 = true := by decide
private def aP45 : LN := [0,3,6,7,8,10,15]
private def aH45 : L1M := [[[(18,284),(19,-94),(20,-70)],[(16,626)],[],[(14,653)],[(1,751)],[(3,690)],[(2,741)]],[[(17,626)],[(18,307)],[(1,753)],[(12,661)],[(4,729)],[(10,702)],[(6,710)]],[[],[(0,753)],[(18,-284),(19,-91),(20,-72)],[(8,707)],[(17,537)],[(12,701)],[]],[[(15,653)],[(13,661)],[(9,707)],[(18,136),(19,-194),(20,56)],[(8,657)],[(1,739)],[(7,721)]],[[(0,751)],[(5,729)],[(16,537)],[(9,657)],[(18,-258),(19,4),(20,167)],[(14,628)],[(10,652)]],[[(2,690)],[(11,702)],[(13,701)],[(0,739)],[(15,628)],[(18,-54),(19,302)],[(4,686)]],[[(3,741)],[(7,710)],[],[(6,721)],[(11,652)],[(5,686)],[(18,-284),(19,-23),(20,-115)]]]
private def aG45 : L1M := [[[(11,909),(25,1021)],[(13,1549)],[(0,33479)],[(21,1348)],[(8,1795)],[(3,9731),(6,1823)],[(7,1810)],[(18,1419)]],[[(26,922)],[(9,1789)],[(0,7483),(24,1159)],[(5,2572),(23,1264)],[(4,11267),(10,1659)],[(16,1465)],[(5,3322)],[(2,16378)]],[[(19,1417)],[(1,28233)],[(2,5940),(12,1598)],[(3,12402)],[(27,310)],[(17,1429)],[(22,1337)],[(4,12034)]],[[(14,1539)],[(15,1465)],[(11,1600)],[(9,103),(20,1356)]]]
private theorem ok1_45_0 : h1c aP45 31 500 16 32 aH45 aG45 0 7 = true := by decide
private theorem ok1_45_7 : h1c aP45 31 500 16 32 aH45 aG45 7 7 = true := by decide
private theorem ok1_45_14 : h1c aP45 31 500 16 32 aH45 aG45 14 7 = true := by decide
private theorem ok1_45_21 : h1c aP45 31 500 16 32 aH45 aG45 21 7 = true := by decide
private def aP46 : LN := [2,3,5,6,7,8,10,15]
private def aH46 : L1M := [[[(16,-132),(17,-112),(18,-178),(19,-201)],[(8,707)],[(2,727)],[(12,718)],[(0,716)],[],[(7,707)],[(11,719)]],[[(9,707)],[(16,320)],[(14,634)],[(2,718)],[(12,716)],[(0,747)],[(10,681)],[(6,707)]],[[(3,727)],[(15,634)],[(16,265),(17,109),(18,92),(19,-107)],[(8,710)],[(5,705)],[(4,727)],[(0,740)],[]],[[(13,718)],[(3,718)],[(9,710)],[(16,-89),(17,264),(18,-88),(19,128)],[(8,722)],[(5,704)],[(12,714)],[]],[[(1,716)],[(13,716)],[(4,705)],[(9,722)],[(16,-81),(17,-126),(18,282)],[(8,709)],[(2,680)],[(7,724)]],[[],[(1,747)],[(5,727)],[(4,704)],[(9,709)],[(16,-219),(17,-118),(18,-173),(19,-100)],[(14,687)],[(10,718)]],[[(6,707)],[(11,681)],[(1,740)],[(13,714)],[(3,680)],[(15,687)],[(16,-42),(17,-216),(18,-20),(19,228)],[(0,716)]],[[(10,719)],[(7,707)],[],[],[(6,724)],[(11,718)],[(1,716)],[(16,-39),(17,317)]]]
private def aG46 : L1M := [[[(20,1557)],[(3,7566),(5,2426)],[(8,2005)],[(13,49),(33,1275)],[(15,-658),(29,1402)],[(2,28457)],[(16,-807),(32,1280)],[(10,1936)]],[[(27,1439)],[(13,1854)],[(15,1688)],[(2,-872),(17,1649)],[(34,1018)],[(4,8835)],[(23,257),(26,1455)],[(9,-551),(24,1469)]],[[(18,241),(30,1363)],[(16,-767),(32,-803),(35,358)],[(4,8267),(6,2330)],[(12,1890)],[(0,30834)],[(16,1656)],[(4,5688),(6,1171),(14,1786)],[(7,2052)]],[[(28,1417)],[(1,28667)],[(7,102),(19,1584)],[(9,1990)],[(10,-554),(31,1363)],[(25,1461)],[(18,1634)],[(23,1514)]],[[(11,1907)],[(0,-1185),(22,1517)],[(3,9342)],[(2,-305),(17,3),(21,1542)]]]
private theorem ok1_46_0 : h1c aP46 23 500 16 32 aH46 aG46 0 6 = true := by decide
private theorem ok1_46_6 : h1c aP46 23 500 16 32 aH46 aG46 6 6 = true := by decide
private theorem ok1_46_12 : h1c aP46 23 500 16 32 aH46 aG46 12 6 = true := by decide
private theorem ok1_46_18 : h1c aP46 23 500 16 32 aH46 aG46 18 6 = true := by decide
private theorem ok1_46_24 : h1c aP46 23 500 16 32 aH46 aG46 24 6 = true := by decide
private theorem ok1_46_30 : h1c aP46 23 500 16 32 aH46 aG46 30 6 = true := by decide
private def aP47 : LN := [0,5,6,7,8,10]
private def aH47 : L1M := [[[(10,-146),(11,-206),(12,-354)],[(8,1011)],[],[(4,1011)],[(6,1012)],[]],[[(9,1011)],[(10,-146),(11,-205),(12,356)],[(2,1012)],[(0,1012)],[(1,1012)],[(8,1011)]],[[],[(3,1012)],[(10,-145),(11,-206),(12,-356)],[(2,1012)],[(0,1012)],[]],[[(5,1011)],[(1,1012)],[(3,1012)],[(10,436)],[(2,1012)],[(6,1011)]],[[(7,1012)],[(0,1012)],[(1,1012)],[(3,1012)],[(10,-145),(11,411)],[(4,1012)]],[[],[(9,1011)],[],[(7,1011)],[(5,1012)],[(10,-146),(11,-206),(12,-354)]]]
private def aG47 : L1M := [[[(5,526)],[(7,482)],[(1,9940)],[(3,619)],[(15,323)],[(0,9943)],[(0,24),(10,460)],[(9,-39),(17,287)]],[[(12,-41),(13,351)],[(18,-141),(20,178)],[(8,482)],[(12,452)],[(18,262)],[(11,-40),(14,348)],[(2,9940)],[(11,459)]],[[(0,22),(10,-41),(19,258)],[(4,619)],[(9,469)],[(16,323)],[(6,526)]]]
private theorem ok1_47_0 : h1c aP47 61 1000 16 8 aH47 aG47 0 21 = true := by decide
private def aP48 : LN := [0,1,2,3,5,10]
private def aH48 : L1M := [[[(6,436)],[(1,1012)],[(3,1012)],[(0,1012)],[(4,967),(9,106)],[]],[[(2,1012)],[(6,-145),(7,-206),(8,356)],[(1,1012)],[(3,1012)],[],[]],[[(0,1012)],[(2,1012)],[(6,-145),(7,-206),(8,-356)],[(1,1012)],[],[]],[[(3,1012)],[(0,1012)],[(2,1012)],[(6,-145),(7,411)],[],[]],[[(5,967),(10,106)],[],[],[],[],[(4,973)]],[[],[],[],[],[(5,973)],[(6,11),(7,4),(11,104)]]]
private def aG48 : L1M := [[[(12,455)],[(11,-40),(18,252)],[(13,-41),(19,251)],[(17,-137),(20,214)],[(9,1391)],[(6,11066)],[(13,447)],[(17,268)]],[[(14,-41),(16,342)],[(2,11093)],[(0,11107)],[(14,447)],[(12,-41),(15,342)],[(3,11093)],[(1,11107)],[(11,465)]],[[(4,11093)],[(5,11093)],[(6,961),(8,3384)],[(10,1372)],[(7,3416)]]]
private theorem ok1_48_0 : h1c aP48 61 1000 16 8 aH48 aG48 0 21 = true := by decide
private def aP49 : LN := [0,1,2,4,6,10,15]
private def aH49 : L1M := [[[(14,-143),(15,-109),(16,345)],[(7,902)],[(8,902)],[(6,908)],[],[(4,894)],[(5,912)]],[[(6,902)],[(14,-116),(15,-267),(16,-261)],[(7,909)],[(9,902)],[(10,907)],[(1,929)],[(13,886)]],[[(9,902)],[(6,909)],[(14,-145),(15,354),(16,-78)],[(8,908)],[(2,929)],[],[]],[[(7,908)],[(8,902)],[(9,908)],[(14,390)],[],[(12,892)],[(0,910)]],[[],[(11,907)],[(3,929)],[],[(14,191),(15,-132),(16,256)],[(2,773)],[(1,936)]],[[(5,894)],[(0,929)],[],[(13,892)],[(3,773)],[(14,-70),(15,384)],[(10,781)]],[[(4,912)],[(12,886)],[],[(1,910)],[(0,936)],[(11,781)],[(14,-151),(15,324),(16,-143)]]]
private def aG49 : L1M := [[[(5,277),(15,419)],[(9,-147),(27,242)],[(18,-233),(26,279)],[(14,55),(21,385)],[(1,9428)],[(6,564)],[(19,390)],[(18,395)]],[[(10,52),(24,342)],[(5,193),(15,-72),(20,389)],[(23,350)],[(16,399)],[(4,1408),(22,370)],[(14,429)],[(9,501)],[(17,396)]],[[(2,8936)],[(3,8924)],[(10,453)],[(0,9434)],[(12,440)],[(25,292)],[(2,1448),(11,446)],[(4,5501)]],[[(8,506)],[(13,434)],[(5,1786)],[(0,-442),(7,508)]]]
private theorem ok1_49_0 : h1c aP49 3 50 64 8 aH49 aG49 0 7 = true := by decide
private theorem ok1_49_7 : h1c aP49 3 50 64 8 aH49 aG49 7 7 = true := by decide
private theorem ok1_49_14 : h1c aP49 3 50 64 8 aH49 aG49 14 7 = true := by decide
private theorem ok1_49_21 : h1c aP49 3 50 64 8 aH49 aG49 21 7 = true := by decide
private def aP50 : LN := [1,5,6,9,10,11,12,15]
private def aH50 : L1M := [[[(20,-328),(21,252),(26,165)],[(4,1040)],[(0,1056)],[(9,998)],[(18,907)],[(12,926)],[(11,998)],[(8,1027)]],[[(5,1040)],[(21,-447)],[(3,969),(24,174)],[(2,1056)],[(0,974),(22,-144)],[(7,980)],[(16,907)],[(12,926)]],[[(1,1056)],[(2,969),(25,174)],[(20,447)],[(15,926)],[(4,980)],[(0,969),(22,174)],[(7,1040)],[(18,907)]],[[(10,998)],[(3,1056)],[(14,926)],[(20,252),(21,328),(26,-166)],[(7,1040)],[(16,907)],[(9,1027)],[(11,998)]],[[(19,907)],[(1,974),(23,-144)],[(5,980)],[(6,1040)],[(20,-447)],[(3,974),(24,-144)],[(14,926)],[(0,1056),(22,33)]],[[(13,926)],[(6,980)],[(1,969),(23,174)],[(17,907)],[(2,974),(25,-144)],[(21,447)],[(3,1056),(24,33)],[(4,1040)]],[[(8,998)],[(17,907)],[(6,1040)],[(10,1027)],[(15,926)],[(2,1056),(25,33)],[(20,-251),(21,-328),(26,-166)],[(9,998)]],[[(11,1027)],[(13,926)],[(19,907)],[(8,998)],[(1,1056),(23,33)],[(5,1040)],[(10,998)],[(20,328),(21,-251),(26,167)]]]
private def aG50 : L1M := [[[(2,-183),(18,553)],[(8,592)],[(4,637)],[(7,628)],[(11,58),(17,554)],[(30,191),(33,406)],[(3,660)],[(0,2682),(1,719)]],[[(29,493)],[(11,561)],[(5,637)],[(15,59),(23,537)],[(0,5198)],[(12,-47),(16,556)],[(27,509)],[(30,493)]],[[(29,191),(34,406)],[(0,5183),(1,285),(10,-142),(35,229)],[(12,561)],[(19,541)],[(14,558)],[(3,-183),(24,533)],[(9,592)],[(15,558)]],[[(0,2714),(1,-156),(10,567)],[(6,628)],[(27,52),(31,491)],[(14,-47),(22,538)],[(28,509)],[(25,517)],[(28,52),(32,491)],[(26,517)]],[[(20,541)],[(6,-193),(13,559)],[(2,661)],[(7,-193),(21,540)]]]
private theorem ok1_50_0 : h1c aP50 51 1000 16 8 aH50 aG50 0 6 = true := by decide
private theorem ok1_50_6 : h1c aP50 51 1000 16 8 aH50 aG50 6 6 = true := by decide
private theorem ok1_50_12 : h1c aP50 51 1000 16 8 aH50 aG50 12 6 = true := by decide
private theorem ok1_50_18 : h1c aP50 51 1000 16 8 aH50 aG50 18 6 = true := by decide
private theorem ok1_50_24 : h1c aP50 51 1000 16 8 aH50 aG50 24 6 = true := by decide
private theorem ok1_50_30 : h1c aP50 51 1000 16 8 aH50 aG50 30 6 = true := by decide
private def aP51 : LN := [0,1,2,3,5]
private def aH51 : L1M := [[[(4,-145),(5,-206),(6,-356)],[(1,1012)],[(3,1012)],[(0,1012)],[]],[[(2,1012)],[(4,-145),(5,411)],[(1,1012)],[(3,1012)],[]],[[(0,1012)],[(2,1012)],[(4,436)],[(1,1012)],[]],[[(3,1012)],[(0,1012)],[(2,1012)],[(4,-145),(5,-206),(6,356)],[]],[[],[],[],[],[]]]
private def aG51 : L1M := [[[(7,447)],[(8,-41),(10,342)],[(5,-40),(12,252)],[(11,268)],[(0,11093)],[(5,465)],[(11,-137),(14,214)],[(6,-41),(9,342)]],[[(1,11093)],[(6,455)],[(7,-41),(13,251)],[(2,11093)],[(8,447)],[(3,11093)],[(4,3518)]]]
private theorem ok1_51_0 : h1c aP51 61 1000 16 8 aH51 aG51 0 15 = true := by decide
private def aP52 : LN := [3,5,6,7,8,10]
private def aH52 : L1M := [[[(13,-438)],[(8,981)],[(10,981)],[(4,981)],[(6,981)],[]],[[(9,981)],[(12,-125),(14,420)],[(1,1009)],[(3,1009)],[(0,1015)],[(6,981)]],[[(11,981)],[(2,1009)],[(12,438)],[(1,1015)],[(3,1009)],[(4,981)]],[[(5,981)],[(0,1009)],[(2,1015)],[(12,-187),(14,-187),(15,349)],[(1,1009)],[(10,981)]],[[(7,981)],[(3,1015)],[(0,1009)],[(2,1009)],[(12,-125),(14,-233),(15,-349)],[(8,981)]],[[],[(7,981)],[(5,981)],[(11,981)],[(9,981)],[(13,438)]]]
private def aG52 : L1M := [[[(4,959)],[(9,767)],[(10,767)],[(11,767)],[(12,767)],[(0,24322)],[(7,935)],[(2,-71),(19,296)]],[[(5,-72),(17,547)],[(0,2595),(1,1101)],[(13,767)],[(5,959)],[(0,2595),(1,-612),(8,818)],[(3,-71),(20,295)],[(14,767)],[(3,973)]],[[(7,-74),(18,375)],[(15,767)],[(2,976)],[(16,767)],[(6,959)]]]
private theorem ok1_52_0 : h1c aP52 59 1000 16 16 aH52 aG52 0 21 = true := by decide
private def aP53 : LN := [0,3,4,5,6,7,10,15]
private def aH53 : L1M := [[[(20,185),(21,-349),(22,-144),(23,-125)],[(18,939)],[(2,1057)],[(6,1010)],[(14,938)],[(0,1053)],[(5,1021)],[(4,1003)]],[[(19,939)],[(20,440)],[(3,969),(25,150)],[(0,1068)],[(10,928)],[(16,810)],[],[(13,979)]],[[(3,1057)],[(2,969),(24,150)],[(20,4),(21,440)],[(14,966)],[(0,964)],[(10,933)],[],[(9,989)]],[[(7,1010)],[(1,1068)],[(15,966)],[(20,-400),(21,74),(22,-117),(23,-114)],[(3,1046),(25,39)],[(19,905)],[(6,1015)],[(5,1008)]],[[(15,938)],[(11,928)],[(1,964)],[(2,1046),(24,39)],[(20,233),(21,-189),(22,-91),(23,309)],[(3,978),(25,25)],[(16,945)],[(8,996)]],[[(1,1053)],[(17,810)],[(11,933)],[(18,905)],[(2,978),(24,25)],[(20,-334),(21,216),(22,99),(23,-48)],[(10,993)],[(12,967)]],[[(4,1021)],[],[],[(7,1015)],[(17,945)],[(11,993)],[(20,193),(21,298),(22,-120),(23,228)],[(6,1009)]],[[(5,1003)],[(12,979)],[(8,989)],[(4,1008)],[(9,996)],[(13,967)],[(7,1009)],[(20,12),(21,-34),(22,406)]]]
private def aG53 : L1M := [[[(4,-11),(10,555)],[(13,542)],[(32,355)],[(2,1233),(9,116),(18,514)],[(21,509)],[(19,510)],[(8,-259),(22,502)],[(5,696)]],[[(23,480)],[(17,530)],[(34,318)],[(26,468)],[(2,7642)],[(0,10616)],[(27,466)],[(13,-55),(24,476)]],[[(26,-267),(35,308)],[(2,3865),(9,-32),(18,-230),(30,398)],[(21,-211),(33,335)],[(1,10329)],[(16,531)],[(8,568)],[(28,444)],[(6,611)]],[[(5,-47),(15,539)],[(3,730)],[(6,8),(25,468)],[(0,4353),(7,593)],[(12,551)],[(31,379)],[(1,1209),(20,509)],[(14,541)]],[[(29,436)],[(3,-24),(11,551)],[(4,704)],[(2,1295),(9,558)]]]
private theorem ok1_53_0 : h1c aP53 57 1000 16 8 aH53 aG53 0 6 = true := by decide
private theorem ok1_53_6 : h1c aP53 57 1000 16 8 aH53 aG53 6 6 = true := by decide
private theorem ok1_53_12 : h1c aP53 57 1000 16 8 aH53 aG53 12 6 = true := by decide
private theorem ok1_53_18 : h1c aP53 57 1000 16 8 aH53 aG53 18 6 = true := by decide
private theorem ok1_53_24 : h1c aP53 57 1000 16 8 aH53 aG53 24 6 = true := by decide
private theorem ok1_53_30 : h1c aP53 57 1000 16 8 aH53 aG53 30 6 = true := by decide
private def aP54 : LN := [0,1,3,5,10,11]
private def aH54 : L1M := [[[(8,188)],[(6,373)],[(0,597)],[(2,597)],[(4,373)],[]],[[(7,373)],[(8,58),(9,-179)],[(1,597)],[],[],[(4,595)]],[[(1,597)],[(0,597)],[(8,-68),(9,49)],[],[],[]],[[(3,597)],[],[],[(8,-68),(9,-49)],[(2,597)],[]],[[(5,373)],[],[],[(3,597)],[(8,58),(9,179)],[(6,595)]],[[],[(5,595)],[],[],[(7,595)],[(8,-188)]]]
private def aG54 : L1M := [[[(11,292)],[(6,4982)],[(15,210)],[(16,210)],[(7,4982)],[(0,6968)],[(13,285)],[(17,188)]],[[(2,6589)],[(0,6895),(8,401)],[(9,330)],[(6,1367),(19,174)],[(1,6614)],[(3,6589)],[(4,6511)],[(7,1367),(20,174)]],[[(18,188)],[(5,6511)],[(14,285)],[(10,330)],[(12,292)]]]
private theorem ok1_54_0 : h1c aP54 4 25 64 8 aH54 aG54 0 21 = true := by decide
private def aP55 : LN := [1,2,4,7,8,10,15]
private def aH55 : L1M := [[[(20,323)],[(7,712)],[(5,728)],[(15,662)],[(3,728)],[(6,712)],[(14,662)]],[[(8,712)],[(20,-56),(21,-138),(22,286)],[(2,704)],[(18,651)],[(15,691)],[(0,728)],[(13,681)]],[[(2,728)],[(5,704)],[(20,-294),(21,-71),(22,-113)],[(11,728)],[],[(17,691)],[(9,728)]],[[(16,662)],[(19,651)],[(12,728)],[(20,160),(21,-151),(22,34),(23,-157)],[(7,728)],[(11,681)],[(0,712)]],[[(4,728)],[(16,691)],[],[(8,728)],[(20,-294),(21,-71),(22,-113)],[(3,704)],[(10,728)]],[[(9,712)],[(1,728)],[(14,691)],[(12,681)],[(4,704)],[(20,-56),(21,318)],[(18,651)]],[[(17,662)],[(10,681)],[(6,728)],[(1,712)],[(13,728)],[(19,651)],[(20,160),(21,97),(22,-121),(23,157)]]]
private def aG55 : L1M := [[[(17,342)],[(11,434)],[(2,2661)],[(26,226)],[(3,2661)],[(12,434)],[(27,226)],[(14,373)]],[[(21,313)],[(3,2320),(7,606)],[(5,1555)],[(15,373)],[(1,3204),(6,650)],[(11,-151),(19,315)],[(24,253)],[(0,7030)]],[[(4,1558)],[(22,276)],[(4,1334),(9,515)],[(25,253)],[(1,3270)],[(13,390)],[(12,-151),(20,315)],[(18,324)]],[[(23,276)],[(16,348)],[(2,2320),(8,576)],[(5,1336),(10,504)]]]
private theorem ok1_55_0 : h1c aP55 21 500 16 8 aH55 aG55 0 7 = true := by decide
private theorem ok1_55_7 : h1c aP55 21 500 16 8 aH55 aG55 7 7 = true := by decide
private theorem ok1_55_14 : h1c aP55 21 500 16 8 aH55 aG55 14 7 = true := by decide
private theorem ok1_55_21 : h1c aP55 21 500 16 8 aH55 aG55 21 7 = true := by decide
private def aP56 : LN := [2,3,5,7,8,10,11,15]
private def aH56 : L1M := [[[(18,253)],[(2,533)],[(14,560)],[(0,592)],[(16,535)],[(8,575)],[],[(5,593)]],[[(3,533)],[(18,90),(19,-213),(20,-99),(21,-25)],[(12,564)],[(10,568)],[(0,603)],[(4,535)],[(8,563)],[(9,582)]],[[(15,560)],[(13,564)],[(18,-10),(19,-80),(20,240)],[(7,585)],[(6,560)],[(0,596)],[(16,536)],[]],[[(1,592)],[(11,568)],[(6,585)],[(18,-157),(19,35),(20,-126),(21,149)],[(2,551)],[(14,541)],[(10,578)],[(8,561)]],[[(17,535)],[(1,603)],[(7,560)],[(3,551)],[(18,10),(19,253)],[(12,519)],[(14,541)],[(4,544)]],[[(9,575)],[(5,535)],[(1,596)],[(15,541)],[(13,519)],[(18,-79),(19,-36),(20,-203),(21,-123)],[(2,597)],[(0,562)]],[[],[(9,563)],[(17,536)],[(11,578)],[(15,541)],[(3,597)],[(18,209),(19,62),(20,129),(21,6)],[(10,567)]],[[(4,593)],[(8,582)],[],[(9,561)],[(5,544)],[(1,562)],[(11,567)],[(18,-164),(19,63),(20,149),(21,-94)]]]
private def aG56 : L1M := [[[(16,4991)],[(4,12053)],[(32,2701)],[(28,4244)],[(3,27176)],[(23,4631)],[(1,92020)],[(10,6100)]],[[(6,65),(14,5174)],[(15,5173)],[(3,5668),(21,819),(29,4062)],[(20,4695)],[(1,4784),(8,-768),(25,4512)],[(5,7332)],[(2,20223),(9,4634),(35,633)],[(18,4839)]],[[(23,-3057),(31,2876)],[(1,23374),(8,6674)],[(11,6076)],[(34,1684)],[(0,95604)],[(5,-2789),(26,4252)],[(18,542),(30,3610)],[(10,435),(33,2634)]],[[(2,26821),(9,6420)],[(7,6770)],[(19,4824)],[(2,41211)],[(13,5233)],[(12,5887)],[(0,-2492),(24,4570)],[(27,4251)]],[[(4,9393),(17,4968)],[(7,-223),(22,4658)],[(6,7049)],[(3,6135),(21,4668)]]]
private theorem ok1_56_0 : h1c aP56 1 20 64 128 aH56 aG56 0 6 = true := by decide
private theorem ok1_56_6 : h1c aP56 1 20 64 128 aH56 aG56 6 6 = true := by decide
private theorem ok1_56_12 : h1c aP56 1 20 64 128 aH56 aG56 12 6 = true := by decide
private theorem ok1_56_18 : h1c aP56 1 20 64 128 aH56 aG56 18 6 = true := by decide
private theorem ok1_56_24 : h1c aP56 1 20 64 128 aH56 aG56 24 6 = true := by decide
private theorem ok1_56_30 : h1c aP56 1 20 64 128 aH56 aG56 30 6 = true := by decide
private def aP57 : LN := [0,1,3,4,6,10,15]
private def aH57 : L1M := [[[(12,-67),(13,-95),(14,-156)],[(6,453)],[(9,452)],[(7,452)],[],[(4,451)],[(5,454)]],[[(7,453)],[(12,195)],[(8,453)],[(9,452)],[(0,466)],[(3,456)],[(11,449)]],[[(8,452)],[(9,453)],[(12,-68),(13,183),(14,-4)],[(6,453)],[],[],[]],[[(6,452)],[(8,452)],[(7,453)],[(12,-63),(13,-92),(14,161)],[],[(10,452)],[(2,453)]],[[],[(1,466)],[],[],[(12,-130),(13,-145)],[],[(3,460)]],[[(5,451)],[(2,456)],[],[(11,452)],[],[(12,-80),(13,178),(14,-3)],[(0,385)]],[[(4,454)],[(10,449)],[],[(3,453)],[(2,460)],[(1,385)],[(12,-58),(13,186)]]]
private def aG57 : L1M := [[[(6,26),(10,1035)],[(18,102),(19,852)],[(15,911)],[(9,167),(20,836)],[(3,18660)],[(24,615)],[(25,593)],[(11,90),(14,940)]],[[(9,1066)],[(6,47),(10,86),(13,992)],[(8,1196)],[(26,586)],[(1,2028),(23,649)],[(18,886)],[(11,1003)],[(0,20748)]],[[(5,17787)],[(4,17789)],[(15,99),(22,738)],[(2,18712)],[(27,197)],[(7,1242)],[(12,997)],[(1,20635)]],[[(21,827)],[(16,907)],[(6,3657)],[(2,-392),(17,897)]]]
private theorem ok1_57_0 : h1c aP57 3 50 32 32 aH57 aG57 0 7 = true := by decide
private theorem ok1_57_7 : h1c aP57 3 50 32 32 aH57 aG57 7 7 = true := by decide
private theorem ok1_57_14 : h1c aP57 3 50 32 32 aH57 aG57 14 7 = true := by decide
private theorem ok1_57_21 : h1c aP57 3 50 32 32 aH57 aG57 21 7 = true := by decide
private def aP58 : LN := [0,2,5,6,7,8,10]
private def aH58 : L1M := [[[(14,75),(15,-425),(16,70),(17,7)],[(3,1072)],[(8,984)],[(12,907)],[(10,964)],[(1,1000)],[]],[[(2,1072)],[(14,-9),(15,438)],[(1,967)],[(6,985)],[(8,983)],[(12,909)],[]],[[(9,984)],[(0,967)],[(14,-136),(15,59),(16,398)],[(4,1009)],[(3,1009)],[(2,1009)],[(8,965)]],[[(13,907)],[(7,985)],[(5,1009)],[(14,-128),(15,-368),(16,-131),(17,95)],[(4,1009)],[(3,1015)],[(6,957)]],[[(11,964)],[(9,983)],[(2,1009)],[(5,1009)],[(14,438)],[(4,1015)],[(1,1072)]],[[(0,1000)],[(13,909)],[(3,1009)],[(2,1015)],[(5,1015)],[(14,-171),(15,307),(16,-244),(17,-93)],[(10,924)]],[[],[],[(9,965)],[(7,957)],[(0,1072)],[(11,924)],[(14,-428),(15,45),(16,-75),(17,-21)]]]
private def aG58 : L1M := [[[(7,511)],[(22,370)],[(4,576)],[(5,564)],[(18,405)],[(2,3915),(3,777)],[(0,11427)],[(14,463)]],[[(18,-290),(26,281)],[(2,4429)],[(21,372)],[(4,-144),(24,354)],[(1,10968)],[(0,834),(8,508)],[(10,-36),(11,477)],[(1,733),(15,137),(27,272)]],[[(17,-81),(23,365)],[(19,391)],[(1,949),(15,452)],[(17,425)],[(12,-37),(20,384)],[(16,442)],[(12,469)],[(0,955),(8,-76),(25,345)]],[[(13,468)],[(10,480)],[(6,554)],[(9,506)]]]
private theorem ok1_58_0 : h1c aP58 59 1000 16 8 aH58 aG58 0 7 = true := by decide
private theorem ok1_58_7 : h1c aP58 59 1000 16 8 aH58 aG58 7 7 = true := by decide
private theorem ok1_58_14 : h1c aP58 59 1000 16 8 aH58 aG58 14 7 = true := by decide
private theorem ok1_58_21 : h1c aP58 59 1000 16 8 aH58 aG58 21 7 = true := by decide
private def aP59 : LN := [0,2,3,4,6,10,15]
private def aH59 : L1M := [[[(14,-292),(15,-409),(16,713)],[(7,2023)],[(6,2024)],[(9,2023)],[],[(12,2020)],[(13,2017)]],[[(6,2023)],[(14,-289),(15,823)],[(8,2023)],[(7,2024)],[(2,1989)],[(5,2026)],[(11,2014)]],[[(7,2024)],[(9,2023)],[(14,872)],[(8,2024)],[],[(10,2023)],[(4,2022)]],[[(8,2023)],[(6,2024)],[(9,2024)],[(14,-292),(15,-413),(16,-711)],[],[],[(0,1773)]],[[],[(3,1989)],[],[],[(14,410),(16,569)],[(2,2059)],[(1,2079)]],[[(13,2020)],[(4,2026)],[(11,2023)],[],[(3,2059)],[(14,-290),(15,-426),(16,-702)],[]],[[(12,2017)],[(10,2014)],[(5,2022)],[(1,1773)],[(0,2079)],[],[(14,-286),(15,-365),(16,-647)]]]
private def aG59 : L1M := [[[(3,138),(19,866)],[(23,818)],[(20,215),(26,643)],[(17,211),(22,834)],[(1,21345)],[(14,930)],[(21,859)],[(17,880)]],[[(3,134),(19,192),(24,767)],[(16,207),(25,728)],[(9,1006)],[(5,20),(11,990)],[(13,952)],[(16,896)],[(23,453),(27,505)],[(2,21130)]],[[(18,869)],[(15,909)],[(20,861)],[(0,23650)],[(4,19874)],[(10,995)],[(5,4241)],[(6,3990)]],[[(8,1056)],[(12,965)],[(3,20089)],[(0,2219),(7,1998)]]]
private theorem ok1_59_0 : h1c aP59 61 1000 32 8 aH59 aG59 0 7 = true := by decide
private theorem ok1_59_7 : h1c aP59 61 1000 32 8 aH59 aG59 7 7 = true := by decide
private theorem ok1_59_14 : h1c aP59 61 1000 32 8 aH59 aG59 14 7 = true := by decide
private theorem ok1_59_21 : h1c aP59 61 1000 32 8 aH59 aG59 21 7 = true := by decide
private def aP60 : LN := [0,1,3,4,5,6,10]
private def aH60 : L1M := [[[(12,-145),(13,-206),(14,-356)],[(5,1012)],[(4,1012)],[(2,1012)],[(0,906),(17,127)],[(11,896)],[]],[[(2,1012)],[(12,-145),(13,411)],[(3,1012)],[(4,1012)],[(8,829),(26,63)],[(0,1053)],[]],[[(3,1012)],[(4,1012)],[(12,436)],[(5,1012)],[(6,973)],[],[]],[[(5,1012)],[(3,1012)],[(2,1012)],[(12,-145),(13,-206),(14,356)],[(11,876),(20,111)],[(6,681),(22,88)],[]],[[(1,906),(18,127)],[(9,829),(27,63)],[(7,973)],[(10,876),(19,111)],[(12,17),(13,260),(14,77),(21,-83),(28,-40),(29,13)],[(5,974),(15,138)],[(0,1020),(17,47),(24,83)]],[[(10,896)],[(1,1053)],[],[(7,681),(23,88)],[(2,974),(16,138)],[(12,208),(13,-337),(14,-43),(21,111)],[(8,931)]],[[],[],[],[],[(1,1020),(18,47),(25,83)],[(9,931)],[(12,-200),(13,-326),(14,-160),(21,93),(28,56)]]]
private def aG60 : L1M := [[[(20,447)],[(19,-41),(22,342)],[(21,-41),(26,251)],[(24,268)],[(5,4598),(9,2339)],[(6,3009),(10,2065)],[(4,10172)],[(18,465)]],[[(24,-137),(27,214)],[(20,-41),(23,342)],[(6,4607)],[(13,1651)],[(0,11683)],[(19,455)],[(18,-40),(25,252)],[(16,966)]],[[(3,10557)],[(1,11586)],[(21,447)],[(3,4846),(11,1855)],[(5,7723)],[(2,10865)],[(4,1182),(8,2387)],[(0,2215),(7,2580)]],[[(12,1692)],[(14,1195)],[(15,1085)],[(17,786)]]]
private theorem ok1_60_0 : h1c aP60 61 1000 16 8 aH60 aG60 0 7 = true := by decide
private theorem ok1_60_7 : h1c aP60 61 1000 16 8 aH60 aG60 7 7 = true := by decide
private theorem ok1_60_14 : h1c aP60 61 1000 16 8 aH60 aG60 14 7 = true := by decide
private theorem ok1_60_21 : h1c aP60 61 1000 16 8 aH60 aG60 21 7 = true := by decide
private def aP61 : LN := [1,2,5,7,10,11]
private def aH61 : L1M := [[[],[(2,298)],[(8,298)],[(10,298)],[(0,298)],[]],[[(3,298)],[],[(4,298)],[(5,298)],[],[(0,290),(16,69)]],[[(9,298)],[(6,298)],[],[],[(5,290),(20,69)],[(10,290),(12,69)]],[[(11,298)],[(7,298)],[],[],[(4,290),(21,69)],[(8,290),(14,69)]],[[(1,298)],[],[(7,290),(22,69)],[(6,290),(23,69)],[],[(2,290),(18,69)]],[[],[(1,290),(17,69)],[(11,290),(13,69)],[(9,290),(15,69)],[(3,290),(19,69)],[]]]
private def aG61 : L1M := [[[(15,107)],[(3,974)],[(4,974)],[(5,974)],[(6,974)],[(0,3509)],[(16,107)],[(7,974)]],[[(8,974)],[(0,3033),(1,1765)],[(9,970)],[(17,107)],[(0,3033),(1,818),(2,1564)],[(10,970)],[(11,970)],[(18,107)]],[[(12,970)],[(13,970)],[(19,107)],[(14,970)],[(20,107)]]]
private theorem ok1_61_0 : h1c aP61 31 125 16 8 aH61 aG61 0 21 = true := by decide
private def l1Grids : List (Nat × Nat) := [(1087,48),(39,177),(1063,176),(3196,90),(3179,136),(1133,141),(1070,176),(1127,138),(1145,131),(1253,171),(3182,117),(1131,161),(3117,174),(2017,45),(1267,85),(101,248),(2019,42),(1261,57),(1252,176),(1068,248),(3118,176),(1130,248),(1262,118),(99,248),(33855,36),(33887,40),(3254,104),(1146,173),(3125,174),(3313,85),(3314,89),(3427,146),(1258,146),(3188,132),(7219,146),(1513,59),(111,61),(34009,124),(33881,175),(1135,61),(1507,58),(33910,76),(34034,59),(33916,82),(239,51),(34249,62),(34284,46),(1505,61),(1071,61),(33879,60),(40546,51),(47,61),(1512,59),(34041,57),(3115,160),(34198,42),(36268,50),(33883,60),(1509,59),(33885,61),(1147,61),(3238,248)]
private def l1Pts : List LN := [aP0,aP1,aP2,aP3,aP4,aP5,aP6,aP7,aP8,aP9,aP10,aP11,aP12,aP13,aP14,aP15,aP16,aP17,aP18,aP19,aP20,aP21,aP22,aP23,aP24,aP25,aP26,aP27,aP28,aP29,aP30,aP31,aP32,aP33,aP34,aP35,aP36,aP37,aP38,aP39,aP40,aP41,aP42,aP43,aP44,aP45,aP46,aP47,aP48,aP49,aP50,aP51,aP52,aP53,aP54,aP55,aP56,aP57,aP58,aP59,aP60,aP61]
private def bP0 : LN := [1,2,3,5,6,10]
private def bH0 : L2M := [[[[(2,94),(23,119),(44,-11),(48,148),(59,-44),(65,154)],[(21,-109),(33,942)],[],[(32,973)],[(27,619),(78,45)],[]],[[(5,-25),(10,509),(16,397),(42,23),(49,17),(54,526),(64,40)],[(2,51),(23,929),(44,38),(48,-173),(59,8),(65,-30)],[(21,-109),(33,942)],[(15,224),(17,-385),(39,900)],[(32,801),(38,515),(72,96)],[]],[[(0,864),(47,764)],[(5,718),(10,224),(16,1106)],[(2,449),(23,522),(44,-187),(48,743)],[(28,1020)],[(15,1116)],[(58,488)]],[[(4,-88),(11,604),(45,547),(46,91),(50,191),(67,140)],[(20,1077)],[],[(2,549),(23,-15),(44,-565),(48,-142),(59,-70),(65,-51),(68,131)],[(21,550),(33,741),(75,89)],[(27,1022)]],[[(3,328),(6,239),(29,219),(43,169),(52,111),(53,623)],[(4,991),(11,501),(45,785)],[(20,96),(25,1040)],[(5,600),(10,1212)],[(2,597),(23,-61),(44,833)],[(32,904),(38,47),(72,71)]],[[(1,408),(51,230),(55,609)],[(9,123),(12,288),(14,1135)],[(19,-19),(37,915)],[(3,624),(6,467),(29,1011)],[(4,575),(11,1207)],[(2,419),(23,281),(44,6),(48,223),(59,438)]]],[[[(0,809),(47,-295),(56,-31),(57,-513),(82,30)],[(5,37),(10,-7),(16,128),(42,-46),(49,20),(54,-220),(64,-8)],[(2,157),(23,1053)],[(22,631),(28,-492),(77,-38)],[(15,-203),(17,-111),(39,872),(70,116)],[]],[[(34,938)],[(0,620),(47,-469),(56,-65),(57,-495),(82,26)],[(5,551),(10,-249),(16,51),(42,214),(49,-121),(54,610)],[(31,579)],[(22,1054)],[]],[[(3,660),(6,737),(29,-217),(43,861)],[(4,560),(11,-101),(45,117),(46,774)],[(20,871),(25,-197),(73,26)],[(5,429),(10,280),(16,-141),(42,25),(49,709)],[(2,968),(23,943),(44,-23),(48,-10),(59,-30),(68,-30)],[(32,-290),(38,909)]],[[(7,432),(8,26),(13,1139)],[(3,348),(6,251),(29,-405),(43,-313),(52,675)],[(4,1393)],[(0,1559)],[(5,407),(10,502),(16,-383),(42,-226),(49,-595),(54,-262),(64,158)],[(15,-203),(17,-111),(39,872),(70,116)]],[[(24,149),(36,916)],[(1,786),(51,692)],[(9,110),(12,1202)],[(7,-499),(8,-149),(13,577),(35,796),(74,88)],[(3,260),(6,1335)],[(5,488),(10,544),(16,38),(42,877)]]],[[[],[(34,938)],[(0,114),(47,135),(56,174),(57,-93),(82,23)],[],[(31,1001)],[]],[[(7,-52),(8,1253)],[(3,1408)],[(4,450),(11,60),(45,180),(46,38),(50,696)],[(0,492),(47,-149),(56,64),(57,543)],[(5,1371)],[(15,114),(17,1103)]],[[(41,525),(83,23)],[(7,1262)],[(3,453),(6,251),(29,9),(43,-139),(52,-554),(53,304),(60,-14),(66,-84)],[(34,765)],[(0,596),(47,141),(56,-188),(57,211),(82,-24)],[(22,568),(28,717),(77,68)]],[[],[(24,496),(36,683),(61,429)],[(1,621),(51,25),(55,230),(62,370)],[(41,883)],[(7,232),(8,334),(13,-499),(35,937)],[(0,659),(47,54),(56,577)]]],[[[(9,743),(12,-390),(14,-310),(18,414),(71,105)],[(19,461),(37,-149),(80,33)],[],[(4,152),(11,108),(45,12),(46,36),(50,-65),(67,-53),(76,86)],[(20,780),(25,-290),(73,93)],[(21,1057)]],[[(1,1549)],[(9,267),(12,-270),(14,-95),(18,1092)],[(19,1084)],[(3,495),(6,-132),(29,204),(43,469),(52,-184),(53,-425),(60,-32),(66,144)],[(4,537),(11,-23),(45,-125),(46,-630),(50,-246),(67,82),(76,-9)],[(2,1416)]],[[(40,884)],[(26,478)],[],[(1,525),(51,-95),(55,-194),(62,-269),(63,207)],[(9,1235)],[(4,371),(11,413),(45,-283),(46,411),(50,310),(67,-102),(76,30),(84,3)]]],[[[(24,524),(36,-411),(61,-76),(81,31)],[(1,905),(51,-117),(55,-133),(62,145),(63,-73),(69,126)],[(9,-429),(12,213),(14,-95),(18,954),(71,14)],[(7,736),(8,-317),(13,382),(35,-148),(74,92)],[(3,-30),(6,122),(29,-5),(43,150),(52,-126),(53,17),(60,-83)],[(5,509),(10,606),(16,-350),(42,-65),(49,-591),(54,-305),(64,156)]],[[(30,627)],[(40,865),(79,40)],[(26,1029)],[(24,1048)],[(1,720),(51,-277),(55,-129),(62,116),(63,-73),(69,125)],[(3,65),(6,456),(29,429),(43,-460),(52,-26),(53,-86),(60,431)]]],[[[],[],[],[(30,1008)],[(40,865),(79,40)],[(1,171),(51,137),(55,-24),(62,148)]]]]
private def bG0 : L2M := [[[[(50,675)],[(49,675)],[(41,742)],[(26,1342)],[(9,6282),(22,1763)],[(6,8033)]],[[(41,-5),(45,708)],[(39,-124),(53,606)],[(9,7518)],[(8,6229),(18,2146),(25,1456)],[(1,2460),(13,6612)]],[[(17,4433)],[(8,7605)],[(5,5166),(31,964)],[(7,7943)]],[[(24,1588)],[(6,4801),(15,4592),(20,2428)],[(10,7450)]],[[(1,-1381),(13,-1809),(19,2025),(23,1637)],[(2,8451)]],[[(3,8398)]]],[[[(39,759)],[(17,813),(38,759)],[(8,1985),(18,2700)],[(5,-11),(31,119),(47,687)],[(7,-3114),(14,6017)]],[[(54,594)],[(5,8037)],[(4,4684),(32,876)],[(16,4920)]],[[(6,1861),(15,5594)],[(1,4443),(13,504),(19,2615)],[(2,4602),(29,181),(33,873)]],[[(7,-616),(14,1148),(28,211),(44,723)],[(0,3540),(34,852)]],[[(42,121),(43,724)]]],[[[(51,675)],[(4,8213)],[(52,674)],[(11,7287)]],[[(1,8549)],[(7,404),(14,5304),(28,1279)],[(0,8984)]],[[(16,-918),(35,779)],[(40,757)]],[[(12,6615)]]],[[[(27,1318)],[(10,2880),(21,1768)],[(30,1021)]],[[(2,1758),(29,1186)],[(3,3369),(55,429)]],[[(46,696)]]],[[[(0,687),(34,-33),(37,761)],[(42,736)]],[[(36,765)]]],[[[(48,683)]]]]
private theorem ok2s_0 : (sp4Sorted bH0 && sp4Sorted bG0) = true := by decide
private theorem ok2_0_0 : h2cSlice bP0 173 1000 16 8 bH0 bG0 0 3 = true := by decide
private theorem ok2_0_1 : h2cSlice bP0 173 1000 16 8 bH0 bG0 3 3 = true := by decide
private theorem ok2_0_2 : h2cSlice bP0 173 1000 16 8 bH0 bG0 6 3 = true := by decide
private theorem ok2_0_3 : h2cSlice bP0 173 1000 16 8 bH0 bG0 9 3 = true := by decide
private theorem ok2_0_4 : h2cSlice bP0 173 1000 16 8 bH0 bG0 12 3 = true := by decide
private theorem ok2_0_5 : h2cSlice bP0 173 1000 16 8 bH0 bG0 15 3 = true := by decide
private theorem ok2_0_6 : h2cSlice bP0 173 1000 16 8 bH0 bG0 18 3 = true := by decide
private def bP1 : LN := [0,1,2,5,6,7,10]
private def bH1 : L2M := [[[[(1,155),(17,93),(40,56),(55,-78),(67,144),(81,21)],[(42,889)],[],[(24,531),(51,658)],[(69,201)],[],[]],[[(5,323),(8,-180),(14,364),(22,294),(43,-427),(72,-411),(80,-50)],[(1,393),(17,-316),(40,204),(55,613),(67,-207),(81,-23)],[(42,895)],[(27,807),(39,551),(46,-277)],[(24,387),(51,629)],[(69,541)],[]],[[(7,472),(18,420),(28,141),(41,138),(56,739)],[(5,1376)],[(1,833),(17,127),(40,-143),(55,-152),(67,548)],[(26,55),(32,991)],[(27,56),(39,141),(46,832)],[(24,1114)],[(74,460)]],[[(9,311),(10,108),(25,-182),(37,-327),(52,437),(66,399),(70,-389),(82,40)],[(29,1021)],[(57,59)],[(1,-101),(17,611),(40,-16),(55,621),(67,-55),(81,-57)],[(42,758)],[],[(24,436),(51,804)]],[[(0,119),(3,313),(4,137),(12,390),(16,128),(20,495),(47,226),(68,543)],[(9,593),(10,444),(25,646),(37,-461),(52,242),(66,601)],[(29,136),(34,187),(61,-485)],[(5,529),(8,364),(14,297),(22,1137)],[(1,872),(17,253),(40,-237),(55,-570),(67,237),(81,63)],[(42,780)],[(27,-318),(39,902)]],[[(2,58),(11,519),(13,259),(49,-285),(73,176),(77,-160)],[(0,428),(3,257),(4,406),(12,1260)],[(9,1319)],[(7,695),(18,95),(28,1042)],[(5,444),(8,7),(14,1242)],[(1,292),(17,183),(40,12),(55,-190),(67,-475),(81,-58)],[(26,1089)]],[[(6,807),(35,-77),(60,680)],[(33,203),(50,767)],[(65,170),(78,332)],[(9,598),(10,439),(25,-290),(37,508),(52,761)],[(29,109),(34,937)],[(57,736)],[(1,410),(17,429),(40,899)]]],[[[(7,71),(18,642),(28,-188),(41,588),(56,37),(76,133)],[(5,125),(8,-34),(14,-27),(22,11),(43,65),(72,160),(80,19)],[(1,565),(17,-281),(40,192),(55,572),(67,-88),(81,-19)],[(26,-221),(32,-308),(54,546),(75,-10)],[(27,702),(39,138),(46,-336)],[(24,-305),(51,468)],[(74,-78)]],[[(30,727),(59,-585)],[(7,-44),(18,555),(28,-207),(41,586),(56,-117),(76,123)],[(5,369),(8,386),(14,-166),(22,-352),(43,100),(72,-464),(80,-56)],[(44,711)],[(26,-360),(32,391),(54,668),(75,183)],[(27,1049)],[]],[[(0,353),(3,506),(4,356),(12,-300),(16,-175),(20,1154)],[(9,536),(10,-57),(25,317),(37,323),(52,-409),(66,300),(70,146),(82,-31)],[(29,767),(34,-177),(61,422)],[(5,292),(8,-269),(14,193),(22,360),(43,731),(72,50),(80,-55)],[(1,827),(17,463),(40,183),(55,742)],[(42,-197)],[(27,773),(39,215),(46,-196)]],[[(2,605),(11,164),(13,1244)],[(0,327),(3,-443),(4,332),(12,101),(16,-27),(20,500),(47,-234),(68,-278)],[(9,366),(10,417),(25,1092)],[(7,544),(18,1168)],[(5,-368),(8,690),(14,228),(22,301),(43,-110),(72,-90),(80,17)],[(1,1443)],[(26,-42),(32,-388),(54,744)]],[[(36,880)],[(2,712),(11,-112),(13,411),(49,-54),(73,-423),(77,42)],[(0,1456)],[(30,231),(59,694)],[(7,530),(18,524),(28,134),(41,896)],[(5,411),(8,222),(14,502),(22,-230),(43,185),(72,481)],[(44,-286)]],[[(15,82),(21,240),(23,1121)],[(6,694),(35,-118),(60,-113),(64,-621),(79,-117)],[(33,359),(50,805)],[(0,615),(3,-117),(4,20),(12,85),(16,341),(20,763),(47,828)],[(9,407),(10,475),(25,376),(37,918)],[(29,-330),(34,416),(61,670)],[(5,481),(8,282),(14,48),(22,120),(43,304),(72,212),(80,269)]]],[[[(63,156)],[(30,728),(59,-538)],[(7,160),(18,15),(28,-44),(41,-56),(56,147),(76,101)],[(62,145)],[(44,782)],[(26,-221),(32,757),(54,323),(75,262)],[]],[[(2,578),(11,1269)],[(0,206),(3,98),(4,1378)],[(9,296),(10,326),(25,242),(37,17),(52,-229),(66,-388),(70,-404),(82,-10)],[(7,271),(18,300),(28,366),(41,-365),(56,101),(76,249)],[(5,706),(8,235),(14,342),(22,-332),(43,883)],[(1,594),(17,1180)],[(26,245),(32,735),(54,332),(75,453)]],[[(36,-68)],[(2,503),(11,283),(13,590),(49,814)],[(0,512),(3,-151),(4,395),(12,-36),(16,349),(20,-205),(47,93),(68,356)],[(30,599),(59,-504)],[(7,338),(18,563),(28,66),(41,-357),(56,-47),(76,-337)],[(5,345),(8,1331)],[(44,862)]],[[],[(36,926)],[(2,328),(11,307),(13,-380),(49,560),(73,197),(77,-132)],[(63,296)],[(30,1006)],[(7,369),(18,-352),(28,376),(41,576),(56,-209),(76,-136)],[(62,665)]],[[(19,1160)],[(15,236),(21,1153)],[(6,395),(35,504),(60,83),(64,-625),(79,37)],[(2,1434)],[(0,123),(3,560),(4,286),(12,173),(16,1193)],[(9,145),(10,1289)],[(7,563),(18,267),(28,-389),(41,-121),(56,-235),(76,371)]]],[[[(6,538),(35,359),(60,-28),(64,642)],[(33,567),(50,-532)],[(65,20),(78,-54)],[(9,51),(10,37),(25,-10),(37,37),(52,45),(66,-192),(70,110),(82,21)],[(29,699),(34,-278),(61,241)],[(57,-62)],[(1,36),(17,727),(40,129),(55,559),(67,11),(81,31)]],[[(15,469),(21,-142),(23,-57),(31,-619),(53,722)],[(6,1357)],[(33,568),(50,-597)],[(0,82),(3,405),(4,265),(12,-303),(16,-330),(20,215),(47,525),(68,184)],[(9,-217),(10,367),(25,643),(37,-291),(52,287),(66,68),(70,-78),(82,9)],[(29,739),(34,-317),(61,267)],[(5,-20),(8,556),(14,422),(22,833),(43,742),(72,40),(80,30)]],[[(19,164),(38,904)],[(15,-585),(21,338),(23,-94),(31,274),(53,750)],[(6,966),(35,927)],[(2,625),(11,-165),(13,474),(49,-439),(73,473)],[(0,213),(3,1430)],[(9,471),(10,379),(25,144),(37,-258),(52,-252),(66,217),(70,541)],[(7,1335)]],[[(45,811)],[(48,709)],[(58,85)],[(6,342),(35,454),(60,-64),(64,625),(79,-13)],[(33,982)],[(65,601)],[(9,-50),(10,355),(25,-162),(37,523),(52,37),(66,414),(70,-259),(82,-31)]]],[[[(19,-196),(38,7)],[(15,632),(21,-287),(23,-222),(31,-265),(53,307)],[(6,776),(35,-330),(60,37),(64,-337),(79,72)],[(2,129),(11,-38),(13,776),(49,323),(73,22),(77,3)],[(0,-68),(3,131),(4,-17),(12,-5),(16,101),(20,35),(47,-126)],[(9,-117),(10,454),(25,675),(37,-357),(52,226),(66,100),(70,19),(82,11)],[(7,483),(18,598),(41,-430),(56,-61),(76,-240)]],[[(71,498)],[(19,-276),(38,658)],[(15,699),(21,-510),(23,-288),(31,219),(53,672)],[(36,835)],[(2,-29),(11,-14),(13,684),(49,428),(73,-22),(77,-27)],[(0,531),(3,331),(4,-208),(12,306),(16,-188),(20,-424),(47,198),(68,-126)],[(30,419),(59,670)]],[[],[(45,692)],[(48,808)],[(15,1198)],[(6,661),(35,-424),(60,49),(64,-197),(79,32)],[(33,422),(50,620)],[(3,40),(4,-8),(12,243),(16,283),(20,32),(47,573),(68,-365)]]],[[[],[(71,448)],[(19,-99),(38,857)],[],[(36,846)],[(2,126),(11,86),(13,36),(49,-141),(73,-73),(77,115)],[(63,654)]],[[],[],[(45,837)],[(19,60),(38,870)],[(15,208),(21,331),(23,234),(31,991)],[(6,619),(35,-52),(60,-274),(64,-358),(79,276)],[(2,416),(11,209),(13,388),(49,-156),(73,-271),(77,370)]]],[[[],[],[],[(45,833)],[(48,816)],[(58,728)],[(6,163),(35,129),(60,21),(64,-125),(79,61)]]]]
private def bG1 : L2M := [[[[(71,585)],[(55,673)],[(31,-93),(75,552)],[(77,543)],[(16,1878)],[(5,7767)],[(43,773)]],[[(31,919)],[(21,-89),(57,645)],[(16,686),(46,764)],[(5,4416),(27,-316),(33,173),(45,771)],[(2,8155)],[(8,7573)]],[[(38,-65),(72,575)],[(5,7138),(27,111),(33,897)],[(2,467),(23,253),(36,59),(56,670)],[(1,8370)],[(0,783),(6,7690)]],[[(43,-107),(51,714)],[(8,3850),(22,-418),(35,864)],[(0,8418)],[(37,181),(76,549)]],[[(0,-1859),(6,735),(17,-259),(20,62),(28,119),(53,707)],[(9,7302)],[(12,5073),(19,662),(67,595)]],[[(3,5675),(14,5115)],[(4,7926)]],[[(44,24),(81,528)]]],[[[(21,1148)],[(38,858)],[(5,552),(27,1048)],[(2,3329),(23,1112)],[(1,-901),(40,-5),(41,-61),(61,631)],[(0,-278),(6,-4230),(17,-212),(20,1201)]],[[(58,641)],[(2,7962),(23,-294),(36,861)],[(1,2741),(40,813)],[(62,-149),(74,558)],[(9,765),(18,1500)]],[[(8,271),(22,1121)],[(0,2292),(6,-1391),(17,1550)],[(9,2583),(18,331),(25,-38),(32,246),(54,694)],[(12,6040)]],[[(9,1448),(18,87),(25,1068)],[(3,1660),(14,2309),(30,-91),(34,-15),(59,637)],[(4,808),(11,4227),(26,-650),(42,803)]],[[(15,3305)],[(24,-4),(49,189),(73,202),(83,507)]],[[(13,6025)]]],[[[(66,605)],[(1,6206),(40,10),(41,811)],[(62,628)],[(78,540)],[(3,3643),(14,-3264),(30,-46),(34,873)]],[[(0,7220),(6,-876),(17,-211),(20,-25),(28,927)],[(9,3469),(18,290),(25,-352),(32,912)],[(3,8017)],[(4,2471),(11,6569)]],[[(3,397),(14,-141),(30,922)],[(15,2323),(79,540)],[(24,-111),(49,720)]],[[(65,609)],[(7,7583)]],[[(10,4066),(39,55),(52,714)]]],[[[(37,860)],[(12,1538),(19,1255)],[(4,-1999),(11,3882),(26,-138),(42,148),(50,717)],[(44,772)]],[[(4,-303),(11,958),(26,1059)],[(24,6),(49,-27),(73,565)],[(13,2257),(29,925)]],[[(7,4757),(48,751)],[(10,6959)]],[[(70,588)]]],[[[(24,1103)],[(7,922),(48,136),(82,520)],[(10,605),(39,854)]],[[(60,636)],[(47,760)]],[[(64,617)]]],[[[(69,589)],[(63,626)]],[[(80,537)]]],[[[(68,590)]]]]
private theorem ok2s_1 : (sp4Sorted bH1 && sp4Sorted bG1) = true := by decide
private theorem ok2_1_0 : h2cSlice bP1 33 200 32 8 bH1 bG1 0 3 = true := by decide
private theorem ok2_1_1 : h2cSlice bP1 33 200 32 8 bH1 bG1 3 3 = true := by decide
private theorem ok2_1_2 : h2cSlice bP1 33 200 32 8 bH1 bG1 6 3 = true := by decide
private theorem ok2_1_3 : h2cSlice bP1 33 200 32 8 bH1 bG1 9 3 = true := by decide
private theorem ok2_1_4 : h2cSlice bP1 33 200 32 8 bH1 bG1 12 3 = true := by decide
private theorem ok2_1_5 : h2cSlice bP1 33 200 32 8 bH1 bG1 15 3 = true := by decide
private theorem ok2_1_6 : h2cSlice bP1 33 200 32 8 bH1 bG1 18 3 = true := by decide
private theorem ok2_1_7 : h2cSlice bP1 33 200 32 8 bH1 bG1 21 3 = true := by decide
private theorem ok2_1_8 : h2cSlice bP1 33 200 32 8 bH1 bG1 24 3 = true := by decide
private theorem ok2_1_9 : h2cSlice bP1 33 200 32 8 bH1 bG1 27 3 = true := by decide
private def bP2 : LN := [0,1,2,5,6]
private def bH2 : L2M := [[[[(0,34),(31,11),(36,6),(39,3),(41,7),(42,84)],[(22,323)],[],[(17,360)],[]],[[(4,44),(5,141),(8,68),(29,261)],[(0,220),(31,242)],[(22,323)],[(6,381)],[(17,244)]],[[(1,236),(32,-47),(35,215)],[(4,222),(5,143),(8,374)],[(0,236),(31,-47),(36,215)],[(7,101),(23,298)],[(6,101),(24,298)]],[[(2,171),(19,-19),(33,221)],[(10,13),(14,227),(26,281)],[],[(0,181),(31,-140),(36,-37),(39,140)],[(22,272),(55,29)]],[[(3,171),(20,-19),(34,221)],[(2,479)],[(10,372)],[(4,192),(5,422)],[(0,181),(31,-140),(36,-37),(39,-93),(41,105)]]],[[[(1,273),(32,235),(35,44),(43,17)],[(4,6),(5,4),(8,47),(29,-60),(30,-51)],[(0,273),(31,235),(36,44),(42,17)],[(7,216),(23,-119),(49,54)],[(6,216),(24,-119),(50,54)]],[[(21,323)],[(1,220),(32,242)],[(4,147),(5,-18),(8,68),(29,41),(30,258)],[(18,244)],[(7,381)]],[[(3,479)],[(2,105),(19,46),(27,266)],[(10,13),(14,361)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,179)],[(0,495)]],[[(9,13),(15,227),(25,281)],[(3,105),(20,46),(28,266)],[(2,325),(19,351)],[(1,495)],[(4,152),(5,98),(8,-87),(29,-25),(30,-21),(37,-159),(44,83)]]],[[[],[(21,323)],[(1,34),(32,11),(35,6),(38,3),(40,7),(43,84)],[],[(18,360)]],[[(9,372)],[(3,325),(20,351)],[(2,102),(19,138),(33,221)],[(1,181),(32,-140),(35,-37),(38,140)],[(4,464)]],[[],[(9,13),(15,361)],[(3,102),(20,138),(34,221)],[(21,272),(54,29)],[(1,181),(32,-140),(35,-37),(38,-93),(40,105)]]],[[[(13,-25),(16,361)],[(11,251),(52,32)],[],[(2,10),(19,4)],[(10,-95),(14,277),(26,132),(47,55)]],[[(12,365)],[(13,213),(16,229),(51,52)],[(11,365)],[(3,166),(20,72),(28,-180),(34,-140),(45,55)],[(2,166),(19,72),(27,-180),(33,-140),(46,55)]]],[[[],[(12,251),(53,32)],[(13,362)],[(9,-95),(15,277),(25,132),(48,55)],[(3,10),(20,4)]]]]
private def bG2 : L2M := [[[[(29,240)],[(28,265)],[(8,2511)],[(27,408)],[(7,2908)]],[[(8,507),(33,193)],[(19,937)],[(7,1930),(25,671)],[(1,3107)]],[[(9,2511)],[(1,782),(11,2440)],[(0,778),(10,2442)]],[[(20,903)],[(3,3035)]],[[(4,-197),(5,3025)]]],[[[(19,181),(34,150)],[(9,504),(32,193)],[(1,1694),(11,-887),(18,1010)],[(0,1693),(10,-883),(17,1015)]],[[(31,234)],[(0,3113)],[(6,1937),(24,676)]],[[(3,1929),(15,1194)],[(4,1638),(5,1740),(12,1511)]],[[(2,1941),(16,1170)]]],[[[(30,240)],[(6,2910)],[(26,415)]],[[(4,3034)],[(2,3038)]],[[(21,901)]]],[[[(22,768)],[(13,1198)]],[[(14,1198)]]],[[[(23,768)]]]]
private theorem ok2s_2 : (sp4Sorted bH2 && sp4Sorted bG2) = true := by decide
private theorem ok2_2_0 : h2cSlice bP2 22 125 16 8 bH2 bG2 0 5 = true := by decide
private theorem ok2_2_1 : h2cSlice bP2 22 125 16 8 bH2 bG2 5 5 = true := by decide
private theorem ok2_2_2 : h2cSlice bP2 22 125 16 8 bH2 bG2 10 5 = true := by decide
private def bP3 : LN := [0,1,3,5,6]
private def bH3 : L2M := [[[[(3,31),(20,5),(29,17),(33,-12),(37,-33),(45,16)],[(5,6)],[(10,-7),(15,182)],[(12,184)],[]],[[(4,104),(19,19),(30,132)],[(3,104),(20,19),(29,132)],[(2,259)],[(13,174),(22,47)],[(12,174),(23,47)]],[[(2,97),(25,-54),(28,142)],[(10,-7),(15,182)],[(3,73),(20,166),(29,-29),(37,6),(45,-3)],[(21,157)],[]],[[(0,116),(32,-27),(36,-67),(42,-9)],[(7,141)],[(26,150)],[(3,98),(20,8),(29,-45),(33,89)],[(5,208)]],[[(1,116),(31,-27),(35,-67),(43,-9)],[(0,275)],[(9,189)],[(4,259)],[(3,98),(20,8),(29,-45),(33,-67),(37,58)]]],[[[(6,6)],[(4,31),(19,5),(30,17),(34,-12),(38,-33),(44,16)],[(11,-7),(14,182)],[],[(13,184)]],[[(11,-7),(14,182)],[(2,97),(25,152)],[(4,73),(19,166),(30,-29),(38,6),(44,-3)],[],[(21,157)]],[[(1,275)],[(0,116),(32,-27),(36,67)],[(9,69),(18,-89),(24,152)],[(4,98),(19,8),(30,-45),(34,89)],[(3,259)]],[[(8,141)],[(1,116),(31,-27),(35,67)],[(27,150)],[(6,208)],[(4,98),(19,8),(30,-45),(34,-67),(38,58)]]],[[[(4,100),(19,170)],[(3,100),(20,170)],[(2,13),(25,-19),(28,-28)],[(13,-33),(22,152)],[(12,-33),(23,152)]],[[(9,-66),(18,92),(24,152)],[(26,144),(39,42)],[(0,97),(32,13),(42,28)],[(2,95),(25,-3),(28,-4),(41,36)],[(10,184)]],[[(27,144),(40,42)],[(9,55),(18,181)],[(1,97),(31,13),(43,28)],[(11,184)],[(2,95),(25,-3),(28,-4),(41,36)]]],[[[(16,182)],[],[],[(0,14)],[(7,191)]],[[(17,156)],[(16,156)],[],[(1,92),(31,102)],[(0,92),(32,102)]]],[[[],[(17,182)],[],[(8,191)],[(1,14)]]]]
private def bG3 : L2M := [[[[(29,273)],[(14,2811)],[(31,263)],[(19,1994)],[(7,3559)]],[[(15,2811)],[(11,3169)],[(7,2288),(12,491),(16,2046)],[(8,2288),(13,497),(17,2044)]],[[(14,550),(33,205)],[(3,3957)],[(0,1342),(1,4477)]],[[(21,1937)],[(10,2094),(25,1413)]],[[(9,3500)]]],[[[(30,273)],[(32,251)],[(8,3559)],[(18,2005)]],[[(15,550),(34,101)],[(0,4680)],[(4,3926)]],[[(10,3497)],[(9,2092),(24,1415)]],[[(20,1941)]]],[[[(11,607),(28,279)],[(7,-436),(12,2886)],[(8,-448),(13,2884)]],[[(5,3839)],[(2,4333)]],[[(6,3839)]]],[[[(26,856)],[(22,1804)]],[[(23,1804)]]],[[[(27,856)]]]]
private theorem ok2s_3 : (sp4Sorted bH3 && sp4Sorted bG3) = true := by decide
private theorem ok2_3_0 : h2cSlice bP3 7 40 16 16 bH3 bG3 0 5 = true := by decide
private theorem ok2_3_1 : h2cSlice bP3 7 40 16 16 bH3 bG3 5 5 = true := by decide
private theorem ok2_3_2 : h2cSlice bP3 7 40 16 16 bH3 bG3 10 5 = true := by decide
private def bP4 : LN := [0,1,2,5,6,7]
private def bH4 : L2M := [[[[(4,60),(11,63),(31,195),(43,-20),(51,-79),(59,29),(68,-97),(82,92)],[(24,974)],[],[(19,890),(48,456),(74,34),(88,61)],[(35,807),(97,57)],[]],[[(0,373),(7,312),(9,-242),(15,-343),(26,211),(54,567)],[(4,-157),(11,780),(31,-188),(43,340),(51,-253),(59,184),(68,19),(82,-18)],[(24,974)],[(16,1072)],[(19,422),(48,775)],[(35,843)]],[[(2,428),(13,533),(30,907)],[(0,1469)],[(4,428),(11,533),(31,907)],[(21,1050)],[(16,37),(36,829)],[(19,1050)]],[[(3,567),(10,281),(29,-203),(42,-474),(50,-171),(58,6),(69,127),(85,-14),(91,59)],[(23,794),(41,392),(81,95)],[(67,174)],[(4,567),(11,281),(31,-203),(43,-474),(51,-171),(59,6),(68,127),(82,-14),(90,59)],[(24,794),(38,392),(78,95)],[(65,174)]],[[(1,357),(6,273),(8,292),(14,-63),(27,-110),(55,-205),(57,325)],[(3,539),(10,1234)],[(23,-361),(41,804)],[(0,525),(7,467),(9,532),(15,-560),(26,954)],[(4,390),(11,242),(31,80),(43,75),(51,684)],[(24,794),(38,392),(78,92),(103,22)]],[[(5,567),(12,281),(28,-203),(44,-474),(52,-171),(61,6),(71,141)],[(1,525),(6,-91),(8,1310)],[(3,1373)],[(2,1373)],[(0,525),(7,1313)],[(4,567),(11,-119),(31,32),(43,574),(51,-171),(59,6),(68,141)]]],[[[(2,-62),(13,895),(30,25),(45,336),(53,-268),(60,190)],[(0,140),(7,-10),(9,-10),(26,-4),(54,-220)],[(4,-62),(11,895),(31,25),(43,336),(51,-268),(59,190)],[(21,-169),(47,629),(73,117)],[(16,638),(36,-243),(76,109)],[(19,-169),(48,629),(74,117)]],[[(25,974)],[(2,-157),(13,780),(30,-188),(45,340),(53,-253),(60,184),(70,19),(84,-18)],[(0,373),(7,-263),(9,295),(15,355),(26,-189),(54,567)],[(34,843)],[(21,422),(47,775)],[(16,1072),(105,7)]],[[(1,525),(6,1313)],[(3,390),(10,242),(29,80),(42,75),(50,684)],[(23,794),(41,392),(81,92),(101,22)],[(0,357),(7,163),(9,174),(15,171),(26,299),(54,-205),(56,323),(98,39)],[(4,539),(11,1234)],[(24,-361),(38,804)]],[[(5,539),(12,1234)],[(1,-379),(6,514),(8,551),(14,128),(27,224),(55,-17),(57,-188),(62,177)],[(3,539),(10,934),(29,177),(42,788)],[(2,539),(13,934),(30,177),(45,788)],[(0,-379),(7,514),(9,551),(15,128),(26,224),(54,-17),(56,-188),(63,177)],[(4,539),(11,934),(31,177),(43,788)]],[[(22,794),(39,392),(80,95)],[(5,390),(12,242),(28,80),(44,75),(52,684)],[(1,525),(6,498),(8,503),(14,1106)],[(25,-361),(40,804)],[(2,539),(13,1234)],[(0,357),(7,273),(9,292),(15,-63),(26,-110),(54,-205),(56,325)]]],[[[],[(25,974)],[(2,60),(13,63),(30,195),(45,-20),(53,-79),(60,29),(70,-97),(84,92)],[],[(34,807),(96,57)],[(21,890),(47,456),(73,34),(89,61)]],[[(5,1373)],[(1,525),(6,467),(8,532),(14,-560),(27,954)],[(3,567),(10,-119),(29,32),(42,574),(50,-171),(58,6),(69,141)],[(2,567),(13,-119),(30,32),(45,574),(53,-171),(60,6),(70,141)],[(0,525),(7,498),(9,503),(15,1106)],[(4,1373)]],[[(22,-361),(39,804)],[(5,539),(12,934),(28,177),(44,788)],[(1,357),(6,163),(8,174),(14,171),(27,299),(55,-205),(57,323),(99,39)],[(25,794),(40,392),(79,92),(102,22)],[(2,390),(13,242),(30,80),(45,75),(53,684)],[(0,525),(7,-91),(9,1310)]],[[(64,174)],[(22,794),(39,392),(80,92),(100,22)],[(5,567),(12,-119),(28,32),(44,574),(52,-171),(61,6),(71,127),(83,-14),(92,59)],[(66,174)],[(25,794),(40,392),(79,95)],[(2,567),(13,281),(30,-203),(45,-474),(53,-171),(60,6),(70,127),(84,-14),(93,59)]]],[[[(18,890),(49,456),(75,34),(87,61)],[(32,807),(94,57)],[],[(3,60),(10,63),(29,195),(42,-20),(50,-79),(58,29),(69,-97),(85,92)],[(23,974)],[]],[[(17,1072),(104,7)],[(18,422),(49,775)],[(32,843)],[(1,373),(6,312),(8,-242),(14,-343),(27,211),(55,567)],[(3,-157),(10,780),(29,-188),(42,340),(50,-253),(58,184),(69,19),(85,-18)],[(23,974)]],[[(20,1050)],[(17,37),(37,829)],[(18,1050)],[(5,428),(12,533),(28,907)],[(1,1469)],[(3,428),(10,533),(29,907)]]],[[[(20,-169),(46,629),(72,117)],[(17,638),(37,-243),(77,109)],[(18,-169),(49,629),(75,117)],[(5,-62),(12,895),(28,25),(44,336),(52,-268),(61,190)],[(1,140),(6,-10),(8,-10),(27,-4),(55,-220)],[(3,-62),(10,895),(29,25),(42,336),(50,-268),(58,190)]],[[(33,843)],[(20,422),(46,775)],[(17,1072)],[(22,974)],[(5,-157),(12,780),(28,-188),(44,340),(52,-253),(61,184),(71,19),(83,-18)],[(1,373),(6,-263),(8,295),(14,355),(27,-189),(55,567)]]],[[[],[(33,807),(95,57)],[(20,890),(46,456),(72,34),(86,61)],[],[(22,974)],[(5,60),(12,63),(28,195),(44,-20),(52,-79),(61,29),(71,-97),(83,92)]]]]
private def bG4 : L2M := [[[[(50,599)],[(46,655)],[(34,58),(40,716)],[(48,646)],[(7,6370),(22,1460)],[(3,7082),(12,3520),(21,744),(29,1295)]],[[(34,780)],[(32,1140)],[(7,6824)],[(3,3371),(12,6480)],[(0,8638)]],[[(38,719)],[(3,8445)],[(0,309),(11,6737)],[(4,8445)]],[[(49,646)],[(8,6822)],[(5,8445)]],[[(5,-1353),(14,4837),(20,2084)],[(1,8638)]],[[(2,7082),(13,3514),(18,804),(31,1268)]]],[[[(32,116),(36,721)],[(38,63),(54,593)],[(3,-1353),(12,4832),(21,2076)],[(0,5075),(11,-1906),(17,2651)],[(4,-1357),(15,4829),(19,2102)]],[[(43,662)],[(0,8525),(11,-8),(17,115),(26,1361)],[(4,3367),(15,6459)],[(9,6821)]],[[(8,6381),(25,1417)],[(5,3367),(14,6469)],[(1,307),(10,6737)]],[[(1,5070),(10,-1905),(16,2663)],[(2,3365),(13,6473)]],[[(6,6380),(24,1417)]]],[[[(51,599)],[(4,7082),(15,3526),(19,730),(30,1291)],[(9,6378),(23,1431)],[(45,655)]],[[(5,7082),(14,3521),(20,723),(28,1307)],[(1,8526),(10,3),(16,226),(27,1332)],[(2,8445)]],[[(2,-1357),(13,4793),(18,2163)],[(6,6825)]],[[(42,679)]]],[[[(52,599)],[(47,655)],[(35,58),(41,716)]],[[(35,780)],[(33,1140)]],[[(39,719)]]],[[[(33,116),(37,721)],[(39,63),(55,593)]],[[(44,662)]]],[[[(53,599)]]]]
private theorem ok2s_4 : (sp4Sorted bH4 && sp4Sorted bG4) = true := by decide
private theorem ok2_4_0 : h2cSlice bP4 173 1000 16 8 bH4 bG4 0 3 = true := by decide
private theorem ok2_4_1 : h2cSlice bP4 173 1000 16 8 bH4 bG4 3 3 = true := by decide
private theorem ok2_4_2 : h2cSlice bP4 173 1000 16 8 bH4 bG4 6 3 = true := by decide
private theorem ok2_4_3 : h2cSlice bP4 173 1000 16 8 bH4 bG4 9 3 = true := by decide
private theorem ok2_4_4 : h2cSlice bP4 173 1000 16 8 bH4 bG4 12 3 = true := by decide
private theorem ok2_4_5 : h2cSlice bP4 173 1000 16 8 bH4 bG4 15 3 = true := by decide
private theorem ok2_4_6 : h2cSlice bP4 173 1000 16 8 bH4 bG4 18 3 = true := by decide
private def bP5 : LN := [1,2,5,6,7,10]
private def bH5 : L2M := [[[[(0,147),(57,139),(58,69),(72,120)],[(21,600),(41,-694),(56,302),(73,111)],[(22,600),(42,-694),(55,302),(74,111)],[(35,733)],[],[]],[[(4,379),(13,-228),(29,583),(46,363),(50,-35),(59,-57),(64,165)],[(0,521),(7,-381),(11,527),(57,-144),(58,-118),(72,33),(75,71)],[(33,956)],[(22,1082)],[(35,949)],[]],[[(5,379),(14,-228),(30,583),(45,363),(51,-35),(60,-57),(65,165)],[(34,956)],[(0,521),(7,331),(11,-560),(57,-180),(58,-45),(72,33),(75,71)],[(21,1082)],[],[(35,949)]],[[(3,287),(6,400),(9,-239),(10,137),(12,-197),(47,283),(52,529)],[(5,1388)],[(4,1388)],[(0,-177),(7,766),(11,502),(57,-33),(58,-17),(72,-9),(75,-16)],[(21,515),(41,-730),(56,468)],[(22,515),(42,-730),(55,468)]],[[(2,645),(17,298),(44,848)],[(3,1423)],[(19,292),(23,1042)],[(4,831),(13,377),(29,988)],[(0,689),(7,217),(57,274),(58,365)],[(33,-17),(36,942)]],[[(1,645),(16,298),(43,848)],[(18,292),(24,1042)],[(3,638),(6,223),(9,141),(10,1244)],[(5,831),(14,377),(30,988)],[(34,-17),(37,942)],[(0,689),(7,85),(11,200),(57,457)]]],[[[(19,804),(23,-593),(68,17)],[(4,90),(13,87),(29,46),(46,-76),(50,95),(59,-145),(64,-17),(66,129)],[(32,424),(79,51)],[(33,782),(36,-263),(70,126)],[(22,791),(42,570),(55,-370),(74,8)],[]],[[(3,383),(6,1351)],[(5,398),(14,262),(30,-37),(45,-113),(51,532)],[(4,398),(13,262),(29,-37),(46,-113),(50,532)],[(0,1491)],[(21,447),(41,876)],[(22,447),(42,876)]],[[(2,1430)],[(3,651),(6,164),(9,288),(10,-167),(12,-432),(47,-357),(52,-290),(63,179)],[(19,608),(23,-619),(68,126)],[(4,674),(13,73),(29,-442),(46,-331),(50,-189),(59,94),(64,66),(66,-9)],[(0,591),(7,528),(11,1213)],[(33,782),(36,-263),(70,126)]],[[(38,918)],[(2,345),(17,384),(44,-486),(48,-321),(53,-151),(61,-67)],[(25,489),(80,38)],[(19,1147)],[(4,59),(13,578),(29,421),(46,-66),(50,-201),(59,265)],[(32,983)]],[[(8,-486),(15,129),(20,1094)],[(1,485),(16,235),(43,-257),(49,633)],[(2,806),(17,1157)],[(3,249),(6,382),(9,1257)],[(5,561),(14,1177)],[(4,572),(13,148),(29,-218),(46,783)]]],[[[(18,804),(24,-593),(69,17)],[(31,424),(78,51)],[(5,90),(14,87),(30,46),(45,-76),(51,95),(60,-145),(65,-17),(67,129)],[(34,782),(37,-263),(71,126)],[],[(21,791),(41,570),(56,-370),(73,8)]],[[(1,1430)],[(18,608),(24,-619),(69,126)],[(3,200),(6,292),(9,-276),(10,621),(12,402),(47,-357),(52,-290),(63,179)],[(5,674),(14,73),(30,-442),(45,-331),(51,-189),(60,94),(65,66),(67,-9)],[(34,782),(37,-263),(71,126)],[(0,591),(7,1323)]],[[(8,328),(15,1159)],[(1,806),(16,1157)],[(2,485),(17,235),(44,-257),(48,633)],[(3,296),(6,368),(9,313),(10,31),(12,1210)],[(5,572),(14,148),(30,-218),(45,783)],[(4,561),(13,1177)]],[[(39,918)],[(26,489),(81,38)],[(1,345),(16,384),(43,-486),(49,-321),(54,-151),(62,-67)],[(18,1147)],[(31,983)],[(5,59),(14,578),(30,421),(45,-66),(51,-201),(60,265)]]],[[[(8,778),(15,-389),(20,212),(40,-405)],[(1,848),(16,-398),(43,63),(49,342),(54,40),(62,112)],[(2,848),(17,-398),(44,63),(48,342),(53,40),(61,112)],[(3,-77),(6,-8),(9,102),(10,-59),(12,84),(47,-59),(52,56),(63,-35)],[(5,802),(14,118),(30,-475),(45,-194),(51,-170),(60,66),(65,63),(67,16)],[(4,802),(13,118),(29,-475),(46,-194),(50,-170),(59,66),(64,63),(66,16)]],[[(27,808),(76,24)],[(8,1260)],[(38,878)],[(2,736),(17,-455),(44,113),(48,236),(53,17),(61,75)],[(3,495),(6,116),(9,63),(10,-285),(12,375),(47,661)],[(19,454),(23,744),(68,-87)]],[[(28,808),(77,24)],[(39,878)],[(8,689),(15,-723),(20,768)],[(1,736),(16,-455),(43,113),(49,236),(54,17),(62,75)],[(18,454),(24,744),(69,-87)],[(6,258),(9,443),(10,471),(47,661)]]],[[[],[(27,1013)],[],[(38,878)],[(2,92),(17,61),(44,-4),(48,-87),(53,120),(61,191)],[(25,1027)]],[[],[(28,860),(77,53)],[(27,860),(76,53)],[(8,62),(15,478),(20,495),(40,907)],[(1,480),(16,106),(43,136),(49,219),(54,475)],[(2,480),(17,106),(44,136),(48,219),(53,475)]]],[[[],[],[(28,1013)],[(39,878)],[(26,1027)],[(1,92),(16,61),(43,-4),(49,-87),(54,120),(62,191)]]]]
private def bG5 : L2M := [[[[(21,1052)],[(19,1191)],[(20,1189)],[(0,5790),(17,1939)],[(10,1839),(15,3252)],[(11,1833),(16,3250)]],[[(49,636)],[(0,9683)],[(10,4957),(15,1543),(23,1003)],[(9,7446)],[(12,6726),(29,112),(31,775)]],[[(51,634)],[(11,4955),(16,1540),(22,1022)],[(12,6776)],[(8,7457)]],[[(12,1754),(29,140),(31,100),(36,712)],[(1,2207),(13,-2396),(27,851)],[(2,2198),(14,-2383),(28,850)]],[[(6,7559)],[(5,-3549),(18,1690)]],[[(7,7556)]]],[[[(42,662)],[(10,7299)],[(9,-7),(44,661)],[(53,599)],[(1,5955),(13,5486)]],[[(11,7299)],[(12,3727),(29,805)],[(1,8132)],[(2,8132)]],[[(1,1151),(13,1038),(27,-65),(39,682)],[(6,3648),(37,708)],[(5,7554),(18,-295),(24,910)]],[[(40,664)],[(3,8000)]],[[(4,6879),(25,884)]]],[[[(43,662)],[(8,-5),(50,635)],[(2,5955),(14,5486)],[(54,599)]],[[(2,1158),(14,1040),(28,-46),(38,693)],[(5,7639)],[(7,3655),(52,627)]],[[(3,6879),(26,884)],[(4,8000)]],[[(41,664)]]],[[[(5,1459),(18,-85),(24,110),(32,760)],[(3,1330),(26,185),(33,739)],[(4,1325),(25,109),(30,793)]],[[(34,729)],[(55,468)]],[[(35,713)]]],[[[(45,656)],[(47,649)]],[[(48,649)]]],[[[(46,656)]]]]
private theorem ok2s_5 : (sp4Sorted bH5 && sp4Sorted bG5) = true := by decide
private theorem ok2_5_0 : h2cSlice bP5 173 1000 16 8 bH5 bG5 0 3 = true := by decide
private theorem ok2_5_1 : h2cSlice bP5 173 1000 16 8 bH5 bG5 3 3 = true := by decide
private theorem ok2_5_2 : h2cSlice bP5 173 1000 16 8 bH5 bG5 6 3 = true := by decide
private theorem ok2_5_3 : h2cSlice bP5 173 1000 16 8 bH5 bG5 9 3 = true := by decide
private theorem ok2_5_4 : h2cSlice bP5 173 1000 16 8 bH5 bG5 12 3 = true := by decide
private theorem ok2_5_5 : h2cSlice bP5 173 1000 16 8 bH5 bG5 15 3 = true := by decide
private theorem ok2_5_6 : h2cSlice bP5 173 1000 16 8 bH5 bG5 18 3 = true := by decide
private def bP6 : LN := [0,1,3,5,6,7]
private def bH6 : L2M := [[[[(7,67),(15,61),(53,19),(56,-11),(63,18),(74,-84),(78,2),(86,5),(100,15),(117,7)],[(9,-13),(17,-9),(21,6),(31,349)],[(8,23),(16,16),(20,370)],[(33,128),(43,-287),(64,57),(103,28)],[(27,41),(38,302)],[(37,154),(49,-118),(109,16)]],[[(4,28),(14,229),(50,120),(59,-118),(62,76),(75,87)],[(7,28),(15,229),(53,120),(56,-118),(63,76),(74,87)],[(1,325),(3,237),(44,-107),(54,231)],[(24,158),(41,288),(105,20)],[(33,339)],[(27,158),(38,288),(107,20)]],[[(1,210),(3,37),(44,-67),(54,-99),(68,101)],[(8,135),(16,98),(20,337),(28,-2),(93,-3),(97,33)],[(7,240),(15,-18),(53,223),(56,34),(63,-14),(74,10),(78,-11),(86,-32),(100,33)],[(37,321)],[(34,135),(47,266)],[(24,349)]],[[(6,150),(13,102),(51,-169),(61,-112),(73,-2),(76,-61),(87,48)],[(10,-126),(19,-91),(22,346),(30,70),(81,-8),(90,-22),(95,11),(114,8)],[(5,251),(12,377)],[(7,150),(15,29),(53,-164),(56,34),(63,151),(74,-2),(78,77)],[(9,-127),(17,152),(21,-89),(31,313),(82,-48),(91,43)],[(1,505)]],[[(0,126),(2,92),(45,59),(55,-23),(66,118)],[(6,466)],[(11,123),(18,372)],[(4,251),(14,324),(50,4),(59,25),(62,191)],[(7,66),(15,103),(53,-29),(56,222)],[(9,104),(17,-168),(21,-89),(31,313),(82,64)]],[[(5,150),(12,102),(52,-169),(60,-112),(72,-2),(77,-61),(89,48)],[(0,505)],[(10,104),(19,-168),(22,-89),(30,313),(81,-48),(90,43)],[(8,-126),(16,-91),(20,346),(28,70),(83,-8),(93,-22),(97,11),(112,8)],[(4,251),(14,377)],[(7,150),(15,102),(53,-169),(63,-112),(74,-2),(78,-61),(86,48)]]],[[[(8,-13),(16,-9),(20,6),(28,349)],[(4,67),(14,61),(50,19),(59,-11),(62,18),(75,-84),(79,2),(88,5),(98,15),(116,7)],[(9,23),(17,16),(21,370)],[(34,154),(47,-118),(108,16)],[(24,41),(41,302)],[(33,128),(43,293)]],[[(9,135),(17,98),(21,337),(31,-2),(91,-3),(94,33)],[(1,100),(3,189),(44,-67),(54,-99),(68,-86),(70,15),(85,51)],[(4,240),(14,-18),(50,223),(59,34),(62,-14),(75,10),(79,-11),(88,-32),(98,33)],[(27,349)],[(37,135),(49,266)],[(34,321)]],[[(0,154),(2,481)],[(6,150),(13,29),(51,-164),(57,34),(61,151),(73,-2),(76,77)],[(11,-127),(18,152),(23,-89),(29,313),(80,64)],[(4,150),(14,29),(50,-164),(59,34),(62,151),(75,-2),(79,77)],[(7,251),(15,324),(53,4),(56,25),(63,191)],[(9,-126),(17,-91),(21,346),(31,70),(82,-8),(91,-22),(94,11),(113,8)]],[[(5,466)],[(0,126),(2,92),(45,59),(55,-23),(66,-100),(71,-60),(84,19),(121,4)],[(10,392)],[(8,-127),(16,152),(20,-89),(28,313),(83,64)],[(4,66),(14,103),(50,-29),(59,222)],[(7,251),(15,377)]],[[(11,-126),(18,-91),(23,346),(29,70),(80,-8),(92,-22),(96,11),(115,8)],[(5,150),(12,29),(52,-164),(58,34),(60,151),(72,-2),(77,77)],[(6,251),(13,324),(51,4),(57,25),(61,191)],[(1,154),(3,481)],[(8,104),(16,-168),(20,-89),(28,313),(83,-48),(93,43)],[(4,150),(14,102),(50,-169),(62,-112),(75,-2),(79,-61),(88,48)]]],[[[(4,257),(14,20),(50,255)],[(7,257),(15,20),(53,255)],[(1,20),(3,15),(44,2),(54,49),(67,-26),(68,8),(70,96)],[(24,228),(41,-194),(105,7),(122,4)],[(33,100),(43,19),(64,191)],[(27,228),(38,-194),(107,7),(123,4)]],[[(11,104),(18,-168),(23,-89),(29,313),(80,-48),(92,43)],[(5,251),(12,324),(52,4),(58,25),(60,191)],[(6,66),(13,103),(51,-29),(57,222)],[(1,126),(3,92),(44,59),(54,-23),(67,118)],[(8,392)],[(4,466)]],[[(10,123),(19,372)],[(11,392)],[(0,197),(2,144),(45,277)],[(9,392)],[(1,197),(3,144),(44,277)],[(8,123),(16,372)]],[[(6,251),(13,377)],[(10,-127),(19,152),(22,-89),(30,313),(81,64)],[(5,66),(12,103),(52,-29),(58,222)],[(7,466)],[(9,123),(17,372)],[(1,126),(3,92),(44,59),(54,-23),(67,-100),(70,-60),(85,19),(120,4)]]],[[[(35,154),(48,-118),(110,16)],[(32,128),(42,-287),(65,57),(102,28)],[(25,41),(39,302)],[(6,67),(13,61),(51,19),(57,-11),(61,18),(73,-84),(76,2),(87,5),(101,15),(119,7)],[(10,23),(19,16),(22,370)],[(11,-13),(18,-9),(23,6),(29,349)]],[[(26,349)],[(35,321)],[(36,135),(46,266)],[(0,100),(2,189),(45,-67),(55,-99),(69,101)],[(6,240),(13,-18),(51,223),(57,34),(61,-14),(73,10),(76,-11),(87,-32),(101,33)],[(10,135),(19,98),(22,337),(30,-2),(90,-3),(95,33)]],[[(25,158),(39,288),(106,20)],[(26,158),(40,288),(104,20)],[(32,339)],[(5,28),(12,229),(52,120),(58,-118),(60,76),(72,87)],[(0,325),(2,237),(45,-107),(55,231)],[(6,28),(13,229),(51,120),(57,-118),(61,76),(73,87)]]],[[[(25,228),(39,-194),(106,7),(124,4)],[(26,228),(40,-194),(104,7),(125,4)],[(32,100),(42,19),(65,191)],[(5,257),(12,20),(52,255)],[(0,20),(2,15),(45,2),(55,49),(66,-26),(69,8),(71,96)],[(6,257),(13,20),(51,255)]],[[(36,321)],[(25,349)],[(35,135),(48,266)],[(11,135),(18,98),(23,337),(29,-2),(92,-3),(96,33)],[(5,240),(12,-18),(52,223),(58,34),(60,-14),(72,10),(77,-11),(89,-32),(99,33)],[(0,210),(2,37),(45,-67),(55,-99),(69,-86),(71,15),(84,51)]]],[[[(32,128),(42,293)],[(36,154),(46,-118),(111,16)],[(26,41),(40,302)],[(10,-13),(19,-9),(22,6),(30,349)],[(11,23),(18,16),(23,370)],[(5,67),(12,61),(52,19),(58,-11),(60,18),(72,-84),(77,2),(89,5),(99,15),(118,7)]]]]
private def bG6 : L2M := [[[[(40,276)],[(45,246)],[(41,-108),(48,245)],[(8,1223),(18,-929),(33,400)],[(3,324),(10,2435)],[(4,1007),(14,2379)]],[[(46,246)],[(28,-181),(34,355)],[(3,1268),(10,2275),(23,624)],[(4,2731)],[(0,1271),(13,2275),(27,589)]],[[(45,-89),(51,226)],[(0,2811)],[(6,1084),(17,2151)],[(8,2587)]],[[(5,1007),(15,-2255),(20,443),(25,610)],[(9,2585)],[(2,1267),(12,2276),(26,594)]],[[(2,1817),(12,-1545),(26,-71),(38,306)],[(1,2810)]],[[(7,1223),(19,-936),(31,432)]]],[[[(41,276)],[(40,-108),(53,206)],[(4,1006),(14,-2255),(21,443),(24,610)],[(0,328),(13,2434)],[(6,1217),(17,-927),(30,459)]],[[(46,-160),(54,174)],[(6,2587)],[(8,1081),(18,2141)],[(3,2806)]],[[(9,1218),(16,-925),(32,414)],[(2,2810)],[(1,1271),(11,2273),(22,624)]],[[(1,1821),(11,-1545),(22,-55),(36,312)],[(7,2587)]],[[(5,1006),(15,2379)]]],[[[(28,541)],[(3,1820),(10,-1544),(23,-43),(39,305)],[(4,795),(14,151),(21,1565)],[(0,1820),(13,-1544),(27,-97),(37,310)]],[[(1,327),(11,2435)],[(7,1084),(19,2140)],[(5,2731)]],[[(5,795),(15,146),(20,1565)],[(9,1082),(16,2152)]],[[(2,327),(12,2434)]]],[[[(42,276)],[(43,-108),(52,209)],[(47,246)]],[[(47,-160),(55,152)],[(29,-181),(35,355)]],[[(44,-85),(50,231)]]],[[[(29,541)],[(44,257)]],[[(42,-108),(49,242)]]],[[[(43,276)]]]]
private theorem ok2s_6 : (sp4Sorted bH6 && sp4Sorted bG6) = true := by decide
private theorem ok2_6_0 : h2cSlice bP6 14 125 16 8 bH6 bG6 0 3 = true := by decide
private theorem ok2_6_1 : h2cSlice bP6 14 125 16 8 bH6 bG6 3 3 = true := by decide
private theorem ok2_6_2 : h2cSlice bP6 14 125 16 8 bH6 bG6 6 3 = true := by decide
private theorem ok2_6_3 : h2cSlice bP6 14 125 16 8 bH6 bG6 9 3 = true := by decide
private theorem ok2_6_4 : h2cSlice bP6 14 125 16 8 bH6 bG6 12 3 = true := by decide
private theorem ok2_6_5 : h2cSlice bP6 14 125 16 8 bH6 bG6 15 3 = true := by decide
private theorem ok2_6_6 : h2cSlice bP6 14 125 16 8 bH6 bG6 18 3 = true := by decide
private def bP7 : LN := [0,1,3,5,6,7,10]
private def bH7 : L2M := [[[[(2,165),(24,100),(64,65),(84,-6),(90,3),(109,20),(114,178)],[(19,-66),(25,614),(43,61),(51,338),(87,94),(128,18),(135,91)],[(7,-154),(21,-170),(35,-37),(37,660),(62,277),(124,74),(131,15),(145,-9)],[(47,496),(55,-358),(58,-25),(102,153),(126,47)],[(48,-23),(65,632),(94,28),(134,96)],[(56,-177),(68,444),(82,135),(142,-12)],[]],[[(5,428),(12,-90),(54,-387),(77,-12),(86,49),(98,86),(118,163)],[(2,412),(24,-219),(64,56),(84,254),(90,-86),(109,216)],[(0,710),(9,459),(70,-267),(93,-106),(95,-157),(100,329)],[(41,310),(59,690)],[(47,552),(55,390),(58,-96),(102,125),(126,136)],[(48,176),(65,676)],[(119,-161)]],[[(0,384),(9,61),(70,-98),(93,39),(95,390)],[(7,-168),(21,-199),(35,-74),(37,427),(62,605),(124,68),(131,72),(145,11)],[(2,239),(24,440),(64,-168),(84,155),(90,-346),(109,-68),(114,-81),(132,8),(139,66)],[(56,119),(68,665)],[(40,-46),(52,712)],[(41,376),(59,122),(74,640)],[]],[[(8,311),(10,-163),(28,166),(32,184),(79,169),(81,-98),(88,47),(97,370)],[(13,219),(18,24),(23,-221),(29,-223),(50,723)],[(3,515),(16,90),(30,791)],[(2,118),(24,163),(64,574),(84,-168),(90,-9),(109,-81),(114,-43),(132,-45),(139,-45)],[(19,127),(25,821)],[(0,1054)],[(47,733)]],[[(1,290),(6,176),(15,116),(42,31),(80,-44),(89,-67),(99,-259),(107,237)],[(8,957)],[(14,-95),(22,835)],[(5,970)],[(2,303),(24,144),(64,-41),(84,-317),(90,-190),(109,35),(114,-74),(132,65),(139,13)],[(19,-212),(25,342),(43,-122),(51,717)],[(41,768)]],[[(3,288),(16,87),(30,231),(76,601)],[(1,1025)],[(13,176),(18,861)],[(7,221),(21,-40),(35,42),(37,779)],[(5,784),(12,309),(54,-323),(77,318),(86,42),(98,-21),(111,11),(118,10),(127,134)],[(2,362),(24,238),(64,-104),(84,-73),(90,420)],[(40,-6),(52,404),(78,548)]],[[(4,482),(71,198),(91,-179),(96,-162),(104,24),(115,-144)],[(27,819)],[(17,105),(31,791)],[(8,406),(10,232),(28,60),(32,790)],[(13,905)],[(14,95),(22,155),(26,53),(34,788)],[(2,333),(24,298),(64,171),(84,462)]]],[[[(7,-229),(21,438),(35,505),(37,98),(62,63),(124,145)],[(5,138),(12,65),(54,-33),(77,-7),(86,-35),(98,-14),(111,195)],[(19,-53),(25,-114),(43,672),(51,-32),(87,252),(128,-35),(135,36),(144,15)],[(40,451),(52,-19),(78,-188)],[(41,-23),(59,628),(74,-128),(129,121)],[(47,-77),(55,707)],[]],[[(19,207),(25,-255),(43,570),(51,162),(87,418),(128,-19),(135,70),(144,-13)],[(0,266),(9,351),(70,-174),(93,199),(95,-96),(100,-159),(106,-25),(110,-32),(116,168)],[(5,255),(12,395),(54,-207),(77,-254),(86,-316),(98,-13),(111,-68),(118,-100),(127,23),(141,49)],[(48,731)],[(56,699)],[(40,515),(52,190),(78,-398)],[]],[[(1,240),(6,343),(15,886)],[(8,293),(10,129),(28,50),(32,-127),(79,531)],[(14,-81),(22,138),(26,821)],[(5,139),(12,333),(54,234),(77,-34),(86,438)],[(2,715),(24,162),(64,526),(84,95),(90,-104),(109,-36),(114,-35),(132,60),(139,-20)],[(19,-205),(25,114),(43,751)],[(41,-302),(59,637),(74,-78),(129,-29)]],[[(3,993)],[(1,181),(6,291),(15,122),(42,-189),(80,139),(89,31),(99,352)],[(13,-95),(18,183),(23,319),(29,234),(50,-133),(61,687)],[(7,-65),(21,840)],[(5,307),(12,-82),(54,376),(77,-52),(86,-212),(98,-228),(111,-7),(118,52),(141,6)],[(2,1010)],[(40,768)]],[[(14,-52),(22,-279),(26,55),(34,36),(45,735)],[(3,357),(16,25),(30,91),(76,-163),(83,173),(92,219),(101,320)],[(8,392),(10,521),(28,483),(32,-108),(79,222),(81,-51),(88,-320),(97,45),(105,-35),(121,78),(137,-10)],[(0,197),(9,950)],[(7,176),(21,262),(35,786)],[(5,223),(12,297),(54,20),(77,572)],[(56,290),(68,-273),(82,490)]],[[(11,133),(20,847)],[(4,422),(71,143),(91,113),(96,161),(103,274)],[(33,250),(44,-366),(60,127),(85,449)],[(1,290),(6,964)],[(8,216),(10,918)],[(13,79),(18,-114),(23,48),(29,801)],[(5,394),(12,195),(54,93),(77,106),(86,-138),(98,369)]]],[[[(5,289),(12,395),(54,-302),(77,-287),(86,-323),(98,-55),(111,-67),(118,-87),(127,79),(141,-42)],[(2,324),(24,438),(64,-151),(84,212),(90,-345),(109,-28),(114,-66),(132,110)],[(0,78),(9,51),(93,-45),(95,-54),(100,21),(106,-62),(110,212)],[(41,-129),(59,-151),(74,612),(129,33)],[(47,-56),(55,19),(58,558),(102,319)],[(48,568),(65,-357),(94,72),(134,50)],[(119,162)]],[[(14,133),(22,-245),(26,370),(34,-90),(45,-165),(69,664)],[(3,467),(16,373),(30,510),(76,-165),(83,-156),(92,409)],[(8,202),(10,45),(28,279),(32,31),(79,77),(81,504)],[(0,334),(9,190),(70,145),(93,-11),(95,-146),(100,-119),(106,-173),(110,-91),(116,-66),(122,-26)],[(7,184),(21,-265),(35,165),(37,-345),(62,681)],[(5,302),(12,907)],[(56,470),(68,397),(82,-41),(142,43)]],[[(13,-27),(18,-191),(23,828)],[(14,178),(22,303),(26,-238),(34,-454),(45,-81),(69,457),(120,19),(133,100)],[(1,333),(6,140),(15,130),(42,175),(80,508)],[(19,233),(25,-350),(43,-204),(51,505),(87,433)],[(0,312),(9,201),(70,397),(93,-59),(95,-94),(100,16),(106,-28),(110,-63),(116,-68),(122,147)],[(7,-79),(21,392),(35,-436),(37,-147),(62,510),(124,30),(131,112)],[(48,458),(65,-55),(94,394)]],[[(8,458),(10,211),(28,804)],[(13,-137),(18,294),(23,401),(29,-6),(50,51),(61,-654),(130,-27),(143,29)],[(3,28),(16,332),(30,42),(76,-29),(83,-162),(92,46),(101,259),(108,-141),(123,-10),(140,-7)],[(2,519),(24,824)],[(19,850)],[(0,123),(9,223),(70,174),(93,-40),(95,68),(100,-4),(106,240)],[(47,-191),(55,109),(58,692)]],[[(33,789)],[(17,90),(31,334),(39,-107),(57,695)],[(4,374),(71,93),(91,-127),(96,376)],[(14,888)],[(3,380),(16,873)],[(1,423),(6,329),(15,30),(42,763)],[(0,361),(9,85),(70,122),(93,407)]]],[[[(4,321),(71,520),(91,51),(96,39),(103,67),(104,100),(115,-20)],[(27,-295),(36,665),(53,11),(73,-134),(125,-53)],[(17,-112),(31,146),(39,19),(57,138),(67,659),(117,32)],[(8,32),(10,107),(28,15),(32,84),(79,-24),(81,14),(88,-151),(97,-16),(105,-57),(121,-97),(137,-18)],[(13,-132),(18,-123),(23,50),(29,-188),(50,660),(61,251),(130,115)],[(14,-172),(22,-84),(26,524),(34,172),(45,49),(69,410),(120,102),(133,-32)],[(2,222),(24,190),(64,678)]],[[(11,318),(20,-128),(38,-275),(72,653)],[(4,766),(71,519),(91,-46),(96,-25),(103,76),(104,257)],[(33,-192),(44,268),(60,689)],[(1,212),(6,-36),(15,308),(42,97),(80,-91),(89,423)],[(8,452),(10,193),(28,-39),(32,-129),(79,-381),(81,93),(88,-52),(97,-180),(105,217),(121,-16),(137,73)],[(13,-178),(18,-204),(23,174),(29,-103),(50,597),(61,330),(130,80),(143,-29)],[(5,538),(12,343),(54,709)]],[[(17,217),(31,-100),(39,195),(57,25),(67,670)],[(11,-256),(20,-12),(38,407),(72,610),(136,25),(138,71)],[(27,-295),(36,462),(53,32),(73,554),(125,-75)],[(3,129),(16,4),(30,485),(76,-275),(83,-72),(92,99),(101,-218),(108,43),(123,-131),(140,-8)],[(1,735),(6,45),(15,624),(42,17),(89,-239),(99,-172),(107,-50),(112,-13),(113,-169)],[(8,91),(10,200),(28,446),(32,-26),(79,-135),(81,-300),(88,-46),(97,-153),(105,-42),(121,147)],[(7,958)]],[[(49,438)],[(46,541)],[(75,624)],[(4,170),(71,654)],[(27,212),(36,786)],[(33,327),(44,47),(60,528),(85,102)],[(8,226),(10,318),(32,149),(79,-121),(81,50),(88,429)]]],[[[(17,-144),(31,64),(39,585),(57,-27),(67,-278),(117,165)],[(11,533),(20,-218),(38,-274),(72,178),(136,89)],[(27,-154),(36,-34),(53,628),(73,38),(125,140)],[(3,566),(16,12),(30,-31),(76,-246),(83,-120),(92,-87),(101,-174),(108,202),(140,65)],[(1,44),(6,34),(15,33),(80,11),(89,-20),(99,-22),(107,-13),(112,189)],[(8,499),(10,223),(28,37),(32,-123),(79,-399),(81,58),(88,-70),(97,-207),(105,243)],[(7,187),(21,589),(35,-513),(37,-54),(62,18),(124,-30),(131,-78)]],[[(33,-4),(44,742)],[(17,193),(31,-65),(39,768)],[(4,984)],[(14,-48),(22,214),(26,-185),(34,-51),(45,673),(69,122),(120,151)],[(3,492),(16,4),(30,-138),(76,-213),(83,-123),(92,-128),(101,-142),(108,222)],[(1,321),(6,-168),(15,79),(42,182),(80,-231),(89,-166),(99,208),(107,-104),(112,-21),(113,183)],[(0,350),(9,631),(70,661)]],[[(66,671)],[(49,622)],[(63,542)],[(11,909)],[(4,458),(71,-101),(91,-183),(96,-94),(103,-6),(104,38),(115,171)],[(27,301),(36,78),(53,712)],[(1,142),(6,369),(15,-93),(42,184),(80,-185),(89,-55),(99,-225),(107,-173),(112,-10),(113,-122)]]],[[[(27,38),(36,-279),(53,33),(73,647)],[(33,-22),(44,345),(60,-162),(85,-50)],[(11,-163),(20,-141),(38,585),(72,286),(136,39),(138,67)],[(13,-266),(18,528),(23,149),(29,87),(50,179),(61,-242),(130,72),(143,3)],[(14,-145),(22,17),(26,-228),(34,29),(45,650),(69,102),(120,108),(133,-26)],[(3,131),(16,56),(30,89),(76,-43),(83,16),(92,27),(101,-17),(108,-43),(123,146)],[(19,527),(25,-17),(43,141),(51,78),(87,-353),(128,121)]],[[(75,587)],[(66,362)],[(46,604)],[(17,869)],[(11,249),(20,83),(38,775)],[(4,418),(71,248),(91,420)],[(3,391),(16,144),(30,85),(76,9),(83,464)]]],[[[],[],[],[(49,726)],[(46,734)],[(63,678)],[(4,150),(71,38),(91,3),(96,21),(103,103),(104,201),(115,-18)]]]]
private def bG7 : L2M := [[[[(56,34),(70,592)],[(60,714)],[(49,404),(59,726)],[(11,550),(27,2385),(45,1165)],[(14,1874),(24,3155),(40,1293)],[(18,-202),(28,-2256),(47,1066)],[(9,5482)]],[[(62,-139),(65,664)],[(48,1063)],[(14,3342),(24,3779)],[(18,4676)],[(8,3146),(22,3809)],[(1,-1071),(17,4120),(44,1170)]],[[(60,-166),(63,672)],[(8,5571)],[(26,3165),(50,881)],[(11,2502),(27,3054)],[(15,2722),(21,4262)]],[[(9,811),(23,2380),(25,-2231),(32,1659)],[(1,247),(17,4693)],[(3,3298),(20,3679),(31,23),(35,1427)],[(0,1352),(10,5410)]],[[(3,-243),(20,-2945),(31,2320)],[(15,5156)],[(12,3808),(67,134),(71,590)]],[[(2,-1057),(30,1262),(53,825)],[(6,1773),(19,4646)]],[[(16,5046)]]],[[[(49,987)],[(56,760)],[(18,3553),(28,2900)],[(8,1472),(22,2977),(34,-430),(41,1263)],[(26,1948),(50,441),(73,544)],[(3,6033)]],[[(62,687)],[(26,3474)],[(11,5365)],[(14,5284)],[(2,6238)]],[[(1,-74),(17,2069),(44,297),(55,773)],[(3,3090),(20,-1194),(31,1625),(35,239),(36,1367)],[(15,421),(21,2390),(29,2871)],[(12,5300)]],[[(15,2976),(21,-797),(29,-845),(38,-379),(42,1238)],[(2,-52),(30,2802)],[(6,5734)]],[[(9,1558),(23,1216),(25,3569)],[(7,3273),(33,-167),(39,1317)]],[[(13,5289)]]],[[[(48,-708),(58,732)],[(14,2083),(24,-1826),(40,-296),(43,1208)],[(18,2026),(28,-1122),(47,398),(69,606)],[(8,3504),(22,-2312),(34,1525)],[(1,6431)]],[[(15,-777),(21,2737),(29,2116),(38,1333)],[(2,87),(30,-793),(53,86),(57,743)],[(9,717),(23,3806)],[(7,5729)]],[[(9,1952),(23,1983),(25,1092),(32,228),(37,1352)],[(1,2872),(17,2382),(44,67),(55,376),(74,541)],[(4,5966)]],[[(3,1484),(20,4269)],[(0,6488)]],[[(5,5957)]]],[[[(0,-214),(10,976),(64,665)],[(12,1029),(67,-135),(71,-84),(75,533)],[(6,-135),(19,886),(51,864)],[(16,1015),(78,495)]],[[(6,429),(19,91),(51,128),(72,587)],[(7,1263),(33,-163),(39,-363),(54,804)],[(13,-926),(83,352)]],[[(4,415),(52,850)],[(46,-174),(61,702)]],[[(80,470)]]],[[[(7,103),(33,1556)],[(4,346),(52,117),(79,472)],[(46,1083)]],[[(0,1662),(10,-203),(64,-120),(68,612)],[(5,2531),(66,655)]],[[(77,498)]]],[[[(12,1087),(67,624)],[(82,451)]],[[(76,515)]]],[[[(81,462)]]]]
private theorem ok2s_7 : (sp4Sorted bH7 && sp4Sorted bG7) = true := by decide
private theorem ok2_7_0 : h2cSlice bP7 47 500 16 8 bH7 bG7 0 3 = true := by decide
private theorem ok2_7_1 : h2cSlice bP7 47 500 16 8 bH7 bG7 3 3 = true := by decide
private theorem ok2_7_2 : h2cSlice bP7 47 500 16 8 bH7 bG7 6 3 = true := by decide
private theorem ok2_7_3 : h2cSlice bP7 47 500 16 8 bH7 bG7 9 3 = true := by decide
private theorem ok2_7_4 : h2cSlice bP7 47 500 16 8 bH7 bG7 12 3 = true := by decide
private theorem ok2_7_5 : h2cSlice bP7 47 500 16 8 bH7 bG7 15 3 = true := by decide
private theorem ok2_7_6 : h2cSlice bP7 47 500 16 8 bH7 bG7 18 3 = true := by decide
private theorem ok2_7_7 : h2cSlice bP7 47 500 16 8 bH7 bG7 21 3 = true := by decide
private theorem ok2_7_8 : h2cSlice bP7 47 500 16 8 bH7 bG7 24 3 = true := by decide
private theorem ok2_7_9 : h2cSlice bP7 47 500 16 8 bH7 bG7 27 3 = true := by decide
private def bP8 : LN := [2,3,5,6,10]
private def bH8 : L2M := [[[[(2,22),(26,10),(27,-6),(33,-3),(36,46)],[(7,210)],[(8,210)],[(16,-15),(21,171)],[]],[[(1,121),(29,-40),(35,-64)],[(2,104),(26,-15),(27,57),(33,98)],[(20,164)],[(8,153),(18,93)],[]],[[(0,121),(28,-40),(34,-64)],[(19,164)],[(2,104),(26,-15),(27,57),(33,-97),(36,-15)],[(7,153),(17,93)],[]],[[(3,92),(6,24),(25,159)],[(0,289)],[(1,289)],[(2,92),(26,143),(27,-25),(36,-9)],[(16,-15),(21,171)]],[[(11,120),(32,101)],[(4,39),(10,-27),(13,202)],[(5,39),(9,-27),(12,202)],[(3,109),(6,210)],[(2,77),(26,64),(27,134)]]],[[[(15,195)],[(1,16)],[],[(20,182)],[]],[[(3,259)],[(0,85),(28,113)],[(1,85),(29,113)],[(2,262)],[(16,192)]],[[(5,9),(9,210)],[(3,95),(6,24),(25,-74),(30,-4),(31,-105)],[(15,149)],[(1,125),(29,-11),(35,67)],[(8,-50),(18,183)]],[[(23,170)],[(11,123),(32,28),(37,-7),(40,28)],[],[(5,217)],[(1,104),(29,25),(35,-20),(39,32)]]],[[[(14,195)],[],[(0,16)],[(19,182)],[]],[[(4,9),(10,210)],[(14,149)],[(3,95),(6,24),(25,-74),(30,-4),(31,105)],[(0,125),(28,-11),(34,67)],[(7,-50),(17,183)]],[[(22,170)],[],[(11,123),(32,28),(37,-7),(40,28)],[(4,217)],[(0,104),(28,25),(34,-20),(38,32)]]],[[[(11,207)],[(4,-69),(10,165),(13,67),(42,26)],[(5,-69),(9,165),(12,67),(41,26)],[(3,-7),(6,20),(25,-11),(30,-22)],[(2,111),(26,158)]],[[(24,159)],[(22,156),(44,12)],[(23,156),(43,12)],[(11,177),(32,-18),(37,-7)],[(3,51),(6,85),(25,-102),(30,111)]]],[[[],[],[],[(24,159)],[(11,36),(32,-8),(37,37)]]]]
private def bG8 : L2M := [[[[(30,131)],[(21,449)],[(20,464)],[(5,2),(28,166)],[(9,240),(10,1640)]],[[(18,555)],[(5,1774)],[(6,874),(26,295)],[(11,1609)]],[[(19,553)],[(7,874),(27,264)],[(12,1609)]],[[(9,47),(10,326),(31,130)],[(0,89),(8,1719)]],[[(13,1509)]]],[[[(22,420)],[(6,1751)],[(14,686)],[(1,1798)]],[[(7,1751)],[(9,1678)],[(0,2342)]],[[(11,564),(16,660)],[(24,335)]],[[(3,1786)]]],[[[(23,420)],[(15,686)],[(2,1798)]],[[(12,564),(17,660)],[(25,335)]],[[(4,1786)]]],[[[(0,24),(8,335),(33,112)],[(13,302),(34,95)]],[[(32,127)]]],[[[(29,135)]]]]
private theorem ok2s_8 : (sp4Sorted bH8 && sp4Sorted bG8) = true := by decide
private theorem ok2_8_0 : h2cSlice bP8 7 40 16 8 bH8 bG8 0 5 = true := by decide
private theorem ok2_8_1 : h2cSlice bP8 7 40 16 8 bH8 bG8 5 5 = true := by decide
private theorem ok2_8_2 : h2cSlice bP8 7 40 16 8 bH8 bG8 10 5 = true := by decide
private def bP9 : LN := [0,2,3,5,10]
private def bH9 : L2M := [[[[(1,20),(6,15),(15,-40),(17,-52)],[(4,361)],[(3,361)],[(5,309)],[]],[[(3,315),(27,-41),(38,-14)],[(1,151),(6,-38),(15,-74),(17,263)],[(9,295)],[(20,227)],[]],[[(4,315),(28,-41),(37,-14)],[(10,295)],[(1,151),(6,-38),(15,274)],[(21,227)],[]],[[(0,148),(7,298)],[(11,154),(22,-164),(35,104)],[(12,154),(23,-164),(34,104)],[(1,145),(6,275),(15,5),(17,7),(29,-41)],[(5,309)]],[[(2,172),(26,217)],[(13,281)],[(14,281)],[(0,424)],[(1,148),(6,105),(15,14),(17,19),(29,205)]]],[[[(9,295)],[(3,56),(27,-3),(38,73)],[],[],[]],[[(1,402)],[(4,174),(28,208)],[(3,174),(27,208)],[(5,41),(18,248)],[(16,268)]],[[(12,283)],[(0,131),(7,-4),(19,-12),(40,69)],[],[(3,136),(27,25),(38,-10),(41,58),(44,17)],[(20,195),(33,116)]],[[(14,139),(24,-165),(31,117)],[(2,115),(26,34),(36,74)],[],[(12,96),(23,224)],[(3,129),(27,28),(38,-7),(41,67)]]],[[[(10,295)],[],[(4,56),(28,-3),(37,73)],[],[]],[[(11,283)],[],[(0,131),(7,-4),(19,-12),(40,69)],[(4,136),(28,25),(37,-10),(42,58),(43,17)],[(21,195),(32,116)]],[[(13,139),(25,-165),(30,117)],[],[(2,115),(26,34),(36,74)],[(11,96),(22,224)],[(4,129),(28,28),(37,-7),(42,67)]]],[[[(2,361)],[(13,99),(25,222)],[(14,99),(24,222)],[(0,24),(7,-37),(19,-49)],[(1,178),(6,299)]],[[(8,295)],[],[],[(2,316),(26,-41),(39,-14)],[(0,153),(7,-113),(19,247)]]],[[[],[],[],[(8,295)],[(2,58),(26,-12),(36,-10),(39,70)]]]]
private def bG9 : L2M := [[[[(21,509),(33,159)],[(16,563),(31,173)],[(17,563),(25,248)],[(0,-4),(22,278)],[(1,316),(14,2951)]],[[(26,243)],[(21,2580)],[(7,4334)],[(5,4493)]],[[(30,177)],[(6,4336)],[(4,4495)]],[[(1,68),(14,592),(24,252)],[(20,2740)]],[[(15,2885)]]],[[[(27,240)],[(16,2868)],[(12,3437)],[(10,3461)]],[[(17,2868)],[(0,5122)],[(1,5111)]],[[(5,629),(19,2822)],[(2,4883)]],[[(8,3462)]]],[[[(28,240)],[(13,3437)],[(11,3461)]],[[(4,629),(18,2822)],[(3,4883)]],[[(9,3462)]]],[[[(20,554),(34,123)],[(15,564),(23,257)]],[[(32,165)]]],[[[(29,236)]]]]
private theorem ok2s_9 : (sp4Sorted bH9 && sp4Sorted bG9) = true := by decide
private theorem ok2_9_0 : h2cSlice bP9 22 125 16 8 bH9 bG9 0 5 = true := by decide
private theorem ok2_9_1 : h2cSlice bP9 22 125 16 8 bH9 bG9 5 5 = true := by decide
private theorem ok2_9_2 : h2cSlice bP9 22 125 16 8 bH9 bG9 10 5 = true := by decide
private def bP10 : LN := [0,4,5,6,7,10]
private def bH10 : L2M := [[[[(0,129),(36,94),(50,124),(54,14),(64,-59),(75,-15),(76,161)],[(16,-431),(18,865),(29,255),(79,142)],[(45,-547),(97,54)],[(12,752),(66,-111),(84,104)],[(14,701),(59,-583),(73,183)],[]],[[(1,525),(37,120),(51,-287),(55,-477),(63,107),(74,168)],[(0,525),(36,120),(50,-287),(54,-477),(64,107),(75,168)],[(12,1086)],[(14,1064)],[(11,1086)],[]],[[(3,420),(25,295),(32,931)],[(2,533),(5,1366)],[(0,316),(36,403),(50,703),(54,-45),(64,-98),(75,3),(76,-31)],[(1,1480)],[(17,1063)],[(45,-548),(97,54)]],[[(2,401),(5,458),(8,-279),(60,72),(67,528)],[(4,1431)],[(16,-138),(18,673),(29,789),(79,38),(94,60)],[(0,313),(36,306),(50,-134),(54,772)],[(1,991),(37,921)],[(44,815)]],[[(4,474),(24,110),(33,-363),(43,42),(56,55),(62,566)],[(9,-36),(27,962)],[(13,117),(41,874)],[(16,13),(18,1041)],[(0,622),(36,-203),(50,149),(64,-138),(75,-54),(76,10),(90,85)],[(11,420),(65,562)]],[[(15,655),(40,418),(68,-184),(69,304)],[(6,157),(20,1037)],[(3,758),(25,1028)],[(10,111),(26,-143),(31,950)],[(9,1113)],[(0,482),(36,94),(50,301),(54,217),(64,565)]]],[[[(17,-431),(19,865),(28,255),(78,142)],[(1,129),(37,94),(51,124),(55,14),(63,-59),(74,-15),(77,161)],[(14,701),(59,611)],[(11,752),(65,-111),(85,104)],[(44,-547),(96,54)],[]],[[(10,-36),(26,962)],[(3,474),(25,110),(32,-363),(42,42),(57,55),(61,566)],[(1,622),(37,-203),(51,149),(63,-138),(74,-54),(77,10),(91,85)],[(17,13),(19,1041)],[(13,117),(41,-836),(58,256)],[(12,420),(66,562)]],[[(3,1431)],[(2,573),(5,207),(8,-279),(60,72),(67,-490),(70,197)],[(0,991),(36,921)],[(1,313),(37,306),(51,-134),(55,772)],[(17,-138),(19,673),(28,789),(78,38),(95,60)],[(45,815)]],[[(2,1466)],[(4,420),(24,295),(33,931)],[(16,1063)],[(0,1480)],[(1,316),(37,403),(51,703),(55,-45),(63,-98),(74,3),(77,-31)],[(44,-548),(96,54)]],[[(7,157),(21,1037)],[(15,714),(40,307),(68,-184),(69,-304)],[(10,1113)],[(9,111),(27,-143),(30,950)],[(4,758),(24,1028)],[(1,482),(37,94),(51,301),(55,217),(63,565)]]],[[[(15,598),(40,879)],[(6,-393),(20,59),(35,929)],[(3,16),(25,66),(32,-120),(42,3),(57,-142)],[(10,-414),(26,864),(31,301),(87,99)],[(9,-30),(27,-12),(30,-5)],[(0,434),(36,440),(50,786)]],[[(6,72),(20,-338),(35,809),(89,87)],[(23,1029)],[(5,720),(8,9),(60,-321),(67,-157),(70,81),(82,-15),(83,123)],[(3,622),(25,-127),(32,-334),(42,-312),(57,9),(61,-418),(71,191)],[(10,-415),(26,864),(31,301),(87,99)],[(16,40),(18,-356),(29,952)]],[[(23,224),(38,892)],[(22,224),(39,892)],[(4,782),(24,-76),(33,-145),(43,822)],[(2,694),(5,474),(8,1185)],[(3,782),(25,-76),(32,-145),(42,822)],[(13,1084)]],[[(47,790)],[(53,779)],[(15,438),(40,781),(69,-59),(100,-6)],[(7,392),(21,721),(34,78),(88,21),(92,83)],[(22,-173),(39,387),(49,788)],[(3,256),(25,390),(32,-315),(42,-15),(57,732)]]],[[[(23,648),(38,-435),(48,66),(81,125)],[(22,648),(39,-435),(49,66),(80,125)],[(4,777),(24,-129),(33,-385),(43,-152),(56,-19),(62,-418),(72,191)],[(2,5),(5,3),(8,228),(60,125),(67,-4),(70,-19),(82,-21),(83,-24)],[(3,777),(25,-129),(32,-385),(42,-152),(57,-19),(61,-418),(71,191)],[(13,129),(41,102),(58,680)]],[[(22,1029)],[(7,72),(21,-338),(34,809),(88,87)],[(9,-415),(27,864),(30,301),(86,99)],[(4,622),(24,-127),(33,-334),(43,-312),(56,9),(62,-418),(72,191)],[(2,670),(5,-262),(8,9),(60,-321),(67,175),(70,17),(82,124)],[(17,40),(19,-356),(28,952)]],[[(53,686),(99,50)],[(52,686),(98,50)],[(6,1197)],[(15,785),(40,416),(68,480)],[(7,1197)],[(2,511),(5,349),(8,82),(60,586)]]],[[[(7,-393),(21,59),(34,929)],[(15,1063)],[(10,-30),(26,-12),(31,-5)],[(9,-414),(27,864),(30,301),(86,99)],[(4,16),(24,66),(33,-120),(43,3),(56,-142)],[(1,434),(37,440),(51,786)]],[[(52,779)],[(46,790)],[(23,-173),(38,387),(48,788)],[(6,392),(20,721),(35,78),(89,21),(93,83)],[(15,892),(40,-77),(69,59),(100,-6)],[(4,256),(24,390),(33,-315),(43,-15),(56,732)]]],[[[],[],[(47,790)],[],[(46,790)],[(15,169),(40,90),(68,182),(100,29)]]]]
private def bG10 : L2M := [[[[(51,626)],[(24,1892)],[(21,-21),(46,636)],[(13,4086),(22,1991)],[(31,1423)],[(1,7523)]],[[(25,1892)],[(14,5750)],[(21,2096)],[(13,5755)],[(0,8996)]],[[(1,1444),(33,-85),(36,781)],[(9,1207),(10,5825)],[(8,6297)],[(7,7145)]],[[(8,-2227),(11,4475),(26,1826)],[(2,-2801),(32,1175)],[(6,4429),(17,2756)]],[[(0,2908),(29,-1240),(34,889)],[(15,5482)]],[[(4,7344)]]],[[[(52,626)],[(30,1424)],[(14,4086),(23,1979)],[(21,-41),(46,-28),(47,634)],[(2,7522)]],[[(0,2904),(29,1533)],[(1,-2800),(33,1128)],[(9,6294)],[(16,5477)]],[[(9,-2232),(10,4475),(27,1805)],[(8,1214),(11,5819)],[(7,4430),(18,2745)]],[[(2,1446),(32,-7),(35,794)],[(6,7146)]],[[(3,7344)]]],[[[(7,1367),(18,30),(38,734)],[(6,4),(17,-49),(39,-105),(55,568)],[(15,4320),(19,2643)],[(4,1408),(44,676)]],[[(15,842),(19,481),(40,727)],[(41,-47),(54,571)],[(45,671)]],[[(16,4325),(20,2634)],[(5,7301)]],[[(53,578)]]],[[[(41,705)],[(16,847),(20,485),(42,690)],[(5,-1438),(28,1559)]],[[(7,4),(18,-35),(38,-105),(49,629)],[(37,751)]],[[(12,5783)]]],[[[(6,1369),(17,27),(39,730)],[(3,1413),(43,676)]],[[(48,630)]]],[[[(50,629)]]]]
private theorem ok2s_10 : (sp4Sorted bH10 && sp4Sorted bG10) = true := by decide
private theorem ok2_10_0 : h2cSlice bP10 173 1000 16 8 bH10 bG10 0 3 = true := by decide
private theorem ok2_10_1 : h2cSlice bP10 173 1000 16 8 bH10 bG10 3 3 = true := by decide
private theorem ok2_10_2 : h2cSlice bP10 173 1000 16 8 bH10 bG10 6 3 = true := by decide
private theorem ok2_10_3 : h2cSlice bP10 173 1000 16 8 bH10 bG10 9 3 = true := by decide
private theorem ok2_10_4 : h2cSlice bP10 173 1000 16 8 bH10 bG10 12 3 = true := by decide
private theorem ok2_10_5 : h2cSlice bP10 173 1000 16 8 bH10 bG10 15 3 = true := by decide
private theorem ok2_10_6 : h2cSlice bP10 173 1000 16 8 bH10 bG10 18 3 = true := by decide
private def bP11 : LN := [1,2,5,6,7,10,11]
private def bH11 : L2M := [[[[(2,205),(11,151),(20,-54),(44,33),(59,97),(68,149),(71,51),(79,-25),(83,119)],[(26,-456),(31,748),(37,888),(96,103)],[(30,-456),(34,748),(39,888),(101,47),(107,91)],[(50,1065),(108,79)],[(143,-19)],[(132,-19)],[]],[[(3,635),(8,-372),(22,195),(47,723),(57,-152),(67,-124),(72,-37),(80,47),(88,24),(93,103)],[(2,-166),(11,717),(20,185),(44,726),(59,-100),(68,-166),(71,-55),(79,-13),(83,24),(90,83),(125,61)],[(51,1294),(112,4),(131,27)],[(30,285),(34,314),(39,1399)],[(50,1294),(108,4),(128,27)],[(133,23)],[(132,23)]],[[(4,635),(10,-372),(24,185),(48,726),(62,-100),(65,-166),(73,-55),(77,-13),(84,24),(95,83),(124,61)],[(52,1295)],[(2,635),(11,-372),(20,195),(44,723),(59,-152),(68,-124),(71,-37),(79,47),(83,24),(90,103)],[(26,285),(31,314),(37,1399)],[(142,23)],[(50,1295)],[(143,23)]],[[(0,398),(1,376),(14,-95),(15,684),(16,167),(17,712),(18,-326),(43,-296),(56,50),(69,625)],[(4,932),(10,-158),(24,1498),(48,44),(62,481),(65,-356),(73,42),(77,144)],[(3,932),(8,-158),(22,1621)],[(2,-59),(11,-43),(20,1020),(44,-420),(59,116),(68,-221),(71,221),(83,-22),(90,-9),(125,-3)],[(26,-264),(31,956),(37,661),(96,-13),(102,17),(114,-65)],[(30,-264),(34,956),(39,661),(101,9),(107,-19),(119,65)],[(50,1074),(108,79)]],[[(5,754),(9,478),(23,249),(49,-236),(60,1137)],[(0,2016)],[(27,-144),(33,1485)],[(3,824),(8,606),(22,471),(47,1310)],[(2,680),(11,578),(20,249),(44,-236),(59,1137)],[(51,-578),(112,-4),(131,-5)],[(30,-144),(34,1485)]],[[(7,754),(12,478),(19,561),(45,-348),(58,-155),(63,975)],[(25,1492)],[(0,703),(1,651),(14,461),(15,53),(16,1712)],[(4,824),(10,606),(24,471),(48,1310)],[(52,-578),(113,-4),(126,-5)],[(2,754),(11,478),(20,561),(44,-348),(59,-155),(68,975)],[(26,-144),(31,1485)]],[[(6,475),(13,350),(21,331),(46,-95),(61,-555),(66,-853),(74,80),(78,33),(91,46),(122,15)],[(7,583),(12,1872)],[(5,583),(9,1872)],[(0,436),(1,467),(14,360),(15,-429),(16,72),(17,1633)],[(4,1961)],[(3,1961)],[(2,475),(11,350),(20,331),(44,-95),(59,-555),(68,-853),(71,80),(79,33),(90,46),(125,15)]]],[[[(27,788),(33,-381),(38,888),(99,103)],[(3,205),(8,151),(22,-54),(47,33),(57,97),(67,149),(72,51),(80,-25),(88,119)],[(136,-19)],[(51,1065),(112,79)],[(30,788),(34,-381),(39,888),(101,103)],[],[(133,-19)]],[[(0,601),(1,747),(14,461),(15,1712)],[(4,754),(10,478),(24,249),(48,-236),(62,1137)],[(3,754),(8,478),(22,561),(47,-348),(57,-155),(67,975)],[(2,824),(11,606),(20,471),(44,1310)],[(26,1492)],[(30,1492)],[(50,-578),(108,-4),(128,-5)]],[[(5,932),(9,-158),(23,1498),(49,44),(60,481),(64,-356),(75,42),(81,144)],[(0,818),(1,-430),(14,645),(15,196),(16,58),(17,-286),(18,-306),(43,95),(56,111),(69,-613),(82,121)],[(27,977),(33,-171),(38,661),(99,-13),(104,17),(118,65)],[(3,-59),(8,-43),(22,1020),(47,-420),(57,116),(67,-221),(72,221),(88,-22),(93,-9),(120,-3)],[(2,126),(11,936),(20,1498),(44,44),(59,481),(68,-356),(71,42),(79,144)],[(51,1074),(112,79)],[(30,977),(34,-171),(39,661),(101,-13),(107,17),(119,-65)]],[[(53,1294),(110,4),(127,27)],[(5,635),(9,-372),(23,185),(49,726),(60,-100),(64,-166),(75,-55),(81,-13),(87,24),(94,103)],[(137,23)],[(27,285),(33,314),(38,1399)],[(3,-166),(8,717),(22,185),(47,726),(57,-100),(67,-166),(72,-55),(80,-13),(88,24),(93,83),(120,61)],[(136,23)],[(51,1295)]],[[(6,1961)],[(7,475),(12,350),(19,331),(45,-95),(58,-555),(63,-853),(70,80),(76,33),(92,46),(123,15)],[(5,1961)],[(0,21),(1,22),(14,1842)],[(4,583),(10,1872)],[(3,475),(8,350),(22,331),(47,-95),(57,-555),(67,-853),(72,80),(80,33),(93,46),(120,15)],[(2,583),(11,1872)]],[[(29,1492)],[(6,680),(13,578),(21,249),(46,-236),(61,1137)],[(53,-578),(110,-4),(127,-5)],[(5,824),(9,606),(23,471),(49,1310)],[(0,601),(1,747),(14,461),(15,167),(16,-826),(17,143),(18,-687),(43,468),(56,1229)],[(27,1492)],[(3,680),(8,578),(22,249),(47,-236),(57,1137)]]],[[[(25,-456),(36,748),(41,888),(97,47),(105,91)],[(139,-19)],[(4,205),(10,151),(24,-54),(48,33),(62,97),(65,149),(73,51),(77,-25),(84,119)],[(52,1065),(113,79)],[],[(26,788),(31,-381),(37,888),(96,47),(102,91)],[(142,-19)]],[[(7,932),(12,-158),(19,1621)],[(25,-264),(36,956),(41,661),(97,9),(105,-19),(115,-65)],[(0,348),(1,423),(14,-95),(15,188),(16,679),(17,-271),(18,734),(43,-59),(56,-294),(69,-613),(82,60),(89,105)],[(4,-59),(10,-43),(24,1020),(48,-420),(62,116),(65,-221),(73,221),(84,-22),(95,-9),(124,-3)],[(52,1074),(113,79)],[(2,932),(11,-158),(20,1621)],[(26,977),(31,-171),(37,661),(96,9),(102,-19),(114,65)]],[[(6,583),(13,1872)],[(7,1961)],[(5,475),(9,350),(23,331),(49,-95),(60,-555),(64,-853),(75,80),(81,33),(94,46),(121,15)],[(0,436),(1,467),(14,360),(15,59),(16,-431),(17,124),(18,1628)],[(4,475),(10,350),(24,331),(48,-95),(62,-555),(65,-853),(73,80),(77,33),(95,46),(124,15)],[(3,583),(8,1872)],[(2,1961)]],[[(55,1295)],[(138,23)],[(7,635),(12,-372),(19,195),(45,723),(58,-152),(63,-124),(70,-37),(76,47),(85,24),(92,83),(123,61)],[(25,285),(36,314),(41,1399)],[(139,23)],[(4,-166),(10,717),(24,195),(48,723),(62,-152),(65,-124),(73,-37),(77,47),(84,24),(95,103)],[(52,1294),(113,4),(126,27)]],[[(28,-144),(32,1485)],[(55,-578),(109,-4),(129,-5)],[(6,754),(13,478),(21,561),(46,-348),(61,-155),(66,975)],[(7,824),(12,606),(19,471),(45,1310)],[(25,-144),(36,1485)],[(0,-141),(1,2011)],[(4,680),(10,578),(24,561),(48,-348),(62,-155),(65,975)]]],[[[(6,71),(13,52),(21,1073),(46,-431),(61,31),(66,-352),(74,245)],[(7,71),(12,52),(19,1073),(45,-431),(58,31),(63,-352),(70,245)],[(5,71),(9,52),(23,1073),(49,-431),(60,31),(64,-352),(75,245)],[(0,-58),(1,-62),(14,103),(15,-48),(16,-47),(17,114),(18,106),(43,-44),(56,-30)],[(4,71),(10,52),(24,1073),(48,-431),(62,31),(65,-352),(73,245)],[(3,71),(8,52),(22,1073),(47,-431),(57,31),(67,-352),(72,245)],[(2,71),(11,52),(20,1073),(44,-431),(59,31),(68,-352),(71,245)]],[[(29,-264),(35,956),(42,661),(98,9),(103,-19),(116,-65)],[(6,126),(13,936),(21,1498),(46,44),(61,481),(66,-356),(74,42),(78,144)],[(53,1074),(110,79)],[(5,-59),(9,-43),(23,1020),(49,-420),(60,116),(64,-221),(75,221),(87,-22),(94,-9),(121,-3)],[(0,398),(1,376),(14,-95),(15,131),(16,-858),(17,-217),(18,326),(43,292),(56,455),(69,613),(82,-60),(89,-105)],[(27,-264),(33,956),(38,661),(99,9),(104,-19),(118,-65)],[(3,126),(8,936),(22,1498),(47,44),(57,481),(67,-356),(72,42),(80,144)]],[[(28,977),(32,-171),(40,661),(100,-13),(106,17),(117,65)],[(55,1074),(109,79)],[(6,932),(13,-158),(21,1621)],[(7,-59),(12,-43),(19,1020),(45,-420),(58,116),(63,-221),(70,221),(85,-22),(92,-9),(123,-3)],[(25,977),(36,-171),(41,661),(97,-13),(105,17),(115,65)],[(0,-486),(1,786),(14,645),(15,64),(16,194),(17,-326),(18,-262),(43,138),(56,50),(69,613),(82,-121)],[(4,126),(10,936),(24,1621)]],[[(54,1074),(111,79)],[(28,-264),(32,956),(40,661),(100,9),(106,-19),(117,-65)],[(29,977),(35,-171),(42,661),(98,-13),(103,17),(116,65)],[(6,-59),(13,-43),(21,1020),(46,-420),(61,116),(66,-221),(74,221),(86,-22),(91,-9),(122,-3)],[(7,126),(12,936),(19,1498),(45,44),(58,481),(63,-356),(70,42),(76,144)],[(5,126),(9,936),(23,1621)],[(0,348),(1,423),(14,-95),(15,-853),(16,157),(17,308),(18,-241),(43,529),(56,111),(69,-625)]]],[[[(141,-19)],[(29,-456),(35,748),(42,888),(98,47),(103,91)],[],[(53,1065),(110,79)],[(5,205),(9,151),(23,-54),(49,33),(60,97),(64,149),(75,51),(81,-25),(87,119)],[(137,-19)],[(27,-456),(33,748),(38,888),(99,47),(104,91)]],[[(54,-578),(111,-4),(130,-5)],[(28,1492)],[(29,-144),(35,1485)],[(6,824),(13,606),(21,471),(46,1310)],[(7,680),(12,578),(19,249),(45,-236),(58,1137)],[(5,680),(9,578),(23,561),(49,-348),(60,-155),(64,975)],[(0,703),(1,651),(14,461),(15,-820),(16,192),(17,-674),(18,194),(43,1315)]],[[(140,23)],[(54,1294),(111,4),(130,27)],[(141,23)],[(29,285),(35,314),(42,1399)],[(6,-166),(13,717),(21,185),(46,726),(61,-100),(66,-166),(74,-55),(78,-13),(86,24),(91,83),(122,61)],[(53,1295)],[(5,-166),(9,717),(23,195),(49,723),(60,-152),(64,-124),(75,-37),(81,47),(87,24),(94,83),(121,61)]]],[[[(134,-19)],[],[(28,788),(32,-381),(40,888),(100,103)],[(55,1065),(109,79)],[(138,-19)],[(7,205),(12,151),(19,-54),(45,33),(58,97),(63,149),(70,51),(76,-25),(85,119)],[(25,788),(36,-381),(41,888),(97,103)]],[[(135,23)],[(134,23)],[(54,1295)],[(28,285),(32,314),(40,1399)],[(55,1294),(109,4),(129,27)],[(6,635),(13,-372),(21,195),(46,723),(61,-152),(66,-124),(74,-37),(78,47),(86,24),(91,103)],[(7,-166),(12,717),(19,185),(45,726),(58,-100),(63,-166),(70,-55),(76,-13),(85,24),(92,103)]]],[[[],[(135,-19)],[(140,-19)],[(54,1065),(111,79)],[(28,-456),(32,748),(40,888),(100,47),(106,91)],[(29,788),(35,-381),(42,888),(98,103)],[(6,205),(13,151),(21,-54),(46,33),(61,97),(66,149),(74,51),(78,-25),(86,119)]]]]
private def bG11 : L2M := [[[[(56,832)],[(35,1070)],[(28,1110)],[(14,24),(65,820)],[(69,-86),(76,-147),(81,744)],[(70,805)],[(3,9491),(13,1280)]],[[(22,1143)],[(14,1258)],[(69,-86),(76,783)],[(19,1205)],[(3,9785),(13,660),(32,1091)],[(5,9867)]],[[(33,1087)],[(70,-151),(75,786)],[(3,9871)],[(20,1198)],[(1,9877)]],[[(3,1790),(13,55),(32,60),(46,880)],[(5,320),(12,184),(40,-107),(45,890)],[(1,340),(9,-75),(36,-180),(48,19),(73,798)],[(0,-2833),(7,9368),(8,1449)]],[[(41,-24),(78,-90),(80,773)],[(0,11722)],[(4,9780),(16,1241)]],[[(68,-47),(71,804)],[(2,9790),(17,1235)]],[[(6,9504),(11,626),(39,999)]]],[[[(57,832)],[(69,805)],[(19,-42),(72,799)],[(25,1131)],[(5,9504),(12,635),(40,994)],[(41,-73),(78,781)]],[[(70,-34),(75,-266),(83,707)],[(3,324),(13,69),(32,-55),(46,32),(74,790)],[(5,9780),(12,1280)],[(1,9780),(9,754),(36,1055)],[(0,11683),(7,-30),(8,144),(10,6),(23,46),(42,940)]],[[(5,1794),(12,148),(40,-62),(45,109),(49,876)],[(41,969)],[(0,-2829),(7,9378),(8,750),(10,34),(23,1139)],[(4,337),(16,5),(38,40),(50,97),(66,819)]],[[(30,1109)],[(4,9869)],[(24,1136)]],[[(2,9500),(17,613),(37,1048)],[(6,9867)]],[[(44,-110),(63,1),(79,776)]]],[[[(58,832)],[(20,-60),(55,840)],[(1,9485),(9,1324)],[(27,1113)],[(68,811)]],[[(1,1792),(9,113),(36,-10),(48,878)],[(0,-2818),(7,9488)],[(68,-8),(71,-165),(82,733)],[(2,340),(17,119),(37,-175),(51,-23),(54,850)]],[[(4,9497),(16,707),(38,1010)],[(2,9872)],[(6,9780),(11,1285)]],[[(26,1122)],[(18,1224)]],[[(47,39),(64,824)]]],[[[(0,-504),(7,1743),(8,173),(10,1322)],[(4,1797),(16,55),(38,-47),(50,874)],[(2,1796),(17,89),(37,9),(51,873)],[(6,1795),(11,64),(39,16),(43,937)]],[[(24,59),(62,831)],[(6,332),(11,176),(39,-56),(43,86),(53,854)],[(44,894)]],[[(18,-68),(67,813)],[(47,880)]],[[(15,72),(52,872)]]],[[[(59,832)],[(44,-40),(63,830)],[(31,1095)]],[[(47,-53),(64,-44),(77,781)],[(15,1244)]],[[(34,1072)]]],[[[(60,832)],[(29,1109)]],[[(21,1144)]]],[[[(61,832)]]]]
private theorem ok2s_11 : (sp4Sorted bH11 && sp4Sorted bG11) = true := by decide
private theorem ok2_11_0 : h2cSlice bP11 17 100 64 8 bH11 bG11 0 3 = true := by decide
private theorem ok2_11_1 : h2cSlice bP11 17 100 64 8 bH11 bG11 3 3 = true := by decide
private theorem ok2_11_2 : h2cSlice bP11 17 100 64 8 bH11 bG11 6 3 = true := by decide
private theorem ok2_11_3 : h2cSlice bP11 17 100 64 8 bH11 bG11 9 3 = true := by decide
private theorem ok2_11_4 : h2cSlice bP11 17 100 64 8 bH11 bG11 12 3 = true := by decide
private theorem ok2_11_5 : h2cSlice bP11 17 100 64 8 bH11 bG11 15 3 = true := by decide
private theorem ok2_11_6 : h2cSlice bP11 17 100 64 8 bH11 bG11 18 3 = true := by decide
private theorem ok2_11_7 : h2cSlice bP11 17 100 64 8 bH11 bG11 21 3 = true := by decide
private theorem ok2_11_8 : h2cSlice bP11 17 100 64 8 bH11 bG11 24 3 = true := by decide
private theorem ok2_11_9 : h2cSlice bP11 17 100 64 8 bH11 bG11 27 3 = true := by decide
private def bP12 : LN := [0,3,5,6,7,10]
private def bH12 : L2M := [[[[(0,123),(52,65),(57,-23),(71,-9),(73,152)],[(9,-120),(15,11),(24,736)],[(21,-103),(50,559)],[(46,18),(63,424)],[(27,732)],[]],[[(1,434),(7,-22),(64,83),(68,335)],[(0,415),(52,-219),(57,18),(71,-254),(73,-118),(80,-63)],[(27,517),(61,445)],[(41,524)],[(22,751)],[]],[[(4,265),(32,98),(51,597)],[(3,1011)],[(0,315),(52,547),(57,-76),(71,-5),(73,-25),(80,73)],[(12,-336),(25,-82),(35,457),(58,509)],[(1,1068)],[(21,-89),(50,599)]],[[(5,484),(8,149),(56,55),(59,-5),(65,-275),(78,-42)],[(6,-127),(14,775)],[(16,770)],[(0,532),(52,258),(57,-60),(71,-133),(73,35),(80,-19)],[(12,337),(25,-39),(35,694)],[(22,153),(49,600)]],[[(3,402),(13,34),(53,166),(60,103),(70,307)],[(17,768)],[(9,212),(15,-238),(24,579),(39,154)],[(16,376),(38,177),(48,-461)],[(0,386),(52,-146),(57,-82),(71,303)],[(41,665)]],[[(2,399),(54,232),(69,331)],[(20,141),(30,723)],[(4,419),(32,709)],[(11,811)],[(6,115),(14,258),(29,728)],[(0,373),(52,103),(57,516)]]],[[[(16,20),(38,689)],[(1,103),(7,70),(64,-34),(68,68),(74,147)],[(22,510),(49,-448)],[(21,591),(50,-56)],[(46,546),(63,-246)],[]],[[(6,68),(14,-35),(29,-52),(34,705)],[(4,339),(32,139),(51,-99),(55,-10),(62,427)],[(1,440),(7,-59),(64,-48),(68,-252),(74,-82)],[(9,270),(15,771)],[(16,-196),(38,603),(48,138)],[(27,-80),(61,390)]],[[(11,208),(17,-83),(23,747)],[(5,375),(8,163),(56,-118),(59,504)],[(12,802)],[(1,263),(7,426),(64,47),(68,127),(74,-33),(84,-33)],[(9,-154),(15,291),(24,10),(39,674)],[(46,619)]],[[(4,1010)],[(3,167),(13,273),(53,-220),(60,-398),(70,147),(75,119)],[(0,1092)],[(12,207),(25,553),(35,-213),(58,333)],[(1,223),(7,236),(64,-189),(68,-89),(74,19),(84,38)],[(21,752)]],[[(18,52),(26,277),(42,656)],[(2,362),(54,185),(69,-135),(72,253)],[(6,874)],[(3,494),(13,797)],[(5,523),(8,850)],[(1,273),(7,176),(64,415)]]],[[[(2,489),(54,560)],[(20,758)],[(4,-12),(32,61),(51,-69),(55,-92),(62,-8),(76,-60),(79,77)],[(11,-103),(17,-75),(23,-63),(28,730)],[(6,-301),(14,-252),(29,263),(34,443),(37,20),(83,43)],[(0,392),(52,575)]],[[(36,280),(45,-35),(67,341)],[(18,446),(26,473),(42,-244)],[(5,381),(8,97),(56,58),(59,-58),(65,411)],[(4,328),(32,258),(51,-195),(55,211),(62,81),(66,348),(76,-51),(79,-53)],[(11,-82),(17,-121),(23,-8),(28,616),(81,-56)],[(16,75),(38,134),(48,609)]],[[(20,652),(30,-167),(43,286)],[(10,130),(19,-64),(31,664)],[(3,468),(13,-31),(53,21),(60,33),(70,-292),(75,8)],[(5,1009)],[(4,446),(32,86),(51,-126),(55,-154),(62,-324),(66,83),(76,105)],[(9,821)]],[[(47,618)],[(40,555)],[(2,405),(54,497),(69,-73),(72,-7),(77,90)],[(10,814)],[(18,-217),(26,732)],[(4,241),(32,216),(51,-169),(55,550)]]],[[[(20,62),(30,-69),(43,-358)],[(10,-318),(19,568),(31,52)],[(3,276),(13,330),(53,563)],[(5,92),(8,-62),(56,39),(59,84),(65,-56),(78,85)],[(4,433),(32,291),(51,-266),(55,179),(62,4),(66,374)],[(9,17),(15,-272),(24,-146),(39,646)]],[[(18,764)],[(2,1044)],[(6,-51),(14,-46),(29,-9),(34,-73),(37,690)],[(3,151),(13,325),(53,542),(60,-24),(70,74),(75,-80)],[(5,236),(8,183),(56,-254),(59,-335),(65,-174),(78,-84)],[(1,527),(7,868)]],[[],[(33,557)],[(36,694)],[(2,466),(54,-207),(69,89),(72,72),(77,-61),(82,54)],[(10,78),(19,759)],[(5,316),(8,129),(56,535)]]],[[[(10,-136),(19,-32),(31,718)],[(36,-131),(45,538),(67,238)],[(11,-251),(17,379),(23,326),(28,33),(81,60)],[(6,-55),(14,-107),(29,20),(34,-146),(37,597),(83,-31)],[(3,64),(13,102),(53,48),(60,17),(70,-33),(75,19)],[(12,-46),(25,734)]],[[(40,667)],[(44,582)],[(20,-232),(30,273),(43,655)],[(36,251),(45,626)],[(2,440),(54,14),(69,-124),(72,-234),(77,-11),(82,-54)],[(3,211),(13,314),(53,-99),(60,446)]]],[[[],[],[(47,541)],[(44,647)],[(33,708)],[(2,110),(54,103),(69,135),(72,34),(77,27),(82,-19)]]]]
private def bG12 : L2M := [[[[(50,447)],[(53,418)],[(36,536)],[(14,3676)],[(51,446)],[(3,5682)]],[[(41,513)],[(11,4217)],[(55,370)],[(36,-51),(42,509)],[(0,6533)]],[[(3,1001),(15,267),(20,94),(31,587)],[(1,-2046),(10,4735)],[(9,1620),(23,-77),(38,527)],[(4,1549),(8,4921)]],[[(9,-4340),(23,677)],[(0,1253),(29,610)],[(6,5176)]],[[(17,1733)],[(7,4996)]],[[(12,4137)]]],[[[(49,459)],[(14,2375),(30,603)],[(51,-42),(54,410)],[(11,2717),(40,514)],[(1,6239)]],[[(0,1641),(29,215),(44,500)],[(17,1266),(24,668)],[(3,-1360),(15,3155)],[(5,5285)]],[[(3,-295),(15,2189),(20,812)],[(1,1414),(10,2991),(18,899)],[(13,4036)]],[[(9,4780)],[(4,5474)]],[[(2,5836)]]],[[[(4,127),(8,889),(22,30),(25,664)],[(6,819),(28,632)],[(7,2939),(26,656)],[(12,1835),(39,524)]],[[(7,559),(26,100),(35,550)],[(5,3315),(19,815)],[(34,557)]],[[(13,-2965),(21,731)],[(16,1842)]],[[(46,491)]]],[[[(5,782),(19,-51),(32,584)],[(13,-545),(21,-150),(43,509)],[(16,1278),(27,638)]],[[(4,2035),(8,-820),(22,689)],[(2,2590),(33,564)]],[[(47,480)]]],[[[(6,1217),(28,64),(37,534)],[(45,495)]],[[(48,477)]]],[[[(52,439)]]]]
private theorem ok2s_12 : (sp4Sorted bH12 && sp4Sorted bG12) = true := by decide
private theorem ok2_12_0 : h2cSlice bP12 79 500 16 8 bH12 bG12 0 3 = true := by decide
private theorem ok2_12_1 : h2cSlice bP12 79 500 16 8 bH12 bG12 3 3 = true := by decide
private theorem ok2_12_2 : h2cSlice bP12 79 500 16 8 bH12 bG12 6 3 = true := by decide
private theorem ok2_12_3 : h2cSlice bP12 79 500 16 8 bH12 bG12 9 3 = true := by decide
private theorem ok2_12_4 : h2cSlice bP12 79 500 16 8 bH12 bG12 12 3 = true := by decide
private theorem ok2_12_5 : h2cSlice bP12 79 500 16 8 bH12 bG12 15 3 = true := by decide
private theorem ok2_12_6 : h2cSlice bP12 79 500 16 8 bH12 bG12 18 3 = true := by decide
private def bP13 : LN := [1,2,3,4,6,10,15]
private def bH13 : L2M := [[[[(4,26),(9,87),(32,219),(49,131),(91,-66),(110,-111),(125,-165),(132,73),(140,5),(153,-137)],[(10,550),(18,404),(58,-233),(103,-560),(124,-154),(144,-159)],[(2,755),(13,14),(39,-281),(102,25),(109,-412),(119,163),(129,274)],[(5,320),(7,124),(52,649),(96,244),(100,159),(115,-390),(128,99),(137,105),(149,149)],[(28,999)],[(26,676),(36,-126),(41,181),(67,-544),(94,-303),(150,142)],[(25,617),(31,-413),(44,234),(76,-327),(156,129)]],[[(6,485),(8,-14),(57,165),(82,147),(105,-63),(112,524)],[(4,359),(9,130),(32,32),(49,623),(91,117),(110,-382),(125,309)],[(10,1129)],[(2,1236)],[(23,1025)],[(17,1068)],[(30,439),(50,-241),(73,108),(83,762)]],[[(5,266),(7,172),(52,627),(96,335),(100,279),(115,-333),(128,117),(137,-54),(149,4),(178,-23)],[(6,1227)],[(4,192),(9,465),(32,-147),(49,162),(91,9),(110,546)],[(10,347),(18,1065)],[(22,141),(43,8),(45,941)],[(16,267),(19,379),(27,285),(66,-14),(68,279),(77,807)],[(37,-9),(53,912)]],[[(2,582),(13,-23),(39,-257),(102,-45),(109,-476),(119,58),(129,131),(133,-59),(152,-138)],[(5,521),(7,567),(52,915)],[(6,687),(8,321),(57,903)],[(4,168),(9,568),(32,31),(49,-267),(91,21),(110,-477),(125,36),(132,134),(140,-5),(153,137)],[(15,364),(21,33),(34,969)],[(3,450),(12,1103)],[(1,759),(14,495),(79,785)]],[[(0,487),(24,89),(107,-93),(108,551)],[(40,172),(61,895)],[(46,295),(75,-379),(89,304),(113,520)],[(29,267),(63,343),(72,6),(92,671)],[(4,597),(9,23),(32,-57),(49,4),(91,99),(110,24),(125,5),(127,-78),(132,-5),(140,181)],[(23,108),(70,-45),(74,791),(97,74),(138,187)],[(26,580),(36,-55),(41,118),(67,-425),(94,-302),(150,-47),(177,24)]],[[(1,472),(14,16),(79,322),(80,-161),(104,-261),(118,120),(126,292)],[(37,-34),(53,569),(85,327),(95,-256),(122,395)],[(30,985)],[(25,1017)],[(40,954)],[(4,550),(9,-16),(32,126),(49,-76),(91,-368),(110,72),(125,4),(127,283)],[(28,516),(64,621),(111,-54),(145,158)]],[[(3,340),(12,491),(47,-229),(54,-59),(117,-158),(120,98),(123,-329),(141,179)],[(16,1071)],[(17,159),(20,1054)],[(26,1008)],[(1,1247)],[(0,1254)],[(4,396),(9,104),(32,107),(49,-57),(91,689)]]],[[[(5,160),(7,726),(52,-266),(96,244),(100,159),(115,-390),(128,99),(137,105),(149,149)],[(6,119),(8,154),(57,104),(82,-138),(105,-84),(112,-122),(116,-159),(134,69),(154,137)],[(4,308),(9,103),(32,135),(49,649),(91,81),(110,-423),(125,180),(132,207)],[(10,567),(18,-395),(58,236),(103,513),(124,309)],[(22,-225),(43,948)],[(16,-113),(19,-217),(27,-243),(66,-13),(68,868)],[(37,959)]],[[(2,691),(13,233),(39,954)],[(5,140),(7,574),(52,-267),(96,132),(100,32),(115,-426),(128,39),(137,189)],[(6,585),(8,-55),(57,-258),(82,-107),(105,95),(112,-431),(116,69),(134,121),(154,-94),(159,-47),(164,-81)],[(4,433),(9,571),(32,208),(49,926)],[(15,1080)],[(3,566),(12,549),(47,-122),(54,909)],[(1,487),(14,1088)]],[[(10,345),(18,-563),(58,901)],[(2,499),(13,-67),(39,160),(102,93),(109,547)],[(5,361),(7,1169)],[(6,242),(8,129),(57,650),(82,107),(105,228),(112,-375),(116,305),(134,6),(154,-43),(159,47),(164,81)],[(42,-94),(84,755)],[(38,-4),(65,883)],[(11,351),(35,396),(56,-155),(59,352),(60,138),(87,718)]],[[(33,971)],[(0,350),(24,423),(107,-330),(108,93),(121,415)],[(40,-72),(61,396),(99,302),(114,517)],[(46,217),(75,-289),(89,710)],[(6,301),(8,273),(57,50),(82,667),(105,-81),(112,4),(116,25),(134,26),(154,-43),(159,129)],[(22,74),(43,716),(45,-148),(78,-170),(131,219)],[(17,556),(20,-257),(55,125),(69,676),(71,38),(157,129)]],[[(11,1121)],[(1,218),(14,515),(79,38),(80,4),(104,-59),(118,448)],[(37,670),(53,-122),(85,610),(95,-139),(122,176),(175,31)],[(30,310),(50,271),(73,853)],[(0,624),(24,1020)],[(6,299),(8,299),(57,-12),(82,310),(105,586)],[(23,145),(70,861)]],[[(38,-399),(65,182),(90,690)],[(3,304),(12,264),(54,467),(117,-44),(120,428)],[(16,268),(19,-170),(27,142),(66,29),(68,690),(77,-499),(147,-34),(176,30)],[(17,412),(20,37),(55,906)],[(11,338),(35,968)],[(33,162),(48,-175),(51,695),(81,-78),(93,295),(179,13)],[(6,330),(8,366),(57,19),(82,244),(105,-278),(112,-127),(116,462)]]],[[[(10,-214),(18,653),(58,235),(103,610)],[(2,211),(13,247),(39,674),(102,25),(109,-412),(119,163),(129,274)],[(5,162),(7,75),(52,108),(96,-138),(100,-180),(115,-144),(128,-56),(137,-30),(149,146),(178,23)],[(6,744),(8,-108),(57,-241),(82,8),(105,176),(112,-404),(116,214),(134,196)],[(42,47),(84,97),(88,716)],[(38,954)],[(11,-329),(35,34),(56,-101),(59,-30),(60,896)]],[[(4,437),(9,1147)],[(10,-437),(18,502),(58,901)],[(2,261),(13,212),(39,623),(102,90),(109,-352),(119,242),(129,187),(133,-143),(152,138)],[(5,113),(7,471),(52,182),(96,-84),(100,29),(115,514)],[(28,12),(64,123),(111,543)],[(26,-195),(36,-108),(41,952)],[(25,-204),(31,207),(44,943)]],[[(29,992)],[(33,210),(48,936)],[(0,521),(24,399),(107,-45),(108,91),(121,-155),(136,-45),(155,-4),(165,4),(167,43)],[(40,70),(61,295),(99,637)],[(5,636),(7,163),(52,-31),(96,-78),(100,25),(115,-164),(128,280)],[(15,256),(21,-217),(34,-233),(62,518),(86,718)],[(16,-128),(19,1056)]],[[(25,267),(31,204),(44,389),(76,817)],[(11,120),(35,-285),(56,38),(59,231),(60,721),(87,-414),(135,-13),(174,32)],[(1,265),(14,558),(79,7),(80,19),(104,-95),(118,-423),(126,-23),(148,-72),(151,14),(169,-7),(173,32)],[(37,-412),(53,196),(85,726)],[(33,-315),(48,468),(51,-33),(81,-306),(93,667)],[(5,467),(7,198),(96,643)],[(22,16),(43,108),(45,133),(78,798)]],[[(26,262),(36,-131),(41,222),(67,335),(94,648)],[(38,598),(65,-157),(90,604),(106,314),(172,33)],[(3,250),(12,314),(47,-65),(54,490),(117,-79),(120,-406),(123,-21),(141,-82),(142,-32),(143,-8),(171,35)],[(16,26),(19,280),(27,1003)],[(25,-154),(31,-186),(44,501),(76,574),(156,-123),(182,6)],[(29,71),(63,14),(72,794),(92,-185),(160,24),(180,11)],[(5,456),(7,232),(52,-6),(96,-92),(100,627)]]],[[[(6,205),(8,214),(57,662),(82,8),(105,176),(112,-404),(116,214),(134,196)],[(4,312),(9,679),(32,-74),(49,-278),(91,81),(110,-423),(125,180),(132,207)],[(10,-211),(18,-160),(58,663),(103,-563),(124,-155),(144,159)],[(2,104),(13,125),(39,148),(102,-113),(109,-131),(119,-138),(129,-43),(133,202)],[(23,-36),(70,-24),(74,-123),(97,640)],[(17,-30),(20,-290),(55,7),(69,-99),(71,856)],[(30,-235),(50,748),(73,-329),(83,357),(98,-63),(161,-9),(168,42)]],[[(46,938)],[(29,96),(63,892)],[(33,182),(48,148),(51,59),(81,770)],[(0,636),(24,-65),(107,158),(108,144),(121,121),(136,194)],[(2,367),(13,497),(39,-22),(102,-50),(109,-37),(119,-49),(129,33),(133,5),(139,187)],[(42,293),(84,362),(88,-138),(101,626)],[(3,566),(12,351),(47,937)]],[[(30,186),(50,922)],[(25,140),(31,984)],[(11,38),(35,-130),(56,-66),(59,898)],[(1,276),(14,347),(79,458),(80,152),(104,136),(118,-159),(126,-181),(148,150)],[(29,34),(63,230),(72,-28),(92,-635),(160,118)],[(2,403),(13,415),(39,21),(102,-293),(109,104),(119,431)],[(15,-145),(21,441),(34,127),(62,-452),(86,596),(130,139),(158,129)]],[[(17,-235),(20,239),(55,435),(69,-115),(71,753),(157,16),(170,36)],[(26,172),(36,-85),(41,319),(67,869)],[(38,-99),(65,508),(90,369),(106,568)],[(3,134),(12,569),(47,202),(54,72),(117,100),(120,-171),(123,378)],[(30,-337),(50,526),(73,-296),(83,521),(98,60),(161,116)],[(46,350),(75,826)],[(2,265),(13,550),(39,-71),(102,614)]]],[[[(11,102),(35,-265),(56,904)],[(1,399),(14,307),(79,41),(80,779)],[(37,-86),(53,-123),(85,79),(95,646)],[(30,-160),(50,-41),(73,144),(83,78),(98,640)],[(0,42),(24,68),(107,-9),(108,-9),(136,-14),(155,-20),(165,30),(167,14)],[(6,392),(8,310),(57,85),(82,763)],[(23,-343),(70,56),(74,829)]],[[(3,1233)],[(16,33),(19,39),(27,-219),(66,878)],[(17,-268),(20,214),(55,-110),(69,868)],[(26,7),(36,959)],[(1,330),(14,129),(79,18),(80,718),(104,-3),(118,-54),(126,8),(148,-28),(151,140)],[(0,330),(24,235),(107,563)],[(4,1229)]],[[(42,950)],[(15,-260),(21,286),(34,34),(62,893)],[(22,1025)],[(23,-201),(70,17),(74,699),(97,223),(138,55),(146,154)],[(3,617),(12,-110),(47,146),(54,64),(117,-243),(120,-138),(123,156),(141,61),(143,163)],[(11,-255),(35,317),(56,777),(59,29),(60,79),(87,9),(135,196)],[(0,613),(24,-13),(107,-262),(108,-441),(121,-41),(136,-133),(155,134)]]],[[[(15,-203),(21,606),(34,-303),(62,-358),(86,467),(130,221)],[(22,170),(43,29),(45,-136),(78,777),(131,153)],[(23,-71),(70,832),(74,-68),(97,176),(138,-3),(146,68),(181,8)],[(28,-145),(64,884)],[(16,-167),(19,-74),(27,-52),(66,638),(68,-3),(77,171),(147,154)],[(1,166),(14,119),(79,56),(80,46),(118,-8),(126,20),(148,23),(151,-27),(169,36)],[(40,589),(61,-206),(99,12),(114,29)]],[[(2,326),(13,1101)],[(5,1227)],[(6,385),(8,1160)],[(4,701),(9,91),(32,976)],[(15,160),(21,1031)],[(3,347),(12,60),(47,-194),(54,72),(117,455)],[(1,188),(14,165),(79,-125),(80,-45),(104,610)]]],[[[(46,-16),(75,550),(89,268),(113,145),(163,86)],[(29,-253),(63,141),(72,853)],[(33,-83),(48,-84),(51,920)],[(0,749),(24,-84),(107,-174),(108,-415),(121,-4),(136,-78),(155,107),(165,68)],[(2,246),(13,705),(39,-139),(102,519),(109,-33),(119,19),(129,-8),(133,5),(139,39),(152,-12),(166,64)],[(42,485),(84,-61),(88,-97),(101,-253),(162,97)],[(3,99),(12,97),(47,95),(54,36),(117,-17),(123,-64),(141,20),(142,176)]]]]
private def bG13 : L2M := [[[[(4,-170),(62,892)],[(11,1839),(63,288),(69,755)],[(57,-665),(58,-76),(73,718)],[(2,1946),(27,-535),(59,-286),(65,249),(71,725)],[(0,1176),(34,2831)],[(12,2289),(40,2349)],[(16,3764),(28,2315),(38,2433)]],[[(57,31),(58,-603),(73,23),(75,700)],[(2,1611),(27,-564),(59,259),(65,781)],[(3,1705),(31,-63),(60,301),(67,770)],[(22,3623),(46,1868)],[(14,6807)],[(9,3910),(23,5739)]],[[(3,1702),(31,-46),(60,270),(67,371),(70,-87),(80,637)],[(4,1898),(62,344),(66,325),(74,30),(82,632)],[(15,6500)],[(21,5860)],[(10,7107)]],[[(11,2112),(63,-231),(69,247),(81,633)],[(6,1579),(19,6165)],[(7,4582),(24,-557),(37,2496)],[(5,4482),(8,2636),(49,1662)]],[[(14,4340),(48,1752)],[(16,6367)],[(20,6032)]],[[(45,1998)],[(2,8227)]],[[(6,2998),(19,-4185),(44,25),(47,1803)]]],[[[(2,-332),(27,-37),(59,948)],[(3,2038),(31,-83),(60,-220),(67,216),(70,731)],[(4,1904),(62,298),(66,772)],[(15,2594),(35,124),(43,2116)],[(21,4508),(41,25),(68,769)],[(10,2876),(29,-966),(77,665)]],[[(4,2064),(62,-84),(66,111),(74,706)],[(11,1842),(63,207),(69,407),(81,-13),(83,590)],[(6,3904),(19,5222),(44,2000)],[(7,3471),(24,853),(37,8),(76,683)],[(5,3926),(8,-277),(49,-31),(72,722)]],[[(57,1042)],[(1,9893)],[(13,1510),(18,6253)],[(17,6264)]],[[(21,1105),(41,2308)],[(9,7138)],[(30,3628)]],[[(20,-1143),(32,3466)],[(3,8146)]],[[(1,712),(26,2643),(64,788)]]],[[[(11,-266),(63,861)],[(57,-5),(58,984)],[(1,1849),(26,5032)],[(13,-336),(18,3482),(52,-74),(61,894)],[(17,3555),(79,657)]],[[(2,1618),(27,-571),(59,347),(65,213),(71,91),(78,665)],[(0,11540)],[(12,7058)],[(16,3577),(28,4330)]],[[(7,-2483),(24,5701)],[(10,3749),(29,4144)],[(42,2137)]],[[(30,1603),(54,1168)],[(4,7956)]],[[(0,811),(34,825),(53,1279)]]],[[[(3,-320),(31,7),(60,902)],[(22,5842)],[(14,3634),(48,113),(56,1073)],[(9,678),(23,3537),(33,-32),(50,1448)]],[[(13,7031)],[(5,-308),(8,7299)],[(25,5698)]],[[(42,-8),(51,1446)],[(11,7098)]],[[(22,64),(46,7),(55,1077)]]],[[[(9,858),(23,264),(33,2922)],[(20,1163),(32,1183),(36,2503)],[(3,2205),(31,3566)]],[[(2,3096),(27,4845)],[(6,7425)]],[[(13,769),(18,-13),(52,1416)]]],[[[(15,85),(35,2582)],[(7,7361)]],[[(5,7535)]]],[[[(25,-403),(39,2352)]]]]
private theorem ok2s_13 : (sp4Sorted bH13 && sp4Sorted bG13) = true := by decide
private theorem ok2_13_0 : h2cSlice bP13 3 50 64 8 bH13 bG13 0 3 = true := by decide
private theorem ok2_13_1 : h2cSlice bP13 3 50 64 8 bH13 bG13 3 3 = true := by decide
private theorem ok2_13_2 : h2cSlice bP13 3 50 64 8 bH13 bG13 6 3 = true := by decide
private theorem ok2_13_3 : h2cSlice bP13 3 50 64 8 bH13 bG13 9 3 = true := by decide
private theorem ok2_13_4 : h2cSlice bP13 3 50 64 8 bH13 bG13 12 3 = true := by decide
private theorem ok2_13_5 : h2cSlice bP13 3 50 64 8 bH13 bG13 15 3 = true := by decide
private theorem ok2_13_6 : h2cSlice bP13 3 50 64 8 bH13 bG13 18 3 = true := by decide
private theorem ok2_13_7 : h2cSlice bP13 3 50 64 8 bH13 bG13 21 3 = true := by decide
private theorem ok2_13_8 : h2cSlice bP13 3 50 64 8 bH13 bG13 24 3 = true := by decide
private theorem ok2_13_9 : h2cSlice bP13 3 50 64 8 bH13 bG13 27 3 = true := by decide
private def l2Grids : List (Nat × Nat) := [(1134,173),(1255,165),(103,176),(107,175),(231,173),(1254,173),(235,112),(1259,94),(1132,175),(1069,176),(1265,173),(3302,170),(1257,158),(33886,60)]
private def l2Pts : List LN := [bP0,bP1,bP2,bP3,bP4,bP5,bP6,bP7,bP8,bP9,bP10,bP11,bP12,bP13]
private def orbGrids : List (List Nat) := [
  [105727,105855,106111,106175,106207,106303,106471,106475,106477,106478,106483,106485,109823,109951,110015,110047],
  [110271,110495,110567,110571,110573,110574,110581,110588,130279,130283,130285,130286,130291,130294,130407,130411],
  [130413,130414,130421,130428,1088767,1088895,1088959,1088991,1089019,1089021,1089151,1089215,1089247,1089263,1089275,1089277],
  [1089343,1089375,1089391,1089399,1089403,1089405,1089439,1089455,1089463,1089467,1089469,1089511,1089515,1089517,1089518,1089523],
  [1089526,1089529,1089530,1089532,1094911,1095039,1095135,1095159,1095163,1095295,1095391,1095407,1095415,1095419,1095421,1095661],
  [1095662,1095667,1095670,1095935,1096063,1096127,1096159,1096319,1096383,1096415,1096511,1096543,1096686,1096694,1096700,1096955],
  [1096957,1097079,1097085,1097143,1097147,1097327,1097341,1097391,1097403,1097519,1150399,1150655,1150687,1150717,1150783,1150815],
  [1150845,1150879,1150903,1150907,1150909,1150965,1150966,1150969,1152383,1152639,1152703,1152735,1152763,1152765,1152831,1152879],
  [1152887,1152891,1152893,1152894,1153003,1153005,1153006,1153011,1154623,1154655,1154685,1154747,1154809,1154863,1154871,1154875],
  [1154925,1154933,1154934,1154937,1154938,1155049,1155050,1155057,1156351,1156543,1156575,1156599,1156605,1156735,1156847,1156855],
  [1156859,1156861,1156959,1156983,1156989,1157047,1157053,1157095,1157101,1157107,1157109,1157110,1157116,1157599,1157983,1158119],
  [1158125,1158126,1158131,1158138,1158583,1158645,1158839,1158845,1158943,1158967,1158973,1159029,1159079,1159085,1159091,1159093],
  [1159148,1159154,1159156,1159160,1159551,1159671,1160055,1160059,1160667,1160697,1160891,1160893,1160953,1161148,1161202,1161208],
  [1162198,1163053,1175213,1177073,1299833]]
private def orbWits : List (List (Nat × List Nat)) := [
  [(0,[0,64514,0,3507715,256518,975370,1295367,28167,3495427,3277835,282627,282638]),(0,[0,0,64530,3507734,6541323,3354138,0,28167,3495427,4916227,4916254,1857058]),(0,[0,5069314,343047,3315719,6669323,6490122,663078,28167,3495466,5069858,4916235,1857058]),(0,[0,0,0,3315758,5082127,1300510,3277362,28190,3495466,5069858,282627,3277858]),(0,[0,0,0,1754115,3328518,6592515,0,1703427,6490658,5069858,282627,282638]),(0,[0,4941314,657446,256515,5082131,1677315,344614,28190,3495466,4916266,4916254,5069835]),(0,[0,64566,0,3507719,90131,1894970,0,28167,3568663,259646,0,1295375]),(0,[0,6566978,0,3315782,90139,1894943,0,28179,348234,418330,2435078,7836186]),(0,[0,128578,0,0,5082139,4864543,0,1756186,923214,456786,2755146,1295446]),(0,[0,4941366,0,3507770,5082131,4864570,0,28234,3139595,4247563,2755146,6464523]),(0,[0,5005366,0,3315802,1677331,1894919,0,28179,348198,1677406,4530694,7131171]),(0,[0,192578,0,3507782,256539,4864582,0,1756186,1974358,1661526,7884314,2352726]),(0,[0,0,15367,192534,3341351,6605358,1295390,65042,3495446,3277839,282646,0]),(0,[64610,0,0,20490,1297950,340510,977930,65042,3495446,6708270,4916270,1703446]),(0,[192614,0,6669418,192515,3264551,1792602,6554122,65070,3495446,6708270,0,3277934]),(0,[0,0,0,1690138,5043758,5056546,6464515,1857070,282639,6708270,0,0])],
  [(0,[256614,0,64626,6566919,77351,6605342,1741315,65070,0,6490646,282646,3277934]),(0,[0,0,6502994,6566958,307746,6515746,1830958,65039,5069934,0,0,3277934]),(0,[0,846914,0,192543,230943,4966982,4928582,28179,907810,5272582,3469374,1295375]),(0,[705634,0,0,6566970,6528570,1792570,1830970,65042,163846,4413978,822298,4700166]),(0,[5518438,0,0,192570,230970,1792519,1830919,5099546,882202,4247563,3277938,6159422]),(0,[0,4034114,0,6566943,6528543,0,0,3950106,3890187,2865186,2755146,1295454]),(0,[5646438,0,0,192519,230919,1792602,4928602,220166,3495474,7323214,1770522,4101714]),(0,[0,2421314,0,6566982,6528582,1792582,1830982,0,2952218,3881495,4209175,4101658]),(0,[0,706050,0,6477430,4900867,4098091,7127130,28167,28190,65030,3456518,675878]),(0,[0,0,1871450,6477430,4900906,2512899,3456634,65042,30730,3393030,3277863,6465138]),(0,[0,0,5109802,706091,4900906,3303030,3456630,65074,1780234,5069839,1831434,282674]),(0,[0,7118850,15407,7977475,1245207,3303030,0,997414,65027,5069835,5108234,6464523]),(0,[0,7310850,1871450,0,4900954,2512919,2365463,355847,129063,0,141863,349703]),(0,[0,0,15407,0,4900887,3303034,7127130,1857138,3495470,6618630,244250,1703474]),(0,[0,0,64638,859770,5595699,0,0,28167,28190,676362,3469318,4929063]),(0,[385122,0,0,770099,4034170,770170,4034099,65042,30730,5031450,1767450,673290])],
  [(0,[513126,0,1809962,859770,2446886,0,7272578,65074,1780234,4916270,1767434,3393050]),(0,[0,0,7188522,7272486,4034170,0,0,997414,65027,6708227,6618663,6464518]),(0,[577126,0,770086,0,5685299,0,7277098,65138,4890663,3469863,3354634,1703470]),(0,[0,0,7182978,4655658,0,0,7277098,4890123,4890634,4916254,4916254,6682634]),(0,[0,64514,0,2045463,35879,6156310,0,15362,130087,61450,3020331,985110]),(0,[0,0,0,514099,7510019,2130054,0,15362,130087,4916250,1317922,985110]),(0,[0,0,337986,7609379,3448323,889399,6252682,15362,1703430,899110,3020346,985127]),(0,[0,4877314,0,3509795,348711,681614,0,15399,130087,899110,3020346,985110]),(0,[0,128602,0,2045463,128658,681614,0,121,130087,3584586,5647891,5754890]),(0,[0,128570,0,269327,578086,0,0,161,0,899110,3020346,4313103]),(0,[0,5069314,343106,578106,7632899,7460902,15403,15362,3727403,257030,6155299,1315478]),(0,[0,0,0,5352578,2062886,0,694426,15362,1895434,61450,3020331,4767898]),(0,[0,0,0,814615,3648586,4385910,0,15399,3727403,61450,3020331,1315478]),(0,[0,6566970,0,450118,2062886,5512854,5107870,15362,776231,3281926,6878759,0]),(0,[0,6566919,0,0,256523,4385910,2161302,121,3727403,258054,5647883,4040230]),(0,[0,192570,0,269331,578210,0,0,161,1999454,61450,3020331,5865510])],
  [(0,[0,4941314,23042,7632899,5416538,336038,6708890,15362,1895434,4916250,1317922,4767898]),(0,[0,0,0,2062891,6965286,776206,341162,15399,3727403,4916250,1317922,1315478]),(0,[0,1818170,0,0,5416538,0,3392534,15362,776231,3281982,6904406,0]),(0,[0,4941402,343106,514118,6965318,1677315,0,15362,3727403,3363918,684550,4694531]),(0,[0,4941370,0,578106,3264539,776206,2007214,121,3727403,3264518,7973899,4040230]),(0,[0,1818119,6686822,269490,5224506,50870,341162,161,1999454,4916250,1317922,5865510]),(0,[0,5005314,3020410,5389386,740867,0,937479,15399,1895434,899110,3020346,4767898]),(0,[0,3443719,337986,7460887,0,0,3277334,15362,357382,3281931,6904323,1742375]),(0,[0,3379719,0,6965299,3803706,0,1261222,15362,1895434,3363879,6156327,4694554]),(0,[0,3443770,3287142,5352578,90139,0,0,121,1895434,3584586,5647891,7801370]),(0,[0,3379802,0,6669323,2062918,4876474,937479,161,0,899110,3020346,7517735]),(0,[0,64566,0,386106,3803706,1894970,6464570,15362,776231,3473926,2065926,6217767]),(0,[706114,6566978,0,450118,90139,0,0,121,776231,1810014,2371083,3937319]),(0,[5518914,128578,0,4902939,2062918,0,294982,161,0,3281931,6904323,5230602]),(0,[0,4941366,0,5416455,5416538,0,6464519,40986,7163398,3282014,6904323,0]),(0,[0,5005366,0,1998938,1677331,1894919,0,121,3727403,579078,6297094,3735051])],
  [(0,[2498114,6630978,0,6965279,6965318,0,0,40986,6837795,1548294,6156327,4694531]),(0,[0,5069366,0,269331,3264531,0,0,0,1999454,3584586,5647891,1091146]),(0,[3957314,4941378,0,6901279,3264539,2537658,0,4956166,6837795,4556294,5647891,4040230]),(0,[0,4877366,0,6682131,5224506,0,0,4897286,0,1420303,3020346,5865510]),(0,[0,0,0,2033155,6686886,0,997415,337974,194074,3422742,20531,5044234]),(0,[6541314,0,0,837667,0,2168358,6230039,337974,194074,17971,3361302,5044234]),(0,[0,0,0,386071,0,681523,7029286,2142794,194074,6520378,6714938,5044234]),(0,[3456602,0,0,5288590,0,1843715,6230039,161,194074,4945923,20523,2825734]),(0,[3302919,0,0,2033155,0,835242,5352491,141,7648334,17963,5012483,5044234]),(0,[0,0,335414,3611699,7645191,7460871,3803699,337974,1315350,3422755,3361315,1312790]),(0,[269314,0,20654,3739655,696866,4385910,2062891,2142794,1315350,3422742,20531,1312790]),(0,[6490170,0,0,3739655,341130,0,3405458,337974,7926794,3422742,542735,4679174]),(0,[269370,0,0,2190879,837806,4979719,3803699,161,1315350,3422759,4864551,7037475]),(0,[269319,0,20582,0,4890115,0,814615,141,6837795,687114,5012566,1312790]),(0,[269402,0,0,166939,0,0,2062891,337974,4617734,158735,20531,7870474]),(0,[4864566,0,0,1754131,0,0,1818131,337974,0,3281939,3793939,0])],
  [(0,[3456578,5582914,0,0,0,0,6528539,7530019,7926794,4561411,3793931,4679174]),(0,[1677378,4021314,0,2190879,5043743,4979743,1998879,0,6837795,4945955,5012515,7037475]),(0,[3405366,0,0,6965306,0,4979719,6965255,4897286,1315350,1412619,6156327,7037475]),(0,[0,6669314,1653802,2190855,6686886,976939,0,6365318,53770,0,681506,7644710]),(0,[0,0,1656362,514099,6063274,1976442,1302642,6365318,53770,336946,835115,7644710]),(0,[0,0,3602038,7571459,43542,2102327,6252682,6365318,65030,18070,835130,7631946]),(0,[0,6464514,0,386071,2033174,681662,1305146,6490630,53770,18070,835130,7644710]),(0,[0,1741314,3671083,578091,0,7460871,689858,6365318,0,336935,911907,4303998]),(0,[0,0,20514,7522327,1117846,5868714,338598,6365318,3405863,0,681506,6194726]),(0,[0,0,2353334,3739686,876039,1300011,2156190,6490630,0,0,681506,4303998]),(0,[0,205314,899110,7670819,6186102,0,664230,6365318,3405863,336946,835115,6194726]),(0,[0,0,0,353831,1302586,776206,664262,6490630,0,336946,835115,4303998]),(0,[0,6464566,3469962,5416506,0,0,3482170,7486499,7926794,1412619,2371083,5230602]),(0,[7106114,3366978,0,5288479,0,1677382,0,28238,7926794,5932070,6297094,5522451]),(0,[0,1741366,975998,4890131,0,5402314,3597514,6045278,0,3907146,5647891,4303998]),(0,[0,2594322,0,2190855,4890115,2812466,0,17922,130087,1870530,681506,0])],
  [(0,[0,128650,0,603659,6686886,0,2703915,337974,194054,6691954,4979767,7644710]),(0,[64650,0,0,514099,2618022,530006,0,15362,194242,336946,684554,3145771]),(0,[5082250,0,0,269327,6321814,1976442,4643374,337974,194054,668274,3406903,7644710]),(0,[1949202,0,3793986,7571459,6520354,1728570,7673902,15362,193230,18070,20523,6216739]),(0,[1690250,0,3604546,5997067,1779715,1110071,6252682,17922,1703430,1678534,835130,1298983]),(0,[0,6567050,121,450070,5874183,7460871,4928534,15458,0,3422755,2155555,0]),(0,[0,1951870,3663414,269331,0,7460883,837842,337974,3648586,577098,577234,4303998]),(0,[1895050,0,161,6901251,1117846,6250134,1741315,15458,3405863,3422742,2155542,1742375]),(0,[2270226,0,5012482,5352538,1849370,2620582,338598,17922,1895434,1870530,681506,1337394]),(0,[0,1630846,141,6058507,0,0,16395,15458,3405863,17971,376371,1742375]),(0,[192614,1005,41062,6306950,3448355,3675699,4245630,221,3495459,1420434,3020378,7203891]),(0,[256614,13505,3374182,6240270,351271,992295,694422,221,604290,7209523,2698787,0]),(0,[64614,26005,0,904747,3648586,5325386,0,1884179,565783,7209523,2698787,0]),(0,[0,1741331,0,23070,5223102,6194211,0,121,1974275,7209523,2698787,4879407]),(0,[0,25505,6674022,23206,6352919,714787,381462,221,604290,3881495,1317891,3484211]),(0,[128614,38505,0,0,6965286,3448355,709754,1884179,565783,3881495,1317891,3484302])],
  [(0,[0,1818131,0,256670,5224491,2068515,709754,121,1974275,3881495,1317891,4879383]),(0,[0,38005,2918010,6352934,740867,1998891,886330,1884171,604246,7209614,3020378,0]),(0,[0,205331,3374182,361142,740867,3469458,48278,221,604290,1661475,3020314,0]),(0,[0,6554131,6674022,6240270,90127,1998891,694486,221,23055,7209662,5711891,6556198]),(0,[0,1728531,0,256515,2062899,3675699,886330,0,1974358,7209614,3020378,73751]),(0,[5646438,16017,0,256558,3675686,1690127,0,121,1974275,1661475,3020314,4879407]),(0,[5582438,28517,0,361142,6965286,3469327,0,4956179,5353011,1661475,3020314,5109878]),(0,[0,28017,0,23070,3264523,937495,0,121,1687051,7209662,5711891,245783]),(0,[65026,0,17922,710187,7510019,3355162,7753282,0,7458819,5074006,4761090,7201306]),(0,[0,5069314,335414,0,7670819,7460902,6633082,0,0,456730,6207514,7227098]),(0,[3405826,0,0,1337890,2129994,0,789638,6607362,7636050,2384006,3020322,4703962]),(0,[3341826,0,20654,661622,194054,4385910,659118,6632994,3671174,2384006,3020322,3989726]),(0,[6682762,6566919,20582,3645666,256518,4385910,0,50221,6812211,351267,1573899,3989726]),(0,[1304082,192570,0,1818158,576702,0,659118,4879362,1974298,2384006,3020322,7871539]),(0,[0,4941314,23042,3483290,5416578,2220186,335874,6607362,7636050,456786,4761090,0]),(0,[16510,1818170,17922,0,5416578,4904166,3354278,0,6313987,456786,7357962,5742090])],
  [(0,[257162,4941402,335414,659062,7583767,3405351,0,0,0,259646,43049,3735055]),(0,[23058,4941370,18018,0,6541323,699426,2179174,50221,6812211,418330,10597,7227098]),(0,[977426,1818119,23042,1818270,7029299,364082,0,4879362,1974298,456786,4761090,4184602]),(0,[4916362,4941319,6290566,4605078,7029390,7460902,7753282,4892190,0,4247563,4761090,1351183]),(0,[705538,6566978,6556262,661622,128523,2492010,3354286,50221,1411623,5081139,3020299,4040726]),(0,[4110338,128578,337986,1754142,2106903,3602538,0,4879362,6735950,0,3793950,4040739]),(0,[0,4941366,0,4794518,5416578,5512854,0,4892190,6313987,1098755,3793950,7227914]),(0,[0,5005366,20582,0,4954127,4979758,2179174,50221,6812211,579134,48097,3420211]),(0,[0,513,6991414,3325486,6058507,3024423,5033011,0,3495466,5069858,6207491,0]),(0,[385090,5069314,5335130,262699,4617734,4065803,893562,28218,637562,5069858,6207491,0]),(0,[0,1818122,3671106,3315719,7632899,4368911,893562,4879362,1974275,5069858,6207491,0]),(0,[0,3379746,5025382,6240270,256574,2645035,0,221,348198,6578731,924691,0]),(0,[0,6112295,0,3315719,256523,3971202,0,121,1687051,6578731,924691,4684522]),(0,[0,3443722,3281922,1163307,5416538,336038,5034006,0,3568663,456786,6207522,5550234]),(0,[0,4941338,6991414,6650930,6837251,1677315,1058918,0,3495466,1661526,43049,3484211]),(0,[0,1882151,6674022,3325486,6862863,2217518,1058918,221,348198,37926,11097,3924698])],
  [(0,[0,507907,0,0,5416451,50870,544938,4879362,1974307,456786,6207522,6792306]),(0,[6231658,1818135,3671106,3507782,6965270,1677398,0,4879362,1974275,1661526,43049,4879383]),(0,[6743210,4941335,5373498,6953130,6965318,1677347,0,6632967,0,7323214,43049,4694531]),(0,[0,5154343,0,3315719,3586059,1804418,825446,121,1687051,37926,11097,4684326]),(0,[4215930,5957635,0,2943146,3264539,7355426,7756386,4956179,6812211,5635146,11097,4040230]),(0,[0,5069366,0,3315750,450063,0,0,121,1751046,5081139,2371091,7756331]),(0,[0,4941366,0,6896810,6862863,4048042,0,4956179,1411623,4324391,2371091,0]),(0,[0,10505,0,591383,578059,1894935,0,121,1687051,579083,48097,245783]),(0,[0,6605314,15362,0,696986,4240398,997398,0,3361434,4561490,1776154,6788130]),(0,[3277826,0,340546,3419290,17963,979622,1020426,5073922,4629018,4561450,3478694,3277910]),(0,[0,3341314,3076730,15474,0,3302022,7670822,392750,7909914,4561450,3478694,6788130]),(0,[65162,1779770,3471462,3419374,0,4966915,3145259,50221,3361434,1412619,3357746,6788130]),(0,[5108362,1779719,340546,3379722,2030742,0,7670822,1809922,2640423,5073943,3478694,3562507]),(0,[0,77314,335414,3325462,7645222,984619,4937910,0,0,7850030,65086,7037462]),(0,[6490762,154119,15362,661562,366642,6366263,0,0,1347627,4701202,350782,5576743]),(0,[335486,6605370,20578,3740330,696866,6605342,4937910,50221,0,7798794,3465734,3741870])],
  [(0,[6682762,6605402,335414,0,3341351,1007246,0,0,3351055,7138323,75270,3741870]),(0,[1304082,154170,20482,5005334,5096166,4240398,0,1809922,3817626,1098834,1776154,2994734]),(0,[3469826,0,18094,0,4319350,687114,2297386,392750,3999283,5911566,4917914,7037462]),(0,[257162,230919,18022,20594,4319350,3494922,0,50221,0,1119267,671770,7037462]),(0,[977426,230970,0,1818306,5702294,2106918,2297386,1809922,3817626,2762786,4917914,7352842]),(0,[344594,1792602,6627942,5656230,689203,4967070,335906,25121,2952274,3179042,3357746,7484466]),(0,[3277962,1792519,0,6566934,378914,979622,6578731,141,2952218,1098794,3478694,1573903]),(0,[0,77366,3471462,0,0,4966934,4929074,50221,1347627,3179042,894038,5576743]),(0,[4110338,1792578,340546,6566946,3797098,1979002,341550,1809922,6930471,1098794,893955,5576782]),(0,[0,3341366,18022,3740330,5043758,4966958,0,50221,3351055,6110234,3357735,3741870]),(0,[3982338,230978,6627942,5005346,761450,4966915,2297386,121,3817626,3081814,3357746,2994734]),(0,[4046338,3341378,128686,5656230,4319350,6605342,7608486,4892171,0,3179042,3020314,1032326]),(0,[0,6605366,0,6566934,5702294,4240398,2463894,1809959,3817626,1098794,3020291,5612058]),(0,[0,6464514,0,3776586,2033174,3276326,3033146,7201306,1781786,6012646,771130,4101674]),(0,[3469826,0,0,1742854,1302586,17963,3363562,7201306,201779,5682358,5073923,7352839]),(0,[0,205366,0,386086,6647978,1779758,0,6492179,5076535,3179042,3357774,7357463])],
  [(0,[4110338,1830978,0,1728523,1202342,2106887,0,5099530,2104854,140418,822275,7357463]),(0,[0,6464566,5563054,6837299,0,0,0,2827822,1347627,7710222,2435083,2455075]),(0,[0,6669366,0,2190886,230934,1792622,0,6492179,3415246,3740706,3357735,4633095]),(0,[3918338,4928578,4684458,7522327,3341346,18090,0,2827822,6499846,3740914,5711891,5612035]),(0,[387698,20999,6620262,20646,4945955,1792602,5999142,221,3495446,5932070,3357746,1305270]),(0,[0,3719258,0,20510,2348594,1792602,4748330,121,0,3907146,3357746,4101674]),(0,[2216998,4966954,3374182,5973622,3490855,6605342,4069002,221,0,6256171,3465734,0]),(0,[977459,5018126,3374182,6566950,6644890,7571502,3602439,141,3495474,0,282646,4748378]),(0,[128614,51013,1420319,2711591,4766254,4945955,1673751,449574,5069934,0,6708390,6964906]),(0,[0,46638,3371622,6650930,4766254,1779758,0,221,0,5944883,671770,6964906]),(0,[977439,340006,0,256515,1297542,2003971,1673751,141,3495474,4927610,6708390,7909891]),(0,[1661474,6643830,0,256558,4643335,2119179,0,121,3817622,5621795,671770,7352839]),(0,[0,4974595,6620262,0,336042,4966982,4932146,221,907810,3179042,894038,4131878]),(0,[4209203,205430,0,6566963,2068654,2104438,3602470,141,882202,1098794,3602038,3781643]),(0,[0,1171479,3371622,5973622,3264547,4966943,0,221,23055,3740706,3357735,3142282]),(0,[3562034,1736282,0,192535,3490866,1792602,1673818,0,3495474,4553751,3357746,4748378])],
  [(0,[5518438,61005,0,6566963,7817902,0,6351510,1809959,6930471,1098794,3076631,2455075]),(0,[1344514,3982914,0,5973622,6528535,5997059,0,4956179,3351055,3740706,1394694,4307622]),(0,[1344514,2421314,0,192535,4643335,4966935,0,4828166,3817626,4553751,3020314,4101722]),(0,[5710438,61005,0,6566950,6528550,0,0,1809959,5340222,3276450,5711891,5612035]),(0,[6490214,51005,17954,837667,6063274,0,978998,1035807,28163,1886966,707126,1857059]),(0,[0,218131,714822,5288590,0,3494962,978998,6632963,28163,4945923,783926,3562507]),(0,[0,3354131,18074,837667,0,664583,0,6632963,1347642,157235,3025,7352842]),(0,[0,6528531,6708454,669223,6682158,0,0,1035822,1411623,336002,707126,7871510]),(0,[6718586,1008174,0,1871406,5043758,0,3097090,392750,7648334,955002,835138,0]),(0,[3882566,5048343,3604546,4877347,5043782,0,3097090,1809922,0,1784343,835138,36887]),(0,[6694022,6605354,5012482,6291463,158782,0,956026,5073922,7635994,955962,4990467,0]),(0,[4241030,3379754,0,7534602,2106918,0,1747479,337974,2952218,0,6715050,7209499]),(0,[7780934,7891459,5012482,5005382,4890115,0,5101126,1809922,5340222,5106691,4990467,7871558]),(0,[4367510,2370071,0,6566934,5217326,0,5711926,7530019,2952218,1098794,0,3932687]),(0,[4685314,4021314,0,2824298,5923331,5984810,5251174,4892171,6812211,6110234,48097,1032326]),(0,[3944038,11005,0,5005350,5043750,0,2463846,1809959,5340222,5081126,23597,7871526])],
  [(0,[6744742,4928535,0,7229475,1302586,6812706,0,1308166,3024418,1272954,48097,4101722]),(0,[4215974,3256358,0,256547,5230246,0,1821187,337974,882202,0,3602042,6892058]),(0,[2596403,2485290,1748578,7208499,0,5929994,0,141,0,4311594,1831434,389651]),(0,[0,7821331,6737974,3290159,0,1869359,7378998,3663414,5276254,1682014,783926,36883]),(0,[7844598,7504118,6865974,3290358,7311606,917046,7378998,3663414,7632438,1810678,3855926,1822966])]]
private def witsH4C_10 : List Nat := [
  864269,1728256,3315470,7739,1657895,1747546,134658,3270672,1645143,331565,331556,2509125,3251510,845061,934739,2541104,
  102730,2438698,832342,1185055,2049048,2010658,3559451,3597856,1178652,2534673,96257,2502659,832271,96293,883505,2521941,
  3245126,3277140,941071,2477059,70657,3353926,2464341,909105,70693,3302740,3347468,1664260,3289894,115547,1728324,1683544,
  1721900,3238668,870745,2502699,2477099,896345,134729,1709144,1651524,89947,3315494,1664300,3668249,417054,2829859,2765853,
  2049050,391454,3623457,3559449,3597857,2874653,1184799,416793,7781,1349012,404000,2042397,7777,331570,331557,328848,
  941210,403994,1677167,9348,9916,3315562,9908,20585,331571,650620,328842,9842,3318216,3591202,169118,3347608,
  169112,2528429,134777,10395,3270763,10407,2509252,1721964,344420,650123,1024449,331562,1024448,1024451,328849,1349011,
  1024450,845182,660900,58013,3475662,10399,651115,184732,341401,9351,3475663,660904,9910,3318217,1024275,256274,
  1024276,256277,1024279,1024278]
private def witsH4C_11 : List Nat := [
  1638661,915472,1670670,3341058,32339,1734742,3341098,2489930,1638704,3232258,1696270,889872,2515530,3232298,1657942,141139,
  1747504,857856,2509069,2547543,153910,864325,857892,168749,934656,2451495,845146,953946,2528295,171835,934692,921925,
  45110,2438743,171821,353051,1185056,2829855,1255448,2049052,1242656,3623458,461851,3597858,1178648,3353871,1683459,3277057,
  45073,96340,1734726,1670741,1702705,3277093,1728268,870660,921857,2515500,2464294,909147,141124,889944,857868,3296259,
  1645129,77145,3296299,1683499,1721945,2451471,870700,2502744,3238724,3264347,109094,2483540,921893,89905,3315541,832326,
  353053,417057,2804257,1255453,2049049,1242654,3623459,3559450,3597854,1178649,2048792,3674401,3674395,7720,7740,337967,
  25018,1638766,1178398,365603,7775,337976,337963,1683578,2716034,2771995,3322018,10893,649599,175229,3277176,488629,
  1976465,45169,947569,2716049,7726,20578,175307,652661,337978,25041,10894,25021,649593,2716032,3552796,2048798,
  337996,328853,1963718,2772001,870779,1696409,909230,3264430,83609,1677218,921976,338045,171391,489101,7743,337998,
  2629069,652653,171392,489096,328844,1963719,678352,1178392,175180,2703302,491669,171871,1976450,338042,175147,175160,
  344392,344389,181573,181576,1018005,1888406,491671,1888405,171816,2541166,660922,175151,171836,488557,752077,175182,
  171839,1416656,2703303,10888,491660,649600,488565,338123,184674,171822,1976448,171385,489102,660925,660945,175162,
  1888262,1017864,1888265,1888267,1888264,1017862,1888266,1888263,1017863,1017866,77060,2445068,889859,3232329,3283545,889899,
  38671,2483457,902694,77100,3296344,857924,2470747,1632273,2483493,921940,147526,877141,2496305,1185059,1972253,2010657,
  461849,2036254,1178650,2004002,3597593,2784800,3354029,928377,649630,141208,649624,2035993,3629597,96452,3309164,331163,
  1683563,331175,3597599,2038164,3281300,648037,167824,1734810,648033,492594,492581,3437250,329355,3437248,167825,3437249,
  3437251,3281299,505444,492586,442402,2784794,2547613,3232413,344484,3334782,501156,1191197,870764,1690052,649639,121963,
  649627,170676,489066,170684,171396,2496367,501193,170678,2624463,501148,344488,171399,489067,24985,649631,2624462,
  1223200,1645177,38829,331160,858008,331166,902762,489140,89967,489860,489148,344521,170603,489863,501160,344476,
  1062863,489142,1062862,331167,181657,2451610,12432,647973,647986,492641,1875650,2038163,1875651,1875649,12433,1875648,
  10891,647978,660836,1385928,170610,489852,167818,12426,171388,489074,647987,660841,492595,1875478,3437079,3437078,
  3437077,3437074,3437076,1875476,1875474,1875477,3437075,14139,337965,2554160,2451801,2464582,147800,858150,2554149,14183,
  337975,1076341,1844394,331177,2716024,2451802,1696581,147798,858154,2554166,2451803,2464580,147797,858155,2554161,14141,
  337995,490909,501158,3393159,3393193,3495543,3393202,858248,2464585,147796,2554156,2625192,170686,490915,2625200,338053,
  171393,489070,263595,263542,2554249,14159,2624336,3393087,2625085,2624337,2624338,2451799,2464586,147795,858148,2554151,
  3348626,1901996,175172,175175,12475,1018791,1018799,491667,331168,250803,170611,175203,1976451,169615,489145,2669956,
  3277496,175142,1017923,1017917,1017918,2669884,1017920,1017915,1017921,1017922,1017916,1017919,2612358,12400,308401,647988,
  499040,175145,308286,307549,307548,250690,308304,307550,263506,263488,263517,205891]
private def witsH4C_12 : List Nat := [
  141056,3289870,109070,1651456,128346,1734695,12091,3245095,1638746,2547458,2477072,70669,838710,3232343,12077,141092,
  3302725,2432261,3296272,2547498,77130,2432304,857939,941142,57858,2451542,3347539,953904,896330,57898,2483525,1651492,
  328493,1753943,3328310,3668251,1185058,2804256,1255452,1972248,391455,3623456,461848,2036258,1178651,3565595,3565601,1971992,
  20666,334895,12092,12072,1747566,2848801,1971998,169087,334973,169080,1702818,491405,3661596,3322030,883630,1670809,
  896379,109209,331925,334924,2069446,331916,169088,2684365,782800,334926,2069447,12095,491400,648301,2848795,1159203,
  838769,153969,2050193,491701,2610321,1255198,178301,650623,9869,3264418,3302776,1709178,334891,334904,12127,2610306,
  20669,20689,178379,2610304,334906,24930,650617,12078,9870,648309,1255192,178223,665274,2432366,168744,168764,
  178219,3270778,2050178,168799,178232,665277,169081,181602,178234,2050176,335051,665297,491637,491406,168750,488597,
  2597574,178252,488588,2597575,178254,1342928,727501,650624,491629,9864,168767,1094807,1094805,184645,341317,1811605,
  341320,1094806,184648,1811466,1094667,1094666,1094664,1094663,1094662,1811462,1811463,1811464,1094665,3610400,2835997,391199,
  3354010,328545,12082,12069,648336,429594,1984797,3289962,10940,10372,1702767,10932,429600,650164,883567,649604,
  650172,109162,331920,328485,328498,12129,832410,331914,10364,650098,3293640,328499,24937,10866,12083,649596,
  648330,2797602,391193,2547577,9374,1728408,9368,941229,1242393,2515564,171419,2477163,171431,3302852,715156,12133,
  1404308,230849,230851,715155,230850,24932,489099,12074,230848,648337,3616802,1645213,665252,2432382,181668,134813,
  2483652,9383,3296363,9371,1664364,665256,10375,650091,3293641,344473,9375,10934,3450062,3293647,181660,2451629,
  171416,3238808,171422,57977,665244,269263,650166,752073,269262,171423,10859,660889,649607,181672,331921,1082048,
  651147,1082050,328490,1404307,341348,1082051,1082049,1081876,1081874,1081878,1081877,230679,230678,230675,230677,230674,
  230676,3354199,1651751,337956,3245395,109386,3354196,1651756,1728556,3245396,109385,3354195,1651748,1728551,3245399,83786,
  7732,338016,3405958,652656,337961,334944,3406001,12084,3514801,648304,3354203,1651761,1728555,3245397,109380,3354201,
  1651749,1728550,3245400,109382,338019,650099,1863603,337958,922296,10937,1025156,1349007,2716035,3354198,1651754,1728566,
  3245402,109381,270000,169123,650174,269992,1651849,2650742,10862,2650795,649601,269957,331923,10400,1108396,652731,
  334916,1812391,334919,1812399,2716050,3405150,3405904,3405148,1863490,3405149,3405886,1108291,2650717,2650688,2650706,3354202,
  1651766,1728554,3245398,83781,3354200,1651750,1728549,3245401,83782,337991,337988,999596,2610322,9376,1889199,328851,
  1889191,648379,3354197,1651755,1728561,3245403,83780,2676395,2676342,651198,178309,1728649,171427,650625,244400,9838,
  244392,1082756,864696,651123,2610307,334886,489103,334947,9913,1838003,999491,1837890,2676306,3514704,2676288,3514686,
  3513950,2676317,3513949,3513948,178221,1651760,1728560,175149,178235,665254,169117,175179,178237,1728648,295602,295593,
  491639,295559,3431594,10409,178279,178231,1976440,9385,3431541,3457194,3457141,175159,1888315,1888320,1888318,1025084,
  1888317,1888323,1888319,1888316,1888322,1888321,488567,218802,178251,1651848,171421,218759,660902,218793,175165,243538,
  269136,218687,243536,244285,269135,269138,269137,269885,295487,1811519,1082684,1811521,1811520,1811522,1811523,1811515,
  1811516,1811517,1811518]
private def witsH4C_13 : List Nat := [
  1171996,2055201,77179,2522009,2470830,2765592,2765598,494668,1435590,172181,1952803,1416322,328543,18488,18475,889978,
  2605206,24904,501061,2605205,2605207,359195,652348,652328,953966,181690,494639,2483576,115618,170637,489855,494717,
  652351,170632,489856,8045,1385933,494670,3348944,1435591,172172,8117,3244177,3328369,331893,170638,489849,1416320,
  328494,341346,494795,18490,505553,505533,2605065,2605063,301062,2605064,2605067,301066,3290181,1735002,3238966,141354,
  832598,3290182,1735000,3238950,141349,832601,902986,1734999,3238951,141348,832595,678034,301999,301991,167867,18503,
  18500,2618796,649632,648339,3290180,1734997,3238955,141361,832603,902985,1734996,3238956,141356,832596,658821,10369,
  650094,3450792,3469995,3469942,10942,141449,331171,3450800,3290186,1734995,654372,141351,832599,678019,329359,650169,
  1044403,1876356,71096,10867,654374,654435,331888,993201,1895601,167792,328500,18528,993158,654377,654432,492596,
  3469906,3469888,1895486,3469917,1894749,1894748,2618691,1044290,1895504,1894750,494651,658733,3238960,141360,494637,902980,
  1735003,3238961,141355,832597,658749,2708393,2708359,344486,9373,494667,141448,2708402,172151,902982,1735001,3238949,
  141350,832600,658743,2637941,282741,494647,2637994,171433,494695,782456,649641,282794,2657203,170681,651151,1416323,
  18531,489075,18470,1715896,231556,301118,301117,301123,301116,301122,301121,301115,301120,231484,301119,902981,
  1734998,3238954,141366,832602,1805959,1805993,494653,8055,1806002,658763,3239048,331165,181670,1063592,170606,489857,
  494725,1063600,9379,489150,3239049,1825142,1825195,1805887,3450685,1062735,1062737,1063485,2708287,3449938,1062736,3449936,
  1062738,331963,3399591,3399599,1416338,12435,171424,3489196,654404,654407,3398721,3398722,3398723,3398716,3398717,3398718,
  3398719,1876284,3398720,3398715,992348,992349,993086,1825117,1825088,1825106,992350,993104,2657090,3489091,864525,1728512,
  3302926,141314,3277328,858117,32515,96524,2483724,934915,1651713,70927,3302929,3238916,1715727,2554113,1025043,257031,
  1844246,2682632,1844235,2682644,3347712,864526,2509326,2445312,1728514,70928,3302925,3238917,1715728,858114,32516,96527,
  2509324,2445313,1728513,70924,1690127,141315,3277329,858115,1889030,999447,2605830,1818645,2605842,2708234,3393034,1889042,
  1101845,1101833,864529,1651715,1690124,3238913,3277327,858116,1869846,1082631,2625044,3476232,1869835,3476244,231443,2625032,
  231431,1050646,3347714,864528,2509325,934912,1728517,922128,1690126,3238914,1715726,858112,1805834,3508242,3508230,2689045,
  1901847,1018630,2689033,199445,1018642,295434,1063444,2644231,3431446,2669831,1063432,2669843,1037844,3457035,1037832,3457046,
  2612233,1095442,1914634,308245,1793047,3399430]
private def witsH4D : List Nat := [
  26996,654546,190836,26928,3335806,2708686,26933,27010,342730,3335822,499146,1343873,651394,9008,178090,14245,
  21864,178081,648013,499048,499001,677774,2603655,167745,664948,2603649,190777,648017,499021,26937,3335809,501108,
  26945,3335815,1409934,335181,11857,14241,343144,178085,14250,330288,330114,335161,335208,11853,664010,190850,
  190773,1976526,2603646,190768,2076033,335306,2603662,14196,14263,2063310,648564,14271,31146,31141,24641,24629,
  648658,183457,490878,648631,12471,169598,662177,2076039,662220,1343879,178036,667301,667306,178111,12404,1331150,
  178103,660789,660801,20528,657538,678286,20537,27041,650698,27063,170913,661157,7753,739713,3293636,26982,
  342711,655669,2684357,491321,3250373,3348676,169130,708750,737748,677829,343250,751758,776133,170922,3250372,677767,
  664962,708734,180650,341374,655664,2075777,491368,776142,26957,26984,27082,350930,331573,27084,31178,328757,
  31080,31053,3348677,489529,657461,3305924,2641349,343223,727425,31078,11849,2702291,663885,728005,2075844,3318151,
  3318222,657481,9893,728004,665253,169121,650186,776590,31159,31137,655746,24633,24624,739012,10405,3275214,
  739013,655689,3275143,1977540,662093,9427,677838,489576,657456,184746,1977473,345470,655742,660866,776071]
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
      if detNat a b c d != 0 && tid < 62 then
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
      if detNat a b c d != 0 && tid < 14 then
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
private def checkOrb (G : Grid5) (tag : Nat) (ws : List Nat) : Bool :=
  gridPop G == 13 &&
  match checkOrbP1000s G halfShifts2 ws with
  | none => false
  | some ps =>
    if tag % 4 == 0 then sumHarmW ps <= 57275510
    else if tag % 4 == 1 then false
    else if tag % 4 == 2 then false
    else false
private def checkOrbBlock (k : Nat) : Bool :=
  let gs := orbGrids.getD k []
  let wss := orbWits.getD k []
  gs.length == wss.length && (gs.zip wss).all fun (m, (tag, ws)) => checkOrb (gridOfMask m) tag ws
private theorem l1Grids_match :
    (List.range 62).all (fun i => gridOfMask (l1Grids.getD i (0, 0)).1 == gridOfPts (l1Pts.getD i [])) = true := by decide
private theorem l2Grids_match :
    (List.range 14).all (fun i => gridOfMask (l2Grids.getD i (0, 0)).1 == gridOfPts (l2Pts.getD i [])) = true := by decide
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
private theorem ok_orbs_13 : checkOrbBlock 13 = true := by decide
private def noPar4Of5 (c : Counts5) : Bool :=
  let has5 := (c.1 == 5) || (c.2.1 == 5) || (c.2.2.1 == 5) || (c.2.2.2.1 == 5) || (c.2.2.2.2 == 5)
  !has5 || (cntEq5 5 c <= 1 && cntEq5 4 c == 0)
private def gridParLe3Of5 (G : Grid5) : Bool :=
  noPar4Of5 (dirCounts G 0) && noPar4Of5 (dirCounts G 1) && noPar4Of5 (dirCounts G 2) &&
  noPar4Of5 (dirCounts G 3) && noPar4Of5 (dirCounts G 4) && noPar4Of5 (dirCounts G 5)
private def stepGridH (G : Grid5) (ws : List Nat) : Option (List Nat) :=
  if gridNoTwoEmpty G && gridFullDiff G && gridParLe3Of5 G then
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
      if detNat a b c d != 0 && oid < 213 && gridAffSubset a b c d tx ty G (getOrbGrid oid) then
        some rest
      else none
  else some ws
private def checkH4CRange (aLo aLen : Nat) (ws : List Nat) : Bool :=
  (runRange (fun a =>
    let G1 := gridSet baseFull3 a
    runRange (fun b =>
      let G2 := gridSet G1 b
      runRange (fun c =>
        let G3 := gridSet G2 c
        runRange (fun d =>
          let G4 := gridSet G3 d
          runRange (fun e =>
            let G := gridSet G4 e
            if gridLe G (gridRef2 G) then stepGridH G else some)
            (d + 1) (24 - d)) (c + 1) (24 - c)) (b + 1) (24 - b)) (a + 1) (24 - a)) aLo aLen ws).isSome
private def checkH4D (ws : List Nat) : Bool :=
  (runList (fun r2 =>
    runList (fun r3 =>
      runList (fun r4 => stepGridH (rowFull, row01, r2, r3, r4)) pairs5Rows) pairs5Rows)
    pairs0Rows ws).isSome
private theorem ok_H4C_10 : checkH4CRange 10 1 witsH4C_10 = true := by decide
private theorem ok_H4C_11 : checkH4CRange 11 1 witsH4C_11 = true := by decide
private theorem ok_H4C_12 : checkH4CRange 12 1 witsH4C_12 = true := by decide
private theorem ok_H4C_13 : checkH4CRange 13 12 witsH4C_13 = true := by decide
private theorem ok_H4D : checkH4D witsH4D = true := by decide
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
private def sortedPtsOfSet (E : Finset F2) : List Nat :=
  (List.range 25).filter fun p => decide (f2OfNat p ∈ E)
private lemma mem_sortedPtsOfSet (E : Finset F2) (p : Nat) :
    p ∈ sortedPtsOfSet E ↔ p < 25 ∧ f2OfNat p ∈ E := by
  unfold sortedPtsOfSet
  simp [List.mem_filter, List.mem_range]
private lemma sortedPtsOfSet_nodup (E : Finset F2) : (sortedPtsOfSet E).Nodup :=
  List.Nodup.filter _ List.nodup_range
private lemma sortedPtsOfSet_pairwise_lt (E : Finset F2) :
    (sortedPtsOfSet E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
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
private lemma ordering_then_swap : ∀ a b : Ordering, (a.then b).swap = a.swap.then b.swap := by decide
private lemma compare_bool_swap : ∀ a b : Bool, compare b a = (compare a b).swap := by decide
private lemma ordering_ne_gt_or_swap : ∀ o : Ordering, (o != Ordering.gt) = true ∨ (o.swap != Ordering.gt) = true := by decide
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
private lemma l1_bound_of_idx (tid : Nat) (htid : tid < 62)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l1Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l1Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l1Grids.getD tid (0, 0)).1 = gridOfPts (l1Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l1Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l1_bound_core _ aP0 6 125 64 8 7 4 48 aH0 aG0 hgrid (by decide) (fun j hj => match j with | 0 => ok1_0_0 | 1 => ok1_0_7 | 2 => ok1_0_14 | 3 => ok1_0_21 | _ + 4 => by omega) g hg
  | 1 => exact l1_bound_1 _ aP1 177 1000 16 8 10 177 aH1 aG1 hgrid (by decide) ok1_1_0 g hg
  | 2 => exact l1_bound_1 _ aP2 22 125 16 16 15 176 aH2 aG2 hgrid (by decide) ok1_2_0 g hg
  | 3 => exact l1_bound_core _ aP3 9 100 32 16 7 4 90 aH3 aG3 hgrid (by decide) (fun j hj => match j with | 0 => ok1_3_0 | 1 => ok1_3_7 | 2 => ok1_3_14 | 3 => ok1_3_21 | _ + 4 => by omega) g hg
  | 4 => exact l1_bound_core _ aP4 17 125 64 8 7 4 136 aH4 aG4 hgrid (by decide) (fun j hj => match j with | 0 => ok1_4_0 | 1 => ok1_4_7 | 2 => ok1_4_14 | 3 => ok1_4_21 | _ + 4 => by omega) g hg
  | 5 => exact l1_bound_1 _ aP5 141 1000 16 8 21 141 aH5 aG5 hgrid (by decide) ok1_5_0 g hg
  | 6 => exact l1_bound_1 _ aP6 22 125 16 16 15 176 aH6 aG6 hgrid (by decide) ok1_6_0 g hg
  | 7 => exact l1_bound_1 _ aP7 69 500 16 16 21 138 aH7 aG7 hgrid (by decide) ok1_7_0 g hg
  | 8 => exact l1_bound_1 _ aP8 131 1000 16 8 21 131 aH8 aG8 hgrid (by decide) ok1_8_0 g hg
  | 9 => exact l1_bound_1 _ aP9 171 1000 64 8 21 171 aH9 aG9 hgrid (by decide) ok1_9_0 g hg
  | 10 => exact l1_bound_core _ aP10 117 1000 16 8 7 4 117 aH10 aG10 hgrid (by decide) (fun j hj => match j with | 0 => ok1_10_0 | 1 => ok1_10_7 | 2 => ok1_10_14 | 3 => ok1_10_21 | _ + 4 => by omega) g hg
  | 11 => exact l1_bound_1 _ aP11 161 1000 16 8 21 161 aH11 aG11 hgrid (by decide) ok1_11_0 g hg
  | 12 => exact l1_bound_1 _ aP12 87 500 16 16 21 174 aH12 aG12 hgrid (by decide) ok1_12_0 g hg
  | 13 => exact l1_bound_core _ aP13 9 200 32 8 7 4 45 aH13 aG13 hgrid (by decide) (fun j hj => match j with | 0 => ok1_13_0 | 1 => ok1_13_7 | 2 => ok1_13_14 | 3 => ok1_13_21 | _ + 4 => by omega) g hg
  | 14 => exact l1_bound_core _ aP14 17 200 32 8 7 4 85 aH14 aG14 hgrid (by decide) (fun j hj => match j with | 0 => ok1_14_0 | 1 => ok1_14_7 | 2 => ok1_14_14 | 3 => ok1_14_21 | _ + 4 => by omega) g hg
  | 15 => exact l1_bound_1 _ aP15 31 125 16 8 10 248 aH15 aG15 hgrid (by decide) ok1_15_0 g hg
  | 16 => exact l1_bound_core _ aP16 21 500 16 8 6 6 42 aH16 aG16 hgrid (by decide) (fun j hj => match j with | 0 => ok1_16_0 | 1 => ok1_16_6 | 2 => ok1_16_12 | 3 => ok1_16_18 | 4 => ok1_16_24 | 5 => ok1_16_30 | _ + 6 => by omega) g hg
  | 17 => exact l1_bound_core _ aP17 57 1000 16 8 7 4 57 aH17 aG17 hgrid (by decide) (fun j hj => match j with | 0 => ok1_17_0 | 1 => ok1_17_7 | 2 => ok1_17_14 | 3 => ok1_17_21 | _ + 4 => by omega) g hg
  | 18 => exact l1_bound_1 _ aP18 22 125 32 16 15 176 aH18 aG18 hgrid (by decide) ok1_18_0 g hg
  | 19 => exact l1_bound_1 _ aP19 31 125 16 8 10 248 aH19 aG19 hgrid (by decide) ok1_19_0 g hg
  | 20 => exact l1_bound_1 _ aP20 22 125 16 8 21 176 aH20 aG20 hgrid (by decide) ok1_20_0 g hg
  | 21 => exact l1_bound_1 _ aP21 31 125 16 8 15 248 aH21 aG21 hgrid (by decide) ok1_21_0 g hg
  | 22 => exact l1_bound_core _ aP22 59 500 32 8 7 4 118 aH22 aG22 hgrid (by decide) (fun j hj => match j with | 0 => ok1_22_0 | 1 => ok1_22_7 | 2 => ok1_22_14 | 3 => ok1_22_21 | _ + 4 => by omega) g hg
  | 23 => exact l1_bound_1 _ aP23 31 125 16 8 10 248 aH23 aG23 hgrid (by decide) ok1_23_0 g hg
  | 24 => exact l1_bound_core _ aP24 9 250 32 8 6 6 36 aH24 aG24 hgrid (by decide) (fun j hj => match j with | 0 => ok1_24_0 | 1 => ok1_24_6 | 2 => ok1_24_12 | 3 => ok1_24_18 | 4 => ok1_24_24 | 5 => ok1_24_30 | _ + 6 => by omega) g hg
  | 25 => exact l1_bound_core _ aP25 1 25 128 8 6 6 40 aH25 aG25 hgrid (by decide) (fun j hj => match j with | 0 => ok1_25_0 | 1 => ok1_25_6 | 2 => ok1_25_12 | 3 => ok1_25_18 | 4 => ok1_25_24 | 5 => ok1_25_30 | _ + 6 => by omega) g hg
  | 26 => exact l1_bound_core _ aP26 13 125 32 16 7 4 104 aH26 aG26 hgrid (by decide) (fun j hj => match j with | 0 => ok1_26_0 | 1 => ok1_26_7 | 2 => ok1_26_14 | 3 => ok1_26_21 | _ + 4 => by omega) g hg
  | 27 => exact l1_bound_1 _ aP27 173 1000 16 8 21 173 aH27 aG27 hgrid (by decide) ok1_27_0 g hg
  | 28 => exact l1_bound_1 _ aP28 87 500 16 16 21 174 aH28 aG28 hgrid (by decide) ok1_28_0 g hg
  | 29 => exact l1_bound_core _ aP29 17 200 16 8 7 4 85 aH29 aG29 hgrid (by decide) (fun j hj => match j with | 0 => ok1_29_0 | 1 => ok1_29_7 | 2 => ok1_29_14 | 3 => ok1_29_21 | _ + 4 => by omega) g hg
  | 30 => exact l1_bound_core _ aP30 89 1000 16 8 7 4 89 aH30 aG30 hgrid (by decide) (fun j hj => match j with | 0 => ok1_30_0 | 1 => ok1_30_7 | 2 => ok1_30_14 | 3 => ok1_30_21 | _ + 4 => by omega) g hg
  | 31 => exact l1_bound_core _ aP31 73 500 32 8 7 4 146 aH31 aG31 hgrid (by decide) (fun j hj => match j with | 0 => ok1_31_0 | 1 => ok1_31_7 | 2 => ok1_31_14 | 3 => ok1_31_21 | _ + 4 => by omega) g hg
  | 32 => exact l1_bound_1 _ aP32 73 500 16 16 21 146 aH32 aG32 hgrid (by decide) ok1_32_0 g hg
  | 33 => exact l1_bound_1 _ aP33 33 250 16 64 21 132 aH33 aG33 hgrid (by decide) ok1_33_0 g hg
  | 34 => exact l1_bound_core _ aP34 73 500 32 8 7 4 146 aH34 aG34 hgrid (by decide) (fun j hj => match j with | 0 => ok1_34_0 | 1 => ok1_34_7 | 2 => ok1_34_14 | 3 => ok1_34_21 | _ + 4 => by omega) g hg
  | 35 => exact l1_bound_core _ aP35 59 1000 16 16 7 4 59 aH35 aG35 hgrid (by decide) (fun j hj => match j with | 0 => ok1_35_0 | 1 => ok1_35_7 | 2 => ok1_35_14 | 3 => ok1_35_21 | _ + 4 => by omega) g hg
  | 36 => exact l1_bound_1 _ aP36 61 1000 16 8 21 61 aH36 aG36 hgrid (by decide) ok1_36_0 g hg
  | 37 => exact l1_bound_core _ aP37 31 250 16 64 7 4 124 aH37 aG37 hgrid (by decide) (fun j hj => match j with | 0 => ok1_37_0 | 1 => ok1_37_7 | 2 => ok1_37_14 | 3 => ok1_37_21 | _ + 4 => by omega) g hg
  | 38 => exact l1_bound_1 _ aP38 7 40 16 32 21 175 aH38 aG38 hgrid (by decide) ok1_38_0 g hg
  | 39 => exact l1_bound_core _ aP39 61 1000 16 8 7 4 61 aH39 aG39 hgrid (by decide) (fun j hj => match j with | 0 => ok1_39_0 | 1 => ok1_39_7 | 2 => ok1_39_14 | 3 => ok1_39_21 | _ + 4 => by omega) g hg
  | 40 => exact l1_bound_core _ aP40 29 500 16 16 7 4 58 aH40 aG40 hgrid (by decide) (fun j hj => match j with | 0 => ok1_40_0 | 1 => ok1_40_7 | 2 => ok1_40_14 | 3 => ok1_40_21 | _ + 4 => by omega) g hg
  | 41 => exact l1_bound_core _ aP41 19 250 16 8 7 4 76 aH41 aG41 hgrid (by decide) (fun j hj => match j with | 0 => ok1_41_0 | 1 => ok1_41_7 | 2 => ok1_41_14 | 3 => ok1_41_21 | _ + 4 => by omega) g hg
  | 42 => exact l1_bound_core _ aP42 59 1000 32 8 7 4 59 aH42 aG42 hgrid (by decide) (fun j hj => match j with | 0 => ok1_42_0 | 1 => ok1_42_7 | 2 => ok1_42_14 | 3 => ok1_42_21 | _ + 4 => by omega) g hg
  | 43 => exact l1_bound_core _ aP43 41 500 16 8 7 4 82 aH43 aG43 hgrid (by decide) (fun j hj => match j with | 0 => ok1_43_0 | 1 => ok1_43_7 | 2 => ok1_43_14 | 3 => ok1_43_21 | _ + 4 => by omega) g hg
  | 44 => exact l1_bound_core _ aP44 51 1000 16 8 7 4 51 aH44 aG44 hgrid (by decide) (fun j hj => match j with | 0 => ok1_44_0 | 1 => ok1_44_7 | 2 => ok1_44_14 | 3 => ok1_44_21 | _ + 4 => by omega) g hg
  | 45 => exact l1_bound_core _ aP45 31 500 16 32 7 4 62 aH45 aG45 hgrid (by decide) (fun j hj => match j with | 0 => ok1_45_0 | 1 => ok1_45_7 | 2 => ok1_45_14 | 3 => ok1_45_21 | _ + 4 => by omega) g hg
  | 46 => exact l1_bound_core _ aP46 23 500 16 32 6 6 46 aH46 aG46 hgrid (by decide) (fun j hj => match j with | 0 => ok1_46_0 | 1 => ok1_46_6 | 2 => ok1_46_12 | 3 => ok1_46_18 | 4 => ok1_46_24 | 5 => ok1_46_30 | _ + 6 => by omega) g hg
  | 47 => exact l1_bound_1 _ aP47 61 1000 16 8 21 61 aH47 aG47 hgrid (by decide) ok1_47_0 g hg
  | 48 => exact l1_bound_1 _ aP48 61 1000 16 8 21 61 aH48 aG48 hgrid (by decide) ok1_48_0 g hg
  | 49 => exact l1_bound_core _ aP49 3 50 64 8 7 4 60 aH49 aG49 hgrid (by decide) (fun j hj => match j with | 0 => ok1_49_0 | 1 => ok1_49_7 | 2 => ok1_49_14 | 3 => ok1_49_21 | _ + 4 => by omega) g hg
  | 50 => exact l1_bound_core _ aP50 51 1000 16 8 6 6 51 aH50 aG50 hgrid (by decide) (fun j hj => match j with | 0 => ok1_50_0 | 1 => ok1_50_6 | 2 => ok1_50_12 | 3 => ok1_50_18 | 4 => ok1_50_24 | 5 => ok1_50_30 | _ + 6 => by omega) g hg
  | 51 => exact l1_bound_1 _ aP51 61 1000 16 8 15 61 aH51 aG51 hgrid (by decide) ok1_51_0 g hg
  | 52 => exact l1_bound_1 _ aP52 59 1000 16 16 21 59 aH52 aG52 hgrid (by decide) ok1_52_0 g hg
  | 53 => exact l1_bound_core _ aP53 57 1000 16 8 6 6 57 aH53 aG53 hgrid (by decide) (fun j hj => match j with | 0 => ok1_53_0 | 1 => ok1_53_6 | 2 => ok1_53_12 | 3 => ok1_53_18 | 4 => ok1_53_24 | 5 => ok1_53_30 | _ + 6 => by omega) g hg
  | 54 => exact l1_bound_1 _ aP54 4 25 64 8 21 160 aH54 aG54 hgrid (by decide) ok1_54_0 g hg
  | 55 => exact l1_bound_core _ aP55 21 500 16 8 7 4 42 aH55 aG55 hgrid (by decide) (fun j hj => match j with | 0 => ok1_55_0 | 1 => ok1_55_7 | 2 => ok1_55_14 | 3 => ok1_55_21 | _ + 4 => by omega) g hg
  | 56 => exact l1_bound_core _ aP56 1 20 64 128 6 6 50 aH56 aG56 hgrid (by decide) (fun j hj => match j with | 0 => ok1_56_0 | 1 => ok1_56_6 | 2 => ok1_56_12 | 3 => ok1_56_18 | 4 => ok1_56_24 | 5 => ok1_56_30 | _ + 6 => by omega) g hg
  | 57 => exact l1_bound_core _ aP57 3 50 32 32 7 4 60 aH57 aG57 hgrid (by decide) (fun j hj => match j with | 0 => ok1_57_0 | 1 => ok1_57_7 | 2 => ok1_57_14 | 3 => ok1_57_21 | _ + 4 => by omega) g hg
  | 58 => exact l1_bound_core _ aP58 59 1000 16 8 7 4 59 aH58 aG58 hgrid (by decide) (fun j hj => match j with | 0 => ok1_58_0 | 1 => ok1_58_7 | 2 => ok1_58_14 | 3 => ok1_58_21 | _ + 4 => by omega) g hg
  | 59 => exact l1_bound_core _ aP59 61 1000 32 8 7 4 61 aH59 aG59 hgrid (by decide) (fun j hj => match j with | 0 => ok1_59_0 | 1 => ok1_59_7 | 2 => ok1_59_14 | 3 => ok1_59_21 | _ + 4 => by omega) g hg
  | 60 => exact l1_bound_core _ aP60 61 1000 16 8 7 4 61 aH60 aG60 hgrid (by decide) (fun j hj => match j with | 0 => ok1_60_0 | 1 => ok1_60_7 | 2 => ok1_60_14 | 3 => ok1_60_21 | _ + 4 => by omega) g hg
  | 61 => exact l1_bound_1 _ aP61 31 125 16 8 21 248 aH61 aG61 hgrid (by decide) ok1_61_0 g hg
  | n + 62 => omega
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
private lemma l2_bound_of_idx (tid : Nat) (htid : tid < 14)
    (g : F2 → ℂ) (hg : ∀ x : F2, x ∉ setOfGrid (gridOfMask (l2Grids.getD tid (0, 0)).1) → g x = 0) :
    extraG g + (1 / 4 : ℝ) * Bval g ≥ (((l2Grids.getD tid (0, 0)).2 : ℝ) / 1000) * Aval g ^ 2 := by
  have hgrid : gridOfMask (l2Grids.getD tid (0, 0)).1 = gridOfPts (l2Pts.getD tid []) :=
    beq_iff_eq.mp (List.all_eq_true.mp l2Grids_match tid (List.mem_range.mpr htid))
  match tid with
  | 0 => exact l2_bound_core _ bP0 173 1000 16 8 3 7 173 bH0 bG0 hgrid (by decide) ok2s_0 (fun j hj => match j with | 0 => ok2_0_0 | 1 => ok2_0_1 | 2 => ok2_0_2 | 3 => ok2_0_3 | 4 => ok2_0_4 | 5 => ok2_0_5 | 6 => ok2_0_6 | _ + 7 => by omega) g hg
  | 1 => exact l2_bound_core _ bP1 33 200 32 8 3 10 165 bH1 bG1 hgrid (by decide) ok2s_1 (fun j hj => match j with | 0 => ok2_1_0 | 1 => ok2_1_1 | 2 => ok2_1_2 | 3 => ok2_1_3 | 4 => ok2_1_4 | 5 => ok2_1_5 | 6 => ok2_1_6 | 7 => ok2_1_7 | 8 => ok2_1_8 | 9 => ok2_1_9 | _ + 10 => by omega) g hg
  | 2 => exact l2_bound_core _ bP2 22 125 16 8 5 3 176 bH2 bG2 hgrid (by decide) ok2s_2 (fun j hj => match j with | 0 => ok2_2_0 | 1 => ok2_2_1 | 2 => ok2_2_2 | _ + 3 => by omega) g hg
  | 3 => exact l2_bound_core _ bP3 7 40 16 16 5 3 175 bH3 bG3 hgrid (by decide) ok2s_3 (fun j hj => match j with | 0 => ok2_3_0 | 1 => ok2_3_1 | 2 => ok2_3_2 | _ + 3 => by omega) g hg
  | 4 => exact l2_bound_core _ bP4 173 1000 16 8 3 7 173 bH4 bG4 hgrid (by decide) ok2s_4 (fun j hj => match j with | 0 => ok2_4_0 | 1 => ok2_4_1 | 2 => ok2_4_2 | 3 => ok2_4_3 | 4 => ok2_4_4 | 5 => ok2_4_5 | 6 => ok2_4_6 | _ + 7 => by omega) g hg
  | 5 => exact l2_bound_core _ bP5 173 1000 16 8 3 7 173 bH5 bG5 hgrid (by decide) ok2s_5 (fun j hj => match j with | 0 => ok2_5_0 | 1 => ok2_5_1 | 2 => ok2_5_2 | 3 => ok2_5_3 | 4 => ok2_5_4 | 5 => ok2_5_5 | 6 => ok2_5_6 | _ + 7 => by omega) g hg
  | 6 => exact l2_bound_core _ bP6 14 125 16 8 3 7 112 bH6 bG6 hgrid (by decide) ok2s_6 (fun j hj => match j with | 0 => ok2_6_0 | 1 => ok2_6_1 | 2 => ok2_6_2 | 3 => ok2_6_3 | 4 => ok2_6_4 | 5 => ok2_6_5 | 6 => ok2_6_6 | _ + 7 => by omega) g hg
  | 7 => exact l2_bound_core _ bP7 47 500 16 8 3 10 94 bH7 bG7 hgrid (by decide) ok2s_7 (fun j hj => match j with | 0 => ok2_7_0 | 1 => ok2_7_1 | 2 => ok2_7_2 | 3 => ok2_7_3 | 4 => ok2_7_4 | 5 => ok2_7_5 | 6 => ok2_7_6 | 7 => ok2_7_7 | 8 => ok2_7_8 | 9 => ok2_7_9 | _ + 10 => by omega) g hg
  | 8 => exact l2_bound_core _ bP8 7 40 16 8 5 3 175 bH8 bG8 hgrid (by decide) ok2s_8 (fun j hj => match j with | 0 => ok2_8_0 | 1 => ok2_8_1 | 2 => ok2_8_2 | _ + 3 => by omega) g hg
  | 9 => exact l2_bound_core _ bP9 22 125 16 8 5 3 176 bH9 bG9 hgrid (by decide) ok2s_9 (fun j hj => match j with | 0 => ok2_9_0 | 1 => ok2_9_1 | 2 => ok2_9_2 | _ + 3 => by omega) g hg
  | 10 => exact l2_bound_core _ bP10 173 1000 16 8 3 7 173 bH10 bG10 hgrid (by decide) ok2s_10 (fun j hj => match j with | 0 => ok2_10_0 | 1 => ok2_10_1 | 2 => ok2_10_2 | 3 => ok2_10_3 | 4 => ok2_10_4 | 5 => ok2_10_5 | 6 => ok2_10_6 | _ + 7 => by omega) g hg
  | 11 => exact l2_bound_core _ bP11 17 100 64 8 3 10 170 bH11 bG11 hgrid (by decide) ok2s_11 (fun j hj => match j with | 0 => ok2_11_0 | 1 => ok2_11_1 | 2 => ok2_11_2 | 3 => ok2_11_3 | 4 => ok2_11_4 | 5 => ok2_11_5 | 6 => ok2_11_6 | 7 => ok2_11_7 | 8 => ok2_11_8 | 9 => ok2_11_9 | _ + 10 => by omega) g hg
  | 12 => exact l2_bound_core _ bP12 79 500 16 8 3 7 158 bH12 bG12 hgrid (by decide) ok2s_12 (fun j hj => match j with | 0 => ok2_12_0 | 1 => ok2_12_1 | 2 => ok2_12_2 | 3 => ok2_12_3 | 4 => ok2_12_4 | 5 => ok2_12_5 | 6 => ok2_12_6 | _ + 7 => by omega) g hg
  | 13 => exact l2_bound_core _ bP13 3 50 64 8 3 10 60 bH13 bG13 hgrid (by decide) ok2s_13 (fun j hj => match j with | 0 => ok2_13_0 | 1 => ok2_13_1 | 2 => ok2_13_2 | 3 => ok2_13_3 | 4 => ok2_13_4 | 5 => ok2_13_5 | 6 => ok2_13_6 | 7 => ok2_13_7 | 8 => ok2_13_8 | 9 => ok2_13_9 | _ + 10 => by omega) g hg
  | n + 14 => omega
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
private lemma ok_orbs_all (oid : Nat) (hoid : oid < 213) :
    ∃ tag ws, checkOrb (getOrbGrid oid) tag ws = true := by
  have hblk : checkOrbBlock (oid / 16) = true := by
    have hk : oid / 16 < 14 := by omega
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
    · exact ok_orbs_13
  unfold checkOrbBlock at hblk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk
  rcases hblk with ⟨hlen, hall⟩
  have hmem_len : oid % 16 < (orbGrids.getD (oid / 16) []).length := by
    have hlt_all : ∀ k < 14, (orbGrids.getD k []).length = if k < 13 then 16 else 5 := by decide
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
private lemma purity_of_orb_idx (oid : Nat) (hoid : oid < 213)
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
      · exfalso
        have h1' : (tag % 4 == 1) = true := by simp [hm1]
        rw [if_neg hm0', if_pos h1'] at hrest; cases hrest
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
      rw [hi] at h; intro x h1 h2
      by_cases hxi : x = i
      · subst hxi; exact ⟨ws, wmid, hi⟩
      · exact ih (i + 1) wmid h x (by omega) (by omega)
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
    (hoid : w % 256 < 213)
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
private def setBaseFull3 : Finset F2 := Finset.univ.filter fun x : F2 => x 0 = 0 ∨ (x 0 = 1 ∧ (x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2))
private lemma gridOfSet_setBaseFull3 : gridOfSet setBaseFull3 = baseFull3 := by
  simp [gridOfSet, rowOfSet, setBaseFull3, baseFull3, rowFull, row012, rowEmpty, pair]; decide
private lemma card_setBaseFull3 : setBaseFull3.card = 8 := by decide
private lemma parLe3Of5_affImage (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) (S : Finset F2)
    (hle3 : ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount S la lb r0 = 5 → lineCount S la lb r1 ≤ 3) :
    ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount (affImage a b c d tx ty S) la lb r0 = 5 →
      lineCount (affImage a b c d tx ty S) la lb r1 ≤ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro la lb r0 r1 hab hr10 hc0
  rcases normalize_dir la lb hab with ⟨s, hs, hmem⟩
  rcases line_pullback a b c d tx ty hdet (s * la, s * lb) hmem with ⟨d0, hd0, σ, hlc⟩
  have hne : σ (s * r1) ≠ σ (s * r0) := fun h => hr10 (mul_left_cancel₀ hs (σ.injective h))
  have hc0' : lineCount S d0.1 d0.2 (σ (s * r0)) = 5 := by
    rw [← hlc S (s * r0), lineCount_scale _ s la lb r0 hs]; exact hc0
  have hres := hle3 d0.1 d0.2 (σ (s * r0)) (σ (s * r1)) (dirListF2_ne_zero d0 hd0) hne hc0'
  rwa [← hlc S (s * r1), lineCount_scale _ s la lb r1 hs] at hres
private lemma noPar4Of5_of_dir (S : Finset F2) (d : ZMod 5 × ZMod 5) (hd : d ∈ dirListF2)
    (hle3 : ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount S la lb r0 = 5 → lineCount S la lb r1 ≤ 3) :
    noPar4Of5 (lineCount S d.1 d.2 0, lineCount S d.1 d.2 1, lineCount S d.1 d.2 2,
      lineCount S d.1 d.2 3, lineCount S d.1 d.2 4) = true := by
  have hpop : ∀ b0 b1 b2 b3 b4 : Bool, pop5 b0 b1 b2 b3 b4 =
      (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) := by decide
  have hd_nz := dirListF2_ne_zero d hd
  have hpair : ∀ r0 r1 : ZMod 5, r1 ≠ r0 → lineCount S d.1 d.2 r0 = 5 → lineCount S d.1 d.2 r1 ≤ 3 :=
    fun r0 r1 hne h5 => hle3 d.1 d.2 r0 r1 hd_nz hne h5
  unfold noPar4Of5 cntEq5
  by_cases h0 : lineCount S d.1 d.2 0 = 5
  · have := hpair 0 1 (by decide) h0; have := hpair 0 2 (by decide) h0; have := hpair 0 3 (by decide) h0; have := hpair 0 4 (by decide) h0
    rw [hpop, hpop]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; split_ifs <;> omega
  by_cases h1 : lineCount S d.1 d.2 1 = 5
  · have := hpair 1 0 (by decide) h1; have := hpair 1 2 (by decide) h1; have := hpair 1 3 (by decide) h1; have := hpair 1 4 (by decide) h1
    rw [hpop, hpop]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; split_ifs <;> omega
  by_cases h2 : lineCount S d.1 d.2 2 = 5
  · have := hpair 2 0 (by decide) h2; have := hpair 2 1 (by decide) h2; have := hpair 2 3 (by decide) h2; have := hpair 2 4 (by decide) h2
    rw [hpop, hpop]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; split_ifs <;> omega
  by_cases h3 : lineCount S d.1 d.2 3 = 5
  · have := hpair 3 0 (by decide) h3; have := hpair 3 1 (by decide) h3; have := hpair 3 2 (by decide) h3; have := hpair 3 4 (by decide) h3
    rw [hpop, hpop]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; split_ifs <;> omega
  by_cases h4 : lineCount S d.1 d.2 4 = 5
  · have := hpair 4 0 (by decide) h4; have := hpair 4 1 (by decide) h4; have := hpair 4 2 (by decide) h4; have := hpair 4 3 (by decide) h4
    rw [hpop, hpop]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; split_ifs <;> omega
  · have f0 := beq_false_of_ne h0; have f1 := beq_false_of_ne h1; have f2 := beq_false_of_ne h2
    have f3 := beq_false_of_ne h3; have f4 := beq_false_of_ne h4
    simp [f0, f1, f2, f3, f4]
private lemma gridParLe3Of5_ofSet (S : Finset F2)
    (hle3 : ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount S la lb r0 = 5 → lineCount S la lb r1 ≤ 3) :
    gridParLe3Of5 (gridOfSet S) = true := by
  have hperm : ∀ c0 c1 c2 c3 c4 : Nat,
      (noPar4Of5 (c0, c2, c4, c1, c3) = noPar4Of5 (c0, c1, c2, c3, c4)) ∧
      (noPar4Of5 (c0, c3, c1, c4, c2) = noPar4Of5 (c0, c1, c2, c3, c4)) ∧
      (noPar4Of5 (c0, c4, c3, c2, c1) = noPar4Of5 (c0, c1, c2, c3, c4)) := by
    intro c0 c1 c2 c3 c4
    have haux : ∀ a b c d e : Bool,
        (pop5 a c e b d = pop5 a b c d e) ∧ (pop5 a d b e c = pop5 a b c d e) ∧ (pop5 a e d c b = pop5 a b c d e) ∧
        ((a || c || e || b || d) = (a || b || c || d || e)) ∧
        ((a || d || b || e || c) = (a || b || c || d || e)) ∧
        ((a || e || d || c || b) = (a || b || c || d || e)) := by decide
    unfold noPar4Of5 cntEq5
    have h5 := haux (c0 == 5) (c1 == 5) (c2 == 5) (c3 == 5) (c4 == 5)
    have h4 := haux (c0 == 4) (c1 == 4) (c2 == 4) (c3 == 4) (c4 == 4)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2,
      h4.1, h4.2.1, h4.2.2.1]
  unfold gridParLe3Of5
  rw [dirCounts_0_ofSet, dirCounts_1_ofSet, dirCounts_2_ofSet, dirCounts_3_ofSet, dirCounts_4_ofSet, dirCounts_5_ofSet]
  rw [(hperm (lineCount S 1 2 0) (lineCount S 1 2 1) (lineCount S 1 2 2) (lineCount S 1 2 3) (lineCount S 1 2 4)).1,
    (hperm (lineCount S 1 3 0) (lineCount S 1 3 1) (lineCount S 1 3 2) (lineCount S 1 3 3) (lineCount S 1 3 4)).2.1,
    (hperm (lineCount S 1 4 0) (lineCount S 1 4 1) (lineCount S 1 4 2) (lineCount S 1 4 3) (lineCount S 1 4 4)).2.2]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨noPar4Of5_of_dir S (1, 0) (by decide) hle3, noPar4Of5_of_dir S (0, 1) (by decide) hle3⟩,
    noPar4Of5_of_dir S (1, 1) (by decide) hle3⟩, noPar4Of5_of_dir S (1, 3) (by decide) hle3⟩,
    noPar4Of5_of_dir S (1, 2) (by decide) hle3⟩, noPar4Of5_of_dir S (1, 4) (by decide) hle3⟩
private lemma purity_of_stepGridH (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 13)
    (hDiff : ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0)
    (hNo2 : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r).card)
    (hle3 : ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r0 = 5 →
      lineCount (Finset.univ.filter fun z : F2 => ψ z ≠ 0) la lb r1 ≤ 3)
    (w1 w2 : List Nat)
    (hstep : stepGridH (gridOfSet (Finset.univ.filter fun x : F2 => ψ x ≠ 0)) w1 = some w2) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let S := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  have hcond : (gridNoTwoEmpty (gridOfSet S) && gridFullDiff (gridOfSet S) && gridParLe3Of5 (gridOfSet S)) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨gridNoTwoEmpty_ofSet S hNo2, gridFullDiff_ofSet ψ hDiff⟩, gridParLe3Of5_ofSet S hle3⟩
  unfold stepGridH at hstep; rw [if_pos hcond] at hstep
  cases w1 with
  | nil => simp at hstep
  | cons w rest =>
    dsimp only at hstep; split_ifs at hstep with hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    exact purity_of_stepGridH_body ψ hψ h13 hDiff hNo2 w hok.1.1 hok.1.2 hok.2
private lemma zmod5_det_ref2 : (1 : ZMod 5) * 4 - 0 * 0 ≠ 0 := by decide
private lemma gridRef2_invol (G : Grid5) : gridRef2 (gridRef2 G) = G := by
  have hr : ∀ r : Row5, rowRef2 (rowRef2 r) = r := by decide
  rcases G with ⟨r0, r1, r2, r3, r4⟩; simp [gridRef2, hr]
private lemma mem_affImage_ref2 (S : Finset F2) (x : F2) :
    x ∈ affImage 1 0 0 4 0 2 S ↔ pair (x 0) (4 * x 1 + 2) ∈ S := by
  simp only [affImage, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, heq⟩
    have h0 : y 0 = x 0 := by have := congrFun heq 0; change 1 * y 0 + 0 * y 1 + 0 = x 0 at this; linear_combination this
    have h1 : y 1 = 4 * x 1 + 2 := by
      have := congrFun heq 1; change 0 * y 0 + 4 * y 1 + 2 = x 1 at this
      have h44 : (4 : ZMod 5) * 4 = 1 := by decide
      have h10 : (4 : ZMod 5) * 2 + 2 = 0 := by decide
      linear_combination 4 * this - (y 1) * h44 - h10
    rwa [← h0, ← h1, pair_eta]
  · intro hy; refine ⟨pair (x 0) (4 * x 1 + 2), hy, ?_⟩
    funext i; fin_cases i
    · change 1 * (pair (x 0) (4 * x 1 + 2) 0) + 0 * (pair (x 0) (4 * x 1 + 2) 1) + 0 = x 0
      simp [pair_zero_apply]
    · change 0 * (pair (x 0) (4 * x 1 + 2) 0) + 4 * (pair (x 0) (4 * x 1 + 2) 1) + 2 = x 1
      simp only [pair_one_apply, zero_mul, zero_add]
      have h44 : (4 : ZMod 5) * 4 = 1 := by decide
      have h10 : (4 : ZMod 5) * 2 + 2 = 0 := by decide
      linear_combination x 1 * h44 + h10
private lemma gridRef2_ofSet (S : Finset F2) :
    gridRef2 (gridOfSet S) = gridOfSet (affImage 1 0 0 4 0 2 S) := by
  have hrow : ∀ i : ZMod 5, rowRef2 (rowOfSet S i) = rowOfSet (affImage 1 0 0 4 0 2 S) i := fun i => by
    have hmem : ∀ y : ZMod 5, pair i y ∈ affImage 1 0 0 4 0 2 S ↔ pair i (4 * y + 2) ∈ S := fun y => by
      rw [mem_affImage_ref2]; simp [pair_zero_apply, pair_one_apply]
    simp only [rowRef2, rowOfSet, hmem]
    have e0 : (4 : ZMod 5) * 0 + 2 = 2 := by decide
    have e1 : (4 : ZMod 5) * 1 + 2 = 1 := by decide
    have e2 : (4 : ZMod 5) * 2 + 2 = 0 := by decide
    have e3 : (4 : ZMod 5) * 3 + 2 = 4 := by decide
    have e4 : (4 : ZMod 5) * 4 + 2 = 3 := by decide
    rw [e0, e1, e2, e3, e4]
  unfold gridRef2 gridOfSet; rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4]
private lemma disp_H4C (φ : F2 → ℂ) (hφ : IsNormalized φ)
    (h13f : (Finset.univ.filter fun x : F2 => φ x ≠ 0).card = 13)
    (hDf : ∀ u : F2, u ≠ 0 → ∃ x : F2, φ (x + u) ≠ 0 ∧ φ x ≠ 0)
    (hN2f : ∀ la lb : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        0 < lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r).card)
    (hle3f : ∀ la lb r0 r1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → r1 ≠ r0 →
      lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r0 = 5 →
      lineCount (Finset.univ.filter fun z : F2 => φ z ≠ 0) la lb r1 ≤ 3)
    (hmatch : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) →
      (x ∈ (Finset.univ.filter fun z : F2 => φ z ≠ 0) ↔ x ∈ setBaseFull3))
    (hle_ref : gridLe (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))
      (gridRef2 (gridOfSet (Finset.univ.filter fun x : F2 => φ x ≠ 0))) = true) :
    (49 / 625 : ℝ) ≤ purity φ := by
  let Sf := Finset.univ.filter fun x : F2 => φ x ≠ 0
  rcases gridOfSet_eq_base_plus_rest Sf setBaseFull3 (fun x hx => by
      have := (Finset.mem_filter.mp hx).2; rcases this with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]) hmatch with
    ⟨rest, hpw, hbd, hlen, hgrid⟩
  rw [card_setBaseFull3, h13f] at hlen
  have hlen5 : rest.length = 5 := by omega
  rcases rest with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen5 <;> try omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
  have ha := hbd a (by simp); have hb := hbd b (by simp); have hc := hbd c (by simp)
  have hd' := hbd d (by simp); have he := hbd e (by simp)
  simp only [List.foldl_cons, List.foldl_nil, gridOfSet_setBaseFull3] at hgrid
  have hrun : ∀ aLo aLen ws, checkH4CRange aLo aLen ws = true → aLo ≤ a → a < aLo + aLen →
      ∃ w1 w2, stepGridH (gridOfSet Sf) w1 = some w2 := by
    intro aLo aLen ws hchk ha1 ha2
    unfold checkH4CRange at hchk
    rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
    rcases runRange_elim _ aLo aLen ws ws' hsome a ha1 ha2 with ⟨wa1, wa2, ha_ok⟩
    rcases runRange_elim _ (a + 1) (24 - a) wa1 wa2 ha_ok b (by omega) (by omega) with ⟨wb1, wb2, hb_ok⟩
    rcases runRange_elim _ (b + 1) (24 - b) wb1 wb2 hb_ok c (by omega) (by omega) with ⟨wc1, wc2, hc_ok⟩
    rcases runRange_elim _ (c + 1) (24 - c) wc1 wc2 hc_ok d (by omega) (by omega) with ⟨wd1, wd2, hd_ok⟩
    rcases runRange_elim _ (d + 1) (24 - d) wd1 wd2 hd_ok e (by omega) (by omega) with ⟨we1, we2, he_ok⟩
    rw [← hgrid] at he_ok; rw [if_pos hle_ref] at he_ok; exact ⟨we1, we2, he_ok⟩
  have hex : ∃ w1 w2, stepGridH (gridOfSet Sf) w1 = some w2 := by
    by_cases ha10 : a = 10
    · exact hrun 10 1 witsH4C_10 ok_H4C_10 (by omega) (by omega)
    by_cases ha11 : a = 11
    · exact hrun 11 1 witsH4C_11 ok_H4C_11 (by omega) (by omega)
    by_cases ha12 : a = 12
    · exact hrun 12 1 witsH4C_12 ok_H4C_12 (by omega) (by omega)
    · exact hrun 13 12 witsH4C_13 ok_H4C_13 (by omega) (by omega)
  rcases hex with ⟨w1, w2, hst⟩
  exact purity_of_stepGridH φ hφ h13f hDf hN2f hle3f w1 w2 hst
private lemma zmod5_row_aff_lift (r : Row5) (tgt : ZMod 5 → Bool) (tgtN : Nat → Bool)
    (htgt : ∀ y : ZMod 5, tgtN y.val = tgt y)
    (hdec : ∃ (sc isc ty : Fin 5), sc.val * isc.val % 5 = 1 ∧ ∀ y : Fin 5,
      rowGet r ((isc.val * (y.val + 5 - ty.val)) % 5) = tgtN y.val) :
    ∃ (sc ty : ZMod 5), sc ≠ 0 ∧ ∀ y : ZMod 5, rowGet r ((sc⁻¹ * (y - ty)).val) = tgt y := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases hdec with ⟨sc, isc, ty, hinv, hall⟩
  have hmul : (sc.val : ZMod 5) * (isc.val : ZMod 5) = 1 := by
    have : ((sc.val * isc.val : Nat) : ZMod 5) = ((sc.val * isc.val % 5 : Nat) : ZMod 5) := by rw [ZMod.natCast_mod]
    push_cast at this; rw [hinv] at this; simpa using this
  have hsc : (sc.val : ZMod 5) ≠ 0 := fun hz => by rw [hz, zero_mul] at hmul; exact zero_ne_one hmul
  have hisc : (sc.val : ZMod 5)⁻¹ = (isc.val : ZMod 5) := by
    calc (sc.val : ZMod 5)⁻¹ = (sc.val : ZMod 5)⁻¹ * ((sc.val : ZMod 5) * (isc.val : ZMod 5)) := by rw [hmul, mul_one]
      _ = (isc.val : ZMod 5) := by rw [← mul_assoc, inv_mul_cancel₀ hsc, one_mul]
  refine ⟨(sc.val : ZMod 5), (ty.val : ZMod 5), hsc, fun y => ?_⟩
  have hval : ((sc.val : ZMod 5)⁻¹ * (y - (ty.val : ZMod 5))).val = (isc.val * (y.val + 5 - ty.val)) % 5 := by
    rw [hisc, ← ZMod.val_natCast 5 (isc.val * (y.val + 5 - ty.val))]
    congr 1; have hlt := ty.isLt
    have hsub : ((y.val + 5 - ty.val : Nat) : ZMod 5) = y - (ty.val : ZMod 5) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self]; simp
    push_cast; rw [hsub]
  rw [hval, ← htgt y]; exact hall ⟨y.val, ZMod.val_lt y⟩
private lemma zmod5_triple_aff : ∀ r : Row5, rowPop r = 3 →
    ∃ (sc ty : ZMod 5), sc ≠ 0 ∧ ∀ y : ZMod 5,
      rowGet r ((sc⁻¹ * (y - ty)).val) = (y == 0 || y == 1 || y == 2) := fun r hr =>
  zmod5_row_aff_lift r (fun y => y == 0 || y == 1 || y == 2) (fun n => n == 0 || n == 1 || n == 2)
    (fun y => by fin_cases y <;> rfl)
    ((by decide : ∀ r : Row5, rowPop r = 3 →
      ∃ (sc isc ty : Fin 5), sc.val * isc.val % 5 = 1 ∧ ∀ y : Fin 5,
        rowGet r ((isc.val * (y.val + 5 - ty.val)) % 5) = (y.val == 0 || y.val == 1 || y.val == 2)) r hr)
private lemma zmod5_pair_aff : ∀ r : Row5, rowPop r = 2 →
    ∃ (sc ty : ZMod 5), sc ≠ 0 ∧ ∀ y : ZMod 5,
      rowGet r ((sc⁻¹ * (y - ty)).val) = (y == 0 || y == 1) := fun r hr =>
  zmod5_row_aff_lift r (fun y => y == 0 || y == 1) (fun n => n == 0 || n == 1)
    (fun y => by fin_cases y <;> rfl)
    ((by decide : ∀ r : Row5, rowPop r = 2 →
      ∃ (sc isc ty : Fin 5), sc.val * isc.val % 5 = 1 ∧ ∀ y : Fin 5,
        rowGet r ((isc.val * (y.val + 5 - ty.val)) % 5) = (y.val == 0 || y.val == 1)) r hr)
private lemma zmod5_pair_trans : ∀ r : Row5, rowPop r = 2 →
    ∃ c : ZMod 5, rowRot r c.val = row01 ∨ rowRot r c.val = row02 := by decide
private lemma solution_aux :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  classical
  intro ψ hψ h13 hDiff hNo2_raw ⟨a, b, r0, hab, hc0⟩ hle3_raw
  have hNo2 := hNo2_conv ψ hNo2_raw
  let S0 := Finset.univ.filter fun x : F2 => ψ x ≠ 0
  rw [← lineCount_filter_eq] at hc0
  have hle3 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
      lineCount S0 la lb p0 = 5 → lineCount S0 la lb p1 ≤ 3 := fun la lb p0 p1 h1 h2 h3 => by
    rw [lineCount_filter_eq] at h3 ⊢; exact hle3_raw la lb p0 p1 h1 h2 h3
  by_cases hex3 : ∃ r1 : ZMod 5, r1 ≠ r0 ∧ lineCount S0 a b r1 = 3
  · rcases hex3 with ⟨r1, hr10, hc1⟩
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
    have hle3_1 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
        lineCount S1 la lb p0 = 5 → lineCount S1 la lb p1 ≤ 3 := by
      simpa only [S1, hS1_eq] using parLe3Of5_affImage (s * a) (s * b) lc ld (-s * r0) 0 hdet1 S0 hle3
    have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (s * (r - r0)) = lineCount S0 a b r := fun r => by
      dsimp only [S1]; rw [hS1_eq]; exact lineCount_affImage_mapRow S0 a b lc ld r0 s hs hdet1 r
    have h1_c0 : lineCount S1 1 0 0 = 5 := by have := hrow_map r0; rw [sub_self, mul_zero] at this; exact this.trans hc0
    have h1_c1 : lineCount S1 1 0 1 = 3 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have := hrow_map r1; rw [inv_mul_cancel₀ (sub_ne_zero.mpr hr10)] at this; exact this.trans hc1
    rcases zmod5_triple_aff (rowOfSet S1 1) (by rw [← lineCount_row]; exact h1_c1) with ⟨sc, ty, hsc, hsc_ok⟩
    have hdet2 : (1 : ZMod 5) * sc - 0 * 0 ≠ 0 := by simpa using hsc
    refine purity_of_affImage_13 ψ1 hψ1 1 0 0 sc 0 ty hdet2 h13_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h13_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hle3_2 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
        lineCount S2 la lb p0 = 5 → lineCount S2 la lb p1 ≤ 3 := by
      simpa only [S2, hS2_eq] using parLe3Of5_affImage 1 0 0 sc 0 ty hdet2 S1 hle3_1
    have h1_r0_full : ∀ y : ZMod 5, pair 0 y ∈ S1 := by
      have hr := (rowPop_eq_5_iff (rowOfSet S1 0)).mp (by rw [← lineCount_row]; exact h1_c0)
      intro y; have hy : rowGet (rowOfSet S1 0) y.val = true := by rw [hr]; fin_cases y <;> rfl
      rw [rowGet_rowOfSet S1 0 y.val (ZMod.val_lt y), ZMod.natCast_zmod_val, decide_eq_true_eq] at hy; exact hy
    have hmatch2 : ∀ x : F2, (x 0 = 0 ∨ x 0 = 1) → (x ∈ S2 ↔ x ∈ setBaseFull3) := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      intro x hx01; dsimp only [S2]; rw [hS2_eq]
      have hiff : x ∈ affImage 1 0 0 sc 0 ty S1 ↔ pair (x 0) (sc⁻¹ * (x 1 - ty)) ∈ S1 := by
        simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = x 0 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = x 0 at this; linear_combination this
          have hz1 : z 1 = sc⁻¹ * (x 1 - ty) := by
            have := congrFun heq 1; change 0 * z 0 + sc * z 1 + ty = x 1 at this
            have hsub : sc * z 1 = x 1 - ty := by linear_combination this
            rw [← hsub, inv_mul_cancel_left₀ hsc]
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair (x 0) (sc⁻¹ * (x 1 - ty)), hz, ?_⟩
          funext i; fin_cases i
          · change 1 * x 0 + 0 * _ + 0 = x 0; ring
          · change 0 * x 0 + sc * (sc⁻¹ * (x 1 - ty)) + ty = x 1; rw [mul_inv_cancel_left₀ hsc]; ring
      rw [hiff]; simp only [setBaseFull3, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx01 with h0 | h1
      · rw [h0]; simp [h1_r0_full]
      · rw [h1]; simp only [one_ne_zero, false_or, true_and]
        have hrg := hsc_ok (x 1)
        rw [rowGet_rowOfSet S1 1 (sc⁻¹ * (x 1 - ty)).val (ZMod.val_lt _), ZMod.natCast_zmod_val] at hrg
        have hiff2 : (pair 1 (sc⁻¹ * (x 1 - ty)) ∈ S1) ↔ ((x 1 == 0 || x 1 == 1 || x 1 == 2) = true) := by
          rw [← hrg, decide_eq_true_eq]
        rw [hiff2]; simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]
    rcases gridLe_total (gridOfSet S2) (gridRef2 (gridOfSet S2)) with hle | hge
    · exact disp_H4C ψ2 hψ2 h13_2 hDiff2 hNo2_2 hle3_2 hmatch2 hle
    · refine purity_of_affImage_13 ψ2 hψ2 1 0 0 4 0 2 zmod5_det_ref2 h13_2 hDiff2 hNo2_2 ?_
      intro ψ3 hψ3 hS3_eq h13_3 hDiff3 hNo2_3
      have hle3_3 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
          lineCount (Finset.univ.filter fun z : F2 => ψ3 z ≠ 0) la lb p0 = 5 →
          lineCount (Finset.univ.filter fun z : F2 => ψ3 z ≠ 0) la lb p1 ≤ 3 := by
        simpa only [hS3_eq] using parLe3Of5_affImage 1 0 0 4 0 2 zmod5_det_ref2 S2 hle3_2
      refine disp_H4C ψ3 hψ3 h13_3 hDiff3 hNo2_3 hle3_3 ?_ ?_
      · intro x hx01
        rw [hS3_eq, mem_affImage_ref2, hmatch2 (pair (x 0) (4 * x 1 + 2)) (by simpa [pair] using hx01)]
        simp only [setBaseFull3, Finset.mem_filter, Finset.mem_univ, true_and, pair_zero_apply, pair_one_apply]
        have h012 : ∀ y : ZMod 5, (4 * y + 2 = 0 ∨ 4 * y + 2 = 1 ∨ 4 * y + 2 = 2) ↔ (y = 0 ∨ y = 1 ∨ y = 2) := by decide
        rw [h012]
      · rw [hS3_eq, ← gridRef2_ofSet, gridRef2_invol]; exact hge
  · push Not at hex3
    have hall2 : ∀ r : ZMod 5, r ≠ r0 → lineCount S0 a b r ≤ 2 := fun r hr => by
      have h3 := hle3 a b r0 r hab hr hc0; have hne3 := hex3 r hr; omega
    rcases exists_line_basis a b hab with ⟨lc, ld, hdet0⟩
    refine purity_of_affImage_13 ψ hψ a b lc ld (-r0) 0 hdet0 h13 hDiff hNo2 ?_
    intro ψ1 hψ1 hS1_eq h13_1 hDiff1 hNo2_1
    let S1 := Finset.univ.filter fun x : F2 => ψ1 x ≠ 0
    have hle3_1 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
        lineCount S1 la lb p0 = 5 → lineCount S1 la lb p1 ≤ 3 := by
      simpa only [S1, hS1_eq] using parLe3Of5_affImage a b lc ld (-r0) 0 hdet0 S0 hle3
    have hrow_map : ∀ r : ZMod 5, lineCount S1 1 0 (r - r0) = lineCount S0 a b r := fun r => by
      have := lineCount_affImage_mapRow S0 a b lc ld r0 1 (by decide) (by simpa using hdet0) r
      dsimp only [S1]; rw [hS1_eq]; simpa using this
    have h1_c0 : lineCount S1 1 0 0 = 5 := by have := hrow_map r0; rw [sub_self] at this; exact this.trans hc0
    have h1_le2 : ∀ i : ZMod 5, i ≠ 0 → lineCount S1 1 0 i ≤ 2 := fun i hi => by
      have := hrow_map (i + r0); rw [add_sub_cancel_right] at this; rw [this]
      exact hall2 (i + r0) (fun h => hi (by linear_combination h))
    have hsum1 : rowPop (rowOfSet S1 0) + rowPop (rowOfSet S1 1) + rowPop (rowOfSet S1 2) +
        rowPop (rowOfSet S1 3) + rowPop (rowOfSet S1 4) = 13 := by
      have h := gridPop_ofSet S1; unfold gridPop gridOfSet at h; rw [h13_1] at h; omega
    have h1_p0 : rowPop (rowOfSet S1 0) = 5 := by rw [← lineCount_row]; exact h1_c0
    have h1_p1_le : rowPop (rowOfSet S1 1) ≤ 2 := by rw [← lineCount_row]; exact h1_le2 1 (by decide)
    have h1_p2_le : rowPop (rowOfSet S1 2) ≤ 2 := by rw [← lineCount_row]; exact h1_le2 2 (by decide)
    have h1_p3_le : rowPop (rowOfSet S1 3) ≤ 2 := by rw [← lineCount_row]; exact h1_le2 3 (by decide)
    have h1_p4_le : rowPop (rowOfSet S1 4) ≤ 2 := by rw [← lineCount_row]; exact h1_le2 4 (by decide)
    have h1_p1 : rowPop (rowOfSet S1 1) = 2 := by omega
    have h1_p2 : rowPop (rowOfSet S1 2) = 2 := by omega
    have h1_p3 : rowPop (rowOfSet S1 3) = 2 := by omega
    have h1_p4 : rowPop (rowOfSet S1 4) = 2 := by omega
    rcases zmod5_pair_aff (rowOfSet S1 1) h1_p1 with ⟨sc, ty, hsc, hsc_ok⟩
    have hdet2 : (1 : ZMod 5) * sc - 0 * 0 ≠ 0 := by simpa using hsc
    refine purity_of_affImage_13 ψ1 hψ1 1 0 0 sc 0 ty hdet2 h13_1 hDiff1 hNo2_1 ?_
    intro ψ2 hψ2 hS2_eq h13_2 hDiff2 hNo2_2
    let S2 := Finset.univ.filter fun x : F2 => ψ2 x ≠ 0
    have hle3_2 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
        lineCount S2 la lb p0 = 5 → lineCount S2 la lb p1 ≤ 3 := by
      simpa only [S2, hS2_eq] using parLe3Of5_affImage 1 0 0 sc 0 ty hdet2 S1 hle3_1
    have hrow_pres2 : ∀ r : ZMod 5, lineCount S2 1 0 r = lineCount S1 1 0 r := fun r => by
      dsimp only [S2]; rw [hS2_eq]; exact lineCount_affImage_shearY S1 0 sc ty hsc r
    have h2_p2 : rowPop (rowOfSet S2 2) = 2 := by rw [← lineCount_row, hrow_pres2, lineCount_row]; exact h1_p2
    rcases zmod5_pair_trans (rowOfSet S2 2) h2_p2 with ⟨sh, hsh⟩
    have hdet3 : (1 : ZMod 5) * 1 - 0 * (-sh) ≠ 0 := by simp [show (1 : ZMod 5) ≠ 0 by decide]
    refine purity_of_affImage_13 ψ2 hψ2 1 0 (-sh) 1 0 sh hdet3 h13_2 hDiff2 hNo2_2 ?_
    intro ψ3 hψ3 hS3_eq h13_3 hDiff3 hNo2_3
    let S3 := Finset.univ.filter fun x : F2 => ψ3 x ≠ 0
    have hle3_3 : ∀ la lb p0 p1 : ZMod 5, (la ≠ 0 ∨ lb ≠ 0) → p1 ≠ p0 →
        lineCount S3 la lb p0 = 5 → lineCount S3 la lb p1 ≤ 3 := by
      simpa only [S3, hS3_eq] using parLe3Of5_affImage 1 0 (-sh) 1 0 sh hdet3 S2 hle3_2
    have hrow_pres3 : ∀ r : ZMod 5, lineCount S3 1 0 r = lineCount S1 1 0 r := fun r => by
      dsimp only [S3]; rw [hS3_eq, lineCount_affImage_shearY S2 (-sh) 1 sh (by decide) r, hrow_pres2]
    have h3_r0 : rowOfSet S3 0 = rowFull := (rowPop_eq_5_iff _).mp (by rw [← lineCount_row, hrow_pres3]; exact h1_c0)
    have h3_r1 : rowOfSet S3 1 = row01 := by
      have hmem : ∀ y : ZMod 5, pair 1 y ∈ S3 ↔ (y = 0 ∨ y = 1) := fun y => by
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        dsimp only [S3]; rw [hS3_eq]
        have h1' : pair 1 y ∈ affImage 1 0 (-sh) 1 0 sh S2 ↔ pair 1 y ∈ S2 := by
          simp only [affImage, Finset.mem_image]
          constructor
          · rintro ⟨z, hz, heq⟩
            have hz0 : z 0 = 1 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 1 at this; linear_combination this
            have hz1 : z 1 = y := by have := congrFun heq 1; change (-sh) * z 0 + 1 * z 1 + sh = y at this; rw [hz0] at this; linear_combination this
            rwa [← hz0, ← hz1, pair_eta]
          · intro hz; refine ⟨pair 1 y, hz, ?_⟩; funext i; fin_cases i <;> [simp [affMap, pair]; (change (-sh) * 1 + 1 * y + sh = y; ring)]
        rw [h1']; dsimp only [S2]; rw [hS2_eq]
        have h2' : pair 1 y ∈ affImage 1 0 0 sc 0 ty S1 ↔ pair 1 (sc⁻¹ * (y - ty)) ∈ S1 := by
          simp only [affImage, Finset.mem_image]
          constructor
          · rintro ⟨z, hz, heq⟩
            have hz0 : z 0 = 1 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 1 at this; linear_combination this
            have hz1 : z 1 = sc⁻¹ * (y - ty) := by
              have := congrFun heq 1; change 0 * z 0 + sc * z 1 + ty = y at this
              have hsub : sc * z 1 = y - ty := by linear_combination this
              rw [← hsub, inv_mul_cancel_left₀ hsc]
            rwa [← hz0, ← hz1, pair_eta]
          · intro hz; refine ⟨pair 1 (sc⁻¹ * (y - ty)), hz, ?_⟩
            funext i; fin_cases i
            · change 1 * 1 + 0 * _ + 0 = 1; ring
            · change 0 * 1 + sc * (sc⁻¹ * (y - ty)) + ty = y; rw [mul_inv_cancel_left₀ hsc]; ring
        rw [h2']
        have hrg := hsc_ok y
        rw [rowGet_rowOfSet S1 1 (sc⁻¹ * (y - ty)).val (ZMod.val_lt _), ZMod.natCast_zmod_val] at hrg
        have hiff2 : (pair 1 (sc⁻¹ * (y - ty)) ∈ S1) ↔ ((y == 0 || y == 1) = true) := by rw [← hrg, decide_eq_true_eq]
        rw [hiff2]; simp only [Bool.or_eq_true, beq_iff_eq]
      simp only [rowOfSet, row01, hmem]; decide
    have h3_r2 : rowOfSet S3 2 = rowRot (rowOfSet S2 2) sh.val := by
      rw [rowRot_ofSet S2 2 sh.val (ZMod.val_lt sh), ZMod.natCast_zmod_val]
      have hmem : ∀ y : ZMod 5, pair 2 y ∈ S3 ↔ pair 2 (y + sh) ∈ S2 := fun y => by
        dsimp only [S3]; rw [hS3_eq]; simp only [affImage, Finset.mem_image]
        constructor
        · rintro ⟨z, hz, heq⟩
          have hz0 : z 0 = 2 := by have := congrFun heq 0; change 1 * z 0 + 0 * z 1 + 0 = 2 at this; linear_combination this
          have hz1 : z 1 = y + sh := by have := congrFun heq 1; change (-sh) * z 0 + 1 * z 1 + sh = y at this; rw [hz0] at this; linear_combination this
          rwa [← hz0, ← hz1, pair_eta]
        · intro hz; refine ⟨pair 2 (y + sh), hz, ?_⟩
          funext i; fin_cases i
          · change 1 * 2 + 0 * _ + 0 = 2; ring
          · change (-sh) * 2 + 1 * (y + sh) + sh = y; ring
      simp only [rowOfSet, hmem]
    have hr2 : rowOfSet S3 2 ∈ pairs0Rows := by rw [h3_r2]; simp [pairs0Rows, hsh]
    have hr3 : rowOfSet S3 3 ∈ pairs5Rows := rowPop_pairs5Rows _ (by rw [← lineCount_row, hrow_pres3, lineCount_row]; exact h1_p3)
    have hr4 : rowOfSet S3 4 ∈ pairs5Rows := rowPop_pairs5Rows _ (by rw [← lineCount_row, hrow_pres3, lineCount_row]; exact h1_p4)
    have hG3 : gridOfSet S3 = (rowFull, row01, rowOfSet S3 2, rowOfSet S3 3, rowOfSet S3 4) := by
      unfold gridOfSet; rw [h3_r0, h3_r1]
    have hchk := ok_H4D; unfold checkH4D at hchk
    rcases Option.isSome_iff_exists.mp hchk with ⟨ws', hsome⟩
    rcases runList_elim _ _ _ ws' hsome (rowOfSet S3 2) hr2 with ⟨w1a, w2a, h1a⟩
    rcases runList_elim _ _ w1a w2a h1a (rowOfSet S3 3) hr3 with ⟨w1b, w2b, h1b⟩
    rcases runList_elim _ _ w1b w2b h1b (rowOfSet S3 4) hr4 with ⟨w1c, w2c, h1c⟩
    rw [← hG3] at h1c; exact purity_of_stepGridH ψ3 hψ3 h13_3 hDiff3 hNo2_3 hle3_3 w1c w2c h1c
end Support13H2Proof
theorem OMA.solution :
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 :=
  Support13H2Proof.solution_aux
