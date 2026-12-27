import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1

-- Credit: @justinehler
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2:
-- 1. Proves the exact Gowers-U2 / autocorrelation decomposition of stabilizer purity:
--    purity psi = P2(psi)^2 + 2 * sum_{u != 0} autocorr(psi, u)^2
--                 + sum_{u != 0, h != 0} |ac(g_u, h)|^2,
--    strictly strengthening the parent P2 bound and discharging every state with
--    Q(psi) := P2(psi)^2 + 2 * sum_{u != 0} autocorr(psi, u)^2 >= 49/625.
-- 2. Proves the difference-set fullness theorem: if there exists any u != 0 with
--    autocorr(psi, u) = 0 (i.e. supp(psi) - supp(psi) != F2), then since -u != u in F2
--    at most 22 nonzero autocorrelation terms remain, forcing
--    purity psi >= Q(psi) >= (12 * P2(psi)^2 - 2 * P2(psi) + 1) / 11 >= 1/12 > 49/625.
-- 3. Constructs the complete 26-MUB symplectic spread over F2 = (ZMod 5)^2 via the 25
--    diagonal quadratic-phase Clifford unitaries U_{a,b} psi(x) = omega^(3a x0^2 + b x0 x1 + a x1^2) psi(x),
--    proves Clifford invariance purity (qft (U_{-a,-b} psi)) = purity psi, proves that the
--    26 Lagrangian slices partition all 624 non-identity Pauli operators pairwise disjointly
--    (via the non-residue 2 a^2 - b^2 != 0 in ZMod 5), and proves the 26-MUB variance lower bound
--    (1 + ((25*P2(psi) - 1)^2 + sum_{a,b} (25*P2(psi_{a,b}) - 1)^2) / 24) / 25 <= purity psi,
--    discharging every state whose 26-MUB variance reaches 576/25 or any of whose 25
--    quadratic-phase MUBs satisfies P2(psi_{a,b}) >= 37/325.
-- 4. Splits the remaining ultra-tight 26-MUB-balanced, full-difference-cover core into
--    H1 (12 <= |supp psi| <= 13) and H2 (14 <= |supp psi| <= 15).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1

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

private noncomputable def qft (ψ : F2 → ℂ) : F2 → ℂ :=
  fun k => (1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val

private noncomputable def ac (g : F2 → ℂ) (h : F2) : ℂ :=
  ∑ x : F2, g (x + h) * star (g x)

private def quadExp (a b : ZMod 5) (x : F2) : ZMod 5 :=
  3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2

private def matMul (a b : ZMod 5) (u : F2) : F2 :=
  fun i => if i = 0 then a * u 0 + b * u 1 else b * u 0 + 2 * a * u 1

private noncomputable def quadPhase (a b : ZMod 5) (ψ : F2 → ℂ) : F2 → ℂ :=
  fun x => ω ^ (quadExp a b x).val * ψ x

private noncomputable def mubState (a b : ZMod 5) (ψ : F2 → ℂ) : F2 → ℂ :=
  fun k => (1 / 5 : ℂ) * ∑ x : F2, ω ^ (-(quadExp a b x)).val * ψ x * ω ^ (dot k x).val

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

private lemma W_zero_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : ‖W ψ 0 0‖ = 1 := by
  have hsum : W ψ 0 0 = 1 := by
    have hterm : ∀ x : F2,
        star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hd : dot 0 x = 0 := by simp [dot]
      rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [W]
    simp_rw [hterm]
    exact_mod_cast hψ
  rw [hsum, norm_one]

private lemma parseval_W (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 * autocorr ψ u := by
  have hrew : ∀ v : F2,
      W ψ u v = ∑ x : F2, (star (ψ (x + u)) * ψ x) * ω ^ (dot v x).val := by
    intro v
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [hrew]
  rw [parseval_F2]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_mul, norm_star]
  ring

/-- Theorem 1a: Fourier transform of the autocorrelation `ac g` equals `|g_hat(v)|^2`. -/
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

/-- Theorem 1b: Parseval fourth-moment identity on F2. -/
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

/-- Theorem 1c: Exact Gowers-U2 / autocorrelation decomposition of stabilizer purity. -/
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

/-- Theorem 1d: Autocorrelation energy lower bound `Q psi <= purity psi`. -/
private lemma purity_ge_Q (ψ : F2 → ℂ) : Q ψ ≤ purity ψ := by
  rw [purity_eq_gowers ψ]
  have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
      ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Corollary of Theorem 1: `Q psi` strictly dominates the parent `P2` bound. -/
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

private lemma purity_of_P2_ge (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hP2 : (37 / 325 : ℝ) ≤ P2 ψ) : (49 / 625 : ℝ) ≤ purity ψ := by
  have h1 := Q_ge_of_P2 ψ hψ
  have h2 := purity_ge_Q ψ
  have halg : (13 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 12 - 49 / 625 =
      ((P2 ψ - 37 / 325) * (13 * P2 ψ - 13 / 25)) / 12 := by ring
  have hnn : 0 ≤ (P2 ψ - 37 / 325) * (13 * P2 ψ - 13 / 25) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma autocorr_neg (ψ : F2 → ℂ) (u : F2) : autocorr ψ (-u) = autocorr ψ u := by
  unfold autocorr
  exact Fintype.sum_equiv (Equiv.addRight (-u))
    (fun x => ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2)
    (fun y => ‖ψ (y + u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by
      have h1 : (x + -u) + u = x := by abel
      change ‖ψ (x + -u)‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ ((x + -u) + u)‖ ^ 2 * ‖ψ (x + -u)‖ ^ 2
      rw [h1, mul_comm]

private lemma neg_ne_self_F2 {u : F2} (hu : u ≠ 0) : -u ≠ u := by
  intro h
  apply hu
  have h0 : ∀ z : ZMod 5, -z = z → z = 0 := by decide
  funext i
  exact h0 (u i) (congrFun h i)

/-- Theorem 2: Difference-set fullness theorem. If `autocorr psi u0 = 0` for some `u0 != 0`,
then `Q psi >= 1/12 > 49/625`. -/
private lemma Q_ge_of_autocorr_zero (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    {u₀ : F2} (hu₀ : u₀ ≠ 0) (hz : autocorr ψ u₀ = 0) : (49 / 625 : ℝ) ≤ Q ψ := by
  have hneg_ne0 : -u₀ ≠ 0 := neg_ne_zero.mpr hu₀
  have hneg_ne : -u₀ ≠ u₀ := neg_ne_self_F2 hu₀
  have hz_neg : autocorr ψ (-u₀) = 0 := by rw [autocorr_neg, hz]
  let E := Finset.univ.erase (0 : F2)
  let T1 := E.erase u₀
  let T2 := T1.erase (-u₀)
  have hu0_mem : u₀ ∈ E := Finset.mem_erase.mpr ⟨hu₀, Finset.mem_univ u₀⟩
  have hneg_mem : -u₀ ∈ T1 := Finset.mem_erase.mpr ⟨hneg_ne, Finset.mem_erase.mpr ⟨hneg_ne0, Finset.mem_univ (-u₀)⟩⟩
  have hT2_card : T2.card = 22 := by
    have hE : E.card = 24 := card_univ_erase_zero
    have hT1 : T1.card = 23 := by rw [Finset.card_erase_of_mem hu0_mem, hE]
    rw [Finset.card_erase_of_mem hneg_mem, hT1]
  have hsum1 : ∑ u ∈ T2, autocorr ψ u = 1 - P2 ψ := by
    have hE : ∑ u ∈ E, autocorr ψ u = 1 - P2 ψ := by
      have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
      rw [autocorr_zero, autocorr_sum ψ hψ] at h
      linarith
    have h1 := Finset.add_sum_erase E (autocorr ψ) hu0_mem
    have h2 := Finset.add_sum_erase T1 (autocorr ψ) hneg_mem
    rw [hz, zero_add] at h1
    rw [hz_neg, zero_add] at h2
    linarith
  have hsum2 : ∑ u ∈ T2, autocorr ψ u ^ 2 = ∑ u ∈ E, autocorr ψ u ^ 2 := by
    have h1 := Finset.add_sum_erase E (fun u => autocorr ψ u ^ 2) hu0_mem
    have h2 := Finset.add_sum_erase T1 (fun u => autocorr ψ u ^ 2) hneg_mem
    rw [hz, zero_pow (by norm_num), zero_add] at h1
    rw [hz_neg, zero_pow (by norm_num), zero_add] at h2
    linarith
  have hcs : (∑ u ∈ T2, autocorr ψ u) ^ 2 ≤ (T2.card : ℝ) * ∑ u ∈ T2, autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum1, hT2_card, hsum2] at hcs
  have h22 : ((22 : ℕ) : ℝ) = 22 := by norm_num
  rw [h22] at hcs
  have hQlb : (12 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 11 ≤ Q ψ := by
    unfold Q
    linarith
  have halg : (12 * P2 ψ ^ 2 - 2 * P2 ψ + 1) / 11 - 49 / 625 =
      (12 / 11 : ℝ) * (P2 ψ - 1 / 12) ^ 2 + 37 / 7500 := by ring
  have hsq : 0 ≤ (P2 ψ - 1 / 12) ^ 2 := sq_nonneg _
  linarith

private lemma diff_cover_of_Q_lt (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hQ : Q ψ < (49 / 625 : ℝ)) :
    ∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0 := by
  intro u hu
  by_contra h
  push Not at h
  have hz : autocorr ψ u = 0 := by
    unfold autocorr
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : ψ (x + u) = 0
    · simp [hx]
    · simp [h x hx]
  have hge := Q_ge_of_autocorr_zero ψ hψ hu hz
  linarith

private lemma isNormalized_qft (ψ : F2 → ℂ) (hψ : IsNormalized ψ) : IsNormalized (qft ψ) := by
  unfold IsNormalized qft
  have hterm : ∀ k : F2,
      ‖(1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 =
        (1 / 25 : ℝ) * ‖∑ x : F2, ψ x * ω ^ (dot k x).val‖ ^ 2 := by
    intro k
    rw [norm_mul, mul_pow]
    have h15 : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by norm_num
    rw [h15]
  simp_rw [hterm, ← Finset.mul_sum, parseval_F2]
  unfold IsNormalized at hψ
  rw [hψ]
  norm_num

private lemma W_qft (ψ : F2 → ℂ) (u v : F2) :
    W (qft ψ) u v = ω ^ (-(dot u v)).val * W ψ v (-u) := by
  unfold W qft
  have hcoeff : ∀ k : F2,
      star ((1 / 5 : ℂ) * ∑ x : F2, ψ x * ω ^ (dot (k + u) x).val) *
        ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val) =
      (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
        star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
    intro k
    have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
    rw [star_mul, hstar15, star_sum]
    calc (∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * (1 / 5 : ℂ) *
          ω ^ (dot v k).val * ((1 / 5 : ℂ) * ∑ y : F2, ψ y * ω ^ (dot k y).val)
        = (1 / 25 : ℂ) * (((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val)) * ω ^ (dot v k).val) *
            (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by ring
      _ = (1 / 25 : ℂ) * ((∑ x : F2, star (ψ x * ω ^ (dot (k + u) x).val) * ω ^ (dot v k).val) *
            (∑ y : F2, ψ y * ω ^ (dot k y).val)) := by rw [Finset.sum_mul]
      _ = (1 / 25 : ℂ) * ∑ x : F2, ∑ y : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul]
          have hexp : -(dot (k + u) x) + dot v k + dot k y =
              -(dot u x) + dot k (y - x + v) := by
            simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]
            ring
          calc star (ω ^ (dot (k + u) x).val) * star (ψ x) * ω ^ (dot v k).val *
                (ψ y * ω ^ (dot k y).val)
              = star (ψ x) * ψ y *
                  (ω ^ (-(dot (k + u) x)).val * ω ^ (dot v k).val * ω ^ (dot k y).val) := by
                rw [star_omega_pow]; ring
            _ = star (ψ x) * ψ y * ω ^ (-(dot (k + u) x) + dot v k + dot k y).val := by
                rw [← omega_pow_add, ← omega_pow_add]
            _ = star (ψ x) * ψ y * ω ^ (-(dot u x) + dot k (y - x + v)).val := by
                rw [hexp]
            _ = star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
                rw [omega_pow_add]; ring
  simp_rw [hcoeff]
  rw [← Finset.mul_sum]
  have hswap :
      (∑ k : F2, ∑ x : F2, ∑ y : F2,
          star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val) =
        ∑ y : F2, ∑ x : F2,
          star (ψ x) * ψ y * ω ^ (-(dot u x)).val * (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
    rw [Finset.sum_comm]
    calc (∑ x : F2, ∑ k : F2, ∑ y : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val)
        = ∑ x : F2, ∑ y : F2, ∑ k : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ y : F2, ∑ x : F2, ∑ k : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val * ω ^ (dot k (y - x + v)).val :=
          Finset.sum_comm
      _ = ∑ y : F2, ∑ x : F2,
            star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
              (∑ k : F2, ω ^ (dot k (y - x + v)).val) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_omega_F2]
  have hcollapse :
      (∑ y : F2, ∑ x : F2,
          star (ψ x) * ψ y * ω ^ (-(dot u x)).val *
            (if y - x + v = 0 then (25 : ℂ) else 0)) =
        25 * (ω ^ (-(dot u v)).val * ∑ y : F2, star (ψ (y + v)) * ω ^ (dot (-u) y).val * ψ y) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (y + v)]
    · have hzero : y - (y + v) + v = 0 := by abel
      simp only [hzero, ↓reduceIte]
      have hexp : -(dot u (y + v)) = -(dot u v) + dot (-u) y := by
        simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply]
        ring
      rw [hexp, omega_pow_add]
      ring
    · intro x _ hne
      have hnz : y - x + v ≠ 0 := by
        intro h0
        apply hne
        calc x = x + (y - x + v) := by rw [h0, add_zero]
          _ = y + v := by abel
      simp [hnz]
    · intro hy; exact absurd (Finset.mem_univ (y + v)) hy
  rw [hcollapse]
  ring

private lemma purity_qft (ψ : F2 → ℂ) : purity (qft ψ) = purity ψ := by
  unfold purity
  congr 1
  have hnorm_eq : ∀ u v : F2, ‖W (qft ψ) u v‖ ^ 4 = ‖W ψ v (-u)‖ ^ 4 := by
    intro u v
    rw [W_qft ψ u v, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  change (∑ u : F2, ∑ v : F2, ‖W (qft ψ) u v‖ ^ 4) = ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  simp_rw [hnorm_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Fintype.sum_equiv (Equiv.neg F2) (fun u => ‖W ψ v (-u)‖ ^ 4) (fun u => ‖W ψ v u‖ ^ 4)
    fun _ => rfl

private lemma quadExp_neg (a b : ZMod 5) (x : F2) :
    quadExp (-a) (-b) x = -(quadExp a b x) := by
  simp only [quadExp]
  ring

private lemma mubState_eq_qft_quadPhase (a b : ZMod 5) (ψ : F2 → ℂ) :
    mubState a b ψ = qft (quadPhase (-a) (-b) ψ) := by
  funext k
  unfold mubState qft quadPhase
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [quadExp_neg]

private lemma isNormalized_quadPhase (a b : ZMod 5) (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    IsNormalized (quadPhase a b ψ) := by
  unfold IsNormalized quadPhase
  have hterm : ∀ x : F2, ‖ω ^ (quadExp a b x).val * ψ x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
    intro x
    rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  simp_rw [hterm]
  exact hψ

private lemma isNormalized_mubState (a b : ZMod 5) (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    IsNormalized (mubState a b ψ) := by
  rw [mubState_eq_qft_quadPhase]
  exact isNormalized_qft _ (isNormalized_quadPhase (-a) (-b) ψ hψ)

/-- Theorem 3a: Exact Weyl covariance under diagonal quadratic-phase Clifford gates. -/
private lemma W_quadPhase (a b : ZMod 5) (ψ : F2 → ℂ) (u v : F2) :
    W (quadPhase a b ψ) u v = ω ^ (-(quadExp a b u)).val * W ψ u (v - matMul a b u) := by
  unfold W quadPhase
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul, star_omega_pow]
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hexp : -(quadExp a b (x + u)) + dot v x + quadExp a b x =
      -(quadExp a b u) + dot (v - matMul a b u) x := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [quadExp, dot, matMul, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
      Fin.isValue, ↓reduceIte, h10]
    linear_combination -(a * x 0 * u 0) * h5
  calc star (ψ (x + u)) * ω ^ (-(quadExp a b (x + u))).val * ω ^ (dot v x).val *
        (ω ^ (quadExp a b x).val * ψ x)
      = star (ψ (x + u)) * ψ x *
          (ω ^ (-(quadExp a b (x + u))).val * ω ^ (dot v x).val * ω ^ (quadExp a b x).val) := by
        ring
    _ = star (ψ (x + u)) * ψ x *
          ω ^ (-(quadExp a b (x + u)) + dot v x + quadExp a b x).val := by
        rw [← omega_pow_add, ← omega_pow_add]
    _ = star (ψ (x + u)) * ψ x * ω ^ (-(quadExp a b u) + dot (v - matMul a b u) x).val := by
        rw [hexp]
    _ = ω ^ (-(quadExp a b u)).val *
          (star (ψ (x + u)) * ω ^ (dot (v - matMul a b u) x).val * ψ x) := by
        rw [omega_pow_add]; ring

/-- Theorem 3b: Clifford invariance of stabilizer purity under all 25 quadratic-phase MUBs. -/
private lemma purity_quadPhase (a b : ZMod 5) (ψ : F2 → ℂ) :
    purity (quadPhase a b ψ) = purity ψ := by
  unfold purity
  congr 1
  change (∑ u : F2, ∑ v : F2, ‖W (quadPhase a b ψ) u v‖ ^ 4) =
    ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  refine Finset.sum_congr rfl fun u _ => ?_
  have hnorm : ∀ v : F2, ‖W (quadPhase a b ψ) u v‖ ^ 4 = ‖W ψ u (v - matMul a b u)‖ ^ 4 := by
    intro v
    rw [W_quadPhase a b ψ u v, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  simp_rw [hnorm]
  exact Fintype.sum_equiv (Equiv.subRight (matMul a b u))
    (fun v => ‖W ψ u (v - matMul a b u)‖ ^ 4) (fun v => ‖W ψ u v‖ ^ 4) fun _ => rfl

private lemma purity_mubState (a b : ZMod 5) (ψ : F2 → ℂ) :
    purity (mubState a b ψ) = purity ψ := by
  rw [mubState_eq_qft_quadPhase, purity_qft, purity_quadPhase]

private lemma norm_W_mubState_zero (a b : ZMod 5) (ψ : F2 → ℂ) (u : F2) :
    ‖W (mubState a b ψ) 0 u‖ = ‖W ψ u (matMul a b u)‖ := by
  rw [mubState_eq_qft_quadPhase, W_qft, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  rw [neg_zero, W_quadPhase, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  have hmat : (0 : F2) - matMul (-a) (-b) u = matMul a b u := by
    funext i
    fin_cases i <;> simp [matMul] <;> ring
  rw [hmat]

private lemma matMul_bijective (u : F2) (hu : u ≠ 0) :
    Function.Bijective (fun p : ZMod 5 × ZMod 5 => matMul p.1 p.2 u) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [F2]⟩
  intro p q h
  have h0 : p.1 * u 0 + p.2 * u 1 = q.1 * u 0 + q.2 * u 1 := by
    simpa [matMul] using congrFun h 0
  have h1 : p.2 * u 0 + 2 * p.1 * u 1 = q.2 * u 0 + 2 * q.1 * u 1 := by
    simpa [matMul] using congrFun h 1
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hbot
    push Not at hbot
    apply hu
    funext i
    fin_cases i
    · exact hbot.1
    · exact hbot.2
  have hdet_aux : ∀ x y : ZMod 5, (x ≠ 0 ∨ y ≠ 0) → x ^ 2 - 2 * y ^ 2 ≠ 0 := by decide
  have hdet : u 0 ^ 2 - 2 * u 1 ^ 2 ≠ 0 := hdet_aux (u 0) (u 1) hne
  have hda : (u 0 ^ 2 - 2 * u 1 ^ 2) * (p.1 - q.1) = 0 := by
    linear_combination u 0 * h0 - u 1 * h1
  have hdb : (u 0 ^ 2 - 2 * u 1 ^ 2) * (p.2 - q.2) = 0 := by
    linear_combination u 0 * h1 - 2 * u 1 * h0
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpa : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hda).resolve_left hdet)
  have hpb : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdb).resolve_left hdet)
  exact Prod.ext hpa hpb

/-- Theorem 3c: Complete 26-MUB variance lower bound on stabilizer purity. -/
private lemma purity_ge_mub26 (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (1 / 25 : ℝ) * (1 + ((25 * P2 ψ - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5, (25 * P2 (mubState a b ψ) - 1) ^ 2) / 24) ≤ purity ψ := by
  have hW00 := W_zero_zero ψ hψ
  have hu0_lb : 1 + (25 * P2 ψ - 1) ^ 2 / 24 ≤ ∑ v : F2, ‖W ψ 0 v‖ ^ 4 := by
    have hsum2 : ∑ v ∈ Finset.univ.erase (0 : F2), ‖W ψ 0 v‖ ^ 2 = 25 * P2 ψ - 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun v => ‖W ψ 0 v‖ ^ 2) (Finset.mem_univ (0 : F2))
      rw [parseval_W, autocorr_zero, hW00, one_pow] at hsplit
      linarith
    have hcs : (∑ v ∈ Finset.univ.erase (0 : F2), ‖W ψ 0 v‖ ^ 2) ^ 2 ≤
        ((Finset.univ.erase (0 : F2)).card : ℝ) *
          ∑ v ∈ Finset.univ.erase (0 : F2), (‖W ψ 0 v‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsum2, card_univ_erase_zero] at hcs
    have hpow4 : ∀ v : F2, (‖W ψ 0 v‖ ^ 2) ^ 2 = ‖W ψ 0 v‖ ^ 4 := fun v => by ring
    simp_rw [hpow4] at hcs
    have hsplit4 := Finset.add_sum_erase Finset.univ
      (fun v => ‖W ψ 0 v‖ ^ 4) (Finset.mem_univ (0 : F2))
    rw [hW00, one_pow] at hsplit4
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    linarith
  have hmub_slice : ∀ a b : ZMod 5,
      (25 * P2 (mubState a b ψ) - 1) ^ 2 / 24 ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ‖W ψ u (matMul a b u)‖ ^ 4 := by
    intro a b
    have hsum2 : ∑ u ∈ Finset.univ.erase (0 : F2), ‖W ψ u (matMul a b u)‖ ^ 2 =
        25 * P2 (mubState a b ψ) - 1 := by
      have hrew : ∀ u : F2, ‖W ψ u (matMul a b u)‖ ^ 2 = ‖W (mubState a b ψ) 0 u‖ ^ 2 :=
        fun u => by rw [norm_W_mubState_zero]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun u => ‖W (mubState a b ψ) 0 u‖ ^ 2) (Finset.mem_univ (0 : F2))
      rw [parseval_W, autocorr_zero, W_zero_zero _ (isNormalized_mubState a b ψ hψ), one_pow] at hsplit
      have hcongr : (∑ u ∈ Finset.univ.erase (0 : F2), ‖W ψ u (matMul a b u)‖ ^ 2) =
          ∑ u ∈ Finset.univ.erase (0 : F2), ‖W (mubState a b ψ) 0 u‖ ^ 2 :=
        Finset.sum_congr rfl fun u _ => hrew u
      linarith
    have hcs : (∑ u ∈ Finset.univ.erase (0 : F2), ‖W ψ u (matMul a b u)‖ ^ 2) ^ 2 ≤
        ((Finset.univ.erase (0 : F2)).card : ℝ) *
          ∑ u ∈ Finset.univ.erase (0 : F2), (‖W ψ u (matMul a b u)‖ ^ 2) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsum2, card_univ_erase_zero] at hcs
    have hpow4 : ∀ u : F2, (‖W ψ u (matMul a b u)‖ ^ 2) ^ 2 = ‖W ψ u (matMul a b u)‖ ^ 4 :=
      fun u => by ring
    simp_rw [hpow4] at hcs
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    linarith
  have hpartition :
      (∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4) =
        ∑ a : ZMod 5, ∑ b : ZMod 5,
          ∑ u ∈ Finset.univ.erase (0 : F2), ‖W ψ u (matMul a b u)‖ ^ 4 := by
    have hreindex :
        (∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4) =
          ∑ u ∈ Finset.univ.erase (0 : F2),
            ∑ p : ZMod 5 × ZMod 5, ‖W ψ u (matMul p.1 p.2 u)‖ ^ 4 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact (Fintype.sum_equiv (Equiv.ofBijective _ (matMul_bijective u hu0))
        (fun p => ‖W ψ u (matMul p.1 p.2 u)‖ ^ 4) (fun v => ‖W ψ u v‖ ^ 4) fun _ => rfl).symm
    rw [hreindex, Finset.sum_comm, Fintype.sum_prod_type]
  have hrest_lb :
      (∑ a : ZMod 5, ∑ b : ZMod 5, (25 * P2 (mubState a b ψ) - 1) ^ 2) / 24 ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4 := by
    rw [hpartition, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun b _ => hmub_slice a b
  have hpurity_eq :
      purity ψ = (1 / 25 : ℝ) *
        ((∑ v : F2, ‖W ψ 0 v‖ ^ 4) +
          ∑ u ∈ Finset.univ.erase (0 : F2), ∑ v : F2, ‖W ψ u v‖ ^ 4) := by
    unfold purity
    congr 1
    exact (Finset.add_sum_erase Finset.univ
      (fun u => ∑ v : F2, ‖W ψ u v‖ ^ 4) (Finset.mem_univ (0 : F2))).symm
  rw [hpurity_eq]
  linarith

open Classical in
/-- Support 12-13 core: full difference cover, autocorrelation energy < 49/625,
flat across all 26 MUBs with tight 26-MUB variance < 576/25, intermediate entanglement. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    12 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 13 →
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
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 14-15 core: full difference cover, autocorrelation energy < 49/625,
flat across all 26 MUBs with tight 26-MUB variance < 576/25, intermediate entanglement. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    14 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 15 →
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
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1.H2 := by
  classical
  intro h1 h2 ψ hψ h12 h15 hP2 _ hRlo hRhi
  by_cases hQ : (49 / 625 : ℝ) ≤ Q ψ
  · exact le_trans hQ (purity_ge_Q ψ)
  by_cases hMubFlat : ∃ a b : ZMod 5, (37 / 325 : ℝ) ≤ P2 (mubState a b ψ)
  · rcases hMubFlat with ⟨a, b, hab⟩
    rw [← purity_mubState a b ψ]
    exact purity_of_P2_ge (mubState a b ψ) (isNormalized_mubState a b ψ hψ) hab
  by_cases hVar : (576 / 25 : ℝ) ≤ (25 * P2 ψ - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5, (25 * P2 (mubState a b ψ) - 1) ^ 2
  · have hlb := purity_ge_mub26 ψ hψ
    linarith
  push Not at hQ hMubFlat hVar
  have hDiff := diff_cover_of_Q_lt ψ hψ hQ
  by_cases hcard13 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 13
  · exact h1 ψ hψ h12 hcard13 hP2 hQ hDiff hMubFlat hVar hRlo hRhi
  · exact h2 ψ hψ (by omega) h15 hP2 hQ hDiff hMubFlat hVar hRlo hRhi

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1
