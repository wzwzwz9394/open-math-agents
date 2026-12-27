import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1

-- Credits: @derek1403 (R1 support-size split), @justinehler (Fourier, Gowers-U2, 26-MUB
-- symplectic spread, and bipartite partial-trace purity infrastructure from R1.H2.R1 and
-- R1.H2.R1.H1.R1), and Tomas Correia (Zenodo 25349492, Dec 2026, Theorem 3 global variance
-- bound for conditional-stabilizer / cubic-phase states).
--
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H3 (16 <= |supp psi| <= 25):
-- 1. Proves the exact Gowers-U2 / autocorrelation decomposition of stabilizer purity
--    purity psi = Q(psi) + sum_{u != 0, h != 0} |ac(g_u, h)|^2, discharging all dense states
--    with Q(psi) >= 49/625 or P2(psi) >= 37/325.
-- 2. Proves the difference-set fullness theorem (Q >= 1/12 > 49/625 whenever any nonzero shift
--    has zero autocorrelation).
-- 3. Constructs the complete 26-MUB symplectic spread over F2 = (ZMod 5)^2, proves Clifford
--    invariance purity (mubState a b psi) = purity psi and the 26-MUB variance lower bound,
--    discharging all dense states with P2(mubState a b psi) >= 37/325 or 26-MUB variance >= 576/25.
-- 4. Proves the bipartite partial-trace Schmidt purity identity and disjoint-slice lower bound,
--    discharging both strongly entangled (subPurity <= 32/125) and weakly entangled
--    (subPurity >= 13/25) dense states.
-- 5. Formalizes Correia Theorem 3 (global variance bound, both kappa = 0 and kappa != 0, in
--    both coordinate orientations via coordinate-swap invariance): every normalized
--    conditional-stabilizer / cubic-phase state
--      psi(x, y) = (1/5) * g(x) * omega^(kappa * y^3 + A(x) * y^2 + B(x) * y)
--    (or the coordinate-swapped form in x and y) satisfies purity psi >= 49/625, completely
--    discharging all conditional-stabilizer states and the Donahue / Alltop cubic-phase family.
-- 6. Splits the remaining ultra-tight, non-conditional-stabilizer dense core into:
--    * H1: sub-extremal dense core (16 <= |supp psi| <= 18);
--    * H2: extremal dense core (19 <= |supp psi| <= 25).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private lemma pair_zero : pair 0 0 = (0 : F2) := by
  funext i; fin_cases i <;> rfl

private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl

private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private lemma pair_inj {a b c d : ZMod 5} (h : pair a b = pair c d) : a = c ∧ b = d :=
  ⟨congrFun h 0, congrFun h 1⟩

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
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

private lemma parseval_zmod (h : ZMod 5 → ℂ) :
    (∑ v : ZMod 5, ‖∑ a : ZMod 5, h a * ω ^ (v * a).val‖ ^ 2) = 5 * ∑ a : ZMod 5, ‖h a‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  simp_rw [hnorm]
  calc (∑ v : ZMod 5, (∑ a : ZMod 5, h a * ω ^ (v * a).val) *
          star (∑ b : ZMod 5, h b * ω ^ (v * b).val))
      = ∑ v : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
          h a * star (h b) * ω ^ (v * (a - b)).val := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul]
        have hsub : v * a + -(v * b) = v * (a - b) := by ring
        calc h a * ω ^ (v * a).val * (star (ω ^ (v * b).val) * star (h b))
            = h a * star (h b) * (ω ^ (v * a).val * ω ^ (-(v * b)).val) := by
              rw [star_omega_pow]; ring
          _ = h a * star (h b) * ω ^ (v * (a - b)).val := by
              rw [← omega_pow_add, hsub]
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, h a * star (h b) * (∑ v : ZMod 5, ω ^ (v * (a - b)).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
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

private noncomputable def subPurity (ψ : F2 → ℂ) : ℝ :=
  ∑ a : ZMod 5, ∑ a' : ZMod 5,
    ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2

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

private lemma sum_W_sq_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 2) = 25 := by
  simp_rw [parseval_W]
  rw [← Finset.mul_sum, autocorr_sum ψ hψ, mul_one]

/-- Theorem 1a: Fourier transform of autocorrelation `ac g` equals `|g_hat(v)|^2`. -/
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

private lemma purity_ge_Q (ψ : F2 → ℂ) : Q ψ ≤ purity ψ := by
  rw [purity_eq_gowers ψ]
  have hnn : 0 ≤ ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
      ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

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

/-- Theorem 2: Difference-set fullness theorem. -/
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

/-! ### Part 3: Complete 26-MUB symplectic spread and variance lower bound -/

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

/-- Theorem 3: Complete 26-MUB variance lower bound on stabilizer purity. -/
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

/-! ### Part 4: Bipartite partial-trace Schmidt purity lower bound -/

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
      intro v0
      unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair u0 0)) * ω ^ (dot (pair v0 0) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair (p.1 + u0) p.2)) * ω ^ (v0 * p.1).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair u0 0 = pair (x 0 + u0) (x 1) := by
          conv_lhs => rw [← hx]
          rw [pair_add, add_zero]
        have hdot : dot (pair v0 0) x = v0 * x 0 := by
          simp [dot, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]
    exact parseval_zmod _
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft a)
    (fun u0 => ‖∑ b : ZMod 5, star (ψ (pair (a + u0) b)) * ψ (pair a b)‖ ^ 2)
    (fun a' => ‖∑ b : ZMod 5, star (ψ (pair a' b)) * ψ (pair a b)‖ ^ 2)
    fun _ => rfl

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
      intro v1
      unfold W
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + pair 0 u1)) * ω ^ (dot (pair 0 v1) x).val * ψ x)
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ (pair p.1 (p.2 + u1))) * ω ^ (v1 * p.2).val * ψ (pair p.1 p.2))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      · intro x
        have hx : pair (x 0) (x 1) = x := pair_eta x
        have hadd : x + pair 0 u1 = pair (x 0) (x 1 + u1) := by
          conv_lhs => rw [← hx]
          rw [pair_add, add_zero]
        have hdot : dot (pair 0 v1) x = v1 * x 1 := by
          simp [dot, Fin.sum_univ_two, pair]
        simp only [f2Equiv, Equiv.coe_fn_mk, hadd, hdot, hx]
    simp_rw [hrew]
    exact parseval_zmod _
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  congr 1
  have hreindex :
      (∑ u1 : ZMod 5, ∑ b : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2) =
        ∑ b : ZMod 5, ∑ b' : ZMod 5,
          ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Fintype.sum_equiv (Equiv.addLeft b)
      (fun u1 => ‖∑ a : ZMod 5, star (ψ (pair a (b + u1))) * ψ (pair a b)‖ ^ 2)
      (fun b' => ‖∑ a : ZMod 5, star (ψ (pair a b')) * ψ (pair a b)‖ ^ 2)
      fun _ => rfl
  rw [hreindex]
  apply Complex.ofReal_injective
  have hnorm : ∀ w : ℂ, ((‖w‖ : ℝ) : ℂ) ^ 2 = w * star w := fun w => by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold subPurity
  push_cast
  simp_rw [hnorm]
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
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul, star_star]
    ring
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
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [star_mul, star_star]
    ring
  rw [hexpL, hexpR]
  calc (∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)))
      = ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5, ∑ a' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) :=
        Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ a' : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a : ZMod 5, ∑ a' : ZMod 5, ∑ b : ZMod 5, ∑ b' : ZMod 5,
          star (ψ (pair a b')) * ψ (pair a b) * ψ (pair a' b') * star (ψ (pair a' b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

private def emb1 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair p.1 0, pair p.2 0)
  inj' p q h := by
    have h1 := (pair_inj (congrArg Prod.fst h)).1
    have h2 := (pair_inj (congrArg Prod.snd h)).1
    ext <;> assumption

private def emb2 : ZMod 5 × ZMod 5 ↪ F2 × F2 where
  toFun p := (pair 0 p.1, pair 0 p.2)
  inj' p q h := by
    have h1 := (pair_inj (congrArg Prod.fst h)).2
    have h2 := (pair_inj (congrArg Prod.snd h)).2
    ext <;> assumption

private lemma emb1_apply (p : ZMod 5 × ZMod 5) : emb1 p = (pair p.1 0, pair p.2 0) := rfl
private lemma emb2_apply (p : ZMod 5 × ZMod 5) : emb2 p = (pair 0 p.1, pair 0 p.2) := rfl

/-- Theorem 4: Bipartite entanglement purity lower bound on stabilizer purity. -/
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
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    decide
  have hS1_card : S1.card = 24 := by rw [Finset.card_map, hE0_card]
  have hS2_card : S2.card = 24 := by rw [Finset.card_map, hE0_card]
  have h0_not_S1 : (0, 0) ∉ S1 := by
    simp only [S1, E0, Finset.mem_map, Finset.mem_erase, emb1_apply]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩
    apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 0; simpa [pair] using this
    ext <;> assumption
  have h0_not_S2 : (0, 0) ∉ S2 := by
    simp only [S2, E0, Finset.mem_map, Finset.mem_erase, emb2_apply]
    rintro ⟨⟨a, b⟩, ⟨hne, _⟩, h⟩
    apply hne
    have h1 : a = 0 := by have := congrFun (congrArg Prod.fst h) 1; simpa [pair] using this
    have h2 : b = 0 := by have := congrFun (congrArg Prod.snd h) 1; simpa [pair] using this
    ext <;> assumption
  have hdisj_S1_S2 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, E0, Finset.mem_map, Finset.mem_erase, emb1_apply, emb2_apply] at hx1 hx2
    rcases hx1 with ⟨⟨a, b⟩, ⟨hne, _⟩, rfl⟩
    rcases hx2 with ⟨⟨c, d⟩, _, h⟩
    apply hne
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
      (∑ p : F2 × F2, f p) =
        f (0, 0) + (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) + ∑ p ∈ Srest, f p := by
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
      rw [emb1_apply, pair_zero]
      exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb1 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]
      exact sum_W_slice1 ψ
    linarith
  have hS2_sum2 : ∑ p ∈ S2, f2 p = 5 * subPurity ψ - 1 := by
    rw [Finset.sum_map]
    have hadd := Finset.add_sum_erase Finset.univ (fun q : ZMod 5 × ZMod 5 => f2 (emb2 q))
      (Finset.mem_univ (0, 0))
    have h0 : f2 (emb2 (0, 0)) = 1 := by
      rw [emb2_apply, pair_zero]
      exact hf00_2
    have htot : ∑ q : ZMod 5 × ZMod 5, f2 (emb2 q) = 5 * subPurity ψ := by
      rw [Fintype.sum_prod_type]
      exact sum_W_slice2 ψ
    linarith
  have htot2 : ∑ p : F2 × F2, f2 p = 25 := by
    rw [Fintype.sum_prod_type]
    exact sum_W_sq_total ψ hψ
  have hSrest_sum2 : ∑ p ∈ Srest, f2 p = 26 - 10 * subPurity ψ := by
    have hs := hsplit_sum f2
    linarith
  have hpow4 : ∀ p : F2 × F2, f2 p ^ 2 = f4 p := fun p => by simp only [f2, f4]; ring
  have hcs1 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S1, f4 p := by
    have hcs : (∑ p ∈ S1, f2 p) ^ 2 ≤ (S1.card : ℝ) * ∑ p ∈ S1, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hS1_sum2, hS1_card] at hcs
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    exact hcs
  have hcs2 : (5 * subPurity ψ - 1) ^ 2 ≤ 24 * ∑ p ∈ S2, f4 p := by
    have hcs : (∑ p ∈ S2, f2 p) ^ 2 ≤ (S2.card : ℝ) * ∑ p ∈ S2, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hS2_sum2, hS2_card] at hcs
    have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [h24] at hcs
    exact hcs
  have hcsR : (26 - 10 * subPurity ψ) ^ 2 ≤ 576 * ∑ p ∈ Srest, f4 p := by
    have hcs : (∑ p ∈ Srest, f2 p) ^ 2 ≤ (Srest.card : ℝ) * ∑ p ∈ Srest, f2 p ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp_rw [hpow4] at hcs
    rw [hSrest_sum2, hSrest_card] at hcs
    have h576 : ((576 : ℕ) : ℝ) = 576 := by norm_num
    rw [h576] at hcs
    exact hcs
  have hpurity_eq : purity ψ = (1 / 25 : ℝ) * ∑ p : F2 × F2, f4 p := by
    rw [purity, Fintype.sum_prod_type]
    exact congrArg ((1 / 25 : ℝ) * ·)
      (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [f4, W])
  rw [hpurity_eq, hsplit_sum f4, hf00_4]
  linarith

private lemma purity_of_subPurity_le (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hR : subPurity ψ ≤ (32 / 125 : ℝ)) : (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_subPurity ψ hψ
  have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
      (325 * (5 * subPurity ψ - 1 - 7 / 25) ^ 2 - 418 * (5 * subPurity ψ - 1 - 7 / 25) + 37 / 25) /
        (625 * 144) := by ring
  have hsq : 0 ≤ (5 * subPurity ψ - 1 - 7 / 25) ^ 2 := sq_nonneg _
  linarith

private lemma purity_of_subPurity_ge (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hR : (13 / 25 : ℝ) ≤ subPurity ψ) : (49 / 625 : ℝ) ≤ purity ψ := by
  have hlb := purity_ge_of_subPurity ψ hψ
  have halg : (1 / 25 : ℝ) * (1 + (5 * subPurity ψ - 1) ^ 2 / 12 +
      (26 - 10 * subPurity ψ) ^ 2 / 576) - 49 / 625 =
      (325 * (5 * subPurity ψ - 1 - 8 / 5) ^ 2 + 440 * (5 * subPurity ψ - 1 - 8 / 5) + 16) /
        (625 * 144) := by ring
  have hsq : 0 ≤ (5 * subPurity ψ - 1 - 8 / 5) ^ 2 := sq_nonneg _
  linarith

/-! ### Part 5: Correia Theorem 3 (Global variance bound for conditional-stabilizer / cubic-phase states) -/

private lemma sum_sq_le_sq_sum_nonneg {α : Type*} (T : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ T, 0 ≤ w x) :
    ∑ x ∈ T, w x ^ 2 ≤ (∑ x ∈ T, w x) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hws : ∀ x ∈ s, 0 ≤ w x := fun x hx => hw x (Finset.mem_insert_of_mem hx)
    have hsum_nn : 0 ≤ ∑ x ∈ s, w x := Finset.sum_nonneg hws
    have hih := ih hws
    nlinarith [mul_nonneg hwa hsum_nn]

/-- Histogram Parseval lower bound over `ZMod 5` for nonnegative weights on any subset `I`. -/
private lemma parseval_histogram (I : Finset (ZMod 5)) (w : ZMod 5 → ℝ)
    (hw : ∀ x ∈ I, 0 ≤ w x) (F : ZMod 5 → ZMod 5) :
    5 * (∑ x ∈ I, w x ^ 2) - (∑ x ∈ I, w x) ^ 2 ≤
      ∑ s ∈ Finset.univ.erase (0 : ZMod 5), ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2 := by
  let h : ZMod 5 → ℂ := fun r => ∑ x ∈ I.filter (fun x => F x = r), (w x : ℂ)
  have hrew : ∀ s : ZMod 5,
      (∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val) = ∑ r : ZMod 5, h r * ω ^ (s * r).val := by
    intro s
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := (Finset.univ : Finset (ZMod 5)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [h]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have htot : ∑ s : ZMod 5, ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2 =
      5 * ∑ r : ZMod 5, ‖h r‖ ^ 2 := by
    simp_rw [hrew]
    exact parseval_zmod h
  have hs0 : ‖∑ x ∈ I, (w x : ℂ) * ω ^ ((0 : ZMod 5) * F x).val‖ ^ 2 = (∑ x ∈ I, w x) ^ 2 := by
    have heq : (∑ x ∈ I, (w x : ℂ) * ω ^ ((0 : ZMod 5) * F x).val) = ((∑ x ∈ I, w x : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg hw)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun s : ZMod 5 => ‖∑ x ∈ I, (w x : ℂ) * ω ^ (s * F x).val‖ ^ 2) (Finset.mem_univ (0 : ZMod 5))
  rw [hs0, htot] at hsplit
  have hhr_ge : ∑ x ∈ I, w x ^ 2 ≤ ∑ r : ZMod 5, ‖h r‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := F) (t := (Finset.univ : Finset (ZMod 5)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun r _ => ?_
    have hreal : h r = ((∑ x ∈ I.filter (fun x => F x = r), w x : ℝ) : ℂ) := by
      dsimp only [h]; push_cast; rfl
    have hnn : 0 ≤ ∑ x ∈ I.filter (fun x => F x = r), w x :=
      Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact sum_sq_le_sq_sum_nonneg _ w fun x hx => hw x (Finset.mem_filter.mp hx).1
  linarith

/-- Symmetry of the fourth-order autocorrelation `ac (fun x => star (ψ (x + u)) * ψ x) h` in `(u, h)`. -/
private lemma ac_psi_symm (ψ : F2 → ℂ) (u h : F2) :
    ac (fun x => star (ψ (x + u)) * ψ x) h = ac (fun x => star (ψ (x + h)) * ψ x) u := by
  unfold ac
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  have hadd : x + h + u = x + u + h := by abel
  rw [star_mul, star_mul, star_star, star_star, hadd]
  ring

private lemma star_prod4_phase (a b : ℂ) (e₁ e₂ e₃ e₄ : ZMod 5) :
    star ((1 / 5 : ℂ) * a * ω ^ e₁.val) * ((1 / 5 : ℂ) * a * ω ^ e₂.val) *
      star (star ((1 / 5 : ℂ) * b * ω ^ e₃.val) * ((1 / 5 : ℂ) * b * ω ^ e₄.val)) =
    (1 / 625 : ℂ) * (((‖b‖ ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) *
      ω ^ (-e₁ + e₂ + e₃ - e₄).val := by
  have hstar15 : star (1 / 5 : ℂ) = (1 / 5 : ℂ) := by norm_num
  have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [star_mul, star_star, hstar15, star_omega_pow, neg_neg]
  have hsub : -e₁ + e₂ + e₃ - e₄ = -e₁ + e₂ + e₃ + -e₄ := by ring
  calc (ω ^ (-e₁).val * (star a * (1 / 5 : ℂ)) * ((1 / 5 : ℂ) * a * ω ^ e₂.val)) *
        (ω ^ (-e₄).val * (star b * (1 / 5 : ℂ)) * ((1 / 5 : ℂ) * b * ω ^ e₃.val))
      = (1 / 625 : ℂ) * ((star b * b) * (star a * a)) *
          (ω ^ (-e₁).val * ω ^ e₂.val * ω ^ e₃.val * ω ^ (-e₄).val) := by ring
    _ = (1 / 625 : ℂ) * (((‖b‖ ^ 2 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ)) *
          ω ^ (-e₁ + e₂ + e₃ - e₄).val := by
        rw [ha, hb, ← omega_pow_add, ← omega_pow_add, ← omega_pow_add, hsub]

private lemma moment_fourth_ge_cube (ρ : ZMod 5 → ℝ) (hnn : ∀ x, 0 ≤ ρ x)
    (hsum : ∑ x : ZMod 5, ρ x = 5) (V : ℝ) (hsum2 : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V))
    (hV : 0 ≤ V) :
    (1 + V) ^ 3 ≤ (1 / 5 : ℝ) * ∑ x : ZMod 5, ρ x ^ 4 := by
  have h1 : (∑ x : ZMod 5, ρ x ^ 2) ^ 2 ≤ (∑ x : ZMod 5, ρ x) * (∑ x : ZMod 5, ρ x ^ 3) := by
    have h0 : 0 ≤ ∑ x : ZMod 5, ∑ y : ZMod 5, ρ x * ρ y * (ρ x - ρ y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hnn x) (hnn y)) (sq_nonneg _)
    have hexp : (∑ x : ZMod 5, ∑ y : ZMod 5, ρ x * ρ y * (ρ x - ρ y) ^ 2) =
        2 * (∑ x : ZMod 5, ρ x) * (∑ x : ZMod 5, ρ x ^ 3) - 2 * (∑ x : ZMod 5, ρ x ^ 2) ^ 2 := by
      have hterm : ∀ x y : ZMod 5,
          ρ x * ρ y * (ρ x - ρ y) ^ 2 = ρ x ^ 3 * ρ y - 2 * (ρ x ^ 2 * ρ y ^ 2) + ρ x * ρ y ^ 3 :=
        fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have h2 : (∑ x : ZMod 5, ρ x ^ 3) ^ 2 ≤ (∑ x : ZMod 5, ρ x ^ 2) * (∑ x : ZMod 5, ρ x ^ 4) := by
    have h0 : 0 ≤ ∑ x : ZMod 5, ∑ y : ZMod 5, ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    have hexp : (∑ x : ZMod 5, ∑ y : ZMod 5, ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2) =
        2 * (∑ x : ZMod 5, ρ x ^ 2) * (∑ x : ZMod 5, ρ x ^ 4) - 2 * (∑ x : ZMod 5, ρ x ^ 3) ^ 2 := by
      have hterm : ∀ x y : ZMod 5,
          ρ x ^ 2 * ρ y ^ 2 * (ρ x - ρ y) ^ 2 =
            ρ x ^ 4 * ρ y ^ 2 - 2 * (ρ x ^ 3 * ρ y ^ 3) + ρ x ^ 2 * ρ y ^ 4 :=
        fun x y => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  rw [hsum, hsum2] at h1
  rw [hsum2] at h2
  have h1' : 5 * (1 + V) ^ 2 ≤ ∑ x : ZMod 5, ρ x ^ 3 := by nlinarith
  have hpos : 0 < 5 * (1 + V) := by linarith
  have hsq : (5 * (1 + V) ^ 2) ^ 2 ≤ (∑ x : ZMod 5, ρ x ^ 3) ^ 2 := by nlinarith
  nlinarith

private lemma condStabX_Q_lb (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (ρ : ZMod 5 → ℝ) (V : ℝ)
    (hnorm_ψ : ∀ x : F2, ‖ψ x‖ ^ 2 = (1 / 25 : ℝ) * ρ (x 0))
    (hρ2_sum : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V)) :
    49 - 2 * V + (23 / 2 : ℝ) * V ^ 2 ≤ 625 * Q ψ := by
  have hautocorr_vert : ∀ s : ZMod 5, autocorr ψ (pair 0 s) = (1 + V) / 25 := by
    intro s
    unfold autocorr
    simp_rw [hnorm_ψ]
    have h0 : ∀ x : F2, (x + pair 0 s) 0 = x 0 := fun x => by simp [pair]
    simp_rw [h0]
    rw [Fintype.sum_equiv f2Equiv
      (fun x => (1 / 25 : ℝ) * ρ (x 0) * ((1 / 25 : ℝ) * ρ (x 0)))
      (fun p : ZMod 5 × ZMod 5 => (1 / 625 : ℝ) * ρ p.1 ^ 2) (fun x => by simp [f2Equiv]; ring),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hρ2_sum]
    ring
  have hP2_eq : P2 ψ = (1 + V) / 25 := by
    rw [← autocorr_zero, ← pair_zero, hautocorr_vert 0]
  let VertNz : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  let NonVert : Finset F2 := Finset.univ.filter fun u : F2 => u 0 ≠ 0
  have hinj : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVert_card : VertNz.card = 4 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5]
  have hdisj : Disjoint VertNz NonVert := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp hu2).2 rfl
  have hunion : Finset.univ.erase (0 : F2) = VertNz ∪ NonVert := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      VertNz, NonVert, Finset.mem_image, Finset.mem_filter, true_and]
    constructor
    · intro hu0
      by_cases h0 : u 0 = 0
      · left
        refine ⟨u 1, ?_, ?_⟩
        · intro h1; apply hu0; funext i; fin_cases i <;> assumption
        · rw [← h0, pair_eta]
      · exact Or.inr h0
    · rintro (⟨s, hs0, rfl⟩ | h0)
      · intro h; exact hs0 (pair_inj (h.trans pair_zero.symm)).2
      · intro h; rw [h] at h0; exact h0 rfl
  have hNonVert_card : NonVert.card = 20 := by
    have h := card_univ_erase_zero
    rw [hunion, Finset.card_union_of_disjoint hdisj, hVert_card] at h
    omega
  have hVert_sum1 : ∑ u ∈ VertNz, autocorr ψ u = 4 * ((1 + V) / 25) := by
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 5), autocorr ψ (pair 0 s) =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod 5), ((1 + V) / 25) :=
      Finset.sum_congr rfl fun s _ => hautocorr_vert s
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    norm_num
  have hVert_sum2 : ∑ u ∈ VertNz, autocorr ψ u ^ 2 = 4 * ((1 + V) / 25) ^ 2 := by
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 5), autocorr ψ (pair 0 s) ^ 2 =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod 5), ((1 + V) / 25) ^ 2 :=
      Finset.sum_congr rfl fun s _ => by rw [hautocorr_vert s]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    norm_num
  have hNonVert_sum1 : ∑ u ∈ NonVert, autocorr ψ u = (4 - V) / 5 := by
    have htot := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
    rw [autocorr_zero, autocorr_sum ψ hψ, hP2_eq, hunion, Finset.sum_union hdisj, hVert_sum1] at htot
    linarith
  have hcs : (∑ u ∈ NonVert, autocorr ψ u) ^ 2 ≤
      (NonVert.card : ℝ) * ∑ u ∈ NonVert, autocorr ψ u ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hNonVert_sum1, hNonVert_card] at hcs
  have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [h20] at hcs
  have hQeq : Q ψ = P2 ψ ^ 2 + 2 * ((∑ u ∈ VertNz, autocorr ψ u ^ 2) +
      ∑ u ∈ NonVert, autocorr ψ u ^ 2) := by
    unfold Q; rw [hunion, Finset.sum_union hdisj]
  rw [hQeq, hP2_eq, hVert_sum2]
  nlinarith

private lemma condStabX_case_zero (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (V : ℝ)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ ((0 : ZMod 5) * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (hρ_sum : ∑ x : ZMod 5, ‖g x‖ ^ 2 = 5)
    (hρ2_sum : ∑ x : ZMod 5, (‖g x‖ ^ 2) ^ 2 = 5 * (1 + V))
    (hV_nn : 0 ≤ V) :
    4 * ((1 + V) ^ 3 - (1 + V) ^ 2) ≤ 625 * (purity ψ - Q ψ) := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  let VSet : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  have hinjV : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVsub : VSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; exact (Finset.mem_erase.mp hs).1 (pair_inj (h0.trans pair_zero.symm)).2
  have hdrop : ∑ u ∈ VSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
      purity ψ - Q ψ := by
    rw [purity_eq_gowers ψ, add_sub_cancel_left]
    refine le_trans (Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ => sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hac_vert : ∀ s t : ZMod 5,
      ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t) =
        (1 / 125 : ℂ) * ∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val := by
    intro s t
    unfold ac
    rw [Fintype.sum_equiv f2Equiv
      (fun X => star (ψ (X + pair 0 t + pair 0 s)) * ψ (X + pair 0 t) *
        star (star (ψ (X + pair 0 s)) * ψ X))
      (fun p : ZMod 5 × ZMod 5 =>
        (1 / 625 : ℂ) * ((ρ p.1 ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A p.1).val)]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    · intro X
      have hX1 : (X + pair 0 s) 0 = X 0 ∧ (X + pair 0 s) 1 = X 1 + s := by simp [pair]
      have hX2 : (X + pair 0 t) 0 = X 0 ∧ (X + pair 0 t) 1 = X 1 + t := by simp [pair]
      have hX3 : (X + pair 0 t + pair 0 s) 0 = X 0 ∧ (X + pair 0 t + pair 0 s) 1 = X 1 + t + s := by
        simp [pair]
      rw [hform (X + pair 0 t + pair 0 s), hform (X + pair 0 t), hform (X + pair 0 s), hform X]
      rw [hX1.1, hX1.2, hX2.1, hX2.2, hX3.1, hX3.2]
      rw [star_prod4_phase]
      have hexp :
          -(0 * (X 1 + t + s) ^ 3 + A (X 0) * (X 1 + t + s) ^ 2 + B (X 0) * (X 1 + t + s)) +
          (0 * (X 1 + t) ^ 3 + A (X 0) * (X 1 + t) ^ 2 + B (X 0) * (X 1 + t)) +
          (0 * (X 1 + s) ^ 3 + A (X 0) * (X 1 + s) ^ 2 + B (X 0) * (X 1 + s)) -
          (0 * (X 1) ^ 3 + A (X 0) * (X 1) ^ 2 + B (X 0) * (X 1)) =
          (-2 * s * t) * A (X 0) := by ring
      rw [hexp]
      simp only [f2Equiv, Equiv.coe_fn_mk, ρ]
      push_cast; ring
  have hinner_s : ∀ s ∈ Finset.univ.erase (0 : ZMod 5),
      (1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 4) - (1 + V) ^ 2 ≤
        625 * ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 := by
    intro s hs
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    have h2s0 : (-2 : ZMod 5) * s ≠ 0 := by
      have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact mul_ne_zero hm2 hs0
    have hterm : ∀ t : ZMod 5,
        625 * ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 =
          (1 / 25 : ℝ) * ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val‖ ^ 2 := by
      intro t
      rw [hac_vert s t, norm_mul, mul_pow]
      have h125 : ‖(1 / 125 : ℂ)‖ ^ 2 = (1 / 15625 : ℝ) := by norm_num
      rw [h125]
      ring
    rw [Finset.mul_sum (a := (625 : ℝ)), Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum]
    have hbij :
        (∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ ((-2 * s * t) * A x).val‖ ^ 2) =
        ∑ r ∈ Finset.univ.erase (0 : ZMod 5),
          ‖∑ x : ZMod 5, ((ρ x ^ 2 : ℝ) : ℂ) * ω ^ (r * A x).val‖ ^ 2 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      refine Finset.sum_bij (fun t _ => (-2 * s) * t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        exact Finset.mem_erase.mpr ⟨mul_ne_zero h2s0 (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩
      · intro t₁ _ t₂ _ h; exact mul_left_cancel₀ h2s0 h
      · intro r hr
        refine ⟨(-2 * s)⁻¹ * r,
          Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero h2s0) (Finset.mem_erase.mp hr).1, Finset.mem_univ _⟩,
          ?_⟩
        rw [← mul_assoc, mul_inv_cancel₀ h2s0, one_mul]
    rw [hbij]
    have hhist := parseval_histogram Finset.univ (fun x => ρ x ^ 2) (fun _ _ => sq_nonneg _) A
    have hpow4 : (∑ x : ZMod 5, (ρ x ^ 2) ^ 2) = ∑ x : ZMod 5, ρ x ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hpow4, hρ2_sum] at hhist
    linarith
  have hsum_V : 4 * ((1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 4) - (1 + V) ^ 2) ≤
      625 * (purity ψ - Q ψ) := by
    have hsum_le : ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
        ((1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 4) - (1 + V) ^ 2) ≤
        ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          625 * ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
            ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 :=
      Finset.sum_le_sum hinner_s
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card 5, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
    have hrew : (∑ u ∈ VSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod 5), ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair 0 t)‖ ^ 2 := by
      rw [Finset.sum_image hinjV]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_image hinjV
    have h4 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hsum_le
    linarith
  have hmom := moment_fourth_ge_cube ρ (fun _ => sq_nonneg _) hρ_sum V hρ2_sum hV_nn
  linarith

private lemma condStabX_ac_mixed (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (s : ZMod 5) (hs : s ≠ 0) (τ t : ZMod 5) :
    ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t) =
      (1 / 125 : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod 5 => 3 * κ * t + A (x + τ) - A x = 0),
        ((‖g x‖ ^ 2 * ‖g (x + τ)‖ ^ 2 : ℝ) : ℂ) *
          ω ^ (s * (-3 * κ * t ^ 2 - 2 * t * A (x + τ) - (B (x + τ) - B x))).val := by
  unfold ac
  rw [Fintype.sum_equiv f2Equiv
    (fun X => star (ψ (X + pair τ t + pair 0 s)) * ψ (X + pair τ t) *
      star (star (ψ (X + pair 0 s)) * ψ X))
    (fun p : ZMod 5 × ZMod 5 =>
      (1 / 625 : ℂ) * ((‖g p.1‖ ^ 2 * ‖g (p.1 + τ)‖ ^ 2 : ℝ) : ℂ) *
        ω ^ (-(3 * κ * s ^ 2 * t + s ^ 2 * (A (p.1 + τ) - A p.1)) +
          s * (-3 * κ * t ^ 2 - 2 * t * A (p.1 + τ) - (B (p.1 + τ) - B p.1))).val *
        ω ^ (p.2 * (-2 * s * (3 * κ * t + A (p.1 + τ) - A p.1))).val)]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_omega_zmod]
    have hiff : ∀ x : ZMod 5,
        (-2 * s * (3 * κ * t + A (x + τ) - A x) = 0) ↔
          (3 * κ * t + A (x + τ) - A x = 0) := by
      intro x
      have hm2 : (-2 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have h2s : (-2 : ZMod 5) * s ≠ 0 := mul_ne_zero hm2 hs
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left h2s, fun h => by rw [h, mul_zero]⟩
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 3 * κ * t + A (x + τ) - A x = 0
    · have hx' : -2 * s * (3 * κ * t + A (x + τ) - A x) = 0 := (hiff x).mpr hx
      rw [if_pos hx', if_pos hx]
      have hs2 : -(3 * κ * s ^ 2 * t + s ^ 2 * (A (x + τ) - A x)) = 0 := by
        linear_combination -s ^ 2 * hx
      rw [hs2, zero_add]
      ring
    · have hx' : ¬ (-2 * s * (3 * κ * t + A (x + τ) - A x) = 0) := mt (hiff x).mp hx
      rw [if_neg hx', if_neg hx, mul_zero]
  · intro X
    have hX1 : (X + pair 0 s) 0 = X 0 ∧ (X + pair 0 s) 1 = X 1 + s := by simp [pair]
    have hX2 : (X + pair τ t) 0 = X 0 + τ ∧ (X + pair τ t) 1 = X 1 + t := by simp [pair]
    have hX3 : (X + pair τ t + pair 0 s) 0 = X 0 + τ ∧ (X + pair τ t + pair 0 s) 1 = X 1 + t + s := by
      simp [pair]
    rw [hform (X + pair τ t + pair 0 s), hform (X + pair τ t), hform (X + pair 0 s), hform X]
    rw [hX1.1, hX1.2, hX2.1, hX2.2, hX3.1, hX3.2]
    rw [star_prod4_phase]
    have hexp :
        -(κ * (X 1 + t + s) ^ 3 + A (X 0 + τ) * (X 1 + t + s) ^ 2 + B (X 0 + τ) * (X 1 + t + s)) +
        (κ * (X 1 + t) ^ 3 + A (X 0 + τ) * (X 1 + t) ^ 2 + B (X 0 + τ) * (X 1 + t)) +
        (κ * (X 1 + s) ^ 3 + A (X 0) * (X 1 + s) ^ 2 + B (X 0) * (X 1 + s)) -
        (κ * (X 1) ^ 3 + A (X 0) * (X 1) ^ 2 + B (X 0) * (X 1)) =
        (-(3 * κ * s ^ 2 * t + s ^ 2 * (A (X 0 + τ) - A (X 0))) +
          s * (-3 * κ * t ^ 2 - 2 * t * A (X 0 + τ) - (B (X 0 + τ) - B (X 0)))) +
        X 1 * (-2 * s * (3 * κ * t + A (X 0 + τ) - A (X 0))) := by ring
    rw [hexp, omega_pow_add]
    simp only [f2Equiv, Equiv.coe_fn_mk]
    push_cast; ring

private lemma condStabX_case_nz (ψ : F2 → ℂ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5) (hκ : κ ≠ 0) (V : ℝ)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val)
    (hρ_sum : ∑ x : ZMod 5, ‖g x‖ ^ 2 = 5)
    (hρ2_sum : ∑ x : ZMod 5, (‖g x‖ ^ 2) ^ 2 = 5 * (1 + V))
    (hVlt : V < (4 / 23 : ℝ)) :
    (441 / 200 : ℝ) * V - (1 / 2 : ℝ) * V ^ 2 ≤ 625 * (purity ψ - Q ψ) := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  have hρ_nn : ∀ x : ZMod 5, 0 ≤ ρ x := fun x => sq_nonneg _
  let VSet : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun s => pair 0 s)
  let NVSet : Finset F2 := Finset.univ.filter fun u : F2 => u 0 ≠ 0
  have hinjV : Set.InjOn (fun s : ZMod 5 => pair 0 s) ↑(Finset.univ.erase (0 : ZMod 5)) :=
    fun s _ t _ h => (pair_inj h).2
  have hVsub : VSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu; rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; exact (Finset.mem_erase.mp hs).1 (pair_inj (h0.trans pair_zero.symm)).2
  have hNVsub : NVSet ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0; rw [h0] at hu; exact (Finset.mem_filter.mp hu).2 rfl
  have hdisj_VNV : Disjoint VSet NVSet := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp h2).2 rfl
  have hdouble :
      2 * (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) ≤
        purity ψ - Q ψ := by
    rw [purity_eq_gowers ψ, add_sub_cancel_left]
    have h1 : ∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
        ∑ u ∈ VSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hNVsub fun _ _ _ => sq_nonneg _
    have h2 : ∑ u ∈ NVSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 ≤
        ∑ u ∈ NVSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hVsub fun _ _ _ => sq_nonneg _
    have hsym : ∑ u ∈ NVSet, ∑ h ∈ VSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 =
        ∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h _ => ?_
      rw [ac_psi_symm]
    have hunion_le : (∑ u ∈ VSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) +
        (∑ u ∈ NVSet, ∑ h ∈ Finset.univ.erase (0 : F2), ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) ≤
        ∑ u ∈ Finset.univ.erase (0 : F2), ∑ h ∈ Finset.univ.erase (0 : F2),
          ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2 := by
      rw [← Finset.sum_union hdisj_VNV]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hVsub hNVsub)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let H : ZMod 5 → ZMod 5 → ℝ := fun τ x => ρ x * ρ (x + τ)
  have hH_nn : ∀ τ x : ZMod 5, 0 ≤ H τ x := fun τ x => mul_nonneg (hρ_nn x) (hρ_nn (x + τ))
  have hvar_tau : ∀ τ : ZMod 5,
      (1 / 5 : ℝ) * (∑ x : ZMod 5, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x : ZMod 5, H τ x) ^ 2 ≤
        625 * ∑ t : ZMod 5, ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
    intro τ
    let I : ZMod 5 → Finset (ZMod 5) := fun t =>
      Finset.univ.filter (fun x : ZMod 5 => 3 * κ * t + A (x + τ) - A x = 0)
    have hper_t : ∀ t : ZMod 5,
        (1 / 5 : ℝ) * (∑ x ∈ I t, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x ∈ I t, H τ x) ^ 2 ≤
          625 * ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
            ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
      intro t
      let Ft : ZMod 5 → ZMod 5 := fun x => -3 * κ * t ^ 2 - 2 * t * A (x + τ) - (B (x + τ) - B x)
      have hrew : ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 =
          (1 / 15625 : ℝ) * ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
            ‖∑ x ∈ I t, ((H τ x : ℝ) : ℂ) * ω ^ (s * Ft x).val‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [condStabX_ac_mixed ψ g A B κ hform s (Finset.mem_erase.mp hs).1 τ t, norm_mul, mul_pow]
        have h125 : ‖(1 / 125 : ℂ)‖ ^ 2 = (1 / 15625 : ℝ) := by norm_num
        rw [h125]
      rw [hrew]
      have hhist := parseval_histogram (I t) (H τ) (fun x _ => hH_nn τ x) Ft
      linarith
    have h3κ : (3 : ZMod 5) * κ ≠ 0 := by
      have h3 : (3 : ZMod 5) ≠ 0 := by decide
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact mul_ne_zero h3 hκ
    let tOf : ZMod 5 → ZMod 5 := fun x => -((3 * κ)⁻¹ * (A (x + τ) - A x))
    have hI_eq : ∀ t : ZMod 5, I t = Finset.univ.filter (fun x : ZMod 5 => tOf x = t) := by
      intro t; ext x; simp only [I, tOf, Finset.mem_filter, Finset.mem_univ, true_and]
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      constructor
      · intro h
        have h1 : 3 * κ * t = -(A (x + τ) - A x) := by linear_combination h
        calc -((3 * κ)⁻¹ * (A (x + τ) - A x))
            = (3 * κ)⁻¹ * (-(A (x + τ) - A x)) := by ring
          _ = (3 * κ)⁻¹ * (3 * κ * t) := by rw [← h1]
          _ = ((3 * κ)⁻¹ * (3 * κ)) * t := by ring
          _ = t := by rw [inv_mul_cancel₀ h3κ, one_mul]
      · intro h
        rw [← h]
        calc 3 * κ * -((3 * κ)⁻¹ * (A (x + τ) - A x)) + A (x + τ) - A x
            = -((3 * κ * (3 * κ)⁻¹) * (A (x + τ) - A x)) + (A (x + τ) - A x) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ h3κ, one_mul]; ring
    have hsum_sq_eq : ∑ t : ZMod 5, ∑ x ∈ I t, H τ x ^ 2 = ∑ x : ZMod 5, H τ x ^ 2 := by
      simp_rw [hI_eq]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hsum_lin_eq : ∑ t : ZMod 5, ∑ x ∈ I t, H τ x = ∑ x : ZMod 5, H τ x := by
      simp_rw [hI_eq]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hsq_le : ∑ t : ZMod 5, (∑ x ∈ I t, H τ x) ^ 2 ≤ (∑ x : ZMod 5, H τ x) ^ 2 := by
      rw [← hsum_lin_eq]
      exact sum_sq_le_sq_sum_nonneg Finset.univ (fun t => ∑ x ∈ I t, H τ x)
        fun t _ => Finset.sum_nonneg fun x _ => hH_nn τ x
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hper_t t
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_sq_eq] at hsum_t
    linarith
  have hmixed_eq :
      (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) =
        ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), ∑ t : ZMod 5, ∑ s ∈ Finset.univ.erase (0 : ZMod 5),
          ‖ac (fun x => star (ψ (x + pair 0 s)) * ψ x) (pair τ t)‖ ^ 2 := by
    rw [Finset.sum_image hinjV, Finset.sum_comm]
    have hNV_sum : ∀ f : F2 → ℝ,
        (∑ h ∈ NVSet, f h) = ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), ∑ t : ZMod 5, f (pair τ t) := by
      intro f
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun h _ => (h 0, h 1)) ?_ ?_ ?_ ?_
      · intro h hh
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      · intro a _ b _ hab
        have h0 : a 0 = b 0 := congrArg Prod.fst hab
        have h1 : a 1 = b 1 := congrArg Prod.snd hab
        funext i; fin_cases i <;> assumption
      · intro p hp
        refine ⟨pair p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1⟩, by ext <;> rfl⟩
      · intro h _; rw [pair_eta]
    exact hNV_sum _
  let μ : ZMod 5 → ℝ := fun τ => (1 / 5 : ℝ) * ∑ x : ZMod 5, H τ x
  have hvar_eq : ∀ τ : ZMod 5,
      (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) =
        (1 / 5 : ℝ) * (∑ x : ZMod 5, H τ x ^ 2) - (1 / 25 : ℝ) * (∑ x : ZMod 5, H τ x) ^ 2 := by
    intro τ
    have hexp : ∀ x : ZMod 5, (H τ x - μ τ) ^ 2 = H τ x ^ 2 - 2 * μ τ * H τ x + μ τ ^ 2 :=
      fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    dsimp only [μ]; ring
  have hsum_H : ∀ x : ZMod 5, ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), H τ x = ρ x * (5 - ρ x) := by
    intro x
    have htot : ∑ τ : ZMod 5, H τ x = 5 * ρ x := by
      have hrew : ∑ τ : ZMod 5, ρ x * ρ (x + τ) = ρ x * ∑ τ : ZMod 5, ρ (x + τ) := by
        rw [← Finset.mul_sum]
      have hshift : ∑ τ : ZMod 5, ρ (x + τ) = ∑ y : ZMod 5, ρ y :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      dsimp only [H]; rw [hrew, hshift, hρ_sum]; ring
    have hsp := Finset.add_sum_erase Finset.univ (fun τ => H τ x) (Finset.mem_univ (0 : ZMod 5))
    have h0 : H 0 x = ρ x ^ 2 := by dsimp only [H]; rw [add_zero]; ring
    linarith
  have hsum_μ : ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), μ τ = 4 - V := by
    dsimp only [μ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hsum_H]
    have hterm : ∀ x : ZMod 5, ρ x * (5 - ρ x) = 5 * ρ x - ρ x ^ 2 := fun x => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ_sum, hρ2_sum]
    ring
  have hconv :
      (1 / 20 : ℝ) * (∑ x : ZMod 5, (ρ x * (5 - ρ x) - (4 - V)) ^ 2) ≤
        ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_x : ∀ x : ZMod 5,
        (ρ x * (5 - ρ x) - (4 - V)) ^ 2 ≤
          4 * ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (H τ x - μ τ) ^ 2 := by
      intro x
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase (0 : ZMod 5))
        (f := fun τ => H τ x - μ τ)
      rw [Finset.sum_sub_distrib, hsum_H x, hsum_μ,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card 5] at hcs
      have h4 : ((5 - 1 : ℕ) : ℝ) = 4 := by norm_num
      rw [h4] at hcs
      exact hcs
    have hsum_x := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hper_x x
    rw [← Finset.mul_sum] at hsum_x
    linarith
  let f : ZMod 5 → ℝ := fun x => ρ x - 1
  have hf_sum : ∑ x : ZMod 5, f x = 0 := by
    dsimp only [f]; rw [Finset.sum_sub_distrib, hρ_sum]; simp [ZMod.card]
  have hf_sq : ∑ x : ZMod 5, f x ^ 2 = 5 * V := by
    have hexp : ∀ x : ZMod 5, f x ^ 2 = ρ x ^ 2 - 2 * ρ x + 1 := fun x => by dsimp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ_sum, hρ2_sum]; simp [ZMod.card]; ring
  have hf_le : ∀ x : ZMod 5, f x ≤ (9 / 10 : ℝ) := by
    intro x
    have hsum_ex : ∑ y ∈ Finset.univ.erase x, f y = -f x := by
      have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
      linarith
    have hsq_ex : ∑ y ∈ Finset.univ.erase x, f y ^ 2 = 5 * V - f x ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun y => f y ^ 2) (Finset.mem_univ x)
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase x) (f := f)
    rw [hsum_ex, hsq_ex, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, ZMod.card 5] at hcs
    norm_num at hcs
    have hfx2 : f x ^ 2 ≤ 4 * V := by linarith
    nlinarith
  have hcore : (441 / 20 : ℝ) * V - 5 * V ^ 2 ≤
      ∑ x : ZMod 5, (ρ x * (5 - ρ x) - (4 - V)) ^ 2 := by
    have hid : ∀ x : ZMod 5,
        (ρ x * (5 - ρ x) - (4 - V)) ^ 2 =
          f x ^ 2 * (3 - f x) ^ 2 + 6 * V * f x - 2 * V * f x ^ 2 + V ^ 2 := fun x => by
      dsimp only [f]; ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul]
    rw [hf_sum, hf_sq]
    have hlb_sum : (441 / 100 : ℝ) * (∑ x : ZMod 5, f x ^ 2) ≤
        ∑ x : ZMod 5, f x ^ 2 * (3 - f x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h3 : (21 / 10 : ℝ) ≤ 3 - f x := by linarith [hf_le x]
      have h3sq : (441 / 100 : ℝ) ≤ (3 - f x) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (f x)]
    rw [hf_sq] at hlb_sum
    nlinarith
  have hsum_var : ∑ τ ∈ Finset.univ.erase (0 : ZMod 5), (1 / 5 : ℝ) * (∑ x : ZMod 5, (H τ x - μ τ) ^ 2) ≤
      625 * (∑ u ∈ VSet, ∑ h ∈ NVSet, ‖ac (fun x => star (ψ (x + u)) * ψ x) h‖ ^ 2) := by
    rw [hmixed_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [hvar_eq τ]
    exact hvar_tau τ
  linarith

/-- Theorem 5a (Correia Theorem 3, X-orientation): every normalized conditional-stabilizer /
cubic-phase state `psi(x, y) = (1/5) * g(x) * omega^(kappa*y^3 + A(x)*y^2 + B(x)*y)` satisfies
`purity psi >= 49/625`. -/
private lemma purity_ge_of_condStabX (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 0) *
      ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  let ρ : ZMod 5 → ℝ := fun x => ‖g x‖ ^ 2
  have hnorm_ψ : ∀ x : F2, ‖ψ x‖ ^ 2 = (1 / 25 : ℝ) * ρ (x 0) := by
    intro x
    rw [hform x, norm_mul, norm_mul, norm_pow, norm_omega, one_pow, mul_one, mul_pow]
    have h15 : ‖(1 / 5 : ℂ)‖ ^ 2 = (1 / 25 : ℝ) := by norm_num
    rw [h15]
  have hρ_sum : ∑ x : ZMod 5, ρ x = 5 := by
    have h1 : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hψ
    simp_rw [hnorm_ψ] at h1
    rw [Fintype.sum_equiv f2Equiv
      (fun x => (1 / 25 : ℝ) * ρ (x 0))
      (fun p : ZMod 5 × ZMod 5 => (1 / 25 : ℝ) * ρ p.1) (fun _ => rfl),
      Fintype.sum_prod_type] at h1
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card 5, nsmul_eq_mul] at h1
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
    linarith
  let V : ℝ := (1 / 5 : ℝ) * (∑ x : ZMod 5, ρ x ^ 2) - 1
  have hρ2_sum : ∑ x : ZMod 5, ρ x ^ 2 = 5 * (1 + V) := by dsimp only [V]; linarith
  have hV_nn : 0 ≤ V := by
    have h0 : 0 ≤ ∑ x : ZMod 5, (ρ x - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ x : ZMod 5, (ρ x - 1) ^ 2) =
        (∑ x : ZMod 5, ρ x ^ 2) - 2 * (∑ x : ZMod 5, ρ x) + 5 := by
      have hterm : ∀ x : ZMod 5, (ρ x - 1) ^ 2 = ρ x ^ 2 - 2 * ρ x + 1 := fun x => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ZMod.card]
    linarith
  have hQ_lb := condStabX_Q_lb ψ hψ ρ V hnorm_ψ hρ2_sum
  by_cases hκ : κ = 0
  · subst hκ
    have h0 := condStabX_case_zero ψ g A B V hform hρ_sum hρ2_sum hV_nn
    nlinarith
  · by_cases hVge : (4 / 23 : ℝ) ≤ V
    · have hpQ := purity_ge_Q ψ
      nlinarith
    · push Not at hVge
      have hnz := condStabX_case_nz ψ g A B κ hκ V hform hρ_sum hρ2_sum hVge
      nlinarith

private def swapF2 (x : F2) : F2 := pair (x 1) (x 0)

private def swapF2Equiv : F2 ≃ F2 where
  toFun := swapF2
  invFun := swapF2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private lemma swapF2_add (x y : F2) : swapF2 (x + y) = swapF2 x + swapF2 y := by
  funext i; fin_cases i <;> rfl

private lemma dot_swapF2 (v x : F2) : dot (swapF2 v) (swapF2 x) = dot v x := by
  simp only [dot, swapF2, pair, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

private lemma isNormalized_swap (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    IsNormalized (fun x => ψ (swapF2 x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv swapF2Equiv (fun x => ‖ψ (swapF2 x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl

private lemma purity_swap (ψ : F2 → ℂ) : purity (fun x => ψ (swapF2 x)) = purity ψ := by
  unfold purity
  congr 1
  change (∑ u : F2, ∑ v : F2, ‖W (fun x => ψ (swapF2 x)) u v‖ ^ 4) =
    ∑ u : F2, ∑ v : F2, ‖W ψ u v‖ ^ 4
  have hW_swap : ∀ u v : F2, W (fun x => ψ (swapF2 x)) u v = W ψ (swapF2 u) (swapF2 v) := by
    intro u v
    unfold W
    exact Fintype.sum_equiv swapF2Equiv
      (fun x => star (ψ (swapF2 (x + u))) * ω ^ (dot v x).val * ψ (swapF2 x))
      (fun y => star (ψ (y + swapF2 u)) * ω ^ (dot (swapF2 v) y).val * ψ y)
      fun x => by
        change star (ψ (swapF2 (x + u))) * ω ^ (dot v x).val * ψ (swapF2 x) =
          star (ψ (swapF2 x + swapF2 u)) * ω ^ (dot (swapF2 v) (swapF2 x)).val * ψ (swapF2 x)
        rw [swapF2_add, dot_swapF2]
  simp_rw [hW_swap]
  exact Fintype.sum_equiv swapF2Equiv _ _ fun u =>
    Fintype.sum_equiv swapF2Equiv _ _ fun _ => rfl

/-- Theorem 5b (Correia Theorem 3, Y-orientation): coordinate-swapped conditional-stabilizer /
cubic-phase states also satisfy `purity psi >= 49/625`. -/
private lemma purity_ge_of_condStabY (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5)
    (hform : ∀ x : F2, ψ x = (1 / 5 : ℂ) * g (x 1) *
      ω ^ (κ * (x 0) ^ 3 + A (x 1) * (x 0) ^ 2 + B (x 1) * x 0).val) :
    (49 / 625 : ℝ) ≤ purity ψ := by
  rw [← purity_swap ψ]
  refine purity_ge_of_condStabX (fun x => ψ (swapF2 x)) (isNormalized_swap ψ hψ) g A B κ ?_
  intro x
  have h0 : swapF2 x 0 = x 1 := rfl
  have h1 : swapF2 x 1 = x 0 := rfl
  rw [hform (swapF2 x), h0, h1]

/-! ### Part 6: Remaining ultra-tight, non-conditional-stabilizer dense core -/

open Classical in
/-- Sub-extremal dense core (16 <= |supp psi| <= 18): full difference cover, autocorrelation
energy < 49/625, flat across all 26 MUBs with 26-MUB variance < 576/25, intermediate bipartite
entanglement, and excluding all conditional-stabilizer / cubic-phase states in both coordinates. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    16 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 18 →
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
    (¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 0) * ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val) →
    (¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 1) * ω ^ (κ * (x 0) ^ 3 + A (x 1) * (x 0) ^ 2 + B (x 1) * x 0).val) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Extremal dense core (19 <= |supp psi| <= 25): full difference cover, autocorrelation
energy < 49/625, flat across all 26 MUBs with 26-MUB variance < 576/25, intermediate bipartite
entanglement, and excluding all conditional-stabilizer / cubic-phase states in both coordinates. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    19 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card →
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
    (¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 0) * ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val) →
    (¬ ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 1) * ω ^ (κ * (x 0) ^ 3 + A (x 1) * (x 0) ^ 2 + B (x 1) * x 0).val) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1.H3 := by
  classical
  intro h1 h2 ψ hψ h16
  by_cases hP2 : (37 / 325 : ℝ) ≤ P2 ψ
  · exact purity_of_P2_ge ψ hψ hP2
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
  by_cases hRlo : subPurity ψ ≤ (32 / 125 : ℝ)
  · exact purity_of_subPurity_le ψ hψ hRlo
  by_cases hRhi : (13 / 25 : ℝ) ≤ subPurity ψ
  · exact purity_of_subPurity_ge ψ hψ hRhi
  by_cases hCX : ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 0) * ω ^ (κ * (x 1) ^ 3 + A (x 0) * (x 1) ^ 2 + B (x 0) * x 1).val
  · rcases hCX with ⟨g, A, B, κ, hform⟩
    exact purity_ge_of_condStabX ψ hψ g A B κ hform
  by_cases hCY : ∃ (g : ZMod 5 → ℂ) (A B : ZMod 5 → ZMod 5) (κ : ZMod 5), ∀ x : F2,
      ψ x = (1 / 5 : ℂ) * g (x 1) * ω ^ (κ * (x 0) ^ 3 + A (x 1) * (x 0) ^ 2 + B (x 1) * x 0).val
  · rcases hCY with ⟨g, A, B, κ, hform⟩
    exact purity_ge_of_condStabY ψ hψ g A B κ hform
  push Not at hP2 hQ hMubFlat hVar hRlo hRhi
  have hDiff := diff_cover_of_Q_lt ψ hψ hQ
  by_cases h18 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card ≤ 18
  · exact h1 ψ hψ h16 h18 hP2 hQ hDiff hMubFlat hVar hRlo hRhi hCX hCY
  · exact h2 ψ hψ (by omega) hP2 hQ hDiff hMubFlat hVar hRlo hRhi hCX hCY

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1
