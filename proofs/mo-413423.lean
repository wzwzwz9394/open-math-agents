import OMAStatements.S_mo_413423

namespace OMA.P413423

open OMA.S_mo_413423
open Polynomial

/-! ### The two shifts -/

theorem two_pos' : 0 < (2 : ENNReal).toReal := by norm_num

theorem sq_summable (u : Seq) : Summable fun n => ‖u n‖ ^ (2 : ENNReal).toReal :=
  (memℓp_gen_iff two_pos').1 (lp.memℓp u)

theorem back_mem (u : Seq) : Memℓp (fun n => u (n + 1)) (2 : ENNReal) :=
  (memℓp_gen_iff two_pos').2 ((sq_summable u).comp_injective (add_left_injective 1))

/-- The function shifted by one place to the right. -/
def fw (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

theorem fw_mem (u : Seq) : Memℓp (fw u) (2 : ENNReal) := by
  refine (memℓp_gen_iff two_pos').2 ?_
  rw [← summable_nat_add_iff 1]
  exact sq_summable u

noncomputable def B : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => u (n + 1), back_mem u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun u => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le two_pos' (norm_nonneg u) ?_
        rw [lp.norm_rpow_eq_tsum two_pos' u, (sq_summable u).tsum_eq_zero_add]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

noncomputable def F : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fw u, fw_mem u⟩
      map_add' := fun u v => by ext (_ | _); exacts [(add_zero (0 : ℂ)).symm, rfl]
      map_smul' := fun c u => by ext (_ | _) <;> simp [fw] } 1 (fun u => by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le two_pos' (norm_nonneg u) ?_
        rw [lp.norm_rpow_eq_tsum two_pos' u]
        have h := ((memℓp_gen_iff two_pos').1 (fw_mem u)).tsum_eq_zero_add
        refine le_of_eq (h.trans ?_)
        show ‖(0 : ℂ)‖ ^ (2 : ENNReal).toReal + _ = _
        rw [norm_zero, Real.zero_rpow two_pos'.ne', zero_add]
        rfl)

theorem B_apply (u : Seq) (n : ℕ) : B u n = u (n + 1) := rfl
theorem F_zero (u : Seq) : F u 0 = 0 := rfl
theorem F_succ (u : Seq) (n : ℕ) : F u (n + 1) = u n := rfl

theorem B_norm : ‖B‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
theorem F_norm : ‖F‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem BF : B * F = 1 := by
  ext u n
  rfl

theorem B_pow (m : ℕ) : ∀ (u : Seq) (n : ℕ), (B ^ m) u n = u (n + m) := by
  induction m with
  | zero => intro u n; rfl
  | succ m ih => intro u n; rw [pow_succ]; exact ih (B u) n

theorem F_pow (m : ℕ) : ∀ (u : Seq) (n : ℕ), (F ^ m) u n = if n < m then 0 else u (n - m) := by
  induction m with
  | zero => intro u n; rfl
  | succ m ih =>
    intro u n
    rw [pow_succ']
    show F ((F ^ m) u) n = _
    cases n with
    | zero => simp [F_zero]
    | succ n => rw [F_succ, ih]; simp

/-! ### The operator with symbol a power, and perturbation by units -/

/-- The first `m` entries. -/
noncomputable def ev (m : ℕ) : Seq →ₗ[ℂ] (Fin m → ℂ) where
  toFun u i := u i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ev_surj (m : ℕ) : Function.Surjective (ev m) := by
  intro c
  have hmem : Memℓp (fun n : ℕ => if h : n < m then c ⟨n, h⟩ else 0) (2 : ENNReal) :=
    (memℓp_gen_iff two_pos').2 (summable_of_ne_finset_zero (s := Finset.range m) fun n hn => by
      rw [dif_neg (mt Finset.mem_range.2 hn), norm_zero, Real.zero_rpow two_pos'.ne'])
  exact ⟨⟨_, hmem⟩, funext fun i => dif_pos i.2⟩

theorem ev_zero (m : ℕ) (u : Seq) : ev m u = 0 ↔ ∃ v, (F ^ m) v = u := by
  constructor
  · intro h
    refine ⟨(B ^ m) u, ?_⟩
    ext n
    rw [F_pow]
    split_ifs with hn
    · exact (congrFun h ⟨n, hn⟩).symm
    · rw [B_pow, Nat.sub_add_cancel (not_lt.1 hn)]
  · rintro ⟨v, rfl⟩
    funext i
    exact (F_pow m v i).trans (if_pos i.2)

theorem F_inj (m : ℕ) (u : Seq) (h : (F ^ m) u = 0) : u = 0 := by
  ext n
  have h1 : (F ^ m) u (n + m) = 0 := by rw [h]; rfl
  rw [F_pow, if_neg (by omega), Nat.add_sub_cancel] at h1
  exact h1

theorem unit_inv {W : Seq →L[ℂ] Seq} (hW : IsUnit W) : ∃ V : Seq →L[ℂ] Seq, (∀ x, W (V x) = x) ∧ ∀ x, V (W x) = x := by
  obtain ⟨U, rfl⟩ := hW
  exact ⟨U.inv, fun x => DFunLike.congr_fun U.val_inv x, fun x => DFunLike.congr_fun U.inv_val x⟩

/-- The dimensions of the kernel and the cokernel. -/
def Dims (T : Seq →L[ℂ] Seq) (p q : ℕ) : Prop :=
  FiniteDimensional ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) ∧
  FiniteDimensional ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) ∧
  Module.finrank ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) = p ∧
  Module.finrank ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) = q

theorem dims_neg (W : Seq →L[ℂ] Seq) (hW : IsUnit W) (m : ℕ) : Dims (W * F ^ m) 0 m := by
  obtain ⟨V, hWV, hVW⟩ := unit_inv hW
  set T := W * F ^ m
  let e : Seq →ₗ[ℂ] (Fin m → ℂ) := (ev m).comp (V : Seq →ₗ[ℂ] Seq)
  have hker : LinearMap.ker (T : Seq →ₗ[ℂ] Seq) = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
    F_inj m x (by rw [← hVW ((F ^ m) x)]; exact (congrArg V hx).trans (map_zero V))
  have hran : LinearMap.range (T : Seq →ₗ[ℂ] Seq) = LinearMap.ker e := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    show (∃ y, W ((F ^ m) y) = x) ↔ ev m (V x) = 0
    rw [ev_zero]
    exact exists_congr fun y => ⟨fun h => by rw [← h, hVW], fun h => by rw [h, hWV]⟩
  have E := (Submodule.quotEquivOfEq _ _ hran).trans (e.quotKerEquivOfSurjective ((ev_surj m).comp fun x => ⟨W x, hVW x⟩))
  exact ⟨by rw [hker]; infer_instance, Module.Finite.equiv E.symm, by rw [hker, finrank_bot],
    by rw [E.finrank_eq, Module.finrank_fin_fun]⟩

theorem dims_pos (T W : Seq →L[ℂ] Seq) (hW : IsUnit W) (m : ℕ) (h : T * F ^ m = W) : Dims T m 0 := by
  obtain ⟨V, hWV, hVW⟩ := unit_inv hW
  have hT : ∀ x, T ((F ^ m) x) = W x := fun x => by rw [← h]; rfl
  let e : LinearMap.ker (T : Seq →ₗ[ℂ] Seq) →ₗ[ℂ] (Fin m → ℂ) := (ev m).comp (Submodule.subtype _)
  have he : Function.Bijective e := by
    refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_), fun c => ?_⟩
    · rintro ⟨x, hx⟩ hx0
      obtain ⟨y, rfl⟩ := (ev_zero m x).1 hx0
      have h1 : T ((F ^ m) y) = 0 := hx
      have h2 := hVW y
      rw [← hT, h1, map_zero] at h2
      subst h2
      exact Subtype.ext (map_zero _)
    · obtain ⟨x, hx⟩ := ev_surj m c
      exact ⟨⟨x - (F ^ m) (V (T x)), show T (x - (F ^ m) (V (T x))) = 0 by rw [map_sub, hT, hWV, sub_self]⟩,
        show ev m (x - (F ^ m) (V (T x))) = c by rw [map_sub, hx, (ev_zero m _).2 ⟨_, rfl⟩, sub_zero]⟩
  have E := LinearEquiv.ofBijective e he
  have : Subsingleton (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) := Submodule.Quotient.subsingleton_iff.2
    (LinearMap.range_eq_top.2 fun x => ⟨(F ^ m) (V x), (hT _).trans (hWV x)⟩)
  exact ⟨Module.Finite.equiv E.symm, inferInstance, by rw [E.finrank_eq, Module.finrank_fin_fun],
    Module.finrank_zero_of_subsingleton⟩

/-! ### Factorization of the symbol -/

/-- The polynomial with the given roots. -/
noncomputable def pol (S : Multiset ℂ) : ℂ[X] := (S.map fun l => X - C l).prod

theorem pol_cons (l : ℂ) (S : Multiset ℂ) : pol (l ::ₘ S) = (X - C l) * pol S := by
  unfold pol
  rw [Multiset.map_cons, Multiset.prod_cons]

theorem aeval_lin (l : ℂ) : aeval B (X - C l) = B - algebraMap ℂ (Seq →L[ℂ] Seq) l := by simp

theorem outer (S : Multiset ℂ) (hS : ∀ l ∈ S, 1 < ‖l‖) : IsUnit (aeval B (pol S)) := by
  induction S using Multiset.induction_on with
  | empty => simp [pol]
  | cons l S ih =>
    rw [pol_cons, map_mul, aeval_lin]
    refine IsUnit.mul ?_ (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    have h1 : ‖B‖ * ‖(1 : Seq →L[ℂ] Seq)‖ < ‖l‖ :=
      (mul_le_one₀ B_norm (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans_lt (hS l (Multiset.mem_cons_self l S))
    have := (spectrum.mem_resolventSet_iff.1 (spectrum.mem_resolventSet_of_norm_lt_mul h1)).neg
    rwa [neg_sub] at this

theorem inner (S : Multiset ℂ) (hS : ∀ l ∈ S, ‖l‖ < 1) :
    ∃ U : Seq →L[ℂ] Seq, IsUnit U ∧ Commute U F ∧ aeval B (pol S) * F ^ S.card = U := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, isUnit_one, Commute.one_left _, by simp [pol]⟩
  | cons l S ih =>
    obtain ⟨U, hU, hc, hUe⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    refine ⟨(1 - l • F) * U, (isUnit_one_sub_of_norm_lt_one ((norm_smul_le l F).trans_lt
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg l) (hS l (Multiset.mem_cons_self l S)) F_norm))).mul hU,
      ((Commute.one_left F).sub_left ((Commute.refl F).smul_left l)).mul_left hc, ?_⟩
    rw [pol_cons, map_mul, aeval_lin, Multiset.card_cons, pow_succ, mul_assoc, ← mul_assoc (aeval B (pol S)), hUe,
      hc.eq, ← mul_assoc, sub_mul, BF, ← Algebra.smul_def]

/-! ### The winding number -/

theorem integral_roots (S : Multiset ℂ) (hS : ∀ l ∈ S, ‖l‖ ≠ 1) :
    CircleIntegrable (fun z => (S.map fun l => 1 / (z - l)).sum) 0 1 ∧
    (∮ z in C(0, 1), (S.map fun l => 1 / (z - l)).sum) =
      2 * Real.pi * Complex.I * ((S.filter fun l => ‖l‖ < 1).card : ℂ) := by
  induction S using Multiset.induction_on with
  | empty => simp [circleIntegral, circleIntegrable_const]
  | cons l S ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hl := hS l (Multiset.mem_cons_self l S)
    have hi : CircleIntegrable (fun z => 1 / (z - l)) 0 1 := by simpa using hl
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hi.add i1, ?_⟩
    rw [circleIntegral.integral_add hi i1, i2]
    by_cases h1 : ‖l‖ < 1
    · simp [h1, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 h1)] <;> ring
    · have hd : DifferentiableOn ℂ (fun z => (z - l)⁻¹) (Metric.closedBall 0 1) :=
        (differentiableOn_id.sub (differentiableOn_const _)).inv fun z hz => sub_ne_zero.2
          (ne_of_apply_ne norm ((mem_closedBall_zero_iff.1 hz).trans_lt ((not_lt.1 h1).lt_of_ne hl.symm)).ne)
      simp [h1, (hd.diffContOnCl_ball subset_rfl).circleIntegral_eq_zero zero_le_one]

/-- The polynomial `z ^ r * f(z)`. -/
noncomputable def poly (a : ℤ →₀ ℂ) (r : ℕ) : ℂ[X] := ∑ n ∈ a.support, C (a n) * X ^ (n + r).toNat

theorem poly_eval (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r) (z : ℂ) (hz : z ≠ 0) :
    symbol a z = z ^ (-(r : ℤ)) * (poly a r).eval z := by
  unfold symbol poly
  rw [eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← zpow_natCast, Int.toNat_of_nonneg (hr n hn), mul_left_comm,
    ← zpow_add₀ hz]
  congr 2
  ring

theorem winding (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r)
    (h : ∀ z : ℂ, ‖z‖ = 1 → (poly a r).eval z ≠ 0) (hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1) :
    (∮ z in C(0, 1), deriv (symbol a) z / symbol a z) = 2 * Real.pi * Complex.I *
      (((((poly a r).roots.filter fun l => ‖l‖ < 1).card : ℤ) - r : ℤ) : ℂ) := by
  obtain ⟨i1, i2⟩ := integral_roots _ hS
  have hinv : CircleIntegrable (fun z : ℂ => (-(r : ℂ)) * (z - 0)⁻¹) 0 1 :=
    (circleIntegrable_sub_inv_iff.2 (by simp)).fun_continuousOn_mul continuousOn_const
  have hcongr : (∮ z in C(0, 1), deriv (symbol a) z / symbol a z) =
      ∮ z in C(0, 1), ((-(r : ℂ)) * (z - 0)⁻¹ + ((poly a r).roots.map fun l => 1 / (z - l)).sum) := by
    refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hd := (logDeriv_congr_nhds ((eventually_ne_nhds hz0).mono fun x hx => poly_eval a r hr x hx)).eq_of_nhds
    rw [logDeriv_mul (f := fun x : ℂ => x ^ (-(r : ℤ))) (g := fun x : ℂ => (poly a r).eval x) z (zpow_ne_zero _ hz0)
      (h z hz) (differentiableAt_zpow.2 (Or.inl hz0)) (poly a r).differentiableAt, logDeriv_zpow] at hd
    show deriv (symbol a) z / symbol a z = _
    rw [← logDeriv_apply, hd, logDeriv_apply, Polynomial.deriv,
      (IsAlgClosed.splits (poly a r)).eval_derivative_div_eval_of_ne_zero (h z hz), sub_zero]
    push_cast
    rw [div_eq_mul_inv]
  rw [hcongr, circleIntegral.integral_add hinv i1, i2, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv 0 one_ne_zero]
  push_cast
  ring

/-! ### The operator -/

noncomputable def op (a : ℤ →₀ ℂ) (r : ℕ) : Seq →L[ℂ] Seq := aeval B (poly a r) * F ^ r

theorem op_apply (a : ℤ →₀ ℂ) (r : ℕ) (hr : ∀ n ∈ a.support, 0 ≤ n + r) (u : Seq) (m : ℕ) :
    op a r u m = lhs a u m := by
  have h1 : op a r = ∑ n ∈ a.support, a n • (B ^ (n + r).toNat * F ^ r) := by
    simp only [op, poly, map_sum, Finset.sum_mul, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h2 : op a r u m = ∑ n ∈ a.support, a n * (B ^ (n + r).toNat) ((F ^ r) u) m := by
    rw [h1, ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [h2]
  unfold lhs
  refine Finset.sum_congr rfl fun n hn => ?_
  have := hr n hn
  rw [B_pow, F_pow, show m + (n + r).toNat - r = ((m : ℤ) + n).toNat by omega]
  split_ifs <;> first | omega | simp

theorem op_dims (a : ℤ →₀ ℂ) (r : ℕ) (hp : poly a r ≠ 0) (hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1) (N : ℕ)
    (hN : ((poly a r).roots.filter fun l => ‖l‖ < 1).card = N) : Dims (op a r) (N - r) (r - N) := by
  set S₁ := (poly a r).roots.filter fun l => ‖l‖ < 1
  set S₂ := (poly a r).roots.filter fun l => ¬ ‖l‖ < 1
  have hfac : poly a r = C (poly a r).leadingCoeff * pol S₂ * pol S₁ := by
    rw [mul_assoc, pol, pol, ← Multiset.prod_add, ← Multiset.map_add, add_comm, Multiset.filter_add_not]
    exact (IsAlgClosed.splits _).eq_prod_roots
  have hV : IsUnit (aeval B (C (poly a r).leadingCoeff * pol S₂)) := by
    rw [map_mul, aeval_C]
    exact ((IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hp)).map (algebraMap ℂ (Seq →L[ℂ] Seq))).mul
      (outer S₂ fun l hl => (Multiset.mem_filter.1 hl).elim fun h1 h2 => (not_lt.1 h2).lt_of_ne (hS l h1).symm)
  set V := aeval B (C (poly a r).leadingCoeff * pol S₂)
  obtain ⟨U, hU, hc, hUe⟩ := inner S₁ fun l hl => (Multiset.mem_filter.1 hl).2
  rw [hN] at hUe
  rcases le_total N r with h | h <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h <;>
    rw [Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left]
  · rw [op, hfac, map_mul, pow_add, mul_assoc, ← mul_assoc (aeval B (pol S₁)), hUe, ← mul_assoc]
    exact dims_neg _ (hV.mul hU) m
  · exact dims_pos _ _ (hV.mul hU) m (by rw [op, hfac, map_mul, mul_assoc, mul_assoc, ← pow_add, hUe])

theorem unique_iff (T : Seq →L[ℂ] Seq) (a : ℤ →₀ ℂ) (hT : ∀ (u : Seq) (m : ℕ), T u m = lhs a u m) (p q : ℕ)
    (h : Dims T p q) : (∀ v : Seq, ∃! u : Seq, ∀ m : ℕ, lhs a u m = v m) ↔ p = 0 ∧ q = 0 := by
  obtain ⟨f1, f2, rfl, rfl⟩ := h
  simp_rw [← hT, ← funext_iff, ← lp.ext_iff, ← Function.bijective_iff_existsUnique, Submodule.finrank_eq_zero,
    Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff, LinearMap.ker_eq_bot, LinearMap.range_eq_top]
  rfl

end OMA.P413423

open OMA.P413423 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_413423.main := by
  intro a h
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ n ∈ a.support, 0 ≤ n + (r : ℤ) :=
    ⟨a.support.sup Int.natAbs, fun n hn => by have := Finset.le_sup (f := Int.natAbs) hn; omega⟩
  have hval : ∀ z : ℂ, ‖z‖ = 1 → (poly a r).eval z ≠ 0 := fun z hz h0 =>
    h z hz (by rw [poly_eval a r hr z (by rintro rfl; simp at hz), h0, mul_zero])
  have hp : poly a r ≠ 0 := fun h0 => hval 1 norm_one (by rw [h0, eval_zero])
  have hS : ∀ l ∈ (poly a r).roots, ‖l‖ ≠ 1 := fun l hl h1 => hval l h1 (mem_roots'.1 hl).2
  have hd := op_dims a r hp hS _ rfl
  have hu := unique_iff (op a r) a (op_apply a r hr) _ _ hd
  obtain ⟨f1, f2, d1, d2⟩ := hd
  refine ⟨op a r, _, op_apply a r hr, winding a r hr hval hS, f1, f2, ?_⟩
  rw [hu, d1, d2]
  omega
