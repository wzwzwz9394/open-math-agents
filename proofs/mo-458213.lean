import OMAStatements.S_mo_458213

namespace OMA.P458213

open OMA.S_mo_458213 Polynomial

noncomputable section

/-! ### Sections as polynomials of bounded degree -/

theorem poly_eq {p q : ℂ[X]} (h : ∀ z : ℂ, z ≠ 0 → p.eval z = q.eval z) : p = q :=
  eq_of_infinite_eval_eq p q ((Set.finite_singleton 0).infinite_compl.mono h)

theorem reflect_eval (N : ℕ) (g : ℂ[X]) (hg : g.natDegree ≤ N) (z : ℂ) (hz : z ≠ 0) :
    (reflect N g).eval z = z ^ N * g.eval z⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N g hg
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
  rw [← h, inv_pow]
  field_simp

theorem clear_eq (n : ℤ) (a b : ℕ) (hab : n = (b : ℤ) - a) (s : Sections n) :
    X ^ (s.1.2.natDegree + a) * s.1.1 = X ^ b * reflect s.1.2.natDegree s.1.2 :=
  poly_eq fun z hz => by
    rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X, reflect_eval _ _ le_rfl z hz, s.2 z hz,
      show z ^ n = z ^ b / z ^ a by rw [hab, zpow_sub₀ hz, zpow_natCast, zpow_natCast], pow_add]
    field_simp

theorem deg_bound (n : ℤ) (a b : ℕ) (hab : n = (b : ℤ) - a) (s : Sections n) (h : s.1.1 ≠ 0) :
    s.1.1.natDegree + a ≤ b := by
  have h1 := natDegree_mul_le (p := (X : ℂ[X]) ^ b) (q := reflect s.1.2.natDegree s.1.2)
  rw [← clear_eq n a b hab s, natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow,
    natDegree_X_pow] at h1
  have := natDegree_reflect_le (N := s.1.2.natDegree) (p := s.1.2)
  rw [max_self] at this
  omega

theorem fst_inj {n : ℤ} {s t : Sections n} (h : s.1.1 = t.1.1) : s = t :=
  Subtype.ext (Prod.ext h (poly_eq fun z hz => by
    have h1 := s.2 z⁻¹ (inv_ne_zero hz)
    rw [h, t.2 z⁻¹ (inv_ne_zero hz), inv_inv] at h1
    exact (mul_left_cancel₀ (zpow_ne_zero n (inv_ne_zero hz)) h1).symm))

theorem sections_neg (n : ℤ) (hn : n < 0) : Sections n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun s hs => congrArg Subtype.val (fst_inj (s := ⟨s, hs⟩) (t := 0) (by
    by_contra h
    have := deg_bound n n.natAbs 0 (by omega) ⟨s, hs⟩ h
    omega))

theorem coeff_zero_of_gt {n : ℕ} (s : Sections n) {k : ℕ} (hk : n < k) :
    s.1.1.coeff k = 0 := by
  rcases eq_or_ne s.1.1 0 with h | h
  · rw [h, coeff_zero]
  · have := deg_bound n 0 n (by simp) s h
    exact coeff_eq_zero_of_natDegree_lt (by omega)

def coeffs (n : ℕ) : Sections n →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.pi fun i => lcoeff ℂ i ∘ₗ LinearMap.fst ℂ ℂ[X] ℂ[X] ∘ₗ (Sections n).subtype

theorem coeffs_bij (n : ℕ) : Function.Bijective (coeffs n) := by
  refine ⟨fun s t h => fst_inj (Polynomial.ext fun k => (Nat.lt_or_ge n k).elim
    (fun hk => by rw [coeff_zero_of_gt s hk, coeff_zero_of_gt t hk])
    fun hk => congrFun h ⟨k, Nat.lt_succ_of_le hk⟩), fun f => ?_⟩
  let q := (degreeLTEquiv ℂ (n + 1)).symm f
  have hq : q.1.natDegree ≤ n :=
    natDegree_le_iff_degree_le.2 (mem_degreeLE.1 (degreeLT_succ_eq_degreeLE.le q.2))
  exact ⟨⟨(q.1, reflect n q.1), fun z hz => by
    rw [reflect_eval n _ hq _ (inv_ne_zero hz), inv_inv, zpow_natCast, inv_pow]
    field_simp⟩, (degreeLTEquiv ℂ (n + 1)).apply_symm_apply f⟩

def bas (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (Sections n) :=
  .ofEquivFun (.ofBijective (coeffs n) (coeffs_bij n))

theorem bas_repr (n : ℕ) (s : Sections n) (i : Fin (n + 1)) :
    (bas n).repr s i = s.1.1.coeff i := rfl

theorem bas_fst (n : ℕ) (j : Fin (n + 1)) : (bas n j).1.1 = X ^ (j : ℕ) := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_X_pow]
  rcases Nat.lt_or_ge n k with hk | hk
  · rw [coeff_zero_of_gt _ hk, if_neg (by have := j.2; omega)]
  · rw [← bas_repr n (bas n j) ⟨k, Nat.lt_succ_of_le hk⟩, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact if_congr ⟨fun e => (congrArg Fin.val e).symm, fun e => Fin.ext e.symm⟩ rfl rfl

theorem finrank_sections (n : ℕ) : Module.finrank ℂ (Sections n) = n + 1 :=
  (Module.finrank_eq_card_basis (bas n)).trans (Fintype.card_fin _)

/-! ### Irreducibility -/

theorem E_fst (n : ℤ) (s : Sections n) : ((sectionRep n).E s).1.1 =
    C (n : ℂ) * X * s.1.1 - X ^ 2 * derivative s.1.1 := rfl

theorem F_fst (n : ℤ) (s : Sections n) : ((sectionRep n).F s).1.1 = derivative s.1.1 := rfl

theorem H_fst (n : ℤ) (s : Sections n) : ((sectionRep n).H s).1.1 =
    C 2 * (X * derivative s.1.1) - C (n : ℂ) * s.1.1 := rfl

theorem E_pow (c : ℂ) (j : ℕ) : C c * X * X ^ j - X ^ 2 * derivative (X ^ j : ℂ[X]) =
    (c - j) • X ^ (j + 1) := by
  rw [derivative_X_pow, smul_eq_C_mul, C_sub]
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel]
    ring

theorem H_pow (c : ℂ) (j : ℕ) : C 2 * (X * derivative (X ^ j : ℂ[X])) - C c * X ^ j =
    (2 * j - c) • X ^ j := by
  rw [derivative_X_pow, smul_eq_C_mul, C_sub, C_mul]
  cases j with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel]
    ring

theorem irred_sections (n : ℕ) : (sectionRep n).IsIrred := by
  refine ⟨⟨_, _, (bas n).ne_zero 0⟩, fun U hU => or_iff_not_imp_left.2 fun h => ?_⟩
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have h0 : ∀ d, ∀ s ∈ U, s ≠ 0 → s.1.1.natDegree < d → bas n 0 ∈ U := by
    intro d
    induction d with
    | zero => exact fun _ _ _ h => by omega
    | succ d ih =>
      intro s hs hs0 hd
      by_cases hz : s.1.1.natDegree = 0
      · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hz
        have e : c • bas n 0 = s := fst_inj (by simp [bas_fst, ← hc, smul_eq_C_mul])
        exact (U.smul_mem_iff fun h => hs0 (by rw [← e, h, zero_smul])).1 (e ▸ hs)
      · refine ih _ (hU s hs).2.1 (fun h => hz (derivative_eq_zero.1 ?_)) ?_
        · rw [← F_fst, h]
          rfl
        · rw [F_fst]
          have := natDegree_derivative_lt hz
          omega
  have h1 : ∀ k (hk : k < n + 1), bas n ⟨k, hk⟩ ∈ U := by
    intro k
    induction k with
    | zero => exact fun _ => h0 _ s hs hs0 (Nat.lt_succ_self _)
    | succ k ih =>
      intro hk
      have e : ((n : ℂ) - k) • bas n ⟨k + 1, hk⟩ = (sectionRep n).E (bas n ⟨k, by omega⟩) :=
        fst_inj (by rw [E_fst, bas_fst, E_pow]; simp [bas_fst])
      exact (U.smul_mem_iff (sub_ne_zero.2 (Nat.cast_injective.ne (by omega)))).1
        (e ▸ (hU _ (ih (by omega))).1)
  rw [eq_top_iff, ← (bas n).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h1 i.1 i.2

/-! ### Classification -/

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem chain (H A : Module.End ℂ V) (a c : ℂ) (hc : c ≠ 0) (x : ℕ → V) (h0 : x 0 ≠ 0)
    (hH : H (x 0) = a • x 0) (hs : ∀ k, A (x k) = x (k + 1))
    (hA : ∀ v, H (A v) - A (H v) = c • A v) :
    (∀ k : ℕ, H (x k) = (a + c * k) • x k) ∧ ∃ m, x m ≠ 0 ∧ A (x m) = 0 := by
  have hx : ∀ k : ℕ, H (x k) = (a + c * k) • x k := fun k => by
    induction k with
    | zero => simpa using hH
    | succ k ih =>
      have h := hA (x k)
      rw [ih, map_smul, hs] at h
      push_cast
      linear_combination (norm := module) h
  refine ⟨hx, ?_⟩
  by_contra! hne
  refine Module.Finite.not_linearIndependent_of_infinite _
    (Module.End.eigenvectors_linearIndependent' H _ (fun i j hij => by simpa [hc] using hij) x
      fun k => ⟨Module.End.mem_eigenspace_iff.2 (hx k), ?_⟩)
  induction k with
  | zero => exact h0
  | succ k ih => exact hs k ▸ hne k ih

theorem highest (R : Sl2Rep V) [Nontrivial V] :
    ∃ (v : V) (μ : ℂ), v ≠ 0 ∧ R.E v = 0 ∧ R.H v = μ • v := by
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue R.H
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  obtain ⟨hx, m, h1, h2⟩ := chain R.H R.E a 2 two_ne_zero (R.E^[·] w) hw.2
    (Module.End.mem_eigenspace_iff.1 hw.1) (fun k => (Function.iterate_succ_apply' R.E k w).symm)
    R.lie_H_E
  exact ⟨_, _, h1, h2, hx m⟩

theorem exists_iso (R : Sl2Rep V) (hR : R.IsIrred) : ∃ n : ℕ, (sectionRep n).Iso R := by
  have := hR.1
  obtain ⟨v, μ, hv, hE, hH⟩ := highest R
  let y : ℕ → V := fun k => R.F^[k] v
  have ys : ∀ k, R.F (y k) = y (k + 1) := fun k => (Function.iterate_succ_apply' R.F k v).symm
  obtain ⟨yH, n, hyn, hsp⟩ := chain R.H R.F μ (-2) (by norm_num) y hv hH ys
    fun u => by rw [R.lie_H_F, neg_smul]
  have yE : ∀ k : ℕ, R.E (y (k + 1)) = ((k + 1) * (μ - k) : ℂ) • y k := by
    intro k
    induction k with
    | zero => simpa [y, hE, hH] using R.lie_E_F v
    | succ k ih =>
      have h := R.lie_E_F (y (k + 1))
      rw [ys, ih, map_smul, ys, yH] at h
      push_cast at h ⊢
      linear_combination (norm := module) h
  have hμ : μ = n := by
    simpa [← ys, hsp, hyn, sub_eq_zero, Nat.cast_add_one_ne_zero] using (yE n).symm
  let T0 : ℂ[X] →ₗ[ℂ] V := (basisMonomials ℂ).constr ℂ fun j => (j.factorial : ℂ) • y (n - j)
  have hT0 : ∀ j, T0 (X ^ j) = (j.factorial : ℂ) • y (n - j) := fun j => by
    rw [show X ^ j = basisMonomials ℂ j by simp [X_pow_eq_monomial]]
    exact (basisMonomials ℂ).constr_basis ℂ _ j
  let T : Sections n →ₗ[ℂ] V := T0 ∘ₗ LinearMap.fst ℂ ℂ[X] ℂ[X] ∘ₗ (Sections n).subtype
  have hT : ∀ s, T s = T0 s.1.1 := fun _ => rfl
  have key : ∀ (A : Module.End ℂ (Sections n)) (B : Module.End ℂ V),
      (∀ j, T (A (bas n j)) = B (T (bas n j))) → ∀ s, T (A s) = B (T s) :=
    fun A B h => LinearMap.congr_fun ((bas n).ext h : T ∘ₗ A = B ∘ₗ T)
  have eE := key (sectionRep n).E R.E fun j => by
    rw [hT, hT, E_fst, bas_fst, E_pow, map_smul, hT0, hT0, map_smul, Int.cast_natCast]
    rcases (Nat.lt_succ_iff.1 j.2).lt_or_eq with h | h
    · rw [show n - ↑j = n - (↑j + 1) + 1 by omega, yE, hμ, Nat.cast_sub h, Nat.factorial_succ]
      push_cast
      module
    · rw [h]
      simp [y, hE]
  have eF := key (sectionRep n).F R.F fun j => by
    rw [hT, hT, F_fst, bas_fst, hT0]
    rcases h : (j : ℕ) with _ | k
    · simp [hsp]
    · rw [derivative_X_pow, ← smul_eq_C_mul, map_smul, hT0, map_smul, ys, Nat.add_sub_cancel,
        show n - (k + 1) + 1 = n - k by have := j.2; omega, Nat.factorial_succ]
      push_cast
      module
  have eH := key (sectionRep n).H R.H fun j => by
    rw [hT, hT, H_fst, bas_fst, H_pow, map_smul, hT0, map_smul, yH, hμ, Int.cast_natCast,
      Nat.cast_sub (Nat.lt_succ_iff.1 j.2)]
    module
  have hne : T ≠ 0 := fun h => hyn (by
    have := LinearMap.congr_fun h (bas n 0)
    rw [hT, bas_fst, hT0] at this
    simpa using this)
  exact ⟨n, LinearEquiv.ofBijective T
    ⟨LinearMap.ker_eq_bot.1 (((irred_sections n).2 _ fun u hu => by
      simp [eE, eF, eH, LinearMap.mem_ker.1 hu]).resolve_right (hne ∘ LinearMap.ker_eq_top.1)),
    LinearMap.range_eq_top.1 ((hR.2 _ (by
      rintro _ ⟨s, rfl⟩
      exact ⟨⟨_, eE s⟩, ⟨_, eF s⟩, ⟨_, eH s⟩⟩)).resolve_left (hne ∘ LinearMap.range_eq_bot.1))⟩,
    fun s => ⟨eE s, eF s, eH s⟩⟩

end

/-! ### The torus -/

theorem torus_coeff (n : ℕ) (t : ℂˣ) (s : Sections n) (k : ℕ) :
    (torus n t s).1.1.coeff k = ((t : ℂ) ^ n)⁻¹ * ((t : ℂ) ^ 2) ^ k * s.1.1.coeff k := by
  show (C ((t : ℂ) ^ (-(n : ℤ))) * s.1.1.comp (C ((t : ℂ) ^ 2) * X)).coeff k = _
  rw [coeff_C_mul, comp_C_mul_X_coeff, zpow_neg, zpow_natCast]
  ring

theorem H_coeff (n : ℕ) (s : Sections n) (k : ℕ) :
    ((sectionRep n).H s).1.1.coeff k = (2 * (k : ℂ) - n) * s.1.1.coeff k := by
  rw [H_fst, coeff_sub, coeff_C_mul, coeff_C_mul, Int.cast_natCast]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, Nat.cast_zero]
    ring
  | succ k =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem torus_weight (n : ℕ) (t : ℂˣ) (m : ℤ) (s : Sections n)
    (h : (sectionRep n).H s = (m : ℂ) • s) : torus n t s = ((t : ℂ) ^ m) • s := by
  refine fst_inj (Polynomial.ext fun k => ?_)
  have h1 := H_coeff n s k
  rw [h] at h1
  have h2 : (m : ℂ) * s.1.1.coeff k = (2 * (k : ℂ) - n) * s.1.1.coeff k := h1
  rw [torus_coeff]
  show _ = (t : ℂ) ^ m * s.1.1.coeff k
  rcases eq_or_ne (s.1.1.coeff k) 0 with h0 | h0
  · rw [h0, mul_zero, mul_zero]
  · rw [show m = ((2 * k : ℕ) : ℤ) - n by exact_mod_cast mul_right_cancel₀ h0 h2,
      zpow_sub₀ t.ne_zero, zpow_natCast, zpow_natCast, pow_mul]
    ring

theorem torus_trace (n : ℕ) (t : ℂˣ) (ht : (t : ℂ) ^ 2 ≠ 1) :
    LinearMap.trace ℂ (Sections n) (torus n t) =
      (t : ℂ) ^ n / (1 - ((t : ℂ) ^ 2)⁻¹) + ((t : ℂ) ^ n)⁻¹ / (1 - (t : ℂ) ^ 2) := by
  have h1 : LinearMap.trace ℂ (Sections n) (torus n t) =
      ∑ i : Fin (n + 1), ((t : ℂ) ^ n)⁻¹ * ((t : ℂ) ^ 2) ^ (i : ℕ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (bas n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bas_repr, torus_coeff, bas_fst, coeff_X_pow,
      if_pos rfl, mul_one]
  rw [h1, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((t : ℂ) ^ 2) ^ i) (n + 1),
    geom_sum_eq ht]
  have h0 : (t : ℂ) ≠ 0 := t.ne_zero
  have h2 : (t : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ht
  have h3 : 1 - (t : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 ht.symm
  field_simp
  ring

end

end OMA.P458213

open OMA.P458213 in
theorem OMA.solution : type_of% @OMA.S_mo_458213.main := by
  refine ⟨sections_neg, fun n => ⟨finrank_sections n, irred_sections n⟩, ?_,
    fun n t => ⟨torus_weight n t, torus_trace n t⟩⟩
  intro V _ _ _ R hR
  obtain ⟨n, e, he⟩ := exists_iso R hR
  exact ⟨n, ⟨e, he⟩, fun m ⟨f, _⟩ => by
    simpa [finrank_sections] using f.finrank_eq.trans e.finrank_eq.symm⟩
