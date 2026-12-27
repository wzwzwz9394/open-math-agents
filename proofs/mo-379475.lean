import OMAStatements.S_mo_379475

noncomputable section

namespace OMAaux379475

open Polynomial OMA.S_mo_379475

section ring
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

def th (D : Derivation k R R) : Derivation k R[X] R[X] :=
  derivative'.restrictScalars k - PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

lemma th_apply (D : Derivation k R R) (f : R[X]) :
    th D f = derivative f - PolynomialModule.equivPolynomial (D.mapCoeffs f) := rfl

lemma th_monomial (D : Derivation k R R) (n : ℕ) (a : R) :
    th D (monomial n a) = n • monomial (n - 1) a - monomial n (D a) := by
  rw [th_apply, Derivation.mapCoeffs_monomial, PolynomialModule.equivPolynomial_single,
    derivative_monomial, ← map_nsmul, nsmul_eq_mul, mul_comm]

lemma th_X (D : Derivation k R R) : th D X = 1 := by
  simp [th_apply]

/-- coefficients of the composite action in terms of Hasse derivatives -/
lemma shift (f : R[X]) (n : ℕ) :
    (f.eval₂ ((C : R[X] →+* R[X][X]).comp C) (X + C X)).coeff n = hasseDeriv n f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, coeff_add, hp, hq, map_add]
  | monomial m a =>
    rw [eval₂_monomial, RingHom.comp_apply, coeff_C_mul, coeff_X_add_C_pow, hasseDeriv_monomial,
      ← C_mul_X_pow_eq_monomial, C_mul, C_eq_natCast]
    ring

variable {rho : R →ₐ[k] R[X]} (h : IsAdditiveGroupAction rho)
include h

lemma coeff_zero' (r : R) : (rho r).coeff 0 = r :=
  (coeff_zero_eq_eval_zero _).trans (h.zero_act r)

lemma rho_coeff (r : R) (n : ℕ) : rho ((rho r).coeff n) = hasseDeriv n (rho r) := by
  rw [← shift, ← h.add_act, coeff_map]; rfl

def gen : Derivation k R R :=
  .mk' ((lcoeff R 1).restrictScalars k ∘ₗ rho.toLinearMap) fun a b => by
    simp [mul_coeff_one, coeff_zero' h, mul_comm]

lemma th_rho (r : R) : th (gen h) (rho r) = 0 := by
  rw [th_apply, sub_eq_zero]
  ext n
  rw [coeff_derivative]
  change _ = (rho ((rho r).coeff n)).coeff 1
  rw [rho_coeff h, hasseDeriv_coeff, add_comm 1, Nat.choose_succ_self_right]
  push_cast
  ring

lemma der_zero (E : Derivation k R[X] R[X]) (hE : ∀ r, E (rho r) = 0) (hX : E X = 0) :
    E = 0 := by
  have hmon : ∀ n a, E (monomial n a) = X ^ n * E (C a) := fun n a => by
    rw [← C_mul_X_pow_eq_monomial, E.leibniz, E.leibniz_pow, hX]; simp
  have step : ∀ N r, (∀ n, N ≤ n → (rho r).coeff n = 0) → E (C r) = 0 := by
    intro N
    induction N with
    | zero => intro r hr; rw [← coeff_zero' h r, hr 0 le_rfl]; simp
    | succ N ih =>
      intro r hr
      have h0 := hE r
      rwa [(rho r).as_sum_range' _ (lt_add_one _), map_sum, Finset.sum_range_succ',
        Finset.sum_eq_zero fun n _ => by
          rw [hmon, ih _ fun i hi => by
            rw [rho_coeff h, hasseDeriv_coeff, hr _ (by omega), mul_zero], mul_zero],
        zero_add, hmon, coeff_zero' h, pow_zero, one_mul] at h0
  have hC : ∀ r, E (C r) = 0 := fun r => step _ r fun _ => coeff_eq_zero_of_natDegree_lt
  ext f : 1
  rw [f.as_sum_range' _ (lt_add_one _)]
  simp [hmon, hC]

end ring

section module
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

variable (k R) in
def sl (n : ℕ) : M →ₗ[k] PolynomialModule R M := (PolynomialModule.lsingle R n).restrictScalars k

lemma sl_apply (n : ℕ) (m : M) : sl k R n m = PolynomialModule.single R n m := rfl

def dR (δ : Module.End k M) : PolynomialModule R M →ₗ[k] PolynomialModule R M :=
  Finsupp.lsum k (fun n => n • sl k R (n - 1) - sl k R n ∘ₗ δ) ∘ₗ
    (PolynomialModule.coeffLinearEquiv R k).toLinearMap

lemma dR_single (δ : Module.End k M) (n : ℕ) (m : M) :
    dR (R := R) δ (PolynomialModule.single R n m) =
      n • PolynomialModule.single R (n - 1) m - PolynomialModule.single R n (δ m) := by
  simp [dR, sl_apply]

lemma dR_coeff (δ : Module.End k M) (v : PolynomialModule R M) (n : ℕ) :
    (dR δ v).coeff n = (n + 1) • v.coeff (n + 1) - δ (v.coeff n) := by
  induction v using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, hx, hy, smul_add]
    abel
  | single i m =>
    have hxy : ∀ a b : PolynomialModule R M, (a - b).coeff n = a.coeff n - b.coeff n :=
      fun _ _ => rfl
    have hsm : ∀ a : PolynomialModule R M, (i • a).coeff n = i • a.coeff n := fun _ => rfl
    rw [dR_single, hxy, hsm]
    simp only [PolynomialModule.coeff_single, Finsupp.single_apply]
    rcases i with _ | i
    · by_cases h0 : 0 = n
      · subst h0; simp
      · simp [h0]
    · by_cases h1 : i = n
      · subst h1; simp
      · by_cases h2 : i + 1 = n
        · subst h2; simp
        · simp [h1, h2]

lemma eval_zero_eq (v : PolynomialModule R M) :
    PolynomialModule.eval (0 : R) v = v.coeff 0 := by
  induction v using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single i m => rcases i with _ | i <;> simp

lemma dR_smul (D : Derivation k R R) (δ : Module.End k M)
    (hδ : ∀ (r : R) (m : M), δ (r • m) = D r • m + r • δ m) (f : R[X])
    (v : PolynomialModule R M) : dR δ (f • v) = th D f • v + f • dR δ v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]; abel
  | monomial i r =>
    induction v using PolynomialModule.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | single j m =>
      have h1 : i • PolynomialModule.single R (i - 1 + j) (r • m) =
          i • PolynomialModule.single R (i + j - 1) (r • m) := by
        rcases i with _ | i
        · simp
        · congr 2; omega
      have h2 : j • PolynomialModule.single R (i + (j - 1)) (r • m) =
          j • PolynomialModule.single R (i + j - 1) (r • m) := by
        rcases j with _ | j
        · simp
        · congr 2
      rw [PolynomialModule.monomial_smul_single, dR_single, dR_single, th_monomial, sub_smul,
        smul_sub, smul_assoc, smul_comm (monomial i r) j]
      simp only [PolynomialModule.monomial_smul_single]
      rw [h1, h2, hδ, add_smul, PolynomialModule.single_add]
      abel

lemma vanish (v : PolynomialModule R M) : ∃ N, ∀ n, N ≤ n → v.coeff n = 0 := by
  obtain ⟨N, hN⟩ := v.coeff.support.exists_nat_subset_range
  exact ⟨N, fun n hn => Finsupp.notMem_support_iff.1 fun h => by simpa [not_lt.2 hn] using hN h⟩

lemma ps (δ : Module.End k M) (n : ℕ) (m : M) : (δ ^ (n + 1)) m = δ ((δ ^ n) m) := by
  rw [pow_succ', Module.End.mul_apply]

variable [CharZero k]

lemma fne (n : ℕ) : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero

lemma up (δ : Module.End k M) (a b : M) (n : ℕ) (x y : M)
    (h : (n + 1) • a - δ b = x) (hb : (n.factorial : k) • b = y) :
    ((n + 1).factorial : k) • a = δ y + (n.factorial : k) • x := by
  rw [← h, ← hb, map_smul, smul_sub, Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul k (n + 1) a]
  abel

lemma kf (δ : Module.End k M) (v : PolynomialModule R M) (n : ℕ)
    (hv : ∀ i < n, (dR δ v).coeff i = 0) :
    (n.factorial : k) • v.coeff n = (δ ^ n) (v.coeff 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := dR_coeff δ v n
    rw [hv n (by omega)] at h
    rw [up δ _ _ n 0 _ h.symm (ih fun i hi => hv i (by omega)), smul_zero, add_zero, ps]

lemma ker_formula (δ : Module.End k M) (v : PolynomialModule R M) (hv : dR δ v = 0) (n : ℕ) :
    (n.factorial : k) • v.coeff n = (δ ^ n) (v.coeff 0) :=
  kf δ v n fun i _ => by simp [hv]

def kerMap (δ : Module.End k M) :
    LinearMap.ker (dR (R := R) δ) →ₗ[k] Module.End.maxGenEigenspace δ 0 :=
  LinearMap.codRestrict _
    { toFun := fun v => (v : PolynomialModule R M).coeff 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun v => by
      rw [Module.End.mem_maxGenEigenspace]
      obtain ⟨N, hN⟩ := vanish v.1
      refine ⟨N, ?_⟩
      rw [zero_smul, sub_zero]
      have := ker_formula δ v.1 v.2 N
      rw [hN N le_rfl, smul_zero] at this
      exact this.symm)

lemma kerMap_bij (δ : Module.End k M) : Function.Bijective (kerMap (R := R) δ) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv =>
      Subtype.ext (PolynomialModule.ext (Finsupp.ext fun n => ?_))
    have := ker_formula δ v.1 v.2 n
    rw [show v.1.coeff 0 = 0 from congr_arg Subtype.val hv, map_zero, smul_eq_zero] at this
    exact this.resolve_left (fne n)
  · rintro ⟨m, hm⟩
    rw [Module.End.mem_maxGenEigenspace] at hm
    obtain ⟨N, hN⟩ := hm
    rw [zero_smul, sub_zero] at hN
    let v : PolynomialModule R M :=
      ∑ i ∈ Finset.range N, PolynomialModule.single R i ((i.factorial : k)⁻¹ • (δ ^ i) m)
    have hv : ∀ n, v.coeff n = (n.factorial : k)⁻¹ • (δ ^ n) m := by
      intro n
      simp only [v, PolynomialModule.coeff_sum, Finsupp.finsetSum_apply,
        PolynomialModule.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_ite_eq' (Finset.range N) n]
      split_ifs with hn
      · rfl
      · rw [Module.End.pow_map_zero_of_le (by simpa using hn) hN, smul_zero]
    have hd : dR δ v = 0 := by
      ext n
      rw [dR_coeff, hv, hv, map_smul, ← ps, ← Nat.cast_smul_eq_nsmul k, smul_smul]
      have : ((n + 1 : ℕ) : k) * ((n + 1).factorial : k)⁻¹ = (n.factorial : k)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]
      rw [this, sub_self]
      rfl
    exact ⟨⟨v, hd⟩, Subtype.ext ((hv 0).trans (by simp))⟩

lemma rel (δ : Module.End k M) (n : ℕ) (m : M) :
    (n + 1) • PolynomialModule.single R n m - PolynomialModule.single R (n + 1) (δ m) ∈
      LinearMap.range (dR (R := R) δ) :=
  ⟨PolynomialModule.single R (n + 1) m, by rw [dR_single, Nat.add_sub_cancel]⟩

lemma raise (δ : Module.End k M) (j n : ℕ) (m : M) :
    ∃ c : k, PolynomialModule.single R n m - PolynomialModule.single R (n + j) (c • (δ ^ j) m) ∈
      LinearMap.range (dR (R := R) δ) := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨((n + j + 1 : ℕ) : k)⁻¹ * c, ?_⟩
    have h2 := Submodule.smul_mem _ ((n + j + 1 : ℕ) : k)⁻¹ (rel (R := R) δ (n + j) (c • (δ ^ j) m))
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_smul,
      ← sl_apply (k := k) (n + j + 1), ← (sl k R (n + j + 1)).map_smul, sl_apply, δ.map_smul,
      smul_smul, ← ps] at h2
    have h3 := add_mem hc h2
    rwa [sub_add_sub_cancel] at h3

lemma repr (δ : Module.End k M) (v : PolynomialModule R M) :
    ∃ (n : ℕ) (m : M), v - PolynomialModule.single R n m ∈ LinearMap.range (dR (R := R) δ) := by
  induction v using PolynomialModule.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨n, m, h1⟩ := hx
    obtain ⟨n', m', h2⟩ := hy
    obtain ⟨c, h3⟩ := raise (R := R) δ n' n m
    obtain ⟨c', h4⟩ := raise (R := R) δ n n' m'
    refine ⟨n + n', c • (δ ^ n') m + c' • (δ ^ n) m', ?_⟩
    rw [add_comm n' n] at h4
    have h6 := add_mem (add_mem h1 h3) (add_mem h2 h4)
    rwa [sub_add_sub_cancel, sub_add_sub_cancel, ← add_sub_add_comm,
      ← PolynomialModule.single_add] at h6
  | single n m => exact ⟨n, m, by simp⟩

lemma deep (δ : Module.End k M) (n : ℕ) (x : M) :
    PolynomialModule.single R n ((δ ^ (n + 1)) x) ∈ LinearMap.range (dR (R := R) δ) := by
  induction n with
  | zero => exact ⟨-PolynomialModule.single R 0 x, by simp [dR_single]⟩
  | succ n ih =>
    have h2 := sub_mem (Submodule.smul_mem _ ((n + 1 : ℕ) : k) ih) (rel (R := R) δ n ((δ ^ (n + 1)) x))
    rwa [Nat.cast_smul_eq_nsmul k, sub_sub_cancel, ← ps] at h2

lemma vanish_iff (δ : Module.End k M) (n : ℕ) (m : M) :
    PolynomialModule.single R n m ∈ LinearMap.range (dR (R := R) δ) ↔
      ∃ (j : ℕ) (x : M), (δ ^ j) m = (δ ^ (j + n + 1)) x := by
  constructor
  · rintro ⟨w, hw⟩
    have hc : ∀ i, (i + 1) • w.coeff (i + 1) - δ (w.coeff i) = if n = i then m else 0 := by
      intro i
      rw [← dR_coeff, hw, PolynomialModule.coeff_single, Finsupp.single_apply]
    have h2 : ∀ j, ((n + 1 + j).factorial : k) • w.coeff (n + 1 + j) =
        (δ ^ j) ((δ ^ (n + 1)) (w.coeff 0) + (n.factorial : k) • m) := by
      intro j
      induction j with
      | zero =>
        rw [add_zero, up δ _ _ n m _ ((hc n).trans (if_pos rfl)) (kf δ w n fun i hi => by
          rw [hw, PolynomialModule.coeff_single, Finsupp.single_apply, if_neg (by omega)]),
          ps, pow_zero, Module.End.one_apply]
      | succ j ih =>
        rw [← add_assoc, up δ _ _ (n + 1 + j) 0 _ ((hc _).trans (if_neg (by omega))) ih, smul_zero,
          add_zero]
        exact (ps δ j _).symm
    obtain ⟨N, hN⟩ := vanish w
    have h3 := h2 N
    rw [hN _ (by omega), smul_zero, map_add, map_smul, ← Module.End.mul_apply, ← pow_add] at h3
    refine ⟨N, -((n.factorial : k)⁻¹ • w.coeff 0), ?_⟩
    have h4 : (n.factorial : k) • (δ ^ N) m = -(δ ^ (N + (n + 1))) (w.coeff 0) :=
      (neg_eq_of_add_eq_zero_right h3.symm).symm
    rw [map_neg, map_smul, ← smul_neg, add_assoc, ← h4, smul_smul, inv_mul_cancel₀ (fne n),
      one_smul]
  · rintro ⟨j, x, hx⟩
    obtain ⟨c, hc⟩ := raise (R := R) δ j n (m - (δ ^ (n + 1)) x)
    have h0 : (δ ^ j) (m - (δ ^ (n + 1)) x) = 0 := by
      rw [map_sub, hx, ← Module.End.mul_apply, ← pow_add, add_assoc, sub_self]
    rw [h0, smul_zero, PolynomialModule.single_zero, sub_zero] at hc
    have h1 := add_mem hc (deep (R := R) δ n x)
    rwa [← PolynomialModule.single_add, sub_add_cancel] at h1

end module

end OMAaux379475

open OMAaux379475 in
theorem OMA.solution : type_of% @OMA.S_mo_379475.main := by
  intro k R _ _ _ _ rho h
  refine ⟨gen h, fun r => rfl, th (gen h), th_monomial _, th_X _, th_rho h,
    fun E hE => sub_eq_zero.1 (der_zero h _ (fun r => by simp [hE, th_rho h]) (by simp [th_X])),
    fun M _ _ _ _ F => ?_⟩
  have hs := dR_smul _ _ (F.leibniz (gen h))
  refine ⟨dR (F.nabla (gen h)), dR_single _, hs, fun r v => by simp [hs, th_rho h],
    ⟨.ofBijective (kerMap _) (kerMap_bij _), fun v => by rw [eval_zero_eq]; rfl⟩,
    fun r v => by rw [PolynomialModule.eval_smul, h.zero_act], repr _, vanish_iff _⟩
