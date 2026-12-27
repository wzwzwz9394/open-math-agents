import OMAStatements.S_mo_506477

open scoped BigOperators Matrix
open Matrix OMA.S_mo_506477

private theorem hessian_congruence {A ι κ : Type*} [CommRing A] [Fintype ι]
    {m : Ideal A} (x : ι → m) (y : κ → m) (P : Matrix κ ι A)
    (hy : ∀ i, (y i : A) = ∑ j, P i j * (x j : A)) :
    hessianMatrix y = P * hessianMatrix x * P.transpose := by
  ext i j
  change (y i : A) * (y j : A) = _
  rw [hy i, hy j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hessianMatrix, hessian,
    LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem matrices_of_generators {A ι : Type*} [CommRing A] [Fintype ι]
    {m : Ideal A} (x y : ι → m)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = m) :
    ∃ P : Matrix ι ι A, P *ᵥ (fun i => (x i : A)) = fun i => (y i : A) := by
  choose P hP using fun i => (Submodule.mem_span_range_iff_exists_fun A).mp
    (by rw [hx]; exact (y i).2 : (y i : A) ∈ Ideal.span (Set.range fun j => (x j : A)))
  exact ⟨P, funext hP⟩

private theorem minimal_congruence {A ι : Type*} [CommRing A] [IsLocalRing A] [Fintype ι]
    [DecidableEq ι] (x y : ι → IsLocalRing.maximalIdeal A)
    (hx : Ideal.span (Set.range fun i => (x i : A)) = IsLocalRing.maximalIdeal A)
    (hy : Ideal.span (Set.range fun i => (y i : A)) = IsLocalRing.maximalIdeal A)
    (hmin : ∀ c : ι → A, (∑ j, c j * (x j : A)) = 0 →
      ∀ j, c j ∈ IsLocalRing.maximalIdeal A) :
    ∃ P : Matrix ι ι A, IsUnit P ∧ hessianMatrix y = P * hessianMatrix x * P.transpose := by
  obtain ⟨P, hP⟩ := matrices_of_generators x y hx
  obtain ⟨Q, hQ⟩ := matrices_of_generators y x hy
  have h0 : (Q * P - 1) *ᵥ (fun i => (x i : A)) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, hP, hQ, one_mulVec, sub_self]
  have hres : (IsLocalRing.residue A).mapMatrix (Q * P - 1) = 0 := by
    ext i j
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hmin ((Q * P - 1) i) (congrFun h0 i) j)
  rw [map_sub, map_one, sub_eq_zero] at hres
  refine ⟨P, P.isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_right
    ((IsLocalRing.residue_ne_zero_iff_isUnit (Q.det * P.det)).mp ?_)),
    hessian_congruence x y P fun i => (congrFun hP i).symm⟩
  rw [← det_mul, RingHom.map_det, hres, det_one]
  exact one_ne_zero

private theorem contraction_hessian {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    {m : Ideal A} (x : ι → m) (ell : A →ₗ[k] k) (F : MvPolynomial ι k)
    (hF : ∀ d, F.coeff d = dualCoeff x ell 1 d) (i j : ι) (d : ι →₀ ℕ) :
    (F.divMonomial (Finsupp.single j 1) |>.divMonomial (Finsupp.single i 1)).coeff d =
      dualCoeff x ell (hessianMatrix x i j) d := by
  simp only [MvPolynomial.coeff_divMonomial, hF, dualCoeff, one_mul,
    MvPolynomial.monomial_single_add, pow_one, map_mul, MvPolynomial.aeval_X]
  congr 1
  change (x j : A) * ((x i : A) * _) = ((x i : A) * (x j : A)) * _
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_506477.main :=
  ⟨fun A _ _ _ => (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing,
    fun A _ m a b => ⟨mul_comm _ _, pow_two m ▸ Ideal.mul_mem_mul a.2 b.2⟩,
    fun A B _ _ _ _ e a b a' b' ha hb => by
      change (a' : B) * (b' : B) = e ((a : A) * (b : A))
      rw [ha, hb, map_mul],
    @hessian_congruence, @minimal_congruence,
    fun k A ι _ _ _ m x P => by
      funext i j
      change P.orbit ((x i : A) * (x j : A)) = _
      rw [P.coordinate_action, ← mul_one (x j : A), P.coordinate_action],
    @contraction_hessian⟩
