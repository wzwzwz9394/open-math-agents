import OMAStatements.S_mo_67097
open OMA.S_mo_67097

namespace CE
open MvPolynomial

/-! ## Shared definitions -/

abbrev P := MvPolynomial (Fin 5) ℂ
abbrev K := FractionRing P

/-- The five coordinates `x, y, s, a, b`. -/
noncomputable def v (n : Fin 5) : K := algebraMap P K (X n)

noncomputable def c : K := (v 2 ^ 2 - v 1 ^ 3 * v 3) / v 0 ^ 3
noncomputable def d : K := (v 2 ^ 3 - 2 * v 1 ^ 3 * v 3 * v 2 + v 1 ^ 4 * v 4) / v 0 ^ 4

/-- `L0 = ℂ[x, x⁻¹, y, s, a, b]` inside the fraction field. -/
noncomputable def L0 : Subalgebra ℂ K where
  carrier := {z | ∃ (N : ℕ) (p : P), v 0 ^ N * z = algebraMap P K p}
  mul_mem' := by
    rintro z w ⟨N, p, hp⟩ ⟨M, q, hq⟩
    exact ⟨N + M, p * q, by rw [map_mul, ← hp, ← hq]; ring⟩
  add_mem' := by
    rintro z w ⟨N, p, hp⟩ ⟨M, q, hq⟩
    refine ⟨N + M, X 0 ^ M * p + X 0 ^ N * q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hq]
    simp only [v]; ring
  algebraMap_mem' r := ⟨0, C r, by
    rw [pow_zero, one_mul, IsScalarTower.algebraMap_apply ℂ P K]; rfl⟩

/-- `A = L0 ∩ i⁻¹(L0)`. -/
noncomputable def A (i : K ≃ₐ[ℂ] K) : Subalgebra ℂ K := L0 ⊓ L0.comap (i : K →ₐ[ℂ] K)

/-- Formulas for the two involutions. -/
structure Inv (i j : K ≃ₐ[ℂ] K) : Prop where
  i0 : i (v 0) = v 1
  i1 : i (v 1) = v 0
  i2 : i (v 2) = v 2
  i3 : i (v 3) = c
  i4 : i (v 4) = d
  j0 : j (v 0) = v 0
  j1 : j (v 1) = v 3
  j2 : j (v 2) = - v 4
  j3 : j (v 3) = v 1
  j4 : j (v 4) = - v 2
  ii : ∀ z, i (i z) = z
  jj : ∀ z, j (j z) = z

/-! ## Helper 2: automorphisms -/

theorem h2_fin {p : Fin 5 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) :
    ∀ n, p n := by
  intro n
  fin_cases n <;> assumption

theorem h2_v_ne (n : Fin 5) : v n ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective P K)).2 (X_ne_zero n)

theorem h2_map (Φ : K →ₐ[ℂ] K) (p : P) :
    Φ (algebraMap P K p) = aeval (fun n => Φ (v n)) p := by
  have h : Φ.comp (IsScalarTower.toAlgHom ℂ P K) = aeval (fun n => Φ (v n)) :=
    MvPolynomial.algHom_ext fun n => by
      rw [aeval_X]; rfl
  exact DFunLike.congr_fun h p

theorem h2_ext (Φ Ψ : K →ₐ[ℂ] K) (h : ∀ n, Φ (v n) = Ψ (v n)) : Φ = Ψ := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := P)
  intro p
  show Φ (algebraMap P K p) = Ψ (algebraMap P K p)
  rw [h2_map, h2_map]
  simp only [h]

theorem h2_lift (f : Fin 5 → K) (hf : Function.Injective (aeval f : P →ₐ[ℂ] K)) :
    ∃ Φ : K →ₐ[ℂ] K, ∀ n, Φ (v n) = f n := by
  refine ⟨IsFractionRing.liftAlgHom (g := (aeval f : P →ₐ[ℂ] K)) hf, fun n => ?_⟩
  exact (IsFractionRing.lift_algebraMap (K := K) (g := (aeval f : P →ₐ[ℂ] K).toRingHom) hf (X n)).trans
    (aeval_X f n)

theorem h2_poly_inj (f : Fin 5 → P) (hf : Function.Injective (aeval f : P →ₐ[ℂ] P)) :
    ∃ Φ : K →ₐ[ℂ] K, ∀ n, Φ (v n) = algebraMap P K (f n) := by
  apply h2_lift (fun n => algebraMap P K (f n))
  have h1 : (aeval (fun n => algebraMap P K (f n)) : P →ₐ[ℂ] K) =
      (IsScalarTower.toAlgHom ℂ P K).comp (aeval f) :=
    MvPolynomial.algHom_ext fun n => by
      rw [aeval_X, AlgHom.comp_apply, aeval_X]; rfl
  rw [h1, AlgHom.coe_comp]
  exact Function.Injective.comp (IsFractionRing.injective P K) hf

theorem h2_poly (f f' : Fin 5 → P) (h : ∀ n, aeval f' (f n) = X n) :
    ∃ Φ : K →ₐ[ℂ] K, ∀ n, Φ (v n) = algebraMap P K (f n) := by
  apply h2_poly_inj
  have h2 : (aeval f' : P →ₐ[ℂ] P).comp (aeval f) = AlgHom.id ℂ P :=
    MvPolynomial.algHom_ext fun n => by
      rw [AlgHom.comp_apply, aeval_X, h]; rfl
  exact Function.LeftInverse.injective (g := (aeval f' : P →ₐ[ℂ] P))
    fun p => DFunLike.congr_fun h2 p

theorem h2_undo (Ψ : K →ₐ[ℂ] K) (f : Fin 5 → K) (h : ∀ n, Ψ (f n) = v n) :
    ∃ Φ : K →ₐ[ℂ] K, ∀ n, Φ (v n) = f n := by
  apply h2_lift
  have h1 : Ψ.comp (aeval f) = IsScalarTower.toAlgHom ℂ P K :=
    MvPolynomial.algHom_ext fun n => by
      rw [AlgHom.comp_apply, aeval_X, h]; rfl
  have e : ∀ p : P, Ψ (aeval f p) = algebraMap P K p := fun p => DFunLike.congr_fun h1 p
  intro p q hpq
  apply IsFractionRing.injective P K
  rw [← e p, ← e q, hpq]

theorem h2_eval (f : Fin 5 → P) (u : Fin 5 → ℂ) (p : P) :
    eval u (aeval f p) = eval (fun n => eval u (f n)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem h2_equiv (Φ : K →ₐ[ℂ] K) (h : ∀ n, Φ (Φ (v n)) = v n) :
    ∃ e : K ≃ₐ[ℂ] K, (∀ z, e z = Φ z) ∧ ∀ z, e (e z) = z := by
  have h1 : Φ.comp Φ = AlgHom.id ℂ K := h2_ext _ _ fun n => h n
  exact ⟨AlgEquiv.ofAlgHom Φ Φ h1 h1, fun z => rfl, fun z => DFunLike.congr_fun h1 z⟩

theorem h2_exists_S : ∃ S : K →ₐ[ℂ] K, S (v 0) = v 0 ∧ S (v 1) = v 1 ∧ S (v 2) = v 2 ∧
    S (v 3) = v 1 ^ 3 * v 3 ∧ S (v 4) = v 1 ^ 4 * v 4 := by
  obtain ⟨S, hS⟩ := h2_poly_inj ![X 0, X 1, X 2, X 1 ^ 3 * X 3, X 1 ^ 4 * X 4] (by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : (X 1 : P) * p = 0 := by
      apply MvPolynomial.funext
      intro t
      rw [map_mul, eval_X, map_zero]
      by_cases ht : t 1 = 0
      · rw [ht, zero_mul]
      · have h2 := h2_eval ![X 0, X 1, X 2, X 1 ^ 3 * X 3, X 1 ^ 4 * X 4]
          ![t 0, t 1, t 2, t 3 / t 1 ^ 3, t 4 / t 1 ^ 4] p
        have h3 : (fun n => eval ![t 0, t 1, t 2, t 3 / t 1 ^ 3, t 4 / t 1 ^ 4]
            ((![X 0, X 1, X 2, X 1 ^ 3 * X 3, X 1 ^ 4 * X 4] : Fin 5 → P) n)) = t := by
          funext n
          revert n
          refine h2_fin ?_ ?_ ?_ ?_ ?_
          · simp
          · simp
          · simp
          · simp; field_simp
          · simp; field_simp
        rw [h3, hp, map_zero] at h2
        rw [← h2, mul_zero]
    exact (mul_eq_zero.1 h1).resolve_left (X_ne_zero 1))
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [v] using hS 0
  · simpa [v] using hS 1
  · simpa [v] using hS 2
  · simpa [v] using hS 3
  · simpa [v] using hS 4

theorem h2_exists_t : ∃ S : K →ₐ[ℂ] K, S (v 0) = v 1 ∧ S (v 1) = v 0 ∧ S (v 2) = v 2 ∧
    S (v 3) = v 2 ^ 2 - v 3 ∧ S (v 4) = v 2 ^ 3 - (v 3 * v 2 + v 3 * v 2) + v 4 := by
  obtain ⟨S, hS⟩ := h2_poly
    ![X 1, X 0, X 2, X 2 ^ 2 - X 3, X 2 ^ 3 - (X 3 * X 2 + X 3 * X 2) + X 4]
    ![X 1, X 0, X 2, X 2 ^ 2 - X 3, X 2 ^ 3 - (X 3 * X 2 + X 3 * X 2) + X 4] (by
      refine h2_fin ?_ ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp
      · simp
      · simp; ring)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [v] using hS 0
  · simpa [v] using hS 1
  · simpa [v] using hS 2
  · simpa [v] using hS 3
  · simpa [v] using hS 4

theorem h2_exists_i : ∃ i : K ≃ₐ[ℂ] K, i (v 0) = v 1 ∧ i (v 1) = v 0 ∧ i (v 2) = v 2 ∧
    i (v 3) = c ∧ i (v 4) = d ∧ ∀ z, i (i z) = z := by
  have hx := h2_v_ne 0
  have hy := h2_v_ne 1
  obtain ⟨S, s0, s1, s2, s3, s4⟩ := h2_exists_S
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := h2_exists_t
  obtain ⟨R, hR⟩ := h2_undo S ![v 0, v 1, v 2, v 3 / v 1 ^ 3, v 4 / v 1 ^ 4] (by
    refine h2_fin ?_ ?_ ?_ ?_ ?_
    · simpa using s0
    · simpa using s1
    · simpa using s2
    · simp [s1, s3]; field_simp
    · simp [s1, s4]; field_simp)
  have i0 : (S.comp (t.comp R)) (v 0) = v 1 := by simp [hR, t0, s1]
  have i1 : (S.comp (t.comp R)) (v 1) = v 0 := by simp [hR, t1, s0]
  have i2 : (S.comp (t.comp R)) (v 2) = v 2 := by simp [hR, t2, s2]
  have i3 : (S.comp (t.comp R)) (v 3) = c := by simp [hR, t1, t3, s0, s2, s3, c]
  have i4 : (S.comp (t.comp R)) (v 4) = d := by
    simp [hR, t1, t4, s0, s2, s3, s4, d]; ring
  generalize S.comp (t.comp R) = I at i0 i1 i2 i3 i4
  obtain ⟨i, hi, hii⟩ := h2_equiv I (by
    refine h2_fin ?_ ?_ ?_ ?_ ?_
    · rw [i0, i1]
    · rw [i1, i0]
    · rw [i2, i2]
    · rw [i3, c]
      simp only [map_div₀, map_sub, map_mul, map_pow, i0, i1, i2, i3, c]
      field_simp; ring
    · rw [i4, d]
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, i0, i1, i2, i3, i4, c, d]
      field_simp; ring)
  exact ⟨i, by rw [hi, i0], by rw [hi, i1], by rw [hi, i2], by rw [hi, i3], by rw [hi, i4], hii⟩

theorem h2_exists_j : ∃ j : K ≃ₐ[ℂ] K, j (v 0) = v 0 ∧ j (v 1) = v 3 ∧ j (v 2) = - v 4 ∧
    j (v 3) = v 1 ∧ j (v 4) = - v 2 ∧ ∀ z, j (j z) = z := by
  obtain ⟨S, hS⟩ := h2_poly ![X 0, X 3, - X 4, X 1, - X 2] ![X 0, X 3, - X 4, X 1, - X 2] (by
      refine h2_fin ?_ ?_ ?_ ?_ ?_ <;> simp)
  have j0 : S (v 0) = v 0 := by simpa [v] using hS 0
  have j1 : S (v 1) = v 3 := by simpa [v] using hS 1
  have j2 : S (v 2) = - v 4 := by simpa [v] using hS 2
  have j3 : S (v 3) = v 1 := by simpa [v] using hS 3
  have j4 : S (v 4) = - v 2 := by simpa [v] using hS 4
  obtain ⟨j, hj, hjj⟩ := h2_equiv S (by
    refine h2_fin ?_ ?_ ?_ ?_ ?_ <;> simp [j0, j1, j2, j3, j4])
  exact ⟨j, by rw [hj, j0], by rw [hj, j1], by rw [hj, j2], by rw [hj, j3], by rw [hj, j4], hjj⟩

theorem h2_exists_scale (r r' : Fin 5 → ℂ) (h : ∀ n, r n * r' n = 1) :
    ∃ S : K →ₐ[ℂ] K, ∀ n, S (v n) = algebraMap ℂ K (r n) * v n := by
  obtain ⟨S, hS⟩ := h2_poly (fun n => C (r n) * X n) (fun n => C (r' n) * X n) (by
    intro n
    simp only [map_mul, aeval_X, algHom_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, h, C_1, one_mul])
  refine ⟨S, fun n => ?_⟩
  rw [hS, map_mul, IsScalarTower.algebraMap_apply ℂ P K]
  rfl

theorem h2_exists_h : ∃ h : K →ₐ[ℂ] K, h (v 0) = v 0 ∧ h (v 1) = 2 * v 1 ∧ h (v 2) = 2 * v 2 ∧
    h (v 3) = v 3 / 2 ∧ h (v 4) = v 4 / 2 := by
  obtain ⟨S, hS⟩ := h2_exists_scale ![1, 2, 2, 1/2, 1/2] ![1, 1/2, 1/2, 2, 2] (by
    refine h2_fin ?_ ?_ ?_ ?_ ?_ <;> simp)
  have e2 : algebraMap ℂ K 2 = 2 := map_ofNat (algebraMap ℂ K) 2
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; simp
  · rw [hS]; simp [e2]
  · rw [hS]; simp [e2]
  · rw [hS]; simp [e2]; ring
  · rw [hS]; simp [e2]; ring

theorem h2_exists_g : ∃ h : K →ₐ[ℂ] K, h (v 0) = 2 * v 0 ∧ h (v 1) = 2 * v 1 ∧
    h (v 2) = 4 * v 2 ∧ h (v 3) = 2 * v 3 ∧ h (v 4) = 4 * v 4 := by
  obtain ⟨S, hS⟩ := h2_exists_scale ![2, 2, 4, 2, 4] ![1/2, 1/2, 1/4, 1/2, 1/4] (by
    refine h2_fin ?_ ?_ ?_ ?_ ?_ <;> simp)
  have e2 : algebraMap ℂ K 2 = 2 := map_ofNat (algebraMap ℂ K) 2
  have e4 : algebraMap ℂ K 4 = 4 := map_ofNat (algebraMap ℂ K) 4
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hS] <;> simp [e2, e4]

theorem exists_autos : ∃ (i j : K ≃ₐ[ℂ] K) (h : K →ₐ[ℂ] K), Inv i j ∧
    h (v 0) = v 0 ∧ h (v 1) = 2 * v 1 ∧ h (v 2) = 2 * v 2 ∧ h (v 3) = v 3 / 2 ∧ h (v 4) = v 4 / 2 ∧
    ∀ n : ℕ, h ((fun z => i (j z))^[n] (v 0)) = 2 ^ n * (fun z => i (j z))^[n] (v 0) := by
  have hx := h2_v_ne 0
  obtain ⟨i, i0, i1, i2, i3, i4, ii⟩ := h2_exists_i
  obtain ⟨j, j0, j1, j2, j3, j4, jj⟩ := h2_exists_j
  obtain ⟨h, h0, h1, h2, h3, h4⟩ := h2_exists_h
  obtain ⟨g, g0, g1, g2, g3, g4⟩ := h2_exists_g
  refine ⟨i, j, h, ⟨i0, i1, i2, i3, i4, j0, j1, j2, j3, j4, ii, jj⟩, h0, h1, h2, h3, h4, ?_⟩
  have e1 : h.comp ((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)) =
      ((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)).comp (g.comp h) := by
    refine h2_ext _ _ fun n => ?_
    show h (i (j (v n))) = i (j (g (h (v n))))
    revert n
    refine h2_fin ?_ ?_ ?_ ?_ ?_ <;>
      simp only [map_div₀, map_sub, map_add, map_neg, map_mul,
        map_pow, map_ofNat, i0, i1, i2, i3, i4, j0, j1, j2, j3, j4, h0, h1, h2, h3, h4,
        g0, g1, g2, g3, g4, c, d] <;> (try field_simp) <;> (try ring)
  have e2 : g.comp ((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)) =
      ((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)).comp g := by
    refine h2_ext _ _ fun n => ?_
    show g (i (j (v n))) = i (j (g (v n)))
    revert n
    refine h2_fin ?_ ?_ ?_ ?_ ?_ <;>
      simp only [map_div₀, map_sub, map_add, map_neg, map_mul,
        map_pow, map_ofNat, i0, i1, i2, i3, i4, j0, j1, j2, j3, j4,
        g0, g1, g2, g3, g4, c, d] <;> (try field_simp) <;> (try ring)
  have e1' : ∀ z, h (i (j z)) = i (j (g (h z))) := fun z => DFunLike.congr_fun e1 z
  have e2' : ∀ z, g (i (j z)) = i (j (g z)) := fun z => DFunLike.congr_fun e2 z
  have hg : ∀ n : ℕ, g ((fun z => i (j z))^[n] (v 0)) = 2 * (fun z => i (j z))^[n] (v 0) := by
    intro n
    induction n with
    | zero => exact g0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [e2', ih, map_mul, map_ofNat]
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [e1', ih, hg, map_mul, map_pow, map_ofNat]
    ring

/-! ## Helper 2: `T` and `T⁻¹` preserve `A` -/

theorem h2_v_mem (n : Fin 5) : v n ∈ L0 := ⟨0, X n, by rw [pow_zero, one_mul]; rfl⟩

theorem h2_inv_mem : (v 0)⁻¹ ∈ L0 :=
  ⟨1, 1, by rw [pow_one, map_one, mul_inv_cancel₀ (h2_v_ne 0)]⟩

theorem h2_div_mem {z : K} (n : ℕ) (hz : z ∈ L0) : z / v 0 ^ n ∈ L0 := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact L0.mul_mem hz (L0.pow_mem h2_inv_mem n)

theorem h2_nat_mem (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K) ∈ L0 :=
  natCast_mem L0 n

theorem h2_c_mem : c ∈ L0 := by
  have h1 := h2_v_mem 1
  have h2 := h2_v_mem 2
  have h3 := h2_v_mem 3
  exact h2_div_mem 3 (L0.sub_mem (L0.pow_mem h2 2) (L0.mul_mem (L0.pow_mem h1 3) h3))

theorem h2_d_mem : d ∈ L0 := by
  have h1 := h2_v_mem 1
  have h2 := h2_v_mem 2
  have h3 := h2_v_mem 3
  have h4 := h2_v_mem 4
  exact h2_div_mem 4 (L0.add_mem (L0.sub_mem (L0.pow_mem h2 3)
    (L0.mul_mem (L0.mul_mem (L0.mul_mem (h2_nat_mem 2) (L0.pow_mem h1 3)) h3) h2))
    (L0.mul_mem (L0.pow_mem h1 4) h4))

theorem h2_closure (Φ : K →ₐ[ℂ] K) (S : Subalgebra ℂ K) (h0 : (Φ (v 0))⁻¹ ∈ S)
    (h : ∀ n, Φ (v n) ∈ S) {z : K} (hz : z ∈ L0) : Φ z ∈ S := by
  obtain ⟨N, p, hp⟩ := hz
  have h1 : Φ (algebraMap P K p) ∈ S := by
    rw [h2_map]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => rw [algHom_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p n hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (h n)
  have h2 : Φ (v 0) ≠ 0 := (map_ne_zero_iff _ Φ.toRingHom.injective).2 (h2_v_ne 0)
  have h3 : Φ z = (Φ (v 0))⁻¹ ^ N * Φ (algebraMap P K p) := by
    rw [← hp, map_mul, map_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2, one_pow, one_mul]
  rw [h3]
  exact S.mul_mem (S.pow_mem h0 N) h1

/-- The elements that a power of `g` moves into `L0`. -/
noncomputable def h2_loc (g : K) (hg : g ∈ L0) : Subalgebra ℂ K where
  carrier := {z | ∃ M : ℕ, g ^ M * z ∈ L0}
  mul_mem' := by
    rintro z w ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have := L0.mul_mem hN hM
    rwa [show g ^ N * z * (g ^ M * w) = g ^ (N + M) * (z * w) by ring] at this
  add_mem' := by
    rintro z w ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have := L0.add_mem (L0.mul_mem (L0.pow_mem hg M) hN) (L0.mul_mem (L0.pow_mem hg N) hM)
    rwa [show g ^ M * (g ^ N * z) + g ^ N * (g ^ M * w) = g ^ (N + M) * (z + w) by ring] at this
  algebraMap_mem' r := ⟨0, by rw [pow_zero, one_mul]; exact L0.algebraMap_mem r⟩

theorem h2_loc_of {g : K} (hg : g ∈ L0) {z : K} (hz : z ∈ L0) : z ∈ h2_loc g hg :=
  ⟨0, by rwa [pow_zero, one_mul]⟩

theorem h2_loc_of' {g : K} (hg : g ∈ L0) {z : K} (hz : g * z ∈ L0) : z ∈ h2_loc g hg :=
  ⟨1, by rwa [pow_one]⟩

theorem h2_j_mem {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ L0) : j z ∈ L0 := by
  refine h2_closure (j : K →ₐ[ℂ] K) L0 ?_ ?_ hz
  · show (j (v 0))⁻¹ ∈ L0
    rw [H.j0]; exact h2_inv_mem
  · intro n
    show j (v n) ∈ L0
    revert n
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show j (v 0) ∈ L0
      rw [H.j0]; exact h2_v_mem 0
    · exact H.j1 ▸ h2_v_mem 3
    · exact H.j2 ▸ L0.neg_mem (h2_v_mem 4)
    · exact H.j3 ▸ h2_v_mem 1
    · exact H.j4 ▸ L0.neg_mem (h2_v_mem 2)

theorem h2_i_mem {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ L0) :
    ∃ N : ℕ, v 1 ^ N * i z ∈ L0 := by
  refine h2_closure (i : K →ₐ[ℂ] K) (h2_loc (v 1) (h2_v_mem 1)) ?_ ?_ hz
  · show (i (v 0))⁻¹ ∈ _
    rw [H.i0]
    apply h2_loc_of'
    rw [mul_inv_cancel₀ (h2_v_ne 1)]; exact L0.one_mem
  · intro n
    show i (v n) ∈ _
    apply h2_loc_of
    revert n
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact H.i0 ▸ h2_v_mem 1
    · exact H.i1 ▸ h2_v_mem 0
    · show i (v 2) ∈ L0
      rw [H.i2]; exact h2_v_mem 2
    · exact H.i3 ▸ h2_c_mem
    · exact H.i4 ▸ h2_d_mem

noncomputable def h2_g : K := v 3 ^ 2 * c * d

theorem h2_g_mem : h2_g ∈ L0 :=
  L0.mul_mem (L0.mul_mem (L0.pow_mem (h2_v_mem 3) 2) h2_c_mem) h2_d_mem

/-- The identities behind `T A = A`. -/
theorem h2_id1 {F : Type} [Field F] (x y s a b C D : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hC : C = (s ^ 2 - y ^ 3 * a) / x ^ 3)
    (hD : D = (s ^ 3 - 2 * y ^ 3 * a * s + y ^ 4 * b) / x ^ 4) :
    a * ((D ^ 2 - C ^ 3 * x) / y ^ 3) =
      ((b * s - y ^ 2 * a ^ 2) / x ^ 4) ^ 2 * y ^ 2 - ((a * s - y * b) / x ^ 3) ^ 2 * x * C := by
  subst hC hD
  field_simp
  ring

theorem h2_id2 {F : Type} [Field F] (x y s a b C D : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hC : C = (s ^ 2 - y ^ 3 * a) / x ^ 3)
    (hD : D = (s ^ 3 - 2 * y ^ 3 * a * s + y ^ 4 * b) / x ^ 4) :
    a ^ 2 * D * ((- D ^ 3 + 2 * C ^ 3 * x * D - C ^ 4 * s) / y ^ 4) =
      - ((b * s - y ^ 2 * a ^ 2) / x ^ 4 * C ^ 4 * a ^ 2 +
        y ^ 2 * (((b * s - y ^ 2 * a ^ 2) / x ^ 4) ^ 2 * y ^ 2 -
          ((a * s - y * b) / x ^ 3) ^ 2 * x * C) ^ 2) := by
  subst hC hD
  field_simp
  ring

theorem h2_iji_mem {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ L0) :
    ∃ M : ℕ, h2_g ^ M * i (j (i z)) ∈ L0 := by
  have hx := h2_v_mem 0
  have hy := h2_v_mem 1
  have hs := h2_v_mem 2
  have ha := h2_v_mem 3
  have hb := h2_v_mem 4
  have hc := h2_c_mem
  have hd := h2_d_mem
  have a3 : (v 3 * v 2 - v 1 * v 4) / v 0 ^ 3 ∈ L0 :=
    h2_div_mem 3 (L0.sub_mem (L0.mul_mem ha hs) (L0.mul_mem hy hb))
  have a4 : (v 4 * v 2 - v 1 ^ 2 * v 3 ^ 2) / v 0 ^ 4 ∈ L0 :=
    h2_div_mem 4 (L0.sub_mem (L0.mul_mem hb hs) (L0.mul_mem (L0.pow_mem hy 2) (L0.pow_mem ha 2)))
  have ac2 : ((v 4 * v 2 - v 1 ^ 2 * v 3 ^ 2) / v 0 ^ 4) ^ 2 * v 1 ^ 2 -
      ((v 3 * v 2 - v 1 * v 4) / v 0 ^ 3) ^ 2 * v 0 * c ∈ L0 :=
    L0.sub_mem (L0.mul_mem (L0.pow_mem a4 2) (L0.pow_mem hy 2))
      (L0.mul_mem (L0.mul_mem (L0.pow_mem a3 2) hx) hc)
  have e1 := h2_id1 (v 0) (v 1) (v 2) (v 3) (v 4) c d (h2_v_ne 0) (h2_v_ne 1) rfl rfl
  have e2 := h2_id2 (v 0) (v 1) (v 2) (v 3) (v 4) c d (h2_v_ne 0) (h2_v_ne 1) rfl rfl
  have ad2 := L0.neg_mem (L0.add_mem (L0.mul_mem (L0.mul_mem a4 (L0.pow_mem hc 4)) (L0.pow_mem ha 2))
    (L0.mul_mem (L0.pow_mem hy 2) (L0.pow_mem ac2 2)))
  rw [← e2] at ad2
  rw [← e1] at ac2
  have k0 : i (j (i (v 0))) = c := by rw [H.i0, H.j1, H.i3]
  have k1 : i (j (i (v 1))) = v 1 := by rw [H.i1, H.j0, H.i0]
  have k2 : i (j (i (v 2))) = - d := by rw [H.i2, H.j2, map_neg, H.i4]
  have m3 : j c = (v 4 ^ 2 - v 3 ^ 3 * v 1) / v 0 ^ 3 := by
    rw [c]
    simp only [map_div₀, map_sub, map_mul, map_pow, H.j0, H.j1, H.j2, H.j3, neg_sq]
  have m4 : j d = (- v 4 ^ 3 + 2 * v 3 ^ 3 * v 1 * v 4 - v 3 ^ 4 * v 2) / v 0 ^ 4 := by
    rw [d]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, H.j0, H.j1, H.j2,
      H.j3, H.j4]
    congr 1
    ring
  have k3 : i (j (i (v 3))) = (d ^ 2 - c ^ 3 * v 0) / v 1 ^ 3 := by
    rw [H.i3, m3]
    simp only [map_div₀, map_sub, map_mul, map_pow, H.i0, H.i1, H.i3, H.i4]
  have k4 : i (j (i (v 4))) = (- d ^ 3 + 2 * c ^ 3 * v 0 * d - c ^ 4 * v 2) / v 1 ^ 4 := by
    rw [H.i4, m4]
    simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, H.i0, H.i1,
      H.i2, H.i3, H.i4]
  refine h2_closure (((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)).comp (i : K →ₐ[ℂ] K))
    (h2_loc h2_g h2_g_mem) ?_ ?_ hz
  · show (i (j (i (v 0))))⁻¹ ∈ _
    rw [k0]
    apply h2_loc_of'
    by_cases h : c = 0
    · rw [h, inv_zero, mul_zero]; exact L0.zero_mem
    · rw [h2_g, show v 3 ^ 2 * c * d * c⁻¹ = v 3 ^ 2 * d by field_simp]
      exact L0.mul_mem (L0.pow_mem ha 2) hd
  · intro n
    show i (j (i (v n))) ∈ _
    revert n
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [k0]; exact h2_loc_of _ hc
    · show i (j (i (v 1))) ∈ _
      rw [k1]; exact h2_loc_of _ hy
    · show i (j (i (v 2))) ∈ _
      rw [k2]; exact h2_loc_of _ (L0.neg_mem hd)
    · show i (j (i (v 3))) ∈ _
      rw [k3]
      apply h2_loc_of'
      rw [h2_g, show ∀ w : K, v 3 ^ 2 * c * d * w = v 3 * c * d * (v 3 * w) by intro w; ring]
      exact L0.mul_mem (L0.mul_mem (L0.mul_mem ha hc) hd) ac2
    · show i (j (i (v 4))) ∈ _
      rw [k4]
      apply h2_loc_of'
      rw [h2_g, show ∀ w : K, v 3 ^ 2 * c * d * w = c * (v 3 ^ 2 * d * w) by intro w; ring]
      exact L0.mul_mem hc ad2

/-- The numerator of `h2_g`. -/
noncomputable def h2_G : P :=
  X 3 ^ 2 * (X 2 ^ 2 - X 1 ^ 3 * X 3) * (X 2 ^ 3 - 2 * X 1 ^ 3 * X 3 * X 2 + X 1 ^ 4 * X 4)

theorem h2_G_eq : v 0 ^ 7 * h2_g = algebraMap P K h2_G := by
  have hx := h2_v_ne 0
  simp only [h2_G, h2_g, map_mul, map_pow, map_sub, map_add, map_ofNat]
  change _ = v 3 ^ 2 * (v 2 ^ 2 - v 1 ^ 3 * v 3) *
    (v 2 ^ 3 - 2 * v 1 ^ 3 * v 3 * v 2 + v 1 ^ 4 * v 4)
  rw [c, d]
  field_simp

theorem h2_not_dvd (B M : ℕ) : ¬ (X 1 : P) ∣ X 0 ^ B * h2_G ^ M := by
  rintro ⟨q, hq⟩
  have h := congrArg (eval ![1, 0, 1, 1, 0]) hq
  simp [h2_G] at h

theorem h2_prime_step {w : K} (h1 : ∃ N : ℕ, v 1 ^ N * w ∈ L0) (h2 : ∃ M : ℕ, h2_g ^ M * w ∈ L0) :
    w ∈ L0 := by
  obtain ⟨N, A, p, hp⟩ := h1
  obtain ⟨M, B, q, hq⟩ := h2
  have h3 : X 0 ^ B * h2_G ^ M * p = X 1 ^ N * (X 0 ^ (A + 7 * M) * q) := by
    apply IsFractionRing.injective P K
    simp only [map_mul, map_pow]
    rw [← hp, ← hq, ← h2_G_eq]
    change v 0 ^ B * (v 0 ^ 7 * h2_g) ^ M * _ = v 1 ^ N * (v 0 ^ (A + 7 * M) * _)
    ring
  have h4 : (X 1 : P) ^ N ∣ p :=
    (X_prime (i := (1 : Fin 5)) (R := ℂ)).pow_dvd_of_dvd_mul_left N (h2_not_dvd B M) ⟨_, h3⟩
  obtain ⟨r, rfl⟩ := h4
  refine ⟨A, r, ?_⟩
  have h5 : v 1 ^ N ≠ 0 := pow_ne_zero _ (h2_v_ne 1)
  apply mul_left_cancel₀ h5
  rw [map_mul, map_pow] at hp
  change _ = v 1 ^ N * _ at hp
  rw [← hp]; ring

theorem h2_main {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ A i) : i (j z) ∈ L0 := by
  obtain ⟨h1, h2⟩ := hz
  have h2' : i z ∈ L0 := h2
  apply h2_prime_step
  · exact h2_i_mem H (h2_j_mem H h1)
  · have := h2_iji_mem H h2'
    rwa [H.ii] at this

theorem main_mem {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ A i) : i (j z) ∈ A i := by
  refine ⟨h2_main H hz, ?_⟩
  show i (i (j z)) ∈ L0
  rw [H.ii]
  exact h2_j_mem H hz.1

theorem main_mem' {i j : K ≃ₐ[ℂ] K} (H : Inv i j) {z : K} (hz : z ∈ A i) : j (i z) ∈ A i := by
  have h2 : i z ∈ L0 := hz.2
  have h3 : i z ∈ A i := ⟨h2, by show i (i z) ∈ L0; rw [H.ii]; exact hz.1⟩
  exact ⟨h2_j_mem H h2, h2_main H h3⟩

/-! ## Helper 3 -/

theorem h3_transport {k B B' : Type} [CommRing k] [CommRing B] [CommRing B'] (φ : k →+* B)
    (φ' : k →+* B') (e : B ≃+* B') (he : ∀ r, e (φ r) = φ' r) (f : B)
    (hf : ((algebraMap B (Localization.Away f)).comp φ).FiniteType) :
    ((algebraMap B' (Localization.Away (e f))).comp φ').FiniteType := by
  have hs : Function.Surjective (Localization.awayMap (e : B →+* B') f) := by
    rw [Localization.awayMap_surjective_iff]
    intro a
    exact ⟨e.symm a, 0, by simp⟩
  have h1 := hf.comp_surjective hs
  have h2 : (Localization.awayMap (e : B →+* B') f).comp
      ((algebraMap B (Localization.Away f)).comp φ) =
      (algebraMap B' (Localization.Away ((e : B →+* B') f))).comp φ' := by
    refine RingHom.ext fun r => ?_
    change Localization.awayMap (e : B →+* B') f (algebraMap B (Localization.Away f) (φ r)) =
      algebraMap B' (Localization.Away ((e : B →+* B') f)) (φ' r)
    rw [← he r]
    exact IsLocalization.map_eq _ (φ r)
  rw [h2] at h1
  exact h1

theorem not_noeth {k B : Type} [Field k] [CommRing B] (φ : k →+* B) (T : B ≃+* B)
    (hT : ∀ r, T (φ r) = φ r) (x : B)
    (hx : ((algebraMap B (Localization.Away x)).comp φ).FiniteType)
    (ev : B →+* k) (hev : Function.Surjective ev) (h0 : ev x ≠ 0)
    (hn : ∀ n : ℕ, 0 < n → ev ((fun z => T z)^[n] x) = 0) :
    ¬ TopologicalSpace.NoetherianSpace (FiniteGenerationLocus φ) := by
  intro hN
  let s : ℕ → B := fun n => (fun z => T.symm z)^[n] x
  let g : ℕ → (B →+* k) := fun n => ev.comp ((T : B →+* B) ^ n)
  have hg : ∀ n z, g n z = ev ((fun z => T z)^[n] z) := by
    intro n z
    simp only [g, RingHom.comp_apply, RingHom.coe_pow]
    rfl
  have hinv : ∀ n z, (fun z => T z)^[n] ((fun z => T.symm z)^[n] z) = z := fun n =>
    Function.LeftInverse.iterate (f := fun z => T.symm z) (g := fun z => T z)
      (fun z => T.apply_symm_apply z) n
  have hs : ∀ n, g n (s n) = ev x := by
    intro n
    rw [hg, hinv]
  have hs0 : ∀ j n, j < n → g n (s j) = 0 := by
    intro j n h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [hg, show j + d + 1 = (d + 1) + j by omega, Function.iterate_add_apply, hinv]
    exact hn _ (Nat.succ_pos _)
  have hgs : ∀ n, Function.Surjective (g n) := by
    intro n c
    obtain ⟨b, hb⟩ := hev c
    exact ⟨(fun z => T.symm z)^[n] b, by rw [hg, hinv, hb]⟩
  have hgood : ∀ n, ((algebraMap B (Localization.Away (s n))).comp φ).FiniteType := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      have h1 := h3_transport φ φ T.symm (fun r => by rw [RingEquiv.symm_apply_eq, hT]) (s n) ih
      have e : s (n + 1) = T.symm (s n) :=
        Function.iterate_succ_apply' (fun z => T.symm z) n x
      rw [e]
      exact h1
  have hmax : ∀ n, (RingHom.ker (g n)).IsMaximal := fun n =>
    RingHom.ker_isMaximal_of_surjective _ (hgs n)
  have hsn : ∀ n, s n ∉ RingHom.ker (g n) := by
    intro n h
    rw [RingHom.mem_ker, hs] at h
    exact h0 h
  let m : ℕ → FiniteGenerationLocus φ := fun n =>
    ⟨⟨RingHom.ker (g n), (hmax n).isPrime⟩, hmax n, s n,
      fun h => hsn n (by rw [h]; exact Ideal.zero_mem _), hsn n, hgood n⟩
  have hc : IsCompact (Set.range m) := TopologicalSpace.NoetherianSpace.isCompact _
  let U : ℕ → Set (FiniteGenerationLocus φ) := fun j =>
    Subtype.val ⁻¹' (PrimeSpectrum.basicOpen (s j) : Set (PrimeSpectrum B))
  have hU : ∀ j, IsOpen (U j) := fun j =>
    (PrimeSpectrum.basicOpen (s j)).isOpen.preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU (by
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, hsn n⟩)
  have h1 := ht ⟨t.sup id + 1, rfl⟩
  simp only [Set.mem_iUnion] at h1
  obtain ⟨j, hj, h2⟩ := h1
  exact h2 (hs0 j _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))

theorem h3_v0 : v 0 ≠ 0 := by
  unfold v
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact X_ne_zero 0

theorem h3_poly_mem (p : P) : algebraMap P K p ∈ L0 := ⟨0, p, by rw [pow_zero, one_mul]⟩

theorem h3_div_mem {z : K} (hz : z ∈ L0) (n : ℕ) : z / v 0 ^ n ∈ L0 := by
  obtain ⟨N, p, hp⟩ := hz
  refine ⟨N + n, p, ?_⟩
  rw [← hp, pow_add]
  have := h3_v0
  field_simp

theorem h3_alg (r : ℂ) : algebraMap P K (C r) = algebraMap ℂ K r := by
  rw [IsScalarTower.algebraMap_apply ℂ P K]; rfl

noncomputable def h3_toL0 : P →ₐ[ℂ] L0 :=
  (IsScalarTower.toAlgHom ℂ P K).codRestrict L0 h3_poly_mem

theorem h3_toL0_coe (p : P) : ((h3_toL0 p : L0) : K) = algebraMap P K p := rfl

theorem h3_loc : @IsLocalization.Away P _ (X 0) L0 _ h3_toL0.toRingHom.toAlgebra := by
  let _ : Algebra P L0 := h3_toL0.toRingHom.toAlgebra
  have hc : ∀ p : P, ((algebraMap P L0 p : L0) : K) = algebraMap P K p := fun p => rfl
  exact
  { map_units := by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.of_mul_eq_one ⟨1 / v 0 ^ n, h3_div_mem (one_mem _) n⟩ ?_
      apply Subtype.ext
      rw [MulMemClass.coe_mul, hc]
      have h0 := h3_v0
      change algebraMap P K (X 0 ^ n) * (1 / v 0 ^ n) = 1
      rw [map_pow]
      change v 0 ^ n * (1 / v 0 ^ n) = 1
      field_simp
    surj := by
      rintro ⟨z, N, p, hp⟩
      refine ⟨⟨p, ⟨X 0 ^ N, N, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      rw [MulMemClass.coe_mul, hc, hc, ← hp, map_pow, mul_comm]
      rfl
    exists_of_eq := by
      intro p q h
      refine ⟨1, ?_⟩
      have h2 : algebraMap P K p = algebraMap P K q := by rw [← hc, ← hc, h]
      rw [IsFractionRing.injective P K h2] }

theorem h3_int_L0 {z : K} (hz : IsIntegral L0 z) : z ∈ L0 := by
  let _ : Algebra P L0 := h3_toL0.toRingHom.toAlgebra
  have : IsLocalization.Away (X 0 : P) L0 := h3_loc
  have : IsScalarTower P L0 K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨⟨_, N, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (X 0 : P)) z hz
  obtain ⟨p, hp⟩ := (isIntegrallyClosed_iff K).1 (inferInstance : IsIntegrallyClosed P) hm
  refine ⟨N, p, ?_⟩
  rw [hp, Submonoid.smul_def, Algebra.smul_def]
  change _ = algebraMap P K (X 0 ^ N) * z
  rw [map_pow]
  rfl

theorem h3_frac (S : Subalgebra ℂ K) (h : ∀ p, algebraMap P K p ∈ S) : IsFractionRing S K := by
  have : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective S K).2 Subtype.val_injective
  refine IsFractionRing.of_field S K fun z => ?_
  obtain ⟨p, q, -, hz⟩ := IsFractionRing.div_surjective (A := P) z
  exact ⟨⟨_, h p⟩, ⟨_, h q⟩, hz.symm⟩

theorem h3_int_A {i : K ≃ₐ[ℂ] K} (h : ∀ p, algebraMap P K p ∈ A i) : IsIntegrallyClosed (A i) := by
  have := h3_frac (A i) h
  rw [isIntegrallyClosed_iff K]
  intro z hz
  let f1 : A i →+* L0 := (Subalgebra.inclusion (inf_le_left : A i ≤ L0)).toRingHom
  let f2 : A i →+* L0 := (((i : K →ₐ[ℂ] K).comp (A i).val).codRestrict L0
    (fun a => a.2.2)).toRingHom
  have h1 : z ∈ L0 := h3_int_L0 (IsIntegral.map_of_comp_eq f1 (RingHom.id K) rfl hz)
  have h2 : i z ∈ L0 := h3_int_L0 (IsIntegral.map_of_comp_eq f2 (i : K →+* K) rfl hz)
  exact ⟨⟨z, h1, h2⟩, rfl⟩

theorem h3_poly_A {i j : K ≃ₐ[ℂ] K} (H : Inv i j) (p : P) : algebraMap P K p ∈ A i := by
  refine ⟨h3_poly_mem p, ?_⟩
  change i (algebraMap P K p) ∈ L0
  have h0 := h3_v0
  have hv : ∀ n, i (v n) ∈ L0 := by
    have hvn : ∀ n, v n ∈ L0 := fun n => h3_poly_mem (X n)
    intro n
    fin_cases n
    · change i (v 0) ∈ L0
      rw [H.i0]; exact hvn 1
    · change i (v 1) ∈ L0
      rw [H.i1]; exact hvn 0
    · change i (v 2) ∈ L0
      rw [H.i2]; exact hvn 2
    · change i (v 3) ∈ L0
      rw [H.i3, c]
      apply h3_div_mem
      exact sub_mem (pow_mem (hvn 2) 2) (mul_mem (pow_mem (hvn 1) 3) (hvn 3))
    · change i (v 4) ∈ L0
      rw [H.i4, d]
      apply h3_div_mem
      have h2 : (2 : K) ∈ L0 := by
        have := L0.algebraMap_mem 2
        rwa [map_ofNat] at this
      exact add_mem (sub_mem (pow_mem (hvn 2) 3)
        (mul_mem (mul_mem (mul_mem h2 (pow_mem (hvn 1) 3)) (hvn 3)) (hvn 2)))
        (mul_mem (pow_mem (hvn 1) 4) (hvn 4))
  induction p using MvPolynomial.induction_on with
  | C r => rw [h3_alg, AlgEquiv.commutes]; exact L0.algebraMap_mem r
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p n hp => rw [map_mul, map_mul]; exact mul_mem hp (hv n)

noncomputable def h3_toA {i j : K ≃ₐ[ℂ] K} (H : Inv i j) : P →ₐ[ℂ] A i :=
  (IsScalarTower.toAlgHom ℂ P K).codRestrict (A i) (h3_poly_A H)

theorem h3_ft_gen {B B' : Type} [CommRing B] [CommRing B'] [Algebra ℂ B] [Algebra ℂ B']
    (f : B →ₐ[ℂ] B') (x : B) (hf : ∀ a, ∃ (b : B) (m : ℕ), f b = f x ^ m * a)
    (hx : Algebra.FiniteType ℂ (Localization.Away x)) :
    Algebra.FiniteType ℂ (Localization.Away (f x)) := by
  refine hx.of_surjective (Localization.awayMapₐ f x) ?_
  change Function.Surjective (Localization.awayMap f.toRingHom x)
  rw [Localization.awayMap_surjective_iff]
  exact hf

theorem h3_ft {i j : K ≃ₐ[ℂ] K} (H : Inv i j) :
    Algebra.FiniteType ℂ (Localization.Away (h3_toA H (X 0))) := by
  refine h3_ft_gen (h3_toA H) (X 0) ?_ inferInstance
  rintro ⟨z, ⟨N, p, hp⟩, hz⟩
  refine ⟨p, N, ?_⟩
  apply Subtype.ext
  exact hp.symm

theorem h3_ft_T {B : Type} [CommRing B] [Algebra ℂ B] (T : B ≃ₐ[ℂ] B) (x : B)
    (hx : Algebra.FiniteType ℂ (Localization.Away x)) :
    Algebra.FiniteType ℂ (Localization.Away (T x)) :=
  h3_ft_gen (T : B →ₐ[ℂ] B) x (fun a => ⟨T.symm a, 0, by simp⟩) hx

noncomputable def h3_q : Fin 5 → ℂ := ![1, 0, 0, 0, 0]

theorem h3_ev : ∃ ev : L0 →ₐ[ℂ] ℂ, ∀ (z : L0) (N : ℕ) (p : P),
    v 0 ^ N * (z : K) = algebraMap P K p → ev z = aeval h3_q p := by
  let _ : Algebra P L0 := h3_toL0.toRingHom.toAlgebra
  have : IsLocalization.Away (X 0 : P) L0 := h3_loc
  have hc : ∀ p : P, ((algebraMap P L0 p : L0) : K) = algebraMap P K p := fun p => rfl
  have hq : aeval h3_q (X 0 : P) = (1 : ℂ) := by rw [aeval_X]; rfl
  have hu : IsUnit ((aeval h3_q : P →ₐ[ℂ] ℂ).toRingHom (X 0)) := by
    change IsUnit (aeval h3_q (X 0 : P))
    rw [hq]; exact isUnit_one
  let e : L0 →+* ℂ := IsLocalization.Away.lift (X 0 : P) hu
  have he : ∀ p : P, e (algebraMap P L0 p) = aeval h3_q p := fun p =>
    IsLocalization.Away.lift_eq (X 0 : P) hu p
  refine ⟨{ e with commutes' := ?_ }, ?_⟩
  · intro r
    have h1 : algebraMap ℂ L0 r = algebraMap P L0 (C r) := by
      apply Subtype.ext
      rw [hc, h3_alg]
      rfl
    change e (algebraMap ℂ L0 r) = _
    rw [h1, he, aeval_C]
  · intro z N p h
    change e z = _
    have h1 : algebraMap P L0 (X 0) ^ N * z = algebraMap P L0 p := by
      apply Subtype.ext
      rw [hc, ← h, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hc]
      rfl
    have h2 := congrArg e h1
    rw [map_mul, map_pow, he, he, hq, one_pow, one_mul] at h2
    exact h2

noncomputable def h3_rho : P →ₐ[ℂ] P :=
  aeval ![X 0, C 2 * X 1, C 2 * X 2, C (1 / 2) * X 3, C (1 / 2) * X 4]

theorem h3_q_rho (p : P) : aeval h3_q (h3_rho p) = (aeval h3_q p : ℂ) := by
  have h : ((aeval h3_q : P →ₐ[ℂ] ℂ).comp h3_rho) = aeval h3_q := by
    apply MvPolynomial.algHom_ext
    intro n
    fin_cases n <;> simp [h3_rho, h3_q]
  exact DFunLike.congr_fun h p

theorem h3_h_poly (h : K →ₐ[ℂ] K) (h0 : h (v 0) = v 0) (h1 : h (v 1) = 2 * v 1)
    (h2 : h (v 2) = 2 * v 2) (h3 : h (v 3) = v 3 / 2) (h4 : h (v 4) = v 4 / 2) (p : P) :
    h (algebraMap P K p) = algebraMap P K (h3_rho p) := by
  have e : (h.comp (IsScalarTower.toAlgHom ℂ P K)) = (IsScalarTower.toAlgHom ℂ P K).comp h3_rho := by
    apply MvPolynomial.algHom_ext
    have t2 : algebraMap ℂ K 2 = 2 := map_ofNat _ 2
    have t3 : algebraMap ℂ K (1 / 2) = 1 / 2 := by rw [map_div₀, map_one, t2]
    intro n
    change h (v n) = algebraMap P K (h3_rho (X n))
    rw [h3_rho, aeval_X]
    fin_cases n
    · exact h0
    · change h (v 1) = algebraMap P K (C 2 * X 1)
      rw [h1, map_mul, h3_alg, t2]; rfl
    · change h (v 2) = algebraMap P K (C 2 * X 2)
      rw [h2, map_mul, h3_alg, t2]; rfl
    · change h (v 3) = algebraMap P K (C (1 / 2) * X 3)
      rw [h3, map_mul, h3_alg, t3, div_eq_mul_inv, mul_comm, one_div]; rfl
    · change h (v 4) = algebraMap P K (C (1 / 2) * X 4)
      rw [h4, map_mul, h3_alg, t3, div_eq_mul_inv, mul_comm, one_div]; rfl
  exact DFunLike.congr_fun e p

theorem h3_ev_zero (ev : L0 →ₐ[ℂ] ℂ) (hev : ∀ (z : L0) (N : ℕ) (p : P),
    v 0 ^ N * (z : K) = algebraMap P K p → ev z = aeval h3_q p)
    (h : K →ₐ[ℂ] K) (h0 : h (v 0) = v 0) (h1 : h (v 1) = 2 * v 1)
    (h2 : h (v 2) = 2 * v 2) (h3 : h (v 3) = v 3 / 2) (h4 : h (v 4) = v 4 / 2)
    (z : L0) (n : ℕ) (hn : 0 < n) (hz : h z = 2 ^ n * z) : ev z = 0 := by
  obtain ⟨N, p, hp⟩ := z.2
  have e1 := congrArg h hp
  rw [map_mul, map_pow, h0, hz, h3_h_poly h h0 h1 h2 h3 h4, mul_left_comm, hp] at e1
  have e2 : algebraMap P K (2 ^ n * p) = algebraMap P K (h3_rho p) := by
    rw [← e1, map_mul, map_pow, map_ofNat]
  have e3 := congrArg (aeval h3_q : P →ₐ[ℂ] ℂ) (IsFractionRing.injective P K e2)
  rw [h3_q_rho, map_mul, map_pow, map_ofNat] at e3
  rw [hev z N p hp]
  have e4 : ((2 : ℂ) ^ n - 1) * aeval h3_q p = 0 := by rw [sub_mul, one_mul, e3, sub_self]
  rcases mul_eq_zero.1 e4 with h5 | h5
  · exfalso
    have h6 : (2 : ℂ) ^ n = 1 := sub_eq_zero.1 h5
    have h7 : (2 : ℕ) ^ n = 1 := by exact_mod_cast h6
    exact absurd h7 (Nat.one_lt_two_pow hn.ne').ne'
  · exact h5

theorem h3_dvd {i j : K ≃ₐ[ℂ] K} (H : Inv i j) (n : ℕ) (f g y : A i) (hy : (y : K) = v 1)
    (h : y ^ n * f = (h3_toA H (X 0)) ^ n * g) : (h3_toA H (X 0)) ^ n ∣ f := by
  have h0 := h3_v0
  have h1 : v 1 ≠ 0 := by rw [← H.i0]; exact (map_ne_zero i).2 h0
  have e : v 1 ^ n * (f : K) = v 0 ^ n * g := by
    rw [← hy]
    exact congrArg Subtype.val h
  have hz : (f : K) / v 0 ^ n ∈ A i := by
    refine ⟨h3_div_mem f.2.1 n, ?_⟩
    change i ((f : K) / v 0 ^ n) ∈ L0
    have e2 : (f : K) / v 0 ^ n = g / v 1 ^ n := by
      rw [div_eq_div_iff (pow_ne_zero n h0) (pow_ne_zero n h1)]
      linear_combination e
    rw [e2, map_div₀, map_pow, H.i1]
    exact h3_div_mem g.2.2 n
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  change (f : K) = v 0 ^ n * (f / v 0 ^ n)
  field_simp

noncomputable def h3_T {i j : K ≃ₐ[ℂ] K} (H : Inv i j) : A i ≃ₐ[ℂ] A i :=
  AlgEquiv.ofAlgHom
    ((((i : K →ₐ[ℂ] K).comp (j : K →ₐ[ℂ] K)).comp (A i).val).codRestrict (A i)
      (fun z => main_mem H z.2))
    ((((j : K →ₐ[ℂ] K).comp (i : K →ₐ[ℂ] K)).comp (A i).val).codRestrict (A i)
      (fun z => main_mem' H z.2))
    (AlgHom.ext fun z => Subtype.ext (by
      change i (j (j (i (z : K)))) = z
      rw [H.jj, H.ii]))
    (AlgHom.ext fun z => Subtype.ext (by
      change j (i (i (j (z : K)))) = z
      rw [H.ii, H.jj]))

theorem h3_T_coe {i j : K ≃ₐ[ℂ] K} (H : Inv i j) (z : A i) :
    ((h3_T H z : A i) : K) = i (j z) := rfl

theorem algebra_example : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra ℂ B)
    (x : B) (T : B ≃ₐ[ℂ] B) (ev : B →ₐ[ℂ] ℂ),
    IsIntegrallyClosed B ∧ x ≠ 0 ∧
    Algebra.FiniteType ℂ (Localization.Away x) ∧ Algebra.FiniteType ℂ (Localization.Away (T x)) ∧
    (∀ (n : ℕ) (f g : B), T x ^ n * f = x ^ n * g → x ^ n ∣ f) ∧
    ev x ≠ 0 ∧ ∀ n : ℕ, 0 < n → ev ((fun z => T z)^[n] x) = 0 := by
  obtain ⟨i, j, h, H, h0, h1, h2, h3, h4, hT⟩ := exists_autos
  have hxc : ((h3_toA H (X 0) : A i) : K) = v 0 := rfl
  have hTn : ∀ n : ℕ, (((fun z => h3_T H z)^[n] (h3_toA H (X 0)) : A i) : K) =
      (fun z => i (j z))^[n] (v 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h3_T_coe, ih]
  obtain ⟨ev, hev⟩ := h3_ev
  have hTx : ((h3_T H (h3_toA H (X 0)) : A i) : K) = v 1 := by rw [h3_T_coe, hxc, H.j0, H.i0]
  refine ⟨A i, inferInstance, inferInstance, inferInstance, h3_toA H (X 0), h3_T H,
    ev.comp (Subalgebra.inclusion (inf_le_left : A i ≤ L0)), h3_int_A (h3_poly_A H), ?_,
    h3_ft H, h3_ft_T (h3_T H) _ (h3_ft H), ?_, ?_, ?_⟩
  · intro hx
    apply h3_v0
    rw [← hxc, hx]
    rfl
  · intro n f g hfg
    exact h3_dvd H n f g _ hTx hfg
  · change ev (Subalgebra.inclusion (inf_le_left : A i ≤ L0) (h3_toA H (X 0))) ≠ 0
    rw [hev _ 0 (X 0) (by rw [pow_zero, one_mul]; rfl), aeval_X]
    exact one_ne_zero
  · intro n hn
    change ev (Subalgebra.inclusion (inf_le_left : A i ≤ L0)
      ((fun z => h3_T H z)^[n] (h3_toA H (X 0)))) = 0
    refine h3_ev_zero ev hev h h0 h1 h2 h3 h4 _ n hn ?_
    change h (((fun z => h3_T H z)^[n] (h3_toA H (X 0)) : A i) : K) =
      2 ^ n * (((fun z => h3_T H z)^[n] (h3_toA H (X 0)) : A i) : K)
    rw [hTn]
    exact hT n

/-! ## Helper 1 -/

theorem glue {B S Sx Sy Sxy : Type} [CommRing B] [IsDomain B] [CommRing S] [CommRing Sx]
    [CommRing Sy] [CommRing Sxy] (x y : B) (hx0 : x ≠ 0) (φ : B →+* S)
    (rx : S →+* Sx) (ry : S →+* Sy) (tx : Sx →+* Sxy) (ty : Sy →+* Sxy)
    (hc : tx.comp rx = ty.comp ry)
    (hinj : ∀ s t, rx s = rx t → ry s = ry t → s = t)
    (Lx : @IsLocalization.Away B _ x Sx _ (rx.comp φ).toAlgebra)
    (Ly : @IsLocalization.Away B _ y Sy _ (ry.comp φ).toAlgebra)
    (hxy' : Function.Injective (tx.comp (rx.comp φ)))
    (hxy : ∀ (n : ℕ) (f g : B), y ^ n * f = x ^ n * g → x ^ n ∣ f) :
    Function.Bijective φ := by
  let := (rx.comp φ).toAlgebra
  let := (ry.comp φ).toAlgebra
  have := Lx
  have := Ly
  have ax : ∀ b, algebraMap B Sx b = rx (φ b) := fun _ => rfl
  have ay : ∀ b, algebraMap B Sy b = ry (φ b) := fun _ => rfl
  constructor
  · intro a b h
    apply hxy'
    simp [h]
  · intro s
    obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj x (rx s)
    obtain ⟨m, g, hg⟩ := IsLocalization.Away.surj y (ry s)
    have ux : IsUnit (algebraMap B Sx x) := IsLocalization.Away.algebraMap_isUnit x
    have uy : IsUnit (algebraMap B Sy y) := IsLocalization.Away.algebraMap_isUnit y
    have hf' : rx s * algebraMap B Sx (x ^ (n + m)) = algebraMap B Sx (f * x ^ m) := by
      rw [map_mul, ← hf, map_pow, map_pow, pow_add, mul_assoc]
    have hg' : ry s * algebraMap B Sy (y ^ (n + m)) = algebraMap B Sy (g * y ^ n) := by
      rw [map_mul, ← hg, map_pow, map_pow, add_comm n m, pow_add, mul_assoc]
    have hcc : ∀ t, tx (rx t) = ty (ry t) := fun t => RingHom.congr_fun hc t
    have key : y ^ (n + m) * (f * x ^ m) = x ^ (n + m) * (g * y ^ n) := by
      apply hxy'
      have h1 := congrArg tx hf'
      have h2 := congrArg ty hg'
      simp only [ax, ay, map_mul, ← hcc] at h1 h2
      simp only [RingHom.comp_apply, map_mul]
      rw [← h1, ← h2]
      ring
    obtain ⟨h, hh⟩ := hxy _ _ _ key
    have hh2 : g * y ^ n = y ^ (n + m) * h := by
      have : x ^ (n + m) * (g * y ^ n) = x ^ (n + m) * (y ^ (n + m) * h) := by
        rw [← key, hh]; ring
      exact mul_left_cancel₀ (pow_ne_zero _ hx0) this
    refine ⟨h, hinj _ _ ?_ ?_⟩
    · have hu : IsUnit (algebraMap B Sx (x ^ (n + m))) := by
        rw [map_pow]; exact ux.pow _
      apply hu.mul_left_injective
      show _ * _ = _ * _
      rw [hf', hh, ← ax, map_mul, mul_comm]
    · have hu : IsUnit (algebraMap B Sy (y ^ (n + m))) := by
        rw [map_pow]; exact uy.pow _
      apply hu.mul_left_injective
      show _ * _ = _ * _
      rw [hg', hh2, ← ay, map_mul, mul_comm]

theorem transport {B G : Type} [CommRing B] [CommRing G] [Algebra ℂ B] (e : B ≃+* G)
    (x : B) (T : B ≃ₐ[ℂ] B) (ev : B →ₐ[ℂ] ℂ)
    (hx : Algebra.FiniteType ℂ (Localization.Away x)) (h0 : ev x ≠ 0)
    (hn : ∀ n : ℕ, 0 < n → ev ((fun z => T z)^[n] x) = 0) :
    ¬ TopologicalSpace.NoetherianSpace
      (FiniteGenerationLocus ((e : B →+* G).comp (algebraMap ℂ B))) := by
  have hit : ∀ (n : ℕ) (z : B), (fun w => (e.symm.trans (T.toRingEquiv.trans e)) w)^[n] (e z) =
      e ((fun z => T z)^[n] z) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1
      simp
  refine not_noeth _ (e.symm.trans (T.toRingEquiv.trans e)) ?_ (e x) ?_
    ((ev : B →+* ℂ).comp (e.symm : G →+* B)) ?_ ?_ ?_
  · intro r
    simp
  · let E : Localization.Away x ≃+* Localization.Away (e x) :=
      IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers x)
        (T := Submonoid.powers (e x)) _ _ e (by simp [Submonoid.map_powers])
    have hE : (algebraMap G (Localization.Away (e x))).comp ((e : B →+* G).comp (algebraMap ℂ B)) =
        (E : _ →+* _).comp (algebraMap ℂ (Localization.Away x)) := by
      ext r
      rw [IsScalarTower.algebraMap_eq ℂ B (Localization.Away x)]
      simp [E]
    rw [hE]
    exact (RingHom.FiniteType.of_surjective _ E.surjective).comp
      (RingHom.finiteType_algebraMap.mpr hx)
  · intro r
    exact ⟨e (algebraMap ℂ B r), by simp⟩
  · simpa using h0
  · intro n hpos
    rw [hit]
    simpa using hn n hpos

open AlgebraicGeometry CategoryTheory

theorem lft_piece {B : Type} [CommRing B] [Algebra ℂ B] (x : B)
    (hx : Algebra.FiniteType ℂ (Localization.Away x)) {V : Scheme.{0}}
    (j : V ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion j]
    (hj : Set.range j ⊆ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B))) :
    LocallyOfFiniteType (j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))
  have : IsOpenImmersion q := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of B) x
  have hq : Set.range q = (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away x) x
  have hle : Set.range j ⊆ Set.range q := by rw [hq]; exact hj
  rw [← IsOpenImmersion.lift_fac q j hle, Category.assoc]
  have : LocallyOfFiniteType (q ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) := by
    rw [← Spec.map_comp, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have : (CommRingCat.ofHom (algebraMap ℂ B) ≫
        CommRingCat.ofHom (algebraMap B (Localization.Away x))).hom =
        algebraMap ℂ (Localization.Away x) := by
      ext z
      exact (IsScalarTower.algebraMap_apply ℂ B (Localization.Away x) z).symm
    rw [this]
    exact RingHom.finiteType_algebraMap.mpr hx
  have : LocallyOfFiniteType (IsOpenImmersion.lift q j hle) :=
    have : LocallyOfFiniteType (IsOpenImmersion.lift q j hle ≫ q) := by
      rw [IsOpenImmersion.lift_fac]; infer_instance
    locallyOfFiniteType_of_comp _ q
  infer_instance

theorem lft_sup {B : Type} [CommRing B] [Algebra ℂ B] (x y : B)
    (hx : Algebra.FiniteType ℂ (Localization.Away x))
    (hy : Algebra.FiniteType ℂ (Localization.Away y))
    (U : (Spec (CommRingCat.of B)).Opens)
    (hU : U = PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y) :
    LocallyOfFiniteType (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) := by
  let z : Bool → B := fun b => if b then x else y
  let D : Bool → (Spec (CommRingCat.of B)).Opens := fun b => PrimeSpectrum.basicOpen (z b)
  have hz : ∀ b, Algebra.FiniteType ℂ (Localization.Away (z b)) := by
    rintro (_ | _)
    · exact hy
    · exact hx
  have hcov : (⨆ b, U.ι ⁻¹ᵁ D b) = ⊤ := by
    refine top_le_iff.mp fun u _ => ?_
    have hu : u.1 ∈ (PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y :
        TopologicalSpace.Opens (PrimeSpectrum B)) := (SetLike.ext_iff.mp hU u.1).mp u.2
    rcases hu with hu | hu
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, hu⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hu⟩
  have hloc : IsZariskiLocalAtSource (@LocallyOfFiniteType.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFiniteType.{0}) _ hcov fun b => ?_
  rw [← Category.assoc]
  refine lft_piece (z b) (hz b) _ ?_
  rintro _ ⟨u, rfl⟩
  exact u.2

theorem stalks_ic {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (U : (Spec (CommRingCat.of B)).Opens) (u : U.toScheme) :
    IsIntegrallyClosed (U.toScheme.presheaf.stalk u) := by
  let p : PrimeSpectrum B := u.1
  have : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors
  let e : U.toScheme.presheaf.stalk u ≅ CommRingCat.of (Localization.AtPrime p.asIdeal) :=
    U.stalkIso u ≪≫ Spec.stalkIso (CommRingCat.of B) u.1
  exact IsIntegrallyClosed.of_equiv e.symm.commRingCatIsoToRingEquiv

theorem qa {B : Type} [CommRing B] (x y : B) (U : (Spec (CommRingCat.of B)).Opens)
    (hU : U = PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y) :
    CompactSpace U.toScheme := by
  refine isCompact_iff_compactSpace.mp ?_
  rw [hU]
  exact (PrimeSpectrum.isCompact_basicOpen x).union (PrimeSpectrum.isCompact_basicOpen y)

theorem qa' {B : Type} [CommRing B] [Algebra ℂ B] (U : (Spec (CommRingCat.of B)).Opens)
    [CompactSpace U.toScheme] : U.toScheme.IsQuasiAffine ∧
      QuasiCompact (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) := by
  refine ⟨.of_isImmersion U.ι, ?_⟩
  exact (quasiCompact_iff_compactSpace _).mpr inferInstance

theorem away_congr {R S : Type} [CommRing R] [CommRing S] (z : R) (a b : Algebra R S)
    (hab : ∀ r, @algebraMap R S _ _ a r = @algebraMap R S _ _ b r)
    (h : @IsLocalization.Away R _ z S _ b) : @IsLocalization.Away R _ z S _ a := by
  have : a = b := Algebra.algebra_ext _ _ hab
  rw [this]
  exact h

theorem hloc' (R : CommRingCat.{0}) (z : R) :
    @IsLocalization.Away R _ z Γ(Spec R, PrimeSpectrum.basicOpen z) _
      ((Scheme.ΓSpecIso R).inv ≫
        (Spec R).presheaf.map (homOfLE (le_top : PrimeSpectrum.basicOpen z ≤ ⊤)).op).hom.toAlgebra :=
  away_congr (S := Γ(Spec R, PrimeSpectrum.basicOpen z)) z _
    (StructureSheaf.openAlgebra R (Opposite.op (PrimeSpectrum.basicOpen z))) (fun _ => rfl)
    (StructureSheaf.IsLocalization.to_basicOpen R z)

theorem hloc {B : Type} [CommRing B] (z : B) (V : (Spec (CommRingCat.of B)).Opens)
    (hV : V = PrimeSpectrum.basicOpen z) :
    @IsLocalization.Away B _ z Γ(Spec (CommRingCat.of B), V) _
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.toAlgebra := by
  subst hV
  exact hloc' (CommRingCat.of B) z

theorem res_comp {B : Type} [CommRing B] (V W : (Spec (CommRingCat.of B)).Opens) (h : V ≤ W) :
    ((Spec (CommRingCat.of B)).presheaf.map (homOfLE h).op).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom =
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom := by
  rw [← CommRingCat.hom_comp, Category.assoc, ← Functor.map_comp]
  rfl

theorem sections_bij {B : Type} [CommRing B] [IsDomain B] (x y : B) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxy : ∀ (n : ℕ) (f g : B), y ^ n * f = x ^ n * g → x ^ n ∣ f)
    (Dx Dy W : (Spec (CommRingCat.of B)).Opens) (hDx : Dx = PrimeSpectrum.basicOpen x)
    (hDy : Dy = PrimeSpectrum.basicOpen y) (hW : W = Dx ⊔ Dy) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom := by
  have h1 : Dx ≤ W := hW ▸ le_sup_left
  have h2 : Dy ≤ W := hW ▸ le_sup_right
  have hD : Dx ⊓ Dy = PrimeSpectrum.basicOpen (x * y) := by
    rw [hDx, hDy]; exact (PrimeSpectrum.basicOpen_mul x y).symm
  refine glue x y hx0 _ ((Spec (CommRingCat.of B)).presheaf.map (homOfLE h1).op).hom
    ((Spec (CommRingCat.of B)).presheaf.map (homOfLE h2).op).hom
    ((Spec (CommRingCat.of B)).presheaf.map (homOfLE (inf_le_left : Dx ⊓ Dy ≤ Dx)).op).hom
    ((Spec (CommRingCat.of B)).presheaf.map (homOfLE (inf_le_right : Dx ⊓ Dy ≤ Dy)).op).hom
    ?_ ?_ ?_ ?_ ?_ hxy
  · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  · intro s t hs ht
    exact (Spec (CommRingCat.of B)).sheaf.eq_of_locally_eq₂ (homOfLE h1) (homOfLE h2)
      hW.le s t hs ht
  · rw [res_comp]
    exact hloc x Dx hDx
  · rw [res_comp]
    exact hloc y Dy hDy
  · rw [res_comp, res_comp]
    let := ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Spec (CommRingCat.of B)).presheaf.map (homOfLE (le_top : Dx ⊓ Dy ≤ ⊤)).op).hom.toAlgebra
    exact @IsLocalization.injective B _ (Submonoid.powers (x * y))
      Γ(Spec (CommRingCat.of B), Dx ⊓ Dy) _ _ (hloc (x * y) _ hD)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hx0 hy0))

theorem integral_U {B : Type} [CommRing B] [IsDomain B] (x y : B) (hx0 : x ≠ 0)
    (U : (Spec (CommRingCat.of B)).Opens)
    (hU : U = PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y) :
    IsIntegral U.toScheme := by
  have : IsDomain (CommRingCat.of B) := inferInstanceAs (IsDomain B)
  have h0 : (⊥ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen x := by
    rw [PrimeSpectrum.mem_basicOpen]
    simpa using hx0
  have : Nonempty U.toScheme :=
    ⟨⟨(⊥ : PrimeSpectrum B), (SetLike.ext_iff.mp hU (⊥ : PrimeSpectrum B)).mpr (Or.inl h0)⟩⟩
  infer_instance

theorem exists_scheme (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [IsIntegrallyClosed B]
    (x y : B) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : Algebra.FiniteType ℂ (Localization.Away x))
    (hy : Algebra.FiniteType ℂ (Localization.Away y))
    (hxy : ∀ (n : ℕ) (f g : B), y ^ n * f = x ^ n * g → x ^ n ∣ f) :
    ∃ (U : Scheme.{0}) (p : U ⟶ Spec (CommRingCat.of ℂ)),
      IsIntegral U ∧ (∀ u : U, IsIntegrallyClosed (U.presheaf.stalk u)) ∧
      U.IsQuasiAffine ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
      ∃ e : B ≃+* Γ(U, ⊤),
        ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom = (e : B →+* Γ(U, ⊤)).comp (algebraMap ℂ B) := by
  let U : (Spec (CommRingCat.of B)).Opens :=
    PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y
  have hU : U = PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y := rfl
  have := qa x y U hU
  refine ⟨U.toScheme, U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B)),
    integral_U x y hx0 U hU, stalks_ic U, (qa' U).1, lft_sup x y hx hy U hU,
    (qa' U).2, RingEquiv.ofBijective
      ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ U.ι.appTop).hom
      (sections_bij x y hx0 hy0 hxy _ _ (U.ι ''ᵁ ⊤) rfl rfl U.ι_image_top), ?_⟩
  have key : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B))).appTop =
      CommRingCat.ofHom (algebraMap ℂ B) ≫
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ U.ι.appTop) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
      Scheme.ΓSpecIso_inv_naturality]
  rw [key]
  rfl

end CE

open CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67097.main) := by
  intro hmain
  obtain ⟨B, _, _, _, x, T, ev, hic, hx0, hx, hy, hxy, h0, hn⟩ := algebra_example
  have hy0 : T x ≠ 0 := by simpa using hx0
  obtain ⟨U, p, h1, h2, h3, h4, h5, e, he⟩ := exists_scheme B x (T x) hx0 hy0 hx hy hxy
  have hN := hmain ℂ U p h1 h2 h3 h4 h5
  rw [he] at hN
  exact transport e x T ev hx h0 hn hN
