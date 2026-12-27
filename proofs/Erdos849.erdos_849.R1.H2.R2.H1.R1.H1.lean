import OMAReductions.R_Erdos849_erdos_849_R1_H2_R2_H1_R1

/-!
# 2-descent factorization in `ℤ[α] = ℤ[X] / (X³ - 4X + 6)`

Proves `OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1.H1`: every integer solution `(x, Y)` with
`0 ≤ x` and `(2x)³ - 4(2x) + 6 = 6Y²` admits `k : Bool` and `ξ ∈ ℤ[α]` such that
`(2x, -1, 0) = γ(2x) * (if k then ε else 1) * ξ²`, where `ε = (-19, -5, 1)` is a unit of
norm `1` and `γ(Z) ∈ {-α, -2 - α, 2 - α}` according to `Z mod 3`.

Proof outline:
1. `f(X) = X³ - 4X + 6` is irreducible over `ℚ` (Eisenstein at `p = 2`), so
   `K = AdjoinRoot f` is a cubic number field with basis `(1, α, α²)` of discriminant `-716`.
2. Since `716 = 2² · 179` (`179` prime), every `x ∈ 𝓞 K` satisfies `2x ∈ ℤ[α]`; checking the
   `7` nonzero residue classes mod `2` shows none has norm divisible by `8`, so `𝓞 K = ℤ[α]`
   and `|discr K| ≤ 716`.
3. `f` has exactly one real root (elementary sum-of-squares positivity on `[-2, ∞)` and
   strict monotonicity on `(-∞, -2]`, plus IVT on `[-3, -2]`), so `r₁ = r₂ = 1`, unit rank is
   `1`, and the Minkowski bound is `(4/π) · (6/27) · √716 < 8`.
4. All prime ideals of `𝓞 K` above `p ∈ {2, 3, 5, 7}` with `p^f ≤ 7` are principal, witnessed
   explicitly by `π₂ = (-4, 1, 1)`, `π₃₀ = (-3, 3, -1)`, `π₃₁ = (-1, 1, 0)`,
   `π₃₂ = (-5, -2, 0)`, and `π₇ = (-1, 2, 1)` (`p = 5` has no degree-1 primes since `f` has
   no root mod `5`). Hence `𝓞 K` is a PID by Minkowski's theorem.
5. `γ(2x)` divides `2x - α` in `ℤ[α]`, and the quotient `β` has `N(β) = Y² > 0`. For every
   prime ideal `P` dividing `(β)` lying over a rational prime `q`, `q ≠ 2` (since
   `v₂(N(2x - α)) = 1`), `absNorm P = q`, and `P` is the unique prime ideal over `q` dividing
   `(2x - α)` (since `𝓞 K = ℤ[α]` and `α ≡ 2x (mod P)`). Thus `v_P(β) = 2 v_q(Y)` is even,
   so `β = u · ξ²` for a unit `u` of norm `1`.
6. By Dirichlet's unit theorem (`rank = 1`, `torsion = {±1}`) and the mod-2 fact that neither
   `ε` nor `-ε` is a square in `ℤ[α]`, every norm-1 unit equals `ε^k · v²` (`k ∈ {0, 1}`).
-/

open scoped NumberField nonZeroDivisors Real
open Polynomial

namespace Erdos849H1

private def cMul (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a0, a1, a2) := x
  let (b0, b1, b2) := y
  (a0 * b0 - 6 * (a1 * b2 + a2 * b1),
   a0 * b1 + a1 * b0 + 4 * (a1 * b2 + a2 * b1) - 6 * (a2 * b2),
   a0 * b2 + a1 * b1 + a2 * b0 + 4 * (a2 * b2))

private def cNorm (x : ℤ × ℤ × ℤ) : ℤ :=
  let (a0, a1, a2) := x
  a0 ^ 3 + 8 * a0 ^ 2 * a2 - 4 * a0 * a1 ^ 2 + 18 * a0 * a1 * a2 +
    16 * a0 * a2 ^ 2 - 6 * a1 ^ 3 + 24 * a1 * a2 ^ 2 + 36 * a2 ^ 3

private def gammaOf (Z : ℤ) : ℤ × ℤ × ℤ :=
  if Z % 3 = 0 then (0, -1, 0)
  else if Z % 3 = 1 then (-2, -1, 0)
  else (2, -1, 0)

private def eVec : Fin 3 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

private noncomputable def fZ : ℤ[X] := X ^ 3 - C 4 * X + C 6
private noncomputable def fQ : ℚ[X] := X ^ 3 - C 4 * X + C 6

private lemma deg_C4_mul_X_le {R : Type*} [CommRing R] :
    (C (4 : R) * X : R[X]).degree ≤ 1 := by
  calc (C (4 : R) * X : R[X]).degree
      ≤ (C (4 : R) : R[X]).degree + (X : R[X]).degree := degree_mul_le _ _
    _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
    _ = 1 := by norm_num

private lemma deg_X3_sub_C4X {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 3 - C (4 : R) * X : R[X]).degree = 3 := by
  have hlt : (C (4 : R) * X : R[X]).degree < (X ^ 3 : R[X]).degree := by
    rw [degree_X_pow]
    exact deg_C4_mul_X_le.trans_lt (by norm_num)
  rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
  norm_num

private lemma fZ_degree : fZ.degree = 3 := by
  unfold fZ
  rw [degree_add_eq_left_of_degree_lt (by rw [deg_X3_sub_C4X]; exact degree_C_le.trans_lt (by norm_num))]
  exact deg_X3_sub_C4X

private lemma fZ_natDegree : fZ.natDegree = 3 :=
  natDegree_eq_of_degree_eq_some fZ_degree

private lemma fZ_monic : fZ.Monic := by
  unfold fZ
  have h1 : (X ^ 3 - C (4 : ℤ) * X : ℤ[X]).Monic := by
    refine (monic_X_pow 3).sub_of_left ?_
    rw [degree_X_pow]
    exact deg_C4_mul_X_le.trans_lt (by norm_num)
  exact h1.add_of_left (by rw [deg_X3_sub_C4X]; exact degree_C_le.trans_lt (by norm_num))

private lemma fQ_map_eq : fZ.map (Int.castRingHom ℚ) = fQ := by
  ext n
  simp [fZ, fQ, coeff_add, coeff_sub, coeff_X_pow, coeff_X, show (C (6 : ℚ) : ℚ[X]) = 6 from map_ofNat C 6]

private lemma fQ_monic : fQ.Monic := by
  rw [← fQ_map_eq]; exact fZ_monic.map _

private lemma fQ_degree : fQ.degree = 3 := by
  have hdeg : (X ^ 3 - C (4 : ℚ) * X + C (6 : ℚ) : ℚ[X]).degree = 3 := by
    rw [degree_add_eq_left_of_degree_lt
      (by rw [deg_X3_sub_C4X]; exact degree_C_le.trans_lt (by norm_num))]
    exact deg_X3_sub_C4X
  simpa only [fQ, map_ofNat] using hdeg

private lemma fQ_natDegree : fQ.natDegree = 3 :=
  natDegree_eq_of_degree_eq_some fQ_degree

private lemma fZ_irred : Irreducible fZ := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by norm_num))
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ fZ_monic.isPrimitive
  · rw [Ideal.mem_span_singleton, fZ_monic.leadingCoeff]; norm_num
  · intro k hk
    have hk3 : k < 3 := by
      have : (k : WithBot ℕ) < 3 := fZ_degree ▸ hk
      exact_mod_cast this
    rw [Ideal.mem_span_singleton]
    interval_cases k
    · simp [fZ, coeff_add, coeff_sub, coeff_X_pow, coeff_X]
    · simp [fZ, coeff_add, coeff_sub, coeff_X_pow, coeff_X]
    · simp [fZ, coeff_add, coeff_sub, coeff_X_pow, coeff_X]
  · rw [fZ_degree]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [fZ, coeff_add, coeff_sub, coeff_X_pow, coeff_X]

private lemma fQ_irred : Irreducible fQ := by
  rw [← fQ_map_eq]
  exact (fZ_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp fZ_irred

private instance : Fact (Irreducible fQ) := ⟨fQ_irred⟩

private abbrev K := AdjoinRoot fQ

private noncomputable def α : K := AdjoinRoot.root fQ

private lemma α_pow_three : α ^ 3 = 4 * α - 6 := by
  have h0 : fQ.eval₂ (algebraMap ℚ K) α = 0 := AdjoinRoot.eval₂_root fQ
  simp only [fQ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h0
  have h4 : algebraMap ℚ K 4 = 4 := map_ofNat _ 4
  have h6 : algebraMap ℚ K 6 = 6 := map_ofNat _ 6
  rw [h4, h6] at h0
  linear_combination h0

private lemma α_isIntegral : IsIntegral ℤ α := by
  refine ⟨fZ, fZ_monic, ?_⟩
  simp only [fZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  have h4 : algebraMap ℤ K 4 = 4 := map_ofNat _ 4
  have h6 : algebraMap ℤ K 6 = 6 := map_ofNat _ 6
  rw [h4, h6]
  linear_combination α_pow_three

private noncomputable def αO : 𝓞 K := ⟨α, α_isIntegral⟩

private lemma αO_pow_three : αO ^ 3 = 4 * αO - 6 := by
  apply Subtype.ext; exact α_pow_three

private noncomputable def ofTriple (t : ℤ × ℤ × ℤ) : 𝓞 K :=
  (t.1 : 𝓞 K) + (t.2.1 : 𝓞 K) * αO + (t.2.2 : 𝓞 K) * αO ^ 2

private lemma ofTriple_coe (t : ℤ × ℤ × ℤ) :
    ((ofTriple t : 𝓞 K) : K) = (t.1 : K) + (t.2.1 : K) * α + (t.2.2 : K) * α ^ 2 := by
  change algebraMap (𝓞 K) K ((t.1 : 𝓞 K) + (t.2.1 : 𝓞 K) * αO + (t.2.2 : 𝓞 K) * αO ^ 2) = _
  simp only [map_add, map_mul, map_pow, map_intCast]
  rfl

private lemma ofTriple_mul (x y : ℤ × ℤ × ℤ) :
    ofTriple (cMul x y) = ofTriple x * ofTriple y := by
  rcases x with ⟨a0, a1, a2⟩
  rcases y with ⟨b0, b1, b2⟩
  dsimp only [ofTriple, cMul]
  push_cast
  have h3 : αO ^ 3 = 4 * αO - 6 := αO_pow_three
  have h4 : αO ^ 4 = 4 * αO ^ 2 - 6 * αO := by
    calc αO ^ 4 = αO * αO ^ 3 := by ring
      _ = αO * (4 * αO - 6) := by rw [h3]
      _ = 4 * αO ^ 2 - 6 * αO := by ring
  linear_combination
    ((a1 : 𝓞 K) * b2 + a2 * b1) * (-h3) + ((a2 : 𝓞 K) * b2) * (-h4)

private lemma ofTriple_one : ofTriple (1, 0, 0) = 1 := by simp [ofTriple]
private lemma ofTriple_zero : ofTriple (0, 0, 0) = 0 := by simp [ofTriple]

private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis fQ_monic.ne_zero

private lemma pb_dim : pb.dim = 3 := by
  simpa [pb, AdjoinRoot.powerBasis_dim] using fQ_natDegree

private lemma finrank_K : Module.finrank ℚ K = 3 := by
  rw [pb.finrank, pb_dim]

private noncomputable def b3 : Module.Basis (Fin 3) ℚ K :=
  pb.basis.reindex (finCongr pb_dim)

private lemma b3_zero : b3 0 = 1 := by
  rw [b3, Module.Basis.reindex_apply, pb.basis_eq_pow]
  have hval : ((finCongr pb_dim).symm 0).val = 0 := by simp [finCongr]
  rw [hval, pow_zero]

private lemma b3_one : b3 1 = α := by
  rw [b3, Module.Basis.reindex_apply, pb.basis_eq_pow]
  have hval : ((finCongr pb_dim).symm 1).val = 1 := by simp [finCongr]
  rw [hval, pow_one]; rfl

private lemma b3_two : b3 2 = α ^ 2 := by
  rw [b3, Module.Basis.reindex_apply, pb.basis_eq_pow]
  have hval : ((finCongr pb_dim).symm 2).val = 2 := by simp [finCongr]
  rw [hval]; rfl

private lemma b3_eq_ofTriple_eVec (j : Fin 3) : b3 j = (ofTriple (eVec j) : K) := by
  fin_cases j <;> simp [eVec, ofTriple_coe, b3_zero, b3_one, b3_two]

private lemma b3_repr_ofTriple (t : ℤ × ℤ × ℤ) (i : Fin 3) :
    b3.repr (ofTriple t : K) i = (![(t.1 : ℚ), t.2.1, t.2.2] : Fin 3 → ℚ) i := by
  have heq : (ofTriple t : K) = (t.1 : ℚ) • b3 0 + (t.2.1 : ℚ) • b3 1 + (t.2.2 : ℚ) • b3 2 := by
    rw [ofTriple_coe, b3_zero, b3_one, b3_two]
    simp only [Algebra.smul_def, map_intCast, mul_one]
  rw [heq, map_add, map_add, map_smul, map_smul, map_smul,
      b3.repr_self, b3.repr_self, b3.repr_self]
  fin_cases i <;> simp

private lemma ofTriple_injective : Function.Injective ofTriple := by
  intro x y h
  have hcoord : ∀ i : Fin 3, b3.repr (ofTriple x : K) i = b3.repr (ofTriple y : K) i :=
    fun i => congrArg (fun z : 𝓞 K => b3.repr (z : K) i) h
  have h0 : (x.1 : ℚ) = y.1 := by simpa [b3_repr_ofTriple] using hcoord 0
  have h1 : (x.2.1 : ℚ) = y.2.1 := by simpa [b3_repr_ofTriple] using hcoord 1
  have h2 : (x.2.2 : ℚ) = y.2.2 := by simpa [b3_repr_ofTriple] using hcoord 2
  have hz0 : x.1 = y.1 := by exact_mod_cast h0
  have hz1 : x.2.1 = y.2.1 := by exact_mod_cast h1
  have hz2 : x.2.2 = y.2.2 := by exact_mod_cast h2
  rcases x with ⟨a0, a1, a2⟩; rcases y with ⟨b0, b1, b2⟩
  dsimp at hz0 hz1 hz2; subst hz0; subst hz1; subst hz2; rfl

-- Trace and norm formulas on the basis (1, α, α²).
private lemma leftMulMatrix_ofTriple (t : ℤ × ℤ × ℤ) :
    Algebra.leftMulMatrix b3 (ofTriple t : K) =
      !![(t.1 : ℚ), -6 * t.2.2, -6 * t.2.1;
         t.2.1, t.1 + 4 * t.2.2, 4 * t.2.1 - 6 * t.2.2;
         t.2.2, t.2.1, t.1 + 4 * t.2.2] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmul : (ofTriple t : K) * b3 j = (ofTriple (cMul t (eVec j)) : K) := by
    rw [b3_eq_ofTriple_eVec j]
    change algebraMap (𝓞 K) K (ofTriple t) * algebraMap (𝓞 K) K (ofTriple (eVec j)) =
      algebraMap (𝓞 K) K (ofTriple (cMul t (eVec j)))
    rw [← map_mul, ← ofTriple_mul]
  rw [hmul, b3_repr_ofTriple]
  fin_cases i <;> fin_cases j <;> dsimp [cMul, eVec] <;> push_cast <;> ring

private lemma norm_ofTriple (t : ℤ × ℤ × ℤ) :
    Algebra.norm ℚ (ofTriple t : K) = (cNorm t : ℚ) := by
  rw [Algebra.norm_eq_matrix_det b3, leftMulMatrix_ofTriple, Matrix.det_fin_three]
  dsimp [cNorm]; push_cast; ring

private lemma norm_O_ofTriple (t : ℤ × ℤ × ℤ) :
    Algebra.norm ℤ (ofTriple t) = cNorm t := by
  have hq : ((Algebra.norm ℤ (ofTriple t) : ℤ) : ℚ) = (cNorm t : ℚ) := by
    rw [Algebra.coe_norm_int, norm_ofTriple]
  exact_mod_cast hq

private lemma trace_ofTriple (t : ℤ × ℤ × ℤ) :
    Algebra.trace ℚ K (ofTriple t : K) = (3 * t.1 + 8 * t.2.2 : ℚ) := by
  rw [Algebra.trace_eq_matrix_trace b3, leftMulMatrix_ofTriple, Matrix.trace_fin_three]
  simp [Matrix.cons_val]; ring

private lemma discr_b3 : Algebra.discr ℚ b3 = -716 := by
  rw [Algebra.discr_def]
  have hM : Algebra.traceMatrix ℚ b3 =
      !![(3 : ℚ), 0, 8; 0, 8, -18; 8, -18, 32] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have hprod : b3 i * b3 j = (ofTriple (cMul (eVec i) (eVec j)) : K) := by
      rw [b3_eq_ofTriple_eVec i, b3_eq_ofTriple_eVec j]
      change algebraMap (𝓞 K) K (ofTriple (eVec i)) * algebraMap (𝓞 K) K (ofTriple (eVec j)) =
        algebraMap (𝓞 K) K (ofTriple (cMul (eVec i) (eVec j)))
      rw [← map_mul, ← ofTriple_mul]
    rw [hprod, trace_ofTriple]
    fin_cases i <;> fin_cases j <;> dsimp [cMul, eVec] <;> simp [Matrix.cons_val] <;> norm_num
  rw [hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

-- Change-of-basis relation between b3 and an integral basis of 𝓞 K.
private lemma exists_idx_matrix :
    ∃ (ib3 : Module.Basis (Fin 3) ℤ (𝓞 K)) (M : Matrix (Fin 3) (Fin 3) ℤ),
      M.det ^ 2 * NumberField.discr K = -716 ∧
      (∀ j : Fin 3, ofTriple (eVec j) = ∑ i : Fin 3, M i j • ib3 i) := by
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K), finrank_K])
  let ib3 : Module.Basis (Fin 3) ℤ (𝓞 K) := (NumberField.RingOfIntegers.basis K).reindex e
  let ibQ : Module.Basis (Fin 3) ℚ K := (NumberField.integralBasis K).reindex e
  have hdisc_ib : Algebra.discr ℚ ibQ = (NumberField.discr K : ℚ) := by
    rw [show (ibQ : Fin 3 → K) = (NumberField.integralBasis K) ∘ e.symm from
      Module.Basis.coe_reindex _ _, Algebra.discr_reindex, ← NumberField.coe_discr]
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => ib3.repr (ofTriple (eVec j)) i
  have hO_eq : ∀ j : Fin 3, ofTriple (eVec j) = ∑ i : Fin 3, M i j • ib3 i :=
    fun j => (ib3.sum_repr (ofTriple (eVec j))).symm
  have hibQ_eq : ∀ i : Fin 3, ibQ i = algebraMap (𝓞 K) K (ib3 i) := by
    intro i
    change ((NumberField.integralBasis K).reindex e) i =
      algebraMap (𝓞 K) K (((NumberField.RingOfIntegers.basis K).reindex e) i)
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, NumberField.integralBasis_apply]
  have hb3_eq : ∀ j : Fin 3, b3 j = ∑ i : Fin 3, ((M i j : ℤ) : ℚ) • ibQ i := by
    intro j
    rw [b3_eq_ofTriple_eVec j]
    change algebraMap (𝓞 K) K (ofTriple (eVec j)) = _
    rw [hO_eq j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hibQ_eq i, zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
  have hTM : Algebra.traceMatrix ℚ b3 =
      (M.map (Int.castRingHom ℚ)).transpose * Algebra.traceMatrix ℚ ibQ *
        (M.map (Int.castRingHom ℚ)) := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb3_eq i, hb3_eq j,
        Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, Finset.sum_mul, Finset.mul_sum,
      Int.coe_castRingHom]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdet_eq : Algebra.discr ℚ b3 = ((M.det : ℤ) : ℚ) ^ 2 * Algebra.discr ℚ ibQ := by
    rw [Algebra.discr_def, Algebra.discr_def, hTM, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose]
    have hdetM : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) := by
      have := (Int.castRingHom ℚ).map_det M
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [hdetM]; ring
  rw [discr_b3, hdisc_ib] at hdet_eq
  exact ⟨ib3, M, by exact_mod_cast hdet_eq.symm, hO_eq⟩

-- 𝒪 K = ℤ[α]!
private lemma ofTriple_surjective : Function.Surjective ofTriple := by
  obtain ⟨ib3, M, hdet_z, hO_eq⟩ := exists_idx_matrix
  have hdvd : M.det ^ 2 ∣ 716 := ⟨-NumberField.discr K, by linarith⟩
  have hMdet_dvd2 : M.det ∣ 2 := by
    have h179 : Nat.Prime 179 := by norm_num
    have hpos : M.det ≠ 0 := by intro hz; rw [hz] at hdet_z; norm_num at hdet_z
    have hd_nat : M.det.natAbs ^ 2 ∣ 4 * 179 := by
      have : (M.det.natAbs ^ 2 : ℤ) ∣ 716 := by
        simpa [Int.natAbs_pow, Int.dvd_natAbs] using hdvd
      exact Int.natCast_dvd_natCast.mp (by simpa using this)
    have hnd179 : ¬ 179 ∣ M.det.natAbs := by
      intro h
      have : 179 ^ 2 ∣ 4 * 179 := (pow_dvd_pow_of_dvd h 2).trans hd_nat
      norm_num at this
    have hcop : Nat.Coprime (M.det.natAbs ^ 2) 179 :=
      ((h179.coprime_iff_not_dvd.mpr hnd179).symm).pow_left 2
    have h4 : M.det.natAbs ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hd_nat
    have hle : M.det.natAbs ≤ 2 := by
      have := Nat.le_of_dvd (by norm_num) h4; nlinarith
    have hd2 : M.det.natAbs ∣ 2 := by
      have hpos_n : 0 < M.det.natAbs := Int.natAbs_pos.mpr hpos
      interval_cases h : M.det.natAbs <;> simp_all
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hd2)
  obtain ⟨qdet, hqdet⟩ := hMdet_dvd2
  have h2_mem : ∀ x : 𝓞 K, ∃ t : ℤ × ℤ × ℤ, ofTriple t = 2 * x := by
    intro x
    let v : Fin 3 → ℤ := fun i => ib3.repr x i
    let w : Fin 3 → ℤ := fun j => qdet * (M.adjugate.mulVec v j)
    refine ⟨(w 0, w 1, w 2), ?_⟩
    have hMw : M.mulVec w = fun i => 2 * v i := by
      ext i
      have h1 : M.mulVec (M.adjugate.mulVec v) i = M.det * v i := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul]
      have h2 : (M.mulVec w) i = qdet * M.mulVec (M.adjugate.mulVec v) i := by
        simp [w, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [h2, h1, ← mul_assoc, mul_comm qdet M.det, ← hqdet]
    apply ib3.repr.injective
    ext i
    have hlhs : ib3.repr (ofTriple (w 0, w 1, w 2)) i = M.mulVec w i := by
      have : ofTriple (w 0, w 1, w 2) = ∑ j : Fin 3, w j • ofTriple (eVec j) := by
        simp only [eVec, ofTriple, Fin.sum_univ_three, zsmul_eq_mul]
        push_cast; ring
      rw [this, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ j : Fin 3, ib3.repr (w j • ofTriple (eVec j)) i = M i j * w j := by
        intro j
        rw [hO_eq j, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
        have hsum : (∑ k : Fin 3, ib3.repr (M k j • ib3 k) i) = M i j := by
          rw [Finset.sum_eq_single i]
          · rw [map_smul, ib3.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
          · intro k _ hk
            rw [map_smul, ib3.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_of_ne (Ne.symm hk), mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum, mul_comm]
      simp_rw [hterm]
      rfl
    rw [hlhs, congrFun hMw i, show (2 : 𝓞 K) * x = (2 : ℤ) • x by simp [zsmul_eq_mul],
        map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hno_mod8 : ∀ r0 r1 r2 : ℤ, 0 ≤ r0 → r0 < 2 → 0 ≤ r1 → r1 < 2 → 0 ≤ r2 → r2 < 2 →
      8 ∣ cNorm (r0, r1, r2) → r0 = 0 ∧ r1 = 0 ∧ r2 = 0 := by
    intro r0 r1 r2 h0 h0' h1 h1' h2 h2' hd
    interval_cases r0 <;> interval_cases r1 <;> interval_cases r2 <;> first | exact ⟨rfl, rfl, rfl⟩ | norm_num [cNorm] at hd
  intro x
  obtain ⟨⟨a0, a1, a2⟩, ht⟩ := h2_mem x
  let r0 := a0 % 2; let r1 := a1 % 2; let r2 := a2 % 2
  let q0 := a0 / 2; let q1 := a1 / 2; let q2 := a2 / 2
  have hdiv : ofTriple (r0, r1, r2) = 2 * (x - ofTriple (q0, q1, q2)) := by
    have hlin : ofTriple (a0, a1, a2) = ofTriple (r0, r1, r2) + 2 * ofTriple (q0, q1, q2) := by
      simp only [ofTriple]
      have e0 : a0 = r0 + 2 * q0 := by omega
      have e1 : a1 = r1 + 2 * q1 := by omega
      have e2 : a2 = r2 + 2 * q2 := by omega
      rw [e0, e1, e2]; push_cast; ring
    linear_combination hlin.symm.trans ht
  have hd8 : (8 : ℤ) ∣ cNorm (r0, r1, r2) := by
    rw [← norm_O_ofTriple, hdiv, map_mul]
    have hnorm2 : Algebra.norm ℤ (2 : 𝓞 K) = 8 := by
      have : (2 : 𝓞 K) = ofTriple (2, 0, 0) := by simp [ofTriple]
      rw [this, norm_O_ofTriple]; norm_num [cNorm]
    rw [hnorm2]; exact dvd_mul_right 8 _
  have ⟨hr0, hr1, hr2⟩ := hno_mod8 r0 r1 r2
    (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
    (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
    (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num)) hd8
  refine ⟨(q0, q1, q2), ?_⟩
  have hz : ofTriple (r0, r1, r2) = 0 := by rw [hr0, hr1, hr2]; exact ofTriple_zero
  rw [hz] at hdiv
  have h2ne : (2 : 𝓞 K) ≠ 0 := by
    intro h; have := congrArg (fun z : 𝓞 K => (z : K)) h; norm_num at this
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiv.symm).resolve_left h2ne)).symm

private lemma discr_K_le_716 : |NumberField.discr K| ≤ 716 := by
  obtain ⟨_, M, hdet_z, _⟩ := exists_idx_matrix
  have hM_ne : M.det ≠ 0 := by intro hz; rw [hz] at hdet_z; norm_num at hdet_z
  have h1_le : 1 ≤ M.det ^ 2 := by nlinarith [sq_pos_of_ne_zero hM_ne]
  have habs : M.det ^ 2 * |NumberField.discr K| = 716 := by
    have := congrArg abs hdet_z
    rwa [abs_mul, abs_of_nonneg (sq_nonneg _)] at this
  nlinarith [abs_nonneg (NumberField.discr K)]

-- Real root analysis: f(t) = t^3 - 4t + 6 has a UNIQUE real root!
private lemma unique_real_root : ∃! t : ℝ, t ^ 3 - 4 * t + 6 = 0 := by
  have hpos_ge : ∀ t : ℝ, -2 ≤ t → 0 < t ^ 3 - 4 * t + 6 := by
    intro t ht
    by_cases h0 : t ≤ 0
    · have : t ^ 3 - 4 * t + 6 = (t + 2) * (t ^ 2 - 2 * t) + 6 := by ring
      rw [this]; nlinarith
    · push Not at h0
      have : t ^ 3 - 4 * t + 6 = (t - 7 / 6) ^ 2 * (t + 7 / 3) + t / 12 + 305 / 108 := by ring
      rw [this]; nlinarith [sq_nonneg (t - 7 / 6)]
  have hmono_le : ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ ≤ -2 →
      t₁ ^ 3 - 4 * t₁ + 6 < t₂ ^ 3 - 4 * t₂ + 6 := by
    intro t₁ t₂ hlt hle
    have hfac : (t₂ ^ 3 - 4 * t₂ + 6) - (t₁ ^ 3 - 4 * t₁ + 6) =
        (t₂ - t₁) * (t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 - 4) := by ring
    have hq : 0 < t₂ ^ 2 + t₁ * t₂ + t₁ ^ 2 - 4 := by
      have h1 : 4 ≤ t₂ ^ 2 := by nlinarith
      have h2 : 4 < t₁ ^ 2 := by nlinarith
      have h3 : 4 < t₁ * t₂ := by nlinarith
      linarith
    have := mul_pos (sub_pos.mpr hlt) hq
    linarith
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 - 4 * t + 6) (Set.Icc (-3) (-2)) :=
    (by fun_prop : Continuous fun t : ℝ => t ^ 3 - 4 * t + 6).continuousOn
  have hmem0 : (0 : ℝ) ∈ Set.Icc ((-3 : ℝ) ^ 3 - 4 * (-3) + 6) ((-2 : ℝ) ^ 3 - 4 * (-2) + 6) := by
    norm_num
  obtain ⟨t0, _, ht0⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont hmem0
  refine ⟨t0, ht0, fun t ht => ?_⟩
  have ht0_lt : t0 ≤ -2 := by by_contra h; push Not at h; linarith [hpos_ge t0 h.le]
  have ht_lt : t ≤ -2 := by by_contra h; push Not at h; linarith [hpos_ge t h.le]
  rcases lt_trichotomy t t0 with h | h | h
  · linarith [hmono_le t t0 h ht0_lt]
  · exact h
  · linarith [hmono_le t0 t h ht_lt]

private lemma ringHom_K_ext {φ ψ : K →+* ℂ} (hα : φ α = ψ α) : φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, map_mul, map_pow]
    have hq : φ (AdjoinRoot.of fQ a) = ψ (AdjoinRoot.of fQ a) := by
      rw [show AdjoinRoot.of fQ a = (a : K) from map_ratCast (AdjoinRoot.of fQ) a, map_ratCast, map_ratCast]
    change φ (AdjoinRoot.of fQ a) * φ α ^ n = ψ (AdjoinRoot.of fQ a) * ψ α ^ n
    rw [hq, hα]

private lemma nrRealPlaces_K : NumberField.InfinitePlace.nrRealPlaces K = 1 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings]
  obtain ⟨t0, ht0, huniq⟩ := unique_real_root
  have hrootC : fQ.eval₂ (algebraMap ℚ ℂ) (t0 : ℂ) = 0 := by
    simp only [fQ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    have : (t0 : ℂ) ^ 3 - 4 * (t0 : ℂ) + 6 = 0 := by exact_mod_cast ht0
    simpa using this
  let φ0 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (t0 : ℂ) hrootC
  have hφ0_α : φ0 α = (t0 : ℂ) := AdjoinRoot.lift_root hrootC
  have hφ0_real : NumberField.ComplexEmbedding.IsReal φ0 := by
    apply NumberField.ComplexEmbedding.isReal_iff.mpr
    exact ringHom_K_ext (by
      simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        hφ0_α, Complex.conj_ofReal])
  have huniq_emb : ∀ ψ : {ψ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal ψ}, ψ = ⟨φ0, hφ0_real⟩ := by
    intro ⟨ψ, hψ⟩
    apply Subtype.ext
    have hψ_real : (ψ α).im = 0 := by
      have := congrArg (fun f : K →+* ℂ => (f α).im) (NumberField.ComplexEmbedding.isReal_iff.mp hψ)
      simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        Complex.conj_im] at this
      linarith
    have hψ_root : (ψ α).re ^ 3 - 4 * (ψ α).re + 6 = 0 := by
      have h1 : ψ (α ^ 3 - 4 * α + 6) = 0 := by
        rw [show α ^ 3 - 4 * α + 6 = 0 by linear_combination α_pow_three]; simp
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h1
      have heq : ψ α = ((ψ α).re : ℂ) := by apply Complex.ext <;> simp [hψ_real]
      rw [heq] at h1
      exact_mod_cast h1
    have hre : (ψ α).re = t0 := huniq (ψ α).re hψ_root
    exact ringHom_K_ext (by rw [hφ0_α]; apply Complex.ext <;> simp [hψ_real, hre])
  exact Fintype.card_eq_one_iff.mpr ⟨⟨φ0, hφ0_real⟩, huniq_emb⟩

private lemma nrComplexPlaces_K : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [nrRealPlaces_K, finrank_K] at h
  omega

private lemma units_rank_K : NumberField.Units.rank K = 1 := by
  unfold NumberField.Units.rank
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_K, nrComplexPlaces_K]

-- Helper: span {p} is maximal in ℤ for any prime natural p.
private lemma span_prime_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))).isMaximal
    (by simpa [Ideal.span_singleton_eq_bot] using (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))

-- Helper: if P lies over (p) with inertiaDeg 1, then α ≡ r (mod P) for some r < p with f(r) ≡ 0 (mod p).
private lemma exists_root_mod_p {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    [hPprime : P.IsPrime] [hLies : P.LiesOver (Ideal.span {(p : ℤ)})]
    (hdeg : P.inertiaDeg ℤ = 1) :
    ∃ r : Fin p, αO - (r.1 : 𝓞 K) ∈ P ∧ (r.1 : ℤ) ^ 3 - 4 * (r.1 : ℤ) + 6 ≡ 0 [ZMOD p] := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := span_prime_isMaximal hp
  have hpP : (p : 𝓞 K) ∈ P := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
    have h2 : (p : ℤ) ∈ P.under ℤ := by rw [← hLies.over]; exact h1
    simpa using h2
  have hcard : Nat.card (𝓞 K ⧸ P) = p := by
    have h1 : Ideal.absNorm P = p := by
      simpa [hdeg] using (Ideal.pow_inertiaDeg p P).symm
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h1
  haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  haveI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hcard' : Fintype.card (𝓞 K ⧸ P) = p := by rwa [← Nat.card_eq_fintype_card]
  have hinj : Function.Injective (fun r : Fin p => (r.1 : 𝓞 K ⧸ P)) := by
    intro r1 r2 hr
    by_contra hne
    have hsub : ((r1.1 : ℤ) - (r2.1 : ℤ) : 𝓞 K) ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      push_cast; exact sub_eq_zero.mpr hr
    have hcop : IsCoprime ((r1.1 : ℤ) - (r2.1 : ℤ)) (p : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      have hnd : ¬ p ∣ ((r1.1 : ℤ) - (r2.1 : ℤ)).natAbs := by
        intro hd
        have hlt1 := r1.2; have hlt2 := r2.2
        have hlt_d : ((r1.1 : ℤ) - (r2.1 : ℤ)).natAbs < p := by omega
        have h0 : ((r1.1 : ℤ) - (r2.1 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt_d
        exact hne (Fin.ext (by omega))
      exact (hp.coprime_iff_not_dvd.mpr hnd).symm
    obtain ⟨u, v, huv⟩ := hcop
    have h1P : (1 : 𝓞 K) ∈ P := by
      have := congrArg (fun z : ℤ => (z : 𝓞 K)) huv
      push_cast at this; rw [← this]
      exact P.add_mem (P.mul_mem_left _ hsub) (P.mul_mem_left _ hpP)
    exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  have hbij : Function.Bijective (fun r : Fin p => (r.1 : 𝓞 K ⧸ P)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard']⟩
  obtain ⟨r, hr⟩ := hbij.2 (Ideal.Quotient.mk P αO)
  refine ⟨r, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, sub_eq_zero]
    exact hr.symm
  · have hmem_z : ((r.1 : ℤ) ^ 3 - 4 * (r.1 : ℤ) + 6 : 𝓞 K) ∈ P := by
      have h1 : αO ^ 3 - 4 * αO + 6 = 0 := by linear_combination αO_pow_three
      have hdiff : ((r.1 : ℤ) ^ 3 - 4 * (r.1 : ℤ) + 6 : 𝓞 K) =
          (αO ^ 3 - 4 * αO + 6) - (αO - (r.1 : 𝓞 K)) * (αO ^ 2 + (r.1 : 𝓞 K) * αO + (r.1 : 𝓞 K) ^ 2 - 4) := by
        push_cast; ring
      rw [hdiff, h1, zero_sub]
      exact P.neg_mem (P.mul_mem_right _ (by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, sub_eq_zero]; exact hr.symm))
    have hmem_comap : ((r.1 : ℤ) ^ 3 - 4 * (r.1 : ℤ) + 6 : ℤ) ∈ P.under ℤ := by
      simpa using hmem_z
    rw [← hLies.over, Ideal.mem_span_singleton] at hmem_comap
    exact Int.modEq_zero_iff_dvd.mpr hmem_comap

-- Principal ideal ring proof via Minkowski bound < 8!
private lemma isPrincipal_of_absNorm_eq_prime {P : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime)
    {g : 𝓞 K} (hmem : g ∈ P) (hnorm : Ideal.absNorm (Ideal.span {g}) = p)
    (hPprime : P.IsPrime) : Submodule.IsPrincipal P := by
  have hle : Ideal.span {g} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hmem
  have hdvd : Ideal.absNorm P ∣ p := by
    rw [← hnorm]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hne1 : Ideal.absNorm P ≠ 1 := by
    intro h1; exact hPprime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have habsP : Ideal.absNorm P = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have heq : Ideal.span {g} = P := by
    obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
    have hmul := congrArg Ideal.absNorm hQ
    rw [map_mul, hnorm, habsP] at hmul
    have hQ1 : Ideal.absNorm Q = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul.symm)
    rw [Ideal.absNorm_eq_one_iff.mp hQ1, Ideal.mul_top] at hQ
    exact hQ
  exact ⟨⟨g, heq.symm⟩⟩

private lemma isPID_O_K : IsPrincipalIdealRing (𝓞 K) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
    (K := K) ?_
  have hM_lt8 : (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        √|NumberField.discr K|) < 8 := by
    rw [nrComplexPlaces_K, finrank_K]
    have hdiscr : (|NumberField.discr K| : ℝ) ≤ 716 := by exact_mod_cast discr_K_le_716
    have hsq : √(|NumberField.discr K| : ℝ) ≤ √(716 : ℝ) := Real.sqrt_le_sqrt hdiscr
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hrt : √(716 : ℝ) < 27 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : 0 < π := Real.pi_pos
    have hfac : ((Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) = 2 / 9 := by norm_num [Nat.factorial]
    rw [pow_one, hfac]
    have hstep : 4 / π * (2 / 9 * √(|NumberField.discr K| : ℝ)) ≤ 4 / π * (2 / 9 * 27) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsq.trans hrt.le) (by norm_num)) (by positivity)
    have hfin : 4 / π * (2 / 9 * 27) < 8 := by
      have : 4 / π * (2 / 9 * 27) = 24 / π := by ring
      rw [this, div_lt_iff₀ hpos]; linarith
    exact hstep.trans_lt hfin
  have hfloor_le7 : ⌊(4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        √|NumberField.discr K|)⌋₊ ≤ 7 := by
    have hlt8 : ⌊(4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
          √|NumberField.discr K|)⌋₊ < 8 :=
      (Nat.floor_lt (by positivity)).mpr hM_lt8
    omega
  intro p hpIcc hp P hPover hpow
  have hp_le7 : p ≤ 7 := (Finset.mem_Icc.mp hpIcc).2.trans hfloor_le7
  have hPprime : P.IsPrime := hPover.1
  have hpP : (p : 𝓞 K) ∈ P := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
    have h2 : (p : ℤ) ∈ P.under ℤ := by rw [← hPover.2.over]; exact h1
    simpa using h2
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have h2 := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hp_cases with rfl | rfl | rfl | rfl
  · -- p = 2: α^3 = 2*(2α - 3) ∈ P ⇒ α ∈ P ⇒ π₂ = (-4, 1, 1) ∈ P!
    have hα3P : αO ^ 3 ∈ P := by
      rw [αO_pow_three, show 4 * αO - 6 = (2 : 𝓞 K) * (2 * αO - 3) by ring]
      exact P.mul_mem_right _ hpP
    have hαP : αO ∈ P := hPprime.mem_of_pow_mem 3 hα3P
    have hmem : ofTriple (-4, 1, 1) ∈ P := by
      unfold ofTriple; push_cast
      rw [show (-4 : 𝓞 K) + 1 * αO + 1 * αO ^ 2 = (2 : 𝓞 K) * (-2) + αO * (1 + αO) by ring]
      exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hαP)
    refine isPrincipal_of_absNorm_eq_prime (p := 2) (by norm_num) hmem ?_ hPprime
    rw [Ideal.absNorm_span_singleton, norm_O_ofTriple, show cNorm (-4, 1, 1) = -2 by norm_num [cNorm]]; rfl
  · -- p = 3: α(α-1)(α-2) ∈ P ⇒ one of π₃₀, π₃₁, π₃₂ ∈ P!
    have hfac : αO * (αO - 1) * (αO - 2) ∈ P := by
      have : αO * (αO - 1) * (αO - 2) = (3 : 𝓞 K) * (-αO ^ 2 + 2 * αO - 2) := by
        linear_combination αO_pow_three
      rw [this]; exact P.mul_mem_right _ hpP
    have h3 : αO ∈ P ∨ αO - 1 ∈ P ∨ αO - 2 ∈ P := by
      rcases hPprime.mem_or_mem hfac with h12 | h3
      · rcases hPprime.mem_or_mem h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases h3 with h0 | h1 | h2
    · have hmem : ofTriple (-3, 3, -1) ∈ P := by
        unfold ofTriple; push_cast
        rw [show (-3 : 𝓞 K) + 3 * αO + (-1) * αO ^ 2 = (3 : 𝓞 K) * (-1) + αO * (3 - αO) by ring]
        exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ h0)
      refine isPrincipal_of_absNorm_eq_prime (p := 3) (by norm_num) hmem ?_ hPprime
      rw [Ideal.absNorm_span_singleton, norm_O_ofTriple, show cNorm (-3, 3, -1) = -3 by norm_num [cNorm]]; rfl
    · have hmem : ofTriple (-1, 1, 0) ∈ P := by
        unfold ofTriple; push_cast
        simpa [sub_eq_add_neg, add_comm] using h1
      refine isPrincipal_of_absNorm_eq_prime (p := 3) (by norm_num) hmem ?_ hPprime
      rw [Ideal.absNorm_span_singleton, norm_O_ofTriple, show cNorm (-1, 1, 0) = -3 by norm_num [cNorm]]; rfl
    · have hmem : ofTriple (-5, -2, 0) ∈ P := by
        unfold ofTriple; push_cast
        rw [show (-5 : 𝓞 K) + (-2) * αO + 0 * αO ^ 2 = (3 : 𝓞 K) * (-3) + (-2) * (αO - 2) by ring]
        exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_left _ h2)
      refine isPrincipal_of_absNorm_eq_prime (p := 3) (by norm_num) hmem ?_ hPprime
      rw [Ideal.absNorm_span_singleton, norm_O_ofTriple, show cNorm (-5, -2, 0) = 3 by norm_num [cNorm]]; rfl
  · -- p = 5: 5^f ≤ 7 ⇒ f = 1 ⇒ f has a root mod 5, impossible!
    exfalso
    haveI := hPprime; haveI := hPover.2
    have hdeg5 : P.inertiaDeg ℤ = 1 := by
      have hpos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
      have : 5 ^ P.inertiaDeg ℤ ≤ 7 := hpow.trans hfloor_le7
      by_contra hne
      have : 5 ^ 2 ≤ 5 ^ P.inertiaDeg ℤ := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    obtain ⟨r, _, hroot⟩ := exists_root_mod_p (by norm_num : Nat.Prime 5) hdeg5
    fin_cases r <;> simp_all [Int.ModEq]
  · -- p = 7: 7^f ≤ 7 ⇒ f = 1 ⇒ α - 3 ∈ P ⇒ π₇ = (-1, 2, 1) ∈ P!
    haveI := hPprime; haveI := hPover.2
    have hdeg7 : P.inertiaDeg ℤ = 1 := by
      have hpos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
      have : 7 ^ P.inertiaDeg ℤ ≤ 7 := hpow.trans hfloor_le7
      by_contra hne
      have : 7 ^ 2 ≤ 7 ^ P.inertiaDeg ℤ := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    obtain ⟨r, hr, hroot⟩ := exists_root_mod_p (by norm_num : Nat.Prime 7) hdeg7
    have hr3 : r.1 = 3 := by fin_cases r <;> simp_all [Int.ModEq]
    have hα3 : αO - 3 ∈ P := by rwa [hr3] at hr
    have hmem : ofTriple (-1, 2, 1) ∈ P := by
      unfold ofTriple; push_cast
      rw [show (-1 : 𝓞 K) + 2 * αO + 1 * αO ^ 2 = (7 : 𝓞 K) * 2 + (αO - 3) * (αO + 5) by ring]
      exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hα3)
    refine isPrincipal_of_absNorm_eq_prime (p := 7) (by norm_num) hmem ?_ hPprime
    rw [Ideal.absNorm_span_singleton, norm_O_ofTriple, show cNorm (-1, 2, 1) = 7 by norm_num [cNorm]]; rfl

-- Unit group mod squares: every norm-1 unit equals (ε or 1) * v^2.
private lemma unit_eq_eps_mul_sq (u : (𝓞 K)ˣ) (hnorm : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    ∃ (k : Bool) (v : (𝓞 K)ˣ),
      (u : 𝓞 K) = (if k then ofTriple (-19, -5, 1) else 1) * (v : 𝓞 K) ^ 2 := by
  have hodd : Odd (Module.finrank ℚ K) := by rw [finrank_K]; decide
  have htors : ∀ ζ : (𝓞 K)ˣ, ζ ∈ NumberField.Units.torsion K → ζ = 1 ∨ ζ = -1 :=
    fun ζ hζ => NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ⟨ζ, hζ⟩
  let i0 : Fin (NumberField.Units.rank K) := ⟨0, by rw [units_rank_K]; omega⟩
  let f0 : (𝓞 K)ˣ := NumberField.Units.fundSystem K i0
  have hdecomp : ∀ x : (𝓞 K)ˣ, ∃ (s : Bool) (n : ℤ),
      x = (if s then -1 else 1) * f0 ^ n := by
    intro x
    obtain ⟨⟨⟨ζ, hζ⟩, e⟩, hx, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
    have hprod : (∏ i : Fin (NumberField.Units.rank K), NumberField.Units.fundSystem K i ^ e i) =
        f0 ^ e i0 := by
      have hsub : ∀ i : Fin (NumberField.Units.rank K), i = i0 := by
        intro i
        have hlt : i.val < 1 := units_rank_K ▸ i.2
        exact Fin.ext (Nat.lt_one_iff.mp hlt)
      rw [Finset.prod_eq_single i0
        (fun i _ hi => (hi (hsub i)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [hprod] at hx
    rcases htors ζ hζ with rfl | rfl
    · exact ⟨false, e i0, by simpa using hx⟩
    · exact ⟨true, e i0, by simpa using hx⟩
  -- ε = (-19, -5, 1) is an explicit unit with inverse (95, -101, 40)!
  have hε_mul : ofTriple (-19, -5, 1) * ofTriple (95, -101, 40) = 1 := by
    rw [← ofTriple_mul, ← ofTriple_one]; congr 1
  let εu : (𝓞 K)ˣ := ⟨ofTriple (-19, -5, 1), ofTriple (95, -101, 40), hε_mul,
    by rw [mul_comm, hε_mul]⟩
  have hεu_val : (εu : 𝓞 K) = ofTriple (-19, -5, 1) := rfl
  have hε_norm : Algebra.norm ℤ (ofTriple (-19, -5, 1)) = 1 := by
    rw [norm_O_ofTriple]; norm_num [cNorm]
  -- Show neither ε nor -ε is a square in 𝓞 K (mod-2 α-coordinate of any square is even!).
  have hno_sq : ∀ ξ : 𝓞 K, ξ ^ 2 ≠ ofTriple (-19, -5, 1) ∧ ξ ^ 2 ≠ -ofTriple (-19, -5, 1) := by
    intro ξ
    obtain ⟨⟨a, b, c⟩, rfl⟩ := ofTriple_surjective ξ
    have hsq_eq : ofTriple (a, b, c) ^ 2 = ofTriple (cMul (a, b, c) (a, b, c)) := by
      rw [sq, ofTriple_mul]
    rw [hsq_eq]
    constructor
    · intro h
      have h1 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) (ofTriple_injective h)
      dsimp only [cMul] at h1
      have h2 : (2 : ℤ) ∣ -5 := ⟨a * b + 4 * b * c - 3 * c * c, by linarith⟩
      omega
    · intro h
      have hneg : -ofTriple (-19, -5, 1) = ofTriple (19, 5, -1) := by
        simp [ofTriple]; ring
      rw [hneg] at h
      have h1 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) (ofTriple_injective h)
      dsimp only [cMul] at h1
      have h2 : (2 : ℤ) ∣ 5 := ⟨a * b + 4 * b * c - 3 * c * c, by linarith⟩
      omega
  obtain ⟨sε, m, hε_eq⟩ := hdecomp εu
  have hm_odd : Odd m := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨q, rfl⟩
    have hsq : ((f0 ^ q : (𝓞 K)ˣ) : 𝓞 K) ^ 2 =
        if sε then -ofTriple (-19, -5, 1) else ofTriple (-19, -5, 1) := by
      have h1 := congrArg (fun w : (𝓞 K)ˣ => (w : 𝓞 K)) hε_eq
      rw [hεu_val, show q + q = q * 2 by ring, zpow_mul, zpow_two] at h1
      cases sε
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Units.val_mul] at h1 ⊢
        linear_combination -h1
      · simp only [↓reduceIte, neg_mul, one_mul, Units.val_mul, Units.val_neg] at h1 ⊢
        linear_combination h1
    cases sε
    · exact (hno_sq (f0 ^ q : (𝓞 K)ˣ)).1 (by simpa using hsq)
    · exact (hno_sq (f0 ^ q : (𝓞 K)ˣ)).2 (by simpa using hsq)
  obtain ⟨su, n, hu_eq⟩ := hdecomp u
  have hnm_even : ∃ (k : Bool) (q : ℤ), n = (if k then m else 0) + q * 2 := by
    rcases Int.even_or_odd n with ⟨q, hq⟩ | hn_odd
    · exact ⟨false, q, by simp; omega⟩
    · obtain ⟨jm, hjm⟩ := hm_odd
      obtain ⟨jn, hjn⟩ := hn_odd
      exact ⟨true, jn - jm, by simp; omega⟩
  obtain ⟨k, q, hkq⟩ := hnm_even
  let sgn : (𝓞 K)ˣ := (if su then -1 else 1) * (if k then (if sε then -1 else 1) else 1)
  have hsgn_eq : u = sgn * (if k then εu else 1) * (f0 ^ q) ^ 2 := by
    rw [hu_eq, hkq, zpow_add, zpow_mul, zpow_two]
    cases k
    · simp only [Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul, mul_one, sgn, sq]
    · simp only [↓reduceIte, sgn, hε_eq]
      have hsq_sε : (if sε then (-1 : (𝓞 K)ˣ) else 1) * (if sε then (-1 : (𝓞 K)ˣ) else 1) = 1 := by
        cases sε <;> simp
      rw [sq]
      set a := if su then (-1 : (𝓞 K)ˣ) else 1
      set b := if sε then (-1 : (𝓞 K)ˣ) else 1
      calc a * (f0 ^ m * (f0 ^ q * f0 ^ q))
          = a * (b * b) * (f0 ^ m * (f0 ^ q * f0 ^ q)) := by rw [hsq_sε, mul_one]
        _ = (a * b) * (b * f0 ^ m) * (f0 ^ q * f0 ^ q) := by
            simp only [mul_assoc]
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by
    simp only [sgn]; cases su <;> cases k <;> cases sε <;> simp
  have hsgn1 : sgn = 1 := by
    rcases hsgn_cases with h | h
    · exact h
    · exfalso
      have hn1 := congrArg (fun w : (𝓞 K)ˣ => Algebra.norm ℤ (w : 𝓞 K)) hsgn_eq
      rw [hnorm, h, Units.val_mul, Units.val_mul, map_mul, map_mul] at hn1
      have hneg1 : Algebra.norm ℤ ((-1 : (𝓞 K)ˣ) : 𝓞 K) = -1 := by
        have : ((-1 : (𝓞 K)ˣ) : 𝓞 K) = ofTriple (-1, 0, 0) := by simp [ofTriple]
        rw [this, norm_O_ofTriple]; norm_num [cNorm]
      have hk1 : Algebra.norm ℤ ((if k then εu else 1 : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        cases k <;> simp [hεu_val, hε_norm]
      have hq_sq : Algebra.norm ℤ (((f0 ^ q) ^ 2 : (𝓞 K)ˣ) : 𝓞 K) =
          (Algebra.norm ℤ ((f0 ^ q : (𝓞 K)ˣ) : 𝓞 K)) ^ 2 := by
        simp [sq, map_mul]
      rw [hneg1, hk1, hq_sq] at hn1
      nlinarith [sq_nonneg (Algebra.norm ℤ ((f0 ^ q : (𝓞 K)ˣ) : 𝓞 K))]
  rw [hsgn1, one_mul] at hsgn_eq
  refine ⟨k, f0 ^ q, ?_⟩
  have hval := congrArg (fun w : (𝓞 K)ˣ => (w : 𝓞 K)) hsgn_eq
  cases k <;> simpa [hεu_val] using hval

end Erdos849H1

open Erdos849H1 in
theorem OMA.solution : OMA.R_Erdos849_erdos_849_R1_H2_R2_H1_R1.H1 := by
  intro x Y hx heq
  have : IsPrincipalIdealRing (𝓞 K) := isPID_O_K
  let Z : ℤ := 2 * x
  let zO : 𝓞 K := ofTriple (Z, -1, 0)
  let gO : 𝓞 K := ofTriple (gammaOf Z)
  have hzO_norm : Algebra.norm ℤ zO = 6 * Y ^ 2 := by
    rw [norm_O_ofTriple]; dsimp [cNorm, Z]; linarith
  have hgO_norm : Algebra.norm ℤ gO = 6 := by
    rw [norm_O_ofTriple]; unfold gammaOf; split_ifs <;> norm_num [cNorm]
  have hzO_pos : 0 < Algebra.norm ℤ zO := by
    rw [norm_O_ofTriple]; dsimp [cNorm, Z]
    by_cases h0 : x = 0
    · subst h0; norm_num
    · have hx1 : 1 ≤ x := by omega
      have : (2 * x) ^ 3 - 4 * (2 * x) + 6 = 8 * x * (x ^ 2 - 1) + 6 := by ring
      nlinarith [sq_nonneg x]
  have hY_ne : Y ≠ 0 := by
    intro h
    have hz0 : Algebra.norm ℤ zO = 0 := by rw [hzO_norm, h]; norm_num
    rw [hz0] at hzO_pos; exact lt_irrefl 0 hzO_pos
  -- Show gO ∣ zO explicitly in ℤ[α]!
  have hg_dvd : ∃ β : 𝓞 K, zO = gO * β := by
    have hdiv6 := Int.emod_add_mul_ediv (2 * x) 6
    have hm : (2 * x) % 3 = 0 ∨ (2 * x) % 3 = 1 ∨ (2 * x) % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · let t := (2 * x) / 6
      have hq : 2 * x = 6 * t := by dsimp [t]; omega
      have ht : (Z, (-1 : ℤ), (0 : ℤ)) = cMul (gammaOf Z) (1 - 4 * t, 0, t) := by
        dsimp only [Z]; rw [gammaOf, if_pos h0]; dsimp only [cMul]
        rw [Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by linarith, by ring, by ring⟩
      exact ⟨ofTriple (1 - 4 * t, 0, t), by rw [show gO * ofTriple (1 - 4 * t, 0, t) = ofTriple (cMul (gammaOf Z) (1 - 4 * t, 0, t)) from (ofTriple_mul _ _).symm, ← ht]⟩
    · let t := (2 * x) / 6 + 1
      have hq : 2 * x = 6 * t - 2 := by dsimp [t]; omega
      have ht : (Z, (-1 : ℤ), (0 : ℤ)) = cMul (gammaOf Z) (1, -2 * t, t) := by
        dsimp only [Z]; rw [gammaOf, if_neg (by omega), if_pos h1]; dsimp only [cMul]
        rw [Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by linarith, by ring, by ring⟩
      exact ⟨ofTriple (1, -2 * t, t), by rw [show gO * ofTriple (1, -2 * t, t) = ofTriple (cMul (gammaOf Z) (1, -2 * t, t)) from (ofTriple_mul _ _).symm, ← ht]⟩
    · let t := (2 * x) / 6
      have hq : 2 * x = 6 * t + 2 := by dsimp [t]; omega
      have ht : (Z, (-1 : ℤ), (0 : ℤ)) = cMul (gammaOf Z) (1, 2 * t, t) := by
        dsimp only [Z]; rw [gammaOf, if_neg (by omega), if_neg (by omega)]; dsimp only [cMul]
        rw [Prod.mk.injEq, Prod.mk.injEq]
        exact ⟨by linarith, by ring, by ring⟩
      exact ⟨ofTriple (1, 2 * t, t), by rw [show gO * ofTriple (1, 2 * t, t) = ofTriple (cMul (gammaOf Z) (1, 2 * t, t)) from (ofTriple_mul _ _).symm, ← ht]⟩
  obtain ⟨β, hβ_eq⟩ := hg_dvd
  have hβ_norm : Algebra.norm ℤ β = Y ^ 2 := by
    have := congrArg (Algebra.norm ℤ) hβ_eq
    rw [map_mul, hzO_norm, hgO_norm] at this
    linarith
  have hβ_ne : β ≠ 0 := by
    intro h; rw [h, Algebra.norm_zero] at hβ_norm; exact pow_ne_zero 2 hY_ne hβ_norm.symm
  -- Factor Ideal.span {β} into prime ideals and show EVERY exponent is even!
  let Iβ : Ideal (𝓞 K) := Ideal.span {β}
  have hIβ_ne : Iβ ≠ 0 := by
    intro h; exact hβ_ne (Ideal.span_singleton_eq_bot.mp h)
  let fac := UniqueFactorizationMonoid.normalizedFactors Iβ
  have hfac_eq : fac.prod = Iβ := Ideal.prod_normalizedFactors_eq_self hIβ_ne
  have heven_cnt : ∀ P ∈ fac, Even (fac.count P) := by
    intro P hP
    have hP_info := (Ideal.mem_normalizedFactors_iff hIβ_ne).mp hP
    have hPprime : P.IsPrime := hP_info.1
    have hP_le : Iβ ≤ P := hP_info.2
    have hP_ne : P ≠ ⊥ := fun h0 => hIβ_ne (le_bot_iff.mp (h0 ▸ hP_le))
    have hβP : β ∈ P := hP_le (Ideal.subset_span (Set.mem_singleton β))
    have hzP : zO ∈ P := by rw [hβ_eq]; exact P.mul_mem_left _ hβP
    obtain ⟨q0, hq0⟩ := IsPrincipalIdealRing.principal (P.under ℤ)
    have hq0_ne : q0 ≠ 0 := fun h => hP_ne <|
      Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (by
        rw [show Ideal.comap (algebraMap ℤ (𝓞 K)) P = P.under ℤ from rfl, hq0, h]; simp)
    have hq0_prime : Prime q0 :=
      (Ideal.span_singleton_prime hq0_ne).mp (by
        simpa only [← Ideal.submodule_span_eq, ← hq0] using hPprime.under ℤ)
    let q : ℕ := q0.natAbs
    have hq : q.Prime := Int.prime_iff_natAbs_prime.mp hq0_prime
    haveI : Fact q.Prime := ⟨hq⟩
    have hunder : P.under ℤ = Ideal.span {(q : ℤ)} := by
      rw [hq0, Ideal.submodule_span_eq]
      rcases abs_choice q0 with h | h <;> simp [q, h]
    -- Show q ≠ 2 (since v₂(N(zO)) = 1 and N(gO) = 6).
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      have hunder2 : P.under ℤ = Ideal.span {(2 : ℤ)} := by rw [hunder, hq2]; norm_num
      have h2_dvd : 2 ∣ Ideal.absNorm P := by
        haveI := hPprime
        haveI : (Ideal.span {(2 : ℤ)}).IsMaximal := span_prime_isMaximal (by norm_num)
        haveI : P.LiesOver (Ideal.span {(2 : ℤ)}) := ⟨hunder2.symm⟩
        have habs := Ideal.pow_inertiaDeg 2 P
        have hfpos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
        rw [← habs]; exact dvd_pow_self 2 hfpos.ne'
      have h2_dvd_β : 2 ∣ Ideal.absNorm Iβ := h2_dvd.trans (Ideal.absNorm_dvd_absNorm_of_le hP_le)
      have hβ_abs : Ideal.absNorm Iβ = Y.natAbs ^ 2 := by
        rw [Ideal.absNorm_span_singleton, hβ_norm, Int.natAbs_pow]
      rw [hβ_abs] at h2_dvd_β
      have h2Y : 2 ∣ Y.natAbs := (by norm_num : Nat.Prime 2).dvd_of_dvd_pow h2_dvd_β
      have h4Y2 : (4 : ℤ) ∣ Y ^ 2 := by
        have : 2 ∣ Y := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2Y)
        obtain ⟨y1, hy1⟩ := this; exact ⟨y1 ^ 2, by rw [hy1]; ring⟩
      have h24 : (24 : ℤ) ∣ Z ^ 3 - 4 * Z + 6 := by
        rw [show Z ^ 3 - 4 * Z + 6 = 6 * Y ^ 2 by exact heq]
        exact mul_dvd_mul_left 6 h4Y2
      obtain ⟨k8, hk8⟩ := (by norm_num : (8 : ℤ) ∣ 24).trans h24
      dsimp only [Z] at hk8
      have hcon : 8 * (x ^ 3 - x - k8) = -6 := by linarith
      omega
    -- Any prime ideal Q containing zO and lying over (q) satisfies: ofTriple t ∈ Q ↔ q ∣ (a + bZ + cZ^2)!
    have hmem_char : ∀ (Q : Ideal (𝓞 K)), Q.IsPrime → zO ∈ Q → Q.under ℤ = Ideal.span {(q : ℤ)} →
        ∀ t : ℤ × ℤ × ℤ, ofTriple t ∈ Q ↔ (q : ℤ) ∣ (t.1 + t.2.1 * Z + t.2.2 * Z ^ 2) := by
      intro Q hQ hzQ hQu t
      have hαZ : αO - (Z : 𝓞 K) ∈ Q := by
        have : αO - (Z : 𝓞 K) = -zO := by simp [zO, ofTriple]; ring
        rw [this]; exact Q.neg_mem hzQ
      have hdiff : ofTriple t - ((t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) : 𝓞 K) ∈ Q := by
        have : ofTriple t - ((t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) : 𝓞 K) =
            (αO - Z) * ((t.2.1 : 𝓞 K) + (t.2.2 : 𝓞 K) * (αO + Z)) := by
          simp only [ofTriple]; push_cast; ring
        rw [this]; exact Q.mul_mem_right _ hαZ
      constructor
      · intro htQ
        have hzQ' : ((t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) : 𝓞 K) ∈ Q := by
          have := Q.sub_mem htQ hdiff; simpa using this
        have hc : (t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) ∈ Q.under ℤ := by simpa using hzQ'
        rw [hQu, Ideal.mem_span_singleton] at hc
        exact hc
      · intro hqd
        have hzQ' : ((t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) : 𝓞 K) ∈ Q := by
          have hc : (t.1 + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) ∈ Q.under ℤ := by
            rw [hQu, Ideal.mem_span_singleton]; exact hqd
          simpa using hc
        have := Q.add_mem hdiff hzQ'; simpa using this
    -- Hence absNorm P = q!
    have hP_abs : Ideal.absNorm P = q := by
      have hP_abs_ne : Ideal.absNorm P ≠ 0 := fun h0 => hP_ne (Ideal.absNorm_eq_zero_iff.mp h0)
      haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by
        simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hP_abs_ne)
      haveI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      have hbij : Function.Bijective (fun r : ZMod q => (r.val : 𝓞 K ⧸ P)) := by
        refine ⟨?_, ?_⟩
        · intro r1 r2 hr
          have hsub : ofTriple ((r1.val : ℤ) - r2.val, 0, 0) ∈ P := by
            have heq0 : ofTriple ((r1.val : ℤ) - r2.val, 0, 0) = (r1.val : 𝓞 K) - (r2.val : 𝓞 K) := by
              unfold ofTriple; push_cast; ring
            rw [heq0, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, map_natCast, sub_eq_zero]
            exact hr
          have hd := (hmem_char P hPprime hzP hunder _).mp hsub
          simp only [zero_mul, add_zero] at hd
          have hz : (((r1.val : ℤ) - r2.val : ℤ) : ZMod q) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd ((r1.val : ℤ) - r2.val) q).mpr hd
          push_cast at hz
          simpa [ZMod.natCast_zmod_val] using sub_eq_zero.mp hz
        · intro y
          obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨t, rfl⟩ := ofTriple_surjective x0
          let s : ℤ := t.1 + t.2.1 * Z + t.2.2 * Z ^ 2
          refine ⟨(s : ZMod q), ?_⟩
          have hsub : ofTriple (t.1 - ((s : ZMod q).val : ℤ), t.2.1, t.2.2) ∈ P := by
            rw [hmem_char P hPprime hzP hunder]
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hcast : ((t.1 - ((s : ZMod q).val : ℤ) + t.2.1 * Z + t.2.2 * Z ^ 2 : ℤ) : ZMod q) =
                (s : ZMod q) - ((s : ZMod q).val : ZMod q) := by
              dsimp only [s]; push_cast; ring
            rw [hcast, ZMod.natCast_zmod_val, sub_self]
          have heq_o : ofTriple (t.1 - ((s : ZMod q).val : ℤ), t.2.1, t.2.2) =
              ofTriple t - ((s : ZMod q).val : 𝓞 K) := by
            simp [ofTriple]; push_cast; ring
          rw [heq_o, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast] at hsub
          exact (sub_eq_zero.mp hsub).symm
      have hcard := Fintype.card_of_bijective hbij
      rw [ZMod.card q] at hcard
      simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] using hcard.symm
    -- And P is the UNIQUE prime ideal in fac whose norm is divisible by q!
    have huniq_fac : ∀ Q ∈ fac, q ∣ Ideal.absNorm Q → Q = P := by
      intro Q hQ hqQ
      have hQ_info := (Ideal.mem_normalizedFactors_iff hIβ_ne).mp hQ
      have hQprime : Q.IsPrime := hQ_info.1
      have hQ_le : Iβ ≤ Q := hQ_info.2
      have hQne : Q ≠ ⊥ := fun h0 => hIβ_ne (le_bot_iff.mp (h0 ▸ hQ_le))
      have hzQ : zO ∈ Q := by
        rw [hβ_eq]; exact Q.mul_mem_left _ (hQ_le (Ideal.subset_span (Set.mem_singleton β)))
      obtain ⟨r0, hr0⟩ := IsPrincipalIdealRing.principal (Q.under ℤ)
      have hr0_ne : r0 ≠ 0 := fun h => hQne <|
        Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (by
          rw [show Ideal.comap (algebraMap ℤ (𝓞 K)) Q = Q.under ℤ from rfl, hr0, h]; simp)
      have hr_prime : r0.natAbs.Prime := Int.prime_iff_natAbs_prime.mp <|
        (Ideal.span_singleton_prime hr0_ne).mp (by
          simpa only [← Ideal.submodule_span_eq, ← hr0] using hQprime.under ℤ)
      have hQu : Q.under ℤ = Ideal.span {(r0.natAbs : ℤ)} := by
        rw [hr0, Ideal.submodule_span_eq]
        rcases abs_choice r0 with h | h <;> simp [h]
      have hr_eq_q : r0.natAbs = q := by
        haveI := hQprime
        haveI : (Ideal.span {(r0.natAbs : ℤ)}).IsMaximal := span_prime_isMaximal hr_prime
        haveI : Q.LiesOver (Ideal.span {(r0.natAbs : ℤ)}) := ⟨hQu.symm⟩
        have habs := Ideal.pow_inertiaDeg r0.natAbs Q
        rw [← habs] at hqQ
        exact (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp (hq.dvd_of_dvd_pow hqQ) |>.symm
      rw [hr_eq_q] at hQu
      ext x
      obtain ⟨t, rfl⟩ := ofTriple_surjective x
      rw [hmem_char Q hQprime hzQ hQu, hmem_char P hPprime hzP hunder]
    -- Compute padicValNat q (Ideal.absNorm Iβ) = fac.count P!
    have hnorm_prod : Ideal.absNorm Iβ = (fac.map Ideal.absNorm).prod := by
      rw [← hfac_eq, map_multiset_prod]
    have hval_eq : padicValNat q (Ideal.absNorm Iβ) = fac.count P := by
      rw [hnorm_prod]
      have hpos_m : ∀ x ∈ fac.map Ideal.absNorm, x ≠ 0 := by
        intro x hx; rcases Multiset.mem_map.mp hx with ⟨Q, hQ, rfl⟩
        have hQ_le := (Ideal.mem_normalizedFactors_iff hIβ_ne).mp hQ |>.2
        have hQne : Q ≠ ⊥ := fun h0 => hIβ_ne (le_bot_iff.mp (h0 ▸ hQ_le))
        intro h0; exact hQne (Ideal.absNorm_eq_zero_iff.mp h0)
      have hv_prod : ∀ m : Multiset ℕ, (∀ x ∈ m, x ≠ 0) →
          padicValNat q m.prod = (m.map (padicValNat q)).sum := by
        intro m; induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          intro hm
          simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
          have hm_ne : m.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (by simp [h]) rfl)
          rw [padicValNat.mul (hm a (by simp)) hm_ne,
              ih (fun x hx => hm x (by simp [hx]))]
      rw [hv_prod _ hpos_m, Multiset.map_map]
      have hterm : ∀ Q ∈ fac, padicValNat q (Ideal.absNorm Q) = if Q = P then 1 else 0 := by
        intro Q hQ
        by_cases hQP : Q = P
        · subst hQP; simp [hP_abs]
        · simp only [hQP, ↓reduceIte]
          exact padicValNat.eq_zero_of_not_dvd (fun hd => hQP (huniq_fac Q hQ hd))
      have hsum_eq : (fac.map (padicValNat q ∘ Ideal.absNorm)).sum =
          (fac.map (fun Q => if Q = P then 1 else 0)).sum := by
        congr 1; exact Multiset.map_congr rfl fun Q hQ => hterm Q hQ
      rw [hsum_eq]
      clear hterm hsum_eq hv_prod hnorm_prod hpos_m huniq_fac
      induction fac using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
        by_cases ha : a = P <;> simp [ha, Ne.symm, add_comm]
    have hβ_abs : Ideal.absNorm Iβ = Y.natAbs ^ 2 := by
      rw [Ideal.absNorm_span_singleton, hβ_norm, Int.natAbs_pow]
    rw [hβ_abs, padicValNat.pow] at hval_eq
    exact ⟨padicValNat q Y.natAbs, by omega⟩
  -- Since every normalized factor appears with even multiplicity, Iβ = J^2!
  have hsq_ideal : ∃ J : Ideal (𝓞 K), Iβ = J ^ 2 := by
    refine ⟨∏ P ∈ fac.toFinset, P ^ (fac.count P / 2), ?_⟩
    rw [← hfac_eq, ← Finset.prod_pow, Finset.prod_multiset_count fac]
    refine Finset.prod_congr rfl fun P hP => ?_
    obtain ⟨c, hc⟩ := heven_cnt P (Multiset.mem_toFinset.mp hP)
    rw [← pow_mul, show fac.count P / 2 * 2 = fac.count P by omega]
  obtain ⟨J, hJ⟩ := hsq_ideal
  obtain ⟨ξ, hξ⟩ := IsPrincipalIdealRing.principal J
  have hspan_eq : Ideal.span {ξ ^ 2} = Ideal.span {β} := by
    change _ = Iβ
    rw [hJ, hξ, Ideal.submodule_span_eq, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
  have hξ_norm_ne : Algebra.norm ℤ ξ ≠ 0 := by
    intro h0
    have := congrArg (Algebra.norm ℤ) hu
    rw [map_mul, map_pow, h0, zero_pow (by norm_num), zero_mul] at this
    rw [← this] at hβ_norm
    exact pow_ne_zero 2 hY_ne hβ_norm.symm
  have hu_norm : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
    have h1 := congrArg (Algebra.norm ℤ) hu
    rw [map_mul, map_pow, hβ_norm] at h1
    have hpos : 0 < (Algebra.norm ℤ ξ) ^ 2 := sq_pos_of_ne_zero hξ_norm_ne
    have hsq_pos : 0 < Y ^ 2 := sq_pos_of_ne_zero hY_ne
    have hu_pm : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1 :=
      Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
    rcases hu_pm with h | h
    · exact h
    · rw [h] at h1; nlinarith
  obtain ⟨k, v, huv⟩ := unit_eq_eps_mul_sq u hu_norm
  have hβ_fac : β = (if k then ofTriple (-19, -5, 1) else 1) * (ξ * (v : 𝓞 K)) ^ 2 := by
    rw [← hu, huv]; ring
  obtain ⟨ξt, hξt⟩ := ofTriple_surjective (ξ * (v : 𝓞 K))
  refine ⟨k, ξt, ?_⟩
  apply ofTriple_injective
  have hrhs : ofTriple (cMul (gammaOf (2 * x))
      (cMul (if k then (-19, -5, 1) else (1, 0, 0)) (cMul ξt ξt))) = zO := by
    rw [ofTriple_mul, ofTriple_mul, ofTriple_mul, hξt, ← sq]
    cases k <;> simp [ofTriple_one, gO, Z, hβ_eq, hβ_fac]
  exact hrhs.symm
