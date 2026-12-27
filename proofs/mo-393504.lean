import OMAStatements.S_mo_393504
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Order.Zorn
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 393504: Hypersurfaces in projective bundles over P^1

We prove unconditionally that over every algebraically closed field `k` of characteristic zero
and for every rank `r >= 1`, no integral hypersurface `H` in the linear system `|O_{P(E)}(r)|`
on the projective bundle `P(E) -> P^1_k` of a non-trivial degree-zero algebraic vector bundle `E`
over `P^1_k` admits a crepant resolution `mu : Y -> H`.

## Proof outline

1. **Birkhoff-Grothendieck splitting and weighted support bound.**
   We diagonalize the transition matrix `E in GL_r(k[t, t^{-1}])` over `P^1_k` into
   `diag(t^{-a_0}, ..., t^{-a_{r-1}})` with `sum_i a_i = 0` and some `a_i != 0`, so `r >= 2` and
   `M_a = max_i a_i >= 1`. Setting `w_i = M_a - a_i >= 0` with `w_{i_0} = 0` and
   `W = sum_i w_i = r * M_a >= 2`, the `|O_{P(E)}(r)|` gluing identity forces every monomial
   `t^n * prod_i X_i^{e_i}` in the diagonalized chart equation `F_0'` over `A^1_t` to satisfy
   `sum_i e_i * a_i <= 0`, and therefore `sum_i e_i * w_i = r * M_a - sum_i e_i * a_i >= W`.

2. **Single positive weight exclusion.**
   If only a single index `i_1` has `w_{i_1} > 0`, then `w_{i_1} = W >= 2` forces `X_{i_1} | F_0'`,
   so `F_0 = L_1 * G_0` splits off a fiber-linear factor and contradicts integrality of `H`.

3. **Newton-Puiseux arc and valuative-criterion crepant contraction.**
   When at least two indices have strictly positive weight, let `M >= W` be the minimum `w`-weight
   over the support of the dehomogenized chart polynomial `f'` at `X_{i_0} = 1` (with base weight
   `w_{i_0} = 0`). Choose `j_1` with `e^*_{j_1} >= 1` and `w_{j_1} >= 1`, and `j_2 != j_1` with
   `w_{j_2} >= 1`, so `W - w_{j_1} >= w_{j_2} >= 1`. Using a self-contained Newton-Puiseux root
   theorem over `R = L[[T]]` with `L = AlgebraicClosure(Frac(k[u_1, ..., u_m]))`, we build a
   generic weighted arc `x_c(T) = u_c * T^{q * w_c}` (`c != j_1`),
   `x_{j_1}(T) = T^{q * w_{j_1}} * xi_1(T)` on `H` with
   `T^{q * (M - w_{j_1})} | (df'/dx_{j_1})(x(T))`. Lifting the arc to `Y` via the valuative
   criterion of properness over the valuation ring `L[[T]]` and contracting a chart generator
   `omega` of `omega_Y` against `m` `L[[T]]`-preserving `k`-derivations (`m - 1` coefficient
   derivations `d/du_l` extended to `L`, together with `d/dT`) yields `h in L[[T]]` with
   `((df'/dx_{j_1})(x(T))) * h = c_P * (-1)^{j_1} * u_{l_2} * (q * w_{j_2}) * T^{q*(W-w_{j_1})-1}`.
   Since `q * (M - w_{j_1}) > q * (W - w_{j_1}) - 1`, cancelling `T^{q * (W - w_{j_1}) - 1}` and
   evaluating constant coefficients yields a contradiction.
-/

namespace Mo393504

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_393504

section BirkhoffGrothendieck

open Classical

noncomputable def transvUnit {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (c : R) : (Matrix n n R)ˣ :=
  ⟨(Matrix.TransvectionStruct.mk i j hij c).toMatrix,
   (Matrix.TransvectionStruct.mk i j hij c).inv.toMatrix,
   Matrix.TransvectionStruct.mul_inv _,
   Matrix.TransvectionStruct.inv_mul _⟩

lemma transvUnit_val {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (c : R) :
    (transvUnit i j hij c).val = 1 + Matrix.single i j c := rfl

lemma transvUnit_det {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) (c : R) :
    (transvUnit i j hij c).val.det = 1 :=
  Matrix.TransvectionStruct.det _

noncomputable def colSwapUnit {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (i j : n) : (Matrix n n R)ˣ :=
  let M : Matrix n n R := Matrix.of fun a b => if Equiv.swap i j a = b then 1 else 0
  have hsq : M * M = 1 := Matrix.ext fun a b => by
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j a)
      (fun l _ hl => by simp [hl.symm]) (by simp)]
    simp
  ⟨M, M, hsq, hsq⟩

lemma mul_colSwapUnit_left {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (i j : n) (a : n) :
    (B * (colSwapUnit (R := R) i j).val) a i = B a j := by
  simp only [colSwapUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j (fun l _ hl => by
    have : Equiv.swap i j l ≠ i := fun h => hl (by simpa using congrArg (Equiv.swap i j) h)
    simp [this]) (by simp)]
  simp

noncomputable def bezoutBlockUnit {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (j₀ i₀ : n) (hji : j₀ ≠ i₀) (u v h w : R) (huv : u * h + v * w = 1) :
    (Matrix n n R)ˣ :=
  let M : Matrix n n R := Matrix.of fun a b =>
    if a = j₀ then (if b = j₀ then u else if b = i₀ then w else 0)
    else if a = i₀ then (if b = j₀ then v else if b = i₀ then -h else 0)
    else if a = b then 1 else 0
  let Minv : Matrix n n R := Matrix.of fun a b =>
    if a = j₀ then (if b = j₀ then h else if b = i₀ then w else 0)
    else if a = i₀ then (if b = j₀ then v else if b = i₀ then -u else 0)
    else if a = b then 1 else 0
  have hmul : ∀ (x y : R), x * y + v * w = 1 →
      (Matrix.of fun a b : n =>
        if a = j₀ then (if b = j₀ then x else if b = i₀ then w else 0)
        else if a = i₀ then (if b = j₀ then v else if b = i₀ then -y else 0)
        else if a = b then 1 else 0) *
      (Matrix.of fun a b : n =>
        if a = j₀ then (if b = j₀ then y else if b = i₀ then w else 0)
        else if a = i₀ then (if b = j₀ then v else if b = i₀ then -x else 0)
        else if a = b then 1 else 0) = 1 := fun x y hxy => Matrix.ext fun a b => by
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases haj : a = j₀
    · rw [haj, ← Finset.sum_subset (s₁ := {j₀, i₀}) (Finset.subset_univ _) (fun l _ hl => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        simp [hl.1, hl.2]), Finset.sum_pair hji]
      by_cases hbj : b = j₀
      · rw [hbj]; simp only [Matrix.of_apply, ↓reduceIte, if_neg hji.symm]
        rw [mul_comm w v]
        exact hxy
      · by_cases hbi : b = i₀
        · rw [hbi]; simp only [Matrix.of_apply, ↓reduceIte, if_neg hji.symm, if_neg hji]; ring
        · simp [hji.symm, hbj, hbi, Ne.symm hbj]
    · by_cases hai : a = i₀
      · rw [hai, ← Finset.sum_subset (s₁ := {j₀, i₀}) (Finset.subset_univ _) (fun l _ hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [hji.symm, hl.1, hl.2]), Finset.sum_pair hji]
        by_cases hbj : b = j₀
        · rw [hbj]; simp only [Matrix.of_apply, ↓reduceIte, if_neg hji.symm]; ring
        · by_cases hbi : b = i₀
          · rw [hbi]; simp only [Matrix.of_apply, if_neg hji.symm, ↓reduceIte]
            calc v * w + -y * -x = x * y + v * w := by ring
              _ = 1 := hxy
          · simp [hji.symm, hbj, hbi, Ne.symm hbi]
      · rw [Finset.sum_eq_single a (fun l _ hl => by simp [haj, hai, hl.symm]) (by simp)]
        simp [haj, hai]
  ⟨M, Minv, hmul u h huv, hmul h u (by rw [mul_comm h u]; exact huv)⟩

lemma polyToLaur_C {k : Type} [Field k] (c : k) :
    polyToLaur k (Polynomial.C c) = LaurentPolynomial.C c := by
  simp [polyToLaur]

lemma polyToLaur_X {k : Type} [Field k] :
    polyToLaur k Polynomial.X = LaurentPolynomial.T 1 := by
  simp [polyToLaur]

lemma polyToLaur_X_pow {k : Type} [Field k] (n : ℕ) :
    polyToLaur k (Polynomial.X ^ n) = LaurentPolynomial.T (n : ℤ) := by
  induction n with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ n ih =>
    rw [pow_succ, map_mul, ih, polyToLaur_X, ← LaurentPolynomial.T_add]
    congr 1

lemma invPolyToLaur_C {k : Type} [Field k] (c : k) :
    invPolyToLaur k (Polynomial.C c) = LaurentPolynomial.C c := by
  simp [invPolyToLaur]

lemma invPolyToLaur_X {k : Type} [Field k] :
    invPolyToLaur k Polynomial.X = LaurentPolynomial.T (-1) := by
  simp [invPolyToLaur]

lemma invPolyToLaur_X_pow {k : Type} [Field k] (n : ℕ) :
    invPolyToLaur k (Polynomial.X ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
  induction n with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ n ih =>
    rw [pow_succ, map_mul, ih, invPolyToLaur_X, ← LaurentPolynomial.T_add]
    congr 1; omega

lemma laurCoeff_C_mul_T {k : Type} [Field k] (a : k) (m d : ℤ) :
    (LaurentPolynomial.trunc (LaurentPolynomial.C a * LaurentPolynomial.T m *
      LaurentPolynomial.T (-d))).coeff 0 = if m = d then a else 0 := by
  rw [mul_assoc, ← LaurentPolynomial.T_add, LaurentPolynomial.trunc_C_mul_T]
  by_cases hge : 0 ≤ m + -d
  · rw [if_pos hge, Polynomial.coeff_monomial]
    by_cases hmd : m = d
    · subst hmd; simp
    · rw [if_neg (by omega), if_neg hmd]
  · rw [if_neg hge, Polynomial.coeff_zero, if_neg (by omega)]

lemma polyToLaur_injective (k : Type) [Field k] : Function.Injective (polyToLaur k) := by
  intro p q hpq
  have h0 : polyToLaur k (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  suffices p - q = 0 from sub_eq_zero.mp this
  set r := p - q
  ext n
  rw [Polynomial.coeff_zero]
  have hsum : polyToLaur k r =
      ∑ m ∈ Finset.range (r.natDegree + 1),
        LaurentPolynomial.C (r.coeff m) * LaurentPolynomial.T (m : ℤ) := by
    conv_lhs => rw [r.as_sum_range, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polyToLaur_C, polyToLaur_X_pow]
  rw [hsum] at h0
  by_cases hn : n ∈ Finset.range (r.natDegree + 1)
  · have hc := congrArg
      (fun f : LaurentPolynomial k =>
        (LaurentPolynomial.trunc (f * LaurentPolynomial.T (-(n : ℤ)))).coeff 0) h0
    simp only [Finset.sum_mul, map_sum, Polynomial.finsetSum_coeff, laurCoeff_C_mul_T,
      zero_mul, map_zero, Polynomial.coeff_zero] at hc
    rwa [Finset.sum_eq_single n (fun m _ hm => if_neg (by exact_mod_cast hm))
      (fun h => absurd hn h), if_pos rfl] at hc
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)

/-- Every Laurent polynomial shifts into `k[t]` after multiplying by `T N` for some `N : ℕ`. -/
lemma exists_poly_shift_laur {k : Type} [Field k] (f : LaurentPolynomial k) :
    ∃ (N : ℕ) (p : Polynomial k),
      polyToLaur k p = LaurentPolynomial.T (N : ℤ) * f := by
  refine @AddMonoidAlgebra.induction_on k ℤ _ _
    (fun g => ∃ (N : ℕ) (p : Polynomial k), polyToLaur k p = LaurentPolynomial.T (N : ℤ) * g)
    f ?_ ?_ ?_
  · intro m
    refine ⟨(-m).toNat, Polynomial.X ^ (m + ((-m).toNat : ℤ)).toNat, ?_⟩
    rw [polyToLaur_X_pow, Int.toNat_of_nonneg (by omega)]
    change LaurentPolynomial.T _ = LaurentPolynomial.T _ * LaurentPolynomial.T m
    rw [← LaurentPolynomial.T_add]; exact congrArg (LaurentPolynomial.T (R := k)) (by omega)
  · rintro f₁ f₂ ⟨N₁, p₁, h₁⟩ ⟨N₂, p₂, h₂⟩
    let N := max N₁ N₂
    refine ⟨N, Polynomial.X ^ (N - N₁) * p₁ + Polynomial.X ^ (N - N₂) * p₂, ?_⟩
    have hle1 : N₁ ≤ N := le_max_left _ _
    have hle2 : N₂ ≤ N := le_max_right _ _
    rw [map_add, map_mul, map_mul, polyToLaur_X_pow, polyToLaur_X_pow, h₁, h₂,
      ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      show ((N - N₁ : ℕ) : ℤ) + (N₁ : ℤ) = (N : ℤ) by omega,
      show ((N - N₂ : ℕ) : ℤ) + (N₂ : ℤ) = (N : ℤ) by omega, mul_add]
  · rintro r f₁ ⟨N₁, p₁, h₁⟩
    refine ⟨N₁, Polynomial.C r * p₁, ?_⟩
    rw [map_mul, polyToLaur_C, h₁, Algebra.smul_def]
    change LaurentPolynomial.C r * (LaurentPolynomial.T (N₁ : ℤ) * f₁) =
      LaurentPolynomial.T (N₁ : ℤ) * (LaurentPolynomial.C r * f₁)
    ring

/-- For a polynomial `p` of degree `≤ d` (or `p = 0`),
  `p(t) · t^{-d}` lies in `im(invPolyToLaur)`. -/
lemma exists_invPoly_of_le {k : Type} [Field k] (p : Polynomial k) (d : ℕ)
    (hdeg : ∀ n : ℕ, p.coeff n ≠ 0 → n ≤ d) :
    ∃ q : Polynomial k,
      invPolyToLaur k q * LaurentPolynomial.T (d : ℤ) = polyToLaur k p := by
  refine ⟨∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ (d - n), ?_⟩
  rw [map_sum, Finset.sum_mul]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : n ≤ d := hdeg n (Polynomial.mem_support_iff.mp hn)
  rw [map_mul, invPolyToLaur_C, invPolyToLaur_X_pow, mul_assoc, ← LaurentPolynomial.T_add,
    map_mul, polyToLaur_C, polyToLaur_X_pow]
  congr 2; omega

/-- Units of `k[t]` are nonzero constants. -/
lemma poly_isUnit_exists {k : Type} [Field k] {u : Polynomial k} (hu : IsUnit u) :
    ∃ c : k, c ≠ 0 ∧ u = Polynomial.C c := by
  have hd : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  refine ⟨u.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hd⟩
  intro h0
  exact hu.ne_zero ((Polynomial.eq_C_of_natDegree_eq_zero hd).trans (by simp [h0]))

/-- Units of `k[t, t⁻¹]` have the form `C c * T d` with `c ≠ 0`. -/
lemma laur_eq_C_mul_T_of_mul_eq_one {k : Type} [Field k] {f g : LaurentPolynomial k}
    (hfg : f * g = 1) :
    ∃ (c : k) (d : ℤ), c ≠ 0 ∧ f = LaurentPolynomial.C c * LaurentPolynomial.T d := by
  obtain ⟨N₁, p, hfp⟩ := exists_poly_shift_laur f
  obtain ⟨N₂, q, hgq⟩ := exists_poly_shift_laur g
  have hpq : p * q = Polynomial.X ^ (N₁ + N₂) := by
    apply polyToLaur_injective k
    rw [map_mul, hfp, hgq, polyToLaur_X_pow,
      show LaurentPolynomial.T (N₁ : ℤ) * f * (LaurentPolynomial.T (N₂ : ℤ) * g) =
        (f * g) * (LaurentPolynomial.T (N₁ : ℤ) * LaurentPolynomial.T (N₂ : ℤ)) by ring,
      hfg, one_mul, ← LaurentPolynomial.T_add]
    push_cast; rfl
  obtain ⟨s, _, hu⟩ := (dvd_prime_pow Polynomial.prime_X (N₁ + N₂)).mp ⟨q, hpq.symm⟩
  rcases hu.symm with ⟨u, hpu⟩
  obtain ⟨c, hc, huc⟩ := poly_isUnit_exists u.isUnit
  refine ⟨c, (s : ℤ) - (N₁ : ℤ), hc, ?_⟩
  have hf_eq : f = polyToLaur k p * LaurentPolynomial.T (-(N₁ : ℤ)) := by
    rw [hfp, mul_comm (LaurentPolynomial.T (N₁ : ℤ)) f, mul_assoc, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [hf_eq, ← hpu, huc, map_mul, polyToLaur_X_pow, polyToLaur_C,
    show LaurentPolynomial.T (s : ℤ) * LaurentPolynomial.C c * LaurentPolynomial.T (-(N₁ : ℤ)) =
      LaurentPolynomial.C c * (LaurentPolynomial.T (s : ℤ) * LaurentPolynomial.T (-(N₁ : ℤ)))
      by ring,
    ← LaurentPolynomial.T_add]; rfl

/-- Every polynomial matrix dividing a power of `X` in determinant reduces by right `GL_r(k[t])`
multiplication to a lower-triangular matrix with monic `X^{d_i}` diagonal entries. -/
lemma poly_matrix_lower_tri {k : Type} [Field k] :
    ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) (Polynomial k)) (c : k) (D : ℕ),
      c ≠ 0 → A.det = Polynomial.C c * Polynomial.X ^ D →
      ∃ (d : Fin r → ℕ) (P : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ),
        (∀ i : Fin r, (A * P.val) i i = Polynomial.X ^ d i) ∧
        (∀ i j : Fin r, i < j → (A * P.val) i j = 0)
  | 0, A, _, _, _, _ => ⟨Fin.elim0, 1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | r + 1, A, c, D, hc, hdet => by
    -- Clear `(0, j)` for `j > 0` by Euclidean/Bézout column operations over the PID `k[t]`:
    have hrow0 : ∃ P₀ : (Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k))ˣ,
        ∀ j : Fin (r + 1), (0 : Fin (r + 1)) < j → (A * P₀.val) 0 j = 0 := by
      have hstep : ∀ (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k)),
          (∃ j : Fin (r + 1), 0 < j ∧ B 0 j ≠ 0) →
          ∃ U : (Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k))ˣ,
            ((∀ j : Fin (r + 1), 0 < j → (B * U.val) 0 j = 0) ∨
              (B 0 0 ≠ 0 ∧ (B * U.val) 0 0 ≠ 0 ∧
                ((B * U.val) 0 0).natDegree < (B 0 0).natDegree) ∨
              (B 0 0 = 0 ∧ (B * U.val) 0 0 ≠ 0)) := by
        intro B ⟨j₀, hj₀, hBj₀⟩
        by_cases hB0 : B 0 0 = 0
        · -- Swap column `0` and `j₀` (with sign `-1` on column `j₀` so `det = 1`):
          refine ⟨colSwapUnit (0 : Fin (r + 1)) j₀,
            Or.inr (Or.inr ⟨hB0, by rw [mul_colSwapUnit_left]; exact hBj₀⟩)⟩
        · -- If `B 0 0 ∣ B 0 j` for all `j > 0`, kill all `B 0 j` in one product of transvections!
          by_cases hall : ∀ j : Fin (r + 1), 0 < j → B 0 0 ∣ B 0 j
          · let q : Fin (r + 1) → Polynomial k := fun j =>
              if h : 0 < j then (hall j h).choose else 0
            have hq : ∀ j : Fin (r + 1), 0 < j → B 0 j = B 0 0 * q j := fun j hj => by
              simp only [q, dif_pos hj]; exact (hall j hj).choose_spec
            let Nmat : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) :=
              Matrix.of (fun i j => if i = 0 ∧ 0 < j then q j else 0)
            let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) := 1 - Nmat
            let Minv : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) := 1 + Nmat
            have hnil : Nmat * Nmat = 0 := by
              refine Matrix.ext fun i j => ?_
              simp only [Nmat, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = 0
              · subst hl; simp
              · simp [hl]
            have hMM : M * Minv = 1 := by
              change (1 - Nmat) * (1 + Nmat) = 1
              rw [sub_mul, one_mul, mul_add, mul_one, hnil, add_zero]; abel
            have hMm : Minv * M = 1 := by
              change (1 + Nmat) * (1 - Nmat) = 1
              rw [add_mul, one_mul, mul_sub, mul_one, hnil, sub_zero]; abel
            refine ⟨⟨M, Minv, hMM, hMm⟩, Or.inl fun j hj => ?_⟩
            change (B * (1 - Nmat)) 0 j = 0
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
            rw [Matrix.mul_apply, Finset.sum_eq_single 0
              (fun l _ hl => by simp [Nmat, hl]) (by simp)]
            simp [Nmat, hj, hq j hj]
          · push Not at hall
            obtain ⟨j, hj, hndvd⟩ := hall
            let quo := B 0 j / B 0 0
            let rem := B 0 j % B 0 0
            have hdiv : B 0 0 * quo + rem = B 0 j := EuclideanDomain.div_add_mod (B 0 j) (B 0 0)
            have hrem0 : rem ≠ 0 := fun h0 =>
              hndvd ⟨quo, by rw [← hdiv, h0, add_zero]⟩
            have hlt : rem.natDegree < (B 0 0).natDegree :=
              Polynomial.natDegree_lt_natDegree hrem0 (Polynomial.degree_mod_lt (B 0 j) hB0)
            let T1 := transvUnit 0 j hj.ne (-quo)
            let T2 : (Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k))ˣ :=
              colSwapUnit (0 : Fin (r + 1)) j
            have hval : (B * (T1 * T2).val) 0 0 = rem := by
              have h1 : (B * T1.val) 0 j = rem := by
                change (B * (1 + Matrix.single (0 : Fin (r + 1)) j (-quo))) 0 j = rem
                rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
                  Finset.sum_eq_single (0 : Fin (r + 1)) (fun l _ hl => by simp [hl.symm])
                    (by simp)]
                simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_neg]
                rw [← hdiv]; ring
              rw [Units.val_mul, ← Matrix.mul_assoc, mul_colSwapUnit_left, h1]
            exact ⟨T1 * T2, Or.inr (Or.inl ⟨hB0,
              hval.symm ▸ hrem0, hval.symm ▸ hlt⟩)⟩
      -- Strong induction on `(B 0 0).natDegree` once `B 0 0 ≠ 0`:
      have hind : ∀ (n : ℕ) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k)),
          B 0 0 ≠ 0 → (B 0 0).natDegree ≤ n →
          ∃ U : (Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k))ˣ,
            ∀ j : Fin (r + 1), 0 < j → (B * U.val) 0 j = 0 := by
        intro n; induction n with
        | zero =>
          intro B hB0 hle
          by_cases hex : ∃ j : Fin (r + 1), 0 < j ∧ B 0 j ≠ 0
          · obtain ⟨U, hcase⟩ := hstep B hex
            rcases hcase with h | ⟨_, _, hlt⟩ | ⟨hz, _⟩
            · exact ⟨U, h⟩
            · omega
            · exact absurd hz hB0
          · push Not at hex; exact ⟨1, by simpa using hex⟩
        | succ n ih =>
          intro B hB0 hle
          by_cases hex : ∃ j : Fin (r + 1), 0 < j ∧ B 0 j ≠ 0
          · obtain ⟨U, hcase⟩ := hstep B hex
            rcases hcase with h | ⟨_, hBU0, hlt⟩ | ⟨hz, _⟩
            · exact ⟨U, h⟩
            · obtain ⟨V, hV⟩ := ih (B * U.val) hBU0 (by omega)
              exact ⟨U * V, fun j hj => by rw [Units.val_mul, ← Matrix.mul_assoc]; exact hV j hj⟩
            · exact absurd hz hB0
          · push Not at hex; exact ⟨1, by simpa using hex⟩
      by_cases hA0 : A 0 0 = 0
      · by_cases hex : ∃ j : Fin (r + 1), 0 < j ∧ A 0 j ≠ 0
        · obtain ⟨U, hcase⟩ := hstep A hex
          rcases hcase with h | ⟨h0, _⟩ | ⟨_, hAU0⟩
          · exact ⟨U, h⟩
          · exact absurd hA0 h0
          · obtain ⟨V, hV⟩ := hind _ (A * U.val) hAU0 le_rfl
            exact ⟨U * V, fun j hj => by rw [Units.val_mul, ← Matrix.mul_assoc]; exact hV j hj⟩
        · push Not at hex; exact ⟨1, by simpa using hex⟩
      · exact hind _ A hA0 le_rfl
    obtain ⟨P₀, hP₀⟩ := hrow0
    let B := A * P₀.val
    obtain ⟨cp, hcp, hdetP⟩ := poly_isUnit_exists ((Matrix.isUnit_iff_isUnit_det _).mp P₀.isUnit)
    have hdetB : B.det = Polynomial.C (c * cp) * Polynomial.X ^ D := by
      dsimp [B]; rw [Matrix.det_mul, hdet, hdetP, map_mul]; ring
    let B' : Matrix (Fin r) (Fin r) (Polynomial k) := B.submatrix Fin.succ Fin.succ
    have hdet_split : B.det = B 0 0 * B'.det := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single 0 (fun j _ hj => by
        dsimp [B]; rw [hP₀ j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)), mul_zero,
          zero_mul]) (by simp)]
      simp [B']
    have hprod : B 0 0 * B'.det = Polynomial.C (c * cp) * Polynomial.X ^ D :=
      hdet_split.symm.trans hdetB
    have hccp : c * cp ≠ 0 := mul_ne_zero hc hcp
    have hdvd0 : B 0 0 ∣ Polynomial.X ^ D :=
      ⟨Polynomial.C (c * cp)⁻¹ * B'.det, by
        have := congrArg (Polynomial.C (c * cp)⁻¹ * ·) hprod
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hccp, map_one, one_mul] at this
        rw [← this]; ring⟩
    obtain ⟨d₀, hd₀_le, hassoc0⟩ := (dvd_prime_pow Polynomial.prime_X D).mp hdvd0
    rcases hassoc0 with ⟨u₀, hu₀⟩
    obtain ⟨c₀, hc₀, huc₀⟩ := poly_isUnit_exists u₀.isUnit
    have hB00 : B 0 0 = Polynomial.C c₀⁻¹ * Polynomial.X ^ d₀ := by
      have h1 : B 0 0 * Polynomial.C c₀ = Polynomial.X ^ d₀ := by rw [← huc₀]; exact hu₀
      have h2 := congrArg (Polynomial.C c₀⁻¹ * ·) h1
      rw [show Polynomial.C c₀⁻¹ * (B 0 0 * Polynomial.C c₀) =
        (Polynomial.C c₀⁻¹ * Polynomial.C c₀) * B 0 0 by ring, ← map_mul,
        inv_mul_cancel₀ hc₀, map_one, one_mul] at h2
      exact h2
    have hdetB' : B'.det = Polynomial.C (c * cp * c₀) * Polynomial.X ^ (D - d₀) := by
      apply mul_left_cancel₀ (pow_ne_zero d₀ Polynomial.X_ne_zero)
      have := hprod
      rw [hB00] at this
      have h2 := congrArg (Polynomial.C c₀ * ·) this
      rw [show Polynomial.C c₀ * (Polynomial.C c₀⁻¹ * Polynomial.X ^ d₀ * B'.det) =
        (Polynomial.C c₀ * Polynomial.C c₀⁻¹) * (Polynomial.X ^ d₀ * B'.det) by ring,
        ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul] at h2
      rw [h2, show Polynomial.X ^ d₀ * (Polynomial.C (c * cp * c₀) * Polynomial.X ^ (D - d₀)) =
        Polynomial.C c₀ * (Polynomial.C (c * cp) * (Polynomial.X ^ d₀ * Polynomial.X ^ (D - d₀)))
        by simp only [map_mul]; ring, ← pow_add, Nat.add_sub_of_le hd₀_le]
    obtain ⟨d', P', hdiag', hup'⟩ :=
      poly_matrix_lower_tri r B' (c * cp * c₀) (D - d₀) (mul_ne_zero hccp hc₀) hdetB'
    -- Block-diagonal unit `diag(C c₀, P')`:
    let blk : (Polynomial k)ˣ → (Matrix (Fin r) (Fin r) (Polynomial k))ˣ →
        Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) := fun u Q =>
      Matrix.of fun i j =>
        Fin.cases (Fin.cases u.val (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => Q.val i' j') j) i
    let uC : (Polynomial k)ˣ :=
      ⟨Polynomial.C c₀, Polynomial.C c₀⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hc₀, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]⟩
    have hblk_mul : ∀ (u₁ u₂ : (Polynomial k)ˣ)
        (Q₁ Q₂ : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ),
        blk u₁ Q₁ * blk u₂ Q₂ = blk (u₁ * u₂) (Q₁ * Q₂) := by
      intro u₁ u₂ Q₁ Q₂; ext i j
      simp only [blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]
    have hblk_one : blk 1 1 = 1 := Matrix.ext fun i j => by
      cases i using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [blk, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [blk, Matrix.one_apply]
        | succ j' => simp [blk, Matrix.one_apply, Fin.succ_inj]
    let Ublk : (Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k))ˣ :=
      ⟨blk uC P', blk uC⁻¹ P'⁻¹,
        by rw [hblk_mul, mul_inv_cancel, mul_inv_cancel, hblk_one],
        by rw [hblk_mul, inv_mul_cancel, inv_mul_cancel, hblk_one]⟩
    refine ⟨Fin.cases d₀ d', P₀ * Ublk, fun i => ?_, fun i j hij => ?_⟩
    · rw [Units.val_mul, ← Matrix.mul_assoc]; change (B * Ublk.val) i i = _
      cases i using Fin.cases with
      | zero =>
        simp only [Ublk, blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hB00]; change Polynomial.C c₀⁻¹ * Polynomial.X ^ d₀ * Polynomial.C c₀ = _
        rw [show Polynomial.C c₀⁻¹ * Polynomial.X ^ d₀ * Polynomial.C c₀ =
          (Polynomial.C c₀⁻¹ * Polynomial.C c₀) * Polynomial.X ^ d₀ by ring,
          ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
      | succ i' =>
        simp only [Ublk, blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
        exact hdiag' i'
    · rw [Units.val_mul, ← Matrix.mul_assoc]; change (B * Ublk.val) i j = 0
      cases j using Fin.cases with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        cases i using Fin.cases with
        | zero =>
          simp only [Ublk, blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun l _ => by
            have h0 : B 0 l.succ = 0 := hP₀ l.succ (Fin.succ_pos l)
            rw [h0, zero_mul]
        | succ i' =>
          simp only [Ublk, blk, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          exact hup' i' j' (Fin.succ_lt_succ_iff.mp hij)

/-- Complete Birkhoff–Grothendieck factorization of lower-triangular `X^{d_i}` matrices: for every
lower-triangular `A ∈ M_r(k[t])` with diagonal `X^{d_i}`, there exist `e : Fin r → ℕ` and
`P, Q ∈ GL_r(k[t])` with `Q(t⁻¹) · A(t) · P(t) = diag(T (e_i))`. -/
lemma lower_tri_birkhoff {k : Type} [Field k] {r : ℕ} :
    ∀ (S : ℕ) (d : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) (Polynomial k)),
      (∑ i : Fin r, d i * d i ≤ S) →
      (∀ i : Fin r, A i i = Polynomial.X ^ d i) →
      (∀ i j : Fin r, i < j → A i j = 0) →
      ∃ (e : Fin r → ℕ) (P Q : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ),
        Q.val.map (invPolyToLaur k) * A.map (polyToLaur k) * P.val.map (polyToLaur k) =
          Matrix.diagonal (fun i => LaurentPolynomial.T (e i : ℤ)) := by
  intro S; induction S using Nat.strong_induction_on with
  | h S ih =>
    intro d A hS hdiag hup
    -- Eliminate off-diagonal entries in strict order `(i₀ ASC, j₀ DESC)`:
    -- `rk i j = i.1 * r + (r - 1 - j.1)` (for `j < i`). When all `(i, j)` with `j < i` and
    -- `rk i j < rk i₀ j₀` vanish, BOTH the entire row `j₀` (since `j₀ < i₀`) AND all `(i₀, m)` for
    -- `j₀ < m < i₀` vanish! Then `P₁` + `Q₁` replaces `(i₀, j₀)` by `remHi` whose every nonzero
    -- term `X^n` has `d j₀ < n < d i₀`; if `remHi = 0` we advance by 1, and if `remHi = X^s * h`
    -- (`d j₀ < s < d i₀`, `h(0) ≠ 0`), Bézout `u h + v X^{d i₀ - s} = 1` + row swap `(j₀, i₀)`
    -- keeps the matrix lower-triangular with diagonal `X^{d'}` where `d'_{j₀} = s` and
    -- `d'_{i₀} = d j₀ + d i₀ - s`, STRICTLY DECREASING `∑ (d l)^2`!!
    let rk : Fin r → Fin r → ℕ := fun i j => i.1 * r + (r - 1 - j.1)
    have hclear : ∀ (K : ℕ) (B : Matrix (Fin r) (Fin r) (Polynomial k)),
        (∀ i : Fin r, B i i = Polynomial.X ^ d i) →
        (∀ i j : Fin r, i < j → B i j = 0) →
        (∀ i j : Fin r, j < i → rk i j + K < r * r → B i j = 0) →
        ∃ (e : Fin r → ℕ) (P Q : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ),
          Q.val.map (invPolyToLaur k) * B.map (polyToLaur k) * P.val.map (polyToLaur k) =
            Matrix.diagonal (fun i => LaurentPolynomial.T (e i : ℤ)) := by
      intro K; induction K with
      | zero =>
        intro B hBd hBup hzero
        have hdiagB : B.map (polyToLaur k) =
            Matrix.diagonal (fun i => LaurentPolynomial.T (d i : ℤ)) := by
          ext i j
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [Matrix.map_apply, hBup i j hij, map_zero, Matrix.diagonal_apply_ne _ hij.ne]
          · simp [hBd i, polyToLaur_X_pow]
          · have hlt : rk i j + 0 < r * r := by
              dsimp [rk]
              have hi1 : i.1 + 1 ≤ r := i.2
              have hj1 : r - 1 - j.1 < r := by omega
              nlinarith
            rw [Matrix.map_apply, hzero i j hji hlt, map_zero, Matrix.diagonal_apply_ne _ hji.ne']
        exact ⟨d, 1, 1, by simp [hdiagB]⟩
      | succ K ihK =>
        intro B hBd hBup hzero
        by_cases hex :
            ∃ p : Fin r × Fin r, p.2 < p.1 ∧ rk p.1 p.2 + (K + 1) = r * r ∧ B p.1 p.2 ≠ 0
        · rcases hex with ⟨⟨i₀, j₀⟩, hji, hrk, _⟩
          have hprev : ∀ i j : Fin r, j < i → rk i j < rk i₀ j₀ → B i j = 0 :=
            fun i j h1 h2 => hzero i j h1 (by linarith)
          have hlt_row : ∀ i j : Fin r, j < i → i < i₀ → B i j = 0 := fun i j h1 h2 =>
            hprev i j h1 (by
              dsimp [rk]
              have : i.1 + 1 ≤ i₀.1 := h2
              have : r - 1 - j.1 < r := by omega
              nlinarith)
          have hmid_i₀ : ∀ m : Fin r, j₀ < m → m < i₀ → B i₀ m = 0 := fun m h1 h2 =>
            hprev i₀ m h2 (by
              dsimp [rk]
              have : j₀.1 < m.1 := h1
              have : m.1 < r := m.2
              omega)
          have hrow_j₀ : ∀ m : Fin r, m ≠ j₀ → B j₀ m = 0 := fun m hm => by
            rcases lt_trichotomy j₀ m with h | h | h
            · exact hBup j₀ m h
            · exact absurd h.symm hm
            · exact hlt_row j₀ m h hji
          let quo := B i₀ j₀ / Polynomial.X ^ d i₀
          let rem := B i₀ j₀ % Polynomial.X ^ d i₀
          have hdiv : Polynomial.X ^ d i₀ * quo + rem = B i₀ j₀ :=
            EuclideanDomain.div_add_mod (B i₀ j₀) (Polynomial.X ^ d i₀)
          let P₁ := transvUnit i₀ j₀ hji.ne' (-quo)
          let remLow : Polynomial k :=
            ∑ n ∈ rem.support.filter (· ≤ d j₀), Polynomial.C (rem.coeff n) * Polynomial.X ^ n
          let remHi : Polynomial k :=
            ∑ n ∈ rem.support.filter (fun n => ¬ n ≤ d j₀),
              Polynomial.C (rem.coeff n) * Polynomial.X ^ n
          have hrem_split : rem = remLow + remHi := by
            conv_lhs => rw [rem.as_sum_support_C_mul_X_pow]
            exact (Finset.sum_filter_add_sum_filter_not rem.support (· ≤ d j₀) _).symm
          obtain ⟨qinv, hqinv⟩ := exists_invPoly_of_le remLow (d j₀) fun n hn => by
            dsimp [remLow] at hn
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hn
            by_cases hmemn : n ∈ rem.support.filter (· ≤ d j₀)
            · exact (Finset.mem_filter.mp hmemn).2
            · rw [Finset.sum_eq_zero fun m hm => if_neg (fun (h : n =
              m) => hmemn (h.symm ▸ hm))] at hn
              exact absurd rfl hn
          let Q₁ := transvUnit i₀ j₀ hji.ne' (-qinv)
          let B₁ : Matrix (Fin r) (Fin r) (Polynomial k) := Matrix.of fun i j =>
            if i = i₀ ∧ j = j₀ then remHi else (B * P₁.val) i j
          have hBP₁ : ∀ i j : Fin r, (B * P₁.val) i j =
              if j = j₀ then B i j₀ - B i i₀ * quo else B i j := by
            intro i j
            change (B * (1 + Matrix.single i₀ j₀ (-quo))) i j = _
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single i₀ (fun l _ hl => by
                rw [Matrix.single_apply, if_neg (fun h => hl h.1.symm), mul_zero])
                (by simp)]
            simp only [Matrix.single_apply, true_and]
            by_cases hj : j = j₀
            · rw [hj]; simp [sub_eq_add_neg]
            · simp [hj, Ne.symm hj]
          have hB₁_eq : Q₁.val.map (invPolyToLaur k) * B.map (polyToLaur k) *
              P₁.val.map (polyToLaur k) = B₁.map (polyToLaur k) := by
            rw [Matrix.mul_assoc, ← Matrix.map_mul]
            refine Matrix.ext fun i j => ?_
            have hQ1v : Q₁.val = 1 + Matrix.single i₀ j₀ (-qinv) := rfl
            rw [Matrix.map_apply, hQ1v]
            have hadd : ((1 + Matrix.single i₀ j₀ (-qinv)).map (invPolyToLaur k) *
                (B * P₁.val).map (polyToLaur k)) i j =
                polyToLaur k ((B * P₁.val) i j) +
                (if i = i₀ then -invPolyToLaur k qinv * polyToLaur k ((B * P₁.val) j₀ j)
                 else 0) := by
              rw [Matrix.mul_apply]
              have hsplit : ∀ l : Fin r,
                  (1 + Matrix.single i₀ j₀ (-qinv)).map (invPolyToLaur k) i l *
                    polyToLaur k ((B * P₁.val) l j) =
                  (if i = l then polyToLaur k ((B * P₁.val) l j) else 0) +
                  (if i = i₀ ∧ j₀ = l then
                    -invPolyToLaur k qinv * polyToLaur k ((B * P₁.val) l j) else 0) := fun l => by
                simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
                  Matrix.single_apply, map_add, add_mul]
                congr 1
                · by_cases hil : i = l <;> simp [hil]
                · by_cases h2 : i = i₀ ∧ j₀ = l
                  · rw [if_pos h2, if_pos ⟨h2.1.symm, h2.2⟩, map_neg]
                  · rw [if_neg h2, if_neg (fun ⟨a, b⟩ => h2 ⟨a.symm, b⟩), map_zero, zero_mul]
              rw [Finset.sum_congr rfl fun l _ => by
                rw [show (B * P₁.val).map (polyToLaur k) l j = polyToLaur k ((B * P₁.val) l j)
                  from rfl, hsplit l]]
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              congr 1
              by_cases hi : i = i₀ <;> simp [hi]
            rw [hadd]; simp only [B₁, Matrix.of_apply]
            by_cases hi : i = i₀
            · rw [hi, if_pos rfl]; simp only [true_and]
              by_cases hj : j = j₀
              · rw [hj, if_pos rfl, hBP₁, if_pos rfl, hBP₁, if_pos rfl, hBup j₀ i₀ hji,
                  zero_mul, sub_zero, hBd j₀, hBd i₀, polyToLaur_X_pow, neg_mul, hqinv]
                have hrem_eq : B i₀ j₀ - Polynomial.X ^ d i₀ * quo = rem := by
                  rw [← hdiv]; ring
                rw [hrem_eq, hrem_split, map_add]; ring
              · have h0 : (B * P₁.val) j₀ j = 0 := by
                  rw [hBP₁, if_neg hj]; exact hrow_j₀ j hj
                rw [if_neg hj, h0, map_zero, mul_zero, add_zero]
            · simp [hi]
          have hB₁_d : ∀ i : Fin r, B₁ i i = Polynomial.X ^ d i := fun i => by
            simp only [B₁, Matrix.of_apply]
            have hne : ¬ (i = i₀ ∧ i = j₀) := fun ⟨h1, h2⟩ => hji.ne (h2.symm.trans h1)
            rw [if_neg hne, hBP₁]
            by_cases hi : i = j₀
            · rw [hi, if_pos rfl, hBup j₀ i₀ hji, zero_mul, sub_zero, hBd]
            · rw [if_neg hi, hBd]
          have hB₁_up : ∀ i j : Fin r, i < j → B₁ i j = 0 := fun i j hij => by
            simp only [B₁, Matrix.of_apply]
            have hne : ¬ (i = i₀ ∧ j = j₀) := fun ⟨h1, h2⟩ => by
              subst h1 h2; exact not_lt.mpr hji.le hij
            rw [if_neg hne, hBP₁]
            by_cases hj : j = j₀
            · rw [hj] at hij ⊢
              rw [if_pos rfl, hBup i j₀ hij, hBup i i₀ (hij.trans hji), zero_mul, sub_zero]
            · rw [if_neg hj, hBup i j hij]
          have hB₁_prev : ∀ i j : Fin r, j < i → rk i j < rk i₀ j₀ → B₁ i j = 0 := by
            intro i j h1 h2
            simp only [B₁, Matrix.of_apply]
            have hne : ¬ (i = i₀ ∧ j = j₀) := fun ⟨e1, e2⟩ => by subst e1 e2; exact lt_irrefl _ h2
            rw [if_neg hne, hBP₁]
            by_cases hj : j = j₀
            · rw [hj] at h1 h2 ⊢
              have hlt_i : i < i₀ := by
                by_contra hge
                have : i₀.1 ≤ i.1 := by omega
                dsimp [rk] at h2; nlinarith
              rw [if_pos rfl, hprev i j₀ h1 h2, hBup i i₀ hlt_i, zero_mul, sub_zero]
            · rw [if_neg hj, hprev i j h1 h2]
          by_cases hhi0 : remHi = 0
          · obtain ⟨e, P₂, Q₂, h₂⟩ := ihK B₁ hB₁_d hB₁_up fun i j h1 h2 => by
              by_cases heq : rk i j = rk i₀ j₀
              · have hie : i = i₀ := Fin.ext (by
                  dsimp [rk] at heq
                  have : r - 1 - j.1 < r := by omega
                  have : r - 1 - j₀.1 < r := by omega
                  nlinarith)
                have hje : j = j₀ := Fin.ext (by
                  rw [hie] at heq; dsimp [rk] at heq
                  have := j.2; have := j₀.2; omega)
                subst hie hje; simp [B₁, hhi0]
              · exact hB₁_prev i j h1 (by have : rk i₀ j₀ + (K + 1) = r * r := hrk; omega)
            refine ⟨e, P₁ * P₂, Q₂ * Q₁, ?_⟩
            simp only [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc] at h₂ ⊢
            have hassoc : Q₁.val.map (invPolyToLaur k) *
                (B.map (polyToLaur k) * (P₁.val.map (polyToLaur k) * P₂.val.map (polyToLaur k))) =
                B₁.map (polyToLaur k) * P₂.val.map (polyToLaur k) := by
              simp only [← Matrix.mul_assoc, hB₁_eq]
            rw [hassoc]; exact h₂
          · -- Bézout step! `remHi = X^s * h` with `d j₀ < s < d i₀` and `h(0) ≠ 0`:
            have hsupp_hi : ∀ n : ℕ, remHi.coeff n ≠ 0 → d j₀ < n ∧ n < d i₀ := by
              intro n hn
              dsimp [remHi] at hn
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hn
              have hmem : n ∈ rem.support.filter (fun n => ¬ n ≤ d j₀) := by
                by_contra hnm
                rw [Finset.sum_eq_zero fun m hm => if_neg (fun (h : n =
                  m) => hnm (h.symm ▸ hm))] at hn
                exact hn rfl
              obtain ⟨hnr, hgt⟩ := Finset.mem_filter.mp hmem
              have hrem_nz : rem ≠ 0 := fun h0 =>
                Polynomial.mem_support_iff.mp hnr (by simp [h0])
              have hdeg_lt : rem.natDegree < d i₀ := by
                have := Polynomial.natDegree_lt_natDegree hrem_nz
                  (Polynomial.degree_mod_lt (B i₀ j₀) (pow_ne_zero (d i₀) Polynomial.X_ne_zero))
                rwa [Polynomial.natDegree_X_pow] at this
              exact ⟨by omega, lt_of_le_of_lt
                (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hnr)) hdeg_lt⟩
            let s : ℕ := remHi.support.min' (Polynomial.support_nonempty.mpr hhi0)
            obtain ⟨hs_gt, hs_lt⟩ := hsupp_hi s
              (Polynomial.mem_support_iff.mp (Finset.min'_mem _ _))
            let h : Polynomial k :=
              ∑ n ∈ remHi.support, Polynomial.C (remHi.coeff n) * Polynomial.X ^ (n - s)
            have hfh : remHi = Polynomial.X ^ s * h := by
              conv_lhs => rw [remHi.as_sum_support_C_mul_X_pow]
              dsimp [h]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              have hle : s ≤ n := Finset.min'_le _ n hn
              rw [show Polynomial.X ^ s * (Polynomial.C (remHi.coeff n) * Polynomial.X ^ (n - s)) =
                Polynomial.C (remHi.coeff n) * (Polynomial.X ^ s * Polynomial.X ^ (n - s)) by ring,
                ← pow_add, Nat.add_sub_of_le hle]
            have hh0 : h.coeff 0 ≠ 0 := by
              dsimp [h]
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
              rw [Finset.sum_eq_single s
                (fun n hn hns => if_neg (by
                  have := Finset.min'_le remHi.support n hn; omega))
                (fun hc => absurd (Finset.min'_mem remHi.support _) hc),
                if_pos (by omega)]
              exact Polynomial.mem_support_iff.mp (Finset.min'_mem _ _)
            have hcop : IsCoprime h (Polynomial.X ^ (d i₀ - s)) := by
              refine IsCoprime.pow_right (IsCoprime.symm ?_)
              rw [Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X, Polynomial.X_dvd_iff]
              exact hh0
            obtain ⟨u, v, huv⟩ := hcop
            -- Build `P₂ ∈ GL_r(k[t])`: identity outside `{j₀, i₀}`, and on `(j₀, i₀)` block
            -- `[[u, X^{d i₀ - s}], [v, -h]]` (det = `-u h - v X^{d i₀ - s} = -1`, inverse =
            -- itself!!)!
            let wX : Polynomial k := Polynomial.X ^ (d i₀ - s)
            let P₂ : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ :=
              bezoutBlockUnit j₀ i₀ hji.ne u v h wX huv
            let p2Mat := P₂.val
            have hji_ne : j₀ ≠ i₀ := hji.ne
            -- Permutation row swap `Q₂` swapping rows `j₀` and `i₀` (over `k`, so self-inverse!):
            let Q₂ : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ := colSwapUnit j₀ i₀
            let q2Mat : Matrix (Fin r) (Fin r) (Polynomial k) := Q₂.val
            let B₂ : Matrix (Fin r) (Fin r) (Polynomial k) := q2Mat * B₁ * p2Mat
            have hq2_laur : q2Mat.map (invPolyToLaur k) = q2Mat.map (polyToLaur k) := by
              ext a b
              simp only [q2Mat, Q₂, colSwapUnit, Matrix.map_apply, Matrix.of_apply]
              split_ifs <;> simp
            have hB₂_laur : Q₂.val.map (invPolyToLaur k) * B₁.map (polyToLaur k) *
                P₂.val.map (polyToLaur k) = B₂.map (polyToLaur k) := by
              change q2Mat.map (invPolyToLaur k) * _ * p2Mat.map _ = _
              rw [hq2_laur, ← Matrix.map_mul, ← Matrix.map_mul]
            -- Compute `B₂` entries explicitly:
            have hB₂_entry : ∀ a b : Fin r, B₂ a b =
                let a' := Equiv.swap j₀ i₀ a
                if b = j₀ then B₁ a' j₀ * u + B₁ a' i₀ * v
                else if b = i₀ then B₁ a' j₀ * wX - B₁ a' i₀ * h
                else B₁ a' b := by
              intro a b
              have hqB : ∀ x y : Fin r, (q2Mat * B₁) x y = B₁ (Equiv.swap j₀ i₀ x) y :=
                fun x y => by
                simp only [q2Mat, Q₂, colSwapUnit, Matrix.mul_apply, Matrix.of_apply]
                rw [Finset.sum_eq_single (Equiv.swap j₀ i₀ x) (fun l _ hl => by simp [hl.symm]) (by
                  simp)]
                simp
              dsimp [B₂]; rw [Matrix.mul_apply]
              simp only [hqB]
              by_cases hbj : b = j₀
              · rw [hbj]
                rw [if_pos rfl, ← Finset.sum_subset (s₁ := {j₀, i₀}) (Finset.subset_univ _)
                  (fun l _ hl => by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                    simp [p2Mat, P₂, bezoutBlockUnit, hl.1, hl.2]),
                  Finset.sum_pair hji_ne]
                simp [p2Mat, P₂, bezoutBlockUnit, hji_ne.symm]
              · by_cases hbi : b = i₀
                · rw [hbi]
                  rw [if_neg hji_ne.symm, if_pos rfl,
                    ← Finset.sum_subset (s₁ := {j₀, i₀}) (Finset.subset_univ _)
                    (fun l _ hl => by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                      simp [p2Mat, P₂, bezoutBlockUnit, hl.1, hl.2]),
                    Finset.sum_pair hji_ne]
                  simp [p2Mat, P₂, bezoutBlockUnit, hji_ne.symm, sub_eq_add_neg]
                · rw [if_neg hbj, if_neg hbi, Finset.sum_eq_single b
                    (fun l _ hl => by
                      by_cases hlj : l = j₀
                      · rw [hlj]; simp [p2Mat, P₂, bezoutBlockUnit, hbj, hbi]
                      · by_cases hli : l = i₀
                        · rw [hli]; simp [p2Mat, P₂, bezoutBlockUnit, hji_ne.symm, hbj, hbi]
                        · simp [p2Mat, P₂, bezoutBlockUnit, hlj, hli, hl]) (by simp)]
                  simp [p2Mat, P₂, bezoutBlockUnit, hbj, hbi]
            let d₂ : Fin r → ℕ := fun i =>
              if i = j₀ then s else if i = i₀ then d j₀ + d i₀ - s else d i
            have hB₂_d : ∀ i : Fin r, B₂ i i = Polynomial.X ^ d₂ i := fun i => by
              rw [hB₂_entry]; dsimp only [d₂]
              by_cases hij : i = j₀
              · rw [hij]
                simp only [Equiv.swap_apply_left, ↓reduceIte]
                have h1 : B₁ i₀ j₀ = Polynomial.X ^ s * h := by simp [B₁, hfh]
                rw [h1, hB₁_d i₀,
                  show Polynomial.X ^ d i₀ = Polynomial.X ^ s * Polynomial.X ^ (d i₀ - s) by
                    rw [← pow_add, Nat.add_sub_cancel' hs_lt.le],
                  show Polynomial.X ^ s * h * u +
                      Polynomial.X ^ s * Polynomial.X ^ (d i₀ - s) * v =
                    Polynomial.X ^ s * (u * h + v * Polynomial.X ^ (d i₀ - s)) by ring,
                  huv, mul_one]
              · by_cases hii : i = i₀
                · rw [hii, Equiv.swap_apply_right, if_neg hji_ne.symm, if_pos rfl,
                    if_neg hji_ne.symm, if_pos rfl, hB₁_d j₀, hB₁_up j₀ i₀ hji,
                    zero_mul, sub_zero, ← pow_add,
                    show d j₀ + (d i₀ - s) = d j₀ + d i₀ - s by omega]
                · simp only [Equiv.swap_apply_of_ne_of_ne hij hii, if_neg hij, if_neg hii, hB₁_d]
            have hB₂_up : ∀ i j : Fin r, i < j → B₂ i j = 0 := fun i j hij => by
              rw [hB₂_entry]; dsimp only
              by_cases h1 : i = j₀
              · rw [h1] at hij ⊢
                simp only [Equiv.swap_apply_left, if_neg hij.ne']
                by_cases h2 : j = i₀
                · rw [h2]
                  rw [if_pos rfl]
                  have h10 : B₁ i₀ j₀ = Polynomial.X ^ s * h := by simp [B₁, hfh]
                  rw [h10, hB₁_d i₀]; dsimp [wX]
                  rw [show Polynomial.X ^ s * h * Polynomial.X ^ (d i₀ - s) =
                    (Polynomial.X ^ s * Polynomial.X ^ (d i₀ - s)) * h by ring,
                    ← pow_add, Nat.add_sub_cancel' hs_lt.le, sub_self]
                · rw [if_neg h2]
                  rcases lt_trichotomy j i₀ with hlt | heq | hgt
                  · refine hB₁_prev i₀ j hlt ?_
                    dsimp [rk]; have : j₀.1 < j.1 := hij; have := j.2; omega
                  · exact absurd heq h2
                  · exact hB₁_up i₀ j hgt
              · by_cases h2 : i = i₀
                · rw [h2] at hij ⊢
                  have hjj : j ≠ j₀ := (hji.trans hij).ne'
                  have hji' : j ≠ i₀ := hij.ne'
                  simp only [Equiv.swap_apply_right, if_neg hjj, if_neg hji']
                  exact hB₁_up j₀ j (hji.trans hij)
                · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2]
                  by_cases hbj : j = j₀
                  · rw [hbj] at hij ⊢
                    rw [if_pos rfl, hB₁_up i j₀ hij, hB₁_up i i₀ (hij.trans hji),
                      zero_mul, zero_mul, add_zero]
                  · by_cases hbi : j = i₀
                    · rw [hbi] at hij ⊢
                      rw [if_neg hji_ne.symm, if_pos rfl, hB₁_up i i₀ hij, zero_mul, sub_zero]
                      rcases lt_trichotomy i j₀ with hlt | heq | hgt
                      · rw [hB₁_up i j₀ hlt, zero_mul]
                      · exact absurd heq h1
                      · rw [hB₁_prev i j₀ hgt (by
                          dsimp [rk]
                          have : i.1 + 1 ≤ i₀.1 := hij
                          have : r - 1 - j₀.1 < r := by omega
                          nlinarith), zero_mul]
                    · rw [if_neg hbj, if_neg hbi, hB₁_up i j hij]
            -- Strictly smaller sum of squares `∑ (d₂ l)^2 < ∑ (d l)^2 ≤ S`!
            have hsum_lt : ∑ l : Fin r, d₂ l * d₂ l < ∑ l : Fin r, d l * d l := by
              have hsplit : ∀ f : Fin r → ℕ,
                  ∑ l : Fin r, f l = f j₀ + f i₀ +
                    ∑ l ∈ (Finset.univ.erase j₀).erase i₀, f l := fun f => by
                have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)).symm
                have h2 := (Finset.add_sum_erase (Finset.univ.erase j₀) f
                  (Finset.mem_erase.mpr ⟨hji_ne.symm, Finset.mem_univ i₀⟩)).symm
                rw [h1, h2, add_assoc]
              rw [hsplit (fun l => d₂ l * d₂ l), hsplit (fun l => d l * d l)]
              have hrest : ∑ l ∈ (Finset.univ.erase j₀).erase i₀, d₂ l * d₂ l =
                  ∑ l ∈ (Finset.univ.erase j₀).erase i₀, d l * d l :=
                Finset.sum_congr rfl fun l hl => by
                  have hli : l ≠ i₀ := (Finset.mem_erase.mp hl).1
                  have hlj : l ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
                  simp [d₂, hlj, hli]
              rw [hrest]
              simp only [d₂, ↓reduceIte, if_neg hji_ne.symm]
              have hpair : s * s + (d j₀ + d i₀ - s) * (d j₀ + d i₀ - s) <
                  d j₀ * d j₀ + d i₀ * d i₀ := by
                zify [show s ≤ d j₀ + d i₀ by omega]
                nlinarith
              omega
            obtain ⟨e, P₃, Q₃, h₃⟩ :=
              ih (∑ l : Fin r, d₂ l * d₂ l) (lt_of_lt_of_le hsum_lt hS) d₂ B₂ le_rfl hB₂_d hB₂_up
            refine ⟨e, P₁ * P₂ * P₃, Q₃ * Q₂ * Q₁, ?_⟩
            have hcomb : (Q₃ * Q₂ * Q₁).val.map (invPolyToLaur k) * B.map (polyToLaur k) *
                (P₁ * P₂ * P₃).val.map (polyToLaur k) =
                Q₃.val.map (invPolyToLaur k) *
                  (Q₂.val.map (invPolyToLaur k) *
                    (Q₁.val.map (invPolyToLaur k) * B.map (polyToLaur k) *
                      P₁.val.map (polyToLaur k)) * P₂.val.map (polyToLaur k)) *
                  P₃.val.map (polyToLaur k) := by
              simp only [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
            rw [hcomb, hB₁_eq, hB₂_laur, h₃]
        · push Not at hex
          exact ihK B hBd hBup fun i j h1 h2 => by
            by_cases heq : rk i j + (K + 1) = r * r
            · exact hex (i, j) h1 heq
            · exact hzero i j h1 (by omega)
    exact hclear (r * r) A hdiag hup fun _ _ _ h => by omega

/-- Complete Birkhoff–Grothendieck Theorem over `ℙ¹_k`: every `E ∈ GL_r(k[t, t⁻¹])` splits as
`Q(t⁻¹) · E(t) · P(t) = diag(t^{-a_0}, …, t^{-a_{r-1}})` for `P, Q ∈ GL_r(k[t])` and
`a : Fin r → ℤ`. -/
lemma birkhoff_grothendieck {k : Type} [Field k] {r : ℕ}
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ) :
    ∃ (a : Fin r → ℤ) (P Q : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ),
      Q.val.map (invPolyToLaur k) * E.val * P.val.map (polyToLaur k) =
        Matrix.diagonal (fun i => LaurentPolynomial.T (-a i)) := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨Fin.elim0, 1, 1, Matrix.ext fun i => Fin.elim0 i⟩
  -- Pick `N : ℕ` so large that `T N * E i j` is in `im(polyToLaur k)` for all `i, j`
  -- AND `d_det + r * N ≥ 0`!
  obtain ⟨cd, dd, hcd, hdetE⟩ := laur_eq_C_mul_T_of_mul_eq_one
    (show E.val.det * (E⁻¹).val.det = 1 by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one])
  choose sN sP hsNP using fun p : Fin r × Fin r => exists_poly_shift_laur (E.val p.1 p.2)
  let N : ℕ := Finset.univ.sup sN + (-dd).toNat
  have hshift : ∀ i j : Fin r, ∃ p : Polynomial k,
      polyToLaur k p = LaurentPolynomial.T (N : ℤ) * E.val i j := fun i j => by
    have hle : sN (i, j) ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_univ (i, j))) (Nat.le_add_right _ _)
    refine ⟨Polynomial.X ^ (N - sN (i, j)) * sP (i, j), ?_⟩
    have hT : (LaurentPolynomial.T ((N - sN (i, j) : ℕ) : ℤ) : LaurentPolynomial k) *
        LaurentPolynomial.T ((sN (i, j) : ℕ) : ℤ) = LaurentPolynomial.T (N : ℤ) := by
      rw [← LaurentPolynomial.T_add]; exact congrArg (LaurentPolynomial.T (R := k)) (by omega)
    rw [map_mul, polyToLaur_X_pow, hsNP (i, j), ← mul_assoc, hT]
  choose aEnt haEnt using hshift
  let A : Matrix (Fin r) (Fin r) (Polynomial k) := Matrix.of aEnt
  have hA_map : A.map (polyToLaur k) =
      (LaurentPolynomial.T (N : ℤ) : LaurentPolynomial k) • E.val :=
    Matrix.ext fun i j => haEnt i j
  have hD_nonneg : 0 ≤ dd + (r : ℤ) * (N : ℤ) := by
    have : 1 ≤ r := by omega
    have : (-dd) ≤ (N : ℤ) := by dsimp [N]; omega
    nlinarith
  have hdetA : A.det = Polynomial.C cd * Polynomial.X ^ (dd + (r : ℤ) * (N : ℤ)).toNat := by
    apply polyToLaur_injective k
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA_map, Matrix.det_smul, Fintype.card_fin,
      hdetE, map_mul, polyToLaur_C, polyToLaur_X_pow, Int.toNat_of_nonneg hD_nonneg,
      show LaurentPolynomial.T (N : ℤ) ^ r = LaurentPolynomial.T ((r : ℤ) * (N : ℤ)) by
        rw [← polyToLaur_X_pow, ← map_pow, ← pow_mul, polyToLaur_X_pow]; push_cast; ring_nf,
      show LaurentPolynomial.T ((r : ℤ) * (N : ℤ)) *
          (LaurentPolynomial.C cd * LaurentPolynomial.T dd) =
        LaurentPolynomial.C cd * (LaurentPolynomial.T dd * LaurentPolynomial.T ((r : ℤ) * (N : ℤ)))
        by ring,
      ← LaurentPolynomial.T_add]
  obtain ⟨d, P₀, hd0, hup0⟩ := poly_matrix_lower_tri r A cd _ hcd hdetA
  obtain ⟨e, P₁, Q, hbg⟩ := lower_tri_birkhoff _ d (A * P₀.val) le_rfl hd0 hup0
  refine ⟨fun i => (N : ℤ) - (e i : ℤ), P₀ * P₁, Q, ?_⟩
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hA_map, Algebra.mul_smul_comm, smul_mul_assoc] at hbg
  have hmul := congrArg ((LaurentPolynomial.T (-(N : ℤ)) : LaurentPolynomial k) • ·) hbg
  rw [smul_mul_assoc, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_smul] at hmul
  rw [Units.val_mul, Matrix.map_mul, ← Matrix.mul_assoc, hmul]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · rw [← LaurentPolynomial.T_add]; exact congrArg (LaurentPolynomial.T (R := k)) (by omega)
  · rw [mul_zero]

end BirkhoffGrothendieck

section NewtonPuiseux

open Classical

/-- `L[[T]]` over any field `L` is a valuation ring (a complete discrete valuation ring). -/
lemma powerSeries_valuationRing (L : Type) [Field L] : ValuationRing (PowerSeries L) := by
  have hfactor : ∀ f : PowerSeries L, f ≠ 0 →
      ∃ u : (PowerSeries L)ˣ, f = PowerSeries.X ^ f.order.toNat * u.val := by
    intro f hf
    let o := f.order.toNat
    have ho : f.order = (o : ENat) := by
      rcases ENat.ne_top_iff_exists.mp (PowerSeries.order_finite_iff_ne_zero.mpr hf).ne with ⟨k,
        hk⟩
      exact hk.symm.trans (congrArg (fun m : ℕ => (m : ENat))
        (by dsimp [o]; rw [← hk]; rfl)).symm
    let g : PowerSeries L := PowerSeries.mk fun m => PowerSeries.coeff (m + o) f
    have hfg : f = PowerSeries.X ^ o * g := by
      ext n; rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · simp [g, Nat.sub_add_cancel h]
      · exact PowerSeries.coeff_of_lt_order n (by rw [ho]; exact_mod_cast (show n < o by omega))
    have hgu : IsUnit g := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [g, PowerSeries.coeff_mk, zero_add]
      exact (PowerSeries.coeff_order hf : PowerSeries.coeff o f ≠ 0).isUnit
    exact ⟨hgu.unit, hfg⟩
  refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
  by_cases ha : a = 0
  · right; subst ha; exact dvd_zero b
  · by_cases hb : b = 0
    · left; subst hb; exact dvd_zero a
    · obtain ⟨ua, hua⟩ := hfactor a ha
      obtain ⟨ub, hub⟩ := hfactor b hb
      rcases le_total a.order.toNat b.order.toNat with h | h
      · left
        let oa := a.order.toNat
        let ob := b.order.toNat
        change a = PowerSeries.X ^ oa * ua.val at hua
        change b = PowerSeries.X ^ ob * ub.val at hub
        change oa ≤ ob at h
        refine ⟨(ua⁻¹).val * PowerSeries.X ^ (ob - oa) * ub.val, ?_⟩
        rw [hub, hua]
        have hp : (PowerSeries.X : PowerSeries L) ^ oa *
            PowerSeries.X ^ (ob - oa) = PowerSeries.X ^ ob := by
          rw [← pow_add, Nat.add_sub_of_le h]
        calc PowerSeries.X ^ ob * ub.val
            = PowerSeries.X ^ oa * (ua.val * (ua⁻¹).val) *
                PowerSeries.X ^ (ob - oa) * ub.val := by
              rw [Units.mul_inv, mul_one, hp]
          _ = PowerSeries.X ^ oa * ua.val *
              ((ua⁻¹).val * PowerSeries.X ^ (ob - oa) * ub.val) := by ring
      · right
        let oa := a.order.toNat
        let ob := b.order.toNat
        change a = PowerSeries.X ^ oa * ua.val at hua
        change b = PowerSeries.X ^ ob * ub.val at hub
        change ob ≤ oa at h
        refine ⟨(ub⁻¹).val * PowerSeries.X ^ (oa - ob) * ua.val, ?_⟩
        rw [hua, hub]
        have hp : (PowerSeries.X : PowerSeries L) ^ ob *
            PowerSeries.X ^ (oa - ob) = PowerSeries.X ^ oa := by
          rw [← pow_add, Nat.add_sub_of_le h]
        calc PowerSeries.X ^ oa * ua.val
            = PowerSeries.X ^ ob * (ub.val * (ub⁻¹).val) *
                PowerSeries.X ^ (oa - ob) * ua.val := by
              rw [Units.mul_inv, mul_one, hp]
          _ = PowerSeries.X ^ ob * ub.val *
              ((ub⁻¹).val * PowerSeries.X ^ (oa - ob) * ua.val) := by ring

/-- Ramification ring homomorphism `T ↦ T^q` on `L[[T]]` (for `q ≥ 1`). -/
noncomputable def psSubstXPow (L : Type) [CommRing L] (q : ℕ) (hq : 1 ≤ q) :
    PowerSeries L →+* PowerSeries L where
  toFun f := PowerSeries.mk fun n => if q ∣ n then PowerSeries.coeff (n / q) f else 0
  map_zero' := by ext n; simp
  map_one' := by
    ext n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · split_ifs with hd h0
      · exfalso; rcases hd with ⟨m, rfl⟩
        have hq0 : 0 < q := by omega
        rw [Nat.mul_div_cancel_left m hq0] at h0; exact hn (by simp [h0])
      · rfl
      · rfl
  map_add' f g := by ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hq0 : 0 < q := by omega
    by_cases hd : q ∣ n
    · rcases hd with ⟨m, rfl⟩
      rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m hq0]
      let sub := (Finset.antidiagonal (q * m)).filter fun p => q ∣ p.1 ∧ q ∣ p.2
      have hsub : ∑ p ∈ Finset.antidiagonal (q * m),
          (if q ∣ p.1 then PowerSeries.coeff (p.1 / q) f else 0) *
          (if q ∣ p.2 then PowerSeries.coeff (p.2 / q) g else 0) =
          ∑ p ∈ sub, PowerSeries.coeff (p.1 / q) f * PowerSeries.coeff (p.2 / q) g := by
        rw [← Finset.sum_subset (s₁ := sub) (Finset.filter_subset _ _) (fun p hpa hp => by
          by_cases h1 : q ∣ p.1
          · have h2 : ¬ q ∣ p.2 := fun h2 => hp (Finset.mem_filter.mpr ⟨hpa, h1, h2⟩)
            simp [h2]
          · simp [h1])]
        exact Finset.sum_congr rfl fun p hp => by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp; simp [h1, h2]
      rw [hsub]
      refine Finset.sum_nbij' (fun p : ℕ × ℕ => (q * p.1, q * p.2))
        (fun p : ℕ × ℕ => (p.1 / q, p.2 / q)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
          (by have := Finset.mem_antidiagonal.mp hp; dsimp; nlinarith),
          ⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩
      · intro p hp
        obtain ⟨ha, ⟨u, hu⟩, ⟨v, hv⟩⟩ := Finset.mem_filter.mp hp
        have hs : p.1 + p.2 = q * m := Finset.mem_antidiagonal.mp ha
        rw [hu, hv, Nat.mul_div_cancel_left u hq0, Nat.mul_div_cancel_left v hq0]
        exact Finset.mem_antidiagonal.mpr (by dsimp; nlinarith)
      · intro p _; ext <;> simp [Nat.mul_div_cancel_left _ hq0]
      · intro p hp
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
        exact Prod.ext (Nat.mul_div_cancel' h1) (Nat.mul_div_cancel' h2)
      · intro p _; simp [Nat.mul_div_cancel_left _ hq0]
    · rw [if_neg hd]; symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases h1 : q ∣ p.1
      · have h2 : ¬ q ∣ p.2 := fun h2 => hd (hsum ▸ dvd_add h1 h2)
        simp [h2]
      · simp [h1]

lemma psSubstXPow_coeff {L : Type} [CommRing L] {q : ℕ} (hq : 1 ≤ q) (f : PowerSeries L)
    (m : ℕ) :
    PowerSeries.coeff (q * m) (psSubstXPow L q hq f) = PowerSeries.coeff m f := by
  have hq0 : 0 < q := by omega
  simp [psSubstXPow, Nat.mul_div_cancel_left m hq0]

lemma psSubstXPow_coeff_of_not_dvd {L : Type} [CommRing L] {q : ℕ} (hq : 1 ≤ q)
    (f : PowerSeries L) {n : ℕ} (hnd : ¬ q ∣ n) :
    PowerSeries.coeff n (psSubstXPow L q hq f) = 0 := by
  simp [psSubstXPow, hnd]

lemma psSubstXPow_C {L : Type} [CommRing L] {q : ℕ} (hq : 1 ≤ q) (c : L) :
    psSubstXPow L q hq (PowerSeries.C c) = PowerSeries.C c := by
  have hq0 : 0 < q := by omega
  ext n; simp only [psSubstXPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · split_ifs with hd h0
    · exfalso; rcases hd with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hq0] at h0; exact hn (by simp [h0])
    · rfl
    · rfl

lemma psSubstXPow_X {L : Type} [CommRing L] {q : ℕ} (hq : 1 ≤ q) :
    psSubstXPow L q hq PowerSeries.X = PowerSeries.X ^ q := by
  have hq0 : 0 < q := by omega
  ext n
  simp only [psSubstXPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hnq : n = q
  · subst hnq; simp [Nat.div_self hq0]
  · split_ifs with hd h1
    · exfalso; rcases hd with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hq0] at h1; exact hnq (by simp [h1])
    · rfl
    · rfl

lemma psSubstXPow_constantCoeff {L : Type} [CommRing L] {q : ℕ} (hq : 1 ≤ q)
    (f : PowerSeries L) :
    PowerSeries.constantCoeff (psSubstXPow L q hq f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff (R := L)]
  simpa using psSubstXPow_coeff hq f 0

lemma psSubstXPow_comp {L : Type} [CommRing L] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : PowerSeries L) :
    psSubstXPow L a ha (psSubstXPow L b hb f) =
      psSubstXPow L (a * b) (Nat.mul_pos (by omega) (by omega)) f := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab0 : 0 < a * b := Nat.mul_pos ha0 hb0
  ext n
  simp only [psSubstXPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  by_cases ha_n : a ∣ n
  · rcases ha_n with ⟨m, rfl⟩
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m ha0]
    by_cases hb_m : b ∣ m
    · rcases hb_m with ⟨l, rfl⟩
      rw [if_pos ⟨l, rfl⟩, if_pos ⟨l, by ring⟩, Nat.mul_div_cancel_left l hb0,
        show a * (b * l) = (a * b) * l by ring, Nat.mul_div_cancel_left l hab0]
    · have hab : ¬ a * b ∣ a * m := fun ⟨l, hl⟩ =>
        hb_m ⟨l, mul_left_cancel₀ (by omega : a ≠ 0) (by linarith)⟩
      rw [if_neg hb_m, if_neg hab]
  · have hab : ¬ a * b ∣ n := fun ⟨l, hl⟩ => ha_n ⟨b * l, by linarith⟩
    rw [if_neg ha_n, if_neg hab]

/-- Exact division by `X ^ k` in `L[[T]]` when coefficients `< k` vanish. -/
lemma ps_exists_X_pow_mul {L : Type} [CommRing L] (f : PowerSeries L) (k : ℕ)
    (h0 : ∀ n < k, PowerSeries.coeff n f = 0) :
    ∃ g : PowerSeries L, f = PowerSeries.X ^ k * g ∧
      ∀ m : ℕ, PowerSeries.coeff m g = PowerSeries.coeff (m + k) f := by
  refine ⟨PowerSeries.mk (fun m => PowerSeries.coeff (m + k) f), ?_, fun m => by simp⟩
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [if_pos h, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · rw [if_neg h]; exact h0 n (by omega)

/-- Hensel's lemma for a simple root `0` in `L[[T]]`: if `G(0)(0) = 0` and `G'(0)(0) ≠ 0`, then
there exists `δ ∈ L[[T]]` with `δ(0) = 0` and `G.eval δ = 0`. -/
lemma ps_hensel_simple_root {L : Type} [Field L] (G : Polynomial (PowerSeries L))
    (h0 : PowerSeries.constantCoeff (G.coeff 0) = 0)
    (h1 : PowerSeries.constantCoeff (G.coeff 1) ≠ 0) :
    ∃ δ : PowerSeries L, PowerSeries.constantCoeff δ = 0 ∧ G.eval δ = 0 := by
  let c₁ : L := PowerSeries.constantCoeff (G.coeff 1)
  -- For any `a, b : PowerSeries L` with `a(0) = 0` and `a ≡ b (mod X^n)` (`n ≥ 1`):
  -- `G.eval (a + C u * X^n) ≡ G.eval a + C (c₁ * u) * X^n (mod X^{n+1})`!
  have hmod_pow : ∀ (k n : ℕ) (a : PowerSeries L) (u : L),
      1 ≤ n → PowerSeries.constantCoeff a = 0 → 2 ≤ k →
      PowerSeries.coeff n ((a + PowerSeries.C u * PowerSeries.X ^ n) ^ k) =
        PowerSeries.coeff n (a ^ k) := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ hk; omega
    | succ k ih =>
      intro n a u hn ha0 hk
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
      have hs : i + j = n := Finset.mem_antidiagonal.mp hij
      have hterm2 : PowerSeries.coeff j (a + PowerSeries.C u * PowerSeries.X ^ n) =
          if j = n then PowerSeries.coeff n a + u else PowerSeries.coeff j a := by
        rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hjn : j = n
        · rw [hjn, if_pos rfl, if_pos rfl, mul_one]
        · rw [if_neg hjn, if_neg hjn, mul_zero, add_zero]
      by_cases hjn : j = n
      · have hi0 : i = 0 := by omega
        rw [hi0, hjn]
        have haz : PowerSeries.constantCoeff
            ((a + PowerSeries.C u * PowerSeries.X ^ n) ^ k) = 0 := by
          rw [map_pow, map_add, ha0, map_mul, map_pow, PowerSeries.constantCoeff_X,
            zero_pow (by omega), mul_zero, add_zero, zero_pow (by omega)]
        have haz2 : PowerSeries.constantCoeff (a ^ k) = 0 := by
          rw [map_pow, ha0, zero_pow (by omega)]
        rw [PowerSeries.coeff_zero_eq_constantCoeff, haz, haz2, zero_mul, zero_mul]
      · rw [hterm2, if_neg hjn]
        by_cases hj0 : j = 0
        · subst hj0; simp [ha0]
        · -- `i < n`: `(a + C u * X^n)^k` and `a^k` agree at all degrees `< n`!
          have hlt : ∀ (m l : ℕ), l < n →
              PowerSeries.coeff l ((a + PowerSeries.C u * PowerSeries.X ^ n) ^ m) =
                PowerSeries.coeff l (a ^ m) := by
            intro m; induction m with
            | zero => intro l _; simp
            | succ m ihm =>
              intro l hl
              rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
              have hpqs := Finset.mem_antidiagonal.mp hpq
              rw [ihm p (by omega), map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                if_neg (by omega : q ≠ n), mul_zero, add_zero]
          rw [hlt k i (by omega)]
  have hlt_eval : ∀ (n l : ℕ) (a : PowerSeries L) (u : L), l < n →
      PowerSeries.coeff l (G.eval (a + PowerSeries.C u * PowerSeries.X ^ n)) =
        PowerSeries.coeff l (G.eval a) := by
    intro n l a u hl
    have hlt_pow : ∀ (m s : ℕ), s < n →
        PowerSeries.coeff s ((a + PowerSeries.C u * PowerSeries.X ^ n) ^ m) =
          PowerSeries.coeff s (a ^ m) := by
      intro m; induction m with
      | zero => intro s _; simp
      | succ m ihm =>
        intro s hs
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
        have hpqs := Finset.mem_antidiagonal.mp hpq
        rw [ihm p (by omega), map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          if_neg (by omega : q ≠ n), mul_zero, add_zero]
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
    have hpqs := Finset.mem_antidiagonal.mp hpq
    rw [hlt_pow k q (by omega)]
  have heq_eval : ∀ (n : ℕ) (a : PowerSeries L) (u : L),
      1 ≤ n → PowerSeries.constantCoeff a = 0 →
      PowerSeries.coeff n (G.eval (a + PowerSeries.C u * PowerSeries.X ^ n)) =
        PowerSeries.coeff n (G.eval a) + c₁ * u := by
    intro n a u hn ha0
    let D := G.natDegree + 2
    have hsum : ∀ x : PowerSeries L,
        G.eval x = ∑ k ∈ Finset.range D, G.coeff k * x ^ k := fun x =>
      Polynomial.eval_eq_sum_range' (show G.natDegree < D by dsimp [D]; omega) x
    rw [hsum, hsum, map_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range D,
        PowerSeries.coeff n (G.coeff k * (a + PowerSeries.C u * PowerSeries.X ^ n) ^ k) =
          PowerSeries.coeff n (G.coeff k * a ^ k) + if k = 1 then c₁ * u else 0 := by
      intro k _
      rcases k with _ | _ | k
      · simp
      · change PowerSeries.coeff n (G.coeff 1 * (a + PowerSeries.C u * PowerSeries.X ^ n) ^ 1) =
          PowerSeries.coeff n (G.coeff 1 * a ^ 1) + if (1 : ℕ) = 1 then c₁ * u else 0
        rw [if_pos rfl, pow_one, pow_one, mul_add, map_add]
        refine congrArg (PowerSeries.coeff n (G.coeff 1 * a) + ·) ?_
        rw [← mul_assoc, PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)
          (fun ⟨p, q⟩ hpq hne => by
            have hs := Finset.mem_antidiagonal.mp hpq
            have hqn : q ≠ n := fun h => hne (Prod.ext (by dsimp at hs ⊢; omega) h)
            rw [PowerSeries.coeff_X_pow, if_neg hqn, mul_zero])
          (fun h => absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h)]
        simp [c₁]
      · simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, add_zero]
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
        have hs := Finset.mem_antidiagonal.mp hpq
        by_cases hqn : q = n
        · rw [hqn, hmod_pow (k + 2) n a u hn ha0 (by omega)]
        · have hlt_p : ∀ (m s : ℕ), s < n →
              PowerSeries.coeff s ((a + PowerSeries.C u * PowerSeries.X ^ n) ^ m) =
                PowerSeries.coeff s (a ^ m) := by
            intro m; induction m with
            | zero => intro s _; simp
            | succ m ihm =>
              intro s hs
              rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
              have hijs := Finset.mem_antidiagonal.mp hij
              rw [ihm i (by omega), map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
                if_neg (by omega : j ≠ n), mul_zero, add_zero]
          rw [hlt_p (k + 2) q (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 1 (fun k _ hk => if_neg hk)
      (fun h => absurd (Finset.mem_range.mpr (by dsimp [D]; omega)) h), if_pos rfl]
  -- Build coherent sequence `seq : ℕ → PowerSeries L` by recursion:
  let step : ℕ → PowerSeries L → PowerSeries L := fun n a =>
    a + PowerSeries.C (-c₁⁻¹ * PowerSeries.coeff (n + 1) (G.eval a)) * PowerSeries.X ^ (n + 1)
  let seq : ℕ → PowerSeries L := fun n => Nat.rec 0 step n
  have hseq_prop : ∀ n : ℕ, PowerSeries.constantCoeff (seq n) = 0 ∧
      (∀ l ≤ n, PowerSeries.coeff l (G.eval (seq n)) = 0) := by
    intro n; induction n with
    | zero =>
      refine ⟨by simp [seq], fun l hl => ?_⟩
      have hl0 : l = 0 := by omega
      rw [hl0, PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.constantCoeff (G.eval 0) = 0
      rw [← Polynomial.coeff_zero_eq_eval_zero]; exact h0
    | succ n ih =>
      obtain ⟨hc0, hvan⟩ := ih
      change PowerSeries.constantCoeff (step n (seq n)) = 0 ∧
        ∀ l ≤ n + 1, PowerSeries.coeff l (G.eval (step n (seq n))) = 0
      refine ⟨by simp [step, hc0], fun l hl => ?_⟩
      by_cases hln : l = n + 1
      · subst hln
        rw [heq_eval (n + 1) (seq n) _ (by omega) hc0]
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ h1, neg_one_mul, add_neg_cancel]
      · rw [hlt_eval (n + 1) l (seq n) _ (by omega)]
        exact hvan l (by omega)
  have hseq_stab : ∀ n m : ℕ, n ≤ m →
      PowerSeries.coeff n (seq m) = PowerSeries.coeff n (seq n) := by
    intro n m hnm; induction m with
    | zero =>
      have h0n : n = 0 := by omega
      rw [h0n]
    | succ m ihm =>
      by_cases heq : n = m + 1
      · subst heq; rfl
      · change PowerSeries.coeff n (step m (seq m)) = _
        simp only [step, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          if_neg (by omega : n ≠ m + 1), mul_zero, add_zero]
        exact ihm (by omega)
  let δ : PowerSeries L := PowerSeries.mk fun n => PowerSeries.coeff n (seq n)
  have hδ_agree : ∀ (m l : ℕ), l ≤ m → PowerSeries.coeff l δ = PowerSeries.coeff l (seq m) :=
    fun m l hlm => by simp [δ, hseq_stab l m hlm]
  have hpow_agree : ∀ (k m l : ℕ), l ≤ m →
      PowerSeries.coeff l (δ ^ k) = PowerSeries.coeff l (seq m ^ k) := by
    intro k; induction k with
    | zero => intro _ _ _; simp
    | succ k ihk =>
      intro m l hlm
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
      have hs := Finset.mem_antidiagonal.mp hpq
      rw [ihk m p (by omega), hδ_agree m q (by omega)]
  refine ⟨δ, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff (R := L), hδ_agree 0 0 le_rfl,
      PowerSeries.coeff_zero_eq_constantCoeff]
    exact (hseq_prop 0).1
  · ext n
    rw [map_zero, Polynomial.eval_eq_sum_range, map_sum]
    have hsn := (hseq_prop n).2 n le_rfl
    rw [Polynomial.eval_eq_sum_range, map_sum] at hsn
    rw [← hsn]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
    have hs := Finset.mem_antidiagonal.mp hpq
    rw [hpow_agree k n q (by omega)]

/-- Complete Newton–Puiseux theorem for integral power-series roots: over an algebraically closed
field `L` of characteristic zero, every `G ∈ L[[T]][Z]` whose reduction `G mod T ∈ L[Z]` has
positive degree admits a root `ξ ∈ L[[T]]` after substituting `T ↦ T^q` for some `q ≥ 1`. -/
lemma exists_puiseux_root {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    (G : Polynomial (PowerSeries L))
    (hdeg : 0 < (G.map (PowerSeries.constantCoeff (R := L))).natDegree) :
    ∃ (q : ℕ) (hq : 1 ≤ q) (ξ : PowerSeries L),
      Polynomial.eval₂ (psSubstXPow L q hq) ξ G = 0 := by
  -- Strong induction on the root multiplicity `m ≥ 1` of a root `c₀` of `G mod T`!
  suffices hind : ∀ (M : ℕ) (F : Polynomial (PowerSeries L)) (c₀ : L),
      let f₀ := F.map (PowerSeries.constantCoeff (R := L))
      f₀ ≠ 0 → f₀.eval c₀ = 0 → f₀.rootMultiplicity c₀ ≤ M →
      ∃ (q : ℕ) (hq : 1 ≤ q) (ξ : PowerSeries L),
        Polynomial.eval₂ (psSubstXPow L q hq) ξ F = 0 by
    let g₀ := G.map (PowerSeries.constantCoeff (R := L))
    have hg₀_ne : g₀ ≠ 0 := fun h => by dsimp [g₀] at h; rw [h] at hdeg; simp at hdeg
    obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_root g₀
      (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg).ne'
    exact hind (g₀.rootMultiplicity c₀) G c₀ hg₀_ne hc₀ le_rfl
  intro M; induction M using Nat.strong_induction_on with
  | h M ih =>
    intro F c₀ f₀ hf₀_ne hc₀ hM
    let m : ℕ := f₀.rootMultiplicity c₀
    have hm_pos : 1 ≤ m :=
      Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hf₀_ne).mpr hc₀)
    -- Step 1: translate `F₁(Z) := F(Z + C c₀)` so `f₁ := F₁ mod T` has root `0` of multiplicity
    -- `m`:
    let F₁ : Polynomial (PowerSeries L) := F.comp (Polynomial.X + Polynomial.C (PowerSeries.C c₀))
    have hmap_comp : ∀ (H : Polynomial (PowerSeries L)) (δ : PowerSeries L),
        (H.comp (Polynomial.X + Polynomial.C δ)).map (PowerSeries.constantCoeff (R := L)) =
          (H.map (PowerSeries.constantCoeff (R := L))).comp
            (Polynomial.X + Polynomial.C (PowerSeries.constantCoeff δ)) := fun H δ => by
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have heval₂_shift : ∀ (H : Polynomial (PowerSeries L)) (δ : PowerSeries L)
        (q : ℕ) (hq : 1 ≤ q) (w : PowerSeries L),
        Polynomial.eval₂ (psSubstXPow L q hq) w (H.comp (Polynomial.X + Polynomial.C δ)) =
          Polynomial.eval₂ (psSubstXPow L q hq) (w + psSubstXPow L q hq δ) H := by
      intro H δ q hq w
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    let f₁ : Polynomial L := F₁.map (PowerSeries.constantCoeff (R := L))
    have hf₁_eq : f₁ = f₀.comp (Polynomial.X + Polynomial.C c₀) := by
      dsimp [f₁, F₁]; rw [hmap_comp, PowerSeries.constantCoeff_C]
    have hf₁_coeff_lt : ∀ j < m, f₁.coeff j = 0 := by
      intro j hj
      have hdvd : (Polynomial.X - Polynomial.C c₀) ^ m ∣ f₀ :=
        Polynomial.pow_rootMultiplicity_dvd f₀ c₀
      rcases hdvd with ⟨Q, hQ⟩
      have hf₁Q : f₁ = Polynomial.X ^ m * Q.comp (Polynomial.X + Polynomial.C c₀) := by
        rw [hf₁_eq, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      rw [hf₁Q, Polynomial.coeff_X_pow_mul']
      exact if_neg (by omega)
    have hf₁_coeff_m : f₁.coeff m ≠ 0 := by
      intro h0
      have hdvd : (Polynomial.X - Polynomial.C c₀) ^ m ∣ f₀ :=
        Polynomial.pow_rootMultiplicity_dvd f₀ c₀
      rcases hdvd with ⟨Q, hQ⟩
      have hf₁Q : f₁ = Polynomial.X ^ m * Q.comp (Polynomial.X + Polynomial.C c₀) := by
        rw [hf₁_eq, hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      rw [hf₁Q, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] at h0
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h0
      have hdvd1 : (Polynomial.X - Polynomial.C c₀) ^ (m + 1) ∣ f₀ := by
        obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        exact ⟨Q₁, by rw [hQ, hQ₁, pow_succ]; ring⟩
      exact (Polynomial.pow_rootMultiplicity_not_dvd hf₀_ne c₀) hdvd1
    by_cases hm1 : m = 1
    · -- Simple root: direct Hensel!
      have hc0_z : PowerSeries.constantCoeff (F₁.coeff 0) = 0 := by
        simpa [f₁] using hf₁_coeff_lt 0 (by omega)
      have hc1_nz : PowerSeries.constantCoeff (F₁.coeff 1) ≠ 0 := by
        simpa [f₁, hm1] using hf₁_coeff_m
      obtain ⟨δ, _, hδ⟩ := ps_hensel_simple_root F₁ hc0_z hc1_nz
      have hid : psSubstXPow L 1 le_rfl = RingHom.id (PowerSeries L) := by
        ext g n; simp [psSubstXPow]
      refine ⟨1, le_rfl, δ + PowerSeries.C c₀, ?_⟩
      have := heval₂_shift F (PowerSeries.C c₀) 1 le_rfl δ
      rw [psSubstXPow_C] at this
      rw [← this, hid, Polynomial.eval₂_id]; exact hδ
    · -- `m ≥ 2`: Tschirnhausen shift using Hensel on `(m - 1)`-th derivative of `F₁`!
      have hm2 : 2 ≤ m := by omega
      let D₁ : Polynomial (PowerSeries L) := Polynomial.derivative^[m - 1] F₁
      have hiter_coeff : ∀ (k : ℕ) (H : Polynomial (PowerSeries L)) (j : ℕ),
          (Polynomial.derivative^[k] H).coeff j =
            ((Nat.descFactorial (j + k) k : ℕ) : PowerSeries L) * H.coeff (j + k) := by
        intro k; induction k with
        | zero => intro H j; simp
        | succ k ihk =>
          intro H j
          rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ihk,
            show j + 1 + k = j + (k + 1) by omega,
            show ((j + (k + 1)).descFactorial k : PowerSeries L) * H.coeff (j + (k + 1)) *
                ((j : PowerSeries L) + 1) =
              ((((j + (k + 1)).descFactorial k * (j + 1) : ℕ) : PowerSeries L)) *
                H.coeff (j + (k + 1)) by push_cast; ring]
          congr 2
          rw [Nat.descFactorial_succ,
            show j + (k + 1) - k = j + 1 by omega, mul_comm]
      have hD0 : PowerSeries.constantCoeff (D₁.coeff 0) = 0 := by
        dsimp [D₁]; rw [hiter_coeff, zero_add, map_mul]
        have : PowerSeries.constantCoeff (F₁.coeff (m - 1)) = 0 := by
          simpa [f₁] using hf₁_coeff_lt (m - 1) (by omega)
        rw [this, mul_zero]
      have hD1 : PowerSeries.constantCoeff (D₁.coeff 1) ≠ 0 := by
        dsimp [D₁]; rw [hiter_coeff, show 1 + (m - 1) = m by omega, map_mul, map_natCast]
        refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) (by simpa [f₁] using hf₁_coeff_m)
        exact Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega))
      obtain ⟨δ, hδ0, hδ_eval⟩ := ps_hensel_simple_root D₁ hD0 hD1
      let F₂ : Polynomial (PowerSeries L) := F₁.comp (Polynomial.X + Polynomial.C δ)
      have hf₂_eq : F₂.map (PowerSeries.constantCoeff (R := L)) = f₁ := by
        dsimp [F₂]; rw [hmap_comp, hδ0, map_zero, add_zero, Polynomial.comp_X]
      -- `F₂.coeff (m - 1) = 0` because `derivative^[m - 1] F₂` has `coeff 0 = D₁.eval δ = 0`!
      have hiter_shift : ∀ (k : ℕ) (H : Polynomial (PowerSeries L)),
          Polynomial.derivative^[k] (H.comp (Polynomial.X + Polynomial.C δ)) =
            (Polynomial.derivative^[k] H).comp (Polynomial.X + Polynomial.C δ) := by
        intro k; induction k with
        | zero => intro H; rfl
        | succ k ihk =>
          intro H
          rw [Function.iterate_succ_apply', ihk, Polynomial.derivative_comp,
            Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
            add_zero, one_mul, ← Function.iterate_succ_apply' Polynomial.derivative k H]
      have hF₂_m1 : F₂.coeff (m - 1) = 0 := by
        have hc := congrArg (fun P : Polynomial (PowerSeries L) => P.coeff 0)
          (hiter_shift (m - 1) F₁)
        rw [hiter_coeff, zero_add, Nat.descFactorial_self, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          zero_add] at hc
        have hzero : (((m - 1).factorial : ℕ) : PowerSeries L) * F₂.coeff (m - 1) = 0 :=
          hc.trans hδ_eval
        have hfac_ne : ((m - 1).factorial : L) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hunit : IsUnit (((m - 1).factorial : ℕ) : PowerSeries L) := by
          rw [PowerSeries.isUnit_iff_constantCoeff, map_natCast]
          exact hfac_ne.isUnit
        rcases hunit with ⟨u, hu⟩
        rw [← hu] at hzero
        simpa using congrArg ((u⁻¹).val * ·) hzero
      -- Check if all `j < m` have `F₂.coeff j = 0`:
      let S := (Finset.range m).filter fun j => F₂.coeff j ≠ 0
      by_cases hSne : S.Nonempty
      · -- Newton polygon edge! Every `j ∈ S` has `ord(j) ≥ 1`:
        let ord : ℕ → ℕ := fun j => (F₂.coeff j).order.toNat
        have hord_pos : ∀ j ∈ S, 1 ≤ ord j := by
          intro j hj
          obtain ⟨hjm, hnz⟩ := Finset.mem_filter.mp hj
          have hc0j : PowerSeries.constantCoeff (F₂.coeff j) = 0 := by
            have := hf₁_coeff_lt j (Finset.mem_range.mp hjm)
            rwa [← hf₂_eq, Polynomial.coeff_map] at this
          by_contra hle
          have h0 : ord j = 0 := by omega
          have hfin : (F₂.coeff j).order ≠ ⊤ :=
            (PowerSeries.order_finite_iff_ne_zero.mpr hnz).ne
          have ho0 : (F₂.coeff j).order = 0 := by
            rcases ENat.ne_top_iff_exists.mp hfin with ⟨k, hk⟩
            have hk0 : k = 0 := by dsimp [ord] at h0; rw [← hk] at h0; exact h0
            rw [← hk, hk0]; rfl
          have hcj0 : PowerSeries.constantCoeff (F₂.coeff j) ≠ 0 := by
            simpa [ho0] using (PowerSeries.coeff_order hnz)
          exact hcj0 hc0j
        -- Pick `j₀ ∈ S` minimizing `(ord j : ℚ) / (m - j)`:
        let slope : ℕ → ℚ := fun j => (ord j : ℚ) / ((m - j : ℕ) : ℚ)
        have hmin_mem := Finset.min'_mem (S.image slope) (hSne.image slope)
        obtain ⟨j₀, hj₀S, hslope_j₀⟩ := Finset.mem_image.mp hmin_mem
        have hj₀_lt : j₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₀S).1
        have hj₀_nz : F₂.coeff j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
        let g : ℕ := Nat.gcd (ord j₀) (m - j₀)
        have hg_pos : 1 ≤ g := Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_right _ (by omega))
        let a : ℕ := ord j₀ / g
        let b : ℕ := (m - j₀) / g
        have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (hord_pos j₀ hj₀S)
          (Nat.gcd_dvd_left _ _)) (by omega)
        have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega)
          (Nat.gcd_dvd_right _ _)) (by omega)
        have hab_j₀ : b * ord j₀ = a * (m - j₀) := by
          have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left (ord j₀) (m - j₀))
          have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right (ord j₀) (m - j₀))
          change a * g = ord j₀ at h1; change b * g = m - j₀ at h2
          nlinarith
        have hab_le : ∀ j ∈ S, a * (m - j) ≤ b * ord j := by
          intro j hjS
          have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
          have hle_q : slope j₀ ≤ slope j :=
            hslope_j₀ ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem slope hjS)
          dsimp [slope] at hle_q
          have hm1_pos : (0 : ℚ) < ((m - j₀ : ℕ) : ℚ) := by exact_mod_cast (show 0 < m -
            j₀ by omega)
          have hm2_pos : (0 : ℚ) < ((m - j : ℕ) : ℚ) := by exact_mod_cast (show 0 < m - j by omega)
          rw [div_le_div_iff₀ hm1_pos hm2_pos] at hle_q
          have hnat : ord j₀ * (m - j) ≤ ord j * (m - j₀) := by exact_mod_cast hle_q
          have hbm := mul_le_mul_of_nonneg_left hnat (Nat.zero_le b)
          have : a * (m - j) * (m - j₀) ≤ b * ord j * (m - j₀) := by nlinarith
          exact Nat.le_of_mul_le_mul_right this (by omega)
        -- Every `j : ℕ` has `X ^ (a * m) ∣ psSubstXPow b (F₂.coeff j) * X ^ (a * j)`!
        have hcoeff_div : ∀ j : ℕ, ∃ h : PowerSeries L,
            psSubstXPow L b hb_pos (F₂.coeff j) * PowerSeries.X ^ (a * j) =
              PowerSeries.X ^ (a * m) * h ∧
            (∀ l : ℕ, PowerSeries.coeff l h =
              PowerSeries.coeff (l + a * m)
                (psSubstXPow L b hb_pos (F₂.coeff j) * PowerSeries.X ^ (a * j))) := by
          intro j
          apply ps_exists_X_pow_mul
          intro n hn
          rw [mul_comm, PowerSeries.coeff_X_pow_mul']
          split_ifs with hge
          · by_cases hjm : j < m
            · by_cases hfz : F₂.coeff j = 0
              · simp [hfz]
              · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hfz⟩
                have hineq := hab_le j hjS
                have hlt_bo : n - a * j < b * ord j := by
                  have : a * (m - j) = a * m - a * j := Nat.mul_sub_left_distrib a m j
                  omega
                by_cases hdvd : b ∣ n - a * j
                · rcases hdvd with ⟨l, hl⟩
                  rw [hl, psSubstXPow_coeff hb_pos]
                  have hl_lt : l < ord j := by nlinarith
                  exact PowerSeries.coeff_of_lt_order l
                    (by
                      have hfin := (PowerSeries.order_finite_iff_ne_zero.mpr hfz).ne
                      rcases ENat.ne_top_iff_exists.mp hfin with ⟨o, ho⟩
                      have hoo : ord j = o := by dsimp [ord]; rw [← ho]; rfl
                      rw [← ho, ← hoo]; exact_mod_cast hl_lt)
                · exact psSubstXPow_coeff_of_not_dvd hb_pos _ hdvd
            · exfalso; have : a * m ≤ a * j := Nat.mul_le_mul_left a (by omega); omega
          · rfl
        let F₃ : Polynomial (PowerSeries L) :=
          ∑ j ∈ Finset.range (F₂.natDegree + 1),
            Polynomial.monomial j (hcoeff_div j).choose
        have hF₃_coeff : ∀ j : ℕ, F₃.coeff j =
            if j ≤ F₂.natDegree then (hcoeff_div j).choose else 0 := by
          intro j; simp only [F₃, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
          by_cases hj : j ≤ F₂.natDegree
          · rw [if_pos hj, Finset.sum_eq_single j (fun l _ hl => if_neg hl)
              (fun h => absurd (Finset.mem_range.mpr (by omega)) h), if_pos rfl]
          · rw [if_neg hj]
            exact Finset.sum_eq_zero fun l hl => if_neg (by
              have := Finset.mem_range.mp hl; omega)
        let f₃ : Polynomial L := F₃.map (PowerSeries.constantCoeff (R := L))
        have hm_le_deg : m ≤ F₂.natDegree :=
          Polynomial.le_natDegree_of_ne_zero fun h0 =>
            hf₁_coeff_m (by rw [← hf₂_eq, Polynomial.coeff_map, h0, map_zero])
        have hf₃_m : f₃.coeff m = f₁.coeff m := by
          rw [Polynomial.coeff_map, hF₃_coeff, if_pos hm_le_deg,
            ← PowerSeries.coeff_zero_eq_constantCoeff (R := L), (hcoeff_div m).choose_spec.2 0,
            zero_add, mul_comm (psSubstXPow L b hb_pos _), PowerSeries.coeff_X_pow_mul',
            if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
            psSubstXPow_constantCoeff, ← hf₂_eq, Polynomial.coeff_map]
        have hf₃_gt : ∀ j > m, f₃.coeff j = 0 := by
          intro j hj
          rw [Polynomial.coeff_map, hF₃_coeff]
          split_ifs with hle
          · rw [← PowerSeries.coeff_zero_eq_constantCoeff (R := L), (hcoeff_div j).choose_spec.2 0,
              zero_add, mul_comm (psSubstXPow L b hb_pos _), PowerSeries.coeff_X_pow_mul',
              if_neg (show ¬ a * j ≤ a * m by nlinarith)]
          · exact map_zero _
        have hf₃_m1 : f₃.coeff (m - 1) = 0 := by
          rw [Polynomial.coeff_map, hF₃_coeff]
          split_ifs with hle
          · rw [← PowerSeries.coeff_zero_eq_constantCoeff (R := L),
              (hcoeff_div (m - 1)).choose_spec.2 0, hF₂_m1, map_zero, zero_mul, map_zero]
          · exact map_zero _
        have hf₃_j₀ : f₃.coeff j₀ ≠ 0 := by
          rw [Polynomial.coeff_map, hF₃_coeff, if_pos (by omega),
            ← PowerSeries.coeff_zero_eq_constantCoeff (R := L), (hcoeff_div j₀).choose_spec.2 0,
            zero_add, mul_comm (psSubstXPow L b hb_pos _), PowerSeries.coeff_X_pow_mul',
            if_pos (Nat.mul_le_mul_left a (by omega)),
            show a * m - a * j₀ = b * ord j₀ by
              rw [← Nat.mul_sub_left_distrib, hab_j₀],
            psSubstXPow_coeff hb_pos]
          exact PowerSeries.coeff_order hj₀_nz
        have hf₃_deg : f₃.natDegree = m :=
          Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hf₃_gt j hj)
            (hf₃_m.symm ▸ hf₁_coeff_m)
        have hf₃_ne : f₃ ≠ 0 := fun h => (hf₃_m.symm ▸ hf₁_coeff_m) (by simp [h])
        obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_root f₃
          (Polynomial.natDegree_pos_iff_degree_pos.mp (show 0 < f₃.natDegree by omega)).ne'
        -- Key: `f₃.rootMultiplicity c₁ < m`!
        have hmult_lt : f₃.rootMultiplicity c₁ < m := by
          by_contra hge
          have hle_m : f₃.rootMultiplicity c₁ ≤ m := by
            have hdvd := Polynomial.pow_rootMultiplicity_dvd f₃ c₁
            have := Polynomial.natDegree_le_of_dvd hdvd hf₃_ne
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hf₃_deg] at this
            exact this
          have heq_m : f₃.rootMultiplicity c₁ = m := by omega
          obtain ⟨Q, hQ⟩ := heq_m ▸ Polynomial.pow_rootMultiplicity_dvd f₃ c₁
          have hQne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hf₃_ne)
          have hQdeg : Q.natDegree = 0 := by
            have := congrArg Polynomial.natDegree hQ
            rw [hf₃_deg, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero c₁))
              hQne, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at this
            omega
          let u : L := Q.coeff 0
          have hQu : Q = Polynomial.C u := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
          rw [hQu] at hQ
          have hu : u ≠ 0 := fun h => hQne (hQu.trans (by simp [h]))
          have hbin : ((Polynomial.X - Polynomial.C c₁) ^ m).coeff (m - 1) =
              -(m : L) * c₁ := by
            have hstep : ∀ n : ℕ, 1 ≤ n →
                ((Polynomial.X - Polynomial.C c₁) ^ n).coeff (n - 1) = -(n : L) * c₁ := by
              intro n; induction n with
              | zero => intro h; omega
              | succ n ihn =>
                intro _
                rcases n with _ | n
                · simp
                · have hprev : ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).coeff n =
                      -((n + 1 : ℕ) : L) * c₁ := ihn (by omega)
                  have htop : ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).coeff (n + 1) = 1 := by
                    have hmon : ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).Monic :=
                      (Polynomial.monic_X_sub_C c₁).pow (n + 1)
                    have hdn :
                        ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).natDegree = n + 1 := by
                      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
                    have hlc :
                        ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).coeff
                          ((Polynomial.X - Polynomial.C c₁) ^ (n + 1)).natDegree = 1 :=
                      hmon.leadingCoeff
                    rwa [hdn] at hlc
                  rw [pow_succ, show n + 1 + 1 - 1 = n + 1 by omega,
                    mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
                    Polynomial.coeff_mul_C, hprev, htop]
                  push_cast; ring
            exact hstep m hm_pos
          have hcm1 := congrArg (fun P : Polynomial L => P.coeff (m - 1)) hQ
          rw [hf₃_m1, mul_comm, Polynomial.coeff_C_mul, hbin] at hcm1
          have hc₁0 : c₁ = 0 := by
            have hm_nz : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have : u * (m : L) * c₁ = 0 := by
              have hneg : -(u * ((m : L) * c₁)) = 0 := by
                simpa [mul_neg, neg_mul] using hcm1.symm
              simpa [mul_assoc] using neg_eq_zero.mp hneg
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hu hm_nz)
          subst hc₁0
          simp only [map_zero, sub_zero] at hQ
          have hcj₀ := congrArg (fun P : Polynomial L => P.coeff j₀) hQ
          rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (by omega : j₀ ≠ m), mul_zero] at hcj₀
          exact hf₃_j₀ hcj₀
        -- Apply strong inductive hypothesis to `F₃` at `c₁`!
        obtain ⟨q₁, hq₁, w, hw⟩ := ih (f₃.rootMultiplicity c₁) (by omega) F₃ c₁ hf₃_ne hc₁ le_rfl
        let q : ℕ := q₁ * b
        have hq : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
        let ξ₂ : PowerSeries L := PowerSeries.X ^ (q₁ * a) * w
        have hF₂_zero : Polynomial.eval₂ (psSubstXPow L q hq) ξ₂ F₂ = 0 := by
          have heq : Polynomial.eval₂ (psSubstXPow L q hq) ξ₂ F₂ =
              PowerSeries.X ^ (q₁ * (a * m)) * Polynomial.eval₂ (psSubstXPow L q₁ hq₁) w F₃ := by
            rw [Polynomial.eval₂_eq_sum_range,
              show Polynomial.eval₂ (psSubstXPow L q₁ hq₁) w F₃ =
                ∑ j ∈ Finset.range (F₂.natDegree + 1),
                  psSubstXPow L q₁ hq₁ (hcoeff_div j).choose * w ^ j by
                dsimp [F₃]; rw [Polynomial.eval₂_finsetSum]
                refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.eval₂_monomial],
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcd := congrArg (psSubstXPow L q₁ hq₁) (hcoeff_div j).choose_spec.1
            rw [map_mul, map_mul, map_pow, map_pow, psSubstXPow_X, psSubstXPow_comp,
              ← pow_mul, ← pow_mul] at hcd
            dsimp [ξ₂]; rw [mul_pow, ← pow_mul, show q₁ * a * j = q₁ * (a * j) by ring,
              ← mul_assoc, show psSubstXPow L (q₁ * b) _ (F₂.coeff j) =
                psSubstXPow L q hq (F₂.coeff j) from rfl, hcd, mul_assoc]
          rw [heq, hw, mul_zero]
        refine ⟨q, hq, ξ₂ + psSubstXPow L q hq δ + PowerSeries.C c₀, ?_⟩
        have hs2 := heval₂_shift F₁ δ q hq ξ₂
        have hs1 := heval₂_shift F (PowerSeries.C c₀) q hq (ξ₂ + psSubstXPow L q hq δ)
        rw [psSubstXPow_C] at hs1
        rw [← hs1, ← hs2]; exact hF₂_zero
      · -- All `j < m` have `F₂.coeff j = 0`, so `F₂.coeff 0 = 0`, i.e., `Z = 0` is a root of `F₂`!
        have hF₂_0 : F₂.coeff 0 = 0 := by
          by_contra hnz
          exact hSne ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz⟩⟩
        have hid : psSubstXPow L 1 le_rfl = RingHom.id (PowerSeries L) := by
          ext g n; simp [psSubstXPow]
        refine ⟨1, le_rfl, δ + PowerSeries.C c₀, ?_⟩
        have hs1 := heval₂_shift F (PowerSeries.C c₀) 1 le_rfl δ
        have hs2 := heval₂_shift F₁ δ 1 le_rfl 0
        rw [psSubstXPow_C] at hs1
        rw [zero_add, hid, RingHom.id_apply] at hs2
        rw [← hs1]; change Polynomial.eval₂ (psSubstXPow L 1 le_rfl) δ F₁ = 0
        rw [hid, ← hs2, Polynomial.eval₂_id, ← Polynomial.coeff_zero_eq_eval_zero]; exact hF₂_0

end NewtonPuiseux

section DerivationsAndExterior

open Classical

/-- Single-element extension of a `k`-derivation `E → L` to `E⟮α⟯ → L` over a characteristic-zero
field `E ⊆ L` for an element `α : L` algebraic over `E`. -/
lemma extend_derivation_simple {k K₀ L : Type} [Field k] [Field K₀] [Field L]
    [CharZero L] [Algebra k K₀] [Algebra K₀ L] [Algebra k L] [IsScalarTower k K₀ L]
    (E : IntermediateField K₀ L)
    (d : E → L) (hd_add : ∀ x y : E, d (x + y) = d x + d y)
    (hd_mul : ∀ x y : E, d (x * y) = (x : L) * d y + (y : L) * d x)
    (hd_k : ∀ c : k, d (algebraMap k E c) = 0)
    (α : L) (hα : IsIntegral E α) :
    ∃ d' : IntermediateField.adjoin E ({α} : Set L) → L,
      (∀ x y, d' (x + y) = d' x + d' y) ∧
      (∀ x y, d' (x * y) = (x : L) * d' y + (y : L) * d' x) ∧
      (∀ c : k, ∀ hc : algebraMap k L c ∈ IntermediateField.adjoin E ({α} : Set L),
        d' ⟨algebraMap k L c, hc⟩ = 0) ∧
      (∀ x : E, ∀ hx : (x : L) ∈ IntermediateField.adjoin E ({α} : Set L),
        d' ⟨(x : L), hx⟩ = d x) := by
  have hd_zero : d 0 = 0 := by have := hd_add 0 0; simpa using this
  have hd_one : d 1 = 0 := by have := hd_mul 1 1; simpa using this
  -- Coefficientwise action `coeffD Q = ∑ d(Q.coeff n) * α^n`:
  let coeffD : Polynomial E → L := fun Q =>
    ∑ n ∈ Q.support, d (Q.coeff n) * α ^ n
  have hcoeffD_range : ∀ (Q : Polynomial E) (N : ℕ), Q.natDegree < N →
      coeffD Q = ∑ n ∈ Finset.range N, d (Q.coeff n) * α ^ n := fun Q N hN => by
    dsimp [coeffD]
    refine Finset.sum_subset (fun n hn => Finset.mem_range.mpr
      (lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hn)) hN))
      fun n _ hn => by rw [Polynomial.notMem_support_iff.mp hn, hd_zero, zero_mul]
  have hcoeffD_zero : coeffD 0 = 0 := by simp [coeffD]
  have hcoeffD_add : ∀ P Q : Polynomial E, coeffD (P + Q) = coeffD P + coeffD Q := fun P Q => by
    let N := max P.natDegree Q.natDegree + 2
    have hP : P.natDegree < N := by dsimp [N]; omega
    have hQ : Q.natDegree < N := by dsimp [N]; omega
    have hPQ : (P + Q).natDegree < N :=
      lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by dsimp [N]; omega)
    rw [hcoeffD_range _ N hPQ, hcoeffD_range _ N hP, hcoeffD_range _ N hQ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_add, hd_add, add_mul]
  have hcoeffD_mon : ∀ (a : E) (n : ℕ), coeffD (Polynomial.monomial n a) = d a * α ^ n := by
    intro a n
    by_cases ha : a = 0
    · subst ha; simp [hcoeffD_zero, hd_zero]
    · dsimp [coeffD]; rw [Polynomial.support_monomial n ha, Finset.sum_singleton,
        Polynomial.coeff_monomial_same]
  have hcoeffD_mul : ∀ P Q : Polynomial E,
      coeffD (P * Q) = Polynomial.aeval α P * coeffD Q + Polynomial.aeval α Q * coeffD P := by
    intro P Q
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [add_mul, hcoeffD_add, ih₁, ih₂, map_add, hcoeffD_add]; ring
    | monomial m a =>
      induction Q using Polynomial.induction_on' with
      | add Q₁ Q₂ ihQ₁ ihQ₂ =>
        rw [mul_add, hcoeffD_add, ihQ₁, ihQ₂, map_add, hcoeffD_add]; ring
      | monomial n b =>
        rw [Polynomial.monomial_mul_monomial, hcoeffD_mon, hcoeffD_mon, hcoeffD_mon,
          Polynomial.aeval_monomial, Polynomial.aeval_monomial, hd_mul]
        change ((a : L) * d b + (b : L) * d a) * α ^ (m + n) =
          ((a : L) * α ^ m) * (d b * α ^ n) + ((b : L) * α ^ n) * (d a * α ^ m)
        rw [pow_add]; ring
  -- Minimal polynomial `M = minpoly E α` has `aeval α M.derivative ≠ 0` in char 0:
  have : CharZero E := ⟨fun a b hab => Nat.cast_injective (R := L) (by
    simpa only [map_natCast] using congrArg (algebraMap E L) hab)⟩
  let M : Polynomial E := minpoly E α
  have hM_pos : 0 < M.natDegree := minpoly.natDegree_pos hα
  have hM_eval : Polynomial.aeval α M = 0 := minpoly.aeval E α
  have hM'_ne : Polynomial.aeval α M.derivative ≠ 0 := by
    intro h0
    have hdvd : M ∣ M.derivative := minpoly.dvd E α h0
    have hM'_nz : M.derivative ≠ 0 := fun h => by
      have hc := congrArg (fun P : Polynomial E => P.coeff (M.natDegree - 1)) h
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have h1 : M.natDegree - 1 + 1 = M.natDegree := by omega
      have hlc : M.coeff (M.natDegree - 1 + 1) = 1 := h1.symm ▸ (minpoly.monic hα).leadingCoeff
      have hn : ((M.natDegree - 1 : ℕ) : E) + 1 ≠ 0 := by
        have : ((M.natDegree - 1 : ℕ) : E) + 1 = ((M.natDegree : ℕ) : E) := by
          rw [← h1]; push_cast; ring
        rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
      rw [hlc, one_mul] at hc; exact hn hc
    exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hM'_nz)
      (Polynomial.natDegree_derivative_lt (by omega))
  let w : L := -coeffD M * (Polynomial.aeval α M.derivative)⁻¹
  let evalD : Polynomial E → L := fun Q => coeffD Q + Polynomial.aeval α Q.derivative * w
  have hevalD_M : evalD M = 0 := by
    dsimp [evalD, w]
    have hinv := mul_inv_cancel₀ hM'_ne
    linear_combination -coeffD M * hinv
  have hevalD_add : ∀ P Q, evalD (P + Q) = evalD P + evalD Q := fun P Q => by
    dsimp [evalD]; rw [hcoeffD_add, Polynomial.derivative_add, map_add]; ring
  have hevalD_mul : ∀ P Q,
      evalD (P * Q) = Polynomial.aeval α P * evalD Q + Polynomial.aeval α Q * evalD P := by
    intro P Q; dsimp [evalD]
    rw [hcoeffD_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul]; ring
  have hevalD_well : ∀ P Q : Polynomial E,
      Polynomial.aeval α P = Polynomial.aeval α Q → evalD P = evalD Q := by
    intro P Q hPQ
    have hsub : Polynomial.aeval α (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd E α hsub
    have h0 : evalD (P - Q) = 0 := by
      rw [hR, hevalD_mul, hevalD_M, hM_eval, mul_zero, zero_mul, add_zero]
    have : evalD P = evalD (P - Q) + evalD Q := by rw [← hevalD_add, sub_add_cancel]
    rw [this, h0, zero_add]
  -- Every element of `IntermediateField.adjoin E {α}` is `aeval α Q` for some `Q : Polynomial E`!
  have hsurj : ∀ z : IntermediateField.adjoin E ({α} : Set L),
      ∃ Q : Polynomial E, Polynomial.aeval α Q = (z : L) := by
    intro z
    -- `(Algebra.adjoin E {α})` is already a field (by Bézout with `minpoly E α`!), hence contains
    -- `IntermediateField.adjoin E {α}`!
    let subF : IntermediateField E L :=
      { Algebra.adjoin E ({α} : Set L) with
        inv_mem' := fun x hx => by
          rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢
          rcases hx with ⟨P, rfl⟩
          by_cases hx0 : Polynomial.aeval α P = 0
          · exact ⟨0, by simp [hx0]⟩
          · have hndvd : ¬ M ∣ P := fun ⟨R, hR⟩ => hx0 (by rw [hR, map_mul, hM_eval, zero_mul])
            have hcop : IsCoprime M P :=
              (Irreducible.coprime_iff_not_dvd (minpoly.irreducible hα)).mpr hndvd
            rcases hcop with ⟨U, V, hUV⟩
            refine ⟨V, ?_⟩
            have hev := congrArg (Polynomial.aeval α) hUV
            simp only [map_add, map_mul, hM_eval, mul_zero, zero_add, map_one] at hev
            exact eq_inv_of_mul_eq_one_left hev }
    have hle : IntermediateField.adjoin E ({α} : Set L) ≤ subF :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (Algebra.subset_adjoin (Set.mem_singleton α)))
    have hz : (z : L) ∈ Algebra.adjoin E ({α} : Set L) := hle z.2
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hz
  let dfun : IntermediateField.adjoin E ({α} : Set L) → L := fun z => evalD (hsurj z).choose
  refine ⟨dfun, fun x y => ?_, fun x y => ?_, fun c hc => ?_, fun x hx => ?_⟩
  · exact (hevalD_well _ ((hsurj x).choose + (hsurj y).choose)
      (by rw [(hsurj (x + y)).choose_spec, map_add, (hsurj x).choose_spec,
          (hsurj y).choose_spec]; rfl)).trans (hevalD_add _ _)
  · exact (hevalD_well _ ((hsurj x).choose * (hsurj y).choose)
      (by rw [(hsurj (x * y)).choose_spec, map_mul, (hsurj x).choose_spec,
          (hsurj y).choose_spec]; rfl)).trans
      (by rw [hevalD_mul, (hsurj x).choose_spec, (hsurj y).choose_spec])
  · change evalD (hsurj ⟨algebraMap k L c, hc⟩).choose = 0
    rw [hevalD_well _ (Polynomial.C (algebraMap k E c)) (by
      rw [(hsurj _).choose_spec, Polynomial.aeval_C]
      change algebraMap k L c = algebraMap E L (algebraMap k E c)
      rw [IsScalarTower.algebraMap_apply k K₀ E c,
        ← IsScalarTower.algebraMap_apply K₀ E L,
        ← IsScalarTower.algebraMap_apply k K₀ L])]
    dsimp [evalD]
    rw [← Polynomial.monomial_zero_left, hcoeffD_mon, hd_k, zero_mul, zero_add,
      Polynomial.monomial_zero_left, Polynomial.derivative_C, map_zero, zero_mul]
  · change evalD (hsurj ⟨(x : L), hx⟩).choose = d x
    rw [hevalD_well _ (Polynomial.C x) (by rw [(hsurj _).choose_spec, Polynomial.aeval_C]; rfl)]
    dsimp [evalD]
    rw [← Polynomial.monomial_zero_left, hcoeffD_mon, pow_zero, mul_one,
      Polynomial.monomial_zero_left, Polynomial.derivative_C, map_zero, zero_mul, add_zero]

/-- Zorn extension of any `k`-derivation `d₀ : Derivation k K₀ K₀` across an algebraic field
extension `K₀ ⊆ L` in characteristic zero. -/
lemma extend_derivation_algebraic {k K₀ L : Type} [Field k] [Field K₀] [Field L]
    [CharZero L] [Algebra k K₀] [Algebra K₀ L] [Algebra k L] [IsScalarTower k K₀ L]
    [Algebra.IsAlgebraic K₀ L]
    (d₀ : Derivation k K₀ K₀) :
    ∃ D : Derivation k L L, ∀ x : K₀, D (algebraMap K₀ L x) = algebraMap K₀ L (d₀ x) := by
  -- Partial extensions `(E, d)` ordered by `E₁ ≤ E₂` and agreement:
  let Ext := {p : Σ E : IntermediateField K₀ L, (E → L) //
    (∀ x y : p.1, p.2 (x + y) = p.2 x + p.2 y) ∧
    (∀ x y : p.1, p.2 (x * y) = (x : L) * p.2 y + (y : L) * p.2 x) ∧
    (∀ c : k, p.2 (algebraMap k p.1 c) = 0) ∧
    (∀ x : K₀, p.2 (algebraMap K₀ p.1 x) = algebraMap K₀ L (d₀ x))}
  let leExt : Ext → Ext → Prop := fun p q =>
    ∃ h : p.1.1 ≤ q.1.1, ∀ x : p.1.1, q.1.2 ⟨x.1, h x.2⟩ = p.1.2 x
  let botD : (⊥ : IntermediateField K₀ L) → L := fun x =>
    algebraMap K₀ L (d₀ (IntermediateField.mem_bot.mp x.2).choose)
  have hbot : Ext := ⟨⟨⊥, botD⟩, by
    have hspec : ∀ x : (⊥ : IntermediateField K₀ L),
        algebraMap K₀ L (IntermediateField.mem_bot.mp x.2).choose = (x : L) :=
      fun x => (IntermediateField.mem_bot.mp x.2).choose_spec
    have heqK : ∀ (x : (⊥ : IntermediateField K₀ L)) (u : K₀),
        algebraMap K₀ L u = (x : L) → botD x = algebraMap K₀ L (d₀ u) := fun x u hu => by
      dsimp [botD]; rw [(algebraMap K₀ L).injective ((hspec x).trans hu.symm)]
    refine ⟨fun x y => ?_, fun x y => ?_, fun c => ?_, fun u => ?_⟩
    · change botD (x + y) = botD x + botD y
      rw [heqK (x + y) ((IntermediateField.mem_bot.mp x.2).choose +
        (IntermediateField.mem_bot.mp y.2).choose) (by rw [map_add, hspec, hspec]; rfl),
        map_add, map_add]
    · change botD (x * y) = (x : L) * botD y + (y : L) * botD x
      rw [heqK (x * y) ((IntermediateField.mem_bot.mp x.2).choose *
        (IntermediateField.mem_bot.mp y.2).choose) (by rw [map_mul, hspec, hspec]; rfl),
        d₀.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hspec, hspec]
    · change botD (algebraMap k (⊥ : IntermediateField K₀ L) c) = 0
      rw [heqK _ (algebraMap k K₀ c)
        (by rw [IsScalarTower.algebraMap_apply k K₀ (⊥ : IntermediateField K₀ L) c]; rfl),
        d₀.map_algebraMap, map_zero]
    · change botD (algebraMap K₀ (⊥ : IntermediateField K₀ L) u) = _
      exact heqK _ u rfl⟩
  have hchain : ∀ c : Set Ext, IsChain leExt c → ∃ ub : Ext, ∀ a ∈ c, leExt a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · have hdir : DirectedOn (· ≤ ·) ((fun p : Ext => p.1.1) '' c) := by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        by_cases hpq : p = q
        · subst hpq; exact ⟨p.1.1, ⟨p, hp, rfl⟩, le_rfl, le_rfl⟩
        · rcases hc hp hq hpq with ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨q.1.1, ⟨q, hq, rfl⟩, h, le_rfl⟩
          · exact ⟨p.1.1, ⟨p, hp, rfl⟩, le_rfl, h⟩
      let Eub : IntermediateField K₀ L :=
        { carrier := ⋃ p ∈ c, (p.1.1 : Set L)
          add_mem' := by
            intro x y hx hy
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
            rcases hdir p.1.1 ⟨p, hp, rfl⟩ q.1.1 ⟨q, hq, rfl⟩ with ⟨_, ⟨r, hr, rfl⟩, hpr, hqr⟩
            exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.1.add_mem (hpr hxp) (hqr hyq)⟩
          mul_mem' := by
            intro x y hx hy
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
            rcases hdir p.1.1 ⟨p, hp, rfl⟩ q.1.1 ⟨q, hq, rfl⟩ with ⟨_, ⟨r, hr, rfl⟩, hpr, hqr⟩
            exact Set.mem_iUnion₂.mpr ⟨r, hr, r.1.1.mul_mem (hpr hxp) (hqr hyq)⟩
          inv_mem' := by
            intro x hx
            rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.inv_mem hxp⟩
          algebraMap_mem' := fun u => by
            rcases hne with ⟨p, hp⟩
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.1.1.algebraMap_mem u⟩ }
      have hex_p : ∀ z : Eub, ∃ p ∈ c, (z : L) ∈ p.1.1 := fun z => by
        rcases Set.mem_iUnion₂.mp z.2 with ⟨p, hp, hzp⟩; exact ⟨p, hp, hzp⟩
      let dub : Eub → L := fun z =>
        let p := (hex_p z).choose
        p.1.2 ⟨z.1, (hex_p z).choose_spec.2⟩
      have hdub_eq : ∀ (z : Eub) (p : Ext) (hp : p ∈ c) (hz : z.1 ∈ p.1.1),
          dub z = p.1.2 ⟨z.1, hz⟩ := by
        intro z p hp hz
        let q := (hex_p z).choose
        have hq : q ∈ c := (hex_p z).choose_spec.1
        have hzq : z.1 ∈ q.1.1 := (hex_p z).choose_spec.2
        change q.1.2 ⟨z.1, hzq⟩ = p.1.2 ⟨z.1, hz⟩
        by_cases hqp : q = p
        · subst hqp; rfl
        · rcases hc hq hp hqp with ⟨h, heq⟩ | ⟨h, heq⟩
          · exact (heq ⟨z.1, hzq⟩).symm
          · exact heq ⟨z.1, hz⟩
      have hpair : ∀ (x y : Eub), ∃ p ∈ c, x.1 ∈ p.1.1 ∧ y.1 ∈ p.1.1 := fun x y => by
        obtain ⟨p, hp, hxp⟩ := hex_p x; obtain ⟨q, hq, hyq⟩ := hex_p y
        rcases hdir p.1.1 ⟨p, hp, rfl⟩ q.1.1 ⟨q, hq, rfl⟩ with ⟨_, ⟨r, hr, rfl⟩, hpr, hqr⟩
        exact ⟨r, hr, hpr hxp, hqr hyq⟩
      refine ⟨⟨⟨Eub, dub⟩, fun x y => ?_, fun x y => ?_, fun u => ?_, fun u => ?_⟩,
        fun p hp => ⟨fun z hz => Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩,
          fun x => hdub_eq ⟨x.1, Set.mem_iUnion₂.mpr ⟨p, hp, x.2⟩⟩ p hp x.2⟩⟩
      · obtain ⟨r, hr, hx, hy⟩ := hpair x y
        change dub (x + y) = dub x + dub y
        rw [hdub_eq x r hr hx, hdub_eq y r hr hy, hdub_eq (x + y) r hr (r.1.1.add_mem hx hy)]
        exact r.2.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · obtain ⟨r, hr, hx, hy⟩ := hpair x y
        change dub (x * y) = (x : L) * dub y + (y : L) * dub x
        rw [hdub_eq x r hr hx, hdub_eq y r hr hy, hdub_eq (x * y) r hr (r.1.1.mul_mem hx hy)]
        exact r.2.2.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      · rcases hne with ⟨r, hr⟩
        change dub (algebraMap k Eub u) = 0
        have hm : (algebraMap k Eub u : L) ∈ r.1.1 := by
          rw [IsScalarTower.algebraMap_apply k K₀ Eub u]
          exact r.1.1.algebraMap_mem _
        rw [hdub_eq _ r hr hm]
        have heq_el : (⟨(algebraMap k Eub u : L), hm⟩ : r.1.1) = algebraMap k r.1.1 u := by
          ext
          change algebraMap k L u = algebraMap k L u; rfl
        rw [heq_el]; exact r.2.2.2.1 u
      · rcases hne with ⟨r, hr⟩
        change dub (algebraMap K₀ Eub u) = _
        rw [hdub_eq _ r hr (r.1.1.algebraMap_mem u)]
        exact r.2.2.2.2 u
    · exact ⟨hbot, fun _ h => absurd h (Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.notMem_empty _)⟩
  obtain ⟨m, hm⟩ := @exists_maximal_of_chains_bounded Ext leExt
    (fun c hc => hchain c hc)
    (fun {_ _ _} ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨h1.trans h2, fun x => (e2 ⟨x.1, h1 x.2⟩).trans (e1 x)⟩)
  have htop : ∀ α : L, α ∈ m.1.1 := by
    intro α
    have hα : IsIntegral m.1.1 α := Algebra.IsIntegral.isIntegral α
    obtain ⟨d', hadd', hmul', hk', hext'⟩ :=
      extend_derivation_simple m.1.1 m.1.2 m.2.1 m.2.2.1 m.2.2.2.1 α hα
    let E' : IntermediateField K₀ L :=
      (IntermediateField.adjoin m.1.1 ({α} : Set L)).restrictScalars K₀
    have hle : m.1.1 ≤ E' := fun z hz =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin m.1.1 ({α} : Set L)) ⟨z, hz⟩
    let m' : Ext := ⟨⟨E', d'⟩, hadd', hmul',
      fun c => hk' c (by
        rw [IsScalarTower.algebraMap_apply k K₀ L c]
        exact hle (m.1.1.algebraMap_mem _)),
      fun u => (hext' (algebraMap K₀ m.1.1 u) (hle (m.1.1.algebraMap_mem u))).trans
        (m.2.2.2.2 u)⟩
    have hm'_le : leExt m' m := hm m' ⟨hle, fun x => hext' x (hle x.2)⟩
    exact hm'_le.1 (IntermediateField.mem_adjoin_simple_self m.1.1 α)
  let Dfun : L → L := fun x => m.1.2 ⟨x, htop x⟩
  have hDadd : ∀ x y, Dfun (x + y) = Dfun x + Dfun y :=
    fun x y => m.2.1 ⟨x, htop x⟩ ⟨y, htop y⟩
  have hDmul : ∀ x y, Dfun (x * y) = x * Dfun y + y * Dfun x :=
    fun x y => m.2.2.1 ⟨x, htop x⟩ ⟨y, htop y⟩
  have hDk : ∀ c : k, Dfun (algebraMap k L c) = 0 := fun c => m.2.2.2.1 c
  refine ⟨{
    toFun := Dfun
    map_add' := hDadd
    map_smul' := fun c x => by
      rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
      rw [hDmul, hDk, mul_zero, add_zero]
    map_one_eq_zero' := by simpa [Dfun] using hDk 1
    leibniz' := fun x y => by change Dfun (x * y) = x * Dfun y + y * Dfun x; exact hDmul x y
  }, fun x => m.2.2.2.2 x⟩

/-- Extend a `k`-derivation `D : Derivation k R R` on an integral domain `R` to its fraction
field `K = FractionRing R` (with `D_K(algebraMap R K r) = algebraMap R K (D r)`). -/
noncomputable def extendDerivationToFracFun {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (D : Derivation k R R) (z : FractionRing R) : FractionRing R :=
  let a : R := (IsLocalization.sec (nonZeroDivisors R) z).1
  let b : nonZeroDivisors R := (IsLocalization.sec (nonZeroDivisors R) z).2
  (algebraMap R (FractionRing R) (D a) * algebraMap R (FractionRing R) b.1 -
    algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (D b.1)) *
    (algebraMap R (FractionRing R) b.1)⁻¹ ^ 2

lemma extendDerivationToFracFun_mk' {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (D : Derivation k R R) (a : R) (b : nonZeroDivisors R) :
    extendDerivationToFracFun D (IsLocalization.mk' (FractionRing R) a b) =
      (algebraMap R (FractionRing R) (D a) * algebraMap R (FractionRing R) b.1 -
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (D b.1)) *
        (algebraMap R (FractionRing R) b.1)⁻¹ ^ 2 := by
  let K := FractionRing R
  let z := IsLocalization.mk' K a b
  let a₁ : R := (IsLocalization.sec (nonZeroDivisors R) z).1
  let b₁ : nonZeroDivisors R := (IsLocalization.sec (nonZeroDivisors R) z).2
  have hsec : algebraMap R K a₁ = z * algebraMap R K b₁.1 :=
    (IsLocalization.sec_spec' (M := nonZeroDivisors R) z).trans (mul_comm _ _)
  have hmk : algebraMap R K a = z * algebraMap R K b.1 := by
    dsimp [z]; simpa only [mul_comm] using (IsLocalization.mk'_spec' K a b).symm
  have hb_ne : algebraMap R K b.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hb₁_ne : algebraMap R K b₁.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b₁.2
  have hcross : a₁ * b.1 = a * b₁.1 :=
    IsFractionRing.injective R K (by rw [map_mul, map_mul, hsec, hmk]; ring)
  have hd := congrArg (fun r => algebraMap R K (D r)) hcross
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  have hcrossK : algebraMap R K a₁ * algebraMap R K b.1 =
      algebraMap R K a * algebraMap R K b₁.1 := by rw [← map_mul, ← map_mul, hcross]
  have hnum : (algebraMap R K (D a₁) * algebraMap R K b₁.1 -
        algebraMap R K a₁ * algebraMap R K (D b₁.1)) * (algebraMap R K b.1) ^ 2 =
      (algebraMap R K (D a) * algebraMap R K b.1 -
        algebraMap R K a * algebraMap R K (D b.1)) * (algebraMap R K b₁.1) ^ 2 := by
    linear_combination
      (algebraMap R K b.1 * algebraMap R K b₁.1) * hd -
      (algebraMap R K (D b.1) * algebraMap R K b₁.1 +
        algebraMap R K b.1 * algebraMap R K (D b₁.1)) * hcrossK
  change (algebraMap R K (D a₁) * algebraMap R K b₁.1 -
      algebraMap R K a₁ * algebraMap R K (D b₁.1)) * (algebraMap R K b₁.1)⁻¹ ^ 2 = _
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb₁_ne) (pow_ne_zero 2 hb_ne))
  have hi1 : (algebraMap R K b₁.1)⁻¹ ^ 2 * (algebraMap R K b₁.1) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hb₁_ne, one_pow]
  have hi2 : (algebraMap R K b.1)⁻¹ ^ 2 * (algebraMap R K b.1) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hb_ne, one_pow]
  calc _ = ((algebraMap R K (D a₁) * algebraMap R K b₁.1 -
          algebraMap R K a₁ * algebraMap R K (D b₁.1)) * (algebraMap R K b.1) ^ 2) *
          ((algebraMap R K b₁.1)⁻¹ ^ 2 * (algebraMap R K b₁.1) ^ 2) := by ring
    _ = ((algebraMap R K (D a) * algebraMap R K b.1 -
          algebraMap R K a * algebraMap R K (D b.1)) * (algebraMap R K b₁.1) ^ 2) *
          ((algebraMap R K b.1)⁻¹ ^ 2 * (algebraMap R K b.1) ^ 2) := by rw [hi1, hi2, hnum]
    _ = _ := by ring

noncomputable def extendDerivationToFrac {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (D : Derivation k R R) :
    Derivation k (FractionRing R) (FractionRing R) where
  toFun := extendDerivationToFracFun D
  map_add' x y := by
    let K := FractionRing R
    have hf_eq := extendDerivationToFracFun_mk' D
    obtain ⟨a, b, rfl⟩ : ∃ (a : R) (b : nonZeroDivisors R), IsLocalization.mk' K a b = x :=
      ⟨_, _, IsLocalization.mk'_sec K x⟩
    obtain ⟨c, d, rfl⟩ : ∃ (c : R) (d : nonZeroDivisors R), IsLocalization.mk' K c d = y :=
      ⟨_, _, IsLocalization.mk'_sec K y⟩
    have hb : algebraMap R K b.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hd : algebraMap R K d.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    have hmk_add : IsLocalization.mk' K a b + IsLocalization.mk' K c d =
        IsLocalization.mk' K (a * d.1 + c * b.1) (b * d) := by
      symm; rw [IsLocalization.mk'_eq_iff_eq_mul]
      have h1 := IsLocalization.mk'_spec' K a b
      have h2 := IsLocalization.mk'_spec' K c d
      simp only [Submonoid.coe_mul, map_add, map_mul]
      linear_combination -(algebraMap R K d.1 * h1 + algebraMap R K b.1 * h2)
    rw [hmk_add, hf_eq, hf_eq, hf_eq]
    simp only [Submonoid.coe_mul, map_add, Derivation.leibniz, smul_eq_mul, map_mul]
    rw [inv_pow, inv_pow, inv_pow, mul_pow]
    have hadd_inv : ∀ (p q s t : K), s ≠ 0 → t ≠ 0 →
        p * s⁻¹ + q * t⁻¹ = (p * t + q * s) * (s * t)⁻¹ := fun p q s t hs ht =>
      mul_right_cancel₀ (mul_ne_zero hs ht) (by
        have hs1 := inv_mul_cancel₀ hs; have ht1 := inv_mul_cancel₀ ht
        have hst1 := inv_mul_cancel₀ (mul_ne_zero hs ht)
        linear_combination p * t * hs1 + q * s * ht1 - (p * t + q * s) * hst1)
    rw [hadd_inv _ _ _ _ (pow_ne_zero 2 hb) (pow_ne_zero 2 hd)]
    congr 1; ring
  map_smul' c x := by
    let K := FractionRing R
    have hf_eq := extendDerivationToFracFun_mk' D
    obtain ⟨a, b, rfl⟩ : ∃ (a : R) (b : nonZeroDivisors R), IsLocalization.mk' K a b = x :=
      ⟨_, _, IsLocalization.mk'_sec K x⟩
    have hsm : c • IsLocalization.mk' K a b = IsLocalization.mk' K (c • a) b := by
      symm; rw [IsLocalization.mk'_eq_iff_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply k R K c, mul_assoc,
        mul_comm (IsLocalization.mk' K a b), IsLocalization.mk'_spec']
    rw [RingHom.id_apply, hsm, hf_eq, hf_eq, D.map_smul, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, map_mul, map_mul, IsScalarTower.algebraMap_apply k R K c]
    ring
  map_one_eq_zero' := by
    change extendDerivationToFracFun D 1 = 0
    have h1 : (1 : FractionRing R) =
        IsLocalization.mk' (FractionRing R) (1 : R) (1 : nonZeroDivisors R) := by simp
    rw [h1, extendDerivationToFracFun_mk']
    simp [D.map_one_eq_zero]
  leibniz' x y := by
    let K := FractionRing R
    have hf_eq := extendDerivationToFracFun_mk' D
    obtain ⟨a, b, rfl⟩ : ∃ (a : R) (b : nonZeroDivisors R), IsLocalization.mk' K a b = x :=
      ⟨_, _, IsLocalization.mk'_sec K x⟩
    obtain ⟨c, d, rfl⟩ : ∃ (c : R) (d : nonZeroDivisors R), IsLocalization.mk' K c d = y :=
      ⟨_, _, IsLocalization.mk'_sec K y⟩
    have hb : algebraMap R K b.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hd : algebraMap R K d.1 ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    have hinv : ∀ (p : R) (u : nonZeroDivisors R),
        IsLocalization.mk' K p u = algebraMap R K p * (algebraMap R K u.1)⁻¹ := fun p u => by
      have hu : algebraMap R K u.1 ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors u.2
      exact mul_right_cancel₀ hu (by
        rw [mul_assoc, inv_mul_cancel₀ hu, mul_one, mul_comm, IsLocalization.mk'_spec'])
    have hmk_mul : IsLocalization.mk' K a b * IsLocalization.mk' K c d =
        IsLocalization.mk' K (a * c) (b * d) := by
      symm; rw [IsLocalization.mk'_eq_iff_eq_mul, Submonoid.coe_mul, map_mul, map_mul]
      have h1 := IsLocalization.mk'_spec' K a b
      have h2 := IsLocalization.mk'_spec' K c d
      calc algebraMap R K a * algebraMap R K c
          = (algebraMap R K b.1 * IsLocalization.mk' K a b) *
            (algebraMap R K d.1 * IsLocalization.mk' K c d) := by rw [h1, h2]
        _ = _ := by ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [hmk_mul, hf_eq, hf_eq, hf_eq, hinv a b, hinv c d]
    simp only [Submonoid.coe_mul, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hd))
    have hb1 := inv_mul_cancel₀ hb; have hd1 := inv_mul_cancel₀ hd
    rw [mul_inv]
    have h1 : algebraMap R K a * (algebraMap R K b.1)⁻¹ *
        ((algebraMap R K (D c) * algebraMap R K d.1 -
          algebraMap R K c * algebraMap R K (D d.1)) * (algebraMap R K d.1)⁻¹ ^ 2) *
        ((algebraMap R K b.1) ^ 2 * (algebraMap R K d.1) ^ 2) =
        algebraMap R K a * algebraMap R K b.1 *
          (algebraMap R K (D c) * algebraMap R K d.1 -
            algebraMap R K c * algebraMap R K (D d.1)) := by
      have ht : (algebraMap R K b.1)⁻¹ * algebraMap R K b.1 = 1 := hb1
      have hu : ((algebraMap R K d.1)⁻¹ * algebraMap R K d.1) ^ 2 = 1 := by rw [hd1, one_pow]
      linear_combination
        algebraMap R K a * algebraMap R K b.1 *
          (algebraMap R K (D c) * algebraMap R K d.1 -
            algebraMap R K c * algebraMap R K (D d.1)) *
          ((algebraMap R K d.1)⁻¹ * algebraMap R K d.1) ^ 2 * ht +
        algebraMap R K a * algebraMap R K b.1 *
          (algebraMap R K (D c) * algebraMap R K d.1 -
            algebraMap R K c * algebraMap R K (D d.1)) * hu
    have h2 : algebraMap R K c * (algebraMap R K d.1)⁻¹ *
        ((algebraMap R K (D a) * algebraMap R K b.1 -
          algebraMap R K a * algebraMap R K (D b.1)) * (algebraMap R K b.1)⁻¹ ^ 2) *
        ((algebraMap R K b.1) ^ 2 * (algebraMap R K d.1) ^ 2) =
        algebraMap R K c * algebraMap R K d.1 *
          (algebraMap R K (D a) * algebraMap R K b.1 -
            algebraMap R K a * algebraMap R K (D b.1)) := by
      have ht : (algebraMap R K d.1)⁻¹ * algebraMap R K d.1 = 1 := hd1
      have hu : ((algebraMap R K b.1)⁻¹ * algebraMap R K b.1) ^ 2 = 1 := by rw [hb1, one_pow]
      linear_combination
        algebraMap R K c * algebraMap R K d.1 *
          (algebraMap R K (D a) * algebraMap R K b.1 -
            algebraMap R K a * algebraMap R K (D b.1)) *
          ((algebraMap R K b.1)⁻¹ * algebraMap R K b.1) ^ 2 * ht +
        algebraMap R K c * algebraMap R K d.1 *
          (algebraMap R K (D a) * algebraMap R K b.1 -
            algebraMap R K a * algebraMap R K (D b.1)) * hu
    have hlhs : ((algebraMap R K a * algebraMap R K (D c) +
          algebraMap R K c * algebraMap R K (D a)) *
          (algebraMap R K b.1 * algebraMap R K d.1) -
          algebraMap R K a * algebraMap R K c *
          (algebraMap R K b.1 * algebraMap R K (D d.1) +
            algebraMap R K d.1 * algebraMap R K (D b.1))) *
          ((algebraMap R K b.1)⁻¹ * (algebraMap R K d.1)⁻¹) ^ 2 *
          ((algebraMap R K b.1) ^ 2 * (algebraMap R K d.1) ^ 2) =
        (algebraMap R K a * algebraMap R K (D c) +
          algebraMap R K c * algebraMap R K (D a)) *
          (algebraMap R K b.1 * algebraMap R K d.1) -
          algebraMap R K a * algebraMap R K c *
          (algebraMap R K b.1 * algebraMap R K (D d.1) +
            algebraMap R K d.1 * algebraMap R K (D b.1)) := by
      set P : K := (algebraMap R K a * algebraMap R K (D c) +
          algebraMap R K c * algebraMap R K (D a)) *
          (algebraMap R K b.1 * algebraMap R K d.1) -
          algebraMap R K a * algebraMap R K c *
          (algebraMap R K b.1 * algebraMap R K (D d.1) +
            algebraMap R K d.1 * algebraMap R K (D b.1))
      calc P * ((algebraMap R K b.1)⁻¹ * (algebraMap R K d.1)⁻¹) ^ 2 *
            ((algebraMap R K b.1) ^ 2 * (algebraMap R K d.1) ^ 2)
          = P * ((algebraMap R K b.1)⁻¹ * algebraMap R K b.1) ^ 2 *
            ((algebraMap R K d.1)⁻¹ * algebraMap R K d.1) ^ 2 := by ring
        _ = P := by rw [hb1, hd1]; ring
    exact hlhs.trans (by linear_combination -h1 - h2)

lemma extendDerivationToFrac_apply {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (D : Derivation k R R) (a : R) :
    extendDerivationToFrac D (algebraMap R (FractionRing R) a) =
      algebraMap R (FractionRing R) (D a) := by
  let K := FractionRing R
  let a₁ : R := (IsLocalization.sec (nonZeroDivisors R) (algebraMap R K a)).1
  let b₁ : nonZeroDivisors R := (IsLocalization.sec (nonZeroDivisors R) (algebraMap R K a)).2
  have hsec : a₁ = a * b₁.1 := IsFractionRing.injective R K (by
    rw [map_mul]
    exact (IsLocalization.sec_spec' (M := nonZeroDivisors R)
      (algebraMap R K a)).trans (mul_comm _ _))
  have hb₁ : algebraMap R K b₁.1 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b₁.2
  change (algebraMap R K (D a₁) * algebraMap R K b₁.1 -
      algebraMap R K a₁ * algebraMap R K (D b₁.1)) * (algebraMap R K b₁.1)⁻¹ ^ 2 = _
  rw [hsec, D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul]
  calc _ = algebraMap R K (D a) * ((algebraMap R K b₁.1)⁻¹ * algebraMap R K b₁.1) ^ 2 := by ring
    _ = _ := by rw [inv_mul_cancel₀ hb₁, one_pow, mul_one]

/-- Formal `∂/∂T` on `L[[T]]` as a `k`-derivation (`∑ c_n T^n ↦ ∑ (n+1) c_{n+1} T^n`). -/
noncomputable def psDerivT (k L : Type) [Field k] [Field L] [Algebra k L] :
    Derivation k (PowerSeries L) (PowerSeries L) where
  toFun f := PowerSeries.mk fun n => ((n + 1 : ℕ) : L) * PowerSeries.coeff (n + 1) f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by
    ext n
    have hsm : ∀ g : PowerSeries L, c • g = PowerSeries.C (algebraMap k L c) * g := fun g => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L (PowerSeries L) c]; rfl
    rw [RingHom.id_apply, hsm, hsm, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    ring
  map_one_eq_zero' := by ext n; simp [PowerSeries.coeff_one]
  leibniz' f g := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_add, smul_eq_mul,
      PowerSeries.coeff_mul]
    have h1 : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 f * (((p.2 + 1 : ℕ) : L) * PowerSeries.coeff (p.2 + 1) g) =
        ∑ q ∈ Finset.antidiagonal (n + 1),
          ((q.2 : ℕ) : L) * (PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g) := by
      symm
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal (n + 1)).filter fun q => 1 ≤ q.2)
        (Finset.filter_subset _ _) (fun q hqa hq => by
          have : q.2 = 0 := by
            have := mt (fun h : 1 ≤ q.2 => Finset.mem_filter.mpr ⟨hqa, h⟩) hq; omega
          simp [this])]
      refine Finset.sum_nbij' (fun q => (q.1, q.2 - 1)) (fun p => (p.1, p.2 + 1))
        (fun q hq => by
          obtain ⟨ha, h1⟩ := Finset.mem_filter.mp hq
          have := Finset.mem_antidiagonal.mp ha
          exact Finset.mem_antidiagonal.mpr (by dsimp; omega))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
          (by have := Finset.mem_antidiagonal.mp hp; dsimp; omega), by dsimp; omega⟩)
        (fun q hq => by
          obtain ⟨_, h1⟩ := Finset.mem_filter.mp hq
          exact Prod.ext rfl (by dsimp; omega))
        (fun p _ => by ext <;> simp)
        (fun q hq => by
          obtain ⟨_, h1⟩ := Finset.mem_filter.mp hq
          have he : q.2 - 1 + 1 = q.2 := by omega
          dsimp; rw [he]; ring)
    have h2 : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 g * (((p.2 + 1 : ℕ) : L) * PowerSeries.coeff (p.2 + 1) f) =
        ∑ q ∈ Finset.antidiagonal (n + 1),
          ((q.1 : ℕ) : L) * (PowerSeries.coeff q.1 f * PowerSeries.coeff q.2 g) := by
      symm
      rw [← Finset.sum_subset (s₁ := (Finset.antidiagonal (n + 1)).filter fun q => 1 ≤ q.1)
        (Finset.filter_subset _ _) (fun q hqa hq => by
          have : q.1 = 0 := by
            have := mt (fun h : 1 ≤ q.1 => Finset.mem_filter.mpr ⟨hqa, h⟩) hq; omega
          simp [this])]
      refine Finset.sum_nbij' (fun q => (q.2, q.1 - 1)) (fun p => (p.2 + 1, p.1))
        (fun q hq => by
          obtain ⟨ha, h1⟩ := Finset.mem_filter.mp hq
          have := Finset.mem_antidiagonal.mp ha
          exact Finset.mem_antidiagonal.mpr (by dsimp; omega))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
          (by have := Finset.mem_antidiagonal.mp hp; dsimp; omega), by dsimp; omega⟩)
        (fun q hq => by
          obtain ⟨_, h1⟩ := Finset.mem_filter.mp hq
          exact Prod.ext (by dsimp; omega) rfl)
        (fun p _ => by ext <;> simp)
        (fun q hq => by
          obtain ⟨_, h1⟩ := Finset.mem_filter.mp hq
          have he : q.1 - 1 + 1 = q.1 := by omega
          dsimp; rw [he]; ring)
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hs : q.1 + q.2 = n + 1 := Finset.mem_antidiagonal.mp hq
    rw [← add_mul, ← Nat.cast_add, add_comm q.2 q.1, hs]

lemma psDerivT_C {k L : Type} [Field k] [Field L] [Algebra k L] (a : L) :
    psDerivT k L (PowerSeries.C a) = 0 := by
  ext n
  have hlhs : PowerSeries.coeff n (psDerivT k L (PowerSeries.C a)) =
      ((n + 1 : ℕ) : L) * PowerSeries.coeff (n + 1) (PowerSeries.C a) := by
    simp [psDerivT]
  rw [hlhs, map_zero, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), mul_zero]

lemma psDerivT_X {k L : Type} [Field k] [Field L] [Algebra k L] :
    psDerivT k L PowerSeries.X = 1 := by
  ext n
  have hlhs : PowerSeries.coeff n (psDerivT k L PowerSeries.X) =
      ((n + 1 : ℕ) : L) * PowerSeries.coeff (n + 1) PowerSeries.X := by
    simp [psDerivT]
  rw [hlhs, PowerSeries.coeff_X, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · rw [hn, if_pos rfl, if_pos rfl]; simp
  · rw [if_neg (by omega), if_neg hn, mul_zero]

/-- Coefficientwise lift of a `k`-derivation `D : Derivation k L L` to `L[[T]]` (killing `T`). -/
noncomputable def psDerivCoeff {k L : Type} [Field k] [Field L] [Algebra k L]
    (D : Derivation k L L) :
    Derivation k (PowerSeries L) (PowerSeries L) where
  toFun f := PowerSeries.mk fun n => D (PowerSeries.coeff n f)
  map_add' f g := by ext n; simp
  map_smul' c f := by
    ext n
    have hsm : ∀ g : PowerSeries L, c • g = PowerSeries.C (algebraMap k L c) * g := fun g => by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k L (PowerSeries L) c]; rfl
    rw [RingHom.id_apply, hsm, hsm, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← Algebra.smul_def, D.map_smul,
      Algebra.smul_def]
  map_one_eq_zero' := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      map_zero]
    split_ifs <;> simp [D.map_one_eq_zero]
  leibniz' f g := by
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_add, smul_eq_mul,
      PowerSeries.coeff_mul, map_sum, Derivation.leibniz, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp => Finset.mem_antidiagonal.mpr
        (by have := Finset.mem_antidiagonal.mp hp; dsimp; omega))
      (fun p hp => Finset.mem_antidiagonal.mpr
        (by have := Finset.mem_antidiagonal.mp hp; dsimp; omega))
      (fun _ _ => Prod.swap_swap _) (fun _ _ => Prod.swap_swap _)
      (fun _ _ => rfl)

lemma psDerivCoeff_C {k L : Type} [Field k] [Field L] [Algebra k L]
    (D : Derivation k L L) (a : L) :
    psDerivCoeff D (PowerSeries.C a) = PowerSeries.C (D a) := by
  ext n
  have hl : PowerSeries.coeff n (psDerivCoeff D (PowerSeries.C a)) =
      D (PowerSeries.coeff n (PowerSeries.C a)) := by simp [psDerivCoeff]
  rw [hl, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma psDerivCoeff_X {k L : Type} [Field k] [Field L] [Algebra k L]
    (D : Derivation k L L) :
    psDerivCoeff D PowerSeries.X = 0 := by
  ext n
  have hl : PowerSeries.coeff n (psDerivCoeff D PowerSeries.X) =
      D (PowerSeries.coeff n PowerSeries.X) := by simp [psDerivCoeff]
  rw [hl, map_zero, PowerSeries.coeff_X]
  split_ifs <;> simp [D.map_one_eq_zero]

/-- Determinant contraction `Λ_D : ExteriorAlgebra K Ω[K⁄k] →ₗ[K] K` attached to `m`
`k`-derivations `D : Fin m → Derivation k K K` (vanishing outside degree `m`). -/
noncomputable def exteriorContract {k K : Type} [Field k] [Field K] [Algebra k K]
    {m : ℕ} (D : Fin m → Derivation k K K) :
    ExteriorAlgebra K Ω[K⁄k] →ₗ[K] K :=
  ExteriorAlgebra.liftAlternating fun n =>
    if h : n = m then
      h ▸ ((@Matrix.detRowAlternating (Fin m) _ _ K _).compLinearMap
        (LinearMap.pi fun i : Fin m => (D i).liftKaehlerDifferential))
    else 0

lemma exteriorContract_ιMulti {k K : Type} [Field k] [Field K] [Algebra k K]
    {m : ℕ} (D : Fin m → Derivation k K K) (f : Fin m → K) :
    exteriorContract D (ExteriorAlgebra.ιMulti K m (fun j => KaehlerDifferential.D k K (f j))) =
      Matrix.det (Matrix.of fun i j : Fin m => D i (f j)) := by
  simp only [exteriorContract, ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_true,
    AlternatingMap.compLinearMap_apply]
  let A : Matrix (Fin m) (Fin m) K := Matrix.of fun j i : Fin m =>
    (D i).liftKaehlerDifferential (KaehlerDifferential.D k K (f j))
  change A.det = _
  rw [← Matrix.det_transpose]
  congr 1; ext i j; simp [A]

/-- Integral regularity theorem: if `D : Fin m → Derivation k R R` are `k`-derivations on a domain
`R`, `K = FractionRing R`, `ψ : B →ₐ[k] R` is any `k`-algebra homomorphism, and
`ω : ExteriorAlgebra B Ω[B⁄k]`, then contracting the pushforward of `ω` along `algebraMap R K ∘ ψ`
with `extendDerivationToFrac ∘ D` ALWAYS lands inside `algebraMap R K '' univ`! -/
lemma exteriorContract_push_mem_ring_raw {k B R : Type} [Field k] [CommRing B] [CommRing R]
    [IsDomain R] [Algebra k B] [Algebra k R]
    {m : ℕ} (D : Fin m → Derivation k R R) (ψ : B →ₐ[k] R)
    (ω : ExteriorAlgebra B Ω[B⁄k])
    (hω : ω ∈ ExteriorAlgebra.exteriorPower B m Ω[B⁄k]) :
    let ρ : B →ₐ[k] FractionRing R := (IsScalarTower.toAlgHom k R (FractionRing R)).comp ψ
    let _ : Algebra B (FractionRing R) := ρ.toRingHom.toAlgebra
    let _ : IsScalarTower k B (FractionRing R) :=
      IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
    ∃ h : R,
      exteriorContract (fun i => extendDerivationToFrac (D i))
        (ExteriorAlgebra.liftAlternating
           (fun n =>
             { ((ExteriorAlgebra.ιMulti (FractionRing R) n).toMultilinearMap.restrictScalars
                 B).compLinearMap (fun _ => KaehlerDifferential.map k k B (FractionRing R)) with
               map_eq_zero_of_eq' := fun _ _ _ hv hij =>
                 (ExteriorAlgebra.ιMulti (FractionRing R) n).map_eq_zero_of_eq _
                   (congrArg _ hv) hij }) ω) =
      algebraMap R (FractionRing R) h := by
  intro ρ _ _
  let K := FractionRing R
  let F : ExteriorAlgebra B Ω[B⁄k] →ₗ[B] ExteriorAlgebra K Ω[K⁄k] :=
    ExteriorAlgebra.liftAlternating fun n =>
      { ((ExteriorAlgebra.ιMulti K n).toMultilinearMap.restrictScalars B).compLinearMap
          (fun _ => KaehlerDifferential.map k k B K) with
        map_eq_zero_of_eq' := fun _ _ _ hv hij =>
          (ExteriorAlgebra.ιMulti K n).map_eq_zero_of_eq _ (congrArg _ hv) hij }
  let subR : Subring K := (algebraMap R K).range
  suffices hmem : exteriorContract (fun i => extendDerivationToFrac (D i)) (F ω) ∈ subR by
    rcases hmem with ⟨h, hh⟩; exact ⟨h, hh.symm⟩
  -- First, for every `η : Ω[B⁄k]` and `i : Fin m`, `(D_K i).liftKaehler (map η) ∈ subR`!
  have hη : ∀ (i : Fin m) (η : Ω[B⁄k]),
      (extendDerivationToFrac (D i)).liftKaehlerDifferential
        (KaehlerDifferential.map k k B K η) ∈ subR := by
    intro i η
    refine Submodule.span_induction
      (p := fun x _ => (extendDerivationToFrac (D i)).liftKaehlerDifferential
        (KaehlerDifferential.map k k B K x) ∈ subR)
      ?_ (by simp [subR.zero_mem])
      (fun _ _ _ _ hx hy => by simp only [map_add]; exact subR.add_mem hx hy)
      (fun b x _ hx => by
        rw [map_smul]
        change (extendDerivationToFrac (D i)).liftKaehlerDifferential
          (ρ b • KaehlerDifferential.map k k B K x) ∈ subR
        rw [map_smul]
        exact subR.mul_mem ⟨ψ b, rfl⟩ hx)
      (KaehlerDifferential.span_range_derivation k B ▸ Submodule.mem_top : η ∈ _)
    rintro _ ⟨b, rfl⟩
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    change extendDerivationToFrac (D i) (algebraMap R K (ψ b)) ∈ subR
    rw [extendDerivationToFrac_apply]
    exact ⟨D i (ψ b), rfl⟩
  refine Submodule.span_induction
    (p := fun x _ => exteriorContract (fun i => extendDerivationToFrac (D i)) (F x) ∈ subR)
    ?_ (by rw [map_zero, map_zero]; exact subR.zero_mem)
    (fun _ _ _ _ hx hy => by rw [map_add, map_add]; exact subR.add_mem hx hy)
    (fun b z _ hz => by
      rw [map_smul]
      change exteriorContract (fun i => extendDerivationToFrac (D i)) (ρ b • F z) ∈ subR
      rw [map_smul]
      exact subR.mul_mem ⟨ψ b, rfl⟩ hz)
    (by rwa [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hω)
  rintro _ ⟨v, rfl⟩
  have hFv : F (ExteriorAlgebra.ιMulti B m v) =
      ExteriorAlgebra.ιMulti K m (fun j => KaehlerDifferential.map k k B K (v j)) := by
    dsimp [F]; rw [ExteriorAlgebra.liftAlternating_apply_ιMulti]; rfl
  rw [hFv]; dsimp only [exteriorContract]
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_pos rfl]
  let A : Matrix (Fin m) (Fin m) K := Matrix.of fun j i : Fin m =>
    (extendDerivationToFrac (D i)).liftKaehlerDifferential
      (KaehlerDifferential.map k k B K (v j))
  change A.det ∈ subR
  rw [Matrix.det_apply']
  refine subR.sum_mem fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs]; simp only [Units.val_one, Int.cast_one, one_mul, A, Matrix.of_apply]
    exact subR.prod_mem fun j _ => hη j (v (σ j))
  · rw [hs]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      A, Matrix.of_apply]
    exact subR.neg_mem (subR.prod_mem fun j _ => hη j (v (σ j)))

lemma exteriorContract_push_mem_ring {k B R : Type} [Field k] [CommRing B] [CommRing R]
    [IsDomain R] [Algebra k B] [Algebra k R]
    {m : ℕ} (D : Fin m → Derivation k R R) (ψ : B →ₐ[k] R)
    (ω : ExteriorAlgebra B Ω[B⁄k])
    (hω : ω ∈ ExteriorAlgebra.exteriorPower B m Ω[B⁄k]) :
    ∃ h : R,
      exteriorContract (fun i => extendDerivationToFrac (D i))
        (pushExteriorForm ((IsScalarTower.toAlgHom k R (FractionRing R)).comp ψ) ω) =
      algebraMap R (FractionRing R) h :=
  exteriorContract_push_mem_ring_raw D ψ ω hω

end DerivationsAndExterior

section MainDisproof

/-! ### Section 4.1: Fiberwise basis changes and Birkhoff–Grothendieck weight lower bound -/

noncomputable def fiberTransPoly {k : Type} [Field k] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial k)) :
    MvPolynomial (Fin r) (Polynomial k) →+* MvPolynomial (Fin r) (Polynomial k) :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => ∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j)

lemma fiberTransPoly_comp {k : Type} [Field k] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) (Polynomial k)) :
    (fiberTransPoly M₁).comp (fiberTransPoly M₂) = fiberTransPoly (M₂ * M₁) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext fun p => by simp [fiberTransPoly]) (fun i => ?_)
  simp only [RingHom.comp_apply, fiberTransPoly, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
    MvPolynomial.eval₂Hom_C, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc]

lemma fiberTransPoly_one {k : Type} [Field k] {r : ℕ} :
    fiberTransPoly (1 : Matrix (Fin r) (Fin r) (Polynomial k)) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext fun p => by simp [fiberTransPoly]) (fun i => ?_)
  simp [fiberTransPoly, Matrix.one_apply]

lemma fiberTransPoly_apply_inv {k : Type} [Field k] {r : ℕ}
    (P : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ) (F : MvPolynomial (Fin r) (Polynomial k)) :
    fiberTransPoly (P⁻¹).val (fiberTransPoly P.val F) = F := by
  change ((fiberTransPoly (P⁻¹).val).comp (fiberTransPoly P.val)) F = F
  rw [fiberTransPoly_comp, Units.mul_inv, fiberTransPoly_one, RingHom.id_apply]

lemma fiberTransition_comp {k : Type} [Field k] {r : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin r) (LaurentPolynomial k)) :
    (fiberTransition M₁).comp (fiberTransition M₂) = fiberTransition (M₂ * M₁) := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext fun p => by simp [fiberTransition]) (fun i => ?_)
  simp only [RingHom.comp_apply, fiberTransition, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
    MvPolynomial.eval₂Hom_C, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc]

lemma map_fiberTransPoly {k : Type} [Field k] {r : ℕ}
    (φ : Polynomial k →+* LaurentPolynomial k)
    (M : Matrix (Fin r) (Fin r) (Polynomial k))
    (F : MvPolynomial (Fin r) (Polynomial k)) :
    MvPolynomial.map φ (fiberTransPoly M F) =
      fiberTransition (M.map φ) (MvPolynomial.map φ F) := by
  change ((MvPolynomial.map φ).comp (fiberTransPoly M)) F =
    ((fiberTransition (M.map φ)).comp (MvPolynomial.map φ)) F
  congr 1
  refine MvPolynomial.ringHom_ext'
    (RingHom.ext fun p => by simp [fiberTransPoly, fiberTransition])
    (fun i => by simp [fiberTransPoly, fiberTransition])

lemma fiberTransPoly_isHomogeneous {k : Type} [Field k] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial k))
    {F : MvPolynomial (Fin r) (Polynomial k)} (hF : F.IsHomogeneous d) :
    (fiberTransPoly M F).IsHomogeneous d := by
  classical
  have hlin : ∀ i : Fin r,
      (∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j).IsHomogeneous 1 := fun i =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin r) (M i j)).mul
        (MvPolynomial.isHomogeneous_X (Polynomial k) j)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hdeg : ∑ i : Fin r, e i = d := by
    have := hF (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [fiberTransPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
  have hprod : (∏ i ∈ e.support,
      (∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ e i).IsHomogeneous
      (∑ i ∈ e.support, e i) := by
    have := MvPolynomial.IsHomogeneous.prod e.support
      (fun i => (∑ j : Fin r, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ e i)
      (fun i => e i) (fun i _ => by simpa using (hlin i).pow (e i))
    simpa using this
  have hsupp : ∑ i ∈ e.support, e i = d := by
    rw [← hdeg]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  rw [hsupp] at hprod
  simpa using (MvPolynomial.isHomogeneous_C (Fin r) (F.coeff e)).mul hprod

lemma birkhoff_weights {k : Type} [Field k] {r : ℕ} (hr : 1 ≤ r)
    (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ)
    (hntriv : ¬ IsTrivialVectorBundle E) (hdeg : HasDegreeZero E)
    {F₀ F₁ : MvPolynomial (Fin r) (Polynomial k)} (hsec : IsGlobalSectionOfOr E F₀ F₁) :
    ∃ (P : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ) (cP : k)
      (F₀' : MvPolynomial (Fin r) (Polynomial k)) (i₀ : Fin r) (w : Fin r → ℕ),
      cP ≠ 0 ∧ P.val.det = Polynomial.C cP ∧
      F₀' = fiberTransPoly P.val F₀ ∧ F₀ = fiberTransPoly (P⁻¹).val F₀' ∧
      F₀' ≠ 0 ∧ F₀'.IsHomogeneous r ∧
      2 ≤ r ∧ w i₀ = 0 ∧ 2 ≤ ∑ i : Fin r, w i ∧
      (Finset.univ.filter (fun i : Fin r => 0 < w i)).Nonempty ∧
      ∀ e ∈ F₀'.support, ∑ i : Fin r, w i ≤ ∑ i : Fin r, e i * w i := by
  obtain ⟨a, P, Q, hbg⟩ := birkhoff_grothendieck E
  obtain ⟨cE, hcE, hdetE⟩ := hdeg
  obtain ⟨cP, hcP, hdetP⟩ := poly_isUnit_exists
    ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  obtain ⟨cQ, hcQ, hdetQ⟩ := poly_isUnit_exists
    ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)
  -- `∑ i, a i = 0` from `HasDegreeZero E`:
  have hsum_a : ∑ i : Fin r, a i = 0 := by
    have hd := congrArg Matrix.det hbg
    have hmapP : (P.val.map (polyToLaur k)).det = LaurentPolynomial.C cP := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetP]; simp [polyToLaur]
    have hmapQ : (Q.val.map (invPolyToLaur k)).det = LaurentPolynomial.C cQ := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetQ]; simp [invPolyToLaur]
    have hTprod : ∏ i : Fin r, (LaurentPolynomial.T (-a i) : LaurentPolynomial k) =
        LaurentPolynomial.T (-∑ i : Fin r, a i) := by
      have : ∀ (s : Finset (Fin r)),
          ∏ i ∈ s, (LaurentPolynomial.T (-a i) : LaurentPolynomial k) =
            LaurentPolynomial.T (∑ i ∈ s, -a i) := fun s => by
        classical
        refine Finset.induction_on s (by simp [LaurentPolynomial.T_zero]) fun i s hi ih => ?_
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, LaurentPolynomial.T_add]
      rw [this, Finset.sum_neg_distrib]
    rw [Matrix.det_mul, Matrix.det_mul, hmapQ, hdetE, hmapP, Matrix.det_diagonal, hTprod,
      ← map_mul, ← map_mul] at hd
    have hc := congrArg
      (fun f : LaurentPolynomial k =>
        (LaurentPolynomial.trunc (f * LaurentPolynomial.T 0)).coeff 0) hd
    have hl : (LaurentPolynomial.trunc
        (LaurentPolynomial.C (cQ * cE * cP) * LaurentPolynomial.T 0 *
          LaurentPolynomial.T (-0))).coeff 0 = cQ * cE * cP := by
      rw [laurCoeff_C_mul_T, if_pos rfl]
    have hr' : (LaurentPolynomial.trunc
        (LaurentPolynomial.C (1 : k) * LaurentPolynomial.T (-∑ i : Fin r, a i) *
          LaurentPolynomial.T (-0))).coeff 0 =
        if -∑ i : Fin r, a i = 0 then (1 : k) else 0 := laurCoeff_C_mul_T 1 _ 0
    simp only [LaurentPolynomial.T_zero, mul_one, neg_zero, map_one, one_mul] at hl hr' hc
    rw [hl, hr'] at hc
    by_contra hne
    rw [if_neg (neg_ne_zero.mpr hne)] at hc
    exact mul_ne_zero (mul_ne_zero hcQ hcE) hcP hc
  -- `∃ i, a i ≠ 0` from `¬ IsTrivialVectorBundle E`:
  have hex_nz : ∃ i : Fin r, a i ≠ 0 := by
    by_contra hall; push Not at hall
    refine hntriv ⟨P, Q, hbg.trans ?_⟩
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, hall, neg_zero,
      LaurentPolynomial.T_zero]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    rcases hex_nz with ⟨i, hi⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    rw [hi0] at hi
    exact hi (by simpa using hsum_a)
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Ma : ℤ := Finset.univ.sup' huniv a
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv a
  have hMa_pos : 1 ≤ Ma := by
    by_contra hle
    have hall_le : ∀ i : Fin r, a i ≤ 0 := fun i =>
      le_trans (Finset.le_sup' a (Finset.mem_univ i)) (by omega)
    rcases hex_nz with ⟨i₁, hi₁⟩
    have hlt1 : a i₁ < 0 := lt_of_le_of_ne (hall_le i₁) hi₁
    have hrest : ∑ i ∈ Finset.univ.erase i₁, a i ≤ 0 :=
      Finset.sum_nonpos fun i _ => hall_le i
    have :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin r)) a (Finset.mem_univ i₁)).trans hsum_a
    omega
  have hex_neg : ∃ i : Fin r, a i < 0 := by
    by_contra hge; push Not at hge
    have hpos : a i₀ > 0 := by omega
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, a i :=
      Finset.sum_nonneg fun i _ => hge i
    have :=
      (Finset.add_sum_erase (Finset.univ : Finset (Fin r)) a (Finset.mem_univ i₀)).trans hsum_a
    omega
  let w : Fin r → ℕ := fun i => (Ma - a i).toNat
  have hw_cast : ∀ i : Fin r, (w i : ℤ) = Ma - a i := fun i =>
    Int.toNat_of_nonneg (by have := Finset.le_sup' a (Finset.mem_univ i); dsimp [Ma]; omega)
  have hwi₀ : w i₀ = 0 := by dsimp [w]; rw [← hi₀, sub_self]; rfl
  have hW_cast : ((∑ i : Fin r, w i : ℕ) : ℤ) = (r : ℤ) * Ma := by
    rw [Nat.cast_sum]; simp only [hw_cast, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hsum_a, sub_zero, nsmul_eq_mul]
  have hW_ge2 : 2 ≤ ∑ i : Fin r, w i := by
    have : (2 : ℤ) ≤ ((∑ i : Fin r, w i : ℕ) : ℤ) := by
      rw [hW_cast]; have : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      nlinarith
    exact_mod_cast this
  have hS_ne : (Finset.univ.filter (fun i : Fin r => 0 < w i)).Nonempty := by
    rcases hex_neg with ⟨i₁, hi₁⟩
    exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : (0 : ℤ) < (w i₁ : ℤ) := by rw [hw_cast]; omega
      exact_mod_cast this⟩⟩
  obtain ⟨hF₀_ne, _, hF₀_hom, _, hglue⟩ := hsec
  let F₀' := fiberTransPoly P.val F₀
  let F₁' := fiberTransPoly (Q⁻¹).val F₁
  have hF₀_back : F₀ = fiberTransPoly (P⁻¹).val F₀' := (fiberTransPoly_apply_inv P F₀).symm
  have hF₀'_ne : F₀' ≠ 0 := fun h0 => hF₀_ne (by rw [hF₀_back, h0, map_zero])
  have hF₀'_hom : F₀'.IsHomogeneous r := fiberTransPoly_isHomogeneous P.val hF₀_hom
  -- Diagonal transition equation `map polyToLaur F₀' = fiberTransition (diag(T (-a))) (map
  -- invPolyToLaur F₁')`:
  have hEP : E.val * P.val.map (polyToLaur k) =
      (Q⁻¹).val.map (invPolyToLaur k) *
        Matrix.diagonal (fun i => LaurentPolynomial.T (-a i)) := by
    have h1 := congrArg ((Q⁻¹).val.map (invPolyToLaur k) * ·) hbg
    have hQQ : (Q⁻¹).val.map (invPolyToLaur k) * Q.val.map (invPolyToLaur k) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, Units.inv_mul, map_one]
    have h2 : (Q⁻¹).val.map (invPolyToLaur k) *
        (Q.val.map (invPolyToLaur k) * E.val * P.val.map (polyToLaur k)) =
        E.val * P.val.map (polyToLaur k) := by
      calc _ = ((Q⁻¹).val.map (invPolyToLaur k) * Q.val.map (invPolyToLaur k)) *
              (E.val * P.val.map (polyToLaur k)) := by simp only [Matrix.mul_assoc]
        _ = E.val * P.val.map (polyToLaur k) := by rw [hQQ, Matrix.one_mul]
    exact h2.symm.trans h1
  have hdiag_glue : MvPolynomial.map (polyToLaur k) F₀' =
      fiberTransition (Matrix.diagonal (fun i => LaurentPolynomial.T (-a i)))
        (MvPolynomial.map (invPolyToLaur k) F₁') := by
    have hcomp_app : ∀ (M₁ M₂ : Matrix (Fin r) (Fin r) (LaurentPolynomial k)) G,
        fiberTransition M₁ (fiberTransition M₂ G) = fiberTransition (M₂ * M₁) G :=
      fun M₁ M₂ G => congrArg (fun φ => φ G) (fiberTransition_comp M₁ M₂)
    dsimp only [F₀', F₁']
    rw [map_fiberTransPoly, map_fiberTransPoly, hglue, hcomp_app, hcomp_app, hEP]
  refine ⟨P, cP, F₀', i₀, w, hcP, hdetP, rfl, hF₀_back, hF₀'_ne, hF₀'_hom, hr2, hwi₀,
    hW_ge2, hS_ne, fun e he => ?_⟩
  have he_nz : F₀'.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have he_sum : ∑ i : Fin r, e i = r := by
    have := hF₀'_hom he_nz
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
  -- Compare `coeff e` in `hdiag_glue`:
  have hcoeff_eq : polyToLaur k (F₀'.coeff e) =
      invPolyToLaur k (F₁'.coeff e) *
        LaurentPolynomial.T (-∑ i : Fin r, (e i : ℤ) * a i) := by
    have hc := congrArg (MvPolynomial.coeff e) hdiag_glue
    rw [MvPolynomial.coeff_map] at hc
    refine hc.trans ?_
    classical
    conv_lhs => rw [F₁'.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
    have hmon : ∀ s : Fin r →₀ ℕ,
        fiberTransition (Matrix.diagonal (fun i => LaurentPolynomial.T (-a i)))
          (MvPolynomial.map (invPolyToLaur k) (MvPolynomial.monomial s (F₁'.coeff s))) =
        MvPolynomial.monomial s (invPolyToLaur k (F₁'.coeff s) *
          LaurentPolynomial.T (-∑ i : Fin r, (s i : ℤ) * a i)) := fun s => by
      rw [MvPolynomial.map_monomial, fiberTransition, MvPolynomial.eval₂Hom_monomial]
      have hX : ∀ i : Fin r,
          ∑ j : Fin r, MvPolynomial.C
              (Matrix.diagonal (fun b => (LaurentPolynomial.T (-a b) : LaurentPolynomial k)) i j) *
            MvPolynomial.X j =
          MvPolynomial.C (LaurentPolynomial.T (-a i)) * MvPolynomial.X i := fun i => by
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm,
          map_zero, zero_mul])
          (by simp)]
        simp
      have hprod : (s.prod fun i n =>
          (MvPolynomial.C (LaurentPolynomial.T (-a i) : LaurentPolynomial k) *
            MvPolynomial.X i) ^ n) =
          MvPolynomial.C (LaurentPolynomial.T (-∑ i : Fin r, (s i : ℤ) * a i)) *
            MvPolynomial.monomial s 1 := by
        simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow]
        have hTpow : ∀ (i : Fin r) (n : ℕ),
            (LaurentPolynomial.T (-a i) : LaurentPolynomial k) ^ n =
              LaurentPolynomial.T (-(n : ℤ) * a i) := fun i n => by
          induction n with
          | zero => simp [LaurentPolynomial.T_zero]
          | succ n ih =>
            rw [pow_succ, ih, ← LaurentPolynomial.T_add]
            exact congrArg LaurentPolynomial.T (by push_cast; ring)
        have hTp : ∏ i ∈ s.support, (LaurentPolynomial.T (-(s i : ℤ) *
          a i) : LaurentPolynomial k) =
            LaurentPolynomial.T (-∑ i : Fin r, (s i : ℤ) * a i) := by
          have hsub : ∀ u : Finset (Fin r),
              ∏ i ∈ u, (LaurentPolynomial.T (-(s i : ℤ) * a i) : LaurentPolynomial k) =
                LaurentPolynomial.T (∑ i ∈ u, -(s i : ℤ) * a i) := fun u =>
            Finset.induction_on u (by simp [LaurentPolynomial.T_zero]) fun i u hi ih => by
              rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, LaurentPolynomial.T_add]
          rw [hsub]; congr 1
          simp only [neg_mul, Finset.sum_neg_distrib, neg_inj]
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi]; simp
        have hXp : ∏ i ∈ s.support,
          (MvPolynomial.X i : MvPolynomial (Fin r) (LaurentPolynomial k)) ^ s i =
            MvPolynomial.monomial s 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]; rfl
        simp only [hTpow, ← map_prod]; rw [hTp, hXp]
      simp only [hX]; rw [hprod, ← mul_assoc, ← MvPolynomial.C_mul]
      simp [MvPolynomial.monomial_eq]
    simp only [hmon, MvPolynomial.coeff_monomial]
    by_cases hmem : e ∈ F₁'.support
    · rw [Finset.sum_eq_single e (fun s _ hs => if_neg hs) (fun h => absurd hmem h), if_pos rfl]
    · rw [Finset.sum_eq_zero fun s hs => if_neg (fun (h : s = e) => hmem (h ▸ hs)),
        MvPolynomial.notMem_support_iff.mp hmem, map_zero, zero_mul]
  -- Deduce `∑ i, (e i : ℤ) * a i ≤ 0` via `LaurentPolynomial.trunc`:
  have hle0 : ∑ i : Fin r, (e i : ℤ) * a i ≤ 0 := by
    by_contra hgt; push Not at hgt
    have htr := congrArg LaurentPolynomial.trunc hcoeff_eq
    have hlhs : LaurentPolynomial.trunc (polyToLaur k (F₀'.coeff e)) = F₀'.coeff e := by
      conv_lhs => rw [(F₀'.coeff e).as_sum_support_C_mul_X_pow]
      rw [map_sum, map_sum]
      conv_rhs => rw [(F₀'.coeff e).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, show polyToLaur k (Polynomial.C ((F₀'.coeff e).coeff n)) =
        LaurentPolynomial.C ((F₀'.coeff e).coeff n) by simp [polyToLaur],
        polyToLaur_X_pow, LaurentPolynomial.trunc_C_mul_T, if_pos (Nat.cast_nonneg n),
        Int.toNat_natCast, Polynomial.C_mul_X_pow_eq_monomial]
    have hrhs : LaurentPolynomial.trunc
        (invPolyToLaur k (F₁'.coeff e) *
          LaurentPolynomial.T (-∑ i : Fin r, (e i : ℤ) * a i)) = 0 := by
      rw [(F₁'.coeff e).as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hneg : -(n : ℤ) + -∑ i : Fin r, (e i : ℤ) * a i < 0 := by
        have hpos : (0 : ℤ) < ∑ i : Fin r, (e i : ℤ) * a i := hgt; omega
      have hT : (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial k) *
          LaurentPolynomial.T (-∑ i : Fin r, (e i : ℤ) * a i) =
          LaurentPolynomial.T (-(n : ℤ) + -∑ i : Fin r, (e i : ℤ) * a i) :=
        (LaurentPolynomial.T_add _ _).symm
      rw [show invPolyToLaur k (Polynomial.C ((F₁'.coeff e).coeff n) * Polynomial.X ^ n) =
          LaurentPolynomial.C ((F₁'.coeff e).coeff n) * LaurentPolynomial.T (-(n : ℤ)) by
            rw [RingHom.map_mul, invPolyToLaur_X_pow]; simp [invPolyToLaur],
        mul_assoc, hT,
        LaurentPolynomial.trunc_C_mul_T, if_neg (not_le.mpr hneg)]
    rw [hlhs, hrhs] at htr
    exact he_nz htr
  -- Convert to `∑ w i ≤ ∑ e i * w i`:
  have hcast : ((∑ i : Fin r, w i : ℕ) : ℤ) ≤ ((∑ i : Fin r, e i * w i : ℕ) : ℤ) := by
    rw [hW_cast, Nat.cast_sum]
    have heq : ∑ i : Fin r, ((e i * w i : ℕ) : ℤ) =
        (r : ℤ) * Ma - ∑ i : Fin r, (e i : ℤ) * a i := by
      have h1 : ∀ i : Fin r, ((e i * w i : ℕ) : ℤ) = (e i : ℤ) * Ma - (e i : ℤ) * a i :=
        fun i => by rw [Nat.cast_mul, hw_cast, mul_sub]
      simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, he_sum]
    rw [heq]; omega
  exact_mod_cast hcast

/-! ### Section 4.2: Dehomogenization, homogenization, and chart coordinate ring primality -/

noncomputable def chartPolyHom {k : Type} [Field k] {r : ℕ} (j : Fin r) :
    MvPolynomial (Fin r) (Polynomial k) →+* MvPolynomial (Fin r) k :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j))
    (fun b => if b = j then 1 else MvPolynomial.X b)

lemma chartPoly_mul {k : Type} [Field k] {r : ℕ} (j : Fin r)
    (F G : MvPolynomial (Fin r) (Polynomial k)) :
    chartPoly j (F * G) = chartPoly j F * chartPoly j G := (chartPolyHom j).map_mul F G

lemma chartPoly_pow {k : Type} [Field k] {r : ℕ} (j : Fin r)
    (F : MvPolynomial (Fin r) (Polynomial k)) (n : ℕ) :
    chartPoly j (F ^ n) = chartPoly j F ^ n := (chartPolyHom j).map_pow F n

lemma chartPoly_sum {k ι : Type} [Field k] {r : ℕ} (j : Fin r) (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (Polynomial k)) :
    chartPoly j (∑ x ∈ s, f x) = ∑ x ∈ s, chartPoly j (f x) := map_sum (chartPolyHom j) f s

lemma chartPoly_coeff_of_isHomogeneous {k : Type} [Field k] {r d : ℕ} (j : Fin r)
    {F : MvPolynomial (Fin r) (Polynomial k)} (hF : F.IsHomogeneous d)
    (s : Fin r →₀ ℕ) :
    (chartPoly j F).coeff s =
      if ∑ b ∈ Finset.univ.erase j, s b ≤ d then
        (F.coeff (s.update j (d - ∑ b ∈ Finset.univ.erase j, s b))).coeff (s j)
      else 0 := by
  classical
  have hmon : ∀ e ∈ F.support,
      chartPoly j (MvPolynomial.monomial e (F.coeff e)) =
        ∑ n ∈ (F.coeff e).support,
          MvPolynomial.monomial (e.update j n) ((F.coeff e).coeff n) := fun e _ => by
    rw [chartPoly, MvPolynomial.eval₂Hom_monomial]
    have hbase : Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j) (F.coeff e) =
        ∑ n ∈ (F.coeff e).support,
          MvPolynomial.monomial (Finsupp.single j n) ((F.coeff e).coeff n) := by
      conv_lhs => rw [(F.coeff e).as_sum_support_C_mul_X_pow]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [MvPolynomial.monomial_eq]
    have hfib : (e.prod fun b m =>
        (if b = j then (1 : MvPolynomial (Fin r) k) else MvPolynomial.X b) ^ m) =
        MvPolynomial.monomial (e.update j 0) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      simp only [Finsupp.prod]
      rw [← Finset.prod_subset (s₁ := e.support.erase j) (Finset.erase_subset _ _)
        (fun b hb hnb => by
          have hbj : b = j := by
            by_contra hne; exact hnb (Finset.mem_erase.mpr ⟨hne, hb⟩)
          simp [hbj])]
      symm
      rw [← Finset.prod_subset (s₁ := e.support.erase j)
        (fun b hb => by
          obtain ⟨hne, hbe⟩ := Finset.mem_erase.mp hb
          exact Finsupp.mem_support_iff.mpr (by
            rw [Finsupp.coe_update, Function.update_of_ne hne]
            exact Finsupp.mem_support_iff.mp hbe))
        (fun b hb hnb => by
          by_cases hbj : b = j
          · rw [hbj, Finsupp.coe_update, Function.update_self, pow_zero]
          · exfalso; apply hnb; refine Finset.mem_erase.mpr ⟨hbj, ?_⟩
            have h1 := Finsupp.mem_support_iff.mp hb
            rw [Finsupp.coe_update, Function.update_of_ne hbj] at h1
            exact Finsupp.mem_support_iff.mpr h1)]
      exact Finset.prod_congr rfl fun b hb => by
        have hne : b ≠ j := (Finset.mem_erase.mp hb).1
        rw [if_neg hne, Finsupp.coe_update, Function.update_of_ne hne]
    rw [hbase, hfib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun u => MvPolynomial.monomial u ((F.coeff e).coeff n)) (Finsupp.ext fun b =>
      ?_)
    by_cases hbj : b = j
    · rw [hbj]; simp
    · simp [Function.update_of_ne hbj, Ne.symm hbj]
  conv_lhs => rw [F.as_sum, chartPoly_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun e he => by rw [hmon e he, MvPolynomial.coeff_sum]]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hle : ∑ b ∈ Finset.univ.erase j, s b ≤ d
  · rw [if_pos hle]
    let e₀ : Fin r →₀ ℕ := s.update j (d - ∑ b ∈ Finset.univ.erase j, s b)
    have hupd_eq : ∀ e ∈ F.support, ∀ n : ℕ, e.update j n = s ↔ e = e₀ ∧ n = s j := by
      intro e he n
      have hdeg : ∑ b : Fin r, e b = d := by
        have := hF (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
        simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
      constructor
      · intro h
        have hn : n = s j := by simpa using congrArg (fun f : Fin r →₀ ℕ => f j) h
        refine ⟨Finsupp.ext fun b => ?_, hn⟩
        by_cases hbj : b = j
        · rw [hbj]
          have her : ∑ c ∈ Finset.univ.erase j, e c = ∑ c ∈ Finset.univ.erase j, s c :=
            Finset.sum_congr rfl fun c hc => by
              have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
              have := congrArg (fun f : Fin r →₀ ℕ => f c) h
              simpa [Finsupp.coe_update, Function.update_apply, hcj] using this
          have hadd := Finset.add_sum_erase Finset.univ (fun c => e c) (Finset.mem_univ j)
          rw [hdeg, her] at hadd
          simp only [e₀, Finsupp.coe_update, Function.update_self]; omega
        · have := congrArg (fun f : Fin r →₀ ℕ => f b) h
          simpa [e₀, Finsupp.coe_update, Function.update_apply, hbj] using this
      · rintro ⟨rfl, rfl⟩
        ext b; by_cases hbj : b = j <;> simp [e₀, hbj]
    by_cases he₀ : e₀ ∈ F.support
    · rw [Finset.sum_eq_single e₀
        (fun e he hne => Finset.sum_eq_zero fun n _ =>
          if_neg (fun h => hne ((hupd_eq e he n).mp h).1))
        (fun h => absurd he₀ h)]
      by_cases hns : s j ∈ (F.coeff e₀).support
      · rw [Finset.sum_eq_single (s j)
          (fun n _ hnn => if_neg (fun h => hnn ((hupd_eq e₀ he₀ n).mp h).2))
          (fun h => absurd hns h),
          if_pos ((hupd_eq e₀ he₀ (s j)).mpr ⟨rfl, rfl⟩)]
      · rw [Finset.sum_eq_zero fun n hn =>
          if_neg (fun h => hns (((hupd_eq e₀ he₀ n).mp h).2 ▸ hn))]
        exact (Polynomial.notMem_support_iff.mp hns).symm
    · rw [Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun n _ =>
        if_neg (fun h => he₀ (((hupd_eq e he n).mp h).1 ▸ he))]
      have hfe0 : F.coeff e₀ = 0 := Finsupp.notMem_support_iff.mp he₀
      rw [hfe0, Polynomial.coeff_zero]
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun n _ => if_neg fun h => hle ?_
    have hdeg : ∑ b : Fin r, e b = d := by
      have := hF (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
    have her : ∑ c ∈ Finset.univ.erase j, s c = ∑ c ∈ Finset.univ.erase j, e c :=
      Finset.sum_congr rfl fun c hc => by
        have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
        have := congrArg (fun f : Fin r →₀ ℕ => f c) h
        exact (by simpa [Finsupp.coe_update, Function.update_apply, hcj] using this : e c =
          s c).symm
    rw [her, ← hdeg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma chartPoly_injective_of_isHomogeneous {k : Type} [Field k] {r d : ℕ} (j : Fin r)
    {F G : MvPolynomial (Fin r) (Polynomial k)}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (heq : chartPoly j F = chartPoly j G) : F = G := by
  classical
  ext e n
  by_cases hdeg : ∑ b : Fin r, e b = d
  · let s : Fin r →₀ ℕ := e.update j n
    have her : ∑ b ∈ Finset.univ.erase j, s b = ∑ b ∈ Finset.univ.erase j, e b :=
      Finset.sum_congr rfl fun b hb => by
        simp [s, Function.update_of_ne (Finset.mem_erase.mp hb).1]
    have hadd := Finset.add_sum_erase Finset.univ (fun b => e b) (Finset.mem_univ j)
    have hle : ∑ b ∈ Finset.univ.erase j, s b ≤ d := by rw [her]; omega
    have hback : s.update j (d - ∑ b ∈ Finset.univ.erase j, s b) = e := by
      ext b; by_cases hbj : b = j
      · rw [hbj]; simp only [Finsupp.coe_update, Function.update_self]; omega
      · simp [s, Function.update_of_ne hbj]
    have hsj : s j = n := by simp [s]
    have hc := congrArg (MvPolynomial.coeff s) heq
    rwa [chartPoly_coeff_of_isHomogeneous j hF, chartPoly_coeff_of_isHomogeneous j hG,
      if_pos hle, if_pos hle, hback, hsj] at hc
  · have hF0 : F.coeff e = 0 := by
      by_contra hnz
      have := hF hnz; rw [Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ => by simp)] at this; simp only [Pi.one_apply, smul_eq_mul,
        mul_one] at this
      exact hdeg this
    have hG0 : G.coeff e = 0 := by
      by_contra hnz
      have := hG hnz; rw [Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ => by simp)] at this; simp only [Pi.one_apply, smul_eq_mul,
        mul_one] at this
      exact hdeg this
    rw [hF0, hG0]

lemma chartPoly_ne_zero_of_isHomogeneous {k : Type} [Field k] {r d : ℕ} (j : Fin r)
    {F : MvPolynomial (Fin r) (Polynomial k)} (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    chartPoly j F ≠ 0 := fun h0 =>
  hne (chartPoly_injective_of_isHomogeneous j hF (MvPolynomial.isHomogeneous_zero _ _ d)
    (h0.trans (chartPolyHom j).map_zero.symm))

lemma eq_C_mul_X_pow_of_chartPoly_eq_C {k : Type} [Field k] {r d : ℕ} (j : Fin r)
    {F : MvPolynomial (Fin r) (Polynomial k)} (hF : F.IsHomogeneous d) (c : k)
    (hc : chartPoly j F = MvPolynomial.C c) :
    F = MvPolynomial.C (Polynomial.C c) * MvPolynomial.X j ^ d := by
  refine chartPoly_injective_of_isHomogeneous j hF ?_ ?_
  · simpa using (MvPolynomial.isHomogeneous_C (Fin r) (Polynomial.C c)).mul
      ((MvPolynomial.isHomogeneous_X (Polynomial k) j).pow d)
  · rw [hc]; simp [chartPoly]

/-- Fiberwise degree-`d` homogenization of `g ∈ k[X₀, …, X_{r-1}]` with respect to chart `j`. -/
noncomputable def homogPoly {k : Type} [Field k] {r : ℕ} (j : Fin r) (d : ℕ)
    (g : MvPolynomial (Fin r) k) : MvPolynomial (Fin r) (Polynomial k) := by
  classical
  exact ∑ s ∈ g.support,
    MvPolynomial.monomial (s.update j (d - ∑ b ∈ Finset.univ.erase j, s b))
      (Polynomial.monomial (s j) (g.coeff s))

lemma homogPoly_spec {k : Type} [Field k] {r : ℕ} (j : Fin r) (d : ℕ)
    (g : MvPolynomial (Fin r) k)
    (hdeg : ∀ s ∈ g.support, ∑ b ∈ Finset.univ.erase j, s b ≤ d) :
    (homogPoly j d g).IsHomogeneous d ∧ chartPoly j (homogPoly j d g) = g := by
  classical
  have hhom : (homogPoly j d g).IsHomogeneous d := by
    dsimp [homogPoly]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
    by_cases hcs0 : g.coeff s = 0
    · simp [hcs0, MvPolynomial.isHomogeneous_zero]
    · have hmnz : Polynomial.monomial (s j) (g.coeff s) ≠ 0 :=
        fun h => hcs0 (by simpa using congrArg (fun p : Polynomial k => p.coeff (s j)) h)
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hle := hdeg s hs
      have her : ∑ b ∈ Finset.univ.erase j,
          (s.update j (d - ∑ c ∈ Finset.univ.erase j, s c)) b =
          ∑ b ∈ Finset.univ.erase j, s b :=
        Finset.sum_congr rfl fun b hb => by
          simp only [Finsupp.coe_update, Function.update_of_ne (Finset.mem_erase.mp hb).1]
      rw [her]; simp only [Finsupp.coe_update, Function.update_self]; omega
  refine ⟨hhom, ?_⟩
  dsimp [homogPoly]; rw [chartPoly_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chartPoly, MvPolynomial.eval₂Hom_monomial]
  have hb : Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j)
      (Polynomial.monomial (s j) (g.coeff s)) =
      MvPolynomial.C (g.coeff s) * MvPolynomial.X j ^ s j := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
  rw [hb, MvPolynomial.monomial_eq, mul_assoc]
  congr 1
  simp only [Finsupp.prod]
  let t := s.update j (d - ∑ b ∈ Finset.univ.erase j, s b)
  change MvPolynomial.X j ^ s j *
    ∏ b ∈ t.support, (if b = j then (1 : MvPolynomial (Fin r) k) else MvPolynomial.X b) ^ t b =
    ∏ b ∈ s.support, MvPolynomial.X b ^ s b
  have h1 : ∏ b ∈ t.support,
      (if b = j then (1 : MvPolynomial (Fin r) k) else MvPolynomial.X b) ^ t b =
      ∏ b ∈ s.support.erase j, MvPolynomial.X b ^ s b := by
    rw [← Finset.prod_subset (s₁ := t.support.erase j) (Finset.erase_subset _ _)
      (fun b hb hnb => by
        have hbj : b = j := by by_contra h; exact hnb (Finset.mem_erase.mpr ⟨h, hb⟩)
        simp [hbj])]
    have hset : t.support.erase j = s.support.erase j := by
      ext b; simp only [Finset.mem_erase, Finsupp.mem_support_iff, t, Finsupp.coe_update]
      by_cases hbj : b = j <;> simp [hbj]
    rw [hset]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hne : b ≠ j := (Finset.mem_erase.mp hb).1
    have ht : t b = s b := by simp [t, Function.update_of_ne hne]
    rw [if_neg hne, ht]
  rw [h1]
  by_cases hjs : j ∈ s.support
  · exact Finset.mul_prod_erase s.support (fun b => MvPolynomial.X b ^ s b) hjs
  · rw [Finsupp.notMem_support_iff.mp hjs, pow_zero, one_mul, Finset.erase_eq_of_notMem hjs]

/-- Fiber degree upper bound for any `g ∈ k[X₀, …, X_{r-1}]`. -/
noncomputable def fibDeg {k : Type} [Field k] {r : ℕ} (j : Fin r)
    (g : MvPolynomial (Fin r) k) : ℕ := by
  classical
  exact g.support.sup fun s => ∑ b ∈ Finset.univ.erase j, s b

lemma le_fibDeg {k : Type} [Field k] {r : ℕ} (j : Fin r) (g : MvPolynomial (Fin r) k) :
    ∀ s ∈ g.support, ∑ b ∈ Finset.univ.erase j, s b ≤ fibDeg j g := fun s hs => by
  classical
  exact Finset.le_sup (f := fun s : Fin r →₀ ℕ => ∑ b ∈ Finset.univ.erase j, s b) hs

/-- Changing homogeneous coordinates +
  affine charts under any evaluation into a commutative ring! -/
lemma chartPoly_change_eval {k S : Type} [Field k] [CommRing S] {r d : ℕ}
    (ιk : k →+* S) (M : Matrix (Fin r) (Fin r) (Polynomial k))
    {F : MvPolynomial (Fin r) (Polynomial k)} (hF : F.IsHomogeneous d)
    (i j : Fin r) (tS : S) (v : Fin r → S) (hvi : v i = 1)
    (uZ : Sˣ) (huZ : uZ.val = ∑ c : Fin r, Polynomial.eval₂ ιk tS (M j c) * v c) :
    let Z : Fin r → S := fun a => ∑ c : Fin r, Polynomial.eval₂ ιk tS (M a c) * v c
    uZ.val ^ d *
      MvPolynomial.eval₂ ιk (fun a => if a = j then tS else Z a * (uZ⁻¹).val) (chartPoly j F) =
    MvPolynomial.eval₂ ιk (fun c => if c = i then tS else v c)
      (chartPoly i (fiberTransPoly M F)) := by
  classical
  intro Z
  let evP : Polynomial k →+* S := Polynomial.eval₂RingHom ιk tS
  have hev1 : (MvPolynomial.eval₂Hom ιk (fun a => if a = j then tS else Z a * (uZ⁻¹).val)).comp
      (chartPolyHom j) = MvPolynomial.eval₂Hom evP (fun a => Z a * (uZ⁻¹).val) := by
    refine MvPolynomial.ringHom_ext'
      (Polynomial.ringHom_ext' (RingHom.ext fun c => by simp [chartPolyHom, evP])
        (by simp [chartPolyHom, evP]))
      (fun a => by
        simp only [RingHom.comp_apply, chartPolyHom, MvPolynomial.eval₂Hom_X']
        by_cases haj : a = j
        · rw [haj, if_pos rfl, map_one]
          rw [show Z j = uZ.val from huZ.symm, Units.mul_inv]
        · rw [if_neg haj, MvPolynomial.eval₂Hom_X', if_neg haj])
  have hev2 : ((MvPolynomial.eval₂Hom ιk (fun c => if c = i then tS else v c)).comp
      (chartPolyHom i)).comp (fiberTransPoly M) = MvPolynomial.eval₂Hom evP Z := by
    have hci : (MvPolynomial.eval₂Hom ιk (fun c => if c = i then tS else v c)).comp
        (chartPolyHom i) = MvPolynomial.eval₂Hom evP v :=
      MvPolynomial.ringHom_ext'
        (Polynomial.ringHom_ext' (RingHom.ext fun c => by simp [chartPolyHom, evP])
          (by simp [chartPolyHom, evP]))
        (fun c => by
          simp only [RingHom.comp_apply, chartPolyHom, MvPolynomial.eval₂Hom_X']
          by_cases hci' : c = i
          · rw [hci', if_pos rfl, map_one, hvi]
          · rw [if_neg hci', MvPolynomial.eval₂Hom_X', if_neg hci'])
    rw [hci]
    refine MvPolynomial.ringHom_ext' (RingHom.ext fun p => by simp [fiberTransPoly]) (fun a => ?_)
    simp [fiberTransPoly, Z, evP]
  have h1F := congrArg (fun φ => φ F) hev1
  have h2F := congrArg (fun φ => φ F) hev2
  simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom] at h1F h2F
  change MvPolynomial.eval₂ ιk _ (chartPoly j F) = _ at h1F
  change MvPolynomial.eval₂ ιk _ (chartPoly i (fiberTransPoly M F)) = _ at h2F
  rw [h1F, h2F]
  conv_lhs => rw [F.as_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  conv_rhs => rw [F.as_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ a : Fin r, e a = d := by
    have := hF (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [MvPolynomial.eval₂_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hse : ∑ a ∈ e.support, e a = d := by
    rw [← hdeg]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
      Finsupp.notMem_support_iff.mp ha
  rw [hse]
  calc uZ.val ^ d * (evP (F.coeff e) *
        ((∏ a ∈ e.support, Z a ^ e a) * (uZ⁻¹).val ^ d))
      = evP (F.coeff e) * (∏ a ∈ e.support, Z a ^ e a) *
        (uZ.val * (uZ⁻¹).val) ^ d := by ring
    _ = evP (F.coeff e) * ∏ a ∈ e.support, Z a ^ e a := by
        rw [Units.mul_inv, one_pow, mul_one]

/-- Primality of `chartPoly j F₀` whenever the open chart `Spec (ChartRing j F₀) ↪ H` is nonempty.
  -/
lemma prime_chartPoly_of_nonempty {k : Type} [Field k] {r : ℕ}
    {E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ}
    {F₀ F₁ : MvPolynomial (Fin r) (Polynomial k)}
    {H : Scheme.{0}} [IsIntegral H] {sH : H ⟶ Spec (.of k)}
    (A : HypersurfaceAtlas E F₀ F₁ H sH) (j : Fin r)
    (hf_ne : chartPoly j F₀ ≠ 0)
    (hne : Nonempty (PrimeSpectrum (ChartRing j F₀))) :
    IsDomain (ChartRing j F₀) ∧ Prime (chartPoly j F₀) := by
  have hopen : IsOpenImmersion (A.ι false j) := A.openImm false j
  have hneS : Nonempty (Spec (.of (ChartRing j F₀))) := hne
  have hint : IsIntegral (Spec (.of (ChartRing j F₀))) :=
    isIntegral_of_isOpenImmersion (A.ι false j)
  have hdomΓ : IsDomain Γ(Spec (.of (ChartRing j F₀)), ⊤) := inferInstance
  let eR := (Scheme.ΓSpecIso (.of (ChartRing j F₀))).commRingCatIsoToRingEquiv
  have hdom : IsDomain (ChartRing j F₀) :=
    Function.Injective.isDomain eR.symm.toRingHom eR.symm.injective
  have hpI : (Ideal.span {chartPoly j F₀}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  exact ⟨hdom, (Ideal.span_singleton_prime hf_ne).mp hpI⟩

/-! ### Section 4.3: Case 1 — single positive weight (`S_+.card = 1`) contradicts integrality -/

lemma case_one_pos_weight {k : Type} [Field k] [CharZero k] {r : ℕ} (hr2 : 2 ≤ r)
    {E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ}
    {F₀ F₁ : MvPolynomial (Fin r) (Polynomial k)}
    {H : Scheme.{0}} [IsIntegral H] {sH : H ⟶ Spec (.of k)}
    (A : HypersurfaceAtlas E F₀ F₁ H sH)
    (P : (Matrix (Fin r) (Fin r) (Polynomial k))ˣ)
    (F₀' : MvPolynomial (Fin r) (Polynomial k))
    (hback : F₀ = fiberTransPoly (P⁻¹).val F₀')
    (hF₀'_ne : F₀' ≠ 0) (hF₀'_hom : F₀'.IsHomogeneous r)
    (w : Fin r → ℕ) (hW2 : 2 ≤ ∑ i : Fin r, w i)
    (hwt : ∀ e ∈ F₀'.support, ∑ i : Fin r, w i ≤ ∑ i : Fin r, e i * w i)
    (hcard1 : (Finset.univ.filter (fun i : Fin r => 0 < w i)).card = 1) :
    False := by
  classical
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hcard1
  have hwi₁ : 0 < w i₁ := by
    have hm : i₁ ∈ Finset.univ.filter (fun i : Fin r => 0 < w i) := by rw [hi₁_eq]; simp
    exact (Finset.mem_filter.mp hm).2
  have hw_other : ∀ i : Fin r, i ≠ i₁ → w i = 0 := fun i hi => by
    by_contra hnz
    have hmem : i ∈ Finset.univ.filter (fun b : Fin r => 0 < w b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hnz⟩
    rw [hi₁_eq, Finset.mem_singleton] at hmem; exact hi hmem
  have hW_eq : ∑ i : Fin r, w i = w i₁ :=
    Finset.sum_eq_single i₁ (fun i _ hi => hw_other i hi) (by simp)
  -- Every `e ∈ F₀'.support` has `1 ≤ e i₁`:
  have hei₁ : ∀ e ∈ F₀'.support, 1 ≤ e i₁ := fun e he => by
    have h1 := hwt e he
    rw [hW_eq, Finset.sum_eq_single i₁ (fun i _ hi => by rw [hw_other i hi, mul_zero])
      (by simp)] at h1
    by_contra h0
    have hz : e i₁ = 0 := by omega
    rw [hz, zero_mul] at h1; omega
  -- Factor `F₀' = X i₁ * Q₀'` with `Q₀' ≠ 0` and `Q₀'.IsHomogeneous (r - 1)`:
  let Q₀' : MvPolynomial (Fin r) (Polynomial k) :=
    ∑ e ∈ F₀'.support, MvPolynomial.monomial (e - Finsupp.single i₁ 1) (F₀'.coeff e)
  have hfactor' : F₀' = MvPolynomial.X i₁ * Q₀' := by
    conv_lhs => rw [F₀'.as_sum]
    dsimp [Q₀']; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hge := hei₁ e he
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun u => MvPolynomial.monomial u (F₀'.coeff e)) (Finsupp.ext fun b => ?_)
    by_cases hb : b = i₁
    · rw [hb]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [hb]
  have hQ₀'_hom : Q₀'.IsHomogeneous (r - 1) := by
    dsimp [Q₀']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have hge := hei₁ e he
    have hdeg : ∑ b : Fin r, e b = r := by
      have := hF₀'_hom (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    rw [Finsupp.degree_eq_sum]
    have hsub : ∑ b : Fin r, (e - Finsupp.single i₁ (1 : ℕ)) b = (∑ b : Fin r, e b) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase Finset.univ (fun b => e b) (Finset.mem_univ i₁)]
      have her : ∑ b ∈ Finset.univ.erase i₁, (e - Finsupp.single i₁ (1 : ℕ)) b =
          ∑ b ∈ Finset.univ.erase i₁, e b :=
        Finset.sum_congr rfl fun b hb => by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hb).1,
            Nat.sub_zero]
      rw [her, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [hsub, hdeg]
  let L₁ := fiberTransPoly (P⁻¹).val (MvPolynomial.X i₁)
  let G₀ := fiberTransPoly (P⁻¹).val Q₀'
  have hF₀_fac : F₀ = L₁ * G₀ := by rw [hback, hfactor',
    RingHom.map_mul (fiberTransPoly (P⁻¹).val)]
  have hF₀_ne : F₀ ≠ 0 := fun h0 =>
    hF₀'_ne (by have hi := fiberTransPoly_apply_inv P⁻¹ F₀'; rw [inv_inv] at hi; rw [← hi,
      ← hback, h0, map_zero])
  have hF₀_hom : F₀.IsHomogeneous r := by
    rw [hback]; exact fiberTransPoly_isHomogeneous _ hF₀'_hom
  have hL₁_hom : L₁.IsHomogeneous 1 :=
    fiberTransPoly_isHomogeneous _ (MvPolynomial.isHomogeneous_X _ i₁)
  have hG₀_hom : G₀.IsHomogeneous (r - 1) := fiberTransPoly_isHomogeneous _ hQ₀'_hom
  have hG₀_ne : G₀ ≠ 0 := fun h0 => hF₀_ne (by rw [hF₀_fac, h0, mul_zero])
  -- Pick `t₀ : k` where some coefficient of `G₀` does not vanish:
  obtain ⟨eG, heG⟩ := MvPolynomial.support_nonempty.mpr hG₀_ne
  have hpG_ne : G₀.coeff eG ≠ 0 := MvPolynomial.mem_support_iff.mp heG
  have ht₀_ex : ∃ t₀ : k, (G₀.coeff eG).eval t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hfin : (G₀.coeff eG).roots.toFinset.card < ((G₀.coeff eG).natDegree + 2) :=
      lt_of_le_of_lt (Multiset.toFinset_card_le _)
        (lt_of_le_of_lt (Polynomial.card_roots' _) (by omega))
    let S : Finset k := (Finset.range ((G₀.coeff eG).natDegree + 2)).image (fun n : ℕ => (n : k))
    have hScard : S.card = (G₀.coeff eG).natDegree + 2 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : S ⊆ (G₀.coeff eG).roots.toFinset := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG_ne).mpr (hall x))
    exact not_lt_of_ge (hScard ▸ Finset.card_le_card hsub) hfin
  obtain ⟨t₀, ht₀⟩ := ht₀_ex
  -- `v b := ((P⁻¹).val i₁ b).eval t₀` is nonzero because `(P⁻¹).val * P.val = 1`!
  let v : Fin r → k := fun b => ((P⁻¹).val i₁ b).eval t₀
  have hv_ex : ∃ b₀ : Fin r, v b₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := congrArg (fun M : Matrix (Fin r) (Fin r) (Polynomial k) => (M i₁ i₁).eval t₀)
      P.inv_mul
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_one] at h1
    simp only [show ∀ x : Fin r, ((P⁻¹).val i₁ x).eval t₀ = 0 from hall, zero_mul,
      Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨b₀, hb₀⟩ := hv_ex
  -- Since `2 ≤ r`, pick `j ≠ b₀` and build a nonzero `x : Fin r → k` with `∑ b, v b * x b = 0`:
  have hj_ex : ∃ j : Fin r, j ≠ b₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin r) = b₀
    · exact ⟨⟨1, by omega⟩, fun h1 => by have := h0.trans h1.symm; simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨j, hjb₀⟩ := hj_ex
  let x : Fin r → k := fun b =>
    if b = j then 1 else if b = b₀ then -(v j * (v b₀)⁻¹) else 0
  have hvx : ∑ b : Fin r, v b * x b = 0 := by
    rw [← Finset.sum_subset (s₁ := {j, b₀}) (Finset.subset_univ _) (fun b _ hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [x, hb.1, hb.2]), Finset.sum_pair hjb₀]
    simp only [x, ↓reduceIte, if_neg hjb₀.symm, mul_one, mul_neg]
    rw [show v b₀ * (v j * (v b₀)⁻¹) = v j * (v b₀ * (v b₀)⁻¹) by ring,
      mul_inv_cancel₀ hb₀, mul_one, add_neg_cancel]
  -- Point `pt` in chart `j` vanishes on `chartPoly j L₁`, hence on `chartPoly j F₀`!
  let pt : Fin r → k := fun b => if b = j then t₀ else x b
  have hL₁_pt : MvPolynomial.eval pt (chartPoly j L₁) = 0 := by
    have hL₁_eq : L₁ = ∑ b : Fin r, MvPolynomial.C ((P⁻¹).val i₁ b) * MvPolynomial.X b := by
      simp [L₁, fiberTransPoly]
    rw [hL₁_eq, chartPoly_sum, map_sum]
    have hterm : ∀ b : Fin r,
        MvPolynomial.eval pt (chartPoly j (MvPolynomial.C ((P⁻¹).val i₁ b) * MvPolynomial.X b)) =
          v b * x b := fun b => by
      rw [chartPoly_mul, map_mul]
      have hc : MvPolynomial.eval pt (chartPoly j (MvPolynomial.C ((P⁻¹).val i₁ b))) = v b := by
        simp only [chartPoly, MvPolynomial.eval₂Hom_C]
        change ((MvPolynomial.eval pt).comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X
          j)))
            ((P⁻¹).val i₁ b) = Polynomial.evalRingHom t₀ ((P⁻¹).val i₁ b)
        refine congrArg (fun φ : Polynomial k →+* k => φ ((P⁻¹).val i₁ b))
          (Polynomial.ringHom_ext' (RingHom.ext fun c => by simp) (by simp [pt]))
      rw [hc]; congr 1
      simp only [chartPoly, MvPolynomial.eval₂Hom_X']
      by_cases hbj : b = j
      · rw [hbj, if_pos rfl, map_one]; simp [x]
      · rw [if_neg hbj, MvPolynomial.eval_X]; simp [pt, hbj]
    simp only [hterm]; exact hvx
  have hF₀_pt : MvPolynomial.eval pt (chartPoly j F₀) = 0 := by
    rw [hF₀_fac, chartPoly_mul, map_mul, hL₁_pt, zero_mul]
  -- Construct a prime ideal of `ChartRing j F₀` (kernel of `eval pt`)!
  have hspec_of_pt : ∀ (i : Fin r) (q : Fin r → k),
      MvPolynomial.eval q (chartPoly i F₀) = 0 →
      Nonempty (PrimeSpectrum (ChartRing i F₀)) := fun i q hq => by
    let ψ : ChartRing i F₀ →+* k := Ideal.Quotient.lift _ (MvPolynomial.eval q)
      (fun g hg => by
        rw [Ideal.mem_span_singleton] at hg; rcases hg with ⟨u, rfl⟩
        change MvPolynomial.eval q _ = 0; rw [map_mul, hq, zero_mul])
    exact ⟨PrimeSpectrum.comap ψ ⟨⊥, Ideal.isPrime_bot⟩⟩
  have hprim_j : Prime (chartPoly j F₀) :=
    (prime_chartPoly_of_nonempty A j
      (chartPoly_ne_zero_of_isHomogeneous j hF₀_hom hF₀_ne)
      (hspec_of_pt j pt hF₀_pt)).2
  have hL₁_nunit : ¬ IsUnit (chartPoly j L₁) := fun hu => by
    rcases hu with ⟨u, hu⟩
    have := congrArg (MvPolynomial.eval pt) u.val_inv
    rw [map_mul, map_one, hu, hL₁_pt, zero_mul] at this
    exact zero_ne_one this
  have hG₀_unit : IsUnit (chartPoly j G₀) :=
    (hprim_j.irreducible.isUnit_or_isUnit (by rw [hF₀_fac,
      chartPoly_mul _])).resolve_left hL₁_nunit
  have hmv_unit : ∀ {g : MvPolynomial (Fin r) k}, IsUnit g → ∃ c : k, c ≠ 0 ∧ g =
    MvPolynomial.C c := by
    intro g ⟨u, hu⟩
    have hd : u.val.totalDegree = 0 := by
      have := congrArg MvPolynomial.totalDegree (Units.mul_inv u)
      have hmul_td := MvPolynomial.totalDegree_mul_of_isDomain (f := u.val) (g :=
        (u⁻¹).val) u.ne_zero (u⁻¹).ne_zero
      rw [hmul_td,
        MvPolynomial.totalDegree_one] at this
      omega
    have heq : u.val = MvPolynomial.C (MvPolynomial.constantCoeff u.val) :=
      (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hd
    refine ⟨MvPolynomial.constantCoeff u.val, fun h0 => u.ne_zero (heq.trans (by simp [h0])),
      hu.symm.trans heq⟩
  obtain ⟨cG, hcG, hcG_eq⟩ := hmv_unit hG₀_unit
  have hG₀_form : G₀ = MvPolynomial.C (Polynomial.C cG) * MvPolynomial.X j ^ (r - 1) :=
    eq_C_mul_X_pow_of_chartPoly_eq_C j hG₀_hom cG hcG_eq
  -- Now work in chart `b₀` (`b₀ ≠ j`, `r - 1 ≥ 1`): `pt' := fun b => if b = b₀ then t₀ else 0`!
  let pt' : Fin r → k := fun b => if b = b₀ then t₀ else 0
  have hG₀_pt' : MvPolynomial.eval pt' (chartPoly b₀ G₀) = 0 := by
    rw [hG₀_form, chartPoly_mul b₀, chartPoly_pow b₀, map_mul, map_pow]
    have hxj : MvPolynomial.eval pt' (chartPoly b₀ (MvPolynomial.X j)) = 0 := by
      simp [chartPoly, hjb₀, pt']
    rw [hxj, zero_pow (by omega), mul_zero]
  have hF₀_pt' : MvPolynomial.eval pt' (chartPoly b₀ F₀) = 0 := by
    rw [hF₀_fac, chartPoly_mul, map_mul, hG₀_pt', mul_zero]
  have hprim_b₀ : Prime (chartPoly b₀ F₀) :=
    (prime_chartPoly_of_nonempty A b₀
      (chartPoly_ne_zero_of_isHomogeneous b₀ hF₀_hom hF₀_ne)
      (hspec_of_pt b₀ pt' hF₀_pt')).2
  have hG₀_nunit' : ¬ IsUnit (chartPoly b₀ G₀) := fun ⟨u, hu⟩ => by
    have := congrArg (MvPolynomial.eval pt') u.val_inv
    rw [map_mul, map_one, hu, hG₀_pt', zero_mul] at this
    exact zero_ne_one this
  have hL₁_unit' : IsUnit (chartPoly b₀ L₁) :=
    (hprim_b₀.irreducible.isUnit_or_isUnit (by rw [hF₀_fac,
      chartPoly_mul _])).resolve_right hG₀_nunit'
  obtain ⟨cL, hcL, hcL_eq⟩ := hmv_unit hL₁_unit'
  have hL₁_form : L₁ = MvPolynomial.C (Polynomial.C cL) * MvPolynomial.X b₀ := by
    simpa using eq_C_mul_X_pow_of_chartPoly_eq_C b₀ hL₁_hom cL hcL_eq
  -- Therefore `chartPoly j F₀ = C (cL * cG) * X b₀`, so `chartMk j F₀ (X b₀) = 0`!
  have hchart_j : chartPoly j F₀ = MvPolynomial.C (cL * cG) * MvPolynomial.X b₀ := by
    rw [hF₀_fac, hL₁_form, hG₀_form, chartPoly_mul, chartPoly_mul, chartPoly_mul, chartPoly_pow]
    have hCc : ∀ c : k,
      chartPoly j (MvPolynomial.C (Polynomial.C c) : MvPolynomial (Fin r) (Polynomial k)) =
      MvPolynomial.C c :=
      fun c => by simp [chartPoly]
    rw [hCc, hCc, show chartPoly j (MvPolynomial.X b₀) = MvPolynomial.X b₀ by simp [chartPoly,
      hjb₀.symm],
      show chartPoly j (MvPolynomial.X j) = 1 by simp [chartPoly], one_pow, mul_one, map_mul]; ring
  have hmk_zero : chartMk j F₀ (MvPolynomial.X b₀) = 0 := by
    rw [chartMk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hchart_j]
    refine ⟨MvPolynomial.C (cL * cG)⁻¹, ?_⟩
    rw [mul_comm (MvPolynomial.C (cL * cG)) _, mul_assoc, ← map_mul,
      mul_inv_cancel₀ (mul_ne_zero hcL hcG), map_one, mul_one]
  -- Yet `A.U false j` and `A.U false b₀` are two nonempty open subsets of irreducible `H`!
  obtain ⟨pj⟩ := hspec_of_pt j pt hF₀_pt
  obtain ⟨pb₀⟩ := hspec_of_pt b₀ pt' hF₀_pt'
  have hUj_ne : (A.U false j : Set H).Nonempty := by
    rw [A.range_eq false j]; exact ⟨(A.ι false j).base pj, pj, rfl⟩
  have hUb₀_ne : (A.U false b₀ : Set H).Nonempty := by
    rw [A.range_eq false b₀]; exact ⟨(A.ι false b₀).base pb₀, pb₀, rfl⟩
  obtain ⟨z, hzj, hzb₀⟩ := nonempty_preirreducible_inter
    (A.U false j).isOpen (A.U false b₀).isOpen hUj_ne hUb₀_ne
  have hzj' : z ∈ Set.range (A.ι false j) := by rw [← A.range_eq false j]; exact hzj
  rcases hzj' with ⟨pz, rfl⟩
  have hpre : pz ∈ ((A.ι false j) ⁻¹ᵁ A.U false b₀).1 := hzb₀
  rw [congrArg TopologicalSpace.Opens.carrier (A.sameOverlap false j b₀ hjb₀).1] at hpre
  change chartMk j F₀ (MvPolynomial.X b₀) ∉ pz.asIdeal at hpre
  rw [hmk_zero] at hpre
  exact hpre pz.asIdeal.zero_mem

/-! ### Section 4.4: Univariate isolation + 12-line pseudo-division kernel generator -/

def finPredNe {m : ℕ} (j₁ c : Fin (m + 1)) (hc : c ≠ j₁) : Fin m :=
  if h : c.val < j₁.val then ⟨c.val, by omega⟩
  else ⟨c.val - 1, by have := Fin.val_ne_of_ne hc; omega⟩

lemma succAbove_finPredNe {m : ℕ} (j₁ c : Fin (m + 1)) (hc : c ≠ j₁) :
    j₁.succAbove (finPredNe j₁ c hc) = c := by
  have hne : c.val ≠ j₁.val := Fin.val_ne_of_ne hc
  apply Fin.ext
  by_cases h : c.val < j₁.val
  · have h1 : finPredNe j₁ c hc = ⟨c.val, by omega⟩ := dif_pos h
    rw [h1]
    have hlt : (⟨c.val, by omega⟩ : Fin m).castSucc < j₁ := Fin.lt_def.mpr h
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  · have h1 : finPredNe j₁ c hc = ⟨c.val - 1, by omega⟩ := dif_neg h
    rw [h1]
    have hle : j₁ ≤ (⟨c.val - 1, by omega⟩ : Fin m).castSucc :=
      Fin.le_def.mpr (by change j₁.val ≤ c.val - 1; omega)
    rw [Fin.succAbove_of_le_castSucc _ _ hle]; change (c.val - 1) + 1 = c.val; omega

lemma finPredNe_succAbove {m : ℕ} (j₁ : Fin (m + 1)) (l : Fin m) :
    finPredNe j₁ (j₁.succAbove l) (j₁.succAbove_ne l) = l :=
  Fin.succAbove_right_injective ((succAbove_finPredNe j₁ _ _))

noncomputable def isolateVar {k : Type} [Field k] {m : ℕ} (j₁ : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin m) k) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun c : Fin (m + 1) =>
      if hc : c = j₁ then Polynomial.X
      else Polynomial.C (MvPolynomial.X (finPredNe j₁ c hc)))
    (Polynomial.aevalTower (MvPolynomial.aeval fun l : Fin m => MvPolynomial.X (j₁.succAbove l))
      (MvPolynomial.X j₁))
    (AlgHom.ext fun P => by
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ h₁ h₂ =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | monomial n u =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, Polynomial.aevalTower_C, Polynomial.aevalTower_X,
          MvPolynomial.aeval_X]
        simp only [↓reduceDIte]
        refine congrArg (· * Polynomial.X ^ n) ?_
        induction u using MvPolynomial.induction_on with
        | C c => simp
        | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
        | mul_X u₁ l ih =>
          rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
            dif_neg (j₁.succAbove_ne l), finPredNe_succAbove])
    (MvPolynomial.algHom_ext fun c => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
      by_cases hc : c = j₁
      · subst hc; rw [dif_pos rfl, Polynomial.aevalTower_X]
      · rw [dif_neg hc, Polynomial.aevalTower_C, MvPolynomial.aeval_X,
          succAbove_finPredNe])

lemma exists_prime_kernel_gen {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {m : ℕ} (j₁ : Fin (m + 1))
    (φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] R)
    (hbase_inj : ∀ u : MvPolynomial (Fin m) k,
      φ' ((isolateVar j₁).symm (Polynomial.C u)) = 0 → u = 0)
    (f' : MvPolynomial (Fin (m + 1)) k) (hf'_ne : f' ≠ 0) (hf'_zero : φ' f' = 0) :
    ∃ p' : MvPolynomial (Fin (m + 1)) k,
      Prime p' ∧ φ' p' = 0 ∧ ∀ g' : MvPolynomial (Fin (m + 1)) k, φ' g' = 0 → p' ∣ g' := by
  classical
  let B₀ := MvPolynomial (Fin m) k
  have hex_deg : ∃ d : ℕ, ∃ h : MvPolynomial (Fin (m + 1)) k,
      h ≠ 0 ∧ φ' h = 0 ∧ (isolateVar j₁ h).natDegree = d :=
    ⟨(isolateVar j₁ f').natDegree, f', hf'_ne, hf'_zero, rfl⟩
  let dp : ℕ := Nat.find hex_deg
  obtain ⟨h₀, hh₀_ne, hh₀_zero, hh₀_deg⟩ := Nat.find_spec hex_deg
  have hmin : ∀ h : MvPolynomial (Fin (m + 1)) k,
      h ≠ 0 → φ' h = 0 → dp ≤ (isolateVar j₁ h).natDegree :=
    fun h h1 h2 => Nat.find_min' hex_deg ⟨h, h1, h2, rfl⟩
  -- Extract an irreducible (hence prime!) factor `p'` of `h₀` with `φ' p' = 0`:
  have hex_irr : ∀ h : MvPolynomial (Fin (m + 1)) k, h ≠ 0 → φ' h = 0 →
      ∃ p : MvPolynomial (Fin (m + 1)) k, Irreducible p ∧ p ∣ h ∧ φ' p = 0 := by
    intro h
    refine WfDvdMonoid.induction_on_irreducible h (fun h0 => absurd rfl h0)
      (fun {a} hu _ hφ => by
        rcases hu with ⟨u, rfl⟩
        have := congrArg φ' u.val_inv
        rw [map_mul, hφ, zero_mul, map_one] at this
        exact absurd this zero_ne_one)
      (fun a p ha hp ih _ hφ => by
        rcases mul_eq_zero.mp (map_mul φ' p a ▸ hφ) with hpa | haa
        · exact ⟨p, hp, dvd_mul_right p a, hpa⟩
        · obtain ⟨q, hq1, hq2, hq3⟩ := ih ha haa
          exact ⟨q, hq1, dvd_mul_of_dvd_right hq2 p, hq3⟩)
  obtain ⟨p', hp'_irr, hp'_dvd, hp'_zero⟩ := hex_irr h₀ hh₀_ne hh₀_zero
  have hp'_ne : p' ≠ 0 := hp'_irr.ne_zero
  let P₀ : Polynomial B₀ := isolateVar j₁ p'
  have hP₀_symm : (isolateVar j₁).symm P₀ = p' := (isolateVar j₁).symm_apply_apply p'
  have hP₀_ne : P₀ ≠ 0 := fun h => hp'_ne ((isolateVar j₁).injective (h.trans (map_zero _).symm))
  have hP₀_deg : P₀.natDegree = dp := by
    apply le_antisymm
    · have hh₀_deg' : (isolateVar j₁ h₀).natDegree = dp := hh₀_deg
      rw [← hh₀_deg']
      rcases hp'_dvd with ⟨q', hq'⟩
      exact Polynomial.natDegree_le_of_dvd
        ⟨isolateVar j₁ q', by change isolateVar j₁ h₀ = _; rw [hq', map_mul]⟩
        (fun h => hh₀_ne ((isolateVar j₁).injective (h.trans (map_zero _).symm)))
    · exact hmin p' hp'_ne hp'_zero
  have hdp_pos : 1 ≤ dp := by
    by_contra h0
    have hd0 : P₀.natDegree = 0 := by omega
    have hC : P₀ = Polynomial.C (P₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : P₀.coeff 0 = 0 := hbase_inj (P₀.coeff 0) (by
      have h1 : (isolateVar j₁).symm (Polynomial.C (P₀.coeff 0)) = p' := by
        rw [← hP₀_symm, ← hC]
      rw [h1]; exact hp'_zero)
    exact hP₀_ne (hC.trans (by simp [hc0]))
  let lc : B₀ := P₀.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  -- Pseudo-division by `P₀` in `Polynomial B₀`:
  have hpseudo : ∀ (K : ℕ) (G : Polynomial B₀), G = 0 ∨ G.natDegree ≤ K →
      ∃ (N : ℕ) (Q R₀ : Polynomial B₀),
        Polynomial.C lc ^ N * G = Q * P₀ + R₀ ∧ (R₀ = 0 ∨ R₀.natDegree < dp) := by
    intro K; induction K using Nat.strong_induction_on with
    | h K ih =>
      intro G hGK
      by_cases hG0 : G = 0
      · exact ⟨0, 0, 0, by simp [hG0], Or.inl rfl⟩
      · have hle : G.natDegree ≤ K := hGK.resolve_left hG0
        by_cases hlt : G.natDegree < dp
        · exact ⟨0, 0, G, by simp, Or.inr hlt⟩
        · let G₁ : Polynomial B₀ :=
            Polynomial.C lc * G -
              Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - dp) * P₀
          have hG₁_lt : G₁ = 0 ∨ G₁.natDegree < G.natDegree := by
            by_cases h1 : G₁ = 0
            · exact Or.inl h1
            · right
              refine lt_of_le_of_ne (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
                (fun heq => Polynomial.leadingCoeff_ne_zero.mpr h1 ?_)
              · simp only [G₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                  mul_assoc, Polynomial.coeff_X_pow_mul']
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, mul_zero,
                  if_pos (by omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP₀_deg]; omega),
                  mul_zero, sub_self]
              · rw [Polynomial.leadingCoeff, heq]
                simp only [G₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                  mul_assoc, Polynomial.coeff_X_pow_mul', if_pos (show G.natDegree -
                    dp ≤ G.natDegree by omega),
                  show G.natDegree - (G.natDegree - dp) = P₀.natDegree by omega]
                change lc * G.leadingCoeff - G.leadingCoeff * lc = 0; ring
          rcases hG₁_lt with h1 | h1
          · refine ⟨1, Polynomial.C G.leadingCoeff * Polynomial.X ^ (G.natDegree - dp), 0, ?_,
              Or.inl rfl⟩
            rw [pow_one, add_zero, sub_eq_zero.mp h1]
          · obtain ⟨N₁, Q₁, R₀, hdiv, hR⟩ := ih G₁.natDegree (by omega) G₁ (Or.inr le_rfl)
            refine ⟨N₁ + 1,
              Q₁ + Polynomial.C lc ^ N₁ * Polynomial.C G.leadingCoeff *
                Polynomial.X ^ (G.natDegree - dp), R₀, ?_, hR⟩
            have : Polynomial.C lc ^ N₁ * G₁ =
                Polynomial.C lc ^ (N₁ + 1) * G -
                  Polynomial.C lc ^ N₁ * Polynomial.C G.leadingCoeff *
                    Polynomial.X ^ (G.natDegree - dp) * P₀ := by
              dsimp [G₁]; rw [pow_succ]; ring
            rw [this] at hdiv
            calc Polynomial.C lc ^ (N₁ + 1) * G
                = (Polynomial.C lc ^ (N₁ + 1) * G -
                    Polynomial.C lc ^ N₁ * Polynomial.C G.leadingCoeff *
                      Polynomial.X ^ (G.natDegree - dp) * P₀) +
                  Polynomial.C lc ^ N₁ * Polynomial.C G.leadingCoeff *
                    Polynomial.X ^ (G.natDegree - dp) * P₀ := by ring
              _ = _ := by rw [hdiv]; ring
  have hp'_prime : Prime p' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
  refine ⟨p', hp'_prime, hp'_zero, fun g' hg' => ?_⟩
  obtain ⟨N, Q, R₀, hdiv, hR⟩ := hpseudo (isolateVar j₁ g').natDegree (isolateVar j₁ g')
    (Or.inr le_rfl)
  have hR0 : R₀ = 0 := by
    have hev := congrArg (fun H => φ' ((isolateVar j₁).symm H)) hdiv
    simp only [map_mul, map_add, map_pow, AlgEquiv.symm_apply_apply, hP₀_symm, hg', hp'_zero,
      mul_zero, zero_add] at hev
    by_contra hne
    have hne' : (isolateVar j₁).symm R₀ ≠ 0 := fun h =>
      hne (by simpa using congrArg (isolateVar j₁) h)
    have hge := hmin _ hne' hev.symm
    change dp ≤ (isolateVar j₁ ((isolateVar j₁).symm R₀)).natDegree at hge
    rw [AlgEquiv.apply_symm_apply] at hge
    have := hR.resolve_left hne; omega
  rw [hR0, add_zero] at hdiv
  have hdvd_mul : p' ∣ ((isolateVar j₁).symm (Polynomial.C lc)) ^ N * g' :=
    ⟨(isolateVar j₁).symm Q, by
      have := congrArg (isolateVar j₁).symm hdiv
      simp only [map_mul, map_pow, AlgEquiv.symm_apply_apply, hP₀_symm] at this
      rw [this, mul_comm]⟩
  rcases hp'_prime.dvd_or_dvd hdvd_mul with hlc_dvd | hg_dvd
  · exfalso
    have h1 : p' ∣ (isolateVar j₁).symm (Polynomial.C lc) := hp'_prime.dvd_of_dvd_pow hlc_dvd
    rcases h1 with ⟨u, hu⟩
    have h2 : Polynomial.C lc = P₀ * isolateVar j₁ u := by
      have h' := congrArg (isolateVar j₁) hu
      rw [map_mul] at h'
      exact (AlgEquiv.apply_symm_apply (isolateVar j₁) (Polynomial.C lc)).symm.trans h'
    have hle := Polynomial.natDegree_le_of_dvd (p := P₀) (q := Polynomial.C lc) ⟨isolateVar j₁ u,
      h2⟩
      (fun h => hlc_ne (by simpa using congrArg (fun Q : Polynomial B₀ => Q.coeff 0) h))
    rw [Polynomial.natDegree_C lc, hP₀_deg] at hle; omega
  · exact hg_dvd

/-! ### Section 4.5: Cofactor & projective Jacobian determinant identities -/

lemma cofactor_chain_identity {R : Type} [CommRing R] {m : ℕ}
    (J : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (A : Matrix (Fin m) (Fin (m + 1)) R)
    (df : Fin (m + 1) → R) (h : R) (j₁ : Fin (m + 1))
    (hres : ∀ a : Fin (m + 1),
      df a * h = (-1 : R) ^ a.val *
        Matrix.det (Matrix.of fun u l : Fin m => (A * J) u (a.succAbove l))) :
    (∑ a : Fin (m + 1), J j₁ a * df a) * h =
      (-1 : R) ^ j₁.val *
        Matrix.det (Matrix.of fun u l : Fin m => A u (j₁.succAbove l)) * J.det := by
  let stack : (Fin (m + 1) → R) → Matrix (Fin m) (Fin (m + 1)) R →
      Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun row M => Matrix.of fun i a => Fin.cases (row a) (fun u => M u a) i
  have hmul : stack (fun c => if c = j₁ then 1 else 0) A * J = stack (J j₁) (A * J) := by
    ext i a
    cases i using Fin.cases <;> simp [stack, Matrix.mul_apply]
  have hlhs : (∑ a : Fin (m + 1), J j₁ a * df a) * h = (stack (J j₁) (A * J)).det := by
    rw [Finset.sum_mul, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, hres a]
    simp only [stack, Matrix.of_apply, Fin.cases_zero]
    have hsub : (stack (J j₁) (A * J)).submatrix Fin.succ a.succAbove =
        Matrix.of fun u l : Fin m => (A * J) u (a.succAbove l) := by
      ext u l; simp [stack]
    rw [hsub]; ring
  have hrhs : (stack (fun c => if c = j₁ then (1 : R) else 0) A).det =
      (-1 : R) ^ j₁.val *
        Matrix.det (Matrix.of fun u l : Fin m => A u (j₁.succAbove l)) := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single j₁
      (fun c _ hc => by simp [stack, hc]) (by simp)]
    have hsub : (stack (fun c => if c = j₁ then (1 : R) else 0) A).submatrix
        Fin.succ j₁.succAbove =
        Matrix.of fun u l : Fin m => A u (j₁.succAbove l) := by
      ext u l; simp [stack]
    rw [hsub]; simp [stack]
  rw [hlhs, ← hmul, Matrix.det_mul, hrhs]

/-- Projective Jacobian determinant identity: `Z_j^{m+1} · det(J) = det(Q)`! -/
lemma projective_jacobian_det {R : Type} [CommRing R] {m : ℕ}
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i₀ j : Fin (m + 1)) (v : Fin (m + 1) → R) (hvi₀ : v i₀ = 1)
    (uZ : Rˣ) (huZ : uZ.val = ∑ c : Fin (m + 1), Q c j * v c)
    (dZ : Fin (m + 1) → R) :
    let Z : Fin (m + 1) → R := fun a => ∑ c : Fin (m + 1), Q c a * v c
    let y : Fin (m + 1) → R := fun a => Z a * (uZ⁻¹).val
    let J : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun c a =>
      if c = i₀ then
        if a = j then 1 else (dZ a - y a * dZ j) * (uZ⁻¹).val
      else
        if a = j then 0 else (Q c a - y a * Q c j) * (uZ⁻¹).val
    uZ.val ^ (m + 1) * J.det = Q.det := by
  intro Z y J
  -- One-row shear `Lmat` with row `i₀` equal to `v` and identity elsewhere (`det = 1`):
  let Lmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun c b =>
    if c = i₀ then v b else if c = b then 1 else 0
  have hdet_shear : ∀ (idx : Fin (m + 1)) (row : Fin (m + 1) → R), row idx = 1 →
      (Matrix.of fun c b : Fin (m + 1) =>
        if c = idx then row b else if c = b then 1 else 0).det = 1 := by
    intro idx row hri
    rw [Matrix.det_apply', Finset.sum_eq_single 1
      (fun σ _ hσ => by
        have hex : ∃ c : Fin (m + 1), c ≠ idx ∧ σ c ≠ c := by
          by_contra hall; push Not at hall
          refine hσ (Equiv.ext fun c => ?_)
          by_cases hc : c = idx
          · rw [hc]; by_contra hne
            exact hne (σ.injective (hall (σ idx) hne))
          · exact hall c hc
        rcases hex with ⟨c, hci, hσc⟩
        have hne_sym : c ≠ σ.symm c := fun h => hσc (by simpa using congrArg σ h)
        rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm c))
          (by simp only [Matrix.of_apply, Equiv.apply_symm_apply, if_neg hci, if_neg hne_sym]),
          mul_zero])
      (by simp)]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Matrix.of_apply,
      Equiv.Perm.coe_one, id_eq]
    exact Finset.prod_eq_one fun c _ => by by_cases hc : c = idx <;> simp [hc, hri]
  have hLdet : Lmat.det = 1 := hdet_shear i₀ v hvi₀
  -- Scaled one-row shear `Smat` (`Rmat = uZ⁻¹ • Smat`, `Smat.det = 1`):
  let Smat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun b a =>
    if b = j then (if a = j then 1 else -y a) else if b = a then 1 else 0
  have hSdet : Smat.det = 1 := hdet_shear j (fun a => if a = j then 1 else -y a) (if_pos rfl)
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R := (uZ⁻¹).val • (Lmat * Q * Smat)
  have hM₂_det : uZ.val ^ (m + 1) * M₂.det = Q.det := by
    dsimp [M₂]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hLdet, hSdet,
      one_mul, mul_one, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  -- Show `J.det = M₂.det` via Laplace expansion!
  suffices hJM : J.det = M₂.det by rw [hJM]; exact hM₂_det
  have hLQ : ∀ c a : Fin (m + 1), (Lmat * Q) c a = if c = i₀ then Z a else Q c a := by
    intro c a; simp only [Lmat, Matrix.mul_apply, Matrix.of_apply]
    by_cases hc : c = i₀
    · simp only [hc, ↓reduceIte, Z]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    · simp [hc]
  have hM₂_entry : ∀ c a : Fin (m + 1), M₂ c a =
      if c = i₀ then (if a = j then 1 else 0)
      else if a = j then Q c j * (uZ⁻¹).val else (Q c a - y a * Q c j) * (uZ⁻¹).val := by
    intro c a
    simp only [M₂, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hLQ, Smat, Matrix.of_apply]
    by_cases ha : a = j
    · rw [ha, if_pos rfl, if_pos rfl, Finset.sum_eq_single j
        (fun b _ hb => by simp [hb]) (by simp)]
      by_cases hc : c = i₀
      · rw [hc, if_pos rfl, if_pos rfl]; simp only [↓reduceIte, mul_one]
        rw [show Z j = uZ.val from huZ.symm, Units.inv_mul]
      · simp [hc, mul_comm]
    · rw [if_neg ha, if_neg ha, ← Finset.sum_subset (s₁ := {j, a}) (Finset.subset_univ _)
        (fun b _ hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [hb.1, hb.2]), Finset.sum_pair (Ne.symm ha)]
      by_cases hc : c = i₀
      · rw [hc]; simp only [↓reduceIte, if_neg ha, y,
          show Z j = uZ.val from huZ.symm]
        have hiu : (uZ⁻¹).val * uZ.val = 1 := Units.inv_mul uZ
        linear_combination -((uZ⁻¹).val * Z a) * hiu
      · simp only [if_neg hc, ↓reduceIte, if_neg ha, y]; ring
  have hJ_exp : J.det = (-1 : R) ^ (i₀.val + j.val) *
      (J.submatrix i₀.succAbove j.succAbove).det := by
    rw [J.det_succ_column j, Finset.sum_eq_single i₀
      (fun c _ hc => by simp [J, hc]) (by simp)]
    simp [J, pow_add]
  have hM₂_exp : M₂.det = (-1 : R) ^ (i₀.val + j.val) *
      (M₂.submatrix i₀.succAbove j.succAbove).det := by
    rw [M₂.det_succ_row i₀, Finset.sum_eq_single j
      (fun a _ ha => by rw [hM₂_entry, if_pos rfl, if_neg ha]; simp) (by simp)]
    rw [hM₂_entry, if_pos rfl, if_pos rfl]; simp [pow_add]
  rw [hJ_exp, hM₂_exp]
  congr 2; ext u l
  simp only [Matrix.submatrix_apply, hM₂_entry, if_neg (i₀.succAbove_ne u),
    if_neg (j.succAbove_ne l), J, Matrix.of_apply]

/-- Dual-number chain rule differentiating `chartPoly_change_eval` with respect to `x_{j₁}` (`j₁ ≠
  i₀`)! -/
lemma chartPoly_change_pderiv {k R : Type} [Field k] [CommRing R] {m d : ℕ}
    (ιk : k →+* R) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial k))
    {F : MvPolynomial (Fin (m + 1)) (Polynomial k)} (hF : F.IsHomogeneous d)
    (i₀ j j₁ : Fin (m + 1)) (hj₁ : j₁ ≠ i₀)
    (x : Fin (m + 1) → R) (uZ : Rˣ)
    (huZ : uZ.val = ∑ c : Fin (m + 1),
      Polynomial.eval₂ ιk (x i₀) (M j c) * (if c = i₀ then 1 else x c))
    (hf0 : MvPolynomial.eval₂ ιk
      (fun a => if a = j then x i₀ else
        (∑ c : Fin (m + 1), Polynomial.eval₂ ιk (x i₀) (M a c) *
          (if c = i₀ then 1 else x c)) * (uZ⁻¹).val)
      (chartPoly j F) = 0) :
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun c a => Polynomial.eval₂ ιk (x i₀) (M a c)
    let Z : Fin (m + 1) → R := fun a => ∑ c : Fin (m + 1), Q c a * (if c = i₀ then 1 else x c)
    let y : Fin (m + 1) → R := fun a => Z a * (uZ⁻¹).val
    MvPolynomial.eval₂ ιk x (MvPolynomial.pderiv j₁ (chartPoly i₀ (fiberTransPoly M F))) =
      uZ.val ^ d * ∑ a : Fin (m + 1),
        (if a = j then 0 else (Q j₁ a - y a * Q j₁ j) * (uZ⁻¹).val) *
        MvPolynomial.eval₂ ιk (fun b => if b = j then x i₀ else y b)
          (MvPolynomial.pderiv a (chartPoly j F)) := by
  intro Q Z y
  -- Evaluate `chartPoly_change_eval` in the dual numbers `DualNumber R = TrivSqZeroExt R R`!
  let D := TrivSqZeroExt R R
  let inlR : R →+* D := TrivSqZeroExt.inlHom R R
  let ιD : k →+* D := inlR.comp ιk
  -- Taylor lemma in `DualNumber R`: `eval₂ ιD (fun a => inl (p a) + inr (dp a)) g` has `snd = ∑ a,
  -- dp a * eval₂ ιk p (pderiv a g)`!
  have htaylor : ∀ (p dp : Fin (m + 1) → R) (g : MvPolynomial (Fin (m + 1)) k),
      MvPolynomial.eval₂ ιD (fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (dp a)) g =
        TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk p g) +
        TrivSqZeroExt.inr (∑ a : Fin (m + 1),
          dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g)) := by
    intro p dp g
    induction g using MvPolynomial.induction_on with
    | C c =>
        rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
        have hs0 : (∑ a : Fin (m + 1), dp a *
            MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a (MvPolynomial.C c))) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            rw [MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero, mul_zero]
        rw [hs0, TrivSqZeroExt.inr_zero, add_zero]; rfl
    | add g₁ g₂ h₁ h₂ =>
        rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, h₁, h₂]
        refine TrivSqZeroExt.ext ?_ ?_
        · change (MvPolynomial.eval₂ ιk p g₁ + 0) + (MvPolynomial.eval₂ ιk p g₂ + 0) =
            (MvPolynomial.eval₂ ιk p g₁ + MvPolynomial.eval₂ ιk p g₂) + 0
          ring
        · have hs : (∑ a : Fin (m + 1),
              dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a (g₁ + g₂))) =
              (∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₁)) +
              (∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₂)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by
              rw [map_add, MvPolynomial.eval₂_add, mul_add]
          rw [hs]
          change (0 + ∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₁)) +
            (0 + ∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₂)) =
            0 + ((∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₁)) +
              (∑ a, dp a * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv a g₂)))
          ring
    | mul_X g a ih =>
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih]
        refine TrivSqZeroExt.ext ?_ ?_
        · change (MvPolynomial.eval₂ ιk p g + 0) * (p a + 0) =
            MvPolynomial.eval₂ ιk p g * p a + 0
          ring
        · have hsum : (∑ b : Fin (m + 1),
              dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b (g * MvPolynomial.X a))) =
              (∑ b : Fin (m + 1), dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g)) * p a +
              MvPolynomial.eval₂ ιk p g * dp a := by
            have hterm : ∀ b : Fin (m + 1),
                dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b (g * MvPolynomial.X a)) =
                dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g) * p a +
                if a = b then MvPolynomial.eval₂ ιk p g * dp a else 0 := fun b => by
              rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
                MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
                  MvPolynomial.eval₂_X, Pi.single_apply]
              by_cases hab : a = b
              · subst hab; simp only [↓reduceIte, MvPolynomial.eval₂_one]; ring
              · simp only [if_neg hab, MvPolynomial.eval₂_zero]; ring
            simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            rw [Finset.sum_eq_single a (fun b _ hb => if_neg hb.symm) (by simp), if_pos rfl]
          rw [hsum, TrivSqZeroExt.snd_mul]
          have hf1 : (TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk p g) +
              TrivSqZeroExt.inr (∑ b, dp b *
                MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g)) : D).fst =
              MvPolynomial.eval₂ ιk p g := add_zero _
          have hs1 : (TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk p g) +
              TrivSqZeroExt.inr (∑ b, dp b *
                MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g)) : D).snd =
              ∑ b, dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g) := zero_add _
          have hf2 : (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (dp a) : D).fst = p a :=
            add_zero _
          have hs2 : (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (dp a) : D).snd = dp a :=
            zero_add _
          have hr : TrivSqZeroExt.snd (TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk p g * p a) +
              TrivSqZeroExt.inr ((∑ b, dp b *
                MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g)) * p a +
                MvPolynomial.eval₂ ιk p g * dp a) : D) =
              (∑ b, dp b * MvPolynomial.eval₂ ιk p (MvPolynomial.pderiv b g)) * p a +
                MvPolynomial.eval₂ ιk p g * dp a := zero_add _
          rw [hf1, hs1, hf2, hs2, hr]; simp only [smul_eq_mul, op_smul_eq_mul]; ring
  let vD : Fin (m + 1) → D := fun c =>
    if c = i₀ then 1
    else TrivSqZeroExt.inl (x c) + TrivSqZeroExt.inr (if c = j₁ then 1 else 0)
  have hZD : ∀ a : Fin (m + 1),
      ∑ c : Fin (m + 1), Polynomial.eval₂ ιD (TrivSqZeroExt.inl (x i₀)) (M a c) * vD c =
        TrivSqZeroExt.inl (Z a) + TrivSqZeroExt.inr (Q j₁ a) := fun a => by
    have hterm : ∀ c : Fin (m + 1),
        Polynomial.eval₂ ιD (TrivSqZeroExt.inl (x i₀)) (M a c) * vD c =
          TrivSqZeroExt.inl (Q c a * if c = i₀ then 1 else x c) +
          TrivSqZeroExt.inr (if c = j₁ then Q c a else 0) := fun c => by
      have hevP_c : Polynomial.eval₂ ιD (TrivSqZeroExt.inl (x i₀)) (M a c) =
          TrivSqZeroExt.inl (Polynomial.eval₂ ιk (x i₀) (M a c)) := by
        change Polynomial.eval₂ (inlR.comp ιk) (inlR (x i₀)) (M a c) =
          inlR (Polynomial.eval₂ ιk (x i₀) (M a c))
        exact (Polynomial.hom_eval₂ (M a c) ιk inlR (x i₀)).symm
      rw [hevP_c]
      by_cases hc : c = i₀
      · have hcj : c ≠ j₁ := fun h => hj₁ (h.symm.trans hc)
        rw [hc]; simp [vD, hj₁.symm, Q]
      · dsimp only [vD]; rw [if_neg hc, if_neg hc]
        refine TrivSqZeroExt.ext ?_ ?_
        · change Polynomial.eval₂ ιk (x i₀) (M a c) * (x c + 0) =
            Polynomial.eval₂ ιk (x i₀) (M a c) * x c + 0; ring
        · rw [TrivSqZeroExt.snd_mul]
          have hf1 : TrivSqZeroExt.fst (TrivSqZeroExt.inl (Polynomial.eval₂ ιk (x i₀) (M a c)) : D)
            =
              Q c a := rfl
          have hs1 : TrivSqZeroExt.snd (TrivSqZeroExt.inl (Polynomial.eval₂ ιk (x i₀) (M a c)) : D)
            =
              0 := rfl
          have hs2 : TrivSqZeroExt.snd (TrivSqZeroExt.inl (x c) +
              TrivSqZeroExt.inr (if c = j₁ then (1 : R) else 0) : D) =
              if c = j₁ then 1 else 0 := zero_add _
          have hr : TrivSqZeroExt.snd (TrivSqZeroExt.inl (Q c a * x c) +
              TrivSqZeroExt.inr (if c = j₁ then Q c a else 0) : D) =
              if c = j₁ then Q c a else 0 := zero_add _
          rw [hf1, hs1, hs2, hr]; by_cases hcj : c = j₁ <;> simp [hcj]
    simp only [hterm, Finset.sum_add_distrib]
    congr 1
    · change ∑ c, inlR _ = inlR (Z a); rw [← map_sum]
    · rw [Finset.sum_eq_single j₁ (fun c _ hc => by simp [hc]) (by simp), if_pos rfl]
  -- Unit `uZD` in `D` with value `inl uZ + inr (Q j₁ j)` and inverse `inl uZ⁻¹ + inr (-Q j₁ j *
  -- (uZ⁻¹)^2)`!
  let uZD : Dˣ :=
    ⟨TrivSqZeroExt.inl uZ.val + TrivSqZeroExt.inr (Q j₁ j),
     TrivSqZeroExt.inl (uZ⁻¹).val + TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2),
     by refine TrivSqZeroExt.ext ?_ ?_
        · change (uZ.val + 0) * ((uZ⁻¹).val + 0) = 1
          rw [add_zero, add_zero, Units.mul_inv]
        · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one]
          have h1 : TrivSqZeroExt.fst (TrivSqZeroExt.inl uZ.val +
            TrivSqZeroExt.inr (Q j₁ j) : D) = uZ.val := add_zero _
          have h2 : TrivSqZeroExt.snd (TrivSqZeroExt.inl uZ.val +
            TrivSqZeroExt.inr (Q j₁ j) : D) = Q j₁ j := zero_add _
          have h3 : TrivSqZeroExt.fst (TrivSqZeroExt.inl (uZ⁻¹).val +
            TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2) : D) = (uZ⁻¹).val := add_zero _
          have h4 : TrivSqZeroExt.snd (TrivSqZeroExt.inl (uZ⁻¹).val +
            TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2) : D) = -Q j₁ j * (uZ⁻¹).val ^ 2 :=
            zero_add _
          rw [h1, h2, h3, h4]; simp only [smul_eq_mul, op_smul_eq_mul]
          have hiu : uZ.val * (uZ⁻¹).val = 1 := Units.mul_inv uZ
          linear_combination -(Q j₁ j * (uZ⁻¹).val) * hiu,
     by refine TrivSqZeroExt.ext ?_ ?_
        · change ((uZ⁻¹).val + 0) * (uZ.val + 0) = 1
          rw [add_zero, add_zero, Units.inv_mul]
        · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one]
          have h1 : TrivSqZeroExt.fst (TrivSqZeroExt.inl uZ.val +
            TrivSqZeroExt.inr (Q j₁ j) : D) = uZ.val := add_zero _
          have h2 : TrivSqZeroExt.snd (TrivSqZeroExt.inl uZ.val +
            TrivSqZeroExt.inr (Q j₁ j) : D) = Q j₁ j := zero_add _
          have h3 : TrivSqZeroExt.fst (TrivSqZeroExt.inl (uZ⁻¹).val +
            TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2) : D) = (uZ⁻¹).val := add_zero _
          have h4 : TrivSqZeroExt.snd (TrivSqZeroExt.inl (uZ⁻¹).val +
            TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2) : D) = -Q j₁ j * (uZ⁻¹).val ^ 2 :=
            zero_add _
          rw [h1, h2, h3, h4]; simp only [smul_eq_mul, op_smul_eq_mul]
          have hiu : uZ.val * (uZ⁻¹).val = 1 := Units.mul_inv uZ
          linear_combination -(Q j₁ j * (uZ⁻¹).val) * hiu⟩
  have hce := chartPoly_change_eval ιD M hF i₀ j (TrivSqZeroExt.inl (x i₀)) vD (if_pos rfl) uZD
    (by change TrivSqZeroExt.inl uZ.val + TrivSqZeroExt.inr (Q j₁ j) = _
        rw [hZD j, huZ]; rfl)
  have hyD : (fun a : Fin (m + 1) =>
      if a = j then (TrivSqZeroExt.inl (x i₀) : D)
      else (∑ c, Polynomial.eval₂ ιD (TrivSqZeroExt.inl (x i₀)) (M a c) * vD c) * (uZD⁻¹).val) =
      (fun a => TrivSqZeroExt.inl (if a = j then x i₀ else y a) +
        TrivSqZeroExt.inr (if a = j then 0 else (Q j₁ a - y a * Q j₁ j) * (uZ⁻¹).val)) := by
    funext a; refine TrivSqZeroExt.ext ?_ ?_
    · by_cases ha : a = j
      · simp [ha]
      · rw [if_neg ha, if_neg ha, hZD a]; change ((TrivSqZeroExt.inl (Z a) +
        TrivSqZeroExt.inr (Q j₁ a)) * (TrivSqZeroExt.inl (uZ⁻¹).val +
        TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2))).fst = _; simp [y]
    · by_cases ha : a = j
      · simp [ha]
      · rw [if_neg ha, if_neg ha, hZD a]
        change ((TrivSqZeroExt.inl (Z a) + TrivSqZeroExt.inr (Q j₁ a)) *
          (TrivSqZeroExt.inl (uZ⁻¹).val + TrivSqZeroExt.inr (-Q j₁ j * (uZ⁻¹).val ^ 2))).snd = _
        have h1 : (TrivSqZeroExt.inl (Z a) + TrivSqZeroExt.inr (Q j₁ a) : D).fst = Z a :=
          add_zero _
        have h2 : (TrivSqZeroExt.inl (Z a) + TrivSqZeroExt.inr (Q j₁ a) : D).snd = Q j₁ a :=
          zero_add _
        have h3 : (TrivSqZeroExt.inl (uZ⁻¹).val + TrivSqZeroExt.inr (-Q j₁ j *
          (uZ⁻¹).val ^ 2) : D).fst = (uZ⁻¹).val := add_zero _
        have h4 : (TrivSqZeroExt.inl (uZ⁻¹).val + TrivSqZeroExt.inr (-Q j₁ j *
          (uZ⁻¹).val ^ 2) : D).snd = -Q j₁ j * (uZ⁻¹).val ^ 2 := zero_add _
        have hr : (TrivSqZeroExt.inl (y a) +
            TrivSqZeroExt.inr (if a = j then 0 else (Q j₁ a - y a * Q j₁ j) *
              (uZ⁻¹).val) : D).snd =
            (Q j₁ a - y a * Q j₁ j) * (uZ⁻¹).val := by rw [if_neg ha]; exact zero_add _
        rw [TrivSqZeroExt.snd_mul, h1, h2, h3, h4, hr]
        simp only [smul_eq_mul, op_smul_eq_mul, y]; ring
  have hxD : (fun c : Fin (m + 1) =>
      if c = i₀ then (TrivSqZeroExt.inl (x i₀) : D) else vD c) =
      (fun c => TrivSqZeroExt.inl (x c) + TrivSqZeroExt.inr (if c = j₁ then 1 else 0)) := by
    funext c
    by_cases hc : c = i₀
    · rw [hc]; simp [hj₁.symm]
    · simp [vD, hc]
  dsimp only at hce
  rw [hyD, hxD, htaylor, htaylor] at hce
  have hsnd := congrArg TrivSqZeroExt.snd hce
  have hf0' : MvPolynomial.eval₂ ιk (fun a => if a = j then x i₀ else y a) (chartPoly j F) = 0 :=
    hf0
  have huZ_fst : (uZD.val ^ d).fst = uZ.val ^ d := by
    change (TrivSqZeroExt.fstHom R R R) (uZD.val ^ d) = uZ.val ^ d
    rw [map_pow]
    have h1 : (TrivSqZeroExt.fstHom R R R) uZD.val = uZ.val := add_zero uZ.val
    rw [h1]
  have hsnd_lhs : TrivSqZeroExt.snd (uZD.val ^ d *
      (TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk (fun a => if a =
        j then x i₀ else y a) (chartPoly j F)) +
       TrivSqZeroExt.inr (∑ a : Fin (m + 1),
         (if a = j then 0 else (Q j₁ a - y a * Q j₁ j) * (uZ⁻¹).val) *
           MvPolynomial.eval₂ ιk (fun b => if b = j then x i₀ else y b)
             (MvPolynomial.pderiv a (chartPoly j F))))) =
      uZ.val ^ d * (∑ a : Fin (m + 1),
         (if a = j then 0 else (Q j₁ a - y a * Q j₁ j) * (uZ⁻¹).val) *
           MvPolynomial.eval₂ ιk (fun b => if b = j then x i₀ else y b)
             (MvPolynomial.pderiv a (chartPoly j F))) := by
    rw [hf0', TrivSqZeroExt.inl_zero, zero_add, TrivSqZeroExt.snd_mul, huZ_fst]
    simp [smul_eq_mul]
  rw [hsnd_lhs] at hsnd
  have hsnd_rhs : TrivSqZeroExt.snd (TrivSqZeroExt.inl (MvPolynomial.eval₂ ιk x
        (chartPoly i₀ (fiberTransPoly M F))) +
      TrivSqZeroExt.inr (∑ a : Fin (m + 1), (if a = j₁ then (1 : R) else 0) *
        MvPolynomial.eval₂ ιk x (MvPolynomial.pderiv a
          (chartPoly i₀ (fiberTransPoly M F))))) =
      ∑ a : Fin (m + 1), (if a = j₁ then (1 : R) else 0) *
        MvPolynomial.eval₂ ιk x (MvPolynomial.pderiv a
          (chartPoly i₀ (fiberTransPoly M F))) := zero_add _
  rw [hsnd_rhs] at hsnd
  have hrhs_sum : (∑ a : Fin (m + 1), (if a = j₁ then (1 : R) else 0) *
      MvPolynomial.eval₂ ιk x (MvPolynomial.pderiv a (chartPoly i₀ (fiberTransPoly M F)))) =
      MvPolynomial.eval₂ ιk x (MvPolynomial.pderiv j₁ (chartPoly i₀ (fiberTransPoly M F))) := by
    rw [Finset.sum_eq_single j₁ (fun c _ hc => by simp [hc]) (by simp), if_pos rfl, one_mul]
  rw [hrhs_sum] at hsnd
  exact hsnd.symm

/-! ### Section 4.6: Main Disproof — No Crepant Resolution Exists! -/

lemma projective_deriv_chain {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial k))
    (ιkR : k →+* R) (hι : ∀ c : k, ιkR c = algebraMap k R c)
    (i₀ j : Fin (m + 1)) (x : Fin (m + 1) → R)
    (uZ : Rˣ) (huZ : uZ.val = ∑ c : Fin (m + 1),
      Polynomial.eval₂ ιkR (x i₀) (P j c) * (if c = i₀ then 1 else x c))
    (D : Fin m → Derivation k R R) (u : Fin m) (a : Fin (m + 1)) :
    let v : Fin (m + 1) → R := fun c => if c = i₀ then 1 else x c
    let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun c b => Polynomial.eval₂ ιkR (x i₀) (P b c)
    let Z : Fin (m + 1) → R := fun b => ∑ c : Fin (m + 1), Qmat c b * v c
    let y : Fin (m + 1) → R := fun b => Z b * (uZ⁻¹).val
    let ypt : Fin (m + 1) → R := fun b => if b = j then x i₀ else y b
    let Amat : Matrix (Fin m) (Fin (m + 1)) R := Matrix.of fun u' c => D u' (x c)
    let dZ : Fin (m + 1) → R := fun b =>
      ∑ c : Fin (m + 1), Polynomial.eval₂ ιkR (x i₀) (P b c).derivative * v c
    let Jmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun c b =>
      if c = i₀ then if b = j then 1 else (dZ b - y b * dZ j) * (uZ⁻¹).val
      else if b = j then 0 else (Qmat c b - y b * Qmat c j) * (uZ⁻¹).val
    D u (ypt a) = (Amat * Jmat) u a := by
  intro v Qmat Z y ypt Amat dZ Jmat
  have hD_inv : D u (uZ⁻¹).val = -(uZ⁻¹).val ^ 2 * D u uZ.val := by
    have h1 := congrArg (D u) (Units.mul_inv uZ)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h1
    have hiu : uZ.val * (uZ⁻¹).val = 1 := Units.mul_inv uZ
    linear_combination (uZ⁻¹).val * h1 - D u (uZ⁻¹).val * hiu
  have hD_poly : ∀ p : Polynomial k,
      D u (Polynomial.eval₂ ιkR (x i₀) p) =
        D u (x i₀) * Polynomial.eval₂ ιkR (x i₀) p.derivative := fun p => by
    refine Polynomial.induction_on' p
      (fun p₁ p₂ h₁ h₂ => by rw [Polynomial.eval₂_add, map_add, h₁, h₂,
        Polynomial.derivative_add, Polynomial.eval₂_add, mul_add])
      (fun n b => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hι b,
      ← Algebra.smul_def, (D u).map_smul, Derivation.leibniz_pow, smul_eq_mul,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, map_mul, map_natCast, hι b, Algebra.smul_def]
    ring
  have hD_Z : ∀ b : Fin (m + 1),
      D u (Z b) = D u (x i₀) * dZ b +
        ∑ c ∈ Finset.univ.erase i₀, D u (x c) * Qmat c b := fun b => by
    dsimp [Z]; rw [map_sum]
    have hterm : ∀ c : Fin (m + 1),
        D u (Qmat c b * v c) =
          D u (x i₀) * (Polynomial.eval₂ ιkR (x i₀) (P b c).derivative * v c) +
          (if c = i₀ then 0 else D u (x c) * Qmat c b) := fun c => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      dsimp [Qmat]; rw [hD_poly]
      by_cases hc : c = i₀
      · simp [v, hc, (D u).map_one_eq_zero]
      · simp only [v, if_neg hc]; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun c hc => if_neg (Finset.mem_erase.mp hc).1
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  by_cases ha : a = j
  · subst ha; simp only [ypt, Amat, Jmat, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_zero fun c hc => by simp [(Finset.mem_erase.mp hc).1], add_zero]
  · simp only [ypt, if_neg ha, y, Derivation.leibniz, smul_eq_mul, hD_inv,
      show D u uZ.val = D u (Z j) from congrArg (D u) huZ, hD_Z a, hD_Z j,
      Amat, Jmat, Matrix.of_apply, ↓reduceIte]
    have h1 : ∀ c ∈ Finset.univ.erase i₀,
        D u (x c) * (if c = i₀ then (dZ a - Z a * (uZ⁻¹).val * dZ j) * (uZ⁻¹).val
          else (Qmat c a - Z a * (uZ⁻¹).val * Qmat c j) * (uZ⁻¹).val) =
        D u (x c) * Qmat c a * (uZ⁻¹).val -
          Z a * (uZ⁻¹).val ^ 2 * (D u (x c) * Qmat c j) := fun c hc => by
      rw [if_neg (Finset.mem_erase.mp hc).1]; ring
    have her : (∑ c ∈ Finset.univ.erase i₀, D u (x c) *
        (if c = i₀ then (dZ a - Z a * (uZ⁻¹).val * dZ j) * (uZ⁻¹).val
         else (Qmat c a - Z a * (uZ⁻¹).val * Qmat c j) * (uZ⁻¹).val)) =
        (∑ c ∈ Finset.univ.erase i₀, D u (x c) * Qmat c a) * (uZ⁻¹).val -
        Z a * (uZ⁻¹).val ^ 2 * (∑ c ∈ Finset.univ.erase i₀, D u (x c) * Qmat c j) :=
      (Finset.sum_congr rfl h1).trans ((Finset.sum_sub_distrib _ _).trans
        (congrArg₂ (· - ·) (Finset.sum_mul _ _ _).symm (Finset.mul_sum _ _ _).symm))
    refine Eq.trans ?_ (congrArg (_ + ·) her.symm)
    ring

lemma crepant_valuative_pullback {k L : Type} [Field k] [Field L] [Algebra k L]
    {m : ℕ} {E : (Matrix (Fin (m + 1)) (Fin (m + 1)) (LaurentPolynomial k))ˣ}
    {F₀ F₁ : MvPolynomial (Fin (m + 1)) (Polynomial k)}
    {H : Scheme.{0}} [IsIntegral H] {sH : H ⟶ Spec (.of k)}
    (A : HypersurfaceAtlas E F₀ F₁ H sH)
    (hcrep : AdmitsCrepantResolution sH A)
    (j : Fin (m + 1)) (φ : MvPolynomial (Fin (m + 1)) k →ₐ[k] PowerSeries L)
    (φA : ChartRing j F₀ →+* PowerSeries L)
    (hφA_mk : ∀ g, φA (chartMk j F₀ g) = φ g)
    (hφA_inj : Function.Injective φA) :
    let R := PowerSeries L
    let K := FractionRing R
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B)
      (ψAlg : B →ₐ[k] R) (φV : ChartRing j F₀ →+* B)
      (ω : ExteriorAlgebra B Ω[B⁄k]),
      (∀ g, ψAlg (φV (chartMk j F₀ g)) = φ g) ∧
      ω ∈ ExteriorAlgebra.exteriorPower B m Ω[B⁄k] ∧
      (∀ (a : Fin (m + 1)),
        let ρ : B →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp ψAlg
        ρ (φV (chartMk j F₀ (MvPolynomial.pderiv a (chartPoly j F₀)))) •
          pushExteriorForm ρ ω =
        ((-1 : ℤ) ^ a.val) • ExteriorAlgebra.ιMulti K m (fun l : Fin m =>
          KaehlerDifferential.D k K
            (ρ (φV (chartMk j F₀ (MvPolynomial.X (a.succAbove l))))))) := by
  intro R K
  obtain ⟨Y, sY, μ, hμs, hintY, _, hpropμ, hbirμ, hcrep_chart⟩ := hcrep
  obtain ⟨V₀, U₀, hVU₀, hV₀_ne, hU₀_ne, hIso₀⟩ := hbirμ
  have hvalR : ValuationRing R := powerSeries_valuationRing L
  let γ : Spec (.of R) ⟶ H := Spec.map (CommRingCat.ofHom φA) ≫ A.ι false j
  -- Generic point of `Spec K` lands in `U₀` under `Spec.map (algebraMap R K) ≫ γ`:
  let ιRK : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hgen_in_U₀ : ∀ pt : Spec (.of K), (ιRK ≫ γ).base pt ∈ (U₀ : Set H) := by
    intro pt
    have hpt_bot : pt.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top pt.asIdeal).resolve_right pt.isPrime.ne_top
    have hrk_bot : (ιRK.base pt).asIdeal = ⊥ := by
      ext r; simp only [Ideal.mem_bot]
      change algebraMap R K r ∈ pt.asIdeal ↔ r = 0
      rw [hpt_bot, Ideal.mem_bot]
      exact ⟨fun h => IsFractionRing.injective R K (h.trans (map_zero _).symm),
        fun h => h.symm ▸ map_zero _⟩
    have hch_bot : ((Spec.map (CommRingCat.ofHom φA)).base (ιRK.base pt)).asIdeal = ⊥ := by
      ext a; simp only [Ideal.mem_bot]
      change φA a ∈ (ιRK.base pt).asIdeal ↔ a = 0
      rw [hrk_bot, Ideal.mem_bot]
      exact ⟨fun h => hφA_inj (h.trans (map_zero _).symm), fun h => h.symm ▸ map_zero _⟩
    -- `(Spec.map φA) (ιRK pt)` has closure = all of `Spec (ChartRing j F₀)`, so its image is in
    -- every nonempty open of `H`!
    let p0 : Spec (.of (ChartRing j F₀)) :=
      (Spec.map (CommRingCat.ofHom φA)).base (ιRK.base pt)
    have hpre_ne : (((A.ι false j) ⁻¹ᵁ U₀).1).Nonempty := by
      have hUj_ne : (A.U false j : Set H).Nonempty := by
        rw [A.range_eq false j]; exact ⟨(A.ι false j).base p0, p0, rfl⟩
      obtain ⟨z, hzj, hzU⟩ := nonempty_preirreducible_inter
        (A.U false j).isOpen U₀.isOpen hUj_ne hU₀_ne
      rw [A.range_eq false j] at hzj
      rcases hzj with ⟨pz, rfl⟩
      exact ⟨pz, hzU⟩
    rcases hpre_ne with ⟨pz, hpz⟩
    have hle_pz : p0.asIdeal ≤ pz.asIdeal := by rw [hch_bot]; exact bot_le
    obtain ⟨s0, hs0⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
      ((A.ι false j) ⁻¹ᵁ U₀).isOpen.isClosed_compl
    have hpz_not : pz ∉ (PrimeSpectrum.zeroLocus s0 : Set (Spec (.of (ChartRing j F₀)))) := by
      rw [← hs0]; exact fun hc => hc hpz
    have hp0_not : p0 ∉ (PrimeSpectrum.zeroLocus s0 : Set (Spec (.of (ChartRing j F₀)))) :=
      fun hc => hpz_not (Set.Subset.trans hc hle_pz)
    rw [← hs0] at hp0_not
    exact Classical.not_not.mp hp0_not
  have htop_le_U₀ : (⊤ : (Spec (.of K)).Opens) ≤ (ιRK ≫ γ) ⁻¹ᵁ U₀ :=
    fun pt _ => hgen_in_U₀ pt
  let γU₀ : Spec (.of K) ⟶ (U₀ : Scheme) :=
    (Scheme.topIso (Spec (.of K))).inv ≫ (ιRK ≫ γ).resLE U₀ ⊤ htop_le_U₀
  have hγU₀ : γU₀ ≫ U₀.ι = ιRK ≫ γ := by
    simp [γU₀]
  let eBir : (V₀ : Scheme) ≅ (U₀ : Scheme) := asIso (μ.resLE U₀ V₀ hVU₀)
  let γK : Spec (.of K) ⟶ Y := γU₀ ≫ eBir.inv ≫ V₀.ι
  have hsq : CommSq γK ιRK μ γ := ⟨by
    simp only [γK, Category.assoc]
    have he : eBir.inv ≫ V₀.ι ≫ μ = U₀.ι := by
      rw [← IsIso.eq_inv_comp]; dsimp [eBir]; simp
    rw [he, hγU₀]⟩
  have hlift : ∃ γt : Spec (.of R) ⟶ Y, ιRK ≫ γt = γK ∧ γt ≫ μ = γ := by
    have huc : @UniversallyClosed Y H μ := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at huc
    have hhl : hsq.HasLift := huc.1 ⟨R, K, γK, γ, hsq⟩
    obtain ⟨⟨l, hl1, hl2⟩⟩ := hhl.exists_lift
    exact ⟨l, hl1, hl2⟩
  obtain ⟨γt, hγt_K, hγt_μ⟩ := hlift
  -- Closed point `𝔪` of local ring `R = PowerSeries L`:
  let mPt : Spec (.of R) := ⟨IsLocalRing.maximalIdeal R, inferInstance⟩
  let yPt : Y := γt.base mPt
  have hμy : μ.base yPt ∈ A.U false j := by
    have : μ.base yPt = (γt ≫ μ).base mPt := rfl
    rw [this, hγt_μ]
    change (A.ι false j).base _ ∈ (A.U false j : Set H)
    rw [A.range_eq false j]; exact ⟨_, rfl⟩
  obtain ⟨V, φV, hV, hyV, hVcomm, hω_ex⟩ := hcrep_chart false j yPt hμy
  let algKV : Algebra k Γ(Y, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
      Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.toAlgebra
  obtain ⟨ω, hω_mem, _, hres⟩ := hω_ex
  -- Since `mPt ∈ γt ⁻¹ᵁ V` and `R` is local, `⊤ ≤ γt ⁻¹ᵁ V`!
  have htop_V : (⊤ : (Spec (.of R)).Opens) ≤ γt ⁻¹ᵁ V := by
    intro p _
    have hle : p.asIdeal ≤ mPt.asIdeal := IsLocalRing.le_maximalIdeal p.isPrime.ne_top
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
      (γt ⁻¹ᵁ V).isOpen.isClosed_compl
    have hm_not : mPt ∉ (PrimeSpectrum.zeroLocus s : Set (Spec (.of R))) := by
      rw [← hs]; exact fun hc => hc hyV
    have hp_not : p ∉ (PrimeSpectrum.zeroLocus s : Set (Spec (.of R))) := fun hp =>
      hm_not (Set.Subset.trans hp hle)
    rw [← hs] at hp_not
    exact Classical.not_not.mp hp_not
  let γV : Spec (.of R) ⟶ (V : Scheme) :=
    (Scheme.topIso (Spec (.of R))).inv ≫ γt.resLE V ⊤ htop_V
  have hγV : γV ≫ V.ι = γt := by simp [γV]
  let ψ : Γ(Y, V) →+* R := (Scheme.Spec.preimage (γV ≫ hV.isoSpec.hom)).unop.hom
  have hSpec_ψ : Spec.map (CommRingCat.ofHom ψ) = γV ≫ hV.isoSpec.hom :=
    Scheme.Spec.map_preimage (γV ≫ hV.isoSpec.hom)
  -- Check (a) `ψ.comp φV = φA`:
  have hψ_φV : ψ.comp φV = φA := by
    have hspec_eq : Spec.map (CommRingCat.ofHom (ψ.comp φV)) ≫ A.ι false j =
        Spec.map (CommRingCat.ofHom φA) ≫ A.ι false j := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hSpec_ψ, Category.assoc,
        ← hVcomm, ← Category.assoc, hγV, hγt_μ]
    have hopen : IsOpenImmersion (A.ι false j) := A.openImm false j
    have h1 := (cancel_mono (A.ι false j)).mp hspec_eq
    exact congrArg (fun g => g.unop.hom) (Scheme.Spec.map_injective h1)
  -- Check (b) `ψ` is a `k`-algebra hom (for `algKV`):
  have hψ_alg : ∀ c : k, ψ (@algebraMap k Γ(Y, V) _ _ algKV c) = algebraMap k R c := by
    have hmor : Spec.map (CommRingCat.ofHom (@algebraMap k Γ(Y, V) _ _ algKV)) =
        hV.isoSpec.inv ≫ V.ι ≫ sY := by
      have h1 : @algebraMap k Γ(Y, V) _ _ algKV =
          ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
            Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom := rfl
      rw [h1]
      apply (cancel_epi hV.isoSpec.hom).mp
      rw [Iso.hom_inv_id_assoc]
      have hnat := Scheme.toSpecΓ_naturality (V.ι ≫ sY)
      have hnat' := hnat =≫ (Spec.map (Scheme.ΓSpecIso (.of k)).inv)
      simp only [Category.assoc, ← Spec.map_comp] at hnat'
      have htop_id : (Spec (.of k)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv =
          𝟙 (Spec (.of k)) := by simp
      rw [htop_id, Category.comp_id] at hnat'
      rw [CommRingCat.ofHom_hom, hnat', IsAffineOpen.isoSpec_hom]
      dsimp only [Scheme.Opens.toSpecΓ]
      simp only [Category.assoc, ← Spec.map_comp]
      congr 2
      have hv : Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ V.topIso.inv =
          V.ι.app (sY ⁻¹ᵁ ⊤) := by
        rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]
        exact (Y.presheaf.map_comp _ _).symm.trans
          (congrArg Y.presheaf.map (Subsingleton.elim _ _))
      simp only [Scheme.Hom.appTop, Scheme.Hom.comp_app, hv]; rfl
    have hcomp : Spec.map (CommRingCat.ofHom (ψ.comp (@algebraMap k Γ(Y, V) _ _ algKV))) =
        Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, hSpec_ψ, hmor, Category.assoc,
        Iso.hom_inv_id_assoc, ← Category.assoc, hγV, ← hμs, ← Category.assoc, hγt_μ]
      dsimp [γ]; rw [Category.assoc, A.over false j, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hrc : φA.comp (algebraMap k (ChartRing j F₀)) = algebraMap k R :=
        RingHom.ext fun c => (hφA_mk (MvPolynomial.C c)).trans (φ.commutes c)
      exact congrArg (fun g : k →+* R => Spec.map (CommRingCat.ofHom g)) hrc
    intro c
    exact congrArg (fun g : k →+* R => g c)
      (congrArg (fun g => g.unop.hom) (Scheme.Spec.map_injective hcomp))
  let ψAlg : @AlgHom k Γ(Y, V) R _ _ _ algKV _ :=
    @AlgHom.mk k Γ(Y, V) R _ _ _ algKV _ ψ hψ_alg
  let ρ : @AlgHom k Γ(Y, V) K _ _ _ algKV _ :=
    @AlgHom.comp k Γ(Y, V) R K _ _ _ _ algKV _ _ (IsScalarTower.toAlgHom k R K) ψAlg
  -- Check (c) `Function.Injective ρ` (since `γK` maps the generic point of `Spec K` to
  -- `genericPoint Y`!):
  have hρ_inj : Function.Injective ρ := by
    have hneV : Nonempty (V : Set Y) := ⟨⟨yPt, hyV⟩⟩
    have hneV : Nonempty V := ⟨⟨yPt, hyV⟩⟩
    have hdomV : IsDomain Γ(Y, V) := inferInstance
    -- Show `ρ b = 0 → b = 0` via `PrimeSpectrum.basicOpen b`!
    intro b₁ b₂ hab
    suffices hb0 : b₁ - b₂ = 0 from sub_eq_zero.mp hb0
    set b := b₁ - b₂
    have hρb : ρ b = 0 := by
      change (algebraMap R K) (ψ (b₁ - b₂)) = 0
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    by_contra hbnz
    -- `hV.isoSpec.hom ⁻¹ᵁ basicOpen b` is a nonempty open of `V`, hence its image in `Y` meets
    -- `V₀`!
    let pK : Spec (.of K) := ⟨⊥, Ideal.isPrime_bot⟩
    have hbp_ne : (PrimeSpectrum.basicOpen b).1.Nonempty := by
      have : ¬ b ∈ (⊥ : Ideal Γ(Y, V)) := by simp [hbnz]
      exact ⟨⟨⊥, Ideal.isPrime_bot⟩, this⟩
    rcases hbp_ne with ⟨qb, hqb⟩
    let Wb : Y.Opens := V.ι ''ᵁ (hV.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen b)
    have hWb_ne : (Wb : Set Y).Nonempty :=
      ⟨V.ι.base (hV.isoSpec.inv.base qb), hV.isoSpec.inv.base qb,
        by
          have hqeq : (hV.isoSpec.inv ≫ hV.isoSpec.hom).base qb = qb := by
            rw [hV.isoSpec.inv_hom_id]; rfl
          have hmem : (hV.isoSpec.inv ≫ hV.isoSpec.hom).base qb ∈
              (PrimeSpectrum.basicOpen b).1 := by
            rw [hqeq]; exact hqb
          exact hmem, rfl⟩
    -- `eBir.hom ''ᵁ (V₀.ι ⁻¹ᵁ Wb)` is a nonempty open of `U₀`, hence `U₀.ι ''ᵁ ...` is a nonempty
    -- open of `H`!
    obtain ⟨w, hwV₀, hwWb⟩ := nonempty_preirreducible_inter V₀.isOpen Wb.isOpen hV₀_ne hWb_ne

    let W₀ : (V₀ : Scheme).Opens := V₀.ι ⁻¹ᵁ Wb
    let WU : (U₀ : Scheme).Opens := eBir.inv ⁻¹ᵁ W₀
    let WH : H.Opens := U₀.ι ''ᵁ WU
    have hWH_ne : (WH : Set H).Nonempty := by
      let wv : (V₀ : Scheme) := ⟨w, hwV₀⟩
      refine ⟨U₀.ι.base (eBir.hom.base wv), eBir.hom.base wv, ?_, rfl⟩
      change (eBir.hom ≫ eBir.inv).base wv ∈ (W₀ : Set (V₀ : Scheme))
      rw [Iso.hom_inv_id]; exact hwWb
    -- By the same generic-point density on `H`, `(ιRK ≫ γ).base pK ∈ WH`!
    have hpK_WH : (ιRK ≫ γ).base pK ∈ (WH : Set H) := by
      let p0 : Spec (.of (ChartRing j F₀)) :=
        (Spec.map (CommRingCat.ofHom φA)).base (ιRK.base pK)
      have hch_bot : p0.asIdeal = ⊥ := by
        ext a; simp only [Ideal.mem_bot]
        change algebraMap R K (φA a) ∈ (⊥ : Ideal K) ↔ a = 0
        simp only [Ideal.mem_bot]
        exact ⟨fun h => hφA_inj ((IsFractionRing.injective R K
            (h.trans (map_zero (algebraMap R K)).symm)).trans φA.map_zero.symm),
          fun h => by simp [h]⟩
      obtain ⟨z, hzj, hzW⟩ := nonempty_preirreducible_inter
        (A.U false j).isOpen WH.isOpen
        (by rw [A.range_eq false j]; exact ⟨_, p0, rfl⟩) hWH_ne
      rw [A.range_eq false j] at hzj
      rcases hzj with ⟨pz, rfl⟩
      have hle_w : p0.asIdeal ≤ pz.asIdeal := hch_bot ▸ bot_le
      obtain ⟨sw, hsw⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
        ((A.ι false j) ⁻¹ᵁ WH).isOpen.isClosed_compl
      have hnw1 : pz ∉ (PrimeSpectrum.zeroLocus sw : Set (Spec (.of (ChartRing j F₀)))) := by
        rw [← hsw]; exact fun hc => hc hzW
      have hnw0 : p0 ∉ (PrimeSpectrum.zeroLocus sw : Set (Spec (.of (ChartRing j F₀)))) :=
        fun hc => hnw1 (Set.Subset.trans hc hle_w)
      rw [← hsw] at hnw0
      exact Classical.not_not.mp hnw0
    -- Unpack `hpK_WH` to `γK.base pK ∈ Wb`!
    rcases hpK_WH with ⟨u, huWU, hu_eq⟩
    have hu_eq' : u = γU₀.base pK :=
      (U₀.ι.isOpenEmbedding.injective) (hu_eq.trans (by rw [← hγU₀]; rfl))
    rw [hu_eq'] at huWU
    have hγK_Wb : γK.base pK ∈ (Wb : Set Y) := huWU
    rw [← hγt_K, ← hγV] at hγK_Wb
    rcases hγK_Wb with ⟨vpt, hvpt, hveq⟩
    have hveq' : vpt = (ιRK ≫ γV).base pK := V.ι.isOpenEmbedding.injective hveq
    rw [hveq'] at hvpt
    have hbas : (ιRK ≫ Spec.map (CommRingCat.ofHom ψ)).base pK ∈ PrimeSpectrum.basicOpen b := by
      rw [hSpec_ψ]; exact hvpt
    change ρ b ∉ (⊥ : Ideal K) at hbas
    rw [hρb] at hbas; exact hbas (Ideal.zero_mem _)
  refine ⟨Γ(Y, V), inferInstance, algKV, ψAlg, φV, ω, ?_,
    by simpa using hω_mem, fun a => ?_⟩
  · intro g; change (ψ.comp φV) (chartMk j F₀ g) = φ g; rw [hψ_φV]; exact hφA_mk g
  · have hsign : ∀ (n : ℕ) (v : ExteriorAlgebra K Ω[K⁄k]),
        ((-1 : ℤ) ^ n) • v = ((-1 : K) ^ n) • v := fun n => by
      induction n with
      | zero => intro v; simp
      | succ n ih => intro v; rw [pow_succ, mul_smul, ih, pow_succ, mul_smul]; simp
    exact (@hres K _ _ ρ hρ_inj m rfl a).trans (hsign a.val _).symm

lemma exists_weighted_puiseux_arc {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {m : ℕ} (w : Fin (m + 1) → ℕ) (f' : MvPolynomial (Fin (m + 1)) k) (hf'_ne : f' ≠ 0)
    (M : ℕ) (hM_le : ∀ s ∈ f'.support, M ≤ ∑ c : Fin (m + 1), s c * w c)
    (eStar : Fin (m + 1) →₀ ℕ) (heStar_mem : eStar ∈ f'.support)
    (heStar_wt : (∑ c : Fin (m + 1), eStar c * w c) = M)
    (j₁ : Fin (m + 1)) (hej₁ : 1 ≤ eStar j₁) :
    let B₀ := MvPolynomial (Fin m) k
    let K₀ := FractionRing B₀
    let L := AlgebraicClosure K₀
    let mvToL : B₀ →ₐ[k] L :=
      (IsScalarTower.toAlgHom k K₀ L).comp (IsScalarTower.toAlgHom k B₀ K₀)
    let ξ : Fin m → L := fun l => mvToL (MvPolynomial.X l)
    ∃ (q : ℕ) (_ : 1 ≤ q) (ξ₁ : PowerSeries L)
      (p' : MvPolynomial (Fin (m + 1)) k),
      let x : Fin (m + 1) → PowerSeries L := fun c =>
        if hc : c = j₁ then PowerSeries.X ^ (q * w j₁) * ξ₁
        else PowerSeries.C (ξ (finPredNe j₁ c hc)) * PowerSeries.X ^ (q * w c)
      let φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] PowerSeries L := MvPolynomial.aeval x
      Function.Injective mvToL ∧
      φ' f' = 0 ∧
      PowerSeries.X ^ (q * (M - w j₁)) ∣ φ' (MvPolynomial.pderiv j₁ f') ∧
      Prime p' ∧ φ' p' = 0 ∧
      (∀ g' : MvPolynomial (Fin (m + 1)) k, φ' g' = 0 → p' ∣ g') := by
  let wt : (Fin (m + 1) →₀ ℕ) → ℕ := fun s => ∑ c : Fin (m + 1), s c * w c
  -- Step 2: Generic point field `L = AlgebraicClosure (FractionRing (MvPolynomial (Fin m) k))`
  -- and Newton–Puiseux arc `φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] PowerSeries L`!
  let B₀ := MvPolynomial (Fin m) k
  let K₀ := FractionRing B₀
  let L := AlgebraicClosure K₀
  have hcharK₀ : CharZero K₀ :=
    (RingHom.charZero_iff (IsFractionRing.injective B₀ K₀)).mp inferInstance
  have hcharL : CharZero L :=
    (RingHom.charZero_iff (algebraMap K₀ L).injective).mp hcharK₀
  let mvToL : B₀ →ₐ[k] L :=
    (IsScalarTower.toAlgHom k K₀ L).comp (IsScalarTower.toAlgHom k B₀ K₀)
  have hmvToL_inj : Function.Injective mvToL :=
    (algebraMap K₀ L).injective.comp (IsFractionRing.injective B₀ K₀)
  let ξ : Fin m → L := fun l => mvToL (MvPolynomial.X l)
  let R := PowerSeries L
  -- Build `G : Polynomial R` from `f'`:
  let G : Polynomial R := ∑ s ∈ f'.support,
    Polynomial.monomial (s j₁)
      (PowerSeries.C (algebraMap k L (f'.coeff s) *
        ∏ l : Fin m, ξ l ^ s (j₁.succAbove l)) *
        PowerSeries.X ^ (wt s - M))
  have hG_deg : 0 < (G.map (PowerSeries.constantCoeff (R := L))).natDegree := by
    refine lt_of_lt_of_le (show 0 < eStar j₁ by omega)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_map]
    dsimp [G]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, map_sum]
    let slice : B₀ := ∑ s ∈ f'.support.filter (fun s => s j₁ = eStar j₁ ∧ wt s = M),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun l : Fin m => s (j₁.succAbove l))
        (f'.coeff s)
    have hval : (∑ s ∈ f'.support, PowerSeries.constantCoeff
        (if s j₁ = eStar j₁ then
          PowerSeries.C (algebraMap k L (f'.coeff s) *
            ∏ l : Fin m, ξ l ^ s (j₁.succAbove l)) * PowerSeries.X ^ (wt s - M)
         else 0)) = mvToL slice := by
      dsimp [slice]; rw [map_sum]
      have hterm : ∀ s ∈ f'.support,
          PowerSeries.constantCoeff
            (if s j₁ = eStar j₁ then
              PowerSeries.C (algebraMap k L (f'.coeff s) *
                ∏ l : Fin m, ξ l ^ s (j₁.succAbove l)) * PowerSeries.X ^ (wt s - M)
             else 0) =
          if s j₁ = eStar j₁ ∧ wt s = M then
            algebraMap k L (f'.coeff s) * ∏ l : Fin m, ξ l ^ s (j₁.succAbove l)
          else 0 := fun s hs => by
        have hge : M ≤ wt s := hM_le s hs
        by_cases h1 : s j₁ = eStar j₁
        · by_cases h2 : wt s = M
          · simp [h1, h2]
          · have hpos : wt s - M ≠ 0 := by omega
            simp [h1, h2, zero_pow hpos]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul,
        show mvToL (MvPolynomial.C (f'.coeff s)) = algebraMap k L (f'.coeff s) from
          mvToL.commutes _,
        Finsupp.prod, map_prod]
      congr 1
      symm
      refine (Finset.prod_subset (Finset.subset_univ _) fun l _ hl => ?_).trans
        (Finset.prod_congr rfl fun l _ => by simp [ξ])
      have h0 : s (j₁.succAbove l) = 0 := by simpa using hl
      change mvToL (MvPolynomial.X l ^ s (j₁.succAbove l)) = 1
      rw [h0, pow_zero, map_one]
    rw [hval]
    intro h0
    have hs0 : slice = 0 := hmvToL_inj (h0.trans (map_zero _).symm)
    let e0 : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => eStar (j₁.succAbove l)
    have hc := congrArg (MvPolynomial.coeff e0) hs0
    rw [MvPolynomial.coeff_zero] at hc
    dsimp only [slice] at hc
    rw [MvPolynomial.coeff_sum] at hc
    simp only [MvPolynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single_of_mem eStar
      (Finset.mem_filter.mpr ⟨heStar_mem, rfl, heStar_wt⟩)
      (fun s hs hne => if_neg fun heq => hne (Finsupp.ext fun c => by
        obtain ⟨_, hs1, _⟩ := Finset.mem_filter.mp hs
        by_cases hc' : c = j₁
        · rw [hc', hs1]
        · have := congrArg (fun f : Fin m →₀ ℕ => f (finPredNe j₁ c hc')) heq
          simpa [e0, succAbove_finPredNe j₁ c hc'] using this)),
      if_pos rfl] at hc
    exact MvPolynomial.mem_support_iff.mp heStar_mem hc
  obtain ⟨q, hq, ξ₁, hG_root⟩ := exists_puiseux_root G hG_deg
  let x : Fin (m + 1) → R := fun c =>
    if hc : c = j₁ then PowerSeries.X ^ (q * w j₁) * ξ₁
    else PowerSeries.C (ξ (finPredNe j₁ c hc)) * PowerSeries.X ^ (q * w c)
  have hx_j₁ : x j₁ = PowerSeries.X ^ (q * w j₁) * ξ₁ := dif_pos rfl
  have hx_succ : ∀ l : Fin m, x (j₁.succAbove l) =
      PowerSeries.C (ξ l) * PowerSeries.X ^ (q * w (j₁.succAbove l)) := fun l => by
    dsimp only [x]; rw [dif_neg (j₁.succAbove_ne l), finPredNe_succAbove]
  let ιkR : k →+* R := PowerSeries.C.comp (algebraMap k L)
  have hwt_split : ∀ s : Fin (m + 1) →₀ ℕ,
      s j₁ * w j₁ + ∑ l : Fin m, s (j₁.succAbove l) * w (j₁.succAbove l) = wt s := fun s =>
    (Fin.sum_univ_succAbove (fun c => s c * w c) j₁).symm
  have hmon_x : ∀ (s : Fin (m + 1) →₀ ℕ) (c : k),
      MvPolynomial.eval₂ ιkR x (MvPolynomial.monomial s c) =
        PowerSeries.C (algebraMap k L c * ∏ l : Fin m, ξ l ^ s (j₁.succAbove l)) *
          ξ₁ ^ s j₁ * PowerSeries.X ^ (q * wt s) := fun s c => by
    rw [MvPolynomial.eval₂_monomial]
    have hprod : (s.prod fun b n => x b ^ n) = ∏ b : Fin (m + 1), x b ^ s b :=
      Finsupp.prod_fintype s _ (fun _ => pow_zero _)
    rw [hprod, Fin.prod_univ_succAbove _ j₁, hx_j₁]
    simp only [hx_succ, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, ιkR, RingHom.comp_apply]
    have hcp : (∏ l : Fin m, (PowerSeries.C (ξ l) : R) ^ s (j₁.succAbove l)) =
        PowerSeries.C (∏ l : Fin m, ξ l ^ s (j₁.succAbove l)) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun l _ => (map_pow _ _ _).symm
    rw [hcp]
    have hexp : q * w j₁ * s j₁ + ∑ l : Fin m, q * w (j₁.succAbove l) * s (j₁.succAbove l) =
        q * wt s := by
      rw [← hwt_split s, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [← hexp, pow_add, map_mul]; ring
  let φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] R := MvPolynomial.aeval x
  have hφ'_eq : ∀ g : MvPolynomial (Fin (m + 1)) k, φ' g = MvPolynomial.eval₂ ιkR x g :=
    fun g => by
    dsimp [φ', MvPolynomial.aeval_def]; congr 1
    ext c; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k L R]; rfl
  have hφ'_f' : φ' f' = 0 := by
    have heq : φ' f' = PowerSeries.X ^ (q * M) *
        Polynomial.eval₂ (psSubstXPow L q hq) ξ₁ G := by
      rw [hφ'_eq]; conv_lhs => rw [f'.as_sum, MvPolynomial.eval₂_sum]
      dsimp [G]; rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hge : M ≤ wt s := hM_le s hs
      rw [hmon_x, Polynomial.eval₂_monomial, (psSubstXPow L q hq).map_mul,
        (psSubstXPow L q hq).map_pow, psSubstXPow_C, psSubstXPow_X, ← pow_mul]
      have hexp : q * wt s = q * M + q * (wt s - M) := by
        rw [← mul_add, Nat.add_sub_of_le hge]
      rw [hexp, pow_add]; ring
    rw [heq, hG_root, mul_zero]
  -- Divisibility `X ^ (q * (M - w j₁)) ∣ φ' (pderiv j₁ f')`:
  have hφ'_df'_dvd : PowerSeries.X ^ (q * (M - w j₁)) ∣ φ' (MvPolynomial.pderiv j₁ f') := by
    rw [hφ'_eq]; conv_lhs => skip
    rw [show MvPolynomial.pderiv j₁ f' =
        ∑ s ∈ f'.support, MvPolynomial.pderiv j₁ (MvPolynomial.monomial s (f'.coeff s)) by
      conv_lhs => rw [f'.as_sum]; exact map_sum _ _ _,
      MvPolynomial.eval₂_sum]
    refine Finset.dvd_sum fun s hs => ?_
    rw [MvPolynomial.pderiv_monomial]
    by_cases hs1 : s j₁ = 0
    · simp [hs1]
    · rw [hmon_x]
      have hge : M ≤ wt s := hM_le s hs
      have hsub_wt : M - w j₁ ≤ wt (s - Finsupp.single j₁ (1 : ℕ)) := by
        have : wt (s - Finsupp.single j₁ (1 : ℕ)) + w j₁ = wt s := by
          rw [← hwt_split (s - Finsupp.single j₁ (1 : ℕ)), ← hwt_split s]
          have h1 : (s - Finsupp.single j₁ (1 : ℕ)) j₁ = s j₁ - 1 := by simp
          have h2 : ∀ l : Fin m, (s - Finsupp.single j₁ (1 : ℕ)) (j₁.succAbove l) =
              s (j₁.succAbove l) := fun l => by simp [j₁.succAbove_ne l]
          simp only [h1, h2]
          have : (s j₁ - 1) * w j₁ + w j₁ = s j₁ * w j₁ := by
            cases h : s j₁ with
            | zero => exact absurd h hs1
            | succ n => simp [Nat.add_mul]
          linarith
        omega
      refine dvd_trans (pow_dvd_pow PowerSeries.X (Nat.mul_le_mul_left q hsub_wt)) ?_
      exact ⟨_, mul_comm _ _⟩
  -- Injectivity of `φ'` on the base `B₀ = MvPolynomial (Fin m) k`:
  have hbase_inj : ∀ u : B₀, φ' ((isolateVar j₁).symm (Polynomial.C u)) = 0 → u = 0 := by
    intro u hu
    have hev : ∀ u' : B₀, φ' ((isolateVar j₁).symm (Polynomial.C u')) =
        ∑ s ∈ u'.support, PowerSeries.C (mvToL (MvPolynomial.monomial s (u'.coeff s))) *
          PowerSeries.X ^ (q * ∑ l : Fin m, s l * w (j₁.succAbove l)) := fun u' => by
      let ψ : B₀ →ₐ[k] R :=
        φ'.comp (MvPolynomial.aeval fun l : Fin m => MvPolynomial.X (j₁.succAbove l))
      have hψ_app : φ' ((isolateVar j₁).symm (Polynomial.C u')) = ψ u' := by
        simp only [ψ, AlgHom.comp_apply, isolateVar, AlgEquiv.ofAlgHom_symm_apply,
          Polynomial.aevalTower_C]
      have hψ_eq : ψ = MvPolynomial.aeval (fun l : Fin m => x (j₁.succAbove l)) :=
        MvPolynomial.algHom_ext fun l => by
          simp only [ψ, φ', AlgHom.comp_apply, MvPolynomial.aeval_X]
      rw [hψ_app, hψ_eq]
      conv_lhs => rw [u'.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype s _ (fun _ => pow_zero _)]
      simp only [hx_succ, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      have hcp : (∏ l : Fin m, (PowerSeries.C (ξ l) : R) ^ s l) =
          PowerSeries.C (∏ l : Fin m, ξ l ^ s l) := by
        rw [map_prod]; exact Finset.prod_congr rfl fun l _ => (map_pow _ _ _).symm
      have hsc : algebraMap k R (u'.coeff s) = PowerSeries.C (algebraMap k L (u'.coeff s)) := by
        rw [IsScalarTower.algebraMap_apply k L R]; rfl
      have hexp : (∑ l : Fin m, q * w (j₁.succAbove l) * s l) =
          q * ∑ l : Fin m, s l * w (j₁.succAbove l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have hmv : algebraMap k L (u'.coeff s) * ∏ l : Fin m, ξ l ^ s l =
          mvToL (MvPolynomial.monomial s (u'.coeff s)) := by
        have hmv_eq : mvToL = MvPolynomial.aeval ξ :=
          MvPolynomial.algHom_ext fun l => (MvPolynomial.aeval_X ξ l).symm
        rw [hmv_eq, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
          Finsupp.prod_fintype s _ (fun _ => pow_zero _)]
      have hcmul : PowerSeries.C (algebraMap k L (u'.coeff s)) *
            PowerSeries.C (∏ l : Fin m, ξ l ^ s l) =
          PowerSeries.C (mvToL (MvPolynomial.monomial s (u'.coeff s))) := by
        rw [← hmv, map_mul]
      rw [hcp, hsc, hexp, ← mul_assoc, hcmul]
    rw [hev u] at hu
    ext s; rw [MvPolynomial.coeff_zero]
    let d := q * ∑ l : Fin m, s l * w (j₁.succAbove l)
    have hc := congrArg (PowerSeries.coeff d) hu
    rw [map_zero, map_sum (PowerSeries.coeff d)] at hc
    have hc' : mvToL (∑ t ∈ u.support.filter
        (fun t => d = q * ∑ l : Fin m, t l * w (j₁.succAbove l)),
        MvPolynomial.monomial t (u.coeff t)) = 0 := by
      rw [map_sum, Finset.sum_filter]
      refine (Finset.sum_congr rfl fun t _ => ?_).trans hc
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hslice0 : (∑ t ∈ u.support.filter
        (fun t => d = q * ∑ l : Fin m, t l * w (j₁.succAbove l)),
        MvPolynomial.monomial t (u.coeff t)) = 0 :=
      hmvToL_inj (hc'.trans mvToL.map_zero.symm)
    have hcs := congrArg (MvPolynomial.coeff s) hslice0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcs
    simp only [MvPolynomial.coeff_monomial] at hcs
    by_cases hsu : s ∈ u.support
    · have hsmem : s ∈ u.support.filter
          (fun t => d = q * ∑ l : Fin m, t l * w (j₁.succAbove l)) :=
        Finset.mem_filter.mpr ⟨hsu, rfl⟩
      rw [Finset.sum_eq_single_of_mem s hsmem
        (fun t _ ht => by simp [ht])] at hcs
      simpa using hcs
    · exact Finsupp.notMem_support_iff.mp hsu
  obtain ⟨p', hp'_prime, hp'_zero, hp'_ker⟩ :=
    exists_prime_kernel_gen j₁ φ' hbase_inj f' hf'_ne hφ'_f'

  exact ⟨q, hq, ξ₁, p', hmvToL_inj, hφ'_f', hφ'_df'_dvd, hp'_prime, hp'_zero, hp'_ker⟩

lemma chartRing_lift_injective {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {m : ℕ} (P : (Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial k))ˣ)
    (F₀ F₀' : MvPolynomial (Fin (m + 1)) (Polynomial k))
    (hF₀_back : F₀ = fiberTransPoly (P⁻¹).val F₀')
    (hF₀'_hom : F₀'.IsHomogeneous (m + 1))
    (i₀ j : Fin (m + 1)) (hf'_ne : chartPoly i₀ F₀' ≠ 0) (uZ : Rˣ)
    (φ φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] R)
    (hchange_gen : ∀ {d : ℕ} {G : MvPolynomial (Fin (m + 1)) (Polynomial k)},
      G.IsHomogeneous d →
      uZ.val ^ d * φ (chartPoly j G) = φ' (chartPoly i₀ (fiberTransPoly P.val G)))
    (hφ_f : φ (chartPoly j F₀) = 0)
    (hf_prime : Prime (chartPoly j F₀))
    (p' : MvPolynomial (Fin (m + 1)) k) (hp'_prime : Prime p') (hp'_zero : φ' p' = 0)
    (hφ'_f' : φ' (chartPoly i₀ F₀') = 0)
    (hp'_ker : ∀ g' : MvPolynomial (Fin (m + 1)) k, φ' g' = 0 → p' ∣ g')
    (φA : ChartRing j F₀ →+* R)
    (hφA_mk : ∀ g, φA (Ideal.Quotient.mk (Ideal.span {chartPoly j F₀}) g) = φ g) :
    Function.Injective φA := by
  let f : MvPolynomial (Fin (m + 1)) k := chartPoly j F₀
  let f' : MvPolynomial (Fin (m + 1)) k := chartPoly i₀ F₀'
  obtain ⟨q', hf'_pq⟩ := hp'_ker f' hφ'_f'
  let dp := fibDeg i₀ p'
  let dq := fibDeg i₀ q'
  obtain ⟨hP₀'_hom, hP₀'_ch⟩ := homogPoly_spec i₀ dp p' (le_fibDeg i₀ p')
  obtain ⟨hQ₀'_hom, hQ₀'_ch⟩ := homogPoly_spec i₀ dq q' (le_fibDeg i₀ q')
  have hdpq_le : dp + dq ≤ m + 1 := by
    -- Pick `sp ∈ p'.support, sq ∈ q'.support` maximizing fiber degree!
    have hp'_ne : p' ≠ 0 := hp'_prime.ne_zero
    have hq'_ne : q' ≠ 0 := fun h => hf'_ne (by change f' = 0; rw [hf'_pq, h, mul_zero])
    have hle_prod : ∀ g₁ g₂ : MvPolynomial (Fin (m + 1)) k, g₁ ≠ 0 → g₂ ≠ 0 →
        fibDeg i₀ g₁ + fibDeg i₀ g₂ ≤ fibDeg i₀ (g₁ * g₂) := by
      intro g₁ g₂ h1 h2
      let wt0 : (Fin (m + 1) →₀ ℕ) → ℕ := fun s => ∑ b ∈ Finset.univ.erase i₀, s b
      let top1 : MvPolynomial (Fin (m + 1)) k :=
        ∑ s ∈ g₁.support.filter (fun s => wt0 s = fibDeg i₀ g₁),
          MvPolynomial.monomial s (g₁.coeff s)
      let top2 : MvPolynomial (Fin (m + 1)) k :=
        ∑ s ∈ g₂.support.filter (fun s => wt0 s = fibDeg i₀ g₂),
          MvPolynomial.monomial s (g₂.coeff s)
      have ht1 : top1 ≠ 0 := by
        obtain ⟨s₁, hs₁, he₁⟩ := Finset.exists_mem_eq_sup'
          (MvPolynomial.support_nonempty.mpr h1) wt0
        have he₁' : wt0 s₁ = fibDeg i₀ g₁ :=
          he₁.symm.trans (Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr h1) wt0)
        intro h0; have hc := congrArg (MvPolynomial.coeff s₁) h0
        simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single s₁ (fun t _ ht => if_neg ht)
          (fun h => absurd (Finset.mem_filter.mpr ⟨hs₁, he₁'⟩) h), if_pos rfl] at hc
        exact MvPolynomial.mem_support_iff.mp hs₁ hc
      have ht2 : top2 ≠ 0 := by
        obtain ⟨s₂, hs₂, he₂⟩ := Finset.exists_mem_eq_sup'
          (MvPolynomial.support_nonempty.mpr h2) wt0
        have he₂' : wt0 s₂ = fibDeg i₀ g₂ :=
          he₂.symm.trans (Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr h2) wt0)
        intro h0; have hc := congrArg (MvPolynomial.coeff s₂) h0
        simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single s₂ (fun t _ ht => if_neg ht)
          (fun h => absurd (Finset.mem_filter.mpr ⟨hs₂, he₂'⟩) h), if_pos rfl] at hc
        exact MvPolynomial.mem_support_iff.mp hs₂ hc
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero ht1 ht2)
      have hnz : (top1 * top2).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have hws : wt0 s = fibDeg i₀ g₁ + fibDeg i₀ g₂ := by
        rw [MvPolynomial.coeff_mul] at hnz
        obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have ha0 : top1.coeff a ≠ 0 := left_ne_zero_of_mul hne
        have hb0 : top2.coeff b ≠ 0 := right_ne_zero_of_mul hne
        have haw : wt0 a = fibDeg i₀ g₁ := by
          by_contra h
          simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at ha0
          rw [Finset.sum_eq_zero fun t ht => if_neg fun (e : t = a) =>
            h (e ▸ (Finset.mem_filter.mp ht).2)] at ha0
          exact ha0 rfl
        have hbw : wt0 b = fibDeg i₀ g₂ := by
          by_contra h
          simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hb0
          rw [Finset.sum_eq_zero fun t ht => if_neg fun (e : t = b) =>
            h (e ▸ (Finset.mem_filter.mp ht).2)] at hb0
          exact hb0 rfl
        have hsab : a + b = s := Finset.mem_antidiagonal.mp hab
        rw [← hsab]; dsimp [wt0]
        simp only [Finset.sum_add_distrib]; exact congrArg₂ (· + ·) haw hbw
      have hsame : (g₁ * g₂).coeff s = (top1 * top2).coeff s := by
        rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
        have hsab : a + b = s := Finset.mem_antidiagonal.mp hab
        have hwab : wt0 a + wt0 b = fibDeg i₀ g₁ + fibDeg i₀ g₂ := by
          rw [← hws, ← hsab]; dsimp [wt0]
          simp only [Finset.sum_add_distrib]
        by_cases ha1 : a ∈ g₁.support
        · by_cases hb2 : b ∈ g₂.support
          · have hle1 : wt0 a ≤ fibDeg i₀ g₁ := le_fibDeg i₀ g₁ a ha1
            have hle2 : wt0 b ≤ fibDeg i₀ g₂ := le_fibDeg i₀ g₂ b hb2
            have he1 : wt0 a = fibDeg i₀ g₁ := by omega
            have he2 : wt0 b = fibDeg i₀ g₂ := by omega
            have hta : top1.coeff a = g₁.coeff a := by
              simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              rw [Finset.sum_eq_single a (fun t _ ht => if_neg ht)
                (fun h => absurd (Finset.mem_filter.mpr ⟨ha1, he1⟩) h), if_pos rfl]
            have htb : top2.coeff b = g₂.coeff b := by
              simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              rw [Finset.sum_eq_single b (fun t _ ht => if_neg ht)
                (fun h => absurd (Finset.mem_filter.mpr ⟨hb2, he2⟩) h), if_pos rfl]
            rw [hta, htb]
          · have htb : top2.coeff b = 0 := by
              simp only [top2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              exact Finset.sum_eq_zero fun t ht => if_neg fun (e : t = b) =>
                hb2 (e ▸ (Finset.mem_filter.mp ht).1)
            have hgb : g₂.coeff b = 0 := Finsupp.notMem_support_iff.mp hb2
            dsimp only; rw [hgb, htb, mul_zero, mul_zero]
        · have hta : top1.coeff a = 0 := by
            simp only [top1, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
            exact Finset.sum_eq_zero fun t ht => if_neg fun (e : t = a) =>
              ha1 (e ▸ (Finset.mem_filter.mp ht).1)
          have hga : g₁.coeff a = 0 := Finsupp.notMem_support_iff.mp ha1
          dsimp only; rw [hga, hta, zero_mul, zero_mul]
      have hmem : s ∈ (g₁ * g₂).support :=
        MvPolynomial.mem_support_iff.mpr (hsame.symm ▸ hnz)
      rw [← hws]; exact le_fibDeg i₀ (g₁ * g₂) s hmem
    refine le_trans (hle_prod p' q' hp'_ne hq'_ne) ?_
    rw [← hf'_pq]
    refine Finset.sup_le fun s hs => ?_
    have hnz : (chartPoly i₀ F₀').coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [chartPoly_coeff_of_isHomogeneous i₀ hF₀'_hom] at hnz
    by_contra hgt; rw [if_neg hgt] at hnz; exact hnz rfl
  have hF₀'_fac : F₀' = MvPolynomial.X i₀ ^ (m + 1 - (dp + dq)) *
      homogPoly i₀ dp p' * homogPoly i₀ dq q' := by
    refine chartPoly_injective_of_isHomogeneous i₀ hF₀'_hom ?_ ?_
    · have h1 := ((MvPolynomial.isHomogeneous_X (Polynomial k) i₀).pow
        (m + 1 - (dp + dq))).mul hP₀'_hom
      have h2 := h1.mul hQ₀'_hom
      have hdeg_eq : 1 * (m + 1 - (dp + dq)) + dp + dq = m + 1 := by omega
      rwa [hdeg_eq] at h2
    · rw [chartPoly_mul, chartPoly_mul, chartPoly_pow, hP₀'_ch, hQ₀'_ch]
      have hx1 : chartPoly i₀ (MvPolynomial.X i₀ : MvPolynomial (Fin (m + 1)) (Polynomial k)) =
        1 := by
        simp [chartPoly]
      rw [hx1, one_pow, one_mul]; exact hf'_pq
  let pj : MvPolynomial (Fin (m + 1)) k :=
    chartPoly j (fiberTransPoly (P⁻¹).val (homogPoly i₀ dp p'))
  let rj : MvPolynomial (Fin (m + 1)) k :=
    chartPoly j (fiberTransPoly (P⁻¹).val
      (MvPolynomial.X i₀ ^ (m + 1 - (dp + dq)) * homogPoly i₀ dq q'))
  have hf_fac : f = pj * rj := by
    dsimp [f, pj, rj]; rw [hF₀_back, hF₀'_fac]
    simp only [map_mul, chartPoly_mul]; ring
  have hφ_pj : φ pj = 0 := by
    have hc := hchange_gen (fiberTransPoly_isHomogeneous (P⁻¹).val hP₀'_hom)
    have hbackP : fiberTransPoly P.val (fiberTransPoly (P⁻¹).val (homogPoly i₀ dp p')) =
        homogPoly i₀ dp p' := by
      change ((fiberTransPoly P.val).comp (fiberTransPoly (P⁻¹).val)) _ = _
      rw [fiberTransPoly_comp, Units.inv_mul, fiberTransPoly_one, RingHom.id_apply]
    rw [hbackP, hP₀'_ch, hp'_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ uZ.ne_zero)
  have hpj_nunit : ¬ IsUnit pj := fun ⟨u, hu⟩ => by
    have := congrArg φ u.val_inv
    rw [map_mul, hu, hφ_pj, zero_mul, map_one] at this; exact zero_ne_one this
  have hrj_unit : IsUnit rj :=
    (hf_prime.irreducible.isUnit_or_isUnit hf_fac).resolve_left hpj_nunit
  have hf_dvd_pj : f ∣ pj := ⟨(hrj_unit.unit⁻¹).val, by
    rw [hf_fac, mul_assoc]; change pj = pj * (hrj_unit.unit.val * (hrj_unit.unit⁻¹).val)
    rw [Units.mul_inv, mul_one]⟩
  -- Non-vanishing of `ℓ₀ := chartPoly j (fiberTransPoly P⁻¹ (X i₀))` under `φ`:
  let ℓ₀ : MvPolynomial (Fin (m + 1)) k :=
    chartPoly j (fiberTransPoly (P⁻¹).val (MvPolynomial.X i₀))
  have hφ_ℓ₀ : φ ℓ₀ ≠ 0 := by
    have hc := hchange_gen
      (fiberTransPoly_isHomogeneous (P⁻¹).val (MvPolynomial.isHomogeneous_X _ i₀))
    have hbackX : fiberTransPoly P.val
        (fiberTransPoly (P⁻¹).val (MvPolynomial.X i₀)) = MvPolynomial.X i₀ := by
      change ((fiberTransPoly P.val).comp (fiberTransPoly (P⁻¹).val)) _ = _
      rw [fiberTransPoly_comp, Units.inv_mul, fiberTransPoly_one, RingHom.id_apply]
    rw [hbackX, show chartPoly i₀ (MvPolynomial.X i₀ : MvPolynomial _ (Polynomial k)) = 1 by
      simp [chartPoly], map_one, pow_one] at hc
    exact right_ne_zero_of_mul_eq_one hc
  -- Now prove `∀ g, φ g = 0 → f ∣ g`!
  have hker : ∀ g : MvPolynomial (Fin (m + 1)) k, φ g = 0 → f ∣ g := by
    intro g hg
    let dg := fibDeg j g
    obtain ⟨hGg_hom, hGg_ch⟩ := homogPoly_spec j dg g (le_fibDeg j g)
    let Gg' := fiberTransPoly P.val (homogPoly j dg g)
    have hGg'_hom : Gg'.IsHomogeneous dg := fiberTransPoly_isHomogeneous P.val hGg_hom
    let g' := chartPoly i₀ Gg'
    have hφ'_g' : φ' g' = 0 := by
      have hc := hchange_gen hGg_hom
      rw [hGg_ch, hg, mul_zero] at hc; exact hc.symm
    obtain ⟨h', hg'_ph⟩ := hp'_ker g' hφ'_g'
    let dh := fibDeg i₀ h'
    obtain ⟨hH'_hom, hH'_ch⟩ := homogPoly_spec i₀ dh h' (le_fibDeg i₀ h')
    -- In homogeneous degree `dg + dp + dh`:
    -- `X i₀ ^ (dp + dh) * Gg' = X i₀ ^ dg * homogPoly i₀ dp p' * homogPoly i₀ dh h'`!
    have hhom_eq : MvPolynomial.X i₀ ^ (dp + dh) * Gg' =
        MvPolynomial.X i₀ ^ dg * homogPoly i₀ dp p' * homogPoly i₀ dh h' := by
      refine chartPoly_injective_of_isHomogeneous (d := dg + dp + dh) i₀ ?_ ?_ ?_
      · have h1 := ((MvPolynomial.isHomogeneous_X (Polynomial k) i₀).pow (dp + dh)).mul hGg'_hom
        have hd : 1 * (dp + dh) + dg = dg + dp + dh := by omega
        rwa [hd] at h1
      · have h1 := (((MvPolynomial.isHomogeneous_X (Polynomial k) i₀).pow dg).mul hP₀'_hom).mul
          hH'_hom
        have hd : 1 * dg + dp + dh = dg + dp + dh := by omega
        rwa [hd] at h1
      · have hx1 : chartPoly i₀ (MvPolynomial.X i₀ : MvPolynomial _ (Polynomial k)) = 1 := by
          simp [chartPoly]
        rw [chartPoly_mul, chartPoly_mul, chartPoly_mul, chartPoly_pow, chartPoly_pow, hx1,
          one_pow, one_pow, one_mul, one_mul, hP₀'_ch, hH'_ch]
        exact hg'_ph
    have hpush := congrArg (fun H => chartPoly j (fiberTransPoly (P⁻¹).val H)) hhom_eq
    simp only [map_mul, map_pow, chartPoly_mul, chartPoly_pow] at hpush
    have hbackG : fiberTransPoly (P⁻¹).val Gg' = homogPoly j dg g :=
      fiberTransPoly_apply_inv P _
    rw [hbackG, hGg_ch] at hpush
    have hpj_dvd : pj ∣ ℓ₀ ^ (dp + dh) * g :=
      ⟨ℓ₀ ^ dg * chartPoly j (fiberTransPoly (P⁻¹).val (homogPoly i₀ dh h')),
        by change ℓ₀ ^ (dp + dh) * g = _ at hpush; rw [hpush]; ring⟩
    have hf_dvd : f ∣ ℓ₀ ^ (dp + dh) * g := dvd_trans hf_dvd_pj hpj_dvd
    rcases hf_prime.dvd_or_dvd hf_dvd with hℓ | hgd
    · exfalso
      rcases hf_prime.dvd_of_dvd_pow hℓ with ⟨u, hu⟩
      exact hφ_ℓ₀ (by rw [hu, map_mul, hφ_f, zero_mul])
    · exact hgd
  intro a b hab
  obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨gb, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hsub : φ (ga - gb) = 0 := by
    rw [map_sub, ← hφA_mk, ← hφA_mk]; exact sub_eq_zero.mpr hab
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hker (ga - gb) hsub

lemma not_main :
    ¬ (∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (r : ℕ) (_ : 1 ≤ r)
      (E : (Matrix (Fin r) (Fin r) (LaurentPolynomial k))ˣ)
      (F₀ F₁ : MvPolynomial (Fin r) (Polynomial k))
      (H : Scheme.{0}) (sH : H ⟶ Spec (.of k))
      (A : HypersurfaceAtlas E F₀ F₁ H sH),
      ¬ IsTrivialVectorBundle E ∧
      HasDegreeZero E ∧
      IsGlobalSectionOfOr E F₀ F₁ ∧
      IsIntegral H ∧
      IsProper sH ∧
      AdmitsCrepantResolution sH A) := by
  classical
  rintro ⟨k, hfk, halgk, hchk, r, hr, E, F₀, F₁, H, sH, A,
    hntriv, hdeg, hsec, hintH, _, hcrep⟩
  obtain ⟨P, cP, F₀', i₀, w, hcP, hdetP, hF₀'_def, hF₀_back, hF₀'_ne, hF₀'_hom,
    hr2, hwi₀, hW2, hSne, hwt⟩ := birkhoff_weights hr E hntriv hdeg hsec
  let Spos : Finset (Fin r) := Finset.univ.filter (fun i => 0 < w i)
  have hScard_pos : 1 ≤ Spos.card := Finset.card_pos.mpr hSne
  by_cases hcard1 : Spos.card = 1
  · exact case_one_pos_weight hr2 A P F₀' hF₀_back hF₀'_ne hF₀'_hom w hW2 hwt hcard1
  -- Case 2: `2 ≤ Spos.card`! Write `r = m + 1` with `1 ≤ m` and rebase `r` by `subst`:
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hScard2 : 2 ≤ Spos.card := by omega
  let W : ℕ := ∑ i : Fin (m + 1), w i
  -- Step 1: Weighted minimum `M ≥ W` of `f' := chartPoly i₀ F₀'`, and active index `j₁ ∈ Spos`:
  let f' : MvPolynomial (Fin (m + 1)) k := chartPoly i₀ F₀'
  have hf'_ne : f' ≠ 0 := chartPoly_ne_zero_of_isHomogeneous i₀ hF₀'_hom hF₀'_ne
  let wt : (Fin (m + 1) →₀ ℕ) → ℕ := fun s => ∑ c : Fin (m + 1), s c * w c
  have hf'_wt : ∀ s ∈ f'.support, W ≤ wt s := by
    intro s hs
    have hnz : f'.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    dsimp [f'] at hnz
    rw [chartPoly_coeff_of_isHomogeneous i₀ hF₀'_hom] at hnz
    by_cases hle : ∑ b ∈ Finset.univ.erase i₀, s b ≤ m + 1
    · rw [if_pos hle] at hnz
      let e := s.update i₀ (m + 1 - ∑ b ∈ Finset.univ.erase i₀, s b)
      have he : e ∈ F₀'.support :=
        MvPolynomial.mem_support_iff.mpr (fun h0 => hnz (by simp [e, h0]))
      have heq_wt : wt e = wt s := Finset.sum_congr rfl fun c _ => by
        by_cases hc : c = i₀
        · rw [hc, hwi₀, mul_zero, mul_zero]
        · simp [e, Finsupp.coe_update, hc]
      rw [← heq_wt]; exact hwt e he
    · rw [if_neg hle] at hnz; exact absurd rfl hnz
  have hfsupp_ne : f'.support.Nonempty := MvPolynomial.support_nonempty.mpr hf'_ne
  let M : ℕ := f'.support.inf' hfsupp_ne wt
  obtain ⟨eStar, heStar_mem, heStar_wt⟩ := Finset.exists_mem_eq_inf' hfsupp_ne wt
  have hW_le_M : W ≤ M := by
    change W ≤ f'.support.inf' hfsupp_ne wt; rw [heStar_wt]; exact hf'_wt eStar heStar_mem
  have hex_j₁ : ∃ j₁ : Fin (m + 1), 1 ≤ eStar j₁ ∧ 1 ≤ w j₁ := by
    by_contra hall; push Not at hall
    have h0 : wt eStar = 0 := Finset.sum_eq_zero fun c _ => by
      by_cases h1 : 1 ≤ eStar c
      · have hw0 : w c = 0 := by have := hall c h1; omega
        rw [hw0, mul_zero]
      · have he0 : eStar c = 0 := by omega
        rw [he0, zero_mul]
    omega
  obtain ⟨j₁, hej₁, hwj₁⟩ := hex_j₁
  have hj₁_ne_i₀ : j₁ ≠ i₀ := fun h => by rw [h, hwi₀] at hwj₁; omega
  have hj₁_mem : j₁ ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj₁⟩
  have hex_j₂ : (Spos.erase j₁).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj₁_mem]; omega)
  obtain ⟨j₂, hj₂_er⟩ := hex_j₂
  have hj₂_ne_j₁ : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_er).1
  have hwj₂ : 1 ≤ w j₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂_er).2).2
  have hW_gt_wj₁ : w j₁ + w j₂ ≤ W := by
    dsimp [W]
    have hsub : ({j₁, j₂} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset hsub (f := w)
    rwa [Finset.sum_pair hj₂_ne_j₁.symm] at this
  let l₀ : Fin m := finPredNe j₁ i₀ hj₁_ne_i₀.symm
  have hl₀ : j₁.succAbove l₀ = i₀ := succAbove_finPredNe j₁ i₀ hj₁_ne_i₀.symm
  let l₂ : Fin m := finPredNe j₁ j₂ hj₂_ne_j₁
  have hl₂ : j₁.succAbove l₂ = j₂ := succAbove_finPredNe j₁ j₂ hj₂_ne_j₁
  -- Step 2: Construct weighted Newton-Puiseux arc over `L = AlgebraicClosure (Frac k[u])`!
  let B₀ := MvPolynomial (Fin m) k
  let K₀ := FractionRing B₀
  let L := AlgebraicClosure K₀
  have hcharK₀ : CharZero K₀ :=
    (RingHom.charZero_iff (IsFractionRing.injective B₀ K₀)).mp inferInstance
  let _ : CharZero L :=
    (RingHom.charZero_iff (algebraMap K₀ L).injective).mp hcharK₀
  let mvToL : B₀ →ₐ[k] L :=
    (IsScalarTower.toAlgHom k K₀ L).comp (IsScalarTower.toAlgHom k B₀ K₀)
  let ξ : Fin m → L := fun l => mvToL (MvPolynomial.X l)
  let R := PowerSeries L
  obtain ⟨q, hq, ξ₁, p', hmvToL_inj, hφ'_f', hφ'_df'_dvd, hp'_prime, hp'_zero, hp'_ker⟩ :=
    exists_weighted_puiseux_arc w f' hf'_ne M (fun s hs => Finset.inf'_le wt hs)
      eStar heStar_mem heStar_wt.symm j₁ hej₁
  let x : Fin (m + 1) → R := fun c =>
    if hc : c = j₁ then PowerSeries.X ^ (q * w j₁) * ξ₁
    else PowerSeries.C (ξ (finPredNe j₁ c hc)) * PowerSeries.X ^ (q * w c)
  have hx_j₁ : x j₁ = PowerSeries.X ^ (q * w j₁) * ξ₁ := dif_pos rfl
  have hx_succ : ∀ l : Fin m, x (j₁.succAbove l) =
      PowerSeries.C (ξ l) * PowerSeries.X ^ (q * w (j₁.succAbove l)) := fun l => by
    dsimp only [x]; rw [dif_neg (j₁.succAbove_ne l), finPredNe_succAbove]
  let ιkR : k →+* R := PowerSeries.C.comp (algebraMap k L)
  let φ' : MvPolynomial (Fin (m + 1)) k →ₐ[k] R := MvPolynomial.aeval x
  have hφ'_eq : ∀ g : MvPolynomial (Fin (m + 1)) k, φ' g = MvPolynomial.eval₂ ιkR x g :=
    fun g => by
      dsimp [φ', MvPolynomial.aeval_def]; congr 1
      ext c; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k L R]; rfl
  -- Step 3: Pick chart `j : Fin (m + 1)` with `P.val j i₀ ≠ 0`, verify `IsUnit (Z j)` and
  -- build injective `φA : ChartRing j F₀ →+* R`!
  have hex_j : ∃ j : Fin (m + 1), P.val j i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := congrArg (fun N : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial k) => N i₀ i₀)
      P.inv_mul
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, hall, mul_zero,
      Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨j, hPji₀⟩ := hex_j
  let v : Fin (m + 1) → R := fun c => if c = i₀ then 1 else x c
  let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun c a => Polynomial.eval₂ ιkR (x i₀) (P.val a c)
  let Z : Fin (m + 1) → R := fun a => ∑ c : Fin (m + 1), Qmat c a * v c
  have hxi₀ : x i₀ = PowerSeries.C (ξ l₀) := by
    rw [← hl₀, hx_succ, hl₀, hwi₀, mul_zero, pow_zero, mul_one]
  have hQ_const : ∀ c a : Fin (m + 1),
      Qmat c a = PowerSeries.C (mvToL (Polynomial.eval₂ MvPolynomial.C
        (MvPolynomial.X l₀) (P.val a c))) := fun c a => by
    dsimp [Qmat]; rw [hxi₀]
    refine Polynomial.induction_on' (motive := fun q =>
        Polynomial.eval₂ ιkR (PowerSeries.C (ξ l₀)) q =
          PowerSeries.C (mvToL (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l₀) q)))
      (P.val a c)
      (fun p₁ p₂ h₁ h₂ => by simp [Polynomial.eval₂_add, h₁, h₂])
      (fun n b => by
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X_pow, map_mul, map_pow, ιkR, RingHom.comp_apply, ξ]
        congr 2)
  have hZj_unit : IsUnit (Z j) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    suffices hne : PowerSeries.constantCoeff (Z j) ≠ 0 from hne.isUnit
    dsimp [Z]; simp only [map_sum, map_mul, hQ_const, PowerSeries.constantCoeff_C]
    let z0 : B₀ := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l₀) (P.val j i₀) +
      ∑ c ∈ (Finset.univ.erase i₀).filter (fun c => w c = 0),
        if hcj : c = j₁ then 0
        else Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l₀) (P.val j c) *
          MvPolynomial.X (finPredNe j₁ c hcj)
    have heq : (∑ c : Fin (m + 1),
        mvToL (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l₀) (P.val j c)) *
          PowerSeries.constantCoeff (v c)) = mvToL z0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      dsimp [z0]; rw [map_add, map_sum]
      congr 1
      · simp [v]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hci : c ≠ i₀ := (Finset.mem_erase.mp hc).1
        have hcj₁ : w c = 0 → c ≠ j₁ := fun hw0 h => by rw [h] at hw0; omega
        by_cases hw0 : w c = 0
        · simp [v, hci, x, hcj₁ hw0, hw0, ξ]
        · have hqp : q * w c ≠ 0 := mul_ne_zero (by omega) hw0
          by_cases hcj : c = j₁
          · subst hcj
            have hv0 : PowerSeries.constantCoeff (v c) = 0 := by
              have h1 : v c = x c := if_neg hci
              have h2 : x c = PowerSeries.X ^ (q * w c) * ξ₁ := dif_pos rfl
              rw [h1, h2, map_mul, map_pow, PowerSeries.constantCoeff_X,
                zero_pow hqp, zero_mul]
            rw [hv0, mul_zero]; by_cases hw0 : w c = 0 <;> simp [hw0]
          · simp [v, hci, x, hcj, hw0, zero_pow hqp]
    rw [heq]; intro h0
    have hz0 : z0 = 0 := hmvToL_inj (h0.trans (map_zero _).symm)
    -- Specialize `X l = 0` for `l ≠ l₀` and `X l₀ = Polynomial.X`:
    let sp : B₀ →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C
      (fun l : Fin m => if l = l₀ then Polynomial.X else 0)
    have hsp_poly : ∀ p : Polynomial k,
        sp (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X l₀) p) = p := fun p =>
      Polynomial.induction_on' p (fun p₁ p₂ h₁ h₂ => by simp [Polynomial.eval₂_add, h₁, h₂])
        (fun n b => by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X_pow, map_mul, map_pow]
          have hC : sp (MvPolynomial.C b) = Polynomial.C b := MvPolynomial.eval₂_C _ _ b
          have hX : sp (MvPolynomial.X l₀) = Polynomial.X := by
            dsimp only [sp]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, if_pos rfl]
          rw [hC, hX])
    have hsp0 := congrArg sp hz0
    simp only [z0, map_add, map_sum, hsp_poly, map_zero] at hsp0
    rw [Finset.sum_eq_zero fun c hc => by
      have hci : c ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
      have hcj : c ≠ j₁ := fun h => by
        have := (Finset.mem_filter.mp hc).2; rw [h] at this; omega
      rw [dif_neg hcj, map_mul]
      have hne_l : finPredNe j₁ c hcj ≠ l₀ := fun h =>
        hci (by rw [← succAbove_finPredNe j₁ c hcj, h, hl₀])
      have hx0 : sp (MvPolynomial.X (finPredNe j₁ c hcj)) = 0 := by
        dsimp only [sp]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, if_neg hne_l]
      rw [hx0, mul_zero], add_zero] at hsp0
    exact hPji₀ hsp0
  let uZ : Rˣ := hZj_unit.unit
  have huZ : uZ.val = Z j := rfl
  let y : Fin (m + 1) → R := fun a => Z a * (uZ⁻¹).val
  let ypt : Fin (m + 1) → R := fun a => if a = j then x i₀ else y a
  let φ : MvPolynomial (Fin (m + 1)) k →ₐ[k] R := MvPolynomial.aeval ypt
  have hφ_eq : ∀ g : MvPolynomial (Fin (m + 1)) k, φ g = MvPolynomial.eval₂ ιkR ypt g :=
    fun g => by
    dsimp [φ, MvPolynomial.aeval_def]; congr 1
    ext c; rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k L R]; rfl
  let f : MvPolynomial (Fin (m + 1)) k := chartPoly j F₀
  have hF₀_ne : F₀ ≠ 0 := hsec.1
  have hF₀_hom : F₀.IsHomogeneous (m + 1) := hsec.2.2.1
  have hf_ne : f ≠ 0 := chartPoly_ne_zero_of_isHomogeneous j hF₀_hom hF₀_ne
  have hchange_gen : ∀ {d : ℕ} {G : MvPolynomial (Fin (m + 1)) (Polynomial k)},
      G.IsHomogeneous d →
      uZ.val ^ d * φ (chartPoly j G) = φ' (chartPoly i₀ (fiberTransPoly P.val G)) := by
    intro d G hG
    rw [hφ_eq, hφ'_eq]
    have := chartPoly_change_eval ιkR P.val hG i₀ j (x i₀) v (if_pos rfl) uZ huZ
    have hxv : (fun c : Fin (m + 1) => if c = i₀ then x i₀ else v c) = x := by
      funext c; by_cases hc : c = i₀ <;> simp [v, hc]
    dsimp only at this; rw [hxv] at this; exact this
  have hφ_f : φ f = 0 := by
    have hc := hchange_gen hF₀_hom
    rw [← hF₀'_def] at hc
    change uZ.val ^ (m + 1) * φ f = φ' f' at hc
    rw [hφ'_f'] at hc
    exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ uZ.ne_zero)
  let φA : ChartRing j F₀ →+* R := Ideal.Quotient.lift _ φ.toRingHom fun g hg => by
    rw [Ideal.mem_span_singleton] at hg; rcases hg with ⟨u, rfl⟩
    change φ (f * u) = 0; rw [map_mul, hφ_f, zero_mul]
  have hne_chart : Nonempty (PrimeSpectrum (ChartRing j F₀)) :=
    ⟨PrimeSpectrum.comap φA ⟨⊥, Ideal.isPrime_bot⟩⟩
  obtain ⟨_, hf_prime⟩ := prime_chartPoly_of_nonempty A j hf_ne hne_chart
  -- Prove `Function.Injective φA` (i.e. `∀ g, φ g = 0 → f ∣ g`):
  have hf_prime : Prime (chartPoly j F₀) :=
    (prime_chartPoly_of_nonempty A j hf_ne
      ⟨PrimeSpectrum.comap φA ⟨⊥, Ideal.isPrime_bot⟩⟩).2
  have hφA_inj : Function.Injective φA :=
    chartRing_lift_injective P F₀ F₀' hF₀_back hF₀'_hom i₀ j hf'_ne uZ φ φ'
      hchange_gen hφ_f hf_prime p' hp'_prime hp'_zero hφ'_f' hp'_ker φA (fun _ => rfl)
  -- Step 4: Properness valuative criterion + crepant affine chart pullback!
  let K := FractionRing R
  obtain ⟨Bcre, hcrB, halgB, ψAlg, φV, ω, hψ_mk, hω_mem, hres_a⟩ :=
    crepant_valuative_pullback A hcrep j φ φA (fun _ => rfl) hφA_inj
  -- Step 5: Construct the `m` `R`-preserving `k`-derivations `D : Fin m → Derivation k R R`,
  -- contract `ω` and the Poincaré-residue identity, and apply the Jacobian + cofactor identities!
  have hDL : ∀ l : Fin m, ∃ DL : Derivation k L L,
      ∀ u : Fin m, DL (ξ u) = if u = l then 1 else 0 := fun l => by
    let dK : Derivation k K₀ K₀ := extendDerivationToFrac (MvPolynomial.pderiv l)
    obtain ⟨DL, hDL_ext⟩ := extend_derivation_algebraic (k := k) (K₀ := K₀) (L := L) dK
    refine ⟨DL, fun u => ?_⟩
    change DL (algebraMap K₀ L (algebraMap B₀ K₀ (MvPolynomial.X u))) = _
    rw [hDL_ext, extendDerivationToFrac_apply, MvPolynomial.pderiv_X]
    by_cases hul : u = l <;> simp [hul]
  let D : Fin m → Derivation k R R := fun u =>
    if u = l₂ then psDerivT k L else psDerivCoeff (hDL u).choose
  let DK : Fin m → Derivation k K K := fun u => extendDerivationToFrac (D u)
  obtain ⟨h, hh⟩ := @exteriorContract_push_mem_ring k Bcre R _ hcrB _ _ halgB _ m D ψAlg ω hω_mem
  have hres_R : ∀ a : Fin (m + 1),
      φ (MvPolynomial.pderiv a f) * h =
        (-1 : R) ^ a.val *
          Matrix.det (Matrix.of fun u l : Fin m => D u (ypt (a.succAbove l))) := by
    intro a
    have hρ_chart : ∀ g : MvPolynomial (Fin (m + 1)) k,
        ((IsScalarTower.toAlgHom k R K).comp ψAlg) (φV (chartMk j F₀ g)) =
          algebraMap R K (φ g) := fun g =>
      congrArg (algebraMap R K) (hψ_mk g)
    have hid := congrArg (exteriorContract DK) (hres_a a)
    rw [map_smul, smul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, exteriorContract_ιMulti, hρ_chart, hh] at hid
    have hDK : (Matrix.of fun u l : Fin m =>
          DK u (((IsScalarTower.toAlgHom k (PowerSeries L)
            (FractionRing (PowerSeries L))).comp ψAlg)
              (φV (chartMk j F₀ (MvPolynomial.X (a.succAbove l)))))) =
        (Matrix.of fun u l : Fin m => D u (ypt (a.succAbove l))).map (algebraMap R K) := by
      ext u l
      have hx : φ (MvPolynomial.X (a.succAbove l)) = ypt (a.succAbove l) :=
        MvPolynomial.aeval_X ypt (a.succAbove l)
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, hρ_chart, hx]
      exact extendDerivationToFrac_apply (D u) (ypt (a.succAbove l))
    rw [hDK, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hid
    exact IsFractionRing.injective R K
      (by simpa only [map_mul, map_pow, map_neg, map_one] using hid)
  -- Verify chain rule `D u (ypt a) = (Amat * Jmat) u a`!
  let Amat : Matrix (Fin m) (Fin (m + 1)) R := Matrix.of fun u c => D u (x c)
  let dZ : Fin (m + 1) → R := fun a =>
    ∑ c : Fin (m + 1), Polynomial.eval₂ ιkR (x i₀) (P.val a c).derivative * v c
  let Jmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun c a =>
    if c = i₀ then
      if a = j then 1 else (dZ a - y a * dZ j) * (uZ⁻¹).val
    else
      if a = j then 0 else (Qmat c a - y a * Qmat c j) * (uZ⁻¹).val
  have hchain_D : ∀ (u : Fin m) (a : Fin (m + 1)), D u (ypt a) = (Amat * Jmat) u a :=
    projective_deriv_chain P.val ιkR
      (fun c => by rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply k L R]; rfl)
      i₀ j x uZ huZ D
  have hres_AJ : ∀ a : Fin (m + 1),
      φ (MvPolynomial.pderiv a f) * h =
        (-1 : R) ^ a.val *
          Matrix.det (Matrix.of fun u l : Fin m => (Amat * Jmat) u (a.succAbove l)) := by
    intro a; rw [hres_R a]
    exact congrArg₂ (· * ·) rfl
      (congrArg Matrix.det (Matrix.ext fun u l => hchain_D u (a.succAbove l)))
  have hcof := cofactor_chain_identity Jmat Amat (fun a => φ (MvPolynomial.pderiv a f))
    h j₁ hres_AJ
  have hpderiv_f' : φ' (MvPolynomial.pderiv j₁ f') =
      uZ.val ^ (m + 1) * ∑ a : Fin (m + 1), Jmat j₁ a * φ (MvPolynomial.pderiv a f) := by
    rw [hφ'_eq]; simp only [hφ_eq]
    have := chartPoly_change_pderiv ιkR P.val hF₀_hom i₀ j j₁ hj₁_ne_i₀ x uZ huZ
      (by change MvPolynomial.eval₂ ιkR ypt f = 0; rwa [← hφ_eq])
    rw [← hF₀'_def] at this
    refine this.trans ?_
    congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    have hja : Jmat j₁ a = if a = j then 0 else (Qmat j₁ a - y a * Qmat j₁ j) * (uZ⁻¹).val :=
      if_neg hj₁_ne_i₀
    rw [hja]
  have hJdet : uZ.val ^ (m + 1) * Jmat.det = PowerSeries.C (algebraMap k L cP) := by
    have h1 := projective_jacobian_det Qmat i₀ j v (if_pos rfl) uZ huZ dZ
    have hQdet : Qmat.det = PowerSeries.C (algebraMap k L cP) := by
      have hQt : Qmat.transpose = P.val.map (Polynomial.eval₂RingHom ιkR (x i₀)) := by
        ext a c; simp [Qmat]
      rw [← Matrix.det_transpose, hQt, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdetP]
      simp [ιkR]
    exact h1.trans hQdet
  have hmaster : φ' (MvPolynomial.pderiv j₁ f') * h =
      PowerSeries.C (algebraMap k L cP) * (-1 : R) ^ j₁.val *
        Matrix.det (Matrix.of fun u l : Fin m => D u (x (j₁.succAbove l))) := by
    rw [hpderiv_f', mul_assoc, hcof]
    calc uZ.val ^ (m + 1) * ((-1 : R) ^ j₁.val *
          Matrix.det (Matrix.of fun u l : Fin m => Amat u (j₁.succAbove l)) * Jmat.det)
        = (uZ.val ^ (m + 1) * Jmat.det) * (-1 : R) ^ j₁.val *
          Matrix.det (Matrix.of fun u l : Fin m => Amat u (j₁.succAbove l)) := by ring
      _ = (uZ.val ^ (m + 1) * Jmat.det) * (-1 : R) ^ j₁.val *
          Matrix.det (Matrix.of fun u l : Fin m => D u (x (j₁.succAbove l))) := rfl
      _ = _ := by rw [hJdet]
  -- Step 6: Compute `det(D u (x (j₁.succAbove l))) = C (ξ l₂) * (q * w j₂) * X ^ (q * (W - w j₁) -
  -- 1)`!
  have hdet_sub : Matrix.det (Matrix.of fun u l : Fin m => D u (x (j₁.succAbove l))) =
      PowerSeries.C (ξ l₂) * ((q * w j₂ : ℕ) : R) *
        PowerSeries.X ^ (q * (W - w j₁) - 1) := by
    have hrow_ne : ∀ (u l : Fin m), u ≠ l₂ →
        D u (x (j₁.succAbove l)) =
          if l = u then PowerSeries.X ^ (q * w (j₁.succAbove u)) else 0 := by
      intro u l hu
      have hDu : D u = psDerivCoeff (hDL u).choose := if_neg hu
      rw [hDu, hx_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        psDerivCoeff_C, (hDL u).choose_spec l, Derivation.leibniz_pow, psDerivCoeff_X,
        smul_zero, smul_zero, mul_zero, zero_add]
      by_cases hlu : l = u <;> simp [hlu]
    have hrow_eq : D l₂ (x (j₁.succAbove l₂)) =
        PowerSeries.C (ξ l₂) * ((q * w j₂ : ℕ) : R) * PowerSeries.X ^ (q * w j₂ - 1) := by
      have hDl : D l₂ = psDerivT k L := if_pos rfl
      rw [hDl, hx_succ, hl₂, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        psDerivT_C, mul_zero, add_zero, Derivation.leibniz_pow, psDerivT_X,
        nsmul_eq_mul, smul_eq_mul, mul_one]
      ring
    rw [Matrix.det_apply', Finset.sum_eq_single 1
      (fun σ _ hσ => by
        have hex : ∃ u : Fin m, u ≠ l₂ ∧ σ u ≠ u := by
          by_contra hall; push Not at hall
          refine hσ (Equiv.ext fun u => ?_)
          by_cases hu : u = l₂
          · rw [hu]; by_contra hne
            exact hne (σ.injective (hall (σ l₂) hne))
          · exact hall u hu
        rcases hex with ⟨u, hul₂, hσu⟩
        have hne_s : σ.symm u ≠ u := fun h => hσu (by simpa using congrArg σ h.symm)
        have h0 : D u (x (j₁.succAbove (σ.symm u))) = 0 := by
          rw [hrow_ne u (σ.symm u) hul₂, if_neg hne_s]
        rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm u))
          (by simp only [Matrix.of_apply, Equiv.apply_symm_apply]; exact h0),
          mul_zero])
      (by simp)]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Matrix.of_apply,
      Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₂), hrow_eq,
      Finset.prod_congr rfl (fun u hu => by
        rw [hrow_ne u u (Finset.mem_erase.mp hu).1, if_pos rfl]),
      Finset.prod_pow_eq_pow_sum, mul_assoc, ← pow_add]
    congr 2
    have hsum_w : w j₁ + ∑ u : Fin m, w (j₁.succAbove u) = W :=
      (Fin.sum_univ_succAbove w j₁).symm
    have hsum_q : q * w j₂ + ∑ u ∈ Finset.univ.erase l₂, q * w (j₁.succAbove u) =
        q * (W - w j₁) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun u : Fin m => q * w (j₁.succAbove u))
        (Finset.mem_univ l₂)
      rw [hl₂, ← Finset.mul_sum] at h1
      rw [← Finset.mul_sum, h1, ← Finset.mul_sum]; exact congrArg (q * ·) (by omega)
    have hpos : 1 ≤ q * w j₂ := Nat.mul_pos (by omega) (by omega)
    omega
  rw [hdet_sub] at hmaster
  -- Step 7: Cancel `X ^ (q * (W - w j₁) - 1)` and apply `constantCoeff` ⇒ CONTRADICTION!!
  obtain ⟨g₁, hg₁⟩ := hφ'_df'_dvd
  rw [hg₁] at hmaster
  let E₀ : ℕ := q * (W - w j₁) - 1
  let E₁ : ℕ := q * (M - W)
  have hexp_split : q * (M - w j₁) = E₀ + (E₁ + 1) := by
    have hpos : 1 ≤ q * (W - w j₁) := Nat.mul_pos (by omega) (by omega)
    have : q * (M - w j₁) = q * (W - w j₁) + q * (M - W) := by
      rw [← mul_add]; congr 1; omega
    dsimp [E₀, E₁]; omega
  have hlhs : PowerSeries.X ^ (q * (M - w j₁)) * g₁ * h =
      PowerSeries.X ^ E₀ * (PowerSeries.X * (PowerSeries.X ^ E₁ * g₁ * h)) := by
    rw [hexp_split, pow_add, pow_succ]; ring
  have hrhs : PowerSeries.C (algebraMap k L cP) * (-1 : R) ^ j₁.val *
      (PowerSeries.C (ξ l₂) * ((q * w j₂ : ℕ) : R) * PowerSeries.X ^ E₀) =
      PowerSeries.X ^ E₀ *
        (PowerSeries.C (algebraMap k L cP) * (-1 : R) ^ j₁.val *
          PowerSeries.C (ξ l₂) * ((q * w j₂ : ℕ) : R)) := by ring
  change _ = PowerSeries.C (algebraMap k L cP) * (-1 : R) ^ j₁.val *
    (PowerSeries.C (ξ l₂) * ((q * w j₂ : ℕ) : R) * PowerSeries.X ^ E₀) at hmaster
  rw [hlhs, hrhs] at hmaster
  have hcancel :=
    mul_left_cancel₀ (pow_ne_zero E₀ (PowerSeries.X_ne_zero : (PowerSeries.X : R) ≠ 0))
    hmaster
  have hcc := congrArg (PowerSeries.constantCoeff (R := L)) hcancel
  simp only [map_mul, map_pow, map_neg, map_one, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, zero_mul] at hcc
  have h1 : algebraMap k L cP ≠ 0 := fun h0 =>
    hcP ((algebraMap k L).injective (h0.trans (map_zero _).symm))
  have h2 : (-1 : L) ^ j₁.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h3 : ξ l₂ ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero l₂ (hmvToL_inj (h0.trans mvToL.map_zero.symm))
  have h4 : ((q * w j₂ : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4 hcc.symm

end MainDisproof

end Mo393504

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393504.main) := Mo393504.not_main
