import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


open MvPolynomial
open scoped BigOperators Matrix

namespace Homogeneous

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def coordinates {n d} (x : Fin n → E d) : Matrix (Fin n) (Fin (d + 1)) ℝ :=
  fun i => Fin.cons 1 (fun j => x i j)

theorem minor_ne_zero {n d} (x : Fin n → E d)
    (hx : AlgebraicIndependent ℚ (fun ij : Fin n × Fin d => x ij.1 ij.2))
    (e : Fin (d + 1) ↪ Fin n) :
    ((coordinates x).submatrix e id).det ≠ 0 := by
  classical
  let R := MvPolynomial (Fin n × Fin d) ℚ
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    fun i => Fin.cons 1 (fun j => X (e i, j))
  let g : Fin n × Fin d → ℚ := fun ij => if ij.1 = e ij.2.succ then 1 else 0
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    fun i => Fin.cons 1 (fun j => if i = j.succ then 1 else 0)
  have hAB : (eval g).mapMatrix A = B := by
    ext i j
    change eval g (A i j) = B i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [A, B]
    · simp [A, B, g, e.injective.eq_iff]
  have hzero (w : Fin (d + 1) → ℚ) (hw : B *ᵥ w = 0) : w = 0 := by
    have w0 : w 0 = 0 := by
      have h := congrFun hw 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, Ne.symm (Fin.succ_ne_zero _)] using h
    funext j
    refine Fin.cases w0 (fun k => ?_) j
    have h := congrFun hw k.succ
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, w0, ite_mul, eq_comm] using h
  have hBinj : Function.Injective B.mulVec := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [Matrix.mulVec_sub, hab, sub_self]
  have hBunit : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp hBinj
  have hAdet : A.det ≠ 0 := by
    intro hz
    have h := congrArg (eval g) hz
    rw [RingHom.map_det, hAB, map_zero] at h
    exact ((Matrix.isUnit_iff_isUnit_det B).mp hBunit).ne_zero h
  intro hz
  apply hAdet
  apply hx.eq_zero_of_aeval_eq_zero
  rwa [AlgHom.map_det, show (aeval (fun ij : Fin n × Fin d => x ij.1 ij.2)).mapMatrix A =
    (coordinates x).submatrix e id by
      ext i j
      change aeval (fun ij : Fin n × Fin d => x ij.1 ij.2) (A i j) = (coordinates x) (e i) j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [A, coordinates]]

end Homogeneous

open scoped BigOperators Matrix

namespace RadialConversion

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def coordinates {n d} (x : Fin n → E d) : Matrix (Fin n) (Fin (d + 1)) ℝ :=
  fun i => Fin.cons 1 (fun j => x i j)

def affineValues {n d : ℕ} (x : Fin n → E d) (S : Finset (Fin n)) (z : S → ℝ) : Prop :=
  ∃ b : ℝ, ∃ c : Fin d → ℝ, ∀ i, z i = b + ∑ k, c k * x i.1 k

theorem restrict_scale {n d : ℕ} (x : Fin n → E d) (s : Fin n → ℝ)
    (hs : ∀ i, s i ≠ 0) (T : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hT : IsUnit T.det) (S : Finset (Fin n)) (z : S → ℝ) :
    let U := Matrix.diagonal s * coordinates x * T
    (∃ a : Fin (d+1) → ℝ, (fun i : S => s i.1 * z i) = U.submatrix Subtype.val id *ᵥ a) ↔
      affineValues x S z := by
  classical
  dsimp only
  have hEval (a : Fin (d+1) → ℝ) (i : S) :
      (((Matrix.diagonal s * coordinates x * T).submatrix Subtype.val id) *ᵥ a) i =
        s i.1 * ((T *ᵥ a) 0 + ∑ k : Fin d, (T *ᵥ a) k.succ * x i.1 k) := by
    change ((Matrix.diagonal s * coordinates x * T) *ᵥ a) i.1 = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 1
    simp [Matrix.mulVec, dotProduct, coordinates, Fin.sum_univ_succ, mul_comm]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(T *ᵥ a) 0, fun j => (T *ᵥ a) j.succ, fun i => ?_⟩
    have h := congrFun ha i
    rw [hEval] at h
    exact (mul_right_inj' (hs i.1)).mp h
  · rintro ⟨b, c, hc⟩
    let w : Fin (d+1) → ℝ := Fin.cons b c
    let a := T⁻¹ *ᵥ w
    have hTa : T *ᵥ a = w := by
      rw [show a = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
    refine ⟨a, ?_⟩
    funext i
    rw [hEval, hTa, hc i]
    simp [w]

end RadialConversion

open Filter
open scoped BigOperators Matrix Topology

namespace RadialStationarity

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

def rowSquares (V : Matrix m r ℝ) (a : m) : ℝ := ∑ k, V a k ^ 2
noncomputable def objective (V : Matrix m r ℝ) : ℝ := ∑ a, Real.log (rowSquares V a)
noncomputable def covariance (V : Matrix m r ℝ) (i j : r) : ℝ :=
  ∑ a, (V a i * V a j) / rowSquares V a

private theorem derivative_zero (f : m → ℝ → ℝ) (c : m → ℝ)
    (hf : ∀ a, HasDerivAt (f a) (c a) 0) (hpos : ∀ a, 0 < f a 0)
    (hmin : IsLocalMin (fun t => ∑ a, Real.log (f a t)) 0) :
    ∑ a, c a / f a 0 = 0 := by
  have hDeriv : HasDerivAt (fun t => ∑ a, Real.log (f a t)) (∑ a, c a / f a 0) 0 :=
    HasDerivAt.fun_sum fun a _ => (hf a).log (hpos a).ne'
  exact hDeriv.deriv.symm.trans hmin.deriv_eq_zero

theorem covariance_off_diag (V : Matrix m r ℝ) (hpos : ∀ a, 0 < rowSquares V a)
    (hmin : ∀ B : Matrix r r ℝ, B.det = 1 → objective V ≤ objective (V * B))
    {i j : r} (hij : i ≠ j) : covariance V i j = 0 := by
  let f (a : m) (t : ℝ) := rowSquares (V * Matrix.transvection i j t) a
  let c (a : m) := 2 * (V a i * V a j)
  have hf0 (a : m) : f a 0 = rowSquares V a := by simp [f]
  have hf (a : m) : HasDerivAt (f a) (c a) 0 := by
    have hf' (t : ℝ) : f a t =
        (V a j + t * V a i) ^ 2 + ∑ k ∈ Finset.univ.erase j, V a k ^ 2 := by
      unfold f rowSquares
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Matrix.mul_transvection_apply_same]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ (Finset.ne_of_mem_erase hk)]
    rw [show f a = _ from funext hf']
    have hlin : HasDerivAt (fun t : ℝ => V a j + t * V a i) (V a i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V a i)).const_add (V a j)
    simpa [c, mul_assoc, mul_comm, mul_left_comm] using
      (hlin.fun_pow 2).add_const (∑ k ∈ Finset.univ.erase j, V a k ^ 2)
  have hloc : IsLocalMin (fun t => ∑ a, Real.log (f a t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [hf0, f, objective] using hmin (Matrix.transvection i j t)
      (Matrix.det_transvection_of_ne i j hij t)
  have hzero := derivative_zero f c hf (fun a => by rw [hf0]; exact hpos a) hloc
  simp_rw [hf0, c, mul_div_assoc, ← Finset.mul_sum] at hzero
  simpa [covariance, mul_div_assoc] using (mul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem change_diagonal (i j : r) (hij : i ≠ j) (t : ℝ) :
    (Matrix.diagonal (fun k : r => if k = i then Real.exp t else if k = j then Real.exp (-t) else 1)).det = 1 := by
  rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  have hj : j ∈ (Finset.univ : Finset r).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  simp only [if_neg hij.symm, if_pos rfl]
  have he : (∏ k ∈ (Finset.univ : Finset r).erase i |>.erase j,
      if k = i then Real.exp t else if k = j then Real.exp (-t) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hk' := Finset.mem_erase.mp hk
    simp [hk'.1, Finset.ne_of_mem_erase hk'.2]
  rw [he]
  simp [← Real.exp_add]

theorem covariance_diag (V : Matrix m r ℝ) (hpos : ∀ a, 0 < rowSquares V a)
    (hmin : ∀ B : Matrix r r ℝ, B.det = 1 → objective V ≤ objective (V * B))
    {i j : r} : covariance V i i = covariance V j j := by
  classical
  by_cases hij : i = j
  · rw [hij]
  let D (t : ℝ) := Matrix.diagonal (fun k : r =>
    if k = i then Real.exp t else if k = j then Real.exp (-t) else 1)
  let f (a : m) (t : ℝ) := rowSquares (V * D t) a
  let c (a : m) := 2 * (V a i ^ 2 - V a j ^ 2)
  have hD0 : D 0 = 1 := by simp [D]
  have hf0 (a : m) : f a 0 = rowSquares V a := by simp [f, hD0]
  have hf (a : m) : HasDerivAt (f a) (c a) 0 := by
    unfold f rowSquares
    have hsum : HasDerivAt
        (fun t => ∑ k, ((V * D t) a k) ^ 2)
        (∑ k, if k = i then 2 * V a i ^ 2 else if k = j then -(2 * V a j ^ 2) else 0) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      by_cases hi : k = i
      · subst k
        have hfun : (fun t => ((V * D t) a i) ^ 2) = fun t => (V a i * Real.exp t) ^ 2 := by
          funext t
          simp [D, Matrix.mul_diagonal]
        rw [hfun]
        have he : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
        simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using (he.const_mul (V a i)).fun_pow 2
      by_cases hj : k = j
      · subst k
        have hfun : (fun t => ((V * D t) a j) ^ 2) = fun t => (V a j * Real.exp (-t)) ^ 2 := by
          funext t
          simp [D, Matrix.mul_diagonal, Ne.symm hij]
        rw [hfun]
        have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
          change HasDerivAt (- (id : ℝ → ℝ)) (-1) 0
          exact (hasDerivAt_id (0 : ℝ)).neg
        have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 hn
        simpa [Ne.symm hij, pow_two, mul_assoc, mul_comm, mul_left_comm] using (he.const_mul (V a j)).fun_pow 2
      · simpa [D, Matrix.mul_diagonal, hi, hj] using hasDerivAt_const (0 : ℝ) (V a k ^ 2)
    convert hsum using 1
    rw [show (∑ k, if k = i then 2 * V a i ^ 2 else if k = j then -(2 * V a j ^ 2) else 0) =
      2 * V a i ^ 2 - 2 * V a j ^ 2 by
        rw [show (fun k => if k = i then 2 * V a i ^ 2 else if k = j then -(2 * V a j ^ 2) else 0) =
          fun k => (if k = i then 2 * V a i ^ 2 else 0) + (if k = j then -(2 * V a j ^ 2) else 0) by
            funext k
            by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all,
          Finset.sum_add_distrib]
        simp [sub_eq_add_neg]]
    simp [c]
    ring
  have hloc : IsLocalMin (fun t => ∑ a, Real.log (f a t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [hf0, f, objective] using hmin (D t) (change_diagonal i j hij t)
  have hz := derivative_zero f c hf (fun a => by rw [hf0]; exact hpos a) hloc
  simp_rw [hf0, c, mul_sub, sub_div, Finset.sum_sub_distrib, mul_div_assoc, ← Finset.mul_sum] at hz
  unfold covariance
  simp only [pow_two] at hz
  linarith only [hz]

end RadialStationarity

open scoped BigOperators Matrix Matrix.Norms.Elementwise

namespace RadialCoercivity

noncomputable def size {m r : Type*} [Fintype r] (X : Matrix m r ℝ) (i : m) : ℝ :=
  Real.sqrt (∑ j, X i j ^ 2)

theorem abs_entry_le_size {m r : Type*} [Fintype r]
    (X : Matrix m r ℝ) (i : m) (j : r) : |X i j| ≤ size X i := by
  classical
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

private theorem leibniz_bound {r : Type*} [Fintype r] [DecidableEq r] (T : Matrix r r ℝ) :
    |T.det| ≤ (Fintype.card (Equiv.Perm r) : ℝ) * ∏ i, size T i := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ w : Equiv.Perm r, |(↑(Equiv.Perm.sign w) : ℝ) * ∏ i, T (w i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Equiv.Perm r, ∏ i, size T i := by
      apply Finset.sum_le_sum
      intro w _
      have hsign : |(↑(Equiv.Perm.sign w) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod, ← Equiv.prod_comp w (size T)]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => abs_entry_le_size T (w i) i)
    _ = _ := by simp

theorem bounded_sublevel {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (X : Matrix (Fin n) (Fin r) ℝ)
    (hdet : ∀ e : Fin r ↪ Fin n, IsUnit (X.submatrix e id).det)
    (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : Matrix (Fin r) (Fin r) ℝ, T.det = 1 →
      (∏ i, size (X*T) i) ≤ L → ‖T‖ ≤ C := by
  classical
  let B (e : Fin r ↪ Fin n) := X.submatrix e id
  let C₀ : ℝ := 1 + (r : ℝ) * ∑ e : Fin r ↪ Fin n, ‖(B e)⁻¹‖
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hCinv (e : Fin r ↪ Fin n) : (r : ℝ) * ‖(B e)⁻¹‖ ≤ C₀ := by
    have h := Finset.single_le_sum (f := fun e : Fin r ↪ Fin n => ‖(B e)⁻¹‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ e)
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ r by positivity)
    dsimp [C₀]
    linarith
  let δ₀ : ℝ := ∏ e : Fin r ↪ Fin n, min 1 |(B e).det|
  have hδ₀ : 0 < δ₀ := by
    apply Finset.prod_pos
    intro e _
    exact lt_min zero_lt_one (abs_pos.mpr (hdet e).ne_zero)
  have hδ (e : Fin r ↪ Fin n) : δ₀ ≤ |(B e).det| := by
    have h := Finset.prod_le_prod_of_subset_of_le_one (s := {e}) (Finset.subset_univ _)
      (f := fun e : Fin r ↪ Fin n => min 1 |(B e).det|)
      (fun a _ => le_min zero_le_one (abs_nonneg _))
      (fun _ _ _ => min_le_left _ _)
    exact (show δ₀ ≤ min 1 |(B e).det| by simpa using h).trans (min_le_right _ _)
  let F : ℝ := Fintype.card (Equiv.Perm (Fin r))
  have hF : 0 < F := by dsimp [F]; positivity
  let δ : ℝ := δ₀ / F
  have hδpos : 0 < δ := div_pos hδ₀ hF
  refine ⟨2 * C₀ * max 1 (L / δ), by positivity, fun T hT ht => ?_⟩
  let q : ℝ := ‖T‖ / (2 * C₀)
  by_cases hq : q ≤ 1
  · have h : ‖T‖ ≤ max 1 (L/δ) * (2*C₀) :=
      (div_le_iff₀ (by positivity : 0 < 2*C₀)).mp (hq.trans (le_max_left 1 (L/δ)))
    simpa only [mul_comm (2*C₀)] using h
  have hq' : 1 < q := lt_of_not_ge hq
  let U : Finset (Fin n) := Finset.univ.filter (fun i => size (X*T) i < q)
  have hU : U.card < r := by
    by_contra! hUr
    obtain ⟨I,hIU,hIr⟩ := Finset.exists_subset_card_eq hUr
    let e : Fin r ↪ Fin n := (I.equivFinOfCardEq hIr).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩
    have hrow (i : Fin r) : size (X*T) (e i) ≤ q :=
      (Finset.mem_filter.mp (hIU ((I.equivFinOfCardEq hIr).symm i).2)).2.le
    have hSub : (X*T).submatrix e id = B e * T := by
      ext i j
      rfl
    have hSolve : (B e)⁻¹ * (X*T).submatrix e id = T := by
      rw [hSub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet e), Matrix.one_mul]
    have hNorm : ‖T‖ ≤ (r : ℝ) * ‖(B e)⁻¹‖ * q := by
      apply (Matrix.norm_le_iff (by positivity)).mpr
      intro i j
      rw [← hSolve, Matrix.mul_apply, Real.norm_eq_abs]
      calc
        _ ≤ ∑ k, |(B e)⁻¹ i k * (X*T).submatrix e id k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin r, ‖(B e)⁻¹‖ * q := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact mul_le_mul
            (by simpa [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm (B e)⁻¹ (i := i) (j := k))
            ((abs_entry_le_size (X*T) (e k) j).trans (hrow k))
            (abs_nonneg _) (norm_nonneg _)
        _ = _ := by simp [mul_assoc]
    have hbad : ‖T‖ ≤ C₀*q := hNorm.trans (mul_le_mul_of_nonneg_right (hCinv e) (by positivity))
    have hidentity : (2*C₀)*q = ‖T‖ := by
      rw [mul_comm, show q = ‖T‖ / (2*C₀) from rfl, div_mul_cancel₀ _ (by positivity : (2*C₀) ≠ 0)]
    have hpos : 0 < C₀*q := mul_pos hC₀ (zero_lt_one.trans hq')
    nlinarith only [hbad, hidentity, hpos]
  obtain ⟨I, hUI, _, hIr⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ U) hU.le (by simpa using hrn.le)
  let e : Fin r ↪ Fin n := (I.equivFinOfCardEq hIr).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have hSub : (X*T).submatrix e id = B e * T := by
    ext i j
    rfl
  have hI : δ ≤ ∏ i ∈ I, size (X*T) i := by
    apply (div_le_iff₀ hF).mpr
    have h := leibniz_bound ((X*T).submatrix e id)
    have he : (∏ i, size ((X*T).submatrix e id) i) = ∏ i ∈ I, size (X*T) i := by
      change (∏ i : Fin r, size (X*T) (e i)) = _
      calc
        _ = ∏ i : Fin r, (fun j : I => size (X*T) j.1) ((I.equivFinOfCardEq hIr).symm i) := rfl
        _ = ∏ j : I, size (X*T) j.1 :=
          Equiv.prod_comp (I.equivFinOfCardEq hIr).symm (fun j : I => size (X*T) j.1)
        _ = _ := Finset.prod_coe_sort I _
    rw [hSub, Matrix.det_mul, hT, mul_one] at h
    rw [hSub] at he
    exact (hδ e).trans (by simpa only [he, F, mul_comm] using h)
  have hIq : q ≤ ∏ i ∈ Iᶜ, size (X*T) i := by
    obtain ⟨a, ha⟩ : (Iᶜ : Finset (Fin n)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_compl, hIr, Fintype.card_fin]
      omega
    have hle (i : Fin n) (hi : i ∈ Iᶜ) : q ≤ size (X*T) i := by
      by_contra! h
      exact (Finset.mem_compl.mp hi) (hUI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    calc
      q ≤ size (X*T) a := hle a ha
      _ = ∏ i ∈ ({a} : Finset (Fin n)), size (X*T) i := by simp
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr ha)
        (fun _ _ => Real.sqrt_nonneg _) (fun i hi _ => hq'.le.trans (hle i hi))
  have hL : δ * q ≤ L := by
    apply le_trans (mul_le_mul hI hIq (zero_le_one.trans hq'.le) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    rw [Finset.prod_mul_prod_compl]
    exact ht
  have hqL : q ≤ L / δ := (le_div_iff₀ hδpos).mpr (by simpa [mul_comm] using hL)
  have h : ‖T‖ ≤ max 1 (L/δ) * (2*C₀) :=
    (div_le_iff₀ (by positivity : 0 < 2*C₀)).mp (hqL.trans (le_max_right 1 (L/δ)))
  simpa only [mul_comm (2*C₀)] using h

end RadialCoercivity

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open RadialStationarity (objective covariance rowSquares covariance_off_diag covariance_diag)
open RadialCoercivity (size bounded_sublevel)
open RadialConversion (coordinates affineValues restrict_scale)

namespace Normalize

private theorem min_on_det_one {n r : ℕ} (hr : 0 < r) (hn : r < n)
    (X : Matrix (Fin n) (Fin r) ℝ)
    (hdet : ∀ e : Fin r ↪ Fin n, IsUnit (X.submatrix e id).det) :
    ∃ T : Matrix (Fin r) (Fin r) ℝ, T.det = 1 ∧ ∀ (B : Matrix (Fin r) (Fin r) ℝ), B.det = 1 →
      (∏ i, size (X*T) i) ≤ ∏ i, size (X*B) i := by
  let f (T : Matrix (Fin r) (Fin r) ℝ) := ∏ i, size (X*T) i
  let S := {T | T.det = 1 ∧ f T ≤ f 1}
  have hf : Continuous f := by unfold f size; fun_prop
  have hd : Continuous (fun A : Matrix (Fin r) (Fin r) ℝ => A.det) := by
    simp_rw [Matrix.det_apply']
    fun_prop
  have hClosed : IsClosed S := (isClosed_eq hd continuous_const).inter
    (isClosed_le hf continuous_const)
  obtain ⟨C,hC, hBound⟩ := bounded_sublevel hr hn X hdet (f 1)
  have hComp : IsCompact S := (isCompact_closedBall 0 C).of_isClosed_subset hClosed (by
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hBound T hT.1 hT.2)
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) ∈ S := ⟨Matrix.det_one, le_rfl⟩
  obtain ⟨T,hT,hmin⟩ := hComp.exists_isMinOn ⟨1,h1⟩ hf.continuousOn
  refine ⟨T,hT.1, fun B hB => ?_⟩
  change f T ≤ f B
  by_cases ht : f B ≤ f 1
  · exact hmin ⟨hB,ht⟩
  · exact hT.2.trans (le_of_not_ge ht)

private theorem row_pos {n d} (x : Fin n → Homogeneous.E d)
    (T : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hT : IsUnit T.det) (i : Fin n) :
    0 < rowSquares (coordinates x * T) i := by
  by_contra! h
  have hg : (coordinates x * T) i = 0 := by
    funext j
    have hb : ((coordinates x * T) i j) ^ 2 ≤ rowSquares (coordinates x * T) i :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    change (coordinates x * T) i j = 0
    nlinarith only [hb,h]
  have hzero := congrArg (fun v => v ᵥ* T⁻¹) hg
  change (coordinates x i ᵥ* T) ᵥ* T⁻¹ = _ at hzero
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hT, Matrix.vecMul_one, Matrix.zero_vecMul] at hzero
  have hbad := congrFun hzero 0
  simpa [coordinates] using hbad

private theorem log_comparison {m r : Type*} [Fintype m] [Fintype r]
    (V W : Matrix m r ℝ) (hv : ∀ i, 0 < rowSquares V i) (hw : ∀ i, 0 < rowSquares W i)
    (hprod : (∏ i, size V i) ≤ ∏ i, size W i) : objective V ≤ objective W := by
  have hlog (A : Matrix m r ℝ) (hA : ∀ i, 0 < rowSquares A i) :
      Real.log (∏ i, size A i) = objective A / 2 := by
    have hpos i : 0 < size A i := Real.sqrt_pos_of_pos (hA i)
    rw [Real.log_prod (fun i _ => (hpos i).ne')]
    unfold objective
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => Real.log_sqrt (hA i).le)
  have hp : 0 < ∏ i, size V i := Finset.prod_pos (fun i _ => Real.sqrt_pos_of_pos (hv i))
  have hL := Real.log_le_log hp hprod
  rw [hlog V hv, hlog W hw] at hL
  linarith only [hL]

theorem frame {n d : ℕ} (hn : d + 1 ≤ n) (x : Fin n → Homogeneous.E d)
    (hx : AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2)) :
    ∃ (U : Matrix (Fin n) (Fin (d + 1)) ℝ) (s : Fin n → ℝ),
      Uᵀ * U = 1 ∧ (∀ i, (∑ j, U i j ^ 2) ≤ (d + 1 : ℕ) / (n : ℝ)) ∧
      ∀ (S : Finset (Fin n)) (z : S → ℝ),
        (∃ a : Fin (d + 1) → ℝ, (fun i : S => s i.1 * z i) =
          (U.submatrix Subtype.val id) *ᵥ a) ↔ affineValues x S z := by
  classical
  have hminors (e : Fin (d+1) ↪ Fin n) : IsUnit ((coordinates x).submatrix e id).det :=
    isUnit_iff_ne_zero.mpr (Homogeneous.minor_ne_zero x hx e)
  rcases eq_or_lt_of_le hn with he | hlt
  · subst n
    have hX : IsUnit (coordinates x).det := hminors (Function.Embedding.refl _)
    let T := (coordinates x)⁻¹
    have hT : IsUnit T.det := Matrix.isUnit_det_of_left_inverse
      (Matrix.mul_nonsing_inv (coordinates x) hX)
    have hOne : Matrix.diagonal (fun _ : Fin (d+1) => (1:ℝ)) * coordinates x * T = 1 := by
      simpa [T] using Matrix.mul_nonsing_inv (coordinates x) hX
    refine ⟨1, fun _ => 1, by simp, ?_, ?_⟩
    · intro i
      have hNe : (d : ℝ) + 1 ≠ 0 := by positivity
      simp [Matrix.one_apply, ite_pow, hNe]
    · intro S z
      have h := restrict_scale x (fun _ => 1) (fun _ => one_ne_zero) T hT S z
      simpa only [hOne] using h
  obtain ⟨T, hT, hmin⟩ := min_on_det_one (by omega : 0 < d+1) hlt (coordinates x) hminors
  have hTU : IsUnit T.det := by simp [hT]
  let V := coordinates x * T
  have hVpos : ∀ i, 0 < rowSquares V i := row_pos x T hTU
  have hMin (B : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hB : B.det = 1) :
      objective V ≤ objective (V*B) := by
    have h := hmin (T*B) (by simp [Matrix.det_mul, hT, hB])
    have hpos : ∀ i, 0 < rowSquares (V*B) i := by
      have hU : IsUnit (T*B).det := by simp [Matrix.det_mul,hT,hB]
      simpa only [V, Matrix.mul_assoc] using row_pos x (T*B) hU
    apply log_comparison V (V*B) hVpos hpos
    simpa only [V, Matrix.mul_assoc] using h
  let r : ℝ := (d + 1 : ℕ)
  let N : ℝ := n
  have hr : 0 < r := by dsimp [r]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < n by omega)
  let ratio := r/N
  have hratio : 0 < ratio := div_pos hr hN
  have hTrace : (∑ j, covariance V j j) = N := by
    unfold covariance
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, ← pow_two]
    change (∑ i, rowSquares V i / rowSquares V i) = N
    simp [fun i => (hVpos i).ne', N]
  have hDiag (j : Fin (d+1)) : covariance V j j = N/r := by
    have h : r * covariance V j j = N := by
      simpa only [show ∀ k, covariance V k k = covariance V j j from
        fun _ => covariance_diag V hVpos hMin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, r] using hTrace
    exact (eq_div_iff hr.ne').mpr (by simpa only [mul_comm] using h)
  let s (i : Fin n) := Real.sqrt ratio / size V i
  have hsize (i : Fin n) : 0 < size V i := Real.sqrt_pos_of_pos (hVpos i)
  have hs i : s i ≠ 0 := (div_pos (Real.sqrt_pos_of_pos hratio) (hsize i)).ne'
  have hsSq (i : Fin n) : s i ^ 2 = ratio / rowSquares V i := by
    unfold s
    rw [div_pow, Real.sq_sqrt hratio.le]
    have hh : size V i ^ 2 = rowSquares V i := Real.sq_sqrt (hVpos i).le
    rw [hh]
  let U := Matrix.diagonal s * coordinates x * T
  have hU i j : U i j = s i * V i j := by
    simp [U, V, Matrix.mul_assoc, Matrix.diagonal_mul]
  refine ⟨U, s, ?_, ?_, fun S z => restrict_scale x s hs T hTU S z⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU]
    have hsum :
        (∑ a, (s a * V a i) * (s a * V a j)) = ratio * covariance V i j := by
      unfold covariance
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [show (s a * V a i) * (s a * V a j) = s a ^ 2 * (V a i * V a j) by ring, hsSq]
      ring
    rw [hsum]
    by_cases he : i = j
    · subst j
      rw [hDiag, Matrix.one_apply, if_pos rfl]
      dsimp [ratio]
      field_simp
    · rw [covariance_off_diag V hVpos hMin he, mul_zero, Matrix.one_apply, if_neg he]
  · intro i
    have hsum : (∑ j, U i j ^ 2) = s i ^ 2 * rowSquares V i := by
      simp only [hU, mul_pow, rowSquares, Finset.mul_sum]
    rw [hsum, hsSq, div_mul_cancel₀ _ (hVpos i).ne']

end Normalize

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro n d hn x hx
  exact Normalize.frame hn x hx
