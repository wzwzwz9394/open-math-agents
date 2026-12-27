import FormalConjectures.GreensOpenProblems.«100»
import Mathlib

/-!
# Green 100 (ii)

下文使用 SauersML 的灯群构造和矩阵估计，原始 Lean 代码见
https://github.com/SauersML/group-approximation/tree/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/GroupApproximation/TwoTapes
（Apache-2.0）。各节沿用源模块名。此处合并了所需模块，去掉算子范数部分，
调整结构体的外延性证明和实例，并直接证明 Green100 的有限集版本。

* `exists_lampData` 构造带有非平凡中心对合 `c` 的群。
* `no_minus_model` 排除在任意精确的近似乘法模型中把 `c` 送到接近负单位阵的位置。
* `center_hs` 对负谱部分作压缩，用上述排除结论控制 `c` 和单位元像的平方距离。
* `OMA.solution` 把这一估计用于包含所需二元乘积的有限集。
-/

/- ## Frob -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {k h l ι : Type*} [Fintype k] [Fintype h] [Fintype l] [Fintype ι]

def fsq (M : Matrix k h ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

def ip (A B : Matrix k h ℂ) : ℝ := (trace (Aᴴ * B)).re

theorem ip_eq_sum (A B : Matrix k h ℂ) : ip A B = ∑ i, ∑ j, (star (A i j) * B i j).re := by
  rw [Finset.sum_comm]
  simp only [ip, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]

theorem fsq_eq_ip (A : Matrix k h ℂ) : fsq A = ip A A := by
  rw [ip_eq_sum, fsq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem fsq_nonneg (A : Matrix k h ℂ) : 0 ≤ fsq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem fsq_zero : fsq (0 : Matrix k h ℂ) = 0 := by simp [fsq]

theorem fsq_conjTranspose (A : Matrix k h ℂ) : fsq Aᴴ = fsq A := by
  rw [fsq, fsq, Finset.sum_comm]
  simp only [conjTranspose_apply, norm_star]

theorem ip_comm (A B : Matrix k h ℂ) : ip A B = ip B A := by
  rw [ip_eq_sum, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

theorem ip_add_left (A B C : Matrix k h ℂ) : ip (A + B) C = ip A C + ip B C := by
  simp [ip, conjTranspose_add, Matrix.add_mul, trace_add]

theorem ip_add_right (A B C : Matrix k h ℂ) : ip A (B + C) = ip A B + ip A C := by
  simp [ip, Matrix.mul_add, trace_add]

theorem ip_sub_left (A B C : Matrix k h ℂ) : ip (A - B) C = ip A C - ip B C := by
  simp [ip, conjTranspose_sub, Matrix.sub_mul, trace_sub]

theorem ip_smul_right (c : ℝ) (A B : Matrix k h ℂ) : ip A ((c : ℂ) • B) = c * ip A B := by
  simp [ip, trace_smul]

theorem ip_sum_right (A : Matrix k h ℂ) (B : ι → Matrix k h ℂ) :
    ip A (∑ i, B i) = ∑ i, ip A (B i) := by
  simp only [ip, Matrix.mul_sum, trace_sum, Complex.re_sum]

theorem ip_mul_left (L : Matrix k l ℂ) (A : Matrix l h ℂ) (B : Matrix k h ℂ) :
    ip (L * A) B = ip A (Lᴴ * B) := by
  rw [ip, ip, conjTranspose_mul, Matrix.mul_assoc]

theorem fsq_add (A B : Matrix k h ℂ) : fsq (A + B) = fsq A + 2 * ip A B + fsq B := by
  rw [fsq_eq_ip, ip_add_left, ip_add_right, ip_add_right, ip_comm B A, ← fsq_eq_ip, ← fsq_eq_ip]
  ring

theorem fsq_neg (A : Matrix k h ℂ) : fsq (-A) = fsq A := by simp [fsq]

theorem fsq_smul (c : ℂ) (A : Matrix k h ℂ) : fsq (c • A) = ‖c‖ ^ 2 * fsq A := by
  simp only [fsq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem fsq_sub (A B : Matrix k h ℂ) : fsq (A - B) = fsq A - 2 * ip A B + fsq B := by
  have h1 := fsq_add (A - B) B
  rw [sub_add_cancel, ip_sub_left, ← fsq_eq_ip] at h1
  linarith

theorem fsq_sub_comm (A B : Matrix k h ℂ) : fsq (A - B) = fsq (B - A) := by
  rw [← fsq_neg, neg_sub]

theorem two_ip_le (A B : Matrix k h ℂ) : 2 * ip A B ≤ fsq A + fsq B := by
  have h1 := fsq_nonneg (A - B)
  rw [fsq_sub] at h1
  linarith

theorem fsq_add_le (A B : Matrix k h ℂ) : fsq (A + B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [fsq_add]
  linarith [two_ip_le A B]

theorem fsq_sub_le (A B : Matrix k h ℂ) : fsq (A - B) ≤ 2 * fsq A + 2 * fsq B := by
  rw [sub_eq_add_neg, ← fsq_neg B]
  exact fsq_add_le A (-B)

theorem ip_le (A B : Matrix k h ℂ) : ip A B ≤ √(fsq A) * √(fsq B) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : k × h => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simp only [Fintype.sum_prod_type] at h1
  refine le_trans ?_ h1
  rw [ip_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_star]

theorem fsq_mul_le (A : Matrix k l ℂ) (B : Matrix l h ℂ) : fsq (A * B) ≤ fsq A * fsq B := by
  have key : ∀ i j, ‖(A * B) i j‖ ^ 2 ≤ (∑ c, ‖A i c‖ ^ 2) * ∑ c, ‖B c j‖ ^ 2 := fun i j => by
    rw [Matrix.mul_apply]
    calc ‖∑ c, A i c * B c j‖ ^ 2 ≤ (∑ c, ‖A i c‖ * ‖B c j‖) ^ 2 := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun c _ => norm_mul _ _)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc fsq (A * B) ≤ ∑ i, ∑ j, (∑ c, ‖A i c‖ ^ 2) * ∑ c, ‖B c j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = fsq A * fsq B := by
        rw [fsq, fsq, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.sum_mul_sum]

theorem sum_fsq_mul_left [DecidableEq l] (L : ι → Matrix k l ℂ)
    (hL : ∑ i, (L i)ᴴ * L i = 1) (M : Matrix l h ℂ) : ∑ i, fsq (L i * M) = fsq M := by
  have h1 : ∀ i, fsq (L i * M) = ip M ((L i)ᴴ * L i * M) := fun i => by
    rw [fsq_eq_ip, ip_mul_left, Matrix.mul_assoc]
  simp only [h1]
  rw [← ip_sum_right, ← Matrix.sum_mul, hL, Matrix.one_mul, fsq_eq_ip]

theorem sum_fsq_mul_right [DecidableEq l] (L : ι → Matrix l k ℂ)
    (hL : ∑ i, L i * (L i)ᴴ = 1) (M : Matrix h l ℂ) : ∑ i, fsq (M * L i) = fsq M := by
  have h1 := sum_fsq_mul_left (fun i => (L i)ᴴ) (by simpa using hL) Mᴴ
  simpa only [← conjTranspose_mul, fsq_conjTranspose] using h1

theorem fsq_iso_mul [DecidableEq l] {L : Matrix k l ℂ} (hL : Lᴴ * L = 1) (M : Matrix l h ℂ) :
    fsq (L * M) = fsq M := by
  rw [fsq_eq_ip, ip_mul_left, ← Matrix.mul_assoc, hL, Matrix.one_mul, fsq_eq_ip]

theorem fsq_mul_coiso [DecidableEq l] {L : Matrix l k ℂ} (hL : L * Lᴴ = 1) (M : Matrix h l ℂ) :
    fsq (M * L) = fsq M := by
  rw [← fsq_conjTranspose, conjTranspose_mul, fsq_iso_mul (by simpa using hL), fsq_conjTranspose]

theorem trace_sq_le {d : Type*} [Fintype d] [DecidableEq d] (x : Matrix d d ℂ) :
    (trace x).re ^ 2 ≤ Fintype.card d * fsq x := by
  have h1 : (trace x).re = ∑ i, (x i i).re := by
    simp only [trace, diag_apply, Complex.re_sum]
  rw [h1]
  calc (∑ i, (x i i).re) ^ 2 ≤ Fintype.card d * ∑ i, (x i i).re ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (x i i).re)
    _ ≤ Fintype.card d * fsq x := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        calc (x i i).re ^ 2 ≤ ‖x i i‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [mul_self_nonneg (x i i).im]
          _ ≤ ∑ j, ‖x i j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j => ‖x i j‖ ^ 2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ i)
end
end GroupApproximation.TwoTapes
end

/- ## Lamps.Round -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix
open scoped ComplexOrder
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem unit_left (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.1 U.2

theorem unit_right (U : unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 U.2

theorem exists_diag {K : Matrix n n ℂ} (hK : K.IsHermitian) : ∃ (W : unitaryGroup n ℂ) (κ : n → ℝ),
    K * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal fun i => (κ i : ℂ) := by
  obtain ⟨W, hW⟩ : ∃ W : unitaryGroup n ℂ, W = hK.eigenvectorUnitary := ⟨_, rfl⟩
  have h1 : K = (W : Matrix n n ℂ) * (diagonal fun i => (hK.eigenvalues i : ℂ)) * (W : Matrix n n ℂ)ᴴ := by
    rw [hW]; exact hK.spectral_theorem
  refine ⟨W, hK.eigenvalues, ?_⟩
  calc K * (W : Matrix n n ℂ)
      = (W : Matrix n n ℂ) * (diagonal fun i => (hK.eigenvalues i : ℂ)) * (W : Matrix n n ℂ)ᴴ
          * (W : Matrix n n ℂ) := congrArg (· * (W : Matrix n n ℂ)) h1
    _ = _ := by rw [Matrix.mul_assoc, unit_left, Matrix.mul_one]

theorem fsq_diag_mul_le {h : Type*} [Fintype h] {a b : n → ℂ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖) (M : Matrix n h ℂ) :
    fsq (diagonal a * M) ≤ fsq (diagonal b * M) := by
  unfold fsq
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, norm_mul, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hab i) (norm_nonneg _)) 2

theorem round_det_mul (x : Matrix n n ℂ) (hx : x.det ≠ 0) : ∃ w : unitaryGroup n ℂ,
    ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ), fsq (((w : Matrix n n ℂ) - x) * Y) ≤ fsq ((xᴴ * x - 1) * Y) := by
  obtain ⟨W, μ, hW⟩ := exists_diag (isHermitian_conjTranspose_mul_self x)
  obtain ⟨y, hy⟩ : ∃ y : Matrix n n ℂ, y = x * (W : Matrix n n ℂ) := ⟨_, rfl⟩
  have hyy : yᴴ * y = diagonal fun i => (μ i : ℂ) := by
    rw [hy, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, hW, ← Matrix.mul_assoc, unit_left,
      Matrix.one_mul]
  have hydet : y.det ≠ 0 := by
    have h1 := congrArg det (unit_left W)
    rw [det_mul, det_one] at h1
    rw [hy, det_mul]
    exact mul_ne_zero hx (right_ne_zero_of_mul_eq_one h1)
  have hμ : ∀ i, 0 < μ i := by
    intro i
    have h1 := posSemidef_conjTranspose_mul_self y
    rw [hyy] at h1
    have h2 : (0 : ℝ) ≤ μ i := by exact_mod_cast posSemidef_diagonal_iff.1 h1 i
    have h3 : ∏ i, (μ i : ℂ) ≠ 0 := by
      rw [← det_diagonal, ← hyy, det_mul, det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.2 hydet) hydet
    have h4 : (μ i : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.1 h3 i (Finset.mem_univ i)
    exact lt_of_le_of_ne h2 fun h5 => h4 (by rw [← h5]; exact Complex.ofReal_zero)
  have hs : ∀ i, √(μ i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hμ i)).ne'
  obtain ⟨v, hv⟩ : ∃ v : Matrix n n ℂ, v = y * diagonal fun i => (((√(μ i))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hvv : vᴴ * v = 1 := by
    rw [hv, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc yᴴ, hyy, diagonal_conjTranspose,
      diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    have h1 : (√(μ i))⁻¹ * (μ i * (√(μ i))⁻¹) = 1 := by
      have h2 := Real.mul_self_sqrt (hμ i).le
      calc (√(μ i))⁻¹ * (μ i * (√(μ i))⁻¹) = (√(μ i))⁻¹ * (√(μ i) * √(μ i) * (√(μ i))⁻¹) := by rw [h2]
        _ = 1 := by have := hs i; field_simp
    show star (((√(μ i))⁻¹ : ℝ) : ℂ) * ((μ i : ℂ) * (((√(μ i))⁻¹ : ℝ) : ℂ)) = 1
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast h1
  have hyv : y = v * diagonal fun i => ((√(μ i) : ℝ) : ℂ) := by
    rw [hv, Matrix.mul_assoc, diagonal_mul_diagonal]
    have h1 : (fun i => (((√(μ i))⁻¹ : ℝ) : ℂ) * ((√(μ i) : ℝ) : ℂ)) = fun _ => 1 := by
      ext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hs i), Complex.ofReal_one]
    rw [h1, diagonal_one, Matrix.mul_one]
  refine ⟨⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹, ?_⟩
  have h1 : (((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) - x)
      * (W : Matrix n n ℂ) = v * diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ) := by
    have h2 : ((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ)
        = v * (W : Matrix n n ℂ)ᴴ := rfl
    have h3 : (diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ))
        = (1 : Matrix n n ℂ) - diagonal fun i => ((√(μ i) : ℝ) : ℂ) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext i
      show ((1 - √(μ i) : ℝ) : ℂ) = 1 - ((√(μ i) : ℝ) : ℂ)
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [h2, Matrix.sub_mul, Matrix.mul_assoc, unit_left, Matrix.mul_one, ← hy, h3, Matrix.mul_sub, Matrix.mul_one,
      ← hyv]
  have h4 : (W : Matrix n n ℂ)ᴴ * (xᴴ * x - 1) * (W : Matrix n n ℂ) = diagonal fun i => ((μ i - 1 : ℝ) : ℂ) := by
    have h3 : (diagonal fun i => ((μ i - 1 : ℝ) : ℂ))
        = (diagonal fun i => (μ i : ℂ)) - (1 : Matrix n n ℂ) := by
      rw [← diagonal_one, diagonal_sub]
      congr 1; ext i
      show ((μ i - 1 : ℝ) : ℂ) = (μ i : ℂ) - 1
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [Matrix.mul_assoc, Matrix.sub_mul, hW, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, unit_left,
      Matrix.one_mul, h3]
  have h5 : ∀ i, ‖((1 - √(μ i) : ℝ) : ℂ)‖ ≤ ‖((μ i - 1 : ℝ) : ℂ)‖ := fun i => by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h6 : 0 ≤ √(μ i) := Real.sqrt_nonneg _
    have h7 : μ i - 1 = (√(μ i) - 1) * (√(μ i) + 1) := by
      have := Real.mul_self_sqrt (hμ i).le
      linarith
    rw [h7, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ √(μ i) + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  intro h _ Y
  have hY : Y = (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * Y) := by
    rw [← Matrix.mul_assoc, unit_right, Matrix.one_mul]
  have h6 : (((⟨v, mem_unitaryGroup_iff'.2 hvv⟩ * W⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ) - x) * Y
      = v * ((diagonal fun i => ((1 - √(μ i) : ℝ) : ℂ)) * ((W : Matrix n n ℂ)ᴴ * Y)) := by
    rw [← Matrix.mul_assoc v, ← h1, Matrix.mul_assoc _ (W : Matrix n n ℂ), ← hY]
  have h7 : (W : Matrix n n ℂ)ᴴ * ((xᴴ * x - 1) * Y)
      = (diagonal fun i => ((μ i - 1 : ℝ) : ℂ)) * ((W : Matrix n n ℂ)ᴴ * Y) := by
    rw [← h4, Matrix.mul_assoc _ (W : Matrix n n ℂ), ← hY, Matrix.mul_assoc]
  rw [h6, fsq_iso_mul hvv, ← fsq_iso_mul (L := (W : Matrix n n ℂ)ᴴ)
    (by rw [conjTranspose_conjTranspose]; exact unit_right W) ((xᴴ * x - 1) * Y), h7]
  exact fsq_diag_mul_le h5 _

theorem round_det (x : Matrix n n ℂ) (hx : x.det ≠ 0) :
    ∃ w : unitaryGroup n ℂ, fsq ((w : Matrix n n ℂ) - x) ≤ fsq (xᴴ * x - 1) := by
  obtain ⟨w, hw⟩ := round_det_mul x hx
  have h := hw (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.mul_one] at h
  exact ⟨w, h⟩
omit [DecidableEq n] in
theorem continuous_fsq : Continuous fun M : Matrix n n ℂ => fsq M := by
  unfold fsq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).norm).pow 2

theorem exists_round (x : Matrix n n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : unitaryGroup n ℂ, fsq ((w : Matrix n n ℂ) - x) ≤ 2 * fsq (xᴴ * x - 1) + δ := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Matrix n n ℂ, X = fun t : ℝ => x + (t : ℂ) • (1 : Matrix n n ℂ) := ⟨_, rfl⟩
  have hXc : Continuous X := by
    rw [hX]; exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t : ℝ => 2 * fsq ((X t)ᴴ * X t - 1) + 2 * fsq ((t : ℂ) • (1 : Matrix n n ℂ)) :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    exact (continuous_const.mul (continuous_fsq.comp ((hXc.matrix_conjTranspose.matrix_mul hXc).sub
      continuous_const))).add (continuous_const.mul (continuous_fsq.comp
        (Complex.continuous_ofReal.smul continuous_const)))
  have hf0 : f 0 < 2 * fsq (xᴴ * x - 1) + δ := by
    have h1 : f 0 = 2 * fsq (xᴴ * x - 1) := by simp [hf, hX]
    rw [h1]; linarith
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hfc.tendsto 0).eventually (gt_mem_nhds hf0))
  have hfin : {t : ℝ | (X t).det = 0}.Finite := by
    have h1 : ((-x).charpoly.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    refine (h1.preimage Complex.ofReal_injective.injOn).subset fun t ht => ?_
    have h2 : (-x).charpoly.eval (t : ℂ) = 0 := by
      rw [eval_charpoly, sub_neg_eq_add, scalar_apply, ← smul_one_eq_diagonal, add_comm]
      rw [Set.mem_ofPred_eq, hX] at ht
      exact ht
    show (t : ℂ) ∈ ((-x).charpoly.roots.toFinset : Set ℂ)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic (-x)).ne_zero]
    exact h2
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((Set.Ioo_infinite hη).sdiff hfin).nonempty
  obtain ⟨w, hw⟩ := round_det (X t) ht3
  refine ⟨w, ?_⟩
  have h1 : f t < 2 * fsq (xᴴ * x - 1) + δ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1]; exact ht2)
  have h2 : (w : Matrix n n ℂ) - x = ((w : Matrix n n ℂ) - X t) + (t : ℂ) • (1 : Matrix n n ℂ) := by
    rw [hX]
    show (w : Matrix n n ℂ) - x = (w : Matrix n n ℂ) - (x + (t : ℂ) • 1) + (t : ℂ) • 1
    rw [← sub_sub, sub_add_cancel]
  rw [h2]
  refine (fsq_add_le _ _).trans ?_
  rw [hf] at h1
  dsimp only at h1
  linarith
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Reflection -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix
open scoped ComplexOrder
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem fsq_unit_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ) * M) = fsq M := fsq_iso_mul (unit_left U) M

theorem fsq_star_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ)ᴴ * M) = fsq M :=
  fsq_iso_mul (by rw [conjTranspose_conjTranspose]; exact unit_right U) M

theorem fsq_double {k h : Type*} [Fintype k] [Fintype h] (M : Matrix k h ℂ) : fsq (M + M) = 4 * fsq M := by
  rw [fsq_add, ← fsq_eq_ip]; ring

theorem fsq_mul_iso_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ} (hY : Yᴴ * Y = 1)
    (E : Matrix k n ℂ) : fsq (E * Y) ≤ fsq E := by
  have h1 : ip E (E * Y * Yᴴ) = fsq (E * Y) := by
    have h2 : (Eᴴ * (E * Y * Yᴴ)).trace = ((E * Y)ᴴ * (E * Y)).trace := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [fsq_eq_ip, ip, ip, h2]
  have h2 : fsq (E * Y * Yᴴ) = fsq (E * Y) := fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact hY) _
  have h3 := fsq_nonneg (E - E * Y * Yᴴ)
  rw [fsq_sub, h1, h2] at h3
  linarith

theorem fsq_iso_star_mul_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) (E : Matrix n k ℂ) : fsq (Yᴴ * E) ≤ fsq E := by
  rw [← fsq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, ← fsq_conjTranspose E]
  exact fsq_mul_iso_le hY Eᴴ

theorem fsq_sub_star_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq (((U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ) * M)
      = fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * M) := by
  rw [← fsq_unit_mul U (((U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ) * M), ← Matrix.mul_assoc, Matrix.mul_sub,
    unit_right]

theorem exists_reflection (U : unitaryGroup n ℂ) : ∃ (k : ℕ) (J : Matrix n (Fin k) ℂ), Jᴴ * J = 1 ∧
    ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ), fsq ((1 - J * Jᴴ - J * Jᴴ - (U : Matrix n n ℂ)) * Y)
      ≤ fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * Y) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Matrix n n ℂ, K = (U : Matrix n n ℂ) + (U : Matrix n n ℂ)ᴴ := ⟨_, rfl⟩
  have hKh : K.IsHermitian := by
    rw [hK, IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  obtain ⟨W, κ, hW⟩ := exists_diag hKh
  let e := Fintype.equivFin {i : n // κ i ≤ 0}
  let g : Fin (Fintype.card {i : n // κ i ≤ 0}) → n := fun a => (e.symm a).1
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  obtain ⟨J, hJ⟩ : ∃ J : Matrix n (Fin (Fintype.card {i : n // κ i ≤ 0})) ℂ,
      J = (W : Matrix n n ℂ).submatrix id g := ⟨_, rfl⟩
  have hJJ : Jᴴ * J = 1 := by
    have h1 : Jᴴ * J = ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)).submatrix g g := by
      rw [hJ]; ext a b; rfl
    rw [h1, unit_left, submatrix_one g hg]
  let q : n → ℂ := fun i => if κ i ≤ 0 then 1 else 0
  let s : n → ℝ := fun i => if κ i ≤ 0 then -1 else 1
  have hP : J * Jᴴ = (W : Matrix n n ℂ) * diagonal q * (W : Matrix n n ℂ)ᴴ := by
    ext i j
    have h1 : (J * Jᴴ) i j = ∑ t : {i : n // κ i ≤ 0}, (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1) := by
      rw [hJ, Matrix.mul_apply]
      exact e.symm.sum_comp fun t : {i : n // κ i ≤ 0} => (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1)
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => κ l ≤ 0), (W : Matrix n n ℂ) i l * star ((W : Matrix n n ℂ) j l)
        = ∑ t : {i : n // κ i ≤ 0}, (W : Matrix n n ℂ) i t.1 * star ((W : Matrix n n ℂ) j t.1) :=
      Finset.sum_subtype _ (fun l => by simp) fun l => (W : Matrix n n ℂ) i l * star ((W : Matrix n n ℂ) j l)
    rw [h1, ← h2, Finset.sum_filter, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    by_cases hl : κ l ≤ 0
    · simp [q, hl]
    · simp [q, hl]
  obtain ⟨V, hV⟩ : ∃ V : Matrix n n ℂ, V = 1 - J * Jᴴ - J * Jᴴ := ⟨_, rfl⟩
  have hVW : V * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal fun i => (s i : ℂ) := by
    have h1 : (diagonal fun i => (s i : ℂ)) = (1 : Matrix n n ℂ) - diagonal q - diagonal q := by
      rw [← diagonal_one, diagonal_sub, diagonal_sub]
      congr 1; ext i
      show ((s i : ℝ) : ℂ) = 1 - q i - q i
      by_cases hi : κ i ≤ 0
      · simp only [s, q, if_pos hi]; push_cast; ring
      · simp only [s, q, if_neg hi]; push_cast; ring
    have h2 : J * Jᴴ * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * diagonal q := by
      rw [hP, Matrix.mul_assoc, unit_left, Matrix.mul_one]
    rw [hV, h1, Matrix.sub_mul, Matrix.sub_mul, h2, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]
  refine ⟨_, J, hJJ, fun {h} _ Y => ?_⟩
  rw [← hV]
  obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ, D = (U : Matrix n n ℂ) - (U : Matrix n n ℂ)ᴴ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = fsq (((U : Matrix n n ℂ) * (U : Matrix n n ℂ) - 1) * Y) := ⟨_, rfl⟩
  have hDY : fsq (D * Y) = z := by rw [hD, hz, fsq_sub_star_mul]
  have hfirst : 4 * fsq ((V + V - K) * Y) ≤ 4 * z := by
    have h1 : (V + V - K + (V + V - K)) * (W : Matrix n n ℂ)
        = (W : Matrix n n ℂ) * diagonal fun i => ((2 * (2 * s i - κ i) : ℝ) : ℂ) := by
      have h2 : (diagonal fun i => ((2 * (2 * s i - κ i) : ℝ) : ℂ))
          = (diagonal fun i => (s i : ℂ)) + (diagonal fun i => (s i : ℂ)) - (diagonal fun i => (κ i : ℂ))
            + ((diagonal fun i => (s i : ℂ)) + (diagonal fun i => (s i : ℂ)) - (diagonal fun i => (κ i : ℂ))) := by
        rw [diagonal_add, diagonal_sub, diagonal_add]
        congr 1; ext i
        show ((2 * (2 * s i - κ i) : ℝ) : ℂ)
          = (s i : ℂ) + (s i : ℂ) - (κ i : ℂ) + ((s i : ℂ) + (s i : ℂ) - (κ i : ℂ))
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [h2, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul, hVW, hW]
      simp only [Matrix.mul_add, Matrix.mul_sub]
    have h3 : (1 + 1 + 1 + 1 - K * K) * (W : Matrix n n ℂ)
        = (W : Matrix n n ℂ) * diagonal fun i => ((4 - κ i * κ i : ℝ) : ℂ) := by
      have h2 : (diagonal fun i => ((4 - κ i * κ i : ℝ) : ℂ))
          = (1 : Matrix n n ℂ) + 1 + 1 + 1 - (diagonal fun i => (κ i : ℂ)) * (diagonal fun i => (κ i : ℂ)) := by
        rw [← diagonal_one, diagonal_add, diagonal_add, diagonal_add, diagonal_mul_diagonal, diagonal_sub]
        congr 1; ext i
        show ((4 - κ i * κ i : ℝ) : ℂ) = 1 + 1 + 1 + 1 - (κ i : ℂ) * (κ i : ℂ)
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      have h4 : K * K * (W : Matrix n n ℂ)
          = (W : Matrix n n ℂ) * ((diagonal fun i => (κ i : ℂ)) * (diagonal fun i => (κ i : ℂ))) := by
        rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc, hW, Matrix.mul_assoc]
      rw [h2, Matrix.sub_mul, h4]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    have hY : Y = (W : Matrix n n ℂ) * ((W : Matrix n n ℂ)ᴴ * Y) := by
      rw [← Matrix.mul_assoc, unit_right, Matrix.one_mul]
    have h5 : fsq ((V + V - K + (V + V - K)) * Y) ≤ fsq ((1 + 1 + 1 + 1 - K * K) * Y) := by
      rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc (1 + 1 + 1 + 1 - K * K), h1, h3, Matrix.mul_assoc,
        Matrix.mul_assoc, fsq_unit_mul, fsq_unit_mul]
      refine fsq_diag_mul_le (fun i => ?_) _
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hi : κ i ≤ 0
      · have h6 : s i = -1 := if_pos hi
        rw [h6, show (4 - κ i * κ i : ℝ) = (2 - κ i) * (2 + κ i) by ring,
          show (2 * (2 * (-1) - κ i) : ℝ) = (-2) * (2 + κ i) by ring, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_neg, abs_two, abs_of_nonneg (by linarith)]; linarith
      · have h6 : s i = 1 := if_neg hi
        have h7 : 0 < κ i := not_le.1 hi
        rw [h6, show (4 - κ i * κ i : ℝ) = (2 + κ i) * (2 - κ i) by ring,
          show (2 * (2 * 1 - κ i) : ℝ) = 2 * (2 - κ i) by ring, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_two, abs_of_nonneg (by linarith)]; linarith
    have h8 : (1 + 1 + 1 + 1 - K * K) * Y = -(D * (D * Y)) := by
      have h9 : (1 + 1 + 1 + 1 - K * K : Matrix n n ℂ) = -(D * D) := by
        rw [hK, hD]
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, unit_left, unit_right]
        abel
      rw [h9, Matrix.neg_mul, Matrix.mul_assoc]
    have h10 : fsq (D * (D * Y)) ≤ 4 * fsq (D * Y) := by
      conv_lhs => rw [hD, Matrix.sub_mul]
      refine (fsq_sub_le _ _).trans_eq ?_
      rw [fsq_unit_mul, fsq_star_mul, hD]; ring
    rw [Matrix.add_mul, fsq_double, h8, fsq_neg] at h5
    rw [hDY] at h10
    exact h5.trans h10
  have h1 : (V - (U : Matrix n n ℂ)) * Y + (V - (U : Matrix n n ℂ)) * Y = (V + V - K) * Y - D * Y := by
    rw [hK, hD]; simp only [Matrix.sub_mul, Matrix.add_mul]; abel
  have h2 := fsq_sub_le ((V + V - K) * Y) (D * Y)
  rw [← h1, fsq_double, hDY] at h2
  rw [← hz]
  linarith
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Corner -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix
open scoped ComplexOrder
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

def Small (k : ℕ) (r : ℝ) (E : Matrix n n ℂ) : Prop :=
  ∀ Y : Matrix n (Fin k) ℂ, Yᴴ * Y = 1 → fsq (E * Y) ≤ r * k

theorem small_of_fsq {k : ℕ} {r : ℝ} {E : Matrix n n ℂ} (h : fsq E ≤ r * k) : Small k r E :=
  fun _ hY => (fsq_mul_iso_le hY E).trans h
variable {G : Type} [Group G]

def err (φ : G → unitaryGroup n ℂ) (a b : G) : Matrix n n ℂ :=
  (φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)

theorem unit_mul_iso (U : unitaryGroup n ℂ) {m : Type*} [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) : ((U : Matrix n n ℂ) * Y)ᴴ * ((U : Matrix n n ℂ) * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, hY]

theorem fsq_one_sub_mul (φ : G → unitaryGroup n ℂ) {h : Type*} [Fintype h] (Y : Matrix n h ℂ) :
    fsq (((φ 1 : Matrix n n ℂ) - 1) * Y) = fsq (err φ 1 1 * Y) := by
  have h1 : err φ 1 1 = -((φ 1 : Matrix n n ℂ) * ((φ 1 : Matrix n n ℂ) - 1)) := by
    rw [err, mul_one, Matrix.mul_sub, Matrix.mul_one, neg_sub]
  rw [h1, Matrix.neg_mul, fsq_neg, Matrix.mul_assoc, fsq_unit_mul]

theorem fsq_sq_sub_mul (φ : G → unitaryGroup n ℂ) {c : G} (hc : c * c = 1) {h : Type*} [Fintype h]
    (Y : Matrix n h ℂ) : fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)
      ≤ 2 * fsq (err φ 1 1 * Y) + 2 * fsq (err φ c c * Y) := by
  have h1 : ((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y
      = ((φ 1 : Matrix n n ℂ) - 1) * Y - err φ c c * Y := by
    rw [← Matrix.sub_mul, err, hc]; congr 1; abel
  rw [h1, ← fsq_one_sub_mul]
  exact fsq_sub_le _ _

structure Cut (φ : G → unitaryGroup n ℂ) (c : G) {k : ℕ} (J : Matrix n (Fin k) ℂ) : Prop where
  iso : Jᴴ * J = 1
  near : ∀ {h : Type} [Fintype h] (Y : Matrix n h ℂ),
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y)
      ≤ fsq (((φ c : Matrix n n ℂ) * (φ c : Matrix n n ℂ) - 1) * Y)

theorem exists_cut (φ : G → unitaryGroup n ℂ) (c : G) : ∃ (k : ℕ) (J : Matrix n (Fin k) ℂ), Cut φ c J := by
  obtain ⟨k, J, h1, h2⟩ := exists_reflection (φ c)
  exact ⟨k, J, h1, h2⟩
namespace Cut
variable {φ : G → unitaryGroup n ℂ} {c : G} {k : ℕ} {J : Matrix n (Fin k) ℂ} {r : ℝ}

def comp (_ : Cut φ c J) (g : G) : Matrix (Fin k) (Fin k) ℂ := Jᴴ * ((φ g : Matrix n n ℂ) * J)

def leak (_ : Cut φ c J) (g : G) : Matrix n (Fin k) ℂ :=
  (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))

theorem near_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1)) (h2 : Small k r (err φ c c))
    {Y : Matrix n (Fin k) ℂ} (hY : Yᴴ * Y = 1) :
    fsq ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * Y) ≤ 4 * (r * k) := by
  have h3 := (C.near Y).trans (fsq_sq_sub_mul φ hc Y)
  linarith [h1 Y hY, h2 Y hY]

theorem reflect (C : Cut φ c J) : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J
    = -J - (φ c : Matrix n n ℂ) * J := by
  have h1 : J * Jᴴ * J = J := by rw [Matrix.mul_assoc, C.iso, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, h1, Matrix.one_mul]; abel

theorem leak_double (C : Cut φ c J) {g : G} (hg : c * g = g * c) :
    C.leak g + C.leak g = (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
        - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)
          + (err φ g c - err φ c g) * J := by
  have e1 : (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      = (φ g : Matrix n n ℂ) * J - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J)) - J * (Jᴴ * ((φ g : Matrix n n ℂ) * J))
        - (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J) := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have e2 : (err φ g c - err φ c g) * J = (φ c : Matrix n n ℂ) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((φ c : Matrix n n ℂ) * J) := by
    rw [err, err, hg]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e1, e2, C.reflect, leak, Matrix.mul_sub, Matrix.mul_neg]
  abel

theorem leak_le (C : Cut φ c J) (hc : c * c = 1) {g : G} (hg : c * g = g * c) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) (h3 : Small k r (err φ c g)) (h4 : Small k r (err φ g c)) :
    fsq (C.leak g) ≤ 10 * (r * k) := by
  have e3 := C.leak_double hg
  have b1 := C.near_le hc h1 h2 (unit_mul_iso (φ g) C.iso)
  have b2 := C.near_le hc h1 h2 C.iso
  have b3 : fsq ((err φ g c - err φ c g) * J) ≤ 4 * (r * k) := by
    rw [Matrix.sub_mul]
    linarith [fsq_sub_le (err φ g c * J) (err φ c g * J), h4 J C.iso, h3 J C.iso]
  have b4 := fsq_add_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J)
      - (φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) ((err φ g c - err φ c g) * J)
  have b5 := fsq_sub_le ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * ((φ g : Matrix n n ℂ) * J))
    ((φ g : Matrix n n ℂ) * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J))
  rw [fsq_unit_mul] at b5
  rw [← e3, fsq_double] at b4
  linarith

theorem gram_eq (C : Cut φ c J) (g : G) :
    (C.comp g)ᴴ * C.comp g - 1 = -(Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * C.leak g)) := by
  have h2 : Jᴴ * ((φ g : Matrix n n ℂ)ᴴ * ((φ g : Matrix n n ℂ) * J)) = 1 := by
    rw [← Matrix.mul_assoc (φ g : Matrix n n ℂ)ᴴ, unit_left, Matrix.one_mul, C.iso]
  rw [leak, Matrix.mul_sub, Matrix.mul_sub, h2, neg_sub, comp, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem gram_le (C : Cut φ c J) (g : G) : fsq ((C.comp g)ᴴ * C.comp g - 1) ≤ fsq (C.leak g) := by
  rw [C.gram_eq g, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans_eq (fsq_star_mul _ _)

theorem comp_mul_eq (C : Cut φ c J) (g h : G) : C.comp (g * h) - C.comp g * C.comp h
    = Jᴴ * (err φ g h * J) + Jᴴ * ((φ g : Matrix n n ℂ) * C.leak h) := by
  rw [comp, comp, comp, leak, err]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

theorem comp_mul_le (C : Cut φ c J) (g h : G) : fsq (C.comp (g * h) - C.comp g * C.comp h)
    ≤ 2 * fsq (err φ g h * J) + 2 * fsq (C.leak h) := by
  rw [C.comp_mul_eq g h]
  refine (fsq_add_le _ _).trans ?_
  have h2 := fsq_iso_star_mul_le C.iso (err φ g h * J)
  have h3 := fsq_iso_star_mul_le C.iso ((φ g : Matrix n n ℂ) * C.leak h)
  rw [fsq_unit_mul] at h3
  linarith

theorem mul_comp_le (C : Cut φ c J) (g : G) (M : Matrix (Fin k) (Fin k) ℂ) : fsq (M * C.comp g) ≤ fsq M := by
  have h1 : M * C.comp g = M * Jᴴ * (φ g : Matrix n n ℂ) * J := by
    rw [comp]; simp only [Matrix.mul_assoc]
  rw [h1]
  refine (fsq_mul_iso_le C.iso _).trans_eq ?_
  rw [fsq_mul_coiso (unit_right (φ g)), fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso)]

theorem comp_center_eq (C : Cut φ c J) :
    C.comp c + 1 = -(Jᴴ * ((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) * J)) := by
  rw [C.reflect, comp, Matrix.mul_sub, Matrix.mul_neg, C.iso]; abel

theorem comp_center_le (C : Cut φ c J) (hc : c * c = 1) (h1 : Small k r (err φ 1 1))
    (h2 : Small k r (err φ c c)) : fsq (C.comp c + 1) ≤ 4 * (r * k) := by
  rw [C.comp_center_eq, fsq_neg]
  exact (fsq_iso_star_mul_le C.iso _).trans (C.near_le hc h1 h2 C.iso)

theorem exists_model (C : Cut φ c J) (hc : c * c = 1) (hcen : ∀ g, c * g = g * c) (hr : 0 < r) (hk : 0 < k) :
    ∃ ψ : G → unitaryGroup (Fin k) ℂ, ∀ F : Finset G, 1 ∈ F → c ∈ F →
      (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) →
        (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → fsq (err ψ g h) ≤ 340 * (r * k)) ∧
          fsq ((ψ c : Matrix (Fin k) (Fin k) ℂ) + 1) ≤ 50 * (r * k) := by
  have hrk : 0 < r * k := mul_pos hr (Nat.cast_pos.2 hk)
  choose ψ hψ using fun g => exists_round (C.comp g) hrk
  refine ⟨ψ, fun F h1 hcF hF => ?_⟩
  have hround : ∀ g ∈ F, fsq ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) ≤ 21 * (r * k) := fun g hg => by
    have h2 := C.leak_le hc (hcen g) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF g hg) (hF g hg c hcF)
    linarith [hψ g, C.gram_le g]
  constructor
  · intro g hg h hh hgh
    have h2 := C.leak_le hc (hcen h) (hF 1 h1 1 h1) (hF c hcF c hcF) (hF c hcF h hh) (hF h hh c hcF)
    have h3 := (C.comp_mul_le g h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hF g hg h hh J C.iso) zero_le_two)
        (mul_le_mul_of_nonneg_left h2 zero_le_two))
    have e : err ψ g h = ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h)
          + (C.comp (g * h) - C.comp g * C.comp h))
        - (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h
          + (ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h)) := by
      rw [err, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h4 := fsq_add_le ((ψ (g * h) : Matrix (Fin k) (Fin k) ℂ) - C.comp (g * h))
      (C.comp (g * h) - C.comp g * C.comp h)
    have h5 := fsq_add_le (((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g) * C.comp h)
      ((ψ g : Matrix (Fin k) (Fin k) ℂ) * ((ψ h : Matrix (Fin k) (Fin k) ℂ) - C.comp h))
    have h6 := C.mul_comp_le h ((ψ g : Matrix (Fin k) (Fin k) ℂ) - C.comp g)
    rw [fsq_unit_mul] at h5
    rw [e]
    refine (fsq_sub_le _ _).trans ?_
    linarith [hround g hg, hround h hh, hround (g * h) hgh]
  · have h2 : (ψ c : Matrix (Fin k) (Fin k) ℂ) + 1
        = ((ψ c : Matrix (Fin k) (Fin k) ℂ) - C.comp c) + (C.comp c + 1) := by abel
    rw [h2]
    refine (fsq_add_le _ _).trans ?_
    linarith [hround c hcF, C.comp_center_le hc (hF 1 h1 1 h1) (hF c hcF c hcF)]
end Cut
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lists -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev UMat (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ
noncomputable section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def msq (x : Mat d) : ℝ := (∑ a, ∑ b, ‖x a b‖ ^ 2) / d

def mnorm (x : Mat d) : ℝ := √(msq x)

def ntr : Mat d →ₗ[ℝ] ℝ where
  toFun x := (trace x).re / d
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [mul_div_assoc]

def lsq (Z : ι → Mat d) : ℝ := ∑ i, msq (Z i)

def lnorm (Z : ι → Mat d) : ℝ := √(lsq Z)

def gramR (Z : ι → Mat d) : Mat d := ∑ i, (Z i)ᴴ * Z i

def gramL (Z : ι → Mat d) : Mat d := ∑ i, Z i * (Z i)ᴴ

def Bdd (Z : ι → Mat d) : Prop := (1 - gramR Z).PosSemidef ∧ (1 - gramL Z).PosSemidef

def Full (Z : ι → Mat d) : Prop := gramR Z = 1 ∧ gramL Z = 1

def lmul (X : ι → Mat d) (Y : κ → Mat d) : ι × κ → Mat d := fun p => X p.1 * Y p.2

def ladj (X : ι → Mat d) : ι → Mat d := fun i => (X i)ᴴ

def lconj (u : UMat d) (X : ι → Mat d) : ι → Mat d := fun i => (u : Mat d) * X i * (u : Mat d)ᴴ

def lcat (X : κ → ι → Mat d) : κ × ι → Mat d := fun p => X p.1 p.2

def lavg (X : κ → ι → Mat d) : κ × ι → Mat d := ((√(Fintype.card κ : ℝ))⁻¹ : ℝ) • lcat X

theorem msq_nonneg (x : Mat d) : 0 ≤ msq x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)

theorem lsq_nonneg (Z : ι → Mat d) : 0 ≤ lsq Z := Finset.sum_nonneg fun _ _ => msq_nonneg _

theorem mnorm_nonneg (x : Mat d) : 0 ≤ mnorm x := Real.sqrt_nonneg _

theorem lnorm_nonneg (Z : ι → Mat d) : 0 ≤ lnorm Z := Real.sqrt_nonneg _

theorem mnorm_sq (x : Mat d) : mnorm x ^ 2 = msq x := Real.sq_sqrt (msq_nonneg x)

theorem lnorm_sq (Z : ι → Mat d) : lnorm Z ^ 2 = lsq Z := Real.sq_sqrt (lsq_nonneg Z)

theorem lnorm_unit (x : Mat d) : lnorm (fun _ : Unit => x) = mnorm x := by simp [lnorm, lsq, mnorm]

def lvec : (ι → Mat d) →ₗ[ℂ] EuclideanSpace ℂ (ι × Fin d × Fin d) where
  toFun Z := WithLp.toLp 2 fun p => (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * Z p.1 p.2.1 p.2.2
  map_add' X Y := by ext p; simp [mul_add]
  map_smul' c X := by ext p; simp [mul_left_comm]

theorem lvec_apply (Z : ι → Mat d) (p : ι × Fin d × Fin d) :
    lvec Z p = (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * Z p.1 p.2.1 p.2.2 := rfl

theorem norm_lvec_sq (Z : ι → Mat d) : ‖lvec Z‖ ^ 2 = lsq Z := by
  have h : ∀ z : ℂ, ‖(((√(d : ℝ))⁻¹ : ℝ) : ℂ) * z‖ ^ 2 = ‖z‖ ^ 2 / d := by
    intro z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d),
      div_eq_inv_mul]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [lvec_apply, h, Fintype.sum_prod_type, lsq, msq, Finset.sum_div]

theorem lnorm_eq (Z : ι → Mat d) : lnorm Z = ‖lvec Z‖ := by
  rw [lnorm, ← norm_lvec_sq, Real.sqrt_sq (norm_nonneg _)]

theorem lnorm_add_le (X Y : ι → Mat d) : lnorm (X + Y) ≤ lnorm X + lnorm Y := by
  simp only [lnorm_eq, map_add]; exact norm_add_le _ _

theorem lnorm_neg (X : ι → Mat d) : lnorm (-X) = lnorm X := by simp only [lnorm_eq, map_neg, norm_neg]

theorem lnorm_sub_rev (X Y : ι → Mat d) : lnorm (X - Y) = lnorm (Y - X) := by rw [← lnorm_neg, neg_sub]

theorem lnorm_zero : lnorm (0 : ι → Mat d) = 0 := by simp only [lnorm_eq, map_zero, norm_zero]

theorem lnorm_smul (c : ℂ) (X : ι → Mat d) : lnorm (c • X) = ‖c‖ * lnorm X := by
  simp only [lnorm_eq, map_smul, norm_smul]

theorem lnorm_rsmul (c : ℝ) (X : ι → Mat d) : lnorm (c • X) = |c| * lnorm X := by
  have : c • X = (c : ℂ) • X := by ext; simp
  rw [this, lnorm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem lnorm_sub_le (X Y Z : ι → Mat d) : lnorm (X - Z) ≤ lnorm (X - Y) + lnorm (Y - Z) := by
  simpa using lnorm_add_le (X - Y) (Y - Z)

theorem lnorm_le_add (X Y : ι → Mat d) : lnorm X ≤ lnorm Y + lnorm (X - Y) := by
  simpa using lnorm_add_le Y (X - Y)

theorem lnorm_sum_le {γ : Type*} {s : Finset γ} (X : γ → ι → Mat d) : lnorm (∑ k ∈ s, X k) ≤ ∑ k ∈ s, lnorm (X k) := by
  simp only [lnorm_eq, map_sum]; exact norm_sum_le _ _

def lip (X Y : ι → Mat d) : ℝ := (inner ℂ (lvec X) (lvec Y)).re

theorem lip_self (X : ι → Mat d) : lip X X = lsq X := by
  rw [← norm_lvec_sq, lip, inner_self_eq_norm_sq_to_K]; norm_cast

theorem lip_comm (X Y : ι → Mat d) : lip X Y = lip Y X := by
  rw [lip, ← inner_conj_symm, Complex.conj_re, lip]

theorem lip_add_left (X Y Z : ι → Mat d) : lip (X + Y) Z = lip X Z + lip Y Z := by
  rw [lip, map_add, inner_add_left, Complex.add_re, lip, lip]

theorem lip_smul_left (c : ℝ) (X Y : ι → Mat d) : lip (c • X) Y = c * lip X Y := by
  have : c • X = (c : ℂ) • X := by ext; simp
  rw [lip, this, map_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, lip]

theorem abs_lip_le (X Y : ι → Mat d) : |lip X Y| ≤ lnorm X * lnorm Y := by
  rw [lnorm_eq, lnorm_eq]; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

theorem ntr_apply (x : Mat d) : ntr x = (trace x).re / d := rfl

theorem ntr_mul_comm (x y : Mat d) : ntr (x * y) = ntr (y * x) := by rw [ntr_apply, trace_mul_comm, ntr_apply]

theorem ntr_nonneg {x : Mat d} (h : x.PosSemidef) : 0 ≤ ntr x :=
  div_nonneg (Complex.le_def.1 h.trace_nonneg).1 (Nat.cast_nonneg d)

theorem ntr_mono {x y : Mat d} (h : (y - x).PosSemidef) : ntr x ≤ ntr y := by
  have := ntr_nonneg h; rw [map_sub] at this; linarith

theorem ntr_one_le : ntr (1 : Mat d) ≤ 1 := by
  rw [ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]; exact div_self_le_one _

theorem msq_eq_ntr (x : Mat d) : msq x = ntr (xᴴ * x) := by
  rw [ntr_apply, msq, Finset.sum_comm]
  congr 1
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem msq_conjTranspose (x : Mat d) : msq xᴴ = msq x := by
  rw [msq, msq, Finset.sum_comm]; simp only [conjTranspose_apply, norm_star]

theorem msq_eq_ntr' (x : Mat d) : msq x = ntr (x * xᴴ) := by
  rw [← msq_conjTranspose, msq_eq_ntr, conjTranspose_conjTranspose]

theorem mnorm_conjTranspose (x : Mat d) : mnorm xᴴ = mnorm x := by rw [mnorm, msq_conjTranspose, mnorm]

theorem lsq_eq_gramR (Z : ι → Mat d) : lsq Z = ntr (gramR Z) := by simp only [lsq, gramR, map_sum, msq_eq_ntr]

theorem lsq_eq_gramL (Z : ι → Mat d) : lsq Z = ntr (gramL Z) := by simp only [lsq, gramL, map_sum, msq_eq_ntr']

theorem gramR_ladj (Z : ι → Mat d) : gramR (ladj Z) = gramL Z := by simp [gramR, gramL, ladj]

theorem gramL_ladj (Z : ι → Mat d) : gramL (ladj Z) = gramR Z := by simp [gramR, gramL, ladj]

theorem lsq_ladj (Z : ι → Mat d) : lsq (ladj Z) = lsq Z := by simp only [lsq, ladj, msq_conjTranspose]

theorem lnorm_ladj (Z : ι → Mat d) : lnorm (ladj Z) = lnorm Z := by rw [lnorm, lsq_ladj, lnorm]

theorem ladj_sub (X Y : ι → Mat d) : ladj (X - Y) = ladj X - ladj Y := by ext; simp [ladj]

theorem Full.bdd {Z : ι → Mat d} (h : Full Z) : Bdd Z := by
  constructor <;> simp only [h.1, h.2, sub_self] <;> exact PosSemidef.zero

theorem Full.lsq_le {Z : ι → Mat d} (h : Full Z) : lsq Z ≤ 1 := by rw [lsq_eq_gramR, h.1]; exact ntr_one_le

theorem Bdd.lsq_le {Z : ι → Mat d} (h : Bdd Z) : lsq Z ≤ 1 := by
  rw [lsq_eq_gramR]; exact (ntr_mono h.1).trans ntr_one_le

theorem Bdd.lnorm_le {Z : ι → Mat d} (h : Bdd Z) : lnorm Z ≤ 1 := by
  rw [lnorm]; exact Real.sqrt_le_one.2 h.lsq_le

theorem Bdd.ladj {Z : ι → Mat d} (h : Bdd Z) : Bdd (ladj Z) := by
  rw [Bdd, gramR_ladj, gramL_ladj]; exact ⟨h.2, h.1⟩

theorem Bdd.zero : Bdd (0 : ι → Mat d) := by
  constructor <;> simpa [gramR, gramL] using (PosSemidef.one : (1 : Mat d).PosSemidef)

theorem lsq_mul_left (a : Mat d) (Z : ι → Mat d) : lsq (fun i => a * Z i) = ntr (a * gramL Z * aᴴ) := by
  rw [lsq_eq_gramL]; congr 1
  simp only [gramL, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem lsq_mul_right (a : Mat d) (Z : ι → Mat d) : lsq (fun i => Z i * a) = ntr (aᴴ * gramR Z * a) := by
  rw [lsq_eq_gramR]; congr 1
  simp only [gramR, conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem lsq_mul_left_le (a : Mat d) {Z : ι → Mat d} (h : (1 - gramL Z).PosSemidef) :
    lsq (fun i => a * Z i) ≤ msq a := by
  rw [lsq_mul_left, msq_eq_ntr']
  refine ntr_mono ?_
  have := h.mul_mul_conjTranspose_same a
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at this

theorem lsq_mul_right_le (a : Mat d) {Z : ι → Mat d} (h : (1 - gramR Z).PosSemidef) :
    lsq (fun i => Z i * a) ≤ msq a := by
  rw [lsq_mul_right, msq_eq_ntr]
  refine ntr_mono ?_
  have := h.conjTranspose_mul_mul_same a
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at this

theorem lsq_lmul_le_left (X : ι → Mat d) {Y : κ → Mat d} (h : Bdd Y) : lsq (lmul X Y) ≤ lsq X := by
  rw [lsq, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => lsq_mul_left_le (X i) h.2

theorem lsq_lmul_le_right {X : ι → Mat d} (Y : κ → Mat d) (h : Bdd X) : lsq (lmul X Y) ≤ lsq Y := by
  rw [lsq, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => lsq_mul_right_le (Y j) h.1

theorem lnorm_lmul_le_left (X : ι → Mat d) {Y : κ → Mat d} (h : Bdd Y) : lnorm (lmul X Y) ≤ lnorm X :=
  Real.sqrt_le_sqrt (lsq_lmul_le_left X h)

theorem lnorm_lmul_le_right {X : ι → Mat d} (Y : κ → Mat d) (h : Bdd X) : lnorm (lmul X Y) ≤ lnorm Y :=
  Real.sqrt_le_sqrt (lsq_lmul_le_right Y h)

theorem lnorm_lmul_sub_le {X X' : ι → Mat d} {Y Y' : κ → Mat d} (hX : Bdd X') (hY : Bdd Y) :
    lnorm (lmul X Y - lmul X' Y') ≤ lnorm (X - X') + lnorm (Y - Y') := by
  have : lmul X Y - lmul X' Y' = lmul (X - X') Y + lmul X' (Y - Y') := by
    ext p : 1; simp [lmul, Matrix.sub_mul, Matrix.mul_sub]
  rw [this]
  exact (lnorm_add_le _ _).trans (add_le_add (lnorm_lmul_le_left _ hY) (lnorm_lmul_le_right _ hX))

theorem coe_mul_conjTranspose (u : UMat d) : (u : Mat d) * (u : Mat d)ᴴ = 1 := mem_unitaryGroup_iff.1 u.2

theorem coe_conjTranspose_mul (u : UMat d) : (u : Mat d)ᴴ * (u : Mat d) = 1 := mem_unitaryGroup_iff'.1 u.2

theorem coe_inv_eq (u : UMat d) : ((u⁻¹ : UMat d) : Mat d) = (u : Mat d)ᴴ := rfl

theorem msq_mul_unitary (x : Mat d) (u : UMat d) : msq (x * (u : Mat d)) = msq x := by
  rw [msq_eq_ntr', msq_eq_ntr', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (u : Mat d),
    coe_mul_conjTranspose, Matrix.one_mul]

theorem msq_unitary_mul (u : UMat d) (x : Mat d) : msq ((u : Mat d) * x) = msq x := by
  rw [msq_eq_ntr, msq_eq_ntr, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (u : Mat d),
    coe_conjTranspose_mul, Matrix.one_mul]

theorem msq_conj (u : UMat d) (x : Mat d) : msq ((u : Mat d) * x * (u : Mat d)ᴴ) = msq x := by
  rw [← coe_inv_eq, msq_mul_unitary, msq_unitary_mul]

theorem lsq_lconj (u : UMat d) (Z : ι → Mat d) : lsq (lconj u Z) = lsq Z := by simp only [lsq, lconj, msq_conj]

theorem lnorm_lconj (u : UMat d) (Z : ι → Mat d) : lnorm (lconj u Z) = lnorm Z := by rw [lnorm, lsq_lconj, lnorm]

theorem lconj_add (u : UMat d) (X Y : ι → Mat d) : lconj u (X + Y) = lconj u X + lconj u Y := by
  ext i : 1; simp [lconj, Matrix.mul_add, Matrix.add_mul]

theorem lconj_sub (u : UMat d) (X Y : ι → Mat d) : lconj u (X - Y) = lconj u X - lconj u Y := by
  ext i : 1; simp [lconj, Matrix.mul_sub, Matrix.sub_mul]

theorem lconj_rsmul (u : UMat d) (c : ℝ) (X : ι → Mat d) : lconj u (c • X) = c • lconj u X := by
  ext i : 1; simp [lconj]

theorem lconj_smul (u : UMat d) (c : ℂ) (X : ι → Mat d) : lconj u (c • X) = c • lconj u X := by
  ext i : 1; simp [lconj]

theorem lconj_zero (u : UMat d) : lconj u (0 : ι → Mat d) = 0 := by ext i : 1; simp [lconj]

theorem lconj_mul (u v : UMat d) (X : ι → Mat d) : lconj (u * v) X = lconj u (lconj v X) := by
  ext i : 1; simp [lconj, Matrix.mul_assoc]

theorem lconj_one (X : ι → Mat d) : lconj 1 X = X := by ext i : 1; simp [lconj]

theorem lconj_inv_lconj (u : UMat d) (X : ι → Mat d) : lconj u⁻¹ (lconj u X) = X := by
  rw [← lconj_mul, inv_mul_cancel, lconj_one]

theorem lconj_ladj (u : UMat d) (X : ι → Mat d) : lconj u (ladj X) = ladj (lconj u X) := by
  ext i : 1; simp [lconj, ladj, Matrix.mul_assoc]

theorem lconj_lmul (u : UMat d) (X : ι → Mat d) (Y : κ → Mat d) :
    lconj u (lmul X Y) = lmul (lconj u X) (lconj u Y) := by
  ext p : 1
  simp only [lconj, lmul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]

theorem lconj_lcat (u : UMat d) (X : κ → ι → Mat d) : lconj u (lcat X) = lcat fun k => lconj u (X k) := rfl

theorem lconj_lavg (u : UMat d) (X : κ → ι → Mat d) : lconj u (lavg X) = lavg fun k => lconj u (X k) := by
  rw [lavg, lconj_rsmul, lconj_lcat, lavg]

theorem gramR_lconj (u : UMat d) (Z : ι → Mat d) : gramR (lconj u Z) = (u : Mat d) * gramR Z * (u : Mat d)ᴴ := by
  simp only [gramR, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lconj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]

theorem gramL_lconj (u : UMat d) (Z : ι → Mat d) : gramL (lconj u Z) = (u : Mat d) * gramL Z * (u : Mat d)ᴴ := by
  rw [← gramR_ladj, ← lconj_ladj, gramR_lconj, gramR_ladj]

theorem posSemidef_one_sub_conj (u : UMat d) {x : Mat d} (h : (1 - x).PosSemidef) :
    (1 - (u : Mat d) * x * (u : Mat d)ᴴ).PosSemidef := by
  have := h.mul_mul_conjTranspose_same (u : Mat d)
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, coe_mul_conjTranspose] at this

theorem Bdd.lconj {Z : ι → Mat d} (h : Bdd Z) (u : UMat d) : Bdd (lconj u Z) := by
  rw [Bdd, gramR_lconj, gramL_lconj]; exact ⟨posSemidef_one_sub_conj u h.1, posSemidef_one_sub_conj u h.2⟩

theorem Full.lconj {Z : ι → Mat d} (h : Full Z) (u : UMat d) : Full (lconj u Z) := by
  rw [Full, gramR_lconj, gramL_lconj, h.1, h.2, Matrix.mul_one, coe_mul_conjTranspose]; exact ⟨rfl, rfl⟩

theorem lnorm_lconj_sub_le (u v : UMat d) {Z : ι → Mat d} (h : Bdd Z) :
    lnorm (lconj u Z - lconj v Z) ≤ 2 * mnorm ((u : Mat d) - (v : Mat d)) := by
  set w : Mat d := (u : Mat d) - (v : Mat d) with hw
  have key : lconj u Z - lconj v Z = (fun i => w * (Z i * (u : Mat d)ᴴ)) + fun i => ((v : Mat d) * Z i) * wᴴ := by
    ext i : 1
    simp only [lconj, Pi.sub_apply, Pi.add_apply, hw, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  have h1 : gramL (fun i => Z i * (u : Mat d)ᴴ) = gramL Z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (u : Mat d),
      coe_conjTranspose_mul, Matrix.one_mul]
  have h2 : gramR (fun i => (v : Mat d) * Z i) = gramR Z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (v : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
  have e1 : lnorm (fun i => w * (Z i * (u : Mat d)ᴴ)) ≤ mnorm w :=
    Real.sqrt_le_sqrt (lsq_mul_left_le w (by rw [h1]; exact h.2))
  have e2 : lnorm (fun i => ((v : Mat d) * Z i) * wᴴ) ≤ mnorm w := by
    rw [← mnorm_conjTranspose w]
    exact Real.sqrt_le_sqrt (lsq_mul_right_le wᴴ (by rw [h2]; exact h.1))
  rw [key]
  linarith [lnorm_add_le (fun i => w * (Z i * (u : Mat d)ᴴ)) fun i => ((v : Mat d) * Z i) * wᴴ]
end
end GroupApproximation.TwoTapes
end

/- ## Mix -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes
noncomputable section
variable {d : ℕ} {ι ι' κ μ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem lsq_sum (X : ι → Mat d) (Y : κ → Mat d) : lsq (Sum.elim X Y) = lsq X + lsq Y := by simp [lsq]

theorem gramR_sum (X : ι → Mat d) (Y : κ → Mat d) : gramR (Sum.elim X Y) = gramR X + gramR Y := by simp [gramR]

theorem gramL_sum (X : ι → Mat d) (Y : κ → Mat d) : gramL (Sum.elim X Y) = gramL X + gramL Y := by simp [gramL]

theorem lsq_rsmul (c : ℝ) (X : ι → Mat d) : lsq (c • X) = c ^ 2 * lsq X := by
  rw [← lnorm_sq, lnorm_rsmul, mul_pow, sq_abs, lnorm_sq]

theorem gramR_rsmul (c : ℝ) (X : ι → Mat d) : gramR (c • X) = (c ^ 2) • gramR X := by
  simp [gramR, Finset.smul_sum, conjTranspose_smul, smul_smul, sq]

theorem gramL_rsmul (c : ℝ) (X : ι → Mat d) : gramL (c • X) = (c ^ 2) • gramL X := by
  simp [gramL, Finset.smul_sum, conjTranspose_smul, smul_smul, sq]

theorem lsq_lcat (X : κ → ι → Mat d) : lsq (lcat X) = ∑ k, lsq (X k) := by
  simp only [lsq, lcat, Fintype.sum_prod_type]

theorem gramR_lcat (X : κ → ι → Mat d) : gramR (lcat X) = ∑ k, gramR (X k) := by
  simp only [gramR, lcat, Fintype.sum_prod_type]

theorem gramL_lcat (X : κ → ι → Mat d) : gramL (lcat X) = ∑ k, gramL (X k) := by
  simp only [gramL, lcat, Fintype.sum_prod_type]

theorem gramR_zero : gramR (0 : ι → Mat d) = 0 := by simp [gramR]

theorem gramL_zero : gramL (0 : ι → Mat d) = 0 := by simp [gramL]

theorem gramR_lmul (X : ι → Mat d) (Y : κ → Mat d) : gramR (lmul X Y) = ∑ j, (Y j)ᴴ * gramR X * Y j := by
  simp only [gramR, lmul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem gramL_lmul (X : ι → Mat d) (Y : κ → Mat d) : gramL (lmul X Y) = ∑ i, X i * gramL Y * (X i)ᴴ := by
  simp only [gramL, lmul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

theorem Full.lmul {X : ι → Mat d} {Y : κ → Mat d} (hX : Full X) (hY : Full Y) : Full (lmul X Y) := by
  constructor
  · rw [gramR_lmul, hX.1]; simpa [gramR] using hY.1
  · rw [gramL_lmul, hY.2]; simpa [gramL] using hX.2

theorem Bdd.lmul {X : ι → Mat d} {Y : κ → Mat d} (hX : Bdd X) (hY : Bdd Y) : Bdd (lmul X Y) := by
  constructor
  · have h : (∑ j, (Y j)ᴴ * (1 - gramR X) * Y j).PosSemidef :=
      posSemidef_sum _ fun j _ => hX.1.conjTranspose_mul_mul_same _
    have e : 1 - gramR (TwoTapes.lmul X Y) = (1 - gramR Y) + ∑ j, (Y j)ᴴ * (1 - gramR X) * Y j := by
      rw [gramR_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ j, (Y j)ᴴ * Y j = gramR Y from rfl]; abel
    rw [e]; exact hY.1.add h
  · have h : (∑ i, X i * (1 - gramL Y) * (X i)ᴴ).PosSemidef :=
      posSemidef_sum _ fun i _ => hY.2.mul_mul_conjTranspose_same _
    have e : 1 - gramL (TwoTapes.lmul X Y) = (1 - gramL X) + ∑ i, X i * (1 - gramL Y) * (X i)ᴴ := by
      rw [gramL_lmul]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib]
      rw [show ∑ i, X i * (X i)ᴴ = gramL X from rfl]; abel
    rw [e]; exact hX.2.add h

def lmix4 {ι₁ ι₂ ι₃ ι₄ : Type*} (A : ι₁ → Mat d) (B : ι₂ → Mat d) (C : ι₃ → Mat d) (D : ι₄ → Mat d) :
    ι₁ ⊕ ι₂ ⊕ ι₃ ⊕ ι₄ → Mat d := (1 / 2 : ℝ) • Sum.elim A (Sum.elim B (Sum.elim C D))

def lsymm (Z : ι → Mat d) : ι ⊕ ι → Mat d := ((√2 : ℝ)⁻¹ : ℝ) • Sum.elim Z (ladj Z)

def pairQ (B : UMat d) : Unit ⊕ Unit → Mat d := lsymm fun _ => (B : Mat d)

theorem inv_sqrt_two_sq : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]

theorem inv_sqrt_card_sq (κ : Type*) [Fintype κ] : ((√(Fintype.card κ : ℝ))⁻¹) ^ 2 = (Fintype.card κ : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem Full.unit (B : UMat d) : Full (fun _ : Unit => (B : Mat d)) := by
  constructor <;> simp [gramR, gramL, coe_mul_conjTranspose, coe_conjTranspose_mul]

theorem half_add_half (x : Mat d) : (1 / 2 : ℝ) • (x + x) = x := by rw [← two_smul ℝ x, smul_smul]; norm_num

theorem gramR_lsymm (Z : ι → Mat d) : gramR (lsymm Z) = (1 / 2 : ℝ) • (gramR Z + gramL Z) := by
  rw [lsymm, gramR_rsmul, gramR_sum, gramR_ladj, inv_sqrt_two_sq]

theorem gramL_lsymm (Z : ι → Mat d) : gramL (lsymm Z) = (1 / 2 : ℝ) • (gramR Z + gramL Z) := by
  rw [lsymm, gramL_rsmul, gramL_sum, gramL_ladj, inv_sqrt_two_sq, add_comm]

theorem lsq_lsymm (Z : ι → Mat d) : lsq (lsymm Z) = lsq Z := by
  rw [lsymm, lsq_rsmul, lsq_sum, lsq_ladj, inv_sqrt_two_sq]; ring

theorem Full.lsymm {Z : ι → Mat d} (h : Full Z) : Full (lsymm Z) := by
  rw [Full, gramR_lsymm, gramL_lsymm, h.1, h.2, half_add_half]; exact ⟨rfl, rfl⟩

theorem posSemidef_rsmul {x : Mat d} (h : x.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • x).PosSemidef := by
  have : c • x = (c : ℂ) • x := by ext; simp
  rw [this]; exact h.smul (by exact_mod_cast hc)

theorem Bdd.lsymm {Z : ι → Mat d} (h : Bdd Z) : Bdd (lsymm Z) := by
  have e : 1 - (1 / 2 : ℝ) • (gramR Z + gramL Z) = (1 / 2 : ℝ) • ((1 - gramR Z) + (1 - gramL Z)) := by
    have : (1 : Mat d) = (1 / 2 : ℝ) • (1 + 1) := (half_add_half 1).symm
    nth_rw 1 [this]; rw [← smul_sub]; congr 1; abel
  rw [Bdd, gramR_lsymm, gramL_lsymm, e]
  exact ⟨posSemidef_rsmul (h.1.add h.2) (by norm_num), posSemidef_rsmul (h.1.add h.2) (by norm_num)⟩

theorem Full.pairQ (B : UMat d) : Full (pairQ B) := (Full.unit B).lsymm

theorem quarter_sum (x : Mat d) : ((1 / 2 : ℝ) ^ 2) • (x + (x + (x + x))) = x := by
  have : x + (x + (x + x)) = (4 : ℝ) • x := by
    rw [show (4 : ℝ) = 1 + (1 + (1 + 1)) by norm_num]; simp only [add_smul, one_smul]
  rw [this, smul_smul]; norm_num
section Four
variable {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
  {A : ι₁ → Mat d} {B : ι₂ → Mat d} {C : ι₃ → Mat d} {D : ι₄ → Mat d}

theorem Full.lmix4 (hA : Full A) (hB : Full B) (hC : Full C) (hD : Full D) : Full (lmix4 A B C D) := by
  constructor
  · rw [TwoTapes.lmix4, gramR_rsmul]; simp only [gramR_sum, hA.1, hB.1, hC.1, hD.1, quarter_sum]
  · rw [TwoTapes.lmix4, gramL_rsmul]; simp only [gramL_sum, hA.2, hB.2, hC.2, hD.2, quarter_sum]

theorem Bdd.lmix4 (hA : Bdd A) (hB : Bdd B) (hC : Bdd C) (hD : Bdd D) : Bdd (lmix4 A B C D) := by
  have e : ∀ a b c e : Mat d, 1 - ((1 / 2 : ℝ) ^ 2) • (a + (b + (c + e)))
      = ((1 / 2 : ℝ) ^ 2) • ((1 - a) + ((1 - b) + ((1 - c) + (1 - e)))) := by
    intro a b c e
    nth_rw 1 [← quarter_sum (1 : Mat d)]; rw [← smul_sub]; congr 1; abel
  constructor
  · rw [TwoTapes.lmix4, gramR_rsmul]; simp only [gramR_sum]; rw [e]
    exact posSemidef_rsmul (hA.1.add (hB.1.add (hC.1.add hD.1))) (by norm_num)
  · rw [TwoTapes.lmix4, gramL_rsmul]; simp only [gramL_sum]; rw [e]
    exact posSemidef_rsmul (hA.2.add (hB.2.add (hC.2.add hD.2))) (by norm_num)

theorem lsq_lmix4 : lsq (lmix4 A B C D) = (lsq A + lsq B + lsq C + lsq D) / 4 := by
  rw [lmix4, lsq_rsmul]; simp only [lsq_sum]; ring
end Four

theorem lsq_lavg (X : κ → ι → Mat d) : lsq (lavg X) = (Fintype.card κ : ℝ)⁻¹ * ∑ k, lsq (X k) := by
  rw [lavg, lsq_rsmul, inv_sqrt_card_sq, lsq_lcat]

theorem gramR_lavg (X : κ → ι → Mat d) : gramR (lavg X) = (Fintype.card κ : ℝ)⁻¹ • ∑ k, gramR (X k) := by
  rw [lavg, gramR_rsmul, inv_sqrt_card_sq, gramR_lcat]

theorem gramL_lavg (X : κ → ι → Mat d) : gramL (lavg X) = (Fintype.card κ : ℝ)⁻¹ • ∑ k, gramL (X k) := by
  rw [lavg, gramL_rsmul, inv_sqrt_card_sq, gramL_lcat]

theorem avg_const [Nonempty κ] (x : Mat d) : (Fintype.card κ : ℝ)⁻¹ • ∑ _k : κ, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem Full.lavg [Nonempty κ] {X : κ → ι → Mat d} (h : ∀ k, Full (X k)) : Full (lavg X) := by
  constructor
  · rw [gramR_lavg]; simp only [(h _).1, avg_const]
  · rw [gramL_lavg]; simp only [(h _).2, avg_const]

theorem Bdd.lavg [Nonempty κ] {X : κ → ι → Mat d} (h : ∀ k, Bdd (X k)) : Bdd (lavg X) := by
  have e : ∀ g : κ → Mat d, 1 - (Fintype.card κ : ℝ)⁻¹ • ∑ k, g k = (Fintype.card κ : ℝ)⁻¹ • ∑ k, (1 - g k) := by
    intro g; rw [Finset.sum_sub_distrib, smul_sub, avg_const]
  constructor
  · rw [gramR_lavg, e]; exact posSemidef_rsmul (posSemidef_sum _ fun k _ => (h k).1) (by positivity)
  · rw [gramL_lavg, e]; exact posSemidef_rsmul (posSemidef_sum _ fun k _ => (h k).2) (by positivity)

theorem lnorm_lavg_sub_le {X Y : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, lnorm (X k - Y k) ≤ r) :
    lnorm (lavg X - lavg Y) ≤ r := by
  have e : lavg X - lavg Y = lavg (X - Y) := by rw [lavg, lavg, ← smul_sub]; rfl
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lsq_lavg]
  have h1 : ∑ k, lsq ((X - Y) k) ≤ Fintype.card κ * r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (h k) 2
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ * r ^ 2) := by gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := by gcongr; exact inv_mul_le_one
    _ = r ^ 2 := one_mul _

def cov (Z : ι → Mat d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun p q => ∑ i, Z i p.1 p.2 * star (Z i q.1 q.2)

def LSym (Z : ι → Mat d) : Prop := cov (ladj Z) = cov Z

theorem cov_ladj (Z : ι → Mat d) (p q) : cov (ladj Z) p q = cov Z q.swap p.swap := by
  simp [cov, ladj, mul_comm]

theorem cov_sum (X : ι → Mat d) (Y : κ → Mat d) : cov (Sum.elim X Y) = cov X + cov Y := by
  ext p q; simp [cov]

theorem cov_rsmul (c : ℝ) (X : ι → Mat d) : cov (c • X) = (c ^ 2) • cov X := by
  ext p q; simp only [cov, Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring

theorem cov_lcat (X : κ → ι → Mat d) : cov (lcat X) = ∑ k, cov (X k) := by
  ext p q; simp [cov, lcat, Fintype.sum_prod_type, Matrix.sum_apply]

theorem cov_zero : cov (0 : ι → Mat d) = 0 := by ext p q; simp [cov]

theorem cov_comp_equiv (e : κ ≃ ι) (X : ι → Mat d) : cov (fun k => X (e k)) = cov X := by
  ext p q; exact e.sum_comp fun i => X i p.1 p.2 * star (X i q.1 q.2)

theorem gramR_eq_cov (Z : ι → Mat d) (a b) : gramR Z a b = ∑ c, cov Z (c, b) (c, a) := by
  simp only [gramR, cov, Matrix.sum_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gramL_eq_cov (Z : ι → Mat d) (a b) : gramL Z a b = ∑ c, cov Z (a, c) (b, c) := by
  simp only [gramL, cov, Matrix.sum_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]

theorem gramR_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : gramR X = gramR Y := by
  ext a b; rw [gramR_eq_cov, gramR_eq_cov, h]

theorem gramL_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : gramL X = gramL Y := by
  ext a b; rw [gramL_eq_cov, gramL_eq_cov, h]

theorem lsq_congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : lsq X = lsq Y := by
  rw [lsq_eq_gramR, lsq_eq_gramR, gramR_congr h]

theorem cov_lmul (X : ι → Mat d) (Y : κ → Mat d) (p q) :
    cov (lmul X Y) p q = ∑ e, ∑ f, cov X (p.1, e) (q.1, f) * cov Y (e, p.2) (f, q.2) := by
  simp only [cov, lmul, mul_apply, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul_sum]
  have h1 : ∀ i j, (∑ e, ∑ f, X i p.1 e * Y j e p.2 * (star (X i q.1 f) * star (Y j f q.2)))
      = ∑ e, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) := fun i j =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [h1]
  calc _ = ∑ i, ∑ e, ∑ j, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ j, ∑ f, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) := Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ f, ∑ j, X i p.1 e * star (X i q.1 f) * (Y j e p.2 * star (Y j f q.2)) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun e _ => Finset.sum_comm

theorem cov_lmul_congr {X : ι → Mat d} {X' : ι' → Mat d} {Y : κ → Mat d} {Y' : μ → Mat d}
    (hX : cov X = cov X') (hY : cov Y = cov Y') : cov (lmul X Y) = cov (lmul X' Y') := by
  ext p q; rw [cov_lmul, cov_lmul, hX, hY]

theorem cov_lmul_assoc (X : ι → Mat d) (Y : κ → Mat d) (Z : μ → Mat d) :
    cov (lmul (lmul X Y) Z) = cov (lmul X (lmul Y Z)) := by
  rw [← cov_comp_equiv (Equiv.prodAssoc ι κ μ) (lmul X (lmul Y Z))]
  congr 1; ext p : 1; simp [lmul, Matrix.mul_assoc]

theorem cov_ladj_lmul (X : ι → Mat d) (Y : κ → Mat d) : cov (ladj (lmul X Y)) = cov (lmul (ladj Y) (ladj X)) := by
  rw [← cov_comp_equiv (Equiv.prodComm ι κ) (lmul (ladj Y) (ladj X))]
  congr 1; ext p : 1; simp [lmul, ladj]

theorem map_apply_eq (T : Mat d →ₗ[ℂ] Mat d) (x : Mat d) (a b : Fin d) :
    T x a b = ∑ r : Fin d × Fin d, x r.1 r.2 * T (single r.1 r.2 1) a b := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [show single e f (x e f) = x e f • single e f (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    Matrix.smul_apply, smul_eq_mul]

theorem cov_map (T : Mat d →ₗ[ℂ] Mat d) (Z : ι → Mat d) (p q : Fin d × Fin d) :
    cov (fun i => T (Z i)) p q
      = ∑ r, ∑ s, cov Z r s * (T (single r.1 r.2 1) p.1 p.2 * star (T (single s.1 s.2 1) q.1 q.2)) := by
  have h1 : ∀ i, T (Z i) p.1 p.2 * star (T (Z i) q.1 q.2) = ∑ r : Fin d × Fin d, ∑ s : Fin d × Fin d,
      Z i r.1 r.2 * star (Z i s.1 s.2) * (T (single r.1 r.2 1) p.1 p.2 * star (T (single s.1 s.2 1) q.1 q.2)) := by
    intro i
    rw [map_apply_eq T (Z i) p.1 p.2, map_apply_eq T (Z i) q.1 q.2, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul']; ring
  simp only [cov, h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

theorem cov_map_congr {X : ι → Mat d} {Y : κ → Mat d} (T : Mat d →ₗ[ℂ] Mat d) (h : cov X = cov Y) :
    cov (fun i => T (X i)) = cov fun k => T (Y k) := by
  ext p q; rw [cov_map, cov_map, h]

def conjLin (u : UMat d) : Mat d →ₗ[ℂ] Mat d where
  toFun x := (u : Mat d) * x * (u : Mat d)ᴴ
  map_add' x y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by simp

theorem cov_lconj_congr {X : ι → Mat d} {Y : κ → Mat d} (u : UMat d) (h : cov X = cov Y) :
    cov (lconj u X) = cov (lconj u Y) := cov_map_congr (conjLin u) h

theorem LSym.lconj {X : ι → Mat d} (h : LSym X) (u : UMat d) : LSym (lconj u X) := by
  rw [LSym, ← lconj_ladj]; exact cov_lconj_congr u h

theorem LSym.sum {X : ι → Mat d} {Y : κ → Mat d} (hX : LSym X) (hY : LSym Y) : LSym (Sum.elim X Y) := by
  have : ladj (Sum.elim X Y) = Sum.elim (ladj X) (ladj Y) := by ext (i | i) : 1 <;> rfl
  rw [LSym, this, cov_sum, cov_sum, hX, hY]

theorem LSym.rsmul {X : ι → Mat d} (h : LSym X) (c : ℝ) : LSym (c • X) := by
  have : ladj (c • X) = c • ladj X := by ext i : 1; simp [ladj, conjTranspose_smul]
  rw [LSym, this, cov_rsmul, cov_rsmul, h]

theorem LSym.lcat {X : κ → ι → Mat d} (h : ∀ k, LSym (X k)) : LSym (lcat X) := by
  have : ladj (TwoTapes.lcat X) = TwoTapes.lcat fun k => ladj (X k) := rfl
  rw [LSym, this, cov_lcat, cov_lcat]; exact Finset.sum_congr rfl fun k _ => h k

theorem LSym.lavg {X : κ → ι → Mat d} (h : ∀ k, LSym (X k)) : LSym (lavg X) := (LSym.lcat h).rsmul _

theorem LSym.lsymm (Z : ι → Mat d) : LSym (lsymm Z) := by
  refine LSym.rsmul ?_ _
  have : ladj (Sum.elim Z (ladj Z)) = Sum.elim (ladj Z) Z := by ext (i | i) : 1 <;> simp [ladj]
  rw [LSym, this, cov_sum, cov_sum, add_comm]

theorem LSym.herm {P : Mat d} (h : Pᴴ = P) : LSym (fun _ : Unit => P) := by
  rw [LSym, show ladj (fun _ : Unit => P) = fun _ => P from funext fun _ => h]

theorem LSym.lmix4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {A : ι₁ → Mat d}
    {B : ι₂ → Mat d} {C : ι₃ → Mat d} {D : ι₄ → Mat d} (hA : LSym A) (hB : LSym B) (hC : LSym C) (hD : LSym D) :
    LSym (lmix4 A B C D) := (hA.sum (hB.sum (hC.sum hD))).rsmul _

theorem LSym.mul_self {Y : ι → Mat d} (h : LSym Y) : LSym (lmul Y Y) := by
  rw [LSym, cov_ladj_lmul]; exact cov_lmul_congr h h

theorem LSym.mul_mul {Y : ι → Mat d} {Q : κ → Mat d} (hY : LSym Y) (hQ : LSym Q) : LSym (lmul (lmul Y Q) Y) := by
  rw [LSym, cov_ladj_lmul, cov_lmul_assoc]
  refine cov_lmul_congr hY ?_
  rw [cov_ladj_lmul]; exact cov_lmul_congr hQ hY

theorem cov_lsymm {Z : ι → Mat d} (h : LSym Z) : cov (lsymm Z) = cov Z := by
  rw [lsymm, cov_rsmul, cov_sum, h, inv_sqrt_two_sq, ← two_smul ℝ (cov Z), smul_smul]; norm_num

theorem LSym.gram_eq {Z : ι → Mat d} (h : LSym Z) : gramL Z = gramR Z := by
  rw [← gramR_ladj]; exact gramR_congr h
end
end GroupApproximation.TwoTapes
end

/- ## Energy -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes
noncomputable section
variable {d : ℕ} {σ ι κ : Type*} [Fintype σ] [Fintype ι] [Fintype κ]

def esq (u : σ → UMat d) (Z : ι → Mat d) : ℝ := ∑ s, lsq (lconj (u s) Z - Z)

def energy (u : σ → UMat d) (Z : ι → Mat d) : ℝ := √(esq u Z)

def edisp (u : σ → UMat d) (Z : ι → Mat d) : σ × ι → Mat d := lcat fun s => lconj (u s) Z - Z

def Good (u : σ → UMat d) (α : ℝ) (Z : ι → Mat d) : Prop := LSym Z ∧ Full Z ∧ energy u Z ≤ α

def testList (Y : ι → Mat d) (B : UMat d) :
    ι ⊕ (ι × ι) ⊕ ((ι × ι) × ι) ⊕ ((ι × (Unit ⊕ Unit)) × ι) → Mat d :=
  lmix4 Y (lmul Y Y) (lmul (lmul Y Y) Y) (lmul (lmul Y (pairQ B)) Y)

theorem esq_eq (u : σ → UMat d) (Z : ι → Mat d) : esq u Z = lsq (edisp u Z) := (lsq_lcat _).symm

theorem energy_eq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z = lnorm (edisp u Z) := by
  rw [energy, esq_eq, lnorm]

theorem esq_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ esq u Z := Finset.sum_nonneg fun _ _ => lsq_nonneg _

theorem energy_nonneg (u : σ → UMat d) (Z : ι → Mat d) : 0 ≤ energy u Z := Real.sqrt_nonneg _

theorem energy_sq (u : σ → UMat d) (Z : ι → Mat d) : energy u Z ^ 2 = esq u Z := Real.sq_sqrt (esq_nonneg u Z)

theorem edisp_sub (u : σ → UMat d) (X Y : ι → Mat d) : edisp u X - edisp u Y = edisp u (X - Y) := by
  ext p : 1; simp only [edisp, lcat, Pi.sub_apply, lconj_sub]; abel

theorem lnorm_disp_le (u : UMat d) (X : ι → Mat d) : lnorm (lconj u X - X) ≤ 2 * lnorm X := by
  have := lnorm_add_le (lconj u X) (-X)
  rw [lnorm_neg, lnorm_lconj, ← sub_eq_add_neg] at this; linarith

theorem energy_le_add (u : σ → UMat d) (X Y : ι → Mat d) :
    energy u X ≤ energy u Y + 2 * Fintype.card σ * lnorm (X - Y) := by
  have h1 : energy u X ≤ energy u Y + energy u (X - Y) := by
    simp only [energy_eq, ← edisp_sub]; exact lnorm_le_add _ _
  have h2 : energy u (X - Y) ≤ 2 * Fintype.card σ * lnorm (X - Y) := by
    refine Real.sqrt_le_iff.2 ⟨by have := lnorm_nonneg (X - Y); positivity, ?_⟩
    have : esq u (X - Y) ≤ Fintype.card σ * (2 * lnorm (X - Y)) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
      rw [← lnorm_sq]; exact pow_le_pow_left₀ (lnorm_nonneg _) (lnorm_disp_le _ _) 2
    refine this.trans ?_
    have hc : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero _
    calc (Fintype.card σ : ℝ) * (2 * lnorm (X - Y)) ^ 2 ≤ (Fintype.card σ : ℝ) ^ 2 * (2 * lnorm (X - Y)) ^ 2 := by gcongr
      _ = (2 * Fintype.card σ * lnorm (X - Y)) ^ 2 := by ring
  linarith

theorem energy_lmul_le (u : σ → UMat d) {X : ι → Mat d} {Y : κ → Mat d} (hX : Bdd X) (hY : Bdd Y) :
    energy u (lmul X Y) ≤ energy u X + energy u Y := by
  have e : edisp u (lmul X Y) = lcat (fun s => lmul (lconj (u s) X - X) (lconj (u s) Y))
      + lcat (fun s => lmul X (lconj (u s) Y - Y)) := by
    ext p : 1
    simp only [edisp, lcat, lconj_lmul, Pi.add_apply, Pi.sub_apply, lmul, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h1 : lnorm (lcat fun s => lmul (lconj (u s) X - X) (lconj (u s) Y)) ≤ energy u X := by
    refine Real.sqrt_le_sqrt ?_
    rw [lsq_lcat]; exact Finset.sum_le_sum fun s _ => lsq_lmul_le_left _ (hY.lconj _)
  have h2 : lnorm (lcat fun s => lmul X (lconj (u s) Y - Y)) ≤ energy u Y := by
    refine Real.sqrt_le_sqrt ?_
    rw [lsq_lcat]; exact Finset.sum_le_sum fun s _ => lsq_lmul_le_right _ hX
  rw [energy_eq, e]
  exact (lnorm_add_le _ _).trans (add_le_add h1 h2)

theorem esq_rsmul (u : σ → UMat d) (c : ℝ) (Z : ι → Mat d) : esq u (c • Z) = c ^ 2 * esq u Z := by
  simp only [esq, Finset.mul_sum, lconj_rsmul, ← smul_sub, lsq_rsmul]

theorem esq_sum (u : σ → UMat d) (X : ι → Mat d) (Y : κ → Mat d) : esq u (Sum.elim X Y) = esq u X + esq u Y := by
  rw [esq, esq, esq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← lsq_sum]; congr 1; ext (i | i) : 1 <;> rfl

theorem esq_lcat (u : σ → UMat d) (X : κ → ι → Mat d) : esq u (lcat X) = ∑ k, esq u (X k) := by
  simp only [esq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← lsq_lcat]; rfl

theorem esq_ladj (u : σ → UMat d) (Z : ι → Mat d) : esq u (ladj Z) = esq u Z := by
  simp only [esq, lconj_ladj, ← ladj_sub, lsq_ladj]

theorem energy_lsymm (u : σ → UMat d) (Z : ι → Mat d) : energy u (lsymm Z) = energy u Z := by
  rw [energy, lsymm, esq_rsmul, esq_sum, esq_ladj, inv_sqrt_two_sq, energy]; congr 1; ring

theorem energy_lavg_le (u : σ → UMat d) {X : κ → ι → Mat d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, energy u (X k) ≤ r) :
    energy u (lavg X) ≤ r := by
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat]
  have h1 : ∑ k, esq u (X k) ≤ Fintype.card κ * r ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [← energy_sq]; exact pow_le_pow_left₀ (energy_nonneg _ _) (h k) 2
  calc _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ * r ^ 2) := by gcongr
    _ = ((Fintype.card κ : ℝ)⁻¹ * Fintype.card κ) * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := by gcongr; exact inv_mul_le_one
    _ = r ^ 2 := one_mul _
section Four
variable {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
  {A A' : ι₁ → Mat d} {B B' : ι₂ → Mat d} {C C' : ι₃ → Mat d} {D D' : ι₄ → Mat d}

theorem energy_lmix4_le (u : σ → UMat d) {r : ℝ} (hr : 0 ≤ r) (hA : energy u A ≤ r) (hB : energy u B ≤ r)
    (hC : energy u C ≤ r) (hD : energy u D ≤ r) : energy u (lmix4 A B C D) ≤ r := by
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lmix4, esq_rsmul, esq_sum, esq_sum, esq_sum]
  simp only [← energy_sq]
  have := pow_le_pow_left₀ (energy_nonneg u A) hA 2
  have := pow_le_pow_left₀ (energy_nonneg u B) hB 2
  have := pow_le_pow_left₀ (energy_nonneg u C) hC 2
  have := pow_le_pow_left₀ (energy_nonneg u D) hD 2
  linarith

theorem lnorm_lmix4_sub_le {r : ℝ} (hr : 0 ≤ r) (hA : lnorm (A - A') ≤ r) (hB : lnorm (B - B') ≤ r)
    (hC : lnorm (C - C') ≤ r) (hD : lnorm (D - D') ≤ r) : lnorm (lmix4 A B C D - lmix4 A' B' C' D') ≤ r := by
  have e : lmix4 A B C D - lmix4 A' B' C' D' = lmix4 (A - A') (B - B') (C - C') (D - D') := by
    rw [lmix4, lmix4, ← smul_sub, lmix4]; congr 1; ext (i | i | i | i) : 1 <;> rfl
  rw [e]
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [lsq_lmix4]
  simp only [← lnorm_sq]
  have := pow_le_pow_left₀ (lnorm_nonneg _) hA 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hB 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hC 2
  have := pow_le_pow_left₀ (lnorm_nonneg _) hD 2
  linarith

theorem lconj_lmix4 (v : UMat d) : lconj v (lmix4 A B C D) = lmix4 (lconj v A) (lconj v B) (lconj v C) (lconj v D) := by
  rw [lmix4, lconj_rsmul, lmix4]; congr 1; ext (i | i | i | i) : 1 <;> rfl
end Four

theorem lnorm_lsymm_sub (X Y : ι → Mat d) : lnorm (lsymm X - lsymm Y) = lnorm (X - Y) := by
  have e : lsymm X - lsymm Y = lsymm (X - Y) := by
    rw [lsymm, lsymm, ← smul_sub, lsymm, ladj_sub]; congr 1; ext (i | i) : 1 <;> rfl
  rw [e, lnorm, lsq_lsymm, lnorm]

theorem lconj_lsymm (v : UMat d) (X : ι → Mat d) : lconj v (lsymm X) = lsymm (lconj v X) := by
  rw [lsymm, lconj_rsmul, lsymm, ← lconj_ladj]; congr 1; ext (i | i) : 1 <;> rfl

theorem esq_congr (u : σ → UMat d) {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) : esq u X = esq u Y := by
  refine Finset.sum_congr rfl fun s _ => lsq_congr ?_
  exact cov_map_congr (conjLin (u s) - LinearMap.id) h

theorem LSym.congr {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : LSym X) : LSym Y := by
  ext p q; rw [cov_ladj, ← h, ← cov_ladj, hX]

theorem Good.congr {u : σ → UMat d} {α : ℝ} {X : ι → Mat d} {Y : κ → Mat d} (h : cov X = cov Y) (hX : Good u α X) :
    Good u α Y :=
  ⟨hX.1.congr h, ⟨by rw [← gramR_congr h, hX.2.1.1], by rw [← gramL_congr h, hX.2.1.2]⟩,
    by rw [energy, ← esq_congr u h]; exact hX.2.2⟩

theorem Good.one (u : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : Good u α (fun _ : Unit => (1 : Mat d)) := by
  refine ⟨LSym.herm conjTranspose_one, by simpa using Full.unit (1 : UMat d), ?_⟩
  have : esq u (fun _ : Unit => (1 : Mat d)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have : lconj (u s) (fun _ : Unit => (1 : Mat d)) - (fun _ => 1) = 0 := by
      ext i : 1; simp [lconj, coe_mul_conjTranspose]
    rw [this, ← lnorm_sq, lnorm_zero]; norm_num
  rw [energy, this, Real.sqrt_zero]; exact hα

theorem LSym.pairQ (B : UMat d) : LSym (pairQ B) := LSym.lsymm _

theorem LSym.testList {Y : ι → Mat d} (h : LSym Y) (B : UMat d) : LSym (testList Y B) :=
  LSym.lmix4 h h.mul_self (h.mul_mul h) (h.mul_mul (LSym.pairQ B))

theorem Full.testList {Y : ι → Mat d} (h : Full Y) (B : UMat d) : Full (testList Y B) :=
  Full.lmix4 h (h.lmul h) ((h.lmul h).lmul h) ((h.lmul (Full.pairQ B)).lmul h)
end
end GroupApproximation.TwoTapes
end

/- ## Interface -/
section
namespace GroupApproximation.TwoTapes
open Matrix

structure Rooms (d m : ℕ) (ε κ : ℝ) where
  σ : Type
  [fσ : Fintype σ]
  gen : Bool → σ → UMat d
  α : ℝ
  hα : 0 ≤ α
  p : Bool → Fin m → UMat d
  H : Bool → UMat d
  B : Bool → UMat d
  sep : ∀ s, κ ≤ mnorm ((H s : Mat d) * (B s : Mat d) - (B s : Mat d) * (H s : Mat d))
  commH : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (H s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (H s : Mat d)) ≤ ε
  commB : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (B s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (B s : Mat d)) ≤ ε
  leave : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ i : Fin m,
    ∃ (μ : Type) (_ : Fintype μ) (E D : μ → Mat d),
      cov E = cov (lconj (p s i)⁻¹
        (testList (lavg fun j : {j : Fin m // j ≠ i} => lconj (p s j) X) (B s))) ∧
      Good (gen (!s)) α D ∧ lnorm (E - D) ≤ ε

instance {d m : ℕ} {ε κ : ℝ} (R : Rooms d m ε κ) : Fintype R.σ := R.fσ
end GroupApproximation.TwoTapes
end

/- ## Maps -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Vx (d : ℕ) := Fin d × Fin d

def Lm (z : Mat d) : Matrix (Vx d) (Vx d) ℂ := z ⊗ₖ (1 : Mat d)

def Rm (v : Mat d) : Matrix (Vx d) (Vx d) ℂ := (1 : Mat d) ⊗ₖ vᵀ

def colMat (X : ι → Mat d) : Matrix (Vx d) ι ℂ := Matrix.of fun p i => X i p.1 p.2
omit [Fintype ι] in
@[simp] theorem colMat_apply (X : ι → Mat d) (p : Vx d) (i : ι) :
    colMat X p i = X i p.1 p.2 := rfl
omit [Fintype ι] in
theorem Lm_mul_col (z : Mat d) (X : ι → Mat d) :
    Lm z * colMat X = colMat fun i => z * X i := by
  ext p i
  simp [Lm, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Finset.sum_ite_eq]
omit [Fintype ι] in
theorem Rm_mul_col (v : Mat d) (X : ι → Mat d) :
    Rm v * colMat X = colMat fun i => X i * v := by
  ext p i
  simp [Rm, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Finset.sum_ite_eq, mul_comm]

theorem Lm_mul (z w : Mat d) : Lm (z * w) = Lm z * Lm w := by
  rw [Lm, Lm, Lm, ← mul_kronecker_mul, Matrix.one_mul]

theorem Rm_mul (v w : Mat d) : Rm (v * w) = Rm w * Rm v := by
  rw [Rm, Rm, Rm, ← mul_kronecker_mul, Matrix.one_mul, transpose_mul]

@[simp] theorem Lm_one : Lm (1 : Mat d) = 1 := one_kronecker_one

@[simp] theorem Rm_one : Rm (1 : Mat d) = 1 := by
  rw [Rm, transpose_one]; exact one_kronecker_one

theorem Lm_conj (z : Mat d) : (Lm z)ᴴ = Lm zᴴ := by
  rw [Lm, Lm, conjTranspose_kronecker, conjTranspose_one]

theorem Rm_conj (v : Mat d) : (Rm v)ᴴ = Rm vᴴ := by
  rw [Rm, Rm, conjTranspose_kronecker, conjTranspose_one]; rfl

theorem Lm_sub (z w : Mat d) : Lm (z - w) = Lm z - Lm w := by
  ext p q; simp [Lm, sub_mul]

theorem Rm_sub (z w : Mat d) : Rm (z - w) = Rm z - Rm w := by
  ext p q; simp [Rm, mul_sub]

theorem Lm_smul (c : ℂ) (z : Mat d) : Lm (c • z) = c • Lm z := by
  ext p q; simp [Lm, mul_assoc]

theorem Rm_smul (c : ℂ) (z : Mat d) : Rm (c • z) = c • Rm z := by
  ext p q; simp [Rm, mul_left_comm]

theorem Lm_sum (z : ι → Mat d) : Lm (∑ i, z i) = ∑ i, Lm (z i) := by
  ext p q; simp [Lm, Matrix.sum_apply, Finset.sum_mul]

theorem Rm_sum (z : ι → Mat d) : Rm (∑ i, z i) = ∑ i, Rm (z i) := by
  ext p q; simp [Rm, Matrix.sum_apply, Finset.mul_sum]

theorem Lm_Rm_comm (z v : Mat d) : Lm z * Rm v = Rm v * Lm z := by
  rw [Lm, Rm, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

theorem sum_Lm_conj_mul {z : ι → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1) :
    ∑ i, (Lm (z i))ᴴ * Lm (z i) = 1 := by
  simp only [Lm_conj, ← Lm_mul]
  rw [← Lm_sum, hz, Lm_one]

theorem sum_Lm_mul_conj {z : ι → Mat d} (hz : ∑ i, z i * (z i)ᴴ = 1) :
    ∑ i, Lm (z i) * (Lm (z i))ᴴ = 1 := by
  simp only [Lm_conj, ← Lm_mul]
  rw [← Lm_sum, hz, Lm_one]

theorem sum_Rm_conj_mul {v : ι → Mat d} (hv : ∑ i, v i * (v i)ᴴ = 1) :
    ∑ i, (Rm (v i))ᴴ * Rm (v i) = 1 := by
  simp only [Rm_conj, ← Rm_mul]
  rw [← Rm_sum, hv, Rm_one]

theorem cov_eq (X : ι → Mat d) : cov X = colMat X * (colMat X)ᴴ := by
  ext p q
  simp [cov, Matrix.mul_apply]

theorem fsq_col (X : ι → Mat d) : fsq (colMat X) = ∑ i, fsq (X i) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq, Fintype.sum_prod_type]
  rfl

theorem fsq_mul_col {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ) (X : ι → Mat d) :
    fsq (M * colMat X) = (trace (M * cov X * Mᴴ)).re := by
  rw [← fsq_conjTranspose, fsq_eq_ip, ip, conjTranspose_conjTranspose, conjTranspose_mul, cov_eq]
  simp only [Matrix.mul_assoc]

theorem fsq_mul_col_congr {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ)
    {X : ι → Mat d} {Y : κ → Mat d} (hXY : cov X = cov Y) :
    fsq (M * colMat X) = fsq (M * colMat Y) := by
  rw [fsq_mul_col, fsq_mul_col, hXY]

theorem sum_fsq_mul_list {z : ι → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1)
    (x : Mat d) : ∑ i, fsq (z i * x) = fsq x := sum_fsq_mul_left z hz x

theorem sum_fsq_list_mul {z : ι → Mat d} (hz : ∑ i, z i * (z i)ᴴ = 1)
    (x : Mat d) : ∑ i, fsq (x * z i) = fsq x := sum_fsq_mul_right z hz x

theorem fsq_one : fsq (1 : Mat d) = d := by
  simp [fsq, one_apply, apply_ite, Finset.sum_ite_eq]

theorem msq_eq_fsq (x : Mat d) : msq x = fsq x / d := rfl

theorem lsq_eq_fsq (X : ι → Mat d) : lsq X = (∑ i, fsq (X i)) / d := by
  rw [lsq, Finset.sum_div]; rfl

theorem sum_fsq_eq (X : ι → Mat d) : ∑ i, fsq (X i) = d * lsq X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [fsq]
  · have : (d : ℝ) ≠ 0 := by positivity
    rw [lsq_eq_fsq]; field_simp

theorem fsq_eq_msq (x : Mat d) : fsq x = d * msq x := by
  have := sum_fsq_eq (fun _ : Unit => x)
  simpa [lsq] using this

theorem Full.sum_fsq {X : ι → Mat d} (hX : Full X) : ∑ i, fsq (X i) = d := by
  have h1 := sum_fsq_mul_list hX.1 1
  simpa only [Matrix.mul_one, fsq_one] using h1
end
end GroupApproximation.TwoTapes
end

/- ## Ridge -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {k h ι : Type*} [Fintype k] [Fintype h] [Fintype ι]

def rcost (R : Matrix k h ℂ) (Δ : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ) : ℝ :=
  (trace ((R - F) * Δ * (R - F)ᴴ)).re + a * fsq F

def rfit [DecidableEq h] (R : Matrix k h ℂ) (Δ : Matrix h h ℂ) (a : ℝ) : Matrix k h ℂ :=
  R * Δ * (Δ + (a : ℂ) • (1 : Matrix h h ℂ))⁻¹
omit [Fintype k] in
theorem rfit_normal [DecidableEq h] {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ}
    (hΔ : Δ.PosSemidef) (ha : 0 < a) :
    (R - rfit R Δ a) * Δ = (a : ℂ) • rfit R Δ a := by
  have hpd : (Δ + (a : ℂ) • (1 : Matrix h h ℂ)).PosDef :=
    PosDef.posSemidef_add hΔ (PosDef.one.smul (by exact_mod_cast ha))
  have hdet : IsUnit (Δ + (a : ℂ) • (1 : Matrix h h ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hpd.isUnit
  have h1 : rfit R Δ a * (Δ + (a : ℂ) • (1 : Matrix h h ℂ)) = R * Δ := by
    rw [rfit, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h1
  rw [Matrix.sub_mul, ← h1]
  abel

theorem ip_eq_trace' (A B : Matrix k h ℂ) : ip A B = (trace (B * Aᴴ)).re := by
  rw [ip, trace_mul_comm]

theorem rcost_add {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.IsHermitian) (hF : (R - F) * Δ = (a : ℂ) • F) (J : Matrix k h ℂ) :
    rcost R Δ a (F + J) = rcost R Δ a F + (trace (J * Δ * Jᴴ)).re + a * fsq J := by
  have h1 : (trace ((R - F) * Δ * Jᴴ)).re = a * ip F J := by
    rw [hF, ip_comm, ip_eq_trace', Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h2 : (trace (J * Δ * (R - F)ᴴ)).re = a * ip F J := by
    have h3 : J * Δ * (R - F)ᴴ = ((R - F) * Δ * Jᴴ)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hΔ.eq,
        Matrix.mul_assoc]
    rw [h3, trace_conjTranspose, ← h1]
    simp
  have h4 : R - (F + J) = (R - F) - J := by abel
  have h5 : ∀ X : Matrix k h ℂ, (X - J) * Δ * (X - J)ᴴ =
      X * Δ * Xᴴ - X * Δ * Jᴴ - J * Δ * Xᴴ + J * Δ * Jᴴ := fun X => by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [rcost, rcost, h4, h5 (R - F), fsq_add]
  simp only [trace_add, trace_sub, Complex.add_re, Complex.sub_re]
  rw [h1, h2]
  ring

theorem rcost_value {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.IsHermitian) (hF : (R - F) * Δ = (a : ℂ) • F) :
    rcost R Δ a F = (trace (R * Δ * (R - F)ᴴ)).re := by
  have h1 : F * Δ * (R - F)ᴴ = (a : ℂ) • (F * Fᴴ) := by
    have h2 : Δ * (R - F)ᴴ = ((R - F) * Δ)ᴴ := by rw [conjTranspose_mul, hΔ.eq]
    rw [Matrix.mul_assoc, h2, hF, conjTranspose_smul, Matrix.mul_smul]
    simp
  have h3 : (trace (F * Δ * (R - F)ᴴ)).re = a * fsq F := by
    rw [h1, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, fsq_eq_ip, ip_eq_trace']
  rw [rcost, Matrix.sub_mul R F, Matrix.sub_mul, trace_sub, Complex.sub_re, h3]
  ring

theorem trace_quad_nonneg {Δ : Matrix h h ℂ} (hΔ : Δ.PosSemidef) (J : Matrix k h ℂ) :
    0 ≤ (trace (J * Δ * Jᴴ)).re :=
  (Complex.le_def.1 (hΔ.mul_mul_conjTranspose_same J).trace_nonneg).1

theorem rcost_nonneg {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} (hΔ : Δ.PosSemidef)
    (ha : 0 ≤ a) (F : Matrix k h ℂ) : 0 ≤ rcost R Δ a F :=
  add_nonneg (trace_quad_nonneg hΔ _) (mul_nonneg ha (fsq_nonneg _))

theorem rcost_le_of_normal {R : Matrix k h ℂ} {Δ : Matrix h h ℂ} {a : ℝ} {F : Matrix k h ℂ}
    (hΔ : Δ.PosSemidef) (ha : 0 ≤ a) (hF : (R - F) * Δ = (a : ℂ) • F) (G : Matrix k h ℂ) :
    rcost R Δ a F ≤ rcost R Δ a G := by
  have h1 := rcost_add hΔ.isHermitian hF (G - F)
  rw [add_sub_cancel] at h1
  rw [h1]
  linarith [trace_quad_nonneg hΔ (G - F), mul_nonneg ha (fsq_nonneg (G - F))]

def score [DecidableEq h] (R : ι → Matrix k h ℂ) (a : ι → ℝ) (Δ : Matrix h h ℂ) : ℝ :=
  ∑ i, rcost (R i) Δ (a i) (rfit (R i) Δ (a i))

theorem score_le [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} {Δ : Matrix h h ℂ}
    (hΔ : Δ.PosSemidef) (ha : ∀ i, 0 < a i) (F : ι → Matrix k h ℂ) :
    score R a Δ ≤ ∑ i, rcost (R i) Δ (a i) (F i) :=
  Finset.sum_le_sum fun i _ => rcost_le_of_normal hΔ (ha i).le (rfit_normal hΔ (ha i)) _

theorem score_eq [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} {Δ : Matrix h h ℂ}
    (hΔ : Δ.PosSemidef) (ha : ∀ i, 0 < a i) {F : ι → Matrix k h ℂ}
    (hF : ∀ i, (R i - F i) * Δ = (a i : ℂ) • F i) :
    score R a Δ = ∑ i, rcost (R i) Δ (a i) (F i) :=
  le_antisymm (score_le hΔ ha F)
    (Finset.sum_le_sum fun i _ => rcost_le_of_normal hΔ (ha i).le (hF i) _)

theorem rcost_affine (R : Matrix k h ℂ) (Δ Δ' : Matrix h h ℂ) (a : ℝ) (F : Matrix k h ℂ)
    {s t : ℝ} (hst : s + t = 1) :
    rcost R (s • Δ + t • Δ') a F = s * rcost R Δ a F + t * rcost R Δ' a F := by
  have h1 : (R - F) * (s • Δ + t • Δ') * (R - F)ᴴ =
      s • ((R - F) * Δ * (R - F)ᴴ) + t • ((R - F) * Δ' * (R - F)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul]
  rw [rcost, rcost, rcost, h1, trace_add, trace_smul, trace_smul, Complex.add_re,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  linear_combination (-(a * fsq F)) * hst
omit [Fintype h] in
theorem posSemidef_combo {Δ Δ' : Matrix h h ℂ} (hΔ : Δ.PosSemidef) (hΔ' : Δ'.PosSemidef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (s • Δ + t • Δ').PosSemidef := by
  have h1 : ∀ (r : ℝ) (M : Matrix h h ℂ), r • M = (r : ℂ) • M := fun r M => by
    ext i j; simp
  rw [h1, h1]
  exact (hΔ.smul (by exact_mod_cast hs)).add (hΔ'.smul (by exact_mod_cast ht))

theorem score_concave [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    ConcaveOn ℝ {Δ : Matrix h h ℂ | Δ.PosSemidef} (score R a) := by
  refine ⟨fun Δ hΔ Δ' hΔ' s t hs ht _ => posSemidef_combo hΔ hΔ' hs ht, ?_⟩
  intro Δ hΔ Δ' hΔ' s t hs ht hst
  set F := fun i => rfit (R i) (s • Δ + t • Δ') (a i)
  have h1 : score R a (s • Δ + t • Δ') =
      s * ∑ i, rcost (R i) Δ (a i) (F i) + t * ∑ i, rcost (R i) Δ' (a i) (F i) := by
    rw [score, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_affine _ _ _ _ _ hst
  rw [h1, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (score_le hΔ ha F) hs)
    (mul_le_mul_of_nonneg_left (score_le hΔ' ha F) ht)

theorem rcost_continuous (R : Matrix k h ℂ) (a : ℝ) (F : Matrix k h ℂ) :
    Continuous fun Δ : Matrix h h ℂ => rcost R Δ a F := by
  unfold rcost
  fun_prop

theorem score_usc [DecidableEq h] {R : ι → Matrix k h ℂ} {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    UpperSemicontinuousOn (score R a) {Δ : Matrix h h ℂ | Δ.PosSemidef} := by
  intro Δ hΔ y hy
  have hcont : Continuous fun Δ' : Matrix h h ℂ =>
      ∑ i, rcost (R i) Δ' (a i) (rfit (R i) Δ (a i)) :=
    continuous_finsetSum _ fun i _ => rcost_continuous _ _ _
  have h1 := (hcont.tendsto Δ).eventually (gt_mem_nhds hy)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with Δ' h2 h3
  exact (score_le h3 ha _).trans_lt h2
end
end GroupApproximation.TwoTapes
end

/- ## Reciprocity -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

structure IsOrth (v : ι → Mat d) (a : ι → ℝ) : Prop where
  herm : ∀ i, (v i)ᴴ = v i
  pos : ∀ i, 0 < a i
  diag : ∀ i, trace (v i * v i) = (a i : ℂ)
  off : ∀ i j, i ≠ j → trace (v i * v j) = 0
  sq : ∑ i, v i * v i = 1
variable {v : ι → Mat d} {a : ι → ℝ} {w : κ → Mat d} {b : κ → ℝ}

theorem IsOrth.left (hv : IsOrth v a) : ∑ i, (v i)ᴴ * v i = 1 := by
  simp only [hv.herm]; exact hv.sq

theorem IsOrth.right (hv : IsOrth v a) : ∑ i, v i * (v i)ᴴ = 1 := by
  simp only [hv.herm]; exact hv.sq

theorem IsOrth.full (hv : IsOrth v a) : Full v := ⟨hv.left, hv.right⟩

theorem IsOrth.symm (hv : IsOrth v a) : LSym v := by
  have : ladj v = v := funext hv.herm
  rw [LSym, this]

theorem IsOrth.fsq (hv : IsOrth v a) (i : ι) : fsq (v i) = a i := by
  rw [fsq_eq_ip, ip, hv.herm, hv.diag, Complex.ofReal_re]

theorem IsOrth.lconj (hv : IsOrth v a) (u : UMat d) : IsOrth (lconj u v) a := by
  have key : ∀ i j, trace (TwoTapes.lconj u v i * TwoTapes.lconj u v j) = trace (v i * v j) := by
    intro i j
    have e : TwoTapes.lconj u v i * TwoTapes.lconj u v j
        = (u : Mat d) * (v i * v j) * (u : Mat d)ᴴ := by
      simp only [TwoTapes.lconj, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.one_mul]
  refine ⟨fun i => ?_, hv.pos, fun i => (key i i).trans (hv.diag i),
    fun i j h => (key i j).trans (hv.off i j h), ?_⟩
  · simp only [TwoTapes.lconj, conjTranspose_mul, conjTranspose_conjTranspose, hv.herm,
      Matrix.mul_assoc]
  · have h1 := (hv.full.lconj u).1
    have h2 : ∀ i, (TwoTapes.lconj u v i)ᴴ = TwoTapes.lconj u v i := fun i => by
      simp only [TwoTapes.lconj, conjTranspose_mul, conjTranspose_conjTranspose, hv.herm,
        Matrix.mul_assoc]
    simpa only [gramR, h2] using h1

theorem IsOrth.gram [DecidableEq κ] (hw : IsOrth w b) :
    (colMat w)ᴴ * colMat w = diagonal fun i => (b i : ℂ) := by
  ext i j
  have h0 : ((colMat w)ᴴ * colMat w) i j = trace ((w i)ᴴ * w j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, colMat_apply]
  have h1 : ((colMat w)ᴴ * colMat w) i j = trace (w i * w j) := by rw [h0, hw.herm]
  rw [h1]
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq, hw.diag]
  · rw [diagonal_apply_ne _ h, hw.off i j h]

def sc (v : ι → Mat d) (a : ι → ℝ) (Δ : Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  score (fun i => Rm (v i)) a Δ

theorem cov_posSemidef (X : ι → Mat d) : (cov X).PosSemidef := by
  rw [cov_eq]; exact posSemidef_self_mul_conjTranspose _

def ofit [DecidableEq κ] (v : ι → Mat d) (a : ι → ℝ) (w : κ → Mat d) (b : κ → ℝ) (h : ι) :
    Matrix (Vx d) (Vx d) ℂ :=
  colMat (fun i => w i * v h) * diagonal (fun i => (((a h + b i)⁻¹ : ℝ) : ℂ)) * (colMat w)ᴴ

theorem ofit_apply [DecidableEq κ] (v : ι → Mat d) (a : ι → ℝ) (hw : IsOrth w b) (h : ι) :
    ofit v a w b h * colMat w = colMat fun i => ((b i / (a h + b i) : ℝ) : ℂ) • (w i * v h) := by
  rw [ofit, Matrix.mul_assoc, hw.gram, Matrix.mul_assoc, diagonal_mul_diagonal]
  ext p i
  rw [mul_diagonal, colMat_apply, colMat_apply, Matrix.smul_apply, smul_eq_mul, mul_comm,
    ← Complex.ofReal_mul, div_eq_mul_inv, mul_comm (b i)]

theorem sub_ofit_apply [DecidableEq κ] (hv : IsOrth v a) (hw : IsOrth w b) (h : ι) :
    (Rm (v h) - ofit v a w b h) * colMat w
      = colMat fun i => ((a h / (a h + b i) : ℝ) : ℂ) • (w i * v h) := by
  rw [Matrix.sub_mul, ofit_apply v a hw, Rm_mul_col]
  ext p i
  have h1 : a h + b i ≠ 0 := (add_pos (hv.pos h) (hw.pos i)).ne'
  have h2 : ((a h / (a h + b i) : ℝ) : ℂ) = 1 - ((b i / (a h + b i) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [eq_sub_iff_add_eq, ← add_div, div_self h1]
  rw [Matrix.sub_apply, colMat_apply, colMat_apply, colMat_apply, Matrix.smul_apply,
    Matrix.smul_apply, h2, smul_eq_mul, smul_eq_mul]
  ring

theorem ofit_normal [DecidableEq κ] (hv : IsOrth v a) (hw : IsOrth w b) (h : ι) :
    (Rm (v h) - ofit v a w b h) * cov w = (a h : ℂ) • ofit v a w b h := by
  rw [cov_eq, ← Matrix.mul_assoc, sub_ofit_apply hv hw, ofit, ← Matrix.smul_mul]
  congr 1
  ext p i
  rw [colMat_apply, Matrix.smul_apply, Matrix.smul_apply, mul_diagonal, colMat_apply,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv, Complex.ofReal_mul]
  ring

theorem ip_col (X Y : ι → Mat d) : ip (colMat X) (colMat Y) = ∑ i, ip (X i) (Y i) := by
  rw [ip_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_eq_sum, Fintype.sum_prod_type]
  rfl

theorem ip_smul_left (c : ℝ) (A B : Mat d) : ip ((c : ℂ) • A) B = c * ip A B := by
  rw [ip_comm, ip_smul_right, ip_comm]

theorem sc_orth (hv : IsOrth v a) (hw : IsOrth w b) :
    sc v a (cov w) = ∑ h, ∑ i, a h / (a h + b i) * fsq (w i * v h) := by
  classical
  rw [sc, score_eq (cov_posSemidef w) hv.pos (F := ofit v a w b) (ofit_normal hv hw)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [rcost_value (cov_posSemidef w).isHermitian (ofit_normal hv hw h)]
  have e : Rm (v h) * cov w * (Rm (v h) - ofit v a w b h)ᴴ
      = (Rm (v h) * colMat w) * ((Rm (v h) - ofit v a w b h) * colMat w)ᴴ := by
    rw [cov_eq, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e, ← ip_eq_trace', sub_ofit_apply hv hw, Rm_mul_col, ip_col]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_left, ← fsq_eq_ip]

theorem fsq_mul_comm_herm {x y : Mat d} (hx : xᴴ = x) (hy : yᴴ = y) : fsq (x * y) = fsq (y * x) := by
  rw [← fsq_conjTranspose, conjTranspose_mul, hx, hy]

theorem sc_recip (hv : IsOrth v a) (hw : IsOrth w b) :
    sc v a (cov w) + sc w b (cov v) = d := by
  rw [sc_orth hv hw, sc_orth hw hv, Finset.sum_comm (f := fun h i => b h / (b h + a i) * fsq (v i * w h)),
    ← Finset.sum_add_distrib]
  have h1 : ∀ h, (∑ i, a h / (a h + b i) * fsq (w i * v h))
      + ∑ i, b i / (b i + a h) * fsq (v h * w i) = fsq (v h) := by
    intro h
    rw [← Finset.sum_add_distrib, ← sum_fsq_mul_list hw.left (v h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : a h + b i ≠ 0 := (add_pos (hv.pos h) (hw.pos i)).ne'
    rw [fsq_mul_comm_herm (hv.herm h) (hw.herm i), add_comm (b i), ← add_mul, ← add_div,
      div_self h2, one_mul]
  simp only [h1]
  exact hv.full.sum_fsq

theorem sc_self (hv : IsOrth v a) : sc v a (cov v) = d / 2 := by
  linarith [sc_recip hv hv]

theorem sc_lconj (hv : IsOrth v a) (hw : IsOrth w b) (u : UMat d) :
    sc (lconj u v) a (cov (lconj u w)) = sc v a (cov w) := by
  rw [sc_orth (hv.lconj u) (hw.lconj u), sc_orth hv hw]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
  have e : lconj u w i * lconj u v h = (u : Mat d) * (w i * v h) * (u : Mat d)ᴴ := by
    simp only [lconj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
  rw [e, fsq_eq_msq, msq_conj, ← fsq_eq_msq]
end
end GroupApproximation.TwoTapes
end

/- ## OrthRep -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def parts (X : ι → Mat d) : ι ⊕ ι → Mat d :=
  Sum.elim (fun i => (1 / 2 : ℂ) • (X i + (X i)ᴴ)) fun i => (-Complex.I / 2) • (X i - (X i)ᴴ)

theorem parts_herm (X : ι → Mat d) (o : ι ⊕ ι) : (parts X o)ᴴ = parts X o := by
  rcases o with i | i
  · simp only [parts, Sum.elim_inl, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose]
    rw [add_comm]
    congr 1
    simp
  · simp only [parts, Sum.elim_inr, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose]
    rw [← neg_sub (X i) (X i)ᴴ, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]

theorem parts_entry (x x' y y' : ℂ) :
    (1 / 2 : ℂ) * (x + x') * star ((1 / 2 : ℂ) * (y + y'))
      + (-Complex.I / 2) * (x - x') * star ((-Complex.I / 2) * (y - y'))
      = (1 / 2 : ℂ) * (x * star y + x' * star y') := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [star_mul', star_add, star_sub, star_div₀, star_neg, star_one, star_ofNat, hI]
  linear_combination (-(x - x') * (star y - star y') / 4) * Complex.I_sq

theorem cov_parts {X : ι → Mat d} (h : LSym X) : cov (parts X) = cov X := by
  have h1 : cov (parts X) = (1 / 2 : ℂ) • (cov X + cov (ladj X)) := by
    ext p q
    simp only [parts, cov_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [cov, ladj, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact parts_entry (X i p.1 p.2) ((X i)ᴴ p.1 p.2) (X i q.1 q.2) ((X i)ᴴ q.1 q.2)
  have h2 : cov (ladj X) = cov X := h
  rw [h1, h2]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem exists_real_diag [DecidableEq κ] {G : Matrix κ κ ℝ} (hG : G.IsHermitian) :
    ∃ U : Matrix κ κ ℝ, U * Uᵀ = 1 ∧ ∀ k l, k ≠ l → (Uᵀ * G * U) k l = 0 := by
  refine ⟨(hG.eigenvectorUnitary : Matrix κ κ ℝ), ?_, fun k l hkl => ?_⟩
  · have h1 := mem_unitaryGroup_iff.1 hG.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  · have h1 := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h1
    have h2 : (star (hG.eigenvectorUnitary : Matrix κ κ ℝ) * G
        * (hG.eigenvectorUnitary : Matrix κ κ ℝ)) k l = diagonal _ k l :=
      congrFun (congrFun h1 k) l
    rw [diagonal_apply_ne _ hkl, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h2
    exact h2

def rot (U : Matrix κ κ ℝ) (Z : κ → Mat d) : κ → Mat d := fun k => ∑ h, (U h k : ℂ) • Z h

theorem rot_herm (U : Matrix κ κ ℝ) {Z : κ → Mat d} (hZ : ∀ h, (Z h)ᴴ = Z h) (k : κ) :
    (rot U Z k)ᴴ = rot U Z k := by
  rw [rot, conjTranspose_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [conjTranspose_smul, hZ, Complex.star_def, Complex.conj_ofReal]

theorem cov_rot [DecidableEq κ] {U : Matrix κ κ ℝ} (hU : U * Uᵀ = 1) (Z : κ → Mat d) :
    cov (rot U Z) = cov Z := by
  have h1 : colMat (rot U Z) = colMat Z * U.map Complex.ofRealHom := by
    ext p k
    simp only [colMat_apply, rot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, map_apply, Complex.ofRealHom_eq_coe]
    exact Finset.sum_congr rfl fun h _ => mul_comm _ _
  have h2 : (U.map Complex.ofRealHom)ᴴ = Uᵀ.map Complex.ofRealHom := by
    ext i j
    simp [conjTranspose_apply, map_apply]
  rw [cov_eq, cov_eq, h1, conjTranspose_mul, h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc (U.map Complex.ofRealHom), ← Matrix.map_mul, hU, Matrix.map_one Complex.ofRealHom (by simp) (by simp),
    Matrix.one_mul]

theorem trace_herm_real {x y : Mat d} (hx : xᴴ = x) (hy : yᴴ = y) :
    trace (x * y) = ((trace (x * y)).re : ℂ) := by
  have h1 : star (trace (x * y)) = trace (x * y) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hx, hy, trace_mul_comm]
  exact (Complex.conj_eq_iff_re.1 h1).symm

theorem trace_rot (U : Matrix κ κ ℝ) {Z : κ → Mat d} (hZ : ∀ h, (Z h)ᴴ = Z h) (k l : κ) :
    trace (rot U Z k * rot U Z l)
      = (((Uᵀ * (Matrix.of fun h h' => (trace (Z h * Z h')).re) * U) k l : ℝ) : ℂ) := by
  have h1 : ((Uᵀ * (Matrix.of fun h h' => (trace (Z h * Z h')).re) * U) k l : ℝ)
      = ∑ h, ∑ h', U h k * (trace (Z h * Z h')).re * U h' l := by
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1, rot, rot, Finset.sum_mul_sum]
  simp only [trace_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
    ← trace_herm_real (hZ h) (hZ h')]
  ring

theorem fsq_eq_zero {x : Mat d} (h : fsq x = 0) : x = 0 := by
  ext i j
  have h1 : ‖x i j‖ ^ 2 ≤ fsq x :=
    (Finset.single_le_sum (f := fun b => ‖x i b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [h] at h1
  have h2 : ‖x i j‖ = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _))
  exact norm_eq_zero.1 h2

theorem exists_orth {ι : Type} [Fintype ι] {X : ι → Mat d} (hs : LSym X) (hf : Full X) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ), IsOrth v a ∧ cov v = cov X := by
  classical
  set Z := parts X with hZdef
  have hZ : ∀ h, (Z h)ᴴ = Z h := parts_herm X
  set G : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.of fun h h' => (trace (Z h * Z h')).re with hG
  have hGh : G.IsHermitian := by
    refine Matrix.IsHermitian.ext fun h h' => ?_
    simp only [hG, of_apply, star_trivial]
    rw [trace_mul_comm]
  obtain ⟨U, hU, hoff⟩ := exists_real_diag hGh
  set v := rot U Z with hv
  have hvh : ∀ k, (v k)ᴴ = v k := rot_herm U hZ
  have hcov : cov v = cov X := (cov_rot hU Z).trans (cov_parts hs)
  have hcov' : cov (fun k : {k // v k ≠ 0} => v k.1) = cov v := by
    ext p q
    simp only [cov]
    refine Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype (fun k => v k ≠ 0)
      (fun k => v k p.1 p.2 * star (v k q.1 q.2)))
    refine (add_eq_left.2 (Finset.sum_eq_zero fun k _ => ?_)).symm
    change v k.1 p.1 p.2 * star (v k.1 q.1 q.2) = 0
    rw [not_ne_iff.1 k.2]
    simp
  have hfull : Full fun k : {k // v k ≠ 0} => v k.1 :=
    ⟨(gramR_congr (hcov'.trans hcov)).trans hf.1, (gramL_congr (hcov'.trans hcov)).trans hf.2⟩
  refine ⟨{k // v k ≠ 0}, inferInstance, fun k => v k.1, fun k => fsq (v k.1), ?_,
    hcov'.trans hcov⟩
  refine ⟨fun k => hvh k.1, fun k => ?_, fun k => ?_, fun k l hkl => ?_, ?_⟩
  · exact lt_of_le_of_ne (fsq_nonneg _) fun h => k.2 (fsq_eq_zero h.symm)
  · rw [trace_herm_real (hvh k.1) (hvh k.1), fsq_eq_ip, ip, hvh]
  · have h1 : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
    have h2 := trace_rot U hZ k.1 l.1
    rw [← hG, hoff _ _ h1, Complex.ofReal_zero] at h2
    exact h2
  · change ∑ k : {k // v k ≠ 0}, v k.1 * v k.1 = 1
    have h1 := hfull.1
    simpa only [gramR, hvh] using h1
end
end GroupApproximation.TwoTapes
end

/- ## CovSet -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]

def fullSet (d : ℕ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C.PosSemidef ∧ (∀ p q : Vx d, C q.swap p.swap = C p q) ∧
    (∀ a b, ∑ c, C (c, b) (c, a) = (1 : Mat d) a b) ∧
    ∀ a b, ∑ c, C (a, c) (b, c) = (1 : Mat d) a b}

def dispMat (u : UMat d) : Matrix (Vx d) (Vx d) ℂ := Lm (u : Mat d) * Rm (u : Mat d)ᴴ - 1

def enC (g : σ → UMat d) (C : Matrix (Vx d) (Vx d) ℂ) : ℝ := ∑ s, rcost (dispMat (g s)) C 0 0

def covSet (g : σ → UMat d) (α : ℝ) : Set (Matrix (Vx d) (Vx d) ℂ) :=
  {C | C ∈ fullSet d ∧ enC g C ≤ d * α ^ 2}

theorem mem_fullSet {X : ι → Mat d} : cov X ∈ fullSet d ↔ LSym X ∧ Full X := by
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · change cov (ladj X) = cov X
      ext p q; rw [cov_ladj]; exact h1 p q
    · ext a b; rw [gramR_eq_cov]; exact h2 a b
    · ext a b; rw [gramL_eq_cov]; exact h3 a b
  · rintro ⟨h1, h2, h3⟩
    have h1' : cov (ladj X) = cov X := h1
    refine ⟨cov_posSemidef X, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
    · rw [← cov_ladj, h1']
    · rw [← gramR_eq_cov, h2]
    · rw [← gramL_eq_cov, h3]

theorem enC_cov (g : σ → UMat d) (X : ι → Mat d) : enC g (cov X) = d * esq g X := by
  rw [enC, esq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rcost, sub_zero, zero_mul, add_zero, ← fsq_mul_col, ← sum_fsq_eq, ← fsq_col]
  congr 1
  rw [dispMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Rm_mul_col, Lm_mul_col]
  ext p i
  simp only [Matrix.sub_apply, colMat_apply, Pi.sub_apply, lconj, Matrix.mul_assoc]

theorem good_iff {g : σ → UMat d} {α : ℝ} (hα : 0 ≤ α) {X : ι → Mat d} :
    Good g α X ↔ cov X ∈ covSet g α := by
  have key : energy g X ≤ α ↔ enC g (cov X) ≤ d * α ^ 2 := by
    rw [enC_cov, energy, Real.sqrt_le_left hα]
    constructor
    · exact fun h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
    · intro h
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have : esq g X = 0 := by simp [esq, lsq, msq]
        rw [this]; positivity
      · exact le_of_mul_le_mul_left h (by exact_mod_cast hd)
  rw [covSet, Set.mem_ofPred_eq, mem_fullSet, ← key]
  exact and_assoc.symm
section
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem exists_factor {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : ∃ B : Matrix n n ℂ, C = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  exact ⟨B, hB⟩
end

theorem exists_cov {C : Matrix (Vx d) (Vx d) ℂ} (hC : C.PosSemidef) :
    ∃ X : Vx d → Mat d, cov X = C := by
  obtain ⟨B, hB⟩ := exists_factor hC
  refine ⟨fun i => Matrix.of fun a b => star (B i (a, b)), ?_⟩
  ext p q
  rw [hB]
  simp [cov, Matrix.mul_apply]

theorem fullSet_rep {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ), IsOrth v a ∧ cov v = C := by
  obtain ⟨X, rfl⟩ := exists_cov hC.1
  obtain ⟨h1, h2⟩ := mem_fullSet.1 hC
  exact exists_orth h1 h2

theorem fullSet_convex (d : ℕ) : Convex ℝ (fullSet d) := by
  rintro C ⟨h1, h2, h3, h4⟩ C' ⟨h1', h2', h3', h4'⟩ s t hs ht hst
  have hst' : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  refine ⟨posSemidef_combo h1 h1' hs ht, fun p q => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, h2 p q, h2' p q]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h3 a b, h3' a b]
    rw [← add_mul, hst', one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h4 a b, h4' a b]
    rw [← add_mul, hst', one_mul]

theorem covSet_convex (g : σ → UMat d) (α : ℝ) : Convex ℝ (covSet g α) := by
  rintro C ⟨h1, h2⟩ C' ⟨h1', h2'⟩ s t hs ht hst
  refine ⟨fullSet_convex d h1 h1' hs ht hst, ?_⟩
  have h3 : enC g (s • C + t • C') = s * enC g C + t * enC g C' := by
    rw [enC, enC, enC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_affine _ _ _ _ _ hst
  rw [h3]
  calc s * enC g C + t * enC g C' ≤ s * (d * α ^ 2) + t * (d * α ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hs) (mul_le_mul_of_nonneg_left h2' ht)
    _ = d * α ^ 2 := by rw [← add_mul, hst, one_mul]

theorem isClosed_posSemidef {n : Type*} [Fintype n] :
    IsClosed {C : Matrix n n ℂ | C.PosSemidef} := by
  have e : {C : Matrix n n ℂ | C.PosSemidef}
      = {C | Cᴴ = C} ∩ ⋂ x : n → ℂ, {C | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact posSemidef_iff_dotProduct_mulVec
  rw [e]
  have h1 : IsClosed {C : Matrix n n ℂ | Cᴴ = C} :=
    isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  have h2 : ∀ x : n → ℂ, IsClosed {C : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (C *ᵥ x)} := fun x =>
    isClosed_le continuous_const (by fun_prop)
  exact h1.inter (isClosed_iInter h2)

theorem fullSet_closed (d : ℕ) : IsClosed (fullSet d) := by
  have hent : ∀ p q : Vx d, Continuous fun C : Matrix (Vx d) (Vx d) ℂ => C p q := fun p q =>
    continuous_id.matrix_elem p q
  have e : fullSet d = {C | C.PosSemidef} ∩ ((⋂ p : Vx d, ⋂ q : Vx d, {C | C q.swap p.swap = C p q}) ∩
      ((⋂ a, ⋂ b, {C | ∑ c, C (c, b) (c, a) = (1 : Mat d) a b}) ∩
        ⋂ a, ⋂ b, {C | ∑ c, C (a, c) (b, c) = (1 : Mat d) a b})) := by
    ext C
    simp only [fullSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine isClosed_posSemidef.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq (hent _ _) (hent _ _)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun c _ => hent _ _) continuous_const

theorem fullSet_bounded {C : Matrix (Vx d) (Vx d) ℂ} (hC : C ∈ fullSet d) (p q : Vx d) :
    ‖C p q‖ ≤ d := by
  obtain ⟨X, rfl⟩ := exists_cov hC.1
  have hfull := (mem_fullSet.1 hC).2
  have hent : ∀ i (r : Vx d), ‖X i r.1 r.2‖ ^ 2 ≤ fsq (X i) := fun i r =>
    (Finset.single_le_sum (f := fun b => ‖X i r.1 b‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖X i a b‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r.1))
  calc ‖cov X p q‖ ≤ ∑ i, ‖X i p.1 p.2 * star (X i q.1 q.2)‖ := norm_sum_le _ _
    _ ≤ ∑ i, fsq (X i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [hent i p, hent i q, sq_nonneg (‖X i p.1 p.2‖ - ‖X i q.1 q.2‖)]
    _ = d := hfull.sum_fsq

theorem covSet_compact (g : σ → UMat d) (α : ℝ) : IsCompact (covSet g α) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Vx d => Set.pi Set.univ fun _ : Vx d =>
      Metric.closedBall (0 : ℂ) (d : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hbox : @IsCompact (Matrix (Vx d) (Vx d) ℂ) _ (Set.pi Set.univ fun _ : Vx d =>
      Set.pi Set.univ fun _ : Vx d => Metric.closedBall (0 : ℂ) (d : ℝ)) := h1
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have hcont : Continuous fun C : Matrix (Vx d) (Vx d) ℂ => enC g C := by
      unfold enC
      exact continuous_finsetSum _ fun s _ => rcost_continuous _ _ _
    exact (fullSet_closed d).inter (isClosed_le hcont continuous_const)
  · intro C hC p _ q _
    exact mem_closedBall_zero_iff.2 (fullSet_bounded hC.1 p q)

theorem covSet_nonempty (g : σ → UMat d) {α : ℝ} (hα : 0 ≤ α) : (covSet g α).Nonempty :=
  ⟨_, (good_iff hα).1 (Good.one g hα)⟩
end
end GroupApproximation.TwoTapes
end

/- ## Minimax -/
section
namespace GroupApproximation.TwoTapes
open Filter Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem pick_side_abstract [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {P K K' : Set E} {f : E → E → ℝ} {n : ℝ} (hK : K ⊆ P) (hK' : K' ⊆ P)
    (cK : Convex ℝ K) (kK : IsCompact K) (nK : K.Nonempty)
    (cK' : Convex ℝ K') (kK' : IsCompact K') (nK' : K'.Nonempty)
    (hrec : ∀ C ∈ P, ∀ D ∈ P, f C D + f D C = n)
    (hconc : ∀ C ∈ P, ConcaveOn ℝ P (f C))
    (husc : ∀ C ∈ P, UpperSemicontinuousOn (f C) P) :
    (∃ C ∈ K, ∀ D ∈ K', f C D ≤ n / 2) ∨ (∃ D ∈ K', ∀ C ∈ K, f D C ≤ n / 2) := by
  have hlsc : ∀ D ∈ K', LowerSemicontinuousOn (fun C => f C D) K := by
    intro D hD
    rw [lowerSemicontinuousOn_iff]
    intro C hC
    rw [lowerSemicontinuousWithinAt_iff]
    intro y hy
    have h1 : f D C < n - y := by linarith [hrec C (hK hC) D (hK' hD)]
    have h2 := upperSemicontinuousWithinAt_iff.1
      (upperSemicontinuousOn_iff.1 ((husc D (hK' hD)).mono hK) C hC) (n - y) h1
    filter_upwards [h2, self_mem_nhdsWithin] with C' h3 h4
    linarith [hrec C' (hK h4) D (hK' hD)]
  have hconv : ∀ D ∈ K', ConvexOn ℝ K fun C => f C D := by
    intro D hD
    refine ⟨cK, fun C hC C' hC' s t hs ht hst => ?_⟩
    have h1 := (hconc D (hK' hD)).2 (hK hC) (hK hC') hs ht hst
    have h2 := hrec _ (hK (cK hC hC' hs ht hst)) D (hK' hD)
    have h3 := hrec C (hK hC) D (hK' hD)
    have h4 := hrec C' (hK hC') D (hK' hD)
    simp only [smul_eq_mul] at h1 ⊢
    have h5 : s * f C D + t * f C' D = n - (s * f D C + t * f D C') := by
      have e1 : f C D = n - f D C := by linarith
      have e2 : f C' D = n - f D C' := by linarith
      rw [e1, e2]
      linear_combination n * hst
    linarith
  obtain ⟨C, hC, D, hD, hsad⟩ := Sion.exists_isSaddlePointOn nK cK kK hlsc
    (fun D hD => (hconv D hD).quasiconvexOn) cK' nK' kK'
    (fun C hC => (husc C (hK hC)).mono hK')
    (fun C hC => ((hconc C (hK hC)).subset hK' cK').quasiconcaveOn)
  rcases le_or_gt (f C D) (n / 2) with h | h
  · exact Or.inl ⟨C, hC, fun D' hD' => (hsad C hC D' hD').trans h⟩
  · refine Or.inr ⟨D, hD, fun C' hC' => ?_⟩
    linarith [hsad C' hC' D hD, hrec C' (hK hC') D (hK' hD)]

theorem avg_side_abstract {ι : Type*} [Fintype ι] {P : Set E} {f : E → E → ℝ} {n : ℝ}
    (hrec : ∀ C ∈ P, ∀ D ∈ P, f C D + f D C = n)
    (hconc : ∀ C ∈ P, ConcaveOn ℝ P (f C))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {C : ι → E} (hC : ∀ i, C i ∈ P)
    {T : E} (hT : T ∈ P) :
    f (∑ i, w i • C i) T ≤ ∑ i, w i * f (C i) T := by
  have h1 := (hconc T hT).le_map_sum (t := Finset.univ) (w := w) (p := C)
    (fun i _ => hw i) hw1 (fun i _ => hC i)
  have hmem : ∑ i, w i • C i ∈ P :=
    (hconc T hT).1.sum_mem (fun i _ => hw i) hw1 (fun i _ => hC i)
  have h2 := hrec _ hmem T hT
  have h3 : ∑ i, w i * f (C i) T = n - ∑ i, w i • f T (C i) := by
    have e : ∀ i, w i * f (C i) T = w i * n - w i • f T (C i) := fun i => by
      rw [smul_eq_mul, ← hrec (C i) (hC i) T hT]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  linarith
end GroupApproximation.TwoTapes
end

/- ## PickSide -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ}
open Classical in
def covScore (C Δ : Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  if h : C ∈ fullSet d then
    letI := (fullSet_rep h).choose_spec.choose
    sc (fullSet_rep h).choose_spec.choose_spec.choose
      (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose Δ
  else 0

theorem covScore_spec {C : Matrix (Vx d) (Vx d) ℂ} (h : C ∈ fullSet d) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ),
      IsOrth v a ∧ cov v = C ∧ ∀ Δ, covScore C Δ = sc v a Δ := by
  letI := (fullSet_rep h).choose_spec.choose
  refine ⟨_, (fullSet_rep h).choose_spec.choose, _, _,
    (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose_spec.1,
    (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose_spec.2, fun Δ => ?_⟩
  exact (dif_pos h : covScore C Δ = _)

theorem pick_side {σ : Type*} [Fintype σ] (g : Bool → σ → UMat d) {α : ℝ} (hα : 0 ≤ α) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ),
      IsOrth v a ∧ Good (g s) α v ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good (g (!s)) α D → sc v a (cov D) ≤ d / 2 := by
  have hrec : ∀ C ∈ fullSet d, ∀ D ∈ fullSet d, covScore C D + covScore D C = d := by
    intro C hC D hD
    obtain ⟨μ, _, v, a, hv, hvC, hsv⟩ := covScore_spec hC
    obtain ⟨ν, _, w, b, hw, hwD, hsw⟩ := covScore_spec hD
    rw [hsv, hsw, ← hwD, ← hvC]
    exact sc_recip hv hw
  have hconc : ∀ C ∈ fullSet d, ConcaveOn ℝ (fullSet d) (covScore C) := by
    intro C hC
    obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
    have e : covScore C = sc v a := funext hsv
    rw [e]
    exact (score_concave hv.pos).subset (fun Δ hΔ => hΔ.1) (fullSet_convex d)
  have husc : ∀ C ∈ fullSet d, UpperSemicontinuousOn (covScore C) (fullSet d) := by
    intro C hC
    obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
    have e : covScore C = sc v a := funext hsv
    rw [e]
    exact (score_usc hv.pos).mono fun Δ hΔ => hΔ.1
  have hwin : ∀ s : Bool, (∃ C ∈ covSet (g s) α, ∀ D ∈ covSet (g (!s)) α, covScore C D ≤ (d : ℝ) / 2) →
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧ Good (g s) α v ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good (g (!s)) α D → sc v a (cov D) ≤ d / 2 := by
    rintro s ⟨C, hC, hCD⟩
    obtain ⟨ι, hι, v, a, hv, hvC, hsv⟩ := covScore_spec hC.1
    refine ⟨ι, hι, v, a, hv, (good_iff hα).2 (by rw [hvC]; exact hC), fun D hD => ?_⟩
    rw [← hsv]
    exact hCD _ ((good_iff hα).1 hD)
  rcases pick_side_abstract (P := fullSet d) (K := covSet (g true) α) (K' := covSet (g false) α)
    (f := covScore) (n := (d : ℝ)) (fun C hC => hC.1) (fun C hC => hC.1)
    (covSet_convex _ _) (covSet_compact _ _) (covSet_nonempty _ hα)
    (covSet_convex _ _) (covSet_compact _ _) (covSet_nonempty _ hα) hrec hconc husc with h | h
  · exact ⟨true, hwin true h⟩
  · exact ⟨false, hwin false h⟩
end
end GroupApproximation.TwoTapes
end

/- ## DropRoom -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes
noncomputable section
variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def wcat (c : κ → ℝ) (X : κ → ι → Mat d) : κ × ι → Mat d := lcat fun k => c k • X k

theorem cov_wcat (c : κ → ℝ) (X : κ → ι → Mat d) :
    cov (wcat c X) = ∑ k, (c k ^ 2) • cov (X k) := by
  rw [wcat, cov_lcat]
  exact Finset.sum_congr rfl fun k _ => cov_rsmul _ _

def dropAmp [DecidableEq κ] (i : κ) : κ → ℝ := fun j =>
  if j = i then 0 else (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹

theorem dropAmp_self [DecidableEq κ] (i : κ) : dropAmp i i = 0 := if_pos rfl

theorem dropAmp_ne [DecidableEq κ] (i : κ) (j : {j : κ // j ≠ i}) :
    dropAmp i j.1 = (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹ := if_neg j.2

theorem cov_drop [DecidableEq κ] (X : κ → ι → Mat d) (i : κ) :
    cov (wcat (dropAmp i) X) = cov (lavg fun j : {j : κ // j ≠ i} => X j.1) := by
  rw [cov_wcat, lavg, cov_rsmul, cov_lcat, Finset.smul_sum,
    Fintype.sum_eq_add_sum_subtype_ne _ i, dropAmp_self]
  simp only [dropAmp_ne]
  simp

theorem card_ne_add_one [DecidableEq κ] (i : κ) :
    (Fintype.card κ : ℝ) = 1 + Fintype.card {j : κ // j ≠ i} := by
  have h1 := Fintype.sum_eq_add_sum_subtype_ne (fun _ : κ => (1 : ℝ)) i
  simpa using h1

theorem full_drop [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (i : κ)
    (hκ : 1 < Fintype.card κ) : Full (wcat (dropAmp i) X) := by
  have hne : Nonempty {j : κ // j ≠ i} := by
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hκ i
    exact ⟨⟨j, hj⟩⟩
  have h1 : Full (lavg fun j : {j : κ // j ≠ i} => X j.1) := Full.lavg fun j => hX j.1
  exact ⟨(gramR_congr (cov_drop X i)).trans h1.1, (gramL_congr (cov_drop X i)).trans h1.2⟩

theorem amp_bound {q c b : ℝ} (hq : 0 < q) (hc : c = (√(1 + q))⁻¹) (hb : b = (√q)⁻¹) :
    c ^ 2 + q * (c - b) ^ 2 ≤ 2 / (1 + q) := by
  have h1 : c ^ 2 = 1 / (1 + q) := by
    rw [hc, inv_pow, Real.sq_sqrt (by linarith), one_div]
  have h2 : q * b ^ 2 = 1 := by
    rw [hb, inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have h3 : (1 + q) * c ^ 2 = 1 := by
    rw [h1]; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcb : c ≤ b := by
    rw [hc, hb]
    exact inv_anti₀ (Real.sqrt_pos.2 hq) (Real.sqrt_le_sqrt (by linarith))
  have h4 : q * c * c ≤ q * c * b := mul_le_mul_of_nonneg_left hcb (mul_nonneg hq.le hc0)
  have h5 : 2 / (1 + q) = 2 * c ^ 2 := by rw [h1]; ring
  rw [h5]
  nlinarith

theorem lnorm_drop_le [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (i : κ)
    (hκ : 1 < Fintype.card κ) :
    lnorm (lavg X - wcat (dropAmp i) X) ≤ √(2 / Fintype.card κ) := by
  set c : ℝ := (√(Fintype.card κ : ℝ))⁻¹ with hc
  have e : lavg X - wcat (dropAmp i) X = lcat fun k => (c - dropAmp i k) • X k := by
    ext p : 1
    simp only [lavg, wcat, lcat, Pi.sub_apply, Pi.smul_apply, sub_smul, ← hc]
  have hcard := card_ne_add_one i
  have hq : (0 : ℝ) < Fintype.card {j : κ // j ≠ i} := by
    have : (1 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
    linarith
  rw [lnorm, e, lsq_lcat]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k, lsq ((c - dropAmp i k) • X k) ≤ ∑ k, (c - dropAmp i k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [lsq_rsmul]
        exact mul_le_of_le_one_right (sq_nonneg _) (hX k).lsq_le
    _ = c ^ 2 + Fintype.card {j : κ // j ≠ i} *
          (c - (√(Fintype.card {j : κ // j ≠ i} : ℝ))⁻¹) ^ 2 := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i, dropAmp_self, sub_zero]
        simp only [dropAmp_ne]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 / (1 + Fintype.card {j : κ // j ≠ i}) :=
        amp_bound hq (by rw [hc, hcard]) rfl
    _ = 2 / Fintype.card κ := by rw [hcard]

theorem lnorm_testList_sub_le {Y Y' : ι → Mat d} (hY : Full Y) (hY' : Full Y') (B : UMat d) :
    lnorm (testList Y B - testList Y' B) ≤ 3 * lnorm (Y - Y') := by
  have hr := lnorm_nonneg (Y - Y')
  have h2 := lnorm_lmul_sub_le (X := Y) (Y' := Y') hY'.bdd hY.bdd
  have h3 := lnorm_lmul_sub_le (X := lmul Y Y) (Y' := Y') (hY'.lmul hY').bdd hY.bdd
  have hQ := Full.pairQ B
  have h4 := lnorm_lmul_sub_le (X := Y) (Y' := pairQ B) hY'.bdd hQ.bdd
  have h5 := lnorm_lmul_sub_le (X := lmul Y (pairQ B)) (Y' := Y') (hY'.lmul hQ).bdd hY.bdd
  rw [sub_self, lnorm_zero, add_zero] at h4
  exact lnorm_lmix4_sub_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem cov_testList_congr {Y : ι → Mat d} {Y' : κ → Mat d} (h : cov Y = cov Y') (B : UMat d) :
    cov (testList Y B) = cov (testList Y' B) := by
  have h2 := cov_lmul_congr h h
  have h3 := cov_lmul_congr h2 h
  have h4 := cov_lmul_congr (cov_lmul_congr h (rfl : cov (pairQ B) = cov (pairQ B))) h
  simp only [testList, lmix4, cov_rsmul, cov_sum, h, h2, h3, h4]

theorem drop_close [DecidableEq κ] {X : κ → ι → Mat d} (hX : ∀ k, Full (X k)) (B : UMat d)
    (i : κ) (hκ : 1 < Fintype.card κ) :
    lnorm (testList (lavg X) B - testList (wcat (dropAmp i) X) B)
      ≤ 3 * √(2 / Fintype.card κ) := by
  have hne : Nonempty κ := ⟨i⟩
  exact (lnorm_testList_sub_le (Full.lavg hX) (full_drop hX i hκ) B).trans
    (mul_le_mul_of_nonneg_left (lnorm_drop_le hX i hκ) (by norm_num))
end
end GroupApproximation.TwoTapes
end

/- ## Lipschitz -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {k h c ι : Type*} [Fintype k] [Fintype h] [Fintype c] [Fintype ι] [DecidableEq h]
omit [DecidableEq h] in
theorem quad_eq_fsq (G : Matrix k h ℂ) (D : Matrix h c ℂ) :
    (trace (G * (D * Dᴴ) * Gᴴ)).re = fsq (G * D) := by
  rw [fsq_eq_ip, ip_eq_trace', conjTranspose_mul]
  simp only [Matrix.mul_assoc]
omit [DecidableEq h] in
theorem ip_sub_right (A B C : Matrix k h ℂ) : ip A (B - C) = ip A B - ip A C := by
  simp [ip, Matrix.mul_sub, trace_sub]

theorem score_le_fsq {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) (D : Matrix h c ℂ) : score R a (D * Dᴴ) ≤ fsq D := by
  refine (score_le (posSemidef_self_mul_conjTranspose D) ha (fun _ => 0)).trans_eq ?_
  simp only [rcost, sub_zero, quad_eq_fsq, fsq_zero, mul_zero, add_zero]
  exact sum_fsq_mul_left R hR D

theorem residual_bound {R F : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {D : Matrix h c ℂ}
    (hF : ∀ i, (R i - F i) * (D * Dᴴ) = (a i : ℂ) • F i) :
    fsq ((∑ i, (R i - F i)ᴴ * (R i - F i)) * D) ≤ ∑ i, fsq ((R i - F i) * D) := by
  set P := ∑ i, (R i - F i)ᴴ * (R i - F i) with hP
  have hPpsd : P.PosSemidef := posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _
  have h1 : fsq (P * D) = ∑ i, ip ((R i - F i) * D) ((R i - F i) * (P * D)) := by
    have e : P * D = ∑ i, (R i - F i)ᴴ * ((R i - F i) * D) := by
      rw [hP, Matrix.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Matrix.mul_assoc _ _ _
    calc fsq (P * D) = ip (P * D) (P * D) := fsq_eq_ip _
      _ = ip (P * D) (∑ i, (R i - F i)ᴴ * ((R i - F i) * D)) := by rw [← e]
      _ = ∑ i, ip (P * D) ((R i - F i)ᴴ * ((R i - F i) * D)) := ip_sum_right _ _
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [← ip_mul_left, ip_comm]
  have h2 : ∀ i, 0 ≤ ip ((R i - F i) * D) (F i * (P * D)) := fun i => by
    have e : F i * (P * D) * ((R i - F i) * D)ᴴ = (a i : ℂ) • (F i * P * (F i)ᴴ) := by
      have e1 : D * ((R i - F i) * D)ᴴ = ((R i - F i) * (D * Dᴴ))ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc F i * (P * D) * ((R i - F i) * D)ᴴ = F i * P * (D * ((R i - F i) * D)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [e1, hF, conjTranspose_smul, Matrix.mul_smul]
            simp
    rw [ip_eq_trace', e, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (ha i).le (trace_quad_nonneg hPpsd _)
  have h3 : 2 * fsq (P * D) ≤ ∑ i, fsq ((R i - F i) * D) + fsq (P * D) := by
    calc 2 * fsq (P * D) ≤ ∑ i, 2 * ip ((R i - F i) * D) (R i * (P * D)) := by
          rw [h1, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Matrix.sub_mul (R i) (F i) (P * D), ip_sub_right]
          linarith [h2 i]
      _ ≤ ∑ i, (fsq ((R i - F i) * D) + fsq (R i * (P * D))) :=
          Finset.sum_le_sum fun i _ => two_ip_le _ _
      _ = _ := by rw [Finset.sum_add_distrib, sum_fsq_mul_left R hR]
  linarith

theorem score_step {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {n : ℝ} {D : Matrix h c ℂ} (hD : fsq D ≤ n) (E : Matrix h c ℂ) :
    score R a ((D + E) * (D + E)ᴴ) ≤ score R a (D * Dᴴ) + 2 * √n * √(fsq E)
      + (∑ i, (2 * fsq (R i) + 2 * (n / a i))) * fsq E := by
  set F := fun i => rfit (R i) (D * Dᴴ) (a i) with hFdef
  have hpsd := posSemidef_self_mul_conjTranspose D
  have hF : ∀ i, (R i - F i) * (D * Dᴴ) = (a i : ℂ) • F i := fun i => rfit_normal hpsd (ha i)
  set P := ∑ i, (R i - F i)ᴴ * (R i - F i) with hP
  have hscore : score R a (D * Dᴴ) = ∑ i, (fsq ((R i - F i) * D) + a i * fsq (F i)) := by
    rw [score_eq hpsd ha hF]
    simp only [rcost, quad_eq_fsq]
  have hle := (score_le_fsq hR ha D).trans hD
  have hterm : ∀ i, fsq ((R i - F i) * D) + a i * fsq (F i) ≤ n := fun i => by
    refine le_trans ?_ hle
    rw [hscore]
    exact Finset.single_le_sum (f := fun i => fsq ((R i - F i) * D) + a i * fsq (F i))
      (fun j _ => add_nonneg (fsq_nonneg _) (mul_nonneg (ha j).le (fsq_nonneg _)))
      (Finset.mem_univ i)
  have hres : fsq (P * D) ≤ n := by
    refine (residual_bound hR ha hF).trans (le_trans ?_ hle)
    rw [hscore]
    exact Finset.sum_le_sum fun i _ =>
      le_add_of_nonneg_right (mul_nonneg (ha i).le (fsq_nonneg _))
  have hcross : ∑ i, ip ((R i - F i) * D) ((R i - F i) * E) ≤ √n * √(fsq E) := by
    have e : ∑ i, ip ((R i - F i) * D) ((R i - F i) * E) = ip E (P * D) := by
      rw [hP, Matrix.sum_mul, ip_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc, ← ip_mul_left, ip_comm]
    rw [e, ip_comm]
    exact (ip_le _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hres) (Real.sqrt_nonneg _))
  have hsecond : ∀ i, fsq ((R i - F i) * E) ≤ (2 * fsq (R i) + 2 * (n / a i)) * fsq E := fun i => by
    refine (fsq_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (fsq_nonneg _))
    have h1 : fsq (F i) ≤ n / a i := by
      rw [le_div_iff₀ (ha i)]
      linarith [hterm i, fsq_nonneg ((R i - F i) * D)]
    linarith [fsq_sub_le (R i) (F i)]
  calc score R a ((D + E) * (D + E)ᴴ)
      ≤ ∑ i, rcost (R i) ((D + E) * (D + E)ᴴ) (a i) (F i) :=
        score_le (posSemidef_self_mul_conjTranspose _) ha F
    _ = ∑ i, ((fsq ((R i - F i) * D) + a i * fsq (F i))
          + 2 * ip ((R i - F i) * D) ((R i - F i) * E) + fsq ((R i - F i) * E)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rcost, quad_eq_fsq, Matrix.mul_add, fsq_add]
        ring
    _ = score R a (D * Dᴴ) + 2 * ∑ i, ip ((R i - F i) * D) ((R i - F i) * E)
          + ∑ i, fsq ((R i - F i) * E) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hscore, Finset.mul_sum]
    _ ≤ _ := by
        rw [Finset.sum_mul]
        have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsecond i
        linarith

theorem fsq_segment (E B : Matrix h c ℂ) (s : ℝ) :
    fsq (E + (s : ℂ) • B) = (1 - s) * fsq E + s * fsq (E + B) - s * (1 - s) * fsq B := by
  have h1 : fsq ((s : ℂ) • B) = s ^ 2 * fsq B := by
    rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [fsq_add, fsq_add, ip_smul_right, h1]
  ring

theorem score_lip {R : ι → Matrix k h ℂ} {a : ι → ℝ} (hR : ∑ i, (R i)ᴴ * R i = 1)
    (ha : ∀ i, 0 < a i) {n : ℝ} {D E : Matrix h c ℂ} (hD : fsq D ≤ n) (hE : fsq E ≤ n) :
    score R a (D * Dᴴ) ≤ score R a (E * Eᴴ) + 2 * √n * √(fsq (D - E)) := by
  set B := D - E with hB
  set M := ∑ i, (2 * fsq (R i) + 2 * (n / a i)) with hM
  have hn : 0 ≤ n := (fsq_nonneg D).trans hD
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by
    have := div_nonneg hn (ha i).le
    linarith [fsq_nonneg (R i)]
  have hEB : E + B = D := by rw [hB]; abel
  have key : ∀ q : ℕ, 0 < q →
      score R a (D * Dᴴ) ≤ score R a (E * Eᴴ) + 2 * √n * √(fsq B) + M * fsq B / q := by
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hstep : ∀ j : ℕ, j ≤ q →
        score R a ((E + ((j / q : ℝ) : ℂ) • B) * (E + ((j / q : ℝ) : ℂ) • B)ᴴ)
          ≤ score R a (E * Eᴴ) + j * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j ≤ q := by omega
        have hs0 : (0 : ℝ) ≤ j / q := by positivity
        have hs1 : (j / q : ℝ) ≤ 1 := by
          rw [div_le_one hq']; exact_mod_cast hj'
        have hball : fsq (E + ((j / q : ℝ) : ℂ) • B) ≤ n := by
          rw [fsq_segment, hEB]
          have h1 : 0 ≤ (j / q : ℝ) * (1 - j / q) * fsq B :=
            mul_nonneg (mul_nonneg hs0 (by linarith)) (fsq_nonneg _)
          have h2 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 1 - j / q)
          have h3 := mul_le_mul_of_nonneg_left hD hs0
          linarith
        have e1 : E + (((j + 1 : ℕ) / q : ℝ) : ℂ) • B
            = (E + ((j / q : ℝ) : ℂ) • B) + ((1 / q : ℝ) : ℂ) • B := by
          rw [add_assoc, ← add_smul]
          congr 2
          push_cast
          ring
        have e2 : fsq (((1 / q : ℝ) : ℂ) • B) = fsq B / q ^ 2 := by
          rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          ring
        have e3 : √(fsq B / (q : ℝ) ^ 2) = √(fsq B) / q := by
          rw [Real.sqrt_div (fsq_nonneg _), Real.sqrt_sq hq'.le]
        have h4 := score_step hR ha hball (((1 / q : ℝ) : ℂ) • B)
        rw [← e1, e2, e3, ← hM] at h4
        have h5 := ih hj'
        have h6 : ((j + 1 : ℕ) : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
            = j * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
              + (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2)) := by
          push_cast
          ring
        rw [h6]
        linarith
    have h6 := hstep q le_rfl
    rw [div_self hq'.ne', Complex.ofReal_one, one_smul, hEB] at h6
    have h7 : (q : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
        = 2 * √n * √(fsq B) + M * fsq B / q := by
      have h8 : (q : ℝ) * (q : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hq'.ne'
      have e1 : (q : ℝ) * (√(fsq B) / q) = √(fsq B) := by
        rw [div_eq_mul_inv, mul_left_comm, h8, mul_one]
      have e2 : (q : ℝ) * (fsq B / q ^ 2) = fsq B / q := by
        calc (q : ℝ) * (fsq B / q ^ 2) = (q * (q : ℝ)⁻¹) * (fsq B * (q : ℝ)⁻¹) := by
              rw [div_eq_mul_inv, ← inv_pow]; ring
          _ = fsq B / q := by rw [h8, one_mul, ← div_eq_mul_inv]
      calc (q : ℝ) * (2 * √n * (√(fsq B) / q) + M * (fsq B / q ^ 2))
          = 2 * √n * (q * (√(fsq B) / q)) + M * (q * (fsq B / q ^ 2)) := by ring
        _ = 2 * √n * √(fsq B) + M * fsq B / q := by rw [e1, e2, mul_div_assoc]
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 ≤ M * fsq B := mul_nonneg hM0 (fsq_nonneg _)
  obtain ⟨q, hq⟩ := exists_nat_gt (M * fsq B / ε)
  have hq0 : (0 : ℝ) < q := (div_nonneg hC hε.le).trans_lt hq
  have h8 : M * fsq B / q ≤ ε := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hq
    linarith
  have h9 := key q (by exact_mod_cast hq0)
  linarith
end
end GroupApproximation.TwoTapes
end

/- ## Hide -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
section general
variable {d : ℕ} {ι μ ν τ : Type*} [Fintype ι] [Fintype μ] [Fintype ν] [Fintype τ]

theorem comm_mul_col (U : Mat d) (Z : ι → Mat d) :
    (Lm U - Rm U) * colMat Z = colMat fun i => U * Z i - Z i * U := by
  rw [Matrix.sub_mul, Lm_mul_col, Rm_mul_col]
  ext p i
  simp only [Matrix.sub_apply, colMat_apply]

theorem sum_comm_le {v : ι → Mat d} {Y : μ → Mat d} (h : cov v = cov Y) (U : Mat d) {ε : ℝ}
    (hY : lnorm (fun p => U * Y p - Y p * U) ≤ ε) :
    ∑ i, fsq (U * v i - v i * U) ≤ ε ^ 2 * d := by
  calc ∑ i, fsq (U * v i - v i * U) = fsq ((Lm U - Rm U) * colMat v) := by
        rw [comm_mul_col, fsq_col]
    _ = fsq ((Lm U - Rm U) * colMat Y) := fsq_mul_col_congr _ h
    _ = d * lnorm (fun p => U * Y p - Y p * U) ^ 2 := by
        rw [comm_mul_col, fsq_col, sum_fsq_eq, lnorm_sq]
    _ ≤ d * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lnorm_nonneg _) hY 2) (Nat.cast_nonneg d)
    _ = ε ^ 2 * d := mul_comm _ _

theorem lnorm_comm_lavg_le {X : μ → ι → Mat d} (U : Mat d) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, lnorm (fun i => U * X k i - X k i * U) ≤ ε) :
    lnorm (fun p => U * lavg X p - lavg X p * U) ≤ ε := by
  have e : (fun p => U * lavg X p - lavg X p * U)
      = (lavg fun k i => U * X k i) - lavg fun k i => X k i * U := by
    funext p
    simp only [lavg, lcat, Pi.sub_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact lnorm_lavg_sub_le hε fun k => h k

theorem sc_lip {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {D E : μ → Mat d} (hD : Full D)
    (hE : Full E) : sc v a (cov D) ≤ sc v a (cov E) + 2 * d * lnorm (D - E) := by
  have h1 := score_lip (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (n := (d : ℝ)) (D := colMat D) (E := colMat E)
    (by rw [fsq_col]; exact hD.sum_fsq.le) (by rw [fsq_col]; exact hE.sum_fsq.le)
  have h2 : fsq (colMat D - colMat E) = d * lnorm (D - E) ^ 2 := by
    rw [show colMat D - colMat E = colMat (D - E) from rfl, fsq_col, sum_fsq_eq, lnorm_sq]
  have h3 : 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E)) = 2 * d * lnorm (D - E) := by
    have h4 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
    calc 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E))
        = 2 * (√(d : ℝ) * √(d : ℝ)) * lnorm (D - E) := by ring
      _ = 2 * d * lnorm (D - E) := by rw [h4]
  rw [h2, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg _), h3, ← cov_eq,
    ← cov_eq] at h1
  exact h1

theorem cov_lavg (X : μ → ι → Mat d) :
    cov (lavg X) = ∑ k, (Fintype.card μ : ℝ)⁻¹ • cov (X k) := by
  rw [lavg, cov_rsmul, inv_sqrt_card_sq, cov_lcat, Finset.smul_sum]

theorem sc_lavg_le [Nonempty μ] {X : μ → ι → Mat d} {a : ι → ℝ} (hX : ∀ k, IsOrth (X k) a)
    {v : ν → Mat d} {b : ν → ℝ} (hv : IsOrth v b) (hvX : cov v = cov (lavg X))
    {w : τ → Mat d} {c : τ → ℝ} (hw : IsOrth w c) {r : ℝ}
    (h : ∀ k, sc (X k) a (cov w) ≤ r) : sc v b (cov w) ≤ r := by
  have hc : (0 : ℝ) < Fintype.card μ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∀ t : ℝ, ∑ _k : μ, (Fintype.card μ : ℝ)⁻¹ * t = t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc.ne']
  have hone : ∑ _k : μ, (Fintype.card μ : ℝ)⁻¹ = 1 := by
    have h0 := hsum 1
    simp only [mul_one] at h0
    exact h0
  have h1 : ∀ k, (d : ℝ) - r ≤ sc w c (cov (X k)) := fun k => by
    linarith [sc_recip (hX k) hw, h k]
  have h2 := (score_concave (R := fun i => Rm (w i)) hw.pos).le_map_sum (t := Finset.univ)
    (w := fun _ : μ => (Fintype.card μ : ℝ)⁻¹) (p := fun k => cov (X k))
    (fun _ _ => inv_nonneg.2 hc.le) hone fun k _ => cov_posSemidef (X k)
  simp only [smul_eq_mul] at h2
  have h3 : (d : ℝ) - r ≤ sc w c (cov v) := by
    rw [hvX, cov_lavg]
    refine le_trans ?_ h2
    rw [← hsum ((d : ℝ) - r)]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (inv_nonneg.2 hc.le)
  linarith [sc_recip hv hw]
end general
variable {d m : ℕ} {ε κ : ℝ}

theorem sc_room_le (R : Rooms d m ε κ) (hm : 2 ≤ m) {s : Bool} {ι : Type} [Fintype ι]
    {x : ι → Mat d} {a : ι → ℝ} (hx : IsOrth x a) (hxG : Good (R.gen s) R.α x)
    (hwin : ∀ (μ : Type) [Fintype μ] (D : μ → Mat d), Good (R.gen (!s)) R.α D →
      sc x a (cov D) ≤ d / 2) (j : Fin m) :
    sc (lconj (R.p s j) x) a (cov (testList (lavg fun k => lconj (R.p s k) x) (R.B s)))
      ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  have hX : ∀ k, Full (lconj (R.p s k) x) := fun k => hx.full.lconj _
  have hcard : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  haveI : Nonempty (Fin m) := ⟨j⟩
  haveI : Nonempty {k : Fin m // k ≠ j} := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hcard j
    exact ⟨⟨k, hk⟩⟩
  have hYf : Full (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    Full.lavg fun k => hX k.1
  have hYs : LSym (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    LSym.lavg fun k => hxG.1.lconj _
  have h1 := sc_lip (hx.lconj (R.p s j)) ((Full.lavg hX).testList (R.B s))
    ((full_drop hX j hcard).testList (R.B s))
  have h2 := drop_close hX (R.B s) j hcard
  have h3 : cov (testList (wcat (dropAmp j) fun k => lconj (R.p s k) x) (R.B s))
      = cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)) :=
    cov_testList_congr (cov_drop (fun k => lconj (R.p s k) x) j) (R.B s)
  obtain ⟨μ, iμ, E, D, hE, hD, hED⟩ := R.leave s x hxG j
  obtain ⟨ν, iν, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  have h4 : sc (lconj (R.p s j) x) a
      (cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)))
        = sc x a (cov E) := by
    have h5 := sc_lconj (hx.lconj (R.p s j)) hw (R.p s j)⁻¹
    rw [lconj_inv_lconj, cov_lconj_congr _ hwY, hwY] at h5
    rw [hE]
    exact h5.symm
  have hEf : Full E := by
    have h5 := (hYf.testList (R.B s)).lconj (R.p s j)⁻¹
    exact ⟨(gramR_congr hE).trans h5.1, (gramL_congr hE).trans h5.2⟩
  have h6 := sc_lip hx hEf hD.2.1
  have h7 := hwin μ D hD
  have hd : (0 : ℝ) ≤ 2 * d := mul_nonneg zero_le_two (Nat.cast_nonneg d)
  have h8 := mul_le_mul_of_nonneg_left h2 hd
  have h9 := mul_le_mul_of_nonneg_left hED hd
  rw [h3, h4] at h1
  rw [Fintype.card_fin] at h8
  linarith

theorem hide (R : Rooms d m ε κ) (hm : 2 ≤ m) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧
      ∑ i, fsq ((R.H s : Mat d) * v i - v i * (R.H s : Mat d)) ≤ ε ^ 2 * d ∧
      ∑ i, fsq ((R.B s : Mat d) * v i - v i * (R.B s : Mat d)) ≤ ε ^ 2 * d ∧
      sc v a (cov (testList v (R.B s))) ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  obtain ⟨s, ι, iι, x, a, hx, hxG, hwin⟩ := pick_side R.gen R.hα
  have j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Fin m) := ⟨j₀⟩
  have hX : ∀ k, IsOrth (lconj (R.p s k) x) a := fun k => hx.lconj _
  have hYs : LSym (lavg fun k => lconj (R.p s k) x) := LSym.lavg fun k => hxG.1.lconj _
  have hYf : Full (lavg fun k => lconj (R.p s k) x) := Full.lavg fun k => (hX k).full
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (R.commH s x hxG j₀)
  obtain ⟨ν, iν, v, b, hv, hvY⟩ := exists_orth hYs hYf
  obtain ⟨τ, iτ, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  refine ⟨s, ν, iν, v, b, hv, ?_, ?_, ?_⟩
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commH s x hxG k)
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commB s x hxG k)
  · rw [cov_testList_congr hvY (R.B s), ← hwY]
    refine sc_lavg_le hX hv hvY hw fun k => ?_
    rw [hwY]
    exact sc_room_le R hm hx hxG (fun μ _ D hD => hwin D hD) k
end
end GroupApproximation.TwoTapes
end

/- ## Complete -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes
noncomputable section
variable {d : ℕ} {σ ι : Type*} [Fintype σ] [Fintype ι]

theorem exists_sqrt {N : Mat d} (hN : N.IsHermitian) {η : ℝ} (hη : 0 ≤ η) (h : (N - (η : ℂ) • 1).PosSemidef) :
    ∃ P : Mat d, Pᴴ = P ∧ P * P = N ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  set U : Mat d := (hN.eigenvectorUnitary : Mat d) with hU
  have hUU : U * Uᴴ = 1 := coe_mul_conjTranspose hN.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := coe_conjTranspose_mul hN.eigenvectorUnitary
  have hspec : N = U * diagonal (fun i => (hN.eigenvalues i : ℂ)) * Uᴴ := hN.spectral_theorem
  have hev : ∀ i, η ≤ hN.eigenvalues i := by
    intro i
    have h1 := h.conjTranspose_mul_mul_same U
    have h2 : Uᴴ * (N - (η : ℂ) • 1) * U = diagonal (fun i => ((hN.eigenvalues i - η : ℝ) : ℂ)) := by
      have : Uᴴ * N * U = diagonal (fun i => (hN.eigenvalues i : ℂ)) := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
        rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, this, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hUU',
        smul_one_eq_diagonal, diagonal_sub]
      congr 1; ext i; push_cast; rfl
    rw [h2] at h1
    have h3 := posSemidef_diagonal_iff.1 h1 i
    have h4 : (0 : ℝ) ≤ hN.eigenvalues i - η := by exact_mod_cast h3
    linarith
  refine ⟨U * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_, ?_, ?_⟩
  · have : (diagonal fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ))ᴴ = diagonal fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ) := by
      rw [diagonal_conjTranspose]; congr 1; ext i; simp
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, this, Matrix.mul_assoc]
  · conv_rhs => rw [hspec]
    have : diagonal (fun i => (hN.eigenvalues i : ℂ)) = diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ))
        * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη.trans (hev i))]
    rw [this]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
  · have : U * diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) * Uᴴ - ((√η : ℝ) : ℂ) • 1
        = U * diagonal (fun i => ((√(hN.eigenvalues i) - √η : ℝ) : ℂ)) * Uᴴ := by
      have e : diagonal (fun i => ((√(hN.eigenvalues i) - √η : ℝ) : ℂ))
          = diagonal (fun i => ((√(hN.eigenvalues i) : ℝ) : ℂ)) - ((√η : ℝ) : ℂ) • 1 := by
        rw [smul_one_eq_diagonal, diagonal_sub]; congr 1; ext i; push_cast; rfl
      rw [e, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hUU]
    rw [this]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.2 fun i => ?_) U
    have : (0 : ℝ) ≤ √(hN.eigenvalues i) - √η := sub_nonneg.2 (Real.sqrt_le_sqrt (hev i))
    exact_mod_cast this

theorem msq_sqrt_sub_le {P R : Mat d} {t : ℝ} (hP : Pᴴ = P) (hR : Rᴴ = R)
    (hPt : (P - (t : ℂ) • 1).PosSemidef) (hRt : (R - (t : ℂ) • 1).PosSemidef) (ht : 0 ≤ t) :
    (2 * t) ^ 2 * msq (P - R) ≤ msq (P * P - R * R) := by
  obtain ⟨X, hX⟩ : ∃ X, X = P - R := ⟨_, rfl⟩
  rw [← hX]
  have hXh : Xᴴ = X := by rw [hX, conjTranspose_sub, hP, hR]
  have e : P * P - R * R = P * X + X * R := by rw [hX]; noncomm_ring
  have h1 : t * msq X ≤ ntr (X * (P * X)) := by
    have := ntr_nonneg (hPt.conjTranspose_mul_mul_same X)
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, hXh, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at this
    have h2 : ntr ((t : ℂ) • (X * X)) = t * msq X := by
      rw [msq_eq_ntr, hXh, show ((t : ℂ) • (X * X)) = t • (X * X) by ext; simp, map_smul, smul_eq_mul]
    rw [h2, Matrix.mul_assoc] at this; linarith
  have h2 : t * msq X ≤ ntr (X * (X * R)) := by
    have := ntr_nonneg (hRt.mul_mul_conjTranspose_same X)
    rw [Matrix.mul_sub, Matrix.sub_mul, map_sub, hXh, mul_smul_comm, Matrix.mul_one, smul_mul_assoc] at this
    have h2 : ntr ((t : ℂ) • (X * X)) = t * msq X := by
      rw [msq_eq_ntr, hXh, show ((t : ℂ) • (X * X)) = t • (X * X) by ext; simp, map_smul, smul_eq_mul]
    rw [h2, ntr_mul_comm] at this; linarith
  have h3 : 2 * t * msq X ≤ ntr (X * (P * P - R * R)) := by rw [e, Matrix.mul_add, map_add]; linarith
  have h4 : ∀ Y : Mat d, Yᴴ = Y → 2 * (2 * t) * ntr (X * Y) ≤ (2 * t) ^ 2 * msq X + msq Y := by
    intro Y hY
    have h5 := msq_nonneg (((2 * t : ℝ) : ℂ) • X - Y)
    have h6 : msq (((2 * t : ℝ) : ℂ) • X - Y) = (2 * t) ^ 2 * msq X - 2 * (2 * t) * ntr (X * Y) + msq Y := by
      have h7 : ((2 * t : ℝ) : ℂ) • X = (2 * t) • X := by ext; simp
      rw [h7, msq_eq_ntr, conjTranspose_sub, conjTranspose_smul, hXh, hY, star_trivial, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, map_sub, map_sub, map_sub, smul_mul_smul_comm, map_smul, smul_mul_assoc, map_smul, mul_smul_comm,
        map_smul, ntr_mul_comm Y X, msq_eq_ntr X, msq_eq_ntr Y, hXh, hY]
      simp only [smul_eq_mul]; ring
    rw [h6] at h5; linarith
  have h5 := h4 (P * P - R * R) (by simp [conjTranspose_sub, conjTranspose_mul, hP, hR])
  nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * (2 * t) by positivity)]

theorem lnorm_unit_sq (x : Mat d) : lsq (fun _ : Unit => x) = msq x := by simp [lsq]

theorem rsmul_eq (c : ℝ) (x : Mat d) : c • x = (c : ℂ) • x := by ext; simp

theorem ntr_conjTranspose (x : Mat d) : ntr xᴴ = ntr x := by
  rw [ntr_apply, trace_conjTranspose, Complex.star_def, Complex.conj_re, ntr_apply]

theorem two_ntr_le (x y : Mat d) : 2 * ntr (xᴴ * y) ≤ msq x + msq y := by
  have h1 := msq_nonneg (x - y)
  have h2 : ntr (yᴴ * x) = ntr (xᴴ * y) := by
    rw [← ntr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : msq (x - y) = msq x + msq y - 2 * ntr (xᴴ * y) := by
    rw [msq_eq_ntr, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, map_sub, map_sub, map_sub, h2,
      msq_eq_ntr x, msq_eq_ntr y]; ring
  linarith

theorem msq_sum_mul_le {A : ι → Mat d} (B : ι → Mat d) (hA : (1 - gramR A).PosSemidef) :
    msq (∑ i, (A i)ᴴ * B i) ≤ lsq B := by
  set S := ∑ i, (A i)ᴴ * B i with hS
  have h1 : msq S = ∑ i, ntr ((A i * S)ᴴ * B i) := by
    rw [msq_eq_ntr]
    conv_lhs => rw [hS]
    rw [← hS, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc]
  have h2 : 2 * msq S ≤ lsq (fun i => A i * S) + lsq B := by
    rw [h1, Finset.mul_sum, lsq, lsq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => two_ntr_le _ _
  linarith [lsq_mul_right_le S hA]

theorem mnorm_gramR_sub_le {X Y : ι → Mat d} (hX : Bdd X) (hY : Bdd Y) :
    msq (gramR X - gramR Y) ≤ 4 * lsq (X - Y) := by
  have e : gramR X - gramR Y = (∑ i, (X i)ᴴ * (X - Y) i) + (∑ i, (Y i)ᴴ * (X - Y) i)ᴴ := by
    simp only [gramR, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, Pi.sub_apply, conjTranspose_sub,
      Matrix.mul_sub, Finset.sum_sub_distrib]
    abel
  have h1 := msq_sum_mul_le (X - Y) hX.1
  have h2 := msq_sum_mul_le (X - Y) hY.1
  have h3 : ∀ x y : Mat d, msq (x + y) ≤ 2 * msq x + 2 * msq y := by
    intro x y
    have h4 := two_ntr_le x y
    have h5 : ntr (yᴴ * x) = ntr (xᴴ * y) := by
      rw [← ntr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    have h6 : msq (x + y) = msq x + msq y + 2 * ntr (xᴴ * y) := by
      rw [msq_eq_ntr, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, map_add, map_add, map_add, h5,
        msq_eq_ntr x, msq_eq_ntr y]; ring
    linarith
  rw [e]
  refine (h3 _ _).trans ?_
  rw [msq_conjTranspose]; linarith

theorem exists_root {Z : ι → Mat d} (hB : Bdd Z) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ P : Mat d, Pᴴ = P ∧ P * P = 1 - (1 - η) • gramR Z ∧ (P - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
  have hη1 : 0 ≤ 1 - η := by linarith
  set N : Mat d := 1 - (1 - η) • gramR Z with hN
  have hNη : N - (η : ℂ) • 1 = (1 - η) • (1 - gramR Z) := by
    rw [hN, ← rsmul_eq, smul_sub, sub_smul (1 : ℝ) η (1 : Mat d), one_smul]; abel
  have hpos : (N - (η : ℂ) • 1).PosSemidef := by rw [hNη]; exact posSemidef_rsmul hB.1 hη1
  have hNh : N.IsHermitian := by
    have h2 : (gramR Z)ᴴ = gramR Z := by simp [gramR, conjTranspose_sum]
    rw [IsHermitian, hN, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, h2]
  exact exists_sqrt hNh h0 hpos

theorem completion_spec {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {P : Mat d}
    (hP : Pᴴ = P) (hPM : P * P = 1 - (1 - η) • gramR Z) (hPη : (P - ((√η : ℝ) : ℂ) • 1).PosSemidef) :
    Full (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) ∧ LSym (Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
      ∧ lsq (Sum.elim (√(1 - η) • Z) (fun _ : Unit => P) - Sum.elim Z 0) ≤ 1 - lsq Z + 2 * η
      ∧ ∀ u : UMat d, lsq (lconj u (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) - Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
          ≤ η⁻¹ * lsq (lconj u Z - Z) := by
  have hη1 : 0 ≤ 1 - η := by linarith
  set r := √(1 - η) with hr
  have hr2 : r ^ 2 = 1 - η := Real.sq_sqrt hη1
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrη : 1 - η ≤ r := by nlinarith
  set N : Mat d := 1 - (1 - η) • gramR Z with hN
  have hPN : P * P = N := hPM
  have hgP : gramR (fun _ : Unit => P) = N := by simp [gramR, hP, hPN]
  have hgP' : gramL (fun _ : Unit => P) = N := by simp [gramL, hP, hPN]
  refine ⟨⟨?_, ?_⟩, (hs.rsmul r).sum (LSym.herm hP), ?_, fun u => ?_⟩
  · rw [gramR_sum, gramR_rsmul, hr2, hgP, hN]; abel
  · rw [gramL_sum, gramL_rsmul, hr2, hgP', hs.gram_eq, hN]; abel
  · have e : Sum.elim (r • Z) (fun _ : Unit => P) - Sum.elim Z 0 = Sum.elim ((r - 1) • Z) fun _ : Unit => P := by
      ext (i | i) : 1
      · simp [sub_smul]
      · simp
    have h2 : lsq (fun _ : Unit => P) ≤ 1 - (1 - η) * lsq Z := by
      rw [lsq_eq_gramR, hgP, hN, map_sub, map_smul, smul_eq_mul, ← lsq_eq_gramR]; linarith [ntr_one_le (d := d)]
    rw [e, lsq_sum, lsq_rsmul]
    have h3 := lsq_nonneg Z
    have h4 := hB.lsq_le
    have h5 : (r - 1) ^ 2 * lsq Z = (2 - η - 2 * r) * lsq Z := by rw [show (r - 1) ^ 2 = 2 - η - 2 * r by nlinarith]
    rw [h5]; nlinarith
  · set L := lsq (lconj u Z - Z) with hL
    have hL0 : 0 ≤ L := lsq_nonneg _
    set R : Mat d := (u : Mat d) * P * (u : Mat d)ᴴ with hR
    have hRh : Rᴴ = R := by rw [hR]; simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP, Matrix.mul_assoc]
    have hRR : R * R = (u : Mat d) * N * (u : Mat d)ᴴ := by
      rw [hR, ← hPN]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u : Mat d)ᴴ (u : Mat d), coe_conjTranspose_mul, Matrix.one_mul]
    have hRη : (R - ((√η : ℝ) : ℂ) • 1).PosSemidef := by
      have h2 := hPη.mul_mul_conjTranspose_same (u : Mat d)
      rwa [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, coe_mul_conjTranspose] at h2
    have h2 := msq_sqrt_sub_le hRh hP hRη hPη (Real.sqrt_nonneg η)
    have h3 : R * R - P * P = -((1 - η) • (gramR (lconj u Z) - gramR Z)) := by
      rw [hRR, hPN, hN, gramR_lconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, coe_mul_conjTranspose, mul_smul_comm,
        smul_mul_assoc, smul_sub]; abel
    have h4 : msq (R * R - P * P) = (1 - η) ^ 2 * msq (gramR (lconj u Z) - gramR Z) := by
      rw [h3, ← lnorm_unit_sq, ← lnorm_unit_sq]
      rw [show (fun _ : Unit => -((1 - η) • (gramR (lconj u Z) - gramR Z)))
        = (-(1 - η)) • fun _ : Unit => gramR (lconj u Z) - gramR Z from funext fun _ => (neg_smul (1 - η) _).symm, lsq_rsmul, neg_sq]
    have h5 := mnorm_gramR_sub_le (hB.lconj u) hB
    rw [h4, mul_pow, Real.sq_sqrt h0.le] at h2
    have h6 : msq (R - P) ≤ (1 - η) ^ 2 * L / η := by
      rw [le_div_iff₀ h0]
      have h7 : (1 - η) ^ 2 * msq (gramR (lconj u Z) - gramR Z) ≤ (1 - η) ^ 2 * (4 * L) := by gcongr
      linarith
    have e : lconj u (Sum.elim (r • Z) fun _ : Unit => P) - (Sum.elim (r • Z) fun _ : Unit => P)
        = Sum.elim (r • (lconj u Z - Z)) fun _ : Unit => R - P := by
      ext (i | i) : 1
      · simp [lconj, smul_sub]
      · simp [lconj, hR]
    rw [e, lsq_sum, lsq_rsmul, hr2, lnorm_unit_sq]
    calc (1 - η) * L + msq (R - P) ≤ (1 - η) * L + (1 - η) ^ 2 * L / η := by linarith
      _ = (1 - η) * (η⁻¹ * L) := by field_simp; ring
      _ ≤ 1 * (η⁻¹ * L) := by gcongr; linarith
      _ = η⁻¹ * L := one_mul _

theorem exists_completion {Z : ι → Mat d} (hB : Bdd Z) (hs : LSym Z) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ P : Mat d, Full (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) ∧ LSym (Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
      ∧ lsq (Sum.elim (√(1 - η) • Z) (fun _ : Unit => P) - Sum.elim Z 0) ≤ 1 - lsq Z + 2 * η
      ∧ ∀ u : UMat d, lsq (lconj u (Sum.elim (√(1 - η) • Z) fun _ : Unit => P) - Sum.elim (√(1 - η) • Z) fun _ : Unit => P)
          ≤ η⁻¹ * lsq (lconj u Z - Z) := by
  obtain ⟨P, hP, hPM, hPη⟩ := exists_root hB h0.le h1
  exact ⟨P, completion_spec hB hs h0 h1 hP hPM hPη⟩
end
end GroupApproximation.TwoTapes
end

/- ## LeaveCore -/
section
open scoped ComplexOrder Matrix
open Matrix
namespace GroupApproximation.TwoTapes
noncomputable section
variable {d : ℕ} {σ ι κ τ : Type*} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ]

def mixT (Y : ι → Mat d) (Q : κ → Mat d) : ι ⊕ (ι × ι) ⊕ ((ι × ι) × ι) ⊕ ((ι × κ) × ι) → Mat d :=
  lmix4 Y (lmul Y Y) (lmul (lmul Y Y) Y) (lmul (lmul Y Q) Y)

theorem testList_eq (Y : ι → Mat d) (B : UMat d) : testList Y B = mixT Y (pairQ B) := rfl

theorem Bdd.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : Bdd Y) (hQ : Bdd Q) : Bdd (mixT Y Q) :=
  Bdd.lmix4 hY (hY.lmul hY) ((hY.lmul hY).lmul hY) ((hY.lmul hQ).lmul hY)

theorem Full.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : Full Y) (hQ : Full Q) : Full (mixT Y Q) :=
  Full.lmix4 hY (hY.lmul hY) ((hY.lmul hY).lmul hY) ((hY.lmul hQ).lmul hY)

theorem LSym.mixT {Y : ι → Mat d} {Q : κ → Mat d} (hY : LSym Y) (hQ : LSym Q) : LSym (mixT Y Q) :=
  LSym.lmix4 hY hY.mul_self (hY.mul_mul hY) (hY.mul_mul hQ)

theorem energy_mixT_le (u : σ → UMat d) {Y : ι → Mat d} {Q : κ → Mat d} (hY : Bdd Y) (hQ : Bdd Q) {r : ℝ}
    (hYr : energy u Y ≤ r) (hQr : energy u Q ≤ r) : energy u (mixT Y Q) ≤ 3 * r := by
  have hr : 0 ≤ r := (energy_nonneg u Y).trans hYr
  have h2 := energy_lmul_le u hY hY
  have h3 := energy_lmul_le u (hY.lmul hY) hY
  have h4 := energy_lmul_le u hY hQ
  have h5 := energy_lmul_le u (hY.lmul hQ) hY
  exact energy_lmix4_le u (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem lnorm_mixT_sub_le {Y Y' : ι → Mat d} {Q Q' : κ → Mat d} (hY : Bdd Y) (hY' : Bdd Y') (hQ : Bdd Q) (hQ' : Bdd Q')
    {r : ℝ} (hYr : lnorm (Y - Y') ≤ r) (hQr : lnorm (Q - Q') ≤ r) : lnorm (mixT Y Q - mixT Y' Q') ≤ 3 * r := by
  have hr : 0 ≤ r := (lnorm_nonneg _).trans hYr
  have h2 := lnorm_lmul_sub_le hY' hY (X := Y) (Y' := Y')
  have h3 := lnorm_lmul_sub_le (hY'.lmul hY') hY (X := lmul Y Y) (Y' := Y')
  have h4 := lnorm_lmul_sub_le hY' hQ (X := Y) (Y' := Q')
  have h5 := lnorm_lmul_sub_le (hY'.lmul hQ') hY (X := lmul Y Q) (Y' := Y')
  exact lnorm_lmix4_sub_le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem lconj_mixT (v : UMat d) (Y : ι → Mat d) (Q : κ → Mat d) : lconj v (mixT Y Q) = mixT (lconj v Y) (lconj v Q) := by
  rw [mixT, lconj_lmix4, mixT]; simp only [lconj_lmul]

theorem exists_good_near (hd : d ≠ 0) (u : σ → UMat d) {W₀ W₁ : ι → Mat d} (hF : Full W₀) (hS : LSym W₀) (hB : Bdd W₁)
    {η α : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α) (hdist : lnorm (W₀ - W₁) ≤ η) (hen : energy u W₁ ≤ √η * α) :
    ∃ E W : (ι ⊕ ι) ⊕ Unit → Mat d, cov E = cov W₀ ∧ Good u α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  obtain ⟨P, hPF, hPS, hPd, hPe⟩ := exists_completion hB.lsymm (LSym.lsymm W₁) h0 h1
  set W := Sum.elim (√(1 - η) • lsymm W₁) fun _ : Unit => P with hW
  refine ⟨Sum.elim (lsymm W₀) 0, W, ?_, ⟨hPS, hPF, ?_⟩, ?_⟩
  · rw [cov_sum, cov_zero, add_zero, cov_lsymm hS]
  · refine Real.sqrt_le_iff.2 ⟨hα, ?_⟩
    calc esq u W ≤ ∑ x, η⁻¹ * lsq (lconj (u x) (lsymm W₁) - lsymm W₁) := Finset.sum_le_sum fun x _ => hPe (u x)
      _ = η⁻¹ * energy u W₁ ^ 2 := by rw [← Finset.mul_sum, ← energy_lsymm, energy_sq, esq]
      _ ≤ η⁻¹ * (√η * α) ^ 2 := by gcongr; exact energy_nonneg _ _
      _ = α ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]; field_simp
  · have e1 : lnorm (Sum.elim (lsymm W₀) (0 : Unit → Mat d) - Sum.elim (lsymm W₁) 0) ≤ η := by
      have : Sum.elim (lsymm W₀) (0 : Unit → Mat d) - Sum.elim (lsymm W₁) 0 = Sum.elim (lsymm W₀ - lsymm W₁) 0 := by
        ext (i | i) : 1 <;> simp
      rw [this, lnorm, lsq_sum, show lsq (0 : Unit → Mat d) = 0 by rw [← lnorm_sq, lnorm_zero]; norm_num, add_zero,
        ← lnorm, lnorm_lsymm_sub]
      exact hdist
    have e2 : lnorm (Sum.elim (lsymm W₁) (0 : Unit → Mat d) - W) ≤ 2 * √η := by
      have h2 : lsq W₀ = 1 := by
        rw [lsq_eq_gramR, hF.1, ntr_apply, trace_one, Fintype.card_fin, Complex.natCast_re]
        exact div_self (Nat.cast_ne_zero.2 hd)
      have h3 : 1 - η ≤ lnorm W₁ := by
        have := lnorm_le_add W₀ W₁
        rw [show lnorm W₀ = 1 by rw [lnorm, h2, Real.sqrt_one]] at this; linarith
      have h4 : 1 - 2 * η ≤ lsq W₁ := by
        rw [← lnorm_sq]; nlinarith [lnorm_nonneg W₁, sq_nonneg η]
      rw [lnorm_sub_rev]
      refine Real.sqrt_le_iff.2 ⟨by positivity, hPd.trans ?_⟩
      rw [lsq_lsymm, mul_pow, Real.sq_sqrt h0.le]; linarith
    linarith [lnorm_sub_le (Sum.elim (lsymm W₀) (0 : Unit → Mat d)) (Sum.elim (lsymm W₁) 0) W]

abbrev ListOp (d : ℕ) := ∀ (ι : Type) [Fintype ι], (ι → Mat d) → ι → Mat d

theorem leave_core {σ ι κ τ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ] (hd : d ≠ 0)
    (uA uD : σ → UMat d) (LA LD : ListOp d) (VA VD : UMat d) (g v : Option τ → UMat d)
    {ρ ε₁ C₁ C₂ η α : ℝ} (hρ0 : 0 ≤ ρ) (hε₁ : 0 ≤ ε₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α)
    (hLA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (LA ι Z))
    (hLD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (LD ι Z))
    (hSA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uA (LA ι Z) ≤ ρ * energy uA Z + ε₁)
    (hSD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (LD ι Z) ≤ ρ * energy uD Z + ε₁)
    (hDA : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (LA ι Z - lconj VA Z) ≤ C₂ * energy uA Z + ε₁)
    (hDD : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (LD ι Z - lconj VD Z) ≤ C₂ * energy uD Z + ε₁)
    (hg : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (lconj (g t) Z) ≤ C₁ * energy uA Z + ε₁)
    (hv : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm (lconj (v t) Z - lconj VD (lconj (g t) (lconj VA Z))) ≤ ε₁)
    (hnum1 : 3 * ρ * (C₁ * (ρ * α + ε₁) + ε₁) + ε₁ ≤ √η * α)
    (hnum2 : 3 * (C₂ * α + 2 * ε₁) + (C₂ * (3 * (C₁ * (ρ * α + ε₁) + ε₁)) + ε₁) ≤ η)
    {X : ι → Mat d} (hX : Good uA α X) {Q : κ → Mat d} (hQ : Good uA α Q) :
    ∃ (μ : Type) (_ : Fintype μ) (E W : μ → Mat d),
      cov E = cov (mixT (lavg fun t : τ => lconj (v (some t)) X) (lconj (v none) Q)) ∧ Good uD α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  set e₁ := C₁ * (ρ * α + ε₁) + ε₁ with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  have hone : ∀ {ν : Type} [Fintype ν] {Z : ν → Mat d}, Good uA α Z → ∀ t,
      Bdd (lconj (g t) (LA ν Z)) ∧ energy uD (lconj (g t) (LA ν Z)) ≤ e₁
        ∧ lnorm (lconj (v t) Z - lconj VD (lconj (g t) (LA ν Z))) ≤ C₂ * α + 2 * ε₁ := by
    intro ν _ Z hZ t
    have hZb := hZ.2.1.bdd
    refine ⟨(hLA ν Z hZb).lconj _, ?_, ?_⟩
    · have h2 := hg t ν _ (hLA ν Z hZb)
      have h3 := hSA ν Z hZb
      have h4 : energy uA (LA ν Z) ≤ ρ * α + ε₁ := h3.trans (by gcongr; exact hZ.2.2)
      exact h2.trans (by rw [he₁]; gcongr)
    · have h2 := hv t ν Z hZb
      have h3 : lnorm (lconj VD (lconj (g t) (lconj VA Z)) - lconj VD (lconj (g t) (LA ν Z))) ≤ C₂ * α + ε₁ := by
        rw [← lconj_sub, ← lconj_sub, lnorm_lconj, lnorm_lconj, lnorm_sub_rev]
        exact (hDA ν Z hZb).trans (by gcongr; exact hZ.2.2)
      linarith [lnorm_sub_le (lconj (v t) Z) (lconj VD (lconj (g t) (lconj VA Z))) (lconj VD (lconj (g t) (LA ν Z)))]
  have he₂0 : 0 ≤ C₂ * α + 2 * ε₁ := by positivity
  set Y₀ := lavg fun t : τ => lconj (v (some t)) X with hY₀
  set Q₀ := lconj (v none) Q with hQ₀
  set Y₁ := lavg fun t : τ => lconj (g (some t)) (LA ι X) with hY₁
  set Q₁ := lconj (g none) (LA κ Q) with hQ₁
  have hY₀F : Full Y₀ := Full.lavg fun t => hX.2.1.lconj _
  have hQ₀F : Full Q₀ := hQ.2.1.lconj _
  have hY₁B : Bdd Y₁ := Bdd.lavg fun t => (hone hX (some t)).1
  have hQ₁B : Bdd Q₁ := (hone hQ none).1
  have hTB : Bdd (mixT Y₁ Q₁) := hY₁B.mixT hQ₁B
  have hTe : energy uD (mixT Y₁ Q₁) ≤ 3 * e₁ :=
    energy_mixT_le uD hY₁B hQ₁B (energy_lavg_le uD he₁0 fun t => (hone hX (some t)).2.1) (hone hQ none).2.1
  have hTd : lnorm (mixT Y₀ Q₀ - lconj VD (mixT Y₁ Q₁)) ≤ 3 * (C₂ * α + 2 * ε₁) := by
    rw [lconj_mixT]
    refine lnorm_mixT_sub_le hY₀F.bdd (hY₁B.lconj _) hQ₀F.bdd (hQ₁B.lconj _) ?_ (hone hQ none).2.2
    rw [hY₁, lconj_lavg]
    exact lnorm_lavg_sub_le he₂0 fun t => (hone hX (some t)).2.2
  have hen : energy uD (LD _ (mixT Y₁ Q₁)) ≤ √η * α := by
    refine (hSD _ _ hTB).trans (le_trans ?_ hnum1)
    have : ρ * energy uD (mixT Y₁ Q₁) ≤ ρ * (3 * e₁) := by gcongr
    linarith
  have hdist : lnorm (mixT Y₀ Q₀ - LD _ (mixT Y₁ Q₁)) ≤ η := by
    have h2 := hDD _ _ hTB
    have h3 : C₂ * energy uD (mixT Y₁ Q₁) ≤ C₂ * (3 * e₁) := by gcongr
    rw [lnorm_sub_rev] at h2
    linarith [lnorm_sub_le (mixT Y₀ Q₀) (lconj VD (mixT Y₁ Q₁)) (LD _ (mixT Y₁ Q₁))]
  obtain ⟨E, W, hE, hW, hEW⟩ := exists_good_near hd uD (hY₀F.mixT hQ₀F)
    ((LSym.lavg fun t => hX.1.lconj _).mixT (hQ.1.lconj _)) (hLD _ _ hTB) h0 h1 hα hdist hen
  exact ⟨_, inferInstance, E, W, hE, hW, hEW⟩
end
end GroupApproximation.TwoTapes
end

/- ## Model -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes
noncomputable section
variable {G : Type} [Group G]

def AlmostHom (F : Finset G) (δ : ℝ) {d : ℕ} (φ : G → UMat d) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, mnorm ((φ (g * h) : Mat d) - (φ g : Mat d) * (φ h : Mat d)) ≤ δ

abbrev Model (G : Type) := Σ d : ℕ, G → UMat d

def late (G : Type) [Group G] : Filter (Model G) := ⨅ i : Finset G × {δ : ℝ // 0 < δ}, 𝓟 {M | AlmostHom i.1 i.2 M.2}

theorem AlmostHom.mono {F F' : Finset G} {δ δ' : ℝ} {d : ℕ} {φ : G → UMat d} (h : AlmostHom F δ φ) (hF : F' ⊆ F)
    (hδ : δ ≤ δ') : AlmostHom F' δ' φ := fun g hg k hk => (h g (hF hg) k (hF hk)).trans hδ

theorem eventually_late {P : Model G → Prop} :
    (∀ᶠ M in late G, P M) ↔ ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧ ∀ M : Model G, AlmostHom F δ M.2 → P M := by
  classical
  have hdir : Directed (· ≥ ·) fun i : Finset G × {δ : ℝ // 0 < δ} => {M : Model G | AlmostHom i.1 i.2 M.2} := by
    intro i j
    refine ⟨(i.1 ∪ j.1, ⟨min i.2 j.2, lt_min i.2.2 j.2.2⟩), ?_, ?_⟩
    · exact fun M hM => AlmostHom.mono hM Finset.subset_union_left (min_le_left _ _)
    · exact fun M hM => AlmostHom.mono hM Finset.subset_union_right (min_le_right _ _)
  haveI : Nonempty (Finset G × {δ : ℝ // 0 < δ}) := ⟨(∅, ⟨1, one_pos⟩)⟩
  rw [late, (hasBasis_iInf_principal hdir).eventually_iff]
  constructor
  · rintro ⟨⟨F, δ⟩, -, h⟩; exact ⟨F, δ, δ.2, fun M hM => h hM⟩
  · rintro ⟨F, δ, hδ, h⟩; exact ⟨(F, ⟨δ, hδ⟩), trivial, fun M hM => h M hM⟩

theorem late_mul (g h : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((M.2 (g * h) : Mat M.1) - (M.2 g : Mat M.1) * (M.2 h : Mat M.1)) ≤ ε := by
  classical
  exact eventually_late.2 ⟨{g, h}, ε, hε, fun M hM => hM g (by simp) h (by simp)⟩

theorem late_lconj_mul (g h : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ ε := by
  filter_upwards [late_mul g h (half_pos hε)] with M hM ι _ Z hZ
  rw [← lconj_mul]
  have := lnorm_lconj_sub_le (M.2 (g * h)) (M.2 g * M.2 h) hZ
  rw [show ((M.2 g * M.2 h : UMat M.1) : Mat M.1) = (M.2 g : Mat M.1) * (M.2 h : Mat M.1) from rfl] at this
  linarith

theorem late_lconj_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z → lnorm (lconj (M.2 1) Z - Z) ≤ ε := by
  filter_upwards [late_lconj_mul (1 : G) 1 hε] with M hM ι _ Z hZ
  have := hM ι Z hZ
  rwa [mul_one, ← lconj_sub, lnorm_lconj, lnorm_sub_rev] at this

theorem late_lconj_inv (g : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 g⁻¹) Z - lconj (M.2 g)⁻¹ Z) ≤ ε := by
  filter_upwards [late_lconj_mul g g⁻¹ (half_pos hε), late_lconj_one (G := G) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := h2 ι Z hZ
  rw [mul_inv_cancel, lnorm_sub_rev] at h3
  have e : lnorm (lconj (M.2 g⁻¹) Z - lconj (M.2 g)⁻¹ Z) = lnorm (lconj (M.2 g) (lconj (M.2 g⁻¹) Z) - Z) := by
    rw [← lnorm_lconj (M.2 g), lconj_sub]
    congr 2
    rw [← lconj_mul, mul_inv_cancel, lconj_one]
  rw [e]
  have h5 := lnorm_sub_le (lconj (M.2 g) (lconj (M.2 g⁻¹) Z)) (lconj (M.2 1) Z) Z
  linarith
variable {d : ℕ} {ι : Type*} [Fintype ι]

def act (φ : G → UMat d) (Z : ι → Mat d) : MonoidAlgebra ℝ G →ₗ[ℝ] (ι → Mat d) where
  toFun a := a.coeff.sum fun g c => c • lconj (φ g) Z
  map_add' a b := Finsupp.sum_add_index' (h := fun g (c : ℝ) => c • lconj (φ g) Z) (fun g => zero_smul ℝ _)
    fun g x y => add_smul x y _
  map_smul' c a := by
    refine (Finsupp.sum_smul_index' (h := fun g (c : ℝ) => c • lconj (φ g) Z) fun g => zero_smul ℝ _).trans ?_
    rw [RingHom.id_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun g _ => by rw [smul_eq_mul, mul_smul]

theorem act_apply (φ : G → UMat d) (Z : ι → Mat d) (a : MonoidAlgebra ℝ G) :
    act φ Z a = ∑ g ∈ a.coeff.support, a.coeff g • lconj (φ g) Z := rfl

theorem act_single (φ : G → UMat d) (Z : ι → Mat d) (g : G) (c : ℝ) :
    act φ Z (MonoidAlgebra.single g c) = c • lconj (φ g) Z :=
  Finsupp.sum_single_index (h := fun g (c : ℝ) => c • lconj (φ g) Z) (zero_smul ℝ _)

def wt (a : MonoidAlgebra ℝ G) : ℝ := ∑ g ∈ a.coeff.support, |a.coeff g|

theorem wt_nonneg (a : MonoidAlgebra ℝ G) : 0 ≤ wt a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem lnorm_act_le (φ : G → UMat d) {Z : ι → Mat d} (hZ : Bdd Z) (a : MonoidAlgebra ℝ G) :
    lnorm (act φ Z a) ≤ wt a := by
  rw [act_apply]
  refine (lnorm_sum_le _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [lnorm_rsmul, lnorm_lconj]
  exact mul_le_of_le_one_right (abs_nonneg _) hZ.lnorm_le

theorem late_act_mul (g : G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (MonoidAlgebra.single g 1 * a) - lconj (M.2 g) (act M.2 Z a)) ≤ ε := by
  induction a using MonoidAlgebra.induction_linear generalizing ε with
  | zero =>
    refine Eventually.of_forall fun M ι _ Z _ => ?_
    rw [mul_zero, map_zero, lconj_zero, sub_zero, lnorm_zero]; exact hε.le
  | add x y hx hy =>
    filter_upwards [hx (half_pos hε), hy (half_pos hε)] with M h1 h2 ι _ Z hZ
    rw [mul_add, map_add, map_add, lconj_add, add_sub_add_comm]
    linarith [lnorm_add_le (act M.2 Z (MonoidAlgebra.single g 1 * x) - lconj (M.2 g) (act M.2 Z x))
      (act M.2 Z (MonoidAlgebra.single g 1 * y) - lconj (M.2 g) (act M.2 Z y)), h1 ι Z hZ, h2 ι Z hZ]
  | single h r =>
    have hr : 0 < |r| + 1 := by positivity
    filter_upwards [late_lconj_mul g h (div_pos hε hr)] with M h1 ι _ Z hZ
    rw [MonoidAlgebra.single_mul_single, one_mul, act_single, act_single, lconj_rsmul, ← smul_sub, lnorm_rsmul]
    calc |r| * lnorm (lconj (M.2 (g * h)) Z - lconj (M.2 g) (lconj (M.2 h) Z)) ≤ |r| * (ε / (|r| + 1)) := by
          gcongr; exact h1 ι Z hZ
      _ ≤ (|r| + 1) * (ε / (|r| + 1)) := by gcongr; linarith
      _ = ε := by field_simp

theorem late_act_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (1 : MonoidAlgebra ℝ G) - Z) ≤ ε := by
  filter_upwards [late_lconj_one (G := G) hε] with M h1 ι _ Z hZ
  rw [MonoidAlgebra.one_def, act_single, one_smul]; exact h1 ι Z hZ

inductive IsAvg : MonoidAlgebra ℝ G → Prop
  | single (g : G) : IsAvg (MonoidAlgebra.single g 1)
  | mul {a b : MonoidAlgebra ℝ G} : IsAvg a → IsAvg b → IsAvg (a * b)
  | avg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} : (∀ k, IsAvg (f k)) →
      IsAvg ((Fintype.card κ : ℝ)⁻¹ • ∑ k, f k)

theorem IsAvg.convex {a : MonoidAlgebra ℝ G} (h : IsAvg a) :
    (∀ g, 0 ≤ a.coeff g) ∧ MonoidAlgebra.lift ℝ ℝ G (1 : G →* ℝ) a = 1 := by
  classical
  induction h with
  | single g =>
    refine ⟨fun h => ?_, by simp⟩
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> norm_num
  | mul _ _ ha hb =>
    refine ⟨fun g => ?_, by rw [map_mul, ha.2, hb.2, one_mul]⟩
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    dsimp only; split_ifs
    · exact mul_nonneg (ha.1 x) (hb.1 y)
    · exact le_rfl
  | @avg κ _ _ f _ hf =>
    refine ⟨fun g => ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact smul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hf k).1 g)
    · rw [map_smul, map_sum]
      simp only [(hf _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

theorem Bdd.convex_sum {γ : Type*} (s : Finset γ) (w : γ → ℝ) (hw : ∀ g ∈ s, 0 ≤ w g) (h1 : ∑ g ∈ s, w g = 1)
    {X : γ → ι → Mat d} (hX : ∀ g, Bdd (X g)) : Bdd (∑ g ∈ s, w g • X g) := by
  have main : ∀ Y : γ → ι → Mat d, (∀ g, (1 - gramR (Y g)).PosSemidef) → (1 - gramR (∑ g ∈ s, w g • Y g)).PosSemidef := by
    intro Y hY
    set m := ∑ g ∈ s, w g • Y g with hm
    have hmi : ∀ i, ∑ g ∈ s, w g • Y g i = m i := fun i => by rw [hm, Finset.sum_apply]; rfl
    have e : 1 - gramR m = ∑ g ∈ s, w g • (1 - gramR (Y g)) + ∑ g ∈ s, w g • gramR (Y g - m) := by
      have e1 : ∀ g, gramR (Y g - m) = gramR (Y g) - ∑ i, (Y g i)ᴴ * m i - ∑ i, (m i)ᴴ * Y g i + gramR m := by
        intro g
        simp only [gramR, Pi.sub_apply, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib]
        abel
      have e2 : ∑ g ∈ s, w g • ∑ i, (Y g i)ᴴ * m i = gramR m := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hmi i]
        simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, Finset.sum_mul, smul_mul_assoc]
      have e3 : ∑ g ∈ s, w g • ∑ i, (m i)ᴴ * Y g i = gramR m := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e5 : ∀ g, w g • ((m i)ᴴ * Y g i) = (m i)ᴴ * (w g • Y g i) := fun g => (mul_smul_comm _ _ _).symm
        simp only [e5]
        rw [← Finset.mul_sum, hmi]
      have e4 : ∀ x : Mat d, ∑ g ∈ s, w g • x = x := fun x => by rw [← Finset.sum_smul, h1, one_smul]
      simp only [e1, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e3, e4]
      abel
    rw [e]
    refine PosSemidef.add (posSemidef_sum _ fun g hg => posSemidef_rsmul (hY g) (hw g hg))
      (posSemidef_sum _ fun g hg => posSemidef_rsmul ?_ (hw g hg))
    exact posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self _
  refine ⟨main X fun g => (hX g).1, ?_⟩
  have h2 := main (fun g => TwoTapes.ladj (X g)) fun g => by rw [gramR_ladj]; exact (hX g).2
  have h3 : ∑ g ∈ s, w g • TwoTapes.ladj (X g) = TwoTapes.ladj (∑ g ∈ s, w g • X g) := by
    ext i : 1; simp [TwoTapes.ladj, conjTranspose_sum, conjTranspose_smul, Finset.sum_apply]
  rwa [h3, gramR_ladj] at h2

theorem IsAvg.bdd {a : MonoidAlgebra ℝ G} (h : IsAvg a) (φ : G → UMat d) {Z : ι → Mat d} (hZ : Bdd Z) :
    Bdd (act φ Z a) := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [act_apply]
  refine Bdd.convex_sum _ _ (fun g _ => h1 g) ?_ fun g => hZ.lconj _
  rw [MonoidAlgebra.lift_apply] at h2
  simpa [Finsupp.sum] using h2
end
end GroupApproximation.TwoTapes
end

/- ## Ops -/
section
namespace GroupApproximation.TwoTapes
open scoped InnerProductSpace
noncomputable section

def uavg {κ A : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] (f : κ → A) : A := (Fintype.card κ : ℝ)⁻¹ • ∑ k, f k
section uavg
variable {κ A A' : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

theorem map_uavg {F : Type*} [FunLike F A A'] [LinearMapClass F ℝ A A'] (T : F) (f : κ → A) :
    T (uavg f) = uavg fun k => T (f k) := by simp [uavg]

theorem uavg_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (f : κ → Module.End ℝ H) (v : H) :
    (uavg f) v = uavg fun k => f k v := by simp [uavg, LinearMap.sum_apply]

theorem uavg_const [Nonempty κ] (a : A) : uavg (fun _ : κ => a) = a := by
  rw [uavg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem uavg_sub (f g : κ → A) : uavg f - uavg g = uavg fun k => f k - g k := by
  simp [uavg, Finset.sum_sub_distrib, smul_sub]

theorem uavg_comp_equiv (e : κ ≃ κ) (f : κ → A) : uavg (fun k => f (e k)) = uavg f := by
  rw [uavg, uavg, e.sum_comp f]
end uavg
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

theorem norm_uavg_le [Nonempty κ] {f : κ → H} {r : ℝ} (h : ∀ k, ‖f k‖ ≤ r) : ‖uavg f‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [uavg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
  calc ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, r := Finset.sum_le_sum fun k _ => h k
    _ = Fintype.card κ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_sq_uavg_le (f : κ → H) : ‖uavg f‖ ^ 2 ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [uavg]
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ‖∑ k, f k‖ ^ 2 ≤ Fintype.card κ * ∑ k, ‖f k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖f k‖))
  rw [uavg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ‖∑ k, f k‖ ^ 2 ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (Fintype.card κ * ∑ k, ‖f k‖ ^ 2) := by
        gcongr
    _ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by field_simp

theorem norm_sq_add_le (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_sq_sub_proj {P : Module.End ℝ H} (hs : P.IsSymmetric) (hi : P * P = P) (w : H) :
    ‖w - P w‖ ^ 2 = ⟪w, w - P w⟫_ℝ := by
  have h1 : ⟪P w, w - P w⟫_ℝ = 0 := by
    rw [hs w (w - P w), map_sub, ← Module.End.mul_apply, hi, sub_self, inner_zero_right]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, h1, sub_zero]

theorem norm_proj_le {P : Module.End ℝ H} (hs : P.IsSymmetric) (hi : P * P = P) (w : H) : ‖P w‖ ≤ ‖w‖ := by
  have h1 : ‖P w‖ ^ 2 = ⟪w, P w⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hs w (P w), ← Module.End.mul_apply, hi]
  have h2 := real_inner_le_norm w (P w)
  by_contra h3
  rw [not_le] at h3
  nlinarith [norm_nonneg w, norm_nonneg (P w)]

theorem sum_norm_sq_sector_le (A P : ι → Module.End ℝ H) (B : Module.End ℝ H) (hA : ∀ i v, ‖A i v‖ = ‖v‖)
    (hAA : ∀ i, A i * A i = 1) (hs : ∀ i, (P i).IsSymmetric) (hi : ∀ i, P i * P i = P i)
    (hAP : ∀ i j, i ≠ j → A i * P j = P j) (hPB : ∀ i, P i * B = P i * A i) (hc : ∀ i, A i * P i = P i * A i) (v : H) :
    ∑ i, ‖P i (A i v - v)‖ ^ 2 ≤ ‖B v - v‖ ^ 2 := by
  classical
  set u := B v - v with hu
  set w : ι → H := fun i => P i (A i v - v) with hw
  have hPu : ∀ i, P i u = w i := by
    intro i
    have := congrArg (fun T : Module.End ℝ H => T v) (hPB i)
    simp only [Module.End.mul_apply] at this
    simp only [hu, hw, map_sub, this]
  have hAw : ∀ i, A i (w i) = - w i := by
    intro i
    have h1 := congrArg (fun T : Module.End ℝ H => T (A i v - v)) (hc i)
    have h2 := congrArg (fun T : Module.End ℝ H => T v) (hAA i)
    simp only [Module.End.mul_apply, Module.End.one_apply] at h1 h2
    simp only [hw]
    rw [h1, map_sub, h2, ← map_neg, neg_sub]
  have hAw' : ∀ i j, i ≠ j → A i (w j) = w j := by
    intro i j hij
    have := congrArg (fun T : Module.End ℝ H => T (A j v - v)) (hAP i j hij)
    simpa only [Module.End.mul_apply] using this
  have horth : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = 0 := by
    intro i j hij
    have h := (⟨A i, hA i⟩ : H →ₗᵢ[ℝ] H).inner_map_map (w i) (w j)
    change ⟪A i (w i), A i (w j)⟫_ℝ = _ at h
    rw [hAw, hAw' i j hij, inner_neg_left] at h; linarith
  have hwu : ∀ i, ⟪w i, u⟫_ℝ = ‖w i‖ ^ 2 := by
    intro i
    have h1 : P i (w i) = w i := by
      simp only [hw]; rw [← Module.End.mul_apply, hi]
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← h1]
    rw [hs i (w i) u, hPu]
  have h1 : ⟪∑ i, w i, u⟫_ℝ = ∑ i, ‖w i‖ ^ 2 := by rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => hwu i
  have h2 : ‖∑ i, w i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm) (fun h => absurd (Finset.mem_univ i) h),
      real_inner_self_eq_norm_sq]
  have h3 := real_inner_le_norm (∑ i, w i) u
  rw [h1] at h3
  nlinarith [sq_nonneg (‖∑ i, w i‖ - ‖u‖)]

def cesaro {A : Type*} [Ring A] [Algebra ℝ A] (M : A) (p : ℕ) : A := uavg fun k : Fin (p + 1) => M ^ (k : ℕ)

theorem isSymmetric_uavg {f : κ → Module.End ℝ H} (h : ∀ k, (f k).IsSymmetric) : (uavg f).IsSymmetric := by
  intro u v
  simp only [uavg, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    RCLike.conj_to_real]
  congr 1; exact Finset.sum_congr rfl fun k _ => h k u v

theorem isSymmetric_pow {M : Module.End ℝ H} (h : M.IsSymmetric) (k : ℕ) : (M ^ k).IsSymmetric := by
  induction k with
  | zero => intro u v; simp
  | succ k ih => intro u v; rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ', pow_succ]

theorem norm_pow_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (k : ℕ) (v : H) : ‖(M ^ k) v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact (h _).trans ih

theorem norm_cesaro_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (p : ℕ) (v : H) : ‖cesaro M p v‖ ≤ ‖v‖ := by
  rw [cesaro, uavg_apply]; exact norm_uavg_le fun k => norm_pow_le h _ _

theorem norm_sub_cesaro_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (p : ℕ) (v : H) :
    ‖cesaro M p v - M (cesaro M p v)‖ ≤ 2 / (p + 1) * ‖v‖ := by
  have e : (1 - M) * cesaro M p = ((p + 1 : ℕ) : ℝ)⁻¹ • (1 - M ^ (p + 1)) := by
    rw [cesaro, uavg, mul_smul_comm, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => M ^ k) (p + 1), mul_neg_geom_sum]
  have e2 : cesaro M p v - M (cesaro M p v) = ((p + 1 : ℕ) : ℝ)⁻¹ • (v - (M ^ (p + 1)) v) := by
    have := congrArg (fun T : Module.End ℝ H => T v) e
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  have h1 : ‖v - (M ^ (p + 1)) v‖ ≤ 2 * ‖v‖ := by
    linarith [norm_sub_le v ((M ^ (p + 1)) v), norm_pow_le h (p + 1) v]
  calc (((p + 1 : ℕ) : ℝ))⁻¹ * ‖v - (M ^ (p + 1)) v‖ ≤ (((p + 1 : ℕ) : ℝ))⁻¹ * (2 * ‖v‖) := by gcongr
    _ = 2 / (p + 1) * ‖v‖ := by push_cast; ring

theorem norm_sq_cesaro_sub_le [Nonempty σ] (P : σ → Module.End ℝ H) (hs : ∀ x, (P x).IsSymmetric)
    (hi : ∀ x, P x * P x = P x) (p : ℕ) (x : σ) (v : H) :
    ‖cesaro (uavg P) p (v - P x v)‖ ^ 2 ≤ 2 * Fintype.card σ / (p + 1) * ‖v‖ ^ 2 := by
  set M := uavg P with hM
  set R := cesaro M p with hR
  have hMs : M.IsSymmetric := isSymmetric_uavg hs
  have hRs : R.IsSymmetric := isSymmetric_uavg fun k => isSymmetric_pow hMs _
  have hMn : ∀ v, ‖M v‖ ≤ ‖v‖ := fun v => by rw [hM, uavg_apply]; exact norm_uavg_le fun x => norm_proj_le (hs x) (hi x) v
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have key : ∀ u, ‖R u - P x (R u)‖ ^ 2 ≤ 2 * Fintype.card σ / (p + 1) * ‖u‖ ^ 2 := by
    intro u
    have h1 : ∑ y, ‖R u - P y (R u)‖ ^ 2 = Fintype.card σ * ⟪R u, R u - M (R u)⟫_ℝ := by
      have e : R u - M (R u) = uavg fun y => R u - P y (R u) := by rw [← uavg_sub, uavg_const, hM, uavg_apply]
      rw [e, uavg, inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      exact Finset.sum_congr rfl fun y _ => norm_sq_sub_proj (hs y) (hi y) (R u)
    have h2 : ‖R u - P x (R u)‖ ^ 2 ≤ ∑ y, ‖R u - P y (R u)‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖R u - P y (R u)‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    have h3 : ⟪R u, R u - M (R u)⟫_ℝ ≤ ‖u‖ * (2 / (p + 1) * ‖u‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul (norm_cesaro_le hMn p u) (norm_sub_cesaro_le hMn p u) (norm_nonneg _) (norm_nonneg _))
    calc _ ≤ Fintype.card σ * ⟪R u, R u - M (R u)⟫_ℝ := h2.trans h1.le
      _ ≤ Fintype.card σ * (‖u‖ * (2 / (p + 1) * ‖u‖)) := by gcongr
      _ = _ := by ring
  set y := R (v - P x v) with hy
  have h1 : ‖y‖ ^ 2 = ⟪v, R y - P x (R y)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hy]
    rw [hRs, inner_sub_left, inner_sub_right, hs x v (R y)]
  have h2 : ‖y‖ ^ 2 ≤ ‖v‖ * ‖R y - P x (R y)‖ := h1.le.trans (real_inner_le_norm _ _)
  have h3 := key y
  set c : ℝ := 2 * Fintype.card σ / (p + 1) with hcdef
  have h4 : (‖y‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * (c * ‖y‖ ^ 2) := by
    calc (‖y‖ ^ 2) ^ 2 ≤ (‖v‖ * ‖R y - P x (R y)‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖R y - P x (R y)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  rcases (sq_nonneg ‖y‖).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · nlinarith
end
end GroupApproximation.TwoTapes
end

/- ## Cube -/
section
namespace GroupApproximation.TwoTapes
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G]

def gl (g : G) : MonoidAlgebra ℝ G := MonoidAlgebra.single g 1

theorem gl_mul (g h : G) : gl g * gl h = gl (g * h) := by
  rw [gl, gl, gl, MonoidAlgebra.single_mul_single, one_mul]

theorem gl_one : gl (1 : G) = 1 := rfl

def IsIso {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) : Prop := ∀ g v, ‖Φ (gl g) v‖ = ‖v‖
section iso
variable {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H}

theorem gl_apply_mul (g h : G) (v : H) : Φ (gl g) (Φ (gl h) v) = Φ (gl (g * h)) v := by
  rw [← Module.End.mul_apply, ← map_mul, gl_mul]

theorem gl_apply_one (v : H) : Φ (gl (1 : G)) v = v := by rw [gl_one, map_one, Module.End.one_apply]

theorem IsIso.inner_gl (h : IsIso Φ) (g : G) (u v : H) : ⟪Φ (gl g) u, v⟫_ℝ = ⟪u, Φ (gl g⁻¹) v⟫_ℝ := by
  have h1 := (⟨Φ (gl g), h g⟩ : H →ₗᵢ[ℝ] H).inner_map_map u (Φ (gl g⁻¹) v)
  change ⟪Φ (gl g) u, Φ (gl g) (Φ (gl g⁻¹) v)⟫_ℝ = _ at h1
  rwa [gl_apply_mul, mul_inv_cancel, gl_apply_one] at h1
end iso
section proj
variable {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* G)

def proj : MonoidAlgebra ℝ G := uavg fun γ => gl (θ γ)

theorem mul_uavg {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    a * uavg f = uavg fun k => a * f k := by rw [uavg, uavg, mul_smul_comm, Finset.mul_sum]

theorem uavg_mul {κ : Type*} [Fintype κ] (a : MonoidAlgebra ℝ G) (f : κ → MonoidAlgebra ℝ G) :
    uavg f * a = uavg fun k => f k * a := by rw [uavg, uavg, smul_mul_assoc, Finset.sum_mul]

theorem gl_mul_proj (γ : Γ) : gl (θ γ) * proj θ = proj θ := by
  rw [proj, mul_uavg]
  simp only [gl_mul, ← map_mul]
  exact uavg_comp_equiv (Equiv.mulLeft γ) fun γ => gl (θ γ)

theorem proj_mul_gl (γ : Γ) : proj θ * gl (θ γ) = proj θ := by
  rw [proj, uavg_mul]
  simp only [gl_mul, ← map_mul]
  exact uavg_comp_equiv (Equiv.mulRight γ) fun γ => gl (θ γ)

theorem proj_mul_proj : proj θ * proj θ = proj θ := by
  conv_lhs => rw [proj, uavg_mul]
  rw [show (fun γ => gl (θ γ) * uavg fun γ => gl (θ γ)) = fun _ => proj θ from funext fun γ => gl_mul_proj θ γ, uavg_const]

theorem commute_proj {g : G} (h : ∀ γ, Commute g (θ γ)) : gl g * proj θ = proj θ * gl g := by
  rw [proj, mul_uavg, uavg_mul]
  simp only [gl_mul, (h _).eq]

theorem isSymmetric_proj {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H} (h : IsIso Φ) : (Φ (proj θ)).IsSymmetric := by
  intro u v
  rw [proj, map_uavg, uavg_apply, uavg_apply]
  rw [← uavg_comp_equiv (Equiv.inv Γ) fun γ => (Φ (gl (θ γ))) v]
  simp only [uavg, inner_smul_left, inner_smul_right, sum_inner, inner_sum, RCLike.conj_to_real, Equiv.inv_apply, map_inv,
    h.inner_gl]
end proj

def sgn (s : G) (hs : s * s = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else s
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;> simp [h, hs]

theorem sgn_neg_one (s : G) (hs : s * s = 1) : sgn s hs (-1) = s := by
  change (if (-1 : ℤˣ) = 1 then (1 : G) else s) = s
  exact if_neg (by decide)
variable {I : Type} [DecidableEq I]

def signs (s : G) (hs : s * s = 1) : (I → ℤˣ) →* (I → G) where
  toFun γ i := sgn s hs (γ i)
  map_one' := by ext i; simp
  map_mul' γ γ' := by ext i; simp

theorem signs_mulSingle (s : G) (hs : s * s = 1) (i : I) :
    signs s hs (Pi.mulSingle i (-1)) = Pi.mulSingle i s := by
  ext j
  change sgn s hs ((Pi.mulSingle i (-1) : I → ℤˣ) j) = _
  by_cases h : j = i
  · subst h; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, sgn_neg_one]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

theorem signs_neg_one (s : G) (hs : s * s = 1) : signs s hs (fun _ : I => -1) = fun _ => s :=
  funext fun _ => sgn_neg_one s hs

def kill (i : I) : (I → ℤˣ) →* (I → ℤˣ) where
  toFun γ j := if j = i then 1 else γ j
  map_one' := by ext j; simp
  map_mul' γ γ' := by ext j; by_cases h : j = i <;> simp [h]

theorem kill_mulSingle {i j : I} (h : i ≠ j) : kill j (Pi.mulSingle i (-1)) = Pi.mulSingle i (-1) := by
  funext k
  change (if k = j then (1 : ℤˣ) else (Pi.mulSingle i (-1) : I → ℤˣ) k) = _
  split_ifs with hk
  · subst hk; rw [Pi.mulSingle_eq_of_ne h.symm]
  · rfl

theorem kill_mul_mulSingle (i : I) : kill i (fun _ => -1) * Pi.mulSingle i (-1) = fun _ => -1 := by
  funext k
  change (if k = i then (1 : ℤˣ) else -1) * (Pi.mulSingle i (-1) : I → ℤˣ) k = -1
  split_ifs with hk
  · subst hk; rw [Pi.mulSingle_eq_same, one_mul]
  · rw [Pi.mulSingle_eq_of_ne hk, mul_one]

theorem commute_mulSingle_signs_kill (g s : G) (hs : s * s = 1) (i : I) (γ : I → ℤˣ) :
    Commute (Pi.mulSingle i g : I → G) (signs s hs (kill i γ)) := by
  funext k
  change (Pi.mulSingle i g : I → G) k * sgn s hs (if k = i then 1 else γ k)
    = sgn s hs (if k = i then 1 else γ k) * (Pi.mulSingle i g : I → G) k
  split_ifs with hk
  · rw [map_one, one_mul, mul_one]
  · rw [Pi.mulSingle_eq_of_ne hk, one_mul, mul_one]
end
end GroupApproximation.TwoTapes
end

/- ## Transfer -/
section
open Filter Matrix Topology
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes
noncomputable section
variable {G : Type} [Group G]

structure FormFamily (G : Type) [Group G] (X : Type) where
  q : X → MonoidAlgebra ℝ G → MonoidAlgebra ℝ G → ℝ
  symm : ∀ x a b, q x a b = q x b a
  add : ∀ x a b c, q x (a + b) c = q x a c + q x b c
  smul : ∀ x (r : ℝ) a c, q x (r • a) c = r * q x a c
  nonneg : ∀ x a, 0 ≤ q x a a
  bound : ∀ a b, ∃ C, ∀ x, |q x a b| ≤ C

theorem FormFamily.exists_limit {X : Type} (Q : FormFamily G X) (U : Ultrafilter X)
    (hinv : ∀ g a, Tendsto (fun x => √(Q.q x (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)) - √(Q.q x a a)) U (𝓝 0)) :
    ∃ (H : Type) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H), IsIso Φ ∧
        ∀ a, Tendsto (fun x => Q.q x a a) U (𝓝 (‖Φ a v‖ ^ 2)) := by
  have hlim : ∀ a b, ∃ r, Tendsto (fun x => Q.q x a b) U (𝓝 r) := by
    intro a b
    obtain ⟨C, hC⟩ := Q.bound a b
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun x => Q.q x a b)
      (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun x => abs_le.1 (hC x))))
    exact ⟨r, hr⟩
  choose L hL using hlim
  let core : PreInnerProductSpace.Core ℝ (MonoidAlgebra ℝ G) :=
    { inner := L
      conj_inner_symm := fun a b => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL b a) (by simpa only [Q.symm _ b a] using hL a b)
      re_inner_nonneg := fun a => ge_of_tendsto (hL a a) (Eventually.of_forall fun x => Q.nonneg x a)
      add_left := fun a b c => tendsto_nhds_unique (hL (a + b) c) (by
        simpa only [Q.add] using (hL a c).add (hL b c))
      smul_left := fun a b r => by
        rw [RCLike.conj_to_real]
        exact tendsto_nhds_unique (hL (r • a) b) (by simpa only [Q.smul] using (hL a b).const_mul r) }
  letI i1 : SeminormedAddCommGroup (MonoidAlgebra ℝ G) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ core
  letI i2 : InnerProductSpace ℝ (MonoidAlgebra ℝ G) := InnerProductSpace.ofCore core
  have hnorm : ∀ a : MonoidAlgebra ℝ G, ‖a‖ = √(L a a) := fun a => rfl
  have hLn : ∀ a, 0 ≤ L a a := fun a => core.re_inner_nonneg a
  refine ⟨MonoidAlgebra ℝ G, i1, i2, Algebra.lmul ℝ (MonoidAlgebra ℝ G), 1, ?_, ?_⟩
  · intro g a
    change ‖MonoidAlgebra.single g 1 * a‖ = ‖a‖
    rw [hnorm, hnorm]
    have h1 := ((hL (MonoidAlgebra.single g 1 * a) (MonoidAlgebra.single g 1 * a)).sqrt).sub (hL a a).sqrt
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 (hinv g a))
  · intro a
    change Tendsto _ _ (𝓝 (‖a * 1‖ ^ 2))
    rw [mul_one, hnorm, Real.sq_sqrt (hLn a)]; exact hL a a

theorem transfer {κ μ : Type} [Fintype κ] [Fintype μ] (a : κ → MonoidAlgebra ℝ G) (b : μ → MonoidAlgebra ℝ G) (c : ℝ)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ c * ∑ l, ‖Φ (b l) v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε := by
  by_contra hcon
  rw [not_eventually, frequently_iff_neBot] at hcon
  set S : Set (Model G) := {M | ¬ ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      ∑ k, lsq (act M.2 Z (a k)) ≤ c * ∑ l, lsq (act M.2 Z (b l)) + ε} with hS
  have hdata : ∀ M : Model G, ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Mat M.1), Bdd Z ∧
      (M ∈ S → c * ∑ l, lsq (act M.2 Z (b l)) + ε < ∑ k, lsq (act M.2 Z (a k))) := by
    intro M
    by_cases hM : M ∈ S
    · have hM' := hM
      simp only [hS, Set.mem_ofPred_eq, not_forall, not_le] at hM'
      obtain ⟨ι, _, Z, hZ, h1⟩ := hM'
      exact ⟨ι, _, Z, hZ, fun _ => h1⟩
    · exact ⟨Unit, inferInstance, 0, Bdd.zero, fun h1 => absurd h1 hM⟩
  choose ι inst Z hZ hbad using hdata
  let Q : FormFamily G (Model G) :=
    { q := fun M x y => lip (act M.2 (Z M) x) (act M.2 (Z M) y)
      symm := fun M x y => lip_comm _ _
      add := fun M x y z => by rw [map_add, lip_add_left]
      smul := fun M r x z => by rw [map_smul, lip_smul_left]
      nonneg := fun M x => by rw [lip_self]; exact lsq_nonneg _
      bound := fun x y => ⟨wt x * wt y, fun M => (abs_lip_le _ _).trans
        (mul_le_mul (lnorm_act_le _ (hZ M) _) (lnorm_act_le _ (hZ M) _) (lnorm_nonneg _) (wt_nonneg _))⟩ }
  have hq : ∀ M x, Q.q M x x = lsq (act M.2 (Z M) x) := fun M x => lip_self _
  have hq' : ∀ M x, √(Q.q M x x) = lnorm (act M.2 (Z M) x) := fun M x => by rw [hq, lnorm]
  haveI := hcon
  let U : Ultrafilter (Model G) := Ultrafilter.of (late G ⊓ 𝓟 S)
  have hU : (U : Filter (Model G)) ≤ late G ⊓ 𝓟 S := Ultrafilter.of_le _
  have hUl : (U : Filter (Model G)) ≤ late G := hU.trans inf_le_left
  have hUS : ∀ᶠ M in (U : Filter (Model G)), M ∈ S := hU (mem_inf_of_right (mem_principal_self S))
  obtain ⟨H, i1, i2, Φ, v, hΦ, hlim⟩ := Q.exists_limit U (by
    intro g x
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hUl (late_act_mul g x (half_pos hη))] with M hM
    have h1 := hM (ι M) (Z M) (hZ M)
    rw [hq', hq', dist_zero_right, Real.norm_eq_abs, abs_lt]
    have h2 := lnorm_le_add (act M.2 (Z M) (MonoidAlgebra.single g 1 * x)) (lconj (M.2 g) (act M.2 (Z M) x))
    have h3 := lnorm_le_add (lconj (M.2 g) (act M.2 (Z M) x)) (act M.2 (Z M) (MonoidAlgebra.single g 1 * x))
    rw [lnorm_sub_rev] at h3
    rw [lnorm_lconj] at h2 h3
    constructor <;> linarith)
  have hA : Tendsto (fun M => ∑ k, lsq (act M.2 (Z M) (a k))) U (𝓝 (∑ k, ‖Φ (a k) v‖ ^ 2)) :=
    tendsto_finsetSum _ fun k _ => by simpa only [hq] using hlim (a k)
  have hB : Tendsto (fun M => c * ∑ l, lsq (act M.2 (Z M) (b l)) + ε) U (𝓝 (c * ∑ l, ‖Φ (b l) v‖ ^ 2 + ε)) :=
    ((tendsto_finsetSum _ fun l _ => by simpa only [hq] using hlim (b l)).const_mul c).add_const ε
  have h1 := le_of_tendsto_of_tendsto hB hA (hUS.mono fun M hM => (hbad M hM).le)
  have h2 := h H Φ hΦ v
  linarith
end
end GroupApproximation.TwoTapes
end

/- ## Halves -/
section
namespace GroupApproximation.TwoTapes

abbrev Addr (m : ℕ) := Fin m → Bool

structure HalfData (G : Type) [Group G] where
  half : Bool → G →* G
  half_comm : ∀ g h, Commute (half false g) (half true h)
  fan : ∀ m : ℕ, (Addr m → G) →* G
  fan_const : ∀ s : G, s * s = 1 → ∃ (T : Finset G) (C : ℕ), ∀ m, ∃ l : List G,
    l.length ≤ C * (m + 1) ∧ (∀ x ∈ l, x ∈ T) ∧ l.prod = fan m fun _ => s
  mag : Bool → ℕ → G
  mag_not : ∀ b m, mag (!b) m = (mag b m)⁻¹
  carry : Bool → ∀ m, Addr m → G
  carry_spec : ∀ b m i g,
    (mag b m * half b (carry b m i)) * half b (fan m (Pi.mulSingle i g)) = half b g * (mag b m * half b (carry b m i))
  chart : Bool → ℕ → G
  chart_spec : ∀ b i j, i ≠ j → ∀ g, ∃ g',
    ((chart b i)⁻¹ * chart b j)⁻¹ * half (!b) g * ((chart b i)⁻¹ * chart b j) = half b g'
namespace HalfData
variable {G : Type} [Group G] (D : HalfData G)

theorem mag_conj_self (b : Bool) (m : ℕ) (g : G) : ∃ g', (D.mag b m)⁻¹ * D.half b g * D.mag b m = D.half b g' := by
  refine ⟨D.carry b m (fun _ => b) * D.fan m (Pi.mulSingle (fun _ => b) g) * (D.carry b m fun _ => b)⁻¹, ?_⟩
  have h := D.carry_spec b m (fun _ => b) g
  rw [map_mul, map_mul, map_inv]
  have h2 : D.half b g = (D.mag b m * D.half b (D.carry b m fun _ => b)) * D.half b (D.fan m (Pi.mulSingle (fun _ => b) g))
      * (D.mag b m * D.half b (D.carry b m fun _ => b))⁻¹ := by rw [h]; group
  rw [h2]; group

theorem mag_conj_other (b : Bool) (m : ℕ) (g : G) :
    ∃ g', D.mag b m * D.half (!b) g * (D.mag b m)⁻¹ = D.half (!b) g' := by
  obtain ⟨g', h⟩ := D.mag_conj_self (!b) m g
  rw [D.mag_not, inv_inv] at h; exact ⟨g', h⟩

theorem room_conj (b : Bool) (m : ℕ) {i j : ℕ} (hij : i ≠ j) (g : G) : ∃ g',
    (D.chart b i * D.mag b m)⁻¹ * (D.chart b j * D.mag b m) * D.half (!b) g
      * ((D.chart b i * D.mag b m)⁻¹ * (D.chart b j * D.mag b m))⁻¹ = D.half b g' := by
  obtain ⟨g₁, h₁⟩ := D.mag_conj_other b m g
  obtain ⟨g₂, h₂⟩ := D.chart_spec b j i hij.symm g₁
  obtain ⟨g₃, h₃⟩ := D.mag_conj_self b m g₂
  refine ⟨g₃, ?_⟩
  rw [← h₃, ← h₂, ← h₁]; group
end HalfData
end GroupApproximation.TwoTapes
end

/- ## Smooth -/
section
namespace GroupApproximation.TwoTapes
open scoped InnerProductSpace
open Filter Topology
noncomputable section
variable {G : Type} [Group G] (D : HalfData G) {σ : Type} [Fintype σ] (s : σ → G)

def xen (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : ℝ := ∑ x, ‖Φ (gl (D.half b (s x))) v - v‖ ^ 2

theorem xen_nonneg (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : 0 ≤ xen D s b Φ v := Finset.sum_nonneg fun _ _ => sq_nonneg _

def Ctl (b : Bool) (a : MonoidAlgebra ℝ G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
    IsIso Φ → ∀ v, ‖Φ a v‖ ≤ ‖v‖ ∧ ‖Φ a v - v‖ ≤ C * √(xen D s b Φ v)
variable {D s} {b : Bool}

theorem Ctl.mono {a : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl D s b a C) (hC : C ≤ C') : Ctl D s b a C' :=
  fun H _ _ Φ hΦ v => ⟨(h H Φ hΦ v).1, (h H Φ hΦ v).2.trans (by gcongr)⟩

theorem Ctl.one : Ctl D s b 1 0 := fun H _ _ Φ _ v => by
  rw [map_one, Module.End.one_apply]; exact ⟨le_rfl, by simp⟩

theorem Ctl.mul {a a' : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl D s b a C) (h' : Ctl D s b a' C') :
    Ctl D s b (a * a') (C + C') := by
  intro H _ _ Φ hΦ v
  rw [map_mul, Module.End.mul_apply]
  refine ⟨((h H Φ hΦ _).1).trans (h' H Φ hΦ v).1, ?_⟩
  have h1 : Φ a (Φ a' v) - v = Φ a (Φ a' v - v) + (Φ a v - v) := by rw [map_sub]; abel
  rw [h1, add_mul, add_comm (C * _)]
  exact (norm_add_le _ _).trans (add_le_add (((h H Φ hΦ _).1).trans (h' H Φ hΦ v).2) (h H Φ hΦ v).2)

theorem Ctl.uavg {κ : Type*} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} {C : ℝ} (h : ∀ k, Ctl D s b (f k) C) :
    Ctl D s b (uavg f) C := by
  intro H _ _ Φ hΦ v
  rw [map_uavg, uavg_apply]
  refine ⟨norm_uavg_le fun k => (h k H Φ hΦ v).1, ?_⟩
  have e : (TwoTapes.uavg fun k => Φ (f k) v) - v = TwoTapes.uavg fun k => Φ (f k) v - v := by
    rw [← uavg_sub, uavg_const]
  rw [e]; exact norm_uavg_le fun k => (h k H Φ hΦ v).2

theorem Ctl.pow {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl D s b a C) (k : ℕ) : Ctl D s b (a ^ k) (k * C) := by
  induction k with
  | zero => simpa using Ctl.one
  | succ k ih => rw [pow_succ]; exact (ih.mul h).mono (by push_cast; linarith)

theorem Ctl.cesaro {a : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl D s b a C) (p : ℕ) : Ctl D s b (cesaro a p) (p * C) :=
  Ctl.uavg fun k => (h.pow _).mono (by gcongr; exact_mod_cast Nat.le_of_lt_succ k.2)

theorem exists_ctl_half (hgen : Subgroup.closure (Set.range s) = ⊤) (b : Bool) (g : G) :
    ∃ C, 0 ≤ C ∧ Ctl D s b (gl (D.half b g)) C := by
  have hg : g ∈ Subgroup.closure (Set.range s) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨1, zero_le_one, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (D.half b (s x))) v - v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  | one => exact ⟨0, le_rfl, by rw [map_one, gl_one]; exact Ctl.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, h⟩ := hx
    obtain ⟨C', hC', h'⟩ := hy
    exact ⟨C + C', add_nonneg hC hC', by rw [map_mul, ← gl_mul]; exact h.mul h'⟩
  | inv x _ hx =>
    obtain ⟨C, hC, h⟩ := hx
    refine ⟨C, hC, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    have h1 : ‖Φ (gl (D.half b x⁻¹)) v - v‖ = ‖Φ (gl (D.half b x)) v - v‖ := by
      rw [← hΦ (D.half b x), map_sub, gl_apply_mul, ← map_mul, mul_inv_cancel, map_one, gl_apply_one, norm_sub_rev]
    rw [h1]; exact (h H Φ hΦ v).2

theorem exists_unif {κ : Type*} [Finite κ] {P : κ → ℝ → Prop} (hP : ∀ k C C', C ≤ C' → P k C → P k C')
    (h : ∀ k, ∃ C, 0 ≤ C ∧ P k C) : ∃ C, 0 ≤ C ∧ ∀ k, P k C := by
  cases nonempty_fintype κ
  choose C hC h using h
  exact ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k,
    fun k => hP k _ _ (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k)) (h k)⟩

theorem ctl_list_prod {T : Finset G} {K : ℝ} (hT : ∀ t ∈ T, Ctl D s b (gl (D.half b t)) K) (l : List G) (hl : ∀ x ∈ l, x ∈ T) :
    Ctl D s b (gl (D.half b l.prod)) (l.length * K) := by
  induction l with
  | nil => simpa [gl_one] using (Ctl.one : Ctl D s b 1 0)
  | cons t l ih =>
    rw [List.prod_cons, map_mul, ← gl_mul]
    exact ((hT t (hl t (by simp))).mul (ih fun x hx => hl x (by simp [hx]))).mono (by push_cast [List.length_cons]; linarith)

theorem exists_ctl_fan_const (hgen : Subgroup.closure (Set.range s) = ⊤) (hs : ∀ x, s x * s x = 1) :
    ∃ K, 0 ≤ K ∧ ∀ (k : Bool × σ) (m : ℕ), Ctl D s k.1 (gl (D.half k.1 (D.fan m fun _ => s k.2))) (K * (m + 1)) := by
  refine exists_unif (P := fun (k : Bool × σ) K => ∀ m : ℕ, Ctl D s k.1 (gl (D.half k.1 (D.fan m fun _ => s k.2))) (K * (m + 1)))
    (fun k C C' hC h m => (h m).mono (by gcongr)) ?_
  rintro ⟨b, x⟩
  obtain ⟨T, C, hT⟩ := D.fan_const (s x) (hs x)
  obtain ⟨K, hK, hTK⟩ := exists_unif (κ := T) (P := fun t K => Ctl D s b (gl (D.half b t)) K)
    (fun _ _ _ hC h => h.mono hC) fun t => exists_ctl_half hgen b t
  refine ⟨C * K, by positivity, fun m => ?_⟩
  obtain ⟨l, hl, hlT, hprod⟩ := hT m
  dsimp only
  rw [← hprod]
  refine (ctl_list_prod (fun t ht => hTK ⟨t, ht⟩) l hlT).mono ?_
  calc (l.length : ℝ) * K ≤ ((C * (m + 1) : ℕ) : ℝ) * K := by gcongr
    _ = C * K * (m + 1) := by push_cast; ring
variable (D) (hs : ∀ x, s x * s x = 1)

def cubeHom (b : Bool) (m : ℕ) (x : σ) : (Addr m → ℤˣ) →* G := (D.half b).comp ((D.fan m).comp (signs (s x) (hs x)))

def secP (b : Bool) (m : ℕ) (i : Addr m) (x : σ) : MonoidAlgebra ℝ G := proj ((cubeHom D hs b m x).comp (kill i))

def secR (b : Bool) (m p : ℕ) (i : Addr m) : MonoidAlgebra ℝ G := cesaro (uavg (secP D hs b m i)) p

def smoothL (b : Bool) (m p : ℕ) : MonoidAlgebra ℝ G :=
  uavg fun i : Addr m => gl (D.mag b m * D.half b (D.carry b m i)) * secR D hs b m p i

theorem secR_comm (b : Bool) (m p : ℕ) (i : Addr m) (g : G) :
    gl (D.half b (D.fan m (Pi.mulSingle i g))) * secR D hs b m p i
      = secR D hs b m p i * gl (D.half b (D.fan m (Pi.mulSingle i g))) := by
  set A := gl (D.half b (D.fan m (Pi.mulSingle i g))) with hA
  have h1 : ∀ x, Commute A (secP D hs b m i x) := fun x =>
    commute_proj _ fun γ => ((commute_mulSingle_signs_kill g (s x) (hs x) i γ).map (D.fan m)).map (D.half b)
  have h2 : Commute A (uavg (secP D hs b m i)) := by
    rw [Commute, SemiconjBy, mul_uavg, uavg_mul]; simp only [(h1 _).eq]
  rw [secR, cesaro, mul_uavg, uavg_mul]
  simp only [(h2.pow_right _).eq]
variable [Nonempty σ]

theorem xen_smoothL_le (b : Bool) (m p : ℕ) {K C : ℝ}
    (hK : ∀ x, Ctl D s b (gl (D.half b (D.fan m fun _ => s x))) K)
    (hC : ∀ i x, Ctl D s b (gl (D.half b (D.fan m (Pi.mulSingle i (s x))))) C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ)
    (v : H) : xen D s b Φ (Φ (smoothL D hs b m p) v)
      ≤ (2 * Fintype.card σ * K ^ 2 / 2 ^ m + 4 * Fintype.card σ ^ 2 * C ^ 2 / (p + 1)) * xen D s b Φ v := by
  set E := xen D s b Φ v with hE
  have hE0 : 0 ≤ E := xen_nonneg D s b Φ v
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hN : (Fintype.card (Addr m) : ℝ) = 2 ^ m := by simp [Addr]
  let A : Addr m → σ → MonoidAlgebra ℝ G := fun i x => gl (D.half b (D.fan m (Pi.mulSingle i (s x))))
  let z : Addr m → σ → H := fun i x => Φ (A i x) v - v
  have hAc : ∀ i x, A i x = gl (cubeHom D hs b m x (Pi.mulSingle i (-1))) := fun i x => by
    simp only [A, cubeHom, MonoidHom.comp_apply, signs_mulSingle]
  have hdisp : ∀ x, Φ (gl (D.half b (s x))) (Φ (smoothL D hs b m p) v) - Φ (smoothL D hs b m p) v
      = uavg fun i => Φ (gl (D.mag b m * D.half b (D.carry b m i))) (Φ (secR D hs b m p i) (z i x)) := by
    intro x
    have h1 : gl (D.half b (s x)) * smoothL D hs b m p - smoothL D hs b m p
        = uavg fun i => gl (D.mag b m * D.half b (D.carry b m i)) * (secR D hs b m p i * (A i x - 1)) := by
      rw [smoothL, mul_uavg, uavg_sub]
      congr 1; funext i
      rw [mul_sub, mul_one, mul_sub, ← secR_comm, ← mul_assoc, ← mul_assoc, gl_mul, gl_mul, D.carry_spec]
    have h2 := congrArg (fun a => Φ a v) h1
    simp only [map_sub, map_mul, map_uavg, uavg_apply, LinearMap.sub_apply, Module.End.mul_apply, map_one,
      Module.End.one_apply] at h2
    simpa only [z, map_sub, map_uavg, uavg_apply] using h2
  have hx : ∀ x, ‖Φ (gl (D.half b (s x))) (Φ (smoothL D hs b m p) v) - Φ (smoothL D hs b m p) v‖ ^ 2
      ≤ (2 * K ^ 2 / 2 ^ m + 4 * n * C ^ 2 / (p + 1)) * E := by
    intro x
    have hz : ∀ i, ‖z i x‖ ^ 2 ≤ C ^ 2 * E := by
      intro i
      calc ‖z i x‖ ^ 2 ≤ (C * √E) ^ 2 := by gcongr; exact ((hC i x) H Φ hΦ v).2
        _ = C ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE0]
    have hPs : ∀ i y, (Φ (secP D hs b m i y)).IsSymmetric := fun i y => isSymmetric_proj _ hΦ
    have hPi : ∀ i y, Φ (secP D hs b m i y) * Φ (secP D hs b m i y) = Φ (secP D hs b m i y) := fun i y => by
      rw [← map_mul, secP, proj_mul_proj]
    have hR : ∀ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2 ≤ 2 * ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 + 4 * n / (p + 1) * (C ^ 2 * E) := by
      intro i
      have h1 : Φ (secR D hs b m p i) = cesaro (uavg fun y => Φ (secP D hs b m i y)) p := by
        rw [secR, cesaro, map_uavg, cesaro]; simp only [map_pow, map_uavg]
      have h2 := norm_sq_cesaro_sub_le (fun y => Φ (secP D hs b m i y)) (hPs i) (hPi i) p x (z i x)
      rw [← h1] at h2
      have h3 : ‖Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))‖ ≤ ‖Φ (secP D hs b m i x) (z i x)‖ := by
        rw [h1]
        refine norm_cesaro_le (fun v => ?_) p _
        rw [uavg_apply]
        exact norm_uavg_le fun y => norm_proj_le (hPs i y) (hPi i y) v
      have h4 : Φ (secR D hs b m p i) (z i x) = Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))
          + Φ (secR D hs b m p i) (z i x - Φ (secP D hs b m i x) (z i x)) := by rw [← map_add, add_sub_cancel]
      rw [h4]
      refine (norm_sq_add_le _ _).trans ?_
      have h5 : ‖Φ (secR D hs b m p i) (Φ (secP D hs b m i x) (z i x))‖ ^ 2 ≤ ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 := by gcongr
      have h6 : 2 * n / (p + 1) * ‖z i x‖ ^ 2 ≤ 2 * n / (p + 1) * (C ^ 2 * E) := by gcongr; exact hz i
      have h7 : 4 * n / (p + 1) * (C ^ 2 * E) = 2 * (2 * n / (p + 1) * (C ^ 2 * E)) := by ring
      linarith
    have hsec : ∑ i, ‖Φ (secP D hs b m i x) (z i x)‖ ^ 2 ≤ K ^ 2 * E := by
      have h1 := sum_norm_sq_sector_le (fun i => Φ (A i x)) (fun i => Φ (secP D hs b m i x))
        (Φ (gl (D.half b (D.fan m fun _ => s x)))) (fun i v => hΦ _ v)
        (fun i => by
          rw [← map_mul, hAc, gl_mul, ← map_mul, ← Pi.mulSingle_mul]
          simp [gl_one])
        (fun i => hPs i x) (fun i => hPi i x)
        (fun i j hij => by
          rw [← map_mul, hAc, secP]
          have := gl_mul_proj ((cubeHom D hs b m x).comp (kill j)) (Pi.mulSingle i (-1))
          rw [MonoidHom.comp_apply, kill_mulSingle hij] at this; rw [this])
        (fun i => by
          rw [← map_mul, ← map_mul, hAc, secP]
          have h2 : D.half b (D.fan m fun _ => s x) = (cubeHom D hs b m x).comp (kill i) (fun _ => -1)
              * cubeHom D hs b m x (Pi.mulSingle i (-1)) := by
            rw [MonoidHom.comp_apply, ← map_mul, kill_mul_mulSingle]
            simp only [cubeHom, MonoidHom.comp_apply, signs_neg_one]
          rw [h2, ← gl_mul, ← mul_assoc, proj_mul_gl])
        (fun i => by
          rw [← map_mul, ← map_mul]; congr 1
          exact commute_proj _ fun γ => ((commute_mulSingle_signs_kill (s x) (s x) (hs x) i γ).map (D.fan m)).map (D.half b)) v
      refine h1.trans ?_
      calc _ ≤ (K * √E) ^ 2 := by gcongr; exact ((hK x) H Φ hΦ v).2
        _ = K ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE0]
    rw [hdisp]
    refine (norm_sq_uavg_le _).trans ?_
    simp only [hΦ _ _]
    rw [hN]
    have h1 : ∑ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2 ≤ 2 * (K ^ 2 * E) + 2 ^ m * (4 * n / (p + 1) * (C ^ 2 * E)) := by
      refine (Finset.sum_le_sum fun i _ => hR i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      linarith
    calc ((2 : ℝ) ^ m)⁻¹ * ∑ i, ‖Φ (secR D hs b m p i) (z i x)‖ ^ 2
        ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * (K ^ 2 * E) + 2 ^ m * (4 * n / (p + 1) * (C ^ 2 * E))) := by gcongr
      _ = _ := by field_simp
  calc xen D s b Φ (Φ (smoothL D hs b m p) v) ≤ ∑ _x : σ, (2 * K ^ 2 / 2 ^ m + 4 * n * C ^ 2 / (p + 1)) * E :=
        Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring

theorem exists_smooth (hgen : Subgroup.closure (Set.range s) = ⊤) {ρ : ℝ} (hρ : 0 < ρ) : ∃ m p : ℕ, ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, xen D s b Φ (Φ (smoothL D hs b m p) v) ≤ ρ * xen D s b Φ v := by
  obtain ⟨K, hK, hKc⟩ := exists_ctl_fan_const (D := D) hgen hs
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hlim : Tendsto (fun m : ℕ => 2 * n * (K * (m + 1)) ^ 2 / 2 ^ m) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> norm_num)).comp
      (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul (4 * n * K ^ 2)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply]; push_cast; rw [pow_succ, one_div, inv_pow]; field_simp; ring
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (half_pos hρ))).exists
  obtain ⟨C, hC, hCc⟩ := exists_unif (κ := Bool × Addr m × σ)
    (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.fan m (Pi.mulSingle k.2.1 (s k.2.2))))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  obtain ⟨p, hp⟩ := exists_nat_gt (4 * n ^ 2 * C ^ 2 / (ρ / 2))
  refine ⟨m, p, fun b H _ _ Φ hΦ v => ?_⟩
  refine (xen_smoothL_le D hs b m p (fun x => hKc (b, x) m) (fun i x => hCc (b, i, x)) Φ hΦ v).trans ?_
  have h1 : 4 * n ^ 2 * C ^ 2 / (p + 1) ≤ ρ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hp
    nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) (xen_nonneg D s b Φ v)

theorem exists_drift (hgen : Subgroup.closure (Set.range s) = ⊤) (m p : ℕ) : ∃ C, 0 ≤ C ∧ ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, ‖Φ (smoothL D hs b m p) v - Φ (gl (D.mag b m)) v‖ ≤ C * √(xen D s b Φ v) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := Bool × Addr m) (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.carry k.1 m k.2))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  obtain ⟨C₂, hC₂, h₂⟩ := exists_unif (κ := Bool × σ × Addr m × (Addr m → ℤˣ))
    (P := fun k C => Ctl D s k.1 (gl (D.half k.1 (D.fan m (signs (s k.2.1) (hs k.2.1) (kill k.2.2.1 k.2.2.2))))) C)
    (fun _ _ _ hC h => h.mono hC) fun k => exists_ctl_half hgen _ _
  refine ⟨C₁ + p * C₂, by positivity, fun b H _ _ Φ hΦ v => ?_⟩
  have h3 : smoothL D hs b m p = gl (D.mag b m) * uavg fun i => gl (D.half b (D.carry b m i)) * secR D hs b m p i := by
    rw [smoothL, mul_uavg]; congr 1; funext i; rw [← mul_assoc, gl_mul]
  have h4 : Ctl D s b (uavg fun i => gl (D.half b (D.carry b m i)) * secR D hs b m p i) (C₁ + p * C₂) :=
    Ctl.uavg fun i => (h₁ (b, i)).mul (Ctl.cesaro hC₂ (Ctl.uavg fun x => Ctl.uavg fun γ => h₂ (b, x, i, γ)) p)
  rw [h3, map_mul, Module.End.mul_apply, ← map_sub, hΦ]
  exact (h4 H Φ hΦ v).2
end
end GroupApproximation.TwoTapes
end

/- ## ModelSmooth -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes
noncomputable section

theorem lnorm_lcat_le {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (X : κ → ι → Mat d) :
    lnorm (lcat X) ≤ ∑ k, lnorm (X k) := by
  classical
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => lnorm_nonneg _, ?_⟩
  rw [lsq_lcat]
  simp only [← lnorm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => lnorm_nonneg _

theorem lnorm_lcat_unit {d : ℕ} {ι : Type*} [Fintype ι] (X : ι → Mat d) : lnorm (lcat fun _ : Unit => X) = lnorm X := by
  rw [lnorm, lsq_lcat]; simp [lnorm]
variable {G : Type} [Group G] (D : HalfData G) {σ : Type} [Fintype σ] (s : σ → G)

def genU (M : Model G) (b : Bool) : σ → UMat M.1 := fun x => M.2 (D.half b (s x))

def fdisp (b : Bool) (a : MonoidAlgebra ℝ G) : σ → MonoidAlgebra ℝ G := fun x => gl (D.half b (s x)) * a - a

theorem xen_eq (b : Bool) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (a : MonoidAlgebra ℝ G) (v : H) :
    ∑ x, ‖Φ (fdisp D s b a x) v‖ ^ 2 = xen D s b Φ (Φ a v) := by
  simp only [fdisp, xen, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]

theorem late_energy_act (b : Bool) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (edisp (genU D s M b) (act M.2 Z a) - lcat fun x => act M.2 Z (fdisp D s b a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => late_act_mul (D.half b (s x)) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (genU D s M b) (act M.2 Z a) - (lcat fun x => act M.2 Z (fdisp D s b a x))
      = lcat fun x => lconj (M.2 (D.half b (s x))) (act M.2 Z a) - act M.2 Z (gl (D.half b (s x)) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, fdisp, map_sub, genU]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem late_energy_one (b : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun x => act M.2 Z (fdisp D s b 1 x)) ≤ energy (genU D s M b) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [late_energy_act D s b 1 (half_pos hε), late_act_one (G := G) (div_pos (half_pos hε) hc)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (fdisp D s b 1 x)) (edisp (genU D s M b) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (genU D s M b) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

theorem late_of_exact {κ : Type} [Fintype κ] (b : Bool) (a : κ → MonoidAlgebra ℝ G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * xen D s b Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (genU D s M b) Z + ε := by
  have h1 := transfer a (fdisp D s b 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [xen_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, late_energy_one D s b (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (fdisp D s b 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (fdisp D s b 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (genU D s M b) Z + ε / 2 := by
    calc C * x ≤ C * (energy (genU D s M b) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (genU D s M b) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (genU D s M b) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith
variable (hs : ∀ x, s x * s x = 1)

theorem IsAvg.uavg {κ : Type} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} (h : ∀ k, IsAvg (f k)) : IsAvg (uavg f) :=
  IsAvg.avg h

theorem IsAvg.pow {a : MonoidAlgebra ℝ G} (h : IsAvg a) (k : ℕ) : IsAvg (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact IsAvg.single 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem isAvg_smoothL [Nonempty σ] (b : Bool) (m p : ℕ) : IsAvg (smoothL D hs b m p) :=
  IsAvg.uavg fun _ => (IsAvg.single _).mul (IsAvg.uavg fun _ => (IsAvg.uavg fun _ => IsAvg.uavg fun _ => IsAvg.single _).pow _)
variable [Nonempty σ] (hgen : Subgroup.closure (Set.range s) = ⊤)
include hgen

theorem late_smooth {ρ : ℝ} (hρ : 0 < ρ) : ∃ m p : ℕ, ∀ (b : Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (genU D s M b) (act M.2 Z (smoothL D hs b m p)) ≤ ρ * energy (genU D s M b) Z + ε := by
  obtain ⟨m, p, h⟩ := exists_smooth D hs hgen (sq_pos_of_pos hρ)
  refine ⟨m, p, fun b ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fdisp D s b (smoothL D hs b m p)) hρ.le
    (fun H _ _ Φ hΦ v => by rw [xen_eq]; exact h b H Φ hΦ v) (half_pos hε),
    late_energy_act D s b (smoothL D hs b m p) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (genU D s M b) (act M.2 Z (smoothL D hs b m p)))
    (lcat fun x => act M.2 Z (fdisp D s b (smoothL D hs b m p) x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

theorem late_drift (m p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z (smoothL D hs b m p) - lconj (M.2 (D.mag b m)) Z) ≤ C * energy (genU D s M b) Z + ε := by
  obtain ⟨C, hC, h⟩ := exists_drift D hs hgen m p
  refine ⟨C, hC, fun b ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fun _ : Unit => smoothL D hs b m p - gl (D.mag b m)) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply, ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h b H Φ hΦ v) 2) hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h2

theorem late_chart (b : Bool) (g : G) (hg : ∀ h, ∃ h', g⁻¹ * D.half (!b) h * g = D.half b h') : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (genU D s M (!b)) (lconj (M.2 g) Z) ≤ C * energy (genU D s M b) Z + ε := by
  choose g' hg' using hg
  obtain ⟨C, hC, h⟩ := exists_unif (κ := σ) (P := fun x C => Ctl D s b (gl (D.half b (g' (s x)))) C)
    (fun _ _ _ hC h => h.mono hC) fun x => exists_ctl_half hgen b _
  refine ⟨Fintype.card σ * C, by positivity, fun ε hε => ?_⟩
  have key : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H),
      IsIso Φ → ∀ v, ∑ x, ‖Φ (fdisp D s (!b) (gl g) x) v‖ ^ 2 ≤ (Fintype.card σ * C) ^ 2 * xen D s b Φ v := by
    intro H _ _ Φ hΦ v
    have h1 : ∀ x, ‖Φ (fdisp D s (!b) (gl g) x) v‖ ^ 2 ≤ C ^ 2 * xen D s b Φ v := by
      intro x
      have h2 : ‖Φ (fdisp D s (!b) (gl g) x) v‖ = ‖Φ (gl (D.half b (g' (s x)))) v - v‖ := by
        have e1 : g * D.half b (g' (s x)) = D.half (!b) (s x) * g := by rw [← hg']; group
        rw [← hΦ g (Φ (gl (D.half b (g' (s x)))) v - v), map_sub, gl_apply_mul, e1, fdisp, map_sub, gl_mul,
          LinearMap.sub_apply]
      rw [h2, ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x H Φ hΦ v).2 2
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
    have h3 : (Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
    have h4 : 0 ≤ C ^ 2 * xen D s b Φ v := mul_nonneg (sq_nonneg _) (xen_nonneg D s b Φ v)
    nlinarith
  filter_upwards [late_of_exact D s b (fdisp D s (!b) (gl g)) (by positivity) key (half_pos hε),
    late_energy_act D s (!b) (gl g) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (genU D s M (!b)) (act M.2 Z (gl g))) (lcat fun x => act M.2 Z (fdisp D s (!b) (gl g) x))
  have h4 : act M.2 Z (gl g) = lconj (M.2 g) Z := by rw [gl, act_single, one_smul]
  rw [← h4, energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

theorem late_half (b : Bool) (g : G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 (D.half b g)) Z - Z) ≤ C * energy (genU D s M b) Z + ε := by
  obtain ⟨C, hC, h⟩ := exists_ctl_half (D := D) hgen b g
  refine ⟨C, hC, fun ε hε => ?_⟩
  filter_upwards [late_of_exact D s b (fun _ : Unit => gl (D.half b g) - 1) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply, map_one, Module.End.one_apply,
        ← Real.sq_sqrt (xen_nonneg D s b Φ v), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h H Φ hΦ v).2 2) (half_pos hε),
    late_act_one (G := G) (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h3
  linarith [lnorm_sub_le (lconj (M.2 (D.half b g)) Z) (act M.2 Z 1) Z, h2 ι Z hZ]
end
end GroupApproximation.TwoTapes
end

/- ## Near -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes
noncomputable section
section norm
variable {d : ℕ}

theorem mnorm_add_le (x y : Mat d) : mnorm (x + y) ≤ mnorm x + mnorm y := by
  have h := lnorm_add_le (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) + fun _ => y) = fun _ => x + y from rfl, lnorm_unit, lnorm_unit, lnorm_unit] at h

theorem mnorm_sub_rev (x y : Mat d) : mnorm (x - y) = mnorm (y - x) := by
  have h := lnorm_sub_rev (fun _ : Unit => x) fun _ => y
  rwa [show ((fun _ : Unit => x) - fun _ => y) = fun _ => x - y from rfl,
    show ((fun _ : Unit => y) - fun _ => x) = fun _ => y - x from rfl, lnorm_unit, lnorm_unit] at h

theorem mnorm_sub_le (x y z : Mat d) : mnorm (x - z) ≤ mnorm (x - y) + mnorm (y - z) := by
  simpa using mnorm_add_le (x - y) (y - z)

theorem mnorm_mul_unitary (x : Mat d) (u : UMat d) : mnorm (x * (u : Mat d)) = mnorm x := by
  rw [mnorm, msq_mul_unitary, mnorm]

theorem mnorm_unitary_mul (u : UMat d) (x : Mat d) : mnorm ((u : Mat d) * x) = mnorm x := by
  rw [mnorm, msq_unitary_mul, mnorm]

theorem mnorm_mul_sub_le (u v a b : UMat d) :
    mnorm (((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)) ≤ mnorm ((u : Mat d) - (a : Mat d)) + mnorm ((v : Mat d) - (b : Mat d)) := by
  have e : ((u * v : UMat d) : Mat d) - ((a * b : UMat d) : Mat d)
      = ((u : Mat d) - (a : Mat d)) * (v : Mat d) + (a : Mat d) * ((v : Mat d) - (b : Mat d)) := by
    change (u : Mat d) * (v : Mat d) - (a : Mat d) * (b : Mat d) = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary, mnorm_unitary_mul]
end norm
variable {G : Type} [Group G]

def Near (u : ∀ M : Model G, UMat M.1) (g : G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (M.2 g : Mat M.1)) ≤ ε

theorem mnorm_zero {d : ℕ} : mnorm (0 : Mat d) = 0 := by
  rw [← lnorm_unit]; exact lnorm_zero

theorem Near.of (g : G) : Near (fun M => M.2 g) g := fun ε hε => Eventually.of_forall fun M => by
  rw [sub_self, mnorm_zero]; exact hε.le

theorem Near.mul {u v : ∀ M : Model G, UMat M.1} {g h : G} (hu : Near u g) (hv : Near v h) :
    Near (fun M => u M * v M) (g * h) := by
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  filter_upwards [hu _ h3, hv _ h3, late_mul g h h3] with M h1 h2 h4
  have h5 := mnorm_mul_sub_le (u M) (v M) (M.2 g) (M.2 h)
  rw [mnorm_sub_rev] at h4
  linarith [mnorm_sub_le ((u M * v M : UMat M.1) : Mat M.1) ((M.2 g * M.2 h : UMat M.1) : Mat M.1) (M.2 (g * h) : Mat M.1),
    show mnorm (((M.2 g * M.2 h : UMat M.1) : Mat M.1) - (M.2 (g * h) : Mat M.1)) ≤ ε / 3 from h4]

theorem late_one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G, mnorm ((M.2 (1 : G) : Mat M.1) - 1) ≤ ε := by
  filter_upwards [late_mul (1 : G) 1 hε] with M h1
  rw [mul_one] at h1
  have e : (M.2 (1 : G) : Mat M.1) - (M.2 (1 : G) : Mat M.1) * (M.2 (1 : G) : Mat M.1)
      = (M.2 (1 : G) : Mat M.1) * (1 - (M.2 (1 : G) : Mat M.1)) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rwa [e, mnorm_unitary_mul, mnorm_sub_rev] at h1

theorem Near.inv {u : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) : Near (fun M => (u M)⁻¹) g⁻¹ := by
  intro ε hε
  filter_upwards [(hu.mul (Near.of g⁻¹)) _ (half_pos hε), late_one (G := G) (half_pos hε)] with M h1 h2
  rw [mul_inv_cancel] at h1
  have e : mnorm ((((u M)⁻¹ : UMat M.1) : Mat M.1) - (M.2 g⁻¹ : Mat M.1))
      = mnorm (1 - ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1)) := by
    rw [← mnorm_unitary_mul (u M), Matrix.mul_sub, coe_inv_eq, coe_mul_conjTranspose]; rfl
  rw [e, mnorm_sub_rev]
  linarith [mnorm_sub_le ((u M * M.2 g⁻¹ : UMat M.1) : Mat M.1) (M.2 (1 : G) : Mat M.1) 1]

theorem Near.lconj_sub {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z → lnorm (lconj (u M) Z - lconj (v M) Z) ≤ ε := by
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [hu _ h4, hv _ h4] with M h1 h2 ι _ Z hZ
  rw [mnorm_sub_rev] at h2
  linarith [lnorm_lconj_sub_le (u M) (v M) hZ, mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

theorem late_commute {g h : G} (hc : Commute g h) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) ≤ ε := by
  filter_upwards [((Near.of g).mul (Near.of h)) _ (half_pos hε), ((Near.of h).mul (Near.of g)) _ (half_pos hε)] with M h1 h2
  rw [hc.eq] at h1
  rw [mnorm_sub_rev] at h2
  have h3 := mnorm_sub_le ((M.2 g * M.2 h : UMat M.1) : Mat M.1) (M.2 (h * g) : Mat M.1) ((M.2 h * M.2 g : UMat M.1) : Mat M.1)
  change mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) ≤ _ at h3
  linarith

theorem late_comm_lower (g h : G) {c : ℝ} (hc : 0 < c) : ∀ᶠ M in late G,
    c ≤ mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) - 1) →
      c / 2 ≤ mnorm ((M.2 g : Mat M.1) * (M.2 h : Mat M.1) - (M.2 h : Mat M.1) * (M.2 g : Mat M.1)) := by
  have h6 : 0 < c / 6 := by positivity
  filter_upwards [late_mul (g * h * (h * g)⁻¹) (h * g) h6, late_mul g h h6, late_mul h g h6] with M h1 h2 h3 hM
  rw [inv_mul_cancel_right] at h1
  rw [mnorm_sub_rev] at h1 h3
  have e : mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) - 1)
      = mnorm ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) * (M.2 (h * g) : Mat M.1) - (M.2 (h * g) : Mat M.1)) := by
    rw [← mnorm_mul_unitary _ (M.2 (h * g)), Matrix.sub_mul, Matrix.one_mul]
  rw [e] at hM
  have t1 := mnorm_sub_le ((M.2 (g * h * (h * g)⁻¹) : Mat M.1) * (M.2 (h * g) : Mat M.1)) (M.2 (g * h) : Mat M.1) (M.2 (h * g) : Mat M.1)
  have t2 := mnorm_sub_le (M.2 (g * h) : Mat M.1) ((M.2 g : Mat M.1) * (M.2 h : Mat M.1)) (M.2 (h * g) : Mat M.1)
  have t3 := mnorm_sub_le ((M.2 g : Mat M.1) * (M.2 h : Mat M.1)) ((M.2 h : Mat M.1) * (M.2 g : Mat M.1)) (M.2 (h * g) : Mat M.1)
  linarith
end
end GroupApproximation.TwoTapes
end

/- ## LeaveOneOut -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes
noncomputable section

theorem exists_params {C₁ C₂ C₃ ρ η ε : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ : 3 * C₁ * ρ ≤ √η / 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) : ∃ α ε₁ : ℝ, 0 < α ∧ 0 < ε₁ ∧
      3 * ρ * (C₁ * (ρ * α + ε₁) + ε₁) + ε₁ ≤ √η * α ∧
      3 * (C₂ * α + 2 * ε₁) + (C₂ * (3 * (C₁ * (ρ * α + ε₁) + ε₁)) + ε₁) ≤ η ∧ C₃ * α + 2 * ε₁ ≤ ε := by
  set S := 3 * C₁ + 3 * C₂ + 3 * (C₂ * C₁) + C₃ + 7 with hS
  have h12 : 0 ≤ C₂ * C₁ := mul_nonneg h₂ h₁
  have hS0 : 0 < S := by positivity
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hq1 : √η ≤ 1 := Real.sqrt_le_one.2 hη1
  set a := min η ε / (2 * S) with ha
  have ha0 : 0 < a := div_pos (lt_min hη0 hε) (by positivity)
  have haS : 2 * S * a = min η ε := by rw [ha]; field_simp
  set e := √η * a / (2 * S) with he
  have he0 : 0 < e := by positivity
  have heS : 2 * S * e = √η * a := by rw [he]; field_simp
  have hea : e ≤ a := by
    have : 2 * S * e ≤ 2 * S * a := by rw [heS]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hSa : S * a ≤ min η ε / 2 := by linarith
  have hSe : S * e ≤ min η ε / 2 := (mul_le_mul_of_nonneg_left hea hS0.le).trans hSa
  have hm1 := min_le_left η ε
  have hm2 := min_le_right η ε
  have p1 := mul_nonneg h₁ he0.le
  have p2 := mul_nonneg h₂ he0.le
  have p3 := mul_nonneg h₃ he0.le
  have p12 := mul_nonneg h12 he0.le
  have q1 := mul_nonneg h₁ ha0.le
  have q2 := mul_nonneg h₂ ha0.le
  have q3 := mul_nonneg h₃ ha0.le
  have q12 := mul_nonneg h12 ha0.le
  have hSe' : S * e = 3 * (C₁ * e) + 3 * (C₂ * e) + 3 * (C₂ * C₁ * e) + C₃ * e + 7 * e := by rw [hS]; ring
  have hSa' : S * a = 3 * (C₁ * a) + 3 * (C₂ * a) + 3 * (C₂ * C₁ * a) + C₃ * a + 7 * a := by rw [hS]; ring
  refine ⟨a, e, ha0, he0, ?_, ?_, by linarith⟩
  · have r1 : 3 * C₁ * ρ * (ρ * a) ≤ √η / 2 * a := by
      calc 3 * C₁ * ρ * (ρ * a) ≤ √η / 2 * (1 * a) := by gcongr
        _ = √η / 2 * a := by ring
    have r2 : ρ * (C₁ * e) ≤ C₁ * e := mul_le_of_le_one_left p1 hρ1
    have r3 : ρ * e ≤ e := mul_le_of_le_one_left he0.le hρ1
    have r4 : 3 * ρ * (C₁ * (ρ * a + e) + e) + e = 3 * C₁ * ρ * (ρ * a) + 3 * (ρ * (C₁ * e)) + 3 * (ρ * e) + e := by ring
    rw [r4]; linarith
  · have r1 : ρ * (C₂ * C₁ * a) ≤ C₂ * C₁ * a := mul_le_of_le_one_left q12 hρ1
    have r2 : 3 * (C₂ * a + 2 * e) + (C₂ * (3 * (C₁ * (ρ * a + e) + e)) + e)
        = 3 * (C₂ * a) + 7 * e + 3 * (ρ * (C₂ * C₁ * a)) + 3 * (C₂ * C₁ * e) + 3 * (C₂ * e) := by ring
    rw [r2]; linarith
variable {G : Type} [Group G]

def roomIdx {n : ℕ} (t : Option (Fin n)) : ℕ := t.elim 0 fun j => (j : ℕ) + 1

theorem roomIdx_ne {n : ℕ} {i : Fin n} {t : Option (Fin n)} (h : t ≠ some i) : roomIdx (some i) ≠ roomIdx t := by
  cases t with
  | none => simp [roomIdx]
  | some j => simp only [roomIdx, Option.elim, ne_eq, Nat.add_right_cancel_iff, ← Fin.ext_iff]; exact fun e => h (by rw [e])

theorem lconj_unit {d : ℕ} (u v : UMat d) : lconj u (fun _ : Unit => (v : Mat d)) = fun _ => ((u * v * u⁻¹ : UMat d) : Mat d) := rfl

theorem pairQ_conj {d : ℕ} (u v : UMat d) : pairQ (u * v * u⁻¹) = lconj u (pairQ v) := by
  rw [pairQ, pairQ, lconj_lsymm, lconj_unit]

theorem lnorm_comm_eq {d : ℕ} {ι : Type*} [Fintype ι] (u : UMat d) (X : ι → Mat d) :
    lnorm (fun i => (u : Mat d) * X i - X i * (u : Mat d)) = lnorm (lconj u X - X) := by
  rw [lnorm, lnorm, lsq, lsq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← msq_mul_unitary ((lconj u X - X) i) u]
  congr 1
  simp only [lconj, Pi.sub_apply, Matrix.sub_mul, Matrix.mul_assoc, coe_conjTranspose_mul, Matrix.mul_one]

theorem lnorm_comm_room {d : ℕ} {ι : Type*} [Fintype ι] (u v : UMat d) (X : ι → Mat d) :
    lnorm (fun i => (u : Mat d) * lconj v X i - lconj v X i * (u : Mat d)) = lnorm (lconj (v⁻¹ * u * v) X - X) := by
  rw [lnorm_comm_eq, ← lnorm_lconj v⁻¹, lconj_sub, lconj_inv_lconj, ← lconj_mul, ← lconj_mul, mul_assoc]

theorem energy_unit_le {d : ℕ} {σ : Type*} [Fintype σ] (u : σ → UMat d) (v : UMat d) {r : ℝ}
    (h : ∀ x, mnorm ((u x : Mat d) * (v : Mat d) - (v : Mat d) * (u x : Mat d)) ≤ r) :
    energy u (fun _ : Unit => (v : Mat d)) ≤ Fintype.card σ * r := by
  rw [energy_eq, edisp]
  refine (lnorm_lcat_le _).trans ?_
  calc ∑ x, lnorm (lconj (u x) (fun _ : Unit => (v : Mat d)) - fun _ : Unit => (v : Mat d)) ≤ ∑ _x : σ, r :=
        Finset.sum_le_sum fun x _ => by
          have h1 := h x
          rw [← lnorm_unit] at h1
          rw [← lnorm_comm_eq]
          exact h1
    _ = Fintype.card σ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
variable (D : HalfData G) {σ : Type} [Fintype σ] [Nonempty σ] (s : σ → G) (hs : ∀ x, s x * s x = 1)

theorem late_good_pairQ (b : Bool) (k : G) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ M in late G, Good (genU D s M b) α (pairQ (M.2 (D.half (!b) k))) := by
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have hcomm : ∀ x, Commute (D.half b (s x)) (D.half (!b) k) := fun x => by
    cases b
    · exact D.half_comm _ _
    · exact (D.half_comm _ _).symm
  filter_upwards [(eventually_all (ι := σ)).2 fun x => late_commute (hcomm x) (div_pos hα hc)] with M hM
  refine ⟨LSym.lsymm _, Full.pairQ _, ?_⟩
  rw [pairQ, energy_lsymm]
  refine (energy_unit_le (genU D s M b) (M.2 (D.half (!b) k)) (r := α / Fintype.card σ) fun x => hM x).trans_eq ?_
  field_simp

def roomElt (b : Bool) (m : ℕ) {n : ℕ} (t : Option (Fin n)) : G := D.chart b (roomIdx t) * D.mag b m

def ChartBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ M : Model G in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
    energy (genU D s M (!b)) (lconj (M.2 g) Z) ≤ C * energy (genU D s M b) Z + e

def HalfBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ M : Model G in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
    lnorm (lconj (M.2 (D.half b g)) Z - Z) ≤ C * energy (genU D s M b) Z + e
variable {D s} in
theorem ChartBound.mono {b : Bool} {g : G} {C C' : ℝ} (h : ChartBound D s b g C) (hC : C ≤ C') : ChartBound D s b g C' := by
  intro e he
  filter_upwards [h e he] with M hM ι _ Z hZ
  have h1 := mul_le_mul_of_nonneg_right hC (energy_nonneg (genU D s M b) Z)
  linarith [hM ι Z hZ]
variable {D s} in
theorem HalfBound.mono {b : Bool} {g : G} {C C' : ℝ} (h : HalfBound D s b g C) (hC : C ≤ C') : HalfBound D s b g C' := by
  intro e he
  filter_upwards [h e he] with M hM ι _ Z hZ
  have h1 := mul_le_mul_of_nonneg_right hC (energy_nonneg (genU D s M b) Z)
  linarith [hM ι Z hZ]

theorem exists_tolerance {C₁ ε : ℝ} (hC₁ : 0 ≤ C₁) (hε : 0 < ε) : ∃ η ρ : ℝ, 0 < η ∧ η ≤ 1 ∧ √η ≤ ε / 3 ∧ η ≤ √η ∧
    0 < ρ ∧ ρ ≤ 1 ∧ 3 * C₁ * ρ ≤ √η / 2 := by
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 ((ε / 3) ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hqε : √η ≤ ε / 3 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [hη]; exact min_le_right _ _⟩
  refine ⟨η, min 1 (√η / (6 * C₁ + 1)), hη0, hη1, hqε, Real.le_sqrt_of_sq_le (by nlinarith),
    lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  calc 3 * C₁ * min 1 (√η / (6 * C₁ + 1)) ≤ 3 * C₁ * (√η / (6 * C₁ + 1)) := by gcongr; exact min_le_right _ _
    _ = (6 * C₁) * (√η / (6 * C₁ + 1)) / 2 := by ring
    _ ≤ (6 * C₁ + 1) * (√η / (6 * C₁ + 1)) / 2 := by gcongr; linarith
    _ = √η / 2 := by field_simp

theorem roomElt_quot (b : Bool) (m : ℕ) {n : ℕ} (i : Fin n) (t : Option (Fin n)) :
    (roomElt D b m (some i))⁻¹ * roomElt D b m t
      = D.mag (!b) m * ((D.chart b (roomIdx (some i)))⁻¹ * D.chart b (roomIdx t)) * D.mag b m := by
  rw [D.mag_not]; simp only [roomElt]; group

theorem exists_half_elt (b : Bool) (m : ℕ) {n : ℕ} (j : Fin n) (y : G) : ∃ g', (roomElt D b m (some j))⁻¹
    * (roomElt D b m (none : Option (Fin n)) * D.half (!b) y * (roomElt D b m (none : Option (Fin n)))⁻¹)
    * roomElt D b m (some j) = D.half b g' := by
  obtain ⟨g', hg'⟩ := D.room_conj b m (roomIdx_ne (i := j) (t := none) (by simp)) y
  refine ⟨g', ?_⟩
  rw [← hg']; simp only [roomElt]; group

theorem size_ne_zero {d : ℕ} {x : Mat d} {κ : ℝ} (hκ : 0 < κ) (h : κ ≤ mnorm x) : d ≠ 0 := by
  rintro rfl
  rw [mnorm, msq, Nat.cast_zero, div_zero, Real.sqrt_zero] at h
  linarith

theorem mnorm_comm_conj {d : ℕ} (p y z : UMat d) :
    mnorm (((p * y * p⁻¹ : UMat d) : Mat d) * ((p * z * p⁻¹ : UMat d) : Mat d)
        - ((p * z * p⁻¹ : UMat d) : Mat d) * ((p * y * p⁻¹ : UMat d) : Mat d))
      = mnorm ((y : Mat d) * (z : Mat d) - (z : Mat d) * (y : Mat d)) := by
  have e1 : ∀ y z : UMat d, ((p * y * p⁻¹ : UMat d) : Mat d) * ((p * z * p⁻¹ : UMat d) : Mat d)
      = (p : Mat d) * ((y : Mat d) * (z : Mat d)) * (p : Mat d)ᴴ := by
    intro y z
    change (((p * y * p⁻¹) * (p * z * p⁻¹) : UMat d) : Mat d) = ((p * (y * z) * p⁻¹ : UMat d) : Mat d)
    congr 1; group
  rw [e1, e1, ← Matrix.sub_mul, ← Matrix.mul_sub, mnorm, mnorm, msq_conj]
include hs in
theorem exists_rooms (hgen : Subgroup.closure (Set.range s) = ⊤) (h k : G) {n : ℕ} (hn : 2 ≤ n) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᶠ M in late G, (∀ b, κ ≤ mnorm ((M.2 (D.half b h) : Mat M.1) * (M.2 (D.half b k) : Mat M.1)
      - (M.2 (D.half b k) : Mat M.1) * (M.2 (D.half b h) : Mat M.1))) → Nonempty (Rooms M.1 n ε κ) := by
  classical
  let ch : Bool → Fin n → Option (Fin n) → G := fun b i t => (D.chart b (roomIdx (some i)))⁻¹ * D.chart b (roomIdx t)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})
    (P := fun q C => ChartBound D s q.1.1 (ch q.1.1 q.1.2.1 q.1.2.2) C) (fun _ _ _ hCC hq => hq.mono hCC)
    (fun q => late_chart D s hgen q.1.1 _ (D.chart_spec q.1.1 _ _ (roomIdx_ne q.2)))
  obtain ⟨η, ρ, hη0, hη1, hqε, hηq, hρ0, hρ1, hρC⟩ := exists_tolerance hC₁ hε
  obtain ⟨m, p, hsm⟩ := late_smooth D s hs hgen hρ0
  obtain ⟨C₂, hC₂, hdr⟩ := late_drift D s hs hgen m p
  choose w hw using fun q : Bool × Fin n × Bool => exists_half_elt D q.1 m q.2.1 (if q.2.2 then h else k)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_unif (κ := Bool × Fin n × Bool) (P := fun q C => HalfBound D s q.1 (w q) C)
    (fun _ _ _ hCC hq => hq.mono hCC) (fun q => late_half D s hgen q.1 (w q))
  obtain ⟨α, ε₁, hα, hε₁, hnum1, hnum2, hnum3⟩ := exists_params hC₁ hC₂ hC₃ hρ0 hρ1 hρC hη0 hη1 hε
  let P : ∀ M : Model G, Bool → Option (Fin n) → UMat M.1 := fun M b t => M.2 (roomElt D b m t)
  let R : ∀ M : Model G, Bool → G → UMat M.1 := fun M b y => P M b none * M.2 (D.half (!b) y) * (P M b none)⁻¹
  have ev1 := (eventually_all (ι := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})).2 fun q => h₁ q ε₁ hε₁
  have ev2 := (eventually_all (ι := Bool)).2 fun b => hsm b ε₁ hε₁
  have ev3 := (eventually_all (ι := Bool)).2 fun b => hdr b ε₁ hε₁
  have ev4 := (eventually_all (ι := Bool × Fin n × Bool)).2 fun q => h₃ q ε₁ hε₁
  have ev5 := (eventually_all (ι := Bool)).2 fun b => late_good_pairQ D s b k hα
  have ev6 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    Near.lconj_sub (u := fun M => (P M q.1 (some q.2.1))⁻¹ * P M q.1 q.2.2)
      (v := fun M => M.2 (D.mag (!q.1) m) * M.2 (ch q.1 q.2.1 q.2.2) * M.2 (D.mag q.1 m))
      (g := (roomElt D q.1 m (some q.2.1))⁻¹ * roomElt D q.1 m q.2.2)
      ((Near.of _).inv.mul (Near.of _))
      (by rw [roomElt_quot]; exact ((Near.of _).mul (Near.of _)).mul (Near.of _)) hε₁
  have ev7 := (eventually_all (ι := Bool × Fin n × Bool)).2 fun q =>
    Near.lconj_sub (u := fun M => (P M q.1 (some q.2.1))⁻¹ * R M q.1 (if q.2.2 then h else k) * P M q.1 (some q.2.1))
      (v := fun M => M.2 (D.half q.1 (w q))) (g := D.half q.1 (w q))
      (by
        rw [← hw q]
        exact ((Near.of _).inv.mul (((Near.of _).mul (Near.of _)).mul (Near.of _).inv)).mul (Near.of _)) (Near.of _) hε₁
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with M e1 e2 e3 e4 e5 e6 e7 hsep
  have hd : M.1 ≠ 0 := size_ne_zero hκ (hsep false)
  have hcomm : ∀ (b : Bool) (y : Bool) {ι : Type} [Fintype ι] (X : ι → Mat M.1), Good (genU D s M b) α X → ∀ j : Fin n,
      lnorm (fun i => (R M b (if y then h else k) : Mat M.1) * lconj (P M b (some j)) X i
        - lconj (P M b (some j)) X i * (R M b (if y then h else k) : Mat M.1)) ≤ ε := by
    intro b y ι _ X hX j
    rw [lnorm_comm_room]
    have h1 := e7 (b, j, y) ι X hX.2.1.bdd
    have h2 := e4 (b, j, y) ι X hX.2.1.bdd
    have h3 : C₃ * energy (genU D s M b) X ≤ C₃ * α := by gcongr; exact hX.2.2
    dsimp only at h1 h2
    linarith [lnorm_sub_le (lconj ((P M b (some j))⁻¹ * R M b (if y then h else k) * P M b (some j)) X)
      (lconj (M.2 (D.half b (w (b, j, y)))) X) X]
  refine ⟨{ σ := σ, gen := genU D s M, α := α, hα := hα.le, p := fun b j => P M b (some j), H := fun b => R M b h, B := fun b => R M b k,
            sep := ?_, commH := fun b _ _ X hX j => hcomm b true X hX j,
            commB := fun b _ _ X hX j => hcomm b false X hX j, leave := ?_ }⟩
  · intro b
    exact (hsep (!b)).trans_eq (mnorm_comm_conj (P M b none) (M.2 (D.half (!b) h)) (M.2 (D.half (!b) k))).symm
  · intro b ι _ X hX i
    haveI : Nonempty {j : Fin n // j ≠ i} := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨j, hj⟩ := exists_ne i; exact ⟨⟨j, hj⟩⟩
    let lab : Option {j : Fin n // j ≠ i} → Option (Fin n) := fun t => t.map Subtype.val
    have hlab : ∀ t, lab t ≠ some i := by
      rintro (_ | ⟨j, hj⟩)
      · simp [lab]
      · simpa [lab] using hj
    obtain ⟨μ, iμ, E, W, hE, hW, hEW⟩ := leave_core hd (genU D s M b) (genU D s M (!b))
      (fun ι _ Z => act M.2 Z (smoothL D hs b m p)) (fun ι _ Z => act M.2 Z (smoothL D hs (!b) m p))
      (M.2 (D.mag b m)) (M.2 (D.mag (!b) m)) (fun t => M.2 (ch b i (lab t))) (fun t => (P M b (some i))⁻¹ * P M b (lab t))
      hρ0.le hε₁.le hC₁ hC₂ hη0 hη1 hα.le
      (fun ι _ Z hZ => (isAvg_smoothL D s hs b m p).bdd M.2 hZ) (fun ι _ Z hZ => (isAvg_smoothL D s hs (!b) m p).bdd M.2 hZ)
      (fun ι _ Z hZ => e2 b ι Z hZ) (fun ι _ Z hZ => e2 (!b) ι Z hZ)
      (fun ι _ Z hZ => e3 b ι Z hZ) (fun ι _ Z hZ => e3 (!b) ι Z hZ)
      (fun t ι _ Z hZ => e1 ⟨(b, i, lab t), hlab t⟩ ι Z hZ)
      (fun t ι _ Z hZ => by simpa only [lconj_mul] using e6 (b, i, lab t) ι Z hZ)
      hnum1 hnum2 hX (e5 b)
    refine ⟨μ, iμ, E, W, ?_, hW, hEW.trans (by linarith)⟩
    rw [hE]
    refine congrArg cov ?_
    have hR : R M b k = P M b none * M.2 (D.half (!b) k) * (P M b none)⁻¹ := rfl
    rw [testList_eq, lconj_mixT, lconj_lavg, hR, pairQ_conj, ← lconj_mul]
    simp only [← lconj_mul]
    rfl
end
end GroupApproximation.TwoTapes
end

/- ## Lamps.Control -/
section
namespace GroupApproximation.TwoTapes.Lamps
open scoped InnerProductSpace
noncomputable section
variable {G : Type} [Group G] {σ : Type} [Fintype σ]

def en (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : ℝ := ∑ x, ‖Φ (gl (u x)) v - v‖ ^ 2

theorem en_nonneg (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (v : H) : 0 ≤ en u Φ v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def Ctl (u : σ → G) (a : MonoidAlgebra ℝ G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, ‖Φ a v‖ ≤ ‖v‖ ∧ ‖Φ a v - v‖ ≤ C * √(en u Φ v)
variable {u : σ → G}

theorem Ctl.sq_le {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl u a C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ) (v : H) :
    ‖Φ a v - v‖ ^ 2 ≤ C ^ 2 * en u Φ v := by
  rw [← Real.sq_sqrt (en_nonneg u Φ v), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h H Φ hΦ v).2 2

theorem Ctl.weaken {a : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl u a C) (hC : C ≤ C') : Ctl u a C' :=
  fun H _ _ Φ hΦ v => ⟨(h H Φ hΦ v).1, (h H Φ hΦ v).2.trans (by gcongr)⟩

theorem ctl_one : Ctl u 1 0 := fun H _ _ Φ _ v => by
  rw [map_one, Module.End.one_apply]; exact ⟨le_rfl, by simp⟩

theorem Ctl.comp {a a' : MonoidAlgebra ℝ G} {C C' : ℝ} (h : Ctl u a C) (h' : Ctl u a' C') :
    Ctl u (a * a') (C + C') := by
  intro H _ _ Φ hΦ v
  rw [map_mul, Module.End.mul_apply]
  refine ⟨((h H Φ hΦ _).1).trans (h' H Φ hΦ v).1, ?_⟩
  have h1 : Φ a (Φ a' v) - v = Φ a (Φ a' v - v) + (Φ a v - v) := by rw [map_sub]; abel
  rw [h1, add_mul, add_comm (C * _)]
  exact (norm_add_le _ _).trans (add_le_add (((h H Φ hΦ _).1).trans (h' H Φ hΦ v).2) (h H Φ hΦ v).2)

theorem ctl_avg {κ : Type*} [Fintype κ] [Nonempty κ] {f : κ → MonoidAlgebra ℝ G} {C : ℝ}
    (h : ∀ k, Ctl u (f k) C) : Ctl u (uavg f) C := by
  intro H _ _ Φ hΦ v
  rw [map_uavg, uavg_apply]
  refine ⟨norm_uavg_le fun k => (h k H Φ hΦ v).1, ?_⟩
  have e : (uavg fun k => Φ (f k) v) - v = uavg fun k => Φ (f k) v - v := by
    rw [← uavg_sub, uavg_const]
  rw [e]; exact norm_uavg_le fun k => (h k H Φ hΦ v).2

theorem Ctl.npow {a : MonoidAlgebra ℝ G} {C : ℝ} (h : Ctl u a C) (k : ℕ) : Ctl u (a ^ k) (k * C) := by
  induction k with
  | zero => simpa using (ctl_one : Ctl u 1 0)
  | succ k ih => rw [pow_succ]; exact (ih.comp h).weaken (by push_cast; linarith)

theorem Ctl.ces {a : MonoidAlgebra ℝ G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl u a C) (p : ℕ) :
    Ctl u (cesaro a p) (p * C) :=
  ctl_avg fun k => (h.npow _).weaken (by gcongr; exact_mod_cast Nat.le_of_lt_succ k.2)

theorem exists_ctl {g : G} (hg : g ∈ Subgroup.closure (Set.range u)) : ∃ C, 0 ≤ C ∧ Ctl u (gl g) C := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨1, zero_le_one, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun x => ‖Φ (gl (u x)) v - v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  | one => exact ⟨0, le_rfl, by rw [gl_one]; exact ctl_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, h⟩ := hx
    obtain ⟨C', hC', h'⟩ := hy
    exact ⟨C + C', add_nonneg hC hC', by rw [← gl_mul]; exact h.comp h'⟩
  | inv x _ hx =>
    obtain ⟨C, hC, h⟩ := hx
    refine ⟨C, hC, fun H _ _ Φ hΦ v => ⟨(hΦ _ v).le, ?_⟩⟩
    have h1 : ‖Φ (gl x⁻¹) v - v‖ = ‖Φ (gl x) v - v‖ := by
      rw [← hΦ x, map_sub, gl_apply_mul, mul_inv_cancel, gl_apply_one, norm_sub_rev]
    rw [h1]; exact (h H Φ hΦ v).2

theorem mem_closure_range {P : Type} [Group P] {s : σ → P} (hgen : Subgroup.closure (Set.range s) = ⊤)
    (f : P →* G) (a : P) : f a ∈ Subgroup.closure (Set.range fun x => f (s x)) := by
  have h1 : a ∈ (Subgroup.closure (Set.range fun x => f (s x))).comap f := by
    have h2 : Subgroup.closure (Set.range s) ≤ (Subgroup.closure (Set.range fun x => f (s x))).comap f := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact Subgroup.subset_closure ⟨x, rfl⟩
    exact h2 (by rw [hgen]; exact Subgroup.mem_top a)
  exact h1
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Late -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes.Lamps
noncomputable section
variable {G : Type} [Group G] {σ : Type} [Fintype σ]

def fam (M : Model G) (u : σ → G) : σ → UMat M.1 := fun x => M.2 (u x)

def fdisp (u : σ → G) (a : MonoidAlgebra ℝ G) : σ → MonoidAlgebra ℝ G := fun x => gl (u x) * a - a

theorem en_eq (u : σ → G) {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (a : MonoidAlgebra ℝ G) (v : H) :
    ∑ x, ‖Φ (fdisp u a x) v‖ ^ 2 = en u Φ (Φ a v) := by
  simp only [fdisp, en, map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply]

theorem late_energy_act (u : σ → G) (a : MonoidAlgebra ℝ G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (edisp (fam M u) (act M.2 Z a) - lcat fun x => act M.2 Z (fdisp u a x)) ≤ ε := by
  have hc : (0 : ℝ) < Fintype.card σ + 1 := by positivity
  have h := (eventually_all (ι := σ)).2 fun x => late_act_mul (u x) a (div_pos hε hc)
  filter_upwards [h] with M hM ι _ Z hZ
  have e : edisp (fam M u) (act M.2 Z a) - (lcat fun x => act M.2 Z (fdisp u a x))
      = lcat fun x => lconj (M.2 (u x)) (act M.2 Z a) - act M.2 Z (gl (u x) * a) := by
    ext p : 1; simp only [edisp, lcat, Pi.sub_apply, fdisp, map_sub, fam]; abel
  rw [e]
  refine (lnorm_lcat_le _).trans ?_
  calc _ ≤ ∑ _x : σ, ε / (Fintype.card σ + 1) := Finset.sum_le_sum fun x _ => by
        rw [lnorm_sub_rev]; exact hM x ι Z hZ
    _ = Fintype.card σ * (ε / (Fintype.card σ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ + 1) * (ε / (Fintype.card σ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem late_energy_one (u : σ → G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun x => act M.2 Z (fdisp u 1 x)) ≤ energy (fam M u) Z + ε := by
  have hc : (0 : ℝ) < 2 * Fintype.card σ + 1 := by positivity
  filter_upwards [late_energy_act u 1 (half_pos hε), late_act_one (G := G) (div_pos (half_pos hε) hc)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  have h4 := lnorm_le_add (lcat fun x => act M.2 Z (fdisp u 1 x)) (edisp (fam M u) (act M.2 Z 1))
  rw [lnorm_sub_rev, ← energy_eq] at h4
  have h5 := energy_le_add (fam M u) (act M.2 Z 1) Z
  have h6 : 2 * Fintype.card σ * lnorm (act M.2 Z 1 - Z) ≤ ε / 2 := by
    calc _ ≤ 2 * Fintype.card σ * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; exact h2 ι Z hZ
      _ ≤ (2 * Fintype.card σ + 1) * (ε / 2 / (2 * Fintype.card σ + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  linarith

theorem late_of_exact {κ : Type} [Fintype κ] (u : σ → G) (a : κ → MonoidAlgebra ℝ G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, ∑ k, ‖Φ (a k) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * energy (fam M u) Z + ε := by
  have h1 := transfer a (fdisp u 1) (C ^ 2) (fun H _ _ Φ hΦ v => by
    rw [en_eq, map_one, Module.End.one_apply]; exact h H Φ hΦ v) (sq_pos_of_pos (half_pos hε))
  have hc : 0 < C + 1 := by linarith
  filter_upwards [h1, late_energy_one u (div_pos (half_pos hε) hc)] with M hM h2 ι _ Z hZ
  have h3 := hM ι Z hZ
  rw [← lsq_lcat, ← lsq_lcat] at h3
  set x := lnorm (lcat fun l => act M.2 Z (fdisp u 1 l)) with hx
  have hx0 : 0 ≤ x := lnorm_nonneg _
  have h4 : lnorm (lcat fun k => act M.2 Z (a k)) ≤ C * x + ε / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h3.trans ?_⟩
    rw [← lnorm_sq (lcat fun l => act M.2 Z (fdisp u 1 l)), ← hx]
    have : 0 ≤ C * x * ε := by positivity
    nlinarith
  have h5 : C * x ≤ C * energy (fam M u) Z + ε / 2 := by
    calc C * x ≤ C * (energy (fam M u) Z + ε / 2 / (C + 1)) := by gcongr; exact h2 ι Z hZ
      _ = C * energy (fam M u) Z + C * (ε / 2 / (C + 1)) := by ring
      _ ≤ C * energy (fam M u) Z + (C + 1) * (ε / 2 / (C + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  linarith

theorem late_energy_le (u u' : σ → G) (a : MonoidAlgebra ℝ G) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v, en u' Φ (Φ a v) ≤ r ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      energy (fam M u') (act M.2 Z a) ≤ r * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fdisp u' a) hr
    (fun H _ _ Φ hΦ v => by rw [en_eq]; exact h H Φ hΦ v) (half_pos hε),
    late_energy_act u' a (half_pos hε)] with M h1 h2 ι _ Z hZ
  have h3 := lnorm_le_add (edisp (fam M u') (act M.2 Z a)) (lcat fun x => act M.2 Z (fdisp u' a x))
  rw [energy_eq]
  linarith [h1 ι Z hZ, h2 ι Z hZ]

theorem late_near_le (u : σ → G) (a : MonoidAlgebra ℝ G) (g : G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ → ∀ v,
        ‖Φ a v - Φ (gl g) v‖ ^ 2 ≤ C ^ 2 * en u Φ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (act M.2 Z a - lconj (M.2 g) Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_of_exact u (fun _ : Unit => a - gl g) hC
    (fun H _ _ Φ hΦ v => by
      rw [Fintype.sum_unique, map_sub, LinearMap.sub_apply]; exact h H Φ hΦ v) hε] with M h1 ι _ Z hZ
  have h2 := h1 ι Z hZ
  rwa [lnorm_lcat_unit, map_sub, gl, act_single, one_smul] at h2

theorem late_ctl {u : σ → G} {g : G} {C : ℝ} (hC : 0 ≤ C) (h : Ctl u (gl g) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, ∀ (ι : Type) [Fintype ι] (Z : ι → Mat M.1), Bdd Z →
      lnorm (lconj (M.2 g) Z - Z) ≤ C * energy (fam M u) Z + ε := by
  filter_upwards [late_near_le u (gl g) 1 hC (fun H _ _ Φ hΦ v => by
      rw [gl_apply_one]; exact h.sq_le Φ hΦ v) (half_pos hε), late_lconj_one (G := G) (half_pos hε)]
    with M h1 h2 ι _ Z hZ
  have h3 := h1 ι Z hZ
  rw [gl, act_single, one_smul] at h3
  linarith [lnorm_sub_le (lconj (M.2 g) Z) (lconj (M.2 1) Z) Z, h2 ι Z hZ]
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Signed -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv
open scoped symmDiff

structure SPerm (X : Type*) where
  perm : Perm X
  sgn : X → ℤˣ
namespace SPerm
variable {X Y T I : Type*}

theorem ext {a b : SPerm X} (h : a.perm = b.perm) (k : a.sgn = b.sgn) : a = b := by
  cases a
  cases b
  congr

instance : Mul (SPerm X) := ⟨fun u v => ⟨u.perm * v.perm, fun p => v.sgn p * u.sgn (v.perm p)⟩⟩

instance : One (SPerm X) := ⟨⟨1, fun _ => 1⟩⟩

instance : Inv (SPerm X) := ⟨fun u => ⟨u.perm⁻¹, fun p => u.sgn (u.perm⁻¹ p)⟩⟩

@[simp] theorem mul_perm (u v : SPerm X) : (u * v).perm = u.perm * v.perm := rfl

@[simp] theorem mul_sgn (u v : SPerm X) (p : X) : (u * v).sgn p = v.sgn p * u.sgn (v.perm p) := rfl

@[simp] theorem one_perm : (1 : SPerm X).perm = 1 := rfl

@[simp] theorem one_sgn (p : X) : (1 : SPerm X).sgn p = 1 := rfl

instance : Group (SPerm X) := Group.ofLeftAxioms
  (fun a b c => SPerm.ext (mul_assoc a.perm b.perm c.perm)
    (funext fun p => (mul_assoc (c.sgn p) (b.sgn (c.perm p)) (a.sgn (b.perm (c.perm p)))).symm))
  (fun a => SPerm.ext (one_mul a.perm) (funext fun p => mul_one (a.sgn p)))
  (fun a => SPerm.ext (inv_mul_cancel a.perm) (funext fun p => by
    show a.sgn p * a.sgn (a.perm⁻¹ (a.perm p)) = 1
    rw [show a.perm⁻¹ (a.perm p) = p from a.perm.symm_apply_apply p, Int.units_mul_self]))

theorem ext_of_equiv (e : Y ≃ X) {u v : SPerm X} (h₁ : ∀ y, u.perm (e y) = v.perm (e y))
    (h₂ : ∀ y, u.sgn (e y) = v.sgn (e y)) : u = v :=
  SPerm.ext (Equiv.ext fun x => by simpa only [apply_symm_apply] using h₁ (e.symm x))
    (funext fun x => by simpa only [apply_symm_apply] using h₂ (e.symm x))

def ofPerm : Perm X →* SPerm X where
  toFun f := ⟨f, fun _ => 1⟩
  map_one' := rfl
  map_mul' _ _ := SPerm.ext rfl (funext fun _ => (one_mul (1 : ℤˣ)).symm)

@[simp] theorem ofPerm_perm (f : Perm X) : (ofPerm f).perm = f := rfl

@[simp] theorem ofPerm_sgn (f : Perm X) (p : X) : (ofPerm f).sgn p = 1 := rfl

def neg (X : Type*) : SPerm X := ⟨1, fun _ => -1⟩

@[simp] theorem neg_perm : (neg X).perm = 1 := rfl

@[simp] theorem neg_sgn (p : X) : (neg X).sgn p = -1 := rfl

theorem neg_mul_self : neg X * neg X = 1 :=
  SPerm.ext (one_mul (1 : Perm X)) (funext fun _ => Int.units_mul_self (-1))

def relabel (e : X ≃ Y) : SPerm X →* SPerm Y where
  toFun u := ⟨e.permCongr u.perm, fun y => u.sgn (e.symm y)⟩
  map_one' := SPerm.ext (Equiv.ext fun y => e.apply_symm_apply y) rfl
  map_mul' u v := SPerm.ext
    (Equiv.ext fun y => by
      show e (u.perm (v.perm (e.symm y))) = e (u.perm (e.symm (e (v.perm (e.symm y)))))
      rw [symm_apply_apply])
    (funext fun y => by
      show v.sgn (e.symm y) * u.sgn (v.perm (e.symm y))
        = v.sgn (e.symm y) * u.sgn (e.symm (e (v.perm (e.symm y))))
      rw [symm_apply_apply])

@[simp] theorem relabel_perm (e : X ≃ Y) (u : SPerm X) (x : X) : (relabel e u).perm (e x) = e (u.perm x) := by
  show e (u.perm (e.symm (e x))) = _
  rw [symm_apply_apply]

@[simp] theorem relabel_sgn (e : X ≃ Y) (u : SPerm X) (x : X) : (relabel e u).sgn (e x) = u.sgn x := by
  show u.sgn (e.symm (e x)) = _
  rw [symm_apply_apply]

def fibre : (I → SPerm T) →* SPerm (I × T) where
  toFun f := ⟨⟨fun q => (q.1, (f q.1).perm q.2), fun q => (q.1, (f q.1).perm.symm q.2),
    fun q => Prod.ext rfl ((f q.1).perm.symm_apply_apply q.2),
    fun q => Prod.ext rfl ((f q.1).perm.apply_symm_apply q.2)⟩, fun q => (f q.1).sgn q.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem fibre_perm (f : I → SPerm T) (i : I) (t : T) : (fibre f).perm (i, t) = (i, (f i).perm t) := rfl

@[simp] theorem fibre_sgn (f : I → SPerm T) (i : I) (t : T) : (fibre f).sgn (i, t) = (f i).sgn t := rfl

def side (b : Bool) : SPerm T →* SPerm (Bool × T) := fibre.comp (MonoidHom.mulSingle (fun _ : Bool => SPerm T) b)

theorem side_apply (b : Bool) (u : SPerm T) : side b u = fibre (Pi.mulSingle b u) := rfl

@[simp] theorem side_perm_self (b : Bool) (u : SPerm T) (t : T) : (side b u).perm (b, t) = (b, u.perm t) := by
  rw [side_apply, fibre_perm, Pi.mulSingle_eq_same]

@[simp] theorem side_sgn_self (b : Bool) (u : SPerm T) (t : T) : (side b u).sgn (b, t) = u.sgn t := by
  rw [side_apply, fibre_sgn, Pi.mulSingle_eq_same]

theorem side_perm_ne {b b' : Bool} (h : b' ≠ b) (u : SPerm T) (t : T) : (side b u).perm (b', t) = (b', t) := by
  rw [side_apply, fibre_perm, Pi.mulSingle_eq_of_ne h, one_perm, Perm.one_apply]

theorem side_sgn_ne {b b' : Bool} (h : b' ≠ b) (u : SPerm T) (t : T) : (side b u).sgn (b', t) = 1 := by
  rw [side_apply, fibre_sgn, Pi.mulSingle_eq_of_ne h, one_sgn]
end SPerm
variable {X : Type*}

abbrev State (X : Type*) := Finset X × ℤˣ

def act (u : SPerm X) (F : State X) : State X :=
  (F.1.map u.perm.toEmbedding, F.2 * ∏ p ∈ F.1, u.sgn p)

theorem act_mul (u v : SPerm X) (F : State X) : act (u * v) F = act u (act v F) := by
  refine Prod.ext ?_ ?_
  · exact (Finset.map_map v.perm.toEmbedding u.perm.toEmbedding F.1).symm
  · have h : ∏ p ∈ F.1.map v.perm.toEmbedding, u.sgn p = ∏ p ∈ F.1, u.sgn (v.perm p) :=
      Finset.prod_map F.1 v.perm.toEmbedding u.sgn
    show F.2 * ∏ p ∈ F.1, (v.sgn p * u.sgn (v.perm p))
      = F.2 * (∏ p ∈ F.1, v.sgn p) * ∏ p ∈ F.1.map v.perm.toEmbedding, u.sgn p
    rw [h, Finset.prod_mul_distrib, mul_assoc]

theorem act_one (F : State X) : act (1 : SPerm X) F = F := by
  refine Prod.ext ?_ ?_
  · show F.1.map (Equiv.refl X).toEmbedding = F.1
    exact Finset.map_refl
  · show F.2 * ∏ _p ∈ F.1, (1 : ℤˣ) = F.2
    rw [Finset.prod_const_one, mul_one]

def move : SPerm X →* Perm (State X) where
  toFun u := ⟨act u, act u⁻¹, fun F => by rw [← act_mul, inv_mul_cancel, act_one],
    fun F => by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := Equiv.ext act_one
  map_mul' u v := Equiv.ext (act_mul u v)

theorem move_apply (u : SPerm X) (F : State X) :
    move u F = (F.1.map u.perm.toEmbedding, F.2 * ∏ p ∈ F.1, u.sgn p) := rfl

def central (X : Type*) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1, -F.2)) fun F => Prod.ext rfl (neg_neg F.2)

theorem central_apply (F : State X) : central X F = (F.1, -F.2) := rfl

theorem central_ne_one : central X ≠ 1 := fun h => by
  have h1 : (-1 : ℤˣ) = 1 := congrArg (fun f : Perm (State X) => (f (∅, 1)).2) h
  exact absurd h1 (by decide)

theorem central_mul_self : central X * central X = 1 :=
  Equiv.ext fun F => Prod.ext rfl (neg_neg F.2)

theorem central_comm_move (u : SPerm X) : Commute (central X) (move u) :=
  Equiv.ext fun F => Prod.ext rfl (by
    show -(F.2 * ∏ p ∈ F.1, u.sgn p) = -F.2 * ∏ p ∈ F.1, u.sgn p
    rw [_root_.neg_mul])
variable [DecidableEq X]

def switch (p : X) : Perm (State X) :=
  Function.Involutive.toPerm (fun F => (F.1 ∆ {p}, F.2)) fun _ =>
    Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

theorem switch_apply (p : X) (F : State X) : switch p F = (F.1 ∆ {p}, F.2) := rfl

theorem switch_mul_self (p : X) : switch p * switch p = 1 :=
  Equiv.ext fun _ => Prod.ext (symmDiff_symmDiff_cancel_right _ _) rfl

theorem central_comm_switch (p : X) : Commute (central X) (switch p) := Equiv.ext fun _ => rfl

theorem prod_symmDiff_singleton (g : X → ℤˣ) (F : Finset X) (p : X) :
    ∏ q ∈ F ∆ {p}, g q = (∏ q ∈ F, g q) * g p := by
  by_cases hp : p ∈ F
  · have h1 : F ∆ {p} = F.erase p := by
      ext q
      rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h, h'⟩ | ⟨rfl, h⟩)
        · exact ⟨h', h⟩
        · exact absurd hp h
      · rintro ⟨h', h⟩
        exact Or.inl ⟨h, h'⟩
    rw [h1, ← Finset.prod_erase_mul F g hp, mul_assoc, Int.units_mul_self, mul_one]
  · have h1 : F ∆ {p} = insert p F := by
      ext q
      rw [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, hp⟩
        · exact Or.inl ⟨h, fun e => hp (e ▸ h)⟩
    rw [h1, Finset.prod_insert hp, mul_comm]

theorem map_symmDiff_singleton (e : Perm X) (F : Finset X) (p : X) :
    (F ∆ {p}).map e.toEmbedding = F.map e.toEmbedding ∆ {e p} := by
  simp only [Finset.map_eq_image, Equiv.coe_toEmbedding]
  rw [Finset.image_symmDiff _ _ e.injective, Finset.image_singleton]

theorem move_switch_of_pos {u : SPerm X} {p : X} (h : u.sgn p = 1) :
    move u * switch p = switch (u.perm p) * move u :=
  Equiv.ext fun F => Prod.ext (map_symmDiff_singleton u.perm F.1 p) (by
    show F.2 * ∏ q ∈ F.1 ∆ {p}, u.sgn q = F.2 * ∏ q ∈ F.1, u.sgn q
    rw [prod_symmDiff_singleton, h, mul_one])

theorem move_switch_of_neg {u : SPerm X} {p : X} (h : u.sgn p = -1) :
    move u * switch p = central X * (switch (u.perm p) * move u) :=
  Equiv.ext fun F => Prod.ext (map_symmDiff_singleton u.perm F.1 p) (by
    show F.2 * ∏ q ∈ F.1 ∆ {p}, u.sgn q = -(F.2 * ∏ q ∈ F.1, u.sgn q)
    rw [prod_symmDiff_singleton, h, mul_neg, mul_one, mul_neg])

theorem move_comm_switch {u : SPerm X} {p : X} (h : u.sgn p = 1) (h' : u.perm p = p) :
    Commute (move u) (switch p) := by
  have h1 := move_switch_of_pos h
  rw [h'] at h1
  exact h1
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Programs -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv SPerm

structure Letters (T : Type*) where
  cons : ℕ × T ≃ T
  o : T

def Letters.nat : Letters ℕ := ⟨Nat.pairEquiv, 0⟩
namespace Letters
variable {T : Type*} (L : Letters T)

def fan : (ℕ → SPerm T) →* SPerm T := (relabel L.cons).comp fibre

@[simp] theorem fan_perm (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).perm (L.cons (i, t)) = L.cons (i, (f i).perm t) := by
  show (relabel L.cons (fibre f)).perm (L.cons (i, t)) = _
  rw [relabel_perm, fibre_perm]

@[simp] theorem fan_sgn (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).sgn (L.cons (i, t)) = (f i).sgn t := by
  show (relabel L.cons (fibre f)).sgn (L.cons (i, t)) = _
  rw [relabel_sgn, fibre_sgn]
open Classical in
noncomputable def only (Q : Set ℕ) : SPerm T →* (ℕ → SPerm T) where
  toFun a i := if i ∈ Q then a else 1
  map_one' := funext fun i => by
    show (if i ∈ Q then (1 : SPerm T) else 1) = 1
    split_ifs <;> rfl
  map_mul' a b := funext fun i => by
    show (if i ∈ Q then a * b else 1) = (if i ∈ Q then a else 1) * (if i ∈ Q then b else 1)
    split_ifs
    · rfl
    · exact (mul_one 1).symm

theorem only_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) : only Q a i = a := if_pos h

theorem only_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) : only Q a i = 1 := if_neg h

noncomputable def part (Q : Set ℕ) : SPerm T →* SPerm T := L.fan.comp (only Q)

theorem part_apply (Q : Set ℕ) (a : SPerm T) : L.part Q a = L.fan (only Q a) := rfl

theorem part_perm_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, a.perm t) := by
  rw [part_apply, fan_perm, only_of_mem h]

theorem part_sgn_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = a.sgn t := by
  rw [part_apply, fan_sgn, only_of_mem h]

theorem part_perm_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, t) := by
  rw [part_apply, fan_perm, only_of_notMem h, one_perm, Perm.one_apply]

theorem part_sgn_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = 1 := by
  rw [part_apply, fan_sgn, only_of_notMem h, one_sgn]

def letter (π : Perm ℕ) : Perm T := L.cons.permCongr (Equiv.prodCongr π (Equiv.refl T))

@[simp] theorem letter_cons (π : Perm ℕ) (i : ℕ) (t : T) :
    L.letter π (L.cons (i, t)) = L.cons (π i, t) := by
  show L.cons (Equiv.prodCongr π (Equiv.refl T) (L.cons.symm (L.cons (i, t)))) = _
  rw [symm_apply_apply]; rfl

theorem letter_fan (π : Perm ℕ) (f : ℕ → SPerm T) :
    ofPerm (L.letter π) * L.fan (fun i => f (π i)) = L.fan f * ofPerm (L.letter π) := by
  refine ext_of_equiv L.cons ?_ ?_
  · rintro ⟨i, t⟩
    simp only [mul_perm, Perm.mul_apply, ofPerm_perm, fan_perm, letter_cons]
  · rintro ⟨i, t⟩
    simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, fan_sgn, letter_cons, mul_one, one_mul]

theorem letter_part (π : Perm ℕ) (P : Set ℕ) (a : SPerm T) :
    ofPerm (L.letter π) * L.part P a = L.part (π '' P) a * ofPerm (L.letter π) := by
  have h : (fun i => only (π '' P) a (π i)) = only P a := by
    funext i
    by_cases hi : i ∈ P
    · rw [only_of_mem hi, only_of_mem (Set.mem_image_of_mem π hi)]
    · have hi' : π i ∉ π '' P := fun h => hi (π.injective.mem_set_image.1 h)
      rw [only_of_notMem hi, only_of_notMem hi']
  have h1 := L.letter_fan π (only (π '' P) a)
  rw [h] at h1
  exact h1

def star (P Q : Set ℕ) : Set ℕ := {k | (Nat.unpair k).1 ∈ P ∧ (Nat.unpair k).2 ∈ Q}

theorem pair_mem_star {P Q : Set ℕ} {i j : ℕ} : Nat.pair i j ∈ star P Q ↔ i ∈ P ∧ j ∈ Q := by
  show (Nat.unpair (Nat.pair i j)).1 ∈ P ∧ (Nat.unpair (Nat.pair i j)).2 ∈ Q ↔ _
  rw [Nat.unpair_pair]

def two : ℕ × (ℕ × T) ≃ T := (Equiv.prodCongr (Equiv.refl ℕ) L.cons).trans L.cons

theorem two_apply (i j : ℕ) (t : T) : L.two (i, (j, t)) = L.cons (i, L.cons (j, t)) := rfl

def join : Perm T := L.two.symm.trans
  ((Equiv.prodAssoc ℕ ℕ T).symm.trans ((Equiv.prodCongr Nat.pairEquiv (Equiv.refl T)).trans L.cons))

@[simp] theorem join_cons (i j : ℕ) (t : T) :
    L.join (L.cons (i, L.cons (j, t))) = L.cons (Nat.pair i j, t) := by
  rw [← two_apply]
  show L.cons (Equiv.prodCongr Nat.pairEquiv (Equiv.refl T)
    ((Equiv.prodAssoc ℕ ℕ T).symm (L.two.symm (L.two (i, (j, t)))))) = _
  rw [symm_apply_apply]; rfl

theorem join_fan (f : ℕ → SPerm T) :
    ofPerm L.join * L.fan (fun i => L.fan fun j => f (Nat.pair i j)) = L.fan f * ofPerm L.join := by
  refine ext_of_equiv L.two ?_ ?_
  · rintro ⟨i, j, t⟩
    simp only [two_apply, mul_perm, Perm.mul_apply, ofPerm_perm, fan_perm, join_cons]
  · rintro ⟨i, j, t⟩
    simp only [two_apply, mul_sgn, ofPerm_perm, ofPerm_sgn, fan_sgn, join_cons, mul_one, one_mul]

theorem join_part (P Q : Set ℕ) (a : SPerm T) :
    ofPerm L.join * L.part P (L.part Q a) = L.part (star P Q) a * ofPerm L.join := by
  have h : (fun i => L.fan fun j => only (star P Q) a (Nat.pair i j)) = only P (L.part Q a) := by
    funext i
    by_cases hi : i ∈ P
    · rw [only_of_mem hi, part_apply]
      refine congrArg L.fan (funext fun j => ?_)
      by_cases hj : j ∈ Q
      · have hj' : Nat.pair i j ∈ star P Q := pair_mem_star.2 ⟨hi, hj⟩
        rw [only_of_mem hj, only_of_mem hj']
      · have hj' : Nat.pair i j ∉ star P Q := fun h => hj (pair_mem_star.1 h).2
        rw [only_of_notMem hj, only_of_notMem hj']
    · have hi' : ∀ j, Nat.pair i j ∉ star P Q := fun j h => hi (pair_mem_star.1 h).1
      have h1 : (fun j => only (star P Q) a (Nat.pair i j)) = 1 :=
        funext fun j => only_of_notMem (hi' j) a
      rw [only_of_notMem hi, h1, map_one]
  have h1 := L.join_fan (only (star P Q) a)
  rw [h] at h1
  exact h1
end Letters
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Exchange -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv SPerm
section Exchange
variable {T X : Type*}
open Classical in
noncomputable def exchFun (f g : T → X) (x : X) : X :=
  if h : ∃ t, f t = x then g h.choose else if h : ∃ t, g t = x then f h.choose else x
variable {f g : T → X}

theorem exchFun_left (hf : Function.Injective f) (t : T) : exchFun f g (f t) = g t := by
  have h : ∃ t', f t' = f t := ⟨t, rfl⟩
  rw [exchFun, dif_pos h, hf h.choose_spec]

theorem exchFun_right (hg : Function.Injective g) (h : ∀ s t, f s ≠ g t) (t : T) :
    exchFun f g (g t) = f t := by
  have h1 : ¬ ∃ t', f t' = g t := fun ⟨t', h'⟩ => h t' t h'
  have h2 : ∃ t', g t' = g t := ⟨t, rfl⟩
  rw [exchFun, dif_neg h1, dif_pos h2, hg h2.choose_spec]

theorem exchFun_other {x : X} (hf : ∀ t, f t ≠ x) (hg : ∀ t, g t ≠ x) : exchFun f g x = x := by
  have h1 : ¬ ∃ t, f t = x := fun ⟨t, h⟩ => hf t h
  have h2 : ¬ ∃ t, g t = x := fun ⟨t, h⟩ => hg t h
  rw [exchFun, dif_neg h1, dif_neg h2]

theorem exchFun_involutive (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Function.Involutive (exchFun f g) := fun x => by
  by_cases h1 : ∃ t, f t = x
  · obtain ⟨t, rfl⟩ := h1
    rw [exchFun_left hf, exchFun_right hg h]
  · by_cases h2 : ∃ t, g t = x
    · obtain ⟨t, rfl⟩ := h2
      rw [exchFun_right hg h, exchFun_left hf]
    · have h3 : exchFun f g x = x := exchFun_other (fun t e => h1 ⟨t, e⟩) fun t e => h2 ⟨t, e⟩
      rw [h3, h3]

noncomputable def exch (f g : T → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Perm X := (exchFun_involutive hf hg h).toPerm (exchFun f g)
end Exchange
variable {T : Type*} (L : Letters T)

theorem bnot_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem word_injective (b : Bool) (k : ℕ) : Function.Injective fun t : T => (b, L.cons (k, t)) :=
  fun _ _ e => (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).2

noncomputable def fold (b : Bool) : Perm (Bool × T) :=
  exch (fun t => (!b, t)) (fun t => (b, L.cons (0, t))) (fun _ _ e => (Prod.mk.inj e).2)
    (word_injective L b 0) fun _ _ e => bnot_ne b (Prod.mk.inj e).1

noncomputable def swapRoom (b : Bool) (j : ℕ) : Perm (Bool × T) :=
  exch (fun t => (!b, L.cons (j, t))) (fun t => (b, L.cons (0, t))) (word_injective L (!b) j)
    (word_injective L b 0) fun _ _ e => bnot_ne b (Prod.mk.inj e).1
variable {L}

theorem fold_far (b : Bool) (t : T) : fold L b (!b, t) = (b, L.cons (0, t)) :=
  exchFun_left (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t))) (fun _ _ e => (Prod.mk.inj e).2) t

theorem fold_zero (b : Bool) (t : T) : fold L b (b, L.cons (0, t)) = (!b, t) :=
  exchFun_right (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t))) (word_injective L b 0)
    (fun _ _ e => bnot_ne b (Prod.mk.inj e).1) t

theorem ne_word {k l : ℕ} (h : k ≠ l) (b : Bool) (s t : T) : (b, L.cons (k, s)) ≠ (b, L.cons (l, t)) :=
  fun e => h (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).1

theorem fold_succ (b : Bool) {k : ℕ} (hk : k ≠ 0) (t : T) :
    fold L b (b, L.cons (k, t)) = (b, L.cons (k, t)) :=
  exchFun_other (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t)))
    (fun _ e => bnot_ne b (Prod.mk.inj e).1) fun s => ne_word hk.symm b s t

theorem swapRoom_zero (b : Bool) (j : ℕ) (t : T) :
    swapRoom L b j (b, L.cons (0, t)) = (!b, L.cons (j, t)) :=
  exchFun_right (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (word_injective L b 0) (fun _ _ e => bnot_ne b (Prod.mk.inj e).1) t

theorem swapRoom_same (b : Bool) (j : ℕ) (t : T) :
    swapRoom L b j (!b, L.cons (j, t)) = (b, L.cons (0, t)) :=
  exchFun_left (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (word_injective L (!b) j) t

theorem swapRoom_far (b : Bool) {i j : ℕ} (h : i ≠ j) (t : T) :
    swapRoom L b j (!b, L.cons (i, t)) = (!b, L.cons (i, t)) :=
  exchFun_other (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (fun s => ne_word h.symm (!b) s t) fun _ e => bnot_ne b (Prod.mk.inj e).1.symm

theorem swapRoom_succ (b : Bool) (j : ℕ) {k : ℕ} (hk : k ≠ 0) (t : T) :
    swapRoom L b j (b, L.cons (k, t)) = (b, L.cons (k, t)) :=
  exchFun_other (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (fun _ e => bnot_ne b (Prod.mk.inj e).1) fun s => ne_word hk.symm b s t
variable (L)

noncomputable def door (b : Bool) (j : ℕ) : Perm (Bool × T) := swapRoom L b j * fold L b
variable {L}

theorem door_far (b : Bool) (j : ℕ) (t : T) : door L b j (!b, t) = (!b, L.cons (j, t)) := by
  show swapRoom L b j (fold L b (!b, t)) = _
  rw [fold_far, swapRoom_zero]

theorem door_same (b : Bool) (j : ℕ) (t : T) :
    door L b j (b, L.cons (0, L.cons (j, t))) = (b, L.cons (0, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (0, L.cons (j, t)))) = _
  rw [fold_zero, swapRoom_same]

theorem door_other (b : Bool) {i j : ℕ} (h : i ≠ j) (t : T) :
    door L b j (b, L.cons (0, L.cons (i, t))) = (!b, L.cons (i, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (0, L.cons (i, t)))) = _
  rw [fold_zero, swapRoom_far b h]

theorem door_succ (b : Bool) (j : ℕ) {k : ℕ} (hk : k ≠ 0) (t : T) :
    door L b j (b, L.cons (k, t)) = (b, L.cons (k, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (k, t))) = _
  rw [fold_succ b hk, swapRoom_succ b j hk]

theorem cases_pos (L : Letters T) (b : Bool) {P : Bool × T → Prop} (h1 : ∀ t, P (!b, t))
    (h2 : ∀ i t, P (b, L.cons (0, L.cons (i, t)))) (h3 : ∀ k, k ≠ 0 → ∀ t, P (b, L.cons (k, t))) :
    ∀ x, P x := by
  rintro ⟨b', s⟩
  by_cases hb : b' = b
  · subst hb
    obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective s
    by_cases hk : k = 0
    · subst hk
      obtain ⟨⟨i, t'⟩, rfl⟩ := L.cons.surjective t
      exact h2 i t'
    · exact h3 k hk t
  · have h : b' = !b := by
      cases b <;> cases b' <;> first | rfl | exact absurd rfl hb
    subst h
    exact h1 s

theorem side_far_perm (b : Bool) (u : SPerm T) (t : T) : (side (!b) u).perm (b, t) = (b, t) :=
  side_perm_ne (bnot_ne b).symm u t

theorem side_far_sgn (b : Bool) (u : SPerm T) (t : T) : (side (!b) u).sgn (b, t) = 1 :=
  side_sgn_ne (bnot_ne b).symm u t

theorem side_near_perm (b : Bool) (u : SPerm T) (t : T) : (side b u).perm (!b, t) = (!b, t) :=
  side_perm_ne (bnot_ne b) u t

theorem side_near_sgn (b : Bool) (u : SPerm T) (t : T) : (side b u).sgn (!b, t) = 1 :=
  side_sgn_ne (bnot_ne b) u t

theorem door_program (b : Bool) (i : ℕ) (a : SPerm T) :
    ofPerm (door L b i) * side (!b) a = side (!b) (L.part {i} a) * ofPerm (door L b i) := by
  have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
  refine SPerm.ext (Equiv.ext ?_) (funext ?_)
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, door_far, L.part_perm_of_mem hi]
    · by_cases h : i' = i
      · subst h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_same]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_other b h, side_perm_self,
          L.part_perm_of_notMem h']
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_succ b i hk]
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, door_far, L.part_sgn_of_mem hi, mul_one,
        one_mul]
    · by_cases h : i' = i
      · subst h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_same, mul_one]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_other b h, side_sgn_self,
          L.part_sgn_of_notMem h', mul_one]
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_succ b i hk, mul_one]

theorem door_seen (b : Bool) {i j : ℕ} (hij : i ≠ j) (a : SPerm T) :
    ofPerm (door L b j) * side b (L.part {0} (L.part {i} a))
      = side (!b) (L.part {i} a) * ofPerm (door L b j) := by
  have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
  have hj : j ∉ ({i} : Set ℕ) := fun h => hij (Set.mem_singleton_iff.1 h).symm
  have h0 : 0 ∈ ({0} : Set ℕ) := Set.mem_singleton 0
  refine SPerm.ext (Equiv.ext ?_) (funext ?_)
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_near_perm, door_far, side_perm_self,
        L.part_perm_of_notMem hj]
    · by_cases h : i' = i
      · subst h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
          L.part_perm_of_mem hi, door_other b hij]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        by_cases hj' : i' = j
        · subst hj'
          simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
            L.part_perm_of_notMem h', door_same, side_far_perm]
        · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
            L.part_perm_of_notMem h', door_other b hj']
    · have hk' : k ∉ ({0} : Set ℕ) := hk
      simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_notMem hk',
        door_succ b j hk, side_far_perm]
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_near_sgn, door_far, side_sgn_self,
        L.part_sgn_of_notMem hj, mul_one]
    · by_cases h : i' = i
      · subst h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
          L.part_sgn_of_mem hi, door_other b hij, mul_one, one_mul]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        by_cases hj' : i' = j
        · subst hj'
          simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
            L.part_sgn_of_notMem h', door_same, side_far_sgn, mul_one]
        · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
            L.part_sgn_of_notMem h', door_other b hj', mul_one]
    · have hk' : k ∉ ({0} : Set ℕ) := hk
      simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_notMem hk',
        door_succ b j hk, side_far_sgn, mul_one]
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Involutions -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv

theorem exists_involutions {α : Type*} (f : Perm α) :
    ∃ a b : Perm α, a * a = 1 ∧ b * b = 1 ∧ f = a * b := by
  classical
  let r : α → α := fun x => (Quotient.mk (Perm.SameCycle.setoid f) x).out
  have hr : ∀ x, f.SameCycle (r x) x := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid f) x))
  have hrr : ∀ {x y}, f.SameCycle x y → r x = r y := fun {x y} h =>
    congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid f) h)
  have hr' : ∀ x, ∃ i : ℤ, (f ^ i) (r x) = x := hr
  choose k hk using hr'
  let g : α → α := fun x => (f ^ (-k x)) (r x)
  have hg : ∀ (x : α) (m : ℤ), g ((f ^ m) (r x)) = (f ^ (-m)) (r x) := by
    intro x m
    obtain ⟨y, hy⟩ : ∃ y, y = (f ^ m) (r x) := ⟨_, rfl⟩
    have h1 : r y = r x := by
      have h : f.SameCycle (r x) y := ⟨m, hy.symm⟩
      have h' : f.SameCycle (r x) x := ⟨k x, hk x⟩
      exact (hrr h).symm.trans (hrr h')
    have h2 : (f ^ (k y)) (r x) = y := by
      have h := hk y
      rwa [h1] at h
    rw [← hy]
    show (f ^ (-k y)) (r y) = _
    rw [h1]
    have h3 : (f ^ (-m)) ((f ^ (k y)) (r x)) = r x := by
      rw [h2, hy, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
    calc (f ^ (-k y)) (r x) = (f ^ (-k y)) ((f ^ (-m)) ((f ^ (k y)) (r x))) := by rw [h3]
      _ = (f ^ (-k y + (-m + k y))) (r x) := by rw [zpow_add, zpow_add, Perm.mul_apply, Perm.mul_apply]
      _ = (f ^ (-m)) (r x) := by rw [show -k y + (-m + k y) = -m by ring]
  have hgg : Function.Involutive g := fun x => by
    have h1 : g x = (f ^ (-k x)) (r x) := rfl
    rw [h1, hg x (-k x), neg_neg, hk x]
  let b : Perm α := hgg.toPerm g
  have hbb : b * b = 1 := Equiv.ext hgg
  refine ⟨f * b, b, ?_, hbb, by rw [mul_assoc, hbb, mul_one]⟩
  refine Equiv.ext fun x => ?_
  show f (g (f (g x))) = x
  have h1 : f (g x) = (f ^ (1 + -k x)) (r x) := by
    show f ((f ^ (-k x)) (r x)) = _
    rw [zpow_add, zpow_one, Perm.mul_apply]
  rw [h1, hg x, ← Perm.mul_apply, ← zpow_one_add, show 1 + -(1 + -k x) = k x by ring, hk x]

theorem exists_perm_image {P Q : Set ℕ} (hP : P.Infinite) (hP' : Pᶜ.Infinite) (hQ : Q.Infinite)
    (hQ' : Qᶜ.Infinite) : ∃ π : Perm ℕ, π '' P = Q := by
  classical
  haveI := hP.to_subtype
  haveI := hP'.to_subtype
  haveI := hQ.to_subtype
  haveI := hQ'.to_subtype
  obtain ⟨e⟩ : Nonempty (P ≃ Q) := inferInstance
  obtain ⟨e'⟩ : Nonempty ((Pᶜ : Set ℕ) ≃ (Qᶜ : Set ℕ)) := inferInstance
  let π : Perm ℕ := (Equiv.Set.sumCompl P).symm.trans ((Equiv.sumCongr e e').trans (Equiv.Set.sumCompl Q))
  have h1 : ∀ x (hx : x ∈ P), π x = e ⟨x, hx⟩ := fun x hx =>
    congrArg (fun z => Equiv.Set.sumCompl Q (Equiv.sumCongr e e' z)) (Equiv.Set.sumCompl_symm_apply_of_mem hx)
  have h2 : ∀ x (hx : x ∉ P), π x = e' ⟨x, hx⟩ := fun x hx =>
    congrArg (fun z => Equiv.Set.sumCompl Q (Equiv.sumCongr e e' z)) (Equiv.Set.sumCompl_symm_apply_of_notMem hx)
  refine ⟨π, Set.Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [h1 x hx]; exact (e ⟨x, hx⟩).2
  · refine ⟨π.symm y, ?_, π.apply_symm_apply y⟩
    by_contra hx
    have h3 := h2 _ hx
    rw [π.apply_symm_apply] at h3
    have h4 := (e' ⟨_, hx⟩).2
    rw [← h3] at h4
    exact h4 hy

theorem exists_finset_involutions {G : Type*} [Group G] (l : List G)
    (h : ∀ g ∈ l, ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b) :
    ∃ S : Finset G, (∀ s ∈ S, s * s = 1) ∧ ∀ g ∈ l, g ∈ Subgroup.closure (S : Set G) := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons g l ih =>
    obtain ⟨S, hS, hl⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨a, b, ha, hb, rfl⟩ := h g List.mem_cons_self
    refine ⟨insert a (insert b S), fun s hs => ?_, fun g hg => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ha
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hb
        · exact hS s hs
    · have hsub : (S : Set G) ⊆ (insert a (insert b S) : Finset G) := fun x hx =>
        Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.1 hx)))
      rcases List.mem_cons.1 hg with rfl | hg
      · exact mul_mem (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
          (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Subgroup.closure_mono hsub (hl g hg)
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Generate -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv SPerm Letters
variable {T : Type*} {L : Letters T}

structure Programs (L : Letters T) (A : Subgroup (SPerm T)) : Prop where
  neg_mem : neg T ∈ A
  zero_mem : ∀ a ∈ A, L.part {0} a ∈ A
  all_mem : ∀ a ∈ A, L.part Set.univ a ∈ A
  carry : ∀ k, ∃ c ∈ A, ∀ a, c * L.part {k} a = L.part {0} a * c

theorem mem_of_mul_eq {G : Type*} [Group G] {A : Subgroup G} {u x y : G} (hu : u ∈ A) (hy : y ∈ A)
    (h : u * x = y * u) : x ∈ A := by
  have h1 : x = u⁻¹ * (y * u) := by rw [← h, inv_mul_cancel_left]
  rw [h1]
  exact mul_mem (inv_mem hu) (mul_mem hy hu)
namespace Programs
variable {A : Subgroup (SPerm T)}

theorem single_mem (h : Programs L A) (k : ℕ) {a : SPerm T} (ha : a ∈ A) : L.part {k} a ∈ A := by
  obtain ⟨c, hc, hca⟩ := h.carry k
  exact mem_of_mul_eq hc (h.zero_mem a ha) (hca a)

theorem fan_mem (h : Programs L A) {a : SPerm T} (ha : a ∈ A) (N : ℕ) :
    ∀ f : ℕ → SPerm T, (∀ k, f k ∈ A) → (∀ k, N ≤ k → f k = a) → L.fan f ∈ A := by
  classical
  induction N with
  | zero =>
    intro f _ hf
    have h1 : f = only Set.univ a := funext fun k => by
      rw [hf k (Nat.zero_le k), only_of_mem (Set.mem_univ k)]
    rw [h1]
    exact h.all_mem a ha
  | succ N ih =>
    intro f hf hfa
    have h1 : f = (fun k => if k = N then a else f k) * only {N} (a⁻¹ * f N) := by
      funext k
      show f k = (if k = N then a else f k) * only {N} (a⁻¹ * f N) k
      by_cases hk : k = N
      · rw [if_pos hk, only_of_mem (Set.mem_singleton_iff.2 hk), mul_inv_cancel_left, hk]
      · rw [if_neg hk, only_of_notMem fun h => hk (Set.mem_singleton_iff.1 h), mul_one]
    rw [h1, map_mul]
    refine mul_mem (ih _ (fun k => ?_) fun k hk => ?_) (h.single_mem N (mul_mem (inv_mem ha) (hf N)))
    · by_cases hk : k = N
      · rw [if_pos hk]; exact ha
      · rw [if_neg hk]; exact hf k
    · by_cases hk' : k = N
      · rw [if_pos hk']
      · rw [if_neg hk']; exact hfa k (by omega)
end Programs

def row : Set ℕ := star {0} Set.univ

theorem star_zero_zero : star {0} {0} = ({0} : Set ℕ) := by
  have h0 : Nat.pair 0 0 = 0 := by decide
  refine Set.Subset.antisymm (fun k hk => ?_) (Set.singleton_subset_iff.2 ?_)
  · have h3 := Nat.pair_unpair k
    rw [Set.mem_singleton_iff.1 hk.1, Set.mem_singleton_iff.1 hk.2, h0] at h3
    exact Set.mem_singleton_iff.2 h3.symm
  · have h : Nat.pair 0 0 ∈ star {0} {0} := pair_mem_star.2 ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩
    rwa [h0] at h

theorem star_univ_univ : star Set.univ Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨Set.mem_univ _, Set.mem_univ _⟩

theorem infinite_of_first {P : Set ℕ} (j : ℕ) (h : ∀ i, Nat.pair i j ∈ P) : P.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun i => Nat.pair i j)
    (fun _ _ e => (Nat.pair_eq_pair.1 e).1) h

theorem infinite_of_second {P : Set ℕ} (i : ℕ) (h : ∀ j, Nat.pair i j ∈ P) : P.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun j => Nat.pair i j)
    (fun _ _ e => (Nat.pair_eq_pair.1 e).2) h

theorem zero_mem_row (n : ℕ) : Nat.pair 0 n ∈ row := pair_mem_star.2 ⟨Set.mem_singleton 0, Set.mem_univ n⟩

theorem one_notMem_row (n : ℕ) : Nat.pair 1 n ∉ row := fun h =>
  Nat.one_ne_zero (Set.mem_singleton_iff.1 (pair_mem_star.1 h).1)

theorem row_infinite : row.Infinite := infinite_of_second 0 zero_mem_row

theorem row_compl_infinite : rowᶜ.Infinite := infinite_of_second 1 one_notMem_row

def stepEven : Perm ℕ := Function.Involutive.toPerm (fun k => if k % 2 = 0 then k + 1 else k - 1)
  fun k => by
    dsimp only
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_neg (by omega : ¬ (k + 1) % 2 = 0), Nat.add_sub_cancel]
    · rw [if_neg h, if_pos (by omega : (k - 1) % 2 = 0), Nat.sub_add_cancel (by omega)]

def stepOdd : Perm ℕ := Function.Involutive.toPerm
  (fun k => if k = 0 then 0 else if k % 2 = 0 then k - 1 else k + 1)
  fun k => by
    dsimp only
    by_cases h0 : k = 0
    · subst h0; rfl
    · by_cases h : k % 2 = 0
      · rw [if_neg h0, if_pos h, if_neg (by omega : ¬ k - 1 = 0), if_neg (by omega : ¬ (k - 1) % 2 = 0),
          Nat.sub_add_cancel (by omega)]
      · rw [if_neg h0, if_neg h, if_neg (by omega : ¬ k + 1 = 0), if_pos (by omega : (k + 1) % 2 = 0),
          Nat.add_sub_cancel]

theorem step_succ (k : ℕ) : stepEven (k + 1) = k ∨ stepOdd (k + 1) = k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left
    show (if (k + 1) % 2 = 0 then k + 1 + 1 else k + 1 - 1) = k
    split_ifs <;> omega
  · right
    show (if k + 1 = 0 then 0 else if (k + 1) % 2 = 0 then k + 1 - 1 else k + 1 + 1) = k
    rw [if_neg (Nat.succ_ne_zero k), if_pos (by omega : (k + 1) % 2 = 0), Nat.add_sub_cancel]

theorem ofPerm_involutions (f : Perm T) :
    ∃ a b : SPerm T, a * a = 1 ∧ b * b = 1 ∧ ofPerm f = a * b := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_involutions f
  exact ⟨ofPerm a, ofPerm b, by rw [← map_mul, ha, map_one], by rw [← map_mul, hb, map_one],
    by rw [← map_mul, h]⟩

theorem exists_programs (L : Letters T) : ∃ S : Finset (SPerm T), (∀ s ∈ S, s * s = 1) ∧
    Programs L (Subgroup.closure (S : Set (SPerm T))) := by
  classical
  obtain ⟨π₁, h₁⟩ := exists_perm_image (P := star Set.univ {0})
    (infinite_of_first 0 fun i => pair_mem_star.2 ⟨Set.mem_univ i, Set.mem_singleton 0⟩)
    (infinite_of_first 1 fun i h => Nat.one_ne_zero (Set.mem_singleton_iff.1 (pair_mem_star.1 h).2)) row_infinite row_compl_infinite
  obtain ⟨π₂, h₂⟩ := exists_perm_image (P := star {0} row)
    ((row_infinite.image (f := fun n => Nat.pair 0 n)
      (fun _ _ _ _ e => (Nat.pair_eq_pair.1 e).2)).mono (by
        rintro _ ⟨n, hn, rfl⟩
        exact pair_mem_star.2 ⟨Set.mem_singleton 0, hn⟩))
    (infinite_of_second 1 fun j h => Nat.one_ne_zero (Set.mem_singleton_iff.1 (pair_mem_star.1 h).1))
    row_infinite row_compl_infinite
  obtain ⟨π₃, h₃⟩ := exists_perm_image (P := star Set.univ row)
    (infinite_of_first (Nat.pair 0 0) fun i => pair_mem_star.2 ⟨Set.mem_univ i, zero_mem_row 0⟩)
    (infinite_of_first (Nat.pair 1 0) fun i h => one_notMem_row 0 (pair_mem_star.1 h).2)
    row_infinite row_compl_infinite
  obtain ⟨S₀, hS₀, hl⟩ := exists_finset_involutions
    [neg T, ofPerm L.join, ofPerm (L.letter π₁), ofPerm (L.letter π₂), ofPerm (L.letter π₃),
      ofPerm (L.letter stepEven), ofPerm (L.letter stepOdd)] (by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨neg T, 1, neg_mul_self, one_mul 1, (mul_one _).symm⟩
    all_goals exact ofPerm_involutions _)
  let S : Finset (SPerm T) := S₀ ∪ (S₀.image (L.part {0}) ∪ (S₀.image (L.part row) ∪ S₀.image (L.part Set.univ)))
  have hS : ∀ s, s ∈ S ↔ s ∈ S₀ ∨ (∃ t ∈ S₀, L.part {0} t = s) ∨ (∃ t ∈ S₀, L.part row t = s) ∨
      ∃ t ∈ S₀, L.part Set.univ t = s := fun s => by
    simp only [S, Finset.mem_union, Finset.mem_image]
  let A := Subgroup.closure (S : Set (SPerm T))
  have hA : ∀ s ∈ S, s ∈ A := fun s hs => Subgroup.subset_closure (Finset.mem_coe.2 hs)
  have hbase : ∀ g ∈ Subgroup.closure (S₀ : Set (SPerm T)), g ∈ A := fun g hg =>
    Subgroup.closure_mono (fun x hx => Finset.mem_coe.2 ((hS x).2 (Or.inl (Finset.mem_coe.1 hx)))) hg
  have hneg : neg T ∈ A := hbase _ (hl _ (by simp))
  have hjoin : ofPerm L.join ∈ A := hbase _ (hl _ (by simp))
  have hπ₁ : ofPerm (L.letter π₁) ∈ A := hbase _ (hl _ (by simp))
  have hπ₂ : ofPerm (L.letter π₂) ∈ A := hbase _ (hl _ (by simp))
  have hπ₃ : ofPerm (L.letter π₃) ∈ A := hbase _ (hl _ (by simp))
  have heven : ofPerm (L.letter stepEven) ∈ A := hbase _ (hl _ (by simp))
  have hodd : ofPerm (L.letter stepOdd) ∈ A := hbase _ (hl _ (by simp))
  have hzero : ∀ s ∈ S₀, L.part {0} s ∈ A := fun s hs => hA _ ((hS _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
  have hrow : ∀ s ∈ S₀, L.part row s ∈ A := fun s hs =>
    hA _ ((hS _).2 (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))))
  have huniv : ∀ s ∈ S₀, L.part Set.univ s ∈ A := fun s hs =>
    hA _ ((hS _).2 (Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))))
  have hmove : ∀ (π : Perm ℕ) (P : Set ℕ), ofPerm (L.letter π) ∈ A → π '' P = row →
      ∀ s ∈ S₀, L.part P s ∈ A := fun π P hπ hP s hs => by
    have h := L.letter_part π P s
    rw [hP] at h
    exact mem_of_mul_eq hπ (hrow s hs) h
  have hstar : ∀ (P Q : Set ℕ) (s : SPerm T), L.part (star P Q) s ∈ A → L.part P (L.part Q s) ∈ A :=
    fun P Q s h => mem_of_mul_eq hjoin h (L.join_part P Q s)
  have hclosed : ∀ P : Set ℕ, (∀ s ∈ S₀, L.part P s ∈ A) → (∀ s ∈ S₀, L.part (star P {0}) s ∈ A) →
      (∀ s ∈ S₀, L.part (star P row) s ∈ A) → (∀ s ∈ S₀, L.part (star P Set.univ) s ∈ A) →
      ∀ a ∈ A, L.part P a ∈ A := by
    intro P h0 h1 h2 h3 a ha
    have hle : A ≤ A.comap (L.part P) := by
      refine (Subgroup.closure_le _).2 fun s hs => ?_
      show L.part P s ∈ A
      rcases (hS s).1 (Finset.mem_coe.1 hs) with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact h0 s hs
      · exact hstar _ _ _ (h1 t ht)
      · exact hstar _ _ _ (h2 t ht)
      · exact hstar _ _ _ (h3 t ht)
    exact hle ha
  have hz : ∀ a ∈ A, L.part {0} a ∈ A := hclosed {0} hzero (by rw [star_zero_zero]; exact hzero)
    (hmove π₂ _ hπ₂ h₂) hrow
  have ha : ∀ a ∈ A, L.part Set.univ a ∈ A := hclosed Set.univ huniv (hmove π₁ _ hπ₁ h₁)
    (hmove π₃ _ hπ₃ h₃) (by rw [star_univ_univ]; exact huniv)
  refine ⟨S, fun s hs => ?_, hneg, hz, ha, fun k => ?_⟩
  · have hsq : ∀ (P : Set ℕ), ∀ t ∈ S₀, L.part P t * L.part P t = 1 := fun P t ht => by
      rw [← map_mul, hS₀ t ht, map_one]
    rcases (hS s).1 hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hS₀ s hs
    · exact hsq _ t ht
    · exact hsq _ t ht
    · exact hsq _ t ht
  · 
    induction k with
    | zero => exact ⟨1, one_mem A, fun a => by rw [one_mul, mul_one]⟩
    | succ k ih =>
      obtain ⟨c, hc, hca⟩ := ih
      have key : ∀ π : Perm ℕ, ofPerm (L.letter π) ∈ A → π (k + 1) = k →
          ∃ c' ∈ A, ∀ a, c' * L.part {k + 1} a = L.part {0} a * c' := fun π hπ hk =>
        ⟨c * ofPerm (L.letter π), mul_mem hc hπ, fun a => by
          rw [mul_assoc, L.letter_part π, Set.image_singleton, hk, ← mul_assoc, hca a, mul_assoc]⟩
      rcases step_succ k with hk | hk
      · exact key _ heven hk
      · exact key _ hodd hk
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Data -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Equiv SPerm

structure LampData (P G : Type*) [Group P] [Group G] where
  gens : Set P
  gens_fin : gens.Finite
  gens_sq : ∀ s ∈ gens, s * s = 1
  gens_top : Subgroup.closure gens = ⊤
  half : Bool → P →* G
  zero : P →* P
  all : P →* P
  fan : ∀ N : ℕ, (Option (Fin N) → P) →* P
  fan_const : ∀ N a, fan N (fun _ => a) = all a
  carry : ∀ N (i : Fin N), ∃ u : P, ∀ a, u * fan N (Pi.mulSingle (some i) a) = zero a * u
  door : Bool → ℕ → G
  door_spec : ∀ (b : Bool) (i j : ℕ), i ≠ j → ∀ a, ∃ a',
    half (!b) a * ((door b i)⁻¹ * door b j) = (door b i)⁻¹ * door b j * half b (zero a')
  z : P
  z_sq : z * z = 1
  y : Bool → G
  y_sq : ∀ b, y b * y b = 1
  y_comm : ∀ b a, Commute (half b a) (y b)
  c : G
  c_sq : c * c = 1
  c_comm : ∀ g, Commute c g
  sign : ∀ b, half (!b) z * y b = c * (y b * half (!b) z)
section Spread
variable {T : Type*}

def spread (A : Subgroup (SPerm T)) (N : ℕ) : (Option (Fin N) → A) →* (ℕ → SPerm T) where
  toFun f k := if h : k < N then (f (some ⟨k, h⟩) : SPerm T) else (f none : SPerm T)
  map_one' := funext fun k => by
    show (if h : k < N then ((1 : A) : SPerm T) else ((1 : A) : SPerm T)) = 1
    split_ifs <;> rfl
  map_mul' f g := funext fun k => by
    show (if h : k < N then ((f (some ⟨k, h⟩) * g (some ⟨k, h⟩) : A) : SPerm T)
        else ((f none * g none : A) : SPerm T))
      = (if h : k < N then (f (some ⟨k, h⟩) : SPerm T) else (f none : SPerm T))
        * (if h : k < N then (g (some ⟨k, h⟩) : SPerm T) else (g none : SPerm T))
    split_ifs <;> rfl
variable {A : Subgroup (SPerm T)} {N : ℕ}

theorem spread_lt (f : Option (Fin N) → A) {k : ℕ} (h : k < N) :
    spread A N f k = (f (some ⟨k, h⟩) : SPerm T) := dif_pos h

theorem spread_ge (f : Option (Fin N) → A) {k : ℕ} (h : ¬ k < N) :
    spread A N f k = (f none : SPerm T) := dif_neg h

theorem spread_mem (f : Option (Fin N) → A) (k : ℕ) : spread A N f k ∈ A := by
  by_cases h : k < N
  · rw [spread_lt f h]; exact (f _).2
  · rw [spread_ge f h]; exact (f _).2

theorem spread_const (a : A) : spread A N (fun _ => a) = Letters.only Set.univ (a : SPerm T) := by
  funext k
  rw [Letters.only_of_mem (Set.mem_univ k)]
  by_cases h : k < N
  · rw [spread_lt _ h]
  · rw [spread_ge _ h]

theorem spread_single (i : Fin N) (a : A) :
    spread A N (Pi.mulSingle (some i) a) = Letters.only {(i : ℕ)} (a : SPerm T) := by
  funext k
  by_cases hk : k = i
  · subst hk
    rw [spread_lt _ i.2, Letters.only_of_mem (Set.mem_singleton _)]
    exact congrArg Subtype.val (Pi.mulSingle_eq_same (M := fun _ : Option (Fin N) => A) (some i) a)
  · have hk' : k ∉ ({(i : ℕ)} : Set ℕ) := fun h => hk (Set.mem_singleton_iff.1 h)
    rw [Letters.only_of_notMem hk']
    by_cases h : k < N
    · have h1 : (some ⟨k, h⟩ : Option (Fin N)) ≠ some i := fun e => hk (congrArg Fin.val (Option.some.inj e))
      rw [spread_lt _ h]
      exact congrArg Subtype.val (Pi.mulSingle_eq_of_ne (M := fun _ : Option (Fin N) => A) h1 a)
    · have h1 : (none : Option (Fin N)) ≠ some i := fun e => Option.some_ne_none i e.symm
      rw [spread_ge _ h]
      exact congrArg Subtype.val (Pi.mulSingle_eq_of_ne (M := fun _ : Option (Fin N) => A) h1 a)
end Spread
variable {T : Type*} [DecidableEq T] (L : Letters T) (A : Subgroup (SPerm T))

def swapHalves (T : Type*) : Perm (Bool × T) :=
  Function.Involutive.toPerm (fun p => (!p.1, p.2)) fun p => Prod.ext (Bool.not_not p.1) rfl

def lampGens : Set (Perm (State (Bool × T))) :=
  (Set.range (fun b : Bool => switch (b, L.o)) ∪ {move (ofPerm (swapHalves T))}) ∪
    (Set.range (fun q : Bool × A => move (side q.1 (q.2 : SPerm T))) ∪
      Set.range (fun q : Bool × ℕ => move (ofPerm (door L q.1 q.2))))

def lampGroup : Subgroup (Perm (State (Bool × T))) := Subgroup.closure (lampGens L A)
variable {L A}

theorem switch_mem (b : Bool) : switch (b, L.o) ∈ lampGroup L A :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨b, rfl⟩))

theorem side_mem (b : Bool) (a : A) : move (side b (a : SPerm T)) ∈ lampGroup L A :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨(b, a), rfl⟩))

theorem door_mem (b : Bool) (j : ℕ) : move (ofPerm (door L b j)) ∈ lampGroup L A :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨(b, j), rfl⟩))

theorem side_neg_switch (b : Bool) (t : T) :
    move (side b (neg T)) * switch (b, t) = central _ * (switch (b, t) * move (side b (neg T))) := by
  have h1 : (side b (neg T)).sgn (b, t) = -1 := by rw [side_sgn_self, neg_sgn]
  have h2 : (side b (neg T)).perm (b, t) = (b, t) := by rw [side_perm_self, neg_perm, Perm.one_apply]
  have h3 := move_switch_of_neg h1
  rw [h2] at h3
  exact h3

theorem central_mem (h : neg T ∈ A) : central (Bool × T) ∈ lampGroup L A := by
  have h1 := side_neg_switch (T := T) true L.o
  have h2 : central (Bool × T) = move (side true (neg T)) * switch (true, L.o)
      * (switch (true, L.o) * move (side true (neg T)))⁻¹ := by rw [h1, mul_inv_cancel_right]
  have h3 : move (side true (neg T)) ∈ lampGroup L A := side_mem true ⟨neg T, h⟩
  rw [h2]
  exact mul_mem (mul_mem h3 (switch_mem true)) (inv_mem (mul_mem (switch_mem true) h3))

instance lampGroup_countable [Countable A] : Countable (lampGroup L A) := by
  have h1 : (lampGens L A).Countable :=
    ((Set.countable_range _).union (Set.countable_singleton _)).union
      ((Set.countable_range _).union (Set.countable_range _))
  haveI := h1.to_subtype
  have h2 : ((lampGroup L A : Subgroup _) : Set (Perm (State (Bool × T)))).Countable := by
    rw [lampGroup, FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact Set.countable_range _
  exact h2.to_subtype

theorem door_algebra {G : Type*} [Group G] {p q s t u : G} (h1 : p * s = t * p) (h2 : q * u = t * q) :
    s * (p⁻¹ * q) = p⁻¹ * q * u := by
  have h3 : s = p⁻¹ * (t * p) := by rw [← h1, inv_mul_cancel_left]
  rw [h3, mul_assoc p⁻¹ q u, h2]
  simp only [mul_assoc, mul_inv_cancel_left]

noncomputable def lampData (L : Letters T) (S : Set (SPerm T)) (hS : S.Finite) (hsq : ∀ s ∈ S, s * s = 1)
    (h : Programs L (Subgroup.closure S)) :
    LampData (Subgroup.closure S) (lampGroup L (Subgroup.closure S)) where
  gens := ((↑) : Subgroup.closure S → SPerm T) ⁻¹' S
  gens_fin := hS.preimage Subtype.val_injective.injOn
  gens_sq s hs := Subtype.ext (hsq s hs)
  gens_top := Subgroup.closure_closure_coe_preimage
  half b := ((move.comp (side b)).comp (Subgroup.closure S).subtype).codRestrict
    (lampGroup L (Subgroup.closure S)) fun a => side_mem b a
  zero := ((L.part {0}).comp (Subgroup.closure S).subtype).codRestrict (Subgroup.closure S)
    fun a => h.zero_mem a a.2
  all := ((L.part Set.univ).comp (Subgroup.closure S).subtype).codRestrict (Subgroup.closure S)
    fun a => h.all_mem a a.2
  fan N := (L.fan.comp (spread (Subgroup.closure S) N)).codRestrict (Subgroup.closure S) fun f =>
    h.fan_mem (f none).2 N _ (spread_mem f) fun _ hk => spread_ge f (Nat.not_lt.2 hk)
  fan_const N a := Subtype.ext (congrArg L.fan (spread_const a))
  carry N i := by
    obtain ⟨u, hu, hua⟩ := h.carry i
    refine ⟨⟨u, hu⟩, fun a => Subtype.ext ?_⟩
    show u * L.fan (spread (Subgroup.closure S) N (Pi.mulSingle (some i) a)) = L.part {0} (a : SPerm T) * u
    rw [spread_single]
    exact hua a
  door b j := ⟨move (ofPerm (door L b j)), door_mem b j⟩
  door_spec b i j hij a := by
    refine ⟨⟨L.part {i} a, h.single_mem i a.2⟩, door_algebra (t := ⟨move (side (!b) (L.part {i} a)),
      side_mem (!b) ⟨L.part {i} a, h.single_mem i a.2⟩⟩) (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show move (ofPerm (door L b i)) * move (side (!b) (a : SPerm T))
        = move (side (!b) (L.part {i} (a : SPerm T))) * move (ofPerm (door L b i))
      rw [← map_mul, door_program, map_mul]
    · show move (ofPerm (door L b j)) * move (side b (L.part {0} (L.part {i} (a : SPerm T))))
        = move (side (!b) (L.part {i} (a : SPerm T))) * move (ofPerm (door L b j))
      rw [← map_mul, door_seen b hij, map_mul]
  z := ⟨neg T, h.neg_mem⟩
  z_sq := Subtype.ext neg_mul_self
  y b := ⟨switch (!b, L.o), switch_mem (!b)⟩
  y_sq b := Subtype.ext (switch_mul_self _)
  y_comm b a := by
    unfold Commute SemiconjBy
    exact Subtype.ext (move_comm_switch (side_near_sgn b (a : SPerm T) L.o)
      (side_near_perm b (a : SPerm T) L.o)).eq
  c := ⟨central (Bool × T), central_mem h.neg_mem⟩
  c_sq := Subtype.ext central_mul_self
  c_comm g := by
    unfold Commute SemiconjBy
    refine Subtype.ext ?_
    show central (Bool × T) * (g : Perm (State (Bool × T))) = g * central (Bool × T)
    have hg : (g : Perm (State (Bool × T))) ∈ Subgroup.closure (lampGens L (Subgroup.closure S)) := g.2
    refine Subgroup.closure_induction
      (p := fun x _ => central (Bool × T) * x = x * central (Bool × T)) ?_ ?_ ?_ ?_ hg
    · rintro x ((⟨b, rfl⟩ | hx) | (⟨q, rfl⟩ | ⟨q, rfl⟩))
      · exact (central_comm_switch _).eq
      · rw [Set.mem_singleton_iff.1 hx]; exact (central_comm_move _).eq
      · exact (central_comm_move _).eq
      · exact (central_comm_move _).eq
    · rw [mul_one, one_mul]
    · intro x y _ _ hx hy
      exact (Commute.mul_right (show Commute (central (Bool × T)) x from hx)
        (show Commute (central (Bool × T)) y from hy)).eq
    · intro x _ hx
      exact (Commute.inv_right (show Commute (central (Bool × T)) x from hx)).eq
  sign b := Subtype.ext (side_neg_switch (!b) L.o)

theorem exists_lampData : ∃ (P G : Type) (_ : Group P) (_ : Group G) (D : LampData P G),
    Countable G ∧ D.c ≠ 1 := by
  obtain ⟨S, hS, h⟩ := exists_programs Letters.nat
  haveI : Countable (Subgroup.closure (S : Set (SPerm ℕ))) := by
    have h1 : ((Subgroup.closure (S : Set (SPerm ℕ)) : Subgroup _) : Set (SPerm ℕ)).Countable := by
      rw [FreeGroup.closure_eq_range, MonoidHom.coe_range]
      exact Set.countable_range _
    exact h1.to_subtype
  refine ⟨Subgroup.closure (S : Set (SPerm ℕ)), lampGroup Letters.nat (Subgroup.closure (S : Set (SPerm ℕ))),
    inferInstance, inferInstance, lampData Letters.nat (S : Set (SPerm ℕ)) S.finite_toSet
    (fun s hs => hS s (Finset.mem_coe.1 hs)) h, inferInstance, fun h1 => ?_⟩
  exact central_ne_one (X := Bool × ℕ) (congrArg Subtype.val h1)
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Smooth -/
section
namespace GroupApproximation.TwoTapes.Lamps
open scoped InnerProductSpace
noncomputable section
variable {P G : Type} [Group P] [Group G] (D : LampData P G) {σ : Type} [Fintype σ] (s : σ → P)

def pr (b : Bool) : σ → G := fun x => D.half b (s x)

def cop (b : Bool) : σ → G := fun x => D.half b (D.zero (s x))

def car (N : ℕ) (i : Fin N) : P := (D.carry N i).choose

theorem car_spec (N : ℕ) (i : Fin N) (a : P) :
    car D N i * D.fan N (Pi.mulSingle (some i) a) = D.zero a * car D N i := (D.carry N i).choose_spec a
variable (hs : ∀ x, s x * s x = 1)

def cubeHom (b : Bool) (N : ℕ) (x : σ) : (Option (Fin N) → ℤˣ) →* G :=
  (D.half b).comp ((D.fan N).comp (signs (s x) (hs x)))

def secP (b : Bool) (N : ℕ) (i : Fin N) (x : σ) : MonoidAlgebra ℝ G :=
  proj ((cubeHom D s hs b N x).comp (kill (some i)))

def secR (b : Bool) (N p : ℕ) (i : Fin N) : MonoidAlgebra ℝ G := cesaro (uavg (secP D s hs b N i)) p

def smoothL (b : Bool) (N p : ℕ) : MonoidAlgebra ℝ G :=
  uavg fun i : Fin N => gl (D.half b (car D N i)) * secR D s hs b N p i

theorem secR_comm (b : Bool) (N p : ℕ) (i : Fin N) (a : P) :
    gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) * secR D s hs b N p i
      = secR D s hs b N p i * gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) := by
  set A := gl (D.half b (D.fan N (Pi.mulSingle (some i) a))) with hA
  have h1 : ∀ x, Commute A (secP D s hs b N i x) := fun x =>
    commute_proj _ fun γ =>
      ((commute_mulSingle_signs_kill a (s x) (hs x) (some i) γ).map (D.fan N)).map (D.half b)
  have h2 : Commute A (uavg (secP D s hs b N i)) := by
    rw [Commute, SemiconjBy, mul_uavg, uavg_mul]; simp only [(h1 _).eq]
  rw [secR, cesaro, mul_uavg, uavg_mul]
  simp only [(h2.pow_right _).eq]
variable [Nonempty σ]

theorem en_smoothL_le (b : Bool) (N p : ℕ) {K C : ℝ}
    (hK : ∀ x, Ctl (pr D s b) (gl (D.half b (D.all (s x)))) K)
    (hC : ∀ (i : Fin (N + 1)) x, Ctl (pr D s b) (gl (D.half b (D.fan (N + 1) (Pi.mulSingle (some i) (s x))))) C)
    {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H) (hΦ : IsIso Φ) (v : H) :
    en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v)
      ≤ (2 * Fintype.card σ * K ^ 2 / (N + 1) + 4 * Fintype.card σ ^ 2 * C ^ 2 / (p + 1)) * en (pr D s b) Φ v := by
  set E := en (pr D s b) Φ v with hE
  have hE0 : 0 ≤ E := en_nonneg _ Φ v
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  have hN : (Fintype.card (Fin (N + 1)) : ℝ) = N + 1 := by rw [Fintype.card_fin]; push_cast; ring
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let A : Fin (N + 1) → σ → MonoidAlgebra ℝ G := fun i x =>
    gl (D.half b (D.fan (N + 1) (Pi.mulSingle (some i) (s x))))
  let z : Fin (N + 1) → σ → H := fun i x => Φ (A i x) v - v
  have hAc : ∀ i x, A i x = gl (cubeHom D s hs b (N + 1) x (Pi.mulSingle (some i) (-1))) := fun i x => by
    simp only [A, cubeHom, MonoidHom.comp_apply, signs_mulSingle]
  have hdisp : ∀ x, Φ (gl (cop D s b x)) (Φ (smoothL D s hs b (N + 1) p) v) - Φ (smoothL D s hs b (N + 1) p) v
      = uavg fun i => Φ (gl (D.half b (car D (N + 1) i))) (Φ (secR D s hs b (N + 1) p i) (z i x)) := by
    intro x
    have h1 : gl (cop D s b x) * smoothL D s hs b (N + 1) p - smoothL D s hs b (N + 1) p
        = uavg fun i => gl (D.half b (car D (N + 1) i)) * (secR D s hs b (N + 1) p i * (A i x - 1)) := by
      rw [smoothL, mul_uavg, uavg_sub]
      congr 1; funext i
      have e : gl (cop D s b x) * gl (D.half b (car D (N + 1) i))
          = gl (D.half b (car D (N + 1) i)) * A i x := by
        simp only [A, cop, gl_mul, ← map_mul, car_spec]
      rw [mul_sub, mul_one, mul_sub, ← secR_comm, ← mul_assoc, ← mul_assoc, e]
    have h2 := congrArg (fun a => Φ a v) h1
    simp only [map_sub, map_mul, map_uavg, uavg_apply, LinearMap.sub_apply, Module.End.mul_apply, map_one,
      Module.End.one_apply] at h2
    simpa only [z, map_sub, map_uavg, uavg_apply] using h2
  have hx : ∀ x, ‖Φ (gl (cop D s b x)) (Φ (smoothL D s hs b (N + 1) p) v) - Φ (smoothL D s hs b (N + 1) p) v‖ ^ 2
      ≤ (2 * K ^ 2 / (N + 1) + 4 * n * C ^ 2 / (p + 1)) * E := by
    intro x
    have hz : ∀ i, ‖z i x‖ ^ 2 ≤ C ^ 2 * E := fun i => (hC i x).sq_le Φ hΦ v
    have hPs : ∀ i y, (Φ (secP D s hs b (N + 1) i y)).IsSymmetric := fun i y => isSymmetric_proj _ hΦ
    have hPi : ∀ i y, Φ (secP D s hs b (N + 1) i y) * Φ (secP D s hs b (N + 1) i y)
        = Φ (secP D s hs b (N + 1) i y) := fun i y => by
      rw [← map_mul, secP, proj_mul_proj]
    have hR : ∀ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ 2 * ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 + 4 * n / (p + 1) * (C ^ 2 * E) := by
      intro i
      have h1 : Φ (secR D s hs b (N + 1) p i) = cesaro (uavg fun y => Φ (secP D s hs b (N + 1) i y)) p := by
        rw [secR, cesaro, map_uavg, cesaro]; simp only [map_pow, map_uavg]
      have h2 := norm_sq_cesaro_sub_le (fun y => Φ (secP D s hs b (N + 1) i y)) (hPs i) (hPi i) p x (z i x)
      rw [← h1] at h2
      have h3 : ‖Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))‖
          ≤ ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ := by
        rw [h1]
        refine norm_cesaro_le (fun v => ?_) p _
        rw [uavg_apply]
        exact norm_uavg_le fun y => norm_proj_le (hPs i y) (hPi i y) v
      have h4 : Φ (secR D s hs b (N + 1) p i) (z i x)
          = Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))
          + Φ (secR D s hs b (N + 1) p i) (z i x - Φ (secP D s hs b (N + 1) i x) (z i x)) := by
        rw [← map_add, add_sub_cancel]
      rw [h4]
      refine (norm_sq_add_le _ _).trans ?_
      have h5 : ‖Φ (secR D s hs b (N + 1) p i) (Φ (secP D s hs b (N + 1) i x) (z i x))‖ ^ 2
          ≤ ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 := by gcongr
      have h6 : 2 * n / (p + 1) * ‖z i x‖ ^ 2 ≤ 2 * n / (p + 1) * (C ^ 2 * E) := by gcongr; exact hz i
      have h7 : 4 * n / (p + 1) * (C ^ 2 * E) = 2 * (2 * n / (p + 1) * (C ^ 2 * E)) := by ring
      linarith
    have hsec : ∑ i, ‖Φ (secP D s hs b (N + 1) i x) (z i x)‖ ^ 2 ≤ K ^ 2 * E := by
      have h1 := sum_norm_sq_sector_le (fun i => Φ (A i x)) (fun i => Φ (secP D s hs b (N + 1) i x))
        (Φ (gl (D.half b (D.all (s x))))) (fun i v => hΦ _ v)
        (fun i => by
          rw [← map_mul, hAc, gl_mul, ← map_mul, ← Pi.mulSingle_mul]
          simp [gl_one])
        (fun i => hPs i x) (fun i => hPi i x)
        (fun i j hij => by
          have hij' : (some i : Option (Fin (N + 1))) ≠ some j := fun e => hij (Option.some.inj e)
          rw [← map_mul, hAc, secP]
          have := gl_mul_proj ((cubeHom D s hs b (N + 1) x).comp (kill (some j))) (Pi.mulSingle (some i) (-1))
          rw [MonoidHom.comp_apply, kill_mulSingle hij'] at this; rw [this])
        (fun i => by
          rw [← map_mul, ← map_mul, hAc, secP]
          have h2 : D.half b (D.all (s x)) = (cubeHom D s hs b (N + 1) x).comp (kill (some i)) (fun _ => -1)
              * cubeHom D s hs b (N + 1) x (Pi.mulSingle (some i) (-1)) := by
            rw [MonoidHom.comp_apply, ← map_mul, kill_mul_mulSingle]
            simp only [cubeHom, MonoidHom.comp_apply, signs_neg_one, D.fan_const]
          rw [h2, ← gl_mul, ← mul_assoc, proj_mul_gl])
        (fun i => by
          rw [← map_mul, ← map_mul]; congr 1
          exact commute_proj _ fun γ =>
            ((commute_mulSingle_signs_kill (s x) (s x) (hs x) (some i) γ).map (D.fan (N + 1))).map (D.half b)) v
      exact h1.trans ((hK x).sq_le Φ hΦ v)
    rw [hdisp]
    refine (norm_sq_uavg_le _).trans ?_
    simp only [hΦ _ _]
    rw [hN]
    have h1 : ∑ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ 2 * (K ^ 2 * E) + (N + 1) * (4 * n / (p + 1) * (C ^ 2 * E)) := by
      refine (Finset.sum_le_sum fun i _ => hR i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      linarith
    calc ((N : ℝ) + 1)⁻¹ * ∑ i, ‖Φ (secR D s hs b (N + 1) p i) (z i x)‖ ^ 2
        ≤ ((N : ℝ) + 1)⁻¹ * (2 * (K ^ 2 * E) + (N + 1) * (4 * n / (p + 1) * (C ^ 2 * E))) := by gcongr
      _ = _ := by field_simp
  calc en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v)
      ≤ ∑ _x : σ, (2 * K ^ 2 / (N + 1) + 4 * n * C ^ 2 / (p + 1)) * E := Finset.sum_le_sum fun x _ => hx x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring
variable {s} in
theorem exists_smooth (hgen : Subgroup.closure (Set.range s) = ⊤) {ρ : ℝ} (hρ : 0 < ρ) : ∃ N p : ℕ, ∀ b : Bool,
    ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
      (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
        ∀ v, en (cop D s b) Φ (Φ (smoothL D s hs b (N + 1) p) v) ≤ ρ * en (pr D s b) Φ v := by
  obtain ⟨K, _, hKc⟩ := exists_unif (κ := Bool × σ)
    (P := fun k C => Ctl (pr D s k.1) (gl (D.half k.1 (D.all (s k.2)))) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => exists_ctl (mem_closure_range hgen (D.half k.1) _)
  set n : ℝ := (Fintype.card σ : ℝ) with hn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * n * K ^ 2 / (ρ / 2))
  obtain ⟨C, _, hCc⟩ := exists_unif (κ := Bool × Fin (N + 1) × σ)
    (P := fun k C => Ctl (pr D s k.1)
      (gl (D.half k.1 (D.fan (N + 1) (Pi.mulSingle (some k.2.1) (s k.2.2))))) C)
    (fun _ _ _ hC h => h.weaken hC) fun k => exists_ctl (mem_closure_range hgen (D.half k.1) _)
  obtain ⟨p, hp⟩ := exists_nat_gt (4 * n ^ 2 * C ^ 2 / (ρ / 2))
  have small : ∀ {a : ℝ} {q : ℕ}, a / (ρ / 2) < q → a / (q + 1) ≤ ρ / 2 := fun {a q} h => by
    rw [div_lt_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨N, p, fun b H _ _ Φ hΦ v => ?_⟩
  refine (en_smoothL_le D s hs b N p (fun x => hKc (b, x)) (fun i x => hCc (b, i, x)) Φ hΦ v).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [small hN, small hp]) (en_nonneg _ Φ v)

theorem ctl_proj {Γ : Type} [Group Γ] [Fintype Γ] (θ : Γ →* G) {u : σ → G} {C : ℝ}
    (h : ∀ γ, Ctl u (gl (θ γ)) C) : Ctl u (proj θ) C := by
  unfold proj; exact ctl_avg h
variable {s} in
theorem ctl_secP (hgen : Subgroup.closure (Set.range s) = ⊤) (N : ℕ) (b : Bool) (i : Fin N) (x : σ) :
    ∃ C, 0 ≤ C ∧ Ctl (pr D s b) (secP D s hs b N i x) C := by
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun (γ : Option (Fin N) → ℤˣ) C => Ctl (pr D s b)
      (gl (((cubeHom D s hs b N x).comp (kill (some i))) γ)) C)
    (fun _ _ _ hC h => h.weaken hC)
    (fun γ => exists_ctl (mem_closure_range hgen (D.half b)
      (D.fan N (signs (s x) (hs x) (kill (some i) γ)))))
  exact ⟨C, hC, ctl_proj _ h⟩
variable {s} in
theorem ctl_secR (hgen : Subgroup.closure (Set.range s) = ⊤) (N p : ℕ) (b : Bool) (i : Fin N) :
    ∃ C, 0 ≤ C ∧ Ctl (pr D s b) (secR D s hs b N p i) C := by
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun x C => Ctl (pr D s b) (secP D s hs b N i x) C)
    (fun _ _ _ hC h => h.weaken hC) (fun x => ctl_secP D hs hgen N b i x)
  have h1 : Ctl (pr D s b) (uavg (secP D s hs b N i)) C := ctl_avg h
  exact ⟨p * C, by positivity, h1.ces hC p⟩
variable {s} in
theorem ctl_smoothL (hgen : Subgroup.closure (Set.range s) = ⊤) (N p : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ b : Bool, Ctl (pr D s b) (smoothL D s hs b (N + 1) p) C := by
  refine exists_unif (P := fun b C => Ctl (pr D s b) (smoothL D s hs b (N + 1) p) C)
    (fun _ _ _ hC h => h.weaken hC) fun b => ?_
  obtain ⟨C, hC, h⟩ := exists_unif (P := fun (i : Fin (N + 1)) C => Ctl (pr D s b)
      (gl (D.half b (car D (N + 1) i)) * secR D s hs b (N + 1) p i) C)
    (fun _ _ _ hC h => h.weaken hC) (fun i => by
      obtain ⟨C₁, hC₁, h₁⟩ := exists_ctl (mem_closure_range hgen (D.half b) (car D (N + 1) i))
      obtain ⟨C₂, hC₂, h₂⟩ := ctl_secR D hs hgen (N + 1) p b i
      exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂, Ctl.comp h₁ h₂⟩)
  refine ⟨C, hC, ?_⟩
  unfold smoothL
  exact ctl_avg h
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Leave -/
section
open Filter Matrix
open scoped Matrix ComplexOrder
namespace GroupApproximation.TwoTapes.Lamps
noncomputable section

structure LampRooms (d m : ℕ) (ε : ℝ) where
  σ : Type
  [fσ : Fintype σ]
  gen : Bool → σ → UMat d
  α : ℝ
  hα : 0 ≤ α
  p : Bool → Fin m → UMat d
  H : Bool → UMat d
  B : Bool → UMat d
  anti : ∀ s, mnorm ((H s : Mat d) * (B s : Mat d) + (B s : Mat d) * (H s : Mat d)) ≤ ε
  commH : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ j,
    lnorm (fun i => (H s : Mat d) * lconj (p s j) X i - lconj (p s j) X i * (H s : Mat d)) ≤ ε
  leave : ∀ s {ι : Type} [Fintype ι] (X : ι → Mat d), Good (gen s) α X → ∀ i : Fin m,
    ∃ (μ : Type) (_ : Fintype μ) (E D : μ → Mat d),
      cov E = cov (lconj (p s i)⁻¹
        (testList (lavg fun j : {j : Fin m // j ≠ i} => lconj (p s j) X) (B s))) ∧
      Good (gen (!s)) α D ∧ lnorm (E - D) ≤ ε

instance {d m : ℕ} {ε : ℝ} (R : LampRooms d m ε) : Fintype R.σ := R.fσ

theorem leave_core {d : ℕ} {σ ι κ τ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [Fintype τ] [Nonempty τ]
    (hd : d ≠ 0) (uA uD : σ → UMat d) (O : Option τ → ListOp d) (v : Option τ → UMat d)
    {r ε₁ C₂ η α : ℝ} (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁) (hC₂ : 0 ≤ C₂) (h0 : 0 < η) (h1 : η ≤ 1) (hα : 0 ≤ α)
    (hO : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd (O t ι Z))
    (hE : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → energy uD (O t ι Z) ≤ r * energy uA Z + ε₁)
    (hV : ∀ t (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
      lnorm (lconj (v t) Z - O t ι Z) ≤ C₂ * energy uA Z + ε₁)
    (hnum1 : 3 * (r * α + ε₁) ≤ √η * α) (hnum2 : 3 * (C₂ * α + ε₁) ≤ η)
    {X : ι → Mat d} (hX : Good uA α X) {Q : κ → Mat d} (hQ : Good uA α Q) :
    ∃ (μ : Type) (_ : Fintype μ) (E W : μ → Mat d),
      cov E = cov (mixT (lavg fun t : τ => lconj (v (some t)) X) (lconj (v none) Q)) ∧
        Good uD α W ∧ lnorm (E - W) ≤ η + 2 * √η := by
  have he₁ : 0 ≤ r * α + ε₁ := by positivity
  have he₂ : 0 ≤ C₂ * α + ε₁ := by positivity
  have hone : ∀ {ν : Type} [Fintype ν] {Z : ν → Mat d}, Good uA α Z → ∀ t,
      Bdd (O t ν Z) ∧ energy uD (O t ν Z) ≤ r * α + ε₁ ∧ lnorm (lconj (v t) Z - O t ν Z) ≤ C₂ * α + ε₁ := by
    intro ν _ Z hZ t
    have hZb := hZ.2.1.bdd
    exact ⟨hO t ν Z hZb, (hE t ν Z hZb).trans (by gcongr; exact hZ.2.2),
      (hV t ν Z hZb).trans (by gcongr; exact hZ.2.2)⟩
  have hY₀F : Full (lavg fun t : τ => lconj (v (some t)) X) := Full.lavg fun t => hX.2.1.lconj _
  have hQ₀F : Full (lconj (v none) Q) := hQ.2.1.lconj _
  have hY₁B : Bdd (lavg fun t : τ => O (some t) ι X) := Bdd.lavg fun t => (hone hX (some t)).1
  have hQ₁B : Bdd (O none κ Q) := (hone hQ none).1
  have hTe := energy_mixT_le uD hY₁B hQ₁B (energy_lavg_le uD he₁ fun t => (hone hX (some t)).2.1)
    (hone hQ none).2.1
  have hTd := lnorm_mixT_sub_le hY₀F.bdd hY₁B hQ₀F.bdd hQ₁B
    (lnorm_lavg_sub_le he₂ fun t => (hone hX (some t)).2.2) (hone hQ none).2.2
  obtain ⟨E, W, hE', hW, hEW⟩ := exists_good_near hd uD (hY₀F.mixT hQ₀F)
    ((LSym.lavg fun t => hX.1.lconj _).mixT (hQ.1.lconj _)) (hY₁B.mixT hQ₁B) h0 h1 hα (hTd.trans hnum2)
    (hTe.trans hnum1)
  exact ⟨_, inferInstance, E, W, hE', hW, hEW⟩

theorem exists_params {C₂ C₃ η ε : ℝ} (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ α ε₁ : ℝ, 0 < α ∧ 0 < ε₁ ∧ 3 * (√η / 6 * α + ε₁) ≤ √η * α ∧ 3 * (C₂ * α + ε₁) ≤ η ∧
      C₃ * α + 2 * ε₁ ≤ ε := by
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hq1 : √η ≤ 1 := Real.sqrt_le_one.2 hη1
  obtain ⟨α, hα⟩ : ∃ α, α = min (η / (6 * (C₂ + 1))) (ε / (2 * (C₃ + 1))) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact lt_min (by positivity) (by positivity)
  have h4 : α * (6 * (C₂ + 1)) ≤ η := (le_div_iff₀ (by positivity)).1 (hα ▸ min_le_left _ _)
  have h5 : α * (2 * (C₃ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (hα ▸ min_le_right _ _)
  have h6 : √η * α ≤ α := mul_le_of_le_one_left hα0.le hq1
  have h7 : 0 ≤ C₂ * α := mul_nonneg h₂ hα0.le
  have h8 : 0 ≤ C₃ * α := mul_nonneg h₃ hα0.le
  exact ⟨α, √η * α / 6, hα0, by positivity, by linarith, by linarith, by linarith⟩
variable {P G : Type} [Group P] [Group G] (D : LampData P G) {σ : Type} [Fintype σ] (s : σ → P)

def DoorBound (b : Bool) (g : G) (C : ℝ) : Prop :=
  ∀ (H : Type) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : MonoidAlgebra ℝ G →ₐ[ℝ] Module.End ℝ H), IsIso Φ →
      ∀ v, en (pr D s (!b)) Φ (Φ (gl g) v) ≤ C * en (cop D s b) Φ v
variable {D s} in
theorem DoorBound.weaken {b : Bool} {g : G} {C C' : ℝ} (h : DoorBound D s b g C) (hC : C ≤ C') :
    DoorBound D s b g C' := fun H _ _ Φ hΦ v =>
  (h H Φ hΦ v).trans (mul_le_mul_of_nonneg_right hC (en_nonneg _ Φ v))
variable {s} in
theorem exists_doorBound (hgen : Subgroup.closure (Set.range s) = ⊤) (b : Bool) (g : G)
    (hg : ∀ a, ∃ a', D.half (!b) a * g = g * D.half b (D.zero a')) :
    ∃ C, 0 ≤ C ∧ DoorBound D s b g C := by
  choose a' ha' using hg
  obtain ⟨C, _, h⟩ := exists_unif (κ := σ)
    (P := fun x C => Ctl (cop D s b) (gl (D.half b (D.zero (a' (s x))))) C)
    (fun _ _ _ hC h => h.weaken hC)
    fun x => exists_ctl (mem_closure_range hgen ((D.half b).comp D.zero) (a' (s x)))
  refine ⟨Fintype.card σ * C ^ 2, by positivity, fun H _ _ Φ hΦ v => ?_⟩
  have h1 : ∀ x, ‖Φ (gl (pr D s (!b) x)) (Φ (gl g) v) - Φ (gl g) v‖ ^ 2 ≤ C ^ 2 * en (cop D s b) Φ v := by
    intro x
    have h2 : Φ (gl (pr D s (!b) x)) (Φ (gl g) v) - Φ (gl g) v
        = Φ (gl g) (Φ (gl (D.half b (D.zero (a' (s x))))) v - v) := by
      rw [map_sub, gl_apply_mul, gl_apply_mul, pr, ha']
    rw [h2, hΦ]
    exact (h x).sq_le Φ hΦ v
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
variable [Nonempty σ] (hs : ∀ x, s x * s x = 1)

theorem isAvg_smoothL (b : Bool) (N p : ℕ) : IsAvg (smoothL D s hs b (N + 1) p) :=
  IsAvg.uavg fun _ => (IsAvg.single _).mul
    (IsAvg.uavg fun _ => (IsAvg.uavg fun _ => IsAvg.uavg fun _ => IsAvg.single _).pow _)

theorem late_good_pairQ (b : Bool) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ M in late G, Good (fam M (pr D s b)) α (pairQ (M.2 (D.y b))) := by
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  filter_upwards [(eventually_all (ι := σ)).2 fun x => late_commute (D.y_comm b (s x)) (div_pos hα hc)]
    with M hM
  refine ⟨LSym.lsymm _, Full.pairQ _, ?_⟩
  rw [pairQ, energy_lsymm]
  refine (energy_unit_le (fam M (pr D s b)) (M.2 (D.y b)) (r := α / Fintype.card σ) fun x => hM x).trans_eq ?_
  field_simp

theorem late_anti (b : Bool) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 →
      mnorm ((M.2 (D.half (!b) D.z) : Mat M.1) * (M.2 (D.y b) : Mat M.1)
        + (M.2 (D.y b) : Mat M.1) * (M.2 (D.half (!b) D.z) : Mat M.1)) ≤ ε := by
  have h4 : 0 < ε / 4 := by positivity
  filter_upwards [((Near.of (D.half (!b) D.z)).mul (Near.of (D.y b))) _ h4,
    ((Near.of D.c).mul ((Near.of (D.y b)).mul (Near.of (D.half (!b) D.z)))) _ h4] with M h1 h2 hc
  rw [D.sign b] at h1
  rw [mnorm_sub_rev] at h2
  set Z : UMat M.1 := M.2 (D.half (!b) D.z) with hZ
  set Y : UMat M.1 := M.2 (D.y b) with hY
  have e : (Z : Mat M.1) * (Y : Mat M.1) + (Y : Mat M.1) * (Z : Mat M.1)
      = (((Z * Y : UMat M.1) : Mat M.1) - ((M.2 D.c * (Y * Z) : UMat M.1) : Mat M.1))
        + ((M.2 D.c : Mat M.1) + 1) * ((Y * Z : UMat M.1) : Mat M.1) := by
    change _ = ((Z : Mat M.1) * (Y : Mat M.1) - (M.2 D.c : Mat M.1) * ((Y : Mat M.1) * (Z : Mat M.1)))
        + ((M.2 D.c : Mat M.1) + 1) * ((Y : Mat M.1) * (Z : Mat M.1))
    rw [Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  refine (mnorm_add_le _ _).trans ?_
  rw [mnorm_mul_unitary]
  have h3 := mnorm_sub_le ((Z * Y : UMat M.1) : Mat M.1) (M.2 (D.c * (D.y b * D.half (!b) D.z)) : Mat M.1)
    ((M.2 D.c * (Y * Z) : UMat M.1) : Mat M.1)
  linarith
include hs in
theorem exists_lampRooms (hgen : Subgroup.closure (Set.range s) = ⊤) {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, M.1 ≠ 0 → mnorm ((M.2 D.c : Mat M.1) + 1) ≤ ε / 2 → Nonempty (LampRooms M.1 n ε) := by
  classical
  let ch : Bool → Fin n → Option (Fin n) → G := fun b i t =>
    (D.door b (roomIdx (some i)))⁻¹ * D.door b (roomIdx t)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_unif (κ := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})
    (P := fun q C => DoorBound D s q.1.1 (ch q.1.1 q.1.2.1 q.1.2.2) C) (fun _ _ _ hCC hq => hq.weaken hCC)
    (fun q => exists_doorBound D hgen q.1.1 _ (D.door_spec q.1.1 _ _ (roomIdx_ne q.2)))
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 ((ε / 3) ^ 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hq0 : 0 < √η := Real.sqrt_pos.2 hη0
  have hqε : √η ≤ ε / 3 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [hη]; exact min_le_right _ _⟩
  have hηq : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hρ0 : 0 < (√η / 6) ^ 2 / (C₁ + 1) := by positivity
  obtain ⟨N, p, hsm⟩ := exists_smooth D hs hgen hρ0
  obtain ⟨C₂, hC₂, hdr⟩ := ctl_smoothL D hs hgen N p
  let L : Bool → MonoidAlgebra ℝ G := fun b => smoothL D s hs b (N + 1) p
  have hroom : ∀ q : Bool × Fin n, ∃ w, (D.door q.1 (roomIdx (some q.2)))⁻¹
      * (D.door q.1 (roomIdx (none : Option (Fin n))) * D.half (!q.1) D.z
        * (D.door q.1 (roomIdx (none : Option (Fin n))))⁻¹) * D.door q.1 (roomIdx (some q.2)) = D.half q.1 w := by
    rintro ⟨b, j⟩
    obtain ⟨a', ha⟩ := D.door_spec b (roomIdx (none : Option (Fin n))) (roomIdx (some j))
      (roomIdx_ne (i := j) (t := none) (by simp)).symm D.z
    refine ⟨D.zero a', ?_⟩
    have e : D.half (!b) D.z = (D.door b (roomIdx (none : Option (Fin n))))⁻¹ * D.door b (roomIdx (some j))
        * D.half b (D.zero a')
        * ((D.door b (roomIdx (none : Option (Fin n))))⁻¹ * D.door b (roomIdx (some j)))⁻¹ := by
      rw [← ha, mul_inv_cancel_right]
    show (D.door b (roomIdx (some j)))⁻¹ * (D.door b (roomIdx (none : Option (Fin n))) * D.half (!b) D.z
      * (D.door b (roomIdx (none : Option (Fin n))))⁻¹) * D.door b (roomIdx (some j)) = D.half b (D.zero a')
    rw [e]; group
  choose w hw using hroom
  obtain ⟨C₃, hC₃, h₃⟩ := exists_unif (κ := Bool × Fin n)
    (P := fun q C => Ctl (pr D s q.1) (gl (D.half q.1 (w q))) C)
    (fun _ _ _ hCC hq => hq.weaken hCC) (fun q => exists_ctl (mem_closure_range hgen (D.half q.1) (w q)))
  obtain ⟨α, ε₁, hα, hε₁, hnum1, hnum2, hnum3⟩ := exists_params hC₂ hC₃ hη0 hη1 hε
  let U : ∀ M : Model G, Bool → Option (Fin n) → UMat M.1 := fun M b t => M.2 (D.door b (roomIdx t))
  let R : ∀ M : Model G, Bool → G → UMat M.1 := fun M b y => U M b none * M.2 y * (U M b none)⁻¹
  have ev1 := (eventually_all (ι := {q : Bool × Fin n × Option (Fin n) // q.2.2 ≠ some q.2.1})).2 fun q =>
    late_energy_le (pr D s q.1.1) (pr D s (!q.1.1)) (gl (ch q.1.1 q.1.2.1 q.1.2.2) * L q.1.1)
      (r := √η / 6) (by positivity) (fun H _ _ Φ hΦ v => by
        rw [map_mul, Module.End.mul_apply]
        refine (h₁ q H Φ hΦ _).trans ?_
        have hE0 := en_nonneg (pr D s q.1.1) Φ v
        calc C₁ * en (cop D s q.1.1) Φ (Φ (L q.1.1) v)
            ≤ C₁ * ((√η / 6) ^ 2 / (C₁ + 1) * en (pr D s q.1.1) Φ v) := by
              gcongr; exact hsm q.1.1 H Φ hΦ v
          _ = C₁ / (C₁ + 1) * ((√η / 6) ^ 2 * en (pr D s q.1.1) Φ v) := by ring
          _ ≤ 1 * ((√η / 6) ^ 2 * en (pr D s q.1.1) Φ v) := by
              gcongr
              exact (div_le_one (by positivity)).2 (by linarith)
          _ = _ := one_mul _) hε₁
  have ev2 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    late_near_le (pr D s q.1) (gl (ch q.1 q.2.1 q.2.2) * L q.1) (ch q.1 q.2.1 q.2.2) hC₂
      (fun H _ _ Φ hΦ v => by
        rw [map_mul, Module.End.mul_apply, ← map_sub, hΦ]
        exact (hdr q.1).sq_le Φ hΦ v) (half_pos hε₁)
  have ev3 := (eventually_all (ι := Bool × Fin n)).2 fun q => late_ctl hC₃ (h₃ q) hε₁
  have ev4 := (eventually_all (ι := Bool)).2 fun b => late_good_pairQ D s b hα
  have ev5 := (eventually_all (ι := Bool × Fin n × Option (Fin n))).2 fun q =>
    Near.lconj_sub (u := fun M => (U M q.1 (some q.2.1))⁻¹ * U M q.1 q.2.2)
      (v := fun M => M.2 (ch q.1 q.2.1 q.2.2)) (g := ch q.1 q.2.1 q.2.2)
      ((Near.of _).inv.mul (Near.of _)) (Near.of _) (half_pos hε₁)
  have ev6 := (eventually_all (ι := Bool × Fin n)).2 fun q =>
    Near.lconj_sub (u := fun M => (U M q.1 (some q.2))⁻¹ * R M q.1 (D.half (!q.1) D.z) * U M q.1 (some q.2))
      (v := fun M => M.2 (D.half q.1 (w q))) (g := D.half q.1 (w q))
      (by
        rw [← hw q]
        exact ((Near.of _).inv.mul (((Near.of _).mul (Near.of _)).mul (Near.of _).inv)).mul (Near.of _))
      (Near.of _) hε₁
  have ev7 := (eventually_all (ι := Bool)).2 fun b => late_anti D b hε
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with M e1 e2 e3 e4 e5 e6 e7 hd hc
  refine ⟨{ σ := σ, gen := fun b => fam M (pr D s b), α := α, hα := hα.le, p := fun b j => U M b (some j),
            H := fun b => R M b (D.half (!b) D.z), B := fun b => R M b (D.y b),
            anti := ?_, commH := ?_, leave := ?_ }⟩
  · intro b
    refine le_of_eq_of_le ?_ (e7 b hc)
    have h1 : ∀ y z : G, (R M b y : Mat M.1) * (R M b z : Mat M.1)
        = (U M b none : Mat M.1) * ((M.2 y : Mat M.1) * (M.2 z : Mat M.1)) * (U M b none : Mat M.1)ᴴ := by
      intro y z
      change (((R M b y) * (R M b z) : UMat M.1) : Mat M.1)
        = ((U M b none * (M.2 y * M.2 z) * (U M b none)⁻¹ : UMat M.1) : Mat M.1)
      congr 1; simp only [R]; group
    show mnorm ((R M b (D.half (!b) D.z) : Mat M.1) * (R M b (D.y b) : Mat M.1)
      + (R M b (D.y b) : Mat M.1) * (R M b (D.half (!b) D.z) : Mat M.1)) = _
    rw [h1, h1, ← Matrix.add_mul, ← Matrix.mul_add, mnorm, msq_conj, mnorm]
  · intro b ι _ X hX j
    show lnorm (fun i => (R M b (D.half (!b) D.z) : Mat M.1) * lconj (U M b (some j)) X i
      - lconj (U M b (some j)) X i * (R M b (D.half (!b) D.z) : Mat M.1)) ≤ ε
    rw [lnorm_comm_room]
    have h1 := e6 (b, j) ι X hX.2.1.bdd
    have h2 := e3 (b, j) ι X hX.2.1.bdd
    have h3 : C₃ * energy (fam M (pr D s b)) X ≤ C₃ * α := by gcongr; exact hX.2.2
    dsimp only at h1 h2
    linarith [lnorm_sub_le (lconj ((U M b (some j))⁻¹ * R M b (D.half (!b) D.z) * U M b (some j)) X)
      (lconj (M.2 (D.half b (w (b, j)))) X) X]
  · intro b ι _ X hX i
    haveI : Nonempty {j : Fin n // j ≠ i} := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨j, hj⟩ := exists_ne i; exact ⟨⟨j, hj⟩⟩
    let lab : Option {j : Fin n // j ≠ i} → Option (Fin n) := fun t => t.map Subtype.val
    have hlab : ∀ t, lab t ≠ some i := by
      rintro (_ | ⟨j, hj⟩)
      · simp [lab]
      · simpa [lab] using hj
    obtain ⟨μ, iμ, E, W, hE, hW, hEW⟩ := leave_core hd (fam M (pr D s b)) (fam M (pr D s (!b)))
      (fun t ι _ Z => TwoTapes.act M.2 Z (gl (ch b i (lab t)) * L b)) (fun t => (U M b (some i))⁻¹ * U M b (lab t))
      (r := √η / 6) (by positivity) hε₁.le hC₂ hη0 hη1 hα.le
      (fun t ι _ Z hZ => ((IsAvg.single _).mul (isAvg_smoothL D s hs b N p)).bdd M.2 hZ)
      (fun t ι _ Z hZ => e1 ⟨(b, i, lab t), hlab t⟩ ι Z hZ)
      (fun t ι _ Z hZ => by
        have h1 := e2 (b, i, lab t) ι Z hZ
        have h2 := e5 (b, i, lab t) ι Z hZ
        rw [lnorm_sub_rev] at h1
        dsimp only at h1 h2
        linarith [lnorm_sub_le (lconj ((U M b (some i))⁻¹ * U M b (lab t)) Z) (lconj (M.2 (ch b i (lab t))) Z)
          (TwoTapes.act M.2 Z (gl (ch b i (lab t)) * L b))])
      hnum1 hnum2 hX (e4 b)
    refine ⟨μ, iμ, E, W, ?_, hW, hEW.trans (by linarith)⟩
    rw [hE]
    refine congrArg cov ?_
    have hR : R M b (D.y b) = U M b none * M.2 (D.y b) * (U M b none)⁻¹ := rfl
    rw [testList_eq, lconj_mixT, lconj_lavg, hR, pairQ_conj, ← lconj_mul]
    simp only [← lconj_mul]
    rfl
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Hide -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d m : ℕ} {ε : ℝ}

theorem sc_room_le (R : LampRooms d m ε) (hm : 2 ≤ m) {s : Bool} {ι : Type} [Fintype ι]
    {x : ι → Mat d} {a : ι → ℝ} (hx : IsOrth x a) (hxG : Good (R.gen s) R.α x)
    (hwin : ∀ (μ : Type) [Fintype μ] (D : μ → Mat d), Good (R.gen (!s)) R.α D →
      sc x a (cov D) ≤ d / 2) (j : Fin m) :
    sc (lconj (R.p s j) x) a (cov (testList (lavg fun k => lconj (R.p s k) x) (R.B s)))
      ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  have hX : ∀ k, Full (lconj (R.p s k) x) := fun k => hx.full.lconj _
  have hcard : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  haveI : Nonempty (Fin m) := ⟨j⟩
  haveI : Nonempty {k : Fin m // k ≠ j} := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hcard j
    exact ⟨⟨k, hk⟩⟩
  have hYf : Full (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    Full.lavg fun k => hX k.1
  have hYs : LSym (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    LSym.lavg fun k => hxG.1.lconj _
  have h1 := sc_lip (hx.lconj (R.p s j)) ((Full.lavg hX).testList (R.B s))
    ((full_drop hX j hcard).testList (R.B s))
  have h2 := drop_close hX (R.B s) j hcard
  have h3 : cov (testList (wcat (dropAmp j) fun k => lconj (R.p s k) x) (R.B s))
      = cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)) :=
    cov_testList_congr (cov_drop (fun k => lconj (R.p s k) x) j) (R.B s)
  obtain ⟨μ, iμ, E, D, hE, hD, hED⟩ := R.leave s x hxG j
  obtain ⟨ν, iν, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  have h4 : sc (lconj (R.p s j) x) a
      (cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)))
        = sc x a (cov E) := by
    have h5 := sc_lconj (hx.lconj (R.p s j)) hw (R.p s j)⁻¹
    rw [lconj_inv_lconj, cov_lconj_congr _ hwY, hwY] at h5
    rw [hE]
    exact h5.symm
  have hEf : Full E := by
    have h5 := (hYf.testList (R.B s)).lconj (R.p s j)⁻¹
    exact ⟨(gramR_congr hE).trans h5.1, (gramL_congr hE).trans h5.2⟩
  have h6 := sc_lip hx hEf hD.2.1
  have h7 := hwin μ D hD
  have hd : (0 : ℝ) ≤ 2 * d := mul_nonneg zero_le_two (Nat.cast_nonneg d)
  have h8 := mul_le_mul_of_nonneg_left h2 hd
  have h9 := mul_le_mul_of_nonneg_left hED hd
  rw [h3, h4] at h1
  rw [Fintype.card_fin] at h8
  linarith

theorem hide (R : LampRooms d m ε) (hm : 2 ≤ m) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧
      ∑ i, fsq ((R.H s : Mat d) * v i - v i * (R.H s : Mat d)) ≤ ε ^ 2 * d ∧
      sc v a (cov (testList v (R.B s))) ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  obtain ⟨s, ι, iι, x, a, hx, hxG, hwin⟩ := pick_side R.gen R.hα
  have j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Fin m) := ⟨j₀⟩
  have hX : ∀ k, IsOrth (lconj (R.p s k) x) a := fun k => hx.lconj _
  have hYs : LSym (lavg fun k => lconj (R.p s k) x) := LSym.lavg fun k => hxG.1.lconj _
  have hYf : Full (lavg fun k => lconj (R.p s k) x) := Full.lavg fun k => (hX k).full
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (R.commH s x hxG j₀)
  obtain ⟨ν, iν, v, b, hv, hvY⟩ := exists_orth hYs hYf
  obtain ⟨τ, iτ, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  refine ⟨s, ν, iν, v, b, hv, ?_, ?_⟩
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commH s x hxG k)
  · rw [cov_testList_congr hvY (R.B s), ← hwY]
    refine sc_lavg_le hX hv hvY hw fun k => ?_
    rw [hwY]
    exact sc_room_le R hm hx hxG (fun μ _ D hD => hwin D hD) k
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## NearFit -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
section Bill
variable {d : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

theorem cov_lmul_eq_sum (Z : κ → Mat d) (v : ι → Mat d) :
    cov (lmul Z v) = ∑ z, Lm (Z z) * cov v * (Lm (Z z))ᴴ := by
  have h1 : ∀ z, Lm (Z z) * cov v * (Lm (Z z))ᴴ = cov fun i => Z z * v i := fun z => by
    rw [cov_eq v, cov_eq (fun i => Z z * v i), ← Lm_mul_col (Z z) v, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  exact cov_lcat fun z i => Z z * v i

theorem cov_sum_lmul (X : κ → Mat d) (Y : κ' → Mat d) (v : ι → Mat d) :
    cov (lmul (Sum.elim X Y) v) = cov (lmul X v) + cov (lmul Y v) := by
  simp only [cov_lmul_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem cov_rsmul_lmul (c : ℝ) (X : κ → Mat d) (v : ι → Mat d) :
    cov (lmul (c • X) v) = (c ^ 2) • cov (lmul X v) := by
  have h1 : lmul (c • X) v = c • lmul X v := funext fun p => Matrix.smul_mul c (X p.1) (v p.2)
  rw [h1, cov_rsmul]

theorem cov_one_lmul (v : ι → Mat d) : cov (lmul (fun _ : Unit => (1 : Mat d)) v) = cov v := by
  simp [cov_lmul_eq_sum]

def moves (v : ι → Mat d) (B : UMat d) : Unit ⊕ ι ⊕ (ι × ι) ⊕ (ι × (Unit ⊕ Unit)) → Mat d :=
  lmix4 (fun _ : Unit => (1 : Mat d)) v (lmul v v) (lmul v (pairQ B))

theorem full_moves {v : ι → Mat d} (hv : Full v) (B : UMat d) : Full (moves v B) :=
  Full.lmix4 (by simpa using Full.unit (1 : UMat d)) hv (hv.lmul hv) (hv.lmul (Full.pairQ B))

theorem cov_testList (v : ι → Mat d) (B : UMat d) :
    cov (testList v B) = cov (lmul (moves v B) v) := by
  rw [testList, moves, lmix4, lmix4, cov_rsmul_lmul, cov_sum_lmul, cov_sum_lmul, cov_sum_lmul,
    cov_one_lmul, cov_rsmul, cov_sum, cov_sum, cov_sum]

theorem rcost_hidden (v : ι → Mat d) {Z : κ → Mat d} (hZ : Full Z)
    {R F : Matrix (Vx d) (Vx d) ℂ} {c : ℝ} (hcomm : ∀ z : Mat d, Lm z * R = R * Lm z)
    (hn : (R - F) * cov v = (c : ℂ) • F) (T : Matrix (Vx d) (Vx d) ℂ) :
    rcost R (cov (lmul Z v)) c T = rcost R (cov v) c F +
      ∑ z, (fsq ((T * Lm (Z z) - Lm (Z z) * F) * colMat v) +
        c * fsq (T * Lm (Z z) - Lm (Z z) * F)) := by
  have hL : ∑ z, (Lm (Z z))ᴴ * Lm (Z z) = 1 := sum_Lm_conj_mul (z := Z) hZ.1
  have hL' : ∑ z, Lm (Z z) * (Lm (Z z))ᴴ = 1 := sum_Lm_mul_conj (z := Z) hZ.2
  have h1 : ∀ z, rcost (Lm (Z z) * R) (cov v) c (T * Lm (Z z)) =
      rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) +
        (fsq ((T * Lm (Z z) - Lm (Z z) * F) * colMat v) +
          c * fsq (T * Lm (Z z) - Lm (Z z) * F)) := by
    intro z
    have hn' : (Lm (Z z) * R - Lm (Z z) * F) * cov v = (c : ℂ) • (Lm (Z z) * F) := by
      rw [← Matrix.mul_sub, Matrix.mul_assoc, hn, Matrix.mul_smul]
    have h2 := rcost_add (cov_posSemidef v).isHermitian hn' (T * Lm (Z z) - Lm (Z z) * F)
    rw [add_sub_cancel] at h2
    rw [h2, fsq_mul_col, add_assoc]
  have h3 : rcost R (cov (lmul Z v)) c T =
      ∑ z, rcost (Lm (Z z) * R) (cov v) c (T * Lm (Z z)) := by
    have h4 : ∀ z, (R - T) * (Lm (Z z) * cov v * (Lm (Z z))ᴴ) * (R - T)ᴴ =
        (Lm (Z z) * R - T * Lm (Z z)) * cov v * (Lm (Z z) * R - T * Lm (Z z))ᴴ := by
      intro z
      have h5 : Lm (Z z) * R - T * Lm (Z z) = (R - T) * Lm (Z z) := by
        rw [Matrix.sub_mul, hcomm]
      rw [h5, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h7 : ∑ z, fsq (T * Lm (Z z)) = fsq T := sum_fsq_mul_right (fun z => Lm (Z z)) hL' T
    have h8 : (trace ((R - T) * cov (lmul Z v) * (R - T)ᴴ)).re =
        ∑ z, (trace ((Lm (Z z) * R - T * Lm (Z z)) * cov v *
          (Lm (Z z) * R - T * Lm (Z z))ᴴ)).re := by
      rw [cov_lmul_eq_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [h4 z]
    simp only [rcost, Finset.sum_add_distrib]
    rw [h8, ← Finset.mul_sum, h7]
  have h6 : ∑ z, rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) = rcost R (cov v) c F := by
    have h9 : ∀ z, rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) =
        fsq (Lm (Z z) * ((R - F) * colMat v)) + c * fsq (Lm (Z z) * F) := by
      intro z
      rw [rcost, ← fsq_mul_col, ← Matrix.mul_sub, Matrix.mul_assoc]
    have h10 : ∑ z, fsq (Lm (Z z) * ((R - F) * colMat v)) = fsq ((R - F) * colMat v) :=
      sum_fsq_mul_left (fun z => Lm (Z z)) hL _
    have h11 : ∑ z, fsq (Lm (Z z) * F) = fsq F := sum_fsq_mul_left (fun z => Lm (Z z)) hL F
    simp only [h9, Finset.sum_add_distrib]
    rw [h10, ← Finset.mul_sum, h11, rcost, ← fsq_mul_col]
  rw [h3, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, h6]

def loss (v : ι → Mat d) (a : ι → ℝ) (T F : ι → Matrix (Vx d) (Vx d) ℂ) (z : Mat d) : ℝ :=
  ∑ h, (fsq ((T h * Lm z - Lm z * F h) * colMat v) + a h * fsq (T h * Lm z - Lm z * F h))
variable {v : ι → Mat d} {a : ι → ℝ} {T F : ι → Matrix (Vx d) (Vx d) ℂ}

theorem loss_nonneg (ha : ∀ i, 0 < a i) (z : Mat d) : 0 ≤ loss v a T F z :=
  Finset.sum_nonneg fun h _ => add_nonneg (fsq_nonneg _) (mul_nonneg (ha h).le (fsq_nonneg _))

theorem price_le_loss (z : Mat d) :
    ∑ h, a h * fsq (T h * Lm z - Lm z * F h) ≤ loss v a T F z :=
  Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (fsq_nonneg _)

theorem data_le_loss (ha : ∀ i, 0 < a i) (z : Mat d) :
    ∑ h, fsq ((T h * Lm z - Lm z * F h) * colMat v) ≤ loss v a T F z :=
  Finset.sum_le_sum fun h _ => le_add_of_nonneg_right (mul_nonneg (ha h).le (fsq_nonneg _))

theorem loss_rsmul (c : ℝ) (z : Mat d) : loss v a T F (c • z) = c ^ 2 * loss v a T F z := by
  have h1 : Lm (c • z) = (c : ℂ) • Lm z := by
    rw [← Lm_smul]
    congr 1
  have h2 : ∀ h, T h * Lm (c • z) - Lm (c • z) * F h = (c : ℂ) • (T h * Lm z - Lm z * F h) := by
    intro h
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have h3 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [loss, loss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [h2, Matrix.smul_mul, fsq_smul, fsq_smul, h3]
  ring

theorem sum_loss_lmix4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (A : ι₁ → Mat d) (B : ι₂ → Mat d) (C : ι₃ → Mat d) (D : ι₄ → Mat d) :
    ∑ z, loss v a T F (lmix4 A B C D z) = (∑ i, loss v a T F (A i) + ∑ i, loss v a T F (B i) +
      ∑ i, loss v a T F (C i) + ∑ i, loss v a T F (D i)) / 4 := by
  simp only [lmix4, Pi.smul_apply, loss_rsmul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [← Finset.mul_sum]
  ring

theorem half_loss_le (ha : ∀ i, 0 < a i) (B : UMat d) :
    (∑ l, loss v a T F (v l * (B : Mat d))) / 2 ≤ ∑ p, loss v a T F (lmul v (pairQ B) p) := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : lmul v (pairQ B) (l, Sum.inl ()) = ((√2 : ℝ)⁻¹ : ℝ) • (v l * (B : Mat d)) := by
    have h2 : pairQ B (Sum.inl ()) = ((√2 : ℝ)⁻¹ : ℝ) • (B : Mat d) := rfl
    show v l * pairQ B (Sum.inl ()) = _
    rw [h2, Matrix.mul_smul]
  have h3 : loss v a T F (v l * (B : Mat d)) / 2 =
      loss v a T F (lmul v (pairQ B) (l, Sum.inl ())) := by
    rw [h1, loss_rsmul, inv_sqrt_two_sq]
    ring
  rw [h3]
  exact Finset.single_le_sum (f := fun y => loss v a T F (lmul v (pairQ B) (l, y)))
    (fun y _ => loss_nonneg ha _) (Finset.mem_univ (Sum.inl ()))
end Bill
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

structure NearFit (v : ι → Mat d) (a : ι → ℝ) (B : UMat d)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) (t : ℝ) : Prop where
  one : ∑ h, a h * fsq (T h - ofit v a v a h) ≤ 4 * t
  left : ∑ l, ∑ h, a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h) ≤ 4 * t
  leftB : ∑ l, ∑ h, a h * fsq (T h * Lm (v l * (B : Mat d))
    - Lm (v l * (B : Mat d)) * ofit v a v a h) ≤ 8 * t
  data : ∑ l, ∑ j, ∑ h, fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v)
    ≤ 4 * t

theorem exists_nearFit {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (B : UMat d) {t : ℝ}
    (h : sc v a (cov (testList v B)) ≤ d / 2 + t) :
    ∃ T : ι → Matrix (Vx d) (Vx d) ℂ, NearFit v a B T t := by
  obtain ⟨T, hT⟩ : ∃ T : ι → Matrix (Vx d) (Vx d) ℂ,
      ∑ i, rcost (Rm (v i)) (cov (testList v B)) (a i) (T i) ≤ d / 2 + t :=
    ⟨fun i => rfit (Rm (v i)) (cov (testList v B)) (a i), h⟩
  have h1 : ∑ i, rcost (Rm (v i)) (cov v) (a i) (ofit v a v a i) = d / 2 :=
    (score_eq (R := fun i => Rm (v i)) (cov_posSemidef v) hv.pos (F := ofit v a v a)
      (ofit_normal hv hv)).symm.trans (sc_self hv)
  have h2 : ∑ i, rcost (Rm (v i)) (cov (testList v B)) (a i) (T i) =
      ∑ i, rcost (Rm (v i)) (cov v) (a i) (ofit v a v a i) +
        ∑ z, loss v a T (ofit v a v a) (moves v B z) := by
    have h3 : ∑ z, loss v a T (ofit v a v a) (moves v B z) =
        ∑ i, ∑ z, (fsq ((T i * Lm (moves v B z) - Lm (moves v B z) * ofit v a v a i) * colMat v) +
          a i * fsq (T i * Lm (moves v B z) - Lm (moves v B z) * ofit v a v a i)) := by
      simp only [loss]
      exact Finset.sum_comm
    rw [cov_testList, h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_hidden v (full_moves hv.full B)
      (fun z => Lm_Rm_comm z (v i)) (ofit_normal hv hv i) (T i)
  have h4 : ∑ z, loss v a T (ofit v a v a) (moves v B z) ≤ t := by
    rw [h2, h1] at hT
    linarith
  rw [moves, sum_loss_lmix4, Fintype.sum_prod_type (f := fun p => loss v a T (ofit v a v a)
    (lmul v v p))] at h4
  have h5 := half_loss_le (v := v) (T := T) (F := ofit v a v a) hv.pos B
  have p0 : 0 ≤ loss v a T (ofit v a v a) 1 := loss_nonneg hv.pos 1
  have p1 : 0 ≤ ∑ l, loss v a T (ofit v a v a) (v l) :=
    Finset.sum_nonneg fun l _ => loss_nonneg hv.pos _
  have p2 : 0 ≤ ∑ l, ∑ j, loss v a T (ofit v a v a) (v l * v j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => loss_nonneg hv.pos _
  have p3 : 0 ≤ ∑ l, loss v a T (ofit v a v a) (v l * (B : Mat d)) :=
    Finset.sum_nonneg fun l _ => loss_nonneg hv.pos _
  have h6 : loss v a T (ofit v a v a) 1 + ∑ l, loss v a T (ofit v a v a) (v l) +
      ∑ l, ∑ j, loss v a T (ofit v a v a) (v l * v j) +
        ∑ p, loss v a T (ofit v a v a) (lmul v (pairQ B) p) ≤ 4 * t := by
    have h7 : ∑ _i : Unit, loss v a T (ofit v a v a) 1 = loss v a T (ofit v a v a) 1 := by
      simp
    rw [h7] at h4
    have h8 : ∀ l j, lmul v v (l, j) = v l * v j := fun _ _ => rfl
    simp only [h8] at h4
    linarith
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · have h7 := price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) 1
    simp only [Lm_one, Matrix.mul_one, Matrix.one_mul] at h7
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) (v l)
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) (v l * (B : Mat d))
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        data_le_loss (v := v) (T := T) (F := ofit v a v a) hv.pos (v l * v j)
    linarith
end
end GroupApproximation.TwoTapes
end

/- ## Penalty -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {ι : Type*} [Fintype ι]

def comm (H B : UMat d) : Mat d := (H : Mat d) * (B : Mat d) - (B : Mat d) * (H : Mat d)

theorem sum_le_comb {κ : Type*} [Fintype κ] {f g k : κ → ℝ} (p q : ℝ)
    (h : ∀ i, f i ≤ p * g i + q * k i) : ∑ i, f i ≤ p * ∑ i, g i + q * ∑ i, k i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

theorem fsq_add_three {m k : Type*} [Fintype m] [Fintype k] (A B C : Matrix m k ℂ) :
    fsq (A + B + C) ≤ 3 * fsq A + 3 * fsq B + 3 * fsq C := by
  rw [fsq_add, fsq_add, ip_add_left]
  linarith [two_ip_le A B, two_ip_le A C, two_ip_le B C]

theorem fsq_sub_mul_le {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    {A B : Matrix m m ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (x : Matrix m k ℂ) :
    fsq ((A - B) * x) ≤ 4 * fsq x := by
  have h1 := fsq_sub_le (A * x) (B * x)
  rw [fsq_iso_mul hA, fsq_iso_mul hB] at h1
  rw [Matrix.sub_mul]
  linarith

theorem fsq_unitary_mul (U : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq ((U : Mat d) * x) = fsq x := fsq_iso_mul (coe_conjTranspose_mul U) x

theorem fsq_mul_unitary (U : UMat d) {k : Type*} [Fintype k] (x : Matrix k (Fin d) ℂ) :
    fsq (x * (U : Mat d)) = fsq x := fsq_mul_coiso (coe_mul_conjTranspose U) x

theorem Lm_iso {z : Mat d} (hz : zᴴ * z = 1) : (Lm z)ᴴ * Lm z = 1 := by
  rw [Lm_conj, ← Lm_mul, hz, Lm_one]

theorem Lm_coiso {z : Mat d} (hz : z * zᴴ = 1) : Lm z * (Lm z)ᴴ = 1 := by
  rw [Lm_conj, ← Lm_mul, hz, Lm_one]

theorem Rm_iso {z : Mat d} (hz : z * zᴴ = 1) : (Rm z)ᴴ * Rm z = 1 := by
  rw [Rm_conj, ← Rm_mul, hz, Rm_one]

theorem comm_eq_sub (H B : UMat d) :
    comm H B = ((H * B : UMat d) : Mat d) - ((B * H : UMat d) : Mat d) := rfl

theorem conjTranspose_iso (U : UMat d) : ((U : Mat d)ᴴ)ᴴ * (U : Mat d)ᴴ = 1 := by
  rw [conjTranspose_conjTranspose, coe_mul_conjTranspose]

theorem fsq_comm_mul_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq (comm H B * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub]
  exact fsq_sub_mul_le (coe_conjTranspose_mul _) (coe_conjTranspose_mul _) x

theorem fsq_comm_conj_mul_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix (Fin d) k ℂ) :
    fsq ((comm H B)ᴴ * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, conjTranspose_sub]
  exact fsq_sub_mul_le (conjTranspose_iso _) (conjTranspose_iso _) x

theorem fsq_mul_comm_le (H B : UMat d) {k : Type*} [Fintype k] (x : Matrix k (Fin d) ℂ) :
    fsq (x * comm H B) ≤ 4 * fsq x := by
  have h1 := fsq_comm_conj_mul_le H B xᴴ
  rwa [← conjTranspose_mul, fsq_conjTranspose, fsq_conjTranspose] at h1

theorem fsq_Lm_comm_mul_le (H B : UMat d) (x : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm (comm H B) * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, Lm_sub]
  exact fsq_sub_mul_le (Lm_iso (coe_conjTranspose_mul _)) (Lm_iso (coe_conjTranspose_mul _)) x

theorem fsq_Lm_comm_conj_mul_le (H B : UMat d) (x : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm ((comm H B)ᴴ) * x) ≤ 4 * fsq x := by
  rw [comm_eq_sub, conjTranspose_sub, Lm_sub]
  exact fsq_sub_mul_le (Lm_iso (conjTranspose_iso _)) (Lm_iso (conjTranspose_iso _)) x

theorem sum_fsq_comm_mul {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {C : Mat d} {e : ℝ}
    (hC : ∑ i, fsq (C * v i - v i * C) ≤ e) :
    ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ 4 * e := by
  have key : ∀ l j, fsq (C * (v l * v j) - v l * v j * C)
      ≤ 2 * fsq ((C * v l - v l * C) * v j) + 2 * fsq (v l * (C * v j - v j * C)) := by
    intro l j
    have e1 : C * (v l * v j) - v l * v j * C
        = (C * v l - v l * C) * v j + v l * (C * v j - v j * C) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [e1]
    exact fsq_add_le _ _
  have h1 : ∑ l, ∑ j, fsq ((C * v l - v l * C) * v j) = ∑ l, fsq (C * v l - v l * C) :=
    Finset.sum_congr rfl fun l _ => sum_fsq_list_mul hv.right _
  have h2 : ∑ l, ∑ j, fsq (v l * (C * v j - v j * C)) = ∑ j, fsq (C * v j - v j * C) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_fsq_mul_list hv.left _
  have h3 : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C)
      ≤ 2 * ∑ l, ∑ j, fsq ((C * v l - v l * C) * v j)
        + 2 * ∑ l, ∑ j, fsq (v l * (C * v j - v j * C)) :=
    sum_le_comb 2 2 fun l => sum_le_comb 2 2 fun j => key l j
  rw [h1, h2] at h3
  linarith

theorem fsq_comm_comm_le (H B : UMat d) (y : Mat d) :
    fsq (comm H B * y - y * comm H B)
      ≤ 8 * fsq ((H : Mat d) * y - y * (H : Mat d))
        + 8 * fsq ((B : Mat d) * y - y * (B : Mat d)) := by
  have e1 : comm H B * y - y * comm H B
      = ((H : Mat d) * ((B : Mat d) * y - y * (B : Mat d))
          + ((H : Mat d) * y - y * (H : Mat d)) * (B : Mat d))
        - ((B : Mat d) * ((H : Mat d) * y - y * (H : Mat d))
          + ((B : Mat d) * y - y * (B : Mat d)) * (H : Mat d)) := by
    rw [comm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 := fsq_add_le ((H : Mat d) * ((B : Mat d) * y - y * (B : Mat d)))
    (((H : Mat d) * y - y * (H : Mat d)) * (B : Mat d))
  have h2 := fsq_add_le ((B : Mat d) * ((H : Mat d) * y - y * (H : Mat d)))
    (((B : Mat d) * y - y * (B : Mat d)) * (H : Mat d))
  rw [fsq_unitary_mul, fsq_mul_unitary] at h1 h2
  rw [e1]
  refine (fsq_sub_le _ _).trans ?_
  linarith

theorem fsq_sq_comm_le (H B : UMat d) {y : Mat d} (hy : yᴴ = y) :
    fsq ((comm H B)ᴴ * comm H B * y - y * ((comm H B)ᴴ * comm H B))
      ≤ 16 * fsq (comm H B * y - y * comm H B) := by
  have e1 : (comm H B)ᴴ * comm H B * y - y * ((comm H B)ᴴ * comm H B)
      = (comm H B)ᴴ * (comm H B * y - y * comm H B)
        + ((comm H B)ᴴ * y - y * (comm H B)ᴴ) * comm H B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have e2 : (comm H B)ᴴ * y - y * (comm H B)ᴴ = -(comm H B * y - y * comm H B)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, neg_sub]
  have e3 : fsq ((comm H B)ᴴ * y - y * (comm H B)ᴴ) = fsq (comm H B * y - y * comm H B) := by
    rw [e2, fsq_neg, fsq_conjTranspose]
  have h1 := fsq_comm_conj_mul_le H B (comm H B * y - y * comm H B)
  have h2 := fsq_mul_comm_le H B ((comm H B)ᴴ * y - y * (comm H B)ᴴ)
  rw [e3] at h2
  rw [e1]
  refine (fsq_add_le _ _).trans ?_
  linarith

theorem comm_bound {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d) {e : ℝ}
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e)
    (hB : ∑ i, fsq ((B : Mat d) * v i - v i * (B : Mat d)) ≤ e) :
    ∑ l, ∑ j, fsq ((comm H B)ᴴ * comm H B * (v l * v j) - v l * v j * ((comm H B)ᴴ * comm H B))
      ≤ 1024 * e := by
  have h1 : ∑ i, fsq ((comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B))
      ≤ 128 * ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d))
        + 128 * ∑ i, fsq ((B : Mat d) * v i - v i * (B : Mat d)) :=
    sum_le_comb 128 128 fun i => by
      have h2 := fsq_sq_comm_le H B (hv.herm i)
      have h3 := fsq_comm_comm_le H B (v i)
      linarith
  have h4 := sum_fsq_comm_mul hv (e := 256 * e) (h1.trans (by linarith))
  linarith

theorem fsq_col_mul_conj {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (Y : ι → Mat d) :
    fsq (colMat Y * (colMat v)ᴴ) = ∑ i, a i * fsq (Y i) := by
  classical
  have key : ∀ (z : ℂ) (r : ℝ), (z * ((r : ℂ) * star z)).re = r * ‖z‖ ^ 2 := by
    intro z r
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have h1 : fsq (colMat Y * (colMat v)ᴴ)
      = ip (colMat Y)ᴴ (diagonal (fun i => (a i : ℂ)) * (colMat Y)ᴴ) := by
    rw [← fsq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, fsq_eq_ip,
      ip_mul_left, ← Matrix.mul_assoc, hv.gram]
  rw [h1, ip_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [diagonal_mul, conjTranspose_apply, star_star]
  exact key _ _
section Predictor
variable [DecidableEq ι] {v : ι → Mat d} {a : ι → ℝ}

theorem sum_fsq_ofit_switch (hv : IsOrth v a) {B : UMat d} {T : ι → Matrix (Vx d) (Vx d) ℂ}
    {t : ℝ} (hT : NearFit v a B T t) :
    ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
      ≤ 24 * t := by
  have key : ∀ l h,
      a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d)))
        ≤ 2 * (a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h))
          + 2 * (a h * fsq (T h * Lm (v l * (B : Mat d))
            - Lm (v l * (B : Mat d)) * ofit v a v a h)) := by
    intro l h
    have e1 : Lm (v l) * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
        = (T h * Lm (v l) - Lm (v l) * ofit v a v a h) * Lm (B : Mat d)
          - (T h * Lm (v l * (B : Mat d)) - Lm (v l * (B : Mat d)) * ofit v a v a h) := by
      rw [Lm_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have h1 := fsq_sub_le ((T h * Lm (v l) - Lm (v l) * ofit v a v a h) * Lm (B : Mat d))
      (T h * Lm (v l * (B : Mat d)) - Lm (v l * (B : Mat d)) * ofit v a v a h)
    rw [fsq_mul_coiso (Lm_coiso (coe_mul_conjTranspose B)), ← e1] at h1
    exact (mul_le_mul_of_nonneg_left h1 (hv.pos h).le).trans_eq (by ring)
  have h2 : ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
      = ∑ l, ∑ h, a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (a h * ·)
      (sum_fsq_mul_left (fun l => Lm (v l)) (sum_Lm_conj_mul hv.left) _).symm
  have h3 : ∑ l, ∑ h, a h * fsq (Lm (v l)
          * (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d)))
      ≤ 2 * ∑ l, ∑ h, a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h)
        + 2 * ∑ l, ∑ h, a h * fsq (T h * Lm (v l * (B : Mat d))
          - Lm (v l * (B : Mat d)) * ofit v a v a h) :=
    sum_le_comb 2 2 fun l => sum_le_comb 2 2 fun h => key l h
  rw [h2]
  linarith [hT.left, hT.leftB]

theorem sum_fsq_ofit_side (hv : IsOrth v a) (H : UMat d) {e : ℝ}
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e) :
    ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h) ≤ e := by
  have key : ∀ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h)
      ≤ 1 / 4 * ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) := by
    intro h
    have e1 : (Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h
        = colMat (fun i => (((a h + a i)⁻¹ : ℝ) : ℂ)
            • ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d))) * (colMat v)ᴴ := by
      rw [ofit, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1
      rw [Matrix.sub_mul, Lm_mul_col, Rm_mul_col]
      ext p i
      simp only [mul_diagonal, Matrix.sub_apply, colMat_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e1, fsq_col_mul_conj hv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : 0 < a h + a i := add_pos (hv.pos h) (hv.pos i)
    have h2 : a h * a i * (a h + a i)⁻¹ ^ 2 ≤ 1 / 4 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h1 2)]
      nlinarith [sq_nonneg (a h - a i)]
    rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (fsq_nonneg _))
    ring
  have h3 := sum_fsq_comm_mul hv hH
  rw [Finset.sum_comm] at h3
  calc ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h)
      ≤ ∑ h, 1 / 4 * ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) :=
        Finset.sum_le_sum fun h _ => key h
    _ = 1 / 4 * ∑ h, ∑ i, fsq ((H : Mat d) * (v i * v h) - v i * v h * (H : Mat d)) := by
        rw [Finset.mul_sum]
    _ ≤ e := by linarith
end Predictor

theorem fsq_Lm_comm_le (H B : UMat d) (F : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm (comm H B) * F) ≤ 12 * fsq (Lm (B : Mat d) * F - F * Lm (B : Mat d))
      + 6 * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * F) := by
  have e1 : Lm (B : Mat d) * (Rm (H : Mat d) * F) = Rm (H : Mat d) * (Lm (B : Mat d) * F) := by
    rw [← Matrix.mul_assoc, Lm_Rm_comm, Matrix.mul_assoc]
  have e2 : Lm (comm H B) * F
      = (Lm (H : Mat d) - Rm (H : Mat d)) * (Lm (B : Mat d) * F - F * Lm (B : Mat d))
        + (Lm (H : Mat d) - Rm (H : Mat d)) * F * Lm (B : Mat d)
        + -(Lm (B : Mat d) * ((Lm (H : Mat d) - Rm (H : Mat d)) * F)) := by
    rw [comm, Lm_sub, Lm_mul, Lm_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e1]
    abel
  have h1 := fsq_sub_mul_le (Lm_iso (coe_conjTranspose_mul H)) (Rm_iso (coe_mul_conjTranspose H))
    (Lm (B : Mat d) * F - F * Lm (B : Mat d))
  rw [e2]
  refine (fsq_add_three _ _ _).trans ?_
  rw [fsq_neg, fsq_iso_mul (Lm_iso (coe_conjTranspose_mul B)),
    fsq_mul_coiso (Lm_coiso (coe_mul_conjTranspose B))]
  linarith

theorem fsq_Lm_sq_le (H B : UMat d) (T F : Matrix (Vx d) (Vx d) ℂ) :
    fsq (Lm ((comm H B)ᴴ * comm H B) * T)
      ≤ 8 * fsq (Lm (comm H B) * F) + 32 * fsq (T - F) := by
  have e1 : Lm ((comm H B)ᴴ * comm H B) * T
      = Lm ((comm H B)ᴴ) * (Lm (comm H B) * F)
        + Lm ((comm H B)ᴴ) * (Lm (comm H B) * (T - F)) := by
    rw [Lm_mul]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h1 := fsq_Lm_comm_conj_mul_le H B (Lm (comm H B) * F)
  have h2 := fsq_Lm_comm_conj_mul_le H B (Lm (comm H B) * (T - F))
  have h3 := fsq_Lm_comm_mul_le H B (T - F)
  rw [e1]
  refine (fsq_add_le _ _).trans ?_
  linarith

theorem penalty [DecidableEq ι] {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d)
    {T : ι → Matrix (Vx d) (Vx d) ℂ} {t e : ℝ} (hT : NearFit v a B T t)
    (hH : ∑ i, fsq ((H : Mat d) * v i - v i * (H : Mat d)) ≤ e) :
    ∑ h, a h * fsq (Lm ((comm H B)ᴴ * comm H B) * T h) ≤ 2432 * t + 48 * e := by
  have h1 := sum_fsq_ofit_switch hv hT
  have h2 := sum_fsq_ofit_side hv H hH
  have h3 : ∑ h, a h * fsq (Lm (comm H B) * ofit v a v a h)
      ≤ 12 * ∑ h, a h * fsq (Lm (B : Mat d) * ofit v a v a h - ofit v a v a h * Lm (B : Mat d))
        + 6 * ∑ h, a h * fsq ((Lm (H : Mat d) - Rm (H : Mat d)) * ofit v a v a h) :=
    sum_le_comb 12 6 fun h =>
      (mul_le_mul_of_nonneg_left (fsq_Lm_comm_le H B (ofit v a v a h)) (hv.pos h).le).trans_eq
        (by ring)
  have h4 : ∑ h, a h * fsq (Lm ((comm H B)ᴴ * comm H B) * T h)
      ≤ 8 * ∑ h, a h * fsq (Lm (comm H B) * ofit v a v a h)
        + 32 * ∑ h, a h * fsq (T h - ofit v a v a h) :=
    sum_le_comb 8 32 fun h =>
      (mul_le_mul_of_nonneg_left (fsq_Lm_sq_le H B (T h) (ofit v a v a h))
        (hv.pos h).le).trans_eq (by ring)
  linarith [hT.one]
end
end GroupApproximation.TwoTapes
end

/- ## Recover -/
section
namespace GroupApproximation.TwoTapes
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ip_mul_right {k l h : Type*} [Fintype k] [Fintype l] [Fintype h] (A : Matrix k l ℂ)
    (L : Matrix l h ℂ) (B : Matrix k h ℂ) : ip (A * L) B = ip A (B * Lᴴ) := by
  rw [ip_eq_trace', ip_eq_trace', conjTranspose_mul, Matrix.mul_assoc]

theorem ip_self_mul (U V : Mat d) : ip (U * Uᴴ) (V * Vᴴ) = fsq (Vᴴ * U) := by
  rw [ip_mul_right, conjTranspose_conjTranspose, fsq_eq_ip, ip_mul_left,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem bessel {k h : Type*} [Fintype k] [Fintype h] {V : Matrix h ι ℂ} {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hV : Vᴴ * V = diagonal fun i => (a i : ℂ)) (M : Matrix k h ℂ) :
    ∑ l, (a l)⁻¹ * ∑ p, ‖(M * V) p l‖ ^ 2 ≤ fsq M := by
  set D : Matrix ι ι ℂ := diagonal fun i => (((a i)⁻¹ : ℝ) : ℂ) with hD
  set P := M * V with hP
  have hDV : D * (Vᴴ * V) = 1 := by
    rw [hV, hD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ha i).ne', Complex.ofReal_one]
  have h1 : ip (P * D * Vᴴ) M = ip (P * D) P := by
    rw [ip_mul_right, conjTranspose_conjTranspose, ← hP]
  have h2 : ip (P * D * Vᴴ) (P * D * Vᴴ) = ip (P * D) P := by
    rw [ip_mul_right, conjTranspose_conjTranspose, Matrix.mul_assoc (P * D), Matrix.mul_assoc P,
      hDV, Matrix.mul_one]
  have h3 : ip (P * D) P = ∑ l, (a l)⁻¹ * ∑ p, ‖P p l‖ ^ 2 := by
    rw [ip_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hD, mul_diagonal, Complex.sq_norm, Complex.normSq_apply]
    generalize (a l)⁻¹ = c
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h4 := fsq_nonneg (P * D * Vᴴ - M)
  rw [fsq_sub, fsq_eq_ip (P * D * Vᴴ), h1, h2, h3] at h4
  linarith

def vecM (x : Mat d) : Matrix (Vx d) Unit ℂ := colMat fun _ => x

theorem Lm_mul_vecM (z x : Mat d) : Lm z * vecM x = vecM (z * x) := Lm_mul_col _ _

theorem fsq_vecM (x : Mat d) : fsq (vecM x) = fsq x := by
  rw [vecM, fsq_col]; simp

theorem vecM_sub (x y : Mat d) : vecM (x - y) = vecM x - vecM y := rfl

theorem fsq_mul_split {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) : fsq (M * colMat X) = ∑ i, fsq (M * vecM (X i)) := by
  rw [fsq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem fsq_Lm_mul_le {K : Mat d} (hK : ∀ x : Mat d, fsq (K * x) ≤ 4 * fsq x)
    (M : Matrix (Vx d) Unit ℂ) : fsq (Lm K * M) ≤ 4 * fsq M := by
  have e : M = vecM (Matrix.of fun a b => M (a, b) ()) := by
    ext p u; rfl
  rw [e, Lm_mul_vecM, fsq_vecM, fsq_vecM]
  exact hK _

theorem fsq_mul_vecM {k κ : Type*} [Fintype k] [Fintype κ] (M : Matrix k (Vx d) ℂ)
    (X : κ → Mat d) (i : κ) : fsq (M * vecM (X i)) = ∑ p, ‖(M * colMat X) p i‖ ^ 2 := by
  rw [fsq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem fsq_ofReal_smul (c : ℝ) (x : Mat d) : fsq ((c : ℂ) • x) = c ^ 2 * fsq x := by
  rw [fsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

def coef (a : ι → ℝ) (i h : ι) : ℝ := a i / (a h + a i)

theorem coef_nonneg {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : 0 ≤ coef a i h :=
  div_nonneg (ha i).le (add_pos (ha h) (ha i)).le

theorem coef_add {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h + coef a h i = 1 := by
  have h1 : a h + a i ≠ 0 := (add_pos (ha h) (ha i)).ne'
  simp only [coef]
  rw [add_comm (a i) (a h), ← add_div, add_comm (a i) (a h), div_self h1]

theorem coef_le_one {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h ≤ 1 := by
  linarith [coef_add ha i h, coef_nonneg ha h i]

theorem coef_sq_le_one {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i h : ι) : coef a i h ^ 2 ≤ 1 :=
  pow_le_one₀ (coef_nonneg ha i h) (coef_le_one ha i h)

theorem coef_sq_le_inv {a : ι → ℝ} (ha : ∀ i, 0 < a i) (h l : ι) :
    coef a h l ^ 2 ≤ a h / 4 * (a l)⁻¹ := by
  have h1 : 0 < a l + a h := add_pos (ha l) (ha h)
  simp only [coef]
  rw [div_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (pow_pos h1 2) (mul_pos four_pos (ha l))]
  nlinarith [mul_nonneg (ha h).le (sq_nonneg (a l - a h))]

def wprod (v : ι → Mat d) (a : ι → ℝ) (β : ι × ι) : Mat d :=
  ((coef a β.1 β.2 : ℝ) : ℂ) • (v β.1 * v β.2)
variable {v : ι → Mat d} {a : ι → ℝ}

theorem wprod_conj (hv : IsOrth v a) (β : ι × ι) :
    (wprod v a β)ᴴ = ((coef a β.1 β.2 : ℝ) : ℂ) • (v β.2 * v β.1) := by
  rw [wprod, conjTranspose_smul, conjTranspose_mul, hv.herm, hv.herm, Complex.star_def,
    Complex.conj_ofReal]

theorem ofit_mul_vecM (hv : IsOrth v a) (β : ι × ι) :
    ofit v a v a β.2 * vecM (v β.1) = vecM (wprod v a β) := by
  have h1 := ofit_apply v a hv β.2
  ext p u
  have h2 := congrFun (congrFun h1 p) β.1
  rw [Matrix.mul_apply] at h2 ⊢
  exact h2

theorem sum_fsq_mul_pair (hv : IsOrth v a) (x : Mat d) :
    ∑ β : ι × ι, fsq (x * (v β.1 * v β.2)) = fsq x := by
  rw [Fintype.sum_prod_type]
  simp only [← Matrix.mul_assoc, sum_fsq_list_mul hv.right]

theorem sum_pairs_data (T : ι → Matrix (Vx d) (Vx d) ℂ) :
    ∑ α : ι × ι, ∑ β : ι × ι, fsq ((T β.2 * Lm (v α.2 * v α.1)
        - Lm (v α.2 * v α.1) * ofit v a v a β.2) * vecM (v β.1))
      = ∑ l, ∑ j, ∑ h,
        fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => (fsq_mul_split
    (T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) v).symm

theorem sum_pairs_comm (C : Mat d) :
    ∑ α : ι × ι, fsq (C * (v α.2 * v α.1) - v α.2 * v α.1 * C)
      = ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) := by
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sum_four_comm (F : ι → ι → ι → ι → ℝ) :
    ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h := by
  calc ∑ j, ∑ l, ∑ i, ∑ h, F j l i h = ∑ j, ∑ l, ∑ h, ∑ i, F j l i h :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ h, ∑ l, ∑ i, F j l i h := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ l, ∑ i, F j l i h := Finset.sum_comm
    _ = ∑ h, ∑ j, ∑ i, ∑ l, F j l i h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem fsq_compare (hv : IsOrth v a) {C : Mat d}
    (hC : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) (z : Mat d) (β : ι × ι) :
    fsq (vecM (z * (C * wprod v a β)) - Lm C * T β.2 * vecM (z * v β.1))
      ≤ 32 * fsq ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))
        + 2 * fsq ((C * z - z * C) * (v β.1 * v β.2)) := by
  have e1 : Lm C * T β.2 * vecM (z * v β.1) = Lm C * (T β.2 * Lm z * vecM (v β.1)) := by
    rw [← Lm_mul_vecM]
    simp only [Matrix.mul_assoc]
  have e2 : Lm z * ofit v a v a β.2 * vecM (v β.1) = vecM (z * wprod v a β) := by
    rw [Matrix.mul_assoc, ofit_mul_vecM hv, Lm_mul_vecM]
  have e : vecM (z * (C * wprod v a β)) - Lm C * T β.2 * vecM (z * v β.1)
      = -(Lm C * ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1)))
        - vecM ((C * z - z * C) * wprod v a β) := by
    rw [e1, Matrix.sub_mul (T β.2 * Lm z), e2, Matrix.mul_sub, Lm_mul_vecM,
      Matrix.sub_mul (C * z), vecM_sub, Matrix.mul_assoc C, Matrix.mul_assoc z]
    abel
  have h3 : fsq (vecM ((C * z - z * C) * wprod v a β))
      ≤ fsq ((C * z - z * C) * (v β.1 * v β.2)) := by
    rw [fsq_vecM, wprod, Matrix.mul_smul, fsq_ofReal_smul]
    exact mul_le_of_le_one_left (fsq_nonneg _) (coef_sq_le_one hv.pos _ _)
  have h4 := fsq_sub_le (-(Lm C * ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))))
    (vecM ((C * z - z * C) * wprod v a β))
  rw [fsq_neg] at h4
  rw [e]
  linarith [hC ((T β.2 * Lm z - Lm z * ofit v a v a β.2) * vecM (v β.1))]

theorem sum_compare_le (hv : IsOrth v a) {C : Mat d}
    (hC : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) {t r : ℝ}
    (ht : ∑ l, ∑ j, ∑ h,
      fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) ≤ 4 * t)
    (hr : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ r) :
    ∑ α : ι × ι, ∑ β : ι × ι, fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
      - Lm C * T β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ 128 * t + 2 * r := by
  have ht' := (sum_pairs_data (v := v) (a := a) T).le.trans ht
  have hr' := (sum_pairs_comm (v := v) C).le.trans hr
  have h1 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) =>
      fsq_compare hv hC T (v α.2 * v α.1) β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_fsq_mul_pair hv] at h1
  linarith

theorem bessel_one (hv : IsOrth v a) (S : Matrix (Vx d) (Vx d) ℂ) (h j i : ι) :
    ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ a h / 4 * fsq (S * Rm (v i) * Rm (v j)) := by
  have h3 := bessel hv.pos hv.gram (S * Rm (v i) * Rm (v j))
  have e : S * Rm (v i) * Rm (v j) * colMat v = S * colMat fun l => v l * v j * v i := by
    rw [Matrix.mul_assoc, Rm_mul_col, Matrix.mul_assoc, Rm_mul_col]
  rw [e] at h3
  have h4 : ∀ l, fsq (S * vecM (v l * v j * v i))
      = ∑ p, ‖(S * colMat fun l => v l * v j * v i) p l‖ ^ 2 :=
    fun l => fsq_mul_vecM S (fun l => v l * v j * v i) l
  calc ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ ∑ l, a h / 4 * ((a l)⁻¹ * ∑ p, ‖(S * colMat fun l => v l * v j * v i) p l‖ ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        calc coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
            ≤ a h / 4 * (a l)⁻¹ * fsq (S * vecM (v l * v j * v i)) :=
              mul_le_mul_of_nonneg_right (coef_sq_le_inv hv.pos h l) (fsq_nonneg _)
          _ = _ := by rw [h4 l, mul_assoc]
    _ ≤ a h / 4 * fsq (S * Rm (v i) * Rm (v j)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h3 (div_nonneg (hv.pos h).le (by norm_num))

theorem bessel_two (hv : IsOrth v a) (S : Matrix (Vx d) (Vx d) ℂ) (h : ι) :
    ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i)) ≤ a h / 4 * fsq S := by
  have hRm : ∑ i, Rm (v i) * (Rm (v i))ᴴ = 1 := by
    simp only [Rm_conj, hv.herm, ← Rm_mul]
    rw [← Rm_sum, hv.sq, Rm_one]
  have h5 : ∀ M : Matrix (Vx d) (Vx d) ℂ, ∑ i, fsq (M * Rm (v i)) = fsq M :=
    fun M => sum_fsq_mul_right (fun i => Rm (v i)) hRm M
  calc ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S * vecM (v l * v j * v i))
      ≤ ∑ j, ∑ i, a h / 4 * fsq (S * Rm (v i) * Rm (v j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => bessel_one hv S h j i
    _ = a h / 4 * fsq S := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, h5]

theorem sum_bessel_le (hv : IsOrth v a) (S : ι → Matrix (Vx d) (Vx d) ℂ) :
    ∑ α : ι × ι, ∑ β : ι × ι,
        coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1))
      ≤ (∑ h, a h * fsq (S h)) / 4 := by
  have e : ∑ α : ι × ι, ∑ β : ι × ι,
        coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1))
      = ∑ h, ∑ j, ∑ i, ∑ l, coef a h l ^ 2 * fsq (S h * vecM (v l * v j * v i)) := by
    simp only [Fintype.sum_prod_type]
    exact sum_four_comm fun j l i h => coef a h l ^ 2 * fsq (S h * vecM (v l * v j * v i))
  rw [e, Finset.sum_div]
  refine Finset.sum_le_sum fun h _ => (bessel_two hv (S h) h).trans_eq ?_
  ring

theorem quad_symm {C : Mat d} (hC : Cᴴ = C) (x y : Mat d) :
    fsq (xᴴ * (C * y)) = fsq (yᴴ * (C * x)) := by
  have e : (xᴴ * (C * y))ᴴ = yᴴ * (C * x) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hC, Matrix.mul_assoc]
  rw [← e, fsq_conjTranspose]

theorem half_quad_one (hv : IsOrth v a) (C : Mat d) (S : Matrix (Vx d) (Vx d) ℂ)
    (α β : ι × ι) :
    coef a β.2 α.2 ^ 2 * fsq ((wprod v a α)ᴴ * (C * wprod v a β))
      ≤ 2 * (coef a β.2 α.2 ^ 2 * fsq (S * vecM (v α.2 * v α.1 * v β.1)))
        + 2 * fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
          - S * vecM (v α.2 * v α.1 * v β.1)) := by
  have h2 : fsq ((wprod v a α)ᴴ * (C * wprod v a β))
      ≤ fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))) := by
    rw [wprod_conj hv α, Matrix.smul_mul, fsq_ofReal_smul, fsq_vecM]
    exact mul_le_of_le_one_left (fsq_nonneg _) (coef_sq_le_one hv.pos _ _)
  have h4 := fsq_add_le (vecM (v α.2 * v α.1 * (C * wprod v a β))
    - S * vecM (v α.2 * v α.1 * v β.1)) (S * vecM (v α.2 * v α.1 * v β.1))
  rw [sub_add_cancel] at h4
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (sq_nonneg (coef a β.2 α.2))
  have h6 := mul_le_of_le_one_left (fsq_nonneg (vecM (v α.2 * v α.1 * (C * wprod v a β))
    - S * vecM (v α.2 * v α.1 * v β.1))) (coef_sq_le_one hv.pos β.2 α.2)
  linarith

theorem half_quad_le (hv : IsOrth v a) (C : Mat d) (S : ι → Matrix (Vx d) (Vx d) ℂ) {g e : ℝ}
    (hg : ∑ α : ι × ι, ∑ β : ι × ι,
      coef a β.2 α.2 ^ 2 * fsq (S β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ g)
    (he : ∑ α : ι × ι, ∑ β : ι × ι, fsq (vecM (v α.2 * v α.1 * (C * wprod v a β))
      - S β.2 * vecM (v α.2 * v α.1 * v β.1)) ≤ e) :
    ∑ α : ι × ι, ∑ β : ι × ι,
      coef a β.2 α.2 ^ 2 * fsq ((wprod v a α)ᴴ * (C * wprod v a β)) ≤ 2 * g + 2 * e := by
  have h1 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) =>
      half_quad_one hv C (S β.2) α β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

theorem sum_symm_le (ha : ∀ i, 0 < a i) (Q : ι × ι → ι × ι → ℝ) (hQ : ∀ α β, 0 ≤ Q α β)
    (hs : ∀ α β, Q α β = Q β α) {ω : ℝ}
    (h : ∑ α : ι × ι, ∑ β : ι × ι, coef a β.2 α.2 ^ 2 * Q α β ≤ ω) :
    ∑ α, ∑ β, Q α β ≤ 4 * ω := by
  have h' : ∑ α : ι × ι, ∑ β : ι × ι, coef a α.2 β.2 ^ 2 * Q α β ≤ ω := by
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by rw [hs α β]
  have h1 : ∀ α β : ι × ι,
      Q α β ≤ 2 * (coef a β.2 α.2 ^ 2 * Q α β) + 2 * (coef a α.2 β.2 ^ 2 * Q α β) := by
    intro α β
    have h4 : (coef a β.2 α.2 + coef a α.2 β.2) ^ 2 = 1 := by rw [coef_add ha, one_pow]
    have h2 : 1 ≤ 2 * coef a β.2 α.2 ^ 2 + 2 * coef a α.2 β.2 ^ 2 := by
      nlinarith [sq_nonneg (coef a β.2 α.2 - coef a α.2 β.2)]
    calc Q α β = 1 * Q α β := (one_mul _).symm
      _ ≤ (2 * coef a β.2 α.2 ^ 2 + 2 * coef a α.2 β.2 ^ 2) * Q α β :=
          mul_le_mul_of_nonneg_right h2 (hQ α β)
      _ = _ := by ring
  have h3 := Finset.sum_le_sum fun (α : ι × ι) (_ : α ∈ Finset.univ) =>
    Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) => h1 α β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

theorem sum_sq_le_of_quad {κ : Type*} [Fintype κ] {K C : Mat d} (hC : C = Kᴴ * K)
    (W : κ → Mat d) {q : ℝ} (hq : ∑ α, ∑ β, fsq ((W α)ᴴ * (C * W β)) ≤ q) :
    (∑ β, fsq (K * W β)) ^ 2 ≤ d * q := by
  obtain ⟨P, hP⟩ : ∃ P : Mat d, P = ∑ β, K * W β * (K * W β)ᴴ := ⟨_, rfl⟩
  have h1 : (trace P).re = ∑ β, fsq (K * W β) := by
    rw [hP, trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [← ip_eq_trace', ← fsq_eq_ip]
  have h0 : ∀ A : Mat d, ip A P = ∑ β, ip A (K * W β * (K * W β)ᴴ) := fun A => by
    rw [hP, ip_sum_right]
  have h2 : fsq P = ∑ α, ∑ β, fsq ((W α)ᴴ * (C * W β)) := by
    rw [fsq_eq_ip, h0]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ip_comm, h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [ip_comm, ip_self_mul, hC]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h3 := trace_sq_le P
  rw [h1, h2, Fintype.card_fin] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d))

theorem pair_eq_add (hv : IsOrth v a) (β : ι × ι) :
    v β.1 * v β.2 = wprod v a β + (wprod v a β.swap)ᴴ := by
  rw [wprod_conj hv, wprod]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← add_smul, ← Complex.ofReal_add, coef_add hv.pos, Complex.ofReal_one, one_smul]

theorem mul_wprod_swap_conj (hv : IsOrth v a) {C : Mat d} (hC : Cᴴ = C) (β : ι × ι) :
    C * (wprod v a β.swap)ᴴ = (C * wprod v a β.swap)ᴴ
      + ((coef a β.2 β.1 : ℝ) : ℂ) • (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := by
  rw [conjTranspose_mul, hC, wprod_conj hv]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

theorem fsq_mul_pair_le (hv : IsOrth v a) {C : Mat d} (hC : Cᴴ = C) (β : ι × ι) :
    fsq (C * (v β.1 * v β.2)) ≤ 2 * fsq (C * wprod v a β) + 4 * fsq (C * wprod v a β.swap)
      + 4 * fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := by
  have h2 := fsq_add_le (C * wprod v a β.swap)ᴴ
    (((coef a β.2 β.1 : ℝ) : ℂ) • (C * (v β.1 * v β.2) - v β.1 * v β.2 * C))
  rw [← mul_wprod_swap_conj hv hC β, fsq_conjTranspose, fsq_ofReal_smul] at h2
  have h3 := mul_le_of_le_one_left (fsq_nonneg (C * (v β.1 * v β.2) - v β.1 * v β.2 * C))
    (coef_sq_le_one hv.pos β.2 β.1)
  have h4 := fsq_add_le (C * wprod v a β) (C * (wprod v a β.swap)ᴴ)
  rw [← Matrix.mul_add, ← pair_eq_add hv β] at h4
  linarith

theorem fsq_le_of_halves (hv : IsOrth v a) {K C : Mat d}
    (hK' : ∀ x : Mat d, fsq (Kᴴ * x) ≤ 4 * fsq x) (hC : C = Kᴴ * K) (hCh : Cᴴ = C) {r : ℝ}
    (hr : ∑ l, ∑ j, fsq (C * (v l * v j) - v l * v j * C) ≤ r) :
    fsq C ≤ 24 * ∑ β, fsq (K * wprod v a β) + 4 * r := by
  have hCW : ∀ β, fsq (C * wprod v a β) ≤ 4 * fsq (K * wprod v a β) := fun β => by
    rw [hC, Matrix.mul_assoc]
    exact hK' _
  have h1 : ∀ β : ι × ι, fsq (C * (v β.1 * v β.2)) ≤ 8 * fsq (K * wprod v a β)
      + 16 * fsq (K * wprod v a β.swap)
      + 4 * fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) := fun β => by
    linarith [fsq_mul_pair_le hv hCh β, hCW β, hCW β.swap]
  have hsw : ∑ β : ι × ι, fsq (K * wprod v a β.swap) = ∑ β, fsq (K * wprod v a β) :=
    (Equiv.prodComm ι ι).sum_comp fun β => fsq (K * wprod v a β)
  have hr2 : ∑ β : ι × ι, fsq (C * (v β.1 * v β.2) - v β.1 * v β.2 * C) ≤ r := by
    simp only [Fintype.sum_prod_type]
    exact hr
  have h2 := Finset.sum_le_sum fun (β : ι × ι) (_ : β ∈ Finset.univ) => h1 β
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  rw [sum_fsq_mul_pair hv, hsw] at h2
  linarith

theorem recover {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {K : Mat d}
    (hK : ∀ x : Mat d, fsq (K * x) ≤ 4 * fsq x) (hK' : ∀ x : Mat d, fsq (Kᴴ * x) ≤ 4 * fsq x)
    {T : ι → Matrix (Vx d) (Vx d) ℂ} {s t r : ℝ}
    (hs : ∑ h, a h * fsq (Lm (Kᴴ * K) * T h) ≤ s)
    (ht : ∑ l, ∑ j, ∑ h,
      fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v) ≤ 4 * t)
    (hr : ∑ l, ∑ j, fsq (Kᴴ * K * (v l * v j) - v l * v j * (Kᴴ * K)) ≤ r) :
    fsq K ^ 2 ≤ d * (48 * √(d * (s / 2 + 256 * t + 4 * r)) + 4 * r) := by
  obtain ⟨C, hC⟩ : ∃ C : Mat d, C = Kᴴ * K := ⟨_, rfl⟩
  rw [← hC] at hs hr
  have hCh : Cᴴ = C := by rw [hC, conjTranspose_mul, conjTranspose_conjTranspose]
  have h16 : ∀ M : Matrix (Vx d) Unit ℂ, fsq (Lm C * M) ≤ 16 * fsq M := fun M => by
    rw [hC, Lm_mul, Matrix.mul_assoc]
    linarith [fsq_Lm_mul_le hK' (Lm K * M), fsq_Lm_mul_le hK M]
  have hE := sum_compare_le hv h16 T ht hr
  have hG := (sum_bessel_le hv fun h => Lm C * T h).trans
    (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 4))
  have hQ := sum_symm_le hv.pos (fun α β => fsq ((wprod v a α)ᴴ * (C * wprod v a β)))
    (fun _ _ => fsq_nonneg _) (fun α β => quad_symm hCh (wprod v a α) (wprod v a β))
    (half_quad_le hv C (fun h => Lm C * T h) hG hE)
  have hX := sum_sq_le_of_quad hC (wprod v a) hQ
  have hCle := fsq_le_of_halves hv hK' hC hCh hr
  have hXle : ∑ β, fsq (K * wprod v a β) ≤ 2 * √(d * (s / 2 + 256 * t + 4 * r)) := by
    have e : (d : ℝ) * (4 * (2 * (s / 4) + 2 * (128 * t + 2 * r)))
        = 2 ^ 2 * (d * (s / 2 + 256 * t + 4 * r)) := by ring
    rw [e] at hX
    refine (Real.le_sqrt_of_sq_le hX).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hKC : fsq K = (trace C).re := by rw [fsq_eq_ip, ip, hC]
  have h1 := trace_sq_le C
  rw [← hKC, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  linarith
end
end GroupApproximation.TwoTapes
end

/- ## Lamps.NoLamps -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix Filter
open scoped ComplexOrder
noncomputable section
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem fsq_unit (U : UMat d) : fsq (U : Mat d) = d := by
  rw [← Matrix.mul_one (U : Mat d), fsq_unitary_mul, fsq_one]

theorem fsq_comm_eq (H B : UMat d) :
    fsq (comm H B) = 4 * d - fsq ((H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d)) := by
  have h1 : fsq ((H : Mat d) * (B : Mat d)) = d := by rw [fsq_unitary_mul, fsq_unit]
  have h2 : fsq ((B : Mat d) * (H : Mat d)) = d := by rw [fsq_unitary_mul, fsq_unit]
  rw [comm, fsq_sub, fsq_add, h1, h2]
  ring

theorem anti_bound {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (H B : UMat d) {e : ℝ}
    (hN : fsq ((H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d)) ≤ e) :
    ∑ l, ∑ j, fsq ((comm H B)ᴴ * comm H B * (v l * v j) - v l * v j * ((comm H B)ᴴ * comm H B))
      ≤ 1024 * e := by
  obtain ⟨N, hNe⟩ : ∃ N : Mat d, N = (H : Mat d) * (B : Mat d) + (B : Mat d) * (H : Mat d) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : UMat d, W = H * B := ⟨_, rfl⟩
  have hW' : (W : Mat d) = (H : Mat d) * (B : Mat d) := by rw [hW]; rfl
  rw [← hNe] at hN
  have he : 0 ≤ e := (fsq_nonneg N).trans hN
  have hK : comm H B = (W : Mat d) + (W : Mat d) - N := by rw [comm, hNe, hW']; abel
  obtain ⟨X, hX⟩ : ∃ X : Mat d, X = Nᴴ * (W : Mat d) + Nᴴ * (W : Mat d) + (comm H B)ᴴ * N := ⟨_, rfl⟩
  have hKK : (comm H B)ᴴ * comm H B = 1 + 1 + 1 + 1 - X := by
    have h1 : (comm H B)ᴴ * (W : Mat d) = 1 + 1 - Nᴴ * (W : Mat d) := by
      rw [hK, conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.add_mul, coe_conjTranspose_mul]
    have h2 : (comm H B)ᴴ * comm H B
        = (comm H B)ᴴ * (W : Mat d) + (comm H B)ᴴ * (W : Mat d) - (comm H B)ᴴ * N := by
      rw [← Matrix.mul_add, ← Matrix.mul_sub, ← hK]
    rw [h2, h1, hX]; abel
  have hXs : fsq X ≤ 18 * e := by
    have h1 : fsq (Nᴴ * (W : Mat d)) = fsq N := by rw [fsq_mul_unitary, fsq_conjTranspose]
    have h2 := fsq_comm_conj_mul_le H B N
    have h3 := fsq_add_three (Nᴴ * (W : Mat d)) (Nᴴ * (W : Mat d)) ((comm H B)ᴴ * N)
    rw [← hX, h1] at h3
    linarith
  have h1 : ∑ i, fsq ((comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B))
      ≤ 2 * ∑ i, fsq (v i * X) + 2 * ∑ i, fsq (X * v i) :=
    sum_le_comb 2 2 fun i => by
      have e1 : (comm H B)ᴴ * comm H B * v i - v i * ((comm H B)ᴴ * comm H B) = v i * X - X * v i := by
        rw [hKK]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [e1]
      exact fsq_sub_le _ _
  rw [sum_fsq_mul_list hv.left, sum_fsq_list_mul hv.right] at h1
  have h2 := sum_fsq_comm_mul hv (e := 256 * e) (h1.trans (by linarith))
  linarith

theorem lamp_bound {m : ℕ} {ε : ℝ} (hd : 0 < d) (hε : ε ≤ 1) (hm : 2 ≤ m) (R : LampRooms d m ε) :
    1 ≤ 48 * √(1472 * (6 * √(2 / m) + 2 * ε) + 4120 * ε ^ 2) + 4096 * ε ^ 2 := by
  classical
  obtain ⟨s, ι, _, v, a, hv, hH, hsc⟩ := hide R hm
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 6 * √(2 / m) + 2 * ε := ⟨_, rfl⟩
  rw [← hδ] at hsc ⊢
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : fsq ((R.H s : Mat d) * (R.B s : Mat d) + (R.B s : Mat d) * (R.H s : Mat d)) ≤ ε ^ 2 * d := by
    rw [fsq_eq_msq, ← mnorm_sq, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (R.anti s) 2) hd'.le
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (R.anti s)
  have hsep : 1 ≤ msq (comm (R.H s) (R.B s)) := by
    have h1 := fsq_comm_eq (R.H s) (R.B s)
    rw [fsq_eq_msq] at h1
    have h2 : ε ^ 2 * d ≤ 1 * d := mul_le_mul_of_nonneg_right (pow_le_one₀ hε0 hε) hd'.le
    have h3 : (d : ℝ) * 1 ≤ d * msq (comm (R.H s) (R.B s)) := by rw [h1]; linarith
    exact le_of_mul_le_mul_left h3 hd'
  obtain ⟨T, hT⟩ := exists_nearFit hv (R.B s) hsc
  have h1 := penalty hv (R.H s) (R.B s) hT hH
  have h2 := anti_bound hv (R.H s) (R.B s) hN
  have h3 := recover hv (K := comm (R.H s) (R.B s)) (fun x => fsq_comm_mul_le (R.H s) (R.B s) x)
    (fun x => fsq_comm_conj_mul_le (R.H s) (R.B s) x) h1 hT.data h2
  have e1 : (d : ℝ) * ((2432 * (d * δ) + 48 * (ε ^ 2 * d)) / 2 + 256 * (d * δ)
      + 4 * (1024 * (ε ^ 2 * d))) = d ^ 2 * (1472 * δ + 4120 * ε ^ 2) := by ring
  rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd'.le, fsq_eq_msq] at h3
  have h4 : (d : ℝ) ^ 2 * msq (comm (R.H s) (R.B s)) ^ 2
      ≤ d ^ 2 * (48 * √(1472 * δ + 4120 * ε ^ 2) + 4096 * ε ^ 2) := by
    calc (d : ℝ) ^ 2 * msq (comm (R.H s) (R.B s)) ^ 2
        = (d * msq (comm (R.H s) (R.B s))) ^ 2 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  exact (one_le_pow₀ hsep).trans h5

theorem no_lamps : ∃ m : ℕ, 2 ≤ m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d → LampRooms d m ε → False := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 20480) ^ 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; norm_num
  have hθ2 : √θ = 1 / 20480 := by rw [hθ, Real.sqrt_sq (by norm_num)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / θ ^ 2)
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ 2 / θ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ (n := 2) hθ0.le hθ1]
    have h2 : (2 : ℝ) < m := h1.trans_lt hm
    have h3 : 2 < m := by exact_mod_cast h2
    exact h3.le
  refine ⟨m, hm2, θ, hθ0, fun d hd R => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : √(2 / m) ≤ θ := by
    rw [Real.sqrt_le_left hθ0.le, div_le_iff₀ hm0]
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith
  have h2 := lamp_bound hd hθ1 hm2 R
  have h3 : θ ^ 2 ≤ θ := by nlinarith
  have h4 : 1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2 ≤ 128 ^ 2 * θ := by nlinarith
  have h5 : √(1472 * (6 * √(2 / m) + 2 * θ) + 4120 * θ ^ 2) ≤ 128 * √θ := by
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h6 : θ ≤ √θ := by
    rw [Real.le_sqrt' hθ0]
    exact h3
  rw [hθ2] at h5 h6
  linarith

theorem no_minus_model {P G : Type} [Group P] [Group G] (D : LampData P G) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 → ε < mnorm ((M.2 D.c : Mat M.1) + 1) := by
  classical
  obtain ⟨m, hm, ε, hε, h⟩ := no_lamps
  haveI := D.gens_fin.fintype
  let s : Option D.gens → P := fun o => o.elim 1 Subtype.val
  have hs : ∀ x, s x * s x = 1 := by
    rintro (_ | x)
    · exact one_mul 1
    · exact D.gens_sq x x.2
  have hgen : Subgroup.closure (Set.range s) = ⊤ := by
    rw [eq_top_iff, ← D.gens_top]
    exact Subgroup.closure_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [exists_lampRooms D s hs hgen hm hε] with M hM hd
  by_contra hc
  obtain ⟨R⟩ := hM hd (not_lt.1 hc)
  exact h M.1 (Nat.pos_of_ne_zero hd) R
end
end GroupApproximation.TwoTapes.Lamps
end

/- ## Lamps.Main -/
section
namespace GroupApproximation.TwoTapes.Lamps
open Matrix Filter
open scoped ComplexOrder
noncomputable section

theorem mnorm_le_of_fsq {k : ℕ} (hk : 0 < k) {x : Mat k} {t : ℝ} (ht : 0 ≤ t) (h : fsq x ≤ t ^ 2 * k) :
    mnorm x ≤ t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  rw [msq_eq_fsq, div_le_iff₀ hk']
  exact h
variable {G : Type} [Group G] {c : G}

structure AwayFromMinusOne (c : G) : Prop where
  sq : c * c = 1
  comm : ∀ g, c * g = g * c
  away : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ M in late G, M.1 ≠ 0 → ε < mnorm ((M.2 c : Mat M.1) + 1)

theorem LampData.away {P : Type} [Group P] (D : LampData P G) : AwayFromMinusOne D.c :=
  ⟨D.c_sq, fun g => (D.c_comm g).eq, no_minus_model D⟩

theorem no_cut (A : AwayFromMinusOne c) : ∃ (F : Finset G) (r : ℝ), 0 < r ∧ 1 ∈ F ∧ c ∈ F ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ) {k : ℕ} {J : Matrix n (Fin k) ℂ},
      Cut φ c J → (∀ a ∈ F, ∀ b ∈ F, Small k r (err φ a b)) → k = 0 := by
  classical
  obtain ⟨ε, hε, hev⟩ := A.away
  obtain ⟨F₀, δ, hδ, h⟩ := eventually_late.1 hev
  have hF₀ : ∀ g ∈ F₀, g ∈ insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)) := fun g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg))
  refine ⟨insert 1 (insert c (F₀ ∪ Finset.image₂ (· * ·) F₀ F₀)), min (δ ^ 2 / 340) (ε ^ 2 / 50),
    lt_min (by positivity) (by positivity), Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
  intro n _ _ φ k J C hF
  by_contra hk
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  obtain ⟨ψ, hψ⟩ := C.exists_model A.sq A.comm
    (lt_min (by positivity) (by positivity) : 0 < min (δ ^ 2 / 340) (ε ^ 2 / 50)) hk0
  obtain ⟨h1, h2⟩ := hψ _ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hF
  have r1 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ δ ^ 2 / 340 * k :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hk'.le
  have r2 : min (δ ^ 2 / 340) (ε ^ 2 / 50) * k ≤ ε ^ 2 / 50 * k :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hk'.le
  have h3 : AlmostHom F₀ δ ψ := fun g hg g' hg' => by
    refine mnorm_le_of_fsq hk0 hδ.le ?_
    have h4 := h1 g (hF₀ g hg) g' (hF₀ g' hg') (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hg hg'))))
    rw [err] at h4
    linarith
  have h4 := h ⟨k, ψ⟩ h3 hk
  exact absurd (mnorm_le_of_fsq hk0 hε.le (by linarith)) (not_le.2 h4)

theorem fsq_iso {n : Type} [Fintype n] [DecidableEq n] {k : ℕ} {J : Matrix n (Fin k) ℂ} (hJ : Jᴴ * J = 1) :
    fsq J = k := by
  rw [← Matrix.mul_one J, fsq_iso_mul hJ, fsq_one]

theorem center_hs (A : AwayFromMinusOne c) {ε : ℝ} (hε : 0 < ε) : ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, fsq (err φ a b) ≤ δ * Fintype.card n) →
        fsq ((φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)) ≤ ε * Fintype.card n := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := no_cut A
  refine ⟨F, min (r * (ε / 32)) (ε / 36), lt_min (by positivity) (by positivity), ?_⟩
  intro n _ _ φ hφ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card n := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [← hN] at hφ ⊢
  obtain ⟨k, J, C⟩ := exists_cut φ c
  have hk : (k : ℝ) ≤ ε / 32 * N := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : k = 0 := h φ C fun a ha b hb => small_of_fsq <| by
      calc fsq (err φ a b) ≤ min (r * (ε / 32)) (ε / 36) * N := hφ a ha b hb
        _ ≤ r * (ε / 32) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN0
        _ = r * (ε / 32 * N) := by ring
        _ ≤ r * k := mul_le_mul_of_nonneg_left hlt.le hr.le
    rw [h1, Nat.cast_zero] at hlt
    exact absurd hlt (not_lt.2 (by positivity))
  have e1 : fsq (err φ 1 1) ≤ ε / 36 * N :=
    (hφ 1 h1F 1 h1F).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have e2 : fsq (err φ c c) ≤ ε / 36 * N :=
    (hφ _ hcF _ hcF).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0)
  have h1 := (C.near (1 : Matrix n n ℂ)).trans (fsq_sq_sub_mul φ A.sq 1)
  have h2 := fsq_one_sub_mul φ (1 : Matrix n n ℂ)
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at h1
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  have h3 : fsq (J * Jᴴ) = k := by
    rw [fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso), fsq_iso C.iso]
  have h4 := fsq_add_le (1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) (J * Jᴴ + J * Jᴴ)
  rw [fsq_double, h3] at h4
  have h5 : (φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)
      = -((1 - J * Jᴴ - J * Jᴴ - (φ c : Matrix n n ℂ)) + (J * Jᴴ + J * Jᴴ)) - ((φ 1 : Matrix n n ℂ) - 1) := by
    abel
  rw [h5]
  refine (fsq_sub_le _ _).trans ?_
  rw [fsq_neg]
  linarith
end
end GroupApproximation.TwoTapes.Lamps
end


/- ## Green 100 (ii)

把有限测试集扩充到包含所需的二元乘积。若归一化距离至少为 1/4，
其平方至少为 1/16，而中心对合的平方距离至多为 1/32。
-/
open GroupApproximation.TwoTapes GroupApproximation.TwoTapes.Lamps

private theorem greenDistSq {n : ℕ} (u v : UMat n) :
    Green100.hsDist u v ^ 2 = fsq ((u : Mat n) - (v : Mat n)) / n := by
  change (Real.sqrt (fsq ((u : Mat n) - (v : Mat n)) / n)) ^ 2 = _
  exact Real.sq_sqrt (div_nonneg (fsq_nonneg _) (Nat.cast_nonneg _))

private theorem greenObstruction {G : Type} [Group G] {c : G} (hc : c ≠ 1)
    (F : Finset G) {δ : ℝ} (hδ : 0 < δ)
    (bound : ∀ {n : Type} [Fintype n] [DecidableEq n] (φ : G → Matrix.unitaryGroup n ℂ),
      (∀ a ∈ F, ∀ b ∈ F, fsq (err φ a b) ≤ δ * Fintype.card n) →
        fsq ((φ c : Matrix n n ℂ) - (φ 1 : Matrix n n ℂ)) ≤ 1 / 32 * Fintype.card n) :
    ¬ Green100.IsHyperlinear G := by
  classical
  intro models
  let K := insert c (insert 1 (F ∪ Finset.image₂ (· * ·) F F))
  have sub : F ⊆ K := fun _ ha => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
  obtain ⟨n, θ, mult, _, sep⟩ := models K (Real.sqrt δ) (Real.sqrt_pos.2 hδ)
  have lower := sep c (Finset.mem_insert_self _ _) 1
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hc
  have hn : (0 : ℝ) < n := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro hz
    subst n
    norm_num [Green100.hsDist] at lower
  have upper := bound θ fun a ha b hb => by
    have hab : a * b ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem ha hb)))
    have h := pow_le_pow_left₀ (show 0 ≤ Green100.hsDist (θ a * θ b) (θ (a * b)) from
      Real.sqrt_nonneg _) (mult a (sub ha) b (sub hb) hab).le 2
    rw [greenDistSq, Real.sq_sqrt hδ.le] at h
    rw [Fintype.card_fin, err, fsq_sub_comm]
    exact (div_le_iff₀ hn).mp h
  rw [Fintype.card_fin] at upper
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) lower 2
  rw [greenDistSq] at h
  exact absurd (h.trans ((div_le_iff₀ hn).mpr upper)) (by norm_num)


theorem OMA.solution : type_of% @Green100.green_100.parts.ii := by
  intro allGroups
  obtain ⟨P, G, _, _, D, _, hc⟩ := exists_lampData
  obtain ⟨F, δ, hδ, bound⟩ := center_hs D.away (ε := 1 / 32) (by norm_num)
  exact greenObstruction hc F hδ bound (allGroups G)
