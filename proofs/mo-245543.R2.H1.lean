import OMAReductions.R_mo_245543_R2

/-!
# Finite Grassmann realization with curvature of type `(1, 1)`

Proves `OMA.R_mo_245543_R2.H1`: every holomorphic vector bundle of rank `r ≥ 2` on a compact
connected complex manifold `X` of dimension `n ≥ 3` admits a smooth Hermitian projection
`P : X → Mat d` realizing the bundle whose projected connection curvature `curvature A P` is of
type `(1, 1)`, i.e. `curvature A P x (I • a) b + curvature A P x a (I • b) = 0`.

The proof follows Narasimhan–Ramanan's universal connection construction applied to the Chern
connection of a smooth Hermitian metric `h` built from a partition of unity:
1. Smooth Cholesky factorization `h_k = B_kᴴ * B_k` on each chart `k` reduces the Chern connection
   to a smooth skew-Hermitian 1-form `Ξ_k = (B_kᴴ)⁻¹ (∂ h_k - B_kᴴ d B_k) B_k⁻¹`.
2. Each skew-Hermitian 1-form is expanded into rank-1 Hermitian projections `Q_s` along real
   coordinates `coord_l`, and realized locally by `√((1 ± t)/2) • (1 + (e^{±i C x_l} - 1) Q_s)`.
3. Patching via `φ_k` (`∑ φ_k² = 1`) yields a global smooth frame `L` satisfying `Lᴴ L = h` and
   `Lᴴ dL = ∂ h`, whose Grassmannian curvature `P (dP ∧ dP) P` is of type `(1, 1)` by symmetry of
   second derivatives.
-/

namespace OMA.Proof_mo_245543_R2_H1

open OMA.S_mo_245543 OMA.R_mo_245543_R2
open Filter Topology Set Metric Matrix
open scoped BigOperators ContDiff

noncomputable section

private lemma two_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) :=
  LinePositive.two_le

private lemma one_add_one_le_infty : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
  norm_cast

/-! ## Section 1: Matrix derivatives, `∂` operator, and `(1, 1)` curvature criterion -/

/-- Entrywise real Fréchet derivative of a matrix-valued map on `E n`. -/
def matDeriv {n p q : ℕ} (M : E n → Matrix (Fin p) (Fin q) ℂ) (z u : E n) :
    Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun i j => fderiv ℝ (fun w => M w i j) z u

/-- Entrywise `(1, 0)`-derivative `∂ M = (1/2) (dM - i dM(i • ·))`. -/
def delMat {n r : ℕ} (H : E n → Mat r) (z u : E n) : Mat r :=
  (1 / 2 : ℂ) • (matDeriv H z u - Complex.I • matDeriv H z (Complex.I • u))

lemma matDeriv_apply {n p q : ℕ} (M : E n → Matrix (Fin p) (Fin q) ℂ) (z u : E n)
    (i : Fin p) (j : Fin q) :
    matDeriv M z u i j = fderiv ℝ (fun w => M w i j) z u := rfl

lemma matDeriv_congr {n p q : ℕ} {M₁ M₂ : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (h : M₁ =ᶠ[𝓝 z] M₂) (u : E n) :
    matDeriv M₁ z u = matDeriv M₂ z u := by
  ext i j
  simp only [matDeriv_apply]
  have heq : (fun w => M₁ w i j) =ᶠ[𝓝 z] (fun w => M₂ w i j) :=
    h.mono fun w hw => congrFun (congrFun hw i) j
  rw [heq.fderiv_eq]

lemma matDeriv_const {n p q : ℕ} (C : Matrix (Fin p) (Fin q) ℂ) (z u : E n) :
    matDeriv (fun _ => C) z u = 0 := by
  ext i j
  simp [matDeriv_apply]

lemma matDeriv_add {n p q : ℕ} {M₁ M₂ : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun w => M₁ w i j) z)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun w => M₂ w i j) z) (u : E n) :
    matDeriv (fun w => M₁ w + M₂ w) z u = matDeriv M₁ z u + matDeriv M₂ z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.add_apply]
  rw [fderiv_fun_add (h₁ i j) (h₂ i j)]
  rfl

lemma matDeriv_sub {n p q : ℕ} {M₁ M₂ : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun w => M₁ w i j) z)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun w => M₂ w i j) z) (u : E n) :
    matDeriv (fun w => M₁ w - M₂ w) z u = matDeriv M₁ z u - matDeriv M₂ z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h₁ i j) (h₂ i j)]
  rfl

lemma matDeriv_sum {ι : Type*} [DecidableEq ι] {n p q : ℕ} (s : Finset ι)
    (M : ι → E n → Matrix (Fin p) (Fin q) ℂ) {z : E n}
    (hM : ∀ k ∈ s, ∀ i j, DifferentiableAt ℝ (fun w => M k w i j) z) (u : E n) :
    matDeriv (fun w => ∑ k ∈ s, M k w) z u = ∑ k ∈ s, matDeriv (M k) z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.sum_apply]
  rw [fderiv_fun_sum (fun k hk => hM k hk i j)]
  simp

lemma matDeriv_smul_complex {n p q : ℕ} {f : E n → ℂ} {M : E n → Matrix (Fin p) (Fin q) ℂ}
    {z : E n} (hf : DifferentiableAt ℝ f z)
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    matDeriv (fun w => f w • M w) z u =
      (fderiv ℝ f z u) • M z + f z • matDeriv M z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hf (hM i j)]
  simp [mul_comm, add_comm]

lemma matDeriv_const_smul {n p q : ℕ} (c : ℂ) {M : E n → Matrix (Fin p) (Fin q) ℂ}
    {z : E n} (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    matDeriv (fun w => c • M w) z u = c • matDeriv M z u := by
  have := matDeriv_smul_complex (f := fun _ => c) (differentiableAt_const c) hM u
  simpa using this

lemma matDeriv_smul_real {n p q : ℕ} {f : E n → ℝ} {M : E n → Matrix (Fin p) (Fin q) ℂ}
    {z : E n} (hf : DifferentiableAt ℝ f z)
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    matDeriv (fun w => (f w : ℂ) • M w) z u =
      ((fderiv ℝ f z u : ℝ) : ℂ) • M z + (f z : ℂ) • matDeriv M z u := by
  have hfc : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  have hfd : fderiv ℝ (fun w => (f w : ℂ)) z u = (fderiv ℝ f z u : ℂ) := by
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ f) z u = _
    rw [hcomp]
    rfl
  rw [matDeriv_smul_complex hfc hM u, hfd]

lemma matDeriv_mul {n p q k : ℕ} {A : E n → Matrix (Fin p) (Fin q) ℂ}
    {B : E n → Matrix (Fin q) (Fin k) ℂ} {z : E n}
    (hA : ∀ i a, DifferentiableAt ℝ (fun w => A w i a) z)
    (hB : ∀ a j, DifferentiableAt ℝ (fun w => B w a j) z) (u : E n) :
    matDeriv (fun w => A w * B w) z u = matDeriv A z u * B z + A z * matDeriv B z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.add_apply, Matrix.mul_apply]
  have hterm : ∀ a ∈ (Finset.univ : Finset (Fin q)),
      DifferentiableAt ℝ (fun w => A w i a * B w a j) z :=
    fun a _ => (hA i a).mul (hB a j)
  rw [fderiv_fun_sum hterm, _root_.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_mul (hA i a) (hB a j)]
  simp [mul_comm, add_comm]

lemma matDeriv_conjTranspose {n p q : ℕ} {M : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z) (u : E n) :
    matDeriv (fun w => (M w)ᴴ) z u = (matDeriv M z u)ᴴ := by
  ext i j
  simp only [matDeriv_apply, Matrix.conjTranspose_apply]
  have hcomp := (Complex.conjCLE.hasFDerivAt.comp z (hM j i).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.conjCLE ∘ fun w => M w j i) z u = _
  rw [hcomp]
  rfl

lemma matDeriv_comp {n p q : ℕ} {T : E n → E n} {M : E n → Matrix (Fin p) (Fin q) ℂ}
    {z : E n} (hT : DifferentiableAt ℝ T z)
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) (T z)) (u : E n) :
    matDeriv (fun w => M (T w)) z u = matDeriv M (T z) (fderiv ℝ T z u) := by
  ext i j
  simp only [matDeriv_apply]
  have hcomp := ((hM i j).hasFDerivAt.comp z hT.hasFDerivAt).fderiv
  change fderiv ℝ ((fun w => M w i j) ∘ T) z u = _
  rw [hcomp]
  rfl

lemma matDeriv_holo {n p q : ℕ} {M : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z) (u : E n) :
    matDeriv M z (Complex.I • u) = Complex.I • matDeriv M z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  have hf := (hM i j).hasFDerivAt
  have hr : fderiv ℝ (fun w => M w i j) z = (fderiv ℂ (fun w => M w i j) z).restrictScalars ℝ :=
    (hf.restrictScalars ℝ).fderiv
  rw [hr]
  exact (fderiv ℂ (fun w => M w i j) z).map_smul Complex.I u

lemma matDeriv_symm {n p q : ℕ} {M : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (hM : ∀ i j, ContDiffAt ℝ ∞ (fun w => M w i j) z) (u v : E n) :
    matDeriv (fun w => matDeriv M w v) z u = matDeriv (fun w => matDeriv M w u) z v := by
  ext i j
  simp only [matDeriv_apply]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun w => M w i j)) z :=
    ((hM i j).fderiv_right (m := 1) one_add_one_le_infty).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun w => fderiv ℝ (fun w' => M w' i j) w v) z u =
      fderiv ℝ (fderiv ℝ (fun w' => M w' i j)) z u v := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp
  have h2 : fderiv ℝ (fun w => fderiv ℝ (fun w' => M w' i j) w u) z v =
      fderiv ℝ (fderiv ℝ (fun w' => M w' i j)) z v u := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const u)]
    simp
  rw [h1, h2]
  exact ((hM i j).isSymmSndFDerivAt two_le_infty).eq u v

lemma matDeriv_I_neg {n p q : ℕ} (M : E n → Matrix (Fin p) (Fin q) ℂ) (z u : E n) :
    matDeriv M z (Complex.I • (Complex.I • u)) = -matDeriv M z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.neg_apply]
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

lemma matDeriv_map_neg {n p q : ℕ} (M : E n → Matrix (Fin p) (Fin q) ℂ) (z u : E n) :
    matDeriv M z (-u) = -matDeriv M z u := by
  ext i j
  simp only [matDeriv_apply, Matrix.neg_apply, map_neg]

lemma matDeriv_smooth_entry {n p q : ℕ} {M : E n → Matrix (Fin p) (Fin q) ℂ} {z : E n}
    (hM : ∀ i j, ContDiffAt ℝ ∞ (fun w => M w i j) z) (v : E n) (i : Fin p) (j : Fin q) :
    ContDiffAt ℝ ∞ (fun w => matDeriv M w v i j) z := by
  simp only [matDeriv_apply]
  exact ((hM i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma delMat_I_smul {n r : ℕ} (H : E n → Mat r) (z u : E n) :
    delMat H z (Complex.I • u) = Complex.I • delMat H z u := by
  unfold delMat
  rw [matDeriv_I_neg]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma delMat_add_conjTranspose {n r : ℕ} {H : E n → Mat r} {z : E n}
    (hH : ∀ᶠ w in 𝓝 z, (H w).IsHermitian)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun w => H w i j) z) (u : E n) :
    delMat H z u + (delMat H z u)ᴴ = matDeriv H z u := by
  have hDh : ∀ w, (matDeriv H z w)ᴴ = matDeriv H z w := by
    intro w
    rw [← matDeriv_conjTranspose hdiff w]
    exact matDeriv_congr (hH.mono fun y hy => hy.eq) w
  unfold delMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hDh, hDh]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hstar1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hstarI : star Complex.I = -Complex.I := by simp
  rw [hstar1, hstarI]
  ring

lemma delMat_comp_holo {n r : ℕ} {T : E n → E n} {H : E n → Mat r} {z : E n}
    (hT : DifferentiableAt ℂ T z)
    (hH : ∀ i j, DifferentiableAt ℝ (fun w => H w i j) (T z)) (u : E n) :
    delMat (fun w => H (T w)) z u = delMat H (T z) (fderiv ℝ T z u) := by
  have hTr : DifferentiableAt ℝ T z := hT.restrictScalars ℝ
  have hTI : fderiv ℝ T z (Complex.I • u) = Complex.I • fderiv ℝ T z u := by
    have hr : fderiv ℝ T z = (fderiv ℂ T z).restrictScalars ℝ := (hT.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hr]
    exact (fderiv ℂ T z).map_smul Complex.I u
  unfold delMat
  rw [matDeriv_comp hTr hH u, matDeriv_comp hTr hH (Complex.I • u), hTI]

lemma delMat_conj_holo {n r : ℕ} {M N : E n → Mat r} {z : E n}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z)
    (hN : ∀ i j, DifferentiableAt ℝ (fun w => N w i j) z) (u : E n) :
    delMat (fun w => (M w)ᴴ * N w * M w) z u =
      (M z)ᴴ * delMat N z u * M z + (M z)ᴴ * N z * matDeriv M z u := by
  have hMr : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) z :=
    fun i j => (hM i j).restrictScalars ℝ
  have hMh : ∀ i j, DifferentiableAt ℝ (fun w => (M w)ᴴ i j) z :=
    fun i j => Complex.conjCLE.differentiableAt.comp z (hMr j i)
  have hMN : ∀ i j, DifferentiableAt ℝ (fun w => ((M w)ᴴ * N w) i j) z := by
    intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun a _ => (hMh i a).mul (hN a j)
  have hderiv : ∀ w, matDeriv (fun y => (M y)ᴴ * N y * M y) z w =
      (matDeriv M z w)ᴴ * N z * M z + (M z)ᴴ * matDeriv N z w * M z +
      (M z)ᴴ * N z * matDeriv M z w := by
    intro w
    rw [matDeriv_mul hMN hMr w, matDeriv_mul hMh hN w, matDeriv_conjTranspose hMr w]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  have hMI : matDeriv M z (Complex.I • u) = Complex.I • matDeriv M z u := matDeriv_holo hM u
  have hMhI : (matDeriv M z (Complex.I • u))ᴴ = (-Complex.I) • (matDeriv M z u)ᴴ := by
    rw [hMI, Matrix.conjTranspose_smul]
    simp
  unfold delMat
  rw [hderiv u, hderiv (Complex.I • u), hMhI, hMI]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
    smul_add, smul_sub, smul_smul]
  have h1 : Complex.I * -Complex.I = 1 := by simp
  have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [h1, h2]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Core `(1, 1)`-curvature criterion: if `P` is locally the orthogonal projection onto a smooth
full-rank frame `L` whose induced connection satisfies `Lᴴ dL = ∂(Lᴴ L)` near `A x x`, then
`curvature A P x` has type `(1, 1)`. -/
lemma curvature_type11_of_chern {n r d : ℕ} {X : Type} [TopologicalSpace X]
    {A : Atlas n X} {P : X → Mat d} {x : X}
    {L : E n → Matrix (Fin d) (Fin r) ℂ}
    (hx : x ∈ (A x).source)
    (hL_smooth : ∀ i j, ContDiffAt ℝ ∞ (fun z => L z i j) (A x x))
    (hL_inj : Function.Injective (L (A x x)).mulVec)
    (hP_eq : (fun z => P ((A x).symm z)) =ᶠ[𝓝 (A x x)]
      fun z => L z * ((L z)ᴴ * L z)⁻¹ * (L z)ᴴ)
    (hChern : ∀ᶠ z in 𝓝 (A x x), ∀ u,
      (L z)ᴴ * matDeriv L z u = delMat (fun w => (L w)ᴴ * L w) z u)
    (a b : E n) :
    curvature A P x (Complex.I • a) b + curvature A P x a (Complex.I • b) = 0 := by
  let z₀ := A x x
  let H : E n → Mat r := fun z => (L z)ᴴ * L z
  let Q : E n → Mat d := fun z => L z * (H z)⁻¹ * (L z)ᴴ
  have hL_diff : ∀ i j, DifferentiableAt ℝ (fun z => L z i j) z₀ :=
    fun i j => (hL_smooth i j).differentiableAt (by simp)
  have hLh_smooth : ∀ i j, ContDiffAt ℝ ∞ (fun z => (L z)ᴴ i j) z₀ :=
    fun i j => Complex.conjCLE.contDiff.contDiffAt.comp z₀ (hL_smooth j i)
  have hH_smooth : ∀ i j, ContDiffAt ℝ ∞ (fun z => H z i j) z₀ := by
    intro i j
    simp only [H, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hLh_smooth i k).mul (hL_smooth k j)
  have hdet_unit : IsUnit (H z₀).det := BundleProjection.gram (L z₀) hL_inj
  have hdet_sm : ContDiffAt ℝ ∞ (fun z => (H z).det) z₀ := by
    simp only [Matrix.det_apply]
    refine ContDiffAt.sum fun σ _ => ContDiffAt.const_smul _ ?_
    exact contDiffAt_prod fun k _ => hH_smooth (σ k) k
  have hdet_ev : ∀ᶠ z in 𝓝 z₀, IsUnit (H z).det :=
    (hdet_sm.continuousAt.eventually (isOpen_ne.mem_nhds hdet_unit.ne_zero)).mono fun z hz =>
      isUnit_iff_ne_zero.mpr hz
  have hQ_smooth : ∀ i j, ContDiffAt ℝ ∞ (fun z => Q z i j) z₀ := by
    have hinv_smooth : ∀ i j, ContDiffAt ℝ ∞ (fun z => (H z)⁻¹ i j) z₀ := by
      intro i j
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
        Matrix.adjugate_apply]
      have hadj_sm : ContDiffAt ℝ ∞ (fun z => ((H z).updateRow j (Pi.single i 1)).det) z₀ := by
        simp only [Matrix.det_apply]
        refine ContDiffAt.sum fun σ _ => ContDiffAt.const_smul _ (contDiffAt_prod fun k _ => ?_)
        by_cases hkj : σ k = j
        · simp only [hkj, Matrix.updateRow_self]; exact contDiffAt_const
        · simp only [Matrix.updateRow_ne hkj]; exact hH_smooth (σ k) k
      exact (hdet_sm.inv hdet_unit.ne_zero).mul hadj_sm
    have hLinv : ∀ i j, ContDiffAt ℝ ∞ (fun z => (L z * (H z)⁻¹) i j) z₀ := by
      intro i j
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun k _ => (hL_smooth i k).mul (hinv_smooth k j)
    intro i j
    simp only [Q, Matrix.mul_apply]
    exact ContDiffAt.sum fun k _ => (hLinv i k).mul (hLh_smooth k j)
  have hQ_diff : ∀ i j, DifferentiableAt ℝ (fun z => Q z i j) z₀ :=
    fun i j => (hQ_smooth i j).differentiableAt (by simp)
  have hQL : (fun z => Q z * L z) =ᶠ[𝓝 z₀] L := by
    refine hdet_ev.mono fun z hz => ?_
    simp only [Q, H, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hz, Matrix.mul_one]
  let D : E n → Mat d := fun u => matDeriv Q z₀ u
  let dL : E n → Matrix (Fin d) (Fin r) ℂ := fun u => matDeriv L z₀ u
  let P₀ : Mat d := Q z₀
  let L₀ : Matrix (Fin d) (Fin r) ℂ := L z₀
  let H₀ : Mat r := H z₀
  have hP0_eq : P x = P₀ := by
    have h0 := hP_eq.eq_of_nhds
    simpa only [z₀, (A x).left_inv hx] using h0
  have hD_eq : ∀ u, matDeriv (fun z => P ((A x).symm z)) z₀ u = D u := fun u =>
    matDeriv_congr hP_eq u
  have hP0_herm : P₀ᴴ = P₀ := (BundleProjection.hermitian L₀).eq
  have hP0_idem : P₀ * P₀ = P₀ := BundleProjection.idem L₀ hL_inj
  have hD_herm : ∀ u, (D u)ᴴ = D u := by
    intro u
    rw [← matDeriv_conjTranspose hQ_diff u]
    exact matDeriv_congr (Eventually.of_forall fun z => (BundleProjection.hermitian (L z)).eq) u
  have hDL : ∀ u, D u * L₀ = (1 - P₀) * dL u := by
    intro u
    have h := matDeriv_congr hQL u
    rw [matDeriv_mul hQ_diff hL_diff u] at h
    -- `D u * L₀ + P₀ * dL u = dL u`
    have hsub : (1 - P₀) * dL u = dL u - P₀ * dL u := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hsub]
    exact eq_sub_of_add_eq h
  have hLhD : ∀ u, L₀ᴴ * D u = (dL u)ᴴ * (1 - P₀) := by
    intro u
    have := congrArg Matrix.conjTranspose (hDL u)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hD_herm u, hP0_herm] at this
    exact this
  have hquad : ∀ u v, L₀ᴴ * (D u * D v) * L₀ =
      (dL u)ᴴ * dL v - ((dL u)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL v) := by
    intro u v
    have h1P : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hP0_idem]
      abel
    calc
      L₀ᴴ * (D u * D v) * L₀
          = (L₀ᴴ * D u) * (D v * L₀) := by simp only [Matrix.mul_assoc]
      _ = ((dL u)ᴴ * (1 - P₀)) * ((1 - P₀) * dL v) := by rw [hLhD u, hDL v]
      _ = (dL u)ᴴ * ((1 - P₀) * (1 - P₀)) * dL v := by simp only [Matrix.mul_assoc]
      _ = (dL u)ᴴ * (1 - P₀) * dL v := by rw [h1P]
      _ = (dL u)ᴴ * dL v - (dL u)ᴴ * P₀ * dL v := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = (dL u)ᴴ * dL v - ((dL u)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL v) := by
            dsimp only [P₀, Q, L₀, H₀]
            simp only [Matrix.mul_assoc]
  -- Relate `(dL u)ᴴ * dL v - (dL v)ᴴ * dL u` to `d(delMat H)` via Schwarz symmetry
  have hantisym : ∀ u v, (dL u)ᴴ * dL v - (dL v)ᴴ * dL u =
      matDeriv (fun z => delMat H z v) z₀ u - matDeriv (fun z => delMat H z u) z₀ v := by
    intro u v
    have hdL_diff : ∀ w i j, DifferentiableAt ℝ (fun z => matDeriv L z w i j) z₀ :=
      fun w i j => (matDeriv_smooth_entry hL_smooth w i j).differentiableAt (by simp)
    have hLh_diff : ∀ i j, DifferentiableAt ℝ (fun z => (L z)ᴴ i j) z₀ :=
      fun i j => (hLh_smooth i j).differentiableAt (by simp)
    have hF1 : matDeriv (fun z => (L z)ᴴ * matDeriv L z v) z₀ u =
        (dL u)ᴴ * dL v + L₀ᴴ * matDeriv (fun z => matDeriv L z v) z₀ u := by
      rw [matDeriv_mul hLh_diff (hdL_diff v) u, matDeriv_conjTranspose hL_diff u]
    have hF2 : matDeriv (fun z => (L z)ᴴ * matDeriv L z u) z₀ v =
        (dL v)ᴴ * dL u + L₀ᴴ * matDeriv (fun z => matDeriv L z u) z₀ v := by
      rw [matDeriv_mul hLh_diff (hdL_diff u) v, matDeriv_conjTranspose hL_diff v]
    have hC1 : matDeriv (fun z => (L z)ᴴ * matDeriv L z v) z₀ u =
        matDeriv (fun z => delMat H z v) z₀ u :=
      matDeriv_congr (hChern.mono fun z hz => hz v) u
    have hC2 : matDeriv (fun z => (L z)ᴴ * matDeriv L z u) z₀ v =
        matDeriv (fun z => delMat H z u) z₀ v :=
      matDeriv_congr (hChern.mono fun z hz => hz u) v
    rw [← hC1, ← hC2, hF1, hF2, matDeriv_symm hL_smooth u v]
    abel
  -- Show the `d(delMat H)` part vanishes on `(I • a, b) + (a, I • b)` by Schwarz symmetry of `H`
  have hddel_type11 :
      (matDeriv (fun z => delMat H z b) z₀ (Complex.I • a) -
        matDeriv (fun z => delMat H z (Complex.I • a)) z₀ b) +
      (matDeriv (fun z => delMat H z (Complex.I • b)) z₀ a -
        matDeriv (fun z => delMat H z a) z₀ (Complex.I • b)) = 0 := by
    have hdH_diff : ∀ w i j, DifferentiableAt ℝ (fun z => matDeriv H z w i j) z₀ :=
      fun w i j => (matDeriv_smooth_entry hH_smooth w i j).differentiableAt (by simp)
    have hdH_I_diff : ∀ w i j, DifferentiableAt ℝ (fun z => (Complex.I • matDeriv H z (Complex.I • w)) i j) z₀ :=
      fun w i j => (differentiableAt_const Complex.I).mul (hdH_diff (Complex.I • w) i j)
    have hsub_diff : ∀ w i j, DifferentiableAt ℝ
        (fun z => (matDeriv H z w - Complex.I • matDeriv H z (Complex.I • w)) i j) z₀ :=
      fun w i j => (hdH_diff w i j).sub (hdH_I_diff w i j)
    have hexpand : ∀ u v, matDeriv (fun z => delMat H z v) z₀ u =
        (1 / 2 : ℂ) • (matDeriv (fun z => matDeriv H z v) z₀ u -
          Complex.I • matDeriv (fun z => matDeriv H z (Complex.I • v)) z₀ u) := by
      intro u v
      change matDeriv (fun z => (1 / 2 : ℂ) •
        (matDeriv H z v - Complex.I • matDeriv H z (Complex.I • v))) z₀ u = _
      rw [matDeriv_const_smul (1 / 2 : ℂ) (hsub_diff v) u,
        matDeriv_sub (hdH_diff v) (hdH_I_diff v) u,
        matDeriv_const_smul Complex.I (hdH_diff (Complex.I • v)) u]
    have hneg : ∀ u v, matDeriv (fun z => matDeriv H z (Complex.I • (Complex.I • v))) z₀ u =
        -matDeriv (fun z => matDeriv H z v) z₀ u := by
      intro u v
      have heq : (fun z => matDeriv H z (Complex.I • (Complex.I • v))) =
          fun z => (-1 : ℂ) • matDeriv H z v := by
        funext z
        rw [matDeriv_I_neg, neg_one_smul]
      rw [heq, matDeriv_const_smul (-1 : ℂ) (hdH_diff v) u, neg_one_smul]
    rw [hexpand (Complex.I • a) b, hexpand b (Complex.I • a),
      hexpand a (Complex.I • b), hexpand (Complex.I • b) a,
      hneg b a, hneg a b,
      matDeriv_symm hH_smooth (Complex.I • a) b,
      matDeriv_symm hH_smooth a (Complex.I • b),
      matDeriv_symm hH_smooth (Complex.I • a) (Complex.I • b),
      matDeriv_symm hH_smooth b a]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  -- Show the quadratic `(dL u)ᴴ L₀ H₀⁻¹ L₀ᴴ dL v` part is also type `(1, 1)`
  have hθ0 : ∀ u, L₀ᴴ * dL u = delMat H z₀ u := hChern.self_of_nhds
  have hθh : ∀ u, (dL u)ᴴ * L₀ = (delMat H z₀ u)ᴴ := by
    intro u
    rw [← hθ0 u, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hquad_type11 : ∀ u v,
      ((dL (Complex.I • u))ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL v) +
      ((dL u)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL (Complex.I • v)) = 0 := by
    intro u v
    rw [hθh (Complex.I • u), hθ0 v, hθh u, hθ0 (Complex.I • v),
      delMat_I_smul, delMat_I_smul, Matrix.conjTranspose_smul]
    simp only [Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  -- Combine into `L₀ᴴ * M * L₀ = 0`, where `M = (D(Ia)Db - DbD(Ia)) + (DaD(Ib) - D(Ib)Da)`
  let M : Mat d := (D (Complex.I • a) * D b - D b * D (Complex.I • a)) +
      (D a * D (Complex.I • b) - D (Complex.I • b) * D a)
  have hLM : L₀ᴴ * M * L₀ = 0 := by
    have hM_expand : L₀ᴴ * M * L₀ =
        (L₀ᴴ * (D (Complex.I • a) * D b) * L₀ - L₀ᴴ * (D b * D (Complex.I • a)) * L₀) +
        (L₀ᴴ * (D a * D (Complex.I • b)) * L₀ - L₀ᴴ * (D (Complex.I • b) * D a) * L₀) := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [hM_expand, hquad (Complex.I • a) b, hquad b (Complex.I • a),
      hquad a (Complex.I • b), hquad (Complex.I • b) a]
    have hrearr :
        (((dL (Complex.I • a))ᴴ * dL b - ((dL (Complex.I • a))ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL b)) -
         ((dL b)ᴴ * dL (Complex.I • a) - ((dL b)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL (Complex.I • a)))) +
        (((dL a)ᴴ * dL (Complex.I • b) - ((dL a)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL (Complex.I • b))) -
         ((dL (Complex.I • b))ᴴ * dL a - ((dL (Complex.I • b))ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL a))) =
        (((dL (Complex.I • a))ᴴ * dL b - (dL b)ᴴ * dL (Complex.I • a)) +
         ((dL a)ᴴ * dL (Complex.I • b) - (dL (Complex.I • b))ᴴ * dL a)) -
        (((dL (Complex.I • a))ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL b) +
         ((dL a)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL (Complex.I • b))) +
        (((dL (Complex.I • b))ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL a) +
         ((dL b)ᴴ * L₀) * H₀⁻¹ * (L₀ᴴ * dL (Complex.I • a))) := by
      abel
    rw [hrearr, hantisym (Complex.I • a) b, hantisym a (Complex.I • b),
      hddel_type11, hquad_type11 a b, hquad_type11 b a]
    simp
  -- Multiply by `L₀ * H₀⁻¹` on the left and `H₀⁻¹ * L₀ᴴ` on the right to get `P₀ * M * P₀ = 0`
  have hPMP : P₀ * M * P₀ = 0 := by
    calc
      P₀ * M * P₀ = (L₀ * H₀⁻¹) * (L₀ᴴ * M * L₀) * (H₀⁻¹ * L₀ᴴ) := by
        dsimp only [P₀, Q, L₀, H₀]
        simp only [Matrix.mul_assoc]
      _ = (L₀ * H₀⁻¹) * (0 : Mat r) * (H₀⁻¹ * L₀ᴴ) := by rw [hLM]
      _ = 0 := by simp
  unfold curvature
  change (Complex.I / (2 * Real.pi : ℂ)) •
      (P x * (matDeriv (fun z => P ((A x).symm z)) z₀ (Complex.I • a) *
              matDeriv (fun z => P ((A x).symm z)) z₀ b -
              matDeriv (fun z => P ((A x).symm z)) z₀ b *
              matDeriv (fun z => P ((A x).symm z)) z₀ (Complex.I • a)) * P x) +
    (Complex.I / (2 * Real.pi : ℂ)) •
      (P x * (matDeriv (fun z => P ((A x).symm z)) z₀ a *
              matDeriv (fun z => P ((A x).symm z)) z₀ (Complex.I • b) -
              matDeriv (fun z => P ((A x).symm z)) z₀ (Complex.I • b) *
              matDeriv (fun z => P ((A x).symm z)) z₀ a) * P x) = 0
  rw [hP0_eq, hD_eq, hD_eq, hD_eq, hD_eq, ← smul_add]
  have hsumM : P₀ * (D (Complex.I • a) * D b - D b * D (Complex.I • a)) * P₀ +
      P₀ * (D a * D (Complex.I • b) - D (Complex.I • b) * D a) * P₀ = P₀ * M * P₀ := by
    simp only [M, Matrix.mul_add, Matrix.add_mul]
  rw [hsumM, hPMP, smul_zero]

/-! ## Section 2: Smooth Cholesky factorization of positive definite Hermitian matrices -/

/-- Elementary real-part positive-definiteness predicate on `Mat r`. -/
def IsPosDefMat {r : ℕ} (H : Mat r) : Prop :=
  H.IsHermitian ∧ ∀ v : Fin r → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ H.mulVec v).re

lemma isPosDefMat_diag_pos {r : ℕ} {H : Mat r} (hH : IsPosDefMat H) (i : Fin r) :
    0 < (H i i).re ∧ (H i i).im = 0 := by
  have hne : (Pi.single i (1 : ℂ) : Fin r → ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp at this
  have hpos := hH.2 (Pi.single i 1) hne
  have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ H.mulVec (Pi.single i 1) = H i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdot] at hpos
  have him : (H i i).im = 0 := by
    have heq := congrFun (congrFun hH.1.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at heq
    have := congrArg Complex.im heq
    simp only [Complex.conj_im] at this
    linarith
  exact ⟨hpos, him⟩

lemma isPosDefMat_diag_eq_ofReal {r : ℕ} {H : Mat r} (hH : IsPosDefMat H) (i : Fin r) :
    H i i = ((H i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [(isPosDefMat_diag_pos hH i).2]

/-- Schur complement of the top-left entry of a `(m + 1) × (m + 1)` matrix. -/
def schurComp {m : ℕ} (H : Mat (m + 1)) : Mat m :=
  Matrix.of fun i j =>
    H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0

lemma schurComp_posDef {m : ℕ} {H : Mat (m + 1)} (hH : IsPosDefMat H) :
    IsPosDefMat (schurComp H) := by
  have h0re : 0 < (H 0 0).re := (isPosDefMat_diag_pos hH 0).1
  have h0eq : H 0 0 = ((H 0 0).re : ℂ) := isPosDefMat_diag_eq_ofReal hH 0
  have h0ne : H 0 0 ≠ 0 := by
    rw [h0eq]
    exact_mod_cast ne_of_gt h0re
  have h0conj : star (H 0 0) = H 0 0 := by rw [h0eq]; simp
  have hHsym : ∀ a b, star (H a b) = H b a := fun a b => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.1.eq b) a
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, schurComp, Matrix.of_apply, star_sub, star_div₀,
      star_mul, hHsym]
  · intro v hv
    let s : ℂ := ∑ j : Fin m, H 0 j.succ * v j
    let u : Fin (m + 1) → ℂ := Fin.cons (-s / H 0 0) v
    have hu : u ≠ 0 := by
      intro hu0
      apply hv
      funext i
      have := congrFun hu0 i.succ
      simpa [u] using this
    have hpos := hH.2 u hu
    have hident : star u ⬝ᵥ H.mulVec u = star v ⬝ᵥ (schurComp H).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ,
        Pi.star_apply, schurComp, Matrix.of_apply]
      have h0mul : H 0 0 * (-s / H 0 0) + ∑ j : Fin m, H 0 j.succ * v j = 0 := by
        change H 0 0 * (-s / H 0 0) + s = 0
        rw [mul_div_cancel₀ _ h0ne]
        ring
      rw [h0mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, s]
      have hterm : H i.succ 0 * (-(∑ j : Fin m, H 0 j.succ * v j) / H 0 0) =
          -(∑ j : Fin m, H i.succ 0 * H 0 j.succ / H 0 0 * v j) := by
        rw [neg_div, mul_neg, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hterm]
      ring
    rw [← hident]
    exact hpos

/-- Smooth upper-triangular Cholesky factor `B` with `Bᴴ * B = H` for positive definite `H`. -/
def chol : {r : ℕ} → Mat r → Mat r
  | 0, _ => 0
  | _ + 1, H =>
    let a : ℝ := Real.sqrt (H 0 0).re
    let B' := chol (schurComp H)
    Matrix.of fun i j =>
      Fin.cases
        (Fin.cases (a : ℂ) (fun j' => H 0 j'.succ / (a : ℂ)) j)
        (fun i' => Fin.cases 0 (fun j' => B' i' j') j)
        i

lemma chol_mul_self : ∀ {r : ℕ} (H : Mat r), IsPosDefMat H →
    (chol H)ᴴ * chol H = H ∧ IsUnit (chol H).det
  | 0, H, _ => by
    constructor
    · ext i; exact Fin.elim0 i
    · simp [Matrix.det_fin_zero]
  | m + 1, H, hH => by
    have h0re : 0 < (H 0 0).re := (isPosDefMat_diag_pos hH 0).1
    have h0eq : H 0 0 = ((H 0 0).re : ℂ) := isPosDefMat_diag_eq_ofReal hH 0
    have hHsym : ∀ a b, star (H a b) = H b a := fun a b => by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.1.eq b) a
    set a : ℝ := Real.sqrt (H 0 0).re
    have ha_pos : 0 < a := Real.sqrt_pos.mpr h0re
    have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha_pos
    have ha_sq : (a : ℂ) * (a : ℂ) = H 0 0 := by
      rw [h0eq]
      exact_mod_cast Real.mul_self_sqrt h0re.le
    have ih := chol_mul_self (schurComp H) (schurComp_posDef hH)
    constructor
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [chol, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul,
          Finset.sum_const_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
        exact ha_sq
      · simp only [chol, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul,
          Finset.sum_const_zero, add_zero, Complex.star_def, Complex.conj_ofReal]
        exact mul_div_cancel₀ _ ha_ne
      · simp only [chol, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero,
          Finset.sum_const_zero, add_zero, star_div₀, hHsym]
        rw [Complex.star_def, Complex.conj_ofReal]
        exact div_mul_cancel₀ _ ha_ne
      · have hsub := congrFun (congrFun ih.1 i') j'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hsub
        simp only [chol, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_div₀, hHsym]
        rw [Complex.star_def, Complex.conj_ofReal]
        change H i'.succ 0 / (a : ℂ) * (H 0 j'.succ / (a : ℂ)) +
          ∑ x : Fin m, star (chol (schurComp H) x i') * chol (schurComp H) x j' = H i'.succ j'.succ
        rw [hsub]
        simp only [schurComp, Matrix.of_apply]
        have hdiv : H i'.succ 0 / (a : ℂ) * (H 0 j'.succ / (a : ℂ)) =
            H i'.succ 0 * H 0 j'.succ / H 0 0 := by
          rw [div_mul_div_comm, ha_sq]
        rw [hdiv]
        ring
    · have hdet : (chol H).det = (a : ℂ) * (chol (schurComp H)).det := by
        rw [Matrix.det_succ_column_zero]
        simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
        have hrest : ∑ i : Fin m, (-1 : ℂ) ^ (i.succ : ℕ) * chol H i.succ 0 *
            ((chol H).submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [chol]
        rw [hrest, add_zero]
        have hsub : (chol H).submatrix (0 : Fin (m + 1)).succAbove Fin.succ = chol (schurComp H) := by
          ext i j
          simp [chol, Fin.succAbove_zero]
        rw [hsub]
        simp [chol, a]
      rw [hdet]
      exact (isUnit_iff_ne_zero.mpr ha_ne).mul ih.2

lemma chol_smooth : ∀ {n r : ℕ} {s : Set (E n)} {H : E n → Mat r},
    (∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) s) →
    (∀ z ∈ s, IsPosDefMat (H z)) →
    ∀ i j, ContDiffOn ℝ ∞ (fun z => chol (H z) i j) s
  | _, 0, _, _, _, _, i, _ => Fin.elim0 i
  | n, m + 1, s, H, hH_sm, hH_pd, i, j => by
    have h0re_sm : ContDiffOn ℝ ∞ (fun z => (H z 0 0).re) s :=
      Complex.reCLM.contDiff.comp_contDiffOn (hH_sm 0 0)
    have h0re_pos : ∀ z ∈ s, 0 < (H z 0 0).re := fun z hz => (isPosDefMat_diag_pos (hH_pd z hz) 0).1
    have ha_sm : ContDiffOn ℝ ∞ (fun z => (Real.sqrt (H z 0 0).re : ℂ)) s := by
      have hr : ContDiffOn ℝ ∞ (fun z => Real.sqrt (H z 0 0).re) s := by
        intro z hz
        exact (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt (h0re_pos z hz))).contDiffWithinAt.comp z
          (h0re_sm z hz) (Set.mapsTo_univ _ _)
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn hr
    have h0ne : ∀ z ∈ s, H z 0 0 ≠ 0 := by
      intro z hz
      rw [isPosDefMat_diag_eq_ofReal (hH_pd z hz) 0]
      exact_mod_cast ne_of_gt (h0re_pos z hz)
    have ha_ne : ∀ z ∈ s, (Real.sqrt (H z 0 0).re : ℂ) ≠ 0 := fun z hz => by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (h0re_pos z hz))
    have hschur_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => schurComp (H z) a b) s := by
      intro a b
      simp only [schurComp, Matrix.of_apply, div_eq_mul_inv]
      exact (hH_sm a.succ b.succ).sub
        (((hH_sm a.succ 0).mul (hH_sm 0 b.succ)).mul ((hH_sm 0 0).inv h0ne))
    have ih := chol_smooth hschur_sm (fun z hz => schurComp_posDef (hH_pd z hz))
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simpa [chol] using ha_sm
    · show ContDiffOn ℝ ∞ (fun z => H z 0 j'.succ / (Real.sqrt (H z 0 0).re : ℂ)) s
      simp only [div_eq_mul_inv]
      exact (hH_sm 0 j'.succ).mul (ha_sm.inv ha_ne)
    · simpa [chol] using (contDiffOn_const (c := (0 : ℂ)))
    · simpa [chol] using ih i' j'

/-! ## Section 3: Rank-1 Hermitian basis and local unitary realization of skew-Hermitian 1-forms -/

/-- Real coordinate functional on `E n = Fin n → ℂ`: `(j, false) ↦ Re(z j)`, `(j, true) ↦ Im(z j)`. -/
def realCoord {n : ℕ} (l : Fin n × Bool) (z : E n) : ℝ :=
  if l.2 = true then (z l.1).im else (z l.1).re

/-- Corresponding real basis vector of `E n`. -/
def realBasis {n : ℕ} (l : Fin n × Bool) : E n :=
  if l.2 = true then Pi.single l.1 Complex.I else Pi.single l.1 1

lemma realCoord_clm {n : ℕ} (l : Fin n × Bool) :
    ∃ φ : E n →L[ℝ] ℝ, ∀ z, φ z = realCoord l z := by
  by_cases hb : l.2 = true
  · refine ⟨Complex.imCLM.comp (ContinuousLinearMap.proj l.1), fun z => ?_⟩
    simp [realCoord, hb]
  · refine ⟨Complex.reCLM.comp (ContinuousLinearMap.proj l.1), fun z => ?_⟩
    simp [realCoord, hb]

lemma fderiv_realCoord {n : ℕ} (l : Fin n × Bool) (z u : E n) :
    fderiv ℝ (realCoord l) z u = realCoord l u := by
  obtain ⟨φ, hφ⟩ := realCoord_clm l
  have heq : realCoord l = φ := funext (fun w => (hφ w).symm)
  rw [heq, ContinuousLinearMap.fderiv, hφ]

lemma realCoord_expand {n : ℕ} (u : E n) :
    u = ∑ l : Fin n × Bool, realCoord l u • realBasis l := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, realCoord, realBasis, ↓reduceIte, Bool.false_eq_true,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  rw [add_comm]
  exact (Complex.re_add_im (u j)).symm

/-- Index for a spanning family of rank-1 Hermitian projections in `Mat r`. -/
abbrev BasisIdx (r : ℕ) := Fin r ⊕ (Bool × Fin r × Fin r)

/-- Explicit rank-1 Hermitian projection `Q s` (`Q s = (Q s)ᴴ` and `Q s * Q s = Q s`). -/
def rank1Proj {r : ℕ} (s : BasisIdx r) : Mat r :=
  match s with
  | Sum.inl a => Matrix.of fun i j => if i = a ∧ j = a then 1 else 0
  | Sum.inr (b, p, q) =>
    if p = q then 0
    else Matrix.of fun i j =>
      if i = p ∧ j = p then (1 / 2 : ℂ)
      else if i = q ∧ j = q then (1 / 2 : ℂ)
      else if i = p ∧ j = q then (if b = true then Complex.I / 2 else (1 / 2 : ℂ))
      else if i = q ∧ j = p then (if b = true then -Complex.I / 2 else (1 / 2 : ℂ))
      else 0

lemma rank1Proj_hermitian {r : ℕ} (s : BasisIdx r) : (rank1Proj s).IsHermitian := by
  rcases s with a | ⟨b, p, q⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, rank1Proj, Matrix.of_apply]
    by_cases h1 : i = a <;> by_cases h2 : j = a <;> simp [h1, h2]
  · by_cases hpq : p = q
    · ext i j; simp [rank1Proj, hpq]
    · ext i j
      simp only [Matrix.conjTranspose_apply, rank1Proj, hpq, ↓reduceIte, Matrix.of_apply]
      have hqp : q ≠ p := Ne.symm hpq
      by_cases hip : i = p
      · subst hip
        by_cases hjp : j = i
        · subst hjp; simp
        · by_cases hjq : j = q
          · subst hjq; cases b <;> simp [hpq, hqp]
          · simp [hpq, hjp, hjq]
      · by_cases hiq : i = q
        · subst hiq
          by_cases hjp : j = p
          · subst hjp; cases b <;> simp [hpq, hqp]
          · by_cases hjq : j = i
            · subst hjq; simp [hqp]
            · simp [hqp, hjp, hjq]
        · by_cases hjp : j = p <;> by_cases hjq : j = q <;>
            simp [hip, hiq, hjp, hjq]

lemma rank1Proj_idem {r : ℕ} (s : BasisIdx r) : rank1Proj s * rank1Proj s = rank1Proj s := by
  rcases s with a | ⟨b, p, q⟩
  · ext i j
    simp only [Matrix.mul_apply, rank1Proj, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases h1 : i = a <;> by_cases h2 : j = a <;> simp [h1, h2]
    · intro k _ hka; simp [hka]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · by_cases hpq : p = q
    · simp [rank1Proj, hpq]
    · ext i j
      simp only [Matrix.mul_apply, rank1Proj, hpq, ↓reduceIte, Matrix.of_apply]
      have hsum : ∀ f : Fin r → ℂ, (∀ k, k ≠ p → k ≠ q → f k = 0) →
          ∑ k : Fin r, f k = f p + f q := by
        intro f hf
        rw [← Finset.sum_subset (s₁ := {p, q}) (Finset.subset_univ _)]
        · exact Finset.sum_pair hpq
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hf k hk.1 hk.2
      rw [hsum _ (fun k hkp hkq => by simp [hkp, hkq])]
      have hqp : q ≠ p := Ne.symm hpq
      by_cases hip : i = p <;> by_cases hiq : i = q <;>
        by_cases hjp : j = p <;> by_cases hjq : j = q
      all_goals
        try (exfalso; exact hpq (hip.symm.trans hiq))
        try (exfalso; exact hpq (hjp.symm.trans hjq))
        try (cases b <;> simp [hip, hiq, hjp, hjq, hpq, hqp] <;> ring_nf <;>
          simp [Complex.I_sq] <;> ring)

/-- Real coefficients expanding any skew-Hermitian matrix `M` (`Mᴴ = -M`) as
`∑ s : BasisIdx r, (skewCoeff M s : ℂ) • (Complex.I • rank1Proj s)`. -/
def skewCoeff {r : ℕ} (M : Mat r) (s : BasisIdx r) : ℝ :=
  match s with
  | Sum.inl a =>
    (M a a).im
      - ∑ q ∈ Finset.univ.filter (fun q : Fin r => a < q), ((M a q).im - (M a q).re)
      - ∑ p ∈ Finset.univ.filter (fun p : Fin r => p < a), ((M p a).im - (M p a).re)
  | Sum.inr (false, p, q) => if p < q then 2 * (M p q).im else 0
  | Sum.inr (true, p, q) => if p < q then -2 * (M p q).re else 0

lemma skewCoeff_smooth {n r : ℕ} {U : Set (E n)} {M : E n → Mat r}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) (s : BasisIdx r) :
    ContDiffOn ℝ ∞ (fun z => skewCoeff (M z) s) U := by
  have hre : ∀ i j, ContDiffOn ℝ ∞ (fun z => (M z i j).re) U :=
    fun i j => Complex.reCLM.contDiff.comp_contDiffOn (hM i j)
  have him : ∀ i j, ContDiffOn ℝ ∞ (fun z => (M z i j).im) U :=
    fun i j => Complex.imCLM.contDiff.comp_contDiffOn (hM i j)
  rcases s with a | ⟨b, p, q⟩
  · simp only [skewCoeff]
    exact ((him a a).sub (ContDiffOn.sum fun q _ => (him a q).sub (hre a q))).sub
      (ContDiffOn.sum fun p _ => (him p a).sub (hre p a))
  · cases b
    · simp only [skewCoeff]
      split_ifs
      · exact contDiffOn_const.mul (him p q)
      · exact contDiffOn_const
    · simp only [skewCoeff]
      split_ifs
      · exact contDiffOn_const.mul (hre p q)
      · exact contDiffOn_const

lemma skew_expand {r : ℕ} {M : Mat r} (hM : Mᴴ = -M) :
    M = ∑ s : BasisIdx r, (skewCoeff M s : ℂ) • (Complex.I • rank1Proj s) := by
  have hsym : ∀ i j, M j i = -star (M i j) := by
    intro i j
    have := congrFun (congrFun hM i) j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    have h2 := congrArg star this
    simpa using h2
  have hre_diag : ∀ a, (M a a).re = 0 := by
    intro a
    have := congrArg Complex.re (hsym a a)
    simp only [Complex.star_def, Complex.neg_re, Complex.conj_re] at this
    linarith
  have hoff : ∀ (p q : Fin r) (hpq : p < q) (i j : Fin r),
      ((2 * (M p q).im : ℝ) : ℂ) * (Complex.I * rank1Proj (Sum.inr (false, p, q)) i j) +
      ((-2 * (M p q).re : ℝ) : ℂ) * (Complex.I * rank1Proj (Sum.inr (true, p, q)) i j) =
      (if i = p ∧ j = p then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
      (if i = q ∧ j = q then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
      (if i = p ∧ j = q then M p q else 0) +
      (if i = q ∧ j = p then M q p else 0) := by
    intro p q hpq i j
    have hne : p ≠ q := ne_of_lt hpq
    have hqp : q ≠ p := Ne.symm hne
    simp only [rank1Proj, hne, ↓reduceIte, Matrix.of_apply, Bool.false_eq_true]
    by_cases hip : i = p
    · subst hip
      by_cases hjp : j = i
      · subst hjp
        simp only [hne, ↓reduceIte, and_self, and_false, add_zero]
        apply Complex.ext <;> (simp; try ring)
      · by_cases hjq : j = q
        · subst hjq
          simp only [hne, hqp, ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add]
          apply Complex.ext <;> (simp; ring)
        · simp [hne, hjp, hjq]
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp
          simp only [hne, hqp, ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add]
          rw [hsym j i]
          apply Complex.ext <;> (simp; ring)
        · by_cases hjq : j = i
          · subst hjq
            simp only [hqp, ↓reduceIte, and_self, and_false, false_and, add_zero, zero_add]
            apply Complex.ext <;> (simp; try ring)
          · simp [hqp, hjp, hjq]
      · simp [hip, hiq]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  have hdiag : ∑ a : Fin r, (skewCoeff M (Sum.inl a) : ℂ) * (Complex.I * rank1Proj (Sum.inl a) i j) =
      if i = j then (skewCoeff M (Sum.inl i) : ℂ) * Complex.I else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp [rank1Proj]
      · intro a _ hai; simp [rank1Proj, Ne.symm hai]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [rank1Proj, this]
  rw [hdiag]
  have hpair : (∑ p : Fin r, ∑ q : Fin r,
      ((skewCoeff M (Sum.inr (true, p, q)) : ℂ) * (Complex.I * rank1Proj (Sum.inr (true, p, q)) i j)) +
      ∑ p : Fin r, ∑ q : Fin r,
      ((skewCoeff M (Sum.inr (false, p, q)) : ℂ) * (Complex.I * rank1Proj (Sum.inr (false, p, q)) i j))) =
      ∑ p : Fin r, ∑ q : Fin r,
        if p < q then
          (if i = p ∧ j = p then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
          (if i = q ∧ j = q then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
          (if i = p ∧ j = q then M p q else 0) +
          (if i = q ∧ j = p then M q p else 0)
        else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · rw [if_pos hpq]
      simp only [skewCoeff, hpq, ↓reduceIte]
      rw [add_comm]
      exact hoff p q hpq i j
    · simp [skewCoeff, hpq]
  rw [hpair]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [if_neg (ne_of_lt hij), zero_add]
    symm
    have hij_ne : i ≠ j := ne_of_lt hij
    have hji_ne : j ≠ i := ne_of_gt hij
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [hij, hij_ne, hji_ne]
      · intro q _ hqj
        by_cases hiq : i < q
        · have hne_iq : ¬ (i = q) := ne_of_lt hiq
          simp [hiq, hji_ne, hne_iq, Ne.symm hqj]
        · simp [hiq]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro p _ hpi
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hpq : p < q
      · have hne1 : ¬ (i = p ∧ j = p) := fun h => hpi h.1.symm
        have hne2 : ¬ (i = q ∧ j = q) := fun h => hij_ne (h.1.trans h.2.symm)
        have hne3 : ¬ (i = p ∧ j = q) := fun h => hpi h.1.symm
        have hne4 : ¬ (i = q ∧ j = p) := fun ⟨h1, h2⟩ =>
          not_lt_of_gt hij (h1 ▸ h2 ▸ hpq)
        simp [hpq, hne1, hne2, hne3, hne4]
      · simp [hpq]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [if_pos rfl]
    have hsum_ii : (∑ p : Fin r, ∑ q : Fin r,
        if p < q then
          (if i = p ∧ i = p then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
          (if i = q ∧ i = q then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
          (if i = p ∧ i = q then M p q else 0) +
          (if i = q ∧ i = p then M q p else 0)
        else 0) =
        Complex.I * (((∑ q ∈ Finset.univ.filter (fun q : Fin r => i < q), ((M i q).im - (M i q).re) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin r => p < i), ((M p i).im - (M p i).re)) : ℝ) : ℂ) := by
      have hinner : ∀ p q : Fin r,
          (if p < q then
            (if i = p ∧ i = p then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
            (if i = q ∧ i = q then Complex.I * (((M p q).im - (M p q).re : ℝ) : ℂ) else 0) +
            (if i = p ∧ i = q then M p q else 0) +
            (if i = q ∧ i = p then M q p else 0)
          else 0) =
          (if p = i ∧ i < q then Complex.I * (((M i q).im - (M i q).re : ℝ) : ℂ) else 0) +
          (if q = i ∧ p < i then Complex.I * (((M p i).im - (M p i).re : ℝ) : ℂ) else 0) := by
        intro p q
        by_cases hpq : p < q
        · have hne : p ≠ q := ne_of_lt hpq
          by_cases hpi : p = i
          · subst hpi
            have hqi : q ≠ p := Ne.symm hne
            simp [hpq, hne, hqi]
          · by_cases hqi : q = i
            · subst hqi
              simp [hpq, hpi, Ne.symm hpi]
            · simp [hpq, hpi, hqi, Ne.symm hpi, Ne.symm hqi]
        · have h1 : ¬ (p = i ∧ i < q) := fun ⟨h, hl⟩ => hpq (h.symm ▸ hl)
          have h2 : ¬ (q = i ∧ p < i) := fun ⟨h, hl⟩ => hpq (h.symm ▸ hl)
          simp [hpq, h1, h2]
      simp_rw [hinner, Finset.sum_add_distrib]
      have h1 : (∑ p : Fin r, ∑ q : Fin r,
          if p = i ∧ i < q then Complex.I * (((M i q).im - (M i q).re : ℝ) : ℂ) else 0) =
          Complex.I * ((∑ q ∈ Finset.univ.filter (fun q : Fin r => i < q), ((M i q).im - (M i q).re) : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single i]
        · simp only [true_and, ← Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
        · intro p _ hpi; simp [hpi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have h2 : (∑ p : Fin r, ∑ q : Fin r,
          if q = i ∧ p < i then Complex.I * (((M p i).im - (M p i).re : ℝ) : ℂ) else 0) =
          Complex.I * ((∑ p ∈ Finset.univ.filter (fun p : Fin r => p < i), ((M p i).im - (M p i).re) : ℝ) : ℂ) := by
        rw [Finset.sum_comm, Finset.sum_eq_single i]
        · simp only [true_and, ← Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
        · intro q _ hqi; simp [hqi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [h1, h2]
      push_cast
      ring
    rw [hsum_ii]
    simp only [skewCoeff]
    push_cast
    have hMii : M i i = ((M i i).im : ℂ) * Complex.I := by
      have := (Complex.re_add_im (M i i)).symm
      rw [hre_diag i, Complex.ofReal_zero, zero_add] at this
      exact this
    conv_lhs => rw [hMii]
    ring
  · rw [if_neg (ne_of_gt hji), zero_add]
    symm
    have hij_ne : i ≠ j := ne_of_gt hji
    have hji_ne : j ≠ i := ne_of_lt hji
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [hji, hij_ne, hji_ne]
      · intro q _ hqi
        by_cases hjq : j < q
        · have hne_jq : ¬ (j = q) := ne_of_lt hjq
          simp [hjq, hij_ne, hne_jq, Ne.symm hqi]
        · simp [hjq]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro p _ hpj
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hpq : p < q
      · have hne1 : ¬ (i = p ∧ j = p) := fun h => hpj h.2.symm
        have hne2 : ¬ (i = q ∧ j = q) := fun h => hij_ne (h.1.trans h.2.symm)
        have hne3 : ¬ (i = p ∧ j = q) := fun ⟨h1, h2⟩ =>
          not_lt_of_gt hji (h1 ▸ h2 ▸ hpq)
        have hne4 : ¬ (i = q ∧ j = p) := fun h => hpj h.2.symm
        simp [hpq, hne1, hne2, hne3, hne4]
      · simp [hpq]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Unitary matrix `U(θ, Q) = 1 + (e^{i θ} - 1) Q` for a Hermitian idempotent `Q`. -/
def rank1Unitary {r : ℕ} (θ : ℝ) (Q : Mat r) : Mat r :=
  1 + (Complex.exp (Complex.I * (θ : ℂ)) - 1) • Q

lemma rank1Unitary_unitary {r : ℕ} (θ : ℝ) {Q : Mat r}
    (hH : Q.IsHermitian) (hI : Q * Q = Q) :
    (rank1Unitary θ Q)ᴴ * rank1Unitary θ Q = 1 := by
  unfold rank1Unitary
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH.eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hI]
  have hstar : star (Complex.exp (Complex.I * (θ : ℂ)) - 1) =
      Complex.exp (-(Complex.I * (θ : ℂ))) - 1 := by
    simp [← Complex.exp_conj]
  rw [hstar]
  have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination Q i j * hexp

lemma rank1Unitary_deriv {n r : ℕ} (c : ℝ) (l : Fin n × Bool) {Q : Mat r}
    (hH : Q.IsHermitian) (hI : Q * Q = Q) (z u : E n) :
    (rank1Unitary (c * realCoord l z) Q)ᴴ *
      matDeriv (fun w => rank1Unitary (c * realCoord l w) Q) z u =
      ((c * realCoord l u : ℝ) : ℂ) • (Complex.I • Q) := by
  obtain ⟨φ, hφ⟩ := realCoord_clm l
  let ψ : E n →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (c • φ))
  have hψ_eq : (fun w => Complex.I * ((c * realCoord l w : ℝ) : ℂ)) = fun w => ψ w := by
    funext w
    simp [ψ, hφ w]
  have hθ_has : HasFDerivAt (fun w => Complex.I * ((c * realCoord l w : ℝ) : ℂ)) ψ z := by
    rw [hψ_eq]
    exact ψ.hasFDerivAt
  have hθ_diff : DifferentiableAt ℝ (fun w => Complex.I * ((c * realCoord l w : ℝ) : ℂ)) z :=
    hθ_has.differentiableAt
  have hθ_deriv : fderiv ℝ (fun w => Complex.I * ((c * realCoord l w : ℝ) : ℂ)) z u =
      Complex.I * ((c * realCoord l u : ℝ) : ℂ) := by
    rw [hθ_has.fderiv]
    simp [ψ, hφ u]
  have heR : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (Complex.I * ((c * realCoord l z : ℝ) : ℂ)))).restrictScalars ℝ)
      (Complex.I * ((c * realCoord l z : ℝ) : ℂ)) :=
    (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
  have hexp_has := (heR.comp z hθ_has).sub (hasFDerivAt_const (1 : ℂ) z)
  have hexp_diff : DifferentiableAt ℝ
      (fun w => Complex.exp (Complex.I * ((c * realCoord l w : ℝ) : ℂ)) - 1) z :=
    hexp_has.differentiableAt
  have hexp_deriv : fderiv ℝ (fun w => Complex.exp (Complex.I * ((c * realCoord l w : ℝ) : ℂ)) - 1) z u =
      Complex.exp (Complex.I * ((c * realCoord l z : ℝ) : ℂ)) * (Complex.I * ((c * realCoord l u : ℝ) : ℂ)) := by
    have hf := hexp_has.fderiv
    change fderiv ℝ ((Complex.exp ∘ fun w => Complex.I * ((c * realCoord l w : ℝ) : ℂ)) - fun _ => 1) z u = _
    rw [hf]
    simp [ψ, hφ u, mul_comm]
  have hd : matDeriv (fun w => rank1Unitary (c * realCoord l w) Q) z u =
      (Complex.exp (Complex.I * ((c * realCoord l z : ℝ) : ℂ)) *
        (Complex.I * ((c * realCoord l u : ℝ) : ℂ))) • Q := by
    change matDeriv (fun w => (1 : Mat r) +
      (Complex.exp (Complex.I * ((c * realCoord l w : ℝ) : ℂ)) - 1) • Q) z u = _
    have h1 : ∀ i j, DifferentiableAt ℝ (fun _ : E n => (1 : Mat r) i j) z :=
      fun _ _ => differentiableAt_const _
    have h2 : ∀ i j, DifferentiableAt ℝ
        (fun w => ((Complex.exp (Complex.I * ((c * realCoord l w : ℝ) : ℂ)) - 1) • Q) i j) z :=
      fun i j => hexp_diff.mul (differentiableAt_const (Q i j))
    rw [matDeriv_add h1 h2 u, matDeriv_const, zero_add]
    have h3 := matDeriv_smul_complex hexp_diff (M := fun _ => Q) (fun _ _ => differentiableAt_const _) u
    rw [matDeriv_const, smul_zero, add_zero, hexp_deriv] at h3
    exact h3
  rw [hd]
  unfold rank1Unitary
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH.eq,
    Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hI]
  have hstar : star (Complex.exp (Complex.I * ((c * realCoord l z : ℝ) : ℂ)) - 1) =
      Complex.exp (-(Complex.I * ((c * realCoord l z : ℝ) : ℂ))) - 1 := by
    simp [← Complex.exp_conj]
  rw [hstar]
  have hQcomb : Q + (Complex.exp (-(Complex.I * ((c * realCoord l z : ℝ) : ℂ))) - 1) • Q =
      Complex.exp (-(Complex.I * ((c * realCoord l z : ℝ) : ℂ))) • Q := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hQcomb, smul_smul, smul_smul]
  congr 1
  have hexp : Complex.exp (Complex.I * ((c * realCoord l z : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((c * realCoord l z : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (Complex.I * ((c * realCoord l u : ℝ) : ℂ)) * hexp

/-- Index type for local unitary realization: `(coord index, rank-1 basis index, ± sign)`. -/
abbrev LocalIdx (n r : ℕ) := (Fin n × Bool) × BasisIdx r × Bool

/-- Local realization of any smooth skew-Hermitian 1-form `∑ l, (realCoord l u) • M l z` on an
open set `U` over a compactly supported cutoff `χ` (`tsupport χ ⊆ U`). -/
lemma local_unitary_realization {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {U : Set (E n)} (hU : IsOpen U)
    {χ : E n → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U)
    (M : Fin n × Bool → E n → Mat r)
    (hM_sm : ∀ l i j, ContDiffOn ℝ ∞ (fun z => M l z i j) U)
    (hM_skew : ∀ l, ∀ z ∈ U, (M l z)ᴴ = -(M l z)) :
    ∃ W : LocalIdx n r → E n → Mat r,
      (∀ α i j, ContDiff ℝ ∞ (fun z => W α z i j)) ∧
      (∀ z, ∑ α : LocalIdx n r, (W α z)ᴴ * W α z = 1) ∧
      (∀ z, χ z = 1 → ∀ u,
        ∑ α : LocalIdx n r, (W α z)ᴴ * matDeriv (W α) z u =
          ∑ l : Fin n × Bool, (realCoord l u : ℂ) • M l z) := by
  classical
  let g : (Fin n × Bool) × BasisIdx r → E n → ℝ := fun p z =>
    if z ∈ U then χ z * skewCoeff (M p.1 z) p.2 else 0
  have hg_sm : ∀ p, ContDiff ℝ ∞ (g p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · have hzU : z ∈ U := hχ_sub hz
      have hsc : ContDiffAt ℝ ∞ (fun w => skewCoeff (M p.1 w) p.2) z :=
        (skewCoeff_smooth (hM_sm p.1) p.2).contDiffAt (hU.mem_nhds hzU)
      exact (hχ_sm.contDiffAt.mul hsc).congr_of_eventuallyEq
        ((hU.eventually_mem hzU).mono fun w hw => by simp [g, hw])
    · have hzero : ∀ᶠ w in 𝓝 z, g p w = 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
        have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [g, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hg_supp : ∀ p, HasCompactSupport (g p) := by
    intro p
    refine HasCompactSupport.intro hχ_supp fun z hz => ?_
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [g, hχ0]
  have hg_bdd : ∀ p, ∃ B : ℝ, 0 ≤ B ∧ ∀ z, |g p z| ≤ B := by
    intro p
    obtain ⟨C, hC⟩ := (hg_supp p).exists_bound_of_continuousOn (hg_sm p).continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ tsupport (g p)
    · have hle : |g p z| ≤ C := by simpa [Real.norm_eq_abs] using hC z hz
      exact hle.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
      exact le_max_right _ _
  choose Bp hBp_nn hBp using hg_bdd
  let S : ℕ := Fintype.card ((Fin n × Bool) × BasisIdx r)
  have hS_pos : 0 < S :=
    @Fintype.card_pos _ _ ⟨((⟨0, hn⟩, false), Sum.inl ⟨0, hr⟩)⟩
  have hS_real : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  let C : ℝ := 2 * (S : ℝ) * (1 + ∑ p, Bp p)
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ p, Bp p := Finset.sum_nonneg fun p _ => hBp_nn p
    positivity
  have hbound : ∀ p z, |(S : ℝ) * g p z / C| ≤ 1 / 2 := by
    intro p z
    have h1 : |g p z| ≤ 1 + ∑ q, Bp q :=
      (hBp p z).trans (by linarith [Finset.single_le_sum (fun q _ => hBp_nn q) (Finset.mem_univ p)])
    rw [abs_div, abs_mul, abs_of_pos hS_real, abs_of_pos hC_pos, div_le_iff₀ hC_pos]
    dsimp only [C]
    nlinarith
  let amp : (Fin n × Bool) × BasisIdx r → Bool → E n → ℝ := fun p σ z =>
    Real.sqrt ((1 + (if σ = true then (1 : ℝ) else -1) * ((S : ℝ) * g p z / C)) / (2 * (S : ℝ)))
  let W : LocalIdx n r → E n → Mat r := fun α z =>
    (amp (α.1, α.2.1) α.2.2 z : ℂ) •
      rank1Unitary ((if α.2.2 = true then C else -C) * realCoord α.1 z) (rank1Proj α.2.1)
  have hrad_pos : ∀ p (σ : Bool) z,
      0 < (1 + (if σ = true then (1 : ℝ) else -1) * ((S : ℝ) * g p z / C)) / (2 * (S : ℝ)) := by
    intro p σ z
    have hb := abs_le.mp (hbound p z)
    apply div_pos _ (by positivity)
    cases σ <;> simp <;> linarith
  have hamp_sm : ∀ p (σ : Bool), ContDiff ℝ ∞ (amp p σ) := by
    intro p σ
    rw [contDiff_iff_contDiffAt]
    intro z
    have hinner : ContDiff ℝ ∞
        (fun w => (1 + (if σ = true then (1 : ℝ) else -1) * ((S : ℝ) * g p w / C)) / (2 * (S : ℝ))) :=
      (contDiff_const.add (contDiff_const.mul ((contDiff_const.mul (hg_sm p)).div_const C))).div_const _
    exact (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt (hrad_pos p σ z))).comp z hinner.contDiffAt
  have hW_sm : ∀ α i j, ContDiff ℝ ∞ (fun z => W α z i j) := by
    intro α i j
    simp only [W, Matrix.smul_apply, smul_eq_mul, rank1Unitary, Matrix.add_apply]
    have hrc : ContDiff ℝ ∞ (realCoord α.1) := by
      obtain ⟨φ, hφ⟩ := realCoord_clm α.1
      have heq : realCoord α.1 = φ := funext (fun w => (hφ w).symm)
      rw [heq]; exact φ.contDiff
    have hexp : ContDiff ℝ ∞ (fun z =>
        Complex.exp (Complex.I * (((if α.2.2 = true then C else -C) * realCoord α.1 z : ℝ) : ℂ)) - 1) :=
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hrc)))).sub contDiff_const
    exact (Complex.ofRealCLM.contDiff.comp (hamp_sm (α.1, α.2.1) α.2.2)).mul
      (contDiff_const.add (hexp.mul contDiff_const))
  refine ⟨W, hW_sm, ?_, ?_⟩
  · intro z
    have hpair : ∀ p : (Fin n × Bool) × BasisIdx r,
        (W (p.1, p.2, true) z)ᴴ * W (p.1, p.2, true) z +
        (W (p.1, p.2, false) z)ᴴ * W (p.1, p.2, false) z =
        ((1 / (S : ℝ) : ℝ) : ℂ) • (1 : Mat r) := by
      intro p
      have hu : ∀ σ : Bool,
          (W (p.1, p.2, σ) z)ᴴ * W (p.1, p.2, σ) z =
            ((amp p σ z ^ 2 : ℝ) : ℂ) • (1 : Mat r) := by
        intro σ
        simp only [W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Complex.star_def, Complex.conj_ofReal, smul_smul,
          rank1Unitary_unitary _ (rank1Proj_hermitian p.2) (rank1Proj_idem p.2)]
        congr 1
        push_cast; ring
      rw [hu true, hu false, ← add_smul]
      congr 1
      have h1 := Real.sq_sqrt (hrad_pos p true z).le
      have h2 := Real.sq_sqrt (hrad_pos p false z).le
      dsimp only [amp]
      rw [h1, h2]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hSne : (S : ℝ) ≠ 0 := ne_of_gt hS_real
      have hreal : (1 + 1 * ((S : ℝ) * g p z / C)) / (2 * (S : ℝ)) +
          (1 + -1 * ((S : ℝ) * g p z / C)) / (2 * (S : ℝ)) = 1 / (S : ℝ) := by
        field_simp [hSne]; ring
      exact_mod_cast hreal
    calc
      ∑ α : LocalIdx n r, (W α z)ᴴ * W α z
          = ∑ p : (Fin n × Bool) × BasisIdx r,
              ((W (p.1, p.2, true) z)ᴴ * W (p.1, p.2, true) z +
               (W (p.1, p.2, false) z)ᴴ * W (p.1, p.2, false) z) := by
            rw [Fintype.sum_prod_type (f := fun α : LocalIdx n r => (W α z)ᴴ * W α z),
              Fintype.sum_prod_type (f := fun p : (Fin n × Bool) × BasisIdx r =>
                (W (p.1, p.2, true) z)ᴴ * W (p.1, p.2, true) z +
                (W (p.1, p.2, false) z)ᴴ * W (p.1, p.2, false) z)]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun s _ => ?_
            exact Fintype.sum_bool _
      _ = ∑ _p : (Fin n × Bool) × BasisIdx r, ((1 / (S : ℝ) : ℝ) : ℂ) • (1 : Mat r) := by
            refine Finset.sum_congr rfl fun p _ => hpair p
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
            have hSne : (S : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
            have : (S : ℂ) * ((1 / (S : ℝ) : ℝ) : ℂ) = 1 := by
              push_cast; field_simp [hSne]
            rw [show Fintype.card ((Fin n × Bool) × BasisIdx r) = S from rfl, this, one_smul]
  · intro z hχ1 u
    have hzU : z ∈ U := hχ_sub (subset_tsupport χ (by simp [hχ1]))
    have hpair : ∀ p : (Fin n × Bool) × BasisIdx r,
        (W (p.1, p.2, true) z)ᴴ * matDeriv (W (p.1, p.2, true)) z u +
        (W (p.1, p.2, false) z)ᴴ * matDeriv (W (p.1, p.2, false)) z u =
        ((g p z * realCoord p.1 u : ℝ) : ℂ) • (Complex.I • rank1Proj p.2) := by
      intro p
      have hterm : ∀ σ : Bool,
          (W (p.1, p.2, σ) z)ᴴ * matDeriv (W (p.1, p.2, σ)) z u =
            ((amp p σ z * fderiv ℝ (amp p σ) z u : ℝ) : ℂ) • (1 : Mat r) +
            ((amp p σ z ^ 2 * ((if σ = true then C else -C) * realCoord p.1 u) : ℝ) : ℂ) •
              (Complex.I • rank1Proj p.2) := by
        intro σ
        have hU_diff : ∀ i j, DifferentiableAt ℝ
            (fun w => rank1Unitary ((if σ = true then C else -C) * realCoord p.1 w) (rank1Proj p.2) i j) z := by
          intro i j
          simp only [rank1Unitary, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          have hrc : DifferentiableAt ℝ (realCoord p.1) z := by
            obtain ⟨φ, hφ⟩ := realCoord_clm p.1
            have heq : realCoord p.1 = φ := funext (fun w => (hφ w).symm)
            rw [heq]; exact φ.differentiableAt
          have hexp : DifferentiableAt ℝ (fun w =>
              Complex.exp (Complex.I * (((if σ = true then C else -C) * realCoord p.1 w : ℝ) : ℂ)) - 1) z :=
            (((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).differentiable (by simp) _).comp z
              ((differentiableAt_const _).mul
                (Complex.ofRealCLM.differentiableAt.comp z ((differentiableAt_const _).mul hrc)))).sub
              (differentiableAt_const _)
          exact (differentiableAt_const _).add (hexp.mul (differentiableAt_const _))
        have hdW := matDeriv_smul_real ((hamp_sm p σ).differentiable (by simp) z) hU_diff u
        change (W (p.1, p.2, σ) z)ᴴ * matDeriv (fun w => (amp p σ w : ℂ) •
            rank1Unitary ((if σ = true then C else -C) * realCoord p.1 w) (rank1Proj p.2)) z u = _
        rw [hdW]
        simp only [W, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          rank1Unitary_unitary _ (rank1Proj_hermitian p.2) (rank1Proj_idem p.2),
          rank1Unitary_deriv _ p.1 (rank1Proj_hermitian p.2) (rank1Proj_idem p.2) z u]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [hterm true, hterm false]
      have hsq_sum : (fun w => amp p true w * amp p true w + amp p false w * amp p false w) =
          fun _ => 1 / (S : ℝ) := by
        funext w
        dsimp only [amp]
        rw [Real.mul_self_sqrt (hrad_pos p true w).le, Real.mul_self_sqrt (hrad_pos p false w).le]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hSne : (S : ℝ) ≠ 0 := ne_of_gt hS_real
        field_simp [hSne]
        ring
      have hderiv_zero : amp p true z * fderiv ℝ (amp p true) z u +
          amp p false z * fderiv ℝ (amp p false) z u = 0 := by
        have h1 : DifferentiableAt ℝ (amp p true) z := (hamp_sm p true).differentiable (by simp) z
        have h2 : DifferentiableAt ℝ (amp p false) z := (hamp_sm p false).differentiable (by simp) z
        have h1sq : DifferentiableAt ℝ (fun w => amp p true w * amp p true w) z := h1.mul h1
        have h2sq : DifferentiableAt ℝ (fun w => amp p false w * amp p false w) z := h2.mul h2
        have hsum_eq : fderiv ℝ (fun w => amp p true w * amp p true w + amp p false w * amp p false w) z = 0 := by
          rw [hsq_sum]
          exact fderiv_const_apply (1 / (S : ℝ))
        rw [fderiv_fun_add h1sq h2sq, fderiv_fun_mul h1 h1, fderiv_fun_mul h2 h2] at hsum_eq
        have hu0 := congrArg (fun L => L u) hsum_eq
        simp at hu0
        linarith
      have hdiff_sq : amp p true z ^ 2 * (C * realCoord p.1 u) +
          amp p false z ^ 2 * (-C * realCoord p.1 u) = g p z * realCoord p.1 u := by
        have h1 := Real.sq_sqrt (hrad_pos p true z).le
        have h2 := Real.sq_sqrt (hrad_pos p false z).le
        dsimp only [amp]
        rw [h1, h2]
        simp only [↓reduceIte, Bool.false_eq_true]
        have hSne : (S : ℝ) ≠ 0 := ne_of_gt hS_real
        have hCne : C ≠ 0 := ne_of_gt hC_pos
        field_simp [hSne, hCne]
        ring
      have hcomb : (((amp p true z * fderiv ℝ (amp p true) z u : ℝ) : ℂ) • (1 : Mat r) +
          ((amp p true z ^ 2 * (C * realCoord p.1 u) : ℝ) : ℂ) • (Complex.I • rank1Proj p.2)) +
          (((amp p false z * fderiv ℝ (amp p false) z u : ℝ) : ℂ) • (1 : Mat r) +
          ((amp p false z ^ 2 * (-C * realCoord p.1 u) : ℝ) : ℂ) • (Complex.I • rank1Proj p.2)) =
          (((amp p true z * fderiv ℝ (amp p true) z u +
            amp p false z * fderiv ℝ (amp p false) z u : ℝ) : ℂ)) • (1 : Mat r) +
          (((amp p true z ^ 2 * (C * realCoord p.1 u) +
            amp p false z ^ 2 * (-C * realCoord p.1 u) : ℝ) : ℂ)) • (Complex.I • rank1Proj p.2) := by
        push_cast
        simp only [add_smul]
        abel
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hcomb, hderiv_zero, hdiff_sq, Complex.ofReal_zero, zero_smul, zero_add]
    calc
      ∑ α : LocalIdx n r, (W α z)ᴴ * matDeriv (W α) z u
          = ∑ l : Fin n × Bool, ∑ s : BasisIdx r,
              ((W (l, s, true) z)ᴴ * matDeriv (W (l, s, true)) z u +
               (W (l, s, false) z)ᴴ * matDeriv (W (l, s, false)) z u) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun s _ => ?_
            exact Fintype.sum_bool _
      _ = ∑ l : Fin n × Bool, ∑ s : BasisIdx r,
            ((g (l, s) z * realCoord l u : ℝ) : ℂ) • (Complex.I • rank1Proj s) := by
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => hpair (l, s)
      _ = ∑ l : Fin n × Bool, (realCoord l u : ℂ) • M l z := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [skew_expand (hM_skew l z hzU), Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [g, hzU, ↓reduceIte, hχ1, one_mul, smul_smul]
            congr 1
            push_cast; ring

/-! ## Section 4: Smooth bump pairs, Hermitian metric, and local Cholesky connection forms -/

namespace GlobalBuild

lemma matDeriv_real_linear {n p q : ℕ} (M : E n → Matrix (Fin p) (Fin q) ℂ) (z u : E n) :
    matDeriv M z u = ∑ l : Fin n × Bool, (realCoord l u : ℂ) • matDeriv M z (realBasis l) := by
  ext i j
  simp only [matDeriv_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [realCoord_expand u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Complex.real_smul]

lemma delMat_real_linear {n r : ℕ} (H : E n → Mat r) (z u : E n) :
    delMat H z u = ∑ l : Fin n × Bool, (realCoord l u : ℂ) • delMat H z (realBasis l) := by
  ext i j
  simp only [delMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h1 : matDeriv H z u i j =
      ∑ l : Fin n × Bool, (realCoord l u : ℂ) * matDeriv H z (realBasis l) i j := by
    simpa [Matrix.sum_apply, Matrix.smul_apply] using
      congrFun (congrFun (matDeriv_real_linear H z u) i) j
  have h2 : matDeriv H z (Complex.I • u) i j =
      ∑ l : Fin n × Bool, (realCoord l u : ℂ) * matDeriv H z (Complex.I • realBasis l) i j := by
    have hIu : Complex.I • u = ∑ l : Fin n × Bool, realCoord l u • (Complex.I • realBasis l) := by
      conv_lhs => rw [realCoord_expand u]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_comm]
    simp only [matDeriv_apply]
    conv_lhs => rw [hIu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Complex.real_smul]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Smooth nested bump pair `(f, χ)` on an open neighborhood `U` of `z₀` in `E n`:
`f z₀ = 1`, both have compact support in `U`, and `χ = 1` on `tsupport f`. -/
lemma nested_bump {n : ℕ} {U : Set (E n)} (hU : IsOpen U) {z₀ : E n} (hz₀ : z₀ ∈ U) :
    ∃ f χ : E n → ℝ,
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport f ∧ HasCompactSupport χ ∧
      tsupport f ⊆ U ∧ tsupport χ ⊆ U ∧
      f z₀ = 1 ∧ ∀ z ∈ tsupport f, χ z = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let sqD : E n → ℝ := fun z => ∑ j : Fin n, ((z j - z₀ j).re ^ 2 + (z j - z₀ j).im ^ 2)
  have hsqD_sm : ContDiff ℝ ∞ sqD := by
    refine ContDiff.sum fun j _ => ?_
    have hsub : ContDiff ℝ ∞ (fun z : E n => z j - z₀ j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff.sub contDiff_const
    exact ((Complex.reCLM.contDiff.comp hsub).pow 2).add ((Complex.imCLM.contDiff.comp hsub).pow 2)
  have hsqD_zero : sqD z₀ = 0 := by simp [sqD]
  have hsqD_nonneg : ∀ z, 0 ≤ sqD z := fun z =>
    Finset.sum_nonneg fun j _ => by positivity
  have hdist_le : ∀ z, dist z z₀ ^ 2 ≤ sqD z := by
    intro z
    rw [dist_eq_norm]
    have hnorm : ‖z - z₀‖ ≤ Real.sqrt (sqD z) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      have hj : ‖(z - z₀) j‖ ^ 2 ≤ sqD z := by
        have h1 : ‖(z - z₀) j‖ ^ 2 = (z j - z₀ j).re ^ 2 + (z j - z₀ j).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [pow_two]
        rw [h1]
        exact Finset.single_le_sum
          (f := fun k : Fin n => (z k - z₀ k).re ^ 2 + (z k - z₀ k).im ^ 2)
          (fun k _ => by positivity) (Finset.mem_univ j)
      have h2 := Real.sqrt_le_sqrt hj
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    calc
      ‖z - z₀‖ ^ 2 ≤ Real.sqrt (sqD z) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = sqD z := Real.sq_sqrt (hsqD_nonneg z)
  let b1 : ContDiffBump (0 : ℝ) := ⟨(r / 4) ^ 2, (r / 3) ^ 2, by positivity, by nlinarith⟩
  let b2 : ContDiffBump (0 : ℝ) := ⟨(r / 3) ^ 2, (r / 2) ^ 2, by positivity, by nlinarith⟩
  let f : E n → ℝ := fun z => b1 (sqD z)
  let χ : E n → ℝ := fun z => b2 (sqD z)
  have hf_sm : ContDiff ℝ ∞ f := b1.contDiff.comp hsqD_sm
  have hχ_sm : ContDiff ℝ ∞ χ := b2.contDiff.comp hsqD_sm
  let K1 : Set (E n) := {z | sqD z ≤ (r / 3) ^ 2}
  let K2 : Set (E n) := {z | sqD z ≤ (r / 2) ^ 2}
  have hK1_closed : IsClosed K1 := isClosed_le hsqD_sm.continuous continuous_const
  have hK2_closed : IsClosed K2 := isClosed_le hsqD_sm.continuous continuous_const
  have hK1_ball : K1 ⊆ closedBall z₀ (r / 3) := by
    intro z hz
    rw [mem_closedBall]
    have hsq : dist z z₀ ^ 2 ≤ (r / 3) ^ 2 := (hdist_le z).trans hz
    nlinarith [dist_nonneg (x := z) (y := z₀)]
  have hK2_ball : K2 ⊆ closedBall z₀ (r / 2) := by
    intro z hz
    rw [mem_closedBall]
    have hsq : dist z z₀ ^ 2 ≤ (r / 2) ^ 2 := (hdist_le z).trans hz
    nlinarith [dist_nonneg (x := z) (y := z₀)]
  have hK1_sub : K1 ⊆ U :=
    (hK1_ball.trans (closedBall_subset_ball (by linarith : r / 3 < r))).trans hball
  have hK2_sub : K2 ⊆ U :=
    (hK2_ball.trans (closedBall_subset_ball (by linarith : r / 2 < r))).trans hball
  have hf_tsupp : tsupport f ⊆ K1 := by
    refine closure_minimal (fun z hz => ?_) hK1_closed
    by_contra hnot
    have hlt : (r / 3) ^ 2 < sqD z := lt_of_not_ge hnot
    have h0 : f z = 0 := b1.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsqD_nonneg z)]
      exact hlt.le)
    exact hz h0
  have hχ_tsupp : tsupport χ ⊆ K2 := by
    refine closure_minimal (fun z hz => ?_) hK2_closed
    by_contra hnot
    have hlt : (r / 2) ^ 2 < sqD z := lt_of_not_ge hnot
    have h0 : χ z = 0 := b2.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsqD_nonneg z)]
      exact hlt.le)
    exact hz h0
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall z₀ (r / 3)) fun z hz => by
      by_contra hne
      exact hz (hK1_ball (hf_tsupp (subset_tsupport f hne)))
  have hχ_supp : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall z₀ (r / 2)) fun z hz => by
      by_contra hne
      exact hz (hK2_ball (hχ_tsupp (subset_tsupport χ hne)))
  have hf1 : f z₀ = 1 := by
    dsimp only [f]
    rw [hsqD_zero]
    exact b1.one_of_mem_closedBall (by simp [b1]; positivity)
  have hχ1 : ∀ z ∈ tsupport f, χ z = 1 := by
    intro z hz
    have hK : sqD z ≤ (r / 3) ^ 2 := hf_tsupp hz
    dsimp only [χ]
    exact b2.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hsqD_nonneg z)]
      exact hK)
  exact ⟨f, χ, hf_sm, hχ_sm, hf_supp, hχ_supp, hf_tsupp.trans hK1_sub, hχ_tsupp.trans hK2_sub,
    hf1, hχ1⟩

/-- Smooth matrix inverse is `ContDiffOn ℝ ∞` on a set where `det` is a unit. -/
lemma invSmooth_at {n r : ℕ} {U : Set (E n)} {B : E n → Mat r}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) U)
    (hdet : ∀ z ∈ U, IsUnit (B z).det) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z => (B z)⁻¹ i j) U :=
  BundleProjection.invSmooth hB hdet i j

open scoped Classical in
/-- Chart smoothness of a real bump extended by `0` outside `(A i).source`. -/
lemma chart_bump_smooth {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Atlas n X} (ha : ComplexAtlas A) (i : X)
    {f : E n → ℝ} (hf_sm : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ (A i).target) :
    let ψ : X → ℝ := fun x => if x ∈ (A i).source then f (A i x) else 0
    Continuous ψ ∧
    IsClosed ((A i).symm '' tsupport f) ∧
    (∀ x, ψ x ≠ 0 → x ∈ (A i).symm '' tsupport f) ∧
    (∀ j : X, ContDiffOn ℝ ∞ (fun z => ψ ((A j).symm z)) (A j).target) := by
  intro ψ
  let K : Set X := (A i).symm '' tsupport f
  have hK : IsClosed K :=
    (IsCompact.image_of_continuousOn hf_supp ((A i).continuousOn_symm.mono hf_sub)).isClosed
  have hK_sub : K ⊆ (A i).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (A i).map_target (hf_sub hz)
  have hψ_supp : ∀ x, ψ x ≠ 0 → x ∈ K := by
    intro x hx
    by_cases h : x ∈ (A i).source
    · refine ⟨A i x, subset_tsupport f ?_, (A i).left_inv h⟩
      intro he
      exact hx (by simp [ψ, h, he])
    · exact False.elim (hx (if_neg h))
  refine ⟨?_, hK, hψ_supp, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · apply (hf_sm.continuous.continuousAt.comp ((A i).continuousAt (hK_sub hx))).congr
      filter_upwards [(A i).open_source.mem_nhds (hK_sub hx)] with y hy
      exact (if_pos hy).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact (not_ne_iff.mp (mt (hψ_supp y) hy)).symm
  · intro j z hz
    apply ContDiffAt.contDiffWithinAt
    have ht := (A j).continuousAt_symm hz
    by_cases hx : (A j).symm z ∈ K
    · have h1 := ht.eventually ((A i).open_source.eventually_mem (hK_sub hx))
      have h2 := (A j).open_target.eventually_mem hz
      have hT : ContDiffAt ℝ ∞ (fun w => A i ((A j).symm w)) z := by
        apply HolomorphicSmooth.vector
        filter_upwards [h1, h2] with w hw hw'
        simpa only [(A j).right_inv hw'] using ha.2 j i _ ((A j).map_target hw') hw
      exact (hf_sm.contDiffAt.comp z hT).congr_of_eventuallyEq
        (h1.mono fun w hw => by simp [ψ, hw])
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((ht.eventually (hK.isOpen_compl.eventually_mem hx)).mono fun w hw =>
          not_ne_iff.mp (mt (hψ_supp _) hw))

/-! ## Section 5: Global Narasimhan–Ramanan construction for `OMA.R_mo_245543_R2.H1` -/

theorem prove_H1 : OMA.R_mo_245543_R2.H1 := by
  classical
  intro n r hn hr X _ _ _ _ A ha G hg
  have hn_pos : 0 < n := by omega
  have hr_pos : 0 < r := by omega
  -- Step 1: Nested smooth bumps `(f_i, χ_i)` on every chart `i : X`
  have hbump : ∀ i : X, ∃ f χ : E n → ℝ,
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport f ∧ HasCompactSupport χ ∧
      tsupport f ⊆ (A i).target ∧ tsupport χ ⊆ (A i).target ∧
      f (A i i) = 1 ∧ ∀ z ∈ tsupport f, χ z = 1 :=
    fun i => nested_bump (A i).open_target ((A i).map_source (ha.1 i))
  choose f χ hf_sm hχ_sm hf_supp hχ_supp hf_sub hχ_sub hf1 hχ1 using hbump
  let ψ : X → X → ℝ := fun i x => if x ∈ (A i).source then f i (A i x) else 0
  let K : X → Set X := fun i => (A i).symm '' tsupport (f i)
  have hψ_props : ∀ i : X,
      Continuous (ψ i) ∧ IsClosed (K i) ∧
      (∀ x, ψ i x ≠ 0 → x ∈ K i) ∧
      (∀ j : X, ContDiffOn ℝ ∞ (fun z => ψ i ((A j).symm z)) (A j).target) :=
    fun i => chart_bump_smooth ha i (hf_sm i) (hf_supp i) (hf_sub i)
  have hK_sub : ∀ i : X, K i ⊆ (A i).source := by
    rintro i _ ⟨z, hz, rfl⟩
    exact (A i).map_target (hf_sub i hz)
  have hK_χ1 : ∀ i x, x ∈ K i → χ i (A i x) = 1 := by
    rintro i _ ⟨z, hz, rfl⟩
    rw [(A i).right_inv (hf_sub i hz)]
    exact hχ1 i z hz
  -- Finite subcover `t : Finset X`
  let U : X → Set X := fun i => {x | ψ i x ≠ 0}
  have hU_open : ∀ i, IsOpen (U i) := fun i => isOpen_ne_fun (hψ_props i).1 continuous_const
  have hcov : (univ : Set X) ⊆ ⋃ i, U i := fun x _ =>
    mem_iUnion.mpr ⟨x, by show ψ x x ≠ 0; simp [ψ, ha.1 x, hf1 x]⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  -- Normalized real partition of unity `φ k x` with `∑ k ∈ t, (φ k x)^2 = 1`
  let S : X → ℝ := fun x => ∑ k ∈ t, (ψ k x) ^ 2
  have hS_pos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    have hpos : 0 < (ψ k x) ^ 2 := sq_pos_of_ne_zero hkx
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun m : X => (ψ m x) ^ 2) (fun m _ => sq_nonneg _) hk)
  let φ : X → X → ℝ := fun k x => ψ k x / Real.sqrt (S x)
  have hφ_sum_sq : ∀ x, ∑ k ∈ t, (φ k x) ^ 2 = 1 := by
    intro x
    have hSp : 0 < S x := hS_pos x
    have hterm : ∀ k ∈ t, (φ k x) ^ 2 = (ψ k x) ^ 2 / S x := fun k _ => by
      dsimp only [φ]
      rw [div_pow, Real.sq_sqrt hSp.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self (ne_of_gt hSp)]
  have hφ_supp : ∀ k x, φ k x ≠ 0 → x ∈ K k := by
    intro k x hne
    apply (hψ_props k).2.2.1 x
    intro h0
    exact hne (by simp [φ, h0])
  have hφ_smooth : ∀ k j : X, ContDiffOn ℝ ∞ (fun z => φ k ((A j).symm z)) (A j).target := by
    intro k j
    have hS_sm : ContDiffOn ℝ ∞ (fun z => S ((A j).symm z)) (A j).target :=
      ContDiffOn.sum fun m _ => ((hψ_props m).2.2.2 j).pow 2
    have hsqrt_sm : ContDiffOn ℝ ∞ (fun z => Real.sqrt (S ((A j).symm z))) (A j).target := by
      intro z hz
      exact (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt (hS_pos _))).contDiffWithinAt.comp z
        (hS_sm z hz) (Set.mapsTo_univ _ _)
    exact ((hψ_props k).2.2.2 j).div hsqrt_sm fun z _ => ne_of_gt (Real.sqrt_pos.mpr (hS_pos _))
  -- Step 2: Smooth Hermitian metric `h i x = ∑ k ∈ t, (φ k x)^2 • (G i k x)ᴴ * G i k x`
  let h : X → X → Mat r := fun i x =>
    ∑ k ∈ t, (((φ k x) ^ 2 : ℝ) : ℂ) • ((G i k x)ᴴ * G i k x)
  have h_trans : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      (G i j x)ᴴ * h j x * G i j x = h i x := by
    intro i j x hi hj
    simp only [h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hφ0 : φ k x = 0
    · simp [hφ0]
    · have hk : x ∈ (A k).source := hK_sub k (hφ_supp k x hφ0)
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hcoc : G j k x * G i j x = G i k x := hg.2.1 i j k x hi hj hk
      calc (G i j x)ᴴ * ((G j k x)ᴴ * G j k x) * G i j x
          = ((G i j x)ᴴ * (G j k x)ᴴ) * (G j k x * G i j x) := by simp only [Matrix.mul_assoc]
        _ = (G j k x * G i j x)ᴴ * (G j k x * G i j x) := by rw [Matrix.conjTranspose_mul]
        _ = (G i k x)ᴴ * G i k x := by rw [hcoc]
  have h_posDef : ∀ i x, x ∈ (A i).source → IsPosDefMat (h i x) := by
    intro i x hi
    constructor
    · unfold Matrix.IsHermitian
      simp only [h, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · intro v hv
      have hterm : ∀ k ∈ t,
          (star v ⬝ᵥ ((((φ k x) ^ 2 : ℝ) : ℂ) • ((G i k x)ᴴ * G i k x)).mulVec v).re =
          (φ k x) ^ 2 * ∑ a : Fin r, ‖(G i k x).mulVec v a‖ ^ 2 := by
        intro k _
        have h1 : star v ⬝ᵥ ((((φ k x) ^ 2 : ℝ) : ℂ) • ((G i k x)ᴴ * G i k x)).mulVec v =
            (((φ k x) ^ 2 : ℝ) : ℂ) * ∑ a : Fin r, star ((G i k x).mulVec v a) * (G i k x).mulVec v a := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          have hvec : Matrix.vecMul (star v) (G i k x)ᴴ = star ((G i k x).mulVec v) := by
            ext a
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
          rw [hvec]
          rfl
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hre : (star v ⬝ᵥ (h i x).mulVec v).re =
          ∑ k ∈ t, (φ k x) ^ 2 * ∑ a : Fin r, ‖(G i k x).mulVec v a‖ ^ 2 := by
        have hsum_mv : (h i x).mulVec v =
            ∑ k ∈ t, ((((φ k x) ^ 2 : ℝ) : ℂ) • ((G i k x)ᴴ * G i k x)).mulVec v := by
          ext a
          simp only [h, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
          exact Finset.sum_comm
        rw [hsum_mv, dotProduct_sum, Complex.re_sum]
        exact Finset.sum_congr rfl hterm
      rw [hre]
      obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      have hφ_ne : φ k x ≠ 0 := div_ne_zero hkx (ne_of_gt (Real.sqrt_pos.mpr (hS_pos x)))
      have hkx_src : x ∈ (A k).source := hK_sub k (hφ_supp k x hφ_ne)
      have hGv_ne : (G i k x).mulVec v ≠ 0 := by
        intro h0
        have := congrArg (G k i x).mulVec h0
        rw [Matrix.mulVec_mulVec, hg.2.1 i k i x hi hkx_src hi, hg.1 i x hi,
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact hv this
      obtain ⟨a, ha_ne⟩ : ∃ a : Fin r, (G i k x).mulVec v a ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hGv_ne (funext hall)
      have hsum_pos : 0 < ∑ a : Fin r, ‖(G i k x).mulVec v a‖ ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr ha_ne))
          (Finset.single_le_sum (f := fun b : Fin r => ‖(G i k x).mulVec v b‖ ^ 2)
            (fun b _ => sq_nonneg _) (Finset.mem_univ a))
      have hk_pos : 0 < (φ k x) ^ 2 * ∑ a : Fin r, ‖(G i k x).mulVec v a‖ ^ 2 :=
        mul_pos (sq_pos_of_ne_zero hφ_ne) hsum_pos
      exact lt_of_lt_of_le hk_pos (Finset.single_le_sum
        (f := fun m : X => (φ m x) ^ 2 * ∑ a : Fin r, ‖(G i m x).mulVec v a‖ ^ 2)
        (fun m _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => sq_nonneg _)) hk)
  have h_smooth : ∀ i a b, ContDiffOn ℝ ∞ (fun z => h i ((A i).symm z) a b) (A i).target := by
    intro i a b
    simp only [h, Matrix.sum_apply]
    refine ContDiffOn.sum fun k _ => ?_
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have ht_symm := (A i).continuousAt_symm hz
    by_cases hy : (A i).symm z ∈ K k
    · have h1 := ht_symm.eventually ((A k).open_source.eventually_mem (hK_sub k hy))
      have h2 := (A i).open_target.eventually_mem hz
      have hG_sm : ∀ s₁ s₂, ContDiffAt ℝ ∞ (fun w => G i k ((A i).symm w) s₁ s₂) z := by
        intro s₁ s₂
        apply HolomorphicSmooth.scalar
        filter_upwards [h1, h2] with w hw hw'
        simpa only [(A i).right_inv hw'] using hg.2.2 i k _ ((A i).map_target hw') hw s₁ s₂
      have hφ_at : ContDiffAt ℝ ∞ (fun w => (((φ k ((A i).symm w)) ^ 2 : ℝ) : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hφ_smooth k i).pow 2)).contDiffAt
          ((A i).open_target.mem_nhds hz)
      have hprod_at : ContDiffAt ℝ ∞ (fun w => ((G i k ((A i).symm w))ᴴ * G i k ((A i).symm w)) a b) z := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact ContDiffAt.sum fun c _ =>
          (Complex.conjCLE.contDiff.contDiffAt.comp z (hG_sm c a)).mul (hG_sm c b)
      exact hφ_at.mul hprod_at
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((ht_symm.eventually ((hψ_props k).2.1.isOpen_compl.eventually_mem hy)).mono fun w hw => by
          have h0 : φ k ((A i).symm w) = 0 := not_ne_iff.mp (mt (hφ_supp k _) hw)
          simp [h0])
  -- Step 3: Local Cholesky factor `B k` and skew-Hermitian 1-form `M k`, realized by `W k`
  let hk : X → E n → Mat r := fun k z => h k ((A k).symm z)
  let B : X → E n → Mat r := fun k z => chol (hk k z)
  have hB_spec : ∀ k z, z ∈ (A k).target →
      (B k z)ᴴ * B k z = hk k z ∧ IsUnit (B k z).det := fun k z hz =>
    chol_mul_self (hk k z) (h_posDef k ((A k).symm z) ((A k).map_target hz))
  have hB_smooth : ∀ k a b, ContDiffOn ℝ ∞ (fun z => B k z a b) (A k).target := fun k =>
    chol_smooth (h_smooth k) (fun z hz => h_posDef k ((A k).symm z) ((A k).map_target hz))
  let M : X → Fin n × Bool → E n → Mat r := fun k l z =>
    ((B k z)ᴴ)⁻¹ * (delMat (hk k) z (realBasis l) - (B k z)ᴴ * matDeriv (B k) z (realBasis l)) *
      (B k z)⁻¹
  have hM_smooth : ∀ k l a b, ContDiffOn ℝ ∞ (fun z => M k l z a b) (A k).target := by
    intro k l
    have hBh_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => (B k z)ᴴ a b) (A k).target :=
      fun a b => Complex.conjCLE.contDiff.comp_contDiffOn (hB_smooth k b a)
    have hBh_det : ∀ z ∈ (A k).target, IsUnit ((B k z)ᴴ).det := fun z hz => by
      rw [Matrix.det_conjTranspose]
      exact ((hB_spec k z hz).2).map (starRingEnd ℂ)
    have hBinv_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => (B k z)⁻¹ a b) (A k).target :=
      invSmooth_at (hB_smooth k) (fun z hz => (hB_spec k z hz).2)
    have hBhinv_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => ((B k z)ᴴ)⁻¹ a b) (A k).target :=
      invSmooth_at hBh_sm hBh_det
    have hdel_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => delMat (hk k) z (realBasis l) a b) (A k).target := by
      intro a b z hz
      have hhk_at : ∀ i j, ContDiffAt ℝ ∞ (fun w => hk k w i j) z :=
        fun i j => (h_smooth k i j).contDiffAt ((A k).open_target.mem_nhds hz)
      exact (contDiffAt_const.mul ((matDeriv_smooth_entry hhk_at (realBasis l) a b).sub
        (contDiffAt_const.mul (matDeriv_smooth_entry hhk_at (Complex.I • realBasis l) a b)))).contDiffWithinAt
    have hdB_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => matDeriv (B k) z (realBasis l) a b) (A k).target := by
      intro a b z hz
      have hB_at : ∀ i j, ContDiffAt ℝ ∞ (fun w => B k w i j) z :=
        fun i j => (hB_smooth k i j).contDiffAt ((A k).open_target.mem_nhds hz)
      exact (matDeriv_smooth_entry hB_at (realBasis l) a b).contDiffWithinAt
    have hmid_sm : ∀ a b, ContDiffOn ℝ ∞
        (fun z => (delMat (hk k) z (realBasis l) - (B k z)ᴴ * matDeriv (B k) z (realBasis l)) a b)
        (A k).target :=
      fun a b => (hdel_sm a b).sub (BundleProjection.mulSmooth hBh_sm hdB_sm a b)
    exact BundleProjection.mulSmooth (BundleProjection.mulSmooth hBhinv_sm hmid_sm) hBinv_sm
  have hM_skew : ∀ k l, ∀ z ∈ (A k).target, (M k l z)ᴴ = -(M k l z) := by
    intro k l z hz
    let v := realBasis l
    let Xm : Mat r := delMat (hk k) z v - (B k z)ᴴ * matDeriv (B k) z v
    have hhk_diff : ∀ a b, DifferentiableAt ℝ (fun w => hk k w a b) z :=
      fun a b => ((h_smooth k a b).contDiffAt ((A k).open_target.mem_nhds hz)).differentiableAt (by simp)
    have hB_diff : ∀ a b, DifferentiableAt ℝ (fun w => B k w a b) z :=
      fun a b => ((hB_smooth k a b).contDiffAt ((A k).open_target.mem_nhds hz)).differentiableAt (by simp)
    have hBh_diff : ∀ a b, DifferentiableAt ℝ (fun w => (B k w)ᴴ a b) z :=
      fun a b => Complex.conjCLE.differentiableAt.comp z (hB_diff b a)
    have hhk_herm : ∀ᶠ w in 𝓝 z, (hk k w).IsHermitian :=
      ((A k).open_target.eventually_mem hz).mono fun w hw =>
        (h_posDef k ((A k).symm w) ((A k).map_target hw)).1
    have hBB : (fun w => (B k w)ᴴ * B k w) =ᶠ[𝓝 z] hk k :=
      ((A k).open_target.eventually_mem hz).mono fun w hw => (hB_spec k w hw).1
    have hdBB : (matDeriv (B k) z v)ᴴ * B k z + (B k z)ᴴ * matDeriv (B k) z v = matDeriv (hk k) z v := by
      have h1 := matDeriv_congr hBB v
      rw [matDeriv_mul hBh_diff hB_diff v, matDeriv_conjTranspose hB_diff v] at h1
      exact h1
    have hX_skew : Xmᴴ = -Xm := by
      have hadd : Xm + Xmᴴ = 0 := by
        dsimp only [Xm]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hdel := delMat_add_conjTranspose hhk_herm hhk_diff v
        calc
          (delMat (hk k) z v - (B k z)ᴴ * matDeriv (B k) z v) +
              ((delMat (hk k) z v)ᴴ - (matDeriv (B k) z v)ᴴ * B k z)
              = (delMat (hk k) z v + (delMat (hk k) z v)ᴴ) -
                ((matDeriv (B k) z v)ᴴ * B k z + (B k z)ᴴ * matDeriv (B k) z v) := by abel
          _ = matDeriv (hk k) z v - matDeriv (hk k) z v := by rw [hdel, hdBB]
          _ = 0 := sub_self _
      exact eq_neg_of_add_eq_zero_right hadd
    show (((B k z)ᴴ)⁻¹ * Xm * (B k z)⁻¹)ᴴ = -(((B k z)ᴴ)⁻¹ * Xm * (B k z)⁻¹)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_conjTranspose, hX_skew, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc]
  -- Apply `local_unitary_realization` on each chart `k`
  have hrealize : ∀ k : X, ∃ W : LocalIdx n r → E n → Mat r,
      (∀ α a b, ContDiff ℝ ∞ (fun z => W α z a b)) ∧
      (∀ z, ∑ α : LocalIdx n r, (W α z)ᴴ * W α z = 1) ∧
      (∀ z, χ k z = 1 → ∀ u,
        ∑ α : LocalIdx n r, (W α z)ᴴ * matDeriv (W α) z u =
          ∑ l : Fin n × Bool, (realCoord l u : ℂ) • M k l z) :=
    fun k => local_unitary_realization hn_pos hr_pos (A k).open_target
      (hχ_sm k) (hχ_supp k) (hχ_sub k) (M k) (hM_smooth k) (hM_skew k)
  choose W hW_sm hW_unit hW_conn using hrealize
  -- Note: on `{z | χ k z = 1}`, `B kᴴ * (∑ α, Wᴴ dW) * B k + B kᴴ * dB k = ∂(hk k)`
  have hlocal_chern : ∀ k z, χ k z = 1 → ∀ u,
      (B k z)ᴴ * (∑ α : LocalIdx n r, (W k α z)ᴴ * matDeriv (W k α) z u) * B k z +
      (B k z)ᴴ * matDeriv (B k) z u = delMat (hk k) z u := by
    intro k z hχz u
    have hz : z ∈ (A k).target := hχ_sub k (subset_tsupport (χ k) (by simp [hχz]))
    have hBunit : IsUnit (B k z).det := (hB_spec k z hz).2
    have hBhunit : IsUnit ((B k z)ᴴ).det := by
      rw [Matrix.det_conjTranspose]; exact hBunit.map (starRingEnd ℂ)
    rw [hW_conn k z hχz u]
    have hMsum : ∑ l : Fin n × Bool, (realCoord l u : ℂ) • M k l z =
        ((B k z)ᴴ)⁻¹ * (delMat (hk k) z u - (B k z)ᴴ * matDeriv (B k) z u) * (B k z)⁻¹ := by
      calc
        ∑ l : Fin n × Bool, (realCoord l u : ℂ) • M k l z
            = ((B k z)ᴴ)⁻¹ *
                (∑ l : Fin n × Bool, (realCoord l u : ℂ) •
                  (delMat (hk k) z (realBasis l) - (B k z)ᴴ * matDeriv (B k) z (realBasis l))) *
                (B k z)⁻¹ := by
              simp only [M, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((B k z)ᴴ)⁻¹ * (delMat (hk k) z u - (B k z)ᴴ * matDeriv (B k) z u) * (B k z)⁻¹ := by
              congr 2
              simp_rw [smul_sub, Finset.sum_sub_distrib, ← delMat_real_linear]
              congr 1
              rw [matDeriv_real_linear (B k) z u, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by rw [Matrix.mul_smul]
    rw [hMsum]
    calc
      (B k z)ᴴ * (((B k z)ᴴ)⁻¹ * (delMat (hk k) z u - (B k z)ᴴ * matDeriv (B k) z u) * (B k z)⁻¹) * B k z +
          (B k z)ᴴ * matDeriv (B k) z u
          = ((B k z)ᴴ * ((B k z)ᴴ)⁻¹) * (delMat (hk k) z u - (B k z)ᴴ * matDeriv (B k) z u) *
            ((B k z)⁻¹ * B k z) + (B k z)ᴴ * matDeriv (B k) z u := by
              simp only [Matrix.mul_assoc]
      _ = delMat (hk k) z u - (B k z)ᴴ * matDeriv (B k) z u + (B k z)ᴴ * matDeriv (B k) z u := by
            rw [Matrix.mul_nonsing_inv _ hBhunit, Matrix.nonsing_inv_mul _ hBunit,
              Matrix.one_mul, Matrix.mul_one]
      _ = delMat (hk k) z u := sub_add_cancel _ _
  -- Step 4: Global frame `L : X → E n → Matrix (Fin D) (Fin r) ℂ`
  let D : ℕ := Fintype.card (t × LocalIdx n r × Fin r)
  let e : Fin D ≃ (t × LocalIdx n r × Fin r) := (Fintype.equivFin _).symm
  let Lblk : X → X → LocalIdx n r → E n → Mat r := fun i k α z =>
    let y := (A i).symm z
    ((φ k y : ℝ) : ℂ) • (W k α (A k y) * B k (A k y) * G i k y)
  let L : X → E n → Matrix (Fin D) (Fin r) ℂ := fun i z =>
    Matrix.of fun a c => Lblk i (e a).1.1 (e a).2.1 z (e a).2.2 c
  -- Smoothness of each block `Lblk i k α` on `(A i).target`
  have hLblk_smooth : ∀ i k α a c, ContDiffOn ℝ ∞ (fun z => Lblk i k α z a c) (A i).target := by
    intro i k α a c z hz
    apply ContDiffAt.contDiffWithinAt
    have ht_symm := (A i).continuousAt_symm hz
    by_cases hy : (A i).symm z ∈ K k
    · have h1 := ht_symm.eventually ((A k).open_source.eventually_mem (hK_sub k hy))
      have h2 := (A i).open_target.eventually_mem hz
      have hT_sm : ContDiffAt ℝ ∞ (fun w => A k ((A i).symm w)) z := by
        apply HolomorphicSmooth.vector
        filter_upwards [h1, h2] with w hw hw'
        simpa only [(A i).right_inv hw'] using ha.2 i k _ ((A i).map_target hw') hw
      have hG_sm : ∀ s₁ s₂, ContDiffAt ℝ ∞ (fun w => G i k ((A i).symm w) s₁ s₂) z := by
        intro s₁ s₂
        apply HolomorphicSmooth.scalar
        filter_upwards [h1, h2] with w hw hw'
        simpa only [(A i).right_inv hw'] using hg.2.2 i k _ ((A i).map_target hw') hw s₁ s₂
      have hAk_mem : A k ((A i).symm z) ∈ (A k).target := (A k).map_source (hK_sub k hy)
      have hWT_sm : ∀ s₁ s₂, ContDiffAt ℝ ∞ (fun w => W k α (A k ((A i).symm w)) s₁ s₂) z :=
        fun s₁ s₂ => (hW_sm k α s₁ s₂).contDiffAt.comp z hT_sm
      have hBT_sm : ∀ s₁ s₂, ContDiffAt ℝ ∞ (fun w => B k (A k ((A i).symm w)) s₁ s₂) z :=
        fun s₁ s₂ => ContDiffAt.comp (g := fun w => B k w s₁ s₂) z
          ((hB_smooth k s₁ s₂).contDiffAt ((A k).open_target.mem_nhds hAk_mem)) hT_sm
      have hWB_sm : ∀ s₁ s₂, ContDiffAt ℝ ∞
          (fun w => (W k α (A k ((A i).symm w)) * B k (A k ((A i).symm w))) s₁ s₂) z := by
        intro s₁ s₂
        simp only [Matrix.mul_apply]
        exact ContDiffAt.sum fun m _ => (hWT_sm s₁ m).mul (hBT_sm m s₂)
      have hWBG_sm : ContDiffAt ℝ ∞
          (fun w => (W k α (A k ((A i).symm w)) * B k (A k ((A i).symm w)) * G i k ((A i).symm w)) a c) z := by
        simp only [Matrix.mul_apply]
        exact ContDiffAt.sum fun m _ => (hWB_sm a m).mul (hG_sm m c)
      have hφ_at : ContDiffAt ℝ ∞ (fun w => ((φ k ((A i).symm w) : ℝ) : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ_smooth k i)).contDiffAt
          ((A i).open_target.mem_nhds hz)
      exact hφ_at.mul hWBG_sm
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((ht_symm.eventually ((hψ_props k).2.1.isOpen_compl.eventually_mem hy)).mono fun w hw => by
          have h0 : φ k ((A i).symm w) = 0 := not_ne_iff.mp (mt (hφ_supp k _) hw)
          simp [Lblk, h0])
  have hL_smooth : ∀ i a c, ContDiffOn ℝ ∞ (fun z => L i z a c) (A i).target :=
    fun i a c => hLblk_smooth i (e a).1.1 (e a).2.1 (e a).2.2 c
  -- Transition law `L j (A j x) * G i j x = L i (A i x)`
  have hL_trans : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source →
      L j (A j x) * G i j x = L i (A i x) := by
    intro i j x hi hj
    ext a c
    rw [Matrix.mul_apply]
    simp only [L, Lblk, Matrix.of_apply, (A i).left_inv hi, (A j).left_inv hj,
      Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum]
    by_cases hφ0 : φ (e a).1.1 x = 0
    · simp [hφ0]
    · have hk : x ∈ (A (e a).1.1).source := hK_sub _ (hφ_supp _ x hφ0)
      congr 1
      rw [← Matrix.mul_apply]
      have hmat :
          W (e a).1.1 (e a).2.1 (A (e a).1.1 x) *
            (B (e a).1.1 (A (e a).1.1 x) * G j (e a).1.1 x) * G i j x =
          W (e a).1.1 (e a).2.1 (A (e a).1.1 x) *
            (B (e a).1.1 (A (e a).1.1 x) * G i (e a).1.1 x) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hg.2.1 i j _ x hi hj hk]
      exact congrArg (fun M : Mat r => M (e a).2.2 c) hmat
  -- Gram identity `(L i z)ᴴ * L i z = h i ((A i).symm z)` on `(A i).target`
  have hL_gram : ∀ i z, z ∈ (A i).target → (L i z)ᴴ * L i z = h i ((A i).symm z) := by
    intro i z hz
    let y := (A i).symm z
    have hyi : y ∈ (A i).source := (A i).map_target hz
    have hsplit : (L i z)ᴴ * L i z =
        ∑ k : t, ∑ α : LocalIdx n r, (Lblk i k.1 α z)ᴴ * Lblk i k.1 α z := by
      ext a c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply, Matrix.sum_apply]
      rw [Equiv.sum_comp e (fun p : t × LocalIdx n r × Fin r =>
        star (Lblk i p.1.1 p.2.1 z p.2.2 a) * Lblk i p.1.1 p.2.1 z p.2.2 c)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hsplit]
    have hinner : ∀ k : t, ∑ α : LocalIdx n r, (Lblk i k.1 α z)ᴴ * Lblk i k.1 α z =
        (((φ k.1 y) ^ 2 : ℝ) : ℂ) • h i y := by
      intro k
      by_cases hφ0 : φ k.1 y = 0
      · simp [Lblk, y, hφ0]
      · have hky : y ∈ (A k.1).source := hK_sub k.1 (hφ_supp k.1 y hφ0)
        have hAky : A k.1 y ∈ (A k.1).target := (A k.1).map_source hky
        have hterm : ∀ α : LocalIdx n r,
            (Lblk i k.1 α z)ᴴ * Lblk i k.1 α z =
              (((φ k.1 y) ^ 2 : ℝ) : ℂ) •
                ((G i k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ * ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  B k.1 (A k.1 y) * G i k.1 y) := by
          intro α
          simp only [Lblk, y, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          congr 1
          push_cast; ring
        simp_rw [hterm, ← Finset.smul_sum]
        congr 1
        have hsumW : ∑ α : LocalIdx n r,
            (G i k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ * ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
              B k.1 (A k.1 y) * G i k.1 y =
            (G i k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
              (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
              B k.1 (A k.1 y) * G i k.1 y := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        rw [hsumW, hW_unit k.1 (A k.1 y), Matrix.mul_one, Matrix.mul_assoc (G i k.1 y)ᴴ,
          (hB_spec k.1 (A k.1 y) hAky).1]
        simp only [hk, (A k.1).left_inv hky]
        exact h_trans i k.1 y hyi hky
    simp_rw [hinner]
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := t) (f := fun k => (((φ k y) ^ 2 : ℝ) : ℂ) • h i y)]
    rw [← Finset.sum_smul]
    have hsum1 : ∑ k ∈ t, (((φ k y) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hφ_sum_sq y, Complex.ofReal_one]
    rw [hsum1, one_smul]
  -- Full column rank `Function.Injective (L i z).mulVec` on `(A i).target`
  have hL_inj : ∀ i z, z ∈ (A i).target → Function.Injective (L i z).mulVec := by
    intro i z hz u v huv
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : (L i z).mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hpd := h_posDef i ((A i).symm z) ((A i).map_target hz)
    have hpos := hpd.2 (u - v) hne
    rw [← hL_gram i z hz, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero,
      Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  -- Step 5: Chern connection identity `(L x z)ᴴ * matDeriv (L x) z u = delMat (L xᴴ * L x) z u`
  have hL_chern : ∀ x z, z ∈ (A x).target → ∀ u,
      (L x z)ᴴ * matDeriv (L x) z u = delMat (fun w => (L x w)ᴴ * L x w) z u := by
    intro x z hz u
    let y := (A x).symm z
    have hyx : y ∈ (A x).source := (A x).map_target hz
    have hsplit : (L x z)ᴴ * matDeriv (L x) z u =
        ∑ k : t, ∑ α : LocalIdx n r, (Lblk x k.1 α z)ᴴ * matDeriv (Lblk x k.1 α) z u := by
      ext a c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matDeriv_apply, L, Matrix.of_apply,
        Matrix.sum_apply]
      rw [Equiv.sum_comp e (fun p : t × LocalIdx n r × Fin r =>
        star (Lblk x p.1.1 p.2.1 z p.2.2 a) * fderiv ℝ (fun w => Lblk x p.1.1 p.2.1 w p.2.2 c) z u)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hsplit]
    have hinner : ∀ k : t,
        ∑ α : LocalIdx n r, (Lblk x k.1 α z)ᴴ * matDeriv (Lblk x k.1 α) z u =
          ((φ k.1 y * fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u : ℝ) : ℂ) • h x y +
          (((φ k.1 y) ^ 2 : ℝ) : ℂ) • delMat (hk x) z u := by
      intro k
      by_cases hyK : y ∈ K k.1
      · have hky : y ∈ (A k.1).source := hK_sub k.1 hyK
        have hAky : A k.1 y ∈ (A k.1).target := (A k.1).map_source hky
        have hχz : χ k.1 (A k.1 y) = 1 := hK_χ1 k.1 y hyK
        have hAxy : A x y = z := (A x).right_inv hz
        have hT_holo : DifferentiableAt ℂ (fun w => A k.1 ((A x).symm w)) z := by
          simpa only [hAxy] using ha.2 x k.1 y hyx hky
        have hT_diff : DifferentiableAt ℝ (fun w => A k.1 ((A x).symm w)) z :=
          hT_holo.restrictScalars ℝ
        have hG_holo : ∀ s₁ s₂, DifferentiableAt ℂ (fun w => G x k.1 ((A x).symm w) s₁ s₂) z :=
          fun s₁ s₂ => by
            simpa only [hAxy] using hg.2.2 x k.1 y hyx hky s₁ s₂
        have hG_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => G x k.1 ((A x).symm w) s₁ s₂) z :=
          fun s₁ s₂ => (hG_holo s₁ s₂).restrictScalars ℝ
        have hB_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => B k.1 w s₁ s₂) (A k.1 y) :=
          fun s₁ s₂ => ((hB_smooth k.1 s₁ s₂).contDiffAt ((A k.1).open_target.mem_nhds hAky)).differentiableAt (by simp)
        have hBT_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => B k.1 (A k.1 ((A x).symm w)) s₁ s₂) z :=
          fun s₁ s₂ => DifferentiableAt.comp (g := fun w => B k.1 w s₁ s₂) z (hB_diff s₁ s₂) hT_diff
        have hhk_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => hk k.1 w s₁ s₂) (A k.1 y) :=
          fun s₁ s₂ => ((h_smooth k.1 s₁ s₂).contDiffAt ((A k.1).open_target.mem_nhds hAky)).differentiableAt (by simp)
        have hhkT_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => hk k.1 (A k.1 ((A x).symm w)) s₁ s₂) z :=
          fun s₁ s₂ => DifferentiableAt.comp (g := fun w => hk k.1 w s₁ s₂) z (hhk_diff s₁ s₂) hT_diff
        have hφ_diff : DifferentiableAt ℝ (fun w => φ k.1 ((A x).symm w)) z :=
          ((hφ_smooth k.1 x).contDiffAt ((A x).open_target.mem_nhds hz)).differentiableAt (by simp)
        let T : E n → E n := fun w => A k.1 ((A x).symm w)
        let u' : E n := fderiv ℝ T z u
        have hterm : ∀ α : LocalIdx n r,
            (Lblk x k.1 α z)ᴴ * matDeriv (Lblk x k.1 α) z u =
              ((φ k.1 y * fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u : ℝ) : ℂ) •
                ((G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ * ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  B k.1 (A k.1 y) * G x k.1 y) +
              (((φ k.1 y) ^ 2 : ℝ) : ℂ) •
                ((G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  ((W k.1 α (A k.1 y))ᴴ * matDeriv (W k.1 α) (A k.1 y) u') *
                  B k.1 (A k.1 y) * G x k.1 y +
                 (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  matDeriv (B k.1) (A k.1 y) u' * G x k.1 y +
                 (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u) := by
          intro α
          have hW_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => W k.1 α w s₁ s₂) (A k.1 y) :=
            fun s₁ s₂ => (hW_sm k.1 α s₁ s₂).differentiable (by simp) _
          have hWT_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => W k.1 α (T w) s₁ s₂) z :=
            fun s₁ s₂ => DifferentiableAt.comp (g := fun w => W k.1 α w s₁ s₂) z (hW_diff s₁ s₂) hT_diff
          have hWB_diff : ∀ s₁ s₂, DifferentiableAt ℝ (fun w => (W k.1 α (T w) * B k.1 (T w)) s₁ s₂) z := by
            intro s₁ s₂; simp only [Matrix.mul_apply]
            exact DifferentiableAt.fun_sum fun m _ => (hWT_diff s₁ m).mul (hBT_diff m s₂)
          have hWBG_diff : ∀ s₁ s₂, DifferentiableAt ℝ
              (fun w => (W k.1 α (T w) * B k.1 (T w) * G x k.1 ((A x).symm w)) s₁ s₂) z := by
            intro s₁ s₂; simp only [Matrix.mul_apply]
            exact DifferentiableAt.fun_sum fun m _ => (hWB_diff s₁ m).mul (hG_diff m s₂)
          have hdL : matDeriv (Lblk x k.1 α) z u =
              ((fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u : ℝ) : ℂ) •
                (W k.1 α (A k.1 y) * B k.1 (A k.1 y) * G x k.1 y) +
              ((φ k.1 y : ℝ) : ℂ) •
                (matDeriv (W k.1 α) (A k.1 y) u' * B k.1 (A k.1 y) * G x k.1 y +
                 W k.1 α (A k.1 y) * matDeriv (B k.1) (A k.1 y) u' * G x k.1 y +
                 W k.1 α (A k.1 y) * B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u) := by
            change matDeriv (fun w => ((φ k.1 ((A x).symm w) : ℝ) : ℂ) •
              (W k.1 α (T w) * B k.1 (T w) * G x k.1 ((A x).symm w))) z u = _
            rw [matDeriv_smul_real hφ_diff hWBG_diff u,
              matDeriv_mul hWB_diff hG_diff u,
              matDeriv_mul hWT_diff hBT_diff u,
              matDeriv_comp hT_diff hW_diff u,
              matDeriv_comp hT_diff hB_diff u]
            simp only [Matrix.add_mul, T, y, u']
          rw [hdL]
          have h1 : (((fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u : ℝ) : ℂ) *
              ((φ k.1 y : ℝ) : ℂ)) =
              ((φ k.1 y * fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u : ℝ) : ℂ) := by
            push_cast; ring
          have h2 : (((φ k.1 y : ℝ) : ℂ) * ((φ k.1 y : ℝ) : ℂ)) =
              (((φ k.1 y) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          simp only [Lblk, y, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
            Matrix.conjTranspose_mul, Matrix.mul_assoc, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
        have hpart1 : ∑ α : LocalIdx n r,
            (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ * ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
              B k.1 (A k.1 y) * G x k.1 y = h x y := by
          have hs : ∑ α : LocalIdx n r,
              (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ * ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                B k.1 (A k.1 y) * G x k.1 y =
              (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                B k.1 (A k.1 y) * G x k.1 y := by
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [hs, hW_unit k.1 (A k.1 y), Matrix.mul_one, Matrix.mul_assoc (G x k.1 y)ᴴ,
            (hB_spec k.1 (A k.1 y) hAky).1]
          simp only [hk, (A k.1).left_inv hky]
          exact h_trans x k.1 y hyx hky
        have hpart2 : ∑ α : LocalIdx n r,
            ((G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
              ((W k.1 α (A k.1 y))ᴴ * matDeriv (W k.1 α) (A k.1 y) u') *
              B k.1 (A k.1 y) * G x k.1 y +
             (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
              ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
              matDeriv (B k.1) (A k.1 y) u' * G x k.1 y +
             (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
              ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
              B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u) =
            delMat (hk x) z u := by
          simp_rw [Finset.sum_add_distrib]
          have hs1 : ∑ α : LocalIdx n r,
              (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                ((W k.1 α (A k.1 y))ᴴ * matDeriv (W k.1 α) (A k.1 y) u') *
                B k.1 (A k.1 y) * G x k.1 y =
              (G x k.1 y)ᴴ * ((B k.1 (A k.1 y))ᴴ *
                (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * matDeriv (W k.1 α) (A k.1 y) u') *
                B k.1 (A k.1 y)) * G x k.1 y := by
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          have hs2 : ∑ α : LocalIdx n r,
              (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                matDeriv (B k.1) (A k.1 y) u' * G x k.1 y =
              (G x k.1 y)ᴴ * ((B k.1 (A k.1 y))ᴴ * matDeriv (B k.1) (A k.1 y) u') * G x k.1 y := by
            have : ∑ α : LocalIdx n r,
                (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  matDeriv (B k.1) (A k.1 y) u' * G x k.1 y =
                (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  matDeriv (B k.1) (A k.1 y) u' * G x k.1 y := by
              simp only [Finset.mul_sum, Finset.sum_mul]
            rw [this, hW_unit k.1 (A k.1 y), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
          have hs3 : ∑ α : LocalIdx n r,
              (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u =
              (G x k.1 y)ᴴ * hk k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u := by
            have : ∑ α : LocalIdx n r,
                (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  ((W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u =
                (G x k.1 y)ᴴ * (B k.1 (A k.1 y))ᴴ *
                  (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * W k.1 α (A k.1 y)) *
                  B k.1 (A k.1 y) * matDeriv (fun w => G x k.1 ((A x).symm w)) z u := by
              simp only [Finset.mul_sum, Finset.sum_mul]
            rw [this, hW_unit k.1 (A k.1 y), Matrix.mul_one, Matrix.mul_assoc (G x k.1 y)ᴴ,
              (hB_spec k.1 (A k.1 y) hAky).1]
          rw [hs1, hs2, hs3]
          have hcomb :
              (G x k.1 y)ᴴ * ((B k.1 (A k.1 y))ᴴ *
                (∑ α : LocalIdx n r, (W k.1 α (A k.1 y))ᴴ * matDeriv (W k.1 α) (A k.1 y) u') *
                B k.1 (A k.1 y)) * G x k.1 y +
              (G x k.1 y)ᴴ * ((B k.1 (A k.1 y))ᴴ * matDeriv (B k.1) (A k.1 y) u') * G x k.1 y =
              (G x k.1 y)ᴴ * delMat (hk k.1) (A k.1 y) u' * G x k.1 y := by
            rw [← Matrix.add_mul, ← Matrix.mul_add, hlocal_chern k.1 (A k.1 y) hχz u']
          rw [hcomb]
          have hdel_T : delMat (hk k.1) (A k.1 y) u' = delMat (fun w => hk k.1 (T w)) z u :=
            (delMat_comp_holo hT_holo hhk_diff u).symm
          rw [hdel_T]
          have hdel_conj := delMat_conj_holo hG_holo hhkT_diff u
          rw [← hdel_conj]
          -- On a neighborhood of `z`, `(G x k.1 w)ᴴ * hk k.1 (T w) * G x k.1 w = hk x w`
          have hev_eq : (fun w => (G x k.1 ((A x).symm w))ᴴ * hk k.1 (T w) * G x k.1 ((A x).symm w)) =ᶠ[𝓝 z]
              hk x := by
            have h1 := ((A x).continuousAt_symm hz).eventually ((A k.1).open_source.eventually_mem hky)
            have h2 := (A x).open_target.eventually_mem hz
            filter_upwards [h1, h2] with w hw hw'
            simp only [hk, T, (A k.1).left_inv hw]
            exact h_trans x k.1 ((A x).symm w) ((A x).map_target hw') hw
          unfold delMat
          rw [matDeriv_congr hev_eq u, matDeriv_congr hev_eq (Complex.I • u)]
        rw [hpart1, hpart2]
      · -- Outside closed `K k.1`, `φ k.1 = 0` on a neighborhood of `z`
        have hzero_ev : (fun w => φ k.1 ((A x).symm w)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [((A x).continuousAt_symm hz).eventually
            ((hψ_props k.1).2.1.isOpen_compl.eventually_mem hyK)] with w hw
          exact not_ne_iff.mp (mt (hφ_supp k.1 _) hw)
        have hφ0 : φ k.1 y = 0 := hzero_ev.self_of_nhds
        have hdφ0 : fderiv ℝ (fun w => φ k.1 ((A x).symm w)) z u = 0 := by
          rw [hzero_ev.fderiv_eq, fderiv_const_apply]
          rfl
        simp [Lblk, y, hφ0, hdφ0]
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (s := t) (f := fun k =>
        ((φ k y * fderiv ℝ (fun w => φ k ((A x).symm w)) z u : ℝ) : ℂ) • h x y),
      Finset.sum_attach (s := t) (f := fun k =>
        (((φ k y) ^ 2 : ℝ) : ℂ) • delMat (hk x) z u),
      ← Finset.sum_smul, ← Finset.sum_smul]
    -- Show `∑ k ∈ t, φ k y * fderiv (φ k ∘ A x⁻¹) z u = 0` since `∑ k ∈ t, (φ k ∘ A x⁻¹)^2 = 1`
    have hsum_dφ : ∑ k ∈ t, φ k y * fderiv ℝ (fun w => φ k ((A x).symm w)) z u = 0 := by
      have hconst : (fun w => ∑ k ∈ t, φ k ((A x).symm w) * φ k ((A x).symm w)) = fun _ => (1 : ℝ) := by
        funext w
        simpa only [pow_two] using hφ_sum_sq ((A x).symm w)
      have hdiff_k : ∀ k ∈ t, DifferentiableAt ℝ (fun w => φ k ((A x).symm w)) z :=
        fun k _ => ((hφ_smooth k x).contDiffAt ((A x).open_target.mem_nhds hz)).differentiableAt (by simp)
      have h0 : fderiv ℝ (fun w => ∑ k ∈ t, φ k ((A x).symm w) * φ k ((A x).symm w)) z = 0 := by
        rw [hconst]; exact fderiv_const_apply (1 : ℝ)
      rw [fderiv_fun_sum (fun k hk => (hdiff_k k hk).fun_mul (hdiff_k k hk))] at h0
      have hu0 := congrArg (fun F => F u) h0
      rw [_root_.sum_apply] at hu0
      have hterm : ∀ k ∈ t,
          fderiv ℝ (fun w => φ k ((A x).symm w) * φ k ((A x).symm w)) z u =
            2 * (φ k y * fderiv ℝ (fun w => φ k ((A x).symm w)) z u) := by
        intro k hk
        rw [fderiv_fun_mul (hdiff_k k hk) (hdiff_k k hk)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, y]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hu0
      simp only [_root_.zero_apply] at hu0
      linarith
    have hsum_dφ_c : ∑ k ∈ t, ((φ k y * fderiv ℝ (fun w => φ k ((A x).symm w)) z u : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hsum_dφ, Complex.ofReal_zero]
    have hsum_φ2_c : ∑ k ∈ t, (((φ k y) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hφ_sum_sq y, Complex.ofReal_one]
    rw [hsum_dφ_c, hsum_φ2_c, zero_smul, zero_add, one_smul]
    have hgram_ev : (fun w => (L x w)ᴴ * L x w) =ᶠ[𝓝 z] hk x :=
      ((A x).open_target.eventually_mem hz).mono fun w hw => hL_gram x w hw
    unfold delMat
    rw [matDeriv_congr hgram_ev u, matDeriv_congr hgram_ev (Complex.I • u)]
  -- Step 6: Define `P x` and conclude `Projection A G P` and type `(1, 1)` curvature
  let Q : X → E n → Mat D := fun i z => L i z * ((L i z)ᴴ * L i z)⁻¹ * (L i z)ᴴ
  let P : X → Mat D := fun x => Q x (A x x)
  have hP_eq_chart : ∀ i z, z ∈ (A i).target → P ((A i).symm z) = Q i z := by
    intro i z hz
    let y := (A i).symm z
    have hyi : y ∈ (A i).source := (A i).map_target hz
    have heq : Q y (A y y) = Q i (A i y) :=
      BundleProjection.invariant _ _
        (hL_inj y (A y y) ((A y).map_source (ha.1 y)))
        (hL_inj i (A i y) ((A i).map_source hyi))
        (hL_trans i y y hyi (ha.1 y))
        (hL_trans y i y (ha.1 y) hyi)
    simpa only [P, y, (A i).right_inv hz] using heq
  refine ⟨D, P, ⟨L, hL_smooth, ?_, hL_trans, fun x => ?_⟩, fun x a b => ?_⟩
  · intro i a c
    apply (BundleProjection.smooth (hL_smooth i) (hL_inj i) a c).congr
    intro z hz
    exact congrArg (fun M => M a c) (hP_eq_chart i z hz)
  · have hinjx := hL_inj x (A x x) ((A x).map_source (ha.1 x))
    exact ⟨BundleProjection.hermitian _, BundleProjection.idem _ hinjx, hinjx,
      BundleProjection.sameRange _ hinjx⟩
  · have hz₀ : A x x ∈ (A x).target := (A x).map_source (ha.1 x)
    exact curvature_type11_of_chern (ha.1 x)
      (fun i j => (hL_smooth x i j).contDiffAt ((A x).open_target.mem_nhds hz₀))
      (hL_inj x (A x x) hz₀)
      (((A x).open_target.eventually_mem hz₀).mono fun z hz => hP_eq_chart x z hz)
      (((A x).open_target.eventually_mem hz₀).mono fun z hz u => hL_chern x z hz u)
      a b

end GlobalBuild

end

end OMA.Proof_mo_245543_R2_H1

theorem OMA.solution : OMA.R_mo_245543_R2.H1 :=
  OMA.Proof_mo_245543_R2_H1.GlobalBuild.prove_H1
