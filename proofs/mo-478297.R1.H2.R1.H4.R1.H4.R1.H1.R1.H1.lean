import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap
noncomputable section
section MatPart
open Matrix

/-- Conjugation by a unitary matrix, as a linear map. -/
private def AdM {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
  (LinearMap.mulLeft ℂ (u : Matrix (Fin k) (Fin k) ℂ)).comp
    (LinearMap.mulRight ℂ (star (u : Matrix (Fin k) (Fin k) ℂ)))

private lemma AdM_apply {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) (z : Matrix (Fin k) (Fin k) ℂ) :
    AdM u z = (u : Matrix (Fin k) (Fin k) ℂ) * (z * star (u : Matrix (Fin k) (Fin k) ℂ)) := rfl

private def AA (k : ℕ) : Submodule ℂ (Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)) :=
  Submodule.span ℂ (Set.range AdM)

private lemma AdM_mem {k : ℕ} (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u ∈ AA k :=
  Submodule.subset_span ⟨u, rfl⟩

private lemma AA_mul {k : ℕ} {S T : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)} (hS : S ∈ AA k)
    (hT : T ∈ AA k) : S * T ∈ AA k := by
  have h : S * T ∈ AA k * AA k := Submodule.mul_mem_mul hS hT
  rw [AA, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  refine ⟨u * w, ?_⟩
  ext1 z
  change AdM (u * w) z = AdM u (AdM w z)
  simp only [AdM_apply, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

private lemma AA_one {k : ℕ} : (1 : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ)) ∈ AA k := by
  have h := AdM_mem (1 : Matrix.unitaryGroup (Fin k) ℂ)
  have e : AdM (1 : Matrix.unitaryGroup (Fin k) ℂ) = 1 := by
    ext1 z; change AdM _ z = z; simp [AdM_apply]
  rwa [e] at h

private lemma diag_unit {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, d i * star (d i) = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact hd i

private lemma AdM_diag {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, d i * star (d i) = 1)
    (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    AdM ⟨Matrix.diagonal d, diag_unit d hd⟩ z i j = d i * (z i j * star (d j)) := by
  rw [AdM_apply]
  simp [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal]

/-- The diagonal unitary with one entry `I`. -/
private def dI {k : ℕ} (c : Fin k) : Fin k → ℂ := fun i => if i = c then Complex.I else 1

private lemma dI_unit {k : ℕ} (c i : Fin k) : dI c i * star (dI c i) = 1 := by
  unfold dI; split_ifs <;> simp

/-- Row projection without the diagonal entry (`s = 1`), or column projection (`s = -1`). -/
private lemma row_mem {k : ℕ} (c : Fin k) : ∃ R ∈ AA k, ∀ z i j,
    R z i j = if i = c ∧ j ≠ c then z i j else 0 := by
  set X := AdM ⟨Matrix.diagonal (dI c), diag_unit _ (dI_unit c)⟩ with hX
  refine ⟨((1 / ((Complex.I - 1) * (2 * Complex.I)) : ℂ)) • ((X - 1) * (X + Complex.I • 1)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (AA_mul (sub_mem (AdM_mem _) AA_one)
      (add_mem (AdM_mem _) (Submodule.smul_mem _ _ AA_one)))
  · intro z i j
    have h1 : ∀ w : Matrix (Fin k) (Fin k) ℂ, ∀ i j, X w i j = dI c i * (w i j * star (dI c j)) :=
      fun w i j => AdM_diag _ (dI_unit c) w i j
    have hI : (Complex.I - 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    change (1 / ((Complex.I - 1) * (2 * Complex.I)) : ℂ) *
      (X (X z + Complex.I • z) i j - (X z + Complex.I • z) i j) = _
    rw [h1]
    simp only [Matrix.add_apply, Matrix.smul_apply, h1, smul_eq_mul]
    unfold dI
    have h2 := Complex.I_mul_I
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
    · right; linear_combination (z c c * (Complex.I ^ 2 - Complex.I)) * h2
    · field_simp
      linear_combination (-2 * z c j) * h2
    · right; linear_combination (z i c) * 0

private lemma col_mem {k : ℕ} (c : Fin k) : ∃ R ∈ AA k, ∀ z i j,
    R z i j = if i ≠ c ∧ j = c then z i j else 0 := by
  set X := AdM ⟨Matrix.diagonal (dI c), diag_unit _ (dI_unit c)⟩ with hX
  refine ⟨((1 / ((-Complex.I - 1) * (-(2 * Complex.I))) : ℂ)) • ((X - 1) * (X - Complex.I • 1)), ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (AA_mul (sub_mem (AdM_mem _) AA_one)
      (sub_mem (AdM_mem _) (Submodule.smul_mem _ _ AA_one)))
  · intro z i j
    have h1 : ∀ w : Matrix (Fin k) (Fin k) ℂ, ∀ i j, X w i j = dI c i * (w i j * star (dI c j)) :=
      fun w i j => AdM_diag _ (dI_unit c) w i j
    have hI : (-Complex.I - 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    change (1 / ((-Complex.I - 1) * (-(2 * Complex.I))) : ℂ) *
      (X (X z - Complex.I • z) i j - (X z - Complex.I • z) i j) = _
    rw [h1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, h1, smul_eq_mul]
    unfold dI
    have h2 := Complex.I_mul_I
    by_cases hi : i = c <;> by_cases hj : j = c <;> simp [hi, hj]
    · right; linear_combination (z c c * (Complex.I ^ 2 + Complex.I)) * h2
    · field_simp
      first
        | linear_combination (2 * z i c) * h2
        | linear_combination (-2 * z i c) * h2
        | linear_combination (z i c) * h2
        | linear_combination (-z i c) * h2
        | linear_combination (2 * z i c * (Complex.I + 1)) * h2
        | linear_combination (-2 * z i c * (Complex.I + 1)) * h2
        | linear_combination (z i c * (Complex.I + 1)) * h2
        | linear_combination (-z i c * (Complex.I + 1)) * h2

/-- The operators `z ↦ z p q • x` that belong to the span. -/
private def RK {k : ℕ} (p q : Fin k) (x : Matrix (Fin k) (Fin k) ℂ) :
    Module.End ℂ (Matrix (Fin k) (Fin k) ℂ) where
  toFun z := z p q • x
  map_add' a b := by simp [add_smul]
  map_smul' a b := by simp [mul_smul]

private lemma RK_ad {k : ℕ} (p q : Fin k) (x : Matrix (Fin k) (Fin k) ℂ)
    (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u * RK p q x = RK p q (AdM u x) := by
  ext1 z
  change AdM u (z p q • x) = z p q • AdM u x
  rw [map_smul]

private def QQ {k : ℕ} (p q : Fin k) : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ) where
  carrier := {x | RK p q x ∈ AA k}
  add_mem' {a b} ha hb := by
    have e : RK p q (a + b) = RK p q a + RK p q b := by
      ext1 z; change z p q • (a + b) = z p q • a + z p q • b; rw [smul_add]
    change RK p q (a + b) ∈ AA k
    rw [e]; exact add_mem ha hb
  zero_mem' := by
    have e : RK p q (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
      ext1 z; change z p q • (0 : Matrix (Fin k) (Fin k) ℂ) = 0; rw [smul_zero]
    change RK p q (0 : Matrix (Fin k) (Fin k) ℂ) ∈ AA k
    rw [e]; exact zero_mem _
  smul_mem' c {a} ha := by
    have e : RK p q (c • a) = c • RK p q a := by
      ext1 z; change z p q • (c • a) = c • (z p q • a); rw [smul_comm]
    change RK p q (c • a) ∈ AA k
    rw [e]; exact Submodule.smul_mem _ _ ha

private lemma QQ_ad {k : ℕ} {p q : Fin k} {x : Matrix (Fin k) (Fin k) ℂ} (hx : x ∈ QQ p q)
    (u : Matrix.unitaryGroup (Fin k) ℂ) : AdM u x ∈ QQ p q := by
  change RK p q (AdM u x) ∈ AA k
  rw [← RK_ad]; exact AA_mul (AdM_mem u) hx

private lemma QQ_pq {k : ℕ} {p q : Fin k} (hpq : p ≠ q) : Matrix.single p q (1 : ℂ) ∈ QQ p q := by
  obtain ⟨R, hR, hR'⟩ := row_mem p
  obtain ⟨S, hS, hS'⟩ := col_mem q
  have e : RK p q (Matrix.single p q (1 : ℂ)) = R * S := by
    ext1 z
    ext i j
    change (z p q • Matrix.single p q (1 : ℂ)) i j = R (S z) i j
    rw [hR', hS', Matrix.smul_apply, Matrix.single_apply]
    by_cases hi : i = p <;> by_cases hj : j = q <;>
      simp [hi, hj, hpq, Ne.symm hpq, eq_comm]
    all_goals (intros; simp_all)
  change RK p q (Matrix.single p q (1 : ℂ)) ∈ AA k
  rw [e]; exact AA_mul hR hS

private lemma perm_unit {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (σ.permMatrix ℂ) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp

private lemma AdM_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    AdM ⟨σ.permMatrix ℂ, perm_unit σ⟩ z i j = z (σ i) (σ j) := by
  rw [AdM_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  rw [Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply, Equiv.toPEquiv_apply,
    Equiv.symm_apply_eq, eq_comm]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (by rw [h]; simp)
  · simp

private lemma QQ_cd {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {c d : Fin k} (hcd : c ≠ d) :
    Matrix.single c d (1 : ℂ) ∈ QQ p q := by
  obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin k), σ c = p ∧ σ d = q := by
    refine ⟨(Equiv.swap c p).trans (Equiv.swap ((Equiv.swap c p) d) q), ?_, ?_⟩
    · have h3 : (Equiv.swap c p) d ≠ p := by
        intro h; apply hcd
        have : (Equiv.swap c p) d = (Equiv.swap c p) c := by rw [h, Equiv.swap_apply_left]
        exact ((Equiv.swap c p).injective this).symm
      simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) hpq
    · simp
  have h3 := QQ_ad (QQ_pq hpq) ⟨σ.permMatrix ℂ, perm_unit σ⟩
  convert h3 using 1
  ext i j
  rw [AdM_perm, Matrix.single_apply, Matrix.single_apply, ← h1, ← h2]
  simp [σ.injective.eq_iff]

/-- A reflection in the plane of two coordinates. -/
private def hv {k : ℕ} (c d : Fin k) : Fin k → ℂ :=
  fun i => if i = c then 1 else if i = d then 2 else 0

private def hh {k : ℕ} (c d : Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  1 - (2 / 5 : ℂ) • Matrix.vecMulVec (hv c d) (hv c d)

private lemma hv_dot {k : ℕ} {c d : Fin k} (hcd : c ≠ d) : hv c d ⬝ᵥ hv c d = 5 := by
  have e : ∀ i, hv c d i * hv c d i = (if i = c then 1 else 0) + (if i = d then 4 else 0) := by
    intro i; unfold hv
    by_cases h1 : i = c
    · subst h1; simp [hcd]
    · by_cases h2 : i = d
      · have h3 : ¬ d = c := Ne.symm hcd
        rw [h2]; simp only [h3, if_false, if_true]; norm_num
      · simp [h1, h2]
  rw [dotProduct]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

private lemma hh_star {k : ℕ} (c d : Fin k) : star (hh c d) = hh c d := by
  ext i j
  rw [Matrix.star_apply]
  simp only [hh, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    smul_eq_mul]
  unfold hv
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    split_ifs <;> simp

private lemma hh_unit {k : ℕ} {c d : Fin k} (hcd : c ≠ d) : hh c d ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, hh_star, hh]
  have h1 : Matrix.vecMulVec (hv c d) (hv c d) * Matrix.vecMulVec (hv c d) (hv c d) =
      (5 : ℂ) • Matrix.vecMulVec (hv c d) (hv c d) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hv_dot hcd]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_smul_comm, h1, smul_smul]
  module

private lemma QQ_diag {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {c d : Fin k} (hcd : c ≠ d) :
    Matrix.single c c (1 : ℂ) - Matrix.single d d 1 ∈ QQ p q := by
  have h1 := QQ_ad (QQ_cd hpq hcd) ⟨hh c d, hh_unit hcd⟩
  have e : AdM ⟨hh c d, hh_unit hcd⟩ (Matrix.single c d (1 : ℂ)) =
      (-12 / 25 : ℂ) • (Matrix.single c c 1 - Matrix.single d d 1) + (-9 / 25 : ℂ) • Matrix.single c d 1
        + (16 / 25 : ℂ) • Matrix.single d c 1 := by
    have h2 : AdM ⟨hh c d, hh_unit hcd⟩ (Matrix.single c d (1 : ℂ)) =
        Matrix.of fun i j => hh c d i c * hh c d d j := by
      rw [AdM_apply]
      simp only [hh_star]
      ext i j
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [Matrix.mul_single_apply_of_ne, hb]
      · simp
    have hdc : ¬ d = c := Ne.symm hcd
    have c1 : ∀ i, hh c d i c = if i = c then 3 / 5 else if i = d then -4 / 5 else 0 := by
      intro i
      simp only [hh, hv, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        smul_eq_mul, if_true]
      split_ifs <;> norm_num
    have c2 : ∀ j, hh c d d j = if j = c then -4 / 5 else if j = d then -3 / 5 else 0 := by
      intro j
      simp only [hh, hv, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        smul_eq_mul, hdc, if_true, if_false, eq_comm (a := d) (b := j)]
      split_ifs <;> first | (norm_num; done) | (exfalso; apply hcd; subst_vars; rfl)
    have c3 : ∀ a b i j : Fin k, Matrix.single a b (1 : ℂ) i j = if i = a then (if j = b then 1 else 0) else 0 := by
      intro a b i j
      rw [Matrix.single_apply]
      by_cases h1 : i = a
      · subst h1
        by_cases h2 : j = b
        · subst h2; simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    rw [h2]
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c1, c2, c3]
    split_ifs <;> first | (norm_num; done) | (exfalso; apply hcd; subst_vars; rfl)
  have h3 := QQ_cd hpq hcd
  have h4 := QQ_cd hpq (Ne.symm hcd)
  rw [e] at h1
  have h5 := Submodule.smul_mem _ (-25 / 12 : ℂ) (sub_mem (sub_mem h1 (Submodule.smul_mem _ (16 / 25 : ℂ) h4))
    (Submodule.smul_mem _ (-9 / 25 : ℂ) h3))
  convert h5 using 1
  module

private lemma QQ_all {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {x : Matrix (Fin k) (Fin k) ℂ}
    (hx : x.trace = 0) : x ∈ QQ p q := by
  have e : x = ∑ i, ∑ j, x i j • (Matrix.single i j (1 : ℂ) - if i = j then Matrix.single p p 1 else 0) := by
    have h1 : ∑ i, ∑ j, x i j • (if i = j then Matrix.single p p (1 : ℂ) else 0) = 0 := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_smul]
      have : ∑ i, x i i = 0 := hx
      rw [this, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [h1, sub_zero]
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hi : i = p
    · subst hi; rw [sub_self]; exact zero_mem _
    · exact QQ_diag hpq hi
  · rw [if_neg hij, sub_zero]; exact QQ_cd hpq hij

private lemma adj_entry {k n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ) (c : Fin n → ℂ)
    (y : Matrix (Fin k) (Fin k) ℂ) (a b : Fin k) :
    (∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y * (u i : Matrix (Fin k) (Fin k) ℂ))) a b =
      (star (∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * Matrix.single a b (1 : ℂ) *
        star (u i : Matrix (Fin k) (Fin k) ℂ))) * y).trace := by
  have h5 : ∀ M : Matrix (Fin k) (Fin k) ℂ, M a b = (star (Matrix.single a b (1 : ℂ)) * M).trace := by
    intro M
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul]
    simp
  refine (h5 _).trans ?_
  rw [Finset.mul_sum, Matrix.trace_sum, star_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  simp only [star_mul, star_star]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Rank one maps as complex combinations of conjugations. -/
private lemma rank_one {k : ℕ} {p q : Fin k} (hpq : p ≠ q) {x : Matrix (Fin k) (Fin k) ℂ}
    (hx : x.trace = 0) : ∃ (n : ℕ) (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ) (c : Fin n → ℂ), 0 < n ∧
      (∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ)) = z p q • x) ∧
      ∀ y : Matrix (Fin k) (Fin k) ℂ, ∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y *
        (u i : Matrix (Fin k) (Fin k) ℂ)) = (star x * y).trace • Matrix.single p q 1 := by
  have h1 : RK p q x ∈ Submodule.span ℂ (Set.range AdM) := QQ_all hpq hx
  obtain ⟨n, c, g, h2⟩ := Submodule.mem_span_set'.mp h1
  choose u hu using fun i => (g i).2
  have h3 : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, c i • ((u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ)) = z p q • x := by
    intro z
    have h4 := congrArg (fun f : Module.End ℂ (Matrix (Fin k) (Fin k) ℂ) => f z) h2
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← hu, AdM_apply] at h4
    simp only [Matrix.mul_assoc]
    exact h4
  have h4 : ∀ y : Matrix (Fin k) (Fin k) ℂ, ∑ i, star (c i) • (star (u i : Matrix (Fin k) (Fin k) ℂ) * y *
        (u i : Matrix (Fin k) (Fin k) ℂ)) = (star x * y).trace • Matrix.single p q 1 := by
    intro y
    ext a b
    rw [adj_entry u c y a b, h3, star_smul, smul_mul_assoc, Matrix.trace_smul, Matrix.smul_apply]
    simp only [Matrix.single_apply, smul_eq_mul]
    by_cases h : a = p ∧ b = q
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]; simp
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]; simp
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have h5 := h3 (Matrix.single p q 1)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.single_apply_same, one_smul] at h5
    refine ⟨1, fun _ => 1, fun _ => 0, one_pos, fun z => ?_, fun y => ?_⟩
    · rw [← h5]; simp
    · rw [← h5]; simp
  · exact ⟨n, u, c, h0, h3, h4⟩

/-- A finite family of unitary matrices whose average is the normalized trace. -/
private lemma avg_trace (k : ℕ) [NeZero k] : ∃ (n : ℕ) (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ), 0 < n ∧
    ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, (u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ) = ((n : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  let ι := (Fin k → Bool) × Fin k
  let sg : Bool → ℂ := fun b => if b then 1 else -1
  have hsg : ∀ b, sg b * star (sg b) = 1 := by intro b; cases b <;> simp [sg]
  let U : ι → Matrix.unitaryGroup (Fin k) ℂ := fun p =>
    ⟨Matrix.diagonal (fun i => sg (p.1 i)), diag_unit _ fun i => hsg _⟩ *
      ⟨(Equiv.addRight p.2).permMatrix ℂ, perm_unit _⟩
  have hU : ∀ (p : ι) (z : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k), ((U p : Matrix (Fin k) (Fin k) ℂ) * z * star (U p : Matrix (Fin k) (Fin k) ℂ)) i j =
      sg (p.1 i) * (z (i + p.2) (j + p.2) * star (sg (p.1 j))) := by
    intro p z i j
    have e : (U p : Matrix (Fin k) (Fin k) ℂ) * z * star (U p : Matrix (Fin k) (Fin k) ℂ) =
        AdM ⟨Matrix.diagonal (fun i => sg (p.1 i)), diag_unit _ fun i => hsg _⟩
          (AdM ⟨(Equiv.addRight p.2).permMatrix ℂ, perm_unit _⟩ z) := by
      simp only [U, AdM_apply, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [e, AdM_diag, AdM_perm]
    · rfl
    · exact fun i => hsg _
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hs : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ p, (U p : Matrix (Fin k) (Fin k) ℂ) * z *
      star (U p : Matrix (Fin k) (Fin k) ℂ) =
      ((Fintype.card ι : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    intro z
    ext i j
    rw [Matrix.sum_apply]
    simp only [hU]
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have e : ∀ p : ι, sg (p.1 i) * (z (i + p.2) (i + p.2) * star (sg (p.1 i))) = z (i + p.2) (i + p.2) := by
        intro p
        calc _ = (sg (p.1 i) * star (sg (p.1 i))) * z (i + p.2) (i + p.2) := by ring
          _ = _ := by rw [hsg, one_mul]
      simp only [e]
      rw [Fintype.sum_prod_type]
      have e2 : ∑ y : Fin k, z (i + y) (i + y) = z.trace :=
        Equiv.sum_comp (Equiv.addLeft i) fun y => z y y
      simp only [e2, Finset.sum_const, Finset.card_univ, ι, Fintype.card_prod, Fintype.card_fin]
      simp only [if_true, smul_eq_mul, nsmul_eq_mul, mul_one]
      push_cast
      field_simp
    · rw [if_neg hij, smul_zero, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun y _ => ?_
      -- flip the sign at `i`
      let fl : (Fin k → Bool) → (Fin k → Bool) := fun f => Function.update f i (!f i)
      have hfl : Function.Involutive fl := by
        intro f; funext l
        by_cases h : l = i
        · subst h; simp [fl]
        · simp [fl, h]
      let P : Equiv.Perm (Fin k → Bool) := Function.Involutive.toPerm fl hfl
      have h1 := Equiv.sum_comp P (fun f : Fin k → Bool =>
        sg (f i) * (z (i + y) (j + y) * star (sg (f j))))
      have h2 : ∀ f : Fin k → Bool, sg ((P f) i) * (z (i + y) (j + y) * star (sg ((P f) j))) =
          -(sg (f i) * (z (i + y) (j + y) * star (sg (f j)))) := by
        intro f
        have h3 : (P f) i = !f i := by simp [P, fl]
        have h4 : (P f) j = f j := by simp [P, fl, Ne.symm hij]
        rw [h3, h4]
        cases f i <;> simp [sg]
      simp only [h2, Finset.sum_neg_distrib] at h1
      have h5 := neg_eq_iff_add_eq_zero.mp h1
      exact add_self_eq_zero.mp h5
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => U (eqv.symm i), Fintype.card_pos, fun z => ?_⟩
  rw [← hs z]
  exact Equiv.sum_comp eqv.symm fun p => (U p : Matrix (Fin k) (Fin k) ℂ) * z *
      star (U p : Matrix (Fin k) (Fin k) ℂ)

private lemma avg_trace_adj {k n : ℕ} (u : Fin n → Matrix.unitaryGroup (Fin k) ℂ)
    (hu : ∀ z : Matrix (Fin k) (Fin k) ℂ, ∑ i, (u i : Matrix (Fin k) (Fin k) ℂ) * z *
        star (u i : Matrix (Fin k) (Fin k) ℂ) = ((n : ℂ) * (z.trace / k)) • (1 : Matrix (Fin k) (Fin k) ℂ))
    {y : Matrix (Fin k) (Fin k) ℂ} (hy : y.trace = 0) :
    ∑ i, star (u i : Matrix (Fin k) (Fin k) ℂ) * y * (u i : Matrix (Fin k) (Fin k) ℂ) = 0 := by
  ext a b
  have h1 := adj_entry u (fun _ => 1) y a b
  simp only [star_one, one_smul] at h1
  rw [h1, hu, star_smul, star_one, smul_mul_assoc, one_mul, Matrix.trace_smul, hy, smul_zero]; rfl

end MatPart


section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)

private lemma Uperp_le_V {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (c : Bool) :
    (US Y Ω c)ᗮ ≤ VS Y Ω c := by
  intro z hz
  have hVc : IsClosed (VS Y Ω c : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VS Y Ω c) := hVc.completeSpace_coe
  set v := (VS Y Ω c).starProjection z with hv
  have hvV : v ∈ VS Y Ω c := Submodule.starProjection_apply_mem _ _
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∃ a ∈ l.head?, a.1 = c
    · exact Submodule.starProjection_inner_eq_zero z _ (wv_mem_V hl h)
    · push_neg at h
      have hu := wv_mem_U hl h
      rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hu),
        inner_eq_zero_symm.mp (U_orth_V hfree hu hvV), sub_zero]
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvV

/-- Slicing: a letter of colour `c` acts on `US c` by its trace, up to orthogonal terms. -/
private lemma slice (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, w⟫_ℂ = ⟪x Ω, Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  set t := (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hx t) (center_zero hΩ x) hu
  have h2 := inner_eq_zero_symm.mp (U_orth_V hfree hw h1)
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, sub_eq_zero] at h2
  rw [h2, ht, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma slice_norm (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u : E} (hu : u ∈ US Y Ω c) : ‖x u‖ = ‖x Ω‖ * ‖u‖ := by
  have h1 := slice hΩ hfree (mul_mem (star_mem hx) hx) hu hu
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjL (star x), adjL (star x), star_star, insq,
    insq, insq] at h1
  have h2 : ‖x u‖ ^ 2 = ‖x Ω‖ ^ 2 * ‖u‖ ^ 2 := by exact_mod_cast h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2


private lemma sl2 (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x x' : E →L[ℂ] E}
    (hx : x ∈ Y c) (hx' : x' ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, x' w⟫_ℂ = ⟪x Ω, x' Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  rw [adjR, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (star_mem hx') hx) hu hw,
    mul_apply_eq_comp, ← adjR]

/-- The word `a 0 d 0 a 1 d 1 ... b Ω`. -/
private def WW (Ω : E) : (k : ℕ) → (Fin k → E →L[ℂ] E) → (Fin k → E →L[ℂ] E) → (E →L[ℂ] E) → E
  | 0, _, _, b => b Ω
  | k + 1, a, d, b => a 0 (d 0 (WW Ω k (fun i => a i.succ) (fun i => d i.succ) b))

/-- Centered elements of colour `c`. -/
private def Cen (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) (x : E →L[ℂ] E) : Prop :=
  x ∈ Y c ∧ ⟪x Ω, Ω⟫_ℂ = 0

private def ValA (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) {k : ℕ} (a : Fin k → E →L[ℂ] E) :
    Prop := (∀ i, a i ∈ Y false) ∧ ∀ i, i.val ≠ 0 → ⟪(a i) Ω, Ω⟫_ℂ = 0

private lemma ValA.tail {k : ℕ} {a : Fin (k + 1) → E →L[ℂ] E} (h : ValA Y Ω a) :
    ∀ i, Cen Y Ω false ((fun i : Fin k => a i.succ) i) :=
  fun i => ⟨h.1 _, h.2 _ (by simp)⟩

private lemma ValA.of_cen {k : ℕ} {a : Fin k → E →L[ℂ] E} (h : ∀ i, Cen Y Ω false (a i)) :
    ValA Y Ω a := ⟨fun i => (h i).1, fun i _ => (h i).2⟩

private lemma base_mem_U (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) : b Ω ∈ US Y Ω true := by
  set t := (starRingEnd ℂ ⟪b Ω, Ω⟫_ℂ) with ht
  have h1 := V_le_U (Y := Y) (Ω := Ω) (c := false) (c' := true) (by simp)
    (mul_U (center_mem hb t) (center_zero hΩ b) (vac_mem_U false))
  have h2 := (US Y Ω true).add_mem h1 ((US Y Ω true).smul_mem t (vac_mem_U true))
  have e : (b - t • (1 : E →L[ℂ] E)) Ω + t • Ω = b Ω := by simp
  rwa [e] at h2

private lemma WW_mem_U (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) : ∀ (k : ℕ)
    (a d : Fin k → E →L[ℂ] E), (∀ i, Cen Y Ω false (a i)) → (∀ i, Cen Y Ω true (d i)) →
    WW Ω k a d b ∈ US Y Ω true := by
  intro k
  induction k with
  | zero => intro a d _ _; exact base_mem_U hΩ hb
  | succ k ih =>
    intro a d ha hd
    have h1 := mul_U (hd 0).1 (hd 0).2 (ih _ _ (fun i => ha i.succ) (fun i => hd i.succ))
    exact V_le_U (by simp) (mul_U (ha 0).1 (ha 0).2 (V_le_U (by simp) h1))

/-- The part of a word after the first `A` letter. -/
private lemma WW_tail_V (hΩ : ‖Ω‖ = 1) {b : E →L[ℂ] E} (hb : b ∈ Y false) {k : ℕ}
    {a d : Fin (k + 1) → E →L[ℂ] E} (ha : ValA Y Ω a) (hd : ∀ i, Cen Y Ω true (d i)) :
    d 0 (WW Ω k (fun i => a i.succ) (fun i => d i.succ) b) ∈ VS Y Ω true :=
  mul_U (hd 0).1 (hd 0).2 (WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ))

private lemma WW_gram (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {b b' : E →L[ℂ] E} (hb : b ∈ Y false)
    (hb' : b' ∈ Y false) : ∀ (k : ℕ) (a d a' d' : Fin k → E →L[ℂ] E), ValA Y Ω a → ValA Y Ω a' →
    (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
    ⟪WW Ω k a d b, WW Ω k a' d' b'⟫_ℂ =
      ((∏ i, ⟪a i Ω, a' i Ω⟫_ℂ) * ⟪b Ω, b' Ω⟫_ℂ) * ∏ i, ⟪d i Ω, d' i Ω⟫_ℂ := by
  intro k
  induction k with
  | zero => intro a d a' d' _ _ _ _; simp [WW]
  | succ k ih =>
    intro a d a' d' ha ha' hd hd'
    have h1 := WW_tail_V hΩ hb ha hd
    have h2 := WW_tail_V hΩ hb' ha' hd'
    have h3 := WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ)
    have h4 := WW_mem_U hΩ hb' k _ _ ha'.tail (fun i => hd' i.succ)
    rw [WW, WW, sl2 hΩ hfree (ha.1 0) (ha'.1 0) (V_le_U (by simp) h1) (V_le_U (by simp) h2),
      sl2 hΩ hfree (hd 0).1 (hd' 0).1 h3 h4,
      ih _ _ _ _ (ValA.of_cen ha.tail) (ValA.of_cen ha'.tail) (fun i => hd i.succ)
        (fun i => hd' i.succ), Fin.prod_univ_succ, Fin.prod_univ_succ]
    ring

private lemma WW_orth (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {b b' : E →L[ℂ] E} (hb : b ∈ Y false)
    (hb' : b' ∈ Y false) : ∀ (k l : ℕ) (a d : Fin k → E →L[ℂ] E) (a' d' : Fin l → E →L[ℂ] E),
    k ≠ l → ValA Y Ω a → ValA Y Ω a' →
    (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
    ⟪WW Ω k a d b, WW Ω l a' d' b'⟫_ℂ = 0 := by
  have key : ∀ (l : ℕ) (a' d' : Fin (l + 1) → E →L[ℂ] E) (b b' : E →L[ℂ] E), b ∈ Y false →
      b' ∈ Y false → ValA Y Ω a' → (∀ i, Cen Y Ω true (d' i)) →
      ⟪b Ω, WW Ω (l + 1) a' d' b'⟫_ℂ = 0 := by
    intro l a' d' b b' hb hb' ha' hd'
    rw [WW, adjR, ← mul_apply_eq_comp]
    exact U_orth_V hfree (base_mem_U hΩ (mul_mem (star_mem (ha'.1 0)) hb))
      (WW_tail_V hΩ hb' ha' hd')
  intro k
  induction k with
  | zero =>
    intro l a d a' d' hkl _ ha' _ hd'
    cases l with
    | zero => exact absurd rfl hkl
    | succ l => exact key l a' d' b b' hb hb' ha' hd'
  | succ k ih =>
    intro l a d a' d' hkl ha ha' hd hd'
    cases l with
    | zero => exact inner_eq_zero_symm.mp (key k a d b' b hb' hb ha hd)
    | succ l =>
      have h1 := WW_tail_V hΩ hb ha hd
      have h2 := WW_tail_V hΩ hb' ha' hd'
      have h3 := WW_mem_U hΩ hb k _ _ ha.tail (fun i => hd i.succ)
      have h4 := WW_mem_U hΩ hb' l _ _ ha'.tail (fun i => hd' i.succ)
      rw [WW, WW, sl2 hΩ hfree (ha.1 0) (ha'.1 0) (V_le_U (by simp) h1) (V_le_U (by simp) h2),
        sl2 hΩ hfree (hd 0).1 (hd' 0).1 h3 h4,
        ih l _ _ _ _ (by omega) (ValA.of_cen ha.tail) (ValA.of_cen ha'.tail) (fun i => hd i.succ)
          (fun i => hd' i.succ)]
      ring

/-- Centering with a linear scalar. -/
private def cn (Ω : E) (x : E →L[ℂ] E) : E →L[ℂ] E := x - ⟪Ω, x Ω⟫_ℂ • (1 : E →L[ℂ] E)

private lemma cn_cen (hΩ : ‖Ω‖ = 1) {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) :
    Cen Y Ω c (cn Ω x) := by
  have e : ⟪Ω, x Ω⟫_ℂ = starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ := (inner_conj_symm _ _).symm
  exact ⟨center_mem hx _, by rw [cn, e]; exact center_zero hΩ x⟩

private lemma exp0 (f b : E →L[ℂ] E) :
    f (WW Ω 0 Fin.elim0 Fin.elim0 b) =
      WW Ω 1 (fun _ => 1) (fun _ => cn Ω f) b + ⟪Ω, f Ω⟫_ℂ • WW Ω 0 Fin.elim0 Fin.elim0 b := by
  simp [WW, cn]

private lemma exp1 (f b : E →L[ℂ] E) (k : ℕ) (a d : Fin (k + 1) → E →L[ℂ] E) :
    f (WW Ω (k + 1) a d b) =
      WW Ω (k + 2) (Fin.cons 1 (Fin.cons (cn Ω (a 0)) fun i => a i.succ)) (Fin.cons (cn Ω f) d) b
      + ⟪Ω, f Ω⟫_ℂ • WW Ω (k + 1) (Fin.cons (cn Ω (a 0)) fun i => a i.succ) d b
      + ⟪Ω, a 0 Ω⟫_ℂ • WW Ω (k + 1) (Fin.cons 1 fun i => a i.succ)
          (Fin.cons (cn Ω (f * d 0)) fun i => d i.succ) b
      + (⟪Ω, a 0 Ω⟫_ℂ * ⟪Ω, (f * d 0) Ω⟫_ℂ) • WW Ω k (fun i => a i.succ) (fun i => d i.succ) b := by
  simp only [WW, cn, Fin.cons_zero, Fin.cons_succ, one_apply_eq_self, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, map_sub, map_smul, mul_apply_eq_comp, smul_sub, smul_smul]
  abel_nf
  try module

private lemma expA (x b : E →L[ℂ] E) (k : ℕ) (a d : Fin (k + 1) → E →L[ℂ] E) :
    x (WW Ω (k + 1) a d b) = WW Ω (k + 1) (Fin.cons (x * a 0) fun i => a i.succ) d b := by
  simp only [WW, Fin.cons_zero, Fin.cons_succ, mul_apply_eq_comp]

private lemma valA_cons {x : E →L[ℂ] E} (hx : x ∈ Y false) {k : ℕ} {a : Fin k → E →L[ℂ] E}
    (ha : ∀ i, Cen Y Ω false (a i)) : ValA Y Ω (Fin.cons x a : Fin (k + 1) → E →L[ℂ] E) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact (ha j).1
  · revert hi
    refine Fin.cases ?_ (fun j _ => ?_) i
    · intro hi; exact absurd rfl hi
    · exact (ha j).2

private lemma cen_cons {c : Bool} {x : E →L[ℂ] E} (hx : Cen Y Ω c x) {k : ℕ} {a : Fin k → E →L[ℂ] E}
    (ha : ∀ i, Cen Y Ω c (a i)) : ∀ i, Cen Y Ω c ((Fin.cons x a : Fin (k + 1) → E →L[ℂ] E) i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx
  · exact ha j

/-- All words with letters in a dense star subalgebra `B` of the first algebra. -/
private def Wds (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (B : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) :
    Set E :=
  {ξ | ∃ (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a ∧
    (∀ i, Cen Y Ω true (d i)) ∧ (∀ i, d i ∈ B) ∧ b ∈ Y false ∧ ξ = WW Ω k a d b}

private lemma Wds_dense {L B : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hB : Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) = Y true) :
    (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure = ⊤ := by
  have hBY : ∀ x ∈ B, x ∈ Y true := by
    intro x hx
    have : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) :=
      Set.subset_centralizer_centralizer hx
    rw [hB] at this; exact this
  set Z := (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ ξ ∈ Wds Y B Ω, ξ ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hl)
  have hcB : ∀ x ∈ B, cn Ω x ∈ B := fun x hx => sub_mem hx (B.smul_mem (one_mem _) _)
  have hinvA : ∀ x ∈ Y false, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨k, a, d, b, ha, hd, hdB, hb, rfl⟩
    cases k with
    | zero => exact hmem _ ⟨0, a, d, x * b, ha, hd, hdB, mul_mem hx hb, rfl⟩
    | succ k =>
      rw [expA]
      exact hmem _ ⟨k + 1, _, d, b, valA_cons (mul_mem hx (ha.1 0)) ha.tail, hd, hdB, hb, rfl⟩
  have hinvB : ∀ x ∈ B, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨k, a, d, b, ha, hd, hdB, hb, rfl⟩
    cases k with
    | zero =>
      have e := exp0 (Ω := Ω) x b
      have e0 : WW Ω 0 a d b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
      rw [e0, e]
      refine Z.add_mem (hmem _ ⟨1, _, _, b, ⟨fun _ => one_mem _, fun i hi => absurd (by omega) hi⟩,
        fun _ => cn_cen hΩ (hBY x hx), fun _ => hcB x hx, hb, rfl⟩) (Z.smul_mem _ (hmem _
        ⟨0, _, _, b, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0, hb, rfl⟩))
    | succ k =>
      rw [exp1]
      have h0 : Cen Y Ω false (cn Ω (a 0)) := cn_cen hΩ (ha.1 0)
      have hxd : x * d 0 ∈ B := mul_mem hx (hdB 0)
      refine Z.add_mem (Z.add_mem (Z.add_mem ?_ (Z.smul_mem _ ?_)) (Z.smul_mem _ ?_)) (Z.smul_mem _ ?_)
      · refine hmem _ ⟨k + 2, _, _, b, valA_cons (one_mem _) (cen_cons h0 ha.tail),
          cen_cons (cn_cen hΩ (hBY x hx)) hd, fun i => ?_, hb, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hcB x hx
        · exact hdB j
      · exact hmem _ ⟨k + 1, _, _, b, valA_cons h0.1 ha.tail, hd, hdB, hb, rfl⟩
      · refine hmem _ ⟨k + 1, _, _, b, valA_cons (one_mem _) ha.tail,
          cen_cons (cn_cen hΩ (hBY _ hxd)) (fun i => hd i.succ), fun i => ?_, hb, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hcB _ hxd
        · exact hdB j.succ
      · exact hmem _ ⟨k, _, _, b, ValA.of_cen ha.tail, fun i => hd i.succ, fun i => hdB i.succ, hb, rfl⟩
  have hcomB : Z.starProjection ∈ Set.centralizer (B : Set (E →L[ℂ] E)) :=
    fun g hg => proj_commute Z g (hinvB g hg) (hinvB _ (star_mem hg))
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · rw [← hB] at hg
      exact (hg _ hcomB).symm
    · exact proj_commute Z g (hinvA g hg) (hinvA _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem (WW Ω 0 Fin.elim0 Fin.elim0 1) ⟨0, _, _, 1, ⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0, one_mem _, rfl⟩
    simpa [WW] using h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)


/-- The standing hypotheses. -/
private structure Ctx (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (L B : StarSubalgebra ℂ (E →L[ℂ] E))
    (Ω : E) : Prop where
  hΩ : ‖Ω‖ = 1
  htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ
  hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω}
  hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L
  hB : Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) = Y true
  hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0

variable {L B : StarSubalgebra ℂ (E →L[ℂ] E)}

private lemma Ctx.le (h : Ctx Y L B Ω) (c : Bool) {x : E →L[ℂ] E} (hx : x ∈ Y c) : x ∈ L := by
  have h1 : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
    apply Set.subset_centralizer_centralizer
    cases c
    · exact Or.inr hx
    · exact Or.inl hx
  rw [h.hL] at h1; exact h1

private lemma Ctx.Ble (h : Ctx Y L B Ω) {x : E →L[ℂ] E} (hx : x ∈ B) : x ∈ Y true := by
  have h1 : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) :=
    Set.subset_centralizer_centralizer hx
  rw [h.hB] at h1; exact h1

private lemma Ctx.tr (h : Ctx Y L B Ω) {x y : E →L[ℂ] E} (hx : x ∈ Y true) (hy : y ∈ Y true) :
    ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ := by
  rw [← inner_conj_symm, h.htr x (h.le _ hx) y (h.le _ hy), inner_conj_symm]

/-- Two bounded operators that agree on the words are equal. -/
private lemma Ctx.ext (h : Ctx Y L B Ω) {S T : E →L[ℂ] E} (h1 : ∀ ξ ∈ Wds Y B Ω, S ξ = T ξ) : S = T := by
  have hd := Wds_dense h.hΩ h.hcyc h.hL h.hB
  ext ξ
  have hc : IsClosed {ξ : E | S ξ = T ξ} := isClosed_eq S.continuous T.continuous
  have h2 : (Submodule.span ℂ (Wds Y B Ω)) ≤ LinearMap.eqLocus (S : E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) :=
    Submodule.span_le.mpr h1
  have h3 := Submodule.topologicalClosure_minimal _ h2 hc
  rw [hd] at h3
  exact h3 (Submodule.mem_top (x := ξ))

private lemma iso_of_gram {ι : Type} (v v' : ι → E) (hg : ∀ i j, ⟪v i, v j⟫_ℂ = ⟪v' i, v' j⟫_ℂ)
    (hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    ∃ V : E →L[ℂ] E, (∀ i, V (v i) = v' i) ∧ ∀ ξ η, ⟪V ξ, V η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  set e : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ v with he
  set f : (ι →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ v' with hf
  have hef : ∀ x y, ⟪f x, f y⟫_ℂ = ⟪e x, e y⟫_ℂ := by
    intro x y
    simp only [he, hf, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hg]
  have hn : ∀ x, ‖f x‖ = ‖e x‖ := by
    intro x
    have h1 := hef x x
    rw [insq, insq] at h1
    have h2 : ‖f x‖ ^ 2 = ‖e x‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have hdr : DenseRange e := by
    have h1 : (LinearMap.range e).topologicalClosure = ⊤ := by
      rw [he, Finsupp.range_linearCombination]; exact hd
    have h2 := Submodule.dense_iff_topologicalClosure_eq_top.mpr h1
    rw [DenseRange, ← LinearMap.coe_range]; exact h2
  have hb : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖ := ⟨1, fun x => by rw [hn, one_mul]⟩
  set V := f.extendOfNorm e with hV
  have hVe : ∀ x, V (e x) = f x := fun x => LinearMap.extendOfNorm_eq hdr hb x
  refine ⟨V, fun i => ?_, fun ξ η => ?_⟩
  · have := hVe (Finsupp.single i 1)
    simpa [he, hf] using this
  · have h1 : IsClosed {p : E × E | ⟪V p.1, V p.2⟫_ℂ = ⟪p.1, p.2⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : DenseRange (Prod.map e e) := hdr.prodMap hdr
    have h3 : Set.range (Prod.map e e) ⊆ {p : E × E | ⟪V p.1, V p.2⟫_ℂ = ⟪p.1, p.2⟫_ℂ} := by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      simp only [Set.mem_setOf_eq, Prod.map_apply, hVe, hef]
    exact h1.closure_subset_iff.mpr h3 (h2 (ξ, η))

/-- Unitary elements of a star subalgebra. -/
private def Un (D : StarSubalgebra ℂ (E →L[ℂ] E)) (u : E →L[ℂ] E) : Prop :=
  u ∈ D ∧ star u * u = 1 ∧ u * star u = 1

private lemma Un.star {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (h : Un D u) :
    Un D (star u) := ⟨star_mem h.1, by rw [star_star]; exact h.2.2, by rw [star_star]; exact h.2.1⟩

private lemma Un.mul {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u w : E →L[ℂ] E} (h : Un D u) (h' : Un D w) :
    Un D (u * w) := by
  refine ⟨mul_mem h.1 h'.1, ?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (Star.star u), h.2.1, one_mul, h'.2.1]
  · rw [star_mul, mul_assoc, ← mul_assoc w, h'.2.2, one_mul, h.2.2]

private lemma Ctx.UnB (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un B u) : Un (Y true) u :=
  ⟨h.Ble hu.1, hu.2⟩

/-- Conjugation. -/
private def th (u x : E →L[ℂ] E) : E →L[ℂ] E := u * x * star u

private lemma th_tr (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    ⟪Ω, th u x Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ := by
  rw [th, h.tr (mul_mem hu.1 hx) (star_mem hu.1), ← mul_assoc, hu.2.1, one_mul]

private lemma th_cn (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    th u (cn Ω x) = cn Ω (th u x) := by
  rw [cn, cn, th_tr h hu hx, th, th, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hu.2.2]

private lemma th_mul {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x y : E →L[ℂ] E} (hu : Un D u) :
    th u (x * y) = th u x * th u y := by
  rw [th, th, th]
  calc u * (x * y) * star u = u * x * 1 * y * star u := by simp only [mul_assoc, one_mul]
    _ = _ := by rw [← hu.2.1]; simp only [mul_assoc]

private lemma th_mem {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x : E →L[ℂ] E} (hu : Un D u) (hx : x ∈ D) :
    th u x ∈ D := mul_mem (mul_mem hu.1 hx) (star_mem hu.1)

private lemma th_cen (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : Cen Y Ω true x) :
    Cen Y Ω true (th u x) := by
  refine ⟨th_mem hu hx.1, ?_⟩
  have h1 := th_tr h hu hx.1
  rw [inner_eq_zero_symm.mp hx.2] at h1
  exact inner_eq_zero_symm.mp h1

private lemma th_star {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u x : E →L[ℂ] E} (hu : Un D u) :
    th (star u) (th u x) = x := by
  rw [th, th, star_star]
  calc star u * (u * x * star u) * u = (star u * u) * x * (star u * u) := by simp only [mul_assoc]
    _ = x := by rw [hu.2.1, one_mul, mul_one]

private lemma th_th {u w x : E →L[ℂ] E} : th u (th w x) = th (u * w) x := by
  simp only [th, star_mul, mul_assoc]

/-- Defining property of the unitary that implements `Ad u * id`. -/
private def IsV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (u V : E →L[ℂ] E) : Prop :=
  (∀ (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a → (∀ i, Cen Y Ω true (d i)) →
    b ∈ Y false → V (WW Ω k a d b) = WW Ω k a (fun i => th u (d i)) b) ∧
  ∀ ξ η, ⟪V ξ, V η⟫_ℂ = ⟪ξ, η⟫_ℂ

private lemma exV (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : ∃ V, IsV Y Ω u V := by
  let ι := {p : Σ k : ℕ, (Fin k → E →L[ℂ] E) × (Fin k → E →L[ℂ] E) × (E →L[ℂ] E) //
    ValA Y Ω p.2.1 ∧ (∀ i, Cen Y Ω true (p.2.2.1 i)) ∧ p.2.2.2 ∈ Y false}
  have key := iso_of_gram (ι := ι) (fun p => WW Ω p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (fun p => WW Ω p.1.1 p.1.2.1 (fun i => th u (p.1.2.2.1 i)) p.1.2.2.2) ?_ ?_
  · obtain ⟨V, hV, hV'⟩ := key
    exact ⟨V, fun k a d b ha hd hb => hV ⟨⟨k, a, d, b⟩, ha, hd, hb⟩, hV'⟩
  · rintro ⟨⟨k, a, d, b⟩, ha, hd, hb⟩ ⟨⟨l, a', d', b'⟩, ha', hd', hb'⟩
    simp only at ha hd hb ha' hd' hb' ⊢
    by_cases hkl : k = l
    · subst hkl
      rw [WW_gram h.hΩ h.hfree hb hb' k _ _ _ _ ha ha' hd hd', WW_gram h.hΩ h.hfree hb hb' k _ _ _ _
        ha ha' (fun i => th_cen h hu (hd i)) (fun i => th_cen h hu (hd' i))]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have e : star (th u (d i)) * th u (d' i) = th u (star (d i) * d' i) := by
        rw [th_mul hu]; simp only [th, star_mul, star_star, mul_assoc]
      rw [adjL, adjL (th u (d i)), ← mul_apply_eq_comp, ← mul_apply_eq_comp, e,
        th_tr h hu (mul_mem (star_mem (hd i).1) (hd' i).1)]
    · rw [WW_orth h.hΩ h.hfree hb hb' k l _ _ _ _ hkl ha ha' hd hd', WW_orth h.hΩ h.hfree hb hb' k l
        _ _ _ _ hkl ha ha' (fun i => th_cen h hu (hd i)) (fun i => th_cen h hu (hd' i))]
  · rw [eq_top_iff, ← Wds_dense h.hΩ h.hcyc h.hL h.hB]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
    exact ⟨⟨⟨k, a, d, b⟩, ha, hd, hb⟩, rfl⟩

open Classical in
private def VV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (u : E →L[ℂ] E) : E →L[ℂ] E :=
  if h : ∃ V, IsV Y Ω u V then h.choose else 0

private lemma VV_spec (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : IsV Y Ω u (VV Y Ω u) := by
  have h1 := exV h hu
  rw [VV, dif_pos h1]; exact h1.choose_spec

private lemma VV_mul (h : Ctx Y L B Ω) {u w : E →L[ℂ] E} (hu : Un (Y true) u) (hw : Un (Y true) w) :
    VV Y Ω u * VV Y Ω w = VV Y Ω (u * w) := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, (VV_spec h hw).1 k a d b ha hd hb,
    (VV_spec h hu).1 k a _ b ha (fun i => th_cen h hw (hd i)) hb,
    (VV_spec h (hu.mul hw)).1 k a d b ha hd hb]
  simp only [th_th]

private lemma VV_inv (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) :
    VV Y Ω u * VV Y Ω (star u) = 1 := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  have e : ∀ x, th u (th (star u) x) = x := fun x => by
    have := th_star (x := x) hu.star; rwa [star_star] at this
  rw [mul_apply_eq_comp, (VV_spec h hu.star).1 k a d b ha hd hb,
    (VV_spec h hu).1 k a _ b ha (fun i => th_cen h hu.star (hd i)) hb]
  simp only [e, one_apply_eq_self]

private lemma VV_star (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) :
    star (VV Y Ω u) = VV Y Ω (star u) := by
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [← adjL]
  have h1 : VV Y Ω u (VV Y Ω (star u) η) = η := by rw [← mul_apply_eq_comp, VV_inv h hu]; rfl
  conv_lhs => rw [← h1]
  rw [(VV_spec h hu).2]

private lemma VV_norm (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) (ξ : E) :
    ‖VV Y Ω u ξ‖ = ‖ξ‖ := by
  have h1 := (VV_spec h hu).2 ξ ξ
  rw [insq, insq] at h1
  have h2 : ‖VV Y Ω u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

private lemma VV_A (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y false) :
    VV Y Ω u * x = x * VV Y Ω u := by
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, (VV_spec h hu).1 k a d b ha hd hb]
  cases k with
  | zero => exact (VV_spec h hu).1 0 a d (x * b) ha hd (mul_mem hx hb)
  | succ k =>
    rw [expA x, expA x, (VV_spec h hu).1 (k + 1) _ d b (valA_cons (mul_mem hx (ha.1 0)) ha.tail) hd hb]

private lemma VV_b (h : Ctx Y L B Ω) {u b : E →L[ℂ] E} (hu : Un (Y true) u) (hb : b ∈ Y false) :
    VV Y Ω u (b Ω) = b Ω :=
  (VV_spec h hu).1 0 Fin.elim0 Fin.elim0 b ⟨fun i => i.elim0, fun i => i.elim0⟩ (fun i => i.elim0) hb

private lemma th_cons {k : ℕ} (u x : E →L[ℂ] E) (d : Fin k → E →L[ℂ] E) :
    (fun i => th u ((Fin.cons x d : Fin (k + 1) → E →L[ℂ] E) i)) =
      (Fin.cons (th u x) fun i => th u (d i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma VV_D (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true) :
    VV Y Ω u * x = th u x * VV Y Ω u := by
  have hV := (VV_spec h hu).1
  apply h.ext
  rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hV k a d b ha hd hb]
  cases k with
  | zero =>
    have e0 : WW Ω 0 a d b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
    have e1 : WW Ω 0 a (fun i => th u (d i)) b = WW Ω 0 Fin.elim0 Fin.elim0 b := rfl
    rw [e0, e1, exp0, exp0, map_add, map_smul, hV 1 _ _ b ⟨fun _ => one_mem _, fun i hi => absurd (by omega) hi⟩
      (fun _ => cn_cen h.hΩ hx) hb, th_tr h hu hx, th_cn h hu hx]
    congr 2
    exact VV_b h hu hb
  | succ k =>
    have h0 : Cen Y Ω false (cn Ω (a 0)) := cn_cen h.hΩ (ha.1 0)
    have hxd : x * d 0 ∈ Y true := mul_mem hx (hd 0).1
    rw [exp1, exp1, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      hV (k + 2) _ _ b (valA_cons (one_mem _) (cen_cons h0 ha.tail)) (cen_cons (cn_cen h.hΩ hx) hd) hb,
      hV (k + 1) _ _ b (valA_cons h0.1 ha.tail) hd hb,
      hV (k + 1) _ _ b (valA_cons (one_mem _) ha.tail) (cen_cons (cn_cen h.hΩ hxd) (fun i => hd i.succ)) hb,
      hV k _ _ b (ValA.of_cen ha.tail) (fun i => hd i.succ) hb, th_cons, th_cons, th_cn h hu hx,
      th_cn h hu hxd, th_tr h hu hx, ← th_mul hu, th_tr h hu hxd]

private lemma WW_cont {X : Type} [TopologicalSpace X] {b : E →L[ℂ] E} : ∀ (k : ℕ)
    (a : Fin k → E →L[ℂ] E) (d : X → Fin k → E →L[ℂ] E), (∀ i, Continuous fun x => d x i) →
    Continuous fun x => WW Ω k a (d x) b := by
  intro k
  induction k with
  | zero => intro a d _; exact continuous_const
  | succ k ih =>
    intro a d hd
    exact (a 0).continuous.comp ((hd 0).clm_apply (ih _ _ fun i => hd i.succ))

/-- Equicontinuous families of operators are strongly continuous if they are so on words. -/
private lemma VV_cont (h : Ctx Y L B Ω) {X : Type} [TopologicalSpace X] {g : X → E →L[ℂ] E}
    (hg : Continuous g) (hu : ∀ x, Un (Y true) (g x)) {f : X → E} (hf : Continuous f) :
    Continuous fun x => VV Y Ω (g x) (f x) := by
  have h1 : ∀ ξ : E, Continuous fun x => VV Y Ω (g x) ξ := by
    have hd := Wds_dense h.hΩ h.hcyc h.hL h.hB
    have key : ∀ ξ ∈ Submodule.span ℂ (Wds Y B Ω), Continuous fun x => VV Y Ω (g x) ξ := by
      intro ξ hξ
      induction hξ using Submodule.span_induction with
      | mem ξ hξ =>
        obtain ⟨k, a, d, b, ha, hd, -, hb, rfl⟩ := hξ
        have e : (fun x => VV Y Ω (g x) (WW Ω k a d b)) = fun x => WW Ω k a (fun i => th (g x) (d i)) b :=
          funext fun x => (VV_spec h (hu x)).1 k a d b ha hd hb
        rw [e]
        exact WW_cont k a _ fun i => (hg.mul continuous_const).mul (continuous_star.comp hg)
      | zero => simpa using continuous_const
      | add ξ η _ _ h1 h2 => simp only [map_add]; exact h1.add h2
      | smul c ξ _ h1 => simp only [map_smul]; exact h1.const_smul c
    intro ξ
    refine continuous_iff_continuousAt.mpr fun x0 => Metric.continuousAt_iff'.mpr fun ε hε => ?_
    have hξ : ξ ∈ closure (Submodule.span ℂ (Wds Y B Ω) : Set E) := by
      have : ξ ∈ (Submodule.span ℂ (Wds Y B Ω)).topologicalClosure := by rw [hd]; trivial
      exact this
    obtain ⟨η, hη, hξη⟩ := Metric.mem_closure_iff.mp hξ (ε / 3) (by positivity)
    filter_upwards [Metric.continuousAt_iff'.mp (key η hη).continuousAt (ε / 3) (by positivity)] with x hx
    have e1 : dist (VV Y Ω (g x) ξ) (VV Y Ω (g x) η) = dist ξ η := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, VV_norm h (hu x)]
    have e2 : dist (VV Y Ω (g x0) η) (VV Y Ω (g x0) ξ) = dist ξ η := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub, VV_norm h (hu x0)]
    calc _ ≤ _ := dist_triangle4 _ (VV Y Ω (g x) η) (VV Y Ω (g x0) η) _
      _ < ε := by rw [e1, e2]; linarith
  refine continuous_iff_continuousAt.mpr fun x0 => ?_
  have h2 : Filter.Tendsto (fun x => VV Y Ω (g x) (f x) - VV Y Ω (g x) (f x0)) (nhds x0) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 : Filter.Tendsto (fun x => ‖f x - f x0‖) (nhds x0) (nhds 0) := by
      have := ((hf.sub continuous_const).norm (E := E)).tendsto (x := x0) (f := fun x => ‖f x - f x0‖)
      simpa using this
    refine h3.congr fun x => ?_
    rw [← map_sub, VV_norm h (hu x)]
  have h4 := h2.add ((h1 (f x0)).tendsto x0)
  simpa [ContinuousAt] using h4


private lemma un_compact (k : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin k) ℂ) := by
  have h1 : IsCompact ((Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin k =>
      Metric.closedBall (0 : ℂ) 1) : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have h2 : IsClosed ({U | star U * U = 1} ∩ {U | U * star U = 1} : Set (Matrix (Fin k) (Fin k) ℂ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have h3 : ((Matrix.unitaryGroup (Fin k) ℂ : Submonoid _) : Set (Matrix (Fin k) (Fin k) ℂ)) =
      {U | star U * U = 1} ∩ {U | U * star U = 1} := by
    ext U; exact Unitary.mem_iff
  refine isCompact_iff_compactSpace.mp (h1.of_isClosed_subset (h3 ▸ h2) ?_)
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

/-- `K` lies in the weak closed convex hull of the conjugates of `G`. -/
private def Hull (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (S : StarSubalgebra ℂ (E →L[ℂ] E))
    (G K : E →L[ℂ] E) : Prop :=
  ∀ (ξ₁ η₁ ξ₂ η₂ : E) (z : ℂ) (c : ℝ), (∀ u, Un S u →
    ‖⟪ξ₁, (VV Y Ω u * G * VV Y Ω (star u)) η₁⟫_ℂ - ⟪ξ₂, (VV Y Ω u * G * VV Y Ω (star u)) η₂⟫_ℂ - z‖ ≤ c) →
    ‖⟪ξ₁, K η₁⟫_ℂ - ⟪ξ₂, K η₂⟫_ℂ - z‖ ≤ c

private lemma avgK (h : Ctx Y L B Ω) (S : StarSubalgebra ℂ (E →L[ℂ] E)) (hS : ∀ x ∈ S, x ∈ Y true)
    (k : ℕ) (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) (G : E →L[ℂ] E) :
    ∃ K : E →L[ℂ] E, (∀ v, Un S v → VV Y Ω v * K = K * VV Y Ω v) ∧ ‖K‖ ≤ ‖G‖ ∧ Hull Y Ω S G K := by
  haveI := un_compact k
  haveI : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  letI : MeasurableSpace (Matrix.unitaryGroup (Fin k) ℂ) := borel _
  haveI : BorelSpace (Matrix.unitaryGroup (Fin k) ℂ) := ⟨rfl⟩
  let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin k) ℂ) := MeasureTheory.Measure.haarMeasure ⊤
  have hμ1 : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self (K₀ := ⊤)
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ1⟩
  let ψl : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := fun M => ((ψ.symm M : S) : E →L[ℂ] E)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  let g : Matrix.unitaryGroup (Fin k) ℂ → E →L[ℂ] E := fun u => ψl (u : Matrix (Fin k) (Fin k) ℂ)
  have hgc : Continuous g := (LinearMap.continuous_of_finiteDimensional ψl).comp continuous_subtype_val
  have hgm : ∀ u w, g (u * w) = g u * g w := fun u w => by simp [g, ψl]
  have hgu : ∀ u, Un S (g u) := by
    intro u
    have h1 : star (u : Matrix (Fin k) (Fin k) ℂ) * u = 1 := (Unitary.mem_iff.mp u.2).1
    have h2 : (u : Matrix (Fin k) (Fin k) ℂ) * star (u : Matrix (Fin k) (Fin k) ℂ) = 1 :=
      (Unitary.mem_iff.mp u.2).2
    refine ⟨(ψ.symm (u : Matrix (Fin k) (Fin k) ℂ)).2, ?_, ?_⟩
    · change star ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) *
        ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) = 1
      rw [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul, h1, map_one]; rfl
    · change ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) *
        star ((ψ.symm (u : Matrix (Fin k) (Fin k) ℂ) : S) : E →L[ℂ] E) = 1
      rw [← StarMemClass.coe_star, ← map_star, ← MulMemClass.coe_mul, ← map_mul, h2, map_one]; rfl
  have hgT : ∀ u, Un (Y true) (g u) := fun u => ⟨hS _ (hgu u).1, (hgu u).2⟩
  let f : E → Matrix.unitaryGroup (Fin k) ℂ → E :=
    fun η u => VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))
  have hfc : ∀ η, Continuous (f η) := fun η =>
    VV_cont h hgc hgT (G.continuous.comp
      (VV_cont h (continuous_star.comp hgc) (fun u => (hgT u).star) continuous_const))
  have hfi : ∀ η, MeasureTheory.Integrable (f η) μ := fun η =>
    (hfc η).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn : ∀ η u, ‖f η u‖ ≤ ‖G‖ * ‖η‖ := by
    intro η u
    change ‖VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))‖ ≤ _
    rw [VV_norm h (hgT u)]
    refine (G.le_opNorm _).trans ?_
    rw [VV_norm h (hgT u).star]
  have hKn : ∀ η, ‖∫ u, f η u ∂μ‖ ≤ ‖G‖ * ‖η‖ := by
    intro η
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (f := f η)
      (Filter.Eventually.of_forall (hfn η))
    simpa using h1
  let Kl : E →ₗ[ℂ] E :=
    { toFun := fun η => ∫ u, f η u ∂μ
      map_add' := fun a b => by
        rw [← MeasureTheory.integral_add (hfi a) (hfi b)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [f, map_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MeasureTheory.integral_smul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        simp only [f, map_smul] }
  let K : E →L[ℂ] E := Kl.mkContinuous ‖G‖ hKn
  have hK : ∀ η, K η = ∫ u, f η u ∂μ := fun _ => rfl
  have hin : ∀ ξ η, ⟪ξ, K η⟫_ℂ = ∫ u, ⟪ξ, f η u⟫_ℂ ∂μ := fun ξ η => (integral_inner (hfi η) ξ).symm
  refine ⟨K, ?_, Kl.mkContinuous_norm_le (norm_nonneg _) hKn, ?_⟩
  · intro v hv
    have hvT : Un (Y true) v := ⟨hS _ hv.1, hv.2⟩
    have hvu : ψ ⟨v, hv.1⟩ ∈ Matrix.unitaryGroup (Fin k) ℂ := by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, ← map_one ψ]; congr 1; exact Subtype.ext hv.2.1
      · rw [← map_star, ← map_mul, ← map_one ψ]; congr 1; exact Subtype.ext hv.2.2
    let v0 : Matrix.unitaryGroup (Fin k) ℂ := ⟨ψ ⟨v, hv.1⟩, hvu⟩
    have hgv : g v0 = v := by simp [g, ψl, v0]
    ext η
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hK, hK, ← ContinuousLinearMap.integral_comp_comm _ (hfi η),
      ← MeasureTheory.integral_mul_left_eq_self (fun u => f (VV Y Ω v η) u) v0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change VV Y Ω v (VV Y Ω (g u) (G (VV Y Ω (star (g u)) η))) =
      VV Y Ω (g (v0 * u)) (G (VV Y Ω (star (g (v0 * u))) (VV Y Ω v η)))
    have e : star (v * g u) * v = star (g u) := by rw [star_mul, mul_assoc, hv.2.1, mul_one]
    rw [hgm, hgv, ← mul_apply_eq_comp (VV Y Ω (star (v * g u))), VV_mul h (hvT.mul (hgT u)).star hvT, e,
      ← VV_mul h hvT (hgT u), mul_apply_eq_comp]
  · intro ξ₁ η₁ ξ₂ η₂ z c hc
    have i1 : ∀ ξ η, MeasureTheory.Integrable (fun u => ⟪ξ, f η u⟫_ℂ) μ := fun ξ η =>
      (Continuous.inner continuous_const (hfc η)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have e : ⟪ξ₁, K η₁⟫_ℂ - ⟪ξ₂, K η₂⟫_ℂ - z = ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z) ∂μ := by
      have a1 : ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z) ∂μ =
          ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ) ∂μ - ∫ _, z ∂μ :=
        MeasureTheory.integral_sub ((i1 ξ₁ η₁).sub (i1 ξ₂ η₂)) (MeasureTheory.integrable_const z)
      have a2 : ∫ u, (⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ) ∂μ =
          ∫ u, ⟪ξ₁, f η₁ u⟫_ℂ ∂μ - ∫ u, ⟪ξ₂, f η₂ u⟫_ℂ ∂μ :=
        MeasureTheory.integral_sub (i1 ξ₁ η₁) (i1 ξ₂ η₂)
      rw [a1, a2, hin, hin]
      simp
    rw [e]
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun u => ⟪ξ₁, f η₁ u⟫_ℂ - ⟪ξ₂, f η₂ u⟫_ℂ - z)
      (Filter.Eventually.of_forall fun u => hc (g u) (hgu u))
    simpa using h1

private lemma ulim (C : ℝ) (h : ℕ → E →L[ℂ] E) (hC : ∀ n, ‖h n‖ ≤ C) :
    ∃ K : E →L[ℂ] E, ∀ ξ η, Filter.Tendsto (fun n => ⟪ξ, h n η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪ξ, K η⟫_ℂ) := by
  have h1 : ∀ v w : E, ∃ l : ℂ, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds l) := by
    intro v w
    have hc : IsCompact (Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)) := isCompact_closedBall _ _
    obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds ((Filter.hyperfilter ℕ).map fun n => ⟪h n v, w⟫_ℂ) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      change ⟪h n v, w⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (C * ‖v‖ * ‖w‖)
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _)))
    exact ⟨l, hl⟩
  choose b hb using h1
  have uq : ∀ {v w : E} {l : ℂ}, Filter.Tendsto (fun n => ⟪h n v, w⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds l) → b v w = l := fun ht => tendsto_nhds_unique (hb _ _) ht
  let bl : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) b
    (fun v v' w => uq (by simpa only [map_add, inner_add_left] using (hb v w).add (hb v' w)))
    (fun c v w => uq (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using (hb v w).const_mul _))
    (fun v w w' => uq (by simpa only [inner_add_right] using (hb v w).add (hb v w')))
    (fun c v w => uq (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using (hb v w).const_mul _))
  have hbn : ∀ v w, ‖bl v w‖ ≤ C * ‖v‖ * ‖w‖ := by
    intro v w
    refine le_of_tendsto (hb v w).norm (Filter.Eventually.of_forall fun n => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((h n).le_of_opNorm_le (hC n) v) (norm_nonneg _))
  let K := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℂ) (bl.mkContinuous₂ C hbn)
  have hK : ∀ v w, ⟪K v, w⟫_ℂ = b v w := by
    intro v w
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  refine ⟨K, fun ξ η => ?_⟩
  have h2 := (Complex.continuous_conj.tendsto _).comp (hb η ξ)
  rw [← hK] at h2
  simpa only [Function.comp_def, inner_conj_symm] using h2

/-- The symmetrized operator. -/
private lemma symK (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    (G : E →L[ℂ] E) :
    ∃ K : E →L[ℂ] E, (∀ v, Un B v → VV Y Ω v * K = K * VV Y Ω v) ∧ Hull Y Ω B G K := by
  have h1 : ∀ j, ∃ K : E →L[ℂ] E, (∀ v, Un (F j) v → VV Y Ω v * K = K * VV Y Ω v) ∧ ‖K‖ ≤ ‖G‖ ∧
      Hull Y Ω (F j) G K := by
    intro j
    obtain ⟨k, -, ⟨ψ⟩⟩ := hFm j
    exact avgK h (F j) (fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)) k ψ G
  choose Kj hK1 hK2 hK3 using h1
  obtain ⟨K, hK⟩ := ulim ‖G‖ Kj hK2
  refine ⟨K, fun v hv => ?_, fun ξ₁ η₁ ξ₂ η₂ z c hc => ?_⟩
  · obtain ⟨j, hj⟩ := (hFB v).mp hv.1
    ext η
    refine ext_inner_left ℂ fun ξ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR]
    refine tendsto_nhds_unique (hK _ _) ((hK _ _).congr' ?_)
    have h2 : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), j ≤ n :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop j)
    filter_upwards [h2] with n hn
    rw [← adjR, ← mul_apply_eq_comp, ← mul_apply_eq_comp, hK1 n v ⟨hF hn hj, hv.2⟩]
  · refine le_of_tendsto (((hK ξ₁ η₁).sub (hK ξ₂ η₂)).sub_const z).norm
      (Filter.Eventually.of_forall fun n => hK3 n _ _ _ _ _ _ fun u hu => hc u ⟨(hFB u).mpr ⟨n, hu.1⟩, hu.2⟩)

/-- Properties of `K` that pass to the hull. -/
private lemma hull_comm (h : Ctx Y L B Ω) {G K : E →L[ℂ] E} (hG : ∀ x ∈ Y true, G * x = x * G)
    (hK : Hull Y Ω B G K) : ∀ x ∈ Y true, K * x = x * K := by
  intro x hx
  ext η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR x, ← sub_eq_zero, ← norm_le_zero_iff]
  have h1 := hK ξ (x η) ((star x) ξ) η 0 0 ?_
  · rwa [sub_zero] at h1
  · intro u hu
    have hu' := h.UnB hu
    have e : VV Y Ω u * G * VV Y Ω (star u) * x = x * (VV Y Ω u * G * VV Y Ω (star u)) := by
      have e1 : th u (th (star u) x) = x := by
        have := th_star (x := x) hu'.star; rwa [star_star] at this
      rw [mul_assoc, VV_D h hu'.star hx, mul_assoc, ← mul_assoc G, hG _ (th_mem hu'.star hx), mul_assoc,
        ← mul_assoc, VV_D h hu' (th_mem hu'.star hx), e1]
      simp only [mul_assoc]
    rw [← adjR, ← mul_apply_eq_comp _ x, ← mul_apply_eq_comp x, e, sub_self, sub_zero, norm_zero]

private lemma VV_L (h : Ctx Y L B Ω) {u x : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ L) :
    VV Y Ω (star u) * x * VV Y Ω u ∈ L := by
  have i1 := VV_inv h hu
  have i2 := VV_inv h hu.star
  rw [star_star] at i2
  rw [← SetLike.mem_coe, ← h.hL]
  intro c hc
  have hc' : VV Y Ω u * c * VV Y Ω (star u) ∈
      Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false) := by
    rintro y (hy | hy)
    · have e1 : th u (th (star u) y) = y := by
        have := th_star (x := y) hu.star; rwa [star_star] at this
      have e2 := VV_D h hu (th_mem hu.star hy)
      rw [e1] at e2
      have e3 := hc _ (Or.inl (th_mem hu.star hy))
      have e4 := VV_D h hu.star hy
      calc y * (VV Y Ω u * c * VV Y Ω (star u)) = (y * VV Y Ω u) * c * VV Y Ω (star u) := by
            simp only [mul_assoc]
        _ = VV Y Ω u * (th (star u) y * c) * VV Y Ω (star u) := by rw [← e2]; simp only [mul_assoc]
        _ = VV Y Ω u * c * (th (star u) y * VV Y Ω (star u)) := by rw [e3]; simp only [mul_assoc]
        _ = _ := by rw [← e4]; simp only [mul_assoc]
    · have e2 := VV_A h hu hy
      have e3 := hc _ (Or.inr hy)
      have e4 := VV_A h hu.star hy
      calc y * (VV Y Ω u * c * VV Y Ω (star u)) = (y * VV Y Ω u) * c * VV Y Ω (star u) := by
            simp only [mul_assoc]
        _ = VV Y Ω u * (y * c) * VV Y Ω (star u) := by rw [← e2]; simp only [mul_assoc]
        _ = VV Y Ω u * c * (y * VV Y Ω (star u)) := by rw [e3]; simp only [mul_assoc]
        _ = _ := by rw [← e4]; simp only [mul_assoc]
  have h1 : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
    rw [h.hL]; exact hx
  have h2 := h1 _ hc'
  calc c * (VV Y Ω (star u) * x * VV Y Ω u)
      = (VV Y Ω (star u) * VV Y Ω u) * c * (VV Y Ω (star u) * x * VV Y Ω u) := by rw [i2, one_mul]
    _ = VV Y Ω (star u) * ((VV Y Ω u * c * VV Y Ω (star u)) * x) * VV Y Ω u := by simp only [mul_assoc]
    _ = VV Y Ω (star u) * x * VV Y Ω u * c * (VV Y Ω (star u) * VV Y Ω u) := by
        rw [h2]; simp only [mul_assoc]
    _ = _ := by rw [i2, mul_one]

private lemma VV_opnorm (h : Ctx Y L B Ω) {u : E →L[ℂ] E} (hu : Un (Y true) u) : ‖VV Y Ω u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [VV_norm h hu, one_mul]

private lemma un_opnorm {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (hu : Un D u) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  have h1 : ⟪u ξ, u ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [adjL, ← mul_apply_eq_comp, hu.2.1, one_apply_eq_self]
  rw [insq, insq] at h1
  have h2 : ‖u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2)

private lemma sand_norm {p q x : E →L[ℂ] E} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ‖p * x * q‖ ≤ ‖x‖ := by
  calc ‖p * x * q‖ ≤ ‖p * x‖ * ‖q‖ := norm_mul_le _ _
    _ ≤ ‖p * x‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _ ≤ ‖p‖ * ‖x‖ := by rw [mul_one]; exact norm_mul_le _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = ‖x‖ := one_mul _

private lemma hull_corner (h : Ctx Y L B Ω) {G K e : E →L[ℂ] E} {ε : ℝ} (hε : 0 ≤ ε)
    (hG : ∀ x ∈ Y true, G * x = x * G) (he : e ∈ Y true)
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    (hK : Hull Y Ω B G K) : ∀ x ∈ L, e * x = x → x * e = x → ‖K * x - x * K‖ ≤ ε * ‖x‖ := by
  intro x hx hex hxe
  have key : ∀ u, Un B u → ‖VV Y Ω u * G * VV Y Ω (star u) * x - x * (VV Y Ω u * G * VV Y Ω (star u))‖ ≤
      ε * ‖x‖ := by
    intro u hu
    have hu' := h.UnB hu
    have i1 := VV_inv h hu'
    have i2 := VV_inv h hu'.star
    rw [star_star] at i2
    set V := VV Y Ω u with hV
    set W := VV Y Ω (star u) with hW
    set x' := W * x * V with hx'
    have hx'L : x' ∈ L := VV_L h hu' hx
    set y := u * x' * star u with hy
    have hyL : y ∈ L := mul_mem (mul_mem (h.le _ hu'.1) hx'L) (star_mem (h.le _ hu'.1))
    have a1 : W * e = th (star u) e * W := VV_D h hu'.star he
    have a2 : V * (th (star u) e) = e * V := by
      have := VV_D h hu' (th_mem hu'.star he)
      have e1 : th u (th (star u) e) = e := by
        have := th_star (x := e) hu'.star; rwa [star_star] at this
      rwa [e1] at this
    have t1 : e * u = u * th (star u) e := by
      rw [th, star_star]
      calc e * u = (u * star u) * e * u := by rw [hu.2.2, one_mul]
        _ = _ := by simp only [mul_assoc]
    have t2 : star u * e = th (star u) e * star u := by
      rw [th, star_star]
      calc star u * e = star u * e * (u * star u) := by rw [hu.2.2, mul_one]
        _ = _ := by simp only [mul_assoc]
    have b1 : th (star u) e * x' = x' := by
      rw [hx', ← mul_assoc, ← mul_assoc, ← a1, mul_assoc W, hex]
    have b2 : x' * th (star u) e = x' := by
      rw [hx', mul_assoc, a2, ← mul_assoc, mul_assoc W, hxe]
    have c1 : e * y = y := by
      rw [hy, ← mul_assoc, ← mul_assoc, t1, mul_assoc u, b1]
    have c2 : y * e = y := by
      rw [hy, mul_assoc, t2, ← mul_assoc, mul_assoc u, b2]
    have d1 := hcor y hyL c1 c2
    have hu1 := un_opnorm hu
    have hu2 := un_opnorm hu.star
    have hV1 := VV_opnorm h hu'
    have hW1 := VV_opnorm h hu'.star
    have d2 : ‖y‖ ≤ ‖x‖ := (sand_norm hu1 hu2).trans (sand_norm hW1 hV1)
    have d3 : G * x' - x' * G = star u * (G * y - y * G) * u := by
      have g1 := hG u hu'.1
      have g2 := hG (star u) (star_mem hu'.1)
      have s1 : star u * y * u = x' := by
        calc star u * (u * x' * star u) * u = (star u * u) * x' * (star u * u) := by simp only [mul_assoc]
          _ = x' := by rw [hu.2.1, one_mul, mul_one]
      calc G * x' - x' * G = G * (star u * y * u) - (star u * y * u) * G := by rw [s1]
        _ = (G * star u) * y * u - star u * y * (u * G) := by simp only [mul_assoc]
        _ = _ := by rw [g2, ← g1]; simp only [mul_assoc, mul_sub, sub_mul]
    have d4 : V * G * W * x - x * (V * G * W) = V * (G * x' - x' * G) * W := by
      have s1 : V * x' = x * V := by
        rw [hx', ← mul_assoc, ← mul_assoc, i1, one_mul]
      have s2 : x' * W = W * x := by
        rw [hx', mul_assoc, i1, mul_one]
      calc _ = V * G * (W * x) - (x * V) * G * W := by simp only [mul_assoc]
        _ = _ := by rw [← s1, ← s2]; simp only [mul_assoc, mul_sub, sub_mul]
    rw [d4, d3]
    calc _ ≤ ‖star u * (G * y - y * G) * u‖ := sand_norm hV1 hW1
      _ ≤ ‖G * y - y * G‖ := sand_norm hu2 hu1
      _ ≤ ε * ‖y‖ := d1
      _ ≤ _ := mul_le_mul_of_nonneg_left d2 hε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  have h2 : ∀ ξ, ‖⟪ξ, (K * x - x * K) η⟫_ℂ‖ ≤ ‖ξ‖ * (ε * ‖x‖ * ‖η‖) := by
    intro ξ
    have h3 := hK ξ (x η) ((star x) ξ) η 0 (‖ξ‖ * (ε * ‖x‖ * ‖η‖)) ?_
    · rw [sub_zero, ← adjR, ← inner_sub_right] at h3
      exact h3
    · intro u hu
      rw [sub_zero, ← adjR, ← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact ContinuousLinearMap.le_of_opNorm_le _ (key u hu) η
  have h4 := h2 ((K * x - x * K) η)
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
  by_cases h0 : ‖(K * x - x * K) η‖ = 0
  · rw [h0]; positivity
  · have h5 : 0 < ‖(K * x - x * K) η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [pow_two] at h4
    exact le_of_mul_le_mul_left h4 h5

private lemma hull_entry (h : Ctx Y L B Ω) {G K s : E →L[ℂ] E} (hs : s ∈ Y false)
    (hK : Hull Y Ω B G K) : ∀ a ∈ Y false, ∀ b ∈ Y false,
    ⟪(K * s - s * K) (a Ω), b Ω⟫_ℂ = ⟪(G * s - s * G) (a Ω), b Ω⟫_ℂ := by
  intro a ha b hb
  have h1 := hK (b Ω) (s (a Ω)) ((star s) (b Ω)) (a Ω) ⟪b Ω, (G * s - s * G) (a Ω)⟫_ℂ 0 ?_
  · rw [← adjR, ← inner_sub_right] at h1
    have h2 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
    rw [← inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) ((G * s - s * G) (a Ω)), ← h2]; rfl
  · intro u hu
    have hu' := h.UnB hu
    have e1 : VV Y Ω (star u) (s (a Ω)) = s (a Ω) := VV_b h hu'.star (mul_mem hs ha)
    have e2 : VV Y Ω (star u) (a Ω) = a Ω := VV_b h hu'.star ha
    have e3 : VV Y Ω (star u) (b Ω) = b Ω := VV_b h hu'.star hb
    have e4 : VV Y Ω (star u) ((star s) (b Ω)) = (star s) (b Ω) :=
      VV_b h hu'.star (mul_mem (star_mem hs) hb)
    have e5 : ⟪b Ω, (VV Y Ω u * G * VV Y Ω (star u)) (s (a Ω))⟫_ℂ = ⟪b Ω, G (s (a Ω))⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR, VV_star h hu', e1, e3]
    have e6 : ⟪(star s) (b Ω), (VV Y Ω u * G * VV Y Ω (star u)) (a Ω)⟫_ℂ = ⟪b Ω, s (G (a Ω))⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, adjR, VV_star h hu', e2, e4, ← adjR]
    rw [e5, e6, ← inner_sub_right]
    have e7 : (G * s - s * G) (a Ω) = G (s (a Ω)) - s (G (a Ω)) := rfl
    rw [e7, sub_self, norm_zero]


/-- A projection of trace one half style decomposition: `r` orthogonal projections of equal trace in the
relative commutant of `F j`, with `r` as large as we want. -/
private lemma rel_proj (h : Ctx Y L B Ω) {S T : StarSubalgebra ℂ (E →L[ℂ] E)} (hST : S ≤ T)
    (hT : ∀ x ∈ T, x ∈ Y true) {k m : ℕ} (hk : 0 < k) (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (χ : T ≃⋆ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ∃ (r : ℕ) (q : Fin r → E →L[ℂ] E), (m : ℝ) = r * k ∧ (∀ i, q i ∈ T) ∧ (∀ i, star (q i) = q i) ∧
      (∀ i j, q i * q j = if i = j then q i else 0) ∧ ∑ i, q i = 1 ∧
      (∀ i, ∀ x ∈ S, x * q i = q i * x) ∧
      ∀ i, ∀ x ∈ S, ⟪Ω, (x * q i) Ω⟫_ℂ = ⟪Ω, x Ω⟫_ℂ * (1 / (r : ℂ)) := by
  haveI : NeZero k := ⟨hk.ne'⟩
  -- matrix units of `S`
  let e : Fin k → Fin k → E →L[ℂ] E := fun a b => ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E)
  have heS : ∀ a b, e a b ∈ S := fun a b => (ψ.symm (Matrix.single a b 1)).2
  have hes : ∀ a b, star (e a b) = e b a := by
    intro a b
    change star ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E) = _
    rw [← StarMemClass.coe_star, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
      star_one]
  have hem : ∀ a b c d, e a b * e c d = if b = c then e a d else 0 := by
    intro a b c d
    change ((ψ.symm (Matrix.single a b 1) : S) : E →L[ℂ] E) * ((ψ.symm (Matrix.single c d 1) : S) : E →L[ℂ] E) = _
    rw [← MulMemClass.coe_mul, ← map_mul]
    by_cases hbc : b = c
    · subst hbc; rw [if_pos rfl, Matrix.single_mul_single_same, one_mul]
    · rw [if_neg hbc, Matrix.single_mul_single_of_ne _ _ _ _ hbc, map_zero]; rfl
  have he1 : ∑ a, e a a = 1 := by
    have h1 : ∑ a : Fin k, Matrix.single a a (1 : ℂ) = 1 := Matrix.sum_single_one
    have h2 : ((ψ.symm (∑ a : Fin k, Matrix.single a a (1 : ℂ)) : S) : E →L[ℂ] E) = 1 := by
      rw [h1, map_one]; rfl
    rw [map_sum, AddSubmonoidClass.coe_finset_sum] at h2
    exact h2
  have hexp : ∀ x ∈ S, ∃ c : Fin k → Fin k → ℂ, x = ∑ a, ∑ b, c a b • e a b := by
    intro x hx
    refine ⟨fun a b => ψ ⟨x, hx⟩ a b, ?_⟩
    have h1 : ψ ⟨x, hx⟩ = ∑ a, ∑ b, (ψ ⟨x, hx⟩ a b) • Matrix.single a b (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (ψ ⟨x, hx⟩)]
      simp
    have h2 := congrArg (fun M => ((ψ.symm M : S) : E →L[ℂ] E)) h1
    simp only [StarAlgEquiv.symm_apply_apply, map_sum, AddSubmonoidClass.coe_finset_sum, map_smul] at h2
    exact h2
  let o : Fin k := ⟨0, hk⟩
  -- the minimal projections of `T` below `e o o`
  let P : Matrix (Fin m) (Fin m) ℂ := χ ⟨e o o, hST (heS o o)⟩
  have hPs : star P = P := by
    change star (χ _) = χ _
    rw [← map_star]; congr 1; exact Subtype.ext (hes o o)
  have hPP : P * P = P := by
    change χ _ * χ _ = χ _
    rw [← map_mul]; congr 1; refine Subtype.ext ?_
    change e o o * e o o = e o o
    rw [hem, if_pos rfl]
  have hPH : P.IsHermitian := hPs
  let lam := Matrix.IsHermitian.eigenvalues hPH
  obtain ⟨U, hU1, hU2, hdiag⟩ : ∃ U : Matrix (Fin m) (Fin m) ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      star U * P * U = Matrix.diagonal fun i => (lam i : ℂ) := by
    refine ⟨(Matrix.IsHermitian.eigenvectorUnitary hPH : Matrix (Fin m) (Fin m) ℂ),
      (Unitary.mem_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hPH).2).1,
      (Unitary.mem_iff.mp (Matrix.IsHermitian.eigenvectorUnitary hPH).2).2, ?_⟩
    have h1 := Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hPH
    rw [Unitary.conjStarAlgAut_star_apply] at h1
    exact h1
  have hlam : ∀ i, (lam i : ℂ) * lam i = lam i := by
    intro i
    have h1 : (star U * P * U) * (star U * P * U) =
        star U * P * U := by
      calc _ = star U * P * (U * star U) * P * U := by
            simp only [Matrix.mul_assoc]
        _ = star U * (P * P) * U := by
            rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP]
    rw [hdiag, Matrix.diagonal_mul_diagonal] at h1
    have h2 := congrFun (congrFun h1 i) i
    simpa using h2
  let D : Fin m → Matrix (Fin m) (Fin m) ℂ :=
    fun i => U * Matrix.single i i 1 * star U
  let p : Fin m → E →L[ℂ] E := fun i => ((χ.symm (D i) : T) : E →L[ℂ] E)
  have hpT : ∀ i, p i ∈ T := fun i => (χ.symm (D i)).2
  have hDs : ∀ i, star (D i) = D i := by
    intro i
    simp only [D, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hps : ∀ i, star (p i) = p i := by
    intro i
    change star ((χ.symm (D i) : T) : E →L[ℂ] E) = _
    rw [← StarMemClass.coe_star, ← map_star, hDs]
  have hDD : ∀ i j, D i * D j = if i = j then D i else 0 := by
    intro i j
    have h1 : D i * D j = U * (Matrix.single i i 1 *
        (star U * U) * Matrix.single j j 1) * star U := by
      simp only [D, Matrix.mul_assoc]
    rw [h1, hU1, Matrix.mul_one]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, Matrix.single_mul_single_same, one_mul]
    · rw [if_neg hij, Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.mul_zero, Matrix.zero_mul]
  have hpp : ∀ i j, p i * p j = if i = j then p i else 0 := by
    intro i j
    change ((χ.symm (D i) : T) : E →L[ℂ] E) * ((χ.symm (D j) : T) : E →L[ℂ] E) = _
    rw [← MulMemClass.coe_mul, ← map_mul, hDD]
    split_ifs
    · rfl
    · rw [map_zero]; rfl
  have hPD : ∀ i, P * D i = (lam i : ℂ) • D i := by
    intro i
    have h1 : P * U = U * Matrix.diagonal fun i => (lam i : ℂ) := by
      rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    calc P * D i = (P * U) * Matrix.single i i 1 * star U := by
          simp only [D, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single i i 1) * star U := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = _ := by
          have h2 : Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.single i i 1 =
              (lam i : ℂ) • Matrix.single i i (1 : ℂ) := by
            ext a b
            rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply]
            by_cases h3 : i = a ∧ i = b
            · rw [if_pos h3, h3.1]; rfl
            · rw [if_neg h3]; simp
          rw [h2, Matrix.mul_smul, Matrix.smul_mul]
  have hep : ∀ i, e o o * p i = (lam i : ℂ) • p i := by
    intro i
    have h1 := congrArg (fun M => ((χ.symm M : T) : E →L[ℂ] E)) (hPD i)
    simp only [map_mul, map_smul, P, StarAlgEquiv.symm_apply_apply] at h1
    exact h1
  have hpe : ∀ i, p i * e o o = (lam i : ℂ) • p i := by
    intro i
    have h1 := congrArg star (hep i)
    rw [star_mul, hps, hes, star_smul, hps] at h1
    simpa using h1
  have hsum : ∑ i, p i = 1 := by
    have h1 : ∑ i, D i = 1 := by
      simp only [D]
      rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one, Matrix.mul_one, hU2]
    have h2 : ((χ.symm (∑ i, D i) : T) : E →L[ℂ] E) = 1 := by rw [h1, map_one]; rfl
    rw [map_sum, AddSubmonoidClass.coe_finset_sum] at h2
    exact h2
  -- equal traces
  have htr1 : ∀ i j, ⟪Ω, p i Ω⟫_ℂ = ⟪Ω, p j Ω⟫_ℂ := by
    intro i j
    let w : Fin m → Fin m → E →L[ℂ] E := fun i j => ((χ.symm (U *
      Matrix.single i j 1 * star U) : T) : E →L[ℂ] E)
    have hw : ∀ i j, w i j * w j i = p i := by
      intro i j
      change ((χ.symm _ : T) : E →L[ℂ] E) * ((χ.symm _ : T) : E →L[ℂ] E) = ((χ.symm (D i) : T) : E →L[ℂ] E)
      rw [← MulMemClass.coe_mul, ← map_mul]
      congr 2
      calc _ = U * (Matrix.single i j 1 *
          (star U * U) * Matrix.single j i 1) * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.mul_one, Matrix.single_mul_single_same, one_mul]
    rw [← hw i j, h.tr (hT _ (χ.symm _).2) (hT _ (χ.symm _).2), hw j i]
  have htrp : ∀ i, (m : ℂ) * ⟪Ω, p i Ω⟫_ℂ = 1 := by
    intro i
    have h1 : ⟪Ω, (∑ j, p j) Ω⟫_ℂ = 1 := by
      rw [hsum, one_apply_eq_self, insq, h.hΩ]; norm_num
    rw [ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_congr rfl fun j _ => htr1 j i] at h1
    simpa using h1
  have hm : (m : ℂ) ≠ 0 := by
    intro h0
    have hm0 : m = 0 := by exact_mod_cast h0
    subst hm0
    have h1 : (1 : E →L[ℂ] E) = 0 := by rw [← hsum]; simp
    have h2 := congrArg (fun T : E →L[ℂ] E => T Ω) h1
    simp only [one_apply_eq_self, ContinuousLinearMap.zero_apply] at h2
    have := h.hΩ; rw [h2, norm_zero] at this; exact zero_ne_one this
  -- the projections with eigenvalue one
  let I := {i : Fin m // (lam i : ℂ) = 1}
  classical
  have hlam' : ∀ i, (lam i : ℂ) = 1 ∨ (lam i : ℂ) = 0 := by
    intro i
    by_cases h0 : (lam i : ℂ) = 0
    · exact Or.inr h0
    · exact Or.inl (mul_right_cancel₀ h0 (by rw [hlam i, one_mul]))
  have hsumI : ∑ i : I, p i.1 = e o o := by
    have h1 : e o o = ∑ i, (lam i : ℂ) • p i := by
      rw [← Finset.sum_congr rfl fun i _ => hep i, ← Finset.mul_sum, hsum, mul_one]
    rw [h1]
    have h2 : ∀ i, (lam i : ℂ) • p i = if (lam i : ℂ) = 1 then p i else 0 := by
      intro i
      rcases hlam' i with h3 | h3
      · rw [if_pos h3, h3, one_smul]
      · rw [if_neg (by rw [h3]; exact zero_ne_one), h3, zero_smul]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => (lam i : ℂ) = 1) (by simp) p).symm
  let q : I → E →L[ℂ] E := fun i => ∑ a, e a o * p i.1 * e o a
  have hpI : ∀ i : I, e o o * p i.1 = p i.1 := fun i => by rw [hep, i.2, one_smul]
  have hpI' : ∀ i : I, p i.1 * e o o = p i.1 := fun i => by rw [hpe, i.2, one_smul]
  have hq1 : ∑ i, q i = 1 := by
    simp only [q]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsumI, hem, if_true]
    exact he1
  have heq : ∀ a b (i : I), e a b * q i = e a o * p i.1 * e o b := by
    intro a b i
    simp only [q]
    rw [Finset.mul_sum, Finset.sum_eq_single b]
    · rw [← mul_assoc, ← mul_assoc, hem, if_pos rfl]
    · intro c _ hc
      rw [← mul_assoc, ← mul_assoc, hem, if_neg (Ne.symm hc), zero_mul, zero_mul]
    · simp
  have hqe : ∀ a b (i : I), q i * e a b = e a o * p i.1 * e o b := by
    intro a b i
    simp only [q]
    rw [Finset.sum_mul, Finset.sum_eq_single a]
    · rw [mul_assoc, hem, if_pos rfl]
    · intro c _ hc
      rw [mul_assoc, hem, if_neg hc, mul_zero]
    · simp
  have hqT : ∀ i, q i ∈ T := fun i => sum_mem fun a _ =>
    mul_mem (mul_mem (hST (heS a o)) (hpT _)) (hST (heS o a))
  have hqq : ∀ i j, q i * q j = if i = j then q i else 0 := by
    intro i j
    have h1 : q i * q j = ∑ a, e a o * (p i.1 * p j.1) * e o a := by
      conv_lhs => simp only [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc (e a o * p i.1)]
      have h2 := heq o a j
      simp only [q] at h2
      rw [h2, hpI]
      simp only [mul_assoc]
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp only [hpp, if_true]; rfl
    · have h3 : i.1 ≠ j.1 := fun h' => hij (Subtype.ext h')
      simp [hpp, if_neg h3, if_neg hij]
  have hqtr : ∀ i, ∀ a b, ⟪Ω, (e a b * q i) Ω⟫_ℂ = if a = b then ⟪Ω, p i.1 Ω⟫_ℂ else 0 := by
    intro i a b
    rw [heq, h.tr (hT _ (mul_mem (hST (heS a o)) (hpT _))) (hT _ (hST (heS o b))), ← mul_assoc, hem]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl, hpI]
    · rw [if_neg (Ne.symm hab), if_neg hab, zero_mul]; simp
  have heo : ∀ a b, ⟪Ω, e a b Ω⟫_ℂ = if a = b then ⟪Ω, e o o Ω⟫_ℂ else 0 := by
    intro a b
    have h1 : e a b = e a o * e o b := by rw [hem, if_pos rfl]
    rw [h1, h.tr (hT _ (hST (heS a o))) (hT _ (hST (heS o b))), hem]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm hab), if_neg hab]; simp
  have hko : (k : ℂ) * ⟪Ω, e o o Ω⟫_ℂ = 1 := by
    have h1 : ⟪Ω, (∑ a, e a a) Ω⟫_ℂ = 1 := by
      rw [he1, one_apply_eq_self, insq, h.hΩ]; norm_num
    rw [ContinuousLinearMap.sum_apply, inner_sum] at h1
    rw [Finset.sum_congr rfl fun a _ => (heo a a).trans (if_pos rfl)] at h1
    simpa using h1
  have hro : ∀ i : I, ⟪Ω, e o o Ω⟫_ℂ = (Fintype.card I : ℂ) * ⟪Ω, p i.1 Ω⟫_ℂ := by
    intro i
    rw [← hsumI, ContinuousLinearMap.sum_apply, inner_sum,
      Finset.sum_congr rfl fun (j : I) _ => htr1 j.1 i.1]
    simp
  have hne : Nonempty I := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : e o o = 0 := by rw [← hsumI]; simp
    rw [h1] at hko; simp at hko
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmr : (m : ℂ) = Fintype.card I * k := by
    obtain ⟨i⟩ := hne
    have h1 := htrp i.1
    have h2 := hko
    rw [hro i] at h2
    have h3 : ⟪Ω, p i.1 Ω⟫_ℂ ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
    apply mul_right_cancel₀ h3
    rw [h1]; linear_combination -h2
  let ev := Fintype.equivFin I
  have hr0 : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨Fintype.card I, fun i => q (ev.symm i), by exact_mod_cast hmr, fun i => hqT _, fun i => ?_,
    fun i j => ?_, ?_, fun i x hx => ?_, fun i x hx => ?_⟩
  · simp only [q, star_sum, star_mul, hes, hps, mul_assoc]
  · rw [hqq]; simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [← hq1]; exact Equiv.sum_comp ev.symm q
  · obtain ⟨c, hc⟩ := hexp x hx
    rw [hc]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, heq, hqe]
  · obtain ⟨c, hc⟩ := hexp x hx
    have h1 : ⟪Ω, p (ev.symm i).1 Ω⟫_ℂ = ⟪Ω, e o o Ω⟫_ℂ * (1 / (Fintype.card I : ℂ)) := by
      rw [hro (ev.symm i)]; field_simp
    rw [hc]
    simp only [Finset.sum_mul, smul_mul_assoc, ContinuousLinearMap.sum_apply, inner_sum,
      ContinuousLinearMap.smul_apply, inner_smul_right, hqtr]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [heo a b, h1]
    split_ifs <;> ring

private lemma sum_mod (N : ℕ) (f : ℕ → ℂ) (hf : ∀ i, f (i + N) = f i) (q : ℕ) :
    ∑ i ∈ Finset.range (N * q), f i = q * ∑ i ∈ Finset.range N, f i := by
  have hf' : ∀ q i, f (N * q + i) = f i := by
    intro q
    induction q with
    | zero => intro i; simp
    | succ q ih => intro i; rw [show N * (q + 1) + i = (N * q + i) + N by ring, hf, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_congr rfl fun i _ => hf' q i]
    push_cast; ring

/-- Averages over long periodic sequences. -/
private lemma avg_period {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) {r : ℕ}
    (hr : 0 < r) : ‖(∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩) * (1 / (r : ℂ)) - (1 / (N : ℂ)) * ∑ n, f n‖ ≤
      2 * N * C / r := by
  let g : ℕ → ℂ := fun i => f ⟨i % N, Nat.mod_lt _ hN⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, hN⟩)
  have h1 : ∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩ = ∑ i ∈ Finset.range r, g i :=
    Fin.sum_univ_eq_sum_range g r
  have h2 : ∑ n, f n = ∑ i ∈ Finset.range N, g i := by
    rw [← Fin.sum_univ_eq_sum_range g N]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  have h3 : ∑ i ∈ Finset.range r, g i = (r / N : ℕ) * ∑ n, f n +
      ∑ i ∈ Finset.range (r % N), g (N * (r / N) + i) := by
    conv_lhs => rw [← Nat.div_add_mod r N, Finset.sum_range_add]
    rw [sum_mod N g (fun i => by simp only [g, Nat.add_mod_right]), h2]
  set s := ∑ n, f n with hs
  set t := ∑ i ∈ Finset.range (r % N), g (N * (r / N) + i) with ht
  have hsn : ‖s‖ ≤ N * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC i).trans (by simp))
  have hrN : r % N < N := Nat.mod_lt _ hN
  have htn : ‖t‖ ≤ N * C := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hC _).trans ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrN.le) hC0
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdm : (r : ℂ) = N * (r / N : ℕ) + (r % N : ℕ) := by exact_mod_cast (Nat.div_add_mod r N).symm
  have e : (∑ i : Fin r, f ⟨i.val % N, Nat.mod_lt _ hN⟩) * (1 / (r : ℂ)) - (1 / (N : ℂ)) * s =
      (t - ((r % N : ℕ) / (N : ℂ)) * s) * (1 / (r : ℂ)) := by
    rw [h1, h3]
    have h5 : ((r / N : ℕ) : ℂ) = (r - (r % N : ℕ)) / N := by rw [hdm]; field_simp; push_cast; ring
    rw [h5]; field_simp; ring
  rw [e, norm_mul]
  have h6 : ‖(1 / (r : ℂ))‖ = 1 / r := by simp
  have h7 : ‖((r % N : ℕ) / (N : ℂ))‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hrN.le
  have h8 : ‖t - ((r % N : ℕ) / (N : ℂ)) * s‖ ≤ 2 * N * C := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul h7 hsn (norm_nonneg _) zero_le_one
    linarith
  rw [h6, mul_one_div]
  gcongr

private lemma un_opnorm' {D : StarSubalgebra ℂ (E →L[ℂ] E)} {u : E →L[ℂ] E} (hu : Un D u) : ‖u‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  have h1 : ⟪u ξ, u ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [adjL, ← mul_apply_eq_comp, hu.2.1, one_apply_eq_self]
  rw [insq, insq] at h1
  have h2 : ‖u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h1
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2)

/-- Block diagonal unitaries: one conjugation has almost the same matrix entries on `F j` as the average of
finitely many conjugations. -/
private lemma mix (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {N : ℕ} (hN : 0 < N) (j : ℕ) (hj : 0 < j) (g : Fin N → E →L[ℂ] E) (hg : ∀ n, Un (F j) (g n)) {ε : ℝ}
    (hε : 0 < ε) : ∃ v, Un B v ∧ ∀ x ∈ F j, ∀ y ∈ F j,
      ‖⟪y Ω, th v x Ω⟫_ℂ - (1 / (N : ℂ)) * ∑ n, ⟪y Ω, th (g n) x Ω⟫_ℂ‖ ≤ ε * (‖y‖ * ‖x‖) := by
  obtain ⟨k, hjk, ⟨ψ⟩⟩ := hFm j
  have hk : 0 < k := by omega
  obtain ⟨M, hM⟩ := exists_nat_gt (k * (2 * N) / ε)
  obtain ⟨m, hMm, ⟨χ⟩⟩ := hFm (max j M)
  have hFjY : ∀ i, ∀ x ∈ F i, x ∈ Y true := fun i x hx => h.Ble ((hFB x).mpr ⟨i, hx⟩)
  obtain ⟨r, q, hmr, hqT, hqs, hqq, hq1, hqc, hqt⟩ :=
    rel_proj h (hF (le_max_left j M)) (hFjY _) hk ψ χ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hMm' : (M : ℝ) ≤ m := by exact_mod_cast (le_max_right j M).trans hMm
  have hrbig : 2 * N / ε < r := by
    have h1 : k * (2 * N) / ε < r * k := by rw [← hmr]; linarith
    have h2 : k * (2 * N) / ε = (2 * N / ε) * k := by ring
    rw [h2] at h1
    exact lt_of_mul_lt_mul_right h1 hk'.le
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hrbig
  have hr : 0 < r := by exact_mod_cast hr0
  let σ : Fin r → Fin N := fun i => ⟨i.val % N, Nat.mod_lt _ hN⟩
  let v : E →L[ℂ] E := ∑ i, g (σ i) * q i
  have hgq : ∀ n i, g n * q i = q i * g n := fun n i => hqc i _ (hg n).1
  have hgq' : ∀ n i, star (g n) * q i = q i * star (g n) := fun n i => hqc i _ (star_mem (hg n).1)
  have hvs : star v = ∑ i, q i * star (g (σ i)) := by
    simp only [v, star_sum, star_mul, hqs]
  have hvx : ∀ x ∈ F j, th v x = ∑ i, th (g (σ i)) x * q i := by
    intro x hx
    rw [th, hvs]
    simp only [v]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have h1 := hqc i x hx
      calc g (σ i) * q i * x * (q i * star (g (σ i))) = g (σ i) * (q i * (x * q i)) * star (g (σ i)) := by
            simp only [mul_assoc]
        _ = g (σ i) * (q i * q i * x) * star (g (σ i)) := by rw [h1]; simp only [mul_assoc]
        _ = g (σ i) * (x * q i) * star (g (σ i)) := by rw [hqq, if_pos rfl, h1]
        _ = g (σ i) * x * (q i * star (g (σ i))) := by simp only [mul_assoc]
        _ = _ := by rw [← hgq', th]; simp only [mul_assoc]
    · intro b _ hb
      have h1 := hqc b x hx
      calc g (σ i) * q i * x * (q b * star (g (σ b))) = g (σ i) * (q i * (x * q b)) * star (g (σ b)) := by
            simp only [mul_assoc]
        _ = g (σ i) * (q i * q b * x) * star (g (σ b)) := by rw [h1]; simp only [mul_assoc]
        _ = 0 := by rw [hqq, if_neg (Ne.symm hb)]; simp
    · simp
  have hv1 : v * star v = 1 := by
    have h1 := hvx 1 (one_mem _)
    rw [th, mul_one] at h1
    have h2 : ∀ i, th (g (σ i)) 1 * q i = q i := fun i => by rw [th, mul_one, (hg _).2.2, one_mul]
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i, hq1]
  have hv2 : star v * v = 1 := by
    rw [hvs]
    simp only [v]
    rw [Finset.sum_mul, ← hq1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · calc q i * star (g (σ i)) * (g (σ i) * q i) = q i * (star (g (σ i)) * g (σ i)) * q i := by
            simp only [mul_assoc]
        _ = q i := by rw [(hg _).2.1, mul_one, hqq, if_pos rfl]
    · intro b _ hb
      calc q i * star (g (σ i)) * (g (σ b) * q b) = q i * (star (g (σ i)) * (g (σ b) * q b)) := by
            simp only [mul_assoc]
        _ = q i * (star (g (σ i)) * (q b * g (σ b))) := by rw [hgq]
        _ = q i * (star (g (σ i)) * q b) * g (σ b) := by simp only [mul_assoc]
        _ = (q i * q b) * star (g (σ i)) * g (σ b) := by rw [hgq']; simp only [mul_assoc]
        _ = 0 := by rw [hqq, if_neg (Ne.symm hb)]; simp
    · simp
  have hvB : v ∈ B := (hFB v).mpr ⟨max j M, sum_mem fun i _ =>
    mul_mem (hF (le_max_left j M) (hg _).1) (hqT i)⟩
  refine ⟨v, ⟨hvB, hv2, hv1⟩, fun x hx y hy => ?_⟩
  let f : Fin N → ℂ := fun n => ⟪y Ω, th (g n) x Ω⟫_ℂ
  have hf : ∀ n, ‖f n‖ ≤ ‖y‖ * ‖x‖ := by
    intro n
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖y Ω‖ ≤ ‖y‖ := by simpa [h.hΩ] using y.le_opNorm Ω
    have h2 : ‖th (g n) x Ω‖ ≤ ‖x‖ := by
      have h3 : ‖th (g n) x‖ ≤ ‖x‖ := by
        calc ‖g n * x * star (g n)‖ ≤ ‖g n * x‖ * ‖star (g n)‖ := norm_mul_le _ _
          _ ≤ (‖g n‖ * ‖x‖) * ‖star (g n)‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * ‖x‖) * 1 := by
              have a1 := un_opnorm' (hg n)
              have a2 := un_opnorm' (hg n).star
              gcongr
          _ = ‖x‖ := by ring
      have h4 : ‖th (g n) x Ω‖ ≤ ‖th (g n) x‖ := by simpa [h.hΩ] using (th (g n) x).le_opNorm Ω
      exact h4.trans h3
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have e1 : ⟪y Ω, th v x Ω⟫_ℂ = (∑ i : Fin r, f (σ i)) * (1 / (r : ℂ)) := by
    rw [hvx x hx, ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hqt i (star y * th (g (σ i)) x) (mul_mem (star_mem hy) (th_mem (hg _) hx))
    rw [adjL]
    change ⟪Ω, (star y * (th (g (σ i)) x * q i)) Ω⟫_ℂ = _
    rw [← mul_assoc, h1]
    congr 1
    change _ = ⟪y Ω, th (g (σ i)) x Ω⟫_ℂ
    rw [adjL]; rfl
  rw [e1]
  refine (avg_period hN f hf hr).trans ?_
  have h2 : 2 * (N : ℝ) ≤ ε * r := by
    have := (div_lt_iff₀ hε).mp hrbig; linarith
  rw [div_le_iff₀ hr0]
  have h3 : 0 ≤ ‖y‖ * ‖x‖ := by positivity
  calc 2 * (N : ℝ) * (‖y‖ * ‖x‖) ≤ (ε * r) * (‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring


/-- The words as a multilinear map in the `D` letters. -/
private def WL (Ω : E) (k : ℕ) (a : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) :
    MultilinearMap ℂ (fun _ : Fin k => E →L[ℂ] E) E :=
  (ContinuousLinearMap.apply ℂ E (b Ω) : (E →L[ℂ] E) →ₗ[ℂ] E).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ k (E →L[ℂ] E)).compLinearMap fun i => LinearMap.mulLeft ℂ (a i))

private lemma WL_apply (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) : WL Ω k a b d = WW Ω k a d b := by
  change (List.ofFn fun i => a i * d i).prod (b Ω) = _
  induction k with
  | zero => simp [WW]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih (fun i => a i.succ) (fun i => d i.succ)]; rfl

private lemma WW_smul (k : ℕ) (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) (c : Fin k → ℂ) :
    WW Ω k a (fun i => c i • d i) b = (∏ i, c i) • WW Ω k a d b := by
  rw [← WL_apply, ← WL_apply, MultilinearMap.map_smul_univ]

private lemma WW_sum (k n : ℕ) (a : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E) (c : Fin n → ℂ)
    (z : Fin k → Fin n → E →L[ℂ] E) :
    WW Ω k a (fun i => ∑ m, c m • z i m) b =
      ∑ σ : Fin k → Fin n, (∏ i, c (σ i)) • WW Ω k a (fun i => z i (σ i)) b := by
  rw [← WL_apply, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, WL_apply]

private lemma weak_dense {S : Set E} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤) {ξ : ℕ → E} {ζ : E}
    {C : ℝ} (hC : ∀ n, ‖ξ n‖ ≤ C)
    (h : ∀ η ∈ S, Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ)) (η : E) :
    Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ) := by
  have h1 : ∀ η ∈ Submodule.span ℂ S, Filter.Tendsto (fun n => ⟪η, ξ n⟫_ℂ) Filter.atTop (nhds ⟪η, ζ⟫_ℂ) := by
    intro η hη
    induction hη using Submodule.span_induction with
    | mem η hη => exact h η hη
    | zero => simp only [inner_zero_left]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [inner_add_left]; exact hx.add hy
    | smul c x _ hx => simp only [inner_smul_left]; exact hx.const_mul _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hη : η ∈ closure (Submodule.span ℂ S : Set E) := by
    have : η ∈ (Submodule.span ℂ S).topologicalClosure := by rw [hS]; trivial
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : 0 < C + ‖ζ‖ + 1 := by positivity
  obtain ⟨η', hη', hd⟩ := Metric.mem_closure_iff.mp hη (ε / (2 * (C + ‖ζ‖ + 1))) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h1 η' hη') (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 hd ⊢
  have e : ⟪η, ξ n⟫_ℂ - ⟪η, ζ⟫_ℂ = (⟪η - η', ξ n⟫_ℂ - ⟪η - η', ζ⟫_ℂ) + (⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ) := by
    simp only [inner_sub_left]; ring
  rw [e]
  have h3 : ‖⟪η - η', ξ n⟫_ℂ‖ ≤ ‖η - η'‖ * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  have h4 : ‖⟪η - η', ζ⟫_ℂ‖ ≤ ‖η - η'‖ * ‖ζ‖ := norm_inner_le_norm _ _
  have h5 : ‖η - η'‖ * (C + ‖ζ‖) ≤ ε / 2 := by
    calc ‖η - η'‖ * (C + ‖ζ‖) ≤ (ε / (2 * (C + ‖ζ‖ + 1))) * (C + ‖ζ‖ + 1) :=
          mul_le_mul hd.le (by linarith) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  calc _ ≤ ‖⟪η - η', ξ n⟫_ℂ - ⟪η - η', ζ⟫_ℂ‖ + ‖⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ‖ := norm_add_le _ _
    _ ≤ (‖⟪η - η', ξ n⟫_ℂ‖ + ‖⟪η - η', ζ⟫_ℂ‖) + ‖⟪η', ξ n⟫_ℂ - ⟪η', ζ⟫_ℂ‖ := by
        gcongr; exact norm_sub_le _ _
    _ < ε := by linarith

private lemma weak_word (h : Ctx Y L B Ω) {k : ℕ} {a : Fin k → E →L[ℂ] E} {b : E →L[ℂ] E} (ha : ValA Y Ω a)
    (hb : b ∈ Y false) {x : ℕ → Fin k → E →L[ℂ] E} {x' : Fin k → E →L[ℂ] E}
    (hx : ∀ n i, Cen Y Ω true (x n i)) (hx' : ∀ i, Cen Y Ω true (x' i)) {C : ℝ}
    (hC : ∀ n, ‖WW Ω k a (x n) b‖ ≤ C)
    (hw : ∀ i, ∀ y ∈ B, Filter.Tendsto (fun n => ⟪y Ω, x n i Ω⟫_ℂ) Filter.atTop (nhds ⟪y Ω, x' i Ω⟫_ℂ)) (η : E) :
    Filter.Tendsto (fun n => ⟪η, WW Ω k a (x n) b⟫_ℂ) Filter.atTop (nhds ⟪η, WW Ω k a x' b⟫_ℂ) := by
  refine weak_dense (Wds_dense h.hΩ h.hcyc h.hL h.hB) hC ?_ η
  rintro _ ⟨l, a', d', b', ha', hd', hdB, hb', rfl⟩
  by_cases hkl : l = k
  · subst hkl
    simp only [WW_gram h.hΩ h.hfree hb' hb l _ _ _ _ ha' ha hd' (hx _),
      WW_gram h.hΩ h.hfree hb' hb l _ _ _ _ ha' ha hd' hx']
    exact (tendsto_finset_prod _ fun i _ => hw i _ (hdB i)).const_mul _
  · simp only [WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hkl ha' ha hd' (hx _),
      WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hkl ha' ha hd' hx']
    exact tendsto_const_nhds

private lemma th_adj (h : Ctx Y L B Ω) {u x y : E →L[ℂ] E} (hu : Un (Y true) u) (hx : x ∈ Y true)
    (hy : y ∈ Y true) : ⟪x Ω, th (star u) y Ω⟫_ℂ = starRingEnd ℂ ⟪y Ω, th u x Ω⟫_ℂ := by
  rw [inner_conj_symm, adjL, adjL (th u x), ← mul_apply_eq_comp, ← mul_apply_eq_comp]
  have e1 : star x * th (star u) y = (star x * star u) * (y * u) := by
    simp only [th, star_star, mul_assoc]
  have e2 : star (th u x) * y = u * (star x * star u * y) := by
    simp only [th, star_mul, star_star, mul_assoc]
  rw [e1, e2, h.tr hu.1 (mul_mem (mul_mem (star_mem hx) (star_mem hu.1)) hy)]
  simp only [mul_assoc]

private def Av {ι : Type} [Fintype ι] (g : ι → E →L[ℂ] E) (x : E →L[ℂ] E) : E →L[ℂ] E :=
  (1 / (Fintype.card ι : ℂ)) • ∑ n, th (g n) x

private lemma Av_cen (h : Ctx Y L B Ω) {ι : Type} [Fintype ι] {g : ι → E →L[ℂ] E} (hg : ∀ n, Un (Y true) (g n))
    {x : E →L[ℂ] E} (hx : Cen Y Ω true x) : Cen Y Ω true (Av g x) := by
  refine ⟨(Y true).smul_mem (sum_mem fun n _ => (th_cen h (hg n) hx).1) _, ?_⟩
  rw [Av, ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.sum_apply, sum_inner,
    Finset.sum_eq_zero fun n _ => (th_cen h (hg n) hx).2, mul_zero]

/-- Invariance under averages of conjugations. -/
private lemma inv_avg (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {ι : Type} [Fintype ι] [Nonempty ι] (j : ℕ) (g : ι → E →L[ℂ] E) (hg : ∀ n, Un (F j) (g n))
    {k l : ℕ} {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E} (ha : ValA Y Ω a)
    (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) (hx : ∀ i, Cen Y Ω true (x i))
    (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω l a' (fun i => Av (fun n => star (g n)) (y i)) b', T (WW Ω k a x b)⟫_ℂ =
      ⟪WW Ω l a' y b', T (WW Ω k a (fun i => Av g (x i)) b)⟫_ℂ := by
  have hFY : ∀ i, ∀ x ∈ F i, x ∈ B := fun i x hx => (hFB x).mpr ⟨i, hx⟩
  have hgY : ∀ n, Un (Y true) (g n) := fun n => h.UnB ⟨hFY _ _ (hg n).1, (hg n).2⟩
  have hN : 0 < Fintype.card ι := Fintype.card_pos
  let ev := Fintype.equivFin ι
  have hv : ∀ n : ℕ, ∃ v, Un B v ∧ ∀ x ∈ F (max n j + 1), ∀ y ∈ F (max n j + 1),
      ‖⟪y Ω, th v x Ω⟫_ℂ - (1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ‖ ≤
        (1 / ((n : ℝ) + 1)) * (‖y‖ * ‖x‖) := by
    intro n
    obtain ⟨v, hv1, hv2⟩ := mix h F hF hFm hFB hN (max n j + 1) (by omega) (fun i => g (ev.symm i))
      (fun i => ⟨hF (by omega) (hg _).1, (hg _).2⟩) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨v, hv1, fun x hx y hy => ?_⟩
    have h1 := hv2 x hx y hy
    rwa [Equiv.sum_comp ev.symm fun i => ⟪y Ω, th (g i) x Ω⟫_ℂ] at h1
  choose v hvB hv using hv
  have hvY : ∀ n, Un (Y true) (v n) := fun n => h.UnB (hvB n)
  have key : ∀ x ∈ B, ∀ y ∈ B, Filter.Tendsto (fun n => ⟪y Ω, th (v n) x Ω⟫_ℂ) Filter.atTop
      (nhds ((1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ)) := by
    intro x hx y hy
    obtain ⟨j1, hj1⟩ := (hFB x).mp hx
    obtain ⟨j2, hj2⟩ := (hFB y).mp hy
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (‖y‖ * ‖x‖)) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖y‖ * ‖x‖)
      rwa [zero_mul] at this
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (max j1 j2)] with n hn
    exact hv n x (hF (by omega) hj1) y (hF (by omega) hj2)
  have hAv : ∀ (g : ι → E →L[ℂ] E) (x y : E →L[ℂ] E),
      ⟪y Ω, Av g x Ω⟫_ℂ = (1 / (Fintype.card ι : ℂ)) * ∑ i, ⟪y Ω, th (g i) x Ω⟫_ℂ := by
    intro g x y
    rw [Av, ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.sum_apply, inner_sum]
  have l1 := weak_word h ha hb (x := fun n i => th (v n) (x i)) (x' := fun i => Av g (x i))
    (fun n i => th_cen h (hvY n) (hx i)) (fun i => Av_cen h hgY (hx i)) (C := ‖WW Ω k a x b‖)
    (fun n => by rw [← (VV_spec h (hvY n)).1 k a x b ha hx hb, VV_norm h (hvY n)])
    (fun i y hy => by rw [hAv]; exact key _ (hFY _ _ (hxF i)) y hy) ((star T) (WW Ω l a' y b'))
  have l2 := weak_word h ha' hb' (x := fun n i => th (star (v n)) (y i))
    (x' := fun i => Av (fun n => star (g n)) (y i))
    (fun n i => th_cen h (hvY n).star (hy i)) (fun i => Av_cen h (fun n => (hgY n).star) (hy i))
    (C := ‖WW Ω l a' y b'‖)
    (fun n => by rw [← (VV_spec h (hvY n).star).1 l a' y b' ha' hy hb', VV_norm h (hvY n).star])
    (fun i z hz => by
      rw [hAv]
      have hzY := h.Ble hz
      simp only [th_adj h (hvY _) hzY (hy i).1, th_adj h (hgY _) hzY (hy i).1]
      have h1 := (Complex.continuous_conj.tendsto _).comp (key z hz (y i) (hFY _ _ (hyF i)))
      simpa [Function.comp_def, map_mul, map_sum] using h1) (T (WW Ω k a x b))
  have l3 := (Complex.continuous_conj.tendsto _).comp l2
  simp only [Function.comp_def, inner_conj_symm] at l3
  have e : ∀ n, ⟪(star T) (WW Ω l a' y b'), WW Ω k a (fun i => th (v n) (x i)) b⟫_ℂ =
      ⟪WW Ω l a' (fun i => th (star (v n)) (y i)) b', T (WW Ω k a x b)⟫_ℂ := by
    intro n
    rw [← adjR, ← (VV_spec h (hvY n)).1 k a x b ha hx hb, ← mul_apply_eq_comp T, ← hT _ (hvB n),
      mul_apply_eq_comp, adjR, VV_star h (hvY n), (VV_spec h (hvY n).star).1 l a' y b' ha' hy hb']
  simp only [e] at l1
  have h5 := tendsto_nhds_unique l3 l1
  rw [h5, ← adjR]

/-- Complex combinations of conjugations. -/
private lemma inv_comb (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {n : ℕ} (hn : 0 < n) (j : ℕ) (g : Fin n → E →L[ℂ] E) (hg : ∀ m, Un (F j) (g m)) (c : Fin n → ℂ)
    {k : ℕ} {a x a' y : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E} (ha : ValA Y Ω a)
    (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) (hx : ∀ i, Cen Y Ω true (x i))
    (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω k a' (fun i => ∑ m, star (c m) • th (star (g m)) (y i)) b', T (WW Ω k a x b)⟫_ℂ =
      ⟪WW Ω k a' y b', T (WW Ω k a (fun i => ∑ m, c m • th (g m) (x i)) b)⟫_ℂ := by
  let P : MvPolynomial (Fin n) ℂ := ∑ σ : Fin k → Fin n, MvPolynomial.C
    ⟪WW Ω k a' (fun i => th (star (g (σ i))) (y i)) b', T (WW Ω k a x b)⟫_ℂ * ∏ i, MvPolynomial.X (σ i)
  let Q : MvPolynomial (Fin n) ℂ := ∑ σ : Fin k → Fin n, MvPolynomial.C
    ⟪WW Ω k a' y b', T (WW Ω k a (fun i => th (g (σ i)) (x i)) b)⟫_ℂ * ∏ i, MvPolynomial.X (σ i)
  have hP : ∀ c : Fin n → ℂ, MvPolynomial.eval c P =
      ⟪WW Ω k a' (fun i => ∑ m, star (c m) • th (star (g m)) (y i)) b', T (WW Ω k a x b)⟫_ℂ := by
    intro c
    rw [WW_sum, sum_inner]
    simp only [P, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [inner_smul_left, map_prod]
    simp only [RCLike.star_def, Complex.conj_conj]
    ring
  have hQ : ∀ c : Fin n → ℂ, MvPolynomial.eval c Q =
      ⟪WW Ω k a' y b', T (WW Ω k a (fun i => ∑ m, c m • th (g m) (x i)) b)⟫_ℂ := by
    intro c
    rw [WW_sum, map_sum T, inner_sum]
    simp only [Q, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, inner_smul_right]
    ring
  rw [← hP, ← hQ]
  congr 1
  refine MvPolynomial.funext_set (fun _ => {z : ℂ | ∃ q : ℕ, z = ((q + 1 : ℕ) : ℂ)}) (fun _ => ?_) fun z hz => ?_
  · have h1 : {z : ℂ | ∃ q : ℕ, z = ((q + 1 : ℕ) : ℂ)} = Set.range fun q : ℕ => ((q + 1 : ℕ) : ℂ) := by
      ext z; simp [eq_comm]
    rw [h1]
    refine Set.infinite_range_of_injective fun p q hpq => ?_
    have : p + 1 = q + 1 := by exact_mod_cast hpq
    omega
  · choose q hq using fun m => hz m trivial
    let ι := Σ m : Fin n, Fin (q m + 1)
    haveI : Nonempty ι := ⟨⟨⟨0, hn⟩, 0⟩⟩
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 := inv_avg h F hF hFm hFB hT j (fun p : ι => g p.1) (fun p => hg p.1) ha ha' hb hb' hx hy hxF hyF
    have e1 : ∀ w : E →L[ℂ] E, Av (fun p : ι => g p.1) w =
        (1 / (Fintype.card ι : ℂ)) • ∑ m, z m • th (g m) w := by
      intro w
      rw [Av, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hq m]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_smul_eq_nsmul]
    have e2 : ∀ w : E →L[ℂ] E, Av (fun p : ι => star (g p.1)) w =
        (1 / (Fintype.card ι : ℂ)) • ∑ m, star (z m) • th (star (g m)) w := by
      intro w
      rw [Av, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hq m]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, star_natCast]
      rw [Nat.cast_smul_eq_nsmul]
    simp only [e1, e2] at h1
    rw [WW_smul, WW_smul, map_smul, inner_smul_left, inner_smul_right] at h1
    rw [hP, hQ]
    have h2 : (starRingEnd ℂ) (∏ _i : Fin k, (1 / (Fintype.card ι : ℂ))) = ∏ _i : Fin k, (1 / (Fintype.card ι : ℂ)) := by
      simp
    rw [h2] at h1
    refine mul_left_cancel₀ ?_ h1
    rw [Finset.prod_const]
    exact pow_ne_zero _ (by simpa using hcard)


/-- Matrices as operators. -/
private def up {S : StarSubalgebra ℂ (E →L[ℂ] E)} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (E →L[ℂ] E) where
  toFun M := ((ψ.symm M : S) : E →L[ℂ] E)
  map_add' a b := by simp
  map_smul' a b := by simp

section Up
variable {S : StarSubalgebra ℂ (E →L[ℂ] E)} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)

private lemma up_mem (M : Matrix (Fin k) (Fin k) ℂ) : up ψ M ∈ S := (ψ.symm M).2

private lemma up_mul (M N : Matrix (Fin k) (Fin k) ℂ) : up ψ (M * N) = up ψ M * up ψ N := by
  change ((ψ.symm (M * N) : S) : E →L[ℂ] E) = _
  rw [map_mul]; rfl

private lemma up_star (M : Matrix (Fin k) (Fin k) ℂ) : up ψ (star M) = star (up ψ M) := by
  change ((ψ.symm (star M) : S) : E →L[ℂ] E) = _
  rw [map_star]; rfl

private lemma up_one : up ψ (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  change ((ψ.symm 1 : S) : E →L[ℂ] E) = _
  rw [map_one]; rfl

private lemma up_surj {x : E →L[ℂ] E} (hx : x ∈ S) : ∃ M, x = up ψ M :=
  ⟨ψ ⟨x, hx⟩, by change x = ((ψ.symm (ψ ⟨x, hx⟩) : S) : E →L[ℂ] E); rw [StarAlgEquiv.symm_apply_apply]⟩

private lemma up_un (u : Matrix.unitaryGroup (Fin k) ℂ) : Un S (up ψ u) := by
  refine ⟨up_mem ψ _, ?_, ?_⟩
  · rw [← up_star, ← up_mul, (Unitary.mem_iff.mp u.2).1, up_one]
  · rw [← up_star, ← up_mul, (Unitary.mem_iff.mp u.2).2, up_one]

private lemma up_th (u : Matrix.unitaryGroup (Fin k) ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    th (up ψ u) (up ψ M) = up ψ ((u : Matrix (Fin k) (Fin k) ℂ) * M * star (u : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [th, up_mul, up_mul, up_star]

private lemma up_th' (u : Matrix.unitaryGroup (Fin k) ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    th (star (up ψ u)) (up ψ M) = up ψ (star (u : Matrix (Fin k) (Fin k) ℂ) * M * (u : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [th, up_mul, up_mul, up_star, star_star]

private lemma up_tr (h : Ctx Y L B Ω) (hS : ∀ x ∈ S, x ∈ Y true) [NeZero k] (M : Matrix (Fin k) (Fin k) ℂ) :
    ⟪Ω, up ψ M Ω⟫_ℂ = M.trace / k := by
  obtain ⟨n, u, hn, hu⟩ := avg_trace k
  have h1 := congrArg (fun M => ⟪Ω, up ψ M Ω⟫_ℂ) (hu M)
  simp only [map_sum, map_smul, up_one, ← up_th, ContinuousLinearMap.sum_apply, inner_sum,
    ContinuousLinearMap.smul_apply, inner_smul_right, one_apply_eq_self, insq, h.hΩ] at h1
  rw [Finset.sum_congr rfl fun i _ => th_tr h (u := up ψ (u i)) ⟨hS _ (up_un ψ (u i)).1, (up_un ψ (u i)).2⟩
    (hS _ (up_mem ψ M))] at h1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 := mul_left_cancel₀ hn' (h1.trans (by push_cast; ring) : (n : ℂ) * _ = n * (M.trace / k))
  exact h2

private lemma up_tr0 (h : Ctx Y L B Ω) (hS : ∀ x ∈ S, x ∈ Y true) [NeZero k] {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : ⟪up ψ M Ω, Ω⟫_ℂ = 0) : M.trace = 0 := by
  have h1 := up_tr ψ h hS M
  rw [inner_eq_zero_symm.mp hM] at h1
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne k
  exact (div_eq_zero_iff.mp h1.symm).resolve_right hk

end Up

/-- `T` does not mix levels, on letters in `F j`. -/
private lemma level_F (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) {j : ℕ} (hj : 0 < j)
    {k l : ℕ} (hkl : k ≠ l) {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false)
    (hx : ∀ i, Cen Y Ω true (x i)) (hy : ∀ i, Cen Y Ω true (y i)) (hxF : ∀ i, x i ∈ F j) (hyF : ∀ i, y i ∈ F j) :
    ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0 := by
  obtain ⟨m, hjm, ⟨ψ⟩⟩ := hFm j
  haveI : NeZero m := ⟨by omega⟩
  have hS : ∀ x ∈ F j, x ∈ Y true := fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)
  obtain ⟨n, u, hn, hu⟩ := avg_trace m
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : Fin n ⊕ Fin n → E →L[ℂ] E := Sum.elim (fun i => up ψ (u i)) (fun _ => 1)
  have hg : ∀ i, Un (F j) (g i) := by
    rintro (i | i)
    · exact up_un ψ (u i)
    · exact ⟨one_mem _, by simp [g], by simp [g]⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (Fintype.card (Fin n ⊕ Fin n) : ℂ) = 2 * n := by simp; ring
  have e1 : ∀ z, Cen Y Ω true z → z ∈ F j → Av g z = (1 / 2 : ℂ) • z := by
    intro z hz hzF
    obtain ⟨M, rfl⟩ := up_surj ψ hzF
    have h0 := up_tr0 ψ h hS hz.2
    have h1 : ∑ i, th (up ψ (u i)) (up ψ M) = 0 := by
      simp only [up_th]; rw [← map_sum, hu, h0]; simp
    rw [Av, hc, Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr]
    rw [h1, zero_add]
    simp only [th, star_one, one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; field_simp
  have e2 : ∀ z, Cen Y Ω true z → z ∈ F j → Av (fun i => star (g i)) z = (1 / 2 : ℂ) • z := by
    intro z hz hzF
    obtain ⟨M, rfl⟩ := up_surj ψ hzF
    have h0 := up_tr0 ψ h hS hz.2
    have h1 : ∑ i, th (star (up ψ (u i))) (up ψ M) = 0 := by
      simp only [up_th']; rw [← map_sum, avg_trace_adj u hu h0, map_zero]
    rw [Av, hc, Fintype.sum_sum_type]
    simp only [g, Sum.elim_inl, Sum.elim_inr]
    rw [h1, zero_add]
    simp only [th, star_one, one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; field_simp
  have h1 := inv_avg h F hF hFm hFB hT j g hg ha ha' hb hb' hx hy hxF hyF
  have e3 : (fun i => Av g (x i)) = fun i => (1 / 2 : ℂ) • x i := funext fun i => e1 _ (hx i) (hxF i)
  have e4 : (fun i => Av (fun n => star (g n)) (y i)) = fun i => (1 / 2 : ℂ) • y i :=
    funext fun i => e2 _ (hy i) (hyF i)
  rw [e3, e4, WW_smul k a x b (fun _ => 1 / 2), WW_smul l a' y b' (fun _ => 1 / 2), map_smul, inner_smul_left,
    inner_smul_right] at h1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow, map_div₀, map_one,
    Complex.conj_ofNat] at h1
  by_contra h0
  have h2 := mul_right_cancel₀ h0 h1
  have h3 : ((1 / 2 : ℝ)) ^ l = (1 / 2 : ℝ) ^ k := by
    have h4 := congrArg (fun z : ℂ => ‖z‖) h2
    simpa using h4
  exact hkl (pow_right_injective₀ (by norm_num) (by norm_num) h3).symm

/-- The rank one formula, on letters in `F j`. -/
private lemma form_F (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) {j : ℕ} (hj : 2 ≤ j)
    {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) :
    (∃ x0, Cen Y Ω true x0 ∧ x0 ∈ F j ∧ ⟪x0 Ω, x0 Ω⟫_ℂ ≠ 0) ∧
    ∃ κ : ℂ, ∀ x, Cen Y Ω true x → x ∈ F j → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      (∀ i, y i ∈ F j) → ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨m, hjm, ⟨ψ⟩⟩ := hFm j
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hS : ∀ x ∈ F j, x ∈ Y true := fun x hx => h.Ble ((hFB x).mpr ⟨j, hx⟩)
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  have hpq : p ≠ q := by intro h0; have := congrArg Fin.val h0; simp [p, q] at this
  let e := up ψ (Matrix.single p q 1)
  have heF : e ∈ F j := up_mem ψ _
  have heC : Cen Y Ω true e := by
    refine ⟨hS _ heF, inner_eq_zero_symm.mp ?_⟩
    rw [up_tr ψ h hS, Matrix.trace_single_eq_of_ne _ _ _ hpq, zero_div]
  have hpair : ∀ M N : Matrix (Fin m) (Fin m) ℂ, ⟪up ψ M Ω, up ψ N Ω⟫_ℂ = (star M * N).trace / m := by
    intro M N
    rw [adjL, ← mul_apply_eq_comp, ← up_star, ← up_mul, up_tr ψ h hS]
  refine ⟨⟨e, heC, heF, ?_⟩, (m : ℂ) ^ k * ⟪WW Ω k a' (fun _ => e) b', T (WW Ω k a (fun _ => e) b)⟫_ℂ, ?_⟩
  · rw [hpair, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one,
      Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same]
    exact div_ne_zero one_ne_zero hm0
  · intro x hx hxF y hy hyF
    obtain ⟨X, rfl⟩ := up_surj ψ hxF
    choose N hN using fun i => up_surj ψ (hyF i)
    obtain ⟨n, u, c, hn, h1, h2⟩ := rank_one hpq (up_tr0 ψ h hS hx.2)
    have h3 := inv_comb h F hF hFm hFB hT hn j (fun i => up ψ (u i)) (fun i => up_un ψ (u i)) c
      (x := fun _ => e) ha ha' hb hb' (fun _ => heC) hy (fun _ => heF) hyF
    have e1 : ∑ i, c i • th (up ψ (u i)) e = up ψ X := by
      simp only [e, up_th, ← map_smul]
      rw [← map_sum, h1, Matrix.single_apply_same, one_smul]
    have e2 : ∀ i, ∑ l, star (c l) • th (star (up ψ (u l))) (y i) =
        ((m : ℂ) * ⟪up ψ X Ω, y i Ω⟫_ℂ) • e := by
      intro i
      rw [hN i, hpair]
      simp only [up_th', ← map_smul]
      rw [← map_sum, h2, map_smul]
      congr 1; field_simp
    simp only [e1, e2] at h3
    rw [← h3, WW_smul, inner_smul_left, map_prod]
    simp only [map_mul, inner_conj_symm, Finset.prod_mul_distrib, Complex.conj_natCast, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring

private lemma dense_B (h : Ctx Y L B Ω) {x : E →L[ℂ] E} (hx : Cen Y Ω true x) :
    ∃ w : ℕ → E →L[ℂ] E, (∀ n, w n ∈ B ∧ Cen Y Ω true (w n)) ∧
      Filter.Tendsto (fun n => w n Ω) Filter.atTop (nhds (x Ω)) := by
  let Z := (Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    (B.toSubalgebra.toSubmodule)).topologicalClosure
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hinv : ∀ x ∈ B, ∀ z ∈ Z, x z ∈ Z := by
    intro x hx z hz
    have h1 : ∀ ξ ∈ Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
        (B.toSubalgebra.toSubmodule), x ξ ∈ Z := by
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨x * y, mul_mem (S := StarSubalgebra ℂ (E →L[ℂ] E)) hx hy, rfl⟩
    have h2 : IsClosed (x ⁻¹' (Z : Set E)) := hZc.preimage x.continuous
    exact closure_minimal (fun ξ hξ => h1 ξ hξ) h2 hz
  have hP : Z.starProjection ∈ Set.centralizer (B : Set (E →L[ℂ] E)) :=
    fun g hg => proj_commute Z g (hinv g hg) (hinv _ (star_mem hg))
  have hΩZ : Ω ∈ Z := Submodule.le_topologicalClosure _
    ⟨1, one_mem (S := StarSubalgebra ℂ (E →L[ℂ] E)) B, by simp⟩
  have hx1 : x ∈ Set.centralizer (Set.centralizer (B : Set (E →L[ℂ] E))) := by rw [h.hB]; exact hx.1
  have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) (hx1 _ hP)
  simp only [mul_apply_eq_comp] at h2
  rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
  have h3 : x Ω ∈ Z := by rw [← h2]; exact Submodule.starProjection_apply_mem _ _
  have h4 : x Ω ∈ closure ((Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    (B.toSubalgebra.toSubmodule) : Submodule ℂ E) : Set E) := h3
  obtain ⟨ζ, hζ, hlim⟩ := mem_closure_iff_seq_limit.mp h4
  choose w hw hwζ using hζ
  have hwB : ∀ n, w n ∈ B := hw
  have hwζ' : ∀ n, w n Ω = ζ n := hwζ
  refine ⟨fun n => cn Ω (w n), fun n => ⟨sub_mem (hwB n) (B.smul_mem (one_mem _) _),
    cn_cen h.hΩ (h.Ble (hwB n))⟩, ?_⟩
  have h5 : ∀ n, cn Ω (w n) Ω = ζ n - ⟪Ω, ζ n⟫_ℂ • Ω := by
    intro n; rw [← hwζ' n]; simp [cn]
  simp only [h5]
  have h6 : Filter.Tendsto (fun n => ζ n - ⟪Ω, ζ n⟫_ℂ • Ω) Filter.atTop (nhds (x Ω - ⟪Ω, x Ω⟫_ℂ • Ω)) :=
    hlim.sub ((Filter.Tendsto.inner tendsto_const_nhds hlim).smul_const Ω)
  rwa [inner_eq_zero_symm.mp hx.2, zero_smul, sub_zero] at h6

private lemma WW_lim (h : Ctx Y L B Ω) {k : ℕ} {a : Fin k → E →L[ℂ] E} {b : E →L[ℂ] E} (ha : ValA Y Ω a)
    (hb : b ∈ Y false) {x : ℕ → Fin k → E →L[ℂ] E} {x' : Fin k → E →L[ℂ] E}
    (hx : ∀ n i, Cen Y Ω true (x n i)) (hx' : ∀ i, Cen Y Ω true (x' i))
    (hl : ∀ i, Filter.Tendsto (fun n => x n i Ω) Filter.atTop (nhds (x' i Ω))) :
    Filter.Tendsto (fun n => WW Ω k a (x n) b) Filter.atTop (nhds (WW Ω k a x' b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := (∏ i, ⟪a i Ω, a i Ω⟫_ℂ) * ⟪b Ω, b Ω⟫_ℂ with hc
  have g1 : ∀ d d' : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (d i)) → (∀ i, Cen Y Ω true (d' i)) →
      ⟪WW Ω k a d b, WW Ω k a d' b⟫_ℂ = c * ∏ i, ⟪d i Ω, d' i Ω⟫_ℂ :=
    fun d d' hd hd' => WW_gram h.hΩ h.hfree hb hb k _ _ _ _ ha ha hd hd'
  have h1 : ∀ n, ((‖WW Ω k a (x n) b - WW Ω k a x' b‖ ^ 2 : ℝ) : ℂ) =
      c * ∏ i, ⟪x n i Ω, x n i Ω⟫_ℂ - c * ∏ i, ⟪x n i Ω, x' i Ω⟫_ℂ - (c * ∏ i, ⟪x' i Ω, x n i Ω⟫_ℂ -
        c * ∏ i, ⟪x' i Ω, x' i Ω⟫_ℂ) := by
    intro n
    rw [← insq, inner_sub_left, inner_sub_right, inner_sub_right, g1 _ _ (hx n) (hx n), g1 _ _ (hx n) hx',
      g1 _ _ hx' (hx n), g1 _ _ hx' hx']
  have t1 : ∀ (f g : ℕ → Fin k → E) (f' g' : Fin k → E), (∀ i, Filter.Tendsto (fun n => f n i) Filter.atTop (nhds (f' i))) →
      (∀ i, Filter.Tendsto (fun n => g n i) Filter.atTop (nhds (g' i))) →
      Filter.Tendsto (fun n => c * ∏ i, ⟪f n i, g n i⟫_ℂ) Filter.atTop (nhds (c * ∏ i, ⟪f' i, g' i⟫_ℂ)) :=
    fun f g f' g' hf hg => (tendsto_finset_prod _ fun i _ => (hf i).inner (hg i)).const_mul _
  have h2 := ((t1 (fun n i => x n i Ω) (fun n i => x n i Ω) (fun i => x' i Ω) (fun i => x' i Ω) hl hl).sub
    (t1 (fun n i => x n i Ω) (fun _ i => x' i Ω) (fun i => x' i Ω) (fun i => x' i Ω) hl
      (fun i => tendsto_const_nhds))).sub
    ((t1 (fun _ i => x' i Ω) (fun n i => x n i Ω) (fun i => x' i Ω) (fun i => x' i Ω)
      (fun i => tendsto_const_nhds) hl).sub (tendsto_const_nhds (x := c * ∏ i, ⟪x' i Ω, x' i Ω⟫_ℂ)))
  simp only [← h1, sub_self] at h2
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  simp only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] at h3
  have h4 := (Real.continuous_sqrt.tendsto _).comp h3
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h4

/-- Common index for finitely many elements of the union. -/
private lemma common {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)} (hF : Monotone F) {k : ℕ} {x : Fin k → E →L[ℂ] E}
    (hx : ∀ i, ∃ j, x i ∈ F j) (m : ℕ) : ∃ j, m ≤ j ∧ ∀ i, x i ∈ F j := by
  choose j hj using hx
  refine ⟨m + ∑ i, j i, by omega, fun i => hF ?_ (hj i)⟩
  have := Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma level_D (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {k l : ℕ} (hkl : k ≠ l) {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false)
    (hx : ∀ i, Cen Y Ω true (x i)) (hy : ∀ i, Cen Y Ω true (y i)) :
    ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0 := by
  choose x' hx' hxl using fun i => dense_B h (hx i)
  choose y' hy' hyl using fun i => dense_B h (hy i)
  have l1 := WW_lim h ha hb (x := fun n i => x' i n) (fun n i => (hx' i n).2) hx hxl
  have l2 := WW_lim h ha' hb' (x := fun n i => y' i n) (fun n i => (hy' i n).2) hy hyl
  have l3 := l2.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp l1)
  refine tendsto_nhds_unique l3 (tendsto_const_nhds.congr fun n => ?_)
  obtain ⟨j1, hj1, hx1⟩ := common hF (fun i => (hFB _).mp (hx' i n).1) 1
  obtain ⟨j2, hj2, hy1⟩ := common hF (fun i => (hFB _).mp (hy' i n).1) j1
  exact (level_F h F hF hFm hFB hT (j := j2) (by omega) hkl ha ha' hb hb' (fun i => (hx' i n).2)
    (fun i => (hy' i n).2) (fun i => hF hj2 (hx1 i)) hy1).symm

private lemma form_D (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v)
    {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}
    (ha : ValA Y Ω a) (ha' : ValA Y Ω a') (hb : b ∈ Y false) (hb' : b' ∈ Y false) :
    ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨⟨x0, hx0, hx0F, hx0n⟩, κ, hκ⟩ := form_F h F hF hFm hFB hT (j := 2) le_rfl ha ha' hb hb'
  have hall : ∀ x, Cen Y Ω true x → x ∈ B → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      (∀ i, y i ∈ B) → ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
    intro x hx hxB y hy hyB
    obtain ⟨j1, hj1⟩ := (hFB x).mp hxB
    obtain ⟨j2, hj2, hy1⟩ := common hF (fun i => (hFB _).mp (hyB i)) (max 2 j1)
    obtain ⟨-, κ', hκ'⟩ := form_F h F hF hFm hFB hT (j := j2) (by omega) ha ha' hb hb'
    have h1 := hκ x0 hx0 hx0F (fun _ => x0) (fun _ => hx0) (fun _ => hx0F)
    have hx0' := hF (show 2 ≤ j2 by omega) hx0F
    have h2 := hκ' x0 hx0 hx0' (fun _ => x0) (fun _ => hx0) (fun _ => hx0')
    rw [h1] at h2
    have h3 : κ = κ' := mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun _ _ => hx0n) h2
    rw [h3]
    exact hκ' x hx (hF (by omega) hj1) y hy hy1
  refine ⟨κ, fun x hx y hy => ?_⟩
  obtain ⟨x', hx', hxl⟩ := dense_B h hx
  choose y' hy' hyl using fun i => dense_B h (hy i)
  have l1 := WW_lim h ha hb (x := fun n _ => x' n) (x' := fun _ => x) (fun n _ => (hx' n).2) (fun _ => hx) (fun _ => hxl)
  have l2 := WW_lim h ha' hb' (x := fun n i => y' i n) (fun n i => (hy' i n).2) hy hyl
  have l3 := l2.inner (𝕜 := ℂ) ((T.continuous.tendsto _).comp l1)
  have l4 : Filter.Tendsto (fun n => κ * ∏ i, ⟪y' i n Ω, x' n Ω⟫_ℂ) Filter.atTop
      (nhds (κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ)) :=
    (tendsto_finset_prod _ fun i _ => (hyl i).inner hxl).const_mul _
  exact tendsto_nhds_unique l3 (l4.congr fun n =>
    (hall _ (hx' n).2 (hx' n).1 _ (fun i => (hy' i n).2) (fun i => (hy' i n).1)).symm)


/-- The word commutator. -/
private def ZT (Ω : E) (T s x a : E →L[ℂ] E) (k : ℕ) : E :=
  T (((s * x) ^ k) (a Ω)) - ((s * x) ^ k) (T (a Ω))

private lemma WW_pow (s x b : E →L[ℂ] E) (k : ℕ) :
    WW Ω k (fun _ => s) (fun _ => x) b = ((s * x) ^ k) (b Ω) := by
  induction k with
  | zero => simp [WW]
  | succ k ih => rw [WW, ih, pow_succ']; rfl

private lemma WW_pow' (s x z b : E →L[ℂ] E) (k : ℕ) :
    WW Ω (k + 1) (Fin.cons 1 fun _ => s) (Fin.cons z fun _ => x) b = z (((s * x) ^ k) (b Ω)) := by
  rw [WW]; simp only [Fin.cons_zero, Fin.cons_succ, one_apply_eq_self]; rw [WW_pow]

private def Sk (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (k : ℕ) : Set E :=
  {ξ | ∃ (a d : Fin k → E →L[ℂ] E) (b : E →L[ℂ] E), ValA Y Ω a ∧ (∀ i, Cen Y Ω true (d i)) ∧ b ∈ Y false ∧
    ξ = WW Ω k a d b}

/-- Vectors orthogonal to all levels except `k`. -/
private def Lv (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (k : ℕ) (ζ : E) : Prop :=
  ∀ l, l ≠ k → ∀ ξ ∈ Sk Y Ω l, ⟪ξ, ζ⟫_ℂ = 0

private lemma perp_cl {S : Set E} {ζ η : E} (h : ∀ ξ ∈ S, ⟪ζ, ξ⟫_ℂ = 0)
    (hη : η ∈ (Submodule.span ℂ S).topologicalClosure) : ⟪ζ, η⟫_ℂ = 0 := by
  have h1 : (Submodule.span ℂ S).topologicalClosure ≤ (Submodule.span ℂ {ζ})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun ξ hξ => ?_)
      (Submodule.isClosed_orthogonal _)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h ξ hξ)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 hη)

private lemma zero_of_perp (h : Ctx Y L B Ω) {ζ : E} (h0 : ∀ l, ∀ ξ ∈ Sk Y Ω l, ⟪ξ, ζ⟫_ℂ = 0) : ζ = 0 := by
  have h1 : ⟪ζ, ζ⟫_ℂ = 0 := by
    refine perp_cl (S := Wds Y B Ω) ?_ (by rw [Wds_dense h.hΩ h.hcyc h.hL h.hB]; trivial)
    rintro _ ⟨k, a, d, b, ha, hd, -, hb, rfl⟩
    exact inner_eq_zero_symm.mp (h0 k _ ⟨a, d, b, ha, hd, hb, rfl⟩)
  exact inner_self_eq_zero.mp h1

private lemma Sk_orth (h : Ctx Y L B Ω) {k l : ℕ} (hkl : k ≠ l) {ξ η : E} (hξ : ξ ∈ Sk Y Ω k)
    (hη : η ∈ Sk Y Ω l) : ⟪ξ, η⟫_ℂ = 0 := by
  obtain ⟨a, d, b, ha, hd, hb, rfl⟩ := hξ
  obtain ⟨a', d', b', ha', hd', hb', rfl⟩ := hη
  exact WW_orth h.hΩ h.hfree hb hb' k l _ _ _ _ hkl ha ha' hd hd'

private lemma Lv_mem (h : Ctx Y L B Ω) {k : ℕ} {ζ : E} (hζ : Lv Y Ω k ζ) :
    ζ ∈ (Submodule.span ℂ (Sk Y Ω k)).topologicalClosure := by
  set Z := (Submodule.span ℂ (Sk Y Ω k)).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hp : Z.starProjection ζ ∈ Z := Submodule.starProjection_apply_mem _ _
  have h1 : ζ - Z.starProjection ζ = 0 := by
    refine zero_of_perp h fun l ξ hξ => ?_
    by_cases hlk : l = k
    · subst hlk
      exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero ζ _
        (Submodule.le_topologicalClosure _ (Submodule.subset_span hξ)))
    · rw [inner_sub_right, hζ l hlk ξ hξ, perp_cl (fun η hη => Sk_orth h hlk hξ hη) hp, sub_zero]
  rw [sub_eq_zero.mp h1]; exact hp

private lemma Lv_orth (h : Ctx Y L B Ω) {j k : ℕ} (hjk : j ≠ k) {ζ η : E} (hζ : Lv Y Ω j ζ) (hη : Lv Y Ω k η) :
    ⟪ζ, η⟫_ℂ = 0 :=
  perp_cl (fun ξ hξ => inner_eq_zero_symm.mp (hζ k (Ne.symm hjk) ξ hξ)) (Lv_mem h hη)

/-- The data of a symmetrized operator. -/
private structure TT (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (T : E →L[ℂ] E) : Prop where
  hD : ∀ x ∈ Y true, T * x = x * T
  hlev : ∀ {k l : ℕ}, k ≠ l → ∀ {a x : Fin k → E →L[ℂ] E} {a' y : Fin l → E →L[ℂ] E} {b b' : E →L[ℂ] E},
    ValA Y Ω a → ValA Y Ω a' → b ∈ Y false → b' ∈ Y false → (∀ i, Cen Y Ω true (x i)) →
    (∀ i, Cen Y Ω true (y i)) → ⟪WW Ω l a' y b', T (WW Ω k a x b)⟫_ℂ = 0
  hform : ∀ {k : ℕ} {a a' : Fin k → E →L[ℂ] E} {b b' : E →L[ℂ] E}, ValA Y Ω a → ValA Y Ω a' → b ∈ Y false →
    b' ∈ Y false → ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', T (WW Ω k a (fun _ => x) b)⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ

variable {T : E →L[ℂ] E}

private lemma val0 : ValA Y Ω (Fin.elim0 : Fin 0 → E →L[ℂ] E) := ⟨fun i => i.elim0, fun i => i.elim0⟩

private lemma TT.vac (hT : TT Y Ω T) (h : Ctx Y L B Ω) {a : E →L[ℂ] E} (ha : a ∈ Y false) :
    T (a Ω) ∈ closure {ξ : E | ∃ b ∈ Y false, ξ = b Ω} := by
  have h1 : Lv Y Ω 0 (T (a Ω)) := by
    rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
    exact hT.hlev (Ne.symm hl) (a := Fin.elim0) (x := Fin.elim0) val0 ha' ha hb' (fun i => i.elim0) hd'
  have h2 := Lv_mem h h1
  let M : Submodule ℂ E := Submodule.map (ContinuousLinearMap.apply ℂ E Ω : (E →L[ℂ] E) →ₗ[ℂ] E)
    ((Y false).toSubalgebra.toSubmodule)
  have h3 : Submodule.span ℂ (Sk Y Ω 0) ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a', d', b', -, -, hb', rfl⟩
    exact ⟨b', hb', rfl⟩
  have h4 := Submodule.topologicalClosure_mono h3 h2
  have h5 : (M : Set E) ⊆ {ξ : E | ∃ b ∈ Y false, ξ = b Ω} := by
    rintro _ ⟨b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
  exact closure_mono h5 h4

/-- Closed conditions extend from `A Ω` to `T a Ω`. -/
private lemma TT.vac_ind (hT : TT Y Ω T) (h : Ctx Y L B Ω) {a : E →L[ℂ] E} (ha : a ∈ Y false)
    {P : E → Prop} (hP : IsClosed {ξ | P ξ}) (h1 : ∀ b ∈ Y false, P (b Ω)) : P (T (a Ω)) := by
  refine hP.closure_subset_iff.mpr ?_ (hT.vac h ha)
  rintro _ ⟨b, hb, rfl⟩; exact h1 b hb

variable {s x : E →L[ℂ] E}

private lemma val_s (hs : Cen Y Ω false s) (k : ℕ) : ValA Y Ω (fun _ : Fin k => s) := ValA.of_cen fun _ => hs

private lemma ZT_lv (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) (k : ℕ) : Lv Y Ω k (ZT Ω T s x a k) := by
  rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
  have h1 := hT.hlev (Ne.symm hl) (val_s hs k) ha' ha hb' (fun _ => hx) hd'
  rw [WW_pow] at h1
  rw [ZT, inner_sub_right, h1, zero_sub, neg_eq_zero]
  refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω l a' d' b', ((s * x) ^ k) ξ⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) fun b hb => ?_
  rw [← WW_pow]
  exact WW_orth h.hΩ h.hfree hb' hb l k _ _ _ _ hl ha' (val_s hs k) hd' (fun _ => hx)

private lemma ZT_lv' (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a z : E →L[ℂ] E} (ha : a ∈ Y false) (hz : Cen Y Ω true z) (k : ℕ) :
    Lv Y Ω (k + 1) (z (ZT Ω T s x a k)) := by
  rintro l hl _ ⟨a', d', b', ha', hd', hb', rfl⟩
  have hva : ValA Y Ω (Fin.cons 1 fun _ : Fin k => s : Fin (k + 1) → E →L[ℂ] E) :=
    valA_cons (one_mem _) fun _ => hs
  have hvd := cen_cons hz (fun _ : Fin k => hx)
  have h1 := hT.hlev (Ne.symm hl) hva ha' ha hb' hvd hd'
  rw [WW_pow'] at h1
  have e : z (T (((s * x) ^ k) (a Ω))) = T (z (((s * x) ^ k) (a Ω))) := by
    rw [← mul_apply_eq_comp, ← hT.hD z hz.1]; rfl
  rw [ZT, map_sub, e, inner_sub_right, h1, zero_sub, neg_eq_zero]
  refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω l a' d' b', z (((s * x) ^ k) ξ)⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) fun b hb => ?_
  rw [← WW_pow']
  exact WW_orth h.hΩ h.hfree hb' hb l (k + 1) _ _ _ _ hl ha' hva hd' hvd

private lemma ZT_form (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) {k : ℕ} {a' : Fin k → E →L[ℂ] E} {b' : E →L[ℂ] E} (ha' : ValA Y Ω a')
    (hb' : b' ∈ Y false) : ∃ κ : ℂ, ∀ x, Cen Y Ω true x → ∀ y : Fin k → E →L[ℂ] E, (∀ i, Cen Y Ω true (y i)) →
      ⟪WW Ω k a' y b', ZT Ω T s x a k⟫_ℂ = κ * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
  obtain ⟨κ, hκ⟩ := hT.hform (val_s hs k) ha' ha hb'
  refine ⟨κ - (∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, T (a Ω)⟫_ℂ, fun x hx y hy => ?_⟩
  have h1 := hκ x hx y hy
  rw [WW_pow] at h1
  have h2 : ⟪WW Ω k a' y b', ((s * x) ^ k) (T (a Ω))⟫_ℂ =
      ((∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, T (a Ω)⟫_ℂ) * ∏ i, ⟪y i Ω, x Ω⟫_ℂ := by
    refine hT.vac_ind h ha (P := fun ξ => ⟪WW Ω k a' y b', ((s * x) ^ k) ξ⟫_ℂ =
      ((∏ i, ⟪a' i Ω, s Ω⟫_ℂ) * ⟪b' Ω, ξ⟫_ℂ) * ∏ i, ⟪y i Ω, x Ω⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) fun b hb => ?_
    rw [← WW_pow]
    exact WW_gram h.hΩ h.hfree hb' hb k _ _ _ _ ha' (val_s hs k) hy (fun _ => hx)
  rw [ZT, inner_sub_right, h1, h2]; ring

/-- A letter `u ∈ D` in front acts by its two-norm. -/
private lemma ZT_fac (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    {a u : E →L[ℂ] E} (ha : a ∈ Y false) (hu : u ∈ Y true) (j k : ℕ) :
    ⟪u (ZT Ω T s x a j), u (ZT Ω T s x a k)⟫_ℂ = ⟪u Ω, u Ω⟫_ℂ * ⟪ZT Ω T s x a j, ZT Ω T s x a k⟫_ℂ := by
  have huu : star u * u ∈ Y true := mul_mem (star_mem hu) hu
  have hz : Cen Y Ω true (cn Ω (star u * u)) := cn_cen h.hΩ huu
  have hzs : star (cn Ω (star u * u)) = cn Ω (star u * u) := by
    have e : starRingEnd ℂ ⟪Ω, (star u * u) Ω⟫_ℂ = ⟪Ω, (star u * u) Ω⟫_ℂ := by
      rw [inner_conj_symm, adjL, star_mul, star_star]
    rw [cn, star_sub, star_smul, star_one, star_mul, star_star]
    congr 2
  have e1 : ∀ ξ η : E, ⟪u ξ, u η⟫_ℂ = ⟪ξ, cn Ω (star u * u) η⟫_ℂ + ⟪u Ω, u Ω⟫_ℂ * ⟪ξ, η⟫_ℂ := by
    intro ξ η
    rw [adjL, adjL u Ω]
    simp only [cn, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, one_apply_eq_self,
      inner_sub_right, inner_smul_right, mul_apply_eq_comp]
    ring
  rw [e1]
  have h1 : ⟪ZT Ω T s x a j, cn Ω (star u * u) (ZT Ω T s x a k)⟫_ℂ = 0 := by
    by_cases hjk : j = k + 1
    · rw [adjR, hzs]
      exact Lv_orth h (by omega) (ZT_lv' hT h hs hx ha hz j) (ZT_lv hT h hs hx ha k)
    · exact Lv_orth h hjk (ZT_lv hT h hs hx ha j) (ZT_lv' hT h hs hx ha hz k)
  rw [h1, zero_add]

private lemma one_inner (hx1 : ‖x Ω‖ = 1) : ⟪x Ω, x Ω⟫_ℂ = 1 := by rw [insq, hx1]; norm_num

private lemma ZT_norm_le (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) (hx : Cen Y Ω true x)
    (hx1 : ‖x Ω‖ = 1) {y : E →L[ℂ] E} (hy : Cen Y Ω true y) (hy1 : ‖y Ω‖ = 1)
    {a : E →L[ℂ] E} (ha : a ∈ Y false) (k : ℕ) : ‖ZT Ω T s x a k‖ ≤ ‖ZT Ω T s y a k‖ := by
  let ι := {p : (Fin k → E →L[ℂ] E) × (E →L[ℂ] E) // ValA Y Ω p.1 ∧ p.2 ∈ Y false}
  let v : (E →L[ℂ] E) → ι → E := fun x p => WW Ω k p.1.1 (fun _ => x) p.1.2
  set M := (Submodule.span ℂ (Set.range (v x))).topologicalClosure with hM
  have hMc : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace M := hMc.completeSpace_coe
  have hvM : ∀ p, v x p ∈ M := fun p => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)
  -- slices of `M`
  have sl : ∀ (p : ι) (w : Fin k → E →L[ℂ] E), (∀ i, Cen Y Ω true (w i)) → ∀ m ∈ M,
      ⟪WW Ω k p.1.1 w p.1.2, m⟫_ℂ = (∏ i, ⟪w i Ω, x Ω⟫_ℂ) * ⟪v x p, m⟫_ℂ := by
    intro p w hw m hm
    have h1 : ⟪WW Ω k p.1.1 w p.1.2 - (starRingEnd ℂ) (∏ i, ⟪w i Ω, x Ω⟫_ℂ) • v x p, m⟫_ℂ = 0 := by
      refine perp_cl ?_ hm
      rintro _ ⟨q, rfl⟩
      rw [inner_sub_left, inner_smul_left, Complex.conj_conj]
      simp only [v]
      rw [WW_gram h.hΩ h.hfree p.2.2 q.2.2 k _ _ _ _ p.2.1 q.2.1 hw (fun _ => hx),
        WW_gram h.hΩ h.hfree p.2.2 q.2.2 k _ _ _ _ p.2.1 q.2.1 (fun _ => hx) (fun _ => hx)]
      simp only [one_inner hx1, Finset.prod_const_one]
      ring
    rw [inner_sub_left, inner_smul_left, Complex.conj_conj, sub_eq_zero] at h1
    exact h1
  have hmem : ZT Ω T s x a k ∈ M := by
    have hp : M.starProjection (ZT Ω T s x a k) ∈ M := Submodule.starProjection_apply_mem _ _
    have h1 : ZT Ω T s x a k - M.starProjection (ZT Ω T s x a k) = 0 := by
      refine zero_of_perp h fun l ξ hξ => ?_
      by_cases hlk : l = k
      · subst hlk
        obtain ⟨a', d', b', ha', hd', hb', rfl⟩ := hξ
        obtain ⟨κ, hκ⟩ := ZT_form hT h hs ha ha' hb'
        have h2 := sl ⟨(a', b'), ha', hb'⟩ d' hd' _ hp
        have h3 : ⟪v x ⟨(a', b'), ha', hb'⟩, ZT Ω T s x a l - M.starProjection (ZT Ω T s x a l)⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero _ _ (hvM _))
        rw [inner_sub_right, sub_eq_zero] at h3
        have h4 := hκ x hx (fun _ => x) (fun _ => hx)
        simp only [one_inner hx1, Finset.prod_const_one, mul_one] at h4
        rw [inner_sub_right, hκ x hx d' hd', h2, ← h3]
        simp only [v]
        rw [h4]; ring
      · rw [inner_sub_right, ZT_lv hT h hs hx ha k l hlk ξ hξ, zero_sub, neg_eq_zero]
        refine perp_cl ?_ hp
        rintro _ ⟨q, rfl⟩
        exact Sk_orth h hlk hξ ⟨_, _, _, q.2.1, fun _ => hx, q.2.2, rfl⟩
    rw [sub_eq_zero.mp h1]; exact hp
  have hbd : ∀ w ∈ M, ‖⟪w, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖w‖ * ‖ZT Ω T s y a k‖ := by
    intro w hw
    have hcl : IsClosed {w : E | ‖⟪w, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖w‖ * ‖ZT Ω T s y a k‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hw' : w ∈ closure (Submodule.span ℂ (Set.range (v x)) : Set E) := hw
    refine hcl.closure_subset_iff.mpr ?_ hw'
    intro w hw
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hw
    have e1 : ⟪c.sum fun i a => a • v x i, ZT Ω T s x a k⟫_ℂ = ⟪c.sum fun i a => a • v y i, ZT Ω T s y a k⟫_ℂ := by
      simp only [Finsupp.sum, sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      obtain ⟨κ, hκ⟩ := ZT_form hT h hs ha p.2.1 p.2.2
      simp only [v]
      rw [hκ x hx _ (fun _ => hx), hκ y hy _ (fun _ => hy)]
      simp only [one_inner hx1, one_inner hy1]
    have e2 : ‖c.sum fun i a => a • v x i‖ = ‖c.sum fun i a => a • v y i‖ := by
      have e3 : ⟪c.sum fun i a => a • v x i, c.sum fun i a => a • v x i⟫_ℂ =
          ⟪c.sum fun i a => a • v y i, c.sum fun i a => a • v y i⟫_ℂ := by
        simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        simp only [v]
        rw [WW_gram h.hΩ h.hfree q.2.2 p.2.2 k _ _ _ _ q.2.1 p.2.1 (fun _ => hx) (fun _ => hx),
          WW_gram h.hΩ h.hfree q.2.2 p.2.2 k _ _ _ _ q.2.1 p.2.1 (fun _ => hy) (fun _ => hy)]
        simp only [one_inner hx1, one_inner hy1]
      rw [insq, insq] at e3
      have e4 : ‖c.sum fun i a => a • v x i‖ ^ 2 = ‖c.sum fun i a => a • v y i‖ ^ 2 := by exact_mod_cast e3
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e4
    change ‖⟪c.sum fun i a => a • v x i, ZT Ω T s x a k⟫_ℂ‖ ≤ ‖c.sum fun i a => a • v x i‖ * _
    rw [e1, e2]
    exact norm_inner_le_norm _ _
  have h1 := hbd _ hmem
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two] at h1
  by_cases h0 : ‖ZT Ω T s x a k‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma comm_eq (hT : TT Y Ω T) {u a : E →L[ℂ] E} (hu : u ∈ Y true) (k : ℕ) :
    (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω) = u (ZT Ω T s x a k) := by
  have e : T (u (((s * x) ^ k) (a Ω))) = u (T (((s * x) ^ k) (a Ω))) := by
    rw [← mul_apply_eq_comp, hT.hD u hu]; rfl
  rw [ZT, map_sub, ← e]; rfl

private lemma fin1 (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) {a u v x y : E →L[ℂ] E}
    (ha : a ∈ Y false) (hu : u ∈ Y true) (hv : v ∈ Y true) (hx : Cen Y Ω true x) (hy : Cen Y Ω true y)
    (hx1 : ‖x Ω‖ = 1) (hy1 : ‖y Ω‖ = 1) (k : ℕ) :
    ‖(T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)‖ * ‖v Ω‖ =
      ‖(T * (v * (s * y) ^ k) - v * (s * y) ^ k * T) (a Ω)‖ * ‖u Ω‖ := by
  rw [comm_eq hT hu, comm_eq hT hv]
  have key : ∀ {u x : E →L[ℂ] E}, u ∈ Y true → Cen Y Ω true x → ‖u (ZT Ω T s x a k)‖ = ‖u Ω‖ * ‖ZT Ω T s x a k‖ := by
    intro u x hu hx
    have h1 := ZT_fac hT h hs hx ha hu k k
    rw [insq, insq, insq] at h1
    have h2 : ‖u (ZT Ω T s x a k)‖ ^ 2 = (‖u Ω‖ * ‖ZT Ω T s x a k‖) ^ 2 := by
      rw [mul_pow]; exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  rw [key hu hx, key hv hy, le_antisymm (ZT_norm_le hT h hs hx hx1 hy hy1 ha k)
    (ZT_norm_le hT h hs hy hy1 hx hx1 ha k)]
  ring

private lemma fin2 (hT : TT Y Ω T) (h : Ctx Y L B Ω) (hs : Cen Y Ω false s) {a u x : E →L[ℂ] E}
    (ha : a ∈ Y false) (hu : u ∈ Y true) (hx : Cen Y Ω true x) {j k : ℕ} (hjk : j ≠ k) :
    ⟪(T * (u * (s * x) ^ j) - u * (s * x) ^ j * T) (a Ω), (T * (u * (s * x) ^ k) - u * (s * x) ^ k * T) (a Ω)⟫_ℂ = 0 := by
  rw [comm_eq hT hu, comm_eq hT hu, ZT_fac hT h hs hx ha hu,
    Lv_orth h hjk (ZT_lv hT h hs hx ha j) (ZT_lv hT h hs hx ha k), mul_zero]


private lemma mkTT (h : Ctx Y L B Ω) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) (hFB : ∀ x, x ∈ B ↔ ∃ j, x ∈ F j)
    {T : E →L[ℂ] E} (hTD : ∀ x ∈ Y true, T * x = x * T) (hT : ∀ v, Un B v → VV Y Ω v * T = T * VV Y Ω v) :
    TT Y Ω T :=
  ⟨hTD, fun hkl _ _ _ _ _ _ ha ha' hb hb' hx hy => level_D h F hF hFm hFB hT hkl ha ha' hb hb' hx hy,
    fun ha ha' hb hb' => form_D h F hF hFm hFB hT ha ha' hb hb'⟩

private def Bun (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (hF : Monotone F) : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := ⋃ j, (F j : Set (E →L[ℂ] E))
  mul_mem' := by
    intro a b ha hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j, mul_mem (hF (le_max_left i j) hi) (hF (le_max_right i j) hj)⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, one_mem _⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j, add_mem (hF (le_max_left i j) hi) (hF (le_max_right i j) hj)⟩
  zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem _⟩
  algebraMap_mem' := fun c => Set.mem_iUnion.mpr ⟨0, (F 0).algebraMap_mem c⟩
  star_mem' := by
    intro a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩


end Kit
end
end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1

open OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1 in
open scoped InnerProductSpace in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro E _ _ _ L D A F Ω N ε G e s hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor hsA hss hs2 hs0
  let Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => bif c then D else A
  have h : Ctx Y L (Bun F hF) Ω := by
    refine ⟨hΩ, htr, hcyc, hL, hD, fun l hl hg => hfree l hl hg.1 fun a ha => ⟨fun h1 => ?_, fun h1 => ?_, ?_⟩⟩
    · have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2
    · have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2
    · exact (hg.2 a ha).2
  have hFB : ∀ x, x ∈ Bun F hF ↔ ∃ j, x ∈ F j := fun x => Set.mem_iUnion
  obtain ⟨K, hKV, hKH⟩ := symK h F hF hFm hFB G
  have hKD := hull_comm h hG hKH
  have hK1 : TT Y Ω K := mkTT h F hF hFm hFB hKD hKV
  have hK2 : TT Y Ω (star K) := by
    refine mkTT h F hF hFm hFB (fun x hx => ?_) (fun v hv => ?_)
    · have h1 := congrArg star (hKD (star x) (star_mem hx))
      rw [star_mul, star_mul, star_star] at h1; exact h1.symm
    · have h1 := congrArg star (hKV (star v) hv.star)
      rw [star_mul, star_mul, VV_star h (h.UnB hv.star), star_star] at h1; exact h1.symm
  have hsC : Cen Y Ω false s := ⟨hsA, hs0⟩
  refine ⟨K, hKD, hull_corner h hε hG heD hcor hKH, hull_entry h hsA hKH, fun T hT => ?_⟩
  have hTT : TT Y Ω T := by rcases hT with rfl | rfl <;> assumption
  refine ⟨fun a ha => hTT.vac h ha, fun k a ha u hu v hv x hx y hy hx1 hy1 hx0 hy0 => ?_,
    fun j k hjk a ha u hu x hx hx1 hx0 => ?_⟩
  · exact fin1 hTT h hsC ha hu hv ⟨hx, hx0⟩ ⟨hy, hy0⟩ hx1 hy1 k
  · exact fin2 hTT h hsC ha hu ⟨hx, hx0⟩ hjk

