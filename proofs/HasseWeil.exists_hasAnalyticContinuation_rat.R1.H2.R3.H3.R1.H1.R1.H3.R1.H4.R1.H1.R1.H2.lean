import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularForm_HeckeOperator.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_CuspFormClass_isZeroAt_heckeU.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularForm_heckeU_slash_eq_self_of_mem_Gamma0_div.lean
-- Adapted from work copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Commuting good Hecke operators

The p + 1 integral representatives are permuted by the congruence
group, so the sum of their slash actions is a cusp form. For two
distinct primes the finite parts compose by mixed-radix indexing.
Multiplication by the other prime permutes the residue classes in
the mixed terms, using the translation invariance of the form.
-/

noncomputable section
namespace GoodHecke

open Matrix.SpecialLinearGroup UpperHalfPlane OnePoint CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Classical

def upperTriangularGL (a b d : ℝ) (had : a * d ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d]
    (by rwa [Matrix.det_fin_two_of, mul_zero, sub_zero])

@[simp] theorem val_upperTriangularGL (a b d : ℝ) (had : a * d ≠ 0) :
    ((upperTriangularGL a b d had : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; 0, d] := rfl

def heckeMatrix (p j : ℕ) : GL (Fin 2) ℝ :=
  if hp : p = 0 then 1 else upperTriangularGL 1 j p (by rw [one_mul]; exact_mod_cast hp)

def heckeDiagMatrix (p : ℕ) : GL (Fin 2) ℝ :=
  if hp : p = 0 then 1 else upperTriangularGL p 0 1 (by rw [mul_one]; exact_mod_cast hp)

@[simp] theorem val_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    ((heckeMatrix p j : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(1 : ℝ), (j : ℝ); 0, (p : ℝ)] := by
  simp [heckeMatrix, hp]

@[simp] theorem val_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) :
    ((heckeDiagMatrix p : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := by
  simp [heckeDiagMatrix, hp]

@[simp] theorem heckeMatrix_zero (j : ℕ) : heckeMatrix 0 j = 1 := by simp [heckeMatrix]

@[simp] theorem heckeDiagMatrix_zero : heckeDiagMatrix 0 = 1 := by simp [heckeDiagMatrix]

theorem det_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) : ((heckeMatrix p j).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_heckeMatrix hp, Matrix.det_fin_two_of]
  ring

theorem det_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) : ((heckeDiagMatrix p).det : ℝ) = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_heckeDiagMatrix hp, Matrix.det_fin_two_of]
  ring

theorem det_heckeMatrix_pos (p j : ℕ) : 0 < ((heckeMatrix p j).det : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [det_heckeMatrix hp]; exact_mod_cast Nat.pos_of_ne_zero hp

theorem det_heckeDiagMatrix_pos (p : ℕ) : 0 < ((heckeDiagMatrix p).det : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [det_heckeDiagMatrix hp]; exact_mod_cast Nat.pos_of_ne_zero hp

theorem denom_heckeMatrix {p : ℕ} (hp : p ≠ 0) (j : ℕ) (τ : UpperHalfPlane) :
    UpperHalfPlane.denom (heckeMatrix p j) τ = p := by
  simp [UpperHalfPlane.denom, val_heckeMatrix hp]

theorem denom_heckeDiagMatrix {p : ℕ} (hp : p ≠ 0) (τ : UpperHalfPlane) :
    UpperHalfPlane.denom (heckeDiagMatrix p) τ = 1 := by
  simp [UpperHalfPlane.denom, val_heckeDiagMatrix hp]

theorem coe_heckeMatrix_smul {p : ℕ} (hp : p ≠ 0) (j : ℕ) (τ : UpperHalfPlane) :
    ((heckeMatrix p j • τ : UpperHalfPlane) : ℂ) = ((τ : ℂ) + j) / p := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_heckeMatrix_pos p j)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_heckeMatrix hp]

theorem coe_heckeDiagMatrix_smul {p : ℕ} (hp : p ≠ 0) (τ : UpperHalfPlane) :
    ((heckeDiagMatrix p • τ : UpperHalfPlane) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_heckeDiagMatrix_pos p)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, val_heckeDiagMatrix hp]

theorem σ_heckeMatrix (p j : ℕ) : UpperHalfPlane.σ (heckeMatrix p j) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, if_pos (det_heckeMatrix_pos p j)]

theorem σ_heckeDiagMatrix (p : ℕ) : UpperHalfPlane.σ (heckeDiagMatrix p) = .refl ℝ ℂ := by
  rw [UpperHalfPlane.σ, if_pos (det_heckeDiagMatrix_pos p)]

theorem slash_heckeMatrix_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (j : ℕ) (f : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (f ∣[k] heckeMatrix p j) τ = (p : ℂ)⁻¹ * f (heckeMatrix p j • τ) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [ModularForm.slash_apply, σ_heckeMatrix, det_heckeMatrix hp, denom_heckeMatrix hp]
  simp only [ContinuousAlgEquiv.refl_apply, Nat.abs_cast, Complex.ofReal_natCast]
  rw [mul_assoc, ← zpow_add₀ hp', show k - 1 + -k = -1 by ring, zpow_neg_one, mul_comm]

theorem slash_heckeDiagMatrix_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (f : UpperHalfPlane → ℂ)
    (τ : UpperHalfPlane) :
    (f ∣[k] heckeDiagMatrix p) τ = (p : ℂ) ^ (k - 1) * f (heckeDiagMatrix p • τ) := by
  rw [ModularForm.slash_apply, σ_heckeDiagMatrix, det_heckeDiagMatrix hp, denom_heckeDiagMatrix hp]
  simp only [ContinuousAlgEquiv.refl_apply, Nat.abs_cast, Complex.ofReal_natCast, one_zpow, mul_one]
  rw [mul_comm]

def heckeU (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  ∑ j ∈ Finset.range p, f ∣[k] heckeMatrix p j

def heckeT (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) : UpperHalfPlane → ℂ :=
  heckeU k p f + f ∣[k] heckeDiagMatrix p

theorem heckeU_def (k : ℤ) (p : ℕ) (f : UpperHalfPlane → ℂ) :
    heckeU k p f = ∑ j ∈ Finset.range p, f ∣[k] heckeMatrix p j := rfl

theorem heckeU_apply (k : ℤ) {p : ℕ} (hp : p ≠ 0) (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    heckeU k p f τ = (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (heckeMatrix p j • τ) := by
  simp only [heckeU, Finset.sum_apply, slash_heckeMatrix_apply k hp, Finset.mul_sum]

section RatCusps

variable {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}

theorem isCusp_ratCast_smul {c : OnePoint ℝ} (hc : IsCusp c Γ) (g : GL (Fin 2) ℚ) :
    IsCusp (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • c) Γ := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨c, rfl⟩ := hc
  exact ⟨g • c, by rw [← Rat.coe_castHom, OnePoint.map_smul]⟩

theorem isZeroAt_slash_ratCast [CuspFormClass F Γ k] (f : F) (g : GL (Fin 2) ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c Γ) : c.IsZeroAt (⇑f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g)) k :=
  OnePoint.IsZeroAt.smul_iff.mp (CuspFormClass.zero_at_cusps f (isCusp_ratCast_smul hc g))

end RatCusps

def ratUpperTriangularGL (a b d : ℚ) (had : a * d ≠ 0) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d]
    (by rwa [Matrix.det_fin_two_of, mul_zero, sub_zero])

theorem exists_heckeMatrix_eq_map (p j : ℕ) :
    ∃ g : GL (Fin 2) ℚ, heckeMatrix p j = Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨1, by rw [heckeMatrix_zero, map_one]⟩
  · refine ⟨ratUpperTriangularGL 1 j p (by rw [one_mul]; exact_mod_cast hp), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [heckeMatrix, hp, ratUpperTriangularGL, upperTriangularGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem isZeroAt_sum {ι : Type*} {c : OnePoint ℝ} {k : ℤ} (s : Finset ι)
    {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, c.IsZeroAt (f i) k) : c.IsZeroAt (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    rw [Finset.sum_empty, SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

section reindex

variable {p : ℕ} [NeZero p]

theorem sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ j ∈ Finset.range p, F j = ∑ x : ZMod p, F x.val := by
  refine Finset.sum_nbij' (fun j : ℕ ↦ (j : ZMod p)) (fun x : ZMod p ↦ x.val) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ Finset.mem_range.mpr x.val_lt) (fun j hj ↦ ?_) (fun x _ ↦ ?_) (fun j hj ↦ ?_)
  · exact ZMod.val_cast_of_lt (Finset.mem_range.mp hj)
  · exact ZMod.natCast_zmod_val x
  · rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hj)]

theorem heckeU_eq_sum_zmod (k : ℤ) (f : ℍ → ℂ) :
    heckeU k p f = ∑ x : ZMod p, f ∣[k] heckeMatrix p x.val := by
  rw [heckeU_def]
  exact sum_range_eq_sum_zmod _

end reindex

private lemma Uvalue (p : ℕ) (hp : p ≠ 0) (f : ℍ → ℂ) (z : ℍ) :
    heckeU 2 p f z =
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  rw [heckeU_apply 2 hp]
  simp only [← coe_heckeMatrix_smul hp, ofComplex_apply]

private lemma Tvalue (p : ℕ) (hp : p ≠ 0) (f : ℍ → ℂ) (z : ℍ) :
    heckeT 2 p f z = (p : ℂ) * f (ofComplex ((p : ℂ) * (z : ℂ))) +
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  rw [heckeT, Pi.add_apply, Uvalue p hp, add_comm, slash_heckeDiagMatrix_apply 2 hp,
    ← coe_heckeDiagMatrix_smul hp z, ofComplex_apply]
  norm_num

theorem heckeU_smul (k : ℤ) (p : ℕ) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    heckeU k p (c • f) = c • heckeU k p f := by
  simp only [heckeU, ModularForm.smul_slash, σ_heckeMatrix, ContinuousAlgEquiv.refl_apply,
    Finset.smul_sum]

private lemma matrix_mul (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (i j : ℕ) :
    heckeMatrix p i * heckeMatrix q j = heckeMatrix (p*q) (j+q*i) := by
  apply Units.ext
  rw [Units.val_mul, val_heckeMatrix hp, val_heckeMatrix hq, val_heckeMatrix (mul_ne_zero hp hq)]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem Ucomp (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (f : ℍ → ℂ) :
    heckeU 2 q (heckeU 2 p f) = heckeU 2 (p*q) f := by
  simp only [heckeU_def, SlashAction.sum_slash, ← SlashAction.slash_mul, matrix_mul p q hp hq]
  rw [Finset.sum_comm]
  simp only [Finset.sum_range]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (finProdFinEquiv : Fin p × Fin q ≃ Fin (p*q))
    (fun i => f ∣[(2 : ℤ)] heckeMatrix (p*q) i.val)

private lemma diag_comm {p q N : ℕ} [Fact p.Prime] (hq : q ≠ 0) (h : ¬p ∣ q)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    heckeU 2 p (⇑f ∣[(2:ℤ)] heckeDiagMatrix q) = heckeU 2 p f ∣[(2:ℤ)] heckeDiagMatrix q := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let e := Equiv.mulLeft₀ (q : ZMod p) (mt (ZMod.natCast_eq_zero_iff q p).mp h)
  rw [heckeU_eq_sum_zmod, heckeU_eq_sum_zmod, SlashAction.sum_slash]
  refine Eq.trans ?_ (Equiv.sum_comp e
    (fun i => (⇑f ∣[(2:ℤ)] heckeMatrix p i.val) ∣[(2:ℤ)] heckeDiagMatrix q))
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z,hz⟩ : (p : ℤ) ∣ (q : ℤ) * i.val - (e i).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact sub_self _
  let γ : SL(2, ℤ) := ⟨!![1,z;0,1], by simp [Matrix.det_fin_two_of]⟩
  have hγ : γ ∈ Gamma0 N := Gamma0_mem.mpr (by change ((0 : ℤ) : ZMod N) = 0; simp)
  have hg : heckeDiagMatrix q * heckeMatrix p i.val =
      mapGL ℝ γ * (heckeMatrix p (e i).val * heckeDiagMatrix q) := by
    have hr := congrArg (Int.cast : ℤ → ℝ) hz
    push_cast at hr
    simp only [ZMod.natCast_val] at hr
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, val_heckeMatrix hp, val_heckeMatrix hp,
      val_heckeDiagMatrix hq, mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [γ, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination hr
  rw [← SlashAction.slash_mul, hg, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem (mapGL ℝ) hγ),
    SlashAction.slash_mul]

private lemma diag_diag {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    heckeDiagMatrix q * heckeDiagMatrix p = heckeDiagMatrix p * heckeDiagMatrix q := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_heckeDiagMatrix hq, val_heckeDiagMatrix hp]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma Uadd (p : ℕ) (f g : ℍ → ℂ) :
    heckeU 2 p (f + g) = heckeU 2 p f + heckeU 2 p g := by
  simp only [heckeU, SlashAction.add_slash, Finset.sum_add_distrib]

private lemma commute {p q N : ℕ} (hp : p.Prime) (hq : q.Prime)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    heckeT 2 p (heckeT 2 q f) = heckeT 2 q (heckeT 2 p f) := by
  by_cases he : p = q
  · rw [he]
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hpq : ¬ p ∣ q := mt (Nat.prime_dvd_prime_iff_eq hp hq).mp he
  have hqp : ¬ q ∣ p := mt (Nat.prime_dvd_prime_iff_eq hq hp).mp (Ne.symm he)
  simp only [heckeT, Uadd, SlashAction.add_slash]
  rw [diag_comm hq.ne_zero hpq, diag_comm hp.ne_zero hqp,
    Ucomp q p hq.ne_zero hp.ne_zero, Ucomp p q hp.ne_zero hq.ne_zero, mul_comm q p,
    ← SlashAction.slash_mul, ← SlashAction.slash_mul, diag_diag hp.ne_zero hq.ne_zero]
  abel

namespace HeckeCosets

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

private def repMat (q : ℕ) (j : Fin (q + 1)) : IMat :=
  if j.val = q then !![(q : ℤ), 0; 0, 1] else !![1, (j.val : ℤ); 0, (q : ℤ)]

private theorem det_repMat (q : ℕ) (j : Fin (q + 1)) : (repMat q j).det = q := by
  unfold repMat
  split <;> simp [Matrix.det_fin_two]

private theorem repMat_lower (q : ℕ) (j : Fin (q + 1)) : repMat q j 1 0 = 0 := by
  unfold repMat
  split <;> rfl

-- Modulo q the first column either vanishes or spans both columns.
private theorem factor_prime (q : ℕ) (hq : q.Prime) (A : IMat) (hd : A.det = q) :
    ∃ (j : Fin (q + 1)) (B : IMat), A = B * repMat q j := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : (A 0 0 : ZMod q) = 0 ∧ (A 1 0 : ZMod q) = 0
  · obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.2
    refine ⟨Fin.last q, !![u, A 0 1; v, A 1 1], ?_⟩
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [repMat, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, mul_comm]
  have hd' : (A 0 0 : ZMod q) * A 1 1 = (A 0 1 : ZMod q) * A 1 0 := by
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod q)) hd
  obtain ⟨t, ht, ht'⟩ : ∃ t : ZMod q, (A 0 1 : ZMod q) = (A 0 0 : ZMod q) * t ∧
      (A 1 1 : ZMod q) = (A 1 0 : ZMod q) * t := by
    by_cases ha : (A 0 0 : ZMod q) = 0
    · have hc : (A 1 0 : ZMod q) ≠ 0 := fun h => hz ⟨ha, h⟩
      refine ⟨(A 1 1 : ZMod q) / A 1 0, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [← mul_div_assoc, eq_div_iff hc, hd']
    · refine ⟨(A 0 1 : ZMod q) / A 0 0, (mul_div_cancel₀ _ ha).symm, ?_⟩
      rw [← mul_div_assoc, eq_div_iff ha, mul_comm _ (A 0 0 : ZMod q), hd', mul_comm]
  have liftRow (i : Fin 2) (hi : (A i 1 : ZMod q) = (A i 0 : ZMod q) * t) :
      ∃ u : ℤ, A i 1 = A i 0 * t.val + u * q := by
    have hdiv : (q : ℤ) ∣ A i 1 - A i 0 * t.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.natCast_zmod_val, hi]
    obtain ⟨u, hu⟩ := hdiv
    exact ⟨u, by rw [mul_comm u, add_comm]; exact sub_eq_iff_eq_add.mp hu⟩
  obtain ⟨u, hu⟩ := liftRow 0 ht
  obtain ⟨v, hv⟩ := liftRow 1 ht'
  refine ⟨⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, !![A 0 0, u; A 1 0, v], ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [repMat, ne_of_lt t.val_lt, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private theorem unique_repMat (q : ℕ) (hq : q.Prime) (i j : Fin (q + 1)) (B : IMat)
    (hb : repMat q i = B * repMat q j) : i = j := by
  letI : Fact q.Prime := ⟨hq⟩
  have entry (r s : Fin 2) := congrArg (fun A : IMat => (A r s : ZMod q)) hb
  by_cases hi : i.val = q
  · by_cases hj : j.val = q
    · exact Fin.ext (hi.trans hj.symm)
    have hc : (B 1 0 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 1 0).symm
    have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, hc, ZMod.natCast_self]
        using entry 1 1
    exact (one_ne_zero he).elim
  by_cases hj : j.val = q
  · have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_self]
        using entry 0 0
    exact (one_ne_zero he).elim
  have ha : (B 0 0 : ZMod q) = 1 := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 0 0).symm
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ha, ZMod.natCast_self]
      using entry 0 1
  have hi' : i.val < q := by omega
  have hj' : j.val < q := by omega
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private theorem translate_repMat (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m)
    (j : Fin (q + 1)) :
    ∃ (k : Fin (q + 1)) (b : Gamma0 m), repMat q j * a.val.val = b.val.val * repMat q k := by
  have hd : (repMat q j * a.val.val).det = q := by
    rw [Matrix.det_mul, det_repMat, a.val.property, mul_one]
  obtain ⟨k, B, hb⟩ := factor_prime q hq _ hd
  have hB : B.det = 1 := by
    rw [hb, Matrix.det_mul, det_repMat] at hd
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)
      (hd.trans (one_mul _).symm)
  have ha : (a.val.val 1 0 : ZMod m) = 0 := Gamma0_mem.mp a.property
  have hz : (B 1 0 : ZMod m) * (repMat q k 0 0 : ZMod m) = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, repMat_lower, Int.cast_add,
      Int.cast_mul, Int.cast_zero, ha, mul_zero, zero_mul, add_zero] using
      congrArg (fun M : IMat => (M 1 0 : ZMod m)) hb.symm
  have hu : IsUnit (repMat q k 0 0 : ZMod m) := by
    by_cases hk : k.val = q
    · simpa [repMat, hk] using ZMod.isUnit_prime_of_not_dvd hq h
    · simp [repMat, hk]
  refine ⟨k, ⟨⟨B, hB⟩, Gamma0_mem.mpr ?_⟩, hb⟩
  exact hu.mul_left_eq_zero.mp hz

private def repGL (q : ℕ) (i : Fin (q+1)) : GL (Fin 2) ℝ :=
  if i.val = q then heckeDiagMatrix q else heckeMatrix q i.val

private lemma val_repGL {q : ℕ} (hq : q ≠ 0) (i : Fin (q+1)) :
    ((repGL q i : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (algebraMap ℤ ℝ).mapMatrix (repMat q i) := by
  apply Matrix.ext
  intro j k
  change (repGL q i : GL (Fin 2) ℝ) j k = (repMat q i j k : ℝ)
  by_cases hi : i.val = q <;> fin_cases j <;> fin_cases k <;>
    simp [repGL, repMat, hi, val_heckeMatrix hq, val_heckeDiagMatrix hq]

private lemma heckeT_eq (q : ℕ) (f : ℍ → ℂ) :
    heckeT 2 q f = ∑ i : Fin (q+1), f ∣[(2:ℤ)] repGL q i := by
  have hcast (i : Fin q) : repGL q i.castSucc = heckeMatrix q i.val := by
    simp [repGL, ne_of_lt i.isLt]
  have hlast : repGL q (Fin.last q) = heckeDiagMatrix q := by simp [repGL]
  rw [Fin.sum_univ_castSucc, hlast, heckeT, heckeU, Finset.sum_range]
  simp only [hcast]

private theorem invariant (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m)
    (u : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    (heckeT 2 q u) ∣[(2:ℤ)] (mapGL ℝ a.val) = heckeT 2 q u := by
  choose f δ hδ using translate_repMat m q hq h a
  have hinj : Function.Injective f := by
    intro i j hij
    let B : IMat := (δ i).val.val * ((δ j).val⁻¹).val
    have hd : B * (δ j).val.val = (δ i).val.val := by
      change ((δ i).val * (δ j).val⁻¹ * (δ j).val).val = _
      rw [inv_mul_cancel_right]
    have ha : a.val.val * (a.val⁻¹).val = (1 : IMat) := by
      change (a.val * a.val⁻¹).val = _
      rw [mul_inv_cancel]
      rfl
    have he : repMat q i * a.val.val = B * (repMat q j * a.val.val) := by
      rw [hδ i, hδ j, hij, ← mul_assoc, hd]
    apply unique_repMat q hq i j B
    calc
      repMat q i = repMat q i * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, ha, mul_one]
      _ = B * repMat q j := by rw [he, mul_assoc B, mul_assoc (repMat q _), ha, mul_one]
  let φ : IMat →+* Matrix (Fin 2) (Fin 2) ℝ := (algebraMap ℤ ℝ).mapMatrix
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  rw [heckeT_eq, SlashAction.sum_slash]
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => ⇑u ∣[(2:ℤ)] repGL q i))
  apply Finset.sum_congr rfl
  intro j _
  have hg : repGL q j * mapGL ℝ a.val =
      mapGL ℝ (δ j).val * repGL q (σ j) := by
    apply Units.ext
    have he := congrArg φ (hδ j)
    rw [map_mul, map_mul] at he
    rw [Units.val_mul, Units.val_mul, val_repGL hq.ne_zero, val_repGL hq.ne_zero]
    exact he
  rw [← SlashAction.slash_mul, hg, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq u _ (Subgroup.mem_map_of_mem (mapGL ℝ) (δ j).property)]

end HeckeCosets

private lemma diag_map {p : ℕ} (hp : p ≠ 0) :
    ∃ g : GL (Fin 2) ℚ, heckeDiagMatrix p = Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g := by
  refine ⟨ratUpperTriangularGL p 0 1 (by rw [mul_one]; exact_mod_cast hp), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heckeDiagMatrix, hp, ratUpperTriangularGL, upperTriangularGL,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

private def cusp (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m)
    (f : CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) :
    CuspForm ((Gamma0 m).map (mapGL ℝ)) 2 where
  toFun := heckeT 2 p f
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    exact HeckeCosets.invariant m p hp hpm ⟨g,hg⟩ f
  holo' := by
    exact (MDifferentiable.sum (t := Finset.range p)
      (f := fun j => ⇑f ∣[(2:ℤ)] heckeMatrix p j)
      (fun j _ => (CuspFormClass.holo f).slash 2 (heckeMatrix p j))).add
        ((CuspFormClass.holo f).slash 2 (heckeDiagMatrix p))
  zero_at_cusps' := by
    haveI : NeZero m := ⟨hm.ne'⟩
    intro c hc
    change c.IsZeroAt (heckeT 2 p f) 2
    rw [heckeT, heckeU]
    apply OnePoint.IsZeroAt.add
    · refine isZeroAt_sum (Finset.range p) fun j _ => ?_
      obtain ⟨g,hg⟩ := exists_heckeMatrix_eq_map p j
      rw [hg]
      exact isZeroAt_slash_ratCast f g hc
    · obtain ⟨g,hg⟩ := diag_map hp.ne_zero
      rw [hg]
      exact isZeroAt_slash_ratCast f g hc

private def goodOp (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (hpm : ¬ p ∣ m) :
    Module.End ℂ (CuspForm ((Gamma0 m).map (mapGL ℝ)) 2) where
  toFun := cusp m p hm hp hpm
  map_add' f g := by
    apply DFunLike.coe_injective
    change heckeT 2 p (⇑f + ⇑g) = heckeT 2 p f + heckeT 2 p g
    simp only [heckeT, Uadd, SlashAction.add_slash]
    abel
  map_smul' c f := by
    apply DFunLike.coe_injective
    change heckeT 2 p (c • ⇑f) = c • heckeT 2 p f
    rw [heckeT, heckeT, heckeU_smul, ModularForm.smul_slash,
      σ_heckeDiagMatrix, ContinuousAlgEquiv.refl_apply, smul_add]

end GoodHecke

open GoodHecke Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Classical

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro m hm V
  let T : ℕ → Module.End ℂ V := fun p =>
    if h : p.Prime ∧ ¬ p ∣ m then goodOp m p hm h.1 h.2 else 0
  refine ⟨T, ?_, ?_⟩
  · intro p q
    change T p * T q = T q * T p
    by_cases hp : p.Prime ∧ ¬ p ∣ m
    · by_cases hq : q.Prime ∧ ¬ q ∣ m
      · simp only [T, dif_pos hp, dif_pos hq]
        apply LinearMap.ext
        intro f
        apply DFunLike.coe_injective
        exact GoodHecke.commute hp.1 hq.1 f
      · simp only [T, dif_neg hq, mul_zero, zero_mul]
    · simp only [T, dif_neg hp, mul_zero, zero_mul]
  · intro p hp hpm f τ
    have h : p.Prime ∧ ¬ p ∣ m := ⟨hp,hpm⟩
    simp only [T, dif_pos h]
    exact Tvalue p hp.ne_zero f τ

end
