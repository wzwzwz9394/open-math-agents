import OMAReductions.R_arxiv_2610_06141_R4
import Mathlib

-- Credit: @Brian-Otten

-- Step arxiv-2610.06141.R4.H3
-- Reduction by @dzako, https://lefttosolve.com/r/92035
-- Source: https://arxiv.org/abs/2610.06141
-- Source: https://arxiv.org/abs/2612.13590
-- This proof adapts the contact selection and induction of Deregowska
-- and Lewandowska, Lemma 3.1 and Theorem 3.1 of the second paper.
-- Here we need simultaneous row control after clipping at 14/15.
-- First derive finite contact identities by maximizing a Gram determinant.
-- Select contacts with multiplicities one and two. Perturb the doubled
-- contacts in two directions and bound the clipped mass in each row by
-- a signed sum inequality and a count of the active contacts.
-- Compactness gives the optimal projection and packing parameter.

section
noncomputable section
namespace Peak
open Finset

structure Contacts {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) where
  u : Fin N → V
  w : Fin N → ℝ
  pos : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = (Module.finrank ℝ V : ℝ)
  symm : ∀ i j, (u i).val j = (u j).val i
  diag : ∀ i, 0 < w i → (u i).val i = 1
  norm : ∀ i, 0 < w i → ‖u i‖ = 1
  iso : ∀ (x : V) (j : Fin N), ∑ i, w i * x.val i * (u i).val j = x.val j
  bound : ∀ (x : V) (j : Fin N), x.val j ^ 2 ≤ ∑ i, w i * x.val i ^ 2

def Pack {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (c : ℝ) : Prop :=
  ∃ x : Fin (Module.finrank ℝ V) → V, (∀ i, ‖x i‖ = 1) ∧
    ∀ j : Fin N, ∑ i, max (|(x i : Fin N → ℝ) j| - (1-c)) 0 ≤ c

end Peak
end
end

section
noncomputable section

namespace Peak.ContactProof

open Finset Matrix

variable {N n : ℕ}

/-- The Gram matrix for the coordinate forms with given weights. -/
def gram (r : Fin N → Fin n → ℝ) (w : Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, w i • vecMulVec (r i) (r i)

theorem gram_pair (r : Fin N → Fin n → ℝ) (w : Fin N → ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ ((gram r w) *ᵥ y) = ∑ i, w i * (r i ⬝ᵥ x) * (r i ⬝ᵥ y) := by
  rw [gram, Matrix.dotProduct_mulVec, Matrix.vecMul_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm x (r i), mul_assoc]

theorem gram_unit {r : Fin N → Fin n → ℝ} {w : Fin N → ℝ}
    (hker : ∀ x : Fin n → ℝ, (∀ i, r i ⬝ᵥ x = 0) → x = 0)
    (hw : ∀ i, 0 < w i) : IsUnit (gram r w).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y heq
  apply sub_eq_zero.mp
  apply hker
  have hz : (gram r w) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have hs := (gram_pair r w (x - y) (x - y)).symm
  rw [hz, dotProduct_zero] at hs
  have hn : ∀ i ∈ (univ : Finset (Fin N)),
      0 ≤ w i * (r i ⬝ᵥ (x - y)) * (r i ⬝ᵥ (x - y)) := by
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (hw i).le (mul_self_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hs i (mem_univ i)
  by_contra hne
  exact mul_ne_zero (mul_ne_zero (hw i).ne' hne) hne hi

/-- A rank one update, in scalar form. -/
theorem rank_one_det {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (v : Fin n → ℝ) (t : ℝ) :
    (A + t • vecMulVec v v).det = A.det * (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have hf : A + t • vecMulVec v v = A * (1 + vecMulVec (A⁻¹ *ᵥ v) (t • v)) := by
    rw [mul_add, mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec, Matrix.vecMulVec_smul]
  rw [hf, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, smul_dotProduct, smul_eq_mul]

/-- The diagonal of the inverse Gram pairing has weighted sum equal to the dimension. -/
theorem gram_trace (r : Fin N → Fin n → ℝ) (w : Fin N → ℝ)
    (h : IsUnit (gram r w).det) :
    ∑ i, w i * (r i ⬝ᵥ ((gram r w)⁻¹ *ᵥ r i)) = (n : ℝ) := by
  let A := gram r w
  calc
    _ = Matrix.trace (A⁻¹ * gram r w) := by
      conv_rhs => rw [gram, Finset.mul_sum, Matrix.trace_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.trace_smul,
          Matrix.trace_vecMulVec, smul_eq_mul, dotProduct_comm (r i)]
    _ = n := by
      change Matrix.trace (A⁻¹ * A) = (n : ℝ)
      rw [Matrix.nonsing_inv_mul A h, Matrix.trace_one, Fintype.card_fin]

end Peak.ContactProof

end
end

section
noncomputable section

namespace Peak.ContactProof

open Finset Matrix Filter Topology

variable {N n : ℕ}

/-- Work with weights of total mass n, so that no additional
normalization is needed in the inverse Gram pairing. -/
def simplex (N n : ℕ) : Set (Fin N → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = (n : ℝ)}

theorem compact_simplex (N n : ℕ) : IsCompact (simplex N n) := by
  apply (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := fun _ => (n : ℝ))).of_isClosed_subset
  · have hs : Continuous (fun w : Fin N → ℝ => ∑ i, w i) := by
      exact continuous_finsetSum _ (fun i _ => continuous_apply i)
    exact (isClosed_Ici (a := (0 : Fin N → ℝ))).inter (isClosed_eq hs continuous_const)
  · intro w hw
    refine ⟨hw.1, fun i => ?_⟩
    change w i ≤ (n : ℝ)
    rw [← hw.2]
    exact Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (mem_univ i)

/-- Move a positive amount of mass toward one coordinate. -/
def tilt (w : Fin N → ℝ) (i : Fin N) (d t : ℝ) (j : Fin N) : ℝ :=
  (1 + t)⁻¹ * (w j + if j = i then t * d else 0)

theorem tilt_mem {w : Fin N → ℝ} (hw : w ∈ simplex N n) (i : Fin N)
    (t : ℝ) (ht : 0 < t) : tilt w i n t ∈ simplex N n := by
  constructor
  · intro j
    have := hw.1 j
    unfold tilt
    split <;> positivity
  · have ht' : 0 < 1 + t := by positivity
    unfold tilt
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hw.2, Finset.sum_ite_eq']
    simp only [mem_univ, if_true]
    rw [inv_mul_eq_iff_eq_mul₀ ht'.ne']
    ring

theorem gram_tilt (r : Fin N → Fin n → ℝ) (w : Fin N → ℝ) (i : Fin N) (d t : ℝ) :
    gram r (tilt w i d t) =
       (1 + t)⁻¹ • (gram r w + (t * d) • vecMulVec (r i) (r i)) := by
  have hs : ∑ j, (if j = i then t * d else (0 : ℝ)) • vecMulVec (r j) (r j) =
      (t * d) • vecMulVec (r i) (r i) := by
    rw [Finset.sum_eq_single_of_mem i (mem_univ i)]
    · simp
    · intro j _ hji
      simp [hji]
  unfold gram tilt
  conv_lhs => simp only [← smul_smul, add_smul]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, hs]

/-- Compare right derivatives at the common value 1. -/
theorem slope_bound (hn : 0 < (n : ℝ)) {z : ℝ}
    (h : ∀ t : ℝ, 0 < t → 1 + t * n * z ≤ (1+t)^n) : z ≤ 1 := by
  have hd : HasDerivAt (fun t : ℝ => (1 + t)^n) (n : ℝ) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).fun_pow n)
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hb : (n : ℝ) * z ≤ (n : ℝ) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [slope_def_field]
    simp only [add_zero, one_pow, sub_zero]
    apply (le_div_iff₀ ht).mpr
    linarith [h t ht]
  apply (mul_le_mul_iff_right₀ hn).mp
  simpa only [mul_one] using hb

theorem optimal_diag {r : Fin N → Fin n → ℝ} {w : Fin N → ℝ}
    (hn : 0 < (n : ℝ)) (hw : w ∈ simplex N n) (hu : IsUnit (gram r w).det)
    (hm : IsMaxOn (fun a => |(gram r a).det|) (simplex N n) w)
    (i : Fin N) : r i ⬝ᵥ ((gram r w)⁻¹ *ᵥ r i) ≤ 1 := by
  apply slope_bound hn
  intro t ht
  have h := hm (tilt_mem hw i t ht)
  change |(gram r (tilt w i n t)).det| ≤ |(gram r w).det| at h
  have hp : 0 < (1+t)^n := by positivity
  have ha : 0 < |(gram r w).det| := abs_pos.mpr hu.ne_zero
  rw [gram_tilt, Matrix.det_smul, Fintype.card_fin, rank_one_det hu, inv_pow,
    abs_mul, abs_of_pos (inv_pos.mpr hp), abs_mul, inv_mul_le_iff₀' hp,
    mul_le_mul_iff_right₀ ha] at h
  exact (le_abs_self _).trans h

/-- At the maximizer each coordinate form has squared dual norm at most one. -/
theorem optimal_weights (r : Fin N → Fin n → ℝ) (hN : 0 < N) (hn : 0 < n)
    (hker : ∀ x : Fin n → ℝ, (∀ i, r i ⬝ᵥ x = 0) → x = 0) :
    ∃ w ∈ simplex N n, IsUnit (gram r w).det ∧
      ∀ i, r i ⬝ᵥ ((gram r w)⁻¹ *ᵥ r i) ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let a : Fin N → ℝ := fun _ => (n : ℝ) / N
  have ha : ∀ i, 0 < a i := fun _ => div_pos hn' hN'
  have ha' : a ∈ simplex N n := by
    refine ⟨fun i => (ha i).le, ?_⟩
    simp only [a, Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    field_simp
  have hc : Continuous (gram r) := by
    unfold gram
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  obtain ⟨w, hw, hm⟩ :=
    (compact_simplex N n).exists_isMaxOn ⟨a, ha'⟩ hc.matrix_det.abs.continuousOn
  have pos : 0 < |(gram r w).det| :=
    lt_of_lt_of_le (abs_pos.mpr (gram_unit hker ha).ne_zero) (hm ha')
  have hu : IsUnit (gram r w).det := isUnit_iff_ne_zero.mpr (abs_pos.mp pos)
  exact ⟨w, hw, hu, optimal_diag hn' hw hu hm⟩

end Peak.ContactProof

end
end

section
noncomputable section

namespace Peak.ContactProof

open Finset Matrix

variable {N n : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

/-- Inverse Gram columns represent evaluation in the weighted pairing. -/
theorem reproduces (e : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (r : Fin N → Fin n → ℝ) (he : ∀ i v, r i ⬝ᵥ v = (e v).val i)
    (w : Fin N → ℝ) (hu : IsUnit (gram r w).det)
    (x : V) (j : Fin N) :
    ∑ i, w i * x.val i * (e ((gram r w)⁻¹ *ᵥ r j)).val i = x.val j := by
  have h := (gram_pair r w (e.symm x) ((gram r w)⁻¹ *ᵥ r j)).symm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec,
      dotProduct_comm (e.symm x)] at h
  simp_rw [he, e.apply_symm_apply] at h
  exact h

theorem symmetry (w : Fin N → ℝ) (u : Fin N → V)
    (h : ∀ (x : V) j, ∑ i, w i * x.val i * (u j).val i = x.val j) (j k : Fin N) :
    (u j).val k = (u k).val j := by
  rw [← h (u j) k, ← h (u k) j]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem diagonal_eq (w : Fin N → ℝ) (u : Fin N → V)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, (u i).val i ≤ 1)
    (ht : ∑ i, w i * (u i).val i = ∑ i, w i)
    (i : Fin N) (hi : 0 < w i) : (u i).val i = 1 := by
  have hs : ∑ j, w j * (1 - (u j).val j) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, sub_self]
  have hnon : ∀ j ∈ (univ : Finset (Fin N)), 0 ≤ w j * (1 - (u j).val j) :=
    fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hd j))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hs i (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')).symm

/-- Completing the square gives the coordinate bound without changing
the normed-space instances on the subspace. -/
theorem coordinate_bound (w : Fin N → ℝ) (u : Fin N → V)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, (u i).val i ≤ 1)
    (h : ∀ (x : V) j, ∑ i, w i * x.val i * (u j).val i = x.val j)
    (x : V) (j : Fin N) : x.val j ^ 2 ≤ ∑ i, w i * x.val i ^ 2 := by
  have hp : 0 ≤ ∑ i, w i * (x.val i - x.val j * (u j).val i)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have he : ∑ i, w i * (x.val i - x.val j * (u j).val i)^2 =
      ∑ i, (w i * x.val i ^ 2 -
        2 * x.val j * (w i * x.val i * (u j).val i) +
        x.val j ^ 2 * (w i * (u j).val i * (u j).val i)) := by
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h x j, h (u j) j] at hp
  nlinarith only [hp, mul_le_mul_of_nonneg_left (hd j) (sq_nonneg (x.val j))]

theorem norm_at_contact (w : Fin N → ℝ) (u : Fin N → V)
    (hb : ∀ (x : V) (j : Fin N), x.val j ^ 2 ≤ ∑ i, w i * x.val i ^ 2)
    (h : ∀ (x : V) j, ∑ i, w i * x.val i * (u j).val i = x.val j)
    (j : Fin N) (hd : (u j).val j = 1) : ‖u j‖ = 1 := by
  have he : ∑ i, w i * (u j).val i ^ 2 = 1 := by
    simpa only [sq, ← mul_assoc, hd] using h (u j) j
  change ‖(u j).val‖ = 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (hb (u j) k).trans he.le
  · have hh := norm_le_pi_norm (u j).val j
    rwa [hd, norm_one] at hh

theorem of_coordinates (e : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (r : Fin N → Fin n → ℝ) (he : ∀ i v, r i ⬝ᵥ v = (e v).val i)
    (hN : 0 < N) (hn : 0 < n) (hrank : n = Module.finrank ℝ V) :
    Nonempty (Contacts V) := by
  have hker : ∀ x : Fin n → ℝ, (∀ i, r i ⬝ᵥ x = 0) → x = 0 := by
    intro x hx
    apply e.injective
    rw [map_zero]
    exact Subtype.ext (funext fun i => (he i x).symm.trans (hx i))
  obtain ⟨w, hw, hu, hl⟩ := optimal_weights r hN hn hker
  let u : Fin N → V := fun i => e ((gram r w)⁻¹ *ᵥ r i)
  have hr : ∀ (x : V) j, ∑ i, w i * x.val i * (u j).val i = x.val j :=
    reproduces e r he w hu
  have hd : ∀ i, (u i).val i ≤ 1 := fun i => (he i _).symm.le.trans (hl i)
  have ht : ∑ i, w i * (u i).val i = ∑ i, w i := by
    rw [hw.2, ← gram_trace r w hu]
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (he i _).symm
  have heq := diagonal_eq w u hw.1 hd ht
  have hb := coordinate_bound w u hw.1 hd hr
  have hsymm := symmetry w u hr
  refine ⟨⟨u, w, hw.1, hw.2.trans (congrArg Nat.cast hrank), hsymm, heq,
    fun j hj => norm_at_contact w u hb hr j (heq j hj), ?_, hb⟩⟩
  intro x j
  refine Eq.trans ?_ (hr x j)
  exact sum_congr rfl fun i _ => congrArg (w i * x.val i * ·) (hsymm i j)

end Peak.ContactProof

namespace Peak

open Finset Matrix

/-- Finite contact points obtained by maximizing the determinant of
the weighted sum of the outer products of the coordinate forms. -/
theorem contacts {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (h : V ≠ ⊥) :
    Nonempty (Contacts V) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hN : 0 < N := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hx0
    exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn : 0 < Module.finrank ℝ V := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨x, hx⟩, fun hzero => hx0 (congrArg Subtype.val hzero)⟩
  let b := Module.finBasis ℝ V
  let r : Fin N → Fin (Module.finrank ℝ V) → ℝ := fun i j => (b j).val i
  refine ContactProof.of_coordinates b.equivFun.symm r ?_ hN hn rfl
  intro i v
  rw [b.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
  exact sum_congr rfl fun j _ => mul_comm (r i j) (v j)

end Peak

end
end

section
noncomputable section
namespace Peak

lemma empty (N : ℕ) : Pack (⊥ : Submodule ℝ (Fin N → ℝ)) (1/15) := by
  unfold Pack
  rw [finrank_bot]
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  intro j
  simp

private lemma row_le_sup {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (x : V) (j : Fin N) : |x.val j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x.val j

/-- In a row where the new vector contributes, the old vectors contribute zero. -/
private lemma row_inactive {a b : ℝ} (ha : 1 - 1/15 < |a|)
    (hp : |a + b| ≤ 28/15) (hm : |a + -b| ≤ 28/15) :
    max (|b| - (1 - 1/15)) 0 = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  rw [abs_le]
  rcases le_total 0 a with ha' | ha'
  · rw [abs_of_nonneg ha'] at ha
    constructor <;> linarith
  · rw [abs_of_nonpos ha'] at ha
    constructor <;> linarith

/-- Adjoin a peak at coordinate i to a packing of the coordinate kernel. -/
lemma extend {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (i : Fin N) (u : V)
    (hu : ‖u‖ = 1) (hi : u.val i = 1)
    (h : ∀ z : V, z.val i = 0 → ‖z‖ = 1 → ‖u + z‖ ≤ 28/15)
    (ih : ∀ W : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ W < Module.finrank ℝ V → Pack W (1/15)) :
    Pack V (1/15) := by
  let f : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp V.subtype
  have hsurj : Function.Surjective f := by
    intro r
    refine ⟨r • u, ?_⟩
    change r * u.val i = r
    rw [hi, mul_one]
  let W := (LinearMap.ker f).map V.subtype
  have hWV : W ≤ V := Submodule.map_subtype_le V (LinearMap.ker f)
  have hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1 := by
    rw [← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hsurj]
    simp [W, Nat.add_comm]
  obtain ⟨x, hx, hrow⟩ := ih W (by omega)
  let a : Fin (Module.finrank ℝ W) → V := fun k => ⟨(x k).val, hWV (x k).property⟩
  have ha (k) : ‖a k‖ = 1 := hx k
  have ha0 (k) : (a k).val i = 0 := by
    change (x k).val i = 0
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (x k).property
    rw [← he]
    exact LinearMap.mem_ker.mp hv
  unfold Pack
  rw [hdim]
  refine ⟨Fin.cons u a, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · simpa only [Fin.cons_zero] using hu
    · simpa only [Fin.cons_succ] using ha l
  intro j
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases hj : |u.val j| ≤ 1 - 1/15
  · rw [max_eq_right (sub_nonpos.mpr hj), zero_add]
    exact hrow j
  have hz (k) : max (|(a k).val j| - (1 - 1/15)) 0 = 0 := by
    apply row_inactive (lt_of_not_ge hj)
    · exact (row_le_sup (u + a k) j).trans (h (a k) (ha0 k) (ha k))
    · have hneg : (-a k).val i = 0 := by
        change -((a k).val i) = 0
        rw [ha0, neg_zero]
      exact (row_le_sup (u + -a k) j).trans
        (h (-a k) hneg (by rw [norm_neg, ha]))
  rw [Finset.sum_eq_zero (fun k _ => hz k), add_zero]
  exact max_le (by linarith [row_le_sup u j]) (by norm_num)

end Peak
end
end

section
noncomputable section
namespace Peak

open OMA.S_arxiv_2610_06141

/-- A closed nonempty subset of a finite dimensional normed space contains
a point nearest to zero. -/
private lemma least_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) (hc : IsClosed S) (hne : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, ‖p‖ ≤ ‖q‖ := by
  obtain ⟨p, hp, he⟩ := hc.exists_infDist_eq_dist hne (0 : E)
  refine ⟨p, hp, fun q hq => ?_⟩
  have h : dist (0 : E) p ≤ dist 0 q := he.ge.trans (Metric.infDist_le_dist_of_mem hq)
  simpa only [dist_zero_left] using h

/-- A complement gives a first projection, so we can take a nearest point
in the closed set of projections. -/
private lemma projection_min {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    1 ≤ projectionConstant V ∧
      ∃ P : (Fin N → ℝ) →L[ℝ] V, (∀ v : V, P v.val = v) ∧ ‖P‖ ≤ projectionConstant V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let P₀ : (Fin N → ℝ) →L[ℝ] V := (V.projectionOnto W hW).toContinuousLinearMap
  have hP₀ (v : V) : P₀ v.val = v := Submodule.projectionOnto_apply_left hW v
  let F : Set ((Fin N → ℝ) →L[ℝ] V) := {P | ∀ v : V, P v.val = v}
  have hF : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (continuous_eval_const v.val) continuous_const
  have hfd : FiniteDimensional ℝ ((Fin N → ℝ) →L[ℝ] V) :=
    ContinuousLinearMap.finiteDimensional
  obtain ⟨P, hP, hmin⟩ := least_norm F hF ⟨P₀, hP₀⟩
  have hfix : ∀ v : V, P v.val = v := hP
  have hle : ‖P‖ ≤ projectionConstant V := by
    unfold projectionConstant
    refine le_csInf ⟨‖P‖, P, hfix, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q hQ
  refine ⟨le_trans ?_ hle, P, hfix, hle⟩
  obtain ⟨x, hx, hx0⟩ := V.ne_bot_iff.mp hV
  let v : V := ⟨x, hx⟩
  have hv : 0 < ‖v.val‖ := norm_pos_iff.mpr hx0
  have hnorm := P.le_opNorm v.val
  rw [hfix v] at hnorm
  exact le_of_mul_le_mul_right ((one_mul ‖v.val‖).le.trans hnorm) hv

/-- Maximize the parameter jointly with its finite tuple of unit witnesses. -/
private lemma packing_max {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hp : Pack V (1/15)) :
    ∃ c : ℝ, 1/15 ≤ c ∧ c ≤ 1 ∧ Pack V c ∧ ∀ a : ℝ, a ≤ 1 → Pack V a → a ≤ c := by
  let n := Module.finrank ℝ V
  let B : Set (Fin n → V) := {x | ∀ i, ‖x i‖ = 1}
  have hB : IsCompact B := by
    have hc : IsCompact {x : Fin n → V | ∀ i, x i ∈ Metric.sphere (0 : V) 1} :=
      isCompact_pi_infinite (s := fun _ : Fin n => Metric.sphere (0 : V) 1)
        (fun _ => isCompact_sphere _ _)
    simpa only [B, Metric.mem_sphere, dist_zero_right] using hc
  let R : Set (ℝ × (Fin n → V)) :=
    {p | ∀ j : Fin N, ∑ i, max (|(p.2 i).val j| - (1 - p.1)) 0 ≤ p.1}
  have hR : IsClosed R := by
    unfold R
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_le ?_ continuous_fst
    refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (fun p : ℝ × (Fin n → V) => (p.2 i).val j) :=
      (continuous_apply j).comp
        (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    exact (hc.abs.sub (continuous_const.sub continuous_fst)).max continuous_const
  let S := (Set.Icc (1/15 : ℝ) 1 ×ˢ B) ∩ R
  have hS : IsCompact S := (isCompact_Icc.prod hB).inter_right hR
  obtain ⟨x, hx, hxrow⟩ := hp
  have hne : S.Nonempty := ⟨(1/15, x), ⟨⟨le_rfl, by norm_num⟩, hx⟩, hxrow⟩
  obtain ⟨⟨c, y⟩, hy, hmax⟩ := hS.exists_isMaxOn hne continuous_fst.continuousOn
  have hl : 1/15 ≤ c := hy.1.1.1
  refine ⟨c, hl, hy.1.1.2, ⟨y, hy.1.2, hy.2⟩, ?_⟩
  rintro a ha ⟨z, hz, hzrow⟩
  rcases le_total a (1/15) with h | h
  · exact h.trans hl
  exact isMaxOn_iff.mp hmax (a, z) ⟨⟨⟨h, ha⟩, hz⟩, hzrow⟩

lemma finish
    (hp : ∀ (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)), V ≠ ⊥ → Pack V (1/15)) :
    OMA.R_arxiv_2610_06141_R4.H3 := by
  intro N V hV
  obtain ⟨hl, hP⟩ := projection_min V hV
  exact ⟨hl, hP, packing_max V (hp N V hV)⟩

end Peak
end
end

section
noncomputable section
namespace Peak

/-- In a fixed row, adding entries of the same sign eliminates q.
For opposite signs, taking a weighted difference eliminates p. -/
private lemma perturb_signs {a b p q x y : ℝ}
    (hx : a*x = 10*p + 3*q) (hy : b*y = 25*p - 3*q) :
    a*|x| + b*|y| ≤ 35*|p| ∨ 25*(a*|x|) + 10*(b*|y|) ≤ 105*|q| := by
  rcases le_total 0 x with h₁ | h₁ <;> rcases le_total 0 y with h₂ | h₂
  · left
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    linarith only [hx, hy, le_abs_self p]
  · right
    rw [abs_of_nonneg h₁, abs_of_nonpos h₂]
    linarith only [hx, hy, le_abs_self q]
  · right
    rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
    linarith only [hx, hy, neg_le_abs q]
  · left
    rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
    linarith only [hx, hy, neg_le_abs p]

private lemma perturb_row {a b p q x y : ℝ}
    (ha : 35/3 < a) (hb : 25 ≤ b) (hp : |p| ≤ 1) (hq : |q| ≤ 1)
    (hunit : |x| ≤ 1) (hx : a*x = 10*p + 3*q) (hy : b*y = 25*p - 3*q) :
    |x| ≤ 6/7 * |p| + 9/35 ∧ |y| ≤ |p| + 3/25 ∧
      |x| + |y| ≤ 29/15 ∧ (14/15 < |x| → 14/15 < |y| → 44/45 < |p|) := by
  have hax := mul_le_mul_of_nonneg_right ha.le (abs_nonneg x)
  have hby := mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  have hx' : a*|x| ≤ 10*|p| + 3*|q| := by
    rw [← abs_of_nonneg (by linarith only [ha] : 0 ≤ a), ← abs_mul, hx]
    have h := abs_add_le (10*p) (3*q)
    norm_num [abs_mul] at h
    exact h
  have hy' : b*|y| ≤ 25*|p| + 3*|q| := by
    rw [← abs_of_nonneg (by linarith only [hb] : 0 ≤ b), ← abs_mul, hy, sub_eq_add_neg]
    have h := abs_add_le (25*p) (-(3*q))
    norm_num [abs_mul] at h
    exact h
  refine ⟨by linarith only [hax, hx', hq], by linarith only [hby, hy', hq], ?_⟩
  rcases perturb_signs hx hy with h | h
  · constructor
    · linarith only [hax, hby, hunit, h, hp]
    · intro h₁ h₂
      linarith only [hax, hby, h, h₁, h₂]
  · constructor
    · linarith only [hax, hby, h, hq, abs_nonneg x]
    · intro h₁ h₂
      exfalso
      linarith only [hax, hby, h, hq, h₁, h₂]

/-- Split a double contact into a pair of unit vectors and control each row. -/
lemma perturb {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (i : Fin N) (u z : V)
    (hu : ‖u‖ = 1) (hi : u.val i = 1) (hz : ‖z‖ = 1) (hzi : z.val i = 0)
    (hm : 28/15 < ‖u + z‖) :
    ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ∀ j,
      (|x.val j| ≤ 6/7 * |u.val j| + 9/35) ∧ (|y.val j| ≤ |u.val j| + 3/25) ∧
      (|x.val j| + |y.val j| ≤ 29/15) ∧
      (14/15 < |x.val j| → 14/15 < |y.val j| → 44/45 < |u.val j|) := by
  have coord (v : V) (j : Fin N) : |v.val j| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v.val j
  let X := (10 : ℝ) • u + (3 : ℝ) • z
  let Y := (25 : ℝ) • u - (3 : ℝ) • z
  have hX : 35/3 < ‖X‖ := by
    have he : X + (7 : ℝ) • z = (10 : ℝ) • (u + z) := by
      dsimp [X]
      rw [add_assoc, ← add_smul, smul_add]
      norm_num
    have h := norm_add_le X ((7 : ℝ) • z)
    rw [he, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7), hz] at h
    linarith only [hm, h]
  have hY : 25 ≤ ‖Y‖ := by
    have h := coord Y i
    change |25 * u.val i - 3 * z.val i| ≤ ‖Y‖ at h
    norm_num [hi, hzi] at h
    exact h
  have hX0 : 0 < ‖X‖ := by linarith
  have hY0 : 0 < ‖Y‖ := by linarith
  have normed (v : V) (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
  let x := ‖X‖⁻¹ • X
  let y := ‖Y‖⁻¹ • Y
  have hx : ‖x‖ = 1 := normed X hX0
  refine ⟨x, y, hx, normed Y hY0, fun j => ?_⟩
  refine perturb_row hX hY ((coord u j).trans_eq hu) ((coord z j).trans_eq hz)
    ((coord x j).trans_eq hx) ?_ ?_
  · change ‖X‖ * (‖X‖⁻¹ * X.val j) = X.val j
    rw [← mul_assoc, mul_inv_cancel₀ hX0.ne', one_mul]
  · change ‖Y‖ * (‖Y‖⁻¹ * Y.val j) = Y.val j
    rw [← mul_assoc, mul_inv_cancel₀ hY0.ne', one_mul]

end Peak
end
end

section
-- Finite selection. The two sets record all chosen contacts and the
-- subfamily used a second time. We maximize the size of the first set
-- and then the size of the second.
-- Contact method: Deregowska and Lewandowska, Lemma 3.1,
-- https://arxiv.org/pdf/2612.13590#page=6

namespace Peak
open Finset

variable {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

private noncomputable def contactLoad (C : Contacts V) (S : Finset (Fin N)) (j : Fin N) : ℝ :=
  ∑ i ∈ S, (C.u i).val j ^ 2

private lemma contactSquare (C : Contacts V) (i : Fin N) (hi : 0 < C.w i) :
    ∑ j, C.w j * (C.u i).val j ^ 2 = 1 := by
  calc
    _ = ∑ j, C.w j * (C.u i).val j * (C.u j).val i := by
      refine sum_congr rfl ?_
      intro j _
      rw [C.symm j i, sq, mul_assoc]
    _ = (C.u i).val i := C.iso (C.u i) i
    _ = 1 := C.diag i hi

private lemma contactMean (C : Contacts V) (S : Finset (Fin N))
    (hs : ∀ i ∈ S, 0 < C.w i) :
    ∑ j, C.w j * contactLoad C S j = (S.card : ℝ) := by
  simp only [contactLoad, Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := by
      exact sum_congr rfl fun i hi => contactSquare C i (hs i hi)
    _ = _ := by simp

private lemma lightContact (C : Contacts V) (S D : Finset (Fin N))
    (hd : D ⊆ S) (hs : ∀ i ∈ S, 0 < C.w i)
    (room : S.card + D.card < Module.finrank ℝ V) :
    ∃ j, 0 < C.w j ∧ contactLoad C S j + contactLoad C D j < 1 := by
  by_contra! h
  have hh : ∑ j, C.w j ≤ ∑ j, C.w j * (contactLoad C S j + contactLoad C D j) := by
    refine sum_le_sum ?_
    intro j _
    rcases (C.pos j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (h j hp) (C.pos j)
  simp only [mul_add, sum_add_distrib] at hh
  rw [C.mass, contactMean C S hs, contactMean C D (fun i hi => hs i (hd hi))] at hh
  exact (not_le_of_gt room) (by exact_mod_cast hh)

-- Extend the separation condition, using symmetry for the new row.
private lemma extendContacts (C : Contacts V) {A B : Finset (Fin N)}
    {r : ℝ} {v : Fin N}
    (old : ∀ i ∈ A, ∀ j ∈ B, i ≠ j → (C.u i).val j ^ 2 ≤ r)
    (left : ∀ i ∈ A, (C.u i).val v ^ 2 ≤ r)
    (right : ∀ j ∈ B, (C.u j).val v ^ 2 ≤ r) :
    ∀ i ∈ insert v A, ∀ j ∈ insert v B, i ≠ j → (C.u i).val j ^ 2 ≤ r := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with hiv | hiA
  · rcases mem_insert.mp hj with hjv | hjB
    · exact (hij (hiv.trans hjv.symm)).elim
    · rw [hiv, C.symm v j]
      exact right j hjB
  · rcases mem_insert.mp hj with hjv | hjB
    · rw [hjv]
      exact left i hiA
    · exact old i hiA j hjB hij

private structure ContactChoice (C : Contacts V) (S D : Finset (Fin N)) : Prop where
  sub : D ⊆ S
  size : S.card + D.card ≤ Module.finrank ℝ V
  pos : ∀ i ∈ S, 0 < C.w i
  ss : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C.u i).val j ^ 2 ≤ 3/4
  ds : ∀ i ∈ D, ∀ j ∈ S, i ≠ j → (C.u i).val j ^ 2 ≤ 1/4
  dd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (C.u i).val j ^ 2 ≤ 1/8

private def contactScore (n : ℕ) (S D : Finset (Fin N)) : ℕ :=
  (n+1)*S.card + D.card

set_option maxHeartbeats 1200000 in
private lemma improveContacts (C : Contacts V) (S D : Finset (Fin N))
    (h : ContactChoice C S D) (room : S.card + D.card < Module.finrank ℝ V) :
    ∃ S' D', ContactChoice C S' D' ∧
      contactScore (Module.finrank ℝ V) S D < contactScore (Module.finrank ℝ V) S' D' := by
  obtain ⟨v,hv,small⟩ := lightContact C S D h.sub h.pos room
  have single {A : Finset (Fin N)} {i : Fin N} (hi : i ∈ A) :
      (C.u i).val v ^ 2 ≤ contactLoad C A v :=
    Finset.single_le_sum (f := fun j => (C.u j).val v ^ 2) (fun _ _ => sq_nonneg _) hi
  have nonneg : 0 ≤ contactLoad C D v := by
    unfold contactLoad
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fresh : v ∉ S := by
    intro hin
    have hh := single hin
    rw [C.diag v hv, one_pow] at hh
    linarith only [hh, nonneg, small]
  by_cases fits : ∀ i ∈ S, (C.u i).val v ^ 2 ≤ 3/4
  · -- More distinct contacts take precedence over all previous doubles.
    refine ⟨insert v S, ∅, ?_, ?_⟩
    · refine ⟨empty_subset _, ?_, ?_, extendContacts C h.ss fits fits, ?_, ?_⟩
      · rw [card_insert_of_notMem fresh, card_empty]
        omega
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact hv
        · exact h.pos _ hi
      · simp
      · simp
    · unfold contactScore
      rw [card_insert_of_notMem fresh, card_empty, Nat.mul_add, Nat.mul_one]
      omega
  push Not at fits
  obtain ⟨k,hk,heavy⟩ := fits
  -- The unique offending contact is single. Replacing it by a double
  -- leaves less than a quarter of the load for all other contacts.
  have once : k ∉ D := by
    intro hd
    linarith only [single hk, single hd, small, heavy]
  have sub : D ⊆ S.erase k := by
    intro i hi
    exact mem_erase.mpr ⟨fun he => once (he ▸ hi), h.sub hi⟩
  have pair {i : Fin N} (hi : i ∈ S.erase k) :
      (C.u i).val v ^ 2 + (C.u k).val v ^ 2 ≤ contactLoad C S v := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    exact Finset.add_le_sum (f := fun j => (C.u j).val v ^ 2)
      (fun _ _ => sq_nonneg _) mem hk ne
  have nearS (i : Fin N) (hi : i ∈ S.erase k) : (C.u i).val v ^ 2 ≤ 1/4 := by
    linarith only [pair hi, heavy, nonneg, small]
  have nearD (i : Fin N) (hi : i ∈ D) : (C.u i).val v ^ 2 ≤ 1/8 := by
    linarith only [pair (sub hi), heavy, single hi, small]
  have count : (insert v (S.erase k)).card = S.card := by
    rw [card_insert_of_notMem (show v ∉ S.erase k from
      fun hm => fresh (mem_erase.mp hm).2), card_erase_add_one hk]
  have plus : (insert v D).card = D.card + 1 :=
    card_insert_of_notMem (fun hm => fresh (h.sub hm))
  refine ⟨insert v (S.erase k), insert v D, ?_, ?_⟩
  · refine ⟨insert_subset_insert v sub, ?_, ?_, ?_, ?_, ?_⟩
    · rw [count, plus]
      omega
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hv
      · exact h.pos _ (mem_erase.mp hi).2
    · have weak (i : Fin N) (hi : i ∈ S.erase k) : (C.u i).val v ^ 2 ≤ 3/4 := by
        linarith only [nearS i hi]
      exact extendContacts C
        (fun i hi j hj => h.ss i (mem_erase.mp hi).2 j (mem_erase.mp hj).2) weak weak
    · exact extendContacts C
        (fun i hi j hj => h.ds i hi j (mem_erase.mp hj).2) (fun i hi => nearS i (sub hi)) nearS
    · exact extendContacts C h.dd nearD nearD
  · unfold contactScore
    rw [count, plus]
    omega

theorem select (C : Contacts V) :
    ∃ S D : Finset (Fin N), D ⊆ S ∧ S.card+D.card = Module.finrank ℝ V ∧
      (∀ i ∈ S, 0 < C.w i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C.u i).val j ^ 2 ≤ 3/4) ∧
      (∀ i ∈ D, ∀ j ∈ S, i ≠ j → (C.u i).val j ^ 2 ≤ 1/4) ∧
      (∀ i ∈ D, ∀ j ∈ D, i ≠ j → (C.u i).val j ^ 2 ≤ 1/8) := by
  classical
  let choices := (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter
    (fun p => ContactChoice C p.1 p.2)
  have empty : ContactChoice C ∅ ∅ := by
    constructor <;> simp
  have ne : choices.Nonempty :=
    ⟨(∅,∅), mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  obtain ⟨⟨S,D⟩,hp,hmax⟩ := Finset.exists_max_image choices
    (fun p => contactScore (Module.finrank ℝ V) p.1 p.2) ne
  have h : ContactChoice C S D := (mem_filter.mp hp).2
  refine ⟨S,D,h.sub,le_antisymm h.size ?_,h.pos,h.ss,h.ds,h.dd⟩
  by_contra! room
  obtain ⟨S',D',ok,better⟩ := improveContacts C S D h room
  exact (not_le_of_gt better) (hmax (S',D') (mem_filter.mpr ⟨mem_univ _, ok⟩))

end Peak
end

section
-- Distinguish the two copies of a doubled contact before reindexing.
-- The two finsets need not be disjoint.
namespace Peak
open Finset

theorem packUnion {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (S D : Finset (Fin N))
    (card : S.card + D.card = Module.finrank ℝ V)
    (x y : Fin N → V)
    (nx : ∀ i ∈ S, ‖x i‖ = 1)
    (ny : ∀ i ∈ D, ‖y i‖ = 1)
    (bound : ∀ j, (∑ i ∈ S, max (|(x i).val j| - 14/15) 0) +
      (∑ i ∈ D, max (|(y i).val j| - 14/15) 0) ≤ 1/15) : Pack V (1/15) := by
  classical
  let e : Fin (Module.finrank ℝ V) ≃ (↥S ⊕ ↥D) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    exact card.symm)
  let u : (↥S ⊕ ↥D) → V := Sum.elim (fun i => x i.val) (fun i => y i.val)
  have unit (i : ↥S ⊕ ↥D) : ‖u i‖ = 1 := by
    cases i with
    | inl a => exact nx a.val a.property
    | inr b => exact ny b.val b.property
  refine ⟨fun i => u (e i), fun i => unit (e i), ?_⟩
  intro j
  let f : V → ℝ := fun v => max (|v.val j| - 14/15) 0
  rw [show (1:ℝ)-1/15 = 14/15 by norm_num]
  change ∑ i, f (u (e i)) ≤ (1:ℝ)/15
  calc
    _ = ∑ a, f (u a) := Equiv.sum_comp e (fun a => f (u a))
    _ = (∑ i ∈ S, f (x i)) + (∑ i ∈ D, f (y i)) := by
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (Finset.sum_coe_sort S (fun i => f (x i)))
        (Finset.sum_coe_sort D (fun i => f (y i)))
    _ ≤ _ := bound j

end Peak
end

section
noncomputable section
namespace Peak
open Finset
variable {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

-- A signed sum evaluates to the sum of absolute values in a prescribed row.
-- Expand its weighted square norm using the contact identities.
lemma square_sum (C : Contacts V) (A : Finset (Fin N)) (j : Fin N) :
    (∑ i ∈ A, |(C.u i).val j|)^2 ≤ ∑ i ∈ A, ∑ k ∈ A, |(C.u i).val k| := by
  let s (i : Fin N) : ℝ := if 0 ≤ (C.u i).val j then 1 else -1
  let x := ∑ i ∈ A, s i • C.u i
  have val (r : Fin N) : x.val r = ∑ i ∈ A, s i * (C.u i).val r := by
    change (V.subtype x) r = _
    simp [x, map_sum, Finset.sum_apply]
  have vj : x.val j = ∑ i ∈ A, |(C.u i).val j| := by
    rw [val]
    refine sum_congr rfl fun i _ => ?_
    unfold s
    split
    · rename_i h
      rw [abs_of_nonneg h, one_mul]
    · rename_i h
      rw [abs_of_neg (not_le.mp h), neg_one_mul]
  have eval (i : Fin N) :
      ∑ k, C.w k * x.val k * (C.u i).val k = x.val i := by
    simpa only [C.symm i] using C.iso x i
  rw [← vj]
  refine (C.bound x j).trans ?_
  calc
    _ = ∑ k, ∑ i ∈ A, s i * (C.w k * x.val k * (C.u i).val k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [sq, ← mul_assoc, show C.w k * x.val k * x.val k =
          C.w k * x.val k * (∑ i ∈ A, s i * (C.u i).val k) from
            congrArg (fun r => C.w k * x.val k * r) (val k), mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    _ = ∑ i ∈ A, s i * x.val i := by
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => by rw [← mul_sum, eval])
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [val, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [C.symm k i]
      have h (a : Fin N) : |s a| = 1 := by unfold s; split <;> norm_num
      exact (le_abs_self _).trans (by rw [abs_mul, abs_mul, h, h, one_mul, one_mul])

lemma bound_abs_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : |x| ≤ y := by
  nlinarith only [sq_abs x, h, hy, abs_nonneg x]

lemma singles (C : Contacts V) (A : Finset (Fin N)) (j : Fin N)
    (pos : ∀ i ∈ A, 0 < C.w i)
    (corr : ∀ i ∈ A, ∀ k ∈ A, i ≠ k → (C.u i).val k ^ 2 ≤ 3/4) :
    ∑ i ∈ A, (|(C.u i).val j| - 14/15) ≤ 1/15 := by
  have row (i : Fin N) (hi : i ∈ A) :
      ∑ k ∈ A, |(C.u i).val k| ≤ A.card * (13/15 : ℝ) + 2/15 := by
    calc
      _ ≤ ∑ k ∈ A, ((13/15 : ℝ) + if i=k then 2/15 else 0) := by
        refine sum_le_sum fun k hk => ?_
        by_cases e : i = k
        · subst k
          rw [C.diag i (pos i hi)]
          norm_num
        · rw [if_neg e, add_zero]
          exact bound_abs_sq (by norm_num) ((corr i hi k hk e).trans (by norm_num))
      _ = _ := by simp [sum_add_distrib, hi]
  have h := (square_sum C A j).trans (sum_le_sum row)
  rw [sum_const, nsmul_eq_mul] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have aux : ∀ a b : ℝ, a^2 ≤ b * (b*(13/15) + 2/15) → 0 ≤ b →
      a - b*(14/15) ≤ 1/15 := by
    intro a b hab hb
    by_contra! hlt
    have hsq := pow_lt_pow_left₀ (show b*(14/15)+1/15 < a by linarith)
      (by positivity) (show (2 : ℕ) ≠ 0 by decide)
    nlinarith only [hab, hsq, sq_nonneg (b - 1)]
  exact aux _ _ h (by positivity)

end Peak
end
end

section
noncomputable section
namespace Peak
open Finset
variable {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

-- Ordered pairs give a convenient uniform bound for all three types.
def pairLimit (a b : Prop) [Decidable a] [Decidable b] : ℝ :=
  if a then (if b then 9/25 else 1/2) else (if b then 1/2 else 13/15)

structure Selected {V : Submodule ℝ (Fin N → ℝ)} (C : Contacts V)
    (S D : Finset (Fin N)) : Prop where
  sub : D ⊆ S
  pos : ∀ i ∈ S, 0 < C.w i
  ss : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → (C.u i).val k ^ 2 ≤ 3/4
  ds : ∀ i ∈ D, ∀ k ∈ S, i ≠ k → (C.u i).val k ^ 2 ≤ 1/4
  dd : ∀ i ∈ D, ∀ k ∈ D, i ≠ k → (C.u i).val k ^ 2 ≤ 1/8

variable {C : Contacts V} {S D : Finset (Fin N)}

lemma Selected.corr (sel : Selected C S D) {i k : Fin N} (hi : i ∈ S) (hk : k ∈ S)
    (ne : i ≠ k) : |(C.u i).val k| ≤ pairLimit (i ∈ D) (k ∈ D) := by
  unfold pairLimit
  by_cases a : i ∈ D <;> by_cases b : k ∈ D <;> simp only [a,b, if_true, if_false]
  · exact bound_abs_sq (by norm_num) ((sel.dd i a k b ne).trans (by norm_num))
  · exact bound_abs_sq (by norm_num) ((sel.ds i a k hk ne).trans (by norm_num))
  · rw [C.symm i k]
    exact bound_abs_sq (by norm_num) ((sel.ds k b i hi ne.symm).trans (by norm_num))
  · exact bound_abs_sq (by norm_num) ((sel.ss i hi k hk ne).trans (by norm_num))

lemma Selected.pair (sel : Selected C S D) (j : Fin N) {i k : Fin N}
    (hi : i ∈ D) (hk : k ∈ S) (ik : i ≠ k) :
    |(C.u i).val j| + |(C.u k).val j| ≤ if k ∈ D then (33/20 : ℝ) else 7/4 := by
  have h := square_sum C {i,k} j
  simp only [sum_insert (show i ∉ ({k} : Finset (Fin N)) by simp [ik]), sum_singleton,
    C.diag i (sel.pos i (sel.sub hi)), C.diag k (sel.pos k hk), abs_one, C.symm k i] at h
  have r := sel.corr (sel.sub hi) hk ik
  by_cases hkd : k ∈ D <;> simp [pairLimit, hi, hkd] at r ⊢
  · exact (le_abs_self _).trans (bound_abs_sq (by norm_num) (by linarith only [h, r]))
  · exact (le_abs_self _).trans (bound_abs_sq (by norm_num) (by linarith only [h, r]))

lemma Selected.triple (sel : Selected C S D) (j : Fin N) {i k l : Fin N}
    (hi : i ∈ D) (hk : k ∈ S) (hl : l ∈ S) (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l)
    (ai : 71/90 < |(C.u i).val j|)
    (ak : (if k ∈ D then (71/90:ℝ) else 14/15) < |(C.u k).val j|)
    (al : (if l ∈ D then (71/90:ℝ) else 14/15) < |(C.u l).val j|) : False := by
  have h := square_sum C {i,k,l} j
  simp only [sum_insert (show i ∉ ({k,l} : Finset (Fin N)) by simp [ik, il]),
    sum_insert (show k ∉ ({l} : Finset (Fin N)) by simp [kl]), sum_singleton,
    C.diag i (sel.pos i (sel.sub hi)), C.diag k (sel.pos k hk), C.diag l (sel.pos l hl),
    abs_one, C.symm k i, C.symm l i, C.symm l k] at h
  have r := sel.corr (sel.sub hi) hk ik
  have s := sel.corr (sel.sub hi) hl il
  have t := sel.corr hk hl kl
  let a := (71/90:ℝ) + (if k ∈ D then 71/90 else 14/15) + (if l ∈ D then 71/90 else 14/15)
  have u : a < |(C.u i).val j| + (|(C.u k).val j| + |(C.u l).val j|) := by
    unfold a
    linarith only [ai, ak, al]
  have v := pow_lt_pow_left₀ u (show 0 ≤ a by unfold a; split_ifs <;> norm_num)
    (show (2 : ℕ) ≠ 0 by decide)
  by_cases kd : k ∈ D <;> by_cases ld : l ∈ D <;>
    simp only [a, pairLimit, hi, kd, ld, if_true, if_false] at v r s t <;>
    linarith only [h,v,r,s,t]

end Peak
end
end

section
noncomputable section
namespace Peak

-- The two vectors from one contact need only one allowance in each row.
def cut (x : ℝ) : ℝ := max (x - 14/15) 0

lemma twoPeaks {p q h : ℝ} (hp : p ≤ 1) (hq : q ≤ 1)
    (xp : p ≤ 6/7*h+9/35) (xq : q ≤ h+3/25)
    (joint : p+q ≤ 29/15) (both : 14/15 < p → 14/15 < q → 44/45 < h)
    (active : 0 < cut p + cut q) :
    71/90 < h ∧ cut p + cut q ≤ 1/15 ∧ (h ≤ 44/45 →
      cut p + cut q ≤ h + 3/20 - 14/15 ∧
      (h ≤ 24/25 → cut p + cut q ≤ 6/7*h + 9/35 - 14/15)) := by
  unfold cut at *
  by_cases a : 14/15 < p
  · rw [max_eq_left (sub_nonneg.mpr a.le)] at active ⊢
    by_cases b : 14/15 < q
    · rw [max_eq_left (sub_nonneg.mpr b.le)]
      exact ⟨by linarith, by linarith, fun u => False.elim ((both a b).not_ge u)⟩
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt b))]
      exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, fun _ => by linarith⟩⟩
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt a))] at active ⊢
    by_cases b : 14/15 < q
    · rw [max_eq_left (sub_nonneg.mpr b.le)]
      exact ⟨by linarith, by linarith, fun _ => ⟨by linarith, fun _ => by linarith⟩⟩
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt b))] at active
      linarith

end Peak
end
end

section
noncomputable section
namespace Peak
open Finset
variable {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

lemma row_bound {C : Contacts V} {S D : Finset (Fin N)}
    (sel : Selected C S D) (j : Fin N) (f : Fin N → ℝ) (nn : ∀ i, 0 ≤ f i)
    (one : ∀ i ∈ S, i ∉ D → f i = cut |(C.u i).val j|)
    (two : ∀ i ∈ D, 0 < f i →
      71/90 < |(C.u i).val j| ∧ f i ≤ 1/15 ∧ (|(C.u i).val j| ≤ 44/45 →
      f i ≤ |(C.u i).val j| + 3/20 - 14/15 ∧
      (|(C.u i).val j| ≤ 24/25 → f i ≤ 6/7*|(C.u i).val j| + 9/35 - 14/15))) :
    ∑ i ∈ S, f i ≤ 1/15 := by
  let A := S.filter fun i => 0 < f i
  have sub : A ⊆ S := filter_subset _ _
  have pos (i) (hi : i ∈ A) := (mem_filter.mp hi).2
  have hsum : ∑ i ∈ A, f i = ∑ i ∈ S, f i := by
    refine sum_subset sub ?_
    intro i hi h
    exact le_antisymm (not_lt.mp fun hn => h (mem_filter.mpr ⟨hi,hn⟩)) (nn i)
  rw [← hsum]
  have high (i) (hi : i ∈ A) (nd : i ∉ D) :
      14/15 < |(C.u i).val j| ∧ f i = |(C.u i).val j| - 14/15 := by
    have h := pos i hi
    rw [one i (sub hi) nd, cut] at h ⊢
    have aux := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
    exact ⟨sub_pos.mp aux, max_eq_left aux.le⟩
  have active (i) (hi : i ∈ A) :
      (if i ∈ D then (71/90:ℝ) else 14/15) < |(C.u i).val j| := by
    split
    · rename_i h; exact (two i h (pos i hi)).1
    · rename_i h; exact (high i hi h).1
  by_cases hd : ∃ i ∈ A, i ∈ D
  · obtain ⟨i,hi,di⟩ := hd
    obtain ⟨big,lim,detail⟩ := two i di (pos i hi)
    by_cases hk : ∃ k ∈ A, i ≠ k
    · obtain ⟨k,hk,ik⟩ := hk
      have eq : A = {i,k} := by
        ext l
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hl
          by_contra! h
          exact sel.triple j di (sub hk) (sub hl) ik (Ne.symm h.1) (Ne.symm h.2)
            big (active k hk) (active l hl)
        · rintro (rfl | rfl) <;> assumption
      rw [eq, sum_pair ik]
      have p := sel.pair j di (sub hk) ik
      by_cases dk : k ∈ D
      · rw [if_pos dk] at p
        obtain ⟨big',_,detail'⟩ := two k dk (pos k hk)
        have fi := (detail (by linarith only [p,big'])).2 (by linarith only [p,big'])
        have fk := (detail' (by linarith only [p,big])).2 (by linarith only [p,big])
        linarith only [p,fi,fk]
      · rw [if_neg dk] at p
        obtain ⟨u,v⟩ := high k hk dk
        have fi := (detail (by linarith only [p,u])).1
        linarith only [p,v,fi]
    · have eq : A = {i} := by
        ext k
        rw [mem_singleton]
        exact ⟨fun h => Eq.symm (Classical.byContradiction fun ne => hk ⟨k,h,ne⟩),
          fun e => e.symm ▸ hi⟩
      rwa [eq, sum_singleton]
  · have eq : ∑ i ∈ A, f i = ∑ i ∈ A, (|(C.u i).val j| - 14/15) :=
      sum_congr rfl fun i hi => (high i hi (fun di => hd ⟨i,hi,di⟩)).2
    rw [eq]
    exact singles C A j (fun i hi => sel.pos i (sub hi))
      (fun i hi k hk => sel.ss i (sub hi) k (sub hk))

end Peak
end
end

section
noncomputable section
namespace Peak
open Finset

theorem packStep {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (ne : V ≠ ⊥)
    (ih : ∀ W : Submodule ℝ (Fin N → ℝ),
      Module.finrank ℝ W < Module.finrank ℝ V → Pack W (1/15)) : Pack V (1/15) := by
  classical
  obtain ⟨C⟩ := contacts V ne
  obtain ⟨S, D, sub, card, pos, ss, ds, dd⟩ := Peak.select C
  have sel : Selected C S D := ⟨sub, pos, ss, ds, dd⟩
  by_cases easy : ∃ i ∈ D, ∀ z : V, z.val i = 0 → ‖z‖ = 1 → ‖C.u i + z‖ ≤ 28/15
  · obtain ⟨i, di, e⟩ := easy
    exact extend V i (C.u i) (C.norm i (pos i (sub di))) (C.diag i (pos i (sub di))) e ih
  push Not at easy
  have make (i : Fin N) : ∃ x y : V,
      (i ∉ D → x = C.u i) ∧ (i ∈ D → ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ∀ j,
        (|x.val j| ≤ 6/7 * |(C.u i).val j| + 9/35) ∧
        (|y.val j| ≤ |(C.u i).val j| + 3/25) ∧
        (|x.val j| + |y.val j| ≤ 29/15) ∧
        (14/15 < |x.val j| → 14/15 < |y.val j| → 44/45 < |(C.u i).val j|)) := by
    by_cases di : i ∈ D
    · obtain ⟨z, zi, zn, big⟩ := easy i di
      obtain ⟨x, y, h⟩ := perturb V i (C.u i) z (C.norm i (pos i (sub di)))
        (C.diag i (pos i (sub di))) zn zi big
      exact ⟨x, y, fun nd => False.elim (nd di), fun _ => h⟩
    · exact ⟨C.u i, 0, fun _ => rfl, fun hn => False.elim (di hn)⟩
  choose x y hx hy using make
  refine packUnion S D card x y ?_ (fun i di => (hy i di).2.1) ?_
  · intro i hi
    by_cases di : i ∈ D
    · exact (hy i di).1
    · rw [hx i di, C.norm i (pos i hi)]
  intro j
  let f (i : Fin N) := cut |(x i).val j| + if i ∈ D then cut |(y i).val j| else 0
  have nn (i) : 0 ≤ f i := by
    unfold f cut
    exact add_nonneg (le_max_right _ _) (by split; exact le_max_right _ _; exact le_rfl)
  have eval : (∑ i ∈ S, f i) =
      (∑ i ∈ S, cut |(x i).val j|) + (∑ i ∈ D, cut |(y i).val j|) := by
    have eq : S.filter (· ∈ D) = D := by
      ext i
      exact mem_filter.trans ⟨And.right, fun h => ⟨sub h,h⟩⟩
    unfold f
    rw [sum_add_distrib, ← sum_filter, eq]
  change (∑ i ∈ S, cut |(x i).val j|) + (∑ i ∈ D, cut |(y i).val j|) ≤ 1/15
  rw [← eval]
  refine row_bound sel j f nn ?_ ?_
  · intro i _ nd
    simp [f,nd,hx i nd]
  intro i di
  unfold f
  rw [if_pos di]
  obtain ⟨nx,ny,bounds⟩ := hy i di
  obtain ⟨p,q,m,b⟩ := bounds j
  have le (r : V) (nr : ‖r‖ = 1) : |r.val j| ≤ 1 := by
    rw [← nr, ← Real.norm_eq_abs]
    exact norm_le_pi_norm r.val j
  exact twoPeaks (le _ nx) (le _ ny) p q m b

lemma packAll (N : ℕ) (V : Submodule ℝ (Fin N → ℝ)) : Pack V (1/15) := by
  induction V using WellFounded.induction
      (measure (fun W : Submodule ℝ (Fin N → ℝ) => Module.finrank ℝ W)).wf with
  | h V ih =>
    by_cases h : V = ⊥
    · subst V
      exact Peak.empty N
    exact packStep V h (fun W hw => ih W hw)

end Peak
end

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4.H3 := by
  exact Peak.finish (fun N V _ => Peak.packAll N V)
end
