import OMAReductions.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1

/-!
# Five outcomes in dimension three

Credit: @pavel-voronin

The remaining questions are feasibility problems for positive semidefinite
matrices. The two cases distinguish whether some pair of traces sums to at
most one. All five traces must be at least 1/3.

* The construction for four outcomes now works at visibility 41/50. It uses
  different weights on the eight bases and a different interpolation point.
* Random reassignment of outcomes changes visibility u to -u/2. This gives
  enough weight for the reflected measurement when a small effect is removed.
* A strict separating functional attains its maximum on the compact set of
  normalized frames. Dependence or a trace below 1/3 contradicts maximality
  or separation. Two-row rotations give the first variation without calculus.
* At a maximizing frame it suffices to match the compression to the plane
  perpendicular to each row. No other entries of the individual effects
  have to match.
* A triple of positive matrices with trace one and sum one is simulable.
  At an extreme point three nonprojectors would supply nine traceless
  directions. A dependence gives a perturbation in both directions.
  Once one effect is a projector the same argument on its complement
  rules out a nonprojector among the two remaining effects.

For a fixed input, H1 and H2 use 125 assignments g of three labels to five
outcomes. The blocks R g k include their weights, so the constraints are
linear equalities and positive semidefinite conditions. A zero weight is
allowed. There is no requirement to find projective bases in these steps.

This file extends the constructions in #382748 and #382884. The rank and
dependence arguments also use the earlier independent-frame reduction by
the same contributor.
-/

namespace OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1_H1_R1

open OMA.S_optimal_qutrit_projective_simulability
open Matrix Finset
open scoped ComplexOrder

private lemma phase_factor (a : ℂ) :
    ∃ e : ℂ, star e * e = 1 ∧ (‖a‖ : ℂ) * e = a := by
  by_cases h : a = 0
  · exact ⟨1, by simp, by simp [h]⟩
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  refine ⟨a / (‖a‖ : ℂ), ?_, mul_div_cancel₀ _ hn⟩
  rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    mul_comm ((starRingEnd ℂ) a), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow, sq, div_self (mul_ne_zero hn hn)]

/-- Choose phases of the frame vectors so that their normalized relation is real. -/
private lemma real_relation {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v) :
    ∃ (x : ι → Fin 3 → ℂ) (s : ι → ℝ),
      (∀ i, A i = vecMulVec (star (x i)) (x i)) ∧
      (∀ i, 0 ≤ s i) ∧ ∑ i, s i ^ 2 = 1 ∧
      ∀ a, ∑ i, (s i : ℂ) * x i a = 0 := by
  choose v he using hv
  have hlin : ¬ LinearIndependent ℂ v := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp [hn] at h
  rw [Fintype.linearIndependent_iff] at hlin
  push Not at hlin
  obtain ⟨d, hd, k, hk⟩ := hlin
  let t := Real.sqrt (∑ i, ‖d i‖ ^ 2)
  have hp : 0 < ∑ i, ‖d i‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ _, pow_pos (norm_pos_iff.mpr hk) _⟩
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  choose e hu heq using fun i => phase_factor (d i)
  refine ⟨fun i a => e i * v i a, fun i => ‖d i‖ / t, ?_,
    fun i => div_nonneg (norm_nonneg _) ht.le, ?_, ?_⟩
  · intro i
    rw [he]
    ext a b
    simp only [vecMulVec_apply, Pi.star_apply, star_mul]
    symm
    calc
      _ = (star (e i) * e i) * (star (v i a) * v i b) := by ring
      _ = _ := by rw [hu, one_mul]
  · simp only [div_pow, ← Finset.sum_div]
    rw [show t ^ 2 = _ from Real.sq_sqrt hp.le, div_self hp.ne']
  · intro a
    have hda : ∑ i, d i * v i a = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hd a
    calc
      _ = (∑ i, d i * v i a) / (t : ℂ) := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_div, ← mul_assoc, div_mul_eq_mul_div, heq, div_mul_eq_mul_div]
      _ = 0 := by rw [hda, zero_div]

private lemma completed_gram {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (ht : ∑ i, vecMulVec (star (x i)) (x i) = (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hs : ∑ i, s i ^ 2 = 1) (hz : ∀ a, ∑ i, (s i : ℂ) * x i a = 0) :
    ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j := by
  let V : Matrix ι (Fin 3) ℂ := Matrix.of x
  let U : Matrix ι Unit ℂ := Matrix.of fun i _ => (s i : ℂ)
  have hV : Vᴴ * V = 1 := by
    rw [← ht]
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, V]
  have hU : Uᴴ * U = 1 := by
    ext i j
    have he : ∑ a, (s a : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    simpa [Matrix.mul_apply, Matrix.one_apply, U, sq] using he
  have hUV : Uᴴ * V = 0 := by
    ext i j
    simpa [Matrix.mul_apply, V, U] using hz j
  have hVU : Vᴴ * U = 0 := by
    simpa using congrArg Matrix.conjTranspose hUV
  let e : ι ≃ Fin 3 ⊕ Unit := (Fintype.card_eq.mp (by simp [hn])).some
  have h : fromCols V U * fromRows Vᴴ Uᴴ = 1 := by
    rw [fromCols_mul_fromRows_eq_one_comm e, fromRows_mul_fromCols,
      hV, hVU, hUV, hU, fromBlocks_one]
  rw [fromCols_mul_fromRows] at h
  intro i j
  apply eq_sub_iff_add_eq.mpr
  simpa [Matrix.mul_apply, V, U, dotProduct, Matrix.one_apply] using
    congrArg (fun M => M i j) h

/-- Removing row j leaves a basis after one real rank-one correction.
The scalar identity has two roots, one for each sign. -/
private lemma corrected_gram {ι : Type} [DecidableEq ι]
    (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hg : ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j)
    (j : ι) (z : ℝ) (hz : z ^ 2 * (1 - s j ^ 2) = 1 + 2 * z * s j)
    (i k : ι) (hi : i ≠ j) (hk : k ≠ j) :
    (x i + ((s i : ℂ) * z) • x j) ⬝ᵥ star (x k + ((s k : ℂ) * z) • x j) =
      if i = k then 1 else 0 := by
  have he : (z : ℂ) ^ 2 * (1 - (s j : ℂ) ^ 2) = 1 + 2 * z * (s j : ℂ) := by
    exact_mod_cast hz
  rw [star_add, star_smul, star_mul, show star (z : ℂ) = (z : ℂ) by simp,
    show star (s k : ℂ) = (s k : ℂ) by simp]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hg, if_neg hi, if_neg (Ne.symm hk), if_true]
  linear_combination (s i : ℂ) * (s k : ℂ) * he

private lemma omit_pvm {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (j : ι) (y : ι → Fin 3 → ℂ)
    (hy : ∀ i k, i ≠ j → k ≠ j → y i ⬝ᵥ star (y k) = if i = k then 1 else 0) :
    let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else vecMulVec (star (y i)) (y i)
    (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i k, i ≠ k → P i * P k = 0) ∧ ∑ i, P i = 1 := by
  intro P
  refine ⟨fun i => ?_, fun i k hik => ?_, ?_⟩
  · by_cases hi : i = j
    · simp [P, hi]
    rw [show P i = _ from if_neg hi]
    refine ⟨(posSemidef_vecMulVec_star_self _).isHermitian.eq, ?_⟩
    rw [vecMulVec_mul_vecMulVec, hy i i hi hi, if_pos rfl, one_smul]
  · by_cases hi : i = j
    · simp [P, hi]
    by_cases hk : k = j
    · simp [P, hk]
    simp [P, hi, hk, vecMulVec_mul_vecMulVec, hy i k hi hk, hik]
  · let W : Matrix {i // i ≠ j} (Fin 3) ℂ := Matrix.of fun i => y i.val
    have hc : Fintype.card {i // i ≠ j} = Fintype.card (Fin 3) := by
      rw [Fintype.card_subtype_compl (fun i => i = j)]
      simp [hn]
    have hW : W * Wᴴ = 1 := by
      ext a b
      simpa [W, Matrix.mul_apply, dotProduct, Matrix.one_apply, Subtype.ext_iff] using
        hy a.val b.val a.property b.property
    have hU := (mul_eq_one_comm_of_card_eq _ _ ℂ hc).mp hW
    have hsum : ∑ i, P i = ∑ i : {i // i ≠ j}, vecMulVec (star (y i)) (y i) := by
      rw [← Finset.sum_subtype (univ.filter (fun i => i ≠ j))
        (p := fun i => i ≠ j) (by simp) (fun i => vecMulVec (star (y i)) (y i))]
      simp [P, sum_filter]
    rw [hsum, ← hU]
    ext a b
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, W]

private lemma weighted_entry (r t u : ℝ) (a b f g : ℂ) (h : 1 - r * t ≠ 0) :
    (((3 - 5 * r * t) * (1 - r * t) ^ 2 : ℝ) : ℂ) *
      ((a + f * (u * ((r / (1 - r * t) : ℝ) : ℂ))) *
        (b + u * ((r / (1 - r * t) : ℝ) : ℂ) * g)) =
      (3 - 5 * (r : ℂ) * t) *
        (((1 - r * (t : ℂ)) * a + u * (r : ℂ) * f) *
          ((1 - r * (t : ℂ)) * b + u * (r : ℂ) * g)) := by
  have hd : (1 - (r : ℂ) * t) ≠ 0 := by exact_mod_cast h
  push_cast
  field_simp

/- Before division by 50, the coefficient of the diagonal correction is 6.
It removes the fictitious contribution of the omitted outcome. -/
set_option maxHeartbeats 600000 in
private lemma two_signs {ι : Type} [DecidableEq ι]
    (x : ι → Fin 3 → ℂ) (s : ι → ℝ) (j i : ι) (a b : Fin 3)
    (hp : 1 - 1 * s j ≠ 0) (hm : 1 - -1 * s j ≠ 0) :
    let r : Bool → ℝ := fun l => if l then 1 else -1
    let w : Bool → ℝ := fun l => (3 - 5 * r l * s j) * (1 - r l * s j) ^ 2
    let y := fun l => x i + ((s i : ℂ) * ((r l / (1 - r l * s j) : ℝ) : ℂ)) • x j
    ∑ l, (w l : ℂ) * ((if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ)
        else vecMulVec (star (y l)) (y l)) a b) =
      (6 + 26 * (s j : ℂ) ^ 2) * (star (x i a) * x i b) -
      16 * (s i : ℂ) * (s j * (star (x j a) * x i b + star (x i a) * x j b)) +
      6 * (s i : ℂ) ^ 2 * (star (x j a) * x j b) -
      (if i = j then 6 * (star (x i a) * x i b) else 0) := by
  intro r w y
  by_cases hij : i = j
  · subst j
    simp only [if_true, Matrix.zero_apply, mul_zero, sum_const_zero]
    ring
  simp only [if_neg hij, sub_zero, Fintype.sum_bool, vecMulVec_apply, Pi.star_apply, y,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal, w, r, if_true, Bool.false_eq_true, if_false]
  rw [mul_comm (↑(1 / (1 - 1 * s j) : ℝ) : ℂ) (s i : ℂ),
    mul_comm (↑(-1 / (1 - -1 * s j) : ℝ) : ℂ) (s i : ℂ)]
  rw [weighted_entry 1 _ _ _ _ _ _ hp, weighted_entry (-1) _ _ _ _ _ _ hm]
  push_cast
  ring

private lemma sum_corrections {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (ht : ∑ i, vecMulVec (star (x i)) (x i) = (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hs : ∑ i, s i ^ 2 = 1) (hz : ∀ a, ∑ i, (s i : ℂ) * x i a = 0)
    (i : ι) (a b : Fin 3) :
    ∑ j, ((6 + 26 * (s j : ℂ) ^ 2) * (star (x i a) * x i b) -
      16 * (s i : ℂ) * (s j * (star (x j a) * x i b + star (x i a) * x j b)) +
      6 * (s i : ℂ) ^ 2 * (star (x j a) * x j b) -
      (if i = j then 6 * (star (x i a) * x i b) else 0)) =
      44 * (star (x i a) * x i b) + 6 * (s i : ℂ) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  have hs' : ∑ j, (s j : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hab : ∑ j, star (x j a) * x j b = (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
    simpa only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply] using
      congrArg (fun M => M a b) ht
  have ha : ∑ j, (s j : ℂ) * star (x j a) = 0 := by
    simpa [mul_comm] using congrArg (star : ℂ → ℂ) (hz a)
  have cross : ∑ j, (s j : ℂ) * (star (x j a) * x i b + star (x i a) * x j b) = 0 := by
    calc
      _ = (∑ j, (s j : ℂ) * star (x j a)) * x i b +
          star (x i a) * ∑ j, (s j : ℂ) * x j b := by
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ha, hz, mul_zero, zero_mul, add_zero]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hs', cross, hab]
  simp [hn]
  ring

/-- The eight projective measurements have total weight 50. After the
sum on both signs, the frame relation cancels all cross terms. -/
private lemma eight_bases {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (ht : ∑ i, vecMulVec (star (x i)) (x i) = (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hs : ∑ i, s i ^ 2 = 1) (hz : ∀ a, ∑ i, (s i : ℂ) * x i a = 0)
    (hb : ∀ i, s i ^ 2 ≤ 349 / 1000) :
    ∃ (w : ι × Bool → ℝ) (P : ι × Bool → ι → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 50 ∧
      (∀ k, (∀ i, (P k i)ᴴ = P k i ∧ P k i * P k i = P k i) ∧
        (∀ i j, i ≠ j → P k i * P k j = 0) ∧ ∑ i, P k i = 1) ∧
      ∀ i a b, ∑ k, (w k : ℂ) * P k i a b =
        44 * (star (x i a) * x i b) + 6 * (s i : ℂ) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  let r : Bool → ℝ := fun l => if l then 1 else -1
  let w : ι × Bool → ℝ := fun (j,l) =>
    (3 - 5 * r l * s j) * (1 - r l * s j) ^ 2
  let z : ι → Bool → ℝ := fun j l => r l / (1 - r l * s j)
  let y := fun j l i => x i + ((s i : ℂ) * (z j l : ℂ)) • x j
  let P : ι × Bool → ι → Matrix (Fin 3) (Fin 3) ℂ := fun (j,l) i =>
    if i = j then 0 else vecMulVec (star (y j l i)) (y j l i)
  have hg := completed_gram hn x s ht hs hz
  have hsmall (j : ι) (l : Bool) : r l * s j < 3 / 5 := by
    cases l <;> simp [r] <;> nlinarith [hb j]
  have hden (j : ι) (l : Bool) : 1 - r l * s j ≠ 0 := by linarith [hsmall j l]
  have root (j : ι) (l : Bool) :
      z j l ^ 2 * (1 - s j ^ 2) = 1 + 2 * z j l * s j := by
    have hd := hden j l
    unfold z
    field_simp
    cases l <;> simp [r] <;> ring
  refine ⟨w, P, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, l⟩
    exact mul_nonneg (by linarith [hsmall j l] : 0 ≤ 3 - 5 * r l * s j) (sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, (6 + 26 * s j ^ 2) := by
        refine sum_congr rfl fun j _ => ?_
        simp [w, r]
        ring
      _ = 50 := by
        rw [sum_add_distrib, ← mul_sum, hs]
        norm_num [hn]
  · rintro ⟨j, l⟩
    exact omit_pvm hn j (y j l) (corrected_gram x s hg j (z j l) (root j l))
  · intro i a b
    rw [Fintype.sum_prod_type, ← sum_corrections hn x s ht hs hz i a b]
    exact sum_congr rfl fun j _ => two_signs x s j i a b (hden j true) (hden j false)

private lemma residual_nonneg (p : ℝ) (hp : p ≤ 349 / 1000) :
    0 ≤ (1 - ((41 : ℝ) / 50)) * ((1 - p) / 3) - ((41 : ℝ) / 50) / 44 * 6 * p := by
  linarith

private lemma real_action (a : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    a • A = (a : ℂ) • A := by
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

private lemma scalar_completion {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : Type} [Fintype κ] (v : κ → ℝ) (P : κ → ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ k, 0 ≤ v k)
    (hp : ∀ k, (∀ i, (P k i)ᴴ = P k i ∧ P k i * P k i = P k i) ∧
      (∀ i j, i ≠ j → P k i * P k j = 0) ∧ ∑ i, P k i = 1)
    (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : ∑ k, v k + ∑ i, d i = 1)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (ha : ∀ i a b,
      (∑ k, (v k : ℂ) * P k i a b) + (d i : ℂ) * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b = A i a b) :
    A ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let R : ι → ι → Matrix (Fin 3) (Fin 3) ℂ := fun j i => if j = i then 1 else 0
  refine mem_convexHull_of_exists_fintype (Sum.elim v d) (Sum.elim P R)
    ?_ ?_ ?_ ?_
  · rintro (k | i)
    · exact hv k
    · exact hd i
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hs
  · rintro (k | j)
    · exact hp k
    · refine ⟨fun i => ?_, fun i l hil => ?_, ?_⟩
      · by_cases h : j = i <;> simp [R, h]
      · by_cases h : j = i
        · simp [R, h, hil]
        · simp [R, h]
      · simp [R]
  · rw [Fintype.sum_sum_type]
    funext i
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_eq_single (s := univ) (f := fun j => d j • R j i) i]
    · ext a b
      simpa only [real_action, R, if_true, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul] using ha i a b
    · intro j _ hji
      simp [R, hji]
    · simp

private lemma balanced_four {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (ht : ∑ i, A i = 1) (hb : ∀ i, 651 / 1000 ≤ (A i).trace.re) :
    (fun i => (((41 : ℝ) / 50) : ℂ) • A i +
      ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
        (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
        (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  obtain ⟨x, s, hx, _, hs, hz⟩ := real_relation hn A hv
  have hframe : ∑ i, vecMulVec (star (x i)) (x i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simpa only [hx] using ht
  have hg := completed_gram hn x s hframe hs hz
  have htr (i : ι) : (A i).trace = ((1 - s i ^ 2 : ℝ) : ℂ) := by
    rw [hx, trace_vecMulVec, dotProduct_comm, hg, if_pos rfl]
    push_cast
    ring
  have hb' (i : ι) : s i ^ 2 ≤ 349 / 1000 := by
    have h := hb i
    rw [htr, Complex.ofReal_re] at h
    linarith
  obtain ⟨w, P, hw, hsum, hp, hP⟩ := eight_bases hn x s hframe hs hz hb'
  let d := fun i => (1 - ((41 : ℝ) / 50)) * ((1 - s i ^ 2) / 3) - ((41 : ℝ) / 50) / 44 * 6 * s i ^ 2
  have hc := (show 0 < ((41 : ℝ) / 50) ∧ ((41 : ℝ) / 50) ≤ 41 / 50 by norm_num).1
  refine scalar_completion (fun k => ((41 : ℝ) / 50) / 44 * w k) P
    (fun k => mul_nonneg (by positivity) (hw k))
    hp d (fun i => residual_nonneg _ (hb' i)) ?_ _ ?_
  · unfold d
    rw [← mul_sum, hsum, sum_sub_distrib, ← mul_sum, ← mul_sum, ← Finset.sum_div,
      sum_sub_distrib, hs, sum_const, card_univ, hn]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · intro i a b
    simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, hP,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, htr]
    rw [hx, vecMulVec_apply, Pi.star_apply]
    unfold d
    push_cast
    ring

/-- These are the first and second moments of the three interpolation nodes. -/
private lemma moments (a m g : ℝ) (hm : m = (1 - a ^ 2) * 10000 / 6519)
    (hg : (2 * (100 * a + 59)) * g = 41 * (1 - a)) :
    m * (a - 59 / 100) + (1 - m) * ((1 + g) * (a - 1) - g * (a + 1)) = 0 ∧
    m * (a - 59 / 100) ^ 2 + (1 - m) * ((1 + g) * (a - 1) ^ 2 - g * (a + 1) ^ 2) = 0 := by
  rw [hm]
  constructor
  · linear_combination -(100 * a - 59) / 6519 * hg
  · linear_combination -2 * a * (100 * a - 59) / 6519 * hg

private lemma interpolate (u v : Fin 3 → ℂ) (a m g : ℝ)
    (hm : m = (1 - a ^ 2) * 10000 / 6519) (hg : (2 * (100 * a + 59)) * g = 41 * (1 - a)) :
    let F := fun z : ℝ =>
      vecMulVec (star (u + (z : ℂ) • v)) (u + (z : ℂ) • v)
    vecMulVec (star u) u =
      m • F (a - 59 / 100) + (1 - m) • ((1 + g) • F (a - 1) - g • F (a + 1)) := by
  intro F
  obtain ⟨h₁, h₂⟩ := moments a m g hm hg
  have e₁ := congrArg Complex.ofReal h₁
  have e₂ := congrArg Complex.ofReal h₂
  push_cast at e₁ e₂
  ext i k
  simp [F, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    Complex.real_smul]
  linear_combination -(starRingEnd ℂ (u i) * v k + starRingEnd ℂ (v i) * u k) * e₁ -
    starRingEnd ℂ (v i) * v k * e₂

private lemma scale_effect (r : ℝ) (v : Fin 3 → ℂ) :
    vecMulVec (star ((r : ℂ) • v)) ((r : ℂ) • v) =
      (r ^ 2) • vecMulVec (star v) v := by
  ext i k
  simp [Matrix.smul_apply, Complex.real_smul, vecMulVec_apply]
  ring

private lemma basis_at {ι : Type} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = 4)
    (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hg : ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j)
    (j : ι) (h : 0 < 1 - s j ^ 2) (e : ℝ) (he : e ^ 2 = 1) :
    let v := fun i => ((s i : ℂ) / ((1 - s j ^ 2 : ℝ) : ℂ)) • x j
    let y := fun i => x i + ((s j + e : ℝ) : ℂ) • v i
    let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else vecMulVec (star (y i)) (y i)
    P ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ P j = 0 ∧ ∀ i, i ≠ j → (P i).trace = 1 := by
  intro v y P
  let z := (s j + e) / (1 - s j ^ 2)
  have hz : z ^ 2 * (1 - s j ^ 2) = 1 + 2 * z * s j := by
    unfold z
    field_simp
    linear_combination he
  have hy (i : ι) : y i = x i + ((s i : ℂ) * z) • x j := by
    unfold y v z
    rw [smul_smul, Complex.ofReal_div]
    congr 2
    ring
  have ho (i k : ι) (hi : i ≠ j) (hk : k ≠ j) :
      y i ⬝ᵥ star (y k) = if i = k then 1 else 0 := by
    rw [hy, hy]
    exact corrected_gram x s hg j z hz i k hi hk
  refine ⟨omit_pvm hn j y ho, if_pos rfl, fun i hi => ?_⟩
  unfold P
  rw [if_neg hi, trace_vecMulVec, dotProduct_comm, ho i i hi hi, if_pos rfl]

private lemma chord_sum {ι : Type} [Fintype ι] (A B P Q : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (ht : ∑ i, A i = 1) (hp : P ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (hq : Q ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (m g : ℝ) (hm : 0 < m)
    (hc : ∀ i, A i = m • B i + (1 - m) • ((1 + g) • P i - g • Q i)) :
    ∑ i, B i = 1 := by
  have he := (sum_congr (s₁ := univ) rfl (fun i _ => hc i))
  rw [ht, sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_sub_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, hp.2.2, hq.2.2] at he
  have hz : m • ((∑ i, B i) - (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
    linear_combination (norm := module) -he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hm.ne')

private lemma chord_trace (A B P Q : Matrix (Fin 3) (Fin 3) ℂ) (m g : ℝ)
    (hc : A = m • B + (1 - m) • ((1 + g) • P - g • Q))
    (hp : P.trace = 1) (hq : Q.trace = 1) :
    1 - A.trace.re = m * (1 - B.trace.re) := by
  rw [hc, trace_add, trace_smul, trace_smul, trace_sub, trace_smul, trace_smul, hp, hq]
  simp [Complex.real_smul]
  ring

private lemma permute {ι : Type} [Fintype ι] (Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hQ : Q ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (e : Equiv.Perm ι) : (fun i => Q (e i)) ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} :=
  ⟨fun i => hQ.1 (e i), fun i k h => hQ.2.1 (e i) (e k) (e.injective.ne h),
    (Equiv.sum_comp e Q).trans hQ.2.2⟩

/-- Cycle the three labels other than j, in both directions. -/
private lemma rotations {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (j : ι) (Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hQ : Q ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (hz : Q j = 0) :
    ∃ R S : ι → Matrix (Fin 3) (Fin 3) ℂ, R ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ S ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ R j = 0 ∧ S j = 0 ∧
      ∀ i, i ≠ j → Q i + R i + S i = 1 := by
  classical
  have hcard : (univ.erase j).card = 3 := by simp [hn]
  obtain ⟨a, b, d, hab, had, hbd, he⟩ := card_eq_three.mp hcard
  have hj : j ∉ ({a, b, d} : Finset ι) := he ▸ notMem_erase _ _
  simp only [mem_insert, mem_singleton, not_or] at hj
  let r := (Equiv.swap a b).trans (Equiv.swap a d)
  let t := (Equiv.swap a d).trans (Equiv.swap a b)
  refine ⟨_, _, permute Q hQ r, permute Q hQ t, ?_, ?_, ?_⟩
  · simp [r, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.1,
      Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.2, hz]
  · simp [t, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.1,
      Equiv.swap_apply_of_ne_of_ne hj.1 hj.2.2, hz]
  · have hsum := (sum_erase_add univ Q (mem_univ j)).trans hQ.2.2
    rw [he, sum_insert (by simp [hab, had]), sum_pair hbd, hz, add_zero] at hsum
    intro i hi
    have hmem : i ∈ ({a, b, d} : Finset ι) := he ▸ mem_erase.mpr ⟨hi, mem_univ _⟩
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;>
      simp only [r, t, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.symm hbd,
        Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm] <;>
      rw [← hsum] <;> abel

/-- If a reflected basis has a negative coefficient, cycle its labels to
pay for it from the scalar part of the depolarizing map. -/
private lemma transfer {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4) (j : ι)
    (A B P Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hp : P ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (hq : Q ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (hpj : P j = 0) (hqj : Q j = 0)
    (hpt : ∀ i, i ≠ j → (P i).trace = 1) (hqt : ∀ i, i ≠ j → (Q i).trace = 1)
    (m g : ℝ) (hm : 0 < m) (hm' : m ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 9 / 125)
    (hc : ∀ i, A i = m • B i + (1 - m) • ((1 + g) • P i - g • Q i))
    (hb : (fun i => (((41 : ℝ) / 50) : ℂ) • B i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((B i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) : (fun i => (((41 : ℝ) / 50) : ℂ) • A i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  obtain ⟨R, S, hr, hs, hrj, hsj, hsum⟩ := rotations hn j Q hq hqj
  let d := (1 - ((41 : ℝ) / 50)) / 3
  have ⟨h₁, h₂⟩ := (show 0 < ((41 : ℝ) / 50) ∧ ((41 : ℝ) / 50) ≤ 41 / 50 by norm_num)
  have hd : 0 ≤ d := by unfold d; linarith
  have hq' : 0 ≤ d - ((41 : ℝ) / 50) * g := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left hg' h₁.le]
  let Z := fun i => (((41 : ℝ) / 50) * (1 + g)) • P i + (d - ((41 : ℝ) / 50) * g) • Q i + d • R i + d • S i
  have hZ : Z ∈ convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
    refine mem_convexHull_of_exists_fintype
      (![((41 : ℝ) / 50) * (1 + g), d - ((41 : ℝ) / 50) * g, d, d] : Fin 4 → ℝ)
      (![P, Q, R, S] : Fin 4 → ι → Matrix (Fin 3) (Fin 3) ℂ) ?_ ?_ ?_ ?_
    · intro k
      fin_cases k
      · exact mul_nonneg h₁.le (by change 0 ≤ 1 + g; linarith)
      · exact hq'
      · exact hd
      · exact hd
    · simp [Fin.sum_univ_succ, d]
      ring
    · intro k
      fin_cases k
      · exact hp
      · exact hq
      · exact hr
      · exact hs
    · funext i
      simp [Fin.sum_univ_succ, Z, add_assoc]
  let D : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun A => (((41 : ℝ) / 50) : ℂ) • A +
        ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • ((A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      map_add' := by
        intro A B
        simp only [trace_add, add_div, add_smul, smul_add]
        abel
      map_smul' := by
        intro r A
        simp only [RingHom.id_apply, real_action, trace_smul, smul_eq_mul]
        rw [mul_div_assoc, mul_smul, smul_add, smul_comm (((41 : ℝ) / 50) : ℂ),
          smul_comm ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) (r : ℂ)] }
  change (fun i => D (A i)) ∈ convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
  have he : (fun i => D (A i)) = m • (fun i => D (B i)) + (1 - m) • Z := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hc, map_add, map_sub, map_smul]
    by_cases hi : i = j
    · simp [hi, Z, hpj, hqj, hrj, hsj]
    have hp' : D (P i) = ((41 : ℝ) / 50) • P i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hpt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    have hq'' : D (Q i) = ((41 : ℝ) / 50) • Q i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hqt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    rw [hp', hq'', ← hsum i hi]
    unfold Z
    module
  rw [he]
  exact (convex_convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) hb hZ hm.le (sub_nonneg.mpr hm') (by ring)

/-- Move the small effect j to trace 6519/10000. Away from j the old trace
deficits equal m times the new deficits, with m uniformly less than 1. -/
private lemma improve {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hx : ∀ i, A i = vecMulVec (star (x i)) (x i))
    (hg : ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j)
    (ht : ∑ i, A i = 1) (j : ι) (hj : 349 / 1000 < s j ^ 2)
    (hj' : s j ^ 2 < 1) (hs : 0 ≤ s j) :
    ∃ (B : ι → Matrix (Fin 3) (Fin 3) ℂ) (m : ℝ),
      (∀ i, ∃ v : Fin 3 → ℂ, B i = vecMulVec (star v) v) ∧ ∑ i, B i = 1 ∧
      0 < m ∧ m ≤ 999 / 1000 ∧ 1 - (B j).trace.re = 3481 / 10000 ∧
      (∀ i, i ≠ j → 1 - (A i).trace.re = m * (1 - (B i).trace.re)) ∧
      ((fun i => (((41 : ℝ) / 50) : ℂ) • B i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((B i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) → (fun i => (((41 : ℝ) / 50) : ℂ) • A i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) := by
  let a := s j
  let m := (1 - a ^ 2) * 10000 / 6519
  let g := 41 * (1 - a) / (2 * (100 * a + 59))
  have ha : 59 / 100 < a := by unfold a; nlinarith
  have ha' : a < 1 := by unfold a; nlinarith
  have hm : 0 < m := by unfold m a; linarith
  have hm' : m ≤ 999 / 1000 := by unfold m a; linarith
  have hden : 0 < 2 * (100 * a + 59) := by linarith
  have hg₁ : 0 ≤ g := div_nonneg (by linarith) hden.le
  have hg₂ : g ≤ 9 / 125 := (div_le_iff₀ hden).mpr (by linarith)
  have hg₃ : (2 * (100 * a + 59)) * g = 41 * (1 - a) := mul_div_cancel₀ _ hden.ne'
  let v := fun i => ((s i : ℂ) / ((1 - a ^ 2 : ℝ) : ℂ)) • x j
  let y := fun (z : ℝ) i => x i + ((a + z : ℝ) : ℂ) • v i
  let F := fun (z : ℝ) i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else
    vecMulVec (star (y z i)) (y z i)
  have hp : F (-1) ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ F (-1) j = 0 ∧ ∀ i, i ≠ j → (F (-1) i).trace = 1 :=
    basis_at hn x s hg j (sub_pos.mpr hj') (-1) (by norm_num)
  have hq : F 1 ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ F 1 j = 0 ∧ ∀ i, i ≠ j → (F 1 i).trace = 1 :=
    basis_at hn x s hg j (sub_pos.mpr hj') 1 (by norm_num)
  let k := Real.sqrt (1 / m)
  have hk : m * k ^ 2 = 1 := by
    rw [show k ^ 2 = 1 / m from Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hm.ne'
  let u := fun i => if i = j then (k : ℂ) • x j else y (-(59 / 100)) i
  let B := fun i => vecMulVec (star (u i)) (u i)
  have hc (i : ι) :
      A i = m • B i + (1 - m) • ((1 + g) • F (-1) i - g • F 1 i) := by
    rw [hx]
    by_cases hi : i = j
    · simp only [hi, B, u, if_true, hp.2.1, hq.2.1, smul_zero, sub_zero, add_zero]
      rw [scale_effect, smul_smul, hk, one_smul]
    · simp only [B, u, F, if_neg hi, y, ← sub_eq_add_neg]
      exact interpolate (x i) (v i) a m g rfl hg₃
  refine ⟨B, m, fun i => ⟨u i, rfl⟩, chord_sum A B _ _ ht hp.1 hq.1 m g hm hc,
    hm, hm', ?_, fun i hi => chord_trace _ _ _ _ _ _ (hc i) (hp.2.2 i hi) (hq.2.2 i hi),
    transfer hn j A B _ _ hp.1 hq.1 hp.2.1 hq.2.1 hp.2.2 hq.2.2 m g hm
      (by linarith) hg₁ hg₂ hc⟩
  have htj : (A j).trace = ((1 - a ^ 2 : ℝ) : ℂ) := by
    rw [hx, trace_vecMulVec, dotProduct_comm, hg, if_pos rfl]
    unfold a
    push_cast
    ring
  rw [hc, hp.2.1, hq.2.1, smul_zero, smul_zero, sub_zero, smul_zero, add_zero,
    trace_smul] at htj
  have e := congrArg Complex.re htj
  rw [Complex.ofReal_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at e
  apply (mul_left_cancel₀ hm.ne' : ∀ {b z : ℝ}, m * b = m * z → b = z)
  rw [mul_sub, e]
  unfold m
  ring

/-- A dependence of the frame vectors cannot be supported on one or two
labels. Otherwise their outer products are linearly dependent over ℝ. -/
private lemma support {ι : Type} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hx : ∀ i, A i = vecMulVec (star (x i)) (x i))
    (hs : ∑ i, s i ^ 2 = 1) (hz : ∀ a, ∑ i, (s i : ℂ) * x i a = 0)
    (hi : LinearIndependent ℝ A) :
    3 ≤ (univ.filter fun i => s i ≠ 0).card := by
  classical
  let T := univ.filter fun i => s i ≠ 0
  have ht : T.Nonempty := by
    by_contra h
    have hzero (i : ι) : s i = 0 := by
      by_contra hnz
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hnz⟩⟩
    simp [hzero] at hs
  obtain ⟨u, hu⟩ := ht
  have hsu : s u ≠ 0 := (mem_filter.mp hu).2
  change 3 ≤ T.card
  by_contra! hc
  obtain ⟨v, huv, hsub⟩ : ∃ v, u ≠ v ∧ T ⊆ ({u, v} : Finset ι) := by
    have he := card_erase_of_mem hu
    by_cases ho : (T.erase u).card = 1
    · obtain ⟨v, hv⟩ := card_eq_one.mp ho
      have hv' : v ∈ T.erase u := hv.symm ▸ mem_singleton_self _
      exact ⟨v, (mem_erase.mp hv').1.symm, (by rw [← hv, insert_erase hu])⟩
    · have hzero : T.erase u = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨v, _, hv⟩ := exists_mem_ne (s := univ) (by simp [hn]) u
      refine ⟨v, hv.symm, fun i hi => ?_⟩
      by_cases h : i = u
      · exact mem_insert.mpr (Or.inl h)
      have hh := mem_erase.mpr ⟨h, hi⟩
      simp [hzero] at hh
  have hvec : (s u : ℂ) • x u = -((s v : ℂ) • x v) := by
    funext a
    have hsum : ∑ i ∈ ({u, v} : Finset ι), (s i : ℂ) * x i a = 0 := by
      refine (sum_subset (subset_univ _) ?_).trans (hz a)
      intro i _ hnmem
      have he : s i = 0 := by
        by_contra hne
        exact hnmem (hsub (mem_filter.mpr ⟨mem_univ _, hne⟩))
      simp [he]
    rw [sum_pair huv] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hmat : s u ^ 2 • A u = s v ^ 2 • A v := by
    rw [hx, hx, ← scale_effect, ← scale_effect, hvec, star_neg]
    ext i k
    simp [vecMulVec_apply]
  let d := fun i => (if i = u then s u ^ 2 else 0) - (if i = v then s v ^ 2 else 0)
  have hd : ∑ i, d i • A i = 0 := by
    simp [d, sub_smul, sum_sub_distrib, ite_smul, hmat]
  have hz' := Fintype.linearIndependent_iff.mp hi d hd u
  simp [d, huv, hsu] at hz'

private lemma deficit {ι : Type} [DecidableEq ι]
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hx : ∀ i, A i = vecMulVec (star (x i)) (x i))
    (hg : ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j)
    (i : ι) : 1 - (A i).trace.re = s i ^ 2 := by
  have he : (A i).trace = ((1 - s i ^ 2 : ℝ) : ℂ) := by
    rw [hx, trace_vecMulVec, dotProduct_comm, hg, if_pos rfl]
    push_cast
    ring
  rw [he, Complex.ofReal_re]
  ring

/-- Follow the same three or more indices at each step. The lower bound
increases geometrically until it would contradict the unit total deficit. -/
private lemma iterate {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (T : Finset ι) (hT : 3 ≤ T.card) (n : ℕ)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (ht : ∑ i, A i = 1)
    (hl : ∀ i ∈ T, (3481 / 10000 : ℝ) * (999 / 1000) ^ n ≤ 1 - (A i).trace.re) :
    (fun i => (((41 : ℝ) / 50) : ℂ) • A i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  classical
  induction n generalizing A with
  | zero =>
    obtain ⟨x, s, hx, _, hs, hz⟩ := real_relation hn A hv
    have hg := completed_gram hn x s (by simpa only [hx] using ht) hs hz
    have hlo : ∑ _i ∈ T, (3481 / 10000 : ℝ) ≤ ∑ i, s i ^ 2 := by
      refine (sum_le_sum (s := T) (g := fun i => s i ^ 2) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _))
      intro i hi
      simpa only [pow_zero, mul_one, deficit A x s hx hg i] using hl i hi
    rw [hs, sum_const, nsmul_eq_mul] at hlo
    have hcard : (3 : ℝ) ≤ T.card := by exact_mod_cast hT
    linarith
  | succ n ih =>
    by_cases hb : ∀ i, 651 / 1000 ≤ (A i).trace.re
    · exact balanced_four hn A hv ht hb
    push Not at hb
    obtain ⟨j, hj⟩ := hb
    obtain ⟨x, s, hx, hpos, hs, hz⟩ := real_relation hn A hv
    have hg := completed_gram hn x s (by simpa only [hx] using ht) hs hz
    have hd := deficit A x s hx hg
    obtain ⟨k, hk, hkj⟩ := exists_mem_ne (s := T) (by omega) j
    have hk' : 0 < s k ^ 2 := by
      rw [← hd]
      exact lt_of_lt_of_le (by positivity) (hl k hk)
    have hkj' : s k ^ 2 + s j ^ 2 ≤ 1 := by
      rw [← hs, ← sum_pair (f := fun i => s i ^ 2) hkj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
    obtain ⟨B, m, hB, htB, hm, hm', hBj, hBi, he⟩ :=
      improve hn A x s hx hg ht j (by linarith [hd j]) (by linarith) (hpos j)
    refine he (ih B hB htB ?_)
    intro i hi
    by_cases hij : i = j
    · rw [hij, hBj]
      exact mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))
    · apply le_of_mul_le_mul_left _ hm
      rw [← hBi i hij]
      refine le_trans ?_ (hl i hi)
      rw [pow_succ, ← mul_assoc (3481 / 10000 : ℝ), mul_comm m]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)

private lemma four {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) : (fun i => (((41 : ℝ) / 50) : ℂ) • A i +
    ((1 - ((41 : ℝ) / 50) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  classical
  obtain ⟨x, s, hx, _, hs, hz⟩ := real_relation hn A hv
  have hg := completed_gram hn x s (by simpa only [hx] using ht) hs hz
  let T := univ.filter fun i => s i ≠ 0
  have hT : 3 ≤ T.card := support hn A x s hx hs hz hi
  obtain ⟨k, hk, hm⟩ := exists_min_image T (fun i => s i ^ 2)
    (card_pos.mp (by omega))
  have hp : 0 < s k ^ 2 := sq_pos_of_ne_zero (mem_filter.mp hk).2
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hp (show (999 / 1000 : ℝ) < 1 by norm_num)
  refine iterate hn T hT n A hv ht ?_
  intro i h
  rw [deficit A x s hx hg]
  exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
    (hn'.le.trans (hm i h))

private lemma scale_outer (t : ℝ) (ht : 0 ≤ t) (v : Fin 3 → ℂ) :
    ∃ w : Fin 3 → ℂ, t • vecMulVec (star v) v = vecMulVec (star w) w := by
  refine ⟨fun i => (Real.sqrt t : ℂ) * v i, ?_⟩
  have hs : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← hs]
  ring

private lemma omit_zero {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hj : A j = 0) :
    ∑ i : {i // i ≠ j}, A i = ∑ i, A i := by
  rw [← Finset.sum_subtype (univ.erase j) (p := fun i => i ≠ j) (by simp) A]
  simp [hj]

private lemma proj (A : Matrix (Fin 3) (Fin 3) ℂ) (hv : ∃ v : Fin 3 → ℂ, A = vecMulVec (star v) v) :
    let t := A.trace.re
    let J := t⁻¹ • A
    0 ≤ t ∧ (t : ℂ) = A.trace ∧ Jᴴ = J ∧ J * J = J ∧ t • J = A := by
  intro t J
  obtain ⟨v, he⟩ := hv
  have hp : A.PosSemidef := he.symm ▸ posSemidef_vecMulVec_star_self v
  have htr := Complex.nonneg_iff.mp hp.trace_nonneg
  have ht : (t : ℂ) = A.trace := Complex.ext rfl (by simpa using htr.2)
  have hs : A * A = t • A := by
    rw [real_action, ht, he, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    ext i k
    simp [vecMulVec_apply, Matrix.smul_apply]
    ring
  refine ⟨htr.1, ht, ?_, ?_, ?_⟩
  · simp [J, hp.isHermitian.eq]
  · unfold J
    by_cases hz : t = 0
    · simp [hz]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hs, inv_smul_smul₀ hz]
  · by_cases hz : t = 0
    · have hA : A = 0 := hp.trace_eq_zero_iff.mp (by rw [← ht, hz, Complex.ofReal_zero])
      simp [J, hA]
    · exact smul_inv_smul₀ hz A

private lemma real_trace (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (r • A).trace.re = r * A.trace.re := by
  simp [Complex.real_smul]

private lemma noisy_eq {ι : Type} (v : ℝ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) :
    (fun i => (v : ℂ) • A i + ((1 - v : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) =
    (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  funext i
  rw [real_action v, real_action ((1 - v) * _ / 3), smul_smul, Complex.ofReal_div,
    Complex.ofReal_mul, (proj (A i) (hv i)).2.1, Complex.ofReal_ofNat, mul_div_assoc]

private lemma four_real {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x))
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) :
    (fun i => (41 / 50 : ℝ) • A i + ((1 - (41 / 50 : ℝ)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  have h := four hn A hv ht hi
  rw [show (((41 : ℝ) : ℂ) / 50) = ((41 / 50 : ℝ) : ℂ) by norm_num,
    noisy_eq (41 / 50) A hv] at h
  exact h

private lemma visibility_cap : 0 < c ∧ c ≤ 119 / 150 := by
  let z := Real.cos (Real.pi / 9)
  have hpi := Real.pi_pos
  have hp : 0 < z := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : 4 * z ^ 3 - 3 * z = 1 / 2 := by
    unfold z
    rw [← Real.cos_three_mul, show 3 * (Real.pi / 9) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]
  change 0 < (1 + 4 * z) / 6 ∧ (1 + 4 * z) / 6 ≤ 119 / 150
  refine ⟨by linarith, ?_⟩
  by_contra! h
  have hlo : 47 / 50 < z := by linarith
  have hp' : 0 < 4 * z ^ 2 - 3 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hlo) hp', mul_self_le_mul_self
    (show (0 : ℝ) ≤ 47 / 50 by norm_num) hlo.le]

private lemma group_pvm {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (g : ι → β) (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1) :
    let Q := fun b => ∑ i, if g i = b then P i else 0
    (∀ b, (Q b)ᴴ = Q b ∧ Q b * Q b = Q b) ∧
      (∀ a b, a ≠ b → Q a * Q b = 0) ∧ ∑ b, Q b = 1 := by
  classical
  intro Q
  have mul (i : ι) (b : β) : P i * Q b = if g i = b then P i else 0 := by
    unfold Q
    rw [Finset.mul_sum, sum_eq_single i]
    · split
      · exact (hp.1 i).2
      · exact mul_zero _
    · intro j _ hji
      split
      · exact hp.2.1 i j hji.symm
      · exact mul_zero _
    · simp
  refine ⟨fun b => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Q
    rw [conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact (hp.1 i).1
    · exact conjTranspose_zero
  · change (∑ i, if g i = b then P i else 0) * Q b = ∑ i, if g i = b then P i else 0
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split
    · rename_i he
      rw [mul, if_pos he]
    · exact zero_mul _
  · intro a b hab
    change (∑ i, if g i = a then P i else 0) * Q b = 0
    rw [Finset.sum_mul]
    refine sum_eq_zero fun i _ => ?_
    split
    · rename_i he
      rw [mul, he, if_neg hab]
    · exact zero_mul _
  · simpa only [Q, Finset.sum_filter] using
      (Finset.sum_fiberwise univ g P).trans hp.2.2

/-- Draw a label independently for each outcome. -/
private lemma product_marginal {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ι → ℝ) (hs : ∀ k, ∑ i, p k i = 1) (a : ι) (i : ι) :
    ∑ f : ι → ι, (if f a = i then ∏ k, p k (f k) else 0) = p a i := by
  let q := fun k j => p k j * (if k = a then (if j = i then 1 else 0) else 1)
  have he (k) : ∑ j, q k j = if k = a then p a i else 1 := by
    by_cases h : k = a
    · simp [q, h]
    · simp [q, h, hs]
  calc
    _ = ∑ f : ι → ι, ∏ k, q k (f k) := by
      refine sum_congr rfl fun f _ => ?_
      simp only [q, prod_mul_distrib]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp [he]

private lemma random_labels {ι : Type} [Fintype ι] (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hP : P ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (p : ι → ι → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hs : ∀ k, ∑ i, p k i = 1) :
    (fun i => ∑ k, p k i • P k) ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let w := fun f : ι → ι => ∏ k, p k (f k)
  refine mem_convexHull_of_exists_fintype w
    (fun f i => ∑ k, if f k = i then P k else 0)
    (fun f => prod_nonneg fun k _ => hp k _) ?_ (fun f => group_pvm f P hP) ?_
  · unfold w
    rw [← Fintype.prod_sum]
    simp [hs]
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← product_marginal p hs k i, Finset.sum_smul]
    refine sum_congr rfl fun f _ => ?_
    split <;> simp [w]

private lemma projection_trace (P : Matrix (Fin 3) (Fin 3) ℂ) (hp : P * P = P) (hn : P ≠ 0) :
    1 ≤ P.trace.re := by
  have he : IsIdempotentElem P.toLin' := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = Matrix.toLinAlgEquiv' P
    rw [← map_mul, hp]
  have hz : P.toLin' ≠ 0 := by
    intro heq
    apply hn
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_zero]
    exact heq
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ he).trace
  rw [← Matrix.trace_toLin'_eq, ht, Complex.natCast_re]
  have hn' : Module.finrank ℂ (LinearMap.range P.toLin') ≠ 0 := by
    intro h
    apply hz
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he
    rw [ht, h, Nat.cast_zero]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'

/-- Distribute the two remaining directions according to their multiplicities.
This also works for projectors of rank two or three. -/
private lemma complement_sharp {ι : Type} [Fintype ι] (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hP : P ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => (1 / 2 : ℝ) • ((P i).trace.re • (1 : Matrix (Fin 3) (Fin 3) ℂ) - P i)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let t := fun i => (P i).trace.re
  have ht : ∑ i, t i = 3 := by
    unfold t
    rw [← Complex.re_sum, ← Matrix.trace_sum, hP.2.2]
    norm_num
  let q := fun k i => (t i - (if k = i then 1 else 0)) / 2
  let p := fun k i => if P k = 0 then (if k = i then 1 else 0) else q k i
  have hp (k i) : 0 ≤ p k i := by
    by_cases hz : P k = 0
    · simp only [p, if_pos hz]
      split <;> norm_num
    rw [show p k i = q k i from if_neg hz]
    unfold q
    split
    · rename_i he
      subst i
      linarith [show 1 ≤ t k from projection_trace _ (hP.1 k).2 hz]
    · by_cases hi : P i = 0
      · simp [t, hi]
      · linarith [show 1 ≤ t i from projection_trace _ (hP.1 i).2 hi]
  have hs (k) : ∑ i, p k i = 1 := by
    by_cases hz : P k = 0
    · simp [p, hz]
    · simp only [p, if_neg hz, q, ← Finset.sum_div, sum_sub_distrib, ht]
      norm_num
  convert random_labels P hP p hp hs using 1
  funext i
  have he (k) : p k i • P k = q k i • P k := by
    by_cases hz : P k = 0
    · simp [hz]
    · simp [p, hz]
  simp only [he, q, div_eq_inv_mul, mul_smul, sub_smul, ite_smul, one_smul, zero_smul,
    ← Finset.smul_sum, sum_sub_distrib, hP.2.2, sum_ite_eq', mem_univ, if_true]
  module

private lemma complement_mix {ι : Type} [Fintype ι] (Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (u : ℝ)
    (hQ : (fun i => u • Q i + ((1 - u) * (Q i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => (-u / 2) • Q i + ((1 - (-u / 2)) * (Q i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let T := fun (P : ι → Matrix (Fin 3) (Fin 3) ℂ) i => (1 / 2 : ℝ) • ((P i).trace.re • (1 : Matrix (Fin 3) (Fin 3) ℂ) - P i)
  obtain ⟨κ, _, w, P, hw, hw', hp, h⟩ := mem_convexHull_iff_exists_fintype.mp hQ
  have hm := (convex_convexHull ℝ S).sum_mem (t := univ) (w := w) (z := fun k => T (P k))
    (fun k _ => hw k) hw' (fun k _ => complement_sharp _ (hp k))
  have he : ∑ k, w k • T (P k) = T (∑ k, w k • P k) := by
    funext i
    simp only [T, Finset.sum_apply, Pi.smul_apply, Matrix.trace_sum, Complex.re_sum, real_trace,
      Finset.sum_smul, Finset.smul_sum, smul_sub, mul_smul, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun k _ => smul_comm _ _ _
    · exact sum_congr rfl fun k _ => smul_comm _ _ _
  rw [he, h] at hm
  convert hm using 1
  funext i
  simp only [T, Matrix.trace_add, Complex.add_re, real_trace, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re]
  norm_num
  module

private lemma isotropic {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) :
    (fun i => (0 : ℝ) • A i + ((1 - (0 : ℝ)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let t := fun i => (A i).trace.re / 3
  have hu (i) : 0 ≤ t i := div_nonneg (proj _ (hv i)).1 (by norm_num)
  have hs : ∑ i, t i = 1 := by
    unfold t
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ht]
    norm_num
  refine mem_convexHull_of_exists_fintype t
    (fun j i => if j = i then (1 : Matrix (Fin 3) (Fin 3) ℂ) else 0) hu hs ?_ ?_
  · intro j
    refine ⟨fun i => ?_, fun i k hik => ?_, ?_⟩
    · by_cases h : j = i <;> simp [h]
    · by_cases h : j = i
      · simp [h, hik]
      · simp [h]
    · simp
  · funext i
    simp [Finset.sum_apply, smul_ite, t]

private lemma pay {ι : Type} [Fintype ι] (P Q : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, Q i = vecMulVec (star x) x)) (ht : ∑ i, Q i = 1)
    (he : ∀ i, (Q i).trace.re = (P i).trace.re)
    (u v g : ℝ) (hu : 0 < u) (hv' : 0 < v) (hg : 0 ≤ g)
    (hbudget : v * (1 + 3 * g) ≤ u)
    (hp : (fun i => u • P i + ((1 - u) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (hq : (fun i => u • Q i + ((1 - u) * (Q i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    let Z := fun i => (1 + g) • P i - g • Q i
    (fun i => v • Z i + ((1 - v) * (Z i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  intro Z
  let r := v * (1 + g) / u
  let s := 2 * v * g / u
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hr' : r * u = v * (1 + g) := div_mul_cancel₀ _ hu.ne'
  have hsu : s * u = 2 * v * g := div_mul_cancel₀ _ hu.ne'
  have hs' : 0 ≤ 1 - r - s := by
    apply le_of_mul_le_mul_right _ hu
    linarith
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let D := fun (w : ℝ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) i => w • A i + ((1 - w) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let W : Fin 3 → ℝ := ![r, s, 1 - r - s]
  let F : Fin 3 → ι → Matrix (Fin 3) (Fin 3) ℂ := ![D u P, D (-u / 2) Q, D 0 Q]
  have hw : ∑ i, W i = 1 := by simp [W, Fin.sum_univ_succ]
  have hw' : ∀ i ∈ univ, 0 ≤ W i := by
    intro i _
    fin_cases i
    · exact hr
    · exact hs
    · exact hs'
  have hf : ∀ i ∈ univ, F i ∈ convexHull ℝ S := by
    intro i _
    fin_cases i
    · exact hp
    · exact complement_mix Q u hq
    · exact isotropic Q hv ht
  have hm := (convex_convexHull ℝ S).sum_mem hw' hw hf
  change D v Z ∈ convexHull ℝ S
  convert hm using 1
  funext i
  have hz : (Z i).trace.re = (P i).trace.re := by
    unfold Z
    rw [trace_sub, Complex.sub_re, real_trace, real_trace, he]
    ring
  rw [Fin.sum_univ_three]
  change D v Z i = r • D u P i + s • D (-u / 2) Q i + (1 - r - s) • D 0 Q i
  simp only [D, hz, he]
  unfold Z
  linear_combination (norm := module) (-hr') • P i + ((P i).trace.re / 3 * hr') • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
    (hsu / 2) • Q i - ((P i).trace.re / 6 * hsu) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

private lemma conjugate_outer (A U : Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∃ x : Fin 3 → ℂ, A = vecMulVec (star x) x) (hu : Uᴴ = U) :
    ∃ x : Fin 3 → ℂ, U * A * U = vecMulVec (star x) x := by
  obtain ⟨x, rfl⟩ := hv
  exact ⟨x ᵥ* U, by rw [mul_vecMulVec, vecMulVec_mul, star_vecMul, hu]⟩

private lemma independent_congr {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hi : LinearIndependent ℝ A) (U V : Matrix (Fin 3) (Fin 3) ℂ) (h₁ : V * U = 1) (h₂ : U * V = 1) :
    LinearIndependent ℝ (fun i => U * A i * U) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have h := congrArg (fun B => V * B * V) hd
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, h₁, one_mul, zero_mul, mul_zero] at h
  simp only [Matrix.mul_assoc, h₂, mul_one] at h
  exact Fintype.linearIndependent_iff.mp hi _ h

private lemma independent_scale {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hi : LinearIndependent ℝ A) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    LinearIndependent ℝ (fun i => d i • A i) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  simp only [smul_smul] at hr
  have he := Fintype.linearIndependent_iff.mp hi (fun i => r i * d i) hr i
  exact (mul_eq_zero.mp he).resolve_right (hd i)

/-- The map is the identity off the axis J. It multiplies that axis by z. -/
private lemma axis (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    U 1 = 1 ∧ (∀ z, (U z)ᴴ = U z) ∧ (∀ z w, U z * U w = U (z * w)) ∧
    (∀ z, U z * J = z • J) ∧ (∀ z, J * U z = z • J) := by
  intro U
  refine ⟨by simp [U], fun z => by simp [U, hh], fun z w => ?_, fun z => ?_, fun z => ?_⟩
  · simp only [U, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      hj, mul_one, one_mul]
    module
  · simp [U, add_mul, sub_mul, hj]
  · simp [U, mul_add, mul_sub, hj]

private lemma axis_trace (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hv : ∃ x : Fin 3 → ℂ, A = vecMulVec (star x) x) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.trace.re ∧
      ∀ z, (U z * A * U z).trace.re = A.trace.re - t + z ^ 2 * t := by
  intro U
  obtain ⟨_, hu, hm, _, _⟩ := axis J hh hj
  have he (z) : (U z * A * U z).trace.re =
      A.trace.re - (J * A).trace.re + z ^ 2 * (J * A).trace.re := by
    rw [trace_mul_cycle, hm]
    change (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J + (z * z) • J) * A).trace.re = _
    rw [add_mul, sub_mul, one_mul, Matrix.smul_mul, trace_add, Complex.add_re,
      trace_sub, Complex.sub_re, real_trace, sq]
  have ht : 0 ≤ (J * A).trace.re := by
    have h := (proj _ (conjugate_outer A J hv hh)).1
    rwa [trace_mul_cycle, hj] at h
  refine ⟨_, ht, ?_, he⟩
  have h := (proj _ (conjugate_outer A (U 0) hv (hu 0))).1
  rw [he] at h
  linarith

private lemma extend_zero {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι)
    (D : ι → Matrix (Fin 3) (Fin 3) ℂ) (hd : D j = 0)
    (h : (fun i : {i // i ≠ j} => D i) ∈ convexHull ℝ
      {Q : {i // i ≠ j} → Matrix (Fin 3) (Fin 3) ℂ |
        (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
        (∀ i k, i ≠ k → Q i * Q k = 0) ∧ ∑ i, Q i = 1}) :
    D ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  obtain ⟨κ, _, w, P, hw, hs, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  let R := fun (k : κ) (i : ι) => if hi : i ≠ j then P k ⟨i, hi⟩ else 0
  refine mem_convexHull_of_exists_fintype w R hw hs (fun k => ?_) ?_
  · refine ⟨fun i => ?_, fun a b hab => ?_, ?_⟩
    · by_cases hi : i = j
      · simp [R, hi]
      · simpa only [R, dif_pos hi] using (hp k).1 ⟨i, hi⟩
    · by_cases ha : a = j
      · simp [R, ha]
      by_cases hb : b = j
      · simp [R, hb]
      simpa only [R, dif_pos ha, dif_pos hb] using
        (hp k).2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h))
    · rw [← omit_zero j (R k) (by simp [R])]
      convert (hp k).2.2 using 1
      exact sum_congr rfl (fun i _ => dif_pos i.property)
  · funext i
    by_cases hi : i = j
    · simp [R, hi, hd, Finset.sum_apply]
    · simpa only [Finset.sum_apply, Pi.smul_apply, R, dif_pos hi] using
        congrFun he (⟨i, hi⟩ : {i // i ≠ j})

private lemma whiten {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A)
    (j : ι) (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) (a : ℝ) (ha : 0 < a)
    (he : A j = (1 - a ^ 2) • J) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else U a⁻¹ * A i * U a⁻¹
    (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x) ∧ P j = 0 ∧ ∑ i, P i = 1 ∧
      LinearIndependent ℝ (fun i : {i // i ≠ j} => P i) ∧
      ∀ i, i ≠ j → A i = U a * P i * U a := by
  intro U P
  obtain ⟨h1, hu, hm, hl, hr⟩ := axis J hh hj
  have hU : U a * U a⁻¹ = 1 := by rw [hm, mul_inv_cancel₀ ha.ne', h1]
  have hV : U a⁻¹ * U a = 1 := by rw [hm, inv_mul_cancel₀ ha.ne', h1]
  have hp : P j = 0 := if_pos rfl
  refine ⟨fun i => ?_, hp, ?_, ?_, fun i hij => ?_⟩
  · by_cases hij : i = j
    · exact ⟨0, by simp [hij, hp]⟩
    · rw [show P i = _ from if_neg hij]
      exact conjugate_outer _ _ (hv i) (hu _)
  · have hsum : ∑ i ∈ univ.erase j, A i = U (a * a) := by
      rw [sum_erase_eq_sub (mem_univ j), ht, he]
      unfold U
      module
    have hzero := sum_erase_add univ P (mem_univ j)
    rw [hp, add_zero] at hzero
    rw [← hzero]
    calc
      _ = ∑ i ∈ univ.erase j, U a⁻¹ * A i * U a⁻¹ :=
        sum_congr rfl (fun i h => if_neg (mem_erase.mp h).1)
      _ = 1 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hsum,
          show U (a * a) = U a * U a from (hm a a).symm, ← Matrix.mul_assoc,
          hV, one_mul, hU]
  · have hind := (independent_congr A hi (U a⁻¹) (U a) hU hV).comp
      (fun i : {i // i ≠ j} => i.val) Subtype.val_injective
    have hp' : (fun i : {i // i ≠ j} => P i) =
        (fun i : {i // i ≠ j} => U a⁻¹ * A i * U a⁻¹) :=
      funext fun i => if_neg i.property
    rw [hp']
    exact hind
  · rw [show P i = _ from if_neg hij, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hU, one_mul, Matrix.mul_assoc, hV, mul_one]

private lemma raise_independent {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B P : ι → Matrix (Fin 3) (Fin 3) ℂ) (hi : LinearIndependent ℝ A) (j : ι)
    (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ha' : a < 1) (hb' : b < 1)
    (haj : A j = (1 - a ^ 2) • J) (hbj : B j = (1 - b ^ 2) • J)
    (haP : ∀ i, i ≠ j → A i = ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J + a • J) * P i * ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J + a • J))
    (hbP : ∀ i, i ≠ j → B i = ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J + b • J) * P i * ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J + b • J)) :
    LinearIndependent ℝ B := by
  let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
  obtain ⟨h1, _, hm, hl, hr⟩ := axis J hh hj
  let z := b / a
  have hz : 0 < z := by unfold z; positivity
  have hza : z * a = b := div_mul_cancel₀ _ ha.ne'
  have hU : U z * U z⁻¹ = 1 := by rw [hm, mul_inv_cancel₀ hz.ne', h1]
  have hV : U z⁻¹ * U z = 1 := by rw [hm, inv_mul_cancel₀ hz.ne', h1]
  let d := fun i => if i = j then (1 - b ^ 2) / ((1 - a ^ 2) * z ^ 2) else 1
  have hd (i) : d i ≠ 0 := by
    have h₁ : 0 < 1 - a ^ 2 := by nlinarith
    have h₂ : 0 < 1 - b ^ 2 := by nlinarith
    unfold d
    split <;> positivity
  have he : B = fun i => d i • (U z * A i * U z) := by
    funext i
    by_cases hij : i = j
    · have h₁ : 0 < 1 - a ^ 2 := by nlinarith
      rw [hij, hbj, haj, Matrix.mul_smul, hl, Matrix.smul_mul, Matrix.smul_mul, hr,
        smul_smul z, smul_smul, smul_smul, ← sq, show d j = _ from if_pos rfl,
        mul_assoc, div_mul_cancel₀ _ (by positivity)]
    · rw [show d i = _ from if_neg hij, one_smul, haP i hij, hbP i hij]
      change U b * P i * U b = U z * (U a * P i * U a) * U z
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, hza, Matrix.mul_assoc,
        Matrix.mul_assoc, hm, mul_comm a z, hza, ← Matrix.mul_assoc]
  rw [he]
  exact independent_scale _ (independent_congr A hi (U z) (U z⁻¹) hV hU) d hd

private lemma interpolate_axis (J P : Matrix (Fin 3) (Fin 3) ℂ) (a b m g : ℝ)
    (hm : m * (1 - b ^ 2) = 1 - a ^ 2)
    (hg : m * b + (1 - m) * (1 + 2 * g) = a) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    U a * P * U a = m • (U b * P * U b) +
      (1 - m) • ((1 + g) • P - g • (U (-1) * P * U (-1))) := by
  intro U
  let E := (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
  have hexpand (z : ℝ) :
      U z * P * U z = E * P * E + z • (E * P * J + J * P * E) + (z ^ 2) • (J * P * J) := by
    change (E + z • J) * P * (E + z • J) = _
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul]
    module
  have hP : P = E * P * E + (E * P * J + J * P * E) + J * P * J := by
    simpa [U] using hexpand 1
  rw [hexpand, hexpand, hexpand]
  linear_combination (norm := module) -hg • (E * P * J + J * P * E) +
    hm • (J * P * J) - ((1 - m) * (1 + g)) • hP

private lemma chord_data (a b : ℝ) (ha : b < a) (ha' : a < 1)
    (hb : b = 163 / 200) :
    ∃ m g : ℝ, 0 < m ∧ m ≤ 1 ∧ 0 ≤ g ∧ g ≤ 21 / 2000 ∧
      m * (1 - b ^ 2) = 1 - a ^ 2 ∧
      m * b + (1 - m) * (1 + 2 * g) = a := by
  have hp : 0 < 1 - a ^ 2 := by nlinarith
  have hd : 0 < 1 - b ^ 2 := by rw [hb]; norm_num
  have he : 0 < 2 * (a + b) := by linarith
  refine ⟨(1 - a ^ 2) / (1 - b ^ 2), (1 - a) * (1 - b) / (2 * (a + b)),
    div_pos hp hd, (div_le_one hd).mpr ?_, div_nonneg ?_ he.le, (div_le_iff₀ he).mpr ?_,
    div_mul_cancel₀ _ hd.ne', ?_⟩
  · nlinarith
  · exact mul_nonneg (by linarith) (by linarith)
  · rw [hb] at ha ⊢
    linarith
  · have h : 0 < a + b := by linarith
    field_simp
    ring

private lemma reflected {ι : Type} [Fintype ι] (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x)) (ht : ∑ i, P i = 1)
    (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    let Q := fun i => U (-1) * P i * U (-1)
    (∀ i, ∃ x : Fin 3 → ℂ, Q i = vecMulVec (star x) x) ∧ ∑ i, Q i = 1 ∧ ∀ i, (Q i).trace.re = (P i).trace.re := by
  intro U Q
  obtain ⟨h1, hu, hm, _, _⟩ := axis J hh hj
  have he : U (-1) * U (-1) = 1 := by rw [hm, neg_mul_neg, one_mul, h1]
  refine ⟨fun i => conjugate_outer _ _ (hv i) (hu _), ?_, fun i => ?_⟩
  · unfold Q
    rw [← Finset.sum_mul, ← Finset.mul_sum, ht, mul_one, he]
  · unfold Q
    rw [trace_mul_cycle, he, one_mul]

private lemma update_frame {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x)) (ht : ∑ i, P i = 1) (j : ι) (hp : P j = 0)
    (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J)
    (hvJ : ∃ x : Fin 3 → ℂ, J = vecMulVec (star x) x)
    (b : ℝ) (hb : b ^ 2 ≤ 1) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    let B := fun i => U b * P i * U b + (if i = j then (1 - b ^ 2) • J else 0)
    (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 ∧ B j = (1 - b ^ 2) • J ∧
      ∀ i, i ≠ j → B i = U b * P i * U b := by
  intro U B
  obtain ⟨_, hu, hm, _, _⟩ := axis J hh hj
  have hbj : B j = (1 - b ^ 2) • J := by simp [B, hp]
  have hBi (i) (h : i ≠ j) : B i = U b * P i * U b := by simp [B, h]
  refine ⟨fun i => ?_, ?_, hbj, hBi⟩
  · by_cases hi : i = j
    · obtain ⟨x, hx⟩ := hvJ
      rw [hi, hbj, hx]
      exact scale_outer _ (sub_nonneg.mpr hb) _
    · rw [hBi i hi]
      exact conjugate_outer _ _ (hv i) (hu _)
  · unfold B
    rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ht, mul_one, hm,
      sum_ite_eq', if_pos (mem_univ _)]
    module

private lemma smaller {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 5) (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x)) (ht : ∑ i, P i = 1)
    (j : ι) (hp : P j = 0) (hi : LinearIndependent ℝ (fun i : {i // i ≠ j} => P i)) :
    (fun i => (41 / 50 : ℝ) • P i + ((1 - (41 / 50 : ℝ)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  have hc : Fintype.card {i // i ≠ j} = 4 := by
    simp [hn]
  refine extend_zero j _ (by simp [hp]) ?_
  exact four_real hc (fun i => P i) (fun i => hv _) ((omit_zero j P hp).trans ht) hi

/-- If the selected trace is less than 1/3, move it to 13431/40000.
The coefficient of the new frame is uniformly less than one. -/
private lemma lift_small {ι : Type} [Fintype ι] (hn : Fintype.card ι = 5)
    (v : ℝ) (hv' : 0 < v) (hv'' : v ≤ 119 / 150 + 3 / 2000)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x))
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A)
    (j : ι) (hsmall : (A j).trace.re < 1 / 3) :
    ∃ (B Z : ι → Matrix (Fin 3) (Fin 3) ℂ) (m : ℝ),
      (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 ∧ LinearIndependent ℝ B ∧
      0 < m ∧ m ≤ 199 / 200 ∧ (∀ i, A i = m • B i + (1 - m) • Z i) ∧
      (fun i => v • Z i + ((1 - v) * (Z i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let t := (A j).trace.re
  let J := t⁻¹ • A j
  obtain ⟨ht₀, _, hh, hj, he⟩ := proj _ (hv j)
  change t • J = A j at he
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht₀ ?_
    intro hz
    apply hi.ne_zero j
    rw [← he, ← hz, zero_smul]
  have hvJ : ∃ x : Fin 3 → ℂ, J = vecMulVec (star x) x := by
    obtain ⟨x, hx⟩ := hv j
    unfold J
    rw [hx]
    exact scale_outer _ (by positivity) _
  let a := Real.sqrt (1 - t)
  let b := (163 : ℝ) / 200
  have ha₂ : a ^ 2 = 1 - t := Real.sq_sqrt (by unfold t; linarith)
  have ha : 0 < a := Real.sqrt_pos.mpr (by unfold t; linarith)
  have ha' : a < 1 := by nlinarith
  have hb : 0 < b := by unfold b; norm_num
  have hb' : b < 1 := by unfold b; norm_num
  have hab : b < a := by
    change t < 1 / 3 at hsmall
    unfold b
    nlinarith
  have haj : A j = (1 - a ^ 2) • J := by rw [ha₂, sub_sub_cancel, he]
  let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
  let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else U a⁻¹ * A i * U a⁻¹
  let Q := fun i => U (-1) * P i * U (-1)
  let B := fun i => U b * P i * U b + (if i = j then (1 - b ^ 2) • J else 0)
  obtain ⟨hpv, hpj, hpt, hpi, hap⟩ := whiten A hv ht hi j J hh hj a ha haj
  have hps := smaller hn P hpv hpt j hpj hpi
  obtain ⟨hqv, hqt, hqp⟩ := reflected P hpv hpt J hh hj
  have hqs : (fun i => (41 / 50 : ℝ) • Q i + ((1 - (41 / 50 : ℝ)) * (Q i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
    have hu : U (-1) * U (-1) = 1 := by
      obtain ⟨h1, _, hm, _, _⟩ := axis J hh hj
      rw [hm, neg_mul_neg, one_mul, h1]
    refine smaller hn Q hqv hqt j ?_ ?_
    · have hp0 : P j = 0 := hpj
      simp [Q, hp0]
    · exact independent_congr (fun i : {i // i ≠ j} => P i) hpi _ _ hu hu
  obtain ⟨hbv, hbt, hbj, hbp⟩ :=
    update_frame P hpv hpt j hpj J hh hj hvJ b (by unfold b; norm_num)
  have hbi := raise_independent A B P hi j J hh hj a b ha hb ha' hb' haj hbj hap hbp
  obtain ⟨m, g, hm, _, hg, hg', hma, hga⟩ := chord_data a b hab ha' rfl
  let Z := fun i => (1 + g) • P i - g • Q i
  have hbudget : v * (1 + 3 * g) ≤ 41 / 50 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') hv'.le]
  refine ⟨B, Z, m, hbv, hbt, hbi, hm, ?_, fun i => ?_,
    pay P Q hqv hqt hqp (41 / 50) v g (by norm_num) hv' hg hbudget hps hqs⟩
  · unfold b at hma
    change t < 1 / 3 at hsmall
    linarith
  · by_cases hij : i = j
    · have hp0 : P j = 0 := hpj
      have hb0 : B j = (1 - b ^ 2) • J := hbj
      simp only [hij, haj, hb0, Z, Q, hp0, mul_zero, zero_mul, smul_zero, sub_zero,
        add_zero, smul_smul, hma]
    · have hei : B i = U b * P i * U b := hbp i hij
      rw [hei, hap i hij]
      exact interpolate_axis J (P i) a b m g hma hga

open scoped MatrixOrder in
private lemma boundary {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : ∀ i, (A i).PosSemidef) (hn : ∀ i, A i ≠ 0)
    (z : ι → ℝ) (hz : ∑ i, z i • A i = 0) (hne : ∃ i, z i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ 1 + t * z i) ∧ ∃ i, 1 + t * z i = 0 := by
  obtain ⟨k, hk⟩ := hne
  have hneg : ∃ i, z i < 0 := by
    by_contra! hall
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ univ) => ((hp i).smul (hall i)).nonneg)).mp hz k (mem_univ _)
    exact (smul_ne_zero hk (hn k)) hzero
  obtain ⟨j, hj⟩ := hneg
  obtain ⟨i, _, hmin⟩ := exists_min_image univ z ⟨j, mem_univ _⟩
  have hi := lt_of_le_of_lt (hmin j (mem_univ _)) hj
  have ht : 0 < -1 / z i := div_pos_of_neg_of_neg (by norm_num) hi
  have he : 1 + -1 / z i * z i = 0 := by
    rw [div_mul_cancel₀ _ hi.ne]
    norm_num
  refine ⟨_, ht, fun a => ?_, i, he⟩
  exact he.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (hmin a (mem_univ _)) ht.le) _)

private lemma small_frame {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ 3)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (hs : ∑ i, A i = 1) :
    Fintype.card ι = 3 ∧ (∀ i, (A i).trace = 1) ∧
      (∀ i, (A i)ᴴ = A i ∧ A i * A i = A i) ∧
      (∀ i j, i ≠ j → A i * A j = 0) := by
  classical
  choose v he using hv
  let V : Matrix ι (Fin 3) ℂ := Matrix.of v
  have hV : Vᴴ * V = 1 := by
    rw [← hs]
    ext i j
    simp [Matrix.sum_apply, he, Matrix.mul_apply, V, vecMulVec_apply]
  have hc : Fintype.card ι = 3 := by
    have h := (rank_mul_le_left Vᴴ V).trans (rank_le_card_width Vᴴ)
    rw [hV, rank_one, Fintype.card_fin] at h
    exact le_antisymm hk h
  have hh : V * Vᴴ = 1 :=
    (mul_eq_one_comm_of_card_eq (Fin 3) ι ℂ (by rw [hc, Fintype.card_fin])).mp hV
  have hd (i j : ι) : v i ⬝ᵥ star (v j) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, V, dotProduct] using
      congrArg (fun B => B i j) hh
  refine ⟨hc, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [he, trace_vecMulVec, dotProduct_comm, hd, if_pos rfl]
  · rw [he]
    refine ⟨(posSemidef_vecMulVec_star_self _).isHermitian.eq, ?_⟩
    rw [vecMulVec_mul_vecMulVec, hd, if_pos rfl, one_smul]
  · rw [he, he, vecMulVec_mul_vecMulVec, hd, if_neg hij, zero_smul]
    simp

private lemma attenuate {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (u v : ℝ)
    (hu : 0 < u) (hv' : 0 ≤ v) (hle : v ≤ u)
    (hs : (fun i => u • A i + ((1 - u) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let D := fun (r : ℝ) i => r • A i + ((1 - r) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have he : D v = (v / u) • D u + (1 - v / u) • D 0 := by
    funext i
    simp only [D, Pi.add_apply, Pi.smul_apply]
    have h : v / u * u = v := div_mul_cancel₀ _ hu.ne'
    linear_combination (norm := module) (-h) • A i + ((A i).trace.re / 3 * h) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  change D v ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  rw [he]
  exact (convex_convexHull ℝ _) hs (isotropic A hv ht) (div_nonneg hv' hu.le)
    (sub_nonneg.mpr ((div_le_one hu).mpr hle)) (by ring)

private lemma dependent_frame {ι : Type} [Fintype ι] (v : ℝ)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1)
    (hi : ¬ LinearIndependent ℝ A)
    (h : ∀ (κ : Type) [Fintype κ], Fintype.card κ + 1 = Fintype.card ι →
      ∀ B : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) → ∑ i, B i = 1 →
      (fun i => v • B i + ((1 - v) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let D := fun (B : ι → Matrix (Fin 3) (Fin 3) ℂ) i => v • B i + ((1 - v) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  have drop_label (B : ι → Matrix (Fin 3) (Fin 3) ℂ) (hb : (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x)) (hs : ∑ i, B i = 1)
      (j : ι) (hj : B j = 0) : D B ∈ convexHull ℝ S := by
    have hc : Fintype.card {i // i ≠ j} + 1 = Fintype.card ι := by
      have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨j⟩)
      simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    refine extend_zero j _ (by simp [D, hj]) ?_
    exact h _ hc (fun i => B i) (fun i => hb _) ((omit_zero j B hj).trans hs)
  by_cases hn : ∀ i, A i ≠ 0
  case neg =>
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    exact drop_label _ hv ht j hj
  have hp (i) : (A i).PosSemidef := by
    obtain ⟨x, he⟩ := hv i
    rw [he]
    exact posSemidef_vecMulVec_star_self x
  let B := fun (t : ℝ) (d : ι → ℝ) i => (1 + t * d i) • A i
  have step (d : ι → ℝ) (hd : ∑ i, d i • A i = 0) (hne : ∃ i, d i ≠ 0) :
      ∃ t : ℝ, 0 < t ∧ D (B t d) ∈ convexHull ℝ S := by
    obtain ⟨t, hp', hb, j, hj⟩ := boundary A hp hn d hd hne
    refine ⟨t, hp', drop_label _ ?_ ?_ j (by simp [B, hj])⟩
    · intro i
      obtain ⟨x, he⟩ := hv i
      unfold B
      rw [he]
      exact scale_outer _ (hb i) x
    · simp only [B, add_smul, one_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum,
        ht, hd, smul_zero, add_zero]
  rw [Fintype.linearIndependent_iff] at hi
  push Not at hi
  obtain ⟨d, hd, i, hi⟩ := hi
  obtain ⟨t, ht', h₁⟩ := step d hd ⟨i, hi⟩
  obtain ⟨u, hu, h₂⟩ := step (fun k => -d k) (by simp [hd]) ⟨i, neg_ne_zero.mpr hi⟩
  have he : u • D (B t d) + t • D (B u (fun k => -d k)) = (t + u) • D A := by
    funext k
    simp only [D, B, Pi.add_apply, Pi.smul_apply, real_trace]
    module
  have htu : 0 < t + u := add_pos ht' hu
  have hm := (convex_convexHull ℝ S) h₁ h₂ (div_nonneg hu.le htu.le)
    (div_nonneg ht'.le htu.le) (by rw [← add_div, add_comm, div_self htu.ne'])
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, he,
    inv_smul_smul₀ htu.ne'] at hm
  exact hm

private lemma dependent_five {ι : Type} [Fintype ι] (hn : Fintype.card ι = 5)
    (v : ℝ) (hv' : 0 < v) (hv'' : v ≤ 119 / 150 + 3 / 2000)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1)
    (hi : ¬ LinearIndependent ℝ A) : (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  refine dependent_frame v A hv ht hi ?_
  intro κ _ hk B hb hs
  by_cases hi' : LinearIndependent ℝ B
  · exact attenuate B hb hs (41 / 50) v (by norm_num) hv'.le (by linarith)
      (four_real (by omega) B hb hs hi')
  refine dependent_frame v B hb hs hi' ?_
  intro η _ hc C hc' ht'
  obtain ⟨_, _, h₁, h₂⟩ := small_frame (by omega) C hc' ht'
  refine attenuate C hc' ht' 1 v (by norm_num) hv'.le (by linarith) ?_
  simpa using (subset_convexHull ℝ ({Q : η → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (show C ∈ {Q : η → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} from ⟨h₁, h₂, ht'⟩))

/-- In finite dimension, Carathéodory's theorem bounds the number of
points in a convex combination. Each fixed length gives a compact image. -/
private lemma compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hs : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let T := fun k : ℕ => stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi (fun _ : Fin k => S)
  let L := fun k (p : (Fin k → ℝ) × (Fin k → E)) => ∑ i, p.1 i • p.2 i
  let R := fun k => L k '' T k
  have hc (k : ℕ) : IsCompact (R k) := by
    have ht : IsCompact (T k) :=
      (isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi (fun _ => hs))
    exact ht.image (show Continuous (L k) by unfold L; fun_prop)
  let N := range (Module.finrank ℝ E + 2)
  have he : convexHull ℝ S = ⋃ k ∈ N, R k := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hp, hw, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine ⟨Fintype.card ι, mem_range.mpr (by omega), (w ∘ e, z ∘ e),
        ⟨⟨fun i => (hp (e i)).le, (e.sum_comp w).trans hw⟩,
          fun i _ => hz ⟨e i, rfl⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans he
    · rintro ⟨k, _, ⟨w, z⟩, ⟨⟨hp, hw⟩, hz⟩, he⟩
      exact mem_convexHull_of_exists_fintype w z hp hw (fun i => hz i (Set.mem_univ _)) he
  rw [he]
  exact N.isCompact_biUnion (fun k _ => hc k)

open scoped Matrix.Norms.L2Operator

private lemma projection_norm (P : Matrix (Fin 3) (Fin 3) ℂ) (hh : Pᴴ = P) (hp : P * P = P) :
    ‖P‖ ≤ 1 := by
  have he := CStarRing.norm_star_mul_self (x := P)
  change ‖Pᴴ * P‖ = _ at he
  rw [hh, hp] at he
  nlinarith

private lemma closed_sim (ι : Type) [Fintype ι] :
    IsClosed (convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  apply IsCompact.isClosed
  apply compact_hull
  have hb : {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ⊆ Metric.closedBall 0 1 := by
    intro P hP
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i => projection_norm _ (hP.1 i).1 (hP.1 i).2
  apply (isCompact_closedBall _ _).of_isClosed_subset _ hb
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => ?_) ?_)
  all_goals exact isClosed_eq (by fun_prop) (by fun_prop)

private lemma compact_frames (ι : Type) [Fintype ι] :
    IsCompact {A : ι → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) ∧ ∑ i, A i = 1} := by
  let X := Metric.closedBall (0 : ι → Fin 3 → ℂ) 1
  let F := fun (x : ι → Fin 3 → ℂ) i => vecMulVec (star (x i)) (x i)
  have hf : Continuous F := by
    unfold F
    exact continuous_pi fun i => continuous_matrix fun a b => by
      simp only [vecMulVec_apply, Pi.star_apply]
      fun_prop
  have he : {A : ι → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) ∧ ∑ i, A i = 1} =
      (F '' X) ∩ {A | ∑ i, A i = 1} := by
    ext A
    constructor
    · rintro ⟨hv, ht⟩
      choose x hx using hv
      refine ⟨⟨x, ?_, funext fun i => (hx i).symm⟩, ht⟩
      unfold X
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro a
      have hs : ∑ k, ‖x k a‖ ^ 2 = 1 := by
        have h := congrArg (fun B => (B a a : ℂ).re) ht
        simpa [Matrix.sum_apply, hx, vecMulVec_apply, Complex.re_sum, Complex.star_def,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using h
      have hle := single_le_sum (f := fun k => ‖x k a‖ ^ 2)
        (fun k _ => sq_nonneg _) (mem_univ i)
      nlinarith
    · rintro ⟨⟨x, _, rfl⟩, ht⟩
      exact ⟨fun i => ⟨x i, rfl⟩, ht⟩
  rw [he]
  exact ((isCompact_closedBall _ _).image hf).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))

private lemma zero_slope (p q : ℝ) (h : ∀ t : ℝ, t * p + t ^ 2 * q ≤ 0) :
    p = 0 := by
  have hq : q ≤ 0 := by linarith [h 1, h (-1)]
  by_cases hz : q = 0
  · subst q
    linarith [h 1, h (-1)]
  have ht := h (-p / (2 * q))
  have he : -p / (2 * q) * p + (-p / (2 * q)) ^ 2 * q = -p ^ 2 / (4 * q) := by
    field_simp
    ring
  rw [he] at ht
  have hs := (div_le_iff_of_neg (show 4 * q < 0 by linarith [lt_of_le_of_ne hq hz])).mp ht
  nlinarith

/-- Two rows can rotate through an arbitrary complex phase. Both rows
have the same normalization factor. -/
private lemma rotate_rows (x y : Fin 3 → ℂ) (z : ℂ) (t : ℝ) :
    let A := vecMulVec (star x) x
    let B := vecMulVec (star y) y
    let E := z • vecMulVec (star y) x
    let D := t • (E + Eᴴ) + (t ^ 2 * ‖z‖ ^ 2) • (B - A)
    let q := 1 + t ^ 2 * ‖z‖ ^ 2
    (∃ a : Fin 3 → ℂ, A + q⁻¹ • D = vecMulVec (star a) a) ∧
    (∃ b : Fin 3 → ℂ, B - q⁻¹ • D = vecMulVec (star b) b) := by
  intro A B E D q
  have hq : 0 < q := by unfold q; positivity
  have hz : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  let u := x + ((t : ℂ) * star z) • y
  let w := y - ((t : ℂ) * z) • x
  have he : q • A + D = vecMulVec (star u) u ∧ q • B - D = vecMulVec (star w) w := by
    constructor <;> ext i j <;>
      simp only [q, A, B, E, D, u, w, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, star_add, star_sub,
        star_mul, star_star, show ∀ r : ℝ, star (r : ℂ) = (r : ℂ) by simp,
         Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow] <;>
      rw [← hz] <;> ring
  constructor
  · have h := scale_outer q⁻¹ (by positivity) u
    rw [← he.1, smul_add, inv_smul_smul₀ hq.ne'] at h
    exact h
  · have h := scale_outer q⁻¹ (by positivity) w
    rw [← he.2, smul_sub, inv_smul_smul₀ hq.ne'] at h
    exact h

/-- A supporting functional at a maximizing frame has zero first
variation for every two-row unitary rotation. -/
private lemma pair_optimum {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x))
    (ht : ∑ i, A i = 1) (L : ι → Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ)
    (hmax : ∀ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) → ∑ i, B i = 1 →
      ∑ k, L k (B k) ≤ ∑ k, L k (A k))
    (i j : ι) (W : Matrix (Fin 3) (Fin 3) ℂ) :
    let E := A j * W * A i
    L i (E + Eᴴ) = L j (E + Eᴴ) := by
  classical
  intro E
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨x, hx⟩ := hv i
  obtain ⟨y, hy⟩ := hv j
  let z := (y ᵥ* W) ⬝ᵥ star x
  have he : E = z • vecMulVec (star y) x := by
    unfold E
    rw [hy, hx, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    ext a b
    simp [z, vecMulVec_apply, mul_left_comm]
  apply sub_eq_zero.mp
  refine zero_slope _ (‖z‖ ^ 2 * (L i (A j - A i) - L j (A j - A i))) ?_
  intro t
  let q := 1 + t ^ 2 * ‖z‖ ^ 2
  have hq : 0 < q := by unfold q; positivity
  let D := t • (E + Eᴴ) + (t ^ 2 * ‖z‖ ^ 2) • (A j - A i)
  let B := fun k => A k + (if i = k then q⁻¹ • D else 0) -
    (if j = k then q⁻¹ • D else 0)
  have hb : (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) := by
    intro k
    by_cases hki : i = k
    · subst k
      simp only [B, if_neg (Ne.symm hij), sub_zero, D, he, hx, hy]
      exact (rotate_rows x y z t).1
    by_cases hkj : j = k
    · subst k
      simp only [B, if_neg hij, add_zero, D, he, hx, hy]
      exact (rotate_rows x y z t).2
    simpa [B, hki, hkj] using hv k
  have hs : ∑ k, B k = 1 := by
    simp [B, sum_sub_distrib, sum_add_distrib, ht]
  have hm := hmax B hb hs
  have hm' (k l : ι) : L k (if l = k then q⁻¹ • D else 0) =
      if l = k then L k (q⁻¹ • D) else 0 := by split <;> simp
  simp only [B, map_sub, map_add, hm', sum_sub_distrib, sum_add_distrib, sum_ite_eq,
    mem_univ, if_true] at hm
  have hle : L i (q⁻¹ • D) - L j (q⁻¹ • D) ≤ 0 := by linarith
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub] at hle
  have hl : L i D - L j D ≤ 0 := nonpos_of_mul_nonpos_right hle (inv_pos.mpr hq)
  simp only [D, map_add, map_smul, smul_eq_mul] at hl
  rw [map_add, map_add]
  linarith

/-- Split each variation into two-row terms by inserting the frame
identity. A common skew-Hermitian multiplier changes sign under this swap. -/
private lemma tangent_sum {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (L : ι → Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ)
    (hmax : ∀ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) → ∑ i, B i = 1 →
      ∑ k, L k (B k) ≤ ∑ k, L k (A k))
    (C : ι → Matrix (Fin 3) (Fin 3) ℂ) (hc : ∑ i, (C i * A i + (C i * A i)ᴴ) = 0) :
    ∑ i, L i (C i * A i + (C i * A i)ᴴ) = 0 := by
  have swap (W : ι → Matrix (Fin 3) (Fin 3) ℂ) :
      let T := ∑ i, W i * A i
      ∑ i, L i (W i * A i + (W i * A i)ᴴ) =
        ∑ j, L j (A j * T + (A j * T)ᴴ) := by
    intro T
    calc
      _ = ∑ i, ∑ j, L i (A j * W i * A i + (A j * W i * A i)ᴴ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← map_sum, sum_add_distrib, ← conjTranspose_sum, ← Finset.sum_mul,
          ← Finset.sum_mul, ht, one_mul]
      _ = ∑ i, ∑ j, L j (A j * W i * A i + (A j * W i * A i)ᴴ) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          pair_optimum A hv ht L hmax i j (W i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        simp only [Matrix.mul_assoc]
        rw [← map_sum, sum_add_distrib, ← conjTranspose_sum, ← Finset.mul_sum]
  let M := ∑ i, C i * A i
  have hm : Mᴴ = -M := by
    rw [sum_add_distrib, ← conjTranspose_sum] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have ha (i : ι) : (A i)ᴴ = A i := by
    obtain ⟨x, he⟩ := hv i
    rw [he]
    exact (posSemidef_vecMulVec_star_self x).isHermitian.eq
  have he := swap (fun _ => M)
  rw [← Finset.mul_sum, ht, mul_one] at he
  have hn : ∑ i, L i (M * A i + (M * A i)ᴴ) =
      -∑ i, L i (A i * M + (A i * M)ᴴ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_mul, hm, ha, neg_mul, mul_neg, map_add, map_neg]
    ring
  have hx : ∑ i, L i (A i * M + (A i * M)ᴴ) = 0 := by linarith
  exact (swap C).trans hx

/-- Only the two-dimensional complementary block has to vanish.
The parallel component and both off-diagonal blocks are free. -/
private lemma tangent_chart (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∃ x : Fin 3 → ℂ, A = vecMulVec (star x) x)
    (hb : Bᴴ = B)
    (hz : (1 - A.trace.re⁻¹ • A) * B * (1 - A.trace.re⁻¹ • A) = 0) :
    ∃ C : Matrix (Fin 3) (Fin 3) ℂ, B = C * A + (C * A)ᴴ := by
  let J := A.trace.re⁻¹ • A
  have hh : Jᴴ = J := (proj _ hv).2.2.1
  change (1 - J) * B * (1 - J) = 0 at hz
  simp only [sub_mul, mul_sub, one_mul, mul_one] at hz
  refine ⟨A.trace.re⁻¹ • (B - (1 / 2 : ℝ) • (J * B)), ?_⟩
  have he (X : Matrix (Fin 3) (Fin 3) ℂ) : (A.trace.re⁻¹ • X) * A = X * J := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
  rw [he, sub_mul, Matrix.smul_mul, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hh, hb, star_trivial]
  simp only [Matrix.mul_assoc] at hz ⊢
  linear_combination (norm := module) hz

private lemma same_value {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (L : ι → Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ)
    (hmax : ∀ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) → ∑ i, B i = 1 →
      ∑ k, L k (B k) ≤ ∑ k, L k (A k))
    (B : ι → Matrix (Fin 3) (Fin 3) ℂ) (hs : ∑ i, B i = 1)
    (hb : ∀ i, (B i)ᴴ = B i ∧
      (1 - (A i).trace.re⁻¹ • A i) * B i * (1 - (A i).trace.re⁻¹ • A i) = 0) :
    ∑ i, L i (B i) = ∑ i, L i (A i) := by
  choose C hc using fun i => tangent_chart _ _ (hv i) (hb i).1 (hb i).2
  let W := fun i => C i - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have he (i) : W i * A i + (W i * A i)ᴴ = B i - A i := by
    have ha : (A i)ᴴ = A i := by
      obtain ⟨x, hx⟩ := hv i
      rw [hx]
      exact (posSemidef_vecMulVec_star_self x).isHermitian.eq
    unfold W
    rw [hc, sub_mul, Matrix.smul_mul, one_mul, conjTranspose_sub, conjTranspose_smul,
      star_trivial, ha]
    module
  have hz := tangent_sum A hv ht L hmax W (by simp only [he, sum_sub_distrib, hs, ht, sub_self])
  simpa only [he, map_sub, sum_sub_distrib, sub_eq_zero] using hz

private lemma objective {ι : Type} [Fintype ι] (f : (ι → Matrix (Fin 3) (Fin 3) ℂ) →L[ℝ] ℝ)
    (v : ℝ) :
    ∃ L : ι → Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] ℝ, ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ,
      f (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        ∑ i, L i (A i) := by
  classical
  let D : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
    { toFun := fun X => v • X + ((1 - v) * X.trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      map_add' := by
        intro X Y
        rw [trace_add, Complex.add_re]
        module
      map_smul' := by
        intro r X
        rw [real_trace, RingHom.id_apply]
        module }
  let L := fun i => f.toLinearMap.comp ((LinearMap.single ℝ (fun _ : ι => Matrix (Fin 3) (Fin 3) ℂ) i).comp D)
  refine ⟨L, fun A => ?_⟩
  change f (fun i => D (A i)) = ∑ i, f (Pi.single i (D (A i)))
  rw [← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A counterexample gives a maximizing frame with five independent
effects of trace at least 1/3. A tangent displacement into the simulable
set at such a frame contradicts strict separation. -/
lemma stationary_five {ι : Type} [Fintype ι] (hn : Fintype.card ι = 5)
    (v : ℝ) (hv' : 0 < v) (hv'' : v ≤ 119 / 150 + 3 / 2000)
    (h : ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) → ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 3 ≤ (A i).trace.re) →
      ∃ B : ι → Matrix (Fin 3) (Fin 3) ℂ, ∑ i, B i = 1 ∧
      (∀ i, (B i)ᴴ = B i ∧
        (1 - (A i).trace.re⁻¹ • A i) * B i * (1 - (A i).trace.re⁻¹ • A i) = 0) ∧
      (fun i => v • B i + ((1 - v) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (X : ι → Matrix (Fin 3) (Fin 3) ℂ) (hx : (∀ i, ∃ x : Fin 3 → ℂ, X i = vecMulVec (star x) x)) (hs : ∑ i, X i = 1) :
    (fun i => v • X i + ((1 - v) * (X i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let D := fun (A : ι → Matrix (Fin 3) (Fin 3) ℂ) i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  by_contra hbad
  obtain ⟨f, u, hsep, hlt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S) (closed_sim ι) hbad
  have hd : Continuous (fun A : ι → Matrix (Fin 3) (Fin 3) ℂ => f (D A)) := by
    unfold D
    fun_prop
  obtain ⟨A, ⟨ha, ht⟩, hmax⟩ :=
    (compact_frames ι).exists_isMaxOn ⟨X, hx, hs⟩ hd.continuousOn
  have high : u < f (D A) := hlt.trans_le (hmax ⟨hx, hs⟩)
  have hi : LinearIndependent ℝ A := by
    by_contra hdep
    exact (hsep _ (dependent_five hn v hv' hv'' A ha ht hdep)).not_ge high.le
  have hb : ∀ i, 1 / 3 ≤ (A i).trace.re := by
    intro i
    by_contra! hj
    obtain ⟨B, Z, m, hb, hbt, _, hm, hm', hc, hz⟩ :=
      lift_small hn v hv' hv'' A ha ht hi i hj
    have h₁ : f (D B) ≤ f (D A) := hmax ⟨hb, hbt⟩
    have h₂ : f (D Z) < f (D A) := (hsep _ hz).trans high
    have he : D A = m • D B + (1 - m) • D Z := by
      funext k
      simp only [D, Pi.add_apply, Pi.smul_apply, hc, trace_add, Complex.add_re, real_trace]
      module
    have e := congrArg f he
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    linarith [mul_le_mul_of_nonneg_left h₁ hm.le,
      mul_lt_mul_of_pos_left h₂ (show 0 < 1 - m by linarith)]
  obtain ⟨B, hbt, hb', hsim⟩ := h A ha ht hi hb
  obtain ⟨L, hL⟩ := objective f v
  have hopt (F : ι → Matrix (Fin 3) (Fin 3) ℂ) (hf : (∀ i, ∃ x : Fin 3 → ℂ, F i = vecMulVec (star x) x)) (htf : ∑ k, F k = 1) :
      ∑ k, L k (F k) ≤ ∑ k, L k (A k) := by
    rw [← hL, ← hL]
    exact hmax ⟨hf, htf⟩
  have he : f (D B) = f (D A) := (hL B).trans
    ((same_value A ha ht L hopt B hbt hb').trans (hL A).symm)
  have hbelow : f (D B) < u := hsep _ hsim
  exact hbelow.not_ge (high.le.trans he.ge)

open scoped MatrixOrder

private lemma frame_size {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (h : LinearIndependent ℝ A) :
    Fintype.card ι ≤ 9 := by
  have hre (z : ι → ℂ) (hz : ∑ i, z i • A i = 0) : ∀ i, (z i).re = 0 := by
    apply Fintype.linearIndependent_iff.mp h (fun i => (z i).re)
    have hc : ∑ i, star (z i) • A i = 0 := by
      have hc := congrArg Matrix.conjTranspose hz
      simpa only [conjTranspose_sum, conjTranspose_smul, fun i => (hA i).eq,
        conjTranspose_zero] using hc
    calc
      ∑ i, (z i).re • A i =
          (2 : ℂ)⁻¹ • ∑ i, (z i • A i + star (z i) • A i) := by
        rw [Finset.smul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [real_action, Complex.re_eq_add_conj, ← add_smul, smul_smul, div_eq_inv_mul]
        rfl
      _ = 0 := by rw [sum_add_distrib, hz, hc, add_zero, smul_zero]
  have hi : LinearIndependent ℂ A := by
    refine Fintype.linearIndependent_iff.mpr fun z hz i => ?_
    have him := hre (fun j => Complex.I * z j) (by
      simp only [mul_smul, ← Finset.smul_sum, hz, smul_zero]) i
    exact Complex.ext (hre z hz i) (by simpa using him)
  simpa [Module.finrank_matrix] using hi.fintype_card_le_finrank

/-- The three traceless Hermitian directions on a coordinate plane. -/
private lemma plane_directions (a b : Fin 3) (hab : a ≠ b) :
    let s := fun i => (if i = a then (1 : ℂ) else 0) + (if i = b then 1 else 0)
    let P := diagonal s
    ∃ K : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ, LinearIndependent ℝ K ∧
      ∀ i, (K i).trace = 0 ∧ (P + K i).PosSemidef ∧ (P - K i).PosSemidef := by
  intro s P
  let e := fun j i : Fin 3 => if i = j then (1 : ℂ) else 0
  let E := fun j k => vecMulVec (star (e j)) (e k)
  let D := E a a - E b b
  let X := fun z : ℂ => z • E a b + star z • E b a
  let K : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![D, X 1, X Complex.I]
  have he : P = E a a + E b b := by
    ext i j
    simp only [P, diagonal_apply, s, E, e, vecMulVec_apply, Pi.star_apply, Matrix.add_apply]
    split_ifs <;> simp_all only [star_zero, star_one, mul_zero, mul_one,
      zero_add, add_zero] <;> grind
  have htr (j k : Fin 3) : (E j k).trace = if j = k then 1 else 0 := by
    simp [E, e, trace_vecMulVec, dotProduct, @eq_comm _ j k]
  have hs (z : ℂ) (hz : star z * z = 1) : (P + X z).PosSemidef := by
    let w := e a + z • e b
    have hw : P + X z = vecMulVec (star w) w := by
      rw [he]
      ext i j
      simp only [X, E, w, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
        Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul]
      linear_combination -(star (e b i) * e b j) * hz
    rw [hw]
    exact posSemidef_vecMulVec_star_self w
  have hpm (z : ℂ) (hz : star z * z = 1) :
      (X z).trace = 0 ∧ (P + X z).PosSemidef ∧ (P - X z).PosSemidef := by
    refine ⟨by simp [X, htr, hab, Ne.symm hab], hs z hz, ?_⟩
    simpa [X, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hs (-z) (by simpa using hz)
  refine ⟨K, ?_, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro r hr i
    have haa := congrArg (fun M => M a a) hr
    have hab' := congrArg (fun M => M a b) hr
    simp [Fin.sum_univ_three, K, D, X, E, e, hab, Ne.symm hab,
      vecMulVec_apply, Matrix.smul_apply, Complex.real_smul] at haa hab'
    have hr' := congrArg Complex.re hab'
    have hi' := congrArg Complex.im hab'
    simp at hr' hi'
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    · change D.trace = 0 ∧ (P + D).PosSemidef ∧ (P - D).PosSemidef
      rw [he, show E a a + E b b + D = E a a + E a a by unfold D; abel,
        show E a a + E b b - D = E b b + E b b by unfold D; abel]
      have hp (k) : (E k k).PosSemidef := posSemidef_vecMulVec_star_self (e k)
      exact ⟨by simp [D, htr], (hp a).add (hp a), (hp b).add (hp b)⟩
    · exact hpm 1 (by simp)
    · exact hpm Complex.I (by simp)

private lemma density_data (A : Matrix (Fin 3) (Fin 3) ℂ) (ha : 0 ≤ A) (ht : A.trace = 1) :
    A ≤ 1 ∧ (A * A ≠ A →
    ∃ K : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ, LinearIndependent ℝ K ∧
      ∀ i, (K i).trace = 0 ∧ 0 ≤ A + K i ∧ 0 ≤ A - K i) := by
  have hp := ha.posSemidef
  let u := hp.isHermitian.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℂ _ u
  let d := hp.isHermitian.eigenvalues
  let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun a => (d a : ℂ)
  have he : L D = A := hp.isHermitian.spectral_theorem.symm
  have hd : ∀ a, 0 ≤ d a := hp.eigenvalues_nonneg
  have hs : ∑ a, d a = 1 := by
    rw [← he, Matrix.trace_map, trace_diagonal] at ht
    exact_mod_cast ht
  have ht' (a) : d a ≤ 1 := (single_le_sum (f := d) (fun i _ => hd i) (mem_univ a)).trans hs.le
  have hpos (M : Matrix (Fin 3) (Fin 3) ℂ) (hm : M.PosSemidef) : 0 ≤ L M := by
    exact (show (L M).PosSemidef by
      simpa [L, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] using hm).nonneg
  constructor
  · rw [← he, ← map_one L, ← sub_nonneg, ← map_sub]
    unfold D
    rw [← diagonal_one, diagonal_sub]
    exact hpos _ (posSemidef_diagonal_iff.mpr fun i =>
      by
        apply Complex.nonneg_iff.mpr
        simpa using ht' i)
  intro hn
  obtain ⟨a, ha'⟩ : ∃ a, 0 < d a := by
    by_contra! hz
    have := sum_nonpos (s := univ) (fun i _ => hz i)
    linarith
  obtain ⟨b, hab, hb'⟩ : ∃ b, a ≠ b ∧ 0 < d b := by
    by_contra! hz
    have h0 (i) (hi : i ≠ a) : d i = 0 := le_antisymm (hz i hi.symm) (hd i)
    have h1 : d a = 1 := by
      rw [← hs]
      exact (sum_eq_single a (fun i _ => h0 i) (by simp)).symm
    apply hn
    rw [← he, ← map_mul]
    congr 1
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = a
    · simp [hi, h1]
    · simp [h0 i hi]
  let r := min (d a) (d b)
  have hr : 0 < r := lt_min ha' hb'
  let s := fun i => (if i = a then (1 : ℂ) else 0) + (if i = b then 1 else 0)
  let P := diagonal s
  have hrest : (D - r • P).PosSemidef := by
    unfold D P
    rw [← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    by_cases hia : i = a
    · subst i
      simp [s, hab, r, Complex.real_smul]
    by_cases hib : i = b
    · subst i
      simp [s, Ne.symm hab, r, Complex.real_smul]
    simp [s, hia, hib, hd]
  obtain ⟨K, hi, hk⟩ := plane_directions a b hab
  refine ⟨fun i => L (r • K i), ?_, fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro z hz
    simp only [real_action, ← map_smul, ← map_sum] at hz
    rw [← map_zero L] at hz
    have h := L.injective hz
    simp only [← real_action] at h
    have h' : ∑ i, z i • (r • K i) = r • ∑ i, z i • K i := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    rw [h'] at h
    exact Fintype.linearIndependent_iff.mp hi z ((smul_eq_zero.mp h).resolve_left hr.ne')
  · rw [Matrix.trace_map, trace_smul, (hk i).1, smul_zero, ← he, ← map_add, ← map_sub]
    refine ⟨rfl, hpos _ ?_, hpos _ ?_⟩
    · convert hrest.add (((hk i).2.1).smul hr.le) using 1
      change D + r • K i = (D - r • P) + r • (P + K i)
      module
    · convert hrest.add (((hk i).2.2).smul hr.le) using 1
      change D - r • K i = (D - r • P) + r • (P - K i)
      module

private lemma no_shift (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (ha : A ∈ ({A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1}).extremePoints ℝ)
    (X : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (hs : ∑ i, X i = 0)
    (hx : ∀ i, (X i).trace = 0 ∧ 0 ≤ A i + X i ∧ 0 ≤ A i - X i) :
    ∀ i, X i = 0 := by
  have h₁ : A + X ∈ {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1} := by
    refine ⟨fun i => ⟨(hx i).2.1, ?_⟩, ?_⟩
    · simp [(ha.1.1 i).2, (hx i).1]
    · simp [sum_add_distrib, ha.1.2, hs]
  have h₂ : A - X ∈ {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1} := by
    refine ⟨fun i => ⟨(hx i).2.2, ?_⟩, ?_⟩
    · simp [(ha.1.1 i).2, (hx i).1]
    · simp [sum_sub_distrib, ha.1.2, hs]
  have hm : midpoint ℝ (A + X) (A - X) = A := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have he := ha.2 h₁ h₂ (by simpa only [hm] using midpoint_mem_openSegment (𝕜 := ℝ) (A + X) (A - X))
  have hz : X = 0 := add_left_cancel (he.trans (add_zero A).symm)
  simp [hz]

private lemma positive_shift (A : Matrix (Fin 3) (Fin 3) ℂ) (ha : 0 ≤ A) (K : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hk : ∀ i, 0 ≤ A + K i ∧ 0 ≤ A - K i) (r : Fin 3 → ℝ)
    (b : ℝ) (hb : 0 < b) (h : ∑ i, |r i| ≤ b) :
    0 ≤ A + b⁻¹ • ∑ i, r i • K i := by
  have h' (i) : 0 ≤ |r i| • A + r i • K i := by
    rcases le_total 0 (r i) with h₀ | h₀
    · rw [abs_of_nonneg h₀, ← smul_add]
      exact smul_nonneg h₀ (hk i).1
    · rw [abs_of_nonpos h₀]
      simpa [smul_sub] using smul_nonneg (neg_nonneg.mpr h₀) (hk i).2
  have hp := add_nonneg (smul_nonneg (sub_nonneg.mpr h) ha)
    (sum_nonneg (s := univ) fun i _ => h' i)
  rw [sum_add_distrib, ← Finset.sum_smul, sub_smul, ← add_assoc, sub_add_cancel] at hp
  simpa [smul_add, inv_smul_smul₀ hb.ne'] using smul_nonneg (inv_pos.mpr hb).le hp

/-- Three pairs of positive eigenvalues would give nine independent
traceless directions in dimension eight. -/
private lemma has_projection (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (ha : A ∈ ({A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1}).extremePoints ℝ) :
    ∃ i, A i * A i = A i := by
  by_contra! hn
  choose K hi hk using fun i => (density_data _ (ha.1.1 i).1 (ha.1.1 i).2).2 (hn i)
  let F : Option (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) ℂ
    | none => 1
    | some (i, j) => K i j
  have hf : ∀ x, (F x).IsHermitian := by
    rintro (_ | ⟨i, j⟩)
    · exact isHermitian_one
    · have h := (hk i j).2.1.posSemidef.isHermitian.sub (ha.1.1 i).1.posSemidef.isHermitian
      simpa [F] using h
  have hd : ¬ LinearIndependent ℝ F := by
    intro h
    have hc := frame_size F hf h
    norm_num at hc
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨d, he, k, hne⟩ := hd
  let r := fun i j => d (some (i, j))
  let Y := fun i => ∑ j, r i j • K i j
  have hy (i) : (Y i).trace = 0 := by
    simp [Y, Matrix.trace_sum, fun j => (hk i j).1]
  rw [Fintype.sum_option, Fintype.sum_prod_type] at he
  change d none • (1 : Matrix (Fin 3) (Fin 3) ℂ) + ∑ i, Y i = 0 at he
  have hz : d none = 0 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X.trace.re) he
    simp only [trace_add, Complex.add_re, real_trace, Matrix.trace_sum, hy, sum_const_zero,
      trace_zero] at h
    norm_num at h
    linarith
  rw [hz, zero_smul, zero_add] at he
  let b := 1 + ∑ i, ∑ j, |r i j|
  have hb : 0 < b := by unfold b; positivity
  let X := fun i => b⁻¹ • Y i
  have hx : ∀ i, (X i).trace = 0 ∧ 0 ≤ A i + X i ∧ 0 ≤ A i - X i := by
    intro i
    have h : ∑ j, |r i j| ≤ b := by
      unfold b
      exact (single_le_sum (f := fun i => ∑ j, |r i j|)
        (fun k _ => by positivity) (mem_univ i)).trans (le_add_of_nonneg_left (by norm_num))
    have h' (j) := (hk i j).2
    refine ⟨by simp [X, hy], positive_shift _ (ha.1.1 i).1 _ h' (r i) b hb h, ?_⟩
    simpa [X, Y, neg_smul, sub_eq_add_neg] using
      positive_shift _ (ha.1.1 i).1 _ h' (fun j => -r i j) b hb (by simpa using h)
  have h0 := no_shift A ha X (by unfold X; rw [← Finset.smul_sum, he, smul_zero]) hx
  apply hne
  rcases k with _ | ⟨i, j⟩
  · exact hz
  · have hh : Y i = 0 := (smul_eq_zero.mp (h0 i)).resolve_left (inv_ne_zero hb.ne')
    exact Fintype.linearIndependent_iff.mp (hi i) (r i) hh j

private lemma disjoint_projection (P X : Matrix (Fin 3) (Fin 3) ℂ) (hh : Pᴴ = P) (hp : P * P = P)
    (hx : 0 ≤ X) (r : ℝ) (hle : X ≤ r • (1 - P)) :
    X * P = 0 ∧ P * X = 0 := by
  have h := (sub_nonneg.mpr hle).posSemidef.conjTranspose_mul_mul_same P
  have h' : P * (r • (1 - P) - X) * P = -(P * X * P) := by
    simp [mul_sub, hp]
  rw [hh, h'] at h
  have hg := hx.posSemidef.conjTranspose_mul_mul_same P
  rw [hh] at hg
  have hz := le_antisymm (neg_nonneg.mp h.nonneg) hg.nonneg
  have he : X * P = 0 := by
    obtain ⟨Y, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    rw [he, Matrix.star_eq_conjTranspose] at hz ⊢
    have hh' : star (Y * P) * (Y * P) = 0 := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, hh]
      simpa only [Matrix.mul_assoc] using hz
    have hn := CStarRing.norm_star_mul_self (x := Y * P)
    rw [hh', norm_zero] at hn
    have hy : Y * P = 0 := norm_eq_zero.mp (by nlinarith)
    rw [Matrix.mul_assoc, hy, mul_zero]
  refine ⟨he, ?_⟩
  simpa [hh, hx.posSemidef.isHermitian.eq] using congrArg Matrix.conjTranspose he

private lemma supported_upper (P X : Matrix (Fin 3) (Fin 3) ℂ) (hh : Pᴴ = P) (hp : P * P = P)
    (hx : 0 ≤ X) (ht : X.trace = 1) (hle : X ≤ (2 : ℝ) • (1 - P)) :
    X ≤ 1 - P := by
  obtain ⟨h₁, h₂⟩ := disjoint_projection P X hh hp hx 2 hle
  have h := (sub_nonneg.mpr (density_data X hx ht).1).posSemidef.conjTranspose_mul_mul_same (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hh] at h
  have he : (1 - P) * (1 - X) * (1 - P) = 1 - P - X := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, h₁, h₂, hp, zero_mul]
    abel
  rw [he] at h
  exact sub_nonneg.mp h.nonneg

private lemma ternary_extreme (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (ha : A ∈ ({A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1}).extremePoints ℝ) :
    (∀ i, (A i)ᴴ = A i ∧ A i * A i = A i) ∧
      (∀ i j, i ≠ j → A i * A j = 0) ∧ ∑ i, A i = 1 := by
  obtain ⟨p, hp⟩ := has_projection A ha
  have hh (i) := (ha.1.1 i).1.posSemidef.isHermitian.eq
  have hs (i j : Fin 3) (h : i ≠ j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ A j + A k = 1 - A i := by
    let T := (univ.erase i).erase j
    have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
    have ht : T.card = 1 := by
      unfold T
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨k, hk⟩ := card_eq_one.mp ht
    have hkm : k ∈ T := by rw [hk]; simp
    refine ⟨k, (mem_erase.mp (mem_erase.mp hkm).2).1, (mem_erase.mp hkm).1, ?_⟩
    have hs' := sum_erase_add (univ.erase i) A hj
    change (∑ a ∈ T, A a) + A j = _ at hs'
    rw [hk, sum_singleton] at hs'
    rw [add_comm, hs', eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ i), ha.1.2]
  have hproj (j) : A j * A j = A j := by
    by_contra hj
    have hpj : p ≠ j := by rintro rfl; exact hj hp
    obtain ⟨k, _, hkj, he⟩ := hs p j hpj
    obtain ⟨K, hi, hk⟩ := (density_data _ (ha.1.1 j).1 (ha.1.1 j).2).2 hj
    let D := K 0
    obtain ⟨htr, h₁, h₂⟩ := hk 0
    have hle : A j ≤ 1 - A p := by rw [← he]; exact le_add_of_nonneg_right (ha.1.1 k).1
    have hup (E : Matrix (Fin 3) (Fin 3) ℂ) (hE : E.trace = 0) (h : 0 ≤ A j + E) (h' : 0 ≤ A j - E) :
        0 ≤ A k - E := by
      have ht : (A j + E).trace = 1 := by rw [trace_add, hE, add_zero, (ha.1.1 j).2]
      have hm : A j + E ≤ (2 : ℝ) • (1 - A p) := by
        rw [two_smul]
        exact (add_le_add_right (sub_nonneg.mp h') _).trans (add_le_add hle hle)
      have ub := supported_upper _ _ (hh p) hp h ht hm
      rw [← he] at ub
      exact sub_nonneg.mpr (le_of_add_le_add_left ub)
    have hk₁ : 0 ≤ A k - D := hup _ htr h₁ h₂
    have hk₂ : 0 ≤ A k + D := by
      simpa using hup (-D) (by simp [D, htr]) (by simpa [sub_eq_add_neg] using h₂)
        (by simpa using h₁)
    let X := fun i => (if j = i then D else 0) - (if k = i then D else 0)
    have hz := no_shift A ha X (by simp [X, sum_sub_distrib]) (by
      intro i
      by_cases hji : j = i
      · subst i
        simpa [X, hkj] using (show D.trace = 0 ∧ 0 ≤ A j + D ∧ 0 ≤ A j - D from hk 0)
      by_cases hki : k = i
      · subst i
        simp only [X, if_neg hji, if_true, zero_sub, trace_neg, show D.trace = 0 from htr,
          neg_zero, sub_neg_eq_add, ← sub_eq_add_neg]
        exact ⟨trivial, hk₁, hk₂⟩
      simp [X, hji, hki, (ha.1.1 i).1])
    exact hi.ne_zero 0 (by simpa [X, hkj, D] using hz j)
  refine ⟨fun i => ⟨hh i, hproj i⟩, ?_, ha.1.2⟩
  intro i j hij
  obtain ⟨k, _, _, he⟩ := hs i j hij
  exact (disjoint_projection _ _ (hh i) (hproj i) (ha.1.1 j).1 1
    (by rw [one_smul, ← he]; exact le_add_of_nonneg_right (ha.1.1 k).1)).2

/-- Every three-outcome measurement in dimension three with unit
traces is a convex combination of projective measurements. -/
lemma ternary_sim (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (hp : ∀ i, 0 ≤ A i ∧ (A i).trace = 1)
    (ht : ∑ i, A i = 1) :
    A ∈ convexHull ℝ {Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let T := {A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ | (∀ i, 0 ≤ A i ∧ (A i).trace = 1) ∧ ∑ i, A i = 1}
  have hc : IsCompact T := by
    have hb : T ⊆ Metric.closedBall 0 1 := by
      intro Q hq
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      have h := density_data _ (hq.1 i).1 (hq.1 i).2
      exact (CStarAlgebra.norm_le_norm_of_nonneg_of_le (hq.1 i).1 h.1).trans
        (projection_norm _ (by simp) (by simp))
    apply (isCompact_closedBall _ _).of_isClosed_subset _ hb
    simp only [T, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_) ?_
    · exact isClosed_le (by fun_prop) (by fun_prop)
    all_goals exact isClosed_eq (by fun_prop) (by fun_prop)
  have hv : Convex ℝ T := by
    intro P hP Q hQ a b ha hb hab
    refine ⟨fun i => ⟨add_nonneg (smul_nonneg ha (hP.1 i).1)
      (smul_nonneg hb (hQ.1 i).1), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, trace_add, trace_smul, (hP.1 i).2,
        (hQ.1 i).2, ← add_smul, hab, one_smul]
    · simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← Finset.smul_sum, hP.2,
        hQ.2, ← add_smul, hab, one_smul]
  have hm : A ∈ closure (convexHull ℝ (T.extremePoints ℝ)) := by
    rw [closure_convexHull_extremePoints hc hv]
    exact ⟨hp, ht⟩
  exact (closed_sim (Fin 3)).closure_subset
    (closure_mono (convexHull_mono (fun Q h => ternary_extreme Q h)) hm)

private lemma group_mixture {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (g : ι → β) (D : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (h : (fun i => D (A i)) ∈ convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}) :
    (fun b => D (∑ i, if g i = b then A i else 0)) ∈
    convexHull ℝ {Q : β → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  obtain ⟨κ, _, w, P, hw, hs, hp, he⟩ := mem_convexHull_iff_exists_fintype.mp h
  refine mem_convexHull_of_exists_fintype w
    (fun k b => ∑ i, if g i = b then P k i else 0) hw hs
    (fun k => group_pvm g (P k) (hp k)) ?_
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : g i = b
  · simpa only [if_pos hi, Finset.sum_apply, Pi.smul_apply] using congrFun he i
  · simp [hi]

private lemma normalize_triple (w : ℝ) (hw : 0 ≤ w) (R : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hp : ∀ k, (R k).PosSemidef ∧ (R k).trace = (w : ℂ)) (hs : ∑ k, R k = w • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    ∃ Q : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ, (∀ k, 0 ≤ Q k ∧ (Q k).trace = 1) ∧ ∑ k, Q k = 1 ∧
      ∀ k, R k = w • Q k := by
  by_cases hz : w = 0
  · subst w
    refine ⟨fun _ => (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ), fun k => ⟨smul_nonneg (by norm_num) zero_le_one,
      ?_⟩, ?_, fun k => ?_⟩
    · norm_num [Complex.real_smul]
    · rw [Fin.sum_univ_three]
      module
    · rw [zero_smul]
      exact (hp k).1.trace_eq_zero_iff.mp (by simpa using (hp k).2)
  refine ⟨fun k => w⁻¹ • R k, fun k =>
    ⟨smul_nonneg (inv_nonneg.mpr hw) (hp k).1.nonneg, ?_⟩, ?_, fun k => ?_⟩
  · rw [trace_smul, (hp k).2, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (by exact_mod_cast hz)]
  · rw [← Finset.smul_sum, hs, inv_smul_smul₀ hz]
  · exact (smul_inv_smul₀ hz _).symm

private lemma triple_mixture {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : (Fin 3 → ι) → ℝ) (R : (Fin 3 → ι) → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ)
    (hw : ∀ g, 0 ≤ w g) (hs : ∑ g, w g = 1)
    (hp : ∀ g k, (R g k).PosSemidef ∧ (R g k).trace = (w g : ℂ))
    (ht : ∀ g, ∑ k, R g k = w g • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    (fun i => ∑ g, ∑ k, if g k = i then R g k else 0) ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  choose Q hq htq he using fun g => normalize_triple _ (hw g) _ (hp g) (ht g)
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let P := fun (g : Fin 3 → ι) i => ∑ k, if g k = i then Q g k else 0
  have hmem (g) : P g ∈ convexHull ℝ S :=
    group_mixture g LinearMap.id (Q g) (ternary_sim _ (hq g) (htq g))
  have hm := (convex_convexHull ℝ S).sum_mem (t := univ) (w := w) (z := P)
    (fun g _ => hw g) hs (fun g _ => hmem g)
  convert hm using 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, P, Finset.smul_sum, he, smul_ite, smul_zero]

/-- Invert the noise on a simulable tuple. Only the compression of
each effect to the orthogonal complement of the input row is prescribed. -/
private lemma inverse_noise {ι : Type} [Fintype ι] (v : ℝ) (hv : 0 < v)
    (A T : ι → Matrix (Fin 3) (Fin 3) ℂ) (ht : T ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (hc : ∀ i, let P := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A i).trace.re⁻¹ • A i
      P * (T i - ((1 - v) * (T i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * P = 0) :
    ∃ B : ι → Matrix (Fin 3) (Fin 3) ℂ, ∑ i, B i = 1 ∧
      (∀ i, (B i)ᴴ = B i ∧
        (1 - (A i).trace.re⁻¹ • A i) * B i * (1 - (A i).trace.re⁻¹ • A i) = 0) ∧
      (fun i => v • B i + ((1 - v) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  have hprops : (∀ i, (T i)ᴴ = T i) ∧ ∑ i, T i = 1 := by
    obtain ⟨κ, _, w, Z, _, hs, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp ht
    rw [← he]
    constructor
    · intro i
      simp only [Finset.sum_apply, Pi.smul_apply, conjTranspose_sum, conjTranspose_smul,
        star_trivial, fun k => ((hz k).1 i).1]
    · simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, fun k => (hz k).2.2, ← Finset.sum_smul, hs, one_smul]
  let d := fun i => (1 - v) * (T i).trace.re / 3
  let B := fun i => v⁻¹ • (T i - d i • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  have hd : ∑ i, d i = 1 - v := by
    unfold d
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, hprops.2]
    norm_num
  refine ⟨B, ?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · unfold B
    rw [← Finset.smul_sum, sum_sub_distrib, hprops.2, ← Finset.sum_smul, hd,
      sub_smul, one_smul, sub_sub_cancel, inv_smul_smul₀ hv.ne']
  · simp [B, hprops.1]
  · unfold B d
    rw [Matrix.mul_smul, Matrix.smul_mul, hc i, smul_zero]
  · convert ht using 1
    funext i
    have he : (B i).trace.re = (T i).trace.re := by
      unfold B d
      rw [real_trace, trace_sub, Complex.sub_re, real_trace]
      norm_num
      field_simp
      ring
    rw [he]
    unfold B d
    rw [smul_inv_smul₀ hv.ne', sub_add_cancel]

def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 5 →
    ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
    ∑ i, A i = 1 → LinearIndependent ℝ A →
    (∀ i, 1 / 3 ≤ (A i).trace.re) →
    (∃ i j, i ≠ j ∧ (A i).trace.re + (A j).trace.re ≤ 1) →
    ∃ (w : (Fin 3 → ι) → ℝ) (R : (Fin 3 → ι) → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
      (∀ g k, (R g k).PosSemidef ∧ (R g k).trace = (w g : ℂ)) ∧
      (∀ g, ∑ k, R g k = w g • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      ∀ i, let P := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A i).trace.re⁻¹ • A i
           let T := ∑ g, ∑ k, if g k = i then R g k else 0
           P * (T - ((1 - (c + 3 / 2000)) * T.trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * P = 0

def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 5 →
    ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
    ∑ i, A i = 1 → LinearIndependent ℝ A →
    (∀ i, 1 / 3 ≤ (A i).trace.re) →
    (∀ i j, i ≠ j → 1 < (A i).trace.re + (A j).trace.re) →
    ∃ (w : (Fin 3 → ι) → ℝ) (R : (Fin 3 → ι) → Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧
      (∀ g k, (R g k).PosSemidef ∧ (R g k).trace = (w g : ℂ)) ∧
      (∀ g, ∑ k, R g k = w g • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      ∀ i, let P := (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A i).trace.re⁻¹ • A i
           let T := ∑ g, ∑ k, if g k = i then R g k else 0
           P * (T - ((1 - (c + 3 / 2000)) * T.trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * P = 0

theorem main : H1 → H2 → OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h₁ h₂ ι _ hn X hx hs _ _
  obtain ⟨hl, hu⟩ := visibility_cap
  have hv : 0 < c + 3 / 2000 := by linarith
  refine stationary_five hn _ hv (by linarith) ?_ X hx hs
  intro A ha ht hi hb
  by_cases hp : ∃ i j, i ≠ j ∧ (A i).trace.re + (A j).trace.re ≤ 1
  · obtain ⟨w, R, hw, hsum, hr, hs', hc⟩ := h₁ ι hn A ha ht hi hb hp
    exact inverse_noise _ hv A _ (triple_mixture w R hw hsum hr hs') hc
  · push Not at hp
    obtain ⟨w, R, hw, hsum, hr, hs', hc⟩ := h₂ ι hn A ha ht hi hb hp
    exact inverse_noise _ hv A _ (triple_mixture w R hw hsum hr hs') hc

end OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1_H1_R1
