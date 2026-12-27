import OMAReductions.R_optimal_qutrit_projective_simulability_R1_H2_R1

/-!
# Projective simulation of qutrit measurements with four to eight outcomes

Credit: @pavel-voronin

For four rank-one effects of trace at least 5/8, complete the frame to
a unitary matrix. For each omitted output, two choices of sign give two
orthonormal bases. Their weighted average leaves only scalar noise.
A final random choice of deterministic outcomes corrects this noise.

For any number of outputs, start from a measurement diagonal in a common
basis. Two positive semidefinite tests per outcome allow the remaining
error to be corrected by binary measurements. The two open cases exclude
all frames covered by these constructions.
-/

namespace OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1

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
    (((2 - 3 * r * t) * (1 - r * t) ^ 2 : ℝ) : ℂ) *
      ((a + f * (u * ((r / (1 - r * t) : ℝ) : ℂ))) *
        (b + u * ((r / (1 - r * t) : ℝ) : ℂ) * g)) =
      (2 - 3 * (r : ℂ) * t) *
        (((1 - r * (t : ℂ)) * a + u * (r : ℂ) * f) *
          ((1 - r * (t : ℂ)) * b + u * (r : ℂ) * g)) := by
  have hd : (1 - (r : ℂ) * t) ≠ 0 := by exact_mod_cast h
  push_cast
  field_simp

/- Before division by 32, the coefficient of the diagonal correction is 4.
It removes the fictitious contribution of the omitted outcome. -/
set_option maxHeartbeats 600000 in
private lemma two_signs {ι : Type} [DecidableEq ι]
    (x : ι → Fin 3 → ℂ) (s : ι → ℝ) (j i : ι) (a b : Fin 3)
    (hp : 1 - 1 * s j ≠ 0) (hm : 1 - -1 * s j ≠ 0) :
    let r : Bool → ℝ := fun l => if l then 1 else -1
    let w : Bool → ℝ := fun l => (2 - 3 * r l * s j) * (1 - r l * s j) ^ 2
    let y := fun l => x i + ((s i : ℂ) * ((r l / (1 - r l * s j) : ℝ) : ℂ)) • x j
    ∑ l, (w l : ℂ) * ((if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ)
        else vecMulVec (star (y l)) (y l)) a b) =
      (4 + 16 * (s j : ℂ) ^ 2) * (star (x i a) * x i b) -
      10 * (s i : ℂ) * (s j * (star (x j a) * x i b + star (x i a) * x j b)) +
      4 * (s i : ℂ) ^ 2 * (star (x j a) * x j b) -
      (if i = j then 4 * (star (x i a) * x i b) else 0) := by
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
    ∑ j, ((4 + 16 * (s j : ℂ) ^ 2) * (star (x i a) * x i b) -
      10 * (s i : ℂ) * (s j * (star (x j a) * x i b + star (x i a) * x j b)) +
      4 * (s i : ℂ) ^ 2 * (star (x j a) * x j b) -
      (if i = j then 4 * (star (x i a) * x i b) else 0)) =
      28 * (star (x i a) * x i b) + 4 * (s i : ℂ) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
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

/-- The eight projective measurements have total weight 32. After the
sum on both signs, the frame relation cancels all cross terms. -/
private lemma eight_bases {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (ht : ∑ i, vecMulVec (star (x i)) (x i) = (1 : Matrix (Fin 3) (Fin 3) ℂ))
    (hs : ∑ i, s i ^ 2 = 1) (hz : ∀ a, ∑ i, (s i : ℂ) * x i a = 0)
    (hb : ∀ i, s i ^ 2 ≤ 3 / 8) :
    ∃ (w : ι × Bool → ℝ) (P : ι × Bool → ι → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 32 ∧
      (∀ k, (∀ i, (P k i)ᴴ = P k i ∧ P k i * P k i = P k i) ∧
        (∀ i j, i ≠ j → P k i * P k j = 0) ∧ ∑ i, P k i = 1) ∧
      ∀ i a b, ∑ k, (w k : ℂ) * P k i a b =
        28 * (star (x i a) * x i b) + 4 * (s i : ℂ) ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  let r : Bool → ℝ := fun l => if l then 1 else -1
  let w : ι × Bool → ℝ := fun (j,l) =>
    (2 - 3 * r l * s j) * (1 - r l * s j) ^ 2
  let z : ι → Bool → ℝ := fun j l => r l / (1 - r l * s j)
  let y := fun j l i => x i + ((s i : ℂ) * (z j l : ℂ)) • x j
  let P : ι × Bool → ι → Matrix (Fin 3) (Fin 3) ℂ := fun (j,l) i =>
    if i = j then 0 else vecMulVec (star (y j l i)) (y j l i)
  have hg := completed_gram hn x s ht hs hz
  have hsmall (j : ι) (l : Bool) : r l * s j < 2 / 3 := by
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
    exact mul_nonneg (by linarith [hsmall j l] : 0 ≤ 2 - 3 * r l * s j) (sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, (4 + 16 * s j ^ 2) := by
        refine sum_congr rfl fun j _ => ?_
        simp [w, r]
        ring
      _ = 32 := by
        rw [sum_add_distrib, ← mul_sum, hs]
        norm_num [hn]
  · rintro ⟨j, l⟩
    exact omit_pvm hn j (y j l) (corrected_gram x s hg j (z j l) (root j l))
  · intro i a b
    rw [Fintype.sum_prod_type, ← sum_corrections hn x s ht hs hz i a b]
    exact sum_congr rfl fun j _ => two_signs x s j i a b (hden j true) (hden j false)

private lemma visibility_bounds : 0 < c ∧ c ≤ 35 / 44 := by
  let z := Real.cos (Real.pi / 9)
  have hpi := Real.pi_pos
  have hp : 0 < z := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have he : 4 * z ^ 3 - 3 * z = 1 / 2 := by
    unfold z
    rw [← Real.cos_three_mul, show 3 * (Real.pi / 9) = Real.pi / 3 by ring,
      Real.cos_pi_div_three]
  change 0 < (1 + 4 * z) / 6 ∧ (1 + 4 * z) / 6 ≤ 35 / 44
  refine ⟨by linarith, ?_⟩
  by_contra! h
  have hlo : 83 / 88 < z := by linarith
  have hp' : 0 < 4 * z ^ 2 - 3 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hlo) hp', mul_self_le_mul_self
    (show (0 : ℝ) ≤ 83 / 88 by norm_num) hlo.le]

private lemma residual_nonneg (p : ℝ) (hp : p ≤ 3 / 8) :
    0 ≤ (1 - c) * ((1 - p) / 3) - c / 7 * p := by
  obtain ⟨hl, hu⟩ := visibility_bounds
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 7 - 4 * c by linarith)]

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
    (ht : ∑ i, A i = 1) (hb : ∀ i, 5 / 8 ≤ (A i).trace.re) :
    (fun i => (c : ℂ) • A i +
      ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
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
  have hb' (i : ι) : s i ^ 2 ≤ 3 / 8 := by
    have h := hb i
    rw [htr, Complex.ofReal_re] at h
    linarith
  obtain ⟨w, P, hw, hsum, hp, hP⟩ := eight_bases hn x s hframe hs hz hb'
  let d := fun i => (1 - c) * ((1 - s i ^ 2) / 3) - c / 7 * s i ^ 2
  have hc := visibility_bounds.1
  refine scalar_completion (fun k => c / 28 * w k) P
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

/-- Draw a label independently for each basis vector. -/
private lemma product_marginal {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Fin 3 → ι → ℝ) (hs : ∀ k, ∑ i, p k i = 1) (a : Fin 3) (i : ι) :
    ∑ f : Fin 3 → ι, (if f a = i then ∏ k, p k (f k) else 0) = p a i := by
  let q := fun k j => p k j * (if k = a then (if j = i then 1 else 0) else 1)
  have he (k) : ∑ j, q k j = if k = a then p a i else 1 := by
    by_cases h : k = a
    · simp [q, h]
    · simp [q, h, hs]
  calc
    _ = ∑ f : Fin 3 → ι, ∏ k, q k (f k) := by
      refine sum_congr rfl fun f _ => ?_
      simp only [q, prod_mul_distrib]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp [he]

private lemma diagonal_total {ι : Type} [Fintype ι] (p : Fin 3 → ι → ℝ)
    (hs : ∀ a, ∑ i, p a i = 1) :
    ∑ i, diagonal (fun k => (p k i : ℂ)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.sum_apply, ← Complex.ofReal_sum, hs]
  · simp [Matrix.sum_apply, h]

private lemma stochastic_basis {ι : Type} [Fintype ι]
    (U : unitary (Matrix (Fin 3) (Fin 3) ℂ))
    (p : Fin 3 → ι → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hs : ∀ k, ∑ i, p k i = 1) :
    (fun i => Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))) ∈
    convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let L := Unitary.conjStarAlgAut ℂ _ U
  let w := fun f : Fin 3 → ι => ∏ k, p k (f k)
  let D := fun (f : Fin 3 → ι) (i : ι) =>
    diagonal fun a => if f a = i then (1 : ℂ) else 0
  refine mem_convexHull_of_exists_fintype w (fun f i => L (D f i))
    (fun f => prod_nonneg fun k _ => hp k _) ?_ ?_ ?_
  · unfold w
    rw [← Fintype.prod_sum]
    simp [hs]
  · intro f
    refine ⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_, ?_⟩
    · change star (L (D f i)) = L (D f i)
      rw [← map_star]
      congr 1
      ext a b
      by_cases h : a = b
      · subst b
        by_cases hi : f a = i <;> simp [D, hi]
      · simp [D, h, Ne.symm h]
    · rw [← map_mul]
      congr 1
      ext a b
      by_cases h : a = b
      · subst b
        by_cases hi : f a = i <;> simp [D, hi]
      · simp [D, h]
    · rw [← map_mul, ← map_zero L]
      congr 1
      ext a b
      by_cases h : a = b
      · subst b
        by_cases hi : f a = i
        · simp [D, hi, hij]
        · simp [D, hi]
      · simp [D, h]
    · rw [← map_sum, ← map_one L]
      congr 1
      ext a b
      by_cases h : a = b
      · subst b
        simp [D, Matrix.sum_apply]
      · simp [D, Matrix.sum_apply, h]
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, real_action, ← map_smul, ← map_sum]
    change L (∑ f, (w f : ℂ) • D f i) = L (diagonal fun k => (p k i : ℂ))
    congr 1
    ext a b
    by_cases h : a = b
    · subst b
      simpa [w, D, Matrix.sum_apply, Matrix.smul_apply, apply_ite Complex.ofReal] using
        congrArg Complex.ofReal (product_marginal p hs a i)
    · simp [D, Matrix.sum_apply, h]

private lemma binary_postprocess {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) (j : ι)
    (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : T.PosSemidef) (hle : (1 - T).PosSemidef) :
    (fun i => (if j = i then T else 0) + t i • (1 - T)) ∈
    convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i k, i ≠ k → Q i * Q k = 0) ∧ ∑ i, Q i = 1} := by
  let u := hT.isHermitian.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℂ _ u
  let d := hT.isHermitian.eigenvalues
  let D : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun a => (d a : ℂ)
  have he : L D = T := hT.isHermitian.spectral_theorem.symm
  have hd : (1 - D).PosSemidef := by
    rw [← he, ← map_one L, ← map_sub] at hle
    simpa [L, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff] using hle
  have hmax (a : Fin 3) : 0 ≤ 1 - d a := by
    have h : 0 ≤ (1 - D) a a := hd.diag_nonneg
    simpa [D] using (Complex.nonneg_iff.mp h).1
  let p := fun a i => (if j = i then d a else 0) + t i * (1 - d a)
  have hp (a i) : 0 ≤ p a i := by
    refine add_nonneg ?_ (mul_nonneg (ht i) (hmax a))
    split
    · exact hT.eigenvalues_nonneg a
    · exact le_rfl
  have hp' (a) : ∑ i, p a i = 1 := by
    simp [p, sum_add_distrib, ← sum_mul, hs]
  have h := stochastic_basis u p hp hp'
  convert h using 1
  funext i
  change _ = L _
  rw [← he, ← map_one L, ← map_sub, real_action, ← map_smul]
  by_cases hji : j = i
  · rw [if_pos hji, ← map_add]
    congr 1
    ext a b
    by_cases h : a = b
    · subst b
      simp [D, p, hji]
    · simp [D, h]
  · rw [if_neg hji, zero_add]
    congr 1
    ext a b
    by_cases h : a = b
    · subst b
      simp [D, p, hji]
    · simp [D, h]

/-- The mean of the binary effects is I/2. After failure, sample a label
with distribution t. This puts exactly half the mass back on each label
relative to its prescribed weight. -/
private lemma correction {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    (T : ι → Matrix (Fin 3) (Fin 3) ℂ) (hp : ∀ i, (T i).PosSemidef)
    (hu : ∀ i, (1 - T i).PosSemidef)
    (hmean : ∑ i, t i • T i = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :
    (fun i => t i • T i + (t i / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
    convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i k, i ≠ k → Q i * Q k = 0) ∧ ∑ i, Q i = 1} := by
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
    (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
    (∀ i k, i ≠ k → Q i * Q k = 0) ∧ ∑ i, Q i = 1}
  let Y := fun j i => (if j = i then T j else 0) + t i • (1 - T j)
  have hY : ∀ j, Y j ∈ convexHull ℝ S :=
    fun j => binary_postprocess t ht hs j (T j) (hp j) (hu j)
  have h : (∑ j, t j • Y j) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun j _ => ht j) hs (fun j _ => hY j)
  have hf : ∑ j, t j • (1 - T j) = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp only [smul_sub, sum_sub_distrib, hmean, ← sum_smul, hs, one_smul]
    module
  convert h using 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Y, smul_add, sum_add_distrib]
  rw [sum_eq_single i]
  · simp only [if_true]
    congr 1
    calc
      _ = t i • ∑ j, t j • (1 - T j) := by rw [hf, smul_smul, ← div_eq_mul_one_div]
      _ = _ := by
        rw [Finset.smul_sum]
        exact sum_congr rfl fun j _ => smul_comm _ _ _
  · intro j _ hji
    simp [hji]
  · simp

/-- A sufficient test for any number of outcomes. The reference effects B
are diagonal in one basis. Each signed deviation must fit inside the
scalar allowance for its own outcome. -/
private lemma near_basis {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (hs : ∑ i, A i = 1) (hi : LinearIndependent ℝ A)
    (U : unitary (Matrix (Fin 3) (Fin 3) ℂ))
    (p : Fin 3 → ι → ℝ) (hp : ∀ k i, 0 ≤ p k i) (hn : ∀ k, ∑ i, p k i = 1)
    (hclose : ∀ i,
      let B := Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))
      let R := ((A i).trace.re / 3 / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      let D := (c / (1 - c)) • (A i - B)
      (R + D).PosSemidef ∧ (R - D).PosSemidef) :
    (fun i => (c : ℂ) • A i +
      ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
        (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
        (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let t := fun i => (A i).trace.re / 3
  let B := fun i => Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))
  let R := fun i => (t i / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let D := fun i => (c / (1 - c)) • (A i - B i)
  have hps (i) : (A i).PosSemidef := by
    obtain ⟨v, he⟩ := hv i
    rw [he]
    exact posSemidef_vecMulVec_star_self _
  have htr (i) : ((t i : ℝ) : ℂ) = (A i).trace / 3 := by
    have h := (Complex.nonneg_iff.mp (hps i).trace_nonneg).2
    have hr : ((A i).trace.re : ℂ) = (A i).trace :=
      Complex.ext (by simp) (by simpa using h)
    unfold t
    rw [Complex.ofReal_div, hr]
    norm_num
  have ht (i) : 0 < t i := by
    have h0 : 0 ≤ t i :=
      div_nonneg (Complex.nonneg_iff.mp (hps i).trace_nonneg).1 (by norm_num)
    refine lt_of_le_of_ne h0 ?_
    intro h
    have he := htr i
    rw [← h, Complex.ofReal_zero, eq_div_iff (by norm_num : (3 : ℂ) ≠ 0), zero_mul] at he
    exact hi.ne_zero i ((hps i).trace_eq_zero_iff.mp he.symm)
  have ht1 : ∑ i, t i = 1 := by
    unfold t
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, hs]
    norm_num
  have hB : ∑ i, B i = 1 := by
    unfold B
    rw [← map_sum, diagonal_total p hn, map_one]
  let T := fun i => (t i)⁻¹ • (R i + D i)
  have hT (i) : (T i).PosSemidef :=
    (hclose i).1.smul (inv_nonneg.mpr (ht i).le)
  have hU (i) : (1 - T i).PosSemidef := by
    have h : 1 - T i = (t i)⁻¹ • (R i - D i) := by
      unfold T R
      rw [smul_sub, smul_add, smul_smul,
        show (t i)⁻¹ * (t i / 2) = 1 / 2 by field_simp [(ht i).ne']]
      module
    rw [h]
    exact (hclose i).2.smul (inv_nonneg.mpr (ht i).le)
  have he (i) : t i • T i = R i + D i := smul_inv_smul₀ (ht i).ne' _
  have hmean : ∑ i, t i • T i = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp only [he, R, D, sum_add_distrib, ← sum_smul, ← Finset.sum_div,
      ht1, ← Finset.smul_sum, sum_sub_distrib, hs, hB, sub_self, smul_zero, add_zero]
  have hX := correction t (fun i => (ht i).le) ht1 T hT hU hmean
  have hY := stochastic_basis U p hp hn
  obtain ⟨hc, hc'⟩ := visibility_bounds
  have hl : 0 < 1 - c := by linarith
  have hm := convex_convexHull ℝ _ hY hX hc.le hl.le (by ring)
  convert hm using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, he, ← htr, ← real_action]
  change c • A i + (1 - c) • (t i • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
    c • B i + (1 - c) • (R i + D i + R i)
  unfold R D
  rw [smul_add, smul_add, smul_smul (1 - c) (c / (1 - c)),
    mul_div_cancel₀ _ hl.ne']
  module

/-- Four outcomes with a small effect and no common basis that passes
the two positive semidefinite tests for every effect. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 4 →
    ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∃ i, (A i).trace.re < 5 / 8) →
      ¬ (∃ (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) (p : Fin 3 → ι → ℝ),
        (∀ k i, 0 ≤ p k i) ∧ (∀ k, ∑ i, p k i = 1) ∧ ∀ i,
          let B := Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))
          let R := ((A i).trace.re / 3 / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          let D := (c / (1 - c)) • (A i - B)
          (R + D).PosSemidef ∧ (R - D).PosSemidef) →
      (fun i => (c : ℂ) • A i +
        ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
        convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
          (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}

/-- Five to eight outcomes outside the same common-basis criterion. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], 5 ≤ Fintype.card ι → Fintype.card ι ≤ 8 →
    ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      ¬ (∃ (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) (p : Fin 3 → ι → ℝ),
        (∀ k i, 0 ≤ p k i) ∧ (∀ k, ∑ i, p k i = 1) ∧ ∀ i,
          let B := Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))
          let R := ((A i).trace.re / 3 / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          let D := (c / (1 - c)) • (A i - B)
          (R + D).PosSemidef ∧ (R - D).PosSemidef) →
      (fun i => (c : ℂ) • A i +
        ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
        convexHull ℝ {P : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (P i)ᴴ = P i ∧ P i * P i = P i) ∧
          (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1}

theorem main : H1 → H2 → OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1.H1 := by
  intro h₁ h₂ ι _ hlo hhi A hv hs hi
  by_cases h : (∃ (U : unitary (Matrix (Fin 3) (Fin 3) ℂ)) (p : Fin 3 → ι → ℝ),
        (∀ k i, 0 ≤ p k i) ∧ (∀ k, ∑ i, p k i = 1) ∧ ∀ i,
          let B := Unitary.conjStarAlgAut ℂ _ U (diagonal fun k => (p k i : ℂ))
          let R := ((A i).trace.re / 3 / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          let D := (c / (1 - c)) • (A i - B)
          (R + D).PosSemidef ∧ (R - D).PosSemidef)
  · obtain ⟨U, p, hp, hn, hclose⟩ := h
    exact near_basis A hv hs hi U p hp hn hclose
  by_cases hfour : Fintype.card ι = 4
  · by_cases hsmall : ∃ i, (A i).trace.re < 5 / 8
    · exact h₁ ι hfour A hv hs hi hsmall h
    push Not at hsmall
    exact balanced_four hfour A hv hs hsmall
  exact h₂ ι (by omega) hhi A hv hs hi h

end OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1
