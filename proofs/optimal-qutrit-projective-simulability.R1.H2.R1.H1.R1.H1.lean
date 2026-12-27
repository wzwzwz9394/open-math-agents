import OMAReductions.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1

/-!
# Projective simulation for four qutrit outcomes

Credit: @pavel-voronin

The balanced case and its private helpers below are from our parent reduction
optimal-qutrit-projective-simulability.R1.H2.R1.H1.R1.

For a small effect, change its trace to 16/25. The other three vectors
change only along that effect. A quadratic identity relates the two frames
and two orthonormal bases. The noise pays for the negative coefficient
by relabelling one of the bases. Three positive trace deficits grow up to
a fixed threshold, so the iteration must reach the balanced case.
-/

namespace QutritFour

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


private def sharp (ι : Type) [Fintype ι] : Set (ι → Matrix (Fin 3) (Fin 3) ℂ) :=
  {Q | (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
    (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}

private def sim {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (fun i => (c : ℂ) • A i +
    ((1 - c : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ (sharp ι)

/-- These are the first and second moments of the three interpolation nodes. -/
private lemma moments (a m g : ℝ) (hm : m = (1 - a ^ 2) * 25 / 16)
    (hg : (5 * a + 3) * g = 1 - a) :
    m * (a - 3 / 5) + (1 - m) * ((1 + g) * (a - 1) - g * (a + 1)) = 0 ∧
    m * (a - 3 / 5) ^ 2 + (1 - m) * ((1 + g) * (a - 1) ^ 2 - g * (a + 1) ^ 2) = 0 := by
  rw [hm]
  constructor
  · linear_combination -(5 * a - 3) / 8 * hg
  · linear_combination -a * (5 * a - 3) / 4 * hg

private lemma interpolate (u v : Fin 3 → ℂ) (a m g : ℝ)
    (hm : m = (1 - a ^ 2) * 25 / 16) (hg : (5 * a + 3) * g = 1 - a) :
    let F := fun z : ℝ =>
      vecMulVec (star (u + (z : ℂ) • v)) (u + (z : ℂ) • v)
    vecMulVec (star u) u =
      m • F (a - 3 / 5) + (1 - m) • ((1 + g) • F (a - 1) - g • F (a + 1)) := by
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
    P ∈ sharp ι ∧ P j = 0 ∧ ∀ i, i ≠ j → (P i).trace = 1 := by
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
    (ht : ∑ i, A i = 1) (hp : P ∈ sharp ι) (hq : Q ∈ sharp ι)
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

private lemma permute {ι : Type} [Fintype ι] (Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hQ : Q ∈ sharp ι)
    (e : Equiv.Perm ι) : (fun i => Q (e i)) ∈ sharp ι :=
  ⟨fun i => hQ.1 (e i), fun i k h => hQ.2.1 (e i) (e k) (e.injective.ne h),
    (Equiv.sum_comp e Q).trans hQ.2.2⟩

/-- Cycle the three labels other than j, in both directions. -/
private lemma rotations {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (j : ι) (Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hQ : Q ∈ sharp ι) (hz : Q j = 0) :
    ∃ R S : ι → Matrix (Fin 3) (Fin 3) ℂ, R ∈ sharp ι ∧ S ∈ sharp ι ∧ R j = 0 ∧ S j = 0 ∧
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
    (A B P Q : ι → Matrix (Fin 3) (Fin 3) ℂ) (hp : P ∈ sharp ι) (hq : Q ∈ sharp ι)
    (hpj : P j = 0) (hqj : Q j = 0)
    (hpt : ∀ i, i ≠ j → (P i).trace = 1) (hqt : ∀ i, i ≠ j → (Q i).trace = 1)
    (m g : ℝ) (hm : 0 < m) (hm' : m ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1 / 15)
    (hc : ∀ i, A i = m • B i + (1 - m) • ((1 + g) • P i - g • Q i))
    (hb : sim B) : sim A := by
  obtain ⟨R, S, hr, hs, hrj, hsj, hsum⟩ := rotations hn j Q hq hqj
  let d := (1 - c) / 3
  have ⟨h₁, h₂⟩ := visibility_bounds
  have hd : 0 ≤ d := by unfold d; linarith
  have hq' : 0 ≤ d - c * g := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left hg' h₁.le]
  let Z := fun i => (c * (1 + g)) • P i + (d - c * g) • Q i + d • R i + d • S i
  have hZ : Z ∈ convexHull ℝ (sharp ι) := by
    refine mem_convexHull_of_exists_fintype
      (![c * (1 + g), d - c * g, d, d] : Fin 4 → ℝ)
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
    { toFun := fun A => (c : ℂ) • A +
        ((1 - c : ℝ) : ℂ) • ((A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      map_add' := by
        intro A B
        simp only [trace_add, add_div, add_smul, smul_add]
        abel
      map_smul' := by
        intro r A
        simp only [RingHom.id_apply, real_action, trace_smul, smul_eq_mul]
        rw [mul_div_assoc, mul_smul, smul_add, smul_comm (c : ℂ),
          smul_comm ((1 - c : ℝ) : ℂ) (r : ℂ)] }
  change (fun i => D (A i)) ∈ convexHull ℝ (sharp ι)
  have he : (fun i => D (A i)) = m • (fun i => D (B i)) + (1 - m) • Z := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hc, map_add, map_sub, map_smul]
    by_cases hi : i = j
    · simp [hi, Z, hpj, hqj, hrj, hsj]
    have hp' : D (P i) = c • P i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hpt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    have hq'' : D (Q i) = c • Q i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hqt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    rw [hp', hq'', ← hsum i hi]
    unfold Z
    module
  rw [he]
  exact (convex_convexHull ℝ (sharp ι)) hb hZ hm.le (sub_nonneg.mpr hm') (by ring)

/-- Move the small effect j to trace 16/25. Away from j the old trace
deficits equal m times the new deficits, with m uniformly less than 1. -/
private lemma improve {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : Fintype.card ι = 4) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (x : ι → Fin 3 → ℂ) (s : ι → ℝ)
    (hx : ∀ i, A i = vecMulVec (star (x i)) (x i))
    (hg : ∀ i j, x i ⬝ᵥ star (x j) = (if i = j then 1 else 0) - (s i : ℂ) * s j)
    (ht : ∑ i, A i = 1) (j : ι) (hj : 3 / 8 < s j ^ 2)
    (hj' : s j ^ 2 < 1) (hs : 0 ≤ s j) :
    ∃ (B : ι → Matrix (Fin 3) (Fin 3) ℂ) (m : ℝ),
      (∀ i, ∃ v : Fin 3 → ℂ, B i = vecMulVec (star v) v) ∧ ∑ i, B i = 1 ∧
      0 < m ∧ m ≤ 125 / 128 ∧ 1 - (B j).trace.re = 9 / 25 ∧
      (∀ i, i ≠ j → 1 - (A i).trace.re = m * (1 - (B i).trace.re)) ∧
      (sim B → sim A) := by
  let a := s j
  let m := (1 - a ^ 2) * 25 / 16
  let g := (1 - a) / (5 * a + 3)
  have ha : 3 / 5 < a := by unfold a; nlinarith
  have ha' : a < 1 := by unfold a; nlinarith
  have hm : 0 < m := by unfold m a; linarith
  have hm' : m ≤ 125 / 128 := by unfold m a; linarith
  have hden : 0 < 5 * a + 3 := by linarith
  have hg₁ : 0 ≤ g := div_nonneg (by linarith) hden.le
  have hg₂ : g ≤ 1 / 15 := (div_le_iff₀ hden).mpr (by linarith)
  have hg₃ : (5 * a + 3) * g = 1 - a := mul_div_cancel₀ _ hden.ne'
  let v := fun i => ((s i : ℂ) / ((1 - a ^ 2 : ℝ) : ℂ)) • x j
  let y := fun (z : ℝ) i => x i + ((a + z : ℝ) : ℂ) • v i
  let F := fun (z : ℝ) i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else
    vecMulVec (star (y z i)) (y z i)
  have hp : F (-1) ∈ sharp ι ∧ F (-1) j = 0 ∧ ∀ i, i ≠ j → (F (-1) i).trace = 1 :=
    basis_at hn x s hg j (sub_pos.mpr hj') (-1) (by norm_num)
  have hq : F 1 ∈ sharp ι ∧ F 1 j = 0 ∧ ∀ i, i ≠ j → (F 1 i).trace = 1 :=
    basis_at hn x s hg j (sub_pos.mpr hj') 1 (by norm_num)
  let k := Real.sqrt (1 / m)
  have hk : m * k ^ 2 = 1 := by
    rw [show k ^ 2 = 1 / m from Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hm.ne'
  let u := fun i => if i = j then (k : ℂ) • x j else y (-(3 / 5)) i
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
  apply (mul_left_cancel₀ hm.ne' : ∀ {b c : ℝ}, m * b = m * c → b = c)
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
    (hl : ∀ i ∈ T, (9 / 25 : ℝ) * (125 / 128) ^ n ≤ 1 - (A i).trace.re) :
    sim A := by
  classical
  induction n generalizing A with
  | zero =>
    obtain ⟨x, s, hx, _, hs, hz⟩ := real_relation hn A hv
    have hg := completed_gram hn x s (by simpa only [hx] using ht) hs hz
    have hlo : ∑ _i ∈ T, (9 / 25 : ℝ) ≤ ∑ i, s i ^ 2 := by
      refine (sum_le_sum (s := T) (g := fun i => s i ^ 2) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _))
      intro i hi
      simpa only [pow_zero, mul_one, deficit A x s hx hg i] using hl i hi
    rw [hs, sum_const, nsmul_eq_mul] at hlo
    have hcard : (3 : ℝ) ≤ T.card := by exact_mod_cast hT
    linarith
  | succ n ih =>
    by_cases hb : ∀ i, 5 / 8 ≤ (A i).trace.re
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
      rw [pow_succ, ← mul_assoc (9 / 25 : ℝ), mul_comm m]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)

private lemma four {ι : Type} [Fintype ι] (hn : Fintype.card ι = 4)
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∀ i, ∃ v : Fin 3 → ℂ, A i = vecMulVec (star v) v)
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) : sim A := by
  classical
  obtain ⟨x, s, hx, _, hs, hz⟩ := real_relation hn A hv
  have hg := completed_gram hn x s (by simpa only [hx] using ht) hs hz
  let T := univ.filter fun i => s i ≠ 0
  have hT : 3 ≤ T.card := support hn A x s hx hs hz hi
  obtain ⟨k, hk, hm⟩ := exists_min_image T (fun i => s i ^ 2)
    (card_pos.mp (by omega))
  have hp : 0 < s k ^ 2 := sq_pos_of_ne_zero (mem_filter.mp hk).2
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hp (show (125 / 128 : ℝ) < 1 by norm_num)
  refine iterate hn T hT n A hv ht ?_
  intro i h
  rw [deficit A x s hx hg]
  exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans
    (hn'.le.trans (hm i h))

end QutritFour

theorem OMA.solution : OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1.H1 := by
  intro ι _ hn A hv ht hi _ _
  exact QutritFour.four hn A hv ht hi
