import OMAReductions.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1

/-!
# Removing small outcomes of rank-one qutrit measurements

Credit: @pavel-voronin

A small trace can be raised to 79/1600. Two other measurements have
one fewer outcome. One of them has a negative coefficient. A binary
test simulates it at visibility -1/3. A reserve of 1/2000 per removed
outcome suffices. Treat each label at most once to obtain a uniform
lower bound on all traces.

The lemma four_significant needs none of H1 to H4. With 4+k labels,
it suffices that k traces are at most 1/(10000+k). Delete one such
label instead of raising its trace. Simulate the error with binary
tests in the plane orthogonal to that effect.

The remaining hypotheses cover each size from five to eight separately.
All traces are at least 1/30. The requested visibility is c plus 1/2000
for each label short of eight. These margins are hypotheses.

The four-output base case adapts our proof in #382748 to visibility
35/44. The outer-product and relabelling arguments use our earlier
reductions #382468 and #382637.
-/

namespace OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1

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


private lemma residual_nonneg (p : ℝ) (hp : p ≤ 3 / 8) :
    0 ≤ (1 - ((35 : ℝ) / 44)) * ((1 - p) / 3) - ((35 : ℝ) / 44) / 7 * p := by
  obtain ⟨hl, hu⟩ := (show 0 < ((35 : ℝ) / 44) ∧ ((35 : ℝ) / 44) ≤ 35 / 44 by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 7 - 4 * ((35 : ℝ) / 44) by linarith)]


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
    (fun i => (((35 : ℝ) / 44) : ℂ) • A i +
      ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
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
  let d := fun i => (1 - ((35 : ℝ) / 44)) * ((1 - s i ^ 2) / 3) - ((35 : ℝ) / 44) / 7 * s i ^ 2
  have hc := (show 0 < ((35 : ℝ) / 44) ∧ ((35 : ℝ) / 44) ≤ 35 / 44 by norm_num).1
  refine scalar_completion (fun k => ((35 : ℝ) / 44) / 28 * w k) P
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
    (m g : ℝ) (hm : 0 < m) (hm' : m ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1 / 15)
    (hc : ∀ i, A i = m • B i + (1 - m) • ((1 + g) • P i - g • Q i))
    (hb : (fun i => (((35 : ℝ) / 44) : ℂ) • B i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((B i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) : (fun i => (((35 : ℝ) / 44) : ℂ) • A i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  obtain ⟨R, S, hr, hs, hrj, hsj, hsum⟩ := rotations hn j Q hq hqj
  let d := (1 - ((35 : ℝ) / 44)) / 3
  have ⟨h₁, h₂⟩ := (show 0 < ((35 : ℝ) / 44) ∧ ((35 : ℝ) / 44) ≤ 35 / 44 by norm_num)
  have hd : 0 ≤ d := by unfold d; linarith
  have hq' : 0 ≤ d - ((35 : ℝ) / 44) * g := by
    unfold d
    nlinarith [mul_le_mul_of_nonneg_left hg' h₁.le]
  let Z := fun i => (((35 : ℝ) / 44) * (1 + g)) • P i + (d - ((35 : ℝ) / 44) * g) • Q i + d • R i + d • S i
  have hZ : Z ∈ convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
    refine mem_convexHull_of_exists_fintype
      (![((35 : ℝ) / 44) * (1 + g), d - ((35 : ℝ) / 44) * g, d, d] : Fin 4 → ℝ)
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
    { toFun := fun A => (((35 : ℝ) / 44) : ℂ) • A +
        ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • ((A.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      map_add' := by
        intro A B
        simp only [trace_add, add_div, add_smul, smul_add]
        abel
      map_smul' := by
        intro r A
        simp only [RingHom.id_apply, real_action, trace_smul, smul_eq_mul]
        rw [mul_div_assoc, mul_smul, smul_add, smul_comm (((35 : ℝ) / 44) : ℂ),
          smul_comm ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) (r : ℂ)] }
  change (fun i => D (A i)) ∈ convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
  have he : (fun i => D (A i)) = m • (fun i => D (B i)) + (1 - m) • Z := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, hc, map_add, map_sub, map_smul]
    by_cases hi : i = j
    · simp [hi, Z, hpj, hqj, hrj, hsj]
    have hp' : D (P i) = ((35 : ℝ) / 44) • P i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hpt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    have hq'' : D (Q i) = ((35 : ℝ) / 44) • Q i + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hqt i hi, d, real_action,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul, div_eq_mul_inv, one_mul]
    rw [hp', hq'', ← hsum i hi]
    unfold Z
    module
  rw [he]
  exact (convex_convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) hb hZ hm.le (sub_nonneg.mpr hm') (by ring)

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
      ((fun i => (((35 : ℝ) / 44) : ℂ) • B i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((B i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) → (fun i => (((35 : ℝ) / 44) : ℂ) • A i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})) := by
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
    (hl : ∀ i ∈ T, (9 / 25 : ℝ) * (125 / 128) ^ n ≤ 1 - (A i).trace.re) :
    (fun i => (((35 : ℝ) / 44) : ℂ) • A i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
    convexHull ℝ ({Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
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
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) : (fun i => (((35 : ℝ) / 44) : ℂ) • A i +
    ((1 - ((35 : ℝ) / 44) : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∈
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
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hp (show (125 / 128 : ℝ) < 1 by norm_num)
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

private lemma noisy_eq {ι : Type} (v : ℝ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) :
    (fun i => (v : ℂ) • A i + ((1 - v : ℝ) : ℂ) • (((A i).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) =
    (fun i => v • A i + ((1 - v) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  funext i
  rw [real_action v, real_action ((1 - v) * _ / 3), smul_smul, Complex.ofReal_div,
    Complex.ofReal_mul, (proj (A i) (hv i)).2.1, Complex.ofReal_ofNat, mul_div_assoc]

/-- Test the complement of a normalized effect. On failure, draw a fresh
label with probability proportional to its trace. -/
private lemma negative {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) :
    (fun i => ((-1 / 3 : ℝ)) • A i +
        ((1 - ((-1 / 3 : ℝ))) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  let t := fun i => (A i).trace.re / 3
  let J := fun i => (A i).trace.re⁻¹ • A i
  have hu (i) : 0 ≤ t i := div_nonneg (proj _ (hv i)).1 (by norm_num)
  have hs : ∑ i, t i = 1 := by
    unfold t
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ht]
    norm_num
  have he (i) : t i • J i = (1 / 3 : ℝ) • A i := by
    rw [show t i = 1 / 3 * (A i).trace.re by unfold t; ring, mul_smul]
    exact congrArg (fun B : Matrix (Fin 3) (Fin 3) ℂ => (1 / 3 : ℝ) • B) (proj _ (hv i)).2.2.2.2
  let P := fun (j : ι × ι) (i : ι) =>
    (if j.1 = i then 1 - J j.1 else 0) + (if j.2 = i then J j.1 else 0)
  have hp (j : ι × ι) : P j ∈ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
    have hh : (J j.1)ᴴ = J j.1 := (proj _ (hv j.1)).2.2.1
    have hj : J j.1 * J j.1 = J j.1 := (proj _ (hv j.1)).2.2.2.1
    unfold P
    generalize J j.1 = E at hh hj ⊢
    refine ⟨fun i => ?_, fun i k hik => ?_, ?_⟩
    · by_cases h : j.1 = i <;> by_cases g : j.2 = i <;>
        simp [h, g, sub_mul, mul_sub, hh, hj]
    · by_cases h : j.1 = i
      · by_cases g : j.2 = i
        · simp [h, g, hik]
        · by_cases g' : j.2 = k <;> simp [h, hik, hik.symm, g, g', sub_mul, hj]
      · by_cases g : j.2 = i
        · by_cases h' : j.1 = k <;> simp [h, h', g, hik, hik.symm, mul_sub, hj]
        · simp [h, g]
    · simp [sum_add_distrib]
  refine mem_convexHull_of_exists_fintype (fun j : ι × ι => t j.1 * t j.2) P
    (fun j => mul_nonneg (hu _) (hu _)) ?_ hp ?_
  · simp [Fintype.sum_prod_type, ← mul_sum, hs]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, P, smul_add,
    sum_add_distrib, ← sum_smul, ← mul_sum, hs, mul_one]
  simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true, mul_smul]
  have hf : ∑ j, t j • t i • J j = t i • (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp_rw [smul_comm (t _) (t i), he]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ht]
  rw [hf, smul_sub, he]
  unfold t
  module

private lemma isotropic {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) :
    (fun i => ((0 : ℝ)) • A i +
        ((1 - ((0 : ℝ))) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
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

private lemma attenuate {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (u v : ℝ)
    (hu : 0 < u) (hv' : 0 ≤ v) (hle : v ≤ u)
    (hs : (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => (v) • A i +
        ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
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

private lemma pay {ι : Type} [Fintype ι] (P Q : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, Q i = vecMulVec (star x) x)) (ht : ∑ i, Q i = 1)
    (he : ∀ i, (Q i).trace.re = (P i).trace.re)
    (u v g : ℝ) (hu : 0 < u) (hv' : 0 < v) (hvu : u = v + 1 / 2000)
    (hu' : u ≤ 4 / 5) (hg : 0 ≤ g) (hg' : g ≤ 1 / 6000)
    (hp : (fun i => (u) • P i + ((1 - (u)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    let Z := fun i => (1 + g) • P i - g • Q i
    (fun i => (v) • Z i + ((1 - (v)) * (Z i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  intro Z
  let r := v * (1 + g) / u
  let s := 3 * v * g
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hr' : r * u = v * (1 + g) := div_mul_cancel₀ _ hu.ne'
  have hs' : 0 ≤ 1 - r - s := by
    have hx : v * g ≤ 4 / 5 * (1 / 6000) :=
      mul_le_mul (by linarith) hg' hg (by norm_num)
    have hy := mul_le_mul_of_nonneg_left hu' (mul_nonneg hv'.le hg)
    unfold s
    apply le_of_mul_le_mul_right _ hu
    nlinarith
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let D := fun (w : ℝ) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) i => w • A i +
        ((1 - w) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let W : Fin 3 → ℝ := ![r, s, 1 - r - s]
  let F : Fin 3 → ι → Matrix (Fin 3) (Fin 3) ℂ := ![D u P, D (-1 / 3) Q, D 0 Q]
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
    · exact negative Q hv ht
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
  change D v Z i = r • D u P i + s • D (-1 / 3) Q i + (1 - r - s) • D 0 Q i
  simp only [D, hz, he]
  unfold Z s
  linear_combination (norm := module) (-hr') • P i + ((P i).trace.re / 3 * hr') • (1 : Matrix (Fin 3) (Fin 3) ℂ)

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
    (hb : b = 39 / 40) :
    ∃ m g : ℝ, 0 < m ∧ m ≤ 1 ∧ 0 ≤ g ∧ g ≤ 1 / 6000 ∧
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

private lemma lift_chord {ι : Type} [Fintype ι] (A B Z : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (v m : ℝ) (hm : 0 < m) (hm' : m ≤ 1)
    (hc : ∀ i, A i = m • B i + (1 - m) • Z i)
    (hb : (fun i => (v) • B i + ((1 - (v)) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (hz :
    (fun i => (v) • Z i + ((1 - (v)) * (Z i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => (v) • A i + ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  let D := fun (F : ι → Matrix (Fin 3) (Fin 3) ℂ) i => v • F i + ((1 - v) * (F i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have he : D A = m • D B + (1 - m) • D Z := by
    funext i
    simp only [D, Pi.add_apply, Pi.smul_apply, hc, trace_add, Complex.add_re, real_trace]
    module
  change D A ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  rw [he]
  exact (convex_convexHull ℝ _) hb hz hm.le (sub_nonneg.mpr hm') (by ring)

private lemma trace_bound (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (hv : ∃ x : Fin 3 → ℂ, A = vecMulVec (star x) x)
    (a b : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    b ^ 2 * (U a * A * U a).trace.re ≤ (U b * A * U b).trace.re := by
  intro U
  obtain ⟨t, ht, ht', he⟩ := axis_trace J hh hj A hv
  rw [he, he]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht'),
    mul_nonneg (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ha)) ht]

/-- A reflected version of the smaller frame has the same traces. -/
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

private lemma smaller {ι : Type} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (hn : Fintype.card ι = n + 1) (u : ℝ)
    (h : ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x)) (ht : ∑ i, P i = 1)
    (j : ι) (hp : P j = 0) (hi : LinearIndependent ℝ (fun i : {i // i ≠ j} => P i)) :
    (fun i => (u) • P i + ((1 - (u)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  have hc : Fintype.card {i // i ≠ j} = n := by
    simp [hn]
  refine extend_zero j _ (by simp [hp]) ?_
  exact h _ hc (fun i => P i) (fun i => hv _) ((omit_zero j P hp).trans ht) hi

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

/-- One small label can be raised while all other traces retain at least
1521/1600 of their previous values. -/
private lemma lift_small {ι : Type} [Fintype ι] (n : ℕ) (hn : Fintype.card ι = n + 1)
    (u v : ℝ) (hvu : u = v + 1 / 2000) (hv' : 0 < v) (hu' : u ≤ 4 / 5)
    (h : ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (A : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x)) (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A)
    (j : ι) (hsmall : (A j).trace.re < 79 / 1600) :
    ∃ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 ∧ LinearIndependent ℝ B ∧
      (B j).trace.re = 79 / 1600 ∧
      (∀ i, i ≠ j → (1521 / 1600 : ℝ) * (A i).trace.re ≤ (B i).trace.re) ∧
      (((fun i => (v) • B i + ((1 - (v)) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) → (fun i => (v) • A i +
        ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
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
  have hJ : J.trace.re = 1 := by
    unfold J
    rw [real_trace]
    exact inv_mul_cancel₀ ht'.ne'
  have hvJ : ∃ x : Fin 3 → ℂ, J = vecMulVec (star x) x := by
    obtain ⟨x, hx⟩ := hv j
    unfold J
    rw [hx]
    exact scale_outer _ (by positivity) _
  let a := Real.sqrt (1 - t)
  let b := (39 : ℝ) / 40
  have ha₂ : a ^ 2 = 1 - t := Real.sq_sqrt (by unfold t; linarith)
  have ha : 0 < a := Real.sqrt_pos.mpr (by unfold t; linarith)
  have ha' : a < 1 := by nlinarith
  have hb : 0 < b := by unfold b; norm_num
  have hb' : b < 1 := by unfold b; norm_num
  have hab : b < a := by
    change t < 79 / 1600 at hsmall
    unfold b
    nlinarith
  have haj : A j = (1 - a ^ 2) • J := by rw [ha₂, sub_sub_cancel, he]
  let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
  let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else U a⁻¹ * A i * U a⁻¹
  let Q := fun i => U (-1) * P i * U (-1)
  let B := fun i => U b * P i * U b + (if i = j then (1 - b ^ 2) • J else 0)
  obtain ⟨hpv, hpj, hpt, hpi, hap⟩ := whiten A hv ht hi j J hh hj a ha haj
  have hps : (fun i => (u) • P i + ((1 - (u)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := smaller n hn u h P hpv hpt j hpj hpi
  obtain ⟨hqv, hqt, hqp⟩ := reflected P hpv hpt J hh hj
  obtain ⟨hbv, hbt, hbj, hbp⟩ :=
    update_frame P hpv hpt j hpj J hh hj hvJ b (by unfold b; norm_num)
  have hbi := raise_independent A B P hi j J hh hj a b ha hb ha' hb' haj hbj hap hbp
  refine ⟨B, hbv, hbt, hbi, ?_, fun i hij => ?_, fun hbs => ?_⟩
  · change B j = _ at hbj
    rw [hbj, real_trace, hJ]
    unfold b
    norm_num
  · have hei : B i = U b * P i * U b := hbp i hij
    rw [hei, hap i hij]
    rw [show (1521 / 1600 : ℝ) = b ^ 2 by unfold b; norm_num]
    exact trace_bound J hh hj (P i) (hpv i) a b (by linarith)
      (by unfold b; norm_num)
  · obtain ⟨m, g, hm, hm', hg, hg', hma, hga⟩ := chord_data a b hab ha' rfl
    let Z := fun i => (1 + g) • P i - g • Q i
    have hz : (fun i => (v) • Z i + ((1 - (v)) * (Z i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} :=
      pay P Q hqv hqt hqp u v g (by linarith) hv' hvu hu' hg hg' hps
    refine lift_chord A B Z v m hm hm' (fun i => ?_) hbs hz
    by_cases hij : i = j
    · have hp0 : P j = 0 := hpj
      have hb0 : B j = (1 - b ^ 2) • J := hbj
      simp only [hij, haj, hb0, Z, Q, hp0, mul_zero, zero_mul, smul_zero, sub_zero,
        add_zero, smul_smul, hma]
    · have hei : B i = U b * P i * U b := hbp i hij
      rw [hei, hap i hij]
      exact interpolate_axis J (P i) a b m g hma hga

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

/-- Process the labels in a finite set once each. The exponent counts only
the steps after the label in question has been processed. -/
private lemma sweep {ι : Type} [Fintype ι] (n : ℕ) (hn : Fintype.card ι = n + 1)
    (u v : ℝ) (hvu : u = v + 1 / 2000) (hv' : 0 < v) (hu' : u ≤ 4 / 5)
    (h : ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (T : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℂ) (hv : (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x))
    (ht : ∑ i, A i = 1) (hi : LinearIndependent ℝ A) :
    ∃ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 ∧ LinearIndependent ℝ B ∧
      (∀ i ∈ T, (79 / 1600 : ℝ) * (1521 / 1600) ^ (T.card - 1) ≤ (B i).trace.re) ∧
      (((fun i => (v) • B i + ((1 - (v)) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) → (fun i => (v) • A i +
        ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨A, hv, ht, hi, by simp, id⟩
  | @insert j T hj ih =>
    obtain ⟨X, hx, hx', hxi, hl, hs⟩ := ih
    obtain ⟨B, hb, hb', hbi, hbj, hle, he⟩ :
        ∃ B : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 ∧ LinearIndependent ℝ B ∧
          79 / 1600 ≤ (B j).trace.re ∧
          (∀ i, i ≠ j → (1521 / 1600 : ℝ) * (X i).trace.re ≤ (B i).trace.re) ∧
          (((fun i => (v) • B i + ((1 - (v)) * (B i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) → (fun i => (v) • X i + ((1 - (v)) * (X i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) := by
      by_cases hsmall : (X j).trace.re < 79 / 1600
      · obtain ⟨B, hb, hb', hbi, hbj, hle, he⟩ :=
          lift_small n hn u v hvu hv' hu' h X hx hx' hxi j hsmall
        exact ⟨B, hb, hb', hbi, hbj.ge, hle, he⟩
      · refine ⟨X, hx, hx', hxi, le_of_not_gt hsmall, fun i _ => ?_, id⟩
        exact mul_le_of_le_one_left (proj _ (hx i)).1 (by norm_num)
    refine ⟨B, hb, hb', hbi, ?_, fun hB => hs (he hB)⟩
    intro i hi'
    rw [card_insert_of_notMem hj, Nat.add_sub_cancel]
    rcases mem_insert.mp hi' with rfl | hiT
    · exact le_trans (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))) hbj
    · have hij : i ≠ j := fun e => hj (e ▸ hiT)
      have hpos : 0 < T.card := card_pos.mpr ⟨i, hiT⟩
      have hr := mul_le_mul_of_nonneg_left (hl i hiT) (show (0 : ℝ) ≤ 1521 / 1600 by norm_num)
      refine le_trans ?_ (hr.trans (hle i hij))
      have hp : (1521 / 1600 : ℝ) ^ T.card =
          (1521 / 1600 : ℝ) ^ (T.card - 1) * (1521 / 1600) := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [hp]
      exact le_of_eq (by ring)

/-- The largest possible set has eight labels. -/
private lemma sweep_min (k : ℕ) (hk : k ≤ 8) :
    (1 / 30 : ℝ) ≤ 79 / 1600 * (1521 / 1600) ^ (k - 1) := by
  calc
    _ ≤ (79 / 1600 : ℝ) * (1521 / 1600) ^ 7 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)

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


private lemma projector_psd (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) :
    J.PosSemidef ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self J
  have h' := posSemidef_conjTranspose_mul_self ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J)
  rw [hh, hj] at h
  rw [conjTranspose_sub, conjTranspose_one, hh, sub_mul, one_mul, mul_sub, mul_one,
    hj, sub_self, sub_zero] at h'
  exact ⟨h, h'⟩

private lemma projected_test (A J : Matrix (Fin 3) (Fin 3) ℂ)
    (hv : ∃ x : Fin 3 → ℂ, A = vecMulVec (star x) x)
    (hh : Jᴴ = J) (hj : J * J = J) :
    let L := (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
    let K := A.trace.re⁻¹ • A
    (L * K * L).PosSemidef ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - L * K * L).PosSemidef := by
  intro L K
  have hl : Lᴴ = L := by simp [L, hh]
  have hl' : L * L = L := by
    unfold L
    rw [sub_mul, one_mul, mul_sub, mul_one, hj, sub_self, sub_zero]
  obtain ⟨_, _, hk, hk', _⟩ := proj _ hv
  obtain ⟨ha, hb⟩ := projector_psd K hk hk'
  have he := ha.conjTranspose_mul_mul_same L
  have hf := hb.conjTranspose_mul_mul_same L
  rw [hl] at he
  rw [hl, mul_sub L 1 K, mul_one, sub_mul L (L * K) L, hl'] at hf
  have h := (projector_psd J hh hj).1.add hf
  rw [← add_sub_assoc, show J + L = 1 by unfold L; abel] at h
  exact ⟨he, h⟩

/-- The binary tests on the plane perpendicular to J have mean (1-J)/3.
If a test fails, draw the next label from the original trace distribution. -/
private lemma plane_mix {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x)) (ht : ∑ i, P i = 1)
    (J : Matrix (Fin 3) (Fin 3) ℂ) (hh : Jᴴ = J) (hj : J * J = J) (j : ι) :
    let L := (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
    let t := fun i => (P i).trace.re / 3
    let B := fun i => L * P i * L + (if i = j then J else 0)
    let R := fun i => (if j = i then J else 0) + t i • L
    let Y := fun i => t i • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 / 3 : ℝ) • (B i - R i)
    R ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} ∧ Y ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  intro L t B R Y
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let K := fun i => L * ((P i).trace.re⁻¹ • P i) * L
  have hu (i) : 0 ≤ t i := div_nonneg (proj _ (hv i)).1 (by norm_num)
  have hs : ∑ i, t i = 1 := by
    unfold t
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ht]
    norm_num
  have hK (i) : t i • K i = (1 / 3 : ℝ) • (L * P i * L) := by
    have hkey : (P i).trace.re • K i = L * P i * L := by
      unfold K
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, (proj _ (hv i)).2.2.2.2]
    rw [show t i = 1 / 3 * (P i).trace.re by unfold t; ring, mul_smul, hkey]
  have hL : L * L = L := by
    unfold L
    rw [sub_mul, one_mul, mul_sub, mul_one, hj, sub_self, sub_zero]
  have hf : ∑ i, t i • (1 - K i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) - (1 / 3 : ℝ) • L := by
    simp only [smul_sub, sum_sub_distrib, hK, ← sum_smul, hs, one_smul,
      ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ht, mul_one, hL]
  have hp := projector_psd J hh hj
  refine ⟨binary_postprocess t hu hs j J hp.1 hp.2, ?_⟩
  let W := fun k i => (if k = i then K k else 0) + t i • (1 - K k)
  have hw (k) : W k ∈ convexHull ℝ S := by
    have hk := projected_test _ J (hv k) hh hj
    exact binary_postprocess t hu hs k (K k) hk.1 hk.2
  have hm : ∑ k, t k • W k ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ => hu i) hs (fun i _ => hw i)
  convert hm using 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, W, smul_add, sum_add_distrib, smul_ite,
    smul_zero, sum_ite_eq', mem_univ, if_true, hK]
  have he : ∑ k, t k • t i • (1 - K k) = t i • ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (1 / 3 : ℝ) • L) := by
    rw [← hf, Finset.smul_sum]
    exact sum_congr rfl fun k _ => smul_comm _ _ _
  rw [he]
  unfold Y B R
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
    module
  · rw [if_neg h, if_neg (Ne.symm h)]
    module

private lemma tiny_weights (u v t w : ℝ) (hv : 0 < v) (hu : u ≤ 4 / 5)
    (he : u = v + 1 / 2000) (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000)
    (hw : 0 ≤ w) (hw' : w ≤ t / 4) :
    ∃ r s l : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ l ∧
      r * u = v * (1 - t + w) ∧ s = 3 * v * w ∧
      r + s + t * v + 3 * t * v + t * (1 - v) + l = 1 := by
  have hu' : 0 < u := by linarith
  let r := v * (1 - t + w) / u
  let s := 3 * v * w
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hv.le (by linarith)) hu'.le
  have hru : r * u = v * (1 - t + w) := div_mul_cancel₀ _ hu'.ne'
  have hr' : r ≤ 1 - 1 / 1600 := by
    apply le_of_mul_le_mul_right _ hu'
    nlinarith [mul_nonneg hv.le (show 0 ≤ t - w by linarith)]
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 3 * (4 / 5) * (1 / 40000) := by
    unfold s
    exact mul_le_mul (by linarith) (by linarith) hw (by norm_num)
  refine ⟨r, s, 1 - (r + s + t * v + 3 * t * v + t * (1 - v)),
    hr, hs, ?_, hru, rfl, by ring⟩
  nlinarith [mul_le_mul_of_nonneg_left (show v ≤ 4 / 5 by linarith) ht]

/- The plane measurement need not itself be simulable. Use its binary
tests and the unused scalar noise from the smaller measurement. -/
set_option maxHeartbeats 800000 in
private lemma tiny_mix {ι : Type} [Fintype ι] (A P Q B R : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hpv : (∀ i, ∃ x : Fin 3 → ℂ, P i = vecMulVec (star x) x))
    (hpt : ∑ i, P i = 1)
    (hqv : (∀ i, ∃ x : Fin 3 → ℂ, Q i = vecMulVec (star x) x)) (hqt : ∑ i, Q i = 1)
    (hbv : (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x)) (hbt : ∑ i, B i = 1)
    (hqp : ∀ i, (Q i).trace.re = (P i).trace.re)
    (u v t w : ℝ) (hv : 0 < v) (hu : u ≤ 4 / 5) (he : u = v + 1 / 2000)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 10000) (hw : 0 ≤ w) (hw' : w ≤ t / 4)
    (hc : ∀ i, A i = (1 - t + w) • P i - w • Q i + t • B i)
    (hp : (fun i => (u) • P i + ((1 - (u)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) (hR : R ∈ convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (hY : (fun i => ((P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 / 3 : ℝ) • (B i - R i)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    (fun i => (v) • A i + ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  obtain ⟨r, s, l, hr, hs, hl, hru, hsw, htotal⟩ :=
    tiny_weights u v t w hv hu he ht ht' hw hw'
  let S := {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}
  let D := fun (z : ℝ) (X : ι → Matrix (Fin 3) (Fin 3) ℂ) i => z • X i + ((1 - z) * (X i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  let Y := fun i => ((P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (1 / 3 : ℝ) • (B i - R i)
  let W : Fin 6 → ℝ := ![r, s, t * v, 3 * t * v, t * (1 - v), l]
  let F : Fin 6 → ι → Matrix (Fin 3) (Fin 3) ℂ := ![D u P, D (-1 / 3) Q, R, Y, D 0 B, D 0 P]
  have hws : ∑ i, W i = 1 := by
    simpa [W, Fin.sum_univ_succ, add_assoc] using htotal
  have hw₀ : ∀ i ∈ univ, 0 ≤ W i := by
    intro i _
    fin_cases i
    · exact hr
    · exact hs
    · exact mul_nonneg ht hv.le
    · exact mul_nonneg (mul_nonneg (by norm_num) ht) hv.le
    · exact mul_nonneg ht (by linarith)
    · exact hl
  have hf : ∀ i ∈ univ, F i ∈ convexHull ℝ S := by
    intro i _
    fin_cases i
    · exact hp
    · exact negative Q hqv hqt
    · exact hR
    · exact hY
    · exact isotropic B hbv hbt
    · exact isotropic P hpv hpt
  have hm := (convex_convexHull ℝ S).sum_mem hw₀ hws hf
  change D v A ∈ convexHull ℝ S
  convert hm using 1
  funext i
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  change D v A i = r • D u P i + (s • D (-1 / 3) Q i + ((t * v) • R i +
    ((3 * t * v) • Y i + ((t * (1 - v)) • D 0 B i + l • D 0 P i))))
  simp only [D, Y, hc, trace_add, trace_sub, Complex.add_re, Complex.sub_re, real_trace, hqp]
  rw [hsw] at htotal ⊢
  linear_combination (norm := module) (-hru) • P i +
    ((P i).trace.re / 3 * hru) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - ((P i).trace.re / 3 * htotal) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

private lemma flatten (J P : Matrix (Fin 3) (Fin 3) ℂ) (a t w : ℝ)
    (ha : 0 < a) (ha₂ : a ^ 2 = 1 - t) (hw : w = a * (1 - a) / 2) :
    let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
    U a * P * U a = (1 - t + w) • P - w • (U (-1) * P * U (-1)) +
      t • (((1 : Matrix (Fin 3) (Fin 3) ℂ) - J) * P * ((1 : Matrix (Fin 3) (Fin 3) ℂ) - J)) := by
  intro U
  let g := w / (1 - t)
  have hg : (1 - t) * g = w := mul_div_cancel₀ _ (by rw [← ha₂]; positivity)
  have hm : t * (1 - (0 : ℝ) ^ 2) = 1 - a ^ 2 := by linarith
  have hga : t * 0 + (1 - t) * (1 + 2 * g) = a := by nlinarith
  have h0 : U 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ) - J := by simp [U]
  have eq : U a * P * U a = t • (U 0 * P * U 0) +
      (1 - t) • ((1 + g) • P - g • (U (-1) * P * U (-1))) :=
    interpolate_axis J P a 0 t g hm hga
  rw [eq, h0, smul_sub, smul_smul (1 - t), smul_smul (1 - t), hg,
    mul_add, mul_one, hg, add_comm]

private lemma tiny_bound (a t p q x : ℝ) (ha₂ : a ^ 2 = 1 - t)
    (ht : 0 ≤ t) (hp : x ≤ p) (h : p - x + a ^ 2 * x ≤ 1 / (q + 1))
    (hq : 0 < q) (ht' : t ≤ 1 / (q + 1)) : p ≤ 1 / q := by
  have h₁ : (q / (q + 1)) ≤ 1 - t := (div_le_iff₀ (by linarith)).mpr (by
    have hh := (le_div_iff₀ (by linarith : 0 < q + 1)).mp ht'
    nlinarith)
  have h₂ : (1 - t) * p ≤ 1 / (q + 1) := by
    rw [ha₂] at h
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hp)]
  by_cases hn : 0 ≤ p
  · have he := (mul_le_mul_of_nonneg_right h₁ hn).trans h₂
    rw [div_mul_eq_mul_div] at he
    rw [le_div_iff₀ hq, mul_comm]
    exact (div_le_div_iff_of_pos_right (by linarith : 0 < q + 1)).mp he
  · exact le_trans (le_of_not_ge hn) (by positivity)

private lemma tiny_step (k : ℕ) (u v : ℝ) (hu : u ≤ 4 / 5) (hv' : 0 < v)
    (heq : u = v + 1 / 2000) (ih : ∀ (κ : Type) [Fintype κ], Fintype.card κ = k + 4 →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∃ T : Finset κ, T.card = k ∧
        ∀ i ∈ T, (A i).trace.re ≤ 1 / (10000 + (k : ℕ) : ℝ)) →
      (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = (k + 1) + 4 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∃ T : Finset ι, T.card = (k + 1) ∧
        ∀ i ∈ T, (A i).trace.re ≤ 1 / (10000 + ((k + 1) : ℕ) : ℝ)) →
      (fun i => (v) • A i + ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  classical
  rintro ι _ hn A hv ht hi ⟨T, hT, hs⟩
  obtain ⟨j, hjT⟩ := card_pos.mp (show 0 < T.card by omega)
  let q := (10000 : ℝ) + k
  have hq : 0 < q := by unfold q; positivity
  have hsmall (i) (hiT : i ∈ T) : (A i).trace.re ≤ 1 / (q + 1) := by
    simpa [q, add_assoc] using hs i hiT
  let t := (A j).trace.re
  have ht' : t ≤ 1 / 10000 := (hsmall j hjT).trans
    (one_div_le_one_div_of_le (by norm_num) (by unfold q; linarith [Nat.cast_nonneg (α := ℝ) k]))
  let J := t⁻¹ • A j
  obtain ⟨ht₀, _, hh, hj, he⟩ := proj _ (hv j)
  change t • J = A j at he
  change 0 ≤ t at ht₀
  have hvJ : ∃ x : Fin 3 → ℂ, J = vecMulVec (star x) x := by
    obtain ⟨x, hx⟩ := hv j
    unfold J
    rw [hx]
    exact scale_outer _ (by positivity) _
  let a := Real.sqrt (1 - t)
  have ha₂ : a ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have haj : A j = (1 - a ^ 2) • J := by rw [ha₂, sub_sub_cancel, he]
  let U := fun z : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℂ) - J + z • J
  let P := fun i => if i = j then (0 : Matrix (Fin 3) (Fin 3) ℂ) else U a⁻¹ * A i * U a⁻¹
  let Q := fun i => U (-1) * P i * U (-1)
  let L := (1 : Matrix (Fin 3) (Fin 3) ℂ) - J
  let B := fun i => L * P i * L + (if i = j then J else 0)
  let R := fun i => (if j = i then J else 0) + ((P i).trace.re / 3) • L
  obtain ⟨hpv, hpj, hpt, hpi, hap⟩ := whiten A hv ht hi j J hh hj a ha haj
  have hP0 : P j = 0 := hpj
  have hps : (fun i => (u) • P i + ((1 - (u)) * (P i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
      convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
    refine extend_zero j _ (by simp [hP0]) ?_
    have hc : Fintype.card {i // i ≠ j} = k + 4 := by simp [hn, Nat.add_assoc]
    refine ih _ hc (fun i => P i) (fun i => hpv i) ((omit_zero j P hP0).trans hpt)
      hpi ⟨T.subtype (fun i => i ≠ j), ?_, ?_⟩
    · rw [Finset.card_subtype, filter_ne', card_erase_of_mem hjT, hT, Nat.add_sub_cancel]
    · intro i hiT
      have hle := hsmall i (Finset.mem_subtype.mp hiT)
      rw [hap _ i.property] at hle
      obtain ⟨x, _, hx, he'⟩ := axis_trace J hh hj (P i) (hpv i)
      rw [he'] at hle
      exact tiny_bound a t _ q x ha₂ ht₀ hx hle hq (hsmall j hjT)
  obtain ⟨hqv, hqt, hqp⟩ := reflected P hpv hpt J hh hj
  have hb : (∀ i, ∃ x : Fin 3 → ℂ, B i = vecMulVec (star x) x) ∧ ∑ i, B i = 1 := by
    have h := update_frame P hpv hpt j hP0 J hh hj hvJ 0 (by norm_num)
    simpa only [B, L, zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, one_smul] using And.intro h.1 h.2.1
  obtain ⟨hR, hY⟩ := plane_mix P hpv hpt J hh hj j
  let w := a * (1 - a) / 2
  have hw : 0 ≤ w := by unfold w; nlinarith
  have hw' : w ≤ t / 4 := by unfold w; nlinarith [sq_nonneg (1 - a)]
  refine tiny_mix A P Q B R hpv hpt hqv hqt hb.1 hb.2 hqp u v t w hv' hu heq ht₀ ht'
    hw hw' (fun i => ?_) hps hR hY
  by_cases hij : i = j
  · simp only [hij, Q, B, hP0, mul_zero, zero_mul, if_true, zero_add, smul_zero,
      sub_zero, he]
  · rw [hap i hij, show B i = L * P i * L by simp [B, hij]]
    exact flatten J (P i) a t w ha ha₂ rfl

private lemma base_bound : ∀ (ι : Type) [Fintype ι], Fintype.card ι = 4 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (c + 4 / 2000) • A i +
        ((1 - (c + 4 / 2000)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  intro ι _ hn A hv ht hi
  have h := four hn A hv ht hi
  rw [show (((35 : ℝ) : ℂ) / 44) = ((35 / 44 : ℝ) : ℂ) by norm_num,
    noisy_eq (35 / 44) A hv] at h
  obtain ⟨hl, hu⟩ := visibility_cap
  exact attenuate A hv ht (35 / 44) _ (by norm_num) (by linarith) (by linarith) h

private lemma next_bound (n : ℕ) (hn : n + 1 ≤ 8) (u v : ℝ)
    (hvu : u = v + 1 / 2000) (hv' : 0 < v) (hu' : u ≤ 4 / 5)
    (h : ∀ (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (u) • A i + ((1 - (u)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1})
    (hs : ∀ (κ : Type) [Fintype κ], Fintype.card κ = n + 1 →
      ∀ A : κ → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 30 ≤ (A i).trace.re) →
      (fun i => (v) • A i + ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : κ → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n + 1 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (fun i => (v) • A i + ((1 - (v)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  intro ι _ hc A hv ht hi
  obtain ⟨B, hb, hb', hbi, hl, he⟩ := sweep n hc u v hvu hv' hu' h univ A hv ht hi
  refine he (hs ι hc B hb hb' hbi (fun i => ?_))
  have hm := sweep_min (univ : Finset ι).card (by rw [card_univ, hc]; exact hn)
  exact hm.trans (hl i (mem_univ i))

/-- If all but four effects have trace at most 1/(10000+k), where k is
the number of excess labels, no further hypothesis is necessary. -/
lemma four_significant (k : ℕ) (hk : k ≤ 4) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = k + 4 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∃ T : Finset ι, T.card = k ∧
        ∀ i ∈ T, (A i).trace.re ≤ 1 / (10000 + (k : ℕ) : ℝ)) →
      (fun i => (c + (4 - (k : ℝ)) / 2000) • A i +
        ((1 - (c + (4 - (k : ℝ)) / 2000)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1} := by
  induction k with
  | zero =>
    intro ι _ hn A hv ht hi _
    simpa using base_bound ι (by omega) A hv ht hi
  | succ k ih =>
    have hk' : (k : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
    have hk₀ := Nat.cast_nonneg (α := ℝ) k
    obtain ⟨hl, hu⟩ := visibility_cap
    refine tiny_step k (c + (4 - (k : ℝ)) / 2000)
      (c + (4 - ((k + 1 : ℕ) : ℝ)) / 2000) (by linarith) ?_ ?_ (ih (by omega))
    · push_cast
      linarith
    · push_cast
      ring

/-- 5 outcomes with no small trace and a reserve of 3/2000. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 5 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 30 ≤ (A i).trace.re) →
      (fun i => (c + 3 / 2000) • A i +
        ((1 - (c + 3 / 2000)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}

/-- 6 outcomes with no small trace and a reserve of 2/2000. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 6 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 30 ≤ (A i).trace.re) →
      (fun i => (c + 2 / 2000) • A i +
        ((1 - (c + 2 / 2000)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}

/-- 7 outcomes with no small trace and a reserve of 1/2000. -/
def H3 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 7 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 30 ≤ (A i).trace.re) →
      (fun i => (c + 1 / 2000) • A i +
        ((1 - (c + 1 / 2000)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}

/-- 8 outcomes with no small trace. -/
def H4 : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = 8 →
      ∀ A : ι → Matrix (Fin 3) (Fin 3) ℂ, (∀ i, ∃ x : Fin 3 → ℂ, A i = vecMulVec (star x) x) →
      ∑ i, A i = 1 → LinearIndependent ℝ A →
      (∀ i, 1 / 30 ≤ (A i).trace.re) →
      (fun i => (c) • A i + ((1 - (c)) * (A i).trace.re / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈
        convexHull ℝ {Q : ι → Matrix (Fin 3) (Fin 3) ℂ |
          (∀ i, (Q i)ᴴ = Q i ∧ Q i * Q i = Q i) ∧
          (∀ i j, i ≠ j → Q i * Q j = 0) ∧ ∑ i, Q i = 1}

theorem main : H1 → H2 → H3 → H4 → OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1.H2 := by
  intro h₅ h₆ h₇ h₈ ι _ hlo hhi A hv ht hi _
  obtain ⟨hl, hu⟩ := visibility_cap
  rw [noisy_eq c A hv]
  have g₅ := next_bound 4 (by norm_num) (c + 4 / 2000) (c + 3 / 2000)
    (by ring) (by linarith) (by linarith) base_bound h₅
  have g₆ := next_bound 5 (by norm_num) (c + 3 / 2000) (c + 2 / 2000)
    (by ring) (by linarith) (by linarith) g₅ h₆
  have g₇ := next_bound 6 (by norm_num) (c + 2 / 2000) (c + 1 / 2000)
    (by ring) (by linarith) (by linarith) g₆ h₇
  have g₈ := next_bound 7 (by norm_num) (c + 1 / 2000) c
    rfl hl (by linarith) g₇ h₈
  have hn : Fintype.card ι = 5 ∨ Fintype.card ι = 6 ∨
      Fintype.card ι = 7 ∨ Fintype.card ι = 8 := by omega
  rcases hn with h | h | h | h
  · exact attenuate A hv ht (c + 3 / 2000) c (by linarith) hl.le
      (by linarith) (g₅ ι h A hv ht hi)
  · exact attenuate A hv ht (c + 2 / 2000) c (by linarith) hl.le
      (by linarith) (g₆ ι h A hv ht hi)
  · exact attenuate A hv ht (c + 1 / 2000) c (by linarith) hl.le
      (by linarith) (g₇ ι h A hv ht hi)
  · exact g₈ ι h A hv ht hi

end OMA.R_optimal_qutrit_projective_simulability_R1_H2_R1_H1_R1_H2_R1
