import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 (Erdős Problem 1062, Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Compound Matrix Reduction and LLL/Davenport Rounding (Steps 2-4)

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from `Erdos1062/Ws43/Erdos1062Lattice.lean`, `Erdos1062/Ws43/Erdos1062Davenport.lean`,
`Erdos1062/Ws43/Erdos1062Compound.lean`, `Erdos1062/Ws43/Erdos1062SubspaceProof.lean`
(plus `ThreePlaceSubspaceHypothesis` from `Erdos1062Subspace.lean`) in `miraleung/formal-conjectures-proofs/erdos-1062`
(ported from Lean v4.35.0-rc2 to v4.33.1; module/public/expose syntax and unused local imports
removed; `dif_pos`/`dif_neg`/`if_pos`/`if_neg` replaced by
`dif_pos`/`dif_neg`/`if_pos`/`if_neg`).

Combines `Erdos1062Lattice`, `Erdos1062Davenport`, `Erdos1062Compound`, and
`Erdos1062SubspaceProof` (with `ThreePlaceSubspaceHypothesis` from `Erdos1062Subspace`),
parameterizing `large_q_finset_for_k` and `threePlaceSubspaceHypothesis_proof` on the
hyperplane-finiteness hypothesis `hHF`.
-/

section PortedSubspaceDef

namespace Erdos1062

def ThreePlaceSubspaceHypothesis : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ) (_hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (_hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0),
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        (∀ i, (padicNorm 2 (x i) : ℝ) ≤ Real.exp (c2 i * q)) →
        (∀ i, (padicNorm 3 (x i) : ℝ) ≤ Real.exp (c3 i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W

lemma strictMono_range_inj {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β]
    {f g : α → β} (hf : StrictMono f) (hg : StrictMono g) :
    Set.range f = Set.range g ↔ f = g := by
  constructor
  · intro h
    funext a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rcases (h ▸ ⟨a, rfl⟩ : f a ∈ Set.range g) with ⟨b, hb⟩
      rcases lt_trichotomy b a with hba | rfl | hab
      · exact absurd (hb.symm.trans (ih b hba).symm) (hf hba).ne'
      · exact hb.symm
      · rcases (h.symm ▸ ⟨a, rfl⟩ : g a ∈ Set.range f) with ⟨c, hc⟩
        have hca : c < a := hf.lt_iff_lt.mp (by rw [hc, ← hb]; exact hg hab)
        exact absurd (hc.symm.trans (ih c hca)) (hg hca).ne'
  · rintro rfl; rfl

end Erdos1062

end PortedSubspaceDef

section PortedLattice


/-
# Successive Minima, LLL-Reduced Bases, and Davenport's Rounding Lemma

This file formalizes Steps (2) and (3) of Theorem 7.1 (the three-place rational Subspace
Theorem) for Erdős Problem 1062:
- Step (2): Euclidean successive minima for full-rank lattices `Γ = B(ℤ^n) ⊂ ℝ^n`,
  non-algorithmic LLL-reduced bases, and the Minkowski-type bounds
  `covol(Γ) / n! ≤ ∏ i, λ_i ≤ 2^(n(n-1)/4) * covol(Γ)`.
- Step (3): Application to the 3-place lattice system `Λ_q` and `T_q`, showing that
  nonzero solutions in the unit box force a successive-minima gap `λ_{k+1} / λ_k > e^(γ q)`
  and constructing an integral basis `h_1, ..., h_d` of `Λ_q` (Davenport's rounding lemma)
  such that every solution lies in `span_ℚ(h_1, ..., h_k)`.
-/



namespace Erdos1062

open scoped BigOperators Matrix

section Euclidean

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def euclidNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ v

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (euclidNormSq v)

lemma euclidNormSq_def {n : ℕ} (v : Fin n → ℝ) :
    euclidNormSq v = ∑ i : Fin n, v i * v i := rfl

lemma euclidNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNormSq v := by
  rw [euclidNormSq_def]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma euclidNormSq_eq_zero {n : ℕ} {v : Fin n → ℝ} :
    euclidNormSq v = 0 ↔ v = 0 := by
  rw [euclidNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))]
  simp [funext_iff]

lemma euclidNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {n : ℕ} (v : Fin n → ℝ) : euclidNorm v ^ 2 = euclidNormSq v :=
  Real.sq_sqrt (euclidNormSq_nonneg v)

lemma euclidNorm_eq_zero {n : ℕ} {v : Fin n → ℝ} :
    euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (euclidNormSq_nonneg v), euclidNormSq_eq_zero]

lemma euclidNormSq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
  simp only [euclidNormSq_def, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma euclidNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm, euclidNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm]

lemma euclidNormSq_add {n : ℕ} (u v : Fin n → ℝ) :
    euclidNormSq (u + v) = euclidNormSq u + 2 * (u ⬝ᵥ v) + euclidNormSq v := by
  simp only [euclidNormSq_def, dotProduct, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma abs_dotProduct_le_euclidNorm {n : ℕ} (u v : Fin n → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNorm, euclidNorm, ← Real.sqrt_mul (euclidNormSq_nonneg u)]
  apply Real.sqrt_le_sqrt
  simpa only [dotProduct, euclidNormSq_def, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u v

lemma euclidNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  rw [← abs_of_nonneg (euclidNorm_nonneg (u + v)),
    ← abs_of_nonneg (add_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg v)), ← sq_le_sq]
  rw [euclidNorm_sq, euclidNormSq_add]
  have hcs := le_trans (le_abs_self _) (abs_dotProduct_le_euclidNorm u v)
  nlinarith [euclidNorm_sq u, euclidNorm_sq v]

lemma abs_apply_le_euclidNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ euclidNorm v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNorm]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, sq]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

lemma euclidNorm_le_sqrt_mul_bound {n : ℕ} (v : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i, |v i| ≤ M) :
    euclidNorm v ≤ Real.sqrt n * M := by
  rw [euclidNorm, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def]
  calc ∑ i : Fin n, v i * v i
      ≤ ∑ _i : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq, ← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = n * M ^ 2 := by simp

end Euclidean

section GramSchmidt

/-- Auxiliary recursive definition for Gram-Schmidt orthogonalization. -/
noncomputable def gsAux {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : ℕ) : Fin n → ℝ :=
  if hi : i < m then
    b ⟨i, hi⟩ - ∑ j ∈ (Finset.range i).attach,
      if hj : j.1 < m then
        let w := gsAux b j.1
        if euclidNormSq w = 0 then 0
        else ((b ⟨i, hi⟩ ⬝ᵥ w) / euclidNormSq w) • w
      else 0
  else 0
termination_by i
decreasing_by
  exact Finset.mem_range.mp j.2

/-- Gram-Schmidt orthogonalization of a tuple `b : Fin m → (Fin n → ℝ)`. -/
noncomputable def gsVec {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) : Fin n → ℝ :=
  gsAux b i.val

/-- Gram-Schmidt coefficient `μ_{i, j}` for `b : Fin m → (Fin n → ℝ)`. -/
noncomputable def gsCoeff {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i j : Fin m) : ℝ :=
  if euclidNormSq (gsVec b j) = 0 then 0
  else (b i ⬝ᵥ gsVec b j) / euclidNormSq (gsVec b j)

lemma gsVec_eq {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    gsVec b i = b i - ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
  rw [gsVec]
  unfold gsAux
  rw [dif_pos i.isLt]
  congr 1
  have hsum : ∑ j ∈ (Finset.range i.val).attach,
      (if hj : j.1 < m then
        let w := gsAux b j.1
        if euclidNormSq w = 0 then 0
        else ((b i ⬝ᵥ w) / euclidNormSq w) • w
      else 0) =
      ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j hj => ⟨j.val, Finset.mem_range.mpr (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj)⟩) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_attach _ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg Subtype.val h)
    · intro ⟨k, hk⟩ _
      have hkm : k < m := lt_trans (Finset.mem_range.mp hk) i.isLt
      refine ⟨⟨k, hkm⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_range.mp hk
    · intro j _
      rw [dif_pos j.isLt]
      simp only [gsCoeff, gsVec]
      by_cases h0 : euclidNormSq (gsAux b j.val) = 0
      · simp [h0]
      · simp [h0]
  exact hsum

lemma b_eq_gsVec_add {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    b i = gsVec b i + ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0 := by
  rw [gsVec_eq]
  abel

lemma gsVec_dot_gsVec_of_lt {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i j : Fin m, i.val ≤ k → j < i → gsVec b i ⬝ᵥ gsVec b j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hi hji
    omega
  | succ k ih =>
    intro i j hi hji
    rw [gsVec_eq b i, sub_dotProduct, sum_dotProduct]
    have hsum : (∑ l : Fin m,
        (if l < i then gsCoeff b i l • gsVec b l else 0) ⬝ᵥ gsVec b j) =
        b i ⬝ᵥ gsVec b j := by
      have hterm : ∀ l : Fin m,
          (if l < i then gsCoeff b i l • gsVec b l else 0) ⬝ᵥ gsVec b j =
          if l = j then b i ⬝ᵥ gsVec b j else 0 := by
        intro l
        by_cases hlj : l = j
        · subst hlj
          rw [if_pos hji, if_pos rfl, smul_dotProduct, gsCoeff]
          split_ifs with h0
          · rw [euclidNormSq_eq_zero.mp h0, dotProduct_zero, dotProduct_zero, smul_zero]
          · rw [euclidNormSq] at h0 ⊢
            change ((b i ⬝ᵥ gsVec b l) / (gsVec b l ⬝ᵥ gsVec b l)) *
              (gsVec b l ⬝ᵥ gsVec b l) = b i ⬝ᵥ gsVec b l
            exact div_mul_cancel₀ _ h0
        · rw [if_neg hlj]
          split_ifs with hli
          · rw [smul_dotProduct]
            have hdot : gsVec b l ⬝ᵥ gsVec b j = 0 := by
              rcases lt_or_gt_of_ne hlj with hlt | hgt
              · rw [dotProduct_comm]
                exact ih j l (by omega) hlt
              · exact ih l j (by omega) hgt
            rw [hdot, smul_zero]
          · simp
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, sub_self]

lemma gsVec_dot_gsVec_ne {m n : ℕ} (b : Fin m → (Fin n → ℝ)) {i j : Fin m} (hij : i ≠ j) :
    gsVec b i ⬝ᵥ gsVec b j = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [dotProduct_comm]
    exact gsVec_dot_gsVec_of_lt b j.val j i (le_refl _) hlt
  · exact gsVec_dot_gsVec_of_lt b i.val i j (le_refl _) hgt

lemma gsVec_mem_span_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i : Fin m, i.val ≤ k →
      gsVec b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≤ i }) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
    rw [gsVec_eq]
    have hsum : (∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by intro h; exact absurd h (by omega : ¬ j.val < i.val))]
    rw [hsum, sub_zero]
    exact Submodule.subset_span ⟨i, le_refl i, rfl⟩
  | succ k ih =>
    intro i hi
    rw [gsVec_eq]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · refine Submodule.smul_mem _ _ ?_
      have hj : gsVec b j ∈ Submodule.span ℝ (Set.image b { l : Fin m | l ≤ j }) :=
        ih j (by omega)
      exact Submodule.span_mono (Set.image_mono fun l hl => le_trans hl (le_of_lt hji)) hj
    · exact Submodule.zero_mem _

lemma gsVec_ne_zero_of_linearIndependent {m n : ℕ} {b : Fin m → (Fin n → ℝ)}
    (hb : LinearIndependent ℝ b) (i : Fin m) : gsVec b i ≠ 0 := by
  intro h0
  have hbi : b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≠ i }) := by
    rw [b_eq_gsVec_add b i, h0, zero_add]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · refine Submodule.smul_mem _ _ ?_
      have hj := gsVec_mem_span_le b j.val j (le_refl _)
      exact Submodule.span_mono (Set.image_mono fun l hl => ne_of_lt (lt_of_le_of_lt hl hji)) hj
    · exact Submodule.zero_mem _
  have hnot := hb.notMem_span_image (Set.notMem_compl_iff.mpr (Set.mem_singleton i))
  exact hnot (by
    convert hbi using 2
    ext v
    simp [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff])

lemma euclidNormSq_gsVec_pos_of_linearIndependent {m n : ℕ} {b : Fin m → (Fin n → ℝ)}
    (hb : LinearIndependent ℝ b) (i : Fin m) : 0 < euclidNormSq (gsVec b i) := by
  refine lt_of_le_of_ne (euclidNormSq_nonneg _) ?_
  intro h
  exact gsVec_ne_zero_of_linearIndependent hb i (euclidNormSq_eq_zero.mp h.symm)

lemma euclidNormSq_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNormSq (gsVec b i) ≤ euclidNormSq (b i) := by
  have hbi := b_eq_gsVec_add b i
  set s := ∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0
  have hdot : gsVec b i ⬝ᵥ s = 0 := by
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hji
    · rw [dotProduct_smul, gsVec_dot_gsVec_ne b (ne_of_gt hji), smul_zero]
    · simp
  rw [hbi, euclidNormSq_add, hdot, mul_zero, add_zero]
  linarith [euclidNormSq_nonneg s]

lemma euclidNorm_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNorm (gsVec b i) ≤ euclidNorm (b i) :=
  Real.sqrt_le_sqrt (euclidNormSq_gsVec_le b i)

lemma det_sq_eq_prod_euclidNormSq_gsVec {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    (Matrix.of b).det ^ 2 = ∏ i : Fin n, euclidNormSq (gsVec b i) := by
  let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i = j then 1 else if j < i then gsCoeff b i j else 0
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_eq_one]
      intro i _
      change L i i = 1
      simp [L]
    · intro i j hij
      have hji : j < i := hij
      change L j i = 0
      simp only [L, if_neg (ne_of_lt hji), if_neg (not_lt.mpr (le_of_lt hji))]
  have hmul : Matrix.of b = L * Matrix.of (gsVec b) := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L]
    conv_lhs => rw [b_eq_gsVec_add b i]
    simp only [Pi.add_apply, Finset.sum_apply]
    have hterm : ∀ j : Fin n,
        (if i = j then 1 else if j < i then gsCoeff b i j else 0) * gsVec b j k =
        (if j = i then gsVec b i k else 0) +
          (if j < i then gsCoeff b i j * gsVec b j k else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij, if_neg (Ne.symm hij), zero_add]
        split_ifs <;> simp
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hdet_eq : (Matrix.of b).det = (Matrix.of (gsVec b)).det := by
    rw [hmul, Matrix.det_mul, hL_det, one_mul]
  have hgram : Matrix.of (gsVec b) * (Matrix.of (gsVec b))ᵀ =
      Matrix.diagonal (fun i => euclidNormSq (gsVec b i)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, euclidNormSq_def]
    · rw [if_neg hij]
      exact gsVec_dot_gsVec_ne b hij
  have hdet_sq : (Matrix.of (gsVec b)).det ^ 2 =
      (Matrix.of (gsVec b) * (Matrix.of (gsVec b))ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet_eq, hdet_sq, hgram, Matrix.det_diagonal]

lemma abs_det_eq_prod_euclidNorm_gsVec {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    |(Matrix.of b).det| = ∏ i : Fin n, euclidNorm (gsVec b i) := by
  rw [← Real.sqrt_sq_eq_abs, det_sq_eq_prod_euclidNormSq_gsVec]
  simp only [euclidNorm]
  exact Real.sqrt_prod Finset.univ (fun i _ => euclidNormSq_nonneg (gsVec b i))

lemma hadamard_ineq {n : ℕ} (b : Fin n → (Fin n → ℝ)) :
    |(Matrix.of b).det| ≤ ∏ i : Fin n, euclidNorm (b i) := by
  rw [abs_det_eq_prod_euclidNorm_gsVec]
  exact Finset.prod_le_prod (fun i _ => euclidNorm_nonneg _)
    (fun i _ => euclidNorm_gsVec_le b i)

lemma gsVec_mem_span_gsVec_le {m n : ℕ} (b : Fin m → (Fin n → ℝ)) :
    ∀ k : ℕ, ∀ i : Fin m, i.val ≤ k →
      b i ∈ Submodule.span ℝ (Set.image (gsVec b) { j : Fin m | j ≤ i }) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero hi
    rw [b_eq_gsVec_add b i]
    have hsum : (∑ j : Fin m, if j < i then gsCoeff b i j • gsVec b j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by intro h; exact absurd h (by omega : ¬ j.val < i.val))]
    rw [hsum, add_zero]
    exact Submodule.subset_span ⟨i, le_refl i, rfl⟩
  | succ k ih =>
    intro i hi
    rw [b_eq_gsVec_add b i]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨i, le_refl i, rfl⟩) ?_
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hji
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, le_of_lt hji, rfl⟩)
    · exact Submodule.zero_mem _

lemma gsVec_map_dot_diff {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    gsVec (T ∘ b) i ⬝ᵥ (T (gsVec b i) - gsVec (T ∘ b) i) = 0 := by
  have hmem : T (gsVec b i) - gsVec (T ∘ b) i ∈
      Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { j : Fin m | j < i }) := by
    have h1 : gsVec b i ∈ Submodule.span ℝ (Set.image b { j : Fin m | j ≤ i }) :=
      gsVec_mem_span_le b i.val i (le_refl _)
    have h2 : T (gsVec b i) = (T ∘ b) i -
        ∑ j : Fin m, if j < i then gsCoeff b i j • T (gsVec b j) else 0 := by
      conv_lhs => rw [gsVec_eq b i]
      simp only [map_sub, map_sum, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [h2]
    have h3 : gsVec (T ∘ b) i = (T ∘ b) i -
        ∑ j : Fin m, if j < i then gsCoeff (T ∘ b) i j • gsVec (T ∘ b) j else 0 :=
      gsVec_eq (T ∘ b) i
    rw [h3, sub_sub_sub_cancel_left]
    refine Submodule.sub_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hji
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩)
      · exact Submodule.zero_mem _
    · refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with hji
      · refine Submodule.smul_mem _ _ ?_
        have hbj := gsVec_mem_span_le b j.val j (le_refl _)
        have hTbj : T (gsVec b j) ∈
            Submodule.span ℝ (Set.image (T ∘ b) { l : Fin m | l ≤ j }) := by
          have := Submodule.apply_mem_span_image_of_mem_span T hbj
          simpa [Set.image_image] using this
        have hsub : Submodule.span ℝ (Set.image (T ∘ b) { l : Fin m | l ≤ j }) ≤
            Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { l : Fin m | l < i }) := by
          rw [Submodule.span_le]
          rintro _ ⟨l, hl, rfl⟩
          have hli : l < i := lt_of_le_of_lt hl hji
          have hmem_l := gsVec_mem_span_gsVec_le (T ∘ b) l.val l (le_refl _)
          exact Submodule.span_mono (Set.image_mono fun r hr => lt_of_le_of_lt hr hli) hmem_l
        exact hsub hTbj
      · exact Submodule.zero_mem _
  have horth : ∀ v ∈ Submodule.span ℝ (Set.image (gsVec (T ∘ b)) { j : Fin m | j < i }),
      gsVec (T ∘ b) i ⬝ᵥ v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, hji, rfl⟩
      exact gsVec_dot_gsVec_ne (T ∘ b) (ne_of_gt hji)
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact horth _ hmem

lemma euclidNorm_gsVec_map_le {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    {C : ℝ} (hT : ∀ v, euclidNorm (T v) ≤ C * euclidNorm v)
    (b : Fin m → (Fin n → ℝ)) (i : Fin m) :
    euclidNorm (gsVec (T ∘ b) i) ≤ C * euclidNorm (gsVec b i) := by
  have h1 : euclidNorm (gsVec (T ∘ b) i) ≤ euclidNorm (T (gsVec b i)) := by
    apply Real.sqrt_le_sqrt
    have hsplit : T (gsVec b i) = gsVec (T ∘ b) i + (T (gsVec b i) - gsVec (T ∘ b) i) := by abel
    conv_rhs => rw [hsplit]
    rw [euclidNormSq_add, gsVec_map_dot_diff T b i, mul_zero, add_zero]
    linarith [euclidNormSq_nonneg (T (gsVec b i) - gsVec (T ∘ b) i)]
  exact le_trans h1 (hT (gsVec b i))

lemma prod_gsVec_map_le {m n p : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    {C : ℝ} (hT : ∀ v, euclidNorm (T v) ≤ C * euclidNorm v)
    (b : Fin m → (Fin n → ℝ)) :
    ∏ i : Fin m, euclidNorm (gsVec (T ∘ b) i) ≤
      C ^ m * ∏ i : Fin m, euclidNorm (gsVec b i) := by
  calc ∏ i : Fin m, euclidNorm (gsVec (T ∘ b) i)
      ≤ ∏ i : Fin m, (C * euclidNorm (gsVec b i)) :=
        Finset.prod_le_prod (fun i _ => euclidNorm_nonneg _)
          (fun i _ => euclidNorm_gsVec_map_le T hT b i)
    _ = C ^ m * ∏ i : Fin m, euclidNorm (gsVec b i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GramSchmidt

section SuccessiveMinima

/-- Covolume of the full-rank lattice `B(ℤ^n)` in `ℝ^n`. -/
noncomputable def latticeCovol {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  |B.det|

/-- Membership in the lattice `B(ℤ^n)`. -/
def inLattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ z : Fin n → ℤ, v = B *ᵥ (fun i => (z i : ℝ))

/-- The `(k + 1)`-th Euclidean successive minimum `λ_{k+1}` of `B(ℤ^n)`. -/
noncomputable def succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  sInf { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
    (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧ ∀ j, euclidNorm (v j) ≤ r }

lemma inLattice_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    inLattice B (fun i => B i j) := by
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct]

lemma succMin_set_nonempty {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (k : Fin n) :
    { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧
      ∀ j, euclidNorm (v j) ≤ r }.Nonempty := by
  let v : Fin (k.val + 1) → (Fin n → ℝ) :=
    fun j i => B i ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  refine ⟨∑ j : Fin (k.val + 1), euclidNorm (v j), v, ?_, ?_, ?_⟩
  · intro j
    exact inLattice_col B ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩
  · have hcols : LinearIndependent ℝ (fun j : Fin n => fun i : Fin n => B i j) := by
      have hdet : (Matrix.of (fun j i : Fin n => B i j)).det ≠ 0 := by
        change Bᵀ.det ≠ 0
        rw [Matrix.det_transpose]
        exact hB.ne_zero
      exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hinj : Function.Injective (fun j : Fin (k.val + 1) =>
        (⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩ : Fin n)) := by
      intro a b h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    exact hcols.comp _ hinj
  · intro j
    exact Finset.single_le_sum (fun l _ => euclidNorm_nonneg (v l)) (Finset.mem_univ j)

lemma succMin_bddBelow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    BddBelow { r : ℝ | ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧
        ∀ j, euclidNorm (v j) ≤ r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨v, _, _, hv⟩
  exact le_trans (euclidNorm_nonneg (v 0)) (hv 0)

lemma succMin_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    0 ≤ succMin B k := by
  apply Real.sInf_nonneg
  rintro r ⟨v, _, _, hv⟩
  exact le_trans (euclidNorm_nonneg (v 0)) (hv 0)

lemma succMin_le_of_exists {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) {r : ℝ}
    (hr : ∃ v : Fin (k.val + 1) → (Fin n → ℝ),
      (∀ j, inLattice B (v j)) ∧ LinearIndependent ℝ v ∧ ∀ j, euclidNorm (v j) ≤ r) :
    succMin B k ≤ r :=
  csInf_le (succMin_bddBelow B k) hr

lemma succMin_mono {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    {k₁ k₂ : Fin n} (hk : k₁ ≤ k₂) :
    succMin B k₁ ≤ succMin B k₂ := by
  apply csInf_le_csInf (succMin_bddBelow B k₁) (succMin_set_nonempty B hB k₂)
  rintro r ⟨v, hv_lat, hv_li, hv_norm⟩
  let f : Fin (k₁.val + 1) → Fin (k₂.val + 1) :=
    fun j => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩
  have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  exact ⟨v ∘ f, fun j => hv_lat (f j), hv_li.comp f hf, fun j => hv_norm (f j)⟩

lemma exists_notMem_span_of_linearIndependent {n m k : ℕ} (hm : m ≤ k)
    {w : Fin m → (Fin n → ℝ)}
    {v : Fin (k + 1) → (Fin n → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ j : Fin (k + 1), v j ∉ Submodule.span ℝ (Set.range w) := by
  by_contra h
  push Not at h
  have hle : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range w) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
    Submodule.finrank_mono hle
  have hrank_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k + 1 := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  have hrank_w : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ m := by
    change Set.finrank ℝ (Set.range w) ≤ m
    simpa [Fintype.card_fin] using finrank_range_le_card (R := ℝ) w
  omega

lemma exists_linearIndependent_lt_succMin_add {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) {ε : ℝ} (hε : 0 < ε) :
    ∀ m : ℕ, ∀ (hm : m ≤ n),
      ∃ w : Fin m → (Fin n → ℝ),
        (∀ j, inLattice B (w j)) ∧ LinearIndependent ℝ w ∧
        ∀ j : Fin m,
          euclidNorm (w j) ≤ succMin B ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ + ε := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type, fun j => j.elim0⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨w, hw_lat, hw_li, hw_norm⟩
    let k : Fin n := ⟨m, hm⟩
    have hlt : succMin B k < succMin B k + ε := lt_add_of_pos_right _ hε
    rcases exists_lt_of_csInf_lt (succMin_set_nonempty B hB k) hlt with ⟨r, hr_mem, hr_lt⟩
    rcases hr_mem with ⟨v, hv_lat, hv_li, hv_norm⟩
    rcases exists_notMem_span_of_linearIndependent (le_refl m) hv_li with ⟨j₀, hj₀⟩
    let w' : Fin (m + 1) → (Fin n → ℝ) := Fin.snoc w (v j₀)
    refine ⟨w', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [w'] using hv_lat j₀
      · intro i
        simpa [w'] using hw_lat i
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hsnoc : (∑ i : Fin m, g i.castSucc • w' i.castSucc) +
          g (Fin.last m) • w' (Fin.last m) =
          (∑ i : Fin m, g i.castSucc • w i) + g (Fin.last m) • v j₀ := by
        simp [w']
      rw [hsnoc] at hg
      have hg_last : g (Fin.last m) = 0 := by
        by_contra h0
        have hmem : v j₀ ∈ Submodule.span ℝ (Set.range w) := by
          have heq : v j₀ = (-g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • w i := by
            have h1 : g (Fin.last m) • v j₀ = -∑ i : Fin m, g i.castSucc • w i :=
              eq_neg_of_add_eq_zero_right hg
            calc v j₀ = (g (Fin.last m))⁻¹ • (g (Fin.last m) • v j₀) := by
                  rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
              _ = (g (Fin.last m))⁻¹ • (-∑ i : Fin m, g i.castSucc • w i) := by rw [h1]
              _ = (-g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • w i := by
                  simp [neg_smul, smul_neg]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        exact hj₀ hmem
      rw [hg_last, zero_smul, add_zero] at hg
      have hg_init := (Fintype.linearIndependent_iff.mp hw_li) _ hg
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact hg_last
      · exact hg_init
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [w', Fin.snoc_last, Fin.val_last]
        exact le_trans (hv_norm j₀) (le_of_lt hr_lt)
      · intro i
        simp only [w', Fin.snoc_castSucc, Fin.val_castSucc]
        exact hw_norm i

lemma latticeCovol_le_prod_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) :
    latticeCovol B ≤ ∏ k : Fin n, succMin B k := by
  have hε : ∀ ε : ℝ, 0 < ε → latticeCovol B ≤ ∏ k : Fin n, (succMin B k + ε) := by
    intro ε hε
    rcases exists_linearIndependent_lt_succMin_add B hB hε n (le_refl n) with
      ⟨w, hw_lat, hw_li, hw_norm⟩
    choose z hz using hw_lat
    let Z : Matrix (Fin n) (Fin n) ℤ := fun i j => z i j
    have hmat : Matrix.of w = Z.map Int.cast * Bᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Z]
      rw [hz i, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
    have hdet_w : (Matrix.of w).det ≠ 0 := by
      rw [← abs_ne_zero, abs_det_eq_prod_euclidNorm_gsVec]
      exact ne_of_gt (Finset.prod_pos fun i _ =>
        Real.sqrt_pos.mpr (euclidNormSq_gsVec_pos_of_linearIndependent hw_li i))
    have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det = (Z.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det Z).symm
    have hdet_Z : Z.det ≠ 0 := by
      intro h0
      apply hdet_w
      rw [hmat, Matrix.det_mul, hZdet, h0, Int.cast_zero, zero_mul]
    have h1_le : (1 : ℝ) ≤ |(Z.det : ℝ)| := by
      have : (1 : ℤ) ≤ |Z.det| := Int.one_le_abs hdet_Z
      exact_mod_cast this
    calc latticeCovol B = |B.det| := rfl
      _ ≤ |(Z.det : ℝ)| * |B.det| := le_mul_of_one_le_left (abs_nonneg _) h1_le
      _ = |(Matrix.of w).det| := by
        rw [hmat, Matrix.det_mul, Matrix.det_transpose, hZdet, abs_mul]
      _ ≤ ∏ k : Fin n, euclidNorm (w k) := hadamard_ineq w
      _ ≤ ∏ k : Fin n, (succMin B k + ε) := by
        refine Finset.prod_le_prod (fun k _ => euclidNorm_nonneg _) (fun k _ => ?_)
        simpa using hw_norm k
  have htend : Filter.Tendsto (fun ε : ℝ => ∏ k : Fin n, (succMin B k + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ k : Fin n, succMin B k)) := by
    have hcont : Continuous (fun ε : ℝ => ∏ k : Fin n, (succMin B k + ε)) :=
      continuous_finsetProd Finset.univ fun k _ => continuous_const.add continuous_id
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa only [add_zero] using h0
  exact ge_of_tendsto htend
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_mem => hε ε hε_mem)

lemma latticeCovol_div_factorial_le_prod_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) :
    latticeCovol B / (Nat.factorial n : ℝ) ≤ ∏ k : Fin n, succMin B k := by
  have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  exact le_trans (div_le_self (abs_nonneg _) hfac) (latticeCovol_le_prod_succMin B hB)

end SuccessiveMinima

section LLLReduction

/-- Frobenius norm of a real matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def frobeniusNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2)

lemma frobeniusNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

lemma euclidNorm_mulVec_le_frobeniusNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    euclidNorm (M *ᵥ v) ≤ frobeniusNorm M * euclidNorm v := by
  rw [euclidNorm, frobeniusNorm, euclidNorm, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (M i j))]
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec, ← sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (M i) v
  simpa only [dotProduct, euclidNormSq_def, sq] using hcs

lemma exists_embedding_det_ne_zero {n : ℕ} :
    ∀ k : ℕ, ∀ z : Fin k → (Fin n → ℝ), LinearIndependent ℝ z →
      ∃ ι : Fin k ↪ Fin n, (Matrix.of (fun j l => z j (ι l))).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro z _
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, ?_⟩
    simp
  | succ k ih =>
    intro z hz
    let z' : Fin k → (Fin n → ℝ) := fun j => z j.castSucc
    have hz' : LinearIndependent ℝ z' :=
      hz.comp Fin.castSucc (fun a b h => Fin.castSucc_injective k h)
    rcases ih z' hz' with ⟨ι', hdet'⟩
    let M' : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun j l => z' j (ι' l))
    have hM' : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdet'
    let α : Fin k → ℝ := (M'ᵀ)⁻¹ *ᵥ (fun l => z (Fin.last k) (ι' l))
    have hα : ∀ l : Fin k, ∑ j : Fin k, α j * z' j (ι' l) = z (Fin.last k) (ι' l) := by
      intro l
      have hmul : M'ᵀ *ᵥ α = fun l => z (Fin.last k) (ι' l) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M'ᵀ (by simpa [Matrix.det_transpose] using hM'),
          Matrix.one_mulVec]
      have hl := congrFun hmul l
      simpa [Matrix.mulVec, dotProduct, M', mul_comm] using hl
    have hne : z (Fin.last k) ≠ ∑ j : Fin k, α j • z' j := by
      intro heq
      have h0 : (∑ j : Fin k, α j • z j.castSucc) + (-1 : ℝ) • z (Fin.last k) = 0 := by
        rw [← heq]
        simp
      let g : Fin (k + 1) → ℝ := Fin.snoc α (-1)
      have hg : ∑ j : Fin (k + 1), g j • z j = 0 := by
        rw [Fin.sum_univ_castSucc]
        simpa [g] using h0
      have hg0 := (Fintype.linearIndependent_iff.mp hz) g hg (Fin.last k)
      simp [g] at hg0
    have hex : ∃ c : Fin n, z (Fin.last k) c ≠ ∑ j : Fin k, α j * z' j c := by
      by_contra h
      push Not at h
      apply hne
      ext c
      simpa using h c
    rcases hex with ⟨c, hc⟩
    have hc_notMem : c ∉ Set.range ι' := by
      rintro ⟨l, rfl⟩
      exact hc (hα l).symm
    let ιfun : Fin (k + 1) → Fin n := Fin.snoc ι' c
    have hι_inj : Function.Injective ιfun := by
      intro a b hab
      rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simp only [ιfun, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (ι'.injective hab)
      · simp only [ιfun, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact absurd ⟨i, hab⟩ hc_notMem
      · simp only [ιfun, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact absurd ⟨j, hab.symm⟩ hc_notMem
      · rfl
    refine ⟨⟨ιfun, hι_inj⟩, ?_⟩
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of (fun j l => z j (ιfun l))
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of (Fin.snoc (fun j l => M j.castSucc l)
        (fun l => M (Fin.last k) l - ∑ j : Fin k, α j * M j.castSucc l))
    have hN_det : N.det = M.det := by
      have hrow : N = M.updateRow (Fin.last k)
          (fun l => M (Fin.last k) l - ∑ j : Fin k, α j * M j.castSucc l) := by
        ext i l
        refine Fin.lastCases ?_ ?_ i
        · simp [N]
        · intro j; simp [N]
      rw [hrow]
      have hdet_eq : ∀ s : Finset (Fin k),
          (M.updateRow (Fin.last k)
            (fun l => M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l)).det = M.det := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Matrix.updateRow_eq_self]
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          have heq : (fun l => M (Fin.last k) l - (α j * M j.castSucc l +
              ∑ j ∈ s, α j * M j.castSucc l)) =
              (fun l => (M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l) +
                (-α j) * M j.castSucc l) := by
            ext l; ring
          rw [heq]
          let M_s := M.updateRow (Fin.last k)
            (fun l => M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l)
          have h_upd : M.updateRow (Fin.last k)
              (fun l => (M (Fin.last k) l - ∑ j ∈ s, α j * M j.castSucc l) +
                (-α j) * M j.castSucc l) =
              M_s.updateRow (Fin.last k) (M_s (Fin.last k) + (-α j) • M_s j.castSucc) := by
            ext i l
            refine Fin.lastCases ?_ ?_ i
            · simp [M_s, Fin.castSucc_ne_last]
            · intro i'; simp [M_s]
          rw [h_upd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
          have hzero : (M_s.updateRow (Fin.last k) (M_s j.castSucc)).det = 0 :=
            Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last j).symm (by simp)
          rw [hzero, mul_zero, add_zero, Matrix.updateRow_eq_self, ih]
      exact hdet_eq Finset.univ
    have hN_block : N.det = (z (Fin.last k) c - ∑ j : Fin k, α j * z' j c) * M'.det := by
      have hlast : ∀ l : Fin k, N (Fin.last k) l.castSucc = 0 := by
        intro l
        simp only [N, Matrix.of_apply, Fin.snoc_last, M, ιfun, Fin.snoc_castSucc]
        exact sub_eq_zero.mpr (hα l).symm
      have hlast_c : N (Fin.last k) (Fin.last k) =
          z (Fin.last k) c - ∑ j : Fin k, α j * z' j c := by
        simp [N, M, ιfun, z']
      rw [Matrix.det_succ_row N (Fin.last k), Finset.sum_eq_single (Fin.last k)]
      · have hpow : (-1 : ℝ) ^ ((Fin.last k).val + (Fin.last k).val) = 1 := by
          simp [← two_mul, pow_mul]
        have hsub : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove = M' := by
          ext i l
          simp [N, M, M', ιfun, Fin.succAbove_last, z']
        rw [hpow, one_mul, hlast_c, hsub]
      · intro j _ hj
        rcases Fin.exists_castSucc_eq.mpr hj with ⟨l, rfl⟩
        simp [hlast l]
      · intro h; exact absurd (Finset.mem_univ _) h
    change M.det ≠ 0
    rw [← hN_det, hN_block]
    exact mul_ne_zero (sub_ne_zero.mpr hc) hdet'

lemma gsAux_congr_prefix {m₁ m₂ n : ℕ} (b₁ : Fin m₁ → (Fin n → ℝ))
    (b₂ : Fin m₂ → (Fin n → ℝ)) :
    ∀ k : ℕ,
      (∀ j (hj1 : j < m₁) (hj2 : j < m₂), j ≤ k →
        b₁ ⟨j, hj1⟩ = b₂ ⟨j, hj2⟩) →
      k < m₁ → k < m₂ → gsAux b₁ k = gsAux b₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hagree h1 h2
    unfold gsAux
    rw [dif_pos h1, dif_pos h2, hagree k h1 h2 (le_refl k)]
    congr 1
    refine Finset.sum_congr rfl fun ⟨j, hj⟩ _ => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hj1 : j < m₁ := lt_trans hjk h1
    have hj2 : j < m₂ := lt_trans hjk h2
    rw [dif_pos hj1, dif_pos hj2]
    have hgs : gsAux b₁ j = gsAux b₂ j :=
      ih j hjk (fun l hl1 hl2 hlj => hagree l hl1 hl2 (le_trans hlj (le_of_lt hjk))) hj1 hj2
    rw [hgs]

lemma gsVec_congr_prefix {m₁ m₂ n : ℕ} (b₁ : Fin m₁ → (Fin n → ℝ))
    (b₂ : Fin m₂ → (Fin n → ℝ)) (i₁ : Fin m₁) (i₂ : Fin m₂)
    (hi : i₁.val = i₂.val)
    (hagree : ∀ j (hj1 : j < m₁) (hj2 : j < m₂),
      j ≤ i₁.val → b₁ ⟨j, hj1⟩ = b₂ ⟨j, hj2⟩) :
    gsVec b₁ i₁ = gsVec b₂ i₂ := by
  rw [gsVec, gsVec, ← hi]
  exact gsAux_congr_prefix b₁ b₂ i₁.val hagree i₁.isLt (hi ▸ i₂.isLt)

lemma gsVec_comp_castLE {m n : ℕ} (b : Fin n → (Fin n → ℝ)) (hm : m ≤ n) (j : Fin m) :
    gsVec (fun l : Fin m => b (l.castLE hm)) j = gsVec b (j.castLE hm) :=
  gsVec_congr_prefix _ b j _ rfl (fun _ _ _ _ => rfl)

lemma prod_gsVec_comp_castLE {m n : ℕ} (b : Fin n → (Fin n → ℝ)) (hm : m ≤ n) :
    ∏ j : Fin m, euclidNorm (gsVec (fun l : Fin m => b (l.castLE hm)) j) =
      ∏ j : Fin m, euclidNorm (gsVec b (j.castLE hm)) :=
  Finset.prod_congr rfl fun j _ => congrArg euclidNorm (gsVec_comp_castLE b hm j)

lemma det_map_int_cast {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) :
    (Z.map (Int.cast : ℤ → ℝ)).det = (Z.det : ℝ) :=
  ((Int.castRingHom ℝ).map_det Z).symm

/-- The lattice basis `b_i = B *ᵥ (row_i Z)` of `B(ℤ^n)`. -/
noncomputable def zRowBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℝ :=
  B *ᵥ (fun j => (Z i j : ℝ))

lemma zRowBasis_linearIndependent {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    LinearIndependent ℝ (zRowBasis B Z) := by
  have hmat : Matrix.of (zRowBasis B Z) = Z.map (Int.cast : ℤ → ℝ) * Bᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, zRowBasis, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    rfl
  have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int_cast]
    exact_mod_cast hZ.ne_zero
  have hdet : (Matrix.of (zRowBasis B Z)).det ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hZdet hB.ne_zero
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- Size-reduction condition: `|μ_{i,j}| ≤ 1 / 2` for all `j < i`. -/
def SizeReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, j < i → |gsCoeff (zRowBasis B Z) i j| ≤ 1 / 2

/-- Lovász condition with parameter `δ = 3 / 4`. -/
def LovaszReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ k : Fin n, ∀ hk : k.val + 1 < n,
    (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k) ≤
      euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩ +
        gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z) k)

/-- The LLL potential `D(Z) = ∏_{k} ∏_{j ≤ k} ‖b_j^*‖^2`. -/
noncomputable def lllPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  ∏ k : Fin n, ∏ j : Fin (k.val + 1),
    euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩)

lemma lllPotential_pos {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    0 < lllPotential B Z := by
  have hli := zRowBasis_linearIndependent B hB Z hZ
  exact Finset.prod_pos fun k _ => Finset.prod_pos fun j _ =>
    euclidNormSq_gsVec_pos_of_linearIndependent hli _

lemma euclidNorm_proj_le {n m : ℕ} (ι : Fin m ↪ Fin n) (v : Fin n → ℝ) :
    euclidNorm (fun l => v (ι l)) ≤ euclidNorm v := by
  apply Real.sqrt_le_sqrt
  rw [euclidNormSq_def, euclidNormSq_def]
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      ∀ b ∈ Finset.univ, ι a = ι b → a = b :=
    fun a _ b _ h => ι.injective h
  calc ∑ l : Fin m, v (ι l) * v (ι l)
      = ∑ i ∈ Finset.image ι Finset.univ, v i * v i := by
        symm
        exact Finset.sum_image hinj
    _ ≤ ∑ i : Fin n, v i * v i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_self_nonneg (v i))

lemma prod_gsVec_int_ge_one {m n : ℕ} (z : Fin m → (Fin n → ℤ))
    (hz : LinearIndependent ℝ (fun j i => (z j i : ℝ))) :
    (1 : ℝ) ≤ ∏ j : Fin m, euclidNorm (gsVec (fun j i => (z j i : ℝ)) j) := by
  let zR : Fin m → (Fin n → ℝ) := fun j i => (z j i : ℝ)
  rcases exists_embedding_det_ne_zero m zR hz with ⟨ι, hdet⟩
  let M_int : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun j l => z j (ι l))
  have hM_eq : Matrix.of (fun j l => zR j (ι l)) = M_int.map (Int.cast : ℤ → ℝ) := rfl
  have hM_int_det : M_int.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hM_eq, det_map_int_cast, h0, Int.cast_zero]
  have h1_le : (1 : ℝ) ≤ |(Matrix.of (fun j l => zR j (ι l))).det| := by
    rw [hM_eq, det_map_int_cast]
    have : (1 : ℤ) ≤ |M_int.det| := Int.one_le_abs hM_int_det
    exact_mod_cast this
  let π : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v l => v (ι l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_le : ∀ v, euclidNorm (π v) ≤ 1 * euclidNorm v := by
    intro v; rw [one_mul]; exact euclidNorm_proj_le ι v
  calc (1 : ℝ) ≤ |(Matrix.of (fun j l => zR j (ι l))).det| := h1_le
    _ = ∏ j : Fin m, euclidNorm (gsVec (π ∘ zR) j) :=
        abs_det_eq_prod_euclidNorm_gsVec (π ∘ zR)
    _ ≤ 1 ^ m * ∏ j : Fin m, euclidNorm (gsVec zR j) :=
        prod_gsVec_map_le π hπ_le zR
    _ = ∏ j : Fin m, euclidNorm (gsVec zR j) := by simp

lemma prod_gsVec_inv_mul_ge {m n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (C : ℝ) (hCB : frobeniusNorm B⁻¹ ≤ C) (z : Fin m → (Fin n → ℤ))
    (hz : LinearIndependent ℝ (fun j i => (z j i : ℝ)))
    (b : Fin m → (Fin n → ℝ)) (hb : ∀ j, b j = B *ᵥ (fun i => (z j i : ℝ))) :
    (1 : ℝ) ≤ C ^ m * ∏ j : Fin m, euclidNorm (gsVec b j) := by
  have h1 := prod_gsVec_int_ge_one z hz
  let Tinv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => B⁻¹ *ᵥ v
      map_add' := fun u v => Matrix.mulVec_add B⁻¹ u v
      map_smul' := fun c v => Matrix.mulVec_smul B⁻¹ c v }
  have hTinv_le : ∀ v, euclidNorm (Tinv v) ≤ C * euclidNorm v := fun v =>
    le_trans (euclidNorm_mulVec_le_frobeniusNorm B⁻¹ v)
      (mul_le_mul_of_nonneg_right hCB (euclidNorm_nonneg v))
  have hz_eq : Tinv ∘ b = fun j i => (z j i : ℝ) := by
    ext j l
    dsimp [Tinv]
    rw [hb j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  calc (1 : ℝ) ≤ ∏ j : Fin m, euclidNorm (gsVec (fun j i => (z j i : ℝ)) j) := h1
    _ = ∏ j : Fin m, euclidNorm (gsVec (Tinv ∘ b) j) := by rw [hz_eq]
    _ ≤ C ^ m * ∏ j : Fin m, euclidNorm (gsVec b j) :=
        prod_gsVec_map_le Tinv hTinv_le b

lemma linearIndependent_int_cast_of_isUnit {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ)
    (hZ : IsUnit Z.det) :
    LinearIndependent ℝ (fun i j : Fin n => (Z i j : ℝ)) := by
  have hZdet : (Z.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [det_map_int_cast]
    exact_mod_cast hZ.ne_zero
  exact Matrix.linearIndependent_rows_of_det_ne_zero hZdet

lemma prod_gsVec_ge_of_isUnit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) (k : Fin n)
    (C : ℝ) (hC_pos : 0 < C) (hCB : frobeniusNorm B⁻¹ ≤ C) :
    (C ^ (k.val + 1))⁻¹ ≤ ∏ j : Fin (k.val + 1),
      euclidNorm (gsVec (zRowBasis B Z) (j.castLE k.isLt)) := by
  have hli_Z := linearIndependent_int_cast_of_isUnit Z hZ
  have hz_li : LinearIndependent ℝ
      (fun (j : Fin (k.val + 1)) l => (Z (j.castLE k.isLt) l : ℝ)) :=
    hli_Z.comp (Fin.castLE k.isLt) (Fin.castLE_injective k.isLt)
  have h2 := prod_gsVec_inv_mul_ge B hB C hCB
    (fun j l => Z (j.castLE k.isLt) l) hz_li
    (fun j => zRowBasis B Z (j.castLE k.isLt)) (fun _ => rfl)
  rw [prod_gsVec_comp_castLE (zRowBasis B Z) k.isLt] at h2
  rw [inv_le_iff_one_le_mul₀ (pow_pos hC_pos _)]
  rwa [mul_comm] at h2

lemma lllPotential_lower_bound {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    let C := max 1 (frobeniusNorm B⁻¹)
    ((C ^ (n * (n + 1))) ^ 2)⁻¹ ≤ lllPotential B Z := by
  intro C
  have hC : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCB : frobeniusNorm B⁻¹ ≤ C := le_max_right 1 _
  have hprod_sq : ∀ k : Fin n,
      ((C ^ (k.val + 1)) ^ 2)⁻¹ ≤ ∏ j : Fin (k.val + 1),
        euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_of_lt_of_le j.isLt k.isLt⟩) := by
    intro k
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hC_pos.le _))
      (prod_gsVec_ge_of_isUnit B hB Z hZ k C hC_pos hCB) 2
    rw [inv_pow, ← Finset.prod_pow] at hsq
    refine le_trans hsq (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
    exact euclidNorm_sq _
  have hC_ge_one : ∀ k : Fin n, ((C ^ (n + 1)) ^ 2)⁻¹ ≤ ((C ^ (k.val + 1)) ^ 2)⁻¹ := by
    intro k
    rw [inv_le_inv₀ (pow_pos (pow_pos hC_pos _) _) (pow_pos (pow_pos hC_pos _) _)]
    exact pow_le_pow_left₀ (pow_nonneg hC_pos.le _)
      (pow_le_pow_right₀ hC (Nat.succ_le_succ (le_of_lt k.isLt))) 2
  calc ((C ^ (n * (n + 1))) ^ 2)⁻¹
      = ∏ _k : Fin n, ((C ^ (n + 1)) ^ 2)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp only [inv_pow, ← pow_mul]
        congr 2; ring
    _ ≤ ∏ k : Fin n, ((C ^ (k.val + 1)) ^ 2)⁻¹ :=
        Finset.prod_le_prod (fun k _ => inv_nonneg.mpr (sq_nonneg _)) (fun k _ => hC_ge_one k)
    _ ≤ lllPotential B Z :=
        Finset.prod_le_prod (fun k _ => inv_nonneg.mpr (sq_nonneg _)) (fun k _ => hprod_sq k)

/-- Elementary row operation `row i ← row i + c • row j` on an integer matrix. -/
def addRow {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Z.updateRow i (Z i + c • Z j)

lemma det_addRow {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) {i j : Fin n}
    (hij : j ≠ i) (c : ℤ) :
    (addRow Z i j c).det = Z.det := by
  rw [addRow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hzero : (Z.updateRow i (Z j)).det = 0 :=
    Matrix.det_zero_of_row_eq hij.symm (by simp [hij])
  rw [hzero, mul_zero, add_zero, Matrix.updateRow_eq_self]

lemma zRowBasis_addRow_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) :
    zRowBasis B (addRow Z i j c) i = zRowBasis B Z i + (c : ℝ) • zRowBasis B Z j := by
  ext l
  simp only [zRowBasis, addRow, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
    Int.cast_add, Int.cast_mul, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma zRowBasis_addRow_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (c : ℤ) {l : Fin n} (hl : l ≠ i) :
    zRowBasis B (addRow Z i j c) l = zRowBasis B Z l := by
  ext r
  simp [zRowBasis, addRow, Matrix.updateRow_ne hl]

lemma span_gsVec_proj_eq {m n : ℕ} (b : Fin m → (Fin n → ℝ)) (i : Fin m)
    {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i })) :
    v = ∑ r : Fin m, if r < i then
      (if euclidNormSq (gsVec b r) = 0 then 0
        else (v ⬝ᵥ gsVec b r) / euclidNormSq (gsVec b r)) • gsVec b r else 0 := by
  set s := ∑ r : Fin m, if r < i then
    (if euclidNormSq (gsVec b r) = 0 then 0
      else (v ⬝ᵥ gsVec b r) / euclidNormSq (gsVec b r)) • gsVec b r else 0
  set u := v - s
  have hu_mem : u ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i }) := by
    refine Submodule.sub_mem _ hv ?_
    change (∑ r : Fin m, _) ∈ _
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hri : r < i
    · rw [if_pos hri]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hri, rfl⟩)
    · rw [if_neg hri]
      exact (Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i })).zero_mem
  have hu_orth : ∀ r : Fin m, r < i → u ⬝ᵥ gsVec b r = 0 := by
    intro r hri
    rw [show u = v - s from rfl, sub_dotProduct, sum_dotProduct]
    have hterm : ∀ l : Fin m,
        (if l < i then (if euclidNormSq (gsVec b l) = 0 then 0
          else (v ⬝ᵥ gsVec b l) / euclidNormSq (gsVec b l)) • gsVec b l else 0) ⬝ᵥ
          gsVec b r =
        if l = r then v ⬝ᵥ gsVec b r else 0 := by
      intro l
      by_cases hlr : l = r
      · subst hlr
        rw [if_pos hri, if_pos rfl, smul_dotProduct]
        split_ifs with h0
        · rw [euclidNormSq_eq_zero.mp h0, dotProduct_zero, dotProduct_zero, smul_zero]
        · rw [euclidNormSq] at h0 ⊢
          change ((v ⬝ᵥ gsVec b l) / (gsVec b l ⬝ᵥ gsVec b l)) *
            (gsVec b l ⬝ᵥ gsVec b l) = v ⬝ᵥ gsVec b l
          exact div_mul_cancel₀ _ h0
      · rw [if_neg hlr]
        by_cases hli : l < i
        · rw [if_pos hli, smul_dotProduct, gsVec_dot_gsVec_ne b hlr, smul_zero]
        · rw [if_neg hli, zero_dotProduct]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sub_self _
  have hu_dot : ∀ w ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < i }),
      u ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, hri, rfl⟩
      exact hu_orth r hri
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  exact sub_eq_zero.mp (euclidNormSq_eq_zero.mp (hu_dot u hu_mem))

lemma gsVec_addRow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j : Fin n} (hji : j < i) (c : ℤ) :
    ∀ l : Fin n, gsVec (zRowBasis B (addRow Z i j c)) l = gsVec (zRowBasis B Z) l := by
  intro l
  have hstrong : ∀ k : ℕ, ∀ l : Fin n, l.val ≤ k →
      gsVec (zRowBasis B (addRow Z i j c)) l = gsVec (zRowBasis B Z) l := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have hl0 : l.val = 0 := Nat.eq_zero_of_le_zero hl
      have hli : l ≠ i := by
        intro h
        rw [h] at hl0
        omega
      rw [gsVec_eq, gsVec_eq, zRowBasis_addRow_ne B Z i j c hli]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hml
      · exfalso; omega
      · rfl
    | succ k ih =>
      intro l hl
      have hprev : ∀ m : Fin n, m < l →
          gsVec (zRowBasis B (addRow Z i j c)) m = gsVec (zRowBasis B Z) m :=
        fun m hml => ih m (by omega)
      by_cases hli : l = i
      · subst hli
        set b := zRowBasis B Z
        set b' := zRowBasis B (addRow Z l j c)
        have hb' : b' l = b l + (c : ℝ) • b j := zRowBasis_addRow_self B Z l j c
        have hmem : (c : ℝ) • b j ∈
            Submodule.span ℝ (Set.image (gsVec b) { r : Fin n | r < l }) := by
          refine Submodule.smul_mem _ _ ?_
          have hbj := gsVec_mem_span_gsVec_le b j.val j (le_refl _)
          exact Submodule.span_mono (Set.image_mono fun r hr => lt_of_le_of_lt hr hji) hbj
        have hproj := span_gsVec_proj_eq b l hmem
        rw [gsVec_eq b' l, gsVec_eq b l, hb']
        have hsum_eq : (∑ m : Fin n, if m < l then gsCoeff b' l m • gsVec b' m else 0) =
            (∑ m : Fin n, if m < l then gsCoeff b l m • gsVec b m else 0) +
              (c : ℝ) • b j := by
          conv_rhs => rw [hproj, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hml : m < l
          · rw [if_pos hml, if_pos hml, if_pos hml, hprev m hml]
            dsimp only [gsCoeff]
            rw [hprev m hml, hb', add_dotProduct]
            by_cases h0 : euclidNormSq (gsVec b m) = 0
            · simp [h0]
            · simp [h0, add_div, add_smul]
          · rw [if_neg hml, if_neg hml, if_neg hml, add_zero]
        rw [hsum_eq]
        abel
      · rw [gsVec_eq, gsVec_eq, zRowBasis_addRow_ne B Z i j c hli]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hml
        · rw [hprev m hml, gsCoeff, gsCoeff, hprev m hml, zRowBasis_addRow_ne B Z i j c hli]
        · rfl
  exact hstrong l.val l (le_refl _)

lemma gsCoeff_addRow_self {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) {i j : Fin n} (hji : j < i) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) i j = gsCoeff (zRowBasis B Z) i j + (c : ℝ) := by
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hne : euclidNormSq (gsVec (zRowBasis B Z) j) ≠ 0 :=
    ne_of_gt (euclidNormSq_gsVec_pos_of_linearIndependent hli j)
  have hgs : gsVec (zRowBasis B (addRow Z i j c)) j = gsVec (zRowBasis B Z) j :=
    gsVec_addRow B Z hji c j
  rw [gsCoeff, gsCoeff, hgs, if_neg hne, if_neg hne, zRowBasis_addRow_self, add_dotProduct,
    smul_dotProduct, add_div]
  have hbj : zRowBasis B Z j ⬝ᵥ gsVec (zRowBasis B Z) j =
      euclidNormSq (gsVec (zRowBasis B Z) j) := by
    conv_lhs => rw [b_eq_gsVec_add (zRowBasis B Z) j]
    rw [add_dotProduct, sum_dotProduct]
    have hsum : (∑ r : Fin n, (if r < j then
        gsCoeff (zRowBasis B Z) j r • gsVec (zRowBasis B Z) r else 0) ⬝ᵥ
        gsVec (zRowBasis B Z) j) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hrj
      · rw [smul_dotProduct, gsVec_dot_gsVec_ne _ (ne_of_lt hrj), smul_zero]
      · rw [zero_dotProduct]
    rw [hsum, add_zero, euclidNormSq]
  rw [hbj, smul_eq_mul, mul_div_cancel_right₀ _ hne]

lemma gsCoeff_addRow_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j m : Fin n} (hji : j < i) (hjm : j < m) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) i m = gsCoeff (zRowBasis B Z) i m := by
  have hgs : gsVec (zRowBasis B (addRow Z i j c)) m = gsVec (zRowBasis B Z) m :=
    gsVec_addRow B Z hji c m
  rw [gsCoeff, gsCoeff, hgs, zRowBasis_addRow_self, add_dotProduct, smul_dotProduct]
  have hdot : zRowBasis B Z j ⬝ᵥ gsVec (zRowBasis B Z) m = 0 := by
    have hbj := gsVec_mem_span_gsVec_le (zRowBasis B Z) j.val j (le_refl _)
    generalize zRowBasis B Z j = v at hbj ⊢
    induction hbj using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨r, hrj, rfl⟩
      exact gsVec_dot_gsVec_ne _ (ne_of_lt (lt_of_le_of_lt hrj hjm))
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  rw [hdot, smul_zero, add_zero]

lemma gsCoeff_addRow_of_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ)
    {i j l m : Fin n} (hji : j < i) (hli : l ≠ i) (c : ℤ) :
    gsCoeff (zRowBasis B (addRow Z i j c)) l m = gsCoeff (zRowBasis B Z) l m := by
  rw [gsCoeff, gsCoeff, gsVec_addRow B Z hji c m, zRowBasis_addRow_ne B Z i j c hli]

lemma exists_sizeReduced_row {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (i : Fin n) :
    ∀ s : ℕ, s ≤ i.val →
      ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det →
        (∀ l m : Fin n, l < i → m < l → |gsCoeff (zRowBasis B Z) l m| ≤ 1 / 2) →
        (∀ m : Fin n, m < i → s ≤ m.val → |gsCoeff (zRowBasis B Z) i m| ≤ 1 / 2) →
        ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z.det ∧
          (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z) l) ∧
          (∀ l m : Fin n, l < i → m < l → |gsCoeff (zRowBasis B Z') l m| ≤ 1 / 2) ∧
          (∀ m : Fin n, m < i → |gsCoeff (zRowBasis B Z') i m| ≤ 1 / 2) := by
  intro s
  induction s with
  | zero =>
    intro _ Z hZ hprev hcurr
    exact ⟨Z, rfl, fun _ => rfl, hprev, fun m hm => hcurr m hm (Nat.zero_le _)⟩
  | succ s ih =>
    intro hs Z hZ hprev hcurr
    let j : Fin n := ⟨s, by omega⟩
    have hji : j < i := by show s < i.val; omega
    let c : ℤ := -round (gsCoeff (zRowBasis B Z) i j)
    let Z₁ := addRow Z i j c
    have hdet1 : Z₁.det = Z.det := det_addRow Z (ne_of_lt hji) c
    have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ
    have hgs1 : ∀ l, gsVec (zRowBasis B Z₁) l = gsVec (zRowBasis B Z) l :=
      gsVec_addRow B Z hji c
    have hprev1 : ∀ l m : Fin n, l < i → m < l →
        |gsCoeff (zRowBasis B Z₁) l m| ≤ 1 / 2 := by
      intro l m hli hml
      rw [gsCoeff_addRow_of_ne B Z hji (ne_of_lt hli) c]
      exact hprev l m hli hml
    have hcurr1 : ∀ m : Fin n, m < i → s ≤ m.val →
        |gsCoeff (zRowBasis B Z₁) i m| ≤ 1 / 2 := by
      intro m hmi hm_ge
      by_cases hmj : m = j
      · subst hmj
        rw [gsCoeff_addRow_self B hB Z hZ hji c]
        simp only [c, Int.cast_neg, ← sub_eq_add_neg]
        exact abs_sub_round _
      · have hjm : j < m := by
          show s < m.val
          have : m.val ≠ s := fun h => hmj (Fin.ext h)
          omega
        rw [gsCoeff_addRow_gt B Z hji hjm c]
        exact hcurr m hmi hjm
    rcases ih (by omega) Z₁ hZ1 hprev1 hcurr1 with ⟨Z', hdet', hgs', hprev', hcurr'⟩
    exact ⟨Z', hdet'.trans hdet1, fun l => (hgs' l).trans (hgs1 l), hprev', hcurr'⟩

lemma exists_sizeReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) :
    ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z.det ∧
      (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z) l) ∧
      SizeReduced B Z' := by
  have hstrong : ∀ s : ℕ, s ≤ n →
      ∀ Z₀ : Matrix (Fin n) (Fin n) ℤ, IsUnit Z₀.det →
        (∀ l m : Fin n, l.val < n - s → m < l →
          |gsCoeff (zRowBasis B Z₀) l m| ≤ 1 / 2) →
        ∃ Z' : Matrix (Fin n) (Fin n) ℤ, Z'.det = Z₀.det ∧
          (∀ l, gsVec (zRowBasis B Z') l = gsVec (zRowBasis B Z₀) l) ∧
          SizeReduced B Z' := by
    intro s
    induction s with
    | zero =>
      intro _ Z₀ _ hred
      refine ⟨Z₀, rfl, fun _ => rfl, fun i j hji => hred i j (by omega) hji⟩
    | succ s ih =>
      intro hs Z₀ hZ₀ hprev
      let i : Fin n := ⟨n - (s + 1), by omega⟩
      have hprev_i : ∀ l m : Fin n, l < i → m < l →
          |gsCoeff (zRowBasis B Z₀) l m| ≤ 1 / 2 :=
        fun l m hli hml => hprev l m hli hml
      have hcurr_i : ∀ m : Fin n, m < i → i.val ≤ m.val →
          |gsCoeff (zRowBasis B Z₀) i m| ≤ 1 / 2 :=
        fun m hmi hmge => absurd hmi (not_lt.mpr hmge)
      rcases exists_sizeReduced_row B hB i i.val (le_refl _) Z₀ hZ₀ hprev_i hcurr_i with
        ⟨Z₁, hdet1, hgs1, hprev1, hcurr1⟩
      have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ₀
      have hprev_next : ∀ l m : Fin n, l.val < n - s → m < l →
          |gsCoeff (zRowBasis B Z₁) l m| ≤ 1 / 2 := by
        intro l m hls hml
        by_cases hli : l < i
        · exact hprev1 l m hli hml
        · have hle : l = i := by
            apply Fin.ext
            show l.val = n - (s + 1)
            have : ¬ l.val < n - (s + 1) := hli
            omega
          subst hle
          exact hcurr1 m hml
      rcases ih (by omega) Z₁ hZ1 hprev_next with ⟨Z', hdet', hgs', hred'⟩
      exact ⟨Z', hdet'.trans hdet1, fun l => (hgs' l).trans (hgs1 l), hred'⟩
  exact hstrong n (le_refl _) Z hZ (fun l _ hl => absurd hl (by omega))

def swapRows {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    Matrix (Fin n) (Fin n) ℤ :=
  Z.submatrix (Equiv.swap k ⟨k.val + 1, hk⟩) id

lemma det_swapRows {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    (swapRows Z k hk).det = -Z.det := by
  rw [swapRows, Matrix.det_permute]
  have hne : k ≠ ⟨k.val + 1, hk⟩ := fun h => by
    have := congrArg Fin.val h
    simp at this
  rw [Equiv.Perm.sign_swap hne]
  simp

lemma zRowBasis_swapRows {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) (l : Fin n) :
    zRowBasis B (swapRows Z k hk) l = zRowBasis B Z (Equiv.swap k ⟨k.val + 1, hk⟩ l) := by
  ext j
  simp [zRowBasis, swapRows, Matrix.submatrix_apply]

lemma gsVec_swapRows_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) {l : Fin n} (hl : l < k) :
    gsVec (zRowBasis B (swapRows Z k hk)) l = gsVec (zRowBasis B Z) l := by
  refine gsVec_congr_prefix (zRowBasis B (swapRows Z k hk)) (zRowBasis B Z) l l rfl
    (fun m hm1 hm2 hml => ?_)
  rw [zRowBasis_swapRows]
  have hm_ne_k : (⟨m, hm1⟩ : Fin n) ≠ k := ne_of_lt (lt_of_le_of_lt hml hl)
  have hm_ne_k1 : (⟨m, hm1⟩ : Fin n) ≠ ⟨k.val + 1, hk⟩ := fun h => by
    have h1 : m < k.val := lt_of_le_of_lt hml hl
    have h2 : m = k.val + 1 := congrArg Fin.val h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hm_ne_k hm_ne_k1]

lemma gsVec_eq_of_span_eq {m n : ℕ} (b b' : Fin m → Fin n → ℝ) (l : Fin m)
    (hbl : b' l = b l)
    (hspan_b : Submodule.span ℝ (Set.image b { r : Fin m | r < l }) =
      Submodule.span ℝ (Set.image b' { r : Fin m | r < l })) :
    gsVec b' l = gsVec b l := by
  have hspan_gs : Submodule.span ℝ (Set.image (gsVec b) { r : Fin m | r < l }) =
      Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, hrl, rfl⟩
      have hr_b : gsVec b r ∈ Submodule.span ℝ (Set.image b { s : Fin m | s < l }) := by
        have hle : Submodule.span ℝ (Set.image b { s : Fin m | s ≤ r }) ≤
            Submodule.span ℝ (Set.image b { s : Fin m | s < l }) :=
          Submodule.span_le.mpr fun _ ⟨s, (hs : s ≤ r), h⟩ =>
            h ▸ Submodule.subset_span ⟨s, lt_of_le_of_lt hs hrl, rfl⟩
        exact hle (gsVec_mem_span_le b r.val r (le_refl _))
      rw [hspan_b] at hr_b
      have hb'_gs : Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) ≤
          Submodule.span ℝ (Set.image (gsVec b') { s : Fin m | s < l }) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, hsl, rfl⟩
        have hle : Submodule.span ℝ (Set.image (gsVec b') { t : Fin m | t ≤ s }) ≤
            Submodule.span ℝ (Set.image (gsVec b') { t : Fin m | t < l }) :=
          Submodule.span_le.mpr fun _ ⟨t, (ht : t ≤ s), h⟩ =>
            h ▸ Submodule.subset_span ⟨t, lt_of_le_of_lt ht hsl, rfl⟩
        exact hle (gsVec_mem_span_gsVec_le b' s.val s (le_refl _))
      exact hb'_gs hr_b
    · rintro _ ⟨r, hrl, rfl⟩
      have hr_b' : gsVec b' r ∈ Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) := by
        have hle : Submodule.span ℝ (Set.image b' { s : Fin m | s ≤ r }) ≤
            Submodule.span ℝ (Set.image b' { s : Fin m | s < l }) :=
          Submodule.span_le.mpr fun _ ⟨s, (hs : s ≤ r), h⟩ =>
            h ▸ Submodule.subset_span ⟨s, lt_of_le_of_lt hs hrl, rfl⟩
        exact hle (gsVec_mem_span_le b' r.val r (le_refl _))
      rw [← hspan_b] at hr_b'
      have hb_gs : Submodule.span ℝ (Set.image b { s : Fin m | s < l }) ≤
          Submodule.span ℝ (Set.image (gsVec b) { s : Fin m | s < l }) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨s, hsl, rfl⟩
        have hle : Submodule.span ℝ (Set.image (gsVec b) { t : Fin m | t ≤ s }) ≤
            Submodule.span ℝ (Set.image (gsVec b) { t : Fin m | t < l }) :=
          Submodule.span_le.mpr fun _ ⟨t, (ht : t ≤ s), h⟩ =>
            h ▸ Submodule.subset_span ⟨t, lt_of_le_of_lt ht hsl, rfl⟩
        exact hle (gsVec_mem_span_gsVec_le b s.val s (le_refl _))
      exact hb_gs hr_b'
  have hsub_mem : ∀ (v : Fin m → Fin n → ℝ) (i : Fin m),
      v i - gsVec v i ∈ Submodule.span ℝ (Set.image (gsVec v) { r : Fin m | r < i }) := by
    intro v i
    have heq : v i - gsVec v i =
        ∑ r : Fin m, if r < i then gsCoeff v i r • gsVec v r else 0 := by
      rw [gsVec_eq v i]; abel
    rw [heq]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hri : r < i
    · rw [if_pos hri]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hri, rfl⟩)
    · rw [if_neg hri]; exact Submodule.zero_mem _
  have hu_mem : gsVec b' l - gsVec b l ∈
      Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }) := by
    have h1 := hsub_mem b' l
    have h2 := hsub_mem b l
    rw [hspan_gs] at h2
    have hsub : (b l - gsVec b l) - (b' l - gsVec b' l) = gsVec b' l - gsVec b l := by
      rw [hbl]; abel
    rw [← hsub]
    exact Submodule.sub_mem _ h2 h1
  have hu_orth : ∀ w ∈ Submodule.span ℝ (Set.image (gsVec b') { r : Fin m | r < l }),
      (gsVec b' l - gsVec b l) ⬝ᵥ w = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, hrl, rfl⟩
      have h1 : gsVec b' l ⬝ᵥ gsVec b' r = 0 := gsVec_dot_gsVec_ne b' (ne_of_gt hrl)
      have hr_in : gsVec b' r ∈
          Submodule.span ℝ (Set.image (gsVec b) { s : Fin m | s < l }) := by
        rw [hspan_gs]; exact Submodule.subset_span ⟨r, hrl, rfl⟩
      have h2 : gsVec b l ⬝ᵥ gsVec b' r = 0 := by
        generalize gsVec b' r = y at hr_in ⊢
        induction hr_in using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨s, hsl, rfl⟩
          exact gsVec_dot_gsVec_ne b (ne_of_gt hsl)
        | zero => exact dotProduct_zero _
        | add a c _ _ ha hc => rw [dotProduct_add, ha, hc, add_zero]
        | smul a c _ hc => rw [dotProduct_smul, hc, smul_zero]
      rw [sub_dotProduct, h1, h2, sub_zero]
    | zero => exact dotProduct_zero _
    | add a c _ _ ha hc => rw [dotProduct_add, ha, hc, add_zero]
    | smul a c _ hc => rw [dotProduct_smul, hc, smul_zero]
  have hu0 : euclidNormSq (gsVec b' l - gsVec b l) = 0 := by
    rw [euclidNormSq_def]
    exact hu_orth _ hu_mem
  exact sub_eq_zero.mp (euclidNormSq_eq_zero.mp hu0)

lemma gsVec_swapRows_gt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) {l : Fin n} (hl : k.val + 1 < l.val) :
    gsVec (zRowBasis B (swapRows Z k hk)) l = gsVec (zRowBasis B Z) l := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hbl : b' l = b l := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows]
    have hl_ne_k : l ≠ k := fun h => by have := congrArg Fin.val h; omega
    have hl_ne_k1 : l ≠ k₁ := fun h => by
      have := congrArg Fin.val h
      simp [k₁] at this
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hl_ne_k hl_ne_k1]
  have hswap_lt : ∀ m : Fin n, m < l → Equiv.swap k k₁ m < l := by
    intro m hml
    by_cases hmk : m = k
    · subst hmk
      rw [Equiv.swap_apply_left]
      exact hl
    · by_cases hmk1 : m = k₁
      · subst hmk1; simp only [Equiv.swap_apply_right]; show k.val < l.val; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hmk hmk1]; exact hml
  have hspan_b : Submodule.span ℝ (Set.image b { m : Fin n | m < l }) =
      Submodule.span ℝ (Set.image b' { m : Fin n | m < l }) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨m, hml, rfl⟩
      refine Submodule.subset_span ⟨Equiv.swap k k₁ m, hswap_lt m hml, ?_⟩
      dsimp only [b, b']
      rw [zRowBasis_swapRows, Equiv.swap_apply_self]
    · rintro _ ⟨m, hml, rfl⟩
      refine Submodule.subset_span ⟨Equiv.swap k k₁ m, hswap_lt m hml, ?_⟩
      dsimp only [b, b']
      rw [zRowBasis_swapRows]
  exact gsVec_eq_of_span_eq b b' l hbl hspan_b

lemma gsVec_swapRows_k {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : k.val + 1 < n) :
    gsVec (zRowBasis B (swapRows Z k hk)) k =
      gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩ +
        gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z) k := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hbk' : b' k = b k₁ := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows, Equiv.swap_apply_left]
  have hgs_lt : ∀ m : Fin n, m < k → gsVec b' m = gsVec b m :=
    fun m hm => gsVec_swapRows_lt B Z k hk hm
  have hcoeff_lt : ∀ m : Fin n, m < k → gsCoeff b' k m = gsCoeff b k₁ m := by
    intro m hm
    rw [gsCoeff, gsCoeff, hbk', hgs_lt m hm]
  rw [gsVec_eq b' k]
  have hsum1 : (∑ m : Fin n, if m < k then gsCoeff b' k m • gsVec b' m else 0) =
      ∑ m : Fin n, if m < k then gsCoeff b k₁ m • gsVec b m else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [hcoeff_lt m hm, hgs_lt m hm]
    · rfl
  rw [hsum1, hbk']
  conv_lhs => rw [b_eq_gsVec_add b k₁]
  have hsum2 : (∑ m : Fin n, if m < k₁ then gsCoeff b k₁ m • gsVec b m else 0) =
      (∑ m : Fin n, if m < k then gsCoeff b k₁ m • gsVec b m else 0) +
        gsCoeff b k₁ k • gsVec b k := by
    have hsplit : (∑ m : Fin n, if m = k then gsCoeff b k₁ k • gsVec b k else 0) =
        gsCoeff b k₁ k • gsVec b k := by
      simp
    have hsum_eq : (∑ m : Fin n, if m < k₁ then gsCoeff b k₁ m • gsVec b m else 0) =
        ∑ m : Fin n, ((if m < k then gsCoeff b k₁ m • gsVec b m else 0) +
          (if m = k then gsCoeff b k₁ k • gsVec b k else 0)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmk : m < k
      · have hmk1 : m < k₁ := lt_trans hmk (by show k.val < k.val + 1; omega)
        have hne : m ≠ k := ne_of_lt hmk
        rw [if_pos hmk1, if_pos hmk, if_neg hne, add_zero]
      · by_cases hmeq : m = k
        · subst hmeq
          have hmk1 : m < k₁ := by show m.val < m.val + 1; omega
          rw [if_pos hmk1, if_neg hmk, if_pos rfl, zero_add]
        · have hmk1 : ¬ (m < k₁) := by
            show ¬ (m.val < k.val + 1)
            have h1 : ¬ (m.val < k.val) := hmk
            have h2 : m.val ≠ k.val := fun h => hmeq (Fin.ext h)
            omega
          rw [if_neg hmk1, if_neg hmk, if_neg hmeq, add_zero]
    rw [hsum_eq, Finset.sum_add_distrib, hsplit]
  rw [hsum2]
  abel

lemma euclidNormSq_gsVec_swapRows_k {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) k) =
      euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) +
        (gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k) ^ 2 *
          euclidNormSq (gsVec (zRowBasis B Z) k) := by
  let b := zRowBasis B Z
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  rw [gsVec_swapRows_k B Z k hk]
  conv_lhs => rw [euclidNormSq]
  have hne : k₁ ≠ k := fun h => by
    have := congrArg Fin.val h
    simp [k₁] at this
  have hdot : gsVec b k₁ ⬝ᵥ gsVec b k = 0 := gsVec_dot_gsVec_ne b hne
  have hdot' : gsVec b k ⬝ᵥ gsVec b k₁ = 0 := by
    rw [dotProduct_comm]
    exact hdot
  dsimp only [b, k₁] at hdot hdot' ⊢
  rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, hdot, hdot', smul_zero, add_zero, zero_add]
  simp only [smul_eq_mul]
  rw [← euclidNormSq, ← euclidNormSq]
  ring

lemma euclidNormSq_gsVec_swapRows_prod {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) k) *
      euclidNormSq (gsVec (zRowBasis B (swapRows Z k hk)) ⟨k.val + 1, hk⟩) =
      euclidNormSq (gsVec (zRowBasis B Z) k) *
        euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hli' := zRowBasis_linearIndependent B hB (swapRows Z k hk)
    (by rw [det_swapRows]; exact hZ.neg)
  have hN0_pos : 0 < euclidNormSq (gsVec b k) := euclidNormSq_gsVec_pos_of_linearIndependent hli k
  have hN1_pos : 0 < euclidNormSq (gsVec b k₁) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli k₁
  have hN'0_pos : 0 < euclidNormSq (gsVec b' k) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli' k
  let μ := gsCoeff b k₁ k
  let ν := gsCoeff b' k₁ k
  have hbk1' : b' k₁ = b k := by
    dsimp only [b, b']
    rw [zRowBasis_swapRows, Equiv.swap_apply_right]
  have hgs_lt : ∀ m : Fin n, m < k → gsVec b' m = gsVec b m :=
    fun m hm => gsVec_swapRows_lt B Z k hk hm
  have hcoeff_lt : ∀ m : Fin n, m < k → gsCoeff b' k₁ m = gsCoeff b k m := by
    intro m hm
    rw [gsCoeff, gsCoeff, hbk1', hgs_lt m hm]
  have hgs_k1' : gsVec b' k₁ = gsVec b k - ν • gsVec b' k := by
    rw [gsVec_eq b' k₁, hbk1']
    have hsum1 : (∑ m : Fin n, if m < k₁ then gsCoeff b' k₁ m • gsVec b' m else 0) =
        (∑ m : Fin n, if m < k then gsCoeff b k m • gsVec b m else 0) + ν • gsVec b' k := by
      have hsplit : (∑ m : Fin n, if m = k then ν • gsVec b' k else 0) =
          ν • gsVec b' k := by
        simp
      have hsum_eq : (∑ m : Fin n, if m < k₁ then gsCoeff b' k₁ m • gsVec b' m else 0) =
          ∑ m : Fin n, ((if m < k then gsCoeff b k m • gsVec b m else 0) +
            (if m = k then ν • gsVec b' k else 0)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmk : m < k
        · have hmk1 : m < k₁ := lt_trans hmk (by show k.val < k.val + 1; omega)
          have hne : m ≠ k := ne_of_lt hmk
          rw [if_pos hmk1, if_pos hmk, if_neg hne, add_zero, hcoeff_lt m hmk, hgs_lt m hmk]
        · by_cases hmeq : m = k
          · subst hmeq
            have hmk1 : m < k₁ := by show m.val < m.val + 1; omega
            rw [if_pos hmk1, if_neg hmk, if_pos rfl, zero_add]
          · have hmk1 : ¬ (m < k₁) := by
              show ¬ (m.val < k.val + 1)
              have h1 : ¬ (m.val < k.val) := hmk
              have h2 : m.val ≠ k.val := fun h => hmeq (Fin.ext h)
              omega
            rw [if_neg hmk1, if_neg hmk, if_neg hmeq, add_zero]
      rw [hsum_eq, Finset.sum_add_distrib, hsplit]
    rw [hsum1]
    conv_lhs => rw [b_eq_gsVec_add b k]
    abel
  have hdot_b : b k ⬝ᵥ gsVec b' k = μ * euclidNormSq (gsVec b k) := by
    dsimp only [b, b']
    rw [gsVec_swapRows_k B Z k hk]
    conv_lhs => rw [b_eq_gsVec_add (zRowBasis B Z) k]
    have hsum0 : (∑ m : Fin n, if m < k then
        gsCoeff (zRowBasis B Z) k m • gsVec (zRowBasis B Z) m else 0) ⬝ᵥ
        (gsVec (zRowBasis B Z) k₁ + μ • gsVec (zRowBasis B Z) k) = 0 := by
      rw [sum_dotProduct]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hmk
      · rw [smul_dotProduct, dotProduct_add, dotProduct_smul,
          gsVec_dot_gsVec_ne _ (ne_of_lt (lt_trans hmk (by show k.val < k.val + 1; omega))),
          gsVec_dot_gsVec_ne _ (ne_of_lt hmk), smul_zero, add_zero, smul_zero]
      · rw [zero_dotProduct]
    rw [add_dotProduct, hsum0, add_zero, dotProduct_add, dotProduct_smul]
    have hkk1 : gsVec (zRowBasis B Z) k ⬝ᵥ gsVec (zRowBasis B Z) k₁ = 0 :=
      gsVec_dot_gsVec_ne _ (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
    dsimp only [μ, b]
    rw [hkk1, zero_add, smul_eq_mul, ← euclidNormSq]
  have hν : ν = μ * euclidNormSq (gsVec b k) / euclidNormSq (gsVec b' k) := by
    dsimp [ν, gsCoeff]
    rw [if_neg (ne_of_gt hN'0_pos), hbk1', hdot_b]
  have hN'0 : euclidNormSq (gsVec b' k) =
      euclidNormSq (gsVec b k₁) + μ ^ 2 * euclidNormSq (gsVec b k) :=
    euclidNormSq_gsVec_swapRows_k B Z k hk
  have hgs_k1'' : gsVec b' k₁ =
      (1 - ν * μ) • gsVec b k + (-ν) • gsVec b k₁ := by
    rw [hgs_k1']
    dsimp only [b, b']
    rw [gsVec_swapRows_k B Z k hk]
    ext j
    simp [sub_eq_add_neg]
    ring
  have hN'1 : euclidNormSq (gsVec b' k₁) =
      (1 - ν * μ) ^ 2 * euclidNormSq (gsVec b k) + ν ^ 2 * euclidNormSq (gsVec b k₁) := by
    rw [hgs_k1'']
    conv_lhs => rw [euclidNormSq]
    have hkk1 : gsVec b k ⬝ᵥ gsVec b k₁ = 0 :=
      gsVec_dot_gsVec_ne b (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
    have hk1k : gsVec b k₁ ⬝ᵥ gsVec b k = 0 := by rw [dotProduct_comm]; exact hkk1
    dsimp only [b, k₁] at hkk1 hk1k ⊢
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hkk1, hk1k, mul_zero, add_zero, zero_add]
    rw [← euclidNormSq, ← euclidNormSq]
    ring
  have hN'0_ne : euclidNormSq (gsVec b' k) ≠ 0 := ne_of_gt hN'0_pos
  rw [hN'1, hν]
  field_simp
  rw [hN'0]
  ring

lemma lllPotential_swapRows_lt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det) (k : Fin n) (hk : k.val + 1 < n)
    (hfail : euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) +
      (gsCoeff (zRowBasis B Z) ⟨k.val + 1, hk⟩ k) ^ 2 *
        euclidNormSq (gsVec (zRowBasis B Z) k) <
      (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k)) :
    lllPotential B (swapRows Z k hk) < (3 / 4 : ℝ) * lllPotential B Z := by
  let b := zRowBasis B Z
  let b' := zRowBasis B (swapRows Z k hk)
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have hN'0 : euclidNormSq (gsVec b' k) < (3 / 4 : ℝ) * euclidNormSq (gsVec b k) := by
    rw [euclidNormSq_gsVec_swapRows_k]
    exact hfail
  have hprod_eq := euclidNormSq_gsVec_swapRows_prod B hB Z hZ k hk
  have hli := zRowBasis_linearIndependent B hB Z hZ
  have hli' := zRowBasis_linearIndependent B hB (swapRows Z k hk)
    (by rw [det_swapRows]; exact hZ.neg)
  have hN0_pos : 0 < euclidNormSq (gsVec b k) := euclidNormSq_gsVec_pos_of_linearIndependent hli k
  have hN'0_pos : 0 < euclidNormSq (gsVec b' k) :=
    euclidNormSq_gsVec_pos_of_linearIndependent hli' k
  have hother : ∀ i : Fin n, i ≠ k → i ≠ k₁ →
      (euclidNormSq (gsVec b' i)) ^ (n - i.val) = (euclidNormSq (gsVec b i)) ^ (n - i.val) := by
    intro i hik hik1
    by_cases hlt : i < k
    · rw [gsVec_swapRows_lt B Z k hk hlt]
    · have hgt : k.val + 1 < i.val := by
        have h1 : ¬ (i.val < k.val) := hlt
        have h2 : i.val ≠ k.val := fun h => hik (Fin.ext h)
        have h3 : i.val ≠ k.val + 1 := fun h => hik1 (Fin.ext h)
        omega
      rw [gsVec_swapRows_gt B Z k hk hgt]
  have hpair : (euclidNormSq (gsVec b' k)) ^ (n - k.val) *
      (euclidNormSq (gsVec b' k₁)) ^ (n - k₁.val) <
      (3 / 4 : ℝ) * ((euclidNormSq (gsVec b k)) ^ (n - k.val) *
        (euclidNormSq (gsVec b k₁)) ^ (n - k₁.val)) := by
    have hk_pow : n - k.val = (n - k₁.val) + 1 := by
      show n - k.val = (n - (k.val + 1)) + 1
      omega
    rw [hk_pow, pow_succ', pow_succ', mul_assoc (euclidNormSq (gsVec b' k)),
      ← mul_pow, mul_assoc (euclidNormSq (gsVec b k)), ← mul_pow, hprod_eq]
    have hpow_pos : 0 < (euclidNormSq (gsVec b k) * euclidNormSq (gsVec b k₁)) ^ (n - k₁.val) :=
      pow_pos (mul_pos hN0_pos (euclidNormSq_gsVec_pos_of_linearIndependent hli k₁)) _
    nlinarith
  have hk_ne_k1 : k ≠ k₁ := fun h => by have := congrArg Fin.val h; simp [k₁] at this
  let D : Matrix (Fin n) (Fin n) ℤ → Fin n → ℝ := fun M m =>
    ∏ j : Fin (m.val + 1),
      euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩)
  have hD_pos : ∀ M : Matrix (Fin n) (Fin n) ℤ, IsUnit M.det → ∀ m : Fin n, 0 < D M m := by
    intro M hM m
    have hliM := zRowBasis_linearIndependent B hB M hM
    exact Finset.prod_pos fun j _ => euclidNormSq_gsVec_pos_of_linearIndependent hliM _
  have hD_lt : ∀ m : Fin n, m < k → D (swapRows Z k hk) m = D Z m := by
    intro m hmk
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj_lt : (⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩ : Fin n) < k :=
      lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hmk
    rw [gsVec_swapRows_lt B Z k hk hj_lt]
  have hD_k : D (swapRows Z k hk) k < (3 / 4 : ℝ) * D Z k := by
    let Z' := swapRows Z k hk
    have hZ' : IsUnit Z'.det := by rw [det_swapRows]; exact hZ.neg
    have hliZ' := zRowBasis_linearIndependent B hB Z' hZ'
    have hD_split : ∀ M : Matrix (Fin n) (Fin n) ℤ,
        D M k = (∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_trans j.isLt k.isLt⟩)) *
          euclidNormSq (gsVec (zRowBasis B M) k) := by
      intro M
      dsimp only [D]
      rw [Fin.prod_univ_castSucc]
      congr 1
    rw [hD_split Z', hD_split Z]
    have hpref_eq : (∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B Z') ⟨j.val, lt_trans j.isLt k.isLt⟩)) =
        ∏ j : Fin k.val,
          euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_trans j.isLt k.isLt⟩) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj_lt : (⟨j.val, lt_trans j.isLt k.isLt⟩ : Fin n) < k := j.isLt
      rw [gsVec_swapRows_lt B Z k hk hj_lt]
    have hpref_pos : 0 < ∏ j : Fin k.val,
        euclidNormSq (gsVec (zRowBasis B Z) ⟨j.val, lt_trans j.isLt k.isLt⟩) :=
      Finset.prod_pos fun j _ => euclidNormSq_gsVec_pos_of_linearIndependent hli _
    rw [hpref_eq]
    have hN'0' : euclidNormSq (gsVec (zRowBasis B Z') k) <
        (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z) k) := hN'0
    nlinarith
  have hD_gt : ∀ m : Fin n, k < m → D (swapRows Z k hk) m = D Z m := by
    intro m hkm
    have hm_ge : k.val + 1 ≤ m.val := hkm
    let jk : Fin (m.val + 1) := ⟨k.val, by omega⟩
    let jk1 : Fin (m.val + 1) := ⟨k.val + 1, by omega⟩
    have hjk_ne : jk ≠ jk1 := fun h => by
      have := congrArg Fin.val h
      simp [jk, jk1] at this
    have hsplit : ∀ M : Matrix (Fin n) (Fin n) ℤ,
        D M m = (euclidNormSq (gsVec (zRowBasis B M) k) *
          euclidNormSq (gsVec (zRowBasis B M) k₁)) *
          ∏ j ∈ (Finset.univ.erase jk).erase jk1,
            euclidNormSq (gsVec (zRowBasis B M) ⟨j.val, lt_of_lt_of_le j.isLt m.isLt⟩) := by
      intro M
      dsimp only [D]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jk)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase jk) _
        (Finset.mem_erase.mpr ⟨hjk_ne.symm, Finset.mem_univ jk1⟩)]
      have heq_k : (⟨jk.val, lt_of_lt_of_le jk.isLt m.isLt⟩ : Fin n) = k := rfl
      have heq_k1 : (⟨jk1.val, lt_of_lt_of_le jk1.isLt m.isLt⟩ : Fin n) = k₁ := rfl
      rw [heq_k, heq_k1]
      ring
    rw [hsplit (swapRows Z k hk), hsplit Z, hprod_eq]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hne_k : j.val ≠ k.val := fun h => hj.2.1 (Fin.ext h)
    have hne_k1 : j.val ≠ k.val + 1 := fun h => hj.1 (Fin.ext h)
    by_cases hj_lt : j.val < k.val
    · rw [gsVec_swapRows_lt B Z k hk hj_lt]
    · have hj_gt : k.val + 1 < j.val := by omega
      rw [gsVec_swapRows_gt B Z k hk hj_gt]
  have hpot_split : ∀ M : Matrix (Fin n) (Fin n) ℤ,
      lllPotential B M = D M k * ∏ m ∈ Finset.univ.erase k, D M m := by
    intro M
    dsimp only [lllPotential, D]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest_eq : ∏ m ∈ Finset.univ.erase k, D (swapRows Z k hk) m =
      ∏ m ∈ Finset.univ.erase k, D Z m := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ k := (Finset.mem_erase.mp hm).1
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · exact hD_lt m hlt
    · exact absurd rfl hne
    · exact hD_gt m hgt
  have hrest_pos : 0 < ∏ m ∈ Finset.univ.erase k, D Z m :=
    Finset.prod_pos fun m _ => hD_pos Z hZ m
  rw [hpot_split (swapRows Z k hk), hpot_split Z, hrest_eq]
  nlinarith

lemma exists_lllReduced {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det ∧ SizeReduced B Z ∧ LovaszReduced B Z := by
  let C : ℝ := max 1 (frobeniusNorm B⁻¹)
  let P_min : ℝ := ((C ^ (n * (n + 1))) ^ 2)⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
  have hP_min_pos : 0 < P_min := inv_pos.mpr (pow_pos (pow_pos hC_pos _) _)
  have hP_min : ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det → P_min ≤ lllPotential B Z :=
    fun Z hZ => lllPotential_lower_bound B hB Z hZ
  have hstep : ∀ m : ℕ, ∀ Z : Matrix (Fin n) (Fin n) ℤ, IsUnit Z.det →
      lllPotential B Z < (4 / 3 : ℝ) ^ m * P_min →
      ∃ Z' : Matrix (Fin n) (Fin n) ℤ,
        IsUnit Z'.det ∧ SizeReduced B Z' ∧ LovaszReduced B Z' := by
    intro m
    induction m with
    | zero =>
      intro Z hZ hlt
      exfalso
      have hge := hP_min Z hZ
      rw [pow_zero, one_mul] at hlt
      linarith
    | succ m ih =>
      intro Z hZ hlt
      rcases exists_sizeReduced B hB Z hZ with ⟨Z₁, hdet1, hgs1, hred1⟩
      have hZ1 : IsUnit Z₁.det := hdet1 ▸ hZ
      have hpot1 : lllPotential B Z₁ = lllPotential B Z := by
        dsimp only [lllPotential]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [hgs1 ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩]
      by_cases hlov : LovaszReduced B Z₁
      · exact ⟨Z₁, hZ1, hred1, hlov⟩
      · simp only [LovaszReduced, not_forall, not_le] at hlov
        rcases hlov with ⟨k, hk, hfail⟩
        let Z₂ := swapRows Z₁ k hk
        have hZ2 : IsUnit Z₂.det := by rw [det_swapRows]; exact hZ1.neg
        have hfail' : euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩) +
            (gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k) ^ 2 *
              euclidNormSq (gsVec (zRowBasis B Z₁) k) <
            (3 / 4 : ℝ) * euclidNormSq (gsVec (zRowBasis B Z₁) k) := by
          have horth :
              gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ ⬝ᵥ gsVec (zRowBasis B Z₁) k = 0 :=
            gsVec_dot_gsVec_ne _ (fun h => by have := congrArg Fin.val h; simp at this)
          have horth' : gsVec (zRowBasis B Z₁) k ⬝ᵥ
              gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ = 0 := by
            rw [dotProduct_comm]; exact horth
          have heq_norm : euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ +
              gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k • gsVec (zRowBasis B Z₁) k) =
              euclidNormSq (gsVec (zRowBasis B Z₁) ⟨k.val + 1, hk⟩) +
              (gsCoeff (zRowBasis B Z₁) ⟨k.val + 1, hk⟩ k) ^ 2 *
                euclidNormSq (gsVec (zRowBasis B Z₁) k) := by
            rw [euclidNormSq]
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, horth, horth', mul_zero, add_zero, zero_add]
            rw [← euclidNormSq, ← euclidNormSq]
            ring
          linarith
        have hpot2 : lllPotential B Z₂ < (3 / 4 : ℝ) * lllPotential B Z₁ :=
          lllPotential_swapRows_lt B hB Z₁ hZ1 k hk hfail'
        have hlt2 : lllPotential B Z₂ < (4 / 3 : ℝ) ^ m * P_min := by
          rw [hpot1] at hpot2
          rw [pow_succ'] at hlt
          nlinarith
        exact ih Z₂ hZ2 hlt2
  have hZ_one : IsUnit (1 : Matrix (Fin n) (Fin n) ℤ).det := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < P_min / (lllPotential B 1 + 1) by
    exact div_pos hP_min_pos (by linarith [lllPotential_pos B hB 1 hZ_one]))
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hm' : lllPotential B 1 < (4 / 3 : ℝ) ^ m * P_min := by
    have hpos : 0 < lllPotential B 1 + 1 := by linarith [lllPotential_pos B hB 1 hZ_one]
    have h1 : (3 / 4 : ℝ) ^ m * (lllPotential B 1 + 1) < P_min := (lt_div_iff₀ hpos).mp hm
    have h2 : lllPotential B 1 < (lllPotential B 1 + 1) := by linarith
    have h3 : (3 / 4 : ℝ) ^ m * lllPotential B 1 < P_min := by
      have : 0 < (3 / 4 : ℝ) ^ m := pow_pos (by norm_num) m
      nlinarith
    have hinv : (4 / 3 : ℝ) ^ m * ((3 / 4 : ℝ) ^ m * lllPotential B 1) = lllPotential B 1 := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [← hinv]
    exact mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num) m)
  exact hstep m 1 hZ_one hm'

end LLLReduction

section SuccessiveMinimaUpper

lemma euclidNormSq_gsVec_le_two_mul_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z)
    (k : Fin n) (hk : k.val + 1 < n) :
    euclidNormSq (gsVec (zRowBasis B Z) k) ≤
      2 * euclidNormSq (gsVec (zRowBasis B Z) ⟨k.val + 1, hk⟩) := by
  let b := zRowBasis B Z
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  have h1 := hlov k hk
  have horth : gsVec b k₁ ⬝ᵥ gsVec b k = 0 :=
    gsVec_dot_gsVec_ne b (fun h => by have := congrArg Fin.val h; simp [k₁] at this)
  have horth' : gsVec b k ⬝ᵥ gsVec b k₁ = 0 := by rw [dotProduct_comm]; exact horth
  have h1_eq : euclidNormSq (gsVec b k₁ + gsCoeff b k₁ k • gsVec b k) =
      euclidNormSq (gsVec b k₁) + (gsCoeff b k₁ k) ^ 2 * euclidNormSq (gsVec b k) := by
    rw [euclidNormSq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, horth, horth', mul_zero, add_zero, zero_add]
    rw [← euclidNormSq, ← euclidNormSq]
    ring
  have h2 : |gsCoeff b k₁ k| ≤ 1 / 2 := hred k₁ k (by show k.val < k.val + 1; omega)
  have hsq : (gsCoeff b k₁ k) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp h2]
  have hN0 : 0 ≤ euclidNormSq (gsVec b k) := euclidNormSq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hsq hN0
  dsimp only [b, k₁] at h1_eq hmul
  linarith

lemma euclidNormSq_gsVec_le_pow_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) :
    ∀ s : ℕ, ∀ j i : Fin n, i.val = j.val + s →
      euclidNormSq (gsVec (zRowBasis B Z) j) ≤
        (2 : ℝ) ^ s * euclidNormSq (gsVec (zRowBasis B Z) i) := by
  intro s
  induction s with
  | zero =>
    intro j i hij
    have : i = j := Fin.ext (by omega)
    subst this
    simp
  | succ s ih =>
    intro j i hij
    have hi'_lt : j.val + s < n := by omega
    let i' : Fin n := ⟨j.val + s, hi'_lt⟩
    have h1 := ih j i' rfl
    have h2 := euclidNormSq_gsVec_le_two_mul_succ B Z hred hlov i'
      (by show j.val + s + 1 < n; omega)
    have hi_eq : (⟨i'.val + 1, by show j.val + s + 1 < n; omega⟩ : Fin n) = i :=
      Fin.ext (by show j.val + s + 1 = i.val; omega)
    rw [hi_eq] at h2
    rw [pow_succ']
    linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)]

lemma sum_quarter_pow_le (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 / 4 : ℝ) * (2 : ℝ) ^ (k - m) ≤ (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsub : ∀ m : ℕ, k + 1 - (m + 1) = k - m := fun m => Nat.succ_sub_succ k m
    simp only [Nat.sub_zero, hsub]
    rw [pow_succ' (2 : ℝ) k]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    linarith

lemma euclidNormSq_b_le_pow_gsVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hred : SizeReduced B Z) (hlov : LovaszReduced B Z)
    (i : Fin n) :
    euclidNormSq (zRowBasis B Z i) ≤
      (2 : ℝ) ^ i.val * euclidNormSq (gsVec (zRowBasis B Z) i) := by
  let b := zRowBasis B Z
  have heq : b i = gsVec b i + ∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0 :=
    b_eq_gsVec_add b i
  have hnorm : euclidNormSq (b i) =
      euclidNormSq (gsVec b i) +
        ∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0 := by
    conv_lhs => rw [heq, euclidNormSq]
    have horth1 : gsVec b i ⬝ᵥ
        (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) = 0 := by
      rw [dotProduct_comm, sum_dotProduct]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmi : m < i
      · rw [if_pos hmi, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hmi), smul_zero]
      · rw [if_neg hmi, zero_dotProduct]
    have horth2 : (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) ⬝ᵥ
        gsVec b i = 0 := by
      rw [dotProduct_comm]
      exact horth1
    have horth3 : (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) ⬝ᵥ
        (∑ m : Fin n, if m < i then gsCoeff b i m • gsVec b m else 0) =
        ∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0 := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmi : m < i
      · rw [if_pos hmi, smul_dotProduct, dotProduct_comm (gsVec b m), sum_dotProduct]
        have hinner : (∑ r : Fin n,
            (if r < i then gsCoeff b i r • gsVec b r else 0) ⬝ᵥ gsVec b m) =
            gsCoeff b i m * euclidNormSq (gsVec b m) := by
          have hterm : ∀ r : Fin n,
              (if r < i then gsCoeff b i r • gsVec b r else 0) ⬝ᵥ gsVec b m =
              if r = m then gsCoeff b i m * euclidNormSq (gsVec b m) else 0 := by
            intro r
            by_cases hrm : r = m
            · subst hrm
              rw [if_pos hmi, if_pos rfl, smul_dotProduct, smul_eq_mul]
              rw [← euclidNormSq]
            · rw [if_neg hrm]
              by_cases hri : r < i
              · rw [if_pos hri, smul_dotProduct, gsVec_dot_gsVec_ne b hrm, smul_zero]
              · rw [if_neg hri, zero_dotProduct]
          simp_rw [hterm]
          simp
        rw [hinner, smul_eq_mul, if_pos hmi]
        ring
      · rw [if_neg hmi, zero_dotProduct, if_neg hmi]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2, horth3]
    rw [← euclidNormSq]
    ring
  rw [hnorm]
  have hterm_le : ∀ m : Fin n,
      (if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m) else 0) ≤
      (if m < i then ((1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val)) * euclidNormSq (gsVec b i)
        else 0) := by
    intro m
    by_cases hmi : m < i
    · rw [if_pos hmi, if_pos hmi]
      have h1 : (gsCoeff b i m) ^ 2 ≤ 1 / 4 := by
        nlinarith [abs_le.mp (hred i m hmi)]
      have h2 := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (i.val - m.val) m i (by
        show i.val = m.val + (i.val - m.val); omega)
      have h2' : 0 ≤ euclidNormSq (gsVec b m) := euclidNormSq_nonneg _
      have h1' : 0 ≤ (1 / 4 : ℝ) := by norm_num
      nlinarith
    · rw [if_neg hmi, if_neg hmi]
  have hsum_le : (∑ m : Fin n, if m < i then (gsCoeff b i m) ^ 2 * euclidNormSq (gsVec b m)
      else 0) ≤
      (∑ m : Fin n, if m < i then (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val) else 0) *
        euclidNormSq (gsVec b i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hmi : m < i
    · have htm := hterm_le m
      rw [if_pos hmi, if_pos hmi] at htm ⊢
      exact htm
    · rw [if_neg hmi, if_neg hmi, zero_mul]
  have hsum_range :
      (∑ m : Fin n, if m < i then (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m.val) else 0) =
      ∑ m ∈ Finset.range i.val, (1 / 4 : ℝ) * (2 : ℝ) ^ (i.val - m) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun m _ => m.val)
      (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun m₁ _ m₂ _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun _ _ => rfl)
  have hpow := sum_quarter_pow_le i.val
  rw [hsum_range] at hsum_le
  have hN_nonneg : 0 ≤ euclidNormSq (gsVec b i) := euclidNormSq_nonneg _
  nlinarith

lemma succMin_le_lll_gsVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (k : Fin n) :
    succMin B k ≤ (Real.sqrt 2) ^ k.val * euclidNorm (gsVec (zRowBasis B Z) k) := by
  let b := zRowBasis B Z
  let w : Fin (k.val + 1) → (Fin n → ℝ) := fun j => b (Fin.castLE (by omega) j)
  have hw_lat : ∀ j : Fin (k.val + 1), inLattice B (w j) :=
    fun j => ⟨Z (Fin.castLE (by omega) j), rfl⟩
  have hli : LinearIndependent ℝ w :=
    (zRowBasis_linearIndependent B hB Z hZ).comp (Fin.castLE (by omega))
      (Fin.castLE_injective _)
  have hw_bound : ∀ j : Fin (k.val + 1),
      euclidNorm (w j) ≤ (Real.sqrt 2) ^ k.val * euclidNorm (gsVec b k) := by
    intro j
    let j' : Fin n := Fin.castLE (by omega) j
    have hj'_le : j'.val ≤ k.val := by show j.val ≤ k.val; omega
    have h1 := euclidNormSq_b_le_pow_gsVec B Z hred hlov j'
    have h2 := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (k.val - j'.val) j' k (by
      show k.val = j'.val + (k.val - j'.val); omega)
    have hsq_le : euclidNormSq (b j') ≤ (2 : ℝ) ^ k.val * euclidNormSq (gsVec b k) := by
      calc euclidNormSq (b j')
          ≤ (2 : ℝ) ^ j'.val * euclidNormSq (gsVec b j') := h1
        _ ≤ (2 : ℝ) ^ j'.val * ((2 : ℝ) ^ (k.val - j'.val) * euclidNormSq (gsVec b k)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ k.val * euclidNormSq (gsVec b k) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj'_le]
    have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ k.val) = (Real.sqrt 2) ^ k.val := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) k.val)]
      congr 1
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [← euclidNorm, Real.sqrt_mul (pow_nonneg (by norm_num) _), hsqrt_pow,
      ← euclidNorm] at hsqrt
    exact hsqrt
  exact succMin_le_of_exists B k ⟨w, hw_lat, hli, hw_bound⟩

/-- Step 2 upper bound (Minkowski / LLL): the product of the Euclidean successive minima of a
full-rank lattice `B(Z^n)` is at most `(sqrt 2)^(n*(n-1)/2) * latticeCovol B`. -/
theorem prod_succMin_le_lll_covol {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det) :
    ∏ k : Fin n, succMin B k ≤ (Real.sqrt 2) ^ (n * (n - 1) / 2) * latticeCovol B := by
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced B hB
  let b := zRowBasis B Z
  have hprod_le : ∏ k : Fin n, succMin B k ≤
      ∏ k : Fin n, ((Real.sqrt 2) ^ k.val * euclidNorm (gsVec b k)) := by
    refine Finset.prod_le_prod (fun k _ => succMin_nonneg B k) ?_
    intro k _
    exact succMin_le_lll_gsVec B hB Z hZ hred hlov k
  rw [Finset.prod_mul_distrib] at hprod_le
  have hpow_sum : (∏ k : Fin n, (Real.sqrt 2) ^ k.val) = (Real.sqrt 2) ^ (n * (n - 1) / 2) := by
    clear hprod_le b Z hZ hred hlov B hB
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc (fun k : Fin (m + 1) => (Real.sqrt 2) ^ k.val)]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, ← pow_add]
      congr 1
      have hmul : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rcases t with _ | t
          · simp
          · have h1 : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) / 2 =
                (t + 1) * (2 * t + 1) := by
              rw [show t + 1 + (t + 1) = 2 * (t + 1) by ring,
                show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
                Nat.mul_assoc, Nat.mul_div_right _ (by norm_num)]
            have h2 : (t + 1 + (t + 1) + 1) * (t + 1 + (t + 1)) / 2 =
                (2 * t + 3) * (t + 1) := by
              rw [show t + 1 + (t + 1) = 2 * (t + 1) by ring,
                show 2 * (t + 1) + 1 = 2 * t + 3 by ring,
                Nat.mul_comm _ (2 * (t + 1)), Nat.mul_assoc,
                Nat.mul_div_right _ (by norm_num), Nat.mul_comm]
            rw [h1, h2]
            ring
        · have h1 : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
            rw [show 2 * t + 1 - 1 = 2 * t by omega, Nat.mul_comm _ (2 * t), Nat.mul_assoc,
              Nat.mul_div_right _ (by norm_num), Nat.mul_comm]
          have h2 : (2 * t + 1 + 1) * (2 * t + 1) / 2 = (t + 1) * (2 * t + 1) := by
            rw [show 2 * t + 1 + 1 = 2 * (t + 1) by ring, Nat.mul_assoc,
              Nat.mul_div_right _ (by norm_num)]
          rw [h1, h2]
          ring
      simpa [Nat.add_sub_cancel] using hmul
  have hdet_b : ∏ k : Fin n, euclidNorm (gsVec b k) = latticeCovol B := by
    rw [← abs_det_eq_prod_euclidNorm_gsVec b]
    have hb_eq : Matrix.of b = (Z.map Int.cast) * Bᵀ := by
      ext i j
      dsimp [b, zRowBasis]
      simp [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hb_eq, Matrix.det_mul, Matrix.det_transpose, abs_mul, det_map_int_cast]
    have hZabs : |(Z.det : ℝ)| = 1 := by
      rcases Int.isUnit_iff.mp hZ with h | h <;> simp [h]
    rw [hZabs, one_mul, latticeCovol]
  rw [hpow_sum, hdet_b] at hprod_le
  exact hprod_le

end SuccessiveMinimaUpper

section Step3GapAndDavenport

/-- Exponent `u_i = ceil(-c_{2,i} * q / log 2)_+` for the `2`-adic congruence. -/
noncomputable def uExp {d : ℕ} (c2 : Fin d → ℝ) (q : ℝ) (i : Fin d) : ℕ :=
  Nat.ceil (-c2 i * q / Real.log 2)

/-- Exponent `v_i = ceil(-c_{3,i} * q / log 3)_+` for the `3`-adic congruence. -/
noncomputable def vExp {d : ℕ} (c3 : Fin d → ℝ) (q : ℝ) (i : Fin d) : ℕ :=
  Nat.ceil (-c3 i * q / Real.log 3)

/-- Membership in the congruence lattice `Lambda_q`. -/
def LambdaMem {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) (x : Fin d → ℤ) : Prop :=
  ∀ i : Fin d, ((2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i) ∣ x i

/-- Diagonal integer matrix `diag(2^{u_i} * 3^{v_i})` generating `Lambda_q` from `Z^d`. -/
noncomputable def DqInt {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.diagonal (fun i => (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i)

/-- The rescaled linear map `T_q(x)_i = exp(-c_{infty,i} * q) * (Ax)_i`. -/
noncomputable def TqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (cInf : Fin d → ℝ) (q : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => Real.exp (-cInf i * q)) * A.map Rat.cast

/-- Basis matrix `B_q = T_q * D_q` of the lattice `T_q(Lambda_q)`. -/
noncomputable def BqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (cInf c2 c3 : Fin d → ℝ)
    (q : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  TqMat A cInf q * (DqInt c2 c3 q).map Int.cast

lemma det_TqMat_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf : Fin d → ℝ) (q : ℝ) : (TqMat A cInf q).det ≠ 0 := by
  rw [TqMat, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Real.exp_ne_zero _) ?_
  have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
    simpa using ((Rat.castHom ℝ).map_det A).symm
  rw [hmap]
  exact Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA)

lemma isUnit_det_BqMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ) : IsUnit (BqMat A cInf c2 c3 q).det := by
  rw [BqMat, Matrix.det_mul]
  refine IsUnit.mul (Ne.isUnit (det_TqMat_ne_zero A hA cInf q)) ?_
  rw [det_map_int_cast, DqInt, Matrix.det_diagonal]
  refine Ne.isUnit (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))

lemma lambdaMem_iff_exists_mulVec {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ) (x : Fin d → ℤ) :
    LambdaMem c2 c3 q x ↔ ∃ y : Fin d → ℤ, x = DqInt c2 c3 q *ᵥ y := by
  constructor
  · intro hx
    choose y hy using hx
    refine ⟨y, ?_⟩
    ext i
    simp [DqInt, Matrix.mulVec_diagonal, hy i]
  · rintro ⟨y, rfl⟩ i
    refine ⟨y i, ?_⟩
    simp [DqInt, Matrix.mulVec_diagonal]

lemma covol_BqMat_ge {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (_hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (_hq : 0 ≤ q) :
    |(A.det : ℝ)| * Real.exp (ρ * q) ≤ latticeCovol (BqMat A cInf c2 c3 q) := by
  rw [latticeCovol, BqMat, TqMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    det_map_int_cast, DqInt, Matrix.det_diagonal]
  have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
    simpa using ((Rat.castHom ℝ).map_det A).symm
  rw [hmap, abs_mul, abs_mul]
  have hprod1_pos : 0 < ∏ i : Fin d, Real.exp (-cInf i * q) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hprod2_pos : (0 : ℝ) < ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i :
      ℤ) : ℝ) := by
    push_cast
    refine Finset.prod_pos fun i _ => mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  rw [abs_of_pos hprod1_pos, abs_of_pos hprod2_pos]
  have h2_ge : ∀ i : Fin d, Real.exp (-c2 i * q) ≤ (2 : ℝ) ^ uExp c2 q i := by
    intro i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil : -c2 i * q / Real.log 2 ≤ (uExp c2 q i : ℝ) := Nat.le_ceil _
    have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hceil
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  have h3_ge : ∀ i : Fin d, Real.exp (-c3 i * q) ≤ (3 : ℝ) ^ vExp c3 q i := by
    intro i
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hceil : -c3 i * q / Real.log 3 ≤ (vExp c3 q i : ℝ) := Nat.le_ceil _
    have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 := (div_le_iff₀ hlog3).mp hceil
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp
  have hprod_ge : Real.exp (ρ * q) ≤
      (∏ i : Fin d, Real.exp (-cInf i * q)) *
        ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    have hexp_eq : Real.exp (ρ * q) =
        ∏ i : Fin d, Real.exp (-(cInf i + c2 i + c3 i) * q) := by
      rw [← Real.exp_sum]
      congr 1
      have hneg : ∑ i : Fin d, -(cInf i + c2 i + c3 i) * q =
          -(∑ i : Fin d, (cInf i + c2 i + c3 i)) * q := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hneg, hsum]
      ring
    rw [hexp_eq]
    refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    have h1 : Real.exp (-(cInf i + c2 i + c3 i) * q) =
        Real.exp (-cInf i * q) * (Real.exp (-c2 i * q) * Real.exp (-c3 i * q)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul (h2_ge i) (h3_ge i) (Real.exp_pos _).le (pow_nonneg (by norm_num) _)
  have hAabs : 0 ≤ |(A.det : ℝ)| := abs_nonneg _
  calc |(A.det : ℝ)| * Real.exp (ρ * q)
      ≤ |(A.det : ℝ)| * ((∏ i : Fin d, Real.exp (-cInf i * q)) *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge hAabs
    _ = (∏ i : Fin d, Real.exp (-cInf i * q)) * |(A.det : ℝ)| *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) := by
        ring

/-- Step 3 (Gap): for large `q`, if `Lambda_q` contains a nonzero vector in the unit box
`||T_q(x)||_infty ≤ 1`, then the successive minima of `T_q(Lambda_q)` exhibit a gap
`lambda_{k+1} / lambda_k > exp(gamma * q)` with `lambda_{k+1} > sqrt d * (sqrt 2)^(d - 1)`. -/
theorem step3_succMin_gap {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) :
    ∃ q₀ : ℝ, 0 ≤ q₀ ∧ ∀ q : ℝ, q₀ ≤ q →
      (∃ x : Fin d → ℤ, x ≠ 0 ∧ LambdaMem c2 c3 q x ∧
        ∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
      ∃ k : Fin (d - 1),
        Real.exp (ρ / (2 * (d : ℝ) * ((d : ℝ) - 1)) * q) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ /
            succMin (BqMat A cInf c2 c3 q) ⟨k.val, by omega⟩ ∧
        Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ := by
  let T : ℝ := Real.sqrt d * (Real.sqrt 2) ^ (d - 1)
  let M : ℝ := T ^ (d - 1) * Real.sqrt d / |(A.det : ℝ)|
  let q₀ : ℝ := max 0 (2 * Real.log (M + 1) / ρ + 1)
  refine ⟨q₀, le_max_left _ _, fun q hq hx => ?_⟩
  have hq_nonneg : 0 ≤ q := le_trans (le_max_left _ _) hq
  have hq_gt : 2 * Real.log (M + 1) / ρ < q := by
    have := le_trans (le_max_right 0 (2 * Real.log (M + 1) / ρ + 1)) hq
    linarith
  rcases hx with ⟨x, hx_ne, hx_mem, hx_box⟩
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
  let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ))
  have hv_lat : inLattice Bq v := by
    refine ⟨y, ?_⟩
    dsimp only [v, Bq]
    rw [BqMat, ← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [DqInt, Matrix.mulVec_diagonal]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hTq_det : (TqMat A cInf q).det ≠ 0 := det_TqMat_ne_zero A hA cInf q
    have hvec_eq : (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ)) = 0 := by
      have hmul : TqMat A cInf q *ᵥ (fun j => ((DqInt c2 c3 q *ᵥ y) j : ℝ)) = 0 := hv0
      have hinv := congrArg ((TqMat A cInf q)⁻¹ *ᵥ ·) hmul
      simpa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hTq_det)] using hinv
    apply hx_ne
    ext j
    have := congrFun hvec_eq j
    exact Int.cast_eq_zero.mp this
  have hv_norm : euclidNorm v ≤ Real.sqrt d := by
    have h := euclidNorm_le_sqrt_mul_bound v (by norm_num : (0 : ℝ) ≤ 1) hx_box
    simpa [mul_one] using h
  have hlam1_le : succMin Bq ⟨0, by omega⟩ ≤ Real.sqrt d := by
    have hli : LinearIndependent ℝ (fun (_ : Fin 1) => v) :=
      linearIndependent_unique_iff.mpr hv_ne
    exact succMin_le_of_exists Bq ⟨0, by omega⟩
      ⟨fun _ => v, fun _ => hv_lat, hli, fun _ => hv_norm⟩
  have hcovol_le : |(A.det : ℝ)| * Real.exp (ρ * q) ≤ ∏ i : Fin d, succMin Bq i :=
    le_trans (covol_BqMat_ge A hA cInf c2 c3 hc2 hc3 ρ hsum hq_nonneg)
      (latticeCovol_le_prod_succMin Bq hBq)
  have hprod_le : ∏ i : Fin d, succMin Bq i ≤
      Real.sqrt d * (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    refine mul_le_mul hlam1_le ?_ (Finset.prod_nonneg fun i _ => succMin_nonneg Bq i)
      (Real.sqrt_nonneg _)
    have hle_last : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
        succMin Bq i ≤ succMin Bq ⟨d - 1, by omega⟩ := fun i _ =>
      succMin_mono Bq hBq (show i ≤ ⟨d - 1, by omega⟩ by
        change i.val ≤ d - 1; omega)
    have hcard : (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), succMin Bq i
        ≤ ∏ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
            succMin Bq ⟨d - 1, by omega⟩ :=
          Finset.prod_le_prod (fun i _ => succMin_nonneg Bq i) hle_last
      _ = (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
          rw [Finset.prod_const, hcard]
  have hA_pos : 0 < |(A.det : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  let γ : ℝ := ρ / (2 * (d : ℝ) * ((d : ℝ) - 1))
  have hγ_pos : 0 < γ := by
    have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd2 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact div_pos hρ (mul_pos (mul_pos (by norm_num) hd1) hd2)
  have hM_lt : M < Real.exp ((ρ / 2) * q) := by
    have h1 : Real.log (M + 1) < (ρ / 2) * q := by
      have := (div_lt_iff₀ hρ).mp hq_gt
      linarith
    have h2 : M + 1 < Real.exp ((ρ / 2) * q) := by
      have hM_nonneg : 0 ≤ M := by
        refine div_nonneg (mul_nonneg (pow_nonneg ?_ _) hd_pos.le) hA_pos.le
        exact mul_nonneg hd_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
      rw [← Real.exp_log (by linarith : 0 < M + 1)]
      exact Real.exp_lt_exp.mpr h1
    linarith
  have hpow_lt : (T * Real.exp (((d : ℝ) - 1) * γ * q)) ^ (d - 1) <
      (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) := by
    have h_exp_prod :
        Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) * Real.exp ((ρ / 2) * q) ≤
        Real.exp (ρ * q) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hγ_eq : ((d : ℝ) - 1) * γ = ρ / (2 * (d : ℝ)) := by
        dsimp [γ]
        field_simp
      rw [mul_left_comm, hγ_eq]
      have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h_le : ((d : ℝ) - 1) * (ρ / (2 * (d : ℝ))) ≤ ρ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (by linarith)) (by norm_num)]
        nlinarith [show (0 : ℝ) < ρ from hρ]
      have h_le_q := mul_le_mul_of_nonneg_right h_le hq_nonneg
      linarith [show ρ / (2 * (d : ℝ)) * (((d : ℝ) - 1) * q) =
        ((d : ℝ) - 1) * (ρ / (2 * (d : ℝ))) * q by ring]
    have h_lhs : (T * Real.exp (((d : ℝ) - 1) * γ * q)) ^ (d - 1) =
        T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [this]
    rw [h_lhs]
    have h_num : T ^ (d - 1) * Real.sqrt d / |(A.det : ℝ)| < Real.exp ((ρ / 2) * q) := hM_lt
    have h_num2 : T ^ (d - 1) * Real.sqrt d < |(A.det : ℝ)| * Real.exp ((ρ / 2) * q) :=
      (div_lt_iff₀ hA_pos).mp h_num |>.trans_eq (mul_comm _ _)
    have h_exp_pos : 0 < Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := Real.exp_pos _
    have h_step1 : T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
        Real.sqrt d < |(A.det : ℝ)| * Real.exp (ρ * q) := by
      calc T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) * Real.sqrt d
          = (T ^ (d - 1) * Real.sqrt d) *
              Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) := by ring
        _ < (|(A.det : ℝ)| * Real.exp ((ρ / 2) * q)) *
              Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) :=
            mul_lt_mul_of_pos_right h_num2 h_exp_pos
        _ = |(A.det : ℝ)| * (Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
              Real.exp ((ρ / 2) * q)) := by ring
        _ ≤ |(A.det : ℝ)| * Real.exp (ρ * q) :=
            mul_le_mul_of_nonneg_left h_exp_prod hA_pos.le
    have h_step2 : T ^ (d - 1) * Real.exp (((d : ℝ) - 1) * (((d : ℝ) - 1) * γ * q)) *
        Real.sqrt d < Real.sqrt d * (succMin Bq ⟨d - 1, by omega⟩) ^ (d - 1) :=
      lt_of_lt_of_le (lt_of_lt_of_le h_step1 hcovol_le) hprod_le
    rw [mul_comm _ (Real.sqrt d)] at h_step2
    exact lt_of_mul_lt_mul_left h_step2 hd_pos.le
  have hlast_gt : T * Real.exp (((d : ℝ) - 1) * γ * q) < succMin Bq ⟨d - 1, by omega⟩ :=
    lt_of_pow_lt_pow_left₀ (d - 1) (succMin_nonneg Bq _) hpow_lt
  have hT_nonneg : 0 ≤ T := mul_nonneg hd_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
  have hexp_ge1 : 1 ≤ Real.exp (((d : ℝ) - 1) * γ * q) := by
    refine Real.one_le_exp ?_
    have : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact mul_nonneg (mul_nonneg this hγ_pos.le) hq_nonneg
  have hlast_gt_T : T < succMin Bq ⟨d - 1, by omega⟩ := by
    have h1 : T * 1 ≤ T * Real.exp (((d : ℝ) - 1) * γ * q) :=
      mul_le_mul_of_nonneg_left hexp_ge1 hT_nonneg
    linarith
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => succMin Bq i ≤ T)
  have h0_mem : (⟨0, by omega⟩ : Fin d) ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpow_ge1 : 1 ≤ (Real.sqrt 2) ^ (d - 1) := one_le_pow₀ hsqrt2_ge1
    calc succMin Bq ⟨0, by omega⟩ ≤ Real.sqrt d := hlam1_le
      _ = Real.sqrt d * 1 := (mul_one _).symm
      _ ≤ Real.sqrt d * (Real.sqrt 2) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left hpow_ge1 hd_pos.le
  let m : Fin d := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨⟨0, by omega⟩, h0_mem⟩
  have hm_le_T : succMin Bq m ≤ T := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_last : m.val < d - 1 := by
    have hm_lt : m.val < d := m.isLt
    by_contra hge
    have hm_eq : m = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm_eq] at hm_le_T
    linarith
  have hgt_T : ∀ j : Fin d, m < j → T < succMin Bq j := by
    intro j hmj
    by_contra hjle
    push Not at hjle
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩
    have := Finset.le_max' S j hj_mem
    exact absurd (lt_of_lt_of_le hmj this) (lt_irrefl _)
  by_contra hno
  push Not at hno
  have hno' : ∀ k : Fin (d - 1), m.val ≤ k.val →
      succMin Bq ⟨k.val + 1, by have := k.isLt; omega⟩ ≤
        Real.exp (γ * q) * succMin Bq ⟨k.val, by have := k.isLt; omega⟩ := by
    intro k hk
    have hk_lt : k.val < d - 1 := k.isLt
    have hT_succ : T < succMin Bq ⟨k.val + 1, by omega⟩ := hgt_T ⟨k.val + 1, by omega⟩ (by
      show m.val < k.val + 1; omega)
    have hpos_k : 0 ≤ succMin Bq ⟨k.val, by omega⟩ := succMin_nonneg Bq _
    have hk0 : succMin Bq ⟨k.val, by omega⟩ ≠ 0 := by
      intro hzero
      have hprod_zero : (∏ i : Fin d, succMin Bq i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (⟨k.val, by omega⟩ : Fin d)) hzero
      rw [hprod_zero] at hcovol_le
      have hpos_covol : 0 < |(A.det : ℝ)| * Real.exp (ρ * q) :=
        mul_pos hA_pos (Real.exp_pos _)
      linarith
    have hkpos : 0 < succMin Bq ⟨k.val, by omega⟩ := lt_of_le_of_ne hpos_k (Ne.symm hk0)
    have hle_div : succMin Bq ⟨k.val + 1, by omega⟩ / succMin Bq ⟨k.val, by omega⟩ ≤
        Real.exp (γ * q) :=
      not_lt.mp fun hlt => absurd (hno k hlt) (not_le.mpr hT_succ)
    exact (div_le_iff₀ hkpos).mp hle_div
  have htele : ∀ s : ℕ, ∀ hs : m.val + s ≤ d - 1,
      succMin Bq ⟨m.val + s, by omega⟩ ≤
        Real.exp ((s : ℝ) * γ * q) * succMin Bq m := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      have h1 := hno' ⟨m.val + s, by omega⟩ (by simp)
      have h2 := ih (by omega)
      have h_eq1 : (⟨m.val + s + 1, by omega⟩ : Fin d) = ⟨m.val + (s + 1), by omega⟩ :=
        Fin.ext (by ring)
      rw [h_eq1] at h1
      calc succMin Bq ⟨m.val + (s + 1), by omega⟩
          ≤ Real.exp (γ * q) * succMin Bq ⟨m.val + s, by omega⟩ := h1
        _ ≤ Real.exp (γ * q) * (Real.exp ((s : ℝ) * γ * q) * succMin Bq m) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = Real.exp (((s + 1 : ℕ) : ℝ) * γ * q) * succMin Bq m := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            push_cast
            ring
  have hlast_le := htele (d - 1 - m.val) (by omega)
  have hlast_eq : (⟨m.val + (d - 1 - m.val), by omega⟩ : Fin d) =
      ⟨d - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hlast_eq] at hlast_le
  have hexp_le : Real.exp (((d - 1 - m.val : ℕ) : ℝ) * γ * q) ≤
      Real.exp (((d : ℝ) - 1) * γ * q) := by
    refine Real.exp_le_exp.mpr ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hγ_pos.le) hq_nonneg
    have hle_nat : (d - 1 - m.val : ℕ) ≤ d - 1 := Nat.sub_le _ _
    have hle_real : ((d - 1 - m.val : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    have hd1 : 1 ≤ d := by omega
    rwa [Nat.cast_sub hd1, Nat.cast_one] at hle_real
  have hcontra : succMin Bq ⟨d - 1, by omega⟩ ≤
      T * Real.exp (((d : ℝ) - 1) * γ * q) := by
    calc succMin Bq ⟨d - 1, by omega⟩
        ≤ Real.exp (((d - 1 - m.val : ℕ) : ℝ) * γ * q) * succMin Bq m := hlast_le
      _ ≤ Real.exp (((d : ℝ) - 1) * γ * q) * T :=
          mul_le_mul hexp_le hm_le_T (succMin_nonneg Bq _) (Real.exp_pos _).le
      _ = T * Real.exp (((d : ℝ) - 1) * γ * q) := mul_comm _ _
  linarith

/-- Step 3 (Davenport's rounding lemma): if `k < d - 1` satisfies
`sqrt d * (sqrt 2)^(d - 1) < lambda_{k+1}(T_q(Lambda_q))`, then there is an integral basis
`h_1, ..., h_d` of `Lambda_q` (from an LLL-reduced basis of `T_q(Lambda_q)`) such that every
`x in Lambda_q` with `||T_q(x)||_infty ≤ 1` lies in `span_Q(h_1, ..., h_k)`. -/
theorem step3_davenport_rounding {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ)
    (k : Fin (d - 1))
    (hgap : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
      succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩) :
    ∃ h : Fin d → (Fin d → ℤ),
      (∀ i, LambdaMem c2 c3 q (h i)) ∧
      LinearIndependent ℚ (fun i r => (h i r : ℚ)) ∧
      (∀ x : Fin d → ℤ, LambdaMem c2 c3 q x →
        (∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
        (fun r => (x r : ℚ)) ∈ Submodule.span ℚ
          (Set.image (fun j : Fin (k.val + 1) =>
            fun r => (h ⟨j.val, by omega⟩ r : ℚ)) Set.univ)) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
  refine ⟨h, fun i => (lambdaMem_iff_exists_mulVec c2 c3 q (h i)).mpr ⟨Z i, rfl⟩, ?_, ?_⟩
  · have hZ_q : IsUnit (Z.map (Int.cast : ℤ → ℚ)).det := by
      have hdet : (Z.map (Int.cast : ℤ → ℚ)).det = (Z.det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det Z).symm
      rw [hdet]
      rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hDq_q : IsUnit ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det := by
      have hdet : ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det =
          ((DqInt c2 c3 q).det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det (DqInt c2 c3 q)).symm
      rw [hdet, DqInt, Matrix.det_diagonal]
      refine Ne.isUnit (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))
    let Mq : Matrix (Fin d) (Fin d) ℚ :=
      (Z.map (Int.cast : ℤ → ℚ)) * ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ))ᵀ
    have hMq_det : Mq.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (IsUnit.ne_zero hZ_q) (IsUnit.ne_zero hDq_q)
    have hli : LinearIndependent ℚ Mq := Matrix.linearIndependent_rows_of_det_ne_zero hMq_det
    have hrow : ∀ i : Fin d, Mq i = (fun r => (h i r : ℚ)) := by
      intro i
      ext r
      simp [Mq, h, DqInt, Matrix.mul_apply, Matrix.mulVec_diagonal, Matrix.diagonal_apply, mul_comm]
    have hMq_eq : (fun i r => (h i r : ℚ)) = Mq := (funext hrow).symm
    rwa [hMq_eq]
  · intro x hx_mem hx_box
    obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
    let z : Fin d → ℤ := Z.det • (Zᵀ.adjugate *ᵥ y)
    have hz_eq : Zᵀ *ᵥ z = y := by
      have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [Matrix.mul_adjugate, Matrix.det_transpose]
      calc Zᵀ *ᵥ z
          = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ y)) := by
              dsimp only [z]
              rw [Matrix.mulVec_smul]
        _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = (Z.det * Z.det) • y := by
            rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
        _ = y := by
            rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hx_sum : DqInt c2 c3 q *ᵥ y = ∑ i : Fin d, z i • h i := by
      ext r
      have hy_r : y r = ∑ i : Fin d, Z i r * z i := by
        have := congrFun hz_eq r
        simpa [Matrix.mulVec, dotProduct] using this.symm
      simp only [h, DqInt, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    let b := zRowBasis Bq Z
    have hb_eq : ∀ i : Fin d, b i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      intro i
      dsimp only [b, zRowBasis, Bq]
      rw [BqMat, ← Matrix.mulVec_mulVec]
      congr 1
      ext r
      simp [h, DqInt, Matrix.mulVec_diagonal]
    let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ))
    have hv_sum : v = ∑ i : Fin d, (z i : ℝ) • b i := by
      have hcast : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) =
          ∑ i : Fin d, (z i : ℝ) • (fun r => (h i r : ℝ)) := by
        ext r
        have := congrFun hx_sum r
        simp [this]
      rw [show v = TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) from rfl, hcast,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hb_eq i]
    have hv_norm : euclidNorm v ≤ Real.sqrt d := by
      have h1 := euclidNorm_le_sqrt_mul_bound v (by norm_num : (0 : ℝ) ≤ 1) hx_box
      simpa [mul_one] using h1
    have hgs_gt : ∀ i : Fin d, k.val < i.val → Real.sqrt d < euclidNorm (gsVec b i) := by
      intro i hi
      have h1 : succMin Bq ⟨k.val + 1, by omega⟩ ≤ succMin Bq i :=
        succMin_mono Bq hBq (show (⟨k.val + 1, by omega⟩ : Fin d) ≤ i by
          change k.val + 1 ≤ i.val; omega)
      have h2 : succMin Bq i ≤ (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) :=
        succMin_le_lll_gsVec Bq hBq Z hZ hred hlov i
      have h3 : (Real.sqrt 2) ^ i.val ≤ (Real.sqrt 2) ^ (d - 1) := by
        refine pow_le_pow_right₀ ?_ (by omega)
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have h4 : (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) ≤
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        mul_le_mul_of_nonneg_right h3 (euclidNorm_nonneg _)
      have h5 : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        lt_of_lt_of_le hgap (le_trans h1 (le_trans h2 h4))
      have hpow_pos : 0 < (Real.sqrt 2) ^ (d - 1) :=
        pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
      nlinarith
    have hz_zero : ∀ t : ℕ, ∀ i : Fin d, i.val + t = d - 1 → k.val < i.val → z i = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro i hit hki
        have hv_trunc : v = ∑ j : Fin d, if j ≤ i then (z j : ℝ) • b j else 0 := by
          rw [hv_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j ≤ i
          · rw [if_pos hji]
          · rw [if_neg hji]
            have hij : i < j := not_le.mp hji
            have hj_gt : k.val < j.val := lt_trans hki hij
            have ht' : d - 1 - j.val < t := by
              have : i.val < j.val := hij
              omega
            have hj_zero : z j = 0 := ih (d - 1 - j.val) ht' j (by omega) hj_gt
            simp [hj_zero]
        have hdot : v ⬝ᵥ gsVec b i = (z i : ℝ) * euclidNormSq (gsVec b i) := by
          rw [hv_trunc, sum_dotProduct]
          have hterm : ∀ j : Fin d,
              (if j ≤ i then (z j : ℝ) • b j else 0) ⬝ᵥ gsVec b i =
              if j = i then (z i : ℝ) * euclidNormSq (gsVec b i) else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [if_pos (le_refl _), if_pos rfl, smul_dotProduct, smul_eq_mul]
              congr 1
              conv_lhs => rw [b_eq_gsVec_add b j]
              rw [add_dotProduct, sum_dotProduct]
              have h0 : (∑ r : Fin d, (if r < j then gsCoeff b j r • gsVec b r else 0) ⬝ᵥ
                  gsVec b j) = 0 := by
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hrj : r < j
                · rw [if_pos hrj, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hrj), smul_zero]
                · rw [if_neg hrj, zero_dotProduct]
              rw [h0, add_zero]
              rfl
            · rw [if_neg hji]
              by_cases hjle : j ≤ i
              · rw [if_pos hjle, smul_dotProduct]
                have hjlt : j < i := lt_of_le_of_ne hjle hji
                have hbj : b j ∈
                    Submodule.span ℝ (Set.image (gsVec b) { r : Fin d | r ≤ j }) :=
                  gsVec_mem_span_gsVec_le b j.val j (le_refl _)
                have hdot0 : b j ⬝ᵥ gsVec b i = 0 := by
                  generalize b j = w at hbj ⊢
                  induction hbj using Submodule.span_induction with
                  | mem u hu =>
                    rcases hu with ⟨r, hrj, rfl⟩
                    exact gsVec_dot_gsVec_ne b (ne_of_lt (lt_of_le_of_lt hrj hjlt))
                  | zero => exact zero_dotProduct _
                  | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
                  | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]
                rw [hdot0, smul_zero]
              · rw [if_neg hjle, zero_dotProduct]
          simp_rw [hterm]
          simp
        have hcs := abs_dotProduct_le_euclidNorm v (gsVec b i)
        rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _),
          ← euclidNorm_sq] at hcs
        have hgs_pos : 0 < euclidNorm (gsVec b i) := lt_trans (Real.sqrt_pos.mpr (by
          exact_mod_cast (by omega : 0 < d))) (hgs_gt i hki)
        have h_lt : |(z i : ℝ)| * (euclidNorm (gsVec b i) * euclidNorm (gsVec b i)) <
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) := by
          have h1 : |(z i : ℝ)| * (euclidNorm (gsVec b i) ^ 2) ≤
              Real.sqrt d * euclidNorm (gsVec b i) :=
            le_trans hcs (mul_le_mul_of_nonneg_right hv_norm hgs_pos.le)
          have h2 : Real.sqrt d * euclidNorm (gsVec b i) <
              euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
            mul_lt_mul_of_pos_right (hgs_gt i hki) hgs_pos
          linarith [show euclidNorm (gsVec b i) ^ 2 =
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) from sq _]
        have hsq_pos : 0 < euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
          mul_pos hgs_pos hgs_pos
        have hz_abs : |(z i : ℝ)| < 1 := by nlinarith
        have hz_int : |z i| < 1 := by exact_mod_cast hz_abs
        have hz_bnd := abs_lt.mp hz_int
        omega
    have hx_rat : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℚ)) =
        ∑ i : Fin d, if i.val ≤ k.val then (z i : ℚ) • (fun r => (h i r : ℚ)) else 0 := by
      ext r
      have := congrFun hx_sum r
      simp only [this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hik : i.val ≤ k.val
      · rw [if_pos hik]
        rfl
      · rw [if_neg hik]
        have hki : k.val < i.val := by omega
        have hzi : z i = 0 := hz_zero (d - 1 - i.val) i (by omega) hki
        simp [hzi]
    rw [hx_rat]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.val ≤ k.val
    · rw [if_pos hik]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨i.val, by omega⟩, Set.mem_univ _, rfl⟩
    · rw [if_neg hik]
      exact Submodule.zero_mem _

end Step3GapAndDavenport

end Erdos1062
end PortedLattice

section PortedDavenport


/-
# Davenport's Rounding Lemma in `ℝ^N` and LLL Successive-Minima Bounds

This module proves:
1. `davenport_pivot_perm` & `davenport_rounding`: Davenport's lemma in `ℝ^N` (`N ≥ 1`),
   producing a coordinate permutation `π` and an integral triangular basis change
   `w_b = v_b - ∑_{a < b} c_{a,b} w_a` (`c_{a,b} ∈ ℤ`) with `|w_b (π i)| ≤ C_N * min (R b) (R i)`.
2. `euclidNorm_zRowBasis_le_pow_succMin`, `succMin_BqMat_zero_ge`, and `prod_succMin_BqMat_le`:
   upper and lower bounds on LLL-reduced bases and successive minima of `BqMat A cInf c2 c3 q`.
-/



open scoped BigOperators Matrix
open Erdos1062

namespace Erdos1062Davenport

section DavenportLemma

def leadSubmatrix {N : ℕ} (v : Fin N → (Fin N → ℝ)) (π : Equiv.Perm (Fin N))
    (k : ℕ) (hk : k ≤ N) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a i => v ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩)

/-- Backward Laplace-expansion step: if `M = leadSubmatrix v π (m + 1)` has
`|M.det| ≥ L * (m + 1) * R m`, then swapping `Fin.last m` with some `j : Fin (m + 1)` in `π`
gives `|leadSubmatrix v π' m| ≥ L`. -/
private lemma davenport_pivot_step {N m : ℕ} (hm : m + 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ) (hR : 0 < R ⟨m, by omega⟩)
    (hv : ∀ i : Fin N, |v ⟨m, by omega⟩ i| ≤ R ⟨m, by omega⟩)
    (π : Equiv.Perm (Fin N)) {L : ℝ} (_hL : 0 ≤ L)
    (hdet : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ ≤
      |(leadSubmatrix v π (m + 1) hm).det|) :
    ∃ π' : Equiv.Perm (Fin N),
      (∀ x : Fin N, m + 1 ≤ x.1 → π' x = π x) ∧
      (∀ (k : ℕ) (_hk1 : m + 1 ≤ k) (hk2 : k ≤ N),
        |(leadSubmatrix v π' k hk2).det| = |(leadSubmatrix v π k hk2).det|) ∧
      L ≤ |(leadSubmatrix v π' m (by omega)).det| := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := leadSubmatrix v π (m + 1) hm
  let i₀ : Fin (m + 1) := Fin.last m
  have hexp : M.det = ∑ j : Fin (m + 1),
      (-1 : ℝ) ^ ((i₀ : ℕ) + (j : ℕ)) * M i₀ j * (M.submatrix i₀.succAbove j.succAbove).det := by
    rw [Matrix.det_succ_row M i₀]
  have htri : |M.det| ≤ ∑ j : Fin (m + 1),
      R ⟨m, by omega⟩ * |(M.submatrix i₀.succAbove j.succAbove).det| := by
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have h1 : |(-1 : ℝ) ^ ((i₀ : ℕ) + (j : ℕ))| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hM : |M i₀ j| ≤ R ⟨m, by omega⟩ := by
      simpa [M, leadSubmatrix, i₀] using hv (π ⟨j.1, by omega⟩)
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hex : ∃ j : Fin (m + 1),
      L ≤ |(M.submatrix i₀.succAbove j.succAbove).det| := by
    by_contra hlt
    push Not at hlt
    have hsum_eq : (∑ _j : Fin (m + 1), R ⟨m, by omega⟩ * L) =
        L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_strict : ∑ j : Fin (m + 1),
        R ⟨m, by omega⟩ * |(M.submatrix i₀.succAbove j.succAbove).det| <
        ∑ _j : Fin (m + 1), R ⟨m, by omega⟩ * L :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le hR.le)
        ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt _) hR⟩
    linarith
  rcases hex with ⟨j, hj⟩
  let a_last : Fin N := ⟨m, by omega⟩
  let a_j : Fin N := ⟨j.1, by omega⟩
  let π' : Equiv.Perm (Fin N) := π * Equiv.swap a_last a_j
  refine ⟨π', fun x hx => ?_, ?_, ?_⟩
  · have hne1 : x ≠ a_last := fun h => by
      have := congrArg Fin.val h; dsimp [a_last] at this; omega
    have hne2 : x ≠ a_j := fun h => by
      have := congrArg Fin.val h; dsimp [a_j] at this; have := j.isLt; omega
    simp [π', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · intro k hk1 hk2
    let sw : Equiv.Perm (Fin k) := Equiv.swap ⟨m, by omega⟩ ⟨j.1, by omega⟩
    have hmat_k : leadSubmatrix v π' k hk2 = (leadSubmatrix v π k hk2).submatrix id sw := by
      ext a i
      simp only [leadSubmatrix, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      congr 1
      change π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) = π ⟨(sw i).1, by omega⟩
      congr 1
      apply Fin.ext
      dsimp [sw, a_last, a_j]
      by_cases hi1 : i.1 = m
      · have hi1'' : i = ⟨m, by omega⟩ := Fin.ext hi1
        simp [hi1'', Equiv.swap_apply_left]
      · by_cases hi2 : i.1 = j.1
        · have hi2'' : i = ⟨j.1, by omega⟩ := Fin.ext hi2
          simp [hi2'', Equiv.swap_apply_right]
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨m, by omega⟩ := fun h =>
            hi1 (congrArg Fin.val h)
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ := fun h =>
            hi2 (congrArg Fin.val h)
          have hne1' : i ≠ ⟨m, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
          have hne2' : i ≠ ⟨j.1, by omega⟩ := fun h => hi2 (congrArg Fin.val h)
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
    rw [hmat_k, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, abs_mul]
    have hsign : |(Equiv.Perm.sign sw : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign sw) with h | h <;> simp [h]
    rw [hsign, one_mul]
  · -- Relate `leadSubmatrix v π' m` to `M.submatrix i₀.succAbove j.succAbove` via column perm!
    let f : Fin m → Fin m := fun i =>
      if h : i.1 < j.1 then ⟨i.1, by omega⟩
      else if h2 : i.1 = j.1 then ⟨m - 1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    -- Actually even simpler: `(M.submatrix i₀.succAbove j.succAbove)` has columns `j.succAbove`,
    -- and `π' ⟨i.1, _⟩` for `i : Fin m` is a bijection onto `{j.succAbove r | r : Fin m}`!
    let colMap : Fin m → Fin m := fun i =>
      if h : i.1 = j.1 then ⟨m - 1, by omega⟩
      else if hlt : i.1 < j.1 then ⟨i.1, by omega⟩
      else ⟨i.1 - 1, by omega⟩
    have hcol_succ : ∀ i : Fin m,
        π' ⟨i.1, by omega⟩ = π ⟨(j.succAbove (colMap i)).1, by omega⟩ := by
      intro i
      by_cases hij : i.1 = j.1
      · have hij' : (⟨i.1, by omega⟩ : Fin N) = a_j := Fin.ext hij
        rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
          hij', Equiv.swap_apply_right]
        congr 1
        ext
        simp only [colMap, hij, ↓reduceDIte]
        have hm1 : j.1 < m := by omega
        have hj_last : (⟨m - 1, by omega⟩ : Fin m).1 ≥ j.1 := by dsimp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change j.1 ≤ (⟨m - 1, by omega⟩ : Fin m).1; omega)]
        rw [Fin.val_succ]
        dsimp [a_last]
        omega
      · by_cases hlt : i.1 < j.1
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ a_last := by
            intro h; have := congrArg Fin.val h; dsimp [a_last] at this; omega
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ a_j := by
            intro h; have := congrArg Fin.val h; exact hij this
          rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          congr 1; ext
          simp only [colMap, hij, hlt, ↓reduceDIte]
          rw [Fin.succAbove_of_castSucc_lt _ _ (by
            change (⟨i.1, by omega⟩ : Fin m).1 < j.1; exact hlt)]
          rfl
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ a_last := by
            intro h; have := congrArg Fin.val h; dsimp [a_last] at this; omega
          have hne2 : (⟨i.1, by omega⟩ : Fin N) ≠ a_j := by
            intro h; have := congrArg Fin.val h; exact hij this
          rw [show π' ⟨i.1, by omega⟩ = π (Equiv.swap a_last a_j ⟨i.1, by omega⟩) from rfl,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          congr 1; ext
          simp only [colMap, hij, hlt, ↓reduceDIte]
          have hge : j.1 ≤ (⟨i.1 - 1, by omega⟩ : Fin m).1 := by dsimp; omega
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            change j.1 ≤ (⟨i.1 - 1, by omega⟩ : Fin m).1; exact hge)]
          dsimp; omega
    have hcol_inj : Function.Injective colMap := by
      intro a b hab
      ext
      dsimp only [colMap] at hab
      split_ifs at hab <;> have h1 := congrArg (Fin.val : Fin m → ℕ) hab <;> dsimp at h1 <;> omega
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective colMap (Finite.injective_iff_bijective.mp hcol_inj)
    have hmat_eq : leadSubmatrix v π' m (by omega) =
        (M.submatrix i₀.succAbove j.succAbove).submatrix id σ := by
      ext a i
      simp only [leadSubmatrix, Matrix.submatrix_apply, id_eq, M, i₀, Fin.succAbove_last,
        Matrix.of_apply]
      exact congrArg (v _) (hcol_succ i)
    rw [hmat_eq, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact hj

/-- **Davenport Pivot Permutation**: given `v : Fin N → (Fin N → ℝ)` and `R : Fin N → ℝ` with
`|v b i| ≤ R b` and `c₀ * ∏ b, R b ≤ |(Matrix.of v).det|`, there is `π : Equiv.Perm (Fin N)` such
that every `k × k` leading submatrix (`1 ≤ k ≤ N`) has
`(c₀ / N!) * ∏_{a < k} R a ≤ |(leadSubmatrix v π k).det|`. -/
theorem davenport_pivot_perm {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ)
    (hR_pos : ∀ b, 0 < R b) (hv : ∀ b i, |v b i| ≤ R b)
    {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hdet : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det|) :
    ∃ π : Equiv.Perm (Fin N),
      ∀ (k : ℕ) (hk : k ≤ N),
        (c₀ / (Nat.factorial N : ℝ)) * (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤
          |(leadSubmatrix v π k hk).det| := by
  have hback : ∀ t : ℕ, t ≤ N →
      ∃ π : Equiv.Perm (Fin N),
        (c₀ * ((Nat.factorial (N - t) : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
          (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) ≤
            |(leadSubmatrix v π (N - t) (by omega)).det| ∧
        ∀ (k : ℕ) (hk1 : N - t ≤ k) (hk2 : k ≤ N),
          (c₀ * ((Nat.factorial k : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
            (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤
              |(leadSubmatrix v π k hk2).det| := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Equiv.refl _, ?_, ?_⟩
      · simp only [Nat.sub_zero]
        have hfac0 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        rw [mul_div_cancel_right₀ _ hfac0]
        simpa [leadSubmatrix] using hdet
      · intro k hk1 hk2
        have hkN : k = N := by omega
        subst hkN
        have hfac0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [mul_div_cancel_right₀ _ hfac0]
        simpa [leadSubmatrix] using hdet
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ_cur, hπ_all⟩ := ih (by omega)
      set m := N - (t + 1)
      have hm_eq : N - t = m + 1 := by omega
      have hfac_eq : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hprod_eq : (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) =
          (∏ a : Fin m, R ⟨a.1, by omega⟩) * R ⟨m, by omega⟩ := by
        have : ∀ (k : ℕ) (hk : k ≤ N) (hkm : k = m + 1),
            (∏ a : Fin k, R ⟨a.1, by omega⟩) =
              (∏ a : Fin m, R ⟨a.1, by omega⟩) * R ⟨m, by omega⟩ := by
          intro k hk hkm; subst hkm
          rw [Fin.prod_univ_castSucc]; rfl
        exact this (N - t) (by omega) hm_eq
      let L : ℝ := (c₀ * ((Nat.factorial m : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
        (∏ a : Fin m, R ⟨a.1, by omega⟩)
      have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg (mul_nonneg hc0 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Finset.prod_nonneg fun a _ => (hR_pos _).le)
      have hdet_step : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ ≤
          |(leadSubmatrix v π (m + 1) (by omega)).det| := by
        have h1 : L * ((m + 1 : ℕ) : ℝ) * R ⟨m, by omega⟩ =
            (c₀ * ((Nat.factorial (N - t) : ℕ) : ℝ) / (Nat.factorial N : ℝ)) *
              (∏ a : Fin (N - t), R ⟨a.1, by omega⟩) := by
          dsimp only [L]
          rw [show (Nat.factorial (N - t) : ℝ) = (Nat.factorial (m + 1) : ℝ) by rw [hm_eq],
            hfac_eq, hprod_eq]
          ring
        rw [h1]
        have hdet_eq : (leadSubmatrix v π (m + 1) (by omega)).det =
            (leadSubmatrix v π (N - t) (by omega)).det := by
          have : ∀ (k : ℕ) (hk : k ≤ N) (hkm : k = m + 1),
              (leadSubmatrix v π (m + 1) (by omega)).det = (leadSubmatrix v π k hk).det := by
            intro k hk hkm; subst hkm; rfl
          exact this (N - t) (by omega) hm_eq
        rw [hdet_eq]
        exact hπ_cur
      obtain ⟨π', hπ'_fix, hπ'_keep, hπ'_det⟩ :=
        davenport_pivot_step (by omega) v R (hR_pos _) (hv _) π hL_nn hdet_step
      refine ⟨π', hπ'_det, fun k hk1 hk2 => ?_⟩
      by_cases hkm : k = m
      · subst hkm; exact hπ'_det
      · have hk_ge : N - t ≤ k := by omega
        rw [hπ'_keep k (by omega) hk2]
        exact hπ_all k hk_ge hk2
  obtain ⟨π, _, hπ_all⟩ := hback N le_rfl
  refine ⟨π, fun k hk => ?_⟩
  have h1 := hπ_all k (by omega) hk
  have hfac_ge : (1 : ℝ) ≤ ((Nat.factorial k : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hdiv_le : c₀ / (Nat.factorial N : ℝ) ≤
      c₀ * ((Nat.factorial k : ℕ) : ℝ) / (Nat.factorial N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right hc0 hfac_ge
  exact le_trans (mul_le_mul_of_nonneg_right hdiv_le
    (Finset.prod_nonneg fun _ _ => (hR_pos _).le)) h1

noncomputable def davenportRecConst (N : ℕ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | b + 1 =>
    let prev := davenportRecConst N c₀ b
    let K₀ := (Nat.factorial N : ℝ) / c₀
    max prev (1 + ((b + 1 : ℕ) : ℝ) *
      (K₀ * ((Nat.factorial (b + 1) : ℕ) : ℝ) * prev ^ b + 1 / 2) * prev)

lemma one_le_davenportRecConst (N : ℕ) {c₀ : ℝ} (_hc0 : 0 < c₀) (b : ℕ) :
    1 ≤ davenportRecConst N c₀ b := by
  induction b with
  | zero => simp [davenportRecConst]
  | succ b ih => exact ih.trans (le_max_left _ _)

lemma davenportRecConst_mono (N : ℕ) (c₀ : ℝ) : Monotone (davenportRecConst N c₀) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

/-- **Davenport Rounding Lemma in `ℝ^N`**: given `v : Fin N → (Fin N → ℝ)`, `R : Fin N → ℝ`
positive and monotone, `|v b i| ≤ R b`, and `c₀ * ∏ b, R b ≤ |(Matrix.of v).det|` (`0 < c₀`),
there exist `π : Equiv.Perm (Fin N)`, `w : Fin N → (Fin N → ℝ)`, and `c : Fin N → Fin N → ℤ`
such that `w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0` and
`|w b (π i)| ≤ davenportRecConst N c₀ N * min (R b) (R i)` for all `b, i : Fin N`. -/
theorem davenport_rounding {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N → (Fin N → ℝ)) (R : Fin N → ℝ)
    (hR_pos : ∀ b, 0 < R b) (hR_mono : Monotone R)
    (hv : ∀ b i, |v b i| ≤ R b)
    {c₀ : ℝ} (hc0 : 0 < c₀) (hdet : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det|) :
    ∃ (π : Equiv.Perm (Fin N)) (w : Fin N → (Fin N → ℝ)) (c : Fin N → Fin N → ℤ),
      (∀ b : Fin N, w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0) ∧
      (∀ b i : Fin N, |w b (π i)| ≤ davenportRecConst N c₀ N * min (R b) (R i)) := by
  obtain ⟨π, hπ⟩ := davenport_pivot_perm hN v R hR_pos hv hc0.le hdet
  let K₀ : ℝ := (Nat.factorial N : ℝ) / c₀
  have hK₀_pos : 0 < K₀ := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) hc0
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (w : Fin N → (Fin N → ℝ)) (c : Fin N → Fin N → ℤ),
        (∀ b : Fin N, b.1 < k →
          w b = v b - ∑ a : Fin N, if a < b then (c a b : ℝ) • w a else 0) ∧
        (∀ b : Fin N, b.1 < k → ∀ i : Fin N,
          |w b (π i)| ≤ davenportRecConst N c₀ k * min (R b) (R i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨v, fun _ _ => 0, fun _ hb => (Nat.not_lt_zero _ hb).elim,
        fun _ hb => (Nat.not_lt_zero _ hb).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨w_p, c_p, hw_p, hwb_p⟩ := ih (by omega)
      set prev := davenportRecConst N c₀ k
      have hprev1 : 1 ≤ prev := one_le_davenportRecConst N hc0 k
      by_cases hk0 : k = 0
      · subst hk0
        let b₀ : Fin N := ⟨0, by omega⟩
        refine ⟨fun b => if b = b₀ then v b₀ else w_p b, fun _ _ => 0, ?_, ?_⟩
        · intro b hb
          have hbb : b = b₀ := Fin.ext (by dsimp [b₀]; omega)
          subst hbb
          simp only [↓reduceIte]
          have hsum0 : (∑ a : Fin N, if a < b₀ then ((0 : ℤ) : ℝ) •
              (if a = b₀ then v b₀ else w_p a) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by split_ifs <;> simp
          rw [hsum0, sub_zero]
        · intro b hb i
          have hbb : b = b₀ := Fin.ext (by dsimp [b₀]; omega)
          subst hbb
          simp only [↓reduceIte]
          have hR_min : min (R b₀) (R i) = R b₀ :=
            min_eq_left (hR_mono (Fin.le_def.mpr (Nat.zero_le _)))
          rw [hR_min]
          have h1 : (1 : ℝ) ≤ davenportRecConst N c₀ 1 := one_le_davenportRecConst N hc0 1
          calc |v b₀ (π i)| ≤ R b₀ := hv b₀ (π i)
            _ = 1 * R b₀ := (one_mul _).symm
            _ ≤ davenportRecConst N c₀ 1 * R b₀ :=
                mul_le_mul_of_nonneg_right h1 (hR_pos b₀).le
      · -- `1 ≤ k`, solve `k × k` system for `b_k := ⟨k, hk⟩`.
        let b_k : Fin N := ⟨k, hk⟩
        let W_k : Matrix (Fin k) (Fin k) ℝ := leadSubmatrix w_p π k (by omega)
        let M_k : Matrix (Fin k) (Fin k) ℝ := leadSubmatrix v π k (by omega)
        let U_k : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a a' =>
          if a' = a then 1
          else if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ)
          else 0
        have hMW : M_k = U_k * W_k := by
          ext a i
          simp only [M_k, W_k, leadSubmatrix, Matrix.mul_apply, U_k, Matrix.of_apply]
          have ha_eq := hw_p ⟨a.1, by omega⟩ a.isLt
          have hval := congrFun ha_eq (π ⟨i.1, by omega⟩)
          simp only [Pi.sub_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
            Pi.smul_apply, smul_eq_mul] at hval
          have hv_eq : v ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) =
              w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) +
                ∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
                  (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0 := by
            linarith [hval]
          rw [hv_eq]
          -- Collapse `∑ x : Fin N, if x < a` to `∑ a' : Fin k, if a' < a`.
          have hsum_N : (∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
              (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) =
              ∑ a' : Fin k, if a' < a then
                (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                  w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0 := by
            have hsub : (∑ x : Fin N, if x < ⟨a.1, by omega⟩ then
                (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin N => x.1 < k),
                  if x < ⟨a.1, by omega⟩ then
                    (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0 := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N => x.1 < k)]
              have h0 : (∑ x ∈ Finset.univ.filter (fun x : Fin N => ¬ x.1 < k),
                  if x < ⟨a.1, by omega⟩ then
                    (c_p x ⟨a.1, by omega⟩ : ℝ) * w_p x (π ⟨i.1, by omega⟩) else 0) = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have hnx := (Finset.mem_filter.mp hx).2
                  rw [if_neg]; intro hlt; exact hnx (lt_trans hlt a.isLt)
              rw [h0, add_zero]
            rw [hsub]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
              (fun a' _ => ⟨⟨a'.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a'.isLt⟩,
                Fin.ext rfl⟩)
              (fun x _ => by simp [Fin.lt_def])
          rw [hsum_N]
          have hsum_U : (∑ a' : Fin k, (if a' = a then (1 : ℝ) else
              if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) else 0) *
                w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩)) =
              w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) +
                ∑ a' : Fin k, if a' < a then
                  (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0 := by
            have hsplit : ∀ a' : Fin k,
                (if a' = a then (1 : ℝ) else
                  if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) else 0) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) =
                (if a' = a then w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0) +
                  (if a' < a then (c_p ⟨a'.1, by omega⟩ ⟨a.1, by omega⟩ : ℝ) *
                    w_p ⟨a'.1, by omega⟩ (π ⟨i.1, by omega⟩) else 0) := by
              intro a'
              by_cases ha' : a' = a
              · subst ha'; simp
              · have hnl : ¬ (a' < a' ∧ False) := by simp
                by_cases hlt : a' < a <;> simp [ha', hlt]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
          rw [hsum_U]
        have hU_det : U_k.det = 1 := by
          have hUt_tri : U_kᵀ.BlockTriangular id := by
            intro a a' hlt
            have hlt' : a' < a := hlt
            simp [U_k, hlt'.ne', not_lt.mpr hlt'.le]
          rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hUt_tri]
          refine Finset.prod_eq_one fun a _ => ?_
          simp [U_k]
        have hW_det : W_k.det = M_k.det := by
          rw [hMW, Matrix.det_mul, hU_det, one_mul]
        have hW_det_ge : (1 / K₀) * (∏ a : Fin k, R ⟨a.1, by omega⟩) ≤ |W_k.det| := by
          rw [hW_det, show (1 / K₀) = c₀ / (Nat.factorial N : ℝ) by
            dsimp [K₀]; rw [one_div_div]]
          exact hπ k (by omega)
        have hW_det_pos : 0 < |W_k.det| := lt_of_lt_of_le (mul_pos (div_pos one_pos hK₀_pos)
          (Finset.prod_pos fun a _ => hR_pos _)) hW_det_ge
        have hW_det_ne : W_kᵀ.det ≠ 0 := by
          rw [Matrix.det_transpose]; exact abs_pos.mp hW_det_pos
        let rhs : Fin k → ℝ := fun i => v b_k (π ⟨i.1, by omega⟩)
        let t : Fin k → ℝ := (W_kᵀ.det)⁻¹ • (W_kᵀ.cramer rhs)
        have ht_sol : ∀ i : Fin k, ∑ a : Fin k,
            w_p ⟨a.1, by omega⟩ (π ⟨i.1, by omega⟩) * t a = v b_k (π ⟨i.1, by omega⟩) := by
          intro i
          have h1 : W_kᵀ *ᵥ t = rhs := by
            dsimp only [t]
            rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hW_det_ne,
              one_smul]
          have h2 := congrFun h1 i
          simpa [Matrix.mulVec, dotProduct, W_k, leadSubmatrix, rhs, mul_comm] using h2
        have ht_bnd : ∀ a : Fin k, |t a| ≤
            K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
              (R b_k / R ⟨a.1, by omega⟩) := by
          intro a
          have hca : t a = (W_kᵀ.det)⁻¹ * (W_kᵀ.updateCol a rhs).det := by
            dsimp only [t]
            rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
          rw [hca, abs_mul, abs_inv, Matrix.det_transpose]
          have hup_le : |(W_kᵀ.updateCol a rhs).det| ≤
              ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) := by
            rw [Matrix.det_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ σ : Equiv.Perm (Fin k),
                |Equiv.Perm.sign σ • ∏ i : Fin k, (W_kᵀ.updateCol a rhs) (σ i) i| ≤
                  prev ^ (k - 1) * (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                    (R b_k / R ⟨a.1, by omega⟩) := by
              intro σ
              rw [Units.smul_def, zsmul_eq_mul, abs_mul]
              have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
              rw [hsign, one_mul, Finset.abs_prod]
              have hfac : ∀ i : Fin k, |(W_kᵀ.updateCol a rhs) (σ i) i| ≤
                  if i = a then R b_k else prev * R ⟨i.1, by omega⟩ := by
                intro i
                by_cases hia : i = a
                · subst hia
                  simp only [Matrix.updateCol_self, ↓reduceIte]
                  exact hv b_k (π ⟨(σ i).1, by omega⟩)
                · simp only [Matrix.updateCol_ne hia, Matrix.transpose_apply,
                    W_k, leadSubmatrix, Matrix.of_apply]
                  rw [if_neg hia]
                  have h2 : |w_p ⟨i.1, by omega⟩ (π ⟨(σ i).1, by omega⟩)| ≤
                      prev * min (R ⟨i.1, by omega⟩) (R ⟨(σ i).1, by omega⟩) :=
                    hwb_p ⟨i.1, by omega⟩ i.isLt ⟨(σ i).1, by omega⟩
                  exact h2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
                    (zero_le_one.trans hprev1))
              calc ∏ i : Fin k, |(W_kᵀ.updateCol a rhs) (σ i) i|
                  ≤ ∏ i : Fin k, (if i = a then R b_k else prev * R ⟨i.1, by omega⟩) :=
                    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hfac i
                _ = R b_k * ∏ i ∈ Finset.univ.erase a, (prev * R ⟨i.1, by omega⟩) := by
                    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl]
                    congr 1
                    refine Finset.prod_congr rfl fun i hi => ?_
                    rw [if_neg (Finset.mem_erase.mp hi).1]
                _ = R b_k * (prev ^ (k - 1) *
                      ∏ i ∈ Finset.univ.erase a, R ⟨i.1, by omega⟩) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const,
                      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
                      Fintype.card_fin]
                _ = prev ^ (k - 1) * (R ⟨a.1, by omega⟩ *
                      ∏ i ∈ Finset.univ.erase a, R ⟨i.1, by omega⟩) *
                      (R b_k / R ⟨a.1, by omega⟩) := by
                    have hRa : R ⟨a.1, by omega⟩ ≠ 0 := (hR_pos _).ne'
                    field_simp
                _ = prev ^ (k - 1) * (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                      (R b_k / R ⟨a.1, by omega⟩) := by
                    have hprod_eq := Finset.mul_prod_erase Finset.univ
                      (fun a' : Fin k => R ⟨a'.1, by omega⟩) (Finset.mem_univ a)
                    rw [hprod_eq]
            calc ∑ σ : Equiv.Perm (Fin k),
                  |Equiv.Perm.sign σ • ∏ i : Fin k, (W_kᵀ.updateCol a rhs) (σ i) i|
                ≤ ∑ _σ : Equiv.Perm (Fin k), prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) :=
                  Finset.sum_le_sum fun σ _ => hterm σ
              _ = ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                    nsmul_eq_mul]; ring
          have hinv_le : |W_k.det|⁻¹ ≤ K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩) := by
            have hprod_pos : 0 < ∏ a' : Fin k, R ⟨a'.1, by omega⟩ :=
              Finset.prod_pos fun _ _ => hR_pos _
            rw [inv_le_iff_one_le_mul₀ hW_det_pos]
            have h1 := mul_le_mul_of_nonneg_left hW_det_ge (div_nonneg hK₀_pos.le hprod_pos.le)
            have hK₀_ne : K₀ ≠ 0 := hK₀_pos.ne'
            have hprod_ne : (∏ a' : Fin k, R ⟨a'.1, by omega⟩) ≠ 0 := hprod_pos.ne'
            have heq : K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩) *
                (1 / K₀ * (∏ a' : Fin k, R ⟨a'.1, by omega⟩)) = 1 := by field_simp
            linarith
          calc |W_k.det|⁻¹ * |(W_kᵀ.updateCol a rhs).det|
              ≤ (K₀ / (∏ a' : Fin k, R ⟨a'.1, by omega⟩)) *
                  (((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                    (∏ a' : Fin k, R ⟨a'.1, by omega⟩) * (R b_k / R ⟨a.1, by omega⟩)) :=
                mul_le_mul hinv_le hup_le (abs_nonneg _)
                  (div_nonneg hK₀_pos.le (Finset.prod_nonneg fun _ _ => (hR_pos _).le))
            _ = K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                  (R b_k / R ⟨a.1, by omega⟩) := by
                have hprod_ne : (∏ a' : Fin k, R ⟨a'.1, by omega⟩) ≠ 0 :=
                  (Finset.prod_pos fun _ _ => hR_pos _).ne'
                field_simp
        let c_vec : Fin k → ℤ := fun a => Int.floor (t a + 1 / 2)
        have hc_diff : ∀ a : Fin k, |t a - (c_vec a : ℝ)| ≤ 1 / 2 := by
          intro a
          have h1 : (c_vec a : ℝ) ≤ t a + 1 / 2 := Int.floor_le _
          have h2 : t a + 1 / 2 < (c_vec a : ℝ) + 1 := Int.lt_floor_add_one _
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hc_abs : ∀ a : Fin k, |(c_vec a : ℝ)| ≤
            (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
              (R b_k / R ⟨a.1, by omega⟩) := by
          intro a
          have h1 : |(c_vec a : ℝ)| ≤ |t a| + 1 / 2 := by
            calc |(c_vec a : ℝ)| = |t a - (t a - (c_vec a : ℝ))| := by ring_nf
              _ ≤ |t a| + |t a - (c_vec a : ℝ)| := abs_sub _ _
              _ ≤ |t a| + 1 / 2 := add_le_add le_rfl (hc_diff a)
          have hR_le : 1 ≤ R b_k / R ⟨a.1, by omega⟩ := by
            rw [one_le_div (hR_pos _)]
            exact hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega))
          calc |(c_vec a : ℝ)| ≤ |t a| + 1 / 2 := h1
            _ ≤ K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) *
                  (R b_k / R ⟨a.1, by omega⟩) + (1 / 2) * (R b_k / R ⟨a.1, by omega⟩) := by
                linarith [ht_bnd a]
            _ = (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                  (R b_k / R ⟨a.1, by omega⟩) := by ring
        let c_new : Fin N → Fin N → ℤ := fun a b =>
          if b = b_k then (if ha : a.1 < k then c_vec ⟨a.1, ha⟩ else 0) else c_p a b
        let w_k : Fin N → ℝ := v b_k - ∑ a : Fin N, if a < b_k then (c_new a b_k : ℝ) • w_p a
          else 0
        let w_new : Fin N → (Fin N → ℝ) := fun b => if b = b_k then w_k else w_p b
        refine ⟨w_new, c_new, ?_, ?_⟩
        · intro b hb
          by_cases hbb : b = b_k
          · subst hbb
            dsimp only [w_new, w_k]
            rw [if_pos rfl]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a < b_k
            · have hne : a ≠ b_k := ha.ne
              rw [if_pos ha, if_pos ha, if_neg hne]
            · rw [if_neg ha, if_neg ha]
          · have hlt : b.1 < k := by
              have : b.1 ≠ k := fun h => hbb (Fin.ext h)
              omega
            dsimp only [w_new]
            rw [if_neg hbb, hw_p b hlt]
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a < b
            · have ha_ne : a ≠ b_k := fun h => by
                have hval := congrArg Fin.val h; dsimp [b_k] at hval
                have hlt_a : a.1 < b.1 := Fin.lt_def.mp ha
                omega
              dsimp only [w_new, c_new]
              rw [if_pos ha, if_pos ha, if_neg ha_ne, if_neg hbb]
            · rw [if_neg ha, if_neg ha]
        · intro b hb i
          by_cases hbb : b = b_k
          · subst hbb
            simp only [w_new, ↓reduceIte]
            have hw_sum : w_k (π i) = v b_k (π i) - ∑ a : Fin k,
                (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i) := by
              dsimp only [w_k]
              simp only [Pi.sub_apply, Finset.sum_apply, ite_apply, Pi.zero_apply,
                Pi.smul_apply, smul_eq_mul]
              congr 1
              have hsub : (∑ a : Fin N, if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                    (c_new a b_k : ℝ) * w_p a (π i) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N => a.1 < k)]
                have h1 : (∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                    if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) =
                    ∑ a ∈ Finset.univ.filter (fun a : Fin N => a.1 < k),
                      (c_new a b_k : ℝ) * w_p a (π i) :=
                  Finset.sum_congr rfl fun a ha => by
                    rw [if_pos (Fin.lt_def.mpr (Finset.mem_filter.mp ha).2)]
                have h2 : (∑ a ∈ Finset.univ.filter (fun a : Fin N => ¬ a.1 < k),
                    if a < b_k then (c_new a b_k : ℝ) * w_p a (π i) else 0) = 0 :=
                  Finset.sum_eq_zero fun a ha => by
                    rw [if_neg]; exact (Finset.mem_filter.mp ha).2
                rw [h1, h2, add_zero]
              rw [hsub]
              refine Finset.sum_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
                (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩,
                  Fin.ext rfl⟩)
                (fun a ha => by
                  have ha' : a.1 < k := (Finset.mem_filter.mp ha).2
                  simp [c_new, ha'])
            rw [hw_sum]
            have hC_ge : 1 + ((k : ℝ)) *
                (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev ≤
                davenportRecConst N c₀ (k + 1) := by
              -- Note `davenportRecConst N c₀ (k + 1)` has `k + 1` and `prev^k`, which is `≥`!
              have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
              have hfac1 : ((Nat.factorial k : ℕ) : ℝ) ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              have hpow1 : prev ^ (k - 1) ≤ prev ^ k :=
                pow_le_pow_right₀ hprev1 (Nat.sub_le k 1)
              have h1 : 1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                  prev ≤ 1 + ((k + 1 : ℕ) : ℝ) *
                    (K₀ * ((Nat.factorial (k + 1) : ℕ) : ℝ) * prev ^ k + 1 / 2) * prev := by
                gcongr
              exact h1.trans (le_max_right _ _)
            by_cases hik : i.1 < k
            · have hi_min : min (R b_k) (R i) = R i :=
                min_eq_right (hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega)))
              rw [hi_min]
              have hsol := ht_sol ⟨i.1, hik⟩
              have hdiff_eq : v b_k (π i) - ∑ a : Fin k,
                  (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i) =
                  ∑ a : Fin k, (t a - (c_vec a : ℝ)) * w_p ⟨a.1, by omega⟩ (π i) := by
                rw [← hsol, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [hdiff_eq]
              calc |∑ a : Fin k, (t a - (c_vec a : ℝ)) * w_p ⟨a.1, by omega⟩ (π i)|
                  ≤ ∑ a : Fin k, |t a - (c_vec a : ℝ)| * |w_p ⟨a.1, by omega⟩ (π i)| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                    rw [abs_mul]
                _ ≤ ∑ _a : Fin k, (1 / 2) * (prev * R i) := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    refine mul_le_mul (hc_diff a) ?_ (abs_nonneg _) (by norm_num)
                    exact (hwb_p ⟨a.1, by omega⟩ a.isLt i).trans
                      (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hprev1))
                _ = ((k : ℝ) * (1 / 2) * prev) * R i := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ (1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                      prev) * R i := by
                    refine mul_le_mul_of_nonneg_right ?_ (hR_pos i).le
                    have hnn : 0 ≤ K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) := by
                      positivity
                    have hprev_nn : 0 ≤ prev := zero_le_one.trans hprev1
                    have hmul_le : (k : ℝ) * (1 / 2) * prev ≤
                        (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                          prev :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hprev_nn
                    linarith
                _ ≤ davenportRecConst N c₀ (k + 1) * R i :=
                    mul_le_mul_of_nonneg_right hC_ge (hR_pos i).le
            · have hi_min : min (R b_k) (R i) = R b_k :=
                min_eq_left (hR_mono (Fin.le_def.mpr (by dsimp [b_k]; omega)))
              rw [hi_min]
              calc |v b_k (π i) - ∑ a : Fin k, (c_vec a : ℝ) * w_p ⟨a.1, by omega⟩ (π i)|
                  ≤ |v b_k (π i)| + ∑ a : Fin k, |(c_vec a : ℝ)| *
                      |w_p ⟨a.1, by omega⟩ (π i)| := by
                    refine (abs_sub_le _ 0 _).trans ?_
                    rw [sub_zero, zero_sub, abs_neg]
                    refine add_le_add le_rfl ?_
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                    rw [abs_mul]
                _ ≤ R b_k + ∑ _a : Fin k,
                      ((K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev) *
                        R b_k := by
                    refine add_le_add (hv b_k (π i)) (Finset.sum_le_sum fun a _ => ?_)
                    have hwa : |w_p ⟨a.1, by omega⟩ (π i)| ≤ prev * R ⟨a.1, by omega⟩ :=
                      (hwb_p ⟨a.1, by omega⟩ a.isLt i).trans
                        (mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hprev1))
                    have hmul := mul_le_mul (hc_abs a) hwa (abs_nonneg _)
                      (mul_nonneg (by positivity) (div_nonneg (hR_pos _).le (hR_pos _).le))
                    have hRa : R ⟨a.1, by omega⟩ ≠ 0 := (hR_pos _).ne'
                    have heq : (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                        (R b_k / R ⟨a.1, by omega⟩) * (prev * R ⟨a.1, by omega⟩) =
                        (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) * prev *
                          R b_k := by field_simp
                    linarith
                _ = (1 + (k : ℝ) * (K₀ * ((Nat.factorial k : ℕ) : ℝ) * prev ^ (k - 1) + 1 / 2) *
                      prev) * R b_k := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ davenportRecConst N c₀ (k + 1) * R b_k :=
                    mul_le_mul_of_nonneg_right hC_ge (hR_pos b_k).le
          · have hlt : b.1 < k := by
              have : b.1 ≠ k := fun h => hbb (Fin.ext h)
              omega
            simp only [w_new, hbb, ↓reduceIte]
            exact (hwb_p b hlt i).trans (mul_le_mul_of_nonneg_right
              (davenportRecConst_mono N c₀ (Nat.le_succ k)) (le_min (hR_pos b).le (hR_pos i).le))
  obtain ⟨w, c, hw, hwb⟩ := hind N le_rfl
  exact ⟨π, w, c, fun b => hw b b.isLt, fun b i => hwb b b.isLt i⟩

end DavenportLemma

section LLLBounds

/-- For any LLL-reduced basis `b = zRowBasis B Z`, `‖gsVec b j‖ ≤ (√2)^(n-1) * λ_j`. -/
lemma euclidNorm_gsVec_le_pow_succMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (j : Fin n) :
    euclidNorm (gsVec (zRowBasis B Z) j) ≤ (Real.sqrt 2) ^ (n - 1) * succMin B j := by
  let b := zRowBasis B Z
  have hpow_pos : (0 : ℝ) < (Real.sqrt 2) ^ (n - 1) :=
    pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  rw [← div_le_iff₀' hpow_pos]
  apply le_csInf (succMin_set_nonempty B hB j)
  rintro R ⟨v, hv_lat, hv_li, hv_norm⟩
  rw [div_le_iff₀' hpow_pos]
  let w : Fin j.val → (Fin n → ℝ) := fun i => b ⟨i.val, lt_trans i.isLt j.isLt⟩
  have hex : ∃ t : Fin (j.val + 1),
      ¬ (v t ∈ Submodule.span ℝ (Set.range w)) := by
    by_contra hall
    push Not at hall
    have hspan_le : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range w) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hall t
    have hrank1 := finrank_span_eq_card hv_li
    have hrank2 : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) ≤ j.val := by
      have hcard := finrank_span_le_card (R := ℝ) (M := Fin n → ℝ) (Set.range w)
      refine hcard.trans ?_
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hrank_le : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := Submodule.finrank_mono hspan_le
    rw [hrank1] at hrank_le
    simp only [Fintype.card_fin] at hrank_le
    omega
  rcases hex with ⟨t, ht_not⟩
  have hvt_lat := hv_lat t
  have hvt_norm := hv_norm t
  obtain ⟨z, hz_eq⟩ := hvt_lat
  let y : Fin n → ℤ := Zᵀ.adjugate *ᵥ z
  let u : Fin n → ℤ := Z.det • y
  have hu_eq : Zᵀ *ᵥ u = z := by
    have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [Matrix.mul_adjugate, Matrix.det_transpose]
    calc Zᵀ *ᵥ u
        = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ z)) := by
            dsimp only [u, y]; rw [Matrix.mulVec_smul]
      _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = (Z.det * Z.det) • z := by
          rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      _ = z := by rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
  have hvt_sum : v t = ∑ i : Fin n, (u i : ℝ) • b i := by
    rw [hz_eq]
    have hz_sum : z = ∑ i : Fin n, u i • Z i := by
      ext r
      have := congrFun hu_eq r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this.symm
    ext r
    have hz_x : ∀ x : Fin n, z x = ∑ i : Fin n, u i * Z i x := fun x => by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz_sum x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [b]
    simp_rw [hz_x, Int.cast_sum, Finset.mul_sum, Int.cast_mul, zRowBasis, Matrix.mulVec,
      dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hex_ge : ∃ i : Fin n, j ≤ i ∧ u i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht_not
    rw [hvt_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i.val, hij⟩, rfl⟩
    · have hu0 : u i = 0 := hall i (not_lt.mp hij)
      simp [hu0]
  have hi_ne : ∃ i : Fin n, j ≤ i ∧ u i ≠ 0 ∧ ∀ i' : Fin n, i < i' → u i' = 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun i => j ≤ i ∧ u i ≠ 0)
    have hS_ne : S.Nonempty := by
      rcases hex_ge with ⟨i, hij, hui⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hui⟩⟩
    let i := S.max' hS_ne
    have hi_mem := S.max'_mem hS_ne
    rw [Finset.mem_filter] at hi_mem
    refine ⟨i, hi_mem.2.1, hi_mem.2.2, fun i' hii' => ?_⟩
    by_contra hu0
    have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans hi_mem.2.1 hii'.le, hu0⟩
    have := Finset.le_max' S i' hi'_mem
    exact absurd (lt_of_lt_of_le hii' this) (lt_irrefl _)
  rcases hi_ne with ⟨i, hij, hui_ne, hi_top⟩
  have hvt_trunc : v t = ∑ l : Fin n, if l ≤ i then (u l : ℝ) • b l else 0 := by
    rw [hvt_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hli : l ≤ i
    · rw [if_pos hli]
    · rw [if_neg hli, hi_top l (not_le.mp hli), Int.cast_zero, zero_smul]
  have hdot : v t ⬝ᵥ gsVec b i = (u i : ℝ) * euclidNormSq (gsVec b i) := by
    rw [hvt_trunc, sum_dotProduct]
    have hterm : ∀ l : Fin n,
        (if l ≤ i then (u l : ℝ) • b l else 0) ⬝ᵥ gsVec b i =
        if l = i then (u i : ℝ) * euclidNormSq (gsVec b i) else 0 := by
      intro l
      by_cases hli : l = i
      · subst hli
        rw [if_pos (le_refl _), if_pos rfl, smul_dotProduct, smul_eq_mul]
        congr 1
        conv_lhs => rw [b_eq_gsVec_add b l]
        rw [add_dotProduct, sum_dotProduct]
        have h0 : (∑ r : Fin n, (if r < l then gsCoeff b l r • gsVec b r else 0) ⬝ᵥ
            gsVec b l) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hrl : r < l
          · rw [if_pos hrl, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hrl), smul_zero]
          · rw [if_neg hrl, zero_dotProduct]
        rw [h0, add_zero]; rfl
      · rw [if_neg hli]
        by_cases hle : l ≤ i
        · rw [if_pos hle, smul_dotProduct]
          have hlt : l < i := lt_of_le_of_ne hle hli
          have hbl : b l ∈ Submodule.span ℝ (Set.image (gsVec b) { r : Fin n | r ≤ l }) :=
            gsVec_mem_span_gsVec_le b l.val l (le_refl _)
          have hdot0 : b l ⬝ᵥ gsVec b i = 0 := by
            generalize b l = z_v at hbl ⊢
            induction hbl using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨r, hrl, rfl⟩
              exact gsVec_dot_gsVec_ne b (ne_of_lt (lt_of_le_of_lt hrl hlt))
            | zero => exact zero_dotProduct _
            | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
            | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]
          rw [hdot0, smul_zero]
        · rw [if_neg hle, zero_dotProduct]
    simp_rw [hterm]
    simp
  have hcs := abs_dotProduct_le_euclidNorm (v t) (gsVec b i)
  rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _), ← euclidNorm_sq] at hcs
  have hgs_pos : 0 < euclidNorm (gsVec b i) :=
    lt_of_le_of_ne (euclidNorm_nonneg _)
      (Ne.symm (mt euclidNorm_eq_zero.mp
        (gsVec_ne_zero_of_linearIndependent (zRowBasis_linearIndependent B hB Z hZ) i)))
  have hui_ge1 : (1 : ℝ) ≤ |(u i : ℝ)| := by exact_mod_cast Int.one_le_abs hui_ne
  have hnorm_le : euclidNorm (gsVec b i) ≤ R := by
    have h1 : euclidNorm (gsVec b i) ^ 2 ≤ |(u i : ℝ)| * euclidNorm (gsVec b i) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hui_ge1
    have h2 : euclidNorm (gsVec b i) * euclidNorm (gsVec b i) ≤ R * euclidNorm (gsVec b i) := by
      have hsq : euclidNorm (gsVec b i) * euclidNorm (gsVec b i) = euclidNorm (gsVec b i) ^ 2 :=
        (sq _).symm
      rw [hsq]
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hvt_norm hgs_pos.le))
    nlinarith
  have hchain :
      euclidNorm (gsVec b j) ≤ (Real.sqrt 2) ^ (i.val - j.val) * euclidNorm (gsVec b i) := by
    have hsq := euclidNormSq_gsVec_le_pow_mul B Z hred hlov (i.val - j.val) j i (by omega)
    rw [euclidNorm, euclidNorm,
      ← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 2) ^ (i.val - j.val)),
      ← Real.sqrt_mul (sq_nonneg _), ← pow_mul, mul_comm (i.val - j.val) 2,
      pow_mul, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_le_sqrt hsq
  have hpow_le : (Real.sqrt 2) ^ (i.val - j.val) ≤ (Real.sqrt 2) ^ (n - 1) := by
    refine pow_le_pow_right₀ ?_ (by omega)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc euclidNorm (gsVec b j)
      ≤ (Real.sqrt 2) ^ (i.val - j.val) * euclidNorm (gsVec b i) := hchain
    _ ≤ (Real.sqrt 2) ^ (n - 1) * R :=
        mul_le_mul hpow_le hnorm_le (euclidNorm_nonneg _) (by positivity)

/-- For any LLL-reduced basis `b = zRowBasis B Z`, `‖b j‖ ≤ n * (sqrt 2)^(n-1) * λ_j`. -/
lemma euclidNorm_zRowBasis_le_pow_succMin {n : ℕ} (_hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsUnit B.det) (Z : Matrix (Fin n) (Fin n) ℤ) (hZ : IsUnit Z.det)
    (hred : SizeReduced B Z) (hlov : LovaszReduced B Z) (j : Fin n) :
    euclidNorm (zRowBasis B Z j) ≤ (n : ℝ) * (Real.sqrt 2) ^ (n - 1) * succMin B j := by
  let b := zRowBasis B Z
  have hgs_le : ∀ r : Fin n, r ≤ j →
      euclidNorm (gsVec b r) ≤ (Real.sqrt 2) ^ (n - 1) * succMin B j := by
    intro r hrj
    have h1 := euclidNorm_gsVec_le_pow_succMin B hB Z hZ hred hlov r
    have h2 : succMin B r ≤ succMin B j := succMin_mono B hB hrj
    have hpow_nn : 0 ≤ (Real.sqrt 2) ^ (n - 1) := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hpow_nn)
  have htri : euclidNorm (b j) ≤
      euclidNorm (gsVec b j) + ∑ r : Fin n, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r)
        else 0 := by
    conv_lhs => rw [b_eq_gsVec_add b j]
    have hsum : ∀ s : Finset (Fin n),
        euclidNorm (∑ r ∈ s, if r < j then gsCoeff b j r • gsVec b r else 0) ≤
          ∑ r ∈ s, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [euclidNorm, euclidNormSq]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        refine (euclidNorm_add_le _ _).trans (add_le_add ?_ ih)
        by_cases haj : a < j
        · rw [if_pos haj, if_pos haj, euclidNorm_smul]
          exact mul_le_mul_of_nonneg_right (hred j a haj) (euclidNorm_nonneg _)
        · simp [haj, euclidNorm, euclidNormSq]
    refine (euclidNorm_add_le _ _).trans (add_le_add le_rfl (hsum Finset.univ))
  have hsum_le : euclidNorm (gsVec b j) +
      ∑ r : Fin n, (if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) ≤
      ((1 : ℝ) + ((j.val : ℝ) / 2)) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := by
    have h1 : (∑ r : Fin n, if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) ≤
        ∑ r : Fin n, if r < j then (1 / 2 : ℝ) * ((Real.sqrt 2) ^ (n - 1) * succMin B j)
          else 0 := by
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with hrj
      · exact mul_le_mul_of_nonneg_left (hgs_le r hrj.le) (by norm_num)
      · exact le_rfl
    have h2 : (∑ r : Fin n, if r < j then (1 / 2 : ℝ) * ((Real.sqrt 2) ^ (n - 1) * succMin B j)
          else 0) = ((j.val : ℝ) / 2) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun r : Fin n => r < j)).card = j.val := by
        have hset : Finset.univ.filter (fun r : Fin n => r < j) = Finset.Iio j := by
          ext r; simp
        rw [hset, Fin.card_Iio]
      rw [hcard]; ring
    linarith [hgs_le j le_rfl, h1, h2]
  have hfac_le : (1 + (j.val : ℝ) / 2) * (Real.sqrt 2) ^ (n - 1) ≤
      (n : ℝ) * (Real.sqrt 2) ^ (n - 1) := by
    have hj1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have h1 : 1 + (j.val : ℝ) / 2 ≤ (n : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsm_nn : 0 ≤ succMin B j := succMin_nonneg B j
  calc euclidNorm (b j)
      ≤ euclidNorm (gsVec b j) +
          ∑ r : Fin n, (if r < j then (1 / 2 : ℝ) * euclidNorm (gsVec b r) else 0) := htri
    _ ≤ (1 + (j.val : ℝ) / 2) * ((Real.sqrt 2) ^ (n - 1) * succMin B j) := hsum_le
    _ = ((1 + (j.val : ℝ) / 2) * (Real.sqrt 2) ^ (n - 1)) * succMin B j := by ring
    _ ≤ ((n : ℝ) * (Real.sqrt 2) ^ (n - 1)) * succMin B j :=
        mul_le_mul_of_nonneg_right hfac_le hsm_nn
    _ = (n : ℝ) * (Real.sqrt 2) ^ (n - 1) * succMin B j := by ring

end LLLBounds

section LatticeMinBounds

open Erdos1062

lemma succMin_BqMat_zero_ge {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) (cInf c2 c3 : Fin d → ℝ) :
    ∃ cLow : ℝ, 0 < cLow ∧ ∀ q : ℝ, 0 ≤ q →
      cLow * Real.exp (-(∑ i : Fin d, |cInf i|) * q) ≤
        succMin (BqMat A cInf c2 c3 q) ⟨0, hd⟩ := by
  let Ainv : Matrix (Fin d) (Fin d) ℚ := A⁻¹
  let M : ℝ := (∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)|) + 1
  let cLow : ℝ := 1 / (M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1))
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow_pos : 0 < (Real.sqrt 2) ^ (d - 1) := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
  have hcLow_pos : 0 < cLow := by positivity
  refine ⟨cLow, hcLow_pos, fun q hq => ?_⟩
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  let h0 : Fin d → ℤ := DqInt c2 c3 q *ᵥ Z ⟨0, hd⟩
  have hZ0_ne : Z ⟨0, hd⟩ ≠ 0 := by
    intro h0z
    have hdet0 : Z.det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨0, hd⟩ (fun j => congrFun h0z j)
    exact (IsUnit.ne_zero hZ) hdet0
  have hDq_ne : ∀ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i ≠ 0 := fun i =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hh0_ne : h0 ≠ 0 := by
    intro hh0
    apply hZ0_ne
    ext i
    have hi := congrFun hh0 i
    simp only [h0, DqInt, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hDq_ne i)
  obtain ⟨r, hr_ne⟩ := Function.ne_iff.mp hh0_ne
  have hr_ge1 : (1 : ℝ) ≤ |(h0 r : ℝ)| := by exact_mod_cast Int.one_le_abs hr_ne
  let b0 : Fin d → ℝ := zRowBasis Bq Z ⟨0, hd⟩
  have hb0_eq : b0 = TqMat A cInf q *ᵥ (fun j => (h0 j : ℝ)) := by
    dsimp [b0, zRowBasis, Bq, BqMat, h0]
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [DqInt, Matrix.mulVec_diagonal]
  have hAr_inv : (A.map (Rat.cast : ℚ → ℝ))⁻¹ = Ainv.map (Rat.cast : ℚ → ℝ) := by
    have hA_unit : IsUnit (A.map (Rat.cast : ℚ → ℝ)).det := by
      have hdet : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
        simpa using ((Rat.castHom ℝ).map_det A).symm
      rw [hdet]
      exact Ne.isUnit (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
    have hmul : A.map (Rat.castHom ℝ) * Ainv.map (Rat.castHom ℝ) = 1 := by
      rw [← Matrix.map_mul]
      have hAA : A * Ainv = 1 := Matrix.mul_nonsing_inv A hA
      rw [hAA]
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]
      dsimp [Rat.castHom]
      split_ifs <;> norm_num
    change (A.map (Rat.castHom ℝ))⁻¹ = Ainv.map (Rat.castHom ℝ)
    exact Matrix.inv_eq_right_inv hmul
  have hh0_eq : (fun j => (h0 j : ℝ)) =
      Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
        (Matrix.diagonal (fun i => Real.exp (cInf i * q)) *ᵥ b0) := by
    have hdiag_inv : Matrix.diagonal (fun i => Real.exp (cInf i * q)) * TqMat A cInf q =
        A.map (Rat.cast : ℚ → ℝ) := by
      rw [TqMat, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun i => Real.exp (cInf i * q) * Real.exp (-cInf i * q)) =
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [← Real.exp_add]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [h1, Matrix.one_mul]
    calc (fun j => (h0 j : ℝ))
        = (Ainv.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ)) *ᵥ (fun j => (h0 j : ℝ)) := by
          rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hA]
          ext j; simp
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ (A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j => (h0 j : ℝ))) := by
          rw [Matrix.mulVec_mulVec]
          rfl
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
            ((Matrix.diagonal (fun i => Real.exp (cInf i * q)) * TqMat A cInf q) *ᵥ
              (fun j => (h0 j : ℝ))) := by
          rw [hdiag_inv]
      _ = Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ
            (Matrix.diagonal (fun i => Real.exp (cInf i * q)) *ᵥ b0) := by
          rw [← Matrix.mulVec_mulVec, ← hb0_eq]
  have hr_le : |(h0 r : ℝ)| ≤ M * Real.exp ((∑ i : Fin d, |cInf i|) * q) * euclidNorm b0 := by
    have hcomp := congrFun hh0_eq r
    rw [hcomp, Matrix.mulVec_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_diagonal]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin d,
        |MulOpposite.op (Real.exp (cInf i * q) * b0 i) •
          (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r| ≤
        |(Ainv r i : ℝ)| * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) := by
      intro i
      rw [op_smul_eq_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hT : (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r = (Ainv r i : ℝ) := rfl
      rw [hT]
      have hexp : Real.exp (cInf i * q) ≤ Real.exp ((∑ j : Fin d, |cInf j|) * q) := by
        apply Real.exp_le_exp.mpr
        refine mul_le_mul_of_nonneg_right ?_ hq
        exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (cInf j))
          (Finset.mem_univ i))
      have hbi : |b0 i| ≤ euclidNorm b0 := by
        rw [← Real.sqrt_sq (abs_nonneg (b0 i)), sq_abs]
        unfold euclidNorm euclidNormSq
        simpa [dotProduct, sq] using
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (b0 j))
            (Finset.mem_univ i))
      have h1 : Real.exp (cInf i * q) * |b0 i| ≤
          Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0 :=
        mul_le_mul hexp hbi (abs_nonneg _) (Real.exp_pos _).le
      calc Real.exp (cInf i * q) * |b0 i| * |(Ainv r i : ℝ)|
          = |(Ainv r i : ℝ)| * (Real.exp (cInf i * q) * |b0 i|) := by ring
        _ ≤ |(Ainv r i : ℝ)| * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [← Finset.sum_mul]
    have hsum_le : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ M := by
      have hle : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ ∑ s : Fin d, ∑ i : Fin d, |(Ainv s i : ℝ)| :=
        Finset.single_le_sum (f := fun s : Fin d => ∑ i : Fin d, |(Ainv s i : ℝ)|)
          (fun s _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
      linarith
    have hmul_le := mul_le_mul_of_nonneg_right hsum_le
      (mul_nonneg (Real.exp_pos ((∑ j : Fin d, |cInf j|) * q)).le (euclidNorm_nonneg b0))
    linarith [show M * (Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0) =
      M * Real.exp ((∑ j : Fin d, |cInf j|) * q) * euclidNorm b0 by ring]
  have hb0_le := euclidNorm_zRowBasis_le_pow_succMin hd Bq hBq Z hZ hred hlov ⟨0, hd⟩
  have h1_le : 1 ≤ M * Real.exp ((∑ i : Fin d, |cInf i|) * q) *
      ((d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq ⟨0, hd⟩) := by
    refine hr_ge1.trans (hr_le.trans ?_)
    exact mul_le_mul_of_nonneg_left hb0_le (mul_nonneg hM_pos.le (Real.exp_pos _).le)
  have h_rearr : 1 ≤ (M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1)) *
      (Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩) := by linarith
  have hden_pos : 0 < M * (d : ℝ) * (Real.sqrt 2) ^ (d - 1) := by positivity
  have hinv_le : cLow ≤ Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩ := by
    dsimp [cLow]
    rw [div_le_iff₀ hden_pos]
    linarith
  have hexp_mul :=
    mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos (-(∑ i : Fin d, |cInf i|) * q)).le
  calc cLow * Real.exp (-(∑ i : Fin d, |cInf i|) * q)
      = Real.exp (-(∑ i : Fin d, |cInf i|) * q) * cLow := by ring
    _ ≤ Real.exp (-(∑ i : Fin d, |cInf i|) * q) *
          (Real.exp ((∑ i : Fin d, |cInf i|) * q) * succMin Bq ⟨0, hd⟩) := hexp_mul
    _ = (Real.exp (-(∑ i : Fin d, |cInf i|) * q) * Real.exp ((∑ i : Fin d, |cInf i|) * q)) *
          succMin Bq ⟨0, hd⟩ := by ring
    _ = succMin Bq ⟨0, hd⟩ := by
        rw [← Real.exp_add, show -(∑ i : Fin d, |cInf i|) * q + (∑ i : Fin d, |cInf i|) * q = 0
          by ring, Real.exp_zero, one_mul]

lemma covol_BqMat_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (hq : 0 ≤ q) :
    latticeCovol (BqMat A cInf c2 c3 q) ≤ (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
  rw [latticeCovol, BqMat, TqMat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    det_map_int_cast, DqInt, Matrix.det_diagonal]
  have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
    simpa using ((Rat.castHom ℝ).map_det A).symm
  rw [hmap, abs_mul, abs_mul]
  have hprod1_pos : 0 < ∏ i : Fin d, Real.exp (-cInf i * q) :=
    Finset.prod_pos fun i _ => Real.exp_pos _
  have hprod2_pos : (0 : ℝ) < ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i :
      ℤ) : ℝ) := by
    push_cast
    refine Finset.prod_pos fun i _ => mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
  rw [abs_of_pos hprod1_pos, abs_of_pos hprod2_pos]
  have h2_le : ∀ i : Fin d, (2 : ℝ) ^ uExp c2 q i ≤ 2 * Real.exp (-c2 i * q) := by
    intro i
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg_nn : 0 ≤ -c2 i * q / Real.log 2 :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr (hc2 i)) hq) hlog2.le
    have hceil : (uExp c2 q i : ℝ) < -c2 i * q / Real.log 2 + 1 := Nat.ceil_lt_add_one harg_nn
    have hmul : (uExp c2 q i : ℝ) * Real.log 2 ≤ -c2 i * q + Real.log 2 := by
      have := (lt_div_iff₀ hlog2).mp (by linarith : (uExp c2 q i : ℝ) - 1 < -c2 i * q / Real.log 2)
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num)]
      at hexp
    linarith
  have h3_le : ∀ i : Fin d, (3 : ℝ) ^ vExp c3 q i ≤ 3 * Real.exp (-c3 i * q) := by
    intro i
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have harg_nn : 0 ≤ -c3 i * q / Real.log 3 :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr (hc3 i)) hq) hlog3.le
    have hceil : (vExp c3 q i : ℝ) < -c3 i * q / Real.log 3 + 1 := Nat.ceil_lt_add_one harg_nn
    have hmul : (vExp c3 q i : ℝ) * Real.log 3 ≤ -c3 i * q + Real.log 3 := by
      have := (lt_div_iff₀ hlog3).mp (by linarith : (vExp c3 q i : ℝ) - 1 < -c3 i * q / Real.log 3)
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_add, Real.exp_log (by norm_num)]
      at hexp
    linarith
  have hprod_le : (∏ i : Fin d, Real.exp (-cInf i * q)) *
      ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ) ≤
      (6 : ℝ) ^ d * Real.exp (ρ * q) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin d,
        Real.exp (-cInf i * q) * ((2 : ℝ) ^ uExp c2 q i * (3 : ℝ) ^ vExp c3 q i) ≤
        6 * Real.exp (-(cInf i + c2 i + c3 i) * q) := by
      intro i
      have h23 : (2 : ℝ) ^ uExp c2 q i * (3 : ℝ) ^ vExp c3 q i ≤
          (2 * Real.exp (-c2 i * q)) * (3 * Real.exp (-c3 i * q)) :=
        mul_le_mul (h2_le i) (h3_le i) (pow_nonneg (by norm_num) _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left h23 (Real.exp_pos (-cInf i * q)).le
      have hexp_eq : Real.exp (-cInf i * q) *
          (2 * Real.exp (-c2 i * q) * (3 * Real.exp (-c3 i * q))) =
          6 * Real.exp (-(cInf i + c2 i + c3 i) * q) := by
        have : Real.exp (-cInf i * q) * Real.exp (-c2 i * q) * Real.exp (-c3 i * q) =
            Real.exp (-(cInf i + c2 i + c3 i) * q) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith
      linarith
    refine (Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hterm i).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.exp_sum]
    have hsum_eq : ∑ i : Fin d, -(cInf i + c2 i + c3 i) * q = ρ * q := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum]; ring
    rw [hsum_eq]
  have hAabs : 0 ≤ |(A.det : ℝ)| := abs_nonneg _
  calc (∏ i : Fin d, Real.exp (-cInf i * q)) * |(A.det : ℝ)| *
        ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)
      = |(A.det : ℝ)| * ((∏ i : Fin d, Real.exp (-cInf i * q)) *
          ((∏ i : Fin d, (2 : ℤ) ^ uExp c2 q i * (3 : ℤ) ^ vExp c3 q i : ℤ) : ℝ)) := by ring
    _ ≤ |(A.det : ℝ)| * ((6 : ℝ) ^ d * Real.exp (ρ * q)) :=
        mul_le_mul_of_nonneg_left hprod_le hAabs
    _ = (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by ring

lemma prod_succMin_BqMat_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ) {q : ℝ} (hq : 0 ≤ q) :
    ∏ k : Fin d, succMin (BqMat A cInf c2 c3 q) k ≤
      (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  have h1 := prod_succMin_le_lll_covol Bq hBq
  have h2 := covol_BqMat_le A cInf c2 c3 hc2 hc3 ρ hsum hq
  calc ∏ k : Fin d, succMin Bq k
      ≤ (Real.sqrt 2) ^ (d * (d - 1) / 2) * latticeCovol Bq := h1
    _ ≤ (Real.sqrt 2) ^ (d * (d - 1) / 2) * ((6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)| * Real.exp (ρ * q) := by
        ring

end LatticeMinBounds

end Erdos1062Davenport

end PortedDavenport

section PortedCompound


/-
# Compound Matrix Reduction and Height-Free Hyperplane Recovery (Step 4 of Theorem 7.1)

This file formalizes Step (4) of Theorem 7.1 in Kruer–Kohlmeyer:
- `MultiIndex d k`: strictly increasing `k`-tuples in `Fin d`, of cardinality `Nat.choose d k`.
- `wedgeVec`: the `k`-fold exterior / Plücker vector of `k` vectors in `R^d` (`k × k` minors).
- `compoundMatrix`: the `k`-th compound matrix `A^(k)` of a `d × d` matrix `A`.
- Cauchy-Binet (`det_mul_submatrix`), multiplicativity (`compoundMatrix_mul`), identity
  (`compoundMatrix_one`), action on `wedgeVec` (`compoundMatrix_mulVec_wedgeVec`), and
  invertibility (`compoundMatrix_isUnit_det`).
- Local bounds (Archimedean `|·|_∞` and `p`-adic `|·|_p`) for `wedgeVec` and `compoundMatrix`,
  plus the compound exponent profile (`compoundProfile`) preserving nonpositivity and
  strictly negative sum.
- Exterior duality (`wedgePairing`), generalized Laplace expansion (`wedgePairing_wedgeVec`),
  and the height-free recovery map (`recoveredSubspaceFromNormal` / `recoveredSubspaceOfHyperplane`)
  returning from compound hyperplanes in `Λ^(d-k) ℚ^d` to proper prefix subspaces of `ℚ^d`.
-/



namespace Erdos1062

open scoped BigOperators Matrix

section MultiIndex

/-- Strictly increasing `k`-tuples in `Fin d`, indexing the `k`-th exterior power `Λ^k R^d`. -/
abbrev MultiIndex (d k : ℕ) := { f : Fin k → Fin d // StrictMono f }

instance (d k : ℕ) : DecidablePred (StrictMono : (Fin k → Fin d) → Prop) :=
  fun f => decidable_of_iff (∀ i j : Fin k, i < j → f i < f j)
    ⟨fun h _ _ hij => h _ _ hij, fun h _ _ hij => h hij⟩

/-- Equivalence between `MultiIndex d k` and `k`-element subsets of `Fin d`. -/
def multiIndexEquivPowersetCard (d k : ℕ) :
    MultiIndex d k ≃ { s : Finset (Fin d) // s ∈ (Finset.univ : Finset (Fin d)).powersetCard k }
    where
  toFun I := ⟨Finset.univ.image I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]⟩⟩
  invFun s := ⟨fun a => (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2 a).1,
    fun _ _ hab => (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).strictMono hab⟩
  left_inv I := by
    refine Subtype.ext (funext fun a => ?_)
    have himg : (Finset.univ.image I.1).card = k := by
      rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
    have hmono : StrictMono (fun b : Fin k =>
        ((Finset.univ.image I.1).orderIsoOfFin himg b).1) :=
      fun _ _ hab => ((Finset.univ.image I.1).orderIsoOfFin himg).strictMono hab
    have hset : Set.range (fun b : Fin k =>
        ((Finset.univ.image I.1).orderIsoOfFin himg b).1) = Set.range I.1 := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨b, rfl⟩
        have hx := ((Finset.univ.image I.1).orderIsoOfFin himg b).2
        rw [Finset.mem_image] at hx
        rcases hx with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
      · rintro ⟨b, rfl⟩
        have hx : I.1 b ∈ Finset.univ.image I.1 := Finset.mem_image_of_mem _ (Finset.mem_univ b)
        refine ⟨(Finset.univ.image I.1).orderIsoOfFin himg |>.symm ⟨I.1 b, hx⟩, ?_⟩
        simp
    have heq := strictMono_range_inj hmono I.2 |>.mp hset
    exact congrFun heq a
  right_inv s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact (s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2 a).2
    · intro hx
      refine ⟨(s.1.orderIsoOfFin (Finset.mem_powersetCard.mp s.2).2).symm ⟨x, hx⟩, ?_⟩
      simp

theorem card_multiIndex (d k : ℕ) : Fintype.card (MultiIndex d k) = Nat.choose d k := by
  rw [Fintype.card_congr (multiIndexEquivPowersetCard d k)]
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

end MultiIndex

section CompoundMatrix

/-- The `k`-fold Plücker / exterior wedge product of `k` vectors in `R^d`,
indexed by `MultiIndex d k` as `k × k` minors of the `d × k` matrix. -/
def wedgeVec {R : Type*} [CommRing R] {d k : ℕ} (v : Fin k → (Fin d → R)) :
    MultiIndex d k → R :=
  fun I => Matrix.det (Matrix.of fun a b => v b (I.1 a))

/-- The `k`-th compound matrix `A^(k)` of a `d × d` matrix `A`, whose `(I, J)`-entry
is the `k × k` minor `det (A.submatrix I J)`. -/
def compoundMatrix {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) R) :
    Matrix (MultiIndex d k) (MultiIndex d k) R :=
  Matrix.of fun I J => (A.submatrix I.1 J.1).det

private noncomputable def multiIndexPermEquivInj (n k : ℕ) :
    (MultiIndex n k × Equiv.Perm (Fin k)) ≃ { f : Fin k → Fin n // Function.Injective f } where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun f :=
    let s := Finset.univ.image f.1
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let J : MultiIndex n k :=
      ⟨fun a => (s.orderIsoOfFin hs a).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩
    let g : Fin k → Fin k := fun a =>
      (s.orderIsoOfFin hs).symm ⟨f.1 a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have h1 : (s.orderIsoOfFin hs (g a)).1 = (s.orderIsoOfFin hs (g b)).1 := by
        rw [hab]
      have ha : (s.orderIsoOfFin hs (g a)).1 = f.1 a := by simp [g]
      have hb : (s.orderIsoOfFin hs (g b)).1 = f.1 b := by simp [g]
      exact f.2 (ha.symm.trans (h1.trans hb))
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    (J, τ)
  left_inv p := by
    rcases p with ⟨J, τ⟩
    have himg : (Finset.univ.image (J.1 ∘ τ)).card = k := by
      rw [Finset.card_image_of_injective _ (J.2.injective.comp τ.injective), Finset.card_fin]
    have hset : Finset.univ.image (J.1 ∘ τ) = Finset.univ.image J.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨τ a, ha⟩, fun ⟨a, ha⟩ => ⟨τ.symm a, by simpa using ha⟩⟩
    have hJ : (⟨fun a => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg a).1,
        fun _ _ hab => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).strictMono hab⟩ :
        MultiIndex n k) = J := by
      refine Subtype.ext (funext fun a => ?_)
      have hmono : StrictMono (fun b : Fin k =>
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1) :=
        fun _ _ hab => ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).strictMono hab
      have hrange : Set.range (fun b : Fin k =>
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1) = Set.range J.1 := by
        ext x
        simp only [Set.mem_range]
        constructor
        · rintro ⟨b, rfl⟩
          have hx := ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).2
          have hx' : ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg b).1 ∈
              Finset.univ.image J.1 := hset ▸ hx
          rw [Finset.mem_image] at hx'
          rcases hx' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
        · rintro ⟨b, rfl⟩
          have hx : J.1 b ∈ Finset.univ.image (J.1 ∘ τ) := by
            rw [hset]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
          refine ⟨(Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg |>.symm ⟨J.1 b, hx⟩, ?_⟩
          simp
      exact congrFun (strictMono_range_inj hmono J.2 |>.mp hrange) a
    refine Prod.ext hJ (Equiv.ext fun a => ?_)
    apply J.2.injective
    have h1 : J.1 (((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).symm
        ⟨J.1 (τ a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩) =
        ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg (
          ((Finset.univ.image (J.1 ∘ τ)).orderIsoOfFin himg).symm
            ⟨J.1 (τ a), Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)).1 := by
      have := congrArg (fun (K : MultiIndex n k) => K.1) hJ
      exact (congrFun this _).symm
    rw [Equiv.ofBijective_apply]
    simpa using h1
  right_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    dsimp only
    change ((Finset.univ.image f.1).orderIsoOfFin _ ((Equiv.ofBijective _ _) a)).1 = f.1 a
    rw [Equiv.ofBijective_apply]
    exact congrArg Subtype.val ((Finset.orderIsoOfFin _ _).apply_symm_apply _)

private lemma det_submatrix_perm_cols {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    (M.submatrix id τ).det = (Equiv.Perm.sign τ : R) * M.det := by
  rw [← Matrix.det_transpose (M.submatrix id τ)]
  have htr : (M.submatrix id τ).transpose = M.transpose.submatrix τ id := by
    ext i j; rfl
  rw [htr, Matrix.det_permute, Matrix.det_transpose]

/-- **Cauchy-Binet formula** for `k × k` minors of a matrix product `A * B`. -/
theorem det_mul_submatrix {R : Type*} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) (I : Fin k → Fin m) :
    ((A * B).submatrix I id).det =
      ∑ J : MultiIndex n k, (A.submatrix I J.1).det * (B.submatrix J.1 id).det := by
  rw [Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : R) * ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a =
        ∑ f : Fin k → Fin n, (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) := by
    intro σ
    have hprod : ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a =
        ∑ f : Fin k → Fin n, (∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a) := by
      calc ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a
          = ∏ a : Fin k, ∑ j : Fin n, A (I (σ a)) j * B j a := by
            refine Finset.prod_congr rfl fun a _ => ?_
            simp [Matrix.submatrix_apply, Matrix.mul_apply]
        _ = ∑ f : Fin k → Fin n, ∏ a : Fin k, A (I (σ a)) (f a) * B (f a) a := Fintype.prod_sum _
        _ = ∑ f : Fin k → Fin n,
              (∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a) := by
            refine Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    rw [hprod, Finset.mul_sum]
  calc ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ • ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a
      = ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : R) * ∏ a : Fin k, ((A * B).submatrix I id) (σ a) a := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → Fin n, (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) :=
        Finset.sum_congr rfl fun σ _ => hexpand σ
    _ = ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) *
          ((∏ a : Fin k, A (I (σ a)) (f a)) * (∏ a : Fin k, B (f a) a)) := Finset.sum_comm
    _ = ∑ f : Fin k → Fin n, (∏ a : Fin k, B (f a) a) * (A.submatrix I f).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Matrix.det_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
        ring
    _ = _ := by
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun f : Fin k → Fin n => Function.Injective f)]
        have hnoninj : ∑ f : { f : Fin k → Fin n // ¬ Function.Injective f },
            (∏ a : Fin k, B (f.1 a) a) * (A.submatrix I f.1).det = 0 := by
          refine Finset.sum_eq_zero fun f _ => ?_
          have hnot := f.2
          simp only [Function.Injective, not_forall, exists_prop] at hnot
          rcases hnot with ⟨a₁, a₂, heq, hne⟩
          have hdet : (A.submatrix I f.1).det = 0 :=
            Matrix.det_zero_of_column_eq hne (fun i => by simp [heq])
          rw [hdet, mul_zero]
        rw [hnoninj, add_zero]
        rw [← Equiv.sum_comp (multiIndexPermEquivInj n k)]
        rw [Fintype.sum_prod_type]
        dsimp only [multiIndexPermEquivInj]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hsub : ∀ τ : Equiv.Perm (Fin k),
            (A.submatrix I (J.1 ∘ τ)).det =
              (Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det := by
          intro τ
          have h1 : A.submatrix I (J.1 ∘ τ) = (A.submatrix I J.1).submatrix id τ := by
            ext i j; rfl
          rw [h1, det_submatrix_perm_cols]
        have hmul : ∀ τ : Equiv.Perm (Fin k),
            (∏ a : Fin k, B (J.1 (τ a)) a) *
              ((Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det) =
            (A.submatrix I J.1).det *
              ((Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a) := by
          intro τ; ring
        calc ∑ τ : Equiv.Perm (Fin k),
              (∏ a : Fin k, B (J.1 (τ a)) a) * (A.submatrix I (J.1 ∘ τ)).det
            = ∑ τ : Equiv.Perm (Fin k),
                (∏ a : Fin k, B (J.1 (τ a)) a) *
                  ((Equiv.Perm.sign τ : R) * (A.submatrix I J.1).det) :=
              Finset.sum_congr rfl fun τ _ => by rw [hsub τ]
          _ = ∑ τ : Equiv.Perm (Fin k), (A.submatrix I J.1).det *
                ((Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a) :=
              Finset.sum_congr rfl fun τ _ => hmul τ
          _ = (A.submatrix I J.1).det *
                ∑ τ : Equiv.Perm (Fin k),
                  (Equiv.Perm.sign τ : R) * ∏ a : Fin k, B (J.1 (τ a)) a :=
              (Finset.mul_sum _ _ _).symm
          _ = (A.submatrix I J.1).det * (B.submatrix J.1 id).det := by
              congr 1
              rw [Matrix.det_apply]
              refine Finset.sum_congr rfl fun τ _ => ?_
              rw [Units.smul_def, zsmul_eq_mul]
              rfl

/-- Action of `compoundMatrix k A` on `wedgeVec v`:
`A^(k) (v_1 ∧ ... ∧ v_k) = (Av_1) ∧ ... ∧ (Av_k)`. -/
theorem compoundMatrix_mulVec_wedgeVec {R : Type*} [CommRing R] {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) R) (v : Fin k → (Fin d → R)) :
    wedgeVec (fun b => Matrix.mulVec A (v b)) = Matrix.mulVec (compoundMatrix k A) (wedgeVec v) :=
  by
  ext I
  let V : Matrix (Fin d) (Fin k) R := Matrix.of fun i b => v b i
  have hL : wedgeVec (fun b => Matrix.mulVec A (v b)) I = ((A * V).submatrix I.1 id).det := by
    unfold wedgeVec
    exact congrArg Matrix.det (Matrix.ext fun a b => by
      simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct])
  have hR : Matrix.mulVec (compoundMatrix k A) (wedgeVec v) I =
      ∑ J : MultiIndex d k, (A.submatrix I.1 J.1).det * (V.submatrix J.1 id).det := by
    simp only [Matrix.mulVec, dotProduct, compoundMatrix, Matrix.of_apply]
    rfl
  rw [hL, hR, det_mul_submatrix]

/-- Multiplicativity of the `k`-th compound matrix: `(A * B)^(k) = A^(k) * B^(k)`. -/
theorem compoundMatrix_mul {R : Type*} [CommRing R] {d : ℕ} (k : ℕ)
    (A B : Matrix (Fin d) (Fin d) R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext I K
  simp only [compoundMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix I.1 K.1 = (A * (B.submatrix id K.1)).submatrix I.1 id := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hsub, det_mul_submatrix]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1

/-- The `k`-th compound matrix of the identity is the identity. -/
theorem compoundMatrix_one {R : Type*} [CommRing R] {d : ℕ} (k : ℕ) :
    compoundMatrix k (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : (1 : Matrix (Fin d) (Fin d) R).submatrix I.1 I.1 = 1 := by
      ext a b
      simp [Matrix.one_apply, I.2.injective.eq_iff]
    rw [h1, Matrix.det_one, if_pos rfl]
  · have hne : ∃ a : Fin k, I.1 a ∉ Set.range J.1 := by
      by_contra hall
      push Not at hall
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hfin_sub : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
      have hrange : Set.range I.1 = Set.range J.1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      have heq := strictMono_range_inj I.2 J.2 |>.mp hrange
      exact hIJ (Subtype.ext heq)
    rcases hne with ⟨a, ha⟩
    have hrow : ∀ b : Fin k, ((1 : Matrix (Fin d) (Fin d) R).submatrix I.1 J.1) a b = 0 := by
      intro b
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      rw [if_neg]
      intro heq
      exact ha ⟨b, heq.symm⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero a hrow, if_neg hIJ]

/-- If `A ∈ GL_d(ℚ)`, then `A^(k) ∈ GL_{C(d,k)}(ℚ)`. -/
theorem compoundMatrix_isUnit_det {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) :
    IsUnit (compoundMatrix k A).det := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hinv : compoundMatrix k A * compoundMatrix k A⁻¹ = 1 := by
    rw [← compoundMatrix_mul, Matrix.mul_inv_of_invertible, compoundMatrix_one]
  have hdet : (compoundMatrix k A).det * (compoundMatrix k A⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

end CompoundMatrix

section LocalBounds

/-- The induced exponent profile on `MultiIndex d k`: `c^(k)_I = ∑ a : Fin k, c (I a)`. -/
def compoundProfile {d : ℕ} (k : ℕ) (c : Fin d → ℝ) : MultiIndex d k → ℝ :=
  fun I => ∑ a : Fin k, c (I.1 a)

theorem compoundProfile_nonpos {d : ℕ} (k : ℕ) {c : Fin d → ℝ} (hc : ∀ i, c i ≤ 0)
    (I : MultiIndex d k) : compoundProfile k c I ≤ 0 :=
  Finset.sum_nonpos fun a _ => hc (I.1 a)

private lemma card_multiIndex_mem (d k : ℕ) (hk1 : 1 ≤ k) (_hkd : k ≤ d) (i : Fin d) :
    Fintype.card { I : MultiIndex d k // i ∈ Finset.univ.image I.1 } =
      Nat.choose (d - 1) (k - 1) := by
  let S := (Finset.univ.erase i).powersetCard (k - 1)
  have hS : S.card = Nat.choose (d - 1) (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [← hS, ← Fintype.card_coe S]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun I => ⟨(Finset.univ.image I.1.1).erase i, ?_⟩
      invFun := fun t => ⟨(multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem I.2, Finset.card_image_of_injective _ I.1.2.injective,
        Finset.card_fin]
  · rw [Finset.mem_powersetCard]
    have ht := Finset.mem_powersetCard.mp t.2
    have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hnot, ht.2]
    omega
  · have hmem := (multiIndexEquivPowersetCard d k).right_inv ⟨insert i t.1, by
      rw [Finset.mem_powersetCard]
      have ht := Finset.mem_powersetCard.mp t.2
      have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hnot, ht.2]
      omega⟩
    have hset : Finset.univ.image ((multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, _⟩).1 =
        insert i t.1 := congrArg Subtype.val hmem
    rw [hset]
    exact Finset.mem_insert_self i t.1
  · intro I
    refine Subtype.ext ?_
    have hmem : insert i ((Finset.univ.image I.1.1).erase i) = Finset.univ.image I.1.1 :=
      Finset.insert_erase I.2
    have hcard : (insert i ((Finset.univ.image I.1.1).erase i)).card = k := by
      rw [hmem, Finset.card_image_of_injective _ I.1.2.injective, Finset.card_fin]
    have hmem_pow : insert i ((Finset.univ.image I.1.1).erase i) ∈
        (Finset.univ : Finset (Fin d)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    have heq : (multiIndexEquivPowersetCard d k).symm
        ⟨insert i ((Finset.univ.image I.1.1).erase i), hmem_pow⟩ = I.1 := by
      apply (multiIndexEquivPowersetCard d k).injective
      rw [(multiIndexEquivPowersetCard d k).apply_symm_apply]
      exact Subtype.ext hmem
    exact heq
  · intro t
    ext x
    have ht := Finset.mem_powersetCard.mp t.2
    have hnot : i ∉ t.1 := fun hi => (Finset.mem_erase.mp (ht.1 hi)).1 rfl
    have hmem := (multiIndexEquivPowersetCard d k).right_inv ⟨insert i t.1, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hnot, ht.2]
      omega⟩
    have hset : Finset.univ.image ((multiIndexEquivPowersetCard d k).symm ⟨insert i t.1, _⟩).1 =
        insert i t.1 := congrArg Subtype.val hmem
    dsimp only
    rw [hset, Finset.erase_insert hnot]

theorem sum_compoundProfile {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (c : Fin d → ℝ) :
    ∑ I : MultiIndex d k, compoundProfile k c I =
      (Nat.choose (d - 1) (k - 1) : ℝ) * ∑ i : Fin d, c i := by
  have hrow : ∀ I : MultiIndex d k,
      compoundProfile k c I = ∑ i : Fin d, if i ∈ Finset.univ.image I.1 then c i else 0 := by
    intro I
    unfold compoundProfile
    rw [← Finset.sum_image (f := c) (g := I.1) (fun a _ b _ hab => I.2.injective hab)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun I : MultiIndex d k => i ∈ Finset.univ.image I.1)).card =
      Fintype.card { I : MultiIndex d k // i ∈ Finset.univ.image I.1 } := by
    rw [Fintype.card_subtype]
  rw [hcard, card_multiIndex_mem d k hk1 hkd i]

theorem compoundProfile_sum_neg {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (cInf c2 c3 : Fin d → ℝ)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0) :
    (∑ I, compoundProfile k cInf I) + (∑ I, compoundProfile k c2 I) +
      (∑ I, compoundProfile k c3 I) < 0 := by
  rw [sum_compoundProfile hk1 hkd, sum_compoundProfile hk1 hkd, sum_compoundProfile hk1 hkd]
  have hpos : (0 : ℝ) < (Nat.choose (d - 1) (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  nlinarith

/-- Archimedean local bound for `wedgeVec v`. -/
theorem abs_wedgeVec_le {d k : ℕ} (v : Fin k → (Fin d → ℝ)) (B : Fin d → ℝ)
    (C : Fin k → ℝ) (_hB : ∀ i, 0 ≤ B i) (_hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, |v b i| ≤ C b * B i) (I : MultiIndex d k) :
    |wedgeVec v I| ≤ (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
  unfold wedgeVec
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      |Equiv.Perm.sign σ • ∏ a : Fin k, (Matrix.of fun x y => v y (I.1 x)) (σ a) a| ≤
        (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    calc ∏ a : Fin k, |v a (I.1 (σ a))|
        ≤ ∏ a : Fin k, (C a * B (I.1 (σ a))) := by
          refine Finset.prod_le_prod (fun a _ => abs_nonneg _) (fun a _ => hv a (I.1 (σ a)))
      _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 (σ a))) := Finset.prod_mul_distrib
      _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
          congr 1
          exact Fintype.prod_equiv σ _ (fun a => B (I.1 a)) (fun _ => rfl)
  calc ∑ σ : Equiv.Perm (Fin k),
        |Equiv.Perm.sign σ • ∏ a : Fin k, (Matrix.of fun x y => v y (I.1 x)) (σ a) a|
      ≤ ∑ _σ : Equiv.Perm (Fin k), (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]

/-- Archimedean local bound for `A^(k) *ᵥ wedgeVec v` with exponential profile `cInf`. -/
theorem abs_compoundMatrix_mulVec_wedgeVec_exp {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → (Fin d → ℚ)) (cInf : Fin d → ℝ) (q : ℝ) (C : Fin k → ℝ)
    (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, |∑ j : Fin d, (A i j : ℝ) * (v b j : ℝ)| ≤ C b * Real.exp (cInf i * q))
    (I : MultiIndex d k) :
    |((Matrix.mulVec (compoundMatrix k A) (wedgeVec v) I : ℚ) : ℝ)| ≤
      (Nat.factorial k : ℝ) * (∏ b : Fin k, C b) * Real.exp (compoundProfile k cInf I * q) := by
  rw [← compoundMatrix_mulVec_wedgeVec]
  let vR : Fin k → (Fin d → ℝ) := fun b i => ∑ j : Fin d, (A i j : ℝ) * (v b j : ℝ)
  have hcast : ((wedgeVec (fun b => Matrix.mulVec A (v b)) I : ℚ) : ℝ) = wedgeVec vR I := by
    unfold wedgeVec
    rw [Rat.cast_det]
    congr 1
    ext a b
    simp [vR, Matrix.mulVec, dotProduct]
  rw [hcast]
  have hbound := abs_wedgeVec_le vR (fun i => Real.exp (cInf i * q)) C
    (fun i => (Real.exp_pos _).le) hC hv I
  have hexp : (∏ a : Fin k, Real.exp (cInf (I.1 a) * q)) =
      Real.exp (compoundProfile k cInf I * q) := by
    rw [← Real.exp_sum]
    congr 1
    unfold compoundProfile
    rw [Finset.sum_mul]
  rwa [hexp] at hbound

private lemma padicNorm_sum_le {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hna : padicNorm p (f a + ∑ x ∈ s, f x) ≤
        max (padicNorm p (f a)) (padicNorm p (∑ x ∈ s, f x)) :=
      padicNorm.nonarchimedean
    have hnaR : (padicNorm p (f a + ∑ x ∈ s, f x) : ℝ) ≤
        max (padicNorm p (f a) : ℝ) (padicNorm p (∑ x ∈ s, f x) : ℝ) := by
      exact_mod_cast hna
    refine hnaR.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))))

/-- Non-Archimedean (`p`-adic) local bound for `wedgeVec v` (no `k!` factor). -/
theorem padicNorm_wedgeVec_le (p : ℕ) [Fact p.Prime] {d k : ℕ}
    (v : Fin k → (Fin d → ℚ)) (B : Fin d → ℝ) (C : Fin k → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, (padicNorm p (v b i) : ℝ) ≤ C b * B i) (I : MultiIndex d k) :
    (padicNorm p (wedgeVec v I) : ℝ) ≤ (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
  unfold wedgeVec
  rw [Matrix.det_apply]
  refine padicNorm_sum_le p Finset.univ _ _
    (mul_nonneg (Finset.prod_nonneg fun b _ => hC b) (Finset.prod_nonneg fun a _ => hB (I.1 a)))
    fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, padicNorm.mul]
  have hsign : padicNorm p (Equiv.Perm.sign σ : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  have hprod_eq : (padicNorm p (∏ a : Fin k, v a (I.1 (σ a))) : ℝ) =
      ∏ a : Fin k, (padicNorm p (v a (I.1 (σ a))) : ℝ) := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, padicNorm.mul]
      push_cast
      rw [ih]
  simp only [Matrix.of_apply]
  rw [hprod_eq]
  calc ∏ a : Fin k, (padicNorm p (v a (I.1 (σ a))) : ℝ)
      ≤ ∏ a : Fin k, (C a * B (I.1 (σ a))) :=
        Finset.prod_le_prod (fun a _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
          (fun a _ => hv a (I.1 (σ a)))
    _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 (σ a))) := Finset.prod_mul_distrib
    _ = (∏ b : Fin k, C b) * (∏ a : Fin k, B (I.1 a)) := by
        congr 1
        exact Fintype.prod_equiv σ _ (fun a => B (I.1 a)) (fun _ => rfl)

/-- `p`-adic local bound for `wedgeVec v` with exponential profile `cp`. -/
theorem padicNorm_wedgeVec_exp (p : ℕ) [Fact p.Prime] {d k : ℕ}
    (v : Fin k → (Fin d → ℚ)) (cp : Fin d → ℝ) (q : ℝ) (C : Fin k → ℝ)
    (hC : ∀ b, 0 ≤ C b)
    (hv : ∀ b i, (padicNorm p (v b i) : ℝ) ≤ C b * Real.exp (cp i * q))
    (I : MultiIndex d k) :
    (padicNorm p (wedgeVec v I) : ℝ) ≤
      (∏ b : Fin k, C b) * Real.exp (compoundProfile k cp I * q) := by
  have h := padicNorm_wedgeVec_le p v (fun i => Real.exp (cp i * q)) C
    (fun i => (Real.exp_pos _).le) hC hv I
  have hexp : (∏ a : Fin k, Real.exp (cp (I.1 a) * q)) =
      Real.exp (compoundProfile k cp I * q) := by
    rw [← Real.exp_sum]
    congr 1
    unfold compoundProfile
    rw [Finset.sum_mul]
  rwa [hexp] at h

/-- The wedge product of integer vectors has integer coordinates. -/
theorem wedgeVec_int_cast {d k : ℕ} (v : Fin k → (Fin d → ℤ)) (I : MultiIndex d k) :
    wedgeVec (fun b i => (v b i : ℚ)) I = ((wedgeVec v I : ℤ) : ℚ) := by
  unfold wedgeVec
  rw [Int.cast_det]
  congr 1

end LocalBounds

section HyperplaneRecovery

private lemma fin_add_cases {m n : ℕ} (x : Fin (m + n)) :
    (∃ a : Fin m, x = Fin.castAdd n a) ∨ (∃ b : Fin n, x = Fin.natAdd m b) :=
  if h : x.val < m then
    Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  else
    Or.inr ⟨⟨x.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The complementary `(d - k)`-tuple of `I : MultiIndex d k`, enumerating `Finset.univ \ image I`
in strictly increasing order. -/
noncomputable def complIndex (d k : ℕ) (I : MultiIndex d k) : MultiIndex d (d - k) :=
  let s := Finset.univ \ Finset.univ.image I.1
  have hs : s.card = d - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
      Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  ⟨fun b => (s.orderIsoOfFin hs b).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩

lemma complIndex_range (d k : ℕ) (I : MultiIndex d k) :
    Finset.univ.image (complIndex d k I).1 = Finset.univ \ Finset.univ.image I.1 := by
  let s := Finset.univ \ Finset.univ.image I.1
  have hs : s.card = d - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
      Finset.card_image_of_injective _ I.2.injective, Finset.card_fin]
  ext x
  simp only [complIndex, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩
    exact (s.orderIsoOfFin hs b).2
  · intro hx
    refine ⟨(s.orderIsoOfFin hs).symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩)

theorem complIndex_injective (d k : ℕ) : Function.Injective (complIndex d k) := by
  intro I J hIJ
  have himg : Finset.univ.image (complIndex d k I).1 = Finset.univ.image (complIndex d k J).1 := by
    rw [hIJ]
  rw [complIndex_range, complIndex_range] at himg
  have himg' : Finset.univ.image I.1 = Finset.univ.image J.1 := by
    ext x
    have hx := Finset.ext_iff.mp himg x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
    tauto
  have hrange : Set.range I.1 = Set.range J.1 := by
    ext x
    simpa [Finset.mem_image] using Finset.ext_iff.mp himg' x
  exact Subtype.ext (strictMono_range_inj I.2 J.2 |>.mp hrange)

/-- Bijection `MultiIndex d k ≃ MultiIndex d (d - k)` for `k ≤ d`. -/
noncomputable def complEquiv (d k : ℕ) (hk : k ≤ d) :
    MultiIndex d k ≃ MultiIndex d (d - k) :=
  Equiv.ofBijective (complIndex d k) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨complIndex_injective d k, ?_⟩
    rw [card_multiIndex, card_multiIndex, Nat.choose_symm hk]

/-- The permutation of `Fin d` obtained by concatenating `I` and `complIndex d k I`. -/
noncomputable def concatPerm (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) :
    Equiv.Perm (Fin d) :=
  let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  let f : Fin d → Fin d := fun j =>
    Fin.append I.1 (complIndex d k I).1 (Fin.cast hkr.symm j)
  have hf : Function.Injective f := by
    intro j₁ j₂ hj
    have hdisj : Disjoint (Finset.univ.image I.1) (Finset.univ.image (complIndex d k I).1) := by
      rw [complIndex_range]
      exact disjoint_sdiff_self_right
    apply Fin.cast_injective hkr.symm
    rcases fin_add_cases (Fin.cast hkr.symm j₁) with ⟨a₁, ha₁⟩ | ⟨b₁, hb₁⟩ <;>
    rcases fin_add_cases (Fin.cast hkr.symm j₂) with ⟨a₂, ha₂⟩ | ⟨b₂, hb₂⟩
    · simp only [f, ha₁, ha₂, Fin.append_left] at hj
      rw [ha₁, ha₂, I.2.injective hj]
    · simp only [f, ha₁, hb₂, Fin.append_left, Fin.append_right] at hj
      exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem _ (Finset.mem_univ a₁))
        (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₂))
    · simp only [f, hb₁, ha₂, Fin.append_left, Fin.append_right] at hj
      exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem _ (Finset.mem_univ a₂))
        (hj.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b₁))
    · simp only [f, hb₁, hb₂, Fin.append_right] at hj
      rw [hb₁, hb₂, (complIndex d k I).2.injective hj]
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

/-- The sign `ε(I) ∈ {±1}` of the concatenation permutation `concatPerm d k hk I`. -/
noncomputable def complSign (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) : ℤ :=
  (Equiv.Perm.sign (concatPerm d k hk I) : ℤ)

lemma complSign_sq (d k : ℕ) (hk : k ≤ d) (I : MultiIndex d k) :
    complSign d k hk I * complSign d k hk I = 1 := by
  unfold complSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (concatPerm d k hk I)) with h | h <;> simp [h]

/-- Nondegenerate bilinear pairing `Λ^k R^d × Λ^(d-k) R^d → R`. -/
noncomputable def wedgePairing {R : Type*} [CommRing R] {d k : ℕ} (hk : k ≤ d)
    (p : MultiIndex d k → R) (q : MultiIndex d (d - k) → R) : R :=
  ∑ I : MultiIndex d k, (complSign d k hk I : R) * p I * q (complIndex d k I)

private def permAppend {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) : Equiv.Perm (Fin d) :=
  let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  let e : Fin k ⊕ Fin (d - k) ≃ Fin d := finSumFinEquiv.trans (Fin.castOrderIso hkr).toEquiv
  e.permCongr (Equiv.Perm.sumCongr α β)

private lemma permAppend_apply_left {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) (a : Fin k) :
    permAppend hk α β (Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) a)) =
      Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) (α a)) := by
  simp [permAppend, Equiv.permCongr_apply]

private lemma permAppend_apply_right {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) (b : Fin (d - k)) :
    permAppend hk α β (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b)) =
      Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k (β b)) := by
  simp [permAppend, Equiv.permCongr_apply]

private lemma sign_permAppend {d k : ℕ} (hk : k ≤ d)
    (α : Equiv.Perm (Fin k)) (β : Equiv.Perm (Fin (d - k))) :
    Equiv.Perm.sign (permAppend hk α β) = Equiv.Perm.sign α * Equiv.Perm.sign β := by
  unfold permAppend
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private noncomputable def permSplitEquiv (d k : ℕ) (hk : k ≤ d) :
    (MultiIndex d k × Equiv.Perm (Fin k) × Equiv.Perm (Fin (d - k))) ≃ Equiv.Perm (Fin d) where
  toFun t := concatPerm d k hk t.1 * permAppend hk t.2.1 t.2.2
  invFun π :=
    let hkr : k + (d - k) = d := Nat.add_sub_of_le hk
    let f₁ : Fin k → Fin d := fun a => π (Fin.cast hkr (Fin.castAdd (d - k) a))
    let f₂ : Fin (d - k) → Fin d := fun b => π (Fin.cast hkr (Fin.natAdd k b))
    have hf₁ : Function.Injective f₁ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hf₂ : Function.Injective f₂ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    let p₁ := (multiIndexPermEquivInj d k).symm ⟨f₁, hf₁⟩
    let p₂ := (multiIndexPermEquivInj d (d - k)).symm ⟨f₂, hf₂⟩
    (p₁.1, p₁.2, p₂.2)
  left_inv t := by
    rcases t with ⟨I, α, β⟩
    have h₁ : ∀ a : Fin k,
        (concatPerm d k hk I * permAppend hk α β)
          (Fin.cast (Nat.add_sub_of_le hk) (Fin.castAdd (d - k) a)) = I.1 (α a) := by
      intro a
      rw [Equiv.Perm.mul_apply, permAppend_apply_left]
      simp [concatPerm, Equiv.ofBijective_apply]
    have h₂ : ∀ b : Fin (d - k),
        (concatPerm d k hk I * permAppend hk α β)
          (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b)) =
        (complIndex d k I).1 (β b) := by
      intro b
      rw [Equiv.Perm.mul_apply, permAppend_apply_right]
      simp [concatPerm, Equiv.ofBijective_apply]
    let hkr := Nat.add_sub_of_le hk
    let g₁ : Fin k → Fin d := fun a =>
      (concatPerm d k hk I * permAppend hk α β) (Fin.cast hkr (Fin.castAdd (d - k) a))
    let g₂ : Fin (d - k) → Fin d := fun b =>
      (concatPerm d k hk I * permAppend hk α β) (Fin.cast hkr (Fin.natAdd k b))
    have hg₁ : Function.Injective g₁ := (concatPerm d k hk I * permAppend hk α β).injective.comp
      ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hg₂ : Function.Injective g₂ := (concatPerm d k hk I * permAppend hk α β).injective.comp
      ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    have hp₁ : (multiIndexPermEquivInj d k).symm ⟨g₁, hg₁⟩ = (I, α) := by
      apply (multiIndexPermEquivInj d k).injective
      rw [(multiIndexPermEquivInj d k).apply_symm_apply]
      exact Subtype.ext (funext h₁)
    have hp₂ : (multiIndexPermEquivInj d (d - k)).symm ⟨g₂, hg₂⟩ = (complIndex d k I, β) := by
      apply (multiIndexPermEquivInj d (d - k)).injective
      rw [(multiIndexPermEquivInj d (d - k)).apply_symm_apply]
      exact Subtype.ext (funext h₂)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · convert congrArg Prod.fst hp₁
    · convert congrArg Prod.snd hp₁
    · convert congrArg Prod.snd hp₂
  right_inv π := by
    ext j
    have hkr : k + (d - k) = d := Nat.add_sub_of_le hk
    let f₁ : Fin k → Fin d := fun a => π (Fin.cast hkr (Fin.castAdd (d - k) a))
    let f₂ : Fin (d - k) → Fin d := fun b => π (Fin.cast hkr (Fin.natAdd k b))
    have hf₁ : Function.Injective f₁ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.castAdd_injective k (d - k)))
    have hf₂ : Function.Injective f₂ :=
      π.injective.comp ((Fin.cast_injective hkr).comp (Fin.natAdd_injective (d - k) k))
    let p₁ := (multiIndexPermEquivInj d k).symm ⟨f₁, hf₁⟩
    let p₂ := (multiIndexPermEquivInj d (d - k)).symm ⟨f₂, hf₂⟩
    have hp₁ : p₁.1.1 ∘ p₁.2 = f₁ :=
      congrArg Subtype.val ((multiIndexPermEquivInj d k).apply_symm_apply ⟨f₁, hf₁⟩)
    have hp₂ : p₂.1.1 ∘ p₂.2 = f₂ :=
      congrArg Subtype.val ((multiIndexPermEquivInj d (d - k)).apply_symm_apply ⟨f₂, hf₂⟩)
    have hp₂_idx : p₂.1 = complIndex d k p₁.1 := by
      have himg : Finset.univ.image p₂.1.1 = Finset.univ \ Finset.univ.image p₁.1.1 := by
        have h1 : Finset.univ.image p₁.1.1 = Finset.univ.image f₁ := by
          rw [← hp₁]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨a, ha⟩ => ⟨p₁.2.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨p₁.2 a, ha⟩⟩
        have h2 : Finset.univ.image p₂.1.1 = Finset.univ.image f₂ := by
          rw [← hp₂]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨b, hb⟩ => ⟨p₂.2.symm b, by simpa using hb⟩, fun ⟨b, hb⟩ => ⟨p₂.2 b, hb⟩⟩
        rw [h1, h2]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b, rfl⟩
          rintro ⟨a, ha⟩
          have heq := π.injective ha
          have heq' := (Fin.cast_injective hkr) heq
          have hval : (Fin.castAdd (d - k) a).val = (Fin.natAdd k b).val :=
            congrArg Fin.val heq'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · intro hnot
          have hx : ∃ i : Fin d, π i = x := ⟨π.symm x, π.apply_symm_apply x⟩
          rcases hx with ⟨i, rfl⟩
          rcases fin_add_cases (Fin.cast hkr.symm i) with ⟨a, ha⟩ | ⟨b, hb⟩
          · exfalso
            apply hnot
            have hi : Fin.cast hkr (Fin.castAdd (d - k) a) = i := by
              apply (Fin.cast_injective hkr.symm)
              simpa using ha.symm
            exact ⟨a, congrArg π hi⟩
          · have hi : Fin.cast hkr (Fin.natAdd k b) = i := by
              apply (Fin.cast_injective hkr.symm)
              simpa using hb.symm
            exact ⟨b, congrArg π hi⟩
      rw [← complIndex_range] at himg
      have hrange : Set.range p₂.1.1 = Set.range (complIndex d k p₁.1).1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp himg x
      exact Subtype.ext (strictMono_range_inj p₂.1.2 (complIndex d k p₁.1).2 |>.mp hrange)
    rcases fin_add_cases (Fin.cast hkr.symm j) with ⟨a, ha⟩ | ⟨b, hb⟩
    · have hj : j = Fin.cast hkr (Fin.castAdd (d - k) a) := by
        apply (Fin.cast_injective hkr.symm)
        simpa using ha
      rw [hj, Equiv.Perm.mul_apply, permAppend_apply_left]
      simp only [concatPerm, Equiv.ofBijective_apply]
      have hcast : ∀ x : Fin (k + (d - k)),
          Fin.cast hkr.symm (Fin.cast hkr x) = x := fun _ => Fin.ext rfl
      rw [hcast, Fin.append_left]
      exact congrArg Fin.val (congrFun hp₁ a)
    · have hj : j = Fin.cast hkr (Fin.natAdd k b) := by
        apply (Fin.cast_injective hkr.symm)
        simpa using hb
      rw [hj, Equiv.Perm.mul_apply, permAppend_apply_right]
      simp only [concatPerm, Equiv.ofBijective_apply]
      have hcast : ∀ x : Fin (k + (d - k)),
          Fin.cast hkr.symm (Fin.cast hkr x) = x := fun _ => Fin.ext rfl
      rw [hcast, Fin.append_right, ← hp₂_idx]
      exact congrArg Fin.val (congrFun hp₂ b)

/-- **Generalized Laplace expansion**: `⟨u_1 ∧ ... ∧ u_k, w_1 ∧ ... ∧ w_{d-k}⟩ = det [u | w]`. -/
theorem wedgePairing_wedgeVec {R : Type*} [CommRing R] {d k : ℕ} (hk : k ≤ d)
    (u : Fin k → (Fin d → R)) (w : Fin (d - k) → (Fin d → R)) :
    wedgePairing hk (wedgeVec u) (wedgeVec w) =
      (Matrix.of fun i j => Fin.append u w (Fin.cast (Nat.add_sub_of_le hk).symm j) i).det := by
  have hkr : k + (d - k) = d := Nat.add_sub_of_le hk
  rw [Matrix.det_apply]
  rw [← Equiv.sum_comp (permSplitEquiv d k hk) (fun π : Equiv.Perm (Fin d) =>
    Equiv.Perm.sign π • ∏ j : Fin d,
      (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i) (π j) j)]
  simp_rw [Fintype.sum_prod_type]
  unfold wedgePairing
  refine Finset.sum_congr rfl fun I _ => ?_
  have hprod_split : ∀ α : Equiv.Perm (Fin k), ∀ β : Equiv.Perm (Fin (d - k)),
      ∏ j : Fin d, (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i)
        ((permSplitEquiv d k hk (I, α, β)) j) j =
      (∏ a : Fin k, u a (I.1 (α a))) * (∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
    intro α β
    rw [← Equiv.prod_comp (finSumFinEquiv.trans (Fin.castOrderIso hkr).toEquiv)]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [Equiv.trans_apply, finSumFinEquiv_apply_left, RelIso.coe_fn_toEquiv,
        permSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
      rw [Fin.castOrderIso_apply, Equiv.Perm.mul_apply, permAppend_apply_left]
      have hcast : Fin.cast hkr.symm (Fin.cast hkr (Fin.castAdd (d - k) (α a))) =
          Fin.castAdd (d - k) (α a) := Fin.ext rfl
      have hcast0 : Fin.cast hkr.symm (Fin.cast hkr (Fin.castAdd (d - k) a)) =
          Fin.castAdd (d - k) a := Fin.ext rfl
      have hconcat : concatPerm d k hk I (Fin.cast hkr (Fin.castAdd (d - k) (α a))) =
          I.1 (α a) := by
        simp only [concatPerm, Equiv.ofBijective_apply, hcast, Fin.append_left]
      rw [hconcat, hcast0, Fin.append_left]
    · refine Finset.prod_congr rfl fun b _ => ?_
      dsimp only [Equiv.trans_apply, finSumFinEquiv_apply_right, RelIso.coe_fn_toEquiv,
        permSplitEquiv, Equiv.coe_fn_mk, Matrix.of_apply]
      rw [Fin.castOrderIso_apply, Equiv.Perm.mul_apply, permAppend_apply_right]
      have hcast : Fin.cast hkr.symm (Fin.cast hkr (Fin.natAdd k (β b))) =
          Fin.natAdd k (β b) := Fin.ext rfl
      have hcast0 : Fin.cast hkr.symm (Fin.cast hkr (Fin.natAdd k b)) =
          Fin.natAdd k b := Fin.ext rfl
      have hconcat : concatPerm d k hk I (Fin.cast hkr (Fin.natAdd k (β b))) =
          (complIndex d k I).1 (β b) := by
        simp only [concatPerm, Equiv.ofBijective_apply, hcast, Fin.append_right]
      rw [hconcat, hcast0, Fin.append_right]
  have hsign_split : ∀ α : Equiv.Perm (Fin k), ∀ β : Equiv.Perm (Fin (d - k)),
      (Equiv.Perm.sign (permSplitEquiv d k hk (I, α, β)) •
        ∏ j : Fin d, (Matrix.of fun i c => Fin.append u w (Fin.cast hkr.symm c) i)
          ((permSplitEquiv d k hk (I, α, β)) j) j) =
      ((complSign d k hk I : R) * ((Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)))) *
        ((Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
    intro α β
    rw [Units.smul_def, zsmul_eq_mul, hprod_split]
    have hsign : (Equiv.Perm.sign (permSplitEquiv d k hk (I, α, β)) : R) =
        (complSign d k hk I : R) * (Equiv.Perm.sign α : R) * (Equiv.Perm.sign β : R) := by
      simp only [permSplitEquiv, Equiv.coe_fn_mk, map_mul, sign_permAppend, complSign]
      push_cast
      ring
    rw [hsign]
    ring
  calc (complSign d k hk I : R) * wedgeVec u I * wedgeVec w (complIndex d k I)
      = (complSign d k hk I : R) *
          (∑ α : Equiv.Perm (Fin k), (Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a))) *
          (∑ β : Equiv.Perm (Fin (d - k)),
            (Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
        unfold wedgeVec
        rw [Matrix.det_apply, Matrix.det_apply]
        have hsumα : (∑ α : Equiv.Perm (Fin k), Equiv.Perm.sign α •
              ∏ a : Fin k, (Matrix.of fun a b => u b (I.1 a)) (α a) a) =
            ∑ α : Equiv.Perm (Fin k),
              (Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          rfl
        have hsumβ : (∑ β : Equiv.Perm (Fin (d - k)), Equiv.Perm.sign β •
              ∏ b : Fin (d - k), (Matrix.of fun a b => w b ((complIndex d k I).1 a)) (β b) b) =
            ∑ β : Equiv.Perm (Fin (d - k)),
              (Equiv.Perm.sign β : R) * ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b)) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          rfl
        rw [hsumα, hsumβ]
    _ = ∑ α : Equiv.Perm (Fin k), ∑ β : Equiv.Perm (Fin (d - k)),
          ((complSign d k hk I : R) * ((Equiv.Perm.sign α : R) * ∏ a : Fin k, u a (I.1 (α a)))) *
          ((Equiv.Perm.sign β : R) *
            ∏ b : Fin (d - k), w b ((complIndex d k I).1 (β b))) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        exact (hsign_split α β).symm

/-- The distinguished complementary index `{k, ..., d-1}` in `MultiIndex d (d - k)`. -/
def compPrefixIndex (d k : ℕ) (hk : k ≤ d) : MultiIndex d (d - k) :=
  ⟨fun b => Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k b),
    fun _ _ hab => Nat.add_lt_add_left hab k⟩

/-- Left exterior multiplication `x ↦ x ∧ p` as a `ℚ`-linear map `ℚ^d →ₗ[ℚ] Λ^(k+1) ℚ^d`. -/
def wedgeLeftMap {d k : ℕ} (p : MultiIndex d k → ℚ) :
    (Fin d → ℚ) →ₗ[ℚ] (MultiIndex d (k + 1) → ℚ) where
  toFun x K := ∑ a : Fin (k + 1), (-1 : ℚ) ^ (a : ℕ) * x (K.1 a) *
    p ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩
  map_add' x y := by
    ext K
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  map_smul' c x := by
    ext K
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

/-- The subspace `{ x ∈ ℚ^d : x ∧ p = 0 }`. -/
def recoveredSubspaceFromPlucker {d k : ℕ} (p : MultiIndex d k → ℚ) :
    Submodule ℚ (Fin d → ℚ) :=
  LinearMap.ker (wedgeLeftMap p)

theorem recoveredSubspaceFromPlucker_ne_top {d k : ℕ} (hk : k < d)
    (p : MultiIndex d k → ℚ) (hp : p ≠ 0) :
    recoveredSubspaceFromPlucker p ≠ ⊤ := by
  have hex : ∃ I : MultiIndex d k, p I ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (funext hall)
  rcases hex with ⟨I, hI⟩
  have hcard : (Finset.univ.image I.1).card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_fin, Finset.card_fin]
    exact hk
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let s : Finset (Fin d) := insert i₀ (Finset.univ.image I.1)
  have hs : s.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hi₀, Finset.card_image_of_injective _ I.2.injective,
      Finset.card_fin]
  let K : MultiIndex d (k + 1) :=
    ⟨fun a => (s.orderIsoOfFin hs a).1, fun _ _ hab => (s.orderIsoOfFin hs).strictMono hab⟩
  have hi₀_mem : i₀ ∈ s := Finset.mem_insert_self i₀ _
  let a₀ : Fin (k + 1) := (s.orderIsoOfFin hs).symm ⟨i₀, hi₀_mem⟩
  have ha₀ : K.1 a₀ = i₀ :=
    congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨i₀, hi₀_mem⟩)
  have hsucc : (⟨K.1 ∘ a₀.succAbove, K.2.comp a₀.strictMono_succAbove⟩ : MultiIndex d k) = I := by
    refine Subtype.ext (strictMono_range_inj (K.2.comp a₀.strictMono_succAbove) I.2 |>.mp ?_)
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨b, rfl⟩
      have hmem : K.1 (a₀.succAbove b) ∈ s := (s.orderIsoOfFin hs (a₀.succAbove b)).2
      have hne : K.1 (a₀.succAbove b) ≠ i₀ := by
        rw [← ha₀]
        exact K.2.injective.ne (a₀.succAbove_ne b)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact absurd h1 hne
      · simpa [Finset.mem_image] using h2
    · rintro ⟨b, rfl⟩
      have hmem : I.1 b ∈ s :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      let c := (s.orderIsoOfFin hs).symm ⟨I.1 b, hmem⟩
      have hc : K.1 c = I.1 b :=
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨I.1 b, hmem⟩)
      have hne : c ≠ a₀ := by
        intro hca
        apply hi₀
        have : I.1 b = i₀ := by rw [← hc, hca, ha₀]
        exact this ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, by rw [hj, hc]⟩
  intro htop
  have hmem : (Pi.single i₀ (1 : ℚ) : Fin d → ℚ) ∈ recoveredSubspaceFromPlucker p := by
    rw [htop]
    trivial
  rw [recoveredSubspaceFromPlucker, LinearMap.mem_ker] at hmem
  have hval := congrFun hmem K
  simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hval
  have hzero : ∀ a : Fin (k + 1), a ≠ a₀ →
      (-1 : ℚ) ^ (a : ℕ) * (Pi.single i₀ (1 : ℚ) : Fin d → ℚ) (K.1 a) *
        p ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ = 0 := by
    intro a ha
    have hne : K.1 a ≠ i₀ := by
      rw [← ha₀]
      exact K.2.injective.ne ha
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_mul]
  rw [Finset.sum_eq_single a₀ (fun a _ ha => hzero a ha)
    (fun h => absurd (Finset.mem_univ _) h)] at hval
  simp only [ha₀, Pi.single_eq_same, mul_one, hsucc] at hval
  have hpow : (-1 : ℚ) ^ (a₀ : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hpow hI hval

theorem prefix_le_recoveredSubspaceFromPlucker {d k : ℕ} (u : Fin k → (Fin d → ℚ)) (b : Fin k) :
    u b ∈ recoveredSubspaceFromPlucker (wedgeVec u) := by
  rw [recoveredSubspaceFromPlucker, LinearMap.mem_ker]
  ext K
  simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    Matrix.of fun i j => Fin.cases (u b) u j (K.1 i)
  have hdet_exp : M.det = ∑ a : Fin (k + 1), (-1 : ℚ) ^ (a : ℕ) * u b (K.1 a) *
      wedgeVec u ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : M a 0 = u b (K.1 a) := by simp [M]
    have hsub : (M.submatrix a.succAbove Fin.succ).det =
        wedgeVec u ⟨K.1 ∘ a.succAbove, K.2.comp a.strictMono_succAbove⟩ := by
      unfold wedgeVec
      congr 1
    rw [h0, hsub]
  have hdet_zero : M.det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero b).symm fun i => by simp [M]
  rw [← hdet_exp, hdet_zero]

/-- The Plücker vector `p(w) ∈ Λ^k ℚ^d` dual to a normal vector `w ∈ Λ^(d-k) ℚ^d`. -/
noncomputable def pluckerOfNormal {d k : ℕ} (hk : k ≤ d) (w : MultiIndex d (d - k) → ℚ) :
    MultiIndex d k → ℚ :=
  fun I => (complSign d k hk I : ℚ) * w (complIndex d k I)

lemma wedgePairing_pluckerOfNormal {d k : ℕ} (hk : k ≤ d)
    (w q : MultiIndex d (d - k) → ℚ) :
    wedgePairing hk (pluckerOfNormal hk w) q = ∑ J : MultiIndex d (d - k), w J * q J := by
  unfold wedgePairing pluckerOfNormal
  rw [← Equiv.sum_comp (complEquiv d k hk).symm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ : (complEquiv d k hk).symm J ∈ Finset.univ := Finset.mem_univ _
  have hcomp : complIndex d k ((complEquiv d k hk).symm J) = J :=
    (complEquiv d k hk).apply_symm_apply J
  simp only [complEquiv] at hcomp ⊢
  rw [hcomp]
  have hsq : (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
      (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) = 1 := by
    exact_mod_cast complSign_sq d k hk _
  calc (complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
        ((complSign d k hk ((complEquiv d k hk).symm J) : ℚ) * w J) * q J
      = ((complSign d k hk ((complEquiv d k hk).symm J) : ℚ) *
          (complSign d k hk ((complEquiv d k hk).symm J) : ℚ)) * (w J * q J) := by ring
    _ = w J * q J := by rw [hsq, one_mul]

/-- The height-free recovery map from a nonzero normal vector `w ∈ (Λ^(d-k) ℚ^d)^*`
to a proper subspace of `ℚ^d`. -/
noncomputable def recoveredSubspaceFromNormal {d k : ℕ} (hk : k ≤ d)
    (w : MultiIndex d (d - k) → ℚ) : Submodule ℚ (Fin d → ℚ) :=
  recoveredSubspaceFromPlucker (pluckerOfNormal hk w)

theorem recoveredSubspaceFromNormal_ne_top {d k : ℕ} (hk : k < d)
    (w : MultiIndex d (d - k) → ℚ) (hw : w ≠ 0) :
    recoveredSubspaceFromNormal hk.le w ≠ ⊤ := by
  refine recoveredSubspaceFromPlucker_ne_top hk _ ?_
  intro h0
  apply hw
  ext J
  have hI := congrFun h0 ((complEquiv d k hk.le).symm J)
  simp only [pluckerOfNormal, Pi.zero_apply] at hI
  have hcomp : complIndex d k ((complEquiv d k hk.le).symm J) = J :=
    (complEquiv d k hk.le).apply_symm_apply J
  rw [hcomp] at hI
  have hsign : (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) ≠ 0 := by
    intro hs
    have hsq := complSign_sq d k hk.le ((complEquiv d k hk.le).symm J)
    have hsqQ : (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) *
        (complSign d k hk.le ((complEquiv d k hk.le).symm J) : ℚ) = 1 := by exact_mod_cast hsq
    rw [hs, zero_mul] at hsqQ
    norm_num at hsqQ
  exact (mul_eq_zero.mp hI).resolve_left hsign

/-- **Height-free recovery theorem (normal-vector form)**:
if `h_0, ..., h_{d-1}` is a basis of `ℚ^d` and the `C(d,k) - 1` complementary `(d-k)`-wedges
`h_{j_1} ∧ ... ∧ h_{j_{d-k}}` (`J ≠ {k, ..., d-1}`) lie in `ker w` (`w ≠ 0`), then
`span(h_0, ..., h_{k-1}) ≤ recoveredSubspaceFromNormal hk.le w`. -/
theorem prefix_le_recoveredSubspaceFromNormal {d k : ℕ} (hk : k < d)
    (w : MultiIndex d (d - k) → ℚ) (hw : w ≠ 0)
    (h : Fin d → (Fin d → ℚ)) (hdet : (Matrix.of fun i j => h j i).det ≠ 0)
    (hker : ∀ J : MultiIndex d (d - k), J ≠ compPrefixIndex d k hk.le →
      ∑ I : MultiIndex d (d - k), w I * wedgeVec (fun b => h (J.1 b)) I = 0) :
    Submodule.span ℚ (Set.range fun a : Fin k =>
      h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))) ≤
    recoveredSubspaceFromNormal hk.le w := by
  let h_pref : Fin k → (Fin d → ℚ) :=
    fun a => h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))
  let H : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => h j i
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
  have hcomp_unit : IsUnit (compoundMatrix (d - k) H).det :=
    compoundMatrix_isUnit_det (d - k) H hH_unit
  let hinv : Invertible (compoundMatrix (d - k) H) :=
    Matrix.invertibleOfIsUnitDet (compoundMatrix (d - k) H) hcomp_unit
  let Hcomp_inv : Matrix (MultiIndex d (d - k)) (MultiIndex d (d - k)) ℚ := hinv.invOf
  have hHcomp_inv : compoundMatrix (d - k) H * Hcomp_inv = 1 :=
    @mul_invOf_self _ _ _ (compoundMatrix (d - k) H) hinv
  let e : MultiIndex d (d - k) → (MultiIndex d (d - k) → ℚ) :=
    fun J => wedgeVec (fun b => h (J.1 b))
  have he_mulVec : ∀ J : MultiIndex d (d - k),
      e J = Matrix.mulVec (compoundMatrix (d - k) H) (Pi.single J 1) := by
    intro J
    have hstd : wedgeVec (fun b (i : Fin d) => if i = J.1 b then (1 : ℚ) else 0) =
        Pi.single J (1 : ℚ) := by
      ext K
      by_cases hKJ : K = J
      · subst hKJ
        simp only [wedgeVec, Pi.single_eq_same]
        have h1 : (Matrix.of fun a b => if K.1 a = K.1 b then (1 : ℚ) else 0) = 1 := by
          ext a b
          simp [Matrix.one_apply, K.2.injective.eq_iff]
        rw [h1, Matrix.det_one]
      · simp only [wedgeVec, Pi.single_eq_of_ne hKJ]
        have hne : ∃ a : Fin (d - k), K.1 a ∉ Set.range J.1 := by
          by_contra hall
          push Not at hall
          have hcard_eq : (Finset.univ.image K.1).card = (Finset.univ.image J.1).card := by
            rw [Finset.card_image_of_injective _ K.2.injective,
              Finset.card_image_of_injective _ J.2.injective]
          have hfin_sub : Finset.univ.image K.1 ⊆ Finset.univ.image J.1 := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases hall a with ⟨b, hb⟩
            exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
          have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
          have hrange : Set.range K.1 = Set.range J.1 := by
            ext x
            simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
          exact hKJ (Subtype.ext (strictMono_range_inj K.2 J.2 |>.mp hrange))
        rcases hne with ⟨a, ha⟩
        refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
        simp only [Matrix.of_apply]
        rw [if_neg]
        intro heq
        exact ha ⟨b, heq.symm⟩
    have hcol : ∀ b : Fin (d - k),
        h (J.1 b) = Matrix.mulVec H (fun i => if i = J.1 b then (1 : ℚ) else 0) := by
      intro b
      ext i
      simp [H, Matrix.mulVec, dotProduct]
    calc e J = wedgeVec (fun b => Matrix.mulVec H (fun i => if i = J.1 b then 1 else 0)) := by
          unfold e; congr 1; funext b; exact hcol b
      _ = Matrix.mulVec (compoundMatrix (d - k) H)
            (wedgeVec (fun b i => if i = J.1 b then 1 else 0)) :=
          compoundMatrix_mulVec_wedgeVec H (fun b i => if i = J.1 b then (1 : ℚ) else 0)
      _ = Matrix.mulVec (compoundMatrix (d - k) H) (Pi.single J 1) := by rw [hstd]
  let J₀ := compPrefixIndex d k hk.le
  have hpair_ne : ∀ J : MultiIndex d (d - k), J ≠ J₀ →
      wedgePairing hk.le (wedgeVec h_pref) (e J) = 0 := by
    intro J hJ
    rw [wedgePairing_wedgeVec]
    have hhit : ∃ b : Fin (d - k), ∃ a : Fin k,
        J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image J.1 ⊆ Finset.univ.image J₀.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        rcases fin_add_cases (Fin.cast (Nat.add_sub_of_le hk.le).symm (J.1 b)) with
          ⟨a, ha⟩ | ⟨c, hc⟩
        · exfalso
          apply hall b a
          have : J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) := by
            rw [← ha]; simp
          exact this
        · refine Finset.mem_image.mpr ⟨c, Finset.mem_univ c, ?_⟩
          have : J.1 b = Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k c) := by
            rw [← hc]; simp
          exact this.symm
      have hcard_eq : (Finset.univ.image J.1).card = (Finset.univ.image J₀.1).card := by
        rw [Finset.card_image_of_injective _ J.2.injective,
          Finset.card_image_of_injective _ J₀.2.injective]
      have hfin_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hrange : Set.range J.1 = Set.range J₀.1 := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      exact hJ (Subtype.ext (strictMono_range_inj J.2 J₀.2 |>.mp hrange))
    rcases hhit with ⟨b, a, hab⟩
    let j₁ : Fin d := Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a)
    let j₂ : Fin d := Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k b)
    have hj_ne : j₁ ≠ j₂ := by
      intro heq
      have hval : (Fin.castAdd (d - k) a).val = (Fin.natAdd k b).val :=
        congrArg Fin.val ((Fin.cast_injective (Nat.add_sub_of_le hk.le)) heq)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    refine Matrix.det_zero_of_column_eq hj_ne fun i => ?_
    simp [j₁, j₂, h_pref, hab]
  have hpair_eq : wedgePairing hk.le (wedgeVec h_pref) (e J₀) = H.det := by
    rw [wedgePairing_wedgeVec]
    congr 1
    ext i j
    simp only [Matrix.of_apply, H, h_pref, J₀, compPrefixIndex]
    rcases fin_add_cases (Fin.cast (Nat.add_sub_of_le hk.le).symm j) with ⟨a, ha⟩ | ⟨b, hb⟩
    · rw [ha, Fin.append_left]
      have hj : Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a) = j := by
        rw [← ha]; simp
      rw [hj]
    · rw [hb, Fin.append_right]
      have hj : Fin.cast (Nat.add_sub_of_le hk.le) (Fin.natAdd k b) = j := by
        rw [← hb]; simp
      rw [hj]
  have hspan_top : ∀ q : MultiIndex d (d - k) → ℚ,
      ∃ c : MultiIndex d (d - k) → ℚ, q = ∑ J : MultiIndex d (d - k), c J • e J := by
    intro q
    let y := Matrix.mulVec Hcomp_inv q
    refine ⟨y, ?_⟩
    have hy : q = Matrix.mulVec (compoundMatrix (d - k) H) y := by
      simp [y, Matrix.mulVec_mulVec, hHcomp_inv]
    rw [hy]
    have hy_sum : y = ∑ J : MultiIndex d (d - k), y J • Pi.single J (1 : ℚ) := by
      ext K
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy_sum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Matrix.mulVec_smul, ← he_mulVec J]
  have hprop_all : ∀ q : MultiIndex d (d - k) → ℚ,
      H.det * wedgePairing hk.le (pluckerOfNormal hk.le w) q =
        (∑ I, w I * e J₀ I) * wedgePairing hk.le (wedgeVec h_pref) q := by
    intro q
    obtain ⟨c, rfl⟩ := hspan_top q
    have hL : wedgePairing hk.le (pluckerOfNormal hk.le w) (∑ J, c J • e J) =
        c J₀ * ∑ I, w I * e J₀ I := by
      rw [wedgePairing_pluckerOfNormal]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hzero : ∀ J : MultiIndex d (d - k), J ≠ J₀ →
          ∑ I : MultiIndex d (d - k), w I * (c J * e J I) = 0 := by
        intro J hJ
        calc ∑ I, w I * (c J * e J I)
            = c J * ∑ I, w I * e J I := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by ring
          _ = c J * 0 := by rw [hker J hJ]
          _ = 0 := mul_zero _
      rw [Finset.sum_eq_single J₀ (fun J _ hJ => hzero J hJ)
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hR : wedgePairing hk.le (wedgeVec h_pref) (∑ J, c J • e J) = c J₀ * H.det := by
      have hbil : ∀ J, wedgePairing hk.le (wedgeVec h_pref) (c J • e J) =
          c J * wedgePairing hk.le (wedgeVec h_pref) (e J) := by
        intro J
        unfold wedgePairing
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      have hlin : wedgePairing hk.le (wedgeVec h_pref) (∑ J, c J • e J) =
          ∑ J, c J * wedgePairing hk.le (wedgeVec h_pref) (e J) := by
        unfold wedgePairing
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring
      rw [hlin, Finset.sum_eq_single J₀
        (fun J _ hJ => by rw [hpair_ne J hJ, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hpair_eq]
    rw [hL, hR]
    ring
  have hcw_ne : ∑ I, w I * e J₀ I ≠ 0 := by
    intro h0
    have hzero : ∀ q, H.det * wedgePairing hk.le (pluckerOfNormal hk.le w) q = 0 := by
      intro q
      rw [hprop_all q, h0, zero_mul]
    apply hw
    ext J
    have hq := hzero (Pi.single J 1)
    rw [wedgePairing_pluckerOfNormal] at hq
    have hsum : ∑ I, w I * (Pi.single J (1 : ℚ) : MultiIndex d (d - k) → ℚ) I = w J := by
      rw [Finset.sum_eq_single J (fun I _ hI => by rw [Pi.single_eq_of_ne hI, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum] at hq
    exact (mul_eq_zero.mp hq).resolve_left hdet
  let α : ℚ := (∑ I, w I * e J₀ I) / H.det
  have hα_ne : α ≠ 0 := div_ne_zero hcw_ne hdet
  have hp_eq : pluckerOfNormal hk.le w = α • wedgeVec h_pref := by
    ext I
    let q : MultiIndex d (d - k) → ℚ := Pi.single (complIndex d k I) (1 : ℚ)
    have hq := hprop_all q
    have hL : wedgePairing hk.le (pluckerOfNormal hk.le w) q =
        (complSign d k hk.le I : ℚ) * pluckerOfNormal hk.le w I := by
      unfold wedgePairing
      rw [Finset.sum_eq_single I]
      · simp [q]
      · intro I' _ hI'
        have hne : complIndex d k I' ≠ complIndex d k I :=
          fun h => hI' (complIndex_injective d k h)
        simp [q, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : wedgePairing hk.le (wedgeVec h_pref) q =
        (complSign d k hk.le I : ℚ) * wedgeVec h_pref I := by
      unfold wedgePairing
      rw [Finset.sum_eq_single I]
      · simp [q]
      · intro I' _ hI'
        have hne : complIndex d k I' ≠ complIndex d k I :=
          fun h => hI' (complIndex_injective d k h)
        simp [q, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hq
    have hsign : (complSign d k hk.le I : ℚ) ≠ 0 := by
      intro hs
      have hsq : (complSign d k hk.le I : ℚ) * (complSign d k hk.le I : ℚ) = 1 := by
        exact_mod_cast complSign_sq d k hk.le I
      rw [hs, zero_mul] at hsq
      norm_num at hsq
    have hq2 : H.det * pluckerOfNormal hk.le w I = (∑ I', w I' * e J₀ I') * wedgeVec h_pref I := by
      apply mul_left_cancel₀ hsign
      linarith
    simp only [Pi.smul_apply, smul_eq_mul, α]
    rw [div_mul_eq_mul_div, eq_div_iff hdet]
    linarith
  have hsub_eq : recoveredSubspaceFromNormal hk.le w =
      recoveredSubspaceFromPlucker (wedgeVec h_pref) := by
    unfold recoveredSubspaceFromNormal recoveredSubspaceFromPlucker
    rw [hp_eq]
    ext x
    simp only [LinearMap.mem_ker]
    have hsmul : wedgeLeftMap (α • wedgeVec h_pref) x = α • wedgeLeftMap (wedgeVec h_pref) x := by
      ext K
      simp only [wedgeLeftMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsmul, smul_eq_zero_iff_right hα_ne]
  rw [hsub_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact prefix_le_recoveredSubspaceFromPlucker h_pref a

/-- **Height-free recovery map from a hyperplane**:
for any proper subspace `H ⊂neq Λ^(d-k) ℚ^d`, there exists a proper subspace `W ⊂neq ℚ^d`
depending solely on `H` such that for any basis `h_0, ..., h_{d-1}` of `ℚ^d` whose
`C(d,k) - 1` complementary `(d-k)`-wedges lie in `H`, `span(h_0, ..., h_{k-1}) ≤ W`. -/
theorem hyperplane_recovery {d k : ℕ} (hk : k < d)
    (H : Submodule ℚ (MultiIndex d (d - k) → ℚ)) (hH : H ≠ ⊤) :
    ∃ W : Submodule ℚ (Fin d → ℚ), W ≠ ⊤ ∧
      ∀ (h : Fin d → (Fin d → ℚ)), (Matrix.of fun i j => h j i).det ≠ 0 →
        (∀ J : MultiIndex d (d - k), J ≠ compPrefixIndex d k hk.le →
          wedgeVec (fun b => h (J.1 b)) ∈ H) →
        Submodule.span ℚ (Set.range fun a : Fin k =>
          h (Fin.cast (Nat.add_sub_of_le hk.le) (Fin.castAdd (d - k) a))) ≤ W := by
  have hne_mem : ∃ v : MultiIndex d (d - k) → ℚ, v ∉ H := by
    by_contra hall
    push Not at hall
    exact hH (Submodule.eq_top_iff'.mpr hall)
  rcases hne_mem with ⟨v₀, hv₀⟩
  have : Nontrivial ((MultiIndex d (d - k) → ℚ) ⧸ H) :=
    Submodule.Quotient.nontrivial_iff.mpr hH
  let B := Module.Basis.ofVectorSpace ℚ ((MultiIndex d (d - k) → ℚ) ⧸ H)
  have hB_ne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ((MultiIndex d (d - k) → ℚ) ⧸ H)) :=
    by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have hsub : Subsingleton ((MultiIndex d (d - k) → ℚ) ⧸ H) := by
      refine ⟨fun x y => ?_⟩
      apply B.repr.injective
      ext i
      exact (IsEmpty.false i).elim
    exact false_of_nontrivial_of_subsingleton ((MultiIndex d (d - k) → ℚ) ⧸ H)
  obtain ⟨i₀⟩ := hB_ne
  let ψ : ((MultiIndex d (d - k) → ℚ) ⧸ H) →ₗ[ℚ] ℚ := B.coord i₀
  let φ : (MultiIndex d (d - k) → ℚ) →ₗ[ℚ] ℚ := ψ.comp H.mkQ
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 : ψ (B i₀) = 0 := by
      obtain ⟨x, hx⟩ := H.mkQ_surjective (B i₀)
      have := congrFun (congrArg DFunLike.coe h0) x
      simpa [φ, hx] using this
    have h2 : ψ (B i₀) = 1 := by
      simp [ψ, B.coord_apply, B.repr_self]
    rw [h1] at h2
    norm_num at h2
  have hφ_ker : H ≤ LinearMap.ker φ := by
    intro x hx
    rw [LinearMap.mem_ker]
    change ψ (H.mkQ x) = 0
    have h0 : H.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hx
    rw [h0, map_zero]
  let w : MultiIndex d (d - k) → ℚ := fun I => φ (Pi.single I 1)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hφ_ne
    apply LinearMap.ext
    intro x
    have hx : x = ∑ I : MultiIndex d (d - k), x I • Pi.single I (1 : ℚ) := by
      ext J; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [map_smul]
    have hI := congrFun h0 I
    simp only [w, Pi.zero_apply] at hI
    rw [hI, smul_zero]
  refine ⟨recoveredSubspaceFromNormal hk.le w, recoveredSubspaceFromNormal_ne_top hk w hw_ne, ?_⟩
  intro h hdet hmem
  refine prefix_le_recoveredSubspaceFromNormal hk w hw_ne h hdet fun J hJ => ?_
  have hkerJ : φ (wedgeVec (fun b => h (J.1 b))) = 0 := hφ_ker (hmem J hJ)
  have hvec : wedgeVec (fun b => h (J.1 b)) =
      ∑ I : MultiIndex d (d - k), wedgeVec (fun b => h (J.1 b)) I • Pi.single I (1 : ℚ) := by
    ext K; simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum] at hkerJ
  simpa [w, mul_comm] using hkerJ

end HyperplaneRecovery

end Erdos1062
end PortedCompound

section PortedSubspaceProof


/-
# Proof of the Three-Place Rational Subspace Theorem

This module proves `Erdos1062.ThreePlaceSubspaceHypothesis` (Theorem 7.1) by combining:
- `Erdos1062Lattice` (`step3_succMin_gap`, LLL reduction, and Davenport rounding),
- `Erdos1062Davenport` (Davenport's lemma in `ℝ^N` and lattice successive-minima bounds),
- `Erdos1062Compound` (exterior compound reduction and `hyperplane_recovery`), and
- `Erdos1062HyperplaneFiniteness` (`hyperplane_finiteness`).
-/



namespace Erdos1062

open scoped BigOperators Matrix
open Erdos1062Davenport

section Helpers

private lemma lambdaMem_of_padicNorm_le {d : ℕ} (c2 c3 : Fin d → ℝ) (q : ℝ)
    (x : Fin d → ℤ)
    (hx2 : ∀ i, (padicNorm 2 (x i) : ℝ) ≤ Real.exp (c2 i * q))
    (hx3 : ∀ i, (padicNorm 3 (x i) : ℝ) ≤ Real.exp (c3 i * q)) :
    LambdaMem c2 c3 q x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro i
  by_cases hxi : x i = 0
  · simp [hxi]
  · have h_padic_dvd : ∀ (p : ℕ) [Fact p.Prime] (cp : ℝ),
        (padicNorm p (x i) : ℝ) ≤ Real.exp (cp * q) →
        (p : ℤ) ^ Nat.ceil (-cp * q / Real.log p) ∣ x i := by
      intro p _ cp hxp
      have hx_q : (x i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxi
      have hx_nat : (x i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hxi
      have hp_gt1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hlogp : 0 < Real.log p := Real.log_pos hp_gt1
      have hval_eq : padicValRat p (x i : ℚ) = (padicValNat p (x i).natAbs : ℤ) := by
        rw [padicValRat.of_int]
        rfl
      have hnorm_eq : (padicNorm p (x i) : ℝ) = (p : ℝ) ^ (-(padicValNat p (x i).natAbs : ℤ)) := by
        rw [padicNorm.eq_zpow_of_nonzero hx_q, hval_eq]
        push_cast
        rfl
      rw [hnorm_eq] at hxp
      have hexp_p : Real.exp (-(padicValNat p (x i).natAbs : ℝ) * Real.log p) =
          (p : ℝ) ^ (-(padicValNat p (x i).natAbs : ℤ)) := by
        rw [← Real.rpow_intCast (p : ℝ) (-(padicValNat p (x i).natAbs : ℤ)),
          Real.rpow_def_of_pos (by positivity)]
        simp only [Int.cast_neg, Int.cast_natCast]
        ring
      rw [← hexp_p] at hxp
      have harg_le : -(padicValNat p (x i).natAbs : ℝ) * Real.log p ≤ cp * q :=
        Real.exp_le_exp.mp hxp
      have hdiv_le : -cp * q / Real.log p ≤ (padicValNat p (x i).natAbs : ℝ) := by
        rw [div_le_iff₀ hlogp]
        linarith
      have hceil_le : Nat.ceil (-cp * q / Real.log p) ≤ padicValNat p (x i).natAbs :=
        Nat.ceil_le.mpr hdiv_le
      have hdvd_nat : p ^ Nat.ceil (-cp * q / Real.log p) ∣ (x i).natAbs :=
        (pow_dvd_pow p hceil_le).trans pow_padicValNat_dvd
      exact Int.natCast_dvd.mpr hdvd_nat
    have h2 : (2 : ℤ) ^ uExp c2 q i ∣ x i := h_padic_dvd 2 (c2 i) (hx2 i)
    have h3 : (3 : ℤ) ^ vExp c3 q i ∣ x i := h_padic_dvd 3 (c3 i) (hx3 i)
    have hcop : IsCoprime ((2 : ℤ) ^ uExp c2 q i) ((3 : ℤ) ^ vExp c3 q i) := by
      refine IsCoprime.pow ?_
      exact (by decide : IsCoprime (2 : ℤ) 3)
    exact hcop.mul_dvd h2 h3

private lemma proper_span_singleton {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℚ) :
    Submodule.span ℚ ({v} : Set (Fin d → ℚ)) ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin d → ℚ))) ≤ 1 :=
    finrank_span_le_card ({v} : Set (Fin d → ℚ)) |>.trans (by simp)
  have h2 : Module.finrank ℚ (Fin d → ℚ) = d := Module.finrank_fin_fun ℚ
  rw [htop, finrank_top, h2] at h1
  omega

private lemma small_q_finset {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : IsUnit A.det) (cInf : Fin d → ℝ) (Q₀ : ℝ) (_hQ₀ : 0 ≤ Q₀) :
    ∃ S : Finset (Submodule ℚ (Fin d → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → q ≤ Q₀ → ∀ (x : Fin d → ℤ),
        (∀ i, |(∑ j, (A i j : ℝ) * (x j : ℝ))| ≤ Real.exp (cInf i * q)) →
        ∃ W ∈ S, (fun i => (x i : ℚ)) ∈ W := by
  let Ainv := A⁻¹
  let M : ℝ := ∑ r : Fin d, ∑ i : Fin d, |(Ainv r i : ℝ)|
  let cMax : ℝ := ∑ i : Fin d, |cInf i|
  let B : ℕ := Nat.ceil (M * Real.exp (cMax * Q₀)) + 1
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S : Finset (Submodule ℚ (Fin d → ℚ)) :=
    box.image (fun x => Submodule.span ℚ ({(fun i => (x i : ℚ))} : Set (Fin d → ℚ)))
  refine ⟨S, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨x, _, rfl⟩
    exact proper_span_singleton hd _
  · intro q hq hqQ x hx_inf
    have hAx_le : ∀ i : Fin d, |∑ j, (A i j : ℝ) * (x j : ℝ)| ≤ Real.exp (cMax * Q₀) := by
      intro i
      refine (hx_inf i).trans (Real.exp_le_exp.mpr ?_)
      have hci : cInf i ≤ cMax :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |cInf j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      have hq_nn : 0 ≤ q := hq
      have hcMax_nn : 0 ≤ cMax := Finset.sum_nonneg fun j _ => abs_nonneg _
      calc cInf i * q ≤ cMax * q := mul_le_mul_of_nonneg_right hci hq_nn
        _ ≤ cMax * Q₀ := mul_le_mul_of_nonneg_left hqQ hcMax_nn
    have hx_eq : (fun j => (x j : ℝ)) =
        Ainv.map (Rat.cast : ℚ → ℝ) *ᵥ (A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) := by
      have hmul : Ainv.map (Rat.cast : ℚ → ℝ) * A.map (Rat.cast : ℚ → ℝ) = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, ← Rat.cast_mul,
          ← Rat.cast_sum]
        have h1 : (∑ k, Ainv i k * A k j) = (Ainv * A) i j := rfl
        rw [h1, Matrix.nonsing_inv_mul A hA, Matrix.one_apply]
        split_ifs <;> simp
      rw [Matrix.mulVec_mulVec, hmul]
      ext j; simp
    have hx_mem : x ∈ box := by
      rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_Icc]
      have hxr : |(x r : ℝ)| ≤ M * Real.exp (cMax * Q₀) := by
        have hcomp := congrFun hx_eq r
        rw [hcomp, Matrix.mulVec_eq_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, op_smul_eq_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i : Fin d,
            |(Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r *
              (A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) i| ≤
            |(Ainv r i : ℝ)| * Real.exp (cMax * Q₀) := by
          intro i
          rw [abs_mul]
          have hT : (Ainv.map (Rat.cast : ℚ → ℝ))ᵀ i r = (Ainv r i : ℝ) := rfl
          rw [hT]
          have hAi : |(A.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) i| ≤
              Real.exp (cMax * Q₀) := by
            simpa [Matrix.mulVec, dotProduct] using hAx_le i
          exact mul_le_mul_of_nonneg_left hAi (abs_nonneg _)
        refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
        rw [← Finset.sum_mul]
        have hsum_le : ∑ i : Fin d, |(Ainv r i : ℝ)| ≤ M :=
          Finset.single_le_sum (f := fun s => ∑ i : Fin d, |(Ainv s i : ℝ)|)
            (fun s _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
      have hx_le_B : |(x r : ℝ)| ≤ (B : ℝ) := by
        have h1 : M * Real.exp (cMax * Q₀) ≤ Nat.ceil (M * Real.exp (cMax * Q₀)) := Nat.le_ceil _
        have h2 : (Nat.ceil (M * Real.exp (cMax * Q₀)) : ℝ) ≤ (B : ℝ) := by
          dsimp [B]; push_cast; linarith
        linarith
      have hxZ : |x r| ≤ (B : ℤ) := by exact_mod_cast hx_le_B
      exact abs_le.mp hxZ
    refine ⟨Submodule.span ℚ ({(fun i => (x i : ℚ))} : Set (Fin d → ℚ)),
      Finset.mem_image_of_mem _ hx_mem, Submodule.subset_span rfl⟩

private lemma lll_davenport_with_norms {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (q : ℝ)
    (k : Fin (d - 1))
    (hgap : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
      succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩) :
    ∃ (Z : Matrix (Fin d) (Fin d) ℤ), IsUnit Z.det ∧
      let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
      (∀ i, LambdaMem c2 c3 q (h i)) ∧
      LinearIndependent ℚ (fun i r => (h i r : ℚ)) ∧
      (∀ i, euclidNorm (TqMat A cInf q *ᵥ (fun r => (h i r : ℝ))) ≤
        (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin (BqMat A cInf c2 c3 q) i) ∧
      ∀ x : Fin d → ℤ, LambdaMem c2 c3 q x →
        (∀ i, |(TqMat A cInf q *ᵥ (fun r => (x r : ℝ))) i| ≤ 1) →
        (fun r => (x r : ℚ)) ∈ Submodule.span ℚ
          (Set.range fun j : Fin (k.val + 1) => fun r => (h ⟨j.val, by omega⟩ r : ℚ)) := by
  let Bq := BqMat A cInf c2 c3 q
  have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
  obtain ⟨Z, hZ, hred, hlov⟩ := exists_lllReduced Bq hBq
  refine ⟨Z, hZ, ?_⟩
  let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
  refine ⟨fun i => (lambdaMem_iff_exists_mulVec c2 c3 q (h i)).mpr ⟨Z i, rfl⟩, ?_, ?_, ?_⟩
  · have hZ_q : IsUnit (Z.map (Int.cast : ℤ → ℚ)).det := by
      have hdet : (Z.map (Int.cast : ℤ → ℚ)).det = (Z.det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det Z).symm
      rw [hdet]
      rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hDq_q : IsUnit ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det := by
      have hdet : ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ)).det =
          ((DqInt c2 c3 q).det : ℚ) := by
        simpa using ((Int.castRingHom ℚ).map_det (DqInt c2 c3 q)).symm
      rw [hdet, DqInt, Matrix.det_diagonal]
      refine Ne.isUnit (Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))
    let Mq : Matrix (Fin d) (Fin d) ℚ :=
      (Z.map (Int.cast : ℤ → ℚ)) * ((DqInt c2 c3 q).map (Int.cast : ℤ → ℚ))ᵀ
    have hMq_det : Mq.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (IsUnit.ne_zero hZ_q) (IsUnit.ne_zero hDq_q)
    have hli : LinearIndependent ℚ Mq := Matrix.linearIndependent_rows_of_det_ne_zero hMq_det
    have hrow : ∀ i : Fin d, Mq i = (fun r => (h i r : ℚ)) := by
      intro i; ext r
      simp [Mq, h, DqInt, Matrix.mul_apply, Matrix.mulVec_diagonal, Matrix.diagonal_apply, mul_comm]
    have hMq_eq : (fun i r => (h i r : ℚ)) = Mq := (funext hrow).symm
    rwa [hMq_eq]
  · intro i
    have hb_eq : zRowBasis Bq Z i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      dsimp [zRowBasis, Bq, BqMat, h]
      rw [← Matrix.mulVec_mulVec]
      congr 1; ext r; simp [DqInt, Matrix.mulVec_diagonal]
    rw [← hb_eq]
    exact euclidNorm_zRowBasis_le_pow_succMin (by omega) Bq hBq Z hZ hred hlov i
  · intro x hx_mem hx_box
    obtain ⟨y, rfl⟩ := (lambdaMem_iff_exists_mulVec c2 c3 q x).mp hx_mem
    let z : Fin d → ℤ := Z.det • (Zᵀ.adjugate *ᵥ y)
    have hz_eq : Zᵀ *ᵥ z = y := by
      have h1 : Zᵀ * Zᵀ.adjugate = Z.det • (1 : Matrix (Fin d) (Fin d) ℤ) := by
        rw [Matrix.mul_adjugate, Matrix.det_transpose]
      calc Zᵀ *ᵥ z
          = Z.det • (Zᵀ *ᵥ (Zᵀ.adjugate *ᵥ y)) := by dsimp only [z]; rw [Matrix.mulVec_smul]
        _ = Z.det • ((Zᵀ * Zᵀ.adjugate) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = (Z.det * Z.det) • y := by rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
        _ = y := by rcases Int.isUnit_iff.mp hZ with h1 | h1 <;> simp [h1]
    have hx_sum : DqInt c2 c3 q *ᵥ y = ∑ i : Fin d, z i • h i := by
      ext r
      have hy_r : y r = ∑ i : Fin d, Z i r * z i := by
        have := congrFun hz_eq r
        simpa [Matrix.mulVec, dotProduct] using this.symm
      simp only [h, DqInt, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    let b := zRowBasis Bq Z
    have hb_eq : ∀ i : Fin d, b i = TqMat A cInf q *ᵥ (fun r => (h i r : ℝ)) := by
      intro i; dsimp only [b, zRowBasis, Bq]; rw [BqMat, ← Matrix.mulVec_mulVec]
      congr 1; ext r; simp [h, DqInt, Matrix.mulVec_diagonal]
    let v : Fin d → ℝ := TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ))
    have hv_sum : v = ∑ i : Fin d, (z i : ℝ) • b i := by
      have hcast : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) =
          ∑ i : Fin d, (z i : ℝ) • (fun r => (h i r : ℝ)) := by
        ext r; have := congrFun hx_sum r; simp [this]
      rw [show v = TqMat A cInf q *ᵥ (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℝ)) from rfl, hcast,
        Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hb_eq i]
    have hv_norm : euclidNorm v ≤ Real.sqrt d := by
      have h1 := euclidNorm_le_sqrt_mul_bound v (by norm_num : (0 : ℝ) ≤ 1) hx_box
      simpa [mul_one] using h1
    have hgs_gt : ∀ i : Fin d, k.val < i.val → Real.sqrt d < euclidNorm (gsVec b i) := by
      intro i hi
      have h1 : succMin Bq ⟨k.val + 1, by omega⟩ ≤ succMin Bq i :=
        succMin_mono Bq hBq (show (⟨k.val + 1, by omega⟩ : Fin d) ≤ i by
          change k.val + 1 ≤ i.val; omega)
      have h2 : succMin Bq i ≤ (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) :=
        succMin_le_lll_gsVec Bq hBq Z hZ hred hlov i
      have h3 : (Real.sqrt 2) ^ i.val ≤ (Real.sqrt 2) ^ (d - 1) := by
        refine pow_le_pow_right₀ ?_ (by omega)
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h4 : (Real.sqrt 2) ^ i.val * euclidNorm (gsVec b i) ≤
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        mul_le_mul_of_nonneg_right h3 (euclidNorm_nonneg _)
      have h5 : Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          (Real.sqrt 2) ^ (d - 1) * euclidNorm (gsVec b i) :=
        lt_of_lt_of_le hgap (le_trans h1 (le_trans h2 h4))
      have hpow_pos : 0 < (Real.sqrt 2) ^ (d - 1) :=
        pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
      nlinarith
    have hz_zero : ∀ t : ℕ, ∀ i : Fin d, i.val + t = d - 1 → k.val < i.val → z i = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro i hit hki
        have hv_trunc : v = ∑ j : Fin d, if j ≤ i then (z j : ℝ) • b j else 0 := by
          rw [hv_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j ≤ i
          · rw [if_pos hji]
          · rw [if_neg hji]
            have hij : i < j := not_le.mp hji
            have hj_gt : k.val < j.val := lt_trans hki hij
            have ht' : d - 1 - j.val < t := by have : i.val < j.val := hij; omega
            have hj_zero : z j = 0 := ih (d - 1 - j.val) ht' j (by omega) hj_gt
            simp [hj_zero]
        have hdot : v ⬝ᵥ gsVec b i = (z i : ℝ) * euclidNormSq (gsVec b i) := by
          rw [hv_trunc, sum_dotProduct]
          have hterm : ∀ j : Fin d,
              (if j ≤ i then (z j : ℝ) • b j else 0) ⬝ᵥ gsVec b i =
              if j = i then (z i : ℝ) * euclidNormSq (gsVec b i) else 0 := by
            intro j
            by_cases hji : j = i
            · subst hji
              rw [if_pos (le_refl _), if_pos rfl, smul_dotProduct, smul_eq_mul]
              congr 1
              conv_lhs => rw [b_eq_gsVec_add b j]
              rw [add_dotProduct, sum_dotProduct]
              have h0 : (∑ r : Fin d, (if r < j then gsCoeff b j r • gsVec b r else 0) ⬝ᵥ
                  gsVec b j) = 0 := by
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hrj : r < j
                · rw [if_pos hrj, smul_dotProduct, gsVec_dot_gsVec_ne b (ne_of_lt hrj), smul_zero]
                · rw [if_neg hrj, zero_dotProduct]
              rw [h0, add_zero]; rfl
            · rw [if_neg hji]
              by_cases hjle : j ≤ i
              · rw [if_pos hjle, smul_dotProduct]
                have hjlt : j < i := lt_of_le_of_ne hjle hji
                have hbj : b j ∈
                    Submodule.span ℝ (Set.image (gsVec b) { r : Fin d | r ≤ j }) :=
                  gsVec_mem_span_gsVec_le b j.val j (le_refl _)
                have hdot0 : b j ⬝ᵥ gsVec b i = 0 := by
                  generalize b j = w at hbj ⊢
                  induction hbj using Submodule.span_induction with
                  | mem u hu =>
                    rcases hu with ⟨r, hrj, rfl⟩
                    exact gsVec_dot_gsVec_ne b (ne_of_lt (lt_of_le_of_lt hrj hjlt))
                  | zero => exact zero_dotProduct _
                  | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
                  | smul a c _ hc => rw [smul_dotProduct, hc, smul_zero]
                rw [hdot0, smul_zero]
              · rw [if_neg hjle, zero_dotProduct]
          simp_rw [hterm]; simp
        have hcs := abs_dotProduct_le_euclidNorm v (gsVec b i)
        rw [hdot, abs_mul, abs_of_nonneg (euclidNormSq_nonneg _), ← euclidNorm_sq] at hcs
        have hgs_pos : 0 < euclidNorm (gsVec b i) := lt_trans (Real.sqrt_pos.mpr (by
          exact_mod_cast (by omega : 0 < d))) (hgs_gt i hki)
        have h_lt : |(z i : ℝ)| * (euclidNorm (gsVec b i) * euclidNorm (gsVec b i)) <
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) := by
          have h1 : |(z i : ℝ)| * (euclidNorm (gsVec b i) ^ 2) ≤
              Real.sqrt d * euclidNorm (gsVec b i) :=
            le_trans hcs (mul_le_mul_of_nonneg_right hv_norm hgs_pos.le)
          have h2 : Real.sqrt d * euclidNorm (gsVec b i) <
              euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
            mul_lt_mul_of_pos_right (hgs_gt i hki) hgs_pos
          linarith [show euclidNorm (gsVec b i) ^ 2 =
            euclidNorm (gsVec b i) * euclidNorm (gsVec b i) from sq _]
        have hsq_pos : 0 < euclidNorm (gsVec b i) * euclidNorm (gsVec b i) :=
          mul_pos hgs_pos hgs_pos
        have hz_abs : |(z i : ℝ)| < 1 := by nlinarith
        have hz_int : |z i| < 1 := by exact_mod_cast hz_abs
        have hz_bnd := abs_lt.mp hz_int
        omega
    have hx_rat : (fun r => ((DqInt c2 c3 q *ᵥ y) r : ℚ)) =
        ∑ i : Fin d, if i.val ≤ k.val then (z i : ℚ) • (fun r => (h i r : ℚ)) else 0 := by
      ext r
      have := congrFun hx_sum r
      simp only [this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hik : i.val ≤ k.val
      · rw [if_pos hik]; rfl
      · rw [if_neg hik]
        have hzi : z i = 0 := hz_zero (d - 1 - i.val) i (by omega) (by omega)
        simp [hzi]
    rw [hx_rat]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hik : i.val ≤ k.val
    · rw [if_pos hik]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i.val, by omega⟩, rfl⟩
    · rw [if_neg hik]; exact Submodule.zero_mem _

private lemma compoundMatrix_diagonal {R : Type*} [CommRing R] {d m : ℕ} (f : Fin d → R) :
    compoundMatrix m (Matrix.diagonal f) =
      Matrix.diagonal (fun I : MultiIndex d m => ∏ a : Fin m, f (I.1 a)) := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hIJ : I = J
  · subst hIJ
    rw [if_pos rfl]
    have hsub : (Matrix.diagonal f).submatrix I.1 I.1 = Matrix.diagonal (fun a => f (I.1 a)) := by
      ext a b
      simp [Matrix.diagonal_apply, I.2.injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · rw [if_neg hIJ]
    have hne : ∃ a : Fin m, I.1 a ∉ Set.range J.1 := by
      by_contra hall
      push Not at hall
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hfin_sub : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases hall a with ⟨b, hb⟩
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
      have hrange : Set.range I.1 = Set.range J.1 := by
        ext x; simpa [Finset.mem_image] using Finset.ext_iff.mp hfin_eq x
      exact hIJ (Subtype.ext ((strictMono_range_inj I.2 J.2).mp hrange))
    rcases hne with ⟨a, ha⟩
    have hrow : ∀ b : Fin m, ((Matrix.diagonal f).submatrix I.1 J.1) a b = 0 := by
      intro b
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
      rw [if_neg]
      intro heq
      exact ha ⟨b, heq.symm⟩
    exact Matrix.det_eq_zero_of_row_eq_zero a hrow

private lemma abs_det_compoundMatrix_isUnit_int {d m : ℕ} (Z : Matrix (Fin d) (Fin d) ℤ)
    (hZ : IsUnit Z.det) :
    |(compoundMatrix m Z).det| = 1 := by
  let Zinv : Matrix (Fin d) (Fin d) ℤ := Z.det • Z.adjugate
  have hmul : Z * Zinv = 1 := by
    dsimp [Zinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases Int.isUnit_iff.mp hZ with h | h <;> simp [h]
  have hcm : compoundMatrix m Z * compoundMatrix m Zinv = 1 := by
    rw [← compoundMatrix_mul, hmul, compoundMatrix_one]
  have hdet : (compoundMatrix m Z).det * (compoundMatrix m Zinv).det = 1 := by
    rw [← Matrix.det_mul, hcm, Matrix.det_one]
  have hunit : IsUnit (compoundMatrix m Z).det := IsUnit.of_mul_eq_one _ hdet
  rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]

private lemma prod_multiIndex_prod_eq_pow {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (g : Fin d → ℝ) (hg : ∀ j, 0 < g j) :
    ∏ J : MultiIndex d m, ∏ a : Fin m, g (J.1 a) =
      (∏ j : Fin d, g j) ^ Nat.choose (d - 1) (m - 1) := by
  have hsum := sum_compoundProfile hm1 hmd (fun j => Real.log (g j))
  have hexp := congrArg Real.exp hsum
  have hL : Real.exp (∑ I : MultiIndex d m, compoundProfile m (fun j => Real.log (g j)) I) =
      ∏ I : MultiIndex d m, ∏ a : Fin m, g (I.1 a) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun I _ => ?_
    dsimp [compoundProfile]
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => Real.exp_log (hg (I.1 a))
  have hR : Real.exp ((Nat.choose (d - 1) (m - 1) : ℝ) * ∑ i : Fin d, Real.log (g i)) =
      (∏ i : Fin d, g i) ^ Nat.choose (d - 1) (m - 1) := by
    rw [Real.exp_nat_mul, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => Real.exp_log (hg i)
  rw [hL, hR] at hexp
  exact hexp

private lemma multiIndex_le_compPrefixIndex {d k' : ℕ} (hk' : k' < d)
    (J : MultiIndex d (d - k')) (a : Fin (d - k')) :
    J.1 a ≤ (compPrefixIndex d k' hk'.le).1 a := by
  change (J.1 a).val ≤ k' + a.val
  have hmono : ∀ t (ht : a.val + t < d - k'),
      (J.1 a).val + t ≤ (J.1 ⟨a.val + t, ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hlt : (⟨a.val + t, by omega⟩ : Fin (d - k')) < ⟨a.val + (t + 1), ht⟩ := by
        change a.val + t < a.val + (t + 1); omega
      have h2 := J.2 hlt
      change (J.1 ⟨a.val + t, by omega⟩).val < (J.1 ⟨a.val + (t + 1), ht⟩).val at h2
      omega
  have hlast := hmono (d - k' - 1 - a.val) (by omega)
  have hlt_d : (J.1 ⟨a.val + (d - k' - 1 - a.val), by omega⟩).val < d := Fin.isLt _
  omega

private lemma multiIndex_ne_compPrefixIndex_zero {d k' : ℕ} (hk' : k' < d)
    (J : MultiIndex d (d - k')) (hJ : J ≠ compPrefixIndex d k' hk'.le) :
    (J.1 ⟨0, by omega⟩).val < k' := by
  by_contra hge
  push Not at hge
  apply hJ
  apply Subtype.ext
  ext a
  have hle : (J.1 a).val ≤ k' + a.val := multiIndex_le_compPrefixIndex hk' J a
  have hmono : ∀ t : ℕ, (ht : t < d - k') → k' + t ≤ (J.1 ⟨t, ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; simpa using hge
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hlt : (⟨t, by omega⟩ : Fin (d - k')) < ⟨t + 1, ht⟩ := by
        change t < t + 1; omega
      have h2 := J.2 hlt
      change (J.1 ⟨t, by omega⟩).val < (J.1 ⟨t + 1, ht⟩).val at h2
      omega
  have hge_a := hmono a.val a.isLt
  have h_eq : (⟨a.val, a.isLt⟩ : Fin (d - k')) = a := Fin.ext rfl
  rw [h_eq] at hge_a
  change (J.1 a).val = k' + a.val
  omega

private lemma exists_sorted_equiv_with_last {N : ℕ} (hN : 1 ≤ N)
    {α : Type*} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = N)
    (f : α → ℝ) (a_max : α) (hmax : ∀ a, f a ≤ f a_max) :
    ∃ τ : Fin N ≃ α, τ ⟨N - 1, by omega⟩ = a_max ∧ Monotone (f ∘ τ) := by
  classical
  let S : Finset α := Finset.univ.erase a_max
  let r : α → α → Bool := fun x y => decide (f x ≤ f y)
  let L₁ : List α := S.toList.mergeSort (fun x y => r x y)
  have hperm₁ : L₁.Perm S.toList := List.mergeSort_perm _ _
  have hnodup₁ : L₁.Nodup := hperm₁.nodup_iff.mpr S.nodup_toList
  have hsorted₁ : L₁.Pairwise (fun x y => f x ≤ f y) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => r x y)
      (fun a b c => by simp only [r, decide_eq_true_eq]; exact le_trans)
      (fun a b => by simp only [r, decide_eq_true_eq, Bool.or_eq_true]; exact le_total (f a) (f b))
      S.toList
    exact hpw.imp (fun {x y} h => by simpa [r, decide_eq_true_eq] using h)
  let L : List α := L₁ ++ [a_max]
  have hnot : a_max ∉ L₁ := by
    rw [hperm₁.mem_iff, Finset.mem_toList]
    exact Finset.notMem_erase a_max Finset.univ
  have hnodup : L.Nodup := hnodup₁.append (List.nodup_singleton a_max) (by
    intro x hx hy; rw [List.mem_singleton] at hy; subst hy; exact hnot hx)
  have hlen₁ : L₁.length = N - 1 := by
    rw [hperm₁.length_eq, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ a_max),
      Finset.card_univ, hcard]
  have hlen : L.length = N := by
    dsimp [L]; rw [List.length_append, hlen₁, List.length_singleton]; omega
  have hsorted : L.Pairwise (fun x y => f x ≤ f y) := by
    rw [List.pairwise_append]
    refine ⟨hsorted₁, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    exact hmax x
  let g : Fin N → α := fun i => L[i.val]'(by rw [hlen]; exact i.isLt)
  have hg_inj : Function.Injective g := by
    intro i j hij
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  let τ : Fin N ≃ α := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Fintype.card_fin, hcard]⟩)
  refine ⟨τ, ?_, ?_⟩
  · show L[N - 1]'(by rw [hlen]; omega) = a_max
    dsimp [L]
    rw [List.getElem_append_right (by rw [hlen₁])]
    simp [hlen₁]
  · intro i j hij
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
      exact List.pairwise_iff_getElem.mp hsorted i.val j.val (by rw [hlen]; exact i.isLt)
        (by rw [hlen]; exact j.isLt) hlt

private def intRoundVec {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ) :
    ℕ → (Fin M → ℤ)
  | 0 => if h : 0 < N then y ⟨0, h⟩ else 0
  | b + 1 =>
    if hb : b + 1 < N then
      y ⟨b + 1, hb⟩ -
        ∑ a : Fin (b + 1), c ⟨a.val, by omega⟩ ⟨b + 1, hb⟩ • intRoundVec y c a.val
    else 0

private lemma intRoundVec_eq {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ)
    (b : Fin N) :
    intRoundVec y c b.val =
      y b - ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < b),
        c a b • intRoundVec y c a.val := by
  rcases b with ⟨b, hb⟩
  cases b with
  | zero =>
    have h0 : Finset.univ.filter (fun a : Fin N => a < ⟨0, hb⟩) = ∅ := by
      ext a; simp [Fin.lt_def]
    simp [intRoundVec, hb, h0]
  | succ b =>
    simp only [intRoundVec, dif_pos hb]
    congr 1
    symm
    refine (Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter (fun a : Fin N => a < ⟨b + 1, hb⟩))
      (fun (a : Fin (b + 1)) _ => (⟨a.val, Nat.lt_of_lt_of_le a.isLt hb.le⟩ : Fin N))
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun a ha => ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)).symm

private lemma padicNorm_intRoundVec_le {N M : ℕ} (p : ℕ) [Fact p.Prime]
    (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ) (I : Fin M) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ b : Fin N, (padicNorm p (y b I : ℚ) : ℝ) ≤ B) :
    ∀ k : ℕ, k < N → (padicNorm p (intRoundVec y c k I : ℚ) : ℝ) ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [show intRoundVec y c k = intRoundVec y c (⟨k, hk⟩ : Fin N).val from rfl,
      intRoundVec_eq y c ⟨k, hk⟩]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_sum, Int.cast_mul]
    have h1 : (padicNorm p ((y ⟨k, hk⟩ I : ℚ) -
        ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
          (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤
        max (padicNorm p (y ⟨k, hk⟩ I : ℚ) : ℝ)
          (padicNorm p (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
            (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) := by
      have hna : padicNorm p ((y ⟨k, hk⟩ I : ℚ) -
          ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
            (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) ≤
          max (padicNorm p (y ⟨k, hk⟩ I : ℚ))
            (padicNorm p (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨k, hk⟩),
              (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ))) := by
        rw [sub_eq_add_neg]
        exact (padicNorm.nonarchimedean (p := p)).trans_eq (by rw [padicNorm.neg])
      exact_mod_cast hna
    refine h1.trans (max_le (hy ⟨k, hk⟩) ?_)
    have hsum_padic : ∀ s : Finset (Fin N),
        (∀ a ∈ s, (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤ B) →
        (padicNorm p (∑ a ∈ s, (c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ) ≤ B := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa [padicNorm.zero] using hB
      | @insert a s has ihs =>
        rw [Finset.sum_insert has]
        have hna' : (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ) +
            ∑ x ∈ s, (c x ⟨k, hk⟩ : ℚ) * (intRoundVec y c x.val I : ℚ)) : ℝ) ≤
            max (padicNorm p ((c a ⟨k, hk⟩ : ℚ) * (intRoundVec y c a.val I : ℚ)) : ℝ)
              (padicNorm p (∑ x ∈ s, (c x ⟨k, hk⟩ : ℚ) * (intRoundVec y c x.val I : ℚ)) : ℝ) := by
          simpa only [Rat.cast_max] using
            Rat.cast_le (K := ℝ).mpr (padicNorm.nonarchimedean (p := p) (q := _) (r := _))
        exact hna'.trans (max_le (hs a (Finset.mem_insert_self a s))
          (ihs fun x hx => hs x (Finset.mem_insert_of_mem hx)))
    refine hsum_padic _ fun a ha => ?_
    have hak : a.val < k := (Finset.mem_filter.mp ha).2
    rw [padicNorm.mul]
    push_cast
    have hc_le : (padicNorm p (c a ⟨k, hk⟩ : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast padicNorm.of_int (c a ⟨k, hk⟩)
    have ha_le : (padicNorm p (intRoundVec y c a.val I : ℚ) : ℝ) ≤ B :=
      ih a.val hak a.isLt
    calc (padicNorm p (c a ⟨k, hk⟩ : ℚ) : ℝ) *
          (padicNorm p (intRoundVec y c a.val I : ℚ) : ℝ)
        ≤ 1 * B := mul_le_mul hc_le ha_le (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by norm_num)
      _ = B := one_mul B

private lemma span_intRoundVec_eq {N M : ℕ} (y : Fin N → (Fin M → ℤ)) (c : Fin N → Fin N → ℤ)
    (k : ℕ) (hk : k ≤ N) :
    Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (intRoundVec y c b.val I : ℚ)) =
    Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (y ⟨b.val, by omega⟩ I : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      by_cases hbk : b.val < k
      · have hmem : (fun I => (intRoundVec y c b.val I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a : Fin k =>
              fun I => (intRoundVec y c a.val I : ℚ)) :=
          Submodule.subset_span ⟨⟨b.val, hbk⟩, rfl⟩
        rw [ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨a.val, by omega⟩, rfl⟩
      · have hbk_eq : b.val = k := by omega
        have heq := intRoundVec_eq y c ⟨b.val, by omega⟩
        have hcast : (fun I => (intRoundVec y c b.val I : ℚ)) =
            (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) -
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨b.val, by omega⟩),
              (c a ⟨b.val, by omega⟩ : ℚ) • (fun I => (intRoundVec y c a.val I : ℚ)) := by
          ext I; have := congrFun heq I; simp [this]
        dsimp only
        rw [hcast]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨b, rfl⟩)
          (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
        have hak : a.val < k := by
          have := (Finset.mem_filter.mp ha).2
          change a.val < b.val at this
          omega
        have hmem : (fun I => (intRoundVec y c a.val I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a' : Fin k =>
              fun I => (intRoundVec y c a'.val I : ℚ)) :=
          Submodule.subset_span ⟨⟨a.val, hak⟩, rfl⟩
        rw [ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a', rfl⟩
        exact ⟨⟨a'.val, by omega⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      by_cases hbk : b.val < k
      · have hmem : (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) ∈
            Submodule.span ℚ (Set.range fun a : Fin k =>
              fun I => (y ⟨a.val, by omega⟩ I : ℚ)) :=
          Submodule.subset_span ⟨⟨b.val, hbk⟩, rfl⟩
        rw [← ih'] at hmem
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨a.val, by omega⟩, rfl⟩
      · have hbk_eq : b.val = k := by omega
        have heq := intRoundVec_eq y c ⟨b.val, by omega⟩
        have hcast : (fun I => (y ⟨b.val, by omega⟩ I : ℚ)) =
            (fun I => (intRoundVec y c b.val I : ℚ)) +
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨b.val, by omega⟩),
              (c a ⟨b.val, by omega⟩ : ℚ) • (fun I => (intRoundVec y c a.val I : ℚ)) := by
          ext I; have := congrFun heq I; simp [this]
        dsimp only
        rw [hcast]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨b, rfl⟩)
          (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
        have hak : a.val < k := by
          have := (Finset.mem_filter.mp ha).2
          change a.val < b.val at this
          omega
        exact Submodule.subset_span ⟨⟨a.val, by omega⟩, rfl⟩

private lemma linearIndependent_intRoundVec {N M : ℕ} (y : Fin N → (Fin M → ℤ))
    (c : Fin N → Fin N → ℤ) (k : ℕ) (hk : k ≤ N)
    (hli : LinearIndependent ℚ (fun b : Fin k => fun I => (y ⟨b.val, by omega⟩ I : ℚ))) :
    LinearIndependent ℚ (fun b : Fin k => fun I => (intRoundVec y c b.val I : ℚ)) := by
  have hspan := span_intRoundVec_eq y c k hk
  have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range fun b : Fin k =>
      fun I => (intRoundVec y c b.val I : ℚ))) = k := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (by dsimp [Set.finrank]; rw [Fintype.card_fin, hfin])

end Helpers

section MainProof

private lemma sum_cInf_grid_lt_zero {d m' N : ℕ} (hm'_pos : 1 ≤ m') (hm'_le : m' ≤ d)
    (hN_ge2 : 2 ≤ N) (hN_card : N = Fintype.card (MultiIndex d m'))
    (σ_coord : Fin N ≃ MultiIndex d m')
    (cInf c2 c3 : Fin d → ℝ) (ρ γ η C_cov q : ℝ) (hγ_pos : 0 < γ) (hη_pos : 0 < η)
    (hη_def : η = γ / (4 * (N : ℝ) * (m' : ℝ)))
    (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ)
    (π : Equiv.Perm (Fin N)) (τ : Fin N ≃ MultiIndex d m') (u : Fin d → ℤ) (μ : Fin d → ℝ)
    (hu_def : ∀ j, u j = ⌈μ j / η⌉)
    (h_sum_μ : ∑ j : Fin d, μ j ≤ ρ + |Real.log C_cov| / q)
    (h_logC_q : (Nat.choose (d - 1) (m' - 1) : ℝ) * (|Real.log C_cov| / q) ≤ γ / 4) :
    (∑ I : Fin N, (compoundProfile m' cInf (σ_coord I) +
        (∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η) -
        (if (π.symm I).val = N - 1 then γ else 0))) +
      (∑ I : Fin N, compoundProfile m' c2 (σ_coord I)) +
      (∑ I : Fin N, compoundProfile m' c3 (σ_coord I)) < 0 := by
  have h_inf_sum : (∑ I : Fin N, (compoundProfile m' cInf (σ_coord I) +
        (∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η) -
        (if (π.symm I).val = N - 1 then γ else 0))) =
      (∑ J : MultiIndex d m', compoundProfile m' cInf J) +
        (Nat.choose (d - 1) (m' - 1) : ℝ) * (∑ j : Fin d, (u j : ℝ) * η) - γ := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
    have h1 : ∑ I : Fin N, compoundProfile m' cInf (σ_coord I) =
        ∑ J : MultiIndex d m', compoundProfile m' cInf J :=
      Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
    have h2 : ∑ I : Fin N, ∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η =
        (Nat.choose (d - 1) (m' - 1) : ℝ) * ∑ j : Fin d, (u j : ℝ) * η := by
      have h_eq1 : ∑ I : Fin N, ∑ a : Fin m', (u ((τ (π.symm I)).1 a) : ℝ) * η =
          ∑ J : MultiIndex d m', compoundProfile m' (fun j => (u j : ℝ) * η) J :=
        Fintype.sum_equiv (π.symm.trans τ) _ _ (fun _ => rfl)
      rw [h_eq1, sum_compoundProfile hm'_pos hm'_le]
    have h3 : ∑ I : Fin N, -(if (π.symm I).val = N - 1 then γ else 0) = -γ := by
      have h_eq1 : ∑ I : Fin N, -(if (π.symm I).val = N - 1 then γ else 0) =
          ∑ i : Fin N, -(if i.val = N - 1 then γ else 0) :=
        Fintype.sum_equiv π.symm _ _ (fun _ => rfl)
      rw [h_eq1, Finset.sum_neg_distrib]
      have hN_pos : 0 < N := lt_of_lt_of_le (by omega) hN_ge2
      have h_ite : (fun i : Fin N => if i.val = N - 1 then γ else 0) =
          (fun i : Fin N => if i = ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ then γ else 0) := by
        funext i; simp only [Fin.ext_iff]
      rw [h_ite, Finset.sum_ite_eq' Finset.univ (⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ : Fin N)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3]
  have h_c2_sum : ∑ I : Fin N, compoundProfile m' c2 (σ_coord I) =
      ∑ J : MultiIndex d m', compoundProfile m' c2 J :=
    Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
  have h_c3_sum : ∑ I : Fin N, compoundProfile m' c3 (σ_coord I) =
      ∑ J : MultiIndex d m', compoundProfile m' c3 J :=
    Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
  have h_prof_sum : (∑ J : MultiIndex d m', compoundProfile m' cInf J) +
      (∑ J : MultiIndex d m', compoundProfile m' c2 J) +
      (∑ J : MultiIndex d m', compoundProfile m' c3 J) =
      -(Nat.choose (d - 1) (m' - 1) : ℝ) * ρ := by
    rw [sum_compoundProfile hm'_pos hm'_le, sum_compoundProfile hm'_pos hm'_le,
      sum_compoundProfile hm'_pos hm'_le]
    have hsum_split : (∑ i : Fin d, cInf i) + (∑ i : Fin d, c2 i) + (∑ i : Fin d, c3 i) = -ρ := by
      simpa only [Finset.sum_add_distrib] using hsum
    rw [← mul_add, ← mul_add, hsum_split]; ring
  have h_u_sum : ∑ j : Fin d, (u j : ℝ) * η ≤ (∑ j : Fin d, μ j) + (d : ℝ) * η := by
    have hterm : ∀ j : Fin d, (u j : ℝ) * η ≤ μ j + η := by
      intro j
      have h1 : (u j : ℝ) < μ j / η + 1 := by rw [hu_def j]; exact Int.ceil_lt_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hη_pos
      have hη_ne : η ≠ 0 := hη_pos.ne'
      rw [add_mul, one_mul, div_mul_cancel₀ _ hη_ne] at h2
      exact h2.le
    calc ∑ j : Fin d, (u j : ℝ) * η
        ≤ ∑ j : Fin d, (μ j + η) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin d, μ j) + (d : ℝ) * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have h_choose_d : (Nat.choose (d - 1) (m' - 1) : ℝ) * (d : ℝ) = (N : ℝ) * (m' : ℝ) := by
    have h1 := sum_compoundProfile hm'_pos hm'_le (fun _ : Fin d => (1 : ℝ))
    simp only [compoundProfile, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    rw [← hN_card] at h1
    linarith
  have h_choose_η : (Nat.choose (d - 1) (m' - 1) : ℝ) * ((d : ℝ) * η) = γ / 4 := by
    rw [← mul_assoc, h_choose_d, hη_def]
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hm'_ne : (m' : ℝ) ≠ 0 := by positivity
    field_simp
  have h_mul_le := mul_le_mul_of_nonneg_left (h_u_sum.trans (add_le_add_left h_sum_μ _))
    (Nat.cast_nonneg (Nat.choose (d - 1) (m' - 1)))
  rw [h_inf_sum, h_c2_sum, h_c3_sum]
  nlinarith [h_prof_sum, h_choose_η, h_logC_q, h_mul_le]

private lemma map_funCongrLeft_ne_top {d k' N : ℕ}
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) :
    H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap ≠ ⊤ := by
  intro htop
  apply hH
  have h1 := congrArg (Submodule.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).toLinearMap) htop
  have hback : (H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap).map
      (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).toLinearMap = H_fin := by
    ext v
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      have hcomp : (y ∘ ⇑σ_coord.symm) ∘ ⇑σ_coord = y := by ext i; simp
      simpa [LinearEquiv.funCongrLeft, LinearMap.funLeft, hcomp] using hy
    · intro hv
      refine ⟨(LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm) v, ⟨v, hv, rfl⟩, ?_⟩
      ext i; simp [LinearEquiv.funCongrLeft]
  rw [hback, Submodule.map_top,
    LinearMap.range_eq_top.mpr (LinearEquiv.funCongrLeft ℚ ℚ σ_coord).surjective] at h1
  exact h1

private noncomputable def recoverFromHyperplane {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) (H_fin : Submodule ℚ (Fin N → ℚ)) :
    Submodule ℚ (Fin d → ℚ) :=
  if hH : H_fin = ⊤ then ⊥
  else
    (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose

private lemma recoverFromHyperplane_ne_top {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) : recoverFromHyperplane hk'_lt σ_coord H_fin ≠ ⊤ := by
  dsimp only [recoverFromHyperplane]
  rw [dif_neg hH]
  exact (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose_spec.1

private lemma recoverFromHyperplane_spec {d k' N : ℕ} (hk'_lt : k' < d)
    (σ_coord : Fin N ≃ MultiIndex d (d - k')) {H_fin : Submodule ℚ (Fin N → ℚ)}
    (hH : H_fin ≠ ⊤) :
    ∀ (h_rat : Fin d → (Fin d → ℚ)),
      (Matrix.of fun i j => h_rat j i).det ≠ 0 →
      (∀ J : MultiIndex d (d - k'), J ≠ compPrefixIndex d k' hk'_lt.le →
        wedgeVec (fun b => h_rat (J.1 b)) ∈
          H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap) →
      Submodule.span ℚ (Set.range fun a : Fin k' =>
        h_rat (Fin.cast (Nat.add_sub_of_le hk'_lt.le) (Fin.castAdd (d - k') a))) ≤
        recoverFromHyperplane hk'_lt σ_coord H_fin := by
  dsimp only [recoverFromHyperplane]
  rw [dif_neg hH]
  exact (hyperplane_recovery hk'_lt _ (map_funCongrLeft_ne_top σ_coord hH)).choose_spec.2

private noncomputable def cInfGrid {d m' N : ℕ} (σ_coord : Fin N ≃ MultiIndex d m')
    (cInf : Fin d → ℝ) (η γ : ℝ)
    (p : Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ)) : Fin N → ℝ :=
  fun I =>
    let i := p.1.symm I
    compoundProfile m' cInf (σ_coord I) +
      (∑ a : Fin m', (p.2.2 ((p.2.1 i).1 a) : ℝ) * η) -
      (if i.val = N - 1 then γ else 0)

private lemma compound_euclidNorm_le {d m' N : ℕ} (σ_coord : Fin N ≃ MultiIndex d m')
    (A : Matrix (Fin d) (Fin d) ℚ) (cInf : Fin d → ℝ) (q : ℝ)
    (Bq : Matrix (Fin d) (Fin d) ℝ) (_hBq : IsUnit Bq.det)
    (h : Fin d → (Fin d → ℤ))
    (hh_norm : ∀ i : Fin d,
      euclidNorm (TqMat A cInf q *ᵥ (fun r => (h i r : ℝ))) ≤
        (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq i)
    (J : MultiIndex d m') :
    euclidNorm (fun i : Fin N =>
      (Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
        (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))) (σ_coord i)) ≤
      (Real.sqrt N * (Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m') *
        ∏ a : Fin m', succMin Bq (J.1 a) := by
  let v_raw := Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
    (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))
  have hsq_eq : euclidNormSq (fun i : Fin N => v_raw (σ_coord i)) =
      ∑ I : MultiIndex d m', (v_raw I) ^ 2 := by
    unfold euclidNormSq
    exact Fintype.sum_equiv σ_coord _ _ (fun i => by simp [sq])
  let u : Fin m' → (Fin d → ℝ) := fun a => TqMat A cInf q *ᵥ (fun r => (h (J.1 a) r : ℝ))
  have hv_wedge : v_raw = wedgeVec u := by
    dsimp [v_raw, u]
    have hcast : (fun I : MultiIndex d m' => ((wedgeVec (fun a => h (J.1 a)) I : ℤ) : ℝ)) =
        wedgeVec (fun a r => (h (J.1 a) r : ℝ)) := by
      ext I; unfold wedgeVec; rw [Int.cast_det]; rfl
    rw [hcast, ← compoundMatrix_mulVec_wedgeVec]
  have hcoord_le : ∀ I : MultiIndex d m',
      |v_raw I| ≤ (Nat.factorial m' : ℝ) *
        ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' * ∏ a : Fin m', succMin Bq (J.1 a) := by
    intro I
    rw [hv_wedge]
    have h_abs := abs_wedgeVec_le u (fun _ => 1)
      (fun a => (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a))
      (fun _ => zero_le_one)
      (fun a => mul_nonneg (by positivity) (succMin_nonneg Bq _))
      (fun a r => by
        have h1 : |(u a) r| ≤ euclidNorm (u a) := by
          have hsq : (u a r) ^ 2 ≤ euclidNormSq (u a) := by
            dsimp [euclidNormSq, dotProduct]
            simp_rw [← sq]
            exact Finset.single_le_sum (fun j _ => sq_nonneg (u a j)) (Finset.mem_univ r)
          have hsq' := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs] at hsq'
        have h2 := hh_norm (J.1 a)
        linarith [show (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a) * 1 =
          (d : ℝ) * (Real.sqrt 2) ^ (d - 1) * succMin Bq (J.1 a) by ring]) I
    simp only [Finset.prod_const_one, mul_one] at h_abs
    refine h_abs.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsq_sum : ∑ I : MultiIndex d m', (v_raw I) ^ 2 ≤
      (N : ℝ) * ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
        ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
    have hterm : ∀ I : MultiIndex d m', (v_raw I) ^ 2 ≤
        ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
          ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
      intro I
      exact sq_le_sq' (abs_le.mp (hcoord_le I)).1 (abs_le.mp (hcoord_le I)).2
    calc ∑ I : MultiIndex d m', (v_raw I) ^ 2
        ≤ ∑ _I : MultiIndex d m', ((Nat.factorial m' : ℝ) *
            ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
            ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 :=
          Finset.sum_le_sum fun I _ => hterm I
      _ = (N : ℝ) * ((Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m' *
            ∏ a : Fin m', succMin Bq (J.1 a)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Fintype.card_fin N,
            Fintype.card_congr σ_coord]
  have hsqrt := Real.sqrt_le_sqrt (hsq_eq.trans_le hsq_sum)
  rw [← euclidNorm, Real.sqrt_mul (Nat.cast_nonneg N),
    Real.sqrt_sq (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun a _ => succMin_nonneg Bq _))] at hsqrt
  refine hsqrt.trans_eq ?_
  ring

private lemma large_q_finset_for_k (hHF : ∀ {n : ℕ} (_ : 2 ≤ n)
      (A : Matrix (Fin n) (Fin n) ℚ) (_ : IsUnit A.det)
      (cInf c2 c3 : Fin n → ℝ)
      (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
      (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
      {C : ℝ} (_ : 1 ≤ C),
      ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
        (∀ W ∈ S, W ≠ ⊤) ∧
        ∀ (q : ℝ), 0 ≤ q →
          ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
            LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
            (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
            (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
            (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
            Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S) {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin d → ℝ) (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (ρ : ℝ) (hρ : 0 < ρ) (hsum : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ)
    (k : Fin (d - 1)) :
    ∃ (Q_k : ℝ) (S_k : Finset (Submodule ℚ (Fin d → ℚ))),
      1 ≤ Q_k ∧ (∀ W ∈ S_k, W ≠ ⊤) ∧
      ∀ (q : ℝ), Q_k ≤ q →
        Real.exp (ρ / (2 * (d : ℝ) * ((d : ℝ) - 1)) * q) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ /
            succMin (BqMat A cInf c2 c3 q) ⟨k.val, by omega⟩ →
        Real.sqrt d * (Real.sqrt 2) ^ (d - 1) <
          succMin (BqMat A cInf c2 c3 q) ⟨k.val + 1, by omega⟩ →
        ∀ (x : Fin d → ℤ), LambdaMem c2 c3 q x →
          (∀ i, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1) →
          ∃ W ∈ S_k, (fun i => (x i : ℚ)) ∈ W := by
  classical
  let k' : ℕ := k.val + 1
  have hk'_pos : 1 ≤ k' := by omega
  have hk'_lt : k' < d := by omega
  let m' : ℕ := d - k'
  have hm'_pos : 1 ≤ m' := by omega
  have hm'_le : m' ≤ d := by omega
  let N : ℕ := Fintype.card (MultiIndex d m')
  have hN_card : N = Nat.choose d m' := card_multiIndex d m'
  have hN_ge2 : 2 ≤ N := by
    let J₁ : MultiIndex d m' := compPrefixIndex d k' hk'_lt.le
    let J₂ : MultiIndex d m' := ⟨fun a => if a.val = 0 then ⟨k' - 1, by omega⟩ else J₁.1 a, by
      intro a b hab
      rcases Nat.eq_zero_or_pos a.val with ha0 | ha_pos
      · have hb_pos : 0 < b.val := by omega
        simp only [ha0, ↓reduceIte, if_neg (by omega : b.val ≠ 0)]
        change k' - 1 < (J₁.1 b).val
        have hJ₁ : (J₁.1 b).val = k' + b.val := rfl
        omega
      · simp only [if_neg (by omega : a.val ≠ 0), if_neg (by omega : b.val ≠ 0)]
        exact J₁.2 hab⟩
    have hne : J₁ ≠ J₂ := by
      intro heq
      have h0 := congrFun (congrArg Subtype.val heq) ⟨0, by omega⟩
      have h0' : (J₁.1 ⟨0, by omega⟩).val = (J₂.1 ⟨0, by omega⟩).val := congrArg Fin.val h0
      simp only [J₁, J₂, compPrefixIndex, ↓reduceIte] at h0'
      change k' + 0 = k' - 1 at h0'
      omega
    exact Fintype.one_lt_card_iff.mpr ⟨J₁, J₂, hne⟩
  let σ_coord : Fin N ≃ MultiIndex d m' := (Fintype.equivFin (MultiIndex d m')).symm
  let A_comp : Matrix (Fin N) (Fin N) ℚ := (compoundMatrix m' A).reindex σ_coord.symm σ_coord.symm
  have hA_comp : IsUnit A_comp.det := by
    rw [Matrix.det_reindex_self]
    exact compoundMatrix_isUnit_det m' A hA
  let C_R : ℝ := Real.sqrt N * (Nat.factorial m' : ℝ) * ((d : ℝ) * (Real.sqrt 2) ^ (d - 1)) ^ m'
  have hC_R_pos : 0 < C_R := by positivity
  let C_cov : ℝ := (Real.sqrt 2) ^ (d * (d - 1) / 2) * (6 : ℝ) ^ d * |(A.det : ℝ)|
  have hC_cov_pos : 0 < C_cov := by
    have hAdet : |(A.det : ℝ)| > 0 := abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero hA))
    positivity
  let c₀ : ℝ :=
    |((compoundMatrix m' A).det : ℝ)| / (C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1))
  have hc₀_pos : 0 < c₀ := by
    have hAdet : |((compoundMatrix m' A).det : ℝ)| > 0 :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr (IsUnit.ne_zero (compoundMatrix_isUnit_det m' A hA)))
    positivity
  let C_dav : ℝ := davenportRecConst N c₀ N
  let C_hyper : ℝ := max 1 (C_dav * C_R)
  have hC_hyper : 1 ≤ C_hyper := le_max_left _ _
  let γ : ℝ := ρ / (2 * (d : ℝ) * ((d : ℝ) - 1))
  have hγ_pos : 0 < γ := by
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  let η : ℝ := γ / (4 * (N : ℝ) * (m' : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨cLow, hcLow_pos, hsucc_zero⟩ := succMin_BqMat_zero_ge (by omega : 0 < d) A hA cInf c2 c3
  let cMax : ℝ := ∑ i : Fin d, |cInf i|
  have hcMax_nn : 0 ≤ cMax := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B_μ : ℝ := cMax + |Real.log cLow| + |Real.log C_cov| + ρ +
    (d : ℝ) * (cMax + |Real.log cLow|) + 1
  have hB_μ_pos : 0 < B_μ := by
    have : 0 ≤ cMax + |Real.log cLow| + |Real.log C_cov| + ρ +
      (d : ℝ) * (cMax + |Real.log cLow|) := by positivity
    linarith
  let U_bound : ℕ := Nat.ceil (B_μ / η) + 1
  let Q_k : ℝ := max 1 (Nat.choose (d - 1) (m' - 1) * |Real.log C_cov| / (γ / 4) + 1)
  have hQ_k : 1 ≤ Q_k := le_max_left _ _
  let gridBox : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(U_bound : ℤ)) (U_bound : ℤ)
  let params : Finset (Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ gridBox)
  let c2_comp : Fin N → ℝ := fun I => compoundProfile m' c2 (σ_coord I)
  let c3_comp : Fin N → ℝ := fun I => compoundProfile m' c3 (σ_coord I)
  have hc2_comp : ∀ I, c2_comp I ≤ 0 := fun I => compoundProfile_nonpos m' hc2 (σ_coord I)
  have hc3_comp : ∀ I, c3_comp I ≤ 0 := fun I => compoundProfile_nonpos m' hc3 (σ_coord I)
  let cInf_grid := cInfGrid σ_coord cInf η γ
  let S_for_param :
      Equiv.Perm (Fin N) × (Fin N ≃ MultiIndex d m') × (Fin d → ℤ) →
      Finset (Submodule ℚ (Fin d → ℚ)) := fun p =>
    if hsum_p : (∑ I, cInf_grid p I) + (∑ I, c2_comp I) + (∑ I, c3_comp I) < 0 then
      let S_H := (hHF hN_ge2 A_comp hA_comp (cInf_grid p) c2_comp c3_comp
        hc2_comp hc3_comp hsum_p hC_hyper).choose
      S_H.image (recoverFromHyperplane hk'_lt σ_coord)
    else ∅
  let S_k : Finset (Submodule ℚ (Fin d → ℚ)) := params.biUnion S_for_param
  refine ⟨Q_k, S_k, hQ_k, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_biUnion.mp hW with ⟨p, _, hpW⟩
    dsimp [S_for_param] at hpW
    split_ifs at hpW with hsum_p
    · rcases Finset.mem_image.mp hpW with ⟨H_fin, hH_mem, rfl⟩
      have hH_spec := (hHF hN_ge2 A_comp hA_comp (cInf_grid p) c2_comp c3_comp
        hc2_comp hc3_comp hsum_p hC_hyper).choose_spec.1 H_fin hH_mem
      exact recoverFromHyperplane_ne_top hk'_lt σ_coord hH_spec
    · simp at hpW
  · intro q hq hgap_ratio hgap_lb x hx_mem hx_box
    have hq_ge1 : 1 ≤ q := le_trans hQ_k hq
    have hq_pos : 0 < q := by linarith
    let Bq := BqMat A cInf c2 c3 q
    have hBq : IsUnit Bq.det := isUnit_det_BqMat A hA cInf c2 c3 q
    obtain ⟨Z, hZ, hh_mem, hh_li, hh_norm, hx_span⟩ :=
      lll_davenport_with_norms hd A hA cInf c2 c3 q k hgap_lb
    let h : Fin d → (Fin d → ℤ) := fun i => DqInt c2 c3 q *ᵥ (Z i)
    have : NeZero d := ⟨by omega⟩
    let J_max : MultiIndex d m' := compPrefixIndex d k' hk'_lt.le
    let R_raw : MultiIndex d m' → ℝ :=
      fun J => C_R * ∏ a : Fin m', succMin Bq (J.1 a)
    have hR_raw_pos : ∀ J, 0 < R_raw J := fun J =>
      mul_pos hC_R_pos (Finset.prod_pos fun a _ =>
        lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
          (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le (J.1 a))))
    have hR_raw_max : ∀ J, R_raw J ≤ R_raw J_max := by
      intro J
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun a _ =>
        succMin_nonneg Bq (J.1 a)) fun a _ =>
        succMin_mono Bq hBq (multiIndex_le_compPrefixIndex hk'_lt J a)) hC_R_pos.le
    obtain ⟨τ, hτ_last, hτ_mono⟩ := exists_sorted_equiv_with_last (by omega : 1 ≤ N)
      rfl R_raw J_max hR_raw_max
    let v_raw : MultiIndex d m' → (MultiIndex d m' → ℝ) := fun J =>
      Matrix.mulVec (compoundMatrix m' (TqMat A cInf q))
        (fun I => ((wedgeVec (fun b => h (J.1 b)) I : ℤ) : ℝ))
    let v : Fin N → (Fin N → ℝ) := fun b i => v_raw (τ b) (σ_coord i)
    let R : Fin N → ℝ := fun b => R_raw (τ b)
    have hR_pos : ∀ b, 0 < R b := fun b => hR_raw_pos (τ b)
    have hR_mono : Monotone R := hτ_mono
    have hsq_coord : ∀ (w : Fin N → ℝ) (i : Fin N), |w i| ≤ euclidNorm w := by
      intro w i
      have h1 : (w i) ^ 2 ≤ euclidNormSq w := by
        dsimp [euclidNormSq, dotProduct]
        simp_rw [← sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs] at h2
    have hv_bound : ∀ b, euclidNorm (v b) ≤ R b := fun b =>
      compound_euclidNorm_le σ_coord A cInf q Bq hBq h hh_norm (τ b)
    have hdet_lb : c₀ * (∏ b : Fin N, R b) ≤ |(Matrix.of v).det| := by
      have hprod_R : ∏ b : Fin N, R b =
          C_R ^ N * (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) := by
        calc ∏ b : Fin N, R b
            = ∏ J : MultiIndex d m', R_raw J :=
              Fintype.prod_equiv τ _ R_raw (fun _ => rfl)
          _ = ∏ J : MultiIndex d m', C_R * ∏ a : Fin m', succMin Bq (J.1 a) := rfl
          _ = C_R ^ N * ∏ J : MultiIndex d m', ∏ a : Fin m', succMin Bq (J.1 a) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          _ = C_R ^ N * (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) := by
              rw [prod_multiIndex_prod_eq_pow hm'_pos hm'_le _ (fun j =>
                lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                  (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le j)))]
      have hprod_succ := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
      have hprod_R_le : ∏ b : Fin N, R b ≤
          C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1) *
            Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) := by
        rw [hprod_R]
        have hpow : (∏ j : Fin d, succMin Bq j) ^ Nat.choose (d - 1) (m' - 1) ≤
            (C_cov * Real.exp (ρ * q)) ^ Nat.choose (d - 1) (m' - 1) :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => succMin_nonneg Bq j) hprod_succ _
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have h1 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hC_R_pos.le N)
        refine h1.trans_eq ?_
        ring
      have hc₀_prod_le : c₀ * (∏ b : Fin N, R b) ≤
          |((compoundMatrix m' A).det : ℝ)| *
            Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_R_le hc₀_pos.le
        refine h1.trans_eq ?_
        dsimp [c₀]
        have hden : C_R ^ N * C_cov ^ Nat.choose (d - 1) (m' - 1) ≠ 0 := by positivity
        field_simp
      have hdet_v_eq : |(Matrix.of v).det| = |(Matrix.of v_raw).det| := by
        let π₀ : Equiv.Perm (Fin N) := τ.trans σ_coord.symm
        have hsub : Matrix.of v =
            ((Matrix.of v_raw).reindex σ_coord.symm σ_coord.symm).submatrix π₀ id := by
          ext b i; simp [v, π₀]
        rw [hsub, Matrix.det_permute, Matrix.det_reindex_self]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with hs | hs <;> simp [hs]
      have hdet_v_raw : |((compoundMatrix m' A).det : ℝ)| *
          Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) ≤ |(Matrix.of v_raw).det| := by
        let H_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => h j i
        have hH_eq : H_int = DqInt c2 c3 q * Zᵀ := by
          ext i j
          simp [H_int, h, DqInt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec_diagonal,
            mul_comm]
        have hV_tr : (Matrix.of v_raw)ᵀ =
            compoundMatrix m' (TqMat A cInf q) * (compoundMatrix m' H_int).map Int.cast := by
          ext I J
          simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
            v_raw, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun K _ => ?_
          congr 1
        have hTq_eq : compoundMatrix m' (TqMat A cInf q) =
            compoundMatrix m' (Matrix.diagonal (fun i => Real.exp (-cInf i * q))) *
              compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) := by
          rw [TqMat, compoundMatrix_mul]
        have hH_comp : compoundMatrix m' H_int =
            compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ := by
          rw [hH_eq, compoundMatrix_mul]
        have hZ_unit : IsUnit (Zᵀ).det := by rw [Matrix.det_transpose]; exact hZ
        have hZ_det : |((compoundMatrix m' Zᵀ).det : ℝ)| = 1 := by
          exact_mod_cast abs_det_compoundMatrix_isUnit_int Zᵀ hZ_unit
        have hA_cast : (compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ))).det =
            ((compoundMatrix m' A).det : ℝ) := by
          have hmap : compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) =
              (compoundMatrix m' A).map (Rat.cast : ℚ → ℝ) := by
            ext I J; dsimp [compoundMatrix]; rw [Rat.cast_det]; congr 1
          rw [hmap]
          simpa using ((Rat.castHom ℝ).map_det (compoundMatrix m' A)).symm
        have hH_det_cast : ((compoundMatrix m' H_int).map (Int.cast : ℤ → ℝ)).det =
            ((compoundMatrix m' (DqInt c2 c3 q)).det : ℝ) * ((compoundMatrix m' Zᵀ).det : ℝ) := by
          rw [hH_comp, show ((compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ).map
            (Int.cast : ℤ → ℝ)).det =
            ((compoundMatrix m' (DqInt c2 c3 q) * compoundMatrix m' Zᵀ).det : ℝ) from
            ((Int.castRingHom ℝ).map_det _).symm, Matrix.det_mul, Int.cast_mul]
        rw [← Matrix.det_transpose (Matrix.of v_raw), hV_tr, Matrix.det_mul, hTq_eq, Matrix.det_mul,
          hA_cast, hH_det_cast]
        rw [abs_mul, abs_mul, abs_mul, hZ_det, mul_one]
        rw [compoundMatrix_diagonal, Matrix.det_diagonal]
        dsimp [DqInt]
        rw [compoundMatrix_diagonal, Matrix.det_diagonal]
        have hexp_pos : 0 < ∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q) :=
          Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _
        have h23_pos : (0 : ℝ) <
            ((∏ I : MultiIndex d m', ∏ a : Fin m',
              ((2 : ℤ) ^ uExp c2 q (I.1 a) * (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by
          push_cast
          refine Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
            mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
        rw [abs_of_pos hexp_pos, abs_of_pos h23_pos]
        have h2_ge : ∀ i : Fin d, Real.exp (-c2 i * q) ≤ (2 : ℝ) ^ uExp c2 q i := by
          intro i
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 :=
            (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
          have hexp := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        have h3_ge : ∀ i : Fin d, Real.exp (-c3 i * q) ≤ (3 : ℝ) ^ vExp c3 q i := by
          intro i
          have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
          have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 :=
            (div_le_iff₀ hlog3).mp (Nat.le_ceil _)
          have hexp := Real.exp_le_exp.mpr hmul
          rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        have hprod_ge : Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) ≤
            (∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
            ((∏ I : MultiIndex d m', ∏ a : Fin m',
              ((2 : ℤ) ^ uExp c2 q (I.1 a) * (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by
          push_cast
          simp_rw [← Finset.prod_mul_distrib]
          have hexp_eq : Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q) =
              ∏ I : MultiIndex d m', ∏ a : Fin m',
                Real.exp (-(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q) := by
            simp_rw [← Real.exp_sum]
            congr 1
            have hsum_cp := sum_compoundProfile hm'_pos hm'_le (fun i => -(cInf i + c2 i + c3 i))
            have hsum_neg : ∑ i : Fin d, -(cInf i + c2 i + c3 i) = ρ := by
              rw [Finset.sum_neg_distrib, hsum, neg_neg]
            rw [hsum_neg] at hsum_cp
            have hsum_mul : ∑ I : MultiIndex d m', ∑ a : Fin m',
                -(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q =
                (∑ I : MultiIndex d m', compoundProfile m' (fun i => -(cInf i + c2 i + c3 i)) I) *
                  q := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun I _ => ?_
              dsimp [compoundProfile]; rw [Finset.sum_mul]
            rw [hsum_mul, hsum_cp]
          rw [hexp_eq]
          refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ =>
            (Real.exp_pos _).le) fun I _ => Finset.prod_le_prod (fun _ _ =>
            (Real.exp_pos _).le) fun a _ => ?_
          rw [show -(cInf (I.1 a) + c2 (I.1 a) + c3 (I.1 a)) * q =
            -cInf (I.1 a) * q + (-c2 (I.1 a) * q + -c3 (I.1 a) * q) by ring, Real.exp_add,
            Real.exp_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (h2_ge _) (h3_ge _) (Real.exp_pos _).le
            (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le
        calc |((compoundMatrix m' A).det : ℝ)| *
              Real.exp ((Nat.choose (d - 1) (m' - 1) : ℝ) * ρ * q)
            ≤ |((compoundMatrix m' A).det : ℝ)| *
                ((∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
                ((∏ I : MultiIndex d m', ∏ a : Fin m',
                  ((2 : ℤ) ^ uExp c2 q (I.1 a) *
                    (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_ge (abs_nonneg _)
          _ = (∏ I : MultiIndex d m', ∏ a : Fin m', Real.exp (-cInf (I.1 a) * q)) *
                |((compoundMatrix m' A).det : ℝ)| *
                ((∏ I : MultiIndex d m', ∏ a : Fin m',
                  ((2 : ℤ) ^ uExp c2 q (I.1 a) *
                    (3 : ℤ) ^ vExp c3 q (I.1 a)) : ℤ) : ℝ) := by ring
      rw [hdet_v_eq]
      exact hc₀_prod_le.trans hdet_v_raw
    -- Apply Davenport's lemma in `ℝ^N`.
    obtain ⟨π, w, c_int, hw_eq, hw_bound⟩ :=
      davenport_rounding (by omega : 1 ≤ N) v R hR_pos hR_mono
        (fun b i => (hsq_coord (v b) i).trans (hv_bound b)) hc₀_pos hdet_lb
    let y_int : Fin N → (Fin N → ℤ) := fun b I => wedgeVec (fun a => h ((τ b).1 a)) (σ_coord I)
    let z_vec : Fin (N - 1) → (Fin N → ℤ) := fun b => intRoundVec y_int c_int b.val
    have hz_w : ∀ b : Fin N, ∀ I : Fin N,
        ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
          fun K => (intRoundVec y_int c_int b.val K : ℝ)) I = w b I := by
      intro b
      rcases b with ⟨bval, hbval⟩
      induction bval using Nat.strong_induction_on with
      | h bval ih =>
        intro I
        have hstep := intRoundVec_eq y_int c_int ⟨bval, hbval⟩
        have hw_s := hw_eq ⟨bval, hbval⟩
        have hcast_eq : (fun K : Fin N => (intRoundVec y_int c_int bval K : ℝ)) =
            (fun K => (y_int ⟨bval, hbval⟩ K : ℝ)) -
            ∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
              (c_int a ⟨bval, hbval⟩ : ℝ) •
                (fun K => (intRoundVec y_int c_int a.val K : ℝ)) := by
          ext K; have := congrFun hstep K; simp [this]
        rw [hcast_eq, Matrix.mulVec_sub, Matrix.mulVec_sum]
        have hy_s : ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
            fun K => (y_int ⟨bval, hbval⟩ K : ℝ)) I = v ⟨bval, hbval⟩ I := by
          simp only [v, v_raw, y_int, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm]
          exact Fintype.sum_equiv σ_coord _ _ (fun _ => rfl)
        have hsum_s : (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
            ((compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm *ᵥ
              ((c_int a ⟨bval, hbval⟩ : ℝ) •
                fun K => (intRoundVec y_int c_int a.val K : ℝ)))) I =
            (∑ a ∈ Finset.univ.filter (fun a : Fin N => a < ⟨bval, hbval⟩),
              (c_int a ⟨bval, hbval⟩ : ℝ) • w a) I := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hal : a.val < bval := (Finset.mem_filter.mp ha).2
          have h_ih := ih a.val hal a.isLt I
          dsimp only at h_ih
          rw [h_ih]
        rw [Pi.sub_apply, hy_s, hsum_s]
        have h1 := congrFun hw_s I
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_filter] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact h1.symm
    have hz_li : LinearIndependent ℚ (fun b : Fin (N - 1) => fun I => (z_vec b I : ℚ)) := by
      let H_q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (h j i : ℚ)
      have hH_det : H_q.det ≠ 0 := by
        intro hdet0
        have hdep := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
        rcases hdep with ⟨u, hu_ne, hu_eq⟩
        have hsum0 : ∑ j : Fin d, u j • (fun i => (h j i : ℚ)) = 0 := by
          ext i
          have := congrFun hu_eq i
          simpa [H_q, Matrix.mulVec, dotProduct, mul_comm] using this
        have hu_zero := (Fintype.linearIndependent_iff.mp hh_li) u hsum0
        exact hu_ne (funext hu_zero)
      have hcomp_det : (compoundMatrix m' H_q).det ≠ 0 :=
        IsUnit.ne_zero (compoundMatrix_isUnit_det m' H_q (isUnit_iff_ne_zero.mpr hH_det))
      have hY_li : LinearIndependent ℚ (fun b : Fin N => fun I => (y_int b I : ℚ)) := by
        let M_y : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun b I => (y_int b I : ℚ)
        have hM_tr : M_yᵀ = (compoundMatrix m' H_q).submatrix σ_coord τ := by
          ext I b
          simp only [M_y, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
            y_int, compoundMatrix, H_q]
          unfold wedgeVec
          rw [Int.cast_det]
          congr 1
        have hM_det : M_y.det ≠ 0 := by
          let π₀ : Equiv.Perm (Fin N) := τ.trans σ_coord.symm
          have hsub : M_yᵀ =
              ((compoundMatrix m' H_q).reindex σ_coord.symm σ_coord.symm).submatrix id π₀ := by
            rw [hM_tr]; ext I b; simp [π₀]
          rw [← Matrix.det_transpose M_y, hsub]
          have htr : (((compoundMatrix m' H_q).reindex σ_coord.symm σ_coord.symm).submatrix
              id π₀).det =
              (Equiv.Perm.sign π₀ : ℚ) * (compoundMatrix m' H_q).det := by
            rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
              Matrix.det_transpose, Matrix.det_reindex_self]
          rw [htr]
          have hsign : (Equiv.Perm.sign π₀ : ℚ) ≠ 0 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with hs | hs <;> simp [hs]
          exact mul_ne_zero hsign hcomp_det
        exact Matrix.linearIndependent_rows_of_det_ne_zero hM_det
      refine linearIndependent_intRoundVec y_int c_int (N - 1) (by omega) ?_
      exact hY_li.comp (fun b : Fin (N - 1) => (⟨b.val, by omega⟩ : Fin N))
        (fun a b hab => Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab))
    have hh_padic : ∀ (p : ℕ) [Fact p.Prime] (cp : Fin d → ℝ),
        (∀ i, cp i ≤ 0) →
        (∀ j i, (padicNorm p (h j i : ℚ) : ℝ) ≤ Real.exp (cp i * q)) →
        ∀ b : Fin (N - 1), ∀ I : Fin N,
          (padicNorm p (z_vec b I : ℚ) : ℝ) ≤
            C_hyper * Real.exp (compoundProfile m' cp (σ_coord I) * q) := by
      intro p _ cp _ hhp b I
      have hy_p : ∀ a : Fin N, (padicNorm p (y_int a I : ℚ) : ℝ) ≤
          Real.exp (compoundProfile m' cp (σ_coord I) * q) := by
        intro a
        have hcast : (y_int a I : ℚ) =
            wedgeVec (fun r s => (h ((τ a).1 r) s : ℚ)) (σ_coord I) := by
          simp [y_int, wedgeVec_int_cast]
        rw [hcast]
        have h1 := padicNorm_wedgeVec_exp p (fun r s => (h ((τ a).1 r) s : ℚ)) cp q
          (fun _ => 1) (fun _ => zero_le_one) (fun r s => by simpa using hhp ((τ a).1 r) s)
          (σ_coord I)
        simpa using h1
      have h1 := padicNorm_intRoundVec_le p y_int c_int I
        (Real.exp (compoundProfile m' cp (σ_coord I) * q)) (Real.exp_pos _).le hy_p b.val
        (by omega)
      calc (padicNorm p (z_vec b I : ℚ) : ℝ)
          ≤ Real.exp (compoundProfile m' cp (σ_coord I) * q) := h1
        _ = 1 * Real.exp (compoundProfile m' cp (σ_coord I) * q) := (one_mul _).symm
        _ ≤ C_hyper * Real.exp (compoundProfile m' cp (σ_coord I) * q) :=
            mul_le_mul_of_nonneg_right hC_hyper (Real.exp_pos _).le
    have hz_2 : ∀ b : Fin (N - 1), ∀ I : Fin N,
        (padicNorm 2 (z_vec b I : ℚ) : ℝ) ≤ C_hyper * Real.exp (c2_comp I * q) := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine hh_padic 2 c2 hc2 (fun j i => ?_)
      have hdvd : (2 : ℤ) ^ uExp c2 q i ∣ h j i := dvd_trans (dvd_mul_right _ _) (hh_mem j i)
      rcases hdvd with ⟨t, ht⟩
      by_cases h0 : h j i = 0
      · simp [h0]; exact (Real.exp_pos _).le
      · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hmul : -c2 i * q ≤ (uExp c2 q i : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
        have hexp : (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) ≤ Real.exp (c2 i * q) := by
          rw [← Real.rpow_intCast (2 : ℝ) (-(uExp c2 q i : ℤ)),
            Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          simp only [Int.cast_neg, Int.cast_natCast]
          linarith
        have hpn : (padicNorm 2 (h j i : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) := by
          rw [ht]
          push_cast
          rw [padicNorm.mul]
          have h2p : (padicNorm 2 ((2 : ℚ) ^ uExp c2 q i) : ℝ) =
              (2 : ℝ) ^ (-(uExp c2 q i : ℤ)) := by
            have hz : (2 : ℚ) ^ uExp c2 q i ≠ 0 := pow_ne_zero _ (by norm_num)
            have hvp : padicValRat 2 ((2 : ℚ) ^ uExp c2 q i) = (uExp c2 q i : ℤ) := by
              rw [show (2 : ℚ) ^ uExp c2 q i = ((2 ^ uExp c2 q i : ℕ) : ℚ) by push_cast; rfl,
                padicValRat.of_nat, padicValNat.prime_pow]
            rw [padicNorm.eq_zpow_of_nonzero hz, hvp]
            push_cast; simp
          have ht_le : (padicNorm 2 (t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int t
          push_cast
          rw [h2p]
          exact mul_le_of_le_one_right (by positivity) ht_le
        exact hpn.trans hexp
    have hz_3 : ∀ b : Fin (N - 1), ∀ I : Fin N,
        (padicNorm 3 (z_vec b I : ℚ) : ℝ) ≤ C_hyper * Real.exp (c3_comp I * q) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine hh_padic 3 c3 hc3 (fun j i => ?_)
      have hdvd : (3 : ℤ) ^ vExp c3 q i ∣ h j i := dvd_trans (dvd_mul_left _ _) (hh_mem j i)
      rcases hdvd with ⟨t, ht⟩
      by_cases h0 : h j i = 0
      · simp [h0]; exact (Real.exp_pos _).le
      · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have hmul : -c3 i * q ≤ (vExp c3 q i : ℝ) * Real.log 3 :=
          (div_le_iff₀ hlog3).mp (Nat.le_ceil _)
        have hexp : (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) ≤ Real.exp (c3 i * q) := by
          rw [← Real.rpow_intCast (3 : ℝ) (-(vExp c3 q i : ℤ)),
            Real.rpow_def_of_pos (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          simp only [Int.cast_neg, Int.cast_natCast]
          linarith
        have hpn : (padicNorm 3 (h j i : ℚ) : ℝ) ≤ (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) := by
          rw [ht]; push_cast; rw [padicNorm.mul]
          have h3p : (padicNorm 3 ((3 : ℚ) ^ vExp c3 q i) : ℝ) =
              (3 : ℝ) ^ (-(vExp c3 q i : ℤ)) := by
            have hz : (3 : ℚ) ^ vExp c3 q i ≠ 0 := pow_ne_zero _ (by norm_num)
            have hvp : padicValRat 3 ((3 : ℚ) ^ vExp c3 q i) = (vExp c3 q i : ℤ) := by
              rw [show (3 : ℚ) ^ vExp c3 q i = ((3 ^ vExp c3 q i : ℕ) : ℚ) by push_cast; rfl,
                padicValRat.of_nat, padicValNat.prime_pow]
            rw [padicNorm.eq_zpow_of_nonzero hz, hvp]
            push_cast; simp
          have ht_le : (padicNorm 3 (t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int t
          push_cast; rw [h3p]
          exact mul_le_of_le_one_right (by positivity) ht_le
        exact hpn.trans hexp
    let μ : Fin d → ℝ := fun j => (1 / q) * Real.log (succMin Bq j)
    have hμ_lb : ∀ j : Fin d, -(cMax + |Real.log cLow|) ≤ μ j := by
      intro j
      have h1 : cLow * Real.exp (-cMax * q) ≤ succMin Bq j :=
        (hsucc_zero q hq_pos.le).trans (succMin_mono Bq hBq (Fin.zero_le j))
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hcLow_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hlog_cLow : -|Real.log cLow| ≤ Real.log cLow := neg_abs_le _
      have h2 : -(cMax + |Real.log cLow|) * q ≤ Real.log (succMin Bq j) := by
        have hq1 : |Real.log cLow| ≤ |Real.log cLow| * q :=
          le_mul_of_one_le_right (abs_nonneg _) hq_ge1
        linarith
      dsimp [μ]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
      exact h2
    have hμ_ub : ∀ j : Fin d, μ j ≤ |Real.log C_cov| + ρ + (d : ℝ) * (cMax + |Real.log cLow|) := by
      intro j
      have hsucc_pos : ∀ r : Fin d, 0 < succMin Bq r := fun r =>
        lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
          (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le r))
      have hprod_le := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
      have hlog_prod := Real.log_le_log (Finset.prod_pos fun r _ => hsucc_pos r) hprod_le
      have hlog_sum : Real.log (∏ r : Fin d, succMin Bq r) =
          ∑ r : Fin d, Real.log (succMin Bq r) :=
        Real.log_prod (fun r _ => (hsucc_pos r).ne')
      rw [hlog_sum, Real.log_mul hC_cov_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_prod
      have hsum_μ : ∑ r : Fin d, μ r ≤ ρ + |Real.log C_cov| := by
        have h1 : ∑ r : Fin d, μ r = (1 / q) * ∑ r : Fin d, Real.log (succMin Bq r) := by
          dsimp [μ]; rw [Finset.mul_sum]
        rw [h1, one_div, inv_mul_eq_div, div_le_iff₀ hq_pos]
        have hlogC : Real.log C_cov ≤ |Real.log C_cov| := le_abs_self _
        have hq1 : |Real.log C_cov| ≤ |Real.log C_cov| * q :=
          le_mul_of_one_le_right (abs_nonneg _) hq_ge1
        linarith
      have hμ_split : μ j = (∑ r : Fin d, μ r) - ∑ r ∈ Finset.univ.erase j, μ r := by
        rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ j)]; ring
      rw [hμ_split]
      have herase_lb : -((d : ℝ) * (cMax + |Real.log cLow|)) ≤
          ∑ r ∈ Finset.univ.erase j, μ r := by
        have h1 : ∑ r ∈ Finset.univ.erase j, -(cMax + |Real.log cLow|) ≤
            ∑ r ∈ Finset.univ.erase j, μ r :=
          Finset.sum_le_sum fun r _ => hμ_lb r
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at h1
        have hle_d : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
        have hnn : 0 ≤ cMax + |Real.log cLow| := add_nonneg hcMax_nn (abs_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right hle_d hnn
        calc -((d : ℝ) * (cMax + |Real.log cLow|))
            ≤ -(((d - 1 : ℕ) : ℝ) * (cMax + |Real.log cLow|)) := neg_le_neg hmul
          _ = ((d - 1 : ℕ) : ℝ) * -(cMax + |Real.log cLow|) := by ring
          _ ≤ ∑ r ∈ Finset.univ.erase j, μ r := h1
      linarith only [hμ_split, hsum_μ, herase_lb]
    have hμ_abs : ∀ j : Fin d, |μ j| ≤ B_μ := by
      intro j
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have := hμ_lb j
        have hd_nn : 0 ≤ (d : ℝ) * (cMax + |Real.log cLow|) :=
          mul_nonneg (Nat.cast_nonneg d) (add_nonneg hcMax_nn (abs_nonneg _))
        dsimp [B_μ]
        linarith only [this, hd_nn, abs_nonneg (Real.log C_cov), hρ]
      · have := hμ_ub j
        dsimp [B_μ]
        linarith only [this, hcMax_nn, abs_nonneg (Real.log cLow)]
    let u : Fin d → ℤ := fun j => Int.ceil (μ j / η)
    have hu_mem : u ∈ gridBox := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hdiv : |μ j / η| ≤ B_μ / η := by
        rw [abs_div, abs_of_pos hη_pos]
        exact div_le_div_of_nonneg_right (hμ_abs j) hη_pos.le
      have hu_le : (u j : ℝ) < B_μ / η + 1 := by
        have h1 : (u j : ℝ) < μ j / η + 1 := Int.ceil_lt_add_one _
        have h2 : μ j / η ≤ B_μ / η := (abs_le.mp hdiv).2
        linarith
      have hu_ge : -(B_μ / η) ≤ (u j : ℝ) := by
        have h1 : μ j / η ≤ (u j : ℝ) := Int.le_ceil _
        have h2 : -(B_μ / η) ≤ μ j / η := (abs_le.mp hdiv).1
        linarith
      have hU : B_μ / η + 1 ≤ (U_bound : ℝ) := by
        dsimp [U_bound]; push_cast; linarith [Nat.le_ceil (B_μ / η)]
      exact ⟨by exact_mod_cast (by linarith : -(U_bound : ℝ) ≤ (u j : ℝ)),
        by exact_mod_cast (by linarith : (u j : ℝ) ≤ (U_bound : ℝ))⟩
    let p₀ := (π, τ, u)
    have hp₀_mem : p₀ ∈ params := Finset.mk_mem_product (Finset.mem_univ _)
      (Finset.mk_mem_product (Finset.mem_univ _) hu_mem)
    have hz_inf : ∀ b : Fin (N - 1), ∀ I : Fin N,
        |∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ)| ≤
          C_hyper * Real.exp (cInf_grid p₀ I * q) := by
      intro b I
      let i : Fin N := π.symm I
      have hI_eq : I = π i := (Equiv.apply_symm_apply π I).symm
      have hTq_diag : compoundMatrix m' (TqMat A cInf q) =
          Matrix.diagonal (fun J : MultiIndex d m' => Real.exp (-compoundProfile m' cInf J * q)) *
            compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) := by
        rw [TqMat, compoundMatrix_mul, compoundMatrix_diagonal]
        congr 1; ext J
        simp only [compoundProfile, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
          Real.exp_sum]
      have hA_map : compoundMatrix m' (A.map (Rat.cast : ℚ → ℝ)) =
          (compoundMatrix m' A).map (Rat.cast : ℚ → ℝ) := by
        ext J K; dsimp [compoundMatrix]; rw [Rat.cast_det]; congr 1
      have hmul_rel : ∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ) =
          Real.exp (compoundProfile m' cInf (σ_coord I) * q) * w ⟨b.val, by omega⟩ (π i) := by
        rw [← hI_eq, ← hz_w ⟨b.val, by omega⟩ I]
        have hcomp_re : (compoundMatrix m' (TqMat A cInf q)).reindex σ_coord.symm σ_coord.symm =
            Matrix.diagonal (fun J : Fin N =>
              Real.exp (-compoundProfile m' cInf (σ_coord J) * q)) *
              A_comp.map (Rat.cast : ℚ → ℝ) := by
          rw [hTq_diag, hA_map]
          ext J K
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, A_comp, Matrix.map_apply]
        rw [hcomp_re, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        have hsum_eq : (A_comp.map (Rat.cast : ℚ → ℝ) *ᵥ fun K => (z_vec b K : ℝ)) I =
            ∑ K : Fin N, (A_comp I K : ℝ) * (z_vec b K : ℝ) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [hsum_eq, ← mul_assoc, ← Real.exp_add,
          show compoundProfile m' cInf (σ_coord I) * q +
            -compoundProfile m' cInf (σ_coord I) * q = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hmul_rel, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hw_b := hw_bound ⟨b.val, by omega⟩ i
      have hmin_le : min (R ⟨b.val, by omega⟩) (R i) ≤
          C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a) -
            (if i.val = N - 1 then γ else 0)) * q) := by
        by_cases hi_last : i.val = N - 1
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext hi_last
          have hτi : τ i = J_max := by rw [hi_eq, hτ_last]
          have hb_lt : b.val < N - 1 := b.isLt
          have hb_ne : (⟨b.val, by omega⟩ : Fin N) ≠ i := by
            intro h_eq; rw [hi_eq] at h_eq
            have hv : b.val = N - 1 := congrArg Fin.val h_eq
            omega
          have hτb_ne : τ ⟨b.val, by omega⟩ ≠ J_max := by
            rw [← hτi]; exact τ.injective.ne hb_ne
          have hzero_lt :=
            multiIndex_ne_compPrefixIndex_zero hk'_lt (τ ⟨b.val, by omega⟩) hτb_ne
          have h0_le : succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) ≤
              Real.exp (-γ * q) * succMin Bq (J_max.1 ⟨0, by omega⟩) := by
            have hle_k : succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) ≤
                succMin Bq ⟨k.val, by omega⟩ :=
              succMin_mono Bq hBq (show (τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩ ≤ ⟨k.val, by omega⟩
                by change ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩).val ≤ k.val; omega)
            have hk_lt : succMin Bq ⟨k.val, by omega⟩ <
                Real.exp (-γ * q) * succMin Bq ⟨k.val + 1, by omega⟩ := by
              have hpos0 : 0 < succMin Bq ⟨k.val, by omega⟩ :=
                lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                  (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
              have h1 := (lt_div_iff₀ hpos0).mp hgap_ratio
              have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-γ * q))
              rw [← mul_assoc, ← Real.exp_add, show -γ * q + γ * q = 0 by ring, Real.exp_zero,
                one_mul] at h2
              exact h2
            have hJ0 : J_max.1 ⟨0, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
              ext; simp [J_max, compPrefixIndex, k']
            rw [hJ0]
            exact hle_k.trans hk_lt.le
          have hR_b_le : R ⟨b.val, by omega⟩ ≤ Real.exp (-γ * q) * R i := by
            dsimp [R, R_raw]
            rw [hτi]
            have hprod_le : ∏ a : Fin m', succMin Bq ((τ ⟨b.val, by omega⟩).1 a) ≤
                Real.exp (-γ * q) * ∏ a : Fin m', succMin Bq (J_max.1 a) := by
              have ha0 : (⟨0, by omega⟩ : Fin m') ∈ Finset.univ := Finset.mem_univ _
              rw [← Finset.mul_prod_erase Finset.univ _ ha0,
                ← Finset.mul_prod_erase Finset.univ (fun a => succMin Bq (J_max.1 a)) ha0]
              have hrest : ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩,
                  succMin Bq ((τ ⟨b.val, by omega⟩).1 a) ≤
                  ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a) :=
                Finset.prod_le_prod (fun a _ => succMin_nonneg Bq _) fun a _ =>
                  succMin_mono Bq hBq (multiIndex_le_compPrefixIndex hk'_lt _ a)
              calc succMin Bq ((τ ⟨b.val, by omega⟩).1 ⟨0, by omega⟩) *
                    ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩,
                      succMin Bq ((τ ⟨b.val, by omega⟩).1 a)
                  ≤ (Real.exp (-γ * q) * succMin Bq (J_max.1 ⟨0, by omega⟩)) *
                      ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a) :=
                    mul_le_mul h0_le hrest (Finset.prod_nonneg fun _ _ => succMin_nonneg Bq _)
                      (mul_nonneg (Real.exp_pos _).le (succMin_nonneg Bq _))
                _ = Real.exp (-γ * q) * (succMin Bq (J_max.1 ⟨0, by omega⟩) *
                      ∏ a ∈ Finset.univ.erase ⟨0, by omega⟩, succMin Bq (J_max.1 a)) := by ring
            calc C_R * ∏ a : Fin m', succMin Bq ((τ ⟨b.val, by omega⟩).1 a)
                ≤ C_R * (Real.exp (-γ * q) * ∏ a : Fin m', succMin Bq (J_max.1 a)) :=
                  mul_le_mul_of_nonneg_left hprod_le hC_R_pos.le
              _ = Real.exp (-γ * q) * (C_R * ∏ a : Fin m', succMin Bq (J_max.1 a)) := by ring
          have hRi_eq : R i = C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a)) * q) := by
            change C_R * ∏ a : Fin m', succMin Bq ((τ i).1 a) = _
            rw [Finset.sum_mul, Real.exp_sum]
            refine congrArg (C_R * ·) (Finset.prod_congr rfl fun a _ => ?_)
            have hpos : 0 < succMin Bq ((τ i).1 a) :=
              lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
            have hq_ne : q ≠ 0 := hq_pos.ne'
            change succMin Bq ((τ i).1 a) =
              Real.exp ((1 / q * Real.log (succMin Bq ((τ i).1 a))) * q)
            rw [show (1 / q * Real.log (succMin Bq ((τ i).1 a))) * q =
              Real.log (succMin Bq ((τ i).1 a)) by field_simp, Real.exp_log hpos]
          refine (min_le_left _ _).trans (hR_b_le.trans (le_of_eq ?_))
          rw [hRi_eq, if_pos hi_last, mul_left_comm, ← Real.exp_add,
            show -γ * q + (∑ a : Fin m', μ ((τ i).1 a)) * q =
              (∑ a : Fin m', μ ((τ i).1 a) - γ) * q by ring]
        · have hRi_eq : R i = C_R * Real.exp ((∑ a : Fin m', μ ((τ i).1 a)) * q) := by
            change C_R * ∏ a : Fin m', succMin Bq ((τ i).1 a) = _
            rw [Finset.sum_mul, Real.exp_sum]
            refine congrArg (C_R * ·) (Finset.prod_congr rfl fun a _ => ?_)
            have hpos : 0 < succMin Bq ((τ i).1 a) :=
              lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
                (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le _))
            have hq_ne : q ≠ 0 := hq_pos.ne'
            change succMin Bq ((τ i).1 a) =
              Real.exp ((1 / q * Real.log (succMin Bq ((τ i).1 a))) * q)
            rw [show (1 / q * Real.log (succMin Bq ((τ i).1 a))) * q =
              Real.log (succMin Bq ((τ i).1 a)) by field_simp, Real.exp_log hpos]
          refine (min_le_right _ _).trans ?_
          rw [hRi_eq, if_neg hi_last, sub_zero]
      have hμ_le_u : ∑ a : Fin m', μ ((τ i).1 a) ≤
          ∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := Int.le_ceil (μ ((τ i).1 a) / η)
        exact (div_le_iff₀ hη_pos).mp this
      have hexp_le : Real.exp ((∑ a : Fin m', μ ((τ i).1 a) -
            (if i.val = N - 1 then γ else 0)) * q) ≤
          Real.exp ((∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η -
            (if i.val = N - 1 then γ else 0)) * q) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_right hμ_le_u _) hq_pos.le)
      calc Real.exp (compoundProfile m' cInf (σ_coord I) * q) * |w ⟨b.val, by omega⟩ (π i)|
          ≤ Real.exp (compoundProfile m' cInf (σ_coord I) * q) *
              (C_dav * min (R ⟨b.val, by omega⟩) (R i)) :=
            mul_le_mul_of_nonneg_left hw_b (Real.exp_pos _).le
        _ ≤ Real.exp (compoundProfile m' cInf (σ_coord I) * q) *
              (C_dav * (C_R * Real.exp ((∑ a : Fin m', (u ((τ i).1 a) : ℝ) * η -
                (if i.val = N - 1 then γ else 0)) * q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin_le.trans
              (mul_le_mul_of_nonneg_left hexp_le hC_R_pos.le))
              (le_trans zero_le_one (one_le_davenportRecConst N hc₀_pos N))) (Real.exp_pos _).le
        _ = (C_dav * C_R) * Real.exp (cInf_grid p₀ I * q) := by
            have hi_eq : (Equiv.symm π) I = i := rfl
            dsimp [cInf_grid, cInfGrid, p₀]
            rw [hi_eq, ← mul_assoc C_dav C_R, mul_left_comm, ← Real.exp_add, ← add_mul,
              ← add_sub_assoc]
        _ ≤ C_hyper * Real.exp (cInf_grid p₀ I * q) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hsum_p₀ : (∑ I : Fin N, cInf_grid p₀ I) + (∑ I : Fin N, c2_comp I) +
        (∑ I : Fin N, c3_comp I) < 0 := by
      have h_sum_μ : ∑ j : Fin d, μ j ≤ ρ + |Real.log C_cov| / q := by
        have hsucc_pos : ∀ r : Fin d, 0 < succMin Bq r := fun r =>
          lt_of_lt_of_le (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _))
            (hsucc_zero q hq_pos.le)) (succMin_mono Bq hBq (Fin.zero_le r))
        have hprod_le := prod_succMin_BqMat_le A hA cInf c2 c3 hc2 hc3 ρ hsum hq_pos.le
        have hlog_prod := Real.log_le_log (Finset.prod_pos fun r _ => hsucc_pos r) hprod_le
        have hlog_sum : Real.log (∏ r : Fin d, succMin Bq r) =
            ∑ r : Fin d, Real.log (succMin Bq r) :=
          Real.log_prod (fun r _ => (hsucc_pos r).ne')
        rw [hlog_sum, Real.log_mul hC_cov_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_prod
        have h1 : ∑ r : Fin d, μ r = (1 / q) * ∑ r : Fin d, Real.log (succMin Bq r) := by
          dsimp [μ]; rw [Finset.mul_sum]
        rw [h1, one_div, inv_mul_eq_div, div_le_iff₀ hq_pos]
        have hlogC : Real.log C_cov ≤ |Real.log C_cov| := le_abs_self _
        have hdiv : |Real.log C_cov| / q * q = |Real.log C_cov| := div_mul_cancel₀ _ hq_pos.ne'
        linarith only [hlog_prod, hlogC, hdiv]
      have h_logC_q : (Nat.choose (d - 1) (m' - 1) : ℝ) * (|Real.log C_cov| / q) ≤ γ / 4 := by
        have hq_Qk : (Nat.choose (d - 1) (m' - 1) : ℝ) * |Real.log C_cov| / (γ / 4) ≤ q :=
          le_trans (le_add_of_nonneg_right zero_le_one) ((le_max_right (1 : ℝ) _).trans hq)
        have h1 : (Nat.choose (d - 1) (m' - 1) : ℝ) * |Real.log C_cov| ≤ (γ / 4) * q := by
          have h0 := (div_le_iff₀ (div_pos hγ_pos (by norm_num))).mp hq_Qk
          rwa [mul_comm q] at h0
        rw [← mul_div_assoc, div_le_iff₀ hq_pos]
        exact h1
      exact sum_cInf_grid_lt_zero hm'_pos hm'_le hN_ge2 rfl σ_coord cInf c2 c3 ρ γ η C_cov q
        hγ_pos hη_pos rfl hsum π τ u μ (fun _ => rfl) h_sum_μ h_logC_q
    have hS_H := (hHF hN_ge2 A_comp hA_comp (cInf_grid p₀) c2_comp c3_comp
      hc2_comp hc3_comp hsum_p₀ hC_hyper).choose_spec
    let S_H := (hHF hN_ge2 A_comp hA_comp (cInf_grid p₀) c2_comp c3_comp
      hc2_comp hc3_comp hsum_p₀ hC_hyper).choose
    have hH_mem : Submodule.span ℚ (Set.range (fun b : Fin (N - 1) =>
        fun I => (z_vec b I : ℚ))) ∈ S_H :=
      hS_H.2 q hq_pos.le z_vec hz_li hz_inf hz_2 hz_3
    let H_fin := Submodule.span ℚ (Set.range (fun b : Fin (N - 1) => fun I => (z_vec b I : ℚ)))
    have hH_ne : H_fin ≠ ⊤ := hS_H.1 H_fin hH_mem
    let W := recoverFromHyperplane hk'_lt σ_coord H_fin
    have hW_mem : W ∈ S_k := by
      refine Finset.mem_biUnion.mpr ⟨p₀, hp₀_mem, ?_⟩
      dsimp only [S_for_param]
      rw [dif_pos hsum_p₀]
      exact Finset.mem_image_of_mem _ hH_mem
    refine ⟨W, hW_mem, ?_⟩
    have hW_spec := recoverFromHyperplane_spec hk'_lt σ_coord hH_ne
    let h_rat : Fin d → (Fin d → ℚ) := fun j i => (h j i : ℚ)
    have hdet_hq : (Matrix.of fun i j => h_rat j i).det ≠ 0 := by
      intro hdet0
      have hdep := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rcases hdep with ⟨u, hu_ne, hu_eq⟩
      have hsum0 : ∑ j : Fin d, u j • h_rat j = 0 := by
        ext i; have := congrFun hu_eq i; simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      exact hu_ne (funext ((Fintype.linearIndependent_iff.mp hh_li) u hsum0))
    have hmem_mi : ∀ J : MultiIndex d m', J ≠ J_max →
        wedgeVec (fun b => h_rat (J.1 b)) ∈
          H_fin.map (LinearEquiv.funCongrLeft ℚ ℚ σ_coord.symm).toLinearMap := by
      intro J hJ
      let b_idx := τ.symm J
      have hb_lt : b_idx.val < N - 1 := by
        have hne : b_idx ≠ ⟨N - 1, by omega⟩ := by
          intro heq
          apply hJ
          rw [← hτ_last, ← heq]
          exact (Equiv.apply_symm_apply τ J).symm
        have hne_val : b_idx.val ≠ N - 1 := fun h => hne (Fin.ext h)
        have := b_idx.isLt
        omega
      have hy_mem : (fun I => (y_int b_idx I : ℚ)) ∈ H_fin := by
        have hspan_eq := span_intRoundVec_eq y_int c_int (N - 1) (by omega)
        have h_in : (fun I => (y_int ⟨b_idx.val, by omega⟩ I : ℚ)) ∈ H_fin := by
          dsimp [H_fin]
          rw [hspan_eq]
          exact Submodule.subset_span ⟨⟨b_idx.val, hb_lt⟩, rfl⟩
        simpa using h_in
      refine ⟨fun I => (y_int b_idx I : ℚ), hy_mem, ?_⟩
      ext K
      simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply]
      have hτb : τ b_idx = J := Equiv.apply_symm_apply τ J
      simp only [LinearMap.funLeft_apply, y_int, hτb, h_rat, wedgeVec_int_cast,
        Equiv.apply_symm_apply]
    have hpref_le := hW_spec h_rat hdet_hq hmem_mi
    have hx_in_pref : (fun r => (x r : ℚ)) ∈ Submodule.span ℚ (Set.range fun a : Fin k' =>
        h_rat (Fin.cast (Nat.add_sub_of_le hk'_lt.le) (Fin.castAdd m' a))) := by
      have hx_s := hx_span x hx_mem hx_box
      refine Submodule.span_mono ?_ hx_s
      rintro _ ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      congr 1
    exact hpref_le hx_in_pref

end MainProof

section MainTheorem

/-- **Proof of Theorem 7.1** (`Erdos1062.ThreePlaceSubspaceHypothesis`). -/
theorem threePlaceSubspaceHypothesis_proof (hHF : ∀ {n : ℕ} (_ : 2 ≤ n)
      (A : Matrix (Fin n) (Fin n) ℚ) (_ : IsUnit A.det)
      (cInf c2 c3 : Fin n → ℝ)
      (_ : ∀ i, c2 i ≤ 0) (_ : ∀ i, c3 i ≤ 0)
      (_ : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
      {C : ℝ} (_ : 1 ≤ C),
      ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
        (∀ W ∈ S, W ≠ ⊤) ∧
        ∀ (q : ℝ), 0 ≤ q →
          ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
            LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
            (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
            (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
            (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
            Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S) : ThreePlaceSubspaceHypothesis := by
  intro d hd A hA cInf c2 c3 hc2 hc3 hsum
  classical
  let ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hsum_eq : ∑ i : Fin d, (cInf i + c2 i + c3 i) = -ρ := by
    simp only [Finset.sum_add_distrib, ρ]
    ring
  obtain ⟨q₀, hq₀_nn, hgap_all⟩ := step3_succMin_gap hd A hA cInf c2 c3 hc2 hc3 ρ hρ hsum_eq
  choose Q_fn S_fn hQ_fn hS_ne hS_cov using fun k : Fin (d - 1) =>
    large_q_finset_for_k hHF hd A hA cInf c2 c3 hc2 hc3 ρ hρ hsum_eq k
  let Q_max : ℝ := max q₀ (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Q_fn)
  have hQ_max_nn : 0 ≤ Q_max := le_trans hq₀_nn (le_max_left _ _)
  obtain ⟨S_small, hS_small_ne, hS_small_cov⟩ := small_q_finset hd A hA cInf Q_max hQ_max_nn
  let S : Finset (Submodule ℚ (Fin d → ℚ)) :=
    S_small ∪ Finset.univ.biUnion S_fn
  refine ⟨S, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.mp hW with hW | hW
    · exact hS_small_ne W hW
    · rcases Finset.mem_biUnion.mp hW with ⟨k, _, hkW⟩
      exact hS_ne k W hkW
  · intro q hq x hx_inf hx_2 hx_3
    by_cases hq_le : q ≤ Q_max
    · obtain ⟨W, hW_mem, hxW⟩ := hS_small_cov q hq hq_le x hx_inf
      exact ⟨W, Finset.mem_union_left _ hW_mem, hxW⟩
    · have hq_gt : Q_max < q := not_le.mp hq_le
      have hq_ge_q₀ : q₀ ≤ q := le_trans (le_max_left _ _) hq_gt.le
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨W, hW_mem, _⟩ := hS_small_cov 0 le_rfl hQ_max_nn 0 (fun i => by simp)
        exact ⟨W, Finset.mem_union_left _ hW_mem, W.zero_mem⟩
      · have hx_mem : LambdaMem c2 c3 q x := lambdaMem_of_padicNorm_le c2 c3 q x hx_2 hx_3
        have hx_box : ∀ i : Fin d, |(TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i| ≤ 1 := by
          intro i
          have h1 : (TqMat A cInf q *ᵥ (fun j => (x j : ℝ))) i =
              Real.exp (-cInf i * q) * ∑ j, (A i j : ℝ) * (x j : ℝ) := by
            simp [TqMat, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-cInf i * q) * |∑ j, (A i j : ℝ) * (x j : ℝ)|
              ≤ Real.exp (-cInf i * q) * Real.exp (cInf i * q) :=
                mul_le_mul_of_nonneg_left (hx_inf i) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        obtain ⟨k, hgap_ratio, hgap_lb⟩ := hgap_all q hq_ge_q₀ ⟨x, hx0, hx_mem, hx_box⟩
        have hq_ge_Qk : Q_fn k ≤ q := by
          have hk_le : Q_fn k ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Q_fn :=
            Finset.le_sup' Q_fn (Finset.mem_univ k)
          exact le_trans hk_le (le_trans (le_max_right _ _) hq_gt.le)
        obtain ⟨W, hW_mem, hxW⟩ := hS_cov k q hq_ge_Qk hgap_ratio hgap_lb x hx_mem hx_box
        exact ⟨W, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hW_mem⟩),
          hxW⟩

end MainTheorem

end Erdos1062
end PortedSubspaceProof

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hHF
  exact Erdos1062.threePlaceSubspaceHypothesis_proof hHF
