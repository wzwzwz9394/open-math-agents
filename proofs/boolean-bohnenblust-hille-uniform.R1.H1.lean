import OMAReductions.R_boolean_bohnenblust_hille_uniform_R1

-- Credit: @damred

open OMA.S_boolean_bohnenblust_hille_uniform

namespace CubeBound

variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-350802.R1.H1.lean#L1194-L1230 (via LTS Wiki)
-- Dual orthogonality and inversion adapted from MathlibExt.Analysis.Fourier.BooleanCube
-- in facebookresearch/atlas-lean, commit 55a85522cae8026c3cc59509d74b845b48ffda5f.
-- Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under Apache 2.0.

theorem orthogonal (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then 2 ^ n else 0 := by
  let v (b : Bool) : ℝ := if b then -1 else 1
  have h (S : Finset (Fin n)) :
      chi S x * chi S y = ∏ i ∈ S, v (x i) * v (y i) := by
    simp only [Finset.prod_mul_distrib, chi, v]
  simp_rw [h]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hxy
  · subst y
    calc
      ∏ i : Fin n, (1 + v (x i) * v (x i)) = ∏ _i : Fin n, (2 : ℝ) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        cases hx : x i <;> norm_num [v]
      _ = 2 ^ n := by simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy, v] at hi ⊢

theorem inversion (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S, OMA.S_boolean_bohnenblust_hille_uniform.fourier f S * chi S x = f x := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc
    ∑ S, OMA.S_boolean_bohnenblust_hille_uniform.fourier f S * chi S x =
        (∑ y, f y * ∑ S, chi S y * chi S x) / 2 ^ n := by
      simp_rw [OMA.S_boolean_bohnenblust_hille_uniform.fourier, div_mul_eq_mul_div, ← Finset.sum_div,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = f x := by
      simp_rw [orthogonal, mul_ite, mul_zero]
      simp [h2]

/- Choose the overall sign from the constant coefficient. Each remaining
nonzero coefficient is a singleton, so its vertex coordinate can be chosen
independently to make its contribution have the same sign. -/
theorem linear_bound (f : (Fin n → Bool) → ℝ)
    (hd : ∀ S : Finset (Fin n), 1 < S.card → OMA.S_boolean_bohnenblust_hille_uniform.fourier f S = 0)
    (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    (∑ S, |OMA.S_boolean_bohnenblust_hille_uniform.fourier f S|) ≤ M := by
  classical
  obtain ⟨s, hs, hzero⟩ : ∃ s : ℝ, |s| = 1 ∧ |OMA.S_boolean_bohnenblust_hille_uniform.fourier f ∅| = s * OMA.S_boolean_bohnenblust_hille_uniform.fourier f ∅ := by
    by_cases h : 0 ≤ OMA.S_boolean_bohnenblust_hille_uniform.fourier f ∅
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]⟩
  let x (i : Fin n) : Bool := if s * OMA.S_boolean_bohnenblust_hille_uniform.fourier f {i} < 0 then true else false
  have align (S : Finset (Fin n)) :
      |OMA.S_boolean_bohnenblust_hille_uniform.fourier f S| = s * (OMA.S_boolean_bohnenblust_hille_uniform.fourier f S * chi S x) := by
    by_cases h : 1 < S.card
    · simp [hd S h]
    by_cases he : S = ∅
    · subst S
      simpa [chi] using hzero
    have hne : S.card ≠ 0 := fun hz => he (Finset.card_eq_zero.mp hz)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    have ha := abs_mul s (OMA.S_boolean_bohnenblust_hille_uniform.fourier f {i})
    rw [hs, one_mul] at ha
    rw [← ha, ← mul_assoc]
    by_cases hn : s * OMA.S_boolean_bohnenblust_hille_uniform.fourier f {i} < 0
    · rw [abs_of_neg hn]
      simp [chi, x, hn]
    · rw [abs_of_nonneg (le_of_not_gt hn)]
      simp [chi, x, hn]
  calc
    (∑ S, |OMA.S_boolean_bohnenblust_hille_uniform.fourier f S|) = s * f x := by
      rw [← inversion f x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => align S
    _ ≤ |s * f x| := le_abs_self _
    _ ≤ M := by rw [abs_mul, hs, one_mul]; exact hf x

theorem scale_fourier (u : ℝ) (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    OMA.S_boolean_bohnenblust_hille_uniform.fourier (fun x => u * g x) S = u * OMA.S_boolean_bohnenblust_hille_uniform.fourier g S := by
  unfold OMA.S_boolean_bohnenblust_hille_uniform.fourier
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem scale_norm (u : ℝ) (hu : 0 ≤ u) (g : (Fin n → Bool) → ℝ)
    (p : ℝ) (hp : 0 < p) :
    bhNorm (fun x => u * g x) p = u * bhNorm g p := by
  have he : (∑ S, |OMA.S_boolean_bohnenblust_hille_uniform.fourier (fun x => u * g x) S| ^ p) =
      u ^ p * ∑ S, |OMA.S_boolean_bohnenblust_hille_uniform.fourier g S| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [scale_fourier, abs_mul, abs_of_nonneg hu, Real.mul_rpow hu (abs_nonneg _)]
  have hs : 0 ≤ ∑ S, |OMA.S_boolean_bohnenblust_hille_uniform.fourier g S| ^ p :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold bhNorm
  rw [he, Real.mul_rpow (Real.rpow_nonneg hu p) hs, one_div, Real.rpow_rpow_inv hu hp.ne']

theorem transfer (d : ℕ) (f : (Fin n → Bool) → ℝ) (M C p : ℝ) (hp : 0 < p)
    (hd : ∀ S : Finset (Fin n), d < S.card → OMA.S_boolean_bohnenblust_hille_uniform.fourier f S = 0)
    (hf : ∀ x, |f x| ≤ M)
    (hunit : ∀ g : (Fin n → Bool) → ℝ,
      (∀ S : Finset (Fin n), d < S.card → OMA.S_boolean_bohnenblust_hille_uniform.fourier g S = 0) →
      (∀ x, |g x| ≤ 1) → bhNorm g p ≤ C) :
    bhNorm f p ≤ C * M := by
  have hm : 0 ≤ M := le_trans (abs_nonneg _) (hf (fun _ => false))
  let g := fun x => M⁻¹ * f x
  have hg : ∀ S : Finset (Fin n), d < S.card → OMA.S_boolean_bohnenblust_hille_uniform.fourier g S = 0 := by
    intro S h
    unfold g
    rw [scale_fourier, hd S h, mul_zero]
  have hball : ∀ x, |g x| ≤ 1 := by
    intro x
    unfold g
    rw [abs_mul, abs_inv, abs_of_nonneg hm]
    refine le_trans (mul_le_mul_of_nonneg_left (hf x) (inv_nonneg.mpr hm)) ?_
    by_cases h : M = 0
    · simp [h]
    · exact le_of_eq (inv_mul_cancel₀ h)
  have he : f = fun x => M * g x := by
    funext x
    dsimp [g]
    by_cases h : M = 0
    · have hfx := hf x
      rw [h] at hfx
      have hz := abs_eq_zero.mp (le_antisymm hfx (abs_nonneg _))
      simp [h, hz]
    · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  calc
    bhNorm f p = bhNorm (fun x => M * g x) p :=
      congrArg (fun q => bhNorm q p) he
    _ = M * bhNorm g p := scale_norm M hm g p hp
    _ ≤ M * C := mul_le_mul_of_nonneg_left (hunit g hg hball) hm
    _ = C * M := mul_comm _ _

end CubeBound

theorem OMA.solution : OMA.R_boolean_bohnenblust_hille_uniform_R1.H1 := by
  constructor
  · intro n f hd M hf
    have h := CubeBound.linear_bound f hd M hf
    norm_num [bhNorm]
    exact h
  · intro d n f M C hd _ hdeg hf hunit
    refine CubeBound.transfer d f M C _ ?_ hdeg hf hunit
    have hd0 : 0 < d := by omega
    positivity
