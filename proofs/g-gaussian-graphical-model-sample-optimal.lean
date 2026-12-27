import OMAStatements.S_g_gaussian_graphical_model_sample_optimal

section

open OMA.S_g_gaussian_graphical_model_sample_optimal Matrix

lemma ggm_qf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm A x = x ⬝ᵥ A *ᵥ x := by
  simp only [quadForm, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

def ggm_edge {n : ℕ} (i j : Fin n) (p c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun a b => (if a = b then if a = i ∨ a = j then p else 1 else 0) +
    (if a = i ∧ b = j then c else 0) + (if a = j ∧ b = i then c else 0)

theorem OMA.solution :
    type_of% @OMA.S_g_gaussian_graphical_model_sample_optimal.main := by
  refine ⟨fun n S Θ hS hΘ hST i => ?_, fun n i j κ hij hκ => ?_⟩
  · have hc : ∀ c, S *ᵥ (Θ *ᵥ c) = c := fun c => by rw [mulVec_mulVec, hST, one_mulVec]
    have hq : ∀ c, quadForm S (Θ *ᵥ c) = Θ *ᵥ c ⬝ᵥ c := fun c => by rw [ggm_qf, hc]
    have hpos : ∀ c, c ≠ 0 → 0 < Θ *ᵥ c ⬝ᵥ c := fun c h => by
      rw [← hq]; exact hS.2 _ fun h0 => h (by rw [← hc c, h0, mulVec_zero])
    have hd : ∀ k, 0 < Θ k k := fun k => by simpa using hpos (Pi.single k 1) (by simp)
    have hnn : ∀ v, 0 ≤ quadForm S v := fun v =>
      (eq_or_ne v 0).elim (fun h => by simp [h, quadForm]) fun h => (hS.2 v h).le
    have L : ∀ c γ β : Fin n → ℝ, (∀ a, (Θ *ᵥ c) a = (if a = i then 1 else 0) - γ a) →
        (fun a => β a - γ a) ⬝ᵥ c = 0 →
        regLoss S i β = Θ *ᵥ c ⬝ᵥ c + quadForm S fun a => β a - γ a := by
      intro c γ β h1 h2
      have e : (fun a => (if a = i then (1 : ℝ) else 0) - β a) = Θ *ᵥ c - fun a => β a - γ a := by
        ext a; rw [Pi.sub_apply, h1]; ring
      have h3 : Θ *ᵥ c ⬝ᵥ S *ᵥ (fun a => β a - γ a) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, (IsSymm.ext fun a b => hS.1 b a).eq, hc,
          dotProduct_comm, h2]
      rw [regLoss, e, ggm_qf, mulVec_sub, hc, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3,
        ← ggm_qf]
      ring
    refine ⟨hd i, ?_, fun k hk => ?_⟩
    · intro γ β hβ
      rw [L (Pi.single i (Θ i i)⁻¹) γ β (fun a => by
        by_cases h : a = i <;> simp [γ, h, hΘ a i, (hd i).ne'] <;> ring) (by simp [γ, hβ])]
      simp [(hd i).ne']
    have hii := hd i
    have hkk := hd k
    have hD : 0 < Θ i i * Θ k k - Θ i k ^ 2 := by
      have := hpos (Pi.single i (Θ k k) - Pi.single k (Θ i k)) fun h =>
        hkk.ne' (by simpa [hk.symm] using congrFun h i)
      simp [mulVec_sub, hΘ k i] at this
      nlinarith
    let c : Fin n → ℝ := Pi.single i (Θ k k / (Θ i i * Θ k k - Θ i k ^ 2)) -
      Pi.single k (Θ i k / (Θ i i * Θ k k - Θ i k ^ 2))
    let γ : Fin n → ℝ := fun a => (if a = i then 1 else 0) - (Θ *ᵥ c) a
    have hγi : γ i = 0 := by simp [γ, c, mulVec_sub]; field
    have hγk : γ k = 0 := by simp [γ, c, mulVec_sub, hk, hΘ k i]; ring
    have hL : ∀ β : Fin n → ℝ, β i = 0 → β k = 0 →
        regLoss S i β = Θ k k / (Θ i i * Θ k k - Θ i k ^ 2) + quadForm S fun a => β a - γ a :=
      fun β h1 h2 => by
        rw [L c γ β (fun a => by simp [γ]) (by simp [c, h1, h2, hγi, hγk])]
        simp [c, mulVec_sub, hΘ k i]
        field
    have hρ : partialCorr Θ i k ^ 2 = Θ i k ^ 2 / (Θ i i * Θ k k) := by
      rw [partialCorr, div_pow, neg_sq, Real.sq_sqrt (mul_pos hii hkk).le]
    have ht : 1 / (Θ i i * (1 - partialCorr Θ i k ^ 2)) = Θ k k / (Θ i i * Θ k k - Θ i k ^ 2) := by
      rw [hρ]; field
    refine ⟨by rw [hρ, div_lt_one (mul_pos hii hkk)]; linarith, fun β h1 h2 => ?_, γ, hγi, hγk,
      by rw [ht, hL γ hγi hγk]; simp [quadForm]⟩
    rw [ht, hL β h1 h2]
    exact le_add_of_nonneg_right (hnn _)
  · have h1m : 0 < 1 - κ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one κ).2 hκ)
    have hsym : ∀ p c a b, ggm_edge i j p c a b = ggm_edge i j p c b a := fun p c a b => by
      by_cases h : a = b
      · rw [h]
      simp only [ggm_edge, of_apply, h, Ne.symm h, ↓reduceIte, zero_add, and_comm, add_comm]
    have hmv : ∀ p c x a, (ggm_edge i j p c *ᵥ x) a = (if a = i ∨ a = j then p else 1) * x a +
        (if a = i then c * x j else 0) + (if a = j then c * x i else 0) := fun p c x a => by
      simp [mulVec, dotProduct, ggm_edge, add_mul, Finset.sum_add_distrib, ite_and, ite_mul]
    have hΘ : IsSPD (ggm_edge i j 1 (-κ)) := ⟨hsym 1 (-κ), fun x hx => by
      have h5 : 0 < ∑ a, x a * x a := by simpa [dotProduct] using dotProduct_star_self_pos_iff.2 hx
      have h6 : x i * x i + x j * x j ≤ ∑ a, x a * x a := (Finset.sum_pair hij).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
          mul_self_nonneg (x a))
      rw [ggm_qf]
      simp [dotProduct, hmv, mul_add, Finset.sum_add_distrib, mul_ite]
      nlinarith [mul_pos h1m h5, sq_nonneg (x i - κ * x j), sq_nonneg (x j - κ * x i),
        mul_nonneg (sq_nonneg κ) (sub_nonneg.2 h6)]⟩
    have hinv : ∀ x, ggm_edge i j 1 (-κ) *ᵥ (ggm_edge i j (1 / (1 - κ ^ 2)) (κ / (1 - κ ^ 2)) *ᵥ x)
        = x := fun x => by
      ext a
      by_cases h1 : a = i
      · simp [hmv, h1, hij, hij.symm]; field
      by_cases h2 : a = j
      · simp [hmv, h2, hij, hij.symm]; field
      simp [hmv, h1, h2]
    refine ⟨ggm_edge i j (1 / (1 - κ ^ 2)) (κ / (1 - κ ^ 2)), ggm_edge i j 1 (-κ),
      ⟨hsym _ _, fun x hx => ?_⟩, hΘ,
      mul_eq_one_comm.1 (ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, hinv, one_mulVec]),
      fun a => by by_cases h : a = i <;> simp [ggm_edge, h, hij],
      by simp [ggm_edge, hij], by simp [ggm_edge, hij.symm],
      fun a b h h' => by simp [ggm_edge, h, not_or.1 h'],
      by simp [partialCorr, ggm_edge, hij, hij.symm], ?_, ?_, ?_⟩
    · have := hΘ.2 (ggm_edge i j (1 / (1 - κ ^ 2)) (κ / (1 - κ ^ 2)) *ᵥ x) fun h0 =>
        hx (by rw [← hinv x, h0, mulVec_zero])
      rwa [ggm_qf, hinv, dotProduct_comm, ← ggm_qf] at this
    · rw [Matrix.trace, Fintype.sum_eq_add i j hij]
      · simp [ggm_edge, hij, hij.symm]; field
      · intro a h; norm_num [ggm_edge, h.1, h.2]
    · unfold singleEdgeKL; linarith [Real.log_nonpos h1m.le (sub_le_self _ (sq_nonneg κ))]
    · unfold singleEdgeKL
      have : κ ^ 2 / (2 * (1 - κ ^ 2)) = ((1 - κ ^ 2)⁻¹ - 1) / 2 := by field
      linarith [Real.one_sub_inv_le_log_of_pos h1m]

end
