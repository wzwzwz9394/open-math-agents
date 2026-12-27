import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Step mo-50022.R1.H2.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-50022.R1.H2.R1.H3.R1.H3.R1
-- Credit: @benfavre

namespace OMA_mo_50022_H2_Helper

open Polynomial Finset

private noncomputable def l1C (q : Polynomial ℂ) : ℝ :=
  ∑ i ∈ q.support, ‖q.coeff i‖

private lemma l1C_nonneg (q : Polynomial ℂ) : 0 ≤ l1C q :=
  sum_nonneg fun _ _ => norm_nonneg _

private lemma l1C_eq_sum_of_subset {q : Polynomial ℂ} {s : Finset ℕ} (hs : q.support ⊆ s) :
    l1C q = ∑ i ∈ s, ‖q.coeff i‖ :=
  sum_subset hs (by simp)

private lemma l1C_monomial (k : ℕ) (c : ℂ) : l1C (monomial k c) = ‖c‖ := by
  rw [l1C_eq_sum_of_subset (support_monomial_subset k c)]; simp

private lemma l1C_neg (q : Polynomial ℂ) : l1C (-q) = l1C q := by
  simp [l1C]

private lemma l1C_add_le (u v : Polynomial ℂ) : l1C (u + v) ≤ l1C u + l1C v := by
  rw [l1C_eq_sum_of_subset support_add, l1C_eq_sum_of_subset (subset_union_left (s₂ := v.support)),
    l1C_eq_sum_of_subset (subset_union_right (s₁ := u.support)), ← sum_add_distrib]
  simp only [coeff_add]
  exact sum_le_sum fun i _ => norm_add_le _ _

private lemma l1C_mul_le (u v : Polynomial ℂ) : l1C (u * v) ≤ l1C u * l1C v := by
  rw [mul_eq_sum_sum]
  refine (le_sum_of_subadditive l1C (by simp [l1C]) l1C_add_le _ _).trans ?_
  rw [l1C, l1C, sum_mul_sum]
  exact sum_le_sum fun i _ => (le_sum_of_subadditive l1C (by simp [l1C]) l1C_add_le _ _).trans_eq
    (Finset.sum_congr rfl fun j _ => by simp [l1C_monomial])

-- `f` is approximable: some multiple of `f` is arbitrarily close to a power of `X` in ℓ¹.
private def Approx (f : Polynomial ℂ) : Prop :=
  ∀ ε > 0, ∃ (q : Polynomial ℂ) (k : ℕ), l1C (f * q - X ^ k) < ε

private lemma approx_linear {α : ℂ} (hα : ‖α‖ ≠ 1) : Approx (X - C α) := by
  intro δ hδ
  suffices ∃ (k n : ℕ) (c : ℂ), (X ^ k - C c * X ^ n).IsRoot α ∧ ‖c‖ < δ by
    obtain ⟨k, n, c, hr, hc⟩ := this
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hr
    exact ⟨q, k, by rwa [← hq, sub_sub_cancel_left, l1C_neg, C_mul_X_pow_eq_monomial, l1C_monomial]⟩
  rcases hα.lt_or_gt with h | h
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ h
    exact ⟨K, 0, α ^ K, by simp, by rwa [norm_pow]⟩
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ h)
    exact ⟨0, K, α⁻¹ ^ K, by simp [norm_pos_iff.1 (one_pos.trans h)], by rwa [norm_pow, norm_inv]⟩

private lemma approx_mul {f g : Polynomial ℂ} (hf : Approx f) (hg : Approx g) :
    Approx (f * g) := by
  intro ε hε
  obtain ⟨q₂, k₂, h₂⟩ := hg _ (half_pos hε)
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt (half_pos hε) (l1C (g * q₂))
  obtain ⟨q₁, k₁, h₁⟩ := hf δ hδ
  refine ⟨q₁ * q₂, k₁ + k₂, ?_⟩
  rw [mul_mul_mul_comm, pow_add, ← sub_add_sub_cancel _ (X ^ k₁ * (g * q₂)), ← sub_mul, ← mul_sub]
  refine ((l1C_add_le _ _).trans (add_le_add (l1C_mul_le _ _) (l1C_mul_le _ _))).trans_lt ?_
  simp only [X_pow_eq_monomial, l1C_monomial, norm_one] at *
  nlinarith [l1C_nonneg (g * q₂)]

private noncomputable def polyReC (q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ q.support, Polynomial.monomial i (((q.coeff i).re : ℝ) : ℂ)

private lemma coeff_polyReC (q : Polynomial ℂ) (n : ℕ) :
    (polyReC q).coeff n = (((q.coeff n).re : ℝ) : ℂ) := by
  by_cases hn : n ∈ q.support <;> simp_all [polyReC, coeff_monomial]

private lemma l1C_re_le {u v : Polynomial ℂ} (h : ∀ n, u.coeff n = ((v.coeff n).re : ℂ)) :
    l1C u ≤ l1C v := by
  rw [l1C_eq_sum_of_subset (subset_union_left (s₂ := v.support)),
    l1C_eq_sum_of_subset (subset_union_right (s₁ := u.support))]
  exact sum_le_sum fun n _ => by simpa [h] using Complex.abs_re_le_norm (v.coeff n)

private lemma sum_le_l1C (q : Polynomial ℂ) (s : Finset ℕ) : ∑ i ∈ s, ‖q.coeff i‖ ≤ l1C q := by
  rw [l1C_eq_sum_of_subset (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => norm_nonneg _

private lemma dominates_of_no_unitRoot (p : Polynomial ℤ)
    (hno : ¬ ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0) :
    ∃ t : Polynomial ℤ, ∃ k : ℕ,
      (∑ i ∈ (p * t).support.erase k, |(p * t).coeff i|) < |(p * t).coeff k| := by
  let pC : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have hpC_ne : pC ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2
    fun h => hno ⟨1, norm_one, by simp [h]⟩
  have hroots : ∀ α ∈ pC.roots, Approx (X - C α) := fun α h => approx_linear fun h1 =>
    hno ⟨α, h1, by rw [← eval_map]; exact (mem_roots hpC_ne).1 h⟩
  have key : Approx pC := by
    rw [(IsAlgClosed.splits pC).eq_prod_roots]
    exact approx_mul (fun ε hε => ⟨C pC.leadingCoeff⁻¹, 0, by simpa [← C_mul, hpC_ne, l1C] using hε⟩)
      (Multiset.prod_induction Approx _ (fun _ _ => approx_mul)
        (fun ε hε => ⟨1, 0, by simpa [l1C] using hε⟩) (Multiset.forall_mem_map_iff.2 hroots))
  obtain ⟨q, k, hq⟩ := key (1 / 4) (by norm_num)
  have hre_lt : l1C (pC * polyReC q - X ^ k) < 1 / 4 := (l1C_re_le fun n => by
    simp [pC, coeff_mul, coeff_polyReC]; split_ifs <;> simp).trans_lt hq
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * l1C pC * (q.support.card : ℝ))
  let t : Polynomial ℤ := ∑ i ∈ q.support, Polynomial.monomial i ⌊(M : ℝ) * (q.coeff i).re⌋
  let tC : Polynomial ℂ := t.map (Int.castRingHom ℂ)
  have hdiff_l1 : l1C (tC - C (M : ℂ) * polyReC q) ≤ (q.support.card : ℝ) := by
    rw [show tC - C (M : ℂ) * polyReC q = ∑ i ∈ q.support,
      monomial i (((⌊(M : ℝ) * (q.coeff i).re⌋ - M * (q.coeff i).re : ℝ) : ℂ)) by
      simp [tC, t, polyReC, Polynomial.map_sum, mul_sum, ← C_mul_monomial]]
    refine (le_sum_of_subadditive l1C (by simp [l1C]) l1C_add_le _ _).trans
      ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp))
    rw [l1C_monomial, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le ((M : ℝ) * (q.coeff i).re),
      Int.lt_floor_add_one ((M : ℝ) * (q.coeff i).re)]
  have hmain_id : pC * tC - C (M : ℂ) * X ^ k =
      pC * (tC - C (M : ℂ) * polyReC q) + C (M : ℂ) * (pC * polyReC q - X ^ k) := by
    ring
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hmain_lt : l1C (pC * tC - C (M : ℂ) * X ^ k) < (M : ℝ) / 2 := by
    rw [hmain_id]
    calc l1C (pC * (tC - C (M : ℂ) * polyReC q) + C (M : ℂ) * (pC * polyReC q - X ^ k))
        ≤ l1C (pC * (tC - C (M : ℂ) * polyReC q)) +
            l1C (C (M : ℂ) * (pC * polyReC q - X ^ k)) := l1C_add_le _ _
      _ ≤ l1C pC * l1C (tC - C (M : ℂ) * polyReC q) +
            l1C (C (M : ℂ)) * l1C (pC * polyReC q - X ^ k) :=
          add_le_add (l1C_mul_le _ _) (l1C_mul_le _ _)
      _ ≤ l1C pC * (q.support.card : ℝ) + (M : ℝ) * l1C (pC * polyReC q - X ^ k) := by
          have hC : l1C (C (M : ℂ)) = (M : ℝ) := by
            rw [← monomial_zero_left, l1C_monomial, Complex.norm_natCast]
          rw [hC]
          exact add_le_add (mul_le_mul_of_nonneg_left hdiff_l1 (l1C_nonneg pC)) (le_refl _)
      _ ≤ l1C pC * (q.support.card : ℝ) + (M : ℝ) * (1 / 4) := by
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hre_lt.le hM_nonneg)
      _ < (M : ℝ) / 2 := by linarith
  refine ⟨t, k, ?_⟩
  let r : Polynomial ℤ := p * t
  have hrC : r.map (Int.castRingHom ℂ) = pC * tC := by
    simp [r, pC, tC, Polynomial.map_mul]
  let D : Polynomial ℂ := pC * tC - C (M : ℂ) * X ^ k
  have hD_eq := (sum_le_l1C D (insert k (r.support.erase k))).trans_lt hmain_lt
  rw [Finset.sum_insert (Finset.notMem_erase k r.support)] at hD_eq
  have hterm_k : ‖D.coeff k‖ = |(r.coeff k : ℝ) - (M : ℝ)| := by
    simp only [D, ← hrC, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one, eq_intCast]
    have hsub : (((r.coeff k : ℤ) : ℂ) - (M : ℂ)) = (((r.coeff k : ℝ) - (M : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hterm_ne : ∑ i ∈ r.support.erase k, ‖D.coeff i‖ =
      ∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp only [D, ← hrC, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg hik, mul_zero, sub_zero, eq_intCast, Complex.norm_intCast]
  rw [hterm_k, hterm_ne] at hD_eq
  have h1 := abs_sub_abs_le_abs_sub (M : ℝ) (r.coeff k : ℝ)
  rw [abs_of_nonneg hM_nonneg, abs_sub_comm] at h1
  have hreal : (∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)|) < |(r.coeff k : ℝ)| := by linarith
  exact_mod_cast hreal

private lemma not_dominates_of_unitRoot (p : Polynomial ℤ)
    (hunit : ∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0) :
    ¬ ∃ t : Polynomial ℤ, ∃ k : ℕ,
      (∑ i ∈ (p * t).support.erase k, |(p * t).coeff i|) < |(p * t).coeff k| := by
  rintro ⟨t, k, hdom⟩
  rcases hunit with ⟨z, hz1, hpz⟩
  let r : Polynomial ℤ := p * t
  have hrz : r.eval₂ (Int.castRingHom ℂ) z = 0 := by
    simp [r, Polynomial.eval₂_mul, hpz]
  have hsum_zero : ∑ i ∈ r.support, ((r.coeff i : ℤ) : ℂ) * z ^ i = 0 := by
    simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hrz
  change (∑ i ∈ r.support.erase k, |r.coeff i|) < |r.coeff k| at hdom
  have hk_mem : k ∈ r.support := by
    by_contra h
    rw [Polynomial.notMem_support_iff.1 h, abs_zero] at hdom
    exact absurd hdom (not_lt.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [← Finset.add_sum_erase _ _ hk_mem] at hsum_zero
  have key := norm_sum_le (r.support.erase k) fun i => ((r.coeff i : ℤ) : ℂ) * z ^ i
  rw [← norm_neg, neg_eq_of_add_eq_zero_left hsum_zero] at key
  simp [hz1] at key
  have hlt : (∑ i ∈ r.support.erase k, |(r.coeff i : ℝ)|) < |(r.coeff k : ℝ)| := by
    exact_mod_cast hdom
  linarith

end OMA_mo_50022_H2_Helper

open OMA_mo_50022_H2_Helper in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro p
  constructor
  · intro hnd
    by_contra hno
    exact hnd (dominates_of_no_unitRoot p hno)
  · intro hunit
    exact not_dominates_of_unitRoot p hunit
