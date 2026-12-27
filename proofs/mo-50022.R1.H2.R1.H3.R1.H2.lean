import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 OMA.R_mo_50022_R1_H2_R1_H3_R1 Polynomial

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H2

private noncomputable def Digits (s : Finset ℕ) : Polynomial ℤ :=
  1 - ∑ n ∈ s, X ^ n

private def Mass (p : Polynomial ℤ) : ℤ :=
  ∑ i ∈ p.support, |p.coeff i|

private def Dominates (p : Polynomial ℤ) : Prop :=
  ∃ k : ℕ, (∑ i ∈ p.support.erase k, |p.coeff i|) < |p.coeff k|

private def offset (q : Polynomial ℤ) (n i : ℕ) : ℤ :=
  if i ≤ n then q.coeff (n - i) else 0

private theorem coeff_convolution (r q : Polynomial ℤ) (n : ℕ) :
    (r * q).coeff n = ∑ i ∈ r.support, r.coeff i * offset q n i := by
  conv_lhs => rw [r.as_sum_support_C_mul_X_pow]
  rw [Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', offset]

private theorem offset_bound {q : Polynomial ℤ} {b : ℤ}
    (hb : 0 ≤ b) (h : ∀ j, |q.coeff j| ≤ b) (n i : ℕ) : |offset q n i| ≤ b := by
  unfold offset
  split
  · exact h _
  · simpa using hb

private theorem convolution_bound (r q : Polynomial ℤ) (n : ℕ) {b : ℤ}
    (hb : 0 ≤ b) (hq : ∀ j, |q.coeff j| ≤ b) :
    |(r * q).coeff n| ≤ Mass r * b := by
  rw [coeff_convolution, Mass, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (offset_bound hb hq n i) (abs_nonneg _)

private theorem coeff_split (r q : Polynomial ℤ) (k j : ℕ) (hk : k ∈ r.support) :
    (r * q).coeff (j + k) =
      (∑ i ∈ r.support.erase k, r.coeff i * offset q (j + k) i) + r.coeff k * q.coeff j := by
  rw [coeff_convolution, ← Finset.sum_erase_add _ _ hk]
  have hindex : k ≤ j + k := Nat.le_add_left _ _
  simp only [offset, if_pos hindex, Nat.add_sub_cancel]

private theorem abs_split (r q : Polynomial ℤ) (k j : ℕ) (hk : k ∈ r.support) :
    |r.coeff k| * |q.coeff j| ≤
      |(r * q).coeff (j + k)| + |∑ i ∈ r.support.erase k, r.coeff i * offset q (j + k) i| := by
  let rest : ℤ := ∑ i ∈ r.support.erase k, r.coeff i * offset q (j + k) i
  change |r.coeff k| * |q.coeff j| ≤ |(r * q).coeff (j + k)| + |rest|
  have he : (r * q).coeff (j + k) - rest = r.coeff k * q.coeff j := by
    have he' : (r * q).coeff (j + k) = rest + r.coeff k * q.coeff j := coeff_split r q k j hk
    rw [he', add_comm rest, add_sub_cancel_right]
  rw [← abs_mul, ← he]
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((r * q).coeff (j + k)) (-rest)

private theorem rest_bound (r q : Polynomial ℤ) (k j : ℕ) {m : ℤ} (hm : 0 ≤ m)
    (hq : ∀ i, |q.coeff i| ≤ m) :
    |∑ i ∈ r.support.erase k, r.coeff i * offset q (j + k) i| ≤
      (∑ i ∈ r.support.erase k, |r.coeff i|) * m := by
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (offset_bound hm hq _ _) (abs_nonneg _)

private theorem gap_bound {a c m u b : ℤ} (hm : 0 ≤ m) (hgap : c < a)
    (hl : a * m ≤ b + u) (hu : u ≤ c * m) : m ≤ b := by
  have h := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr hgap) hm
  rw [add_mul, one_mul] at h
  omega

private theorem dominant_bound (r q : Polynomial ℤ) {b : ℤ} (hb : 0 ≤ b)
    (hr : Dominates r) (hproduct : ∀ n, |(r * q).coeff n| ≤ b) (n : ℕ) :
    |q.coeff n| ≤ b := by
  by_cases hz : q = 0
  · simpa only [hz, coeff_zero, abs_zero] using hb
  obtain ⟨j, _, hj⟩ := q.support.exists_max_image (fun j => |q.coeff j|)
    (support_nonempty.mpr hz)
  have hmax (i : ℕ) : |q.coeff i| ≤ |q.coeff j| := by
    by_cases hi : i ∈ q.support
    · exact hj i hi
    · rw [notMem_support_iff.mp hi, abs_zero]
      exact abs_nonneg _
  obtain ⟨k, hk⟩ := hr
  have hks : k ∈ r.support := by
    by_contra hn
    have hsum : 0 ≤ ∑ i ∈ r.support.erase k, |r.coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [notMem_support_iff.mp hn, abs_zero] at hk
    exact (not_lt_of_ge hsum) hk
  have hsplit := abs_split r q k j hks
  have hrest := rest_bound r q k j (abs_nonneg (q.coeff j)) hmax
  exact (hmax n).trans (gap_bound (abs_nonneg (q.coeff j)) hk
    (hsplit.trans (add_le_add (hproduct (j + k)) le_rfl)) hrest)

private theorem digits_bound {s : Finset ℕ} (hz : 0 ∉ s) (n : ℕ) :
    |(Digits s).coeff n| ≤ 1 := by
  simp only [Digits, coeff_sub, coeff_one, finsetSum_coeff, coeff_X_pow]
  have hsum : (∑ i ∈ s, if n = i then (1 : ℤ) else 0) = if n ∈ s then 1 else 0 := by
    simp
  rw [hsum]
  by_cases hn : n = 0
  · subst n
    simp [hz]
  · by_cases hmem : n ∈ s <;> simp [hn, hmem]



end OMA.P_mo_50022_R1_H2_R1_H3_R1_H2

open OMA.P_mo_50022_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1.H2 := by
  intro a b hc hw
  change (∃ t : Polynomial ℤ, Dominates (polynomialOfCoefficients a * t) ∧ Mass t ≤ (b : ℤ)) at hc
  change (∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ polynomialOfCoefficients a ∣ Digits s) at hw
  change ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
    ∃ q : Polynomial ℤ, Digits s = polynomialOfCoefficients a * q ∧
      ∀ n : ℕ, |q.coeff n| ≤ (b : ℤ)
  obtain ⟨t, ht, htb⟩ := hc
  obtain ⟨s, hs, hz, q, hq⟩ := hw
  refine ⟨s, hs, hz, q, hq, ?_⟩
  apply dominant_bound _ _ (by positivity) ht
  intro n
  have he : (polynomialOfCoefficients a * t) * q = t * Digits s := by
    rw [hq]
    ac_rfl
  rw [he]
  exact (convolution_bound t _ n
    (by norm_num : (0 : ℤ) ≤ 1)
    (digits_bound hz)).trans (by simpa using htb)

