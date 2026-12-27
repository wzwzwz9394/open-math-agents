import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Selfridge.selfridge_conjecture.R1.H2.R1.H2.R2.H1`

For every odd prime `p`:
- `1 + ∑_{k ∈ [1, p), even} C(p, k) · 1^(k/2) = 2^(p - 1)`, from `((1 + 1)^p + (1 - 1)^p) / 2`.
- `1 + ∑_{k ∈ [1, p), even} C(p, k) · 5^(k/2) = 2^(p - 1) · (F(p - 1) + F(p + 1))`, from
  `((1 + √5)^p + (1 - √5)^p) / 2 = 2^(p - 1) · L_p`.
-/

namespace OMA.SelfridgeR2H1

open Finset

private def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc n + luc (n + 1)

private lemma luc_eq_fib (n : ℕ) (hn : 1 ≤ n) : luc n = (n - 1).fib + (n + 1).fib := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [luc, Nat.fib_zero, Nat.fib_two]
    | 2 => simp [luc, Nat.fib_one, Nat.fib_add_two]
    | n + 3 =>
      have h1 := ih (n + 1) (by omega) (by omega)
      have h2 := ih (n + 2) (by omega) (by omega)
      simp only [luc, Nat.add_sub_cancel] at h1 h2 ⊢
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      have hsub3 : n + 3 - 1 = n + 2 := by omega
      rw [hsub2] at h2
      rw [hsub3]
      have hf1 : (n + 2).fib = n.fib + (n + 1).fib := Nat.fib_add_two
      have hf2 : (n + 3).fib = (n + 1).fib + (n + 2).fib := Nat.fib_add_two
      have hf3 : (n + 4).fib = (n + 2).fib + (n + 3).fib := Nat.fib_add_two
      have heq1 : n + 1 + 1 = n + 2 := by omega
      have heq2 : n + 2 + 1 = n + 3 := by omega
      have heq3 : n + 3 + 1 = n + 4 := by omega
      rw [heq1] at h1
      rw [heq2] at h2
      rw [heq3]
      omega

private lemma pow_sum_eq_luc (n : ℕ) :
    (1 + Real.sqrt 5) ^ n + (1 - Real.sqrt 5) ^ n = (2 : ℝ) ^ n * (luc n : ℝ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [luc]; norm_num
    | 1 => simp [luc]; ring
    | n + 2 =>
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hrec :
          (1 + Real.sqrt 5) ^ (n + 2) + (1 - Real.sqrt 5) ^ (n + 2) =
            2 * ((1 + Real.sqrt 5) ^ (n + 1) + (1 - Real.sqrt 5) ^ (n + 1)) +
              4 * ((1 + Real.sqrt 5) ^ n + (1 - Real.sqrt 5) ^ n) := by
        have hab : (1 + Real.sqrt 5) * (1 - Real.sqrt 5) = -4 := by nlinarith [hs]
        calc (1 + Real.sqrt 5) ^ (n + 2) + (1 - Real.sqrt 5) ^ (n + 2)
            = ((1 + Real.sqrt 5) + (1 - Real.sqrt 5)) *
                ((1 + Real.sqrt 5) ^ (n + 1) + (1 - Real.sqrt 5) ^ (n + 1)) -
              (1 + Real.sqrt 5) * (1 - Real.sqrt 5) *
                ((1 + Real.sqrt 5) ^ n + (1 - Real.sqrt 5) ^ n) := by ring
          _ = 2 * ((1 + Real.sqrt 5) ^ (n + 1) + (1 - Real.sqrt 5) ^ (n + 1)) +
                4 * ((1 + Real.sqrt 5) ^ n + (1 - Real.sqrt 5) ^ n) := by rw [hab]; ring
      rw [hrec, h1, h0]
      simp only [luc, Nat.cast_add]
      ring

private lemma sum_even_binom (n : ℕ) (d r : ℝ) (hr : r ^ 2 = d) :
    (1 + r) ^ n + (1 - r) ^ n =
      2 * ∑ k ∈ (range (n + 1)).filter Even, (n.choose k : ℝ) * d ^ (k / 2) := by
  rw [show (1 + r : ℝ) = r + 1 by ring, show (1 - r : ℝ) = (-r) + 1 by ring, add_pow, add_pow]
  simp only [one_pow, mul_one, ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (s := range (n + 1)) (p := Even)]
  have hodd : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ Even k),
      (r ^ k * (n.choose k : ℝ) + (-r) ^ k * (n.choose k : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have ho : Odd k := Nat.not_even_iff_odd.mp (mem_filter.mp hk).2
    rw [ho.neg_pow]; ring
  rw [hodd, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : Even k := (mem_filter.mp hk).2
  rw [he.neg_pow]
  have hpow : r ^ k = d ^ (k / 2) := by
    obtain ⟨m, rfl⟩ := he
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega, pow_mul, hr]
  rw [hpow]; ring

private lemma filter_even_split {p : ℕ} (hp : p.Prime) (htwo : p ≠ 2) :
    (range (p + 1)).filter Even = insert 0 ((Ico 1 p).filter Even) := by
  ext k
  simp only [mem_filter, mem_range, mem_insert, mem_Ico]
  constructor
  · rintro ⟨hk, he⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · have hkp : k ≠ p := fun h => by
        subst h; exact (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two htwo)) he
      exact Or.inr ⟨⟨by omega, by omega⟩, he⟩
  · rintro (rfl | ⟨⟨_, hk⟩, he⟩)
    · exact ⟨by omega, ⟨0, rfl⟩⟩
    · exact ⟨by omega, he⟩

private theorem main_h1 : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro p hp htwo
  have hsplit := filter_even_split hp htwo
  have h0_not : (0 : ℕ) ∉ (Ico 1 p).filter Even := by simp
  have hpow2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by have := hp.pos; omega, pow_succ]
    ring
  constructor
  · have h := sum_even_binom p 1 1 (by norm_num)
    rw [hsplit, Finset.sum_insert h0_not] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_div, pow_zero, mul_one,
      sub_self, zero_pow hp.pos.ne', add_zero] at h
    have h11 : (1 + (1 : ℝ)) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by norm_num; exact hpow2
    rw [h11] at h
    have hR : (1 : ℝ) + ∑ k ∈ (Ico 1 p).filter Even, (p.choose k : ℝ) * (1 : ℝ) ^ (k / 2) =
        (2 : ℝ) ^ (p - 1) := by linarith
    exact_mod_cast hR
  · have h := sum_even_binom p 5 (Real.sqrt 5) (Real.sq_sqrt (by norm_num))
    rw [hsplit, Finset.sum_insert h0_not, pow_sum_eq_luc p, luc_eq_fib p hp.pos, hpow2] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_div, pow_zero, mul_one] at h
    have hR : (1 : ℝ) + ∑ k ∈ (Ico 1 p).filter Even, (p.choose k : ℝ) * (5 : ℝ) ^ (k / 2) =
        (2 : ℝ) ^ (p - 1) * (((p - 1).fib + (p + 1).fib : ℕ) : ℝ) := by linarith
    exact_mod_cast hR

end OMA.SelfridgeR2H1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R2.H1 :=
  OMA.SelfridgeR2H1.main_h1
