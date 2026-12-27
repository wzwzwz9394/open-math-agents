import OMAReductions.R_mo_43637_R1

open OMA.S_mo_43637

theorem OMA.solution : OMA.R_mo_43637_R1.H1 := by
  intro ε κ hε hκ2 a b c ha hb hsum hradc
  have hc_pos : 0 < c := by omega
  have habc_ne : a * b * c ≠ 0 := by positivity
  have hsub : c.primeFactors ⊆ (a * b * c).primeFactors :=
    Nat.primeFactors_mono ⟨a * b, by ring⟩ habc_ne
  have hrad_le : rad c ≤ rad (a * b * c) := by
    unfold rad
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
  have hrad_pos : 1 ≤ rad (a * b * c) := by
    unfold rad
    exact Finset.one_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hc_le : c ≤ rad (a * b * c) := by omega
  have hrad1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast hrad_pos
  have hpow_ge : (rad (a * b * c) : ℝ) ≤ (rad (a * b * c) : ℝ) ^ (1 + ε) := by
    calc (rad (a * b * c) : ℝ)
        = (rad (a * b * c) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (rad (a * b * c) : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hrad1 (by linarith)
  have hpow_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + ε) := by linarith
  have hcr : (c : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast hc_le
  nlinarith
