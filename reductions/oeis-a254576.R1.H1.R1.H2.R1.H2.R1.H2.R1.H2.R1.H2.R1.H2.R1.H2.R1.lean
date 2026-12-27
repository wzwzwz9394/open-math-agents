import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 325; the finite range is checked by computation. -/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 325 → n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n → 98 ≤ n.primeFactors.card → 13 ∉ n.primeFactors → 274 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card → (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) → (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) → 3*2^n.primeFactors.card ∣ n+1 → n+1 ≠ 3*n.totient

def H2 : Prop := ∀ n : ℕ, 325 < n → n ≠ 0 → Squarefree n → n%96=95 → ¬3 ∣ n → ¬5 ∣ n → 98 ≤ n.primeFactors.card → 13 ∉ n.primeFactors → 274 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card → (∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q%r ≠ 1) → (∀ q ∈ n.primeFactors, q ∣ 3*(∏ r ∈ n.primeFactors.erase q, (r-1))+1) → 3*2^n.primeFactors.card ∣ n+1 → n+1 ≠ 3*n.totient

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n <;> first | decide +kernel | (norm_num; done) | (norm_num; decide +kernel)

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB n hlo
  by_cases hle : n ≤ 325
  · exact hA n (by omega) hle
  · exact hB n (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
