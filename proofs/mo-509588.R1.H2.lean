import OMAReductions.R_mo_509588_R1
import Mathlib

/-! The two divisibility conditions determine the initial segment of primes. -/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_509588_R1.H2 := by
  intro k m hm P hl hu
  have hlow := Nat.primeFactors_mono hl hm.ne'
  have hupp := Nat.primeFactors_mono hu (pow_ne_zero _ (primorial_ne_zero _))
  rw [Nat.primeFactors_pow P hm.ne'] at hupp
  rw [Finset.Subset.antisymm hupp hlow]
  change (primorial _).primeFactors = _
  ext q
  constructor
  · intro hq
    obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hle := hqP.dvd_primorial_iff.mp hqd
    refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hqP⟩
    apply Finset.mem_range.mpr
    rw [Nat.lt_succ_iff, ← Nat.nth_le_nth Nat.infinite_setOfPred_prime, Nat.nth_count hqP]
    exact hle
  · intro hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp := Nat.prime_nth_prime i
    exact hp.mem_primeFactors
      (hp.dvd_primorial_iff.mpr (Nat.nth_monotone Nat.infinite_setOfPred_prime hi'))
      (primorial_ne_zero _)

