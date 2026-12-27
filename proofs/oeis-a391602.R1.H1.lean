import OMAReductions.R_oeis_a391602_R1
open Finset

-- Source: https://oeis.org/A391602

theorem ckh1 (ν0 : _) (h : Nat.Prime ν0 := by decide) :
    Nat.Prime ν0 := h

theorem OMA.solution : OMA.R_oeis_a391602_R1.H1 := by
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 19, 23, 29, 31}
  have hprod :
      (80061344 : ℕ) * (80061344 + 1) =
        2 ^ 5 * 3 ^ 3 * 5 * 7 ^ 4 * 11 ^ 2 * 13 * 19 * 23 * 29 * 31 := by
    norm_num
  have hn : (80061344 : ℕ) * (80061344 + 1) ≠ 0 := by
    norm_num
  have h2 := ckh1 2
  have h3 := ckh1 3
  have h5 := ckh1 5
  have h7 := ckh1 7
  have h11 := ckh1 11
  have h13 := ckh1 13
  have h19 := ckh1 19
  have h23 := ckh1 23
  have h29 := ckh1 29
  have h31 := ckh1 31
  have prime_dvd {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
      p ∣ q ↔ p = q := by
    simp only [Nat.dvd_prime hq, hp.ne_one, false_or]
  have hf : ((80061344 : ℕ) * (80061344 + 1)).primeFactors = s := by
    ext p
    have hd (hp : Nat.Prime p) : p ∣ (80061344 : ℕ) * (80061344 + 1) ↔ p ∈ s := by
      rw [hprod]
      simp only [pow_succ, pow_zero, one_mul, hp.dvd_mul,
        prime_dvd hp h2, prime_dvd hp h3, prime_dvd hp h5, prime_dvd hp h7,
        prime_dvd hp h11, prime_dvd hp h13, prime_dvd hp h19, prime_dvd hp h23,
        prime_dvd hp h29, prime_dvd hp h31, s, mem_insert,
        mem_singleton] <;> tauto
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, h, _⟩
      exact (hd hp).1 h
    · intro h
      have hp : Nat.Prime p := by
        simp only [s, mem_insert, mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          assumption
      exact ⟨hp, (hd hp).2 h, hn⟩
  have hsup : s.sup id = 31 := by decide
  have hcard : s.card = 10 := by decide
  have hcount : Nat.primeCounting 31 = 11 := by decide
  unfold OMA.R_oeis_a391602_R1.H1 OMA.S_oeis_a391602.delta
  rw [hf, hsup, hcount, hcard] <;> decide
