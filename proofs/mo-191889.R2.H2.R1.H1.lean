import OMAReductions.R_mo_191889_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_191889_R2_H2_R1_H1

private def sieveBase : ℕ := 3*5*7*11*13*19*23*29*31

private theorem sieve_coprime {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1) : sieveBase.Coprime n := by
  unfold sieveBase
  simp only [Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    apply (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    intro hp
    have hh := h _ (by decide) hp
    norm_num at hh

private theorem mod8_one {n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1) : n % 8 = 1 := by
  induction n using induction_on_primes with
  | zero => have := h 2 Nat.prime_two (dvd_zero _); norm_num at this
  | one => decide
  | prime_mul p n hp ih =>
    rw [Nat.mul_mod, h p hp (dvd_mul_right p n)]
    rw [ih (fun q hq hqn => h q hq (hqn.trans (dvd_mul_left n p)))]

private def allowed (d m : ℕ) : Prop :=
  sieveBase.Coprime d ∧ sieveBase.Coprime m ∧
    ((d^3*m^2) % 5 = 1 ∨ (d^3*m^2) % 5 = 2) ∧
    10000000 ≤ d^3*m^2 ∧ d^3*m^2 ≤ 33554432

private instance (d m : ℕ) : Decidable (allowed d m) := by
  unfold allowed
  infer_instance

private def listed (d m : ℕ) : Prop := d^3*m^2 = 26181377 ∨ d^3*m^2 = 13997521

private instance (d m : ℕ) : Decidable (listed d m) := by
  unfold listed
  infer_instance

private theorem candidateRow (i : Fin 21) (j : Fin 11)
    (hi : 0 < i.val) (h : allowed (16*i.val+1) (8*j.val+1)) :
    listed (16*i.val+1) (8*j.val+1) := by
  have chunk₁ : ∀ a : Fin 5, ∀ b : Fin 11,
      0 < a.val → allowed (16*a.val+1) (8*b.val+1) →
      listed (16*a.val+1) (8*b.val+1) := by decide +kernel
  have chunk₂ : ∀ a : Fin 5, ∀ b : Fin 11,
      allowed (16*(a.val+5)+1) (8*b.val+1) →
      listed (16*(a.val+5)+1) (8*b.val+1) := by decide +kernel
  have chunk₃ : ∀ a : Fin 5, ∀ b : Fin 11,
      allowed (16*(a.val+10)+1) (8*b.val+1) →
      listed (16*(a.val+10)+1) (8*b.val+1) := by decide +kernel
  have chunk₄ : ∀ a : Fin 5, ∀ b : Fin 11,
      allowed (16*(a.val+15)+1) (8*b.val+1) →
      listed (16*(a.val+15)+1) (8*b.val+1) := by decide +kernel
  have chunk₅ : ∀ b : Fin 11,
      allowed 321 (8*b.val+1) → listed 321 (8*b.val+1) := by decide +kernel
  by_cases h₁ : i.val < 5
  · exact chunk₁ ⟨i.val, h₁⟩ j hi h
  by_cases h₂ : i.val < 10
  · have he : i.val - 5 + 5 = i.val := by omega
    have hc : allowed (16*i.val+1) (8*j.val+1) → listed (16*i.val+1) (8*j.val+1) := by
      simpa only [he] using chunk₂ ⟨i.val-5, by omega⟩ j
    exact hc h
  by_cases h₃ : i.val < 15
  · have he : i.val - 10 + 10 = i.val := by omega
    have hc : allowed (16*i.val+1) (8*j.val+1) → listed (16*i.val+1) (8*j.val+1) := by
      simpa only [he] using chunk₃ ⟨i.val-10, by omega⟩ j
    exact hc h
  by_cases h₄ : i.val < 20
  · have he : i.val - 15 + 15 = i.val := by omega
    have hc : allowed (16*i.val+1) (8*j.val+1) → listed (16*i.val+1) (8*j.val+1) := by
      simpa only [he] using chunk₄ ⟨i.val-15, by omega⟩ j
    exact hc h
  have he : i.val = 20 := by have := i.isLt; omega
  have hc : allowed (16*i.val+1) (8*j.val+1) → listed (16*i.val+1) (8*j.val+1) := by
    simpa [he] using chunk₅ j
  exact hc h

private def rejects (n y : ℕ) : Prop := (Nat.sqrt (Nat.sqrt (n - y^4)))^4 + y^4 ≠ n

private instance (n y : ℕ) : Decidable (rejects n y) := by
  unfold rejects
  infer_instance

private theorem candidateReject (n y : ℕ) (hn : n = 26181377 ∨ n = 13997521)
    (hy : y ≤ 64) : rejects n y := by
  have chunk₁ : ∀ j : Fin 32, rejects 26181377 j.val ∧ rejects 13997521 j.val := by
    decide +kernel
  have chunk₂ : ∀ j : Fin 32, rejects 26181377 (j.val+32) ∧ rejects 13997521 (j.val+32) := by
    decide +kernel
  have chunk₃ : rejects 26181377 64 ∧ rejects 13997521 64 := by decide +kernel
  have hh : rejects 26181377 y ∧ rejects 13997521 y := by
    by_cases hh : y < 32
    · exact chunk₁ ⟨y, hh⟩
    by_cases hg : y < 64
    · have he : y - 32 + 32 = y := by omega
      simpa [he] using chunk₂ ⟨y-32, by omega⟩
    have he : y = 64 := by omega
    simpa [he] using chunk₃
  rcases hn with rfl | rfl
  · exact hh.1
  · exact hh.2

theorem lowProof : OMA.R_mo_191889_R2_H2_R1.H1 := by
  intro d m x y hd hd16 hm hpd hpm hn5 hlo hx hxy hy heq
  have hnx := Nat.pow_le_pow_left (show x ≤ 64 by omega) 4
  have hny := Nat.pow_le_pow_left hy 4
  have hhi : d^3*m^2 ≤ 33554432 := by omega
  have hdmax : d ≤ 322 := by
    by_contra! hh
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left (show 323 ≤ d by omega) 3)
      (Nat.pow_le_pow_left (show 1 ≤ m by omega) 2)
    omega
  have hmmax : m ≤ 82 := by
    by_contra! hh
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hd 3) (Nat.pow_le_pow_left (show 83 ≤ m by omega) 2)
    omega
  have hm8 := mod8_one hpm
  let i : Fin 21 := ⟨d/16, by omega⟩
  let j : Fin 11 := ⟨m/8, by omega⟩
  have hde : 16*i.val+1 = d := by dsimp [i]; omega
  have hme : 8*j.val+1 = m := by dsimp [j]; omega
  have hpos : 0 < i.val := by dsimp [i]; omega
  have hall : allowed d m := ⟨sieve_coprime hpd, sieve_coprime hpm, hn5, hlo, hhi⟩
  have hc := candidateRow i j hpos (by simpa only [hde, hme] using hall)
  rw [hde, hme] at hc
  have hh := candidateReject (d^3*m^2) y hc hy
  unfold rejects at hh
  have hdiff : d^3*m^2 - y^4 = (x^2)^2 := by
    calc
      _ = x^4 := by omega
      _ = _ := by rw [← pow_mul]
  rw [hdiff, Nat.sqrt_eq', Nat.sqrt_eq'] at hh
  exact hh heq

end OMA.P_mo_191889_R2_H2_R1_H1

theorem OMA.solution : OMA.R_mo_191889_R2_H2_R1.H1 :=
  OMA.P_mo_191889_R2_H2_R1_H1.lowProof
