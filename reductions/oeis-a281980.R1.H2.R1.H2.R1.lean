import OMAReductions.R_oeis_a281980_R1_H2_R1

/-!
Parameterize the square condition and replace the two free squares by
their prime-factorization criterion. The two coordinate axes supply
the fourth-power shifts j⁴ and 36 j⁴.
-/

namespace OMA.R_oeis_a281980_R1_H2_R1_H2_R1

open OMA.S_oeis_a281980

def H1 : Prop := ∀ n : ℕ,
  (∃ a b t : ℕ, IsTerm t ∧ n = a^2+b^2+t) ↔
    ∃ x k : ℕ, 6 ∣ k*(x+k) ∧
      let t := x^4 + (k*(x+k)/6)^2
      t ≤ n ∧ ∀ p ∈ (n-t).primeFactors, p % 4 = 3 → Even (padicValNat p (n-t))

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    (∀ j : ℕ, j^4 ≤ n →
      ¬ (∀ p ∈ (n-j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-j^4)))) →
    (∀ j : ℕ, 36*j^4 ≤ n →
      ¬ (∀ p ∈ (n-36*j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-36*j^4)))) →
    ∃ x k : ℕ, 6 ∣ k*(x+k) ∧
      let t := x^4 + (k*(x+k)/6)^2
      t ≤ n ∧ ∀ p ∈ (n-t).primeFactors, p % 4 = 3 → Even (padicValNat p (n-t))

theorem main : H1 → H2 → OMA.R_oeis_a281980_R1_H2_R1.H2 := by
  intro parameter remainder n hn
  apply (parameter n).mpr
  by_cases plain : ∃ j : ℕ, j^4 ≤ n ∧
      ∀ p ∈ (n-j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-j^4))
  · obtain ⟨j,hj,hp⟩ := plain
    refine ⟨j,0,by simp,?_⟩
    simpa using And.intro hj hp
  · by_cases scaled : ∃ j : ℕ, 36*j^4 ≤ n ∧
        ∀ p ∈ (n-36*j^4).primeFactors, p % 4 = 3 → Even (padicValNat p (n-36*j^4))
    · obtain ⟨j,hj,hp⟩ := scaled
      have hprod : (6*j)*(0+6*j) = 6*(6*j^2) := by ring
      have ht : 0^4 + ((6*j)*(0+6*j)/6)^2 = 36*j^4 := by
        rw [hprod, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
        ring
      refine ⟨0,6*j,⟨6*j^2,hprod⟩,?_⟩
      simpa only [ht] using And.intro hj hp
    · exact remainder n hn (fun j hj hp => plain ⟨j,hj,hp⟩) (fun j hj hp => scaled ⟨j,hj,hp⟩)

end OMA.R_oeis_a281980_R1_H2_R1_H2_R1
