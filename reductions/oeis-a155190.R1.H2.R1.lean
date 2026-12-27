import OMAReductions.R_oeis_a155190_R1

/-! A finite prime sieve up to 2^20, followed by a square plus
eight times a prime. In the tail the residue condition is on
the square instead of the prime. The positive-index version
of Sun's Conjecture 3.1(i) permits requiring x > 1 here. -/

namespace OMA.R_oeis_a155190_R1_H2_R1

open OMA.S_oeis_a155190

def H1 : Prop :=
  ∀ n : ℕ, 90441 < n → n < 1048576 → ¬ IsTriangular n →
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ 0 < k ∧ p + k*(k+1)/2 = n

def H2 : Prop :=
  ∀ D : ℕ, 8388609 ≤ D → D % 8 = 1 → ¬ IsSquare D →
    ∃ x p : ℕ, 1 < x ∧ x^2 % 32 = (D+8) % 32 ∧ D = x^2 + 8*p ∧ p.Prime

lemma shape {n x : ℕ} (h : 8*n+1 = x^2) : IsTriangular n := by
  have hx : x%2=1 := by
    by_contra! he
    have hh : x=2*(x/2) := by omega
    rw [hh,mul_pow] at h
    omega
  let k := x/2
  have hh : x = 2*k+1 := by unfold k; omega
  rw [hh] at h
  have he : k*(k+1)=2*n := by nlinarith
  exact ⟨k,by rw [he];omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a155190_R1.H2 := by
  intro small large n hn ht
  by_cases h : n < 1048576
  · obtain ⟨p,k,hp,hm,_,he⟩ := small n hn h ht
    exact ⟨p,_,hp,hm,⟨k,rfl⟩,he⟩
  have hs : ¬ IsSquare (8*n+1) := by
    rintro ⟨x,hx⟩
    exact ht (shape (x:=x) (by rwa [pow_two]))
  obtain ⟨x,p,_,hm,he,hp⟩ := large (8*n+1) (by omega) (by omega) hs
  have hd : 8*(n-p)+1=x^2 := by omega
  exact ⟨p,n-p,hp,by omega,shape hd,by omega⟩

end OMA.R_oeis_a155190_R1_H2_R1
