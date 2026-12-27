import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n A L D k : ℕ, n ≤ 300 → 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → (A-L)^2<A → A-L∣n →
    (∃ y : ℤ, y^2+(n:ℤ)*y=(n:ℤ)^3-(n:ℤ)^2+1) → ¬(n^7+1∣k^7+1)

def H2 : Prop :=
  ∀ n A L D k : ℕ, 300 < n → 1<n → 0<L → L+2≤A → A.Coprime L → A<n → n<A^2 → n*A<L^3 →
    n≤(n-A)*((A-L)^2+2)+3*(A-L) →
    n+1∣k+1 → n+1∣D →
    n^7+1=D*(A*n^2+L) → A*n^2+L∣A^7+L^7 → D^2<n^9 →
    A*D+k=n^5 → L*D=k*n^2+1 → n<k → k<n^3 →
    L+3≤A → (A-L)^2<A → A-L∣n →
    (∃ y : ℤ, y^2+(n:ℤ)*y=(n:ℤ)^3-(n:ℤ)^2+1) → ¬(n^7+1∣k^7+1)

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H1_R1_H1_R1.H2 := by
  intro h1 h2 n A L D k
  by_cases h : n ≤ 300
  · exact h1 n A L D k h
  · exact h2 n A L D k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1
