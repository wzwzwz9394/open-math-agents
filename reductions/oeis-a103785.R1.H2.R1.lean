import OMAReductions.R_oeis_a103785_R1

/-!
The two binary masks partition the first n primes. Their products
are coprime complementary divisors, and swapping the masks reduces
the search to the lower half of the masks.
-/

namespace OMA.R_oeis_a103785_R1_H2_R1

open OMA.S_oeis_a103785

def H1 : Prop :=
  ∀ n k : ℕ, k < 2^n → 0 < a019565 k ∧
    a019565 (2^n-1-k) * a019565 k = (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) ∧
    Nat.Coprime (a019565 (2^n-1-k)) (a019565 k)

def H2 : Prop :=
  ∀ n : ℕ, 20 < n → ∃ k : ℕ, k < 2^(n-1) ∧
    ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / a019565 k + a019565 k).Prime

theorem complement_quotient (h1 : H1) {n k : ℕ} (hk : k < 2^n) :
    (∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / a019565 k = a019565 (2^n-1-k) := by
  have ⟨hp,he,_⟩ := h1 n k hk
  rw [← he,Nat.mul_div_cancel _ hp]

theorem complete_half (h1 : H1) (h : OMA.R_oeis_a103785_R1.H2) : H2 := by
  intro n hn
  obtain ⟨k,hk,hp⟩ := h n hn
  have hpow : 2^n = 2*2^(n-1) := by
    rw [← pow_succ']
    congr 1
    omega
  by_cases hs : k < 2^(n-1)
  · exact ⟨k,hs,by rwa [complement_quotient h1 hk]⟩
  · let c := 2^n-1-k
    have hc : c < 2^(n-1) := by dsimp [c]; omega
    have hcn : c < 2^n := by omega
    have hc' : 2^n-1-c=k := by dsimp [c]; omega
    refine ⟨c,hc,?_⟩
    rw [complement_quotient h1 hcn,hc',add_comm]
    exact hp

theorem main : H1 → H2 → OMA.R_oeis_a103785_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k,hk,hp⟩ := h2 n hn
  have hkn := hk.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  exact ⟨k,hkn,by rwa [complement_quotient h1 hkn] at hp⟩

end OMA.R_oeis_a103785_R1_H2_R1
