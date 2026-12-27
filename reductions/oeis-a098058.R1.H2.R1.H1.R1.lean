import OMAReductions.R_oeis_a098058_R1_H2_R1

/-! A finite run of 44 gaps, then an approximate phase condition.
Only the number of phase errors matters, and sporadic errors
are allowed even inside a long interval of prime indices. -/

namespace OMA.R_oeis_a098058_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a098058

def H1 : Prop :=
  ∃ start : ℕ, ∀ i < 44, ¬ 4 ∣ primeGapAt (start+i)

/-- Allow fewer than one error per A primes on average, with
no restriction on the locations of the errors. -/
def H2 : Prop :=
  ∀ A : ℕ, 49 ≤ A → ∃ s n r : ℕ,
    A * (1 + ((range n).filter (fun i =>
      (Nat.nth Nat.Prime (s+i)+2*i)%4 ≠ r)).card) < n

lemma clean {A n : ℕ} (hA : 0 < A) (E : Finset ℕ)
    (h : A * (1+E.card) < n) :
    ∃ b, ∀ i < A, b+i < n ∧ b+i ∉ E := by
  obtain ⟨j,hj,hmiss⟩ : ∃ j ∈ range (E.card+1), j ∉ E.image (· / A) := by
    by_contra! hno
    have hu := card_le_card (show range (E.card+1) ⊆ E.image (· / A) from hno)
    rw [card_range] at hu
    have he := card_image_le (s:=E) (f:=fun i => i/A)
    omega
  rw [mem_range] at hj
  refine ⟨j*A,fun i hi => ⟨?_,?_⟩⟩
  · have := Nat.mul_le_mul_right A (show j ≤ E.card by omega)
    rw [mul_add,mul_one,mul_comm A] at h
    omega
  · intro hm
    apply hmiss
    exact mem_image.mpr ⟨_,hm,by rw [mul_comm j A,Nat.mul_add_div hA,Nat.div_eq_of_lt hi,add_zero]⟩

theorem main : H1 → H2 → OMA.R_oeis_a098058_R1_H2_R1.H1 := by
  rintro ⟨t,ht⟩ large l _ _ h4
  by_cases h : l ≤ 44
  · exact ⟨t,fun i hi => ht _ (by omega)⟩
  obtain ⟨s,n,r,hn⟩ := large (l+1) (by omega)
  obtain ⟨b,hb⟩ := clean (by omega : 0 < l+1) _ hn
  have good (i : ℕ) (hi : i < l+1) :
      (Nat.nth Nat.Prime (s+b+i)+2*(b+i))%4 = r := by
    rw [add_assoc s b]
    exact of_not_not fun hne => (hb i hi).2 (mem_filter.mpr ⟨mem_range.mpr (hb i hi).1,hne⟩)
  refine ⟨s+b,fun i hi => ?_⟩
  have h0 := good i (by omega)
  have h1 := good (i+1) (by omega)
  rw [← add_assoc (s+b)] at h1
  have hle : Nat.nth Nat.Prime (s+b+i) < Nat.nth Nat.Prime (s+b+i+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (s+b+i))
  unfold primeGapAt
  omega

end OMA.R_oeis_a098058_R1_H2_R1_H1_R1
