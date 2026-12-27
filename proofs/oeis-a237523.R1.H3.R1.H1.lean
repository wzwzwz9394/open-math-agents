import OMAReductions.R_oeis_a237523_R1_H3_R1

namespace A237523SmoothScaling

open Finset

private theorem totient_scale {m u : ℕ} (hm : 0 < m) (hu : 0 < u)
    (hsub : u.primeFactors ⊆ m.primeFactors) :
    Nat.totient (u^2*m) = u^2 * Nat.totient m := by
  have hr : (u^2*m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hu.ne') hm.ne',
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Finset.union_comm]
    exact Finset.union_eq_left.mpr hsub
  have hpos : 0 < ∏ p ∈ m.primeFactors, p := by
    exact Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h := Nat.totient_mul_prod_primeFactors (u^2*m)
  rw [hr] at h
  rw [h, Nat.mul_assoc, ← Nat.totient_mul_prod_primeFactors m, ← Nat.mul_assoc]

private theorem scale_witness (k l u : ℕ) (hk : 0 < k) (hl : k < l) (hu : 0 < u)
    (hsub : u.primeFactors ⊆ (k*l).primeFactors) (hs : IsSquare (Nat.totient (k*l))) :
    ∃ j, 0 < j ∧ 2*j < u*(k+l) ∧ IsSquare (Nat.totient (j*(u*(k+l)-j))) := by
  refine ⟨u*k, Nat.mul_pos hu hk, ?_, ?_⟩
  · have hlt : u*k < u*l := Nat.mul_lt_mul_of_pos_left hl hu
    rw [Nat.mul_add]
    omega
  · rw [Nat.mul_add, Nat.add_sub_cancel_left, show (u*k)*(u*l) = u^2*(k*l) by ring]
    rw [totient_scale (Nat.mul_pos hk (by omega)) hu hsub]
    exact (isSquare_iff_exists_sq _).mpr ⟨u, rfl⟩ |>.mul hs

private theorem seed_sixteen (u : ℕ) (hu : 0 < u)
    (hsub : u.primeFactors ⊆ ({2,3,5} : Finset ℕ)) :
    ∃ j, 0 < j ∧ 2*j < 16*u ∧ IsSquare (Nat.totient (j*(16*u-j))) := by
  have hr : (6*10 : ℕ).primeFactors = ({2,3,5} : Finset ℕ) := by
    rw [show 6*10 = 2^2*(3*5) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have h : u.primeFactors ⊆ (6*10 : ℕ).primeFactors := by
    rwa [hr]
  have hq : IsSquare (Nat.totient (6*10)) :=
    (isSquare_iff_exists_sq _).mpr ⟨4, by decide⟩
  obtain ⟨j,hj,hlt,hs⟩ := scale_witness 6 10 u (by decide) (by decide) hu h hq
  exact ⟨j,hj,by simpa [Nat.mul_comm] using hlt,by simpa [Nat.mul_comm] using hs⟩

theorem solution : OMA.R_oeis_a237523_R1_H3_R1.H1 :=
  ⟨scale_witness, seed_sixteen⟩

end A237523SmoothScaling

theorem OMA.solution : OMA.R_oeis_a237523_R1_H3_R1.H1 :=
  A237523SmoothScaling.solution
