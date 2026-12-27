import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step mo-504306.R2.H1.R1.H1.R1.H1.R1.H1.R1.H4
-- Credit: @minimumnz

open Finset Polynomial

private lemma exceptional {ι : Type} [Fintype ι] (z : ι → ℤ) (hz : Function.Injective z) :
    ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
      Function.Injective (fun i => (z i : ZMod p)) := by
  classical
  refine ⟨univ.biUnion (fun i => univ.biUnion (fun j =>
    (z i - z j).natAbs.primeFactors)), ?_⟩
  intro p hp h
  intro i j hij
  by_contra ne
  have hz' : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne ne)
  have divides : (p : ℤ) ∣ z i - z j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr hij
  apply h
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
    Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp divides, by simpa using hz'⟩⟩⟩

/-- Discarding the primes at which marks collide costs a constant
depending only on the marks, even if the polynomial vanishes at a mark. -/
theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro z hz
  obtain ⟨S,separated⟩ := exceptional z hz
  let C (p : ℕ) := (max 1 p)^3
  have one (p : ℕ) : 1 ≤ C p := one_le_pow₀ (le_max_left 1 p)
  refine ⟨∏ _i : Fin 49, ∏ p ∈ S, C p, ?_⟩
  intro f hf weight
  have bound (p : ℕ) (hp : p.Prime) (x : ℤ) : weight p x ≤ C p := by
    let _ : Fact p.Prime := ⟨hp⟩
    let g := f.map (Int.castRingHom (ZMod p))
    have e : g.roots.count (x : ZMod p) ≤ 3 :=
      (Multiset.count_le_card _ _).trans
        ((Polynomial.card_roots' g).trans (Polynomial.natDegree_map_le.trans hf))
    simp only [weight, dif_pos hp]
    exact (Nat.pow_le_pow_right hp.pos e).trans (Nat.pow_le_pow_left (le_max_right 1 p) 3)
  rw [← prod_mul_distrib]
  apply prod_le_prod'
  intro i _
  let P := (f.eval (z i)).natAbs.primeFactors
  let kept (p : ℕ) := if Function.Injective (fun j => (z j : ZMod p)) then weight p (z i) else 1
  have localBound (p : ℕ) (h : p ∈ P) :
      weight p (z i) ≤ (if p ∈ S then C p else 1) * kept p := by
    have hp := Nat.prime_of_mem_primeFactors h
    by_cases bad : p ∈ S
    · rw [if_pos bad]
      unfold kept
      split
      · exact le_mul_of_one_le_left (Nat.zero_le _) (one p)
      · rw [mul_one]
        exact bound p hp _
    · simp only [kept, if_neg bad, if_pos (separated p hp bad), one_mul, le_refl]
  have small : (∏ p ∈ P, if p ∈ S then C p else 1) ≤ ∏ p ∈ S, C p := by
    rw [← prod_filter]
    exact prod_le_prod_of_subset_of_one_le (fun _ h => (mem_filter.mp h).2)
      (fun _ _ => Nat.zero_le _) (fun p _ _ => one p)
  calc
    (∏ p ∈ P, weight p (z i)) ≤ ∏ p ∈ P, (if p ∈ S then C p else 1) * kept p :=
      prod_le_prod' localBound
    _ = (∏ p ∈ P, if p ∈ S then C p else 1) * ∏ p ∈ P, kept p := prod_mul_distrib
    _ ≤ (∏ p ∈ S, C p) * ∏ p ∈ P, kept p := Nat.mul_le_mul_right _ small
