import OMAReductions.R_oeis_a068869_R1_H1_R2

namespace FactorialABC

/-- At a prime successor the first Wilson residue and the corrected quotient give an exact test. -/
theorem wilson_test {n : ℕ} (hn : 6 ≤ n) (hp : (n+1).Prime) :
    let p := n+1
    let W := (n.factorial+1)/p
    IsSquare (n.factorial+n^2) ↔ W % p = 2 ∧ IsSquare ((W+p-2)/p) := by
  dsimp only
  let p := n+1
  let W := (n.factorial+1)/p
  change IsSquare (n.factorial+n^2) ↔ W % p = 2 ∧ IsSquare ((W+p-2)/p)
  have hp0 : 0 < p := hp.pos
  have hp2 : 2 < p := by dsimp [p]; omega
  have hd : p ∣ n.factorial+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    have h := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp
    simp only [Nat.add_sub_cancel] at h
    change (n.factorial : ZMod (n+1)) + 1 = 0
    rw [h,neg_add_cancel]
  have hW : p*W = n.factorial+1 := Nat.mul_div_cancel' hd
  let U := W+p-2
  have hU : U+2=W+p := Nat.sub_add_cancel (show 2 ≤ W+p from hp2.le.trans (Nat.le_add_left p W))
  have identity : n.factorial+n^2=p*U := by
    have h := congrArg (p*·) hU
    dsimp [p] at h hW ⊢
    nlinarith
  constructor
  · rintro ⟨y,hy⟩
    have d : p ∣ y*y := by rw [←hy,identity]; exact dvd_mul_right _ _
    obtain ⟨z,hz⟩ := (hp.dvd_mul.mp d).elim id id
    have he : U = p*(z*z) := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [←identity,hy,hz]; ring
    have hmod := congrArg (· % p) hU
    rw [he] at hmod
    simp [Nat.add_mod, Nat.mod_eq_of_lt hp2] at hmod
    refine ⟨hmod.symm, z, ?_⟩
    change U/p=z*z
    simp [he]
  · rintro ⟨hr,z,hz⟩
    have hW' := Nat.mod_add_div W p
    rw [hr] at hW'
    have he : U = p*(W/p+1) := by rw [Nat.mul_add_one]; omega
    change U/p=z*z at hz
    rw [he,Nat.mul_div_cancel_left _ hp0] at hz
    refine ⟨p*z,?_⟩
    rw [identity,he,hz]; ring
end FactorialABC

theorem OMA.solution : OMA.R_oeis_a068869_R1_H1_R2.H1 := fun _ hn hp => FactorialABC.wilson_test hn hp
