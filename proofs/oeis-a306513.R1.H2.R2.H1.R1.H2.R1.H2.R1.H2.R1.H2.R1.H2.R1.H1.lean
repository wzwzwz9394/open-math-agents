import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem primeTest (x : ℕ) (lo : 51 < x) (hi : x ≤ 2502)
    (h : x.gcd (Nat.factorial 51) = 1) : x.Prime := by
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro d hd hd' dvd
  have hs : x.sqrt < 51 := Nat.sqrt_lt.mpr (by omega)
  have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private def witness (i : ℕ) := (0xd5de78ef70b57b3dabd86d5dbd76d5ec76b25dbd7ad5ae76b3e4c786f5db586eddbd8ed61bb7725ac97b1dabd6ad61c77725dbd7ad5ac9d74ded36b0e3bb92ee1bd >>> (7*i)) &&& 127

private theorem table : ∀ i : Fin 75,
    let p := witness i.val
    51 < p ∧ p ≤ 107 ∧ p.gcd (Nat.factorial 51) = 1 ∧
      (2204+4*i.val-p).gcd (Nat.factorial 51) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ho
  obtain ⟨k,hk⟩ := ho
  let i : Fin 75 := ⟨k-550,by omega⟩
  have h := table i
  dsimp only at h
  rw [show 2204+4*i.val = 2*n+2 by dsimp [i]; omega] at h
  let p := witness i.val
  obtain ⟨hp,hp',ep,eq⟩ := h
  change 51 < p at hp
  change p ≤ 107 at hp'
  change p.gcd (Nat.factorial 51) = 1 at ep
  change (2*n+2-p).gcd (Nat.factorial 51) = 1 at eq
  exact ⟨p,2*n+2-p,primeTest _ hp (by omega) ep,primeTest _ (by omega) (by omega) eq,by omega⟩
