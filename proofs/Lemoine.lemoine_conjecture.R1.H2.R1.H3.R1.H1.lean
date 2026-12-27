import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1

private theorem primeOfCoprime (x : ℕ) (lo : 105 < x) (hi : x ≤ 11001)
    (h : x.gcd (Nat.factorial 105) = 1) : x.Prime := by
  have hc := Nat.coprime_iff_gcd_eq_one.mpr h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, ?_⟩
  intro d hd hd' dvd
  have hs : x.sqrt < 105 := Nat.sqrt_lt.mpr (by omega)
  have h' := (hc.of_dvd_left dvd).eq_one_of_dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private def witness (i : ℕ) := (0x836b6d7f7f6d71716b6b6d716d6b717f6b9571896b6d6d836d7f6b71716b6b6b8b6b95836d8b6b7f83716d6b896d716d6b7f6b6d71716b6b8971716b6b8b957f6d7f6b83836d8b6d71716b6b6b6d836b6d6b836b716d6b716b6b6b8371836b7f6b717f6b836b716b6b8b6b6d6b6b83896d7f6b6d6b836b6d6b6b83716d6b8b95716d6b898b7f896d6d8b976d7f6b6d6b6b896d6d71896b836d716d6b6b716b6b7f6d6d7f6b836b >>> (8*i)) &&& 255

private theorem table : ∀ i : Fin 167,
    let q := witness i.val
    105 < q ∧ q ≤ 151 ∧ (q%6 = 1 ∨ q%6 = 5) ∧ q.gcd (Nat.factorial 105) = 1 ∧
      (10005+6*i.val-2*q).gcd (Nat.factorial 105) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n lo hi mod6 _ _ _ _ _ _ _
  let i : Fin 167 := ⟨(n-10005)/6, by omega⟩
  have h := table i
  dsimp only at h
  rw [show 10005+6*i.val = n by dsimp [i]; omega] at h
  let q := witness i.val
  obtain ⟨hq,hq',rq,primeQ,primeP⟩ := h
  change 105 < q at hq
  change q ≤ 151 at hq'
  change q%6 = 1 ∨ q%6 = 5 at rq
  change q.gcd (Nat.factorial 105) = 1 at primeQ
  change (n-2*q).gcd (Nat.factorial 105) = 1 at primeP
  exact ⟨n-2*q,q,primeOfCoprime _ (by omega) (by omega) primeP,
    primeOfCoprime _ hq (by omega) primeQ,by omega,by omega,by rcases rq with h|h <;> omega,by omega⟩
