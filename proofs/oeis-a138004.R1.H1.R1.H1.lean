import OMAReductions.R_oeis_a138004_R1_H1_R1

-- Step oeis-a138004.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a138004.R1.H1.R1
-- Credit: @chrisneeley

private def pow2ModFuel (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    if n = 0 then 1 % m
    else
      let half := pow2ModFuel m fuel (n / 2)
      let sq := (half * half) % m
      if n % 2 = 0 then sq else (sq * 2) % m

private lemma pow2ModFuel_eq (m : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel → pow2ModFuel m fuel n = 2 ^ n % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by simp at hn; omega
    subst h0; simp [pow2ModFuel]
  | succ fuel ih =>
    intro n hn
    rw [pow2ModFuel]
    by_cases h0 : n = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [ih (n / 2) hhalf]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hdecomp : n = n / 2 + n / 2 := by omega
        conv_rhs => rw [hdecomp, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · simp only [hev, ↓reduceIte]
        have hdecomp : n = n / 2 + n / 2 + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_add]
        simp [Nat.mul_mod]

set_option maxRecDepth 4000 in
private lemma no_wieferich_le_300 :
    ∀ p ∈ Finset.Icc 3 300, p % 2 = 1 →
      (∀ d ∈ ([3, 5, 7, 11, 13, 17] : List ℕ), d < p → p % d ≠ 0) →
      pow2ModFuel (p * p) 9 (p - 1) ≠ 1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a138004_R1_H1_R1.H1 := by
  intro p r m hp300 hp hodd _ _ _ hwie _ _
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hpmod2 : p % 2 = 1 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hndvd : ∀ d ∈ ([3, 5, 7, 11, 13, 17] : List ℕ), d < p → p % d ≠ 0 := by
    intro d hd hlt h0
    have hd1 : 1 < d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
  have hne : pow2ModFuel (p * p) 9 (p - 1) ≠ 1 :=
    no_wieferich_le_300 p (Finset.mem_Icc.mpr ⟨hp3, hp300⟩) hpmod2 hndvd
  rw [pow2ModFuel_eq (p * p) 9 (p - 1) (by omega)] at hne
  have hpow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hpp : 1 < p * p := by nlinarith
  have hdvd' : p * p ∣ 2 ^ (p - 1) - 1 := by simpa [sq] using hwie
  have hmod1 : 2 ^ (p - 1) % (p * p) = 1 := by
    rcases hdvd' with ⟨c, hc⟩
    have heq : 2 ^ (p - 1) = p * p * c + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hpp]
  exact absurd hmod1 hne
