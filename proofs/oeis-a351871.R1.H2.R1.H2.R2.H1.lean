import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2

-- Proof of hypothesis H1 of reduction oeis-a351871.R1.H2.R1.H2.R2.
-- Credit: @LiamQuatrevaux

/-!
# Even phase gcds force a constant ray

Under the H2 ray hypotheses, if every phase gcd `g i = gcd(b i, b (i+1))` is even,
then `v 0 = 0`.

The homogeneous recurrence `g i * v (i+2) = v i + v (i+1)` is cyclic, and every
`g i >= 2`.  At a maximum of the periodic sequence `v`, equality forces `g i = 2`
and both previous entries to be maximal.  Descending around the cycle shows all
`v i` are equal and all `g i = 2`.

Then the inhomogeneous recurrence becomes `2 * b (i+2) = 4 + b i + b (i+1)`.
The integer differences `d i = b (i+1) - b i` satisfy `2 * d (i+1) = 4 - d i`
and are cyclic (all `v i` are equal).  Hence `e i = 3 * d i - 4` satisfies
`2 * e (i+1) = - e i`, so its absolute value is divided by two every step and
must be zero after a cycle.  This gives `3 * d 0 = 4`, impossible over the integers.
-/

namespace OMA.A351871_H1_even_gcd

private def diff (b : ℕ → ℕ) (i : ℕ) : ℤ := (b (i + 1) : ℤ) - (b i : ℤ)

private def err (b : ℕ → ℕ) (i : ℕ) : ℤ := 3 * diff b i - 4

theorem H1_zero (P : ℕ) (b v : ℕ → ℕ)
    (hP3 : 3 ≤ P) (hP : 0 < P)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hmix : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hbP : b P = b 0 + v 0) (hbP1 : b (P + 1) = b 1 + v 1)
    (hvP : v P = v 0) (hvP1 : v (P + 1) = v 1)
    (hveven : ∀ i ≤ P + 1, Even (v i))
    (hgeven : ∀ i < P, Even ((b i).gcd (b (i + 1))))
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) :
    v 0 = 0 := by
  by_contra hv0
  have hv0pos : 0 < v 0 := Nat.pos_of_ne_zero hv0
  -- Pick a maximal entry among v 0, ..., v (P-1).
  classical
  obtain ⟨j0, hj0mem, hj0top⟩ :=
    Finset.exists_max_image (Finset.range P) (fun j => v j)
      ⟨0, Finset.mem_range.mpr hP⟩
  have hj0P : j0 < P := Finset.mem_range.mp hj0mem
  let M := v j0
  have htop : ∀ j < P, v j ≤ M := by
    intro j hj
    exact hj0top j (Finset.mem_range.mpr hj)
  have hMpos : 0 < M := lt_of_lt_of_le hv0pos (htop 0 hP)
  -- Every phase gcd is even and positive, hence at least two.
  have hg2le : ∀ i < P, 2 ≤ (b i).gcd (b (i + 1)) := by
    intro i hi
    have hgpos : 0 < (b i).gcd (b (i + 1)) :=
      Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
    have hgeven_i := hgeven i hi
    have hne : (b i).gcd (b (i + 1)) ≠ 0 := by omega
    exact Nat.one_lt_of_ne_zero_of_even hne hgeven_i
  -- Backward step at an index j >= 2.
  have step2 : ∀ j, 2 ≤ j → j < P → v j = M →
      v (j - 1) = M ∧ v (j - 2) = M ∧ (b (j - 2)).gcd (b (j - 1)) = 2 := by
    intro j hj2 hjP hvj
    let i := j - 2
    have hiP : i < P := by omega
    have hgpos : 0 < (b i).gcd (b (i + 1)) :=
      Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
    have hg2 : 2 ≤ (b i).gcd (b (i + 1)) := hg2le i hiP
    have hr := hrec i hiP
    dsimp only at hr
    have hgv := hr.2.1
    have hidx : i + 2 = j := by omega
    have heq : (b i).gcd (b (i + 1)) * M = v i + v (i + 1) := by
      rw [← hvj, ← hidx]
      exact hgv
    have hMi : v i ≤ M := htop i hiP
    have hMi1 : v (i + 1) ≤ M := htop (i + 1) (by omega)
    have hlow : 2 * M ≤ (b i).gcd (b (i + 1)) * M :=
      Nat.mul_le_mul_right M hg2
    have hup : (b i).gcd (b (i + 1)) * M ≤ 2 * M := by omega
    have hprod : (b i).gcd (b (i + 1)) * M = 2 * M := le_antisymm hup hlow
    have hgEq : (b i).gcd (b (i + 1)) = 2 :=
      Nat.eq_of_mul_eq_mul_right hMpos hprod
    have hboth : v i = M ∧ v (i + 1) = M := by omega
    have hi1 : i + 1 = j - 1 := by omega
    have hi2 : i = j - 2 := by omega
    have hi3 : j - 2 + 1 = j - 1 := by omega
    have hgEq' : (b (j - 2)).gcd (b (j - 1)) = 2 := by
      have h := hgEq
      rw [hi2] at h
      rwa [hi3] at h
    exact ⟨by simpa [hi1] using hboth.2, by simpa [hi2] using hboth.1, hgEq'⟩
  -- Wrap step at j = 1.
  have step1 : v 1 = M →
      v 0 = M ∧ v (P - 1) = M ∧ (b (P - 1)).gcd (b P) = 2 := by
    intro hv1
    have hiP : P - 1 < P := by omega
    have hgpos : 0 < (b (P - 1)).gcd (b P) :=
      Nat.gcd_pos_of_pos_left _ (hpos (P - 1) (by omega))
    have hg2 : 2 ≤ (b (P - 1)).gcd (b P) := by
      have h := hg2le (P - 1) hiP
      have hsub : P - 1 + 1 = P := by omega
      rwa [hsub] at h
    have hr := hrec (P - 1) hiP
    dsimp only at hr
    have hgv := hr.2.1
    have hidx : P - 1 + 2 = P + 1 := by omega
    have hidx2 : P - 1 + 1 = P := by omega
    have hMP1 : v (P + 1) = M := by rw [hvP1]; exact hv1
    have heq : (b (P - 1)).gcd (b P) * M =
        v (P - 1) + v P := by
      rw [hidx, hidx2] at hgv
      rw [hMP1] at hgv
      exact hgv
    rw [hvP] at heq
    have hMi : v (P - 1) ≤ M := htop (P - 1) (by omega)
    have hM0 : v 0 ≤ M := htop 0 hP
    have hlow : 2 * M ≤ (b (P - 1)).gcd (b P) * M :=
      Nat.mul_le_mul_right M hg2
    have hup : (b (P - 1)).gcd (b P) * M ≤ 2 * M := by omega
    have hprod : (b (P - 1)).gcd (b P) * M = 2 * M := le_antisymm hup hlow
    have hgEq : (b (P - 1)).gcd (b P) = 2 :=
      Nat.eq_of_mul_eq_mul_right hMpos hprod
    have hboth : v (P - 1) = M ∧ v 0 = M := by omega
    exact ⟨hboth.2, hboth.1, hgEq⟩
  -- Wrap step at j = 0.
  have step0 : v 0 = M →
      v (P - 1) = M ∧ v (P - 2) = M ∧ (b (P - 2)).gcd (b (P - 1)) = 2 := by
    intro hv0M
    have hiP : P - 2 < P := by omega
    have hgpos : 0 < (b (P - 2)).gcd (b (P - 1)) :=
      Nat.gcd_pos_of_pos_left _ (hpos (P - 2) (by omega))
    have hg2 : 2 ≤ (b (P - 2)).gcd (b (P - 1)) := by
      have h := hg2le (P - 2) hiP
      have hsub : P - 2 + 1 = P - 1 := by omega
      rwa [hsub] at h
    have hr := hrec (P - 2) hiP
    dsimp only at hr
    have hgv := hr.2.1
    have hidx : P - 2 + 2 = P := by omega
    have hidx2 : P - 2 + 1 = P - 1 := by omega
    have heq : (b (P - 2)).gcd (b (P - 1)) * M =
        v (P - 2) + v (P - 1) := by
      rw [hidx, hidx2] at hgv
      rw [hvP, hv0M] at hgv
      exact hgv
    have hMi : v (P - 2) ≤ M := htop (P - 2) (by omega)
    have hMi1 : v (P - 1) ≤ M := htop (P - 1) (by omega)
    have hlow : 2 * M ≤ (b (P - 2)).gcd (b (P - 1)) * M :=
      Nat.mul_le_mul_right M hg2
    have hup : (b (P - 2)).gcd (b (P - 1)) * M ≤ 2 * M := by omega
    have hprod : (b (P - 2)).gcd (b (P - 1)) * M = 2 * M := le_antisymm hup hlow
    have hgEq : (b (P - 2)).gcd (b (P - 1)) = 2 :=
      Nat.eq_of_mul_eq_mul_right hMpos hprod
    have hboth : v (P - 2) = M ∧ v (P - 1) = M := by omega
    exact ⟨hboth.2, hboth.1, hgEq⟩
  -- Immediate predecessor of a maximum is a maximum.
  have back_pos : ∀ j < P, 0 < j → v j = M → v (j - 1) = M := by
    intro j hjP hjpos hvj
    rcases Nat.lt_or_ge 1 j with hlt | hge
    · exact (step2 j (by omega) hjP hvj).1
    · have hj1 : j = 1 := by omega
      subst j
      exact (step1 hvj).1
  -- Maximality descends to index zero.
  have to_zero : ∀ j ≤ P - 1, v j = M → v 0 = M := by
    intro j
    induction j with
    | zero => intro _ h; exact h
    | succ j ih =>
        intro hjle hvj
        have hjP : j + 1 < P := by omega
        have hposj : 0 < j + 1 := by omega
        have hp := back_pos (j + 1) hjP hposj hvj
        have hj : j ≤ P - 1 := by omega
        exact ih hj (by simpa using hp)
  -- Starting from the top index P - 1, every index is maximal.
  have all_max_from_top : v (P - 1) = M → ∀ j ≤ P - 1, v j = M := by
    intro htopM j hj
    have aux : ∀ d ≤ P - 1, v (P - 1 - d) = M := by
      intro d
      induction d with
      | zero => intro _; simpa using htopM
      | succ d ih =>
          intro hdle
          have hdle' : d ≤ P - 1 := by omega
          have hidx := ih hdle'
          have hidxpos : 0 < P - 1 - d := by omega
          have hidxP : P - 1 - d < P := by omega
          have hp := back_pos (P - 1 - d) hidxP hidxpos hidx
          have hsub : P - 1 - d - 1 = P - 1 - (d + 1) := by omega
          rw [hsub] at hp
          exact hp
    have hd := aux (P - 1 - j) (by omega)
    have hsub : P - 1 - (P - 1 - j) = j := by omega
    simpa [hsub] using hd
  -- Obtain v 0 = M and propagate around the wrap.
  have hmax0 : v 0 = M := by
    by_cases hj0zero : j0 = 0
    · simpa [M, hj0zero]
    · have hj0pos : 0 < j0 := by omega
      exact to_zero j0 (by omega) (by simp [M])
  have hmaxPm1 : v (P - 1) = M := (step0 hmax0).1
  have all_max : ∀ j ≤ P - 1, v j = M := all_max_from_top hmaxPm1
  have hv1M : v 1 = M := all_max 1 (by omega)
  have hv1eqv0 : v 1 = v 0 := by rw [hv1M, hmax0]
  -- All phase gcds equal two.
  have hgall2 : ∀ i < P, (b i).gcd (b (i + 1)) = 2 := by
    intro i hi
    by_cases hlt : i + 2 < P
    · have hvj : v (i + 2) = M := all_max (i + 2) (by omega)
      have hstep := step2 (i + 2) (by omega) hlt hvj
      have h2 := hstep.2.2
      have hi2a : i + 2 - 2 = i := by omega
      have hi2b : i + 2 - 1 = i + 1 := by omega
      rw [hi2a, hi2b] at h2
      exact h2
    · have hi_cases : i = P - 2 ∨ i = P - 1 := by omega
      rcases hi_cases with hi2 | hi1
      · subst i
        have hsub : P - 2 + 1 = P - 1 := by omega
        simpa [hsub] using (step0 hmax0).2.2
      · subst i
        have hsub : P - 1 + 1 = P := by omega
        simpa [hsub] using (step1 hv1M).2.2
  -- The inhomogeneous recurrence is now 2 b(i+2) = 4 + b i + b(i+1).
  have hbrec : ∀ i < P, 2 * b (i + 2) = 4 + b i + b (i + 1) := by
    intro i hi
    have hri := hrec i hi
    dsimp only at hri
    have hg := hgall2 i hi
    have hr := hri.1
    rw [hg] at hr
    norm_num at hr ⊢
    omega
  -- Difference recurrence.
  have hdiff : ∀ i < P, 2 * diff b (i + 1) = 4 - diff b i := by
    intro i hi
    have h := hbrec i hi
    have hcast : (2 : ℤ) * (b (i + 2) : ℤ) =
        4 + (b i : ℤ) + (b (i + 1) : ℤ) := by exact_mod_cast h
    dsimp [diff]
    push_cast
    linear_combination hcast
  have hdiffP : diff b P = diff b 0 := by
    dsimp [diff]
    rw [hbP1, hbP, hv1eqv0]
    push_cast
    ring
  -- Error recurrence: err(i) = -2 err(i+1).
  have herr : ∀ i < P, 2 * err b (i + 1) = - err b i := by
    intro i hi
    have h := hdiff i hi
    dsimp [err]
    linear_combination (3 : ℤ) * h
  have herrP : err b P = err b 0 := by
    dsimp [err]
    rw [hdiffP]
  -- Absolute values shrink by two every step and must be cyclic.
  have habs : ∀ i < P, 2 * (err b (i + 1)).natAbs = (err b i).natAbs := by
    intro i hi
    have h := herr i hi
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_neg] using this
  have habs_iter : ∀ k ≤ P, (2 : ℕ)^k * (err b k).natAbs = (err b 0).natAbs := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hkP : k < P := by omega
        have hstep := habs k hkP
        calc
          (2 : ℕ)^(k + 1) * (err b (k + 1)).natAbs =
              (2 : ℕ)^k * (2 * (err b (k + 1)).natAbs) := by ring
          _ = (2 : ℕ)^k * (err b k).natAbs := by rw [hstep]
          _ = (err b 0).natAbs := ih (by omega)
  have habsP := habs_iter P le_rfl
  rw [herrP] at habsP
  have htwo : 2 ≤ (2 : ℕ)^P := by
    have h1 : (2 : ℕ)^1 ≤ (2 : ℕ)^P :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ P)
    simpa using h1
  have hzero_abs : (err b 0).natAbs = 0 := by
    by_contra hne
    have hpos_abs : 0 < (err b 0).natAbs := Nat.pos_of_ne_zero hne
    have hle : 2 * (err b 0).natAbs ≤ (2 : ℕ)^P * (err b 0).natAbs :=
      Nat.mul_le_mul_right _ htwo
    omega
  have herr0 : err b 0 = 0 := Int.natAbs_eq_zero.mp hzero_abs
  dsimp [err, diff] at herr0
  omega

end OMA.A351871_H1_even_gcd

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R1_H2_R2.H1 := by
  intro P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 hveven hgeven hrec
  exact OMA.A351871_H1_even_gcd.H1_zero P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 hveven hgeven hrec
