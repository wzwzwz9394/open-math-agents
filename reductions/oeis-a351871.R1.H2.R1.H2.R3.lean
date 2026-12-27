import OMAReductions.R_oeis_a351871_R1_H2_R1

-- Reduction oeis-a351871.R1.H2.R1.H2.R3
-- Credit: @LiamQuatrevaux

/-!
# Ray reduction excluding the missing-unit case

Under the drifting-ray hypotheses of `oeis-a351871.R1.H2.R1.H2`, any nonzero increment
sequence is even.  If all phase gcds are even, that is left as H1.  If some phase gcd
is odd and none equals one, every phase gcd is at least two; the maximum principle on
the cyclic homogeneous recurrence then forces every phase gcd to equal two, contradicting
an odd one.  Hence only two cases remain: all phase gcds even, or some phase gcd equals one.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R3

private theorem dvd_of_dvd_add {g a b : ℕ} (hg : 0 < g)
    (ha : g ∣ a) (hab : g ∣ a + b) : g ∣ b := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hab
  have hle : s ≤ t := by
    have hmul : g * s ≤ g * t := by
      rw [← hs, ← ht]
      omega
    exact Nat.le_of_mul_le_mul_left hmul hg
  refine ⟨t - s, ?_⟩
  have hcalc : g * (t - s) + g * s = g * t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  rw [← hs, ← ht] at hcalc
  omega

private theorem out_eq {x y z : ℕ} (hx : 0 < x)
    (h : x.gcd y * z = (x.gcd y)^2 + x + y) :
    z = x.gcd y + (x + y) / x.gcd y := by
  have hg : 0 < x.gcd y := Nat.gcd_pos_of_pos_left y hx
  have hdiv : x.gcd y * ((x + y) / x.gcd y) = x + y :=
    Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.mul_add, hdiv]
  rw [pow_two] at h
  omega

private theorem step_mixed {x y : ℕ} (hm : ¬ (Odd x ∧ Odd y)) :
    ¬ (Odd y ∧ Odd (x.gcd y + (x + y) / x.gcd y)) := by
  rintro ⟨oy, oz⟩
  let g := x.gcd y
  let q := (x + y) / g
  have hgdiv : g ∣ y := Nat.gcd_dvd_right x y
  have og : Odd g := oy.of_dvd_nat hgdiv
  have hmul : g * q = x + y := by
    dsimp [g, q]
    exact Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  have hz : Odd (g + q) := by simpa [g, q] using oz
  have hqeven : Even q := (Nat.odd_add.mp hz).mp og
  have hprodEven : Even (g * q) := hqeven.mul_left g
  have hsumEven : Even (x + y) := by
    simpa [hmul] using hprodEven
  have hxodd : Odd x := (Nat.even_add'.mp hsumEven).mpr oy
  exact hm ⟨hxodd, oy⟩

private theorem pair_zero_mixed (P : ℕ) (b v : ℕ → ℕ)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hmix : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) :
    ∀ i ≤ P, ¬ (Odd (b i) ∧ Odd (b (i + 1))) := by
  intro i
  induction i with
  | zero => intro _; exact hmix
  | succ i ih =>
      intro hi
      have hiP : i < P := by omega
      have hprev := ih (by omega)
      have hr := hrec i hiP
      dsimp only at hr
      have hbeq : b (i + 1 + 1) =
          (b i).gcd (b (i + 1)) + (b i + b (i + 1)) / (b i).gcd (b (i + 1)) :=
        out_eq (hpos i (by omega)) (by simpa [Nat.add_assoc] using hr.1)
      have hstep := step_mixed (x := b i) (y := b (i + 1)) hprev
      rw [← hbeq] at hstep
      simpa [Nat.add_assoc] using hstep

private theorem shifted_eq (P : ℕ) (b v : ℕ → ℕ)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g)
    (i : ℕ) (hi : i + 1 < P) :
    (b i + v i).gcd (b (i + 1) + v (i + 1)) = (b i).gcd (b (i + 1)) ∧
    b (i + 2) + v (i + 2) =
      (b i).gcd (b (i + 1)) +
        ((b i + v i) + (b (i + 1) + v (i + 1))) / (b i).gcd (b (i + 1)) := by
  have hiP : i < P := by omega
  have hr := hrec i hiP
  dsimp only at hr
  have hgb : (b i).gcd (b (i + 1)) * b (i + 2) =
      (b i).gcd (b (i + 1))^2 + b i + b (i + 1) := hr.1
  have hgv : (b i).gcd (b (i + 1)) * v (i + 2) = v i + v (i + 1) := hr.2.1
  have hg1 : (b i + v i).gcd (b (i + 1) + v (i + 1)) =
      (b i).gcd (b (i + 1)) := by
    have hk := hr.2.2 1 (by omega)
    simpa [one_mul] using hk
  refine ⟨hg1, ?_⟩
  have hgpos : 0 < (b i).gcd (b (i + 1)) := Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
  have hd1 : (b i).gcd (b (i + 1)) ∣ b i + v i := by
    rw [← hg1]
    exact Nat.gcd_dvd_left _ _
  have hd2 : (b i).gcd (b (i + 1)) ∣ b (i + 1) + v (i + 1) := by
    rw [← hg1]
    exact Nat.gcd_dvd_right _ _
  have hdvd : (b i).gcd (b (i + 1)) ∣
      (b i + v i) + (b (i + 1) + v (i + 1)) := Nat.dvd_add hd1 hd2
  have hadd : (b i).gcd (b (i + 1)) * (b (i + 2) + v (i + 2)) =
      (b i).gcd (b (i + 1))^2 + (b i + v i) + (b (i + 1) + v (i + 1)) := by
    rw [Nat.mul_add, hgb, hgv]
    omega
  have hd : (b i).gcd (b (i + 1)) *
        ((b i).gcd (b (i + 1)) +
          ((b i + v i) + (b (i + 1) + v (i + 1))) / (b i).gcd (b (i + 1))) =
      (b i).gcd (b (i + 1))^2 + (b i + v i) + (b (i + 1) + v (i + 1)) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hdvd, pow_two]
    omega
  exact Nat.eq_of_mul_eq_mul_left hgpos (hadd.trans hd.symm)

private theorem pair_one_mixed (P : ℕ) (b v : ℕ → ℕ)
    (_hP : 0 < P)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hmix : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hbP : b P = b 0 + v 0) (hbP1 : b (P + 1) = b 1 + v 1)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) :
    ∀ i < P, ¬ (Odd (b i + v i) ∧ Odd (b (i + 1) + v (i + 1))) := by
  have hzero := pair_zero_mixed P b v hpos hmix hrec
  have hbase : ¬ (Odd (b P) ∧ Odd (b (P + 1))) := hzero P le_rfl
  have hbase' : ¬ (Odd (b 0 + v 0) ∧ Odd (b 1 + v 1)) := by
    simpa [hbP, hbP1] using hbase
  intro i
  induction i with
  | zero => intro _; exact hbase'
  | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hsh := shifted_eq P b v hpos hrec i (by omega)
      have hstep := step_mixed (x := b i + v i) (y := b (i + 1) + v (i + 1))
        hprev
      rw [hsh.1] at hstep
      have hidx : i + 1 + 1 = i + 2 := by omega
      rw [hidx, hsh.2]
      simpa using hstep

private theorem odd_sum_of_gcd_odd {x y g : ℕ} (hg : Odd g)
    (hgcd : g = x.gcd y) (hm : ¬ (Odd x ∧ Odd y)) : Odd (x + y) := by
  have hnotbotheven : ¬ (Even x ∧ Even y) := by
    rintro ⟨hx, hy⟩
    have h2x : 2 ∣ x := even_iff_two_dvd.mp hx
    have h2y : 2 ∣ y := even_iff_two_dvd.mp hy
    have h2g : 2 ∣ g := by
      rw [hgcd]
      exact Nat.dvd_gcd h2x h2y
    have heg : Even g := even_iff_two_dvd.mpr h2g
    exact (Nat.not_even_iff_odd.mpr hg) heg
  rcases Nat.even_or_odd x with hxe | hxo
  · rcases Nat.even_or_odd y with hye | hyo
    · exact False.elim (hnotbotheven ⟨hxe, hye⟩)
    · exact hxe.add_odd hyo
  · rcases Nat.even_or_odd y with hye | hyo
    · exact hxo.add_even hye
    · exact False.elim (hm ⟨hxo, hyo⟩)

private theorem parity_adjacent (P : ℕ) (b v : ℕ → ℕ)
    (hP : 0 < P)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hmix : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hbP : b P = b 0 + v 0) (hbP1 : b (P + 1) = b 1 + v 1)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) :
    ∀ i < P, (Even (v i) ↔ Even (v (i + 1))) := by
  have hz := pair_zero_mixed P b v hpos hmix hrec
  have ho := pair_one_mixed P b v hP hpos hmix hbP hbP1 hrec
  intro i hi
  have hr := hrec i hi
  dsimp only at hr
  have hgpos : 0 < (b i).gcd (b (i + 1)) := Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
  have hg1 : (b i + v i).gcd (b (i + 1) + v (i + 1)) = (b i).gcd (b (i + 1)) := by
    have hk := hr.2.2 1 (by omega)
    simpa [one_mul] using hk
  have hd1 : (b i).gcd (b (i + 1)) ∣ b i + v i := by
    rw [← hg1]; exact Nat.gcd_dvd_left _ _
  have hd2 : (b i).gcd (b (i + 1)) ∣ b (i + 1) + v (i + 1) := by
    rw [← hg1]; exact Nat.gcd_dvd_right _ _
  have hgdiv1 : (b i).gcd (b (i + 1)) ∣ v i :=
    dvd_of_dvd_add hgpos (Nat.gcd_dvd_left _ _) hd1
  have hgdiv2 : (b i).gcd (b (i + 1)) ∣ v (i + 1) :=
    dvd_of_dvd_add hgpos (Nat.gcd_dvd_right _ _) hd2
  have hsum : Even (v i + v (i + 1)) := by
    rcases Nat.even_or_odd ((b i).gcd (b (i + 1))) with hgE | hgO
    · obtain ⟨a, ha⟩ := hgdiv1
      obtain ⟨c, hc⟩ := hgdiv2
      have he1 : Even (v i) := by
        rw [ha]
        exact hgE.mul_right a
      have he2 : Even (v (i + 1)) := by
        rw [hc]
        exact hgE.mul_right c
      exact Nat.even_add.mpr ⟨fun _ => he2, fun _ => he1⟩
    · have hodd0 : Odd (b i + b (i + 1)) :=
        odd_sum_of_gcd_odd hgO rfl (hz i (by omega))
      have hodd1 : Odd ((b i + v i) + (b (i + 1) + v (i + 1))) :=
        odd_sum_of_gcd_odd hgO hg1.symm (ho i hi)
      have heq : (b i + v i) + (b (i + 1) + v (i + 1)) =
          (b i + b (i + 1)) + (v i + v (i + 1)) := by ring
      rw [heq] at hodd1
      exact (Nat.odd_add.mp hodd1).mp hodd0
  exact Nat.even_add.mp hsum

private theorem all_even (P : ℕ) (b v : ℕ → ℕ)
    (hP : 0 < P)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hmix : ¬ (Odd (b 0) ∧ Odd (b 1)))
    (hbP : b P = b 0 + v 0) (hbP1 : b (P + 1) = b 1 + v 1)
    (hvP1 : v (P + 1) = v 1)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g)
    (hv0 : v 0 ≠ 0) :
    ∀ i ≤ P + 1, Even (v i) := by
  have hpar := parity_adjacent P b v hP hpos hmix hbP hbP1 hrec
  have hsameP : ∀ i ≤ P, Even (v i) ↔ Even (v 0) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
        intro hi
        have hiP : i < P := by omega
        exact (hpar i hiP).symm.trans (ih (by omega))
  have hsame : ∀ i ≤ P + 1, Even (v i) ↔ Even (v 0) := by
    intro i hi
    by_cases hle : i ≤ P
    · exact hsameP i hle
    · have hiP1 : i = P + 1 := by omega
      subst i
      rw [hvP1]
      have h01 := hpar 0 hP
      exact h01.symm
  have hnotodd : ¬ Odd (v 0) := by
    intro h0odd
    have allodd : ∀ i ≤ P + 1, Odd (v i) := by
      intro i hi
      have hiff := hsame i hi
      have hnotEven0 : ¬ Even (v 0) := (Nat.not_even_iff_odd).mpr h0odd
      have hnotEveni : ¬ Even (v i) := fun he => hnotEven0 (hiff.mp he)
      exact (Nat.not_even_iff_odd).mp hnotEveni
    have hgEven : ∀ i < P, Even ((b i).gcd (b (i + 1))) := by
      intro i hi
      have hr := hrec i hi
      dsimp only at hr
      have hv2 := hr.2.1
      have hvi : Odd (v i) := allodd i (by omega)
      have hvi1 : Odd (v (i + 1)) := allodd (i + 1) (by omega)
      have hvi2 : Odd (v (i + 2)) := allodd (i + 2) (by omega)
      have hsumEven : Even (v i + v (i + 1)) := Odd.add_odd hvi hvi1
      have hprodEven : Even ((b i).gcd (b (i + 1)) * v (i + 2)) := by
        rw [hv2]
        exact hsumEven
      rw [Nat.even_mul] at hprodEven
      rcases hprodEven with hgE | hvE
      · exact hgE
      · exact False.elim (((Nat.not_even_iff_odd).mpr hvi2) hvE)
    have hr0 := hrec 0 hP
    dsimp only at hr0
    have hg1 : (b 0 + v 0).gcd (b 1 + v 1) = (b 0).gcd (b 1) := by
      have hk := hr0.2.2 1 (by omega)
      simpa [one_mul] using hk
    have hd1 : (b 0).gcd (b 1) ∣ b 0 + v 0 := by
      rw [← hg1]; exact Nat.gcd_dvd_left _ _
    have hgpos : 0 < (b 0).gcd (b 1) := Nat.gcd_pos_of_pos_left _ (hpos 0 (by omega))
    have hgdiv0 : (b 0).gcd (b 1) ∣ v 0 :=
      dvd_of_dvd_add hgpos (Nat.gcd_dvd_left _ _) hd1
    have hg0Even : Even ((b 0).gcd (b 1)) := hgEven 0 hP
    obtain ⟨a, ha⟩ := hgdiv0
    have hv0Even : Even (v 0) := by
      rw [ha]
      exact hg0Even.mul_right a
    exact ((Nat.not_even_iff_odd).mpr h0odd) hv0Even
  have h0even : Even (v 0) := by
    rcases Nat.even_or_odd (v 0) with h | h
    · exact h
    · exact False.elim (hnotodd h)
  intro i hi
  exact (hsame i hi).mpr h0even


private theorem all_two_of_ge_two (P : ℕ) (b v : ℕ → ℕ)
    (hP3 : 3 ≤ P) (hP : 0 < P)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hvP : v P = v 0) (hvP1 : v (P + 1) = v 1)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g)
    (hv0 : v 0 ≠ 0)
    (hge2 : ∀ i < P, 2 ≤ (b i).gcd (b (i + 1))) :
    ∀ i < P, (b i).gcd (b (i + 1)) = 2 := by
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
  -- Backward step at an index j >= 2.
  have step2 : ∀ j, 2 ≤ j → j < P → v j = M →
      v (j - 1) = M ∧ v (j - 2) = M ∧ (b (j - 2)).gcd (b (j - 1)) = 2 := by
    intro j hj2 hjP hvj
    let i := j - 2
    have hiP : i < P := by omega
    have hgpos : 0 < (b i).gcd (b (i + 1)) :=
      Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
    have hg2 : 2 ≤ (b i).gcd (b (i + 1)) := hge2 i hiP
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
      have h := hge2 (P - 1) hiP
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
      have h := hge2 (P - 2) hiP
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
  exact hgall2

private theorem small_zero (P : ℕ) (b v : ℕ → ℕ)
    (hP : 0 < P) (hP2 : P ≤ 2)
    (hpos : ∀ i ≤ P + 1, 0 < b i)
    (hbP : b P = b 0 + v 0) (hbP1 : b (P + 1) = b 1 + v 1)
    (hvP : v P = v 0) (hvP1 : v (P + 1) = v 1)
    (hrec : ∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) :
    v 0 = 0 := by
  by_contra hv0
  have hv0pos : 0 < v 0 := Nat.pos_of_ne_zero hv0
  have hcases : P = 1 ∨ P = 2 := by omega
  rcases hcases with hP1 | hP2eq
  · subst P
    have h01 : v 1 = v 0 := hvP
    have h02 : v 2 = v 1 := hvP1
    have hr := hrec 0 (by decide)
    dsimp only at hr
    let g := (b 0).gcd (b 1)
    have hgv : g * v 2 = v 0 + v 1 := hr.2.1
    have hgb : g * b 2 = g^2 + b 0 + b 1 := hr.1
    have hg2 : g = 2 := by
      have hv : g * v 0 = 2 * v 0 := by
        rw [h02, h01] at hgv
        rw [two_mul]
        exact hgv
      exact Nat.eq_of_mul_eq_mul_right hv0pos hv
    have hb01 : b 1 = b 0 + v 0 := hbP
    have hb12 : b 2 = b 1 + v 1 := hbP1
    have hb2 : b 2 = b 0 + v 0 + v 0 := by
      rw [hb12, hb01, h01]
    rw [hg2, hb2, hb01] at hgb
    omega
  · subst P
    have h02 : v 2 = v 0 := hvP
    have h13 : v 3 = v 1 := hvP1
    have hr0 := hrec 0 (by decide)
    have hr1 := hrec 1 (by decide)
    dsimp only at hr0 hr1
    let g0 := (b 0).gcd (b 1)
    let g1 := (b 1).gcd (b 2)
    have hgv0 : g0 * v 0 = v 0 + v 1 := by
      have := hr0.2.1
      rw [h02] at this
      exact this
    have hgv1 : g1 * v 1 = v 1 + v 0 := by
      have := hr1.2.1
      rw [h13, h02] at this
      exact this
    have hv1pos : 0 < v 1 := by
      by_contra h0
      have hv1zero : v 1 = 0 := by omega
      rw [hv1zero] at hgv1
      omega
    have hg0gt : 1 < g0 := by
      have hgpos : 0 < g0 := Nat.gcd_pos_of_pos_left _ (hpos 0 (by omega))
      by_contra hle
      have hg01 : g0 = 1 := by omega
      rw [hg01] at hgv0
      omega
    have hg1gt : 1 < g1 := by
      have hgpos : 0 < g1 := Nat.gcd_pos_of_pos_left _ (hpos 1 (by omega))
      by_contra hle
      have hg11 : g1 = 1 := by omega
      rw [hg11] at hgv1
      omega
    have he1 : v 1 = (g0 - 1) * v 0 := by
      have hsub : (g0 - 1) * v 0 = g0 * v 0 - v 0 := by
        simpa using Nat.sub_mul g0 1 (v 0)
      have hle : v 0 ≤ g0 * v 0 := by omega
      omega
    have he2 : v 0 = (g1 - 1) * v 1 := by
      have hsub : (g1 - 1) * v 1 = g1 * v 1 - v 1 := by
        simpa using Nat.sub_mul g1 1 (v 1)
      have hle : v 1 ≤ g1 * v 1 := by omega
      omega
    have hmul : (g0 - 1) * (g1 - 1) = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hv0pos
      calc
        v 0 * ((g0 - 1) * (g1 - 1)) = ((g0 - 1) * v 0) * (g1 - 1) := by ring
        _ = v 1 * (g1 - 1) := by rw [he1]
        _ = (g1 - 1) * v 1 := by ring
        _ = v 0 := he2.symm
        _ = v 0 * 1 := by ring
    have hg0eq : g0 = 2 := by
      have h : g0 - 1 = 1 := Nat.eq_one_of_mul_eq_one_right hmul
      omega
    have hg1eq : g1 = 2 := by
      have h : g1 - 1 = 1 := Nat.eq_one_of_mul_eq_one_left hmul
      omega
    have hv1eq : v 1 = v 0 := by
      rw [hg0eq] at hgv0
      omega
    have hgb0 : g0 * b 2 = g0^2 + b 0 + b 1 := hr0.1
    have hgb1 : g1 * b 3 = g1^2 + b 1 + b 2 := hr1.1
    have hb2 : b 2 = b 0 + v 0 := hbP
    have hb3 : b 3 = b 1 + v 1 := hbP1
    rw [hg0eq, hb2] at hgb0
    rw [hg1eq, hb3, hv1eq, hb2] at hgb1
    norm_num at hgb0 hgb1
    omega

def H1 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 3 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∀ i < P, Even ((b i).gcd (b (i + 1)))) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

def H2 : Prop :=
  ∀ (P : ℕ) (b v : ℕ → ℕ), 3 ≤ P → 0 < P →
    (∀ i ≤ P + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →
    b P = b 0 + v 0 → b (P + 1) = b 1 + v 1 → v P = v 0 → v (P + 1) = v 1 →
    (∀ i ≤ P + 1, Even (v i)) →
    (∃ i < P, (b i).gcd (b (i + 1)) = 1) →
    (∀ i < P, let g := (b i).gcd (b (i + 1))
      g * b (i + 2) = g^2 + b i + b (i + 1) ∧
      g * v (i + 2) = v i + v (i + 1) ∧
      ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,
        (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →
    v 0 = 0

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1.H2 := by
  intro h1 h2 P b v hP hpos hmix hbP hbP1 hvP hvP1 hrec
  by_cases hv0 : v 0 = 0
  · exact hv0
  · by_cases hP2 : P ≤ 2
    · exact small_zero P b v hP hP2 hpos hbP hbP1 hvP hvP1 hrec
    · have hP3 : 3 ≤ P := by omega
      have heven : ∀ i ≤ P + 1, Even (v i) :=
        all_even P b v hP hpos hmix hbP hbP1 hvP1 hrec hv0
      by_cases hsomeOdd : ∃ i < P, Odd ((b i).gcd (b (i + 1)))
      · by_cases hsome1 : ∃ i < P, (b i).gcd (b (i + 1)) = 1
        · exact h2 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hsome1 hrec
        · exfalso
          have hno1 : ∀ i < P, (b i).gcd (b (i + 1)) ≠ 1 := by
            intro i hi h
            exact hsome1 ⟨i, hi, h⟩
          have hge2 : ∀ i < P, 2 ≤ (b i).gcd (b (i + 1)) := by
            intro i hi
            have hgpos : 0 < (b i).gcd (b (i + 1)) :=
              Nat.gcd_pos_of_pos_left _ (hpos i (by omega))
            have hne := hno1 i hi
            omega
          have hall2 := all_two_of_ge_two P b v hP3 hP hpos hvP hvP1 hrec hv0 hge2
          obtain ⟨i, hi, hodd⟩ := hsomeOdd
          have h2i := hall2 i hi
          rw [h2i] at hodd
          norm_num at hodd
      · have hallEvenG : ∀ i < P, Even ((b i).gcd (b (i + 1))) := by
          intro i hi
          exact Nat.not_odd_iff_even.mp (fun ho => hsomeOdd ⟨i, hi, ho⟩)
        exact h1 P b v hP3 hP hpos hmix hbP hbP1 hvP hvP1 heven hallEvenG hrec

end OMA.R_oeis_a351871_R1_H2_R1_H2_R3
