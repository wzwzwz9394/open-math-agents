import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H2_R1

-- Credit: @mjkang-estrella
/-!
Goormaghtigh's equation with smaller base 2 and larger base 3 through 300.
The larger-base length n can be arbitrarily large. The table below uses
D = 2^10 * (2^16 - 1). The kernel checks that from exponent 10 onwards,
2 has period 16 modulo D and each candidate y has period dividing 256.
In the large-m case, we first discard n with y^n + y not congruent to 2
modulo 1024. The residual test is (y-1) 2^m + 2 ≠ y^n + y modulo D.
When m is smaller than 10 we can check all pairs directly since n < m.

The original formulation is by the Formal Conjectures authors. Thanks
to @tatashbar for R1, @galkatz373 for the earlier normalization,
@JasonSandoz for the Mersenne branch R1.H3.R4, and @walterreade
for R1.H3.R4.H2.R1 and the split at y = 300. We prove the branch
without needing the parity or fencepost restrictions.
-/


namespace GMMersenne

private def D : ℕ := 67107840

/-- Once a residue repeats, larger powers may be replaced by powers in one period. -/
private theorem reducePow (a p : ℕ) (hp : 0 < p)
    (step : a^(10+p) ≡ a^10 [MOD D]) (n : ℕ) (hn : 4 ≤ n) :
    ∃ r, 4 ≤ r ∧ r < 10+p ∧ r ≤ n ∧ (10 ≤ n → 10 ≤ r) ∧ a^n ≡ a^r [MOD D] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 10+p
    · exact ⟨n, hn, h, le_rfl, id, Nat.ModEq.refl _⟩
    obtain ⟨r, hr, hrp, hrn, hr10, he⟩ := ih (n-p) (by omega) (by omega)
    have hstep := step.mul_right (a^(n-(10+p)))
    rw [← pow_add, ← pow_add, show 10+p+(n-(10+p)) = n by omega,
      show 10+(n-(10+p)) = n-p by omega] at hstep
    exact ⟨r, hr, hrp, by omega, fun _ => hr10 (by omega), hstep.trans he⟩

private def apart (y m n : ℕ) : Bool :=
  ((y-1) * 2^m + 2) % D != (y^n + y) % D

private def big (y n : ℕ) : Bool :=
  ((y^n + y) % 1024 != 2) || (List.range 16).all fun j => apart y (10+j) n

private def row (y : ℕ) : Bool :=
  (y^(10+256) % D == y^10 % D) &&
  ((List.range 262).all fun i => big y (4+i)) &&
  ((List.range 5).all fun j => (List.range (j+1)).all fun i => apart y (5+j) (4+i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem table : (List.range 298).all (fun i => row (3+i)) = true := by
  decide +kernel

theorem no_matches (y m n : ℕ) (hy : y ≤ 300) (hy3 : 3 ≤ y) (hn : 4 ≤ n)
    (hmn : n < m) (he : (y-1) * (2^m-1) = y^n-1) : False := by
  have heq : (y-1)*2^m+2 = y^n+y := by
    rw [Nat.mul_sub, Nat.mul_one] at he
    have hpos : 1 ≤ y^n := Nat.pow_pos (by omega)
    have hle : y-1 ≤ (y-1)*2^m := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega
  have tr := List.all_eq_true.mp table (y-3) (List.mem_range.mpr (by omega))
  rw [show 3+(y-3) = y by omega] at tr
  simp only [row, Bool.and_eq_true, beq_iff_eq] at tr
  obtain ⟨⟨hyp, hbig⟩, hsmall⟩ := tr
  by_cases hm : m < 10
  · have sm := List.all_eq_true.mp hsmall (m-5) (List.mem_range.mpr (by omega))
    have t := List.all_eq_true.mp sm (n-4) (List.mem_range.mpr (by omega))
    rw [show 5 + (m-5) = m by omega, show 4 + (n-4) = n by omega] at t
    exact (bne_iff_ne.mp t) (congrArg (fun z => z % D) heq)
  obtain ⟨u, _, hu, _, hum, eu⟩ := reducePow 2 16 (by decide) (by decide) m (by omega)
  obtain ⟨v, hv4, hv, -, -, ev⟩ := reducePow y 256 (by decide) hyp n hn
  have hu10 := hum (by omega)
  have eq : (y-1)*2^u+2 ≡ y^v+y [MOD D] := by
    apply ((eu.symm.mul_left (y-1)).add_right 2).trans
    rw [heq]
    exact ev.add_right y
  have bg := List.all_eq_true.mp hbig (v-4) (List.mem_range.mpr (by omega))
  rw [show 4+(v-4) = v by omega, big, Bool.or_eq_true] at bg
  rcases bg with hf|hb
  · have dvd : 1024 ∣ (y-1)*2^u := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hu10) _
    have ex := eq.symm.of_dvd (show 1024 ∣ D by decide)
    have z : (y-1)*2^u ≡ 0 [MOD 1024] := Nat.mod_eq_zero_of_dvd dvd
    exact (bne_iff_ne.mp hf) (ex.trans (z.add_right 2))
  · have t := List.all_eq_true.mp hb (u-10) (List.mem_range.mpr (by omega))
    rw [show 10+(u-10) = u by omega] at t
    exact (bne_iff_ne.mp t) eq

end GMMersenne

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R4_H2_R1.H1 := by
  intro y m n hy hy3 hn hmn _ he _ _
  exact GMMersenne.no_matches y m n hy hy3 hn hmn he
