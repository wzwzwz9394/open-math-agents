import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1

-- Credit: @xterLeVrai
-- Original proof: @chrisneeley

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1.H1 := by
  let N (a b c : ℤ) := a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c
  intro u v w r s t d m hd hdm hu h₀ h₁ h₂
  have h : (d : ℤ) * N r s t = 8 * (m : ℤ) ^ 3 - 3 := by
    calc
      _ = N (u*r + 3*v*t + 3*w*s) (u*s + v*r + 3*w*t) (u*t + v*s + w*r) := by
        rw [hu]; unfold N; ring
      _ = _ := by rw [h₀, h₁, h₂]; unfold N; ring
  refine ⟨h, Int.ofNat_dvd.mp ⟨N r s t, ?_⟩⟩
  have hm := Nat.one_le_pow 3 m (show 0 < m by omega)
  rw [Nat.cast_sub (by omega : 3 ≤ 8 * m ^ 3)]
  push_cast
  exact h.symm
