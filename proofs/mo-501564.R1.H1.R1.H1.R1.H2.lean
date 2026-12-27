import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1

-- Step mo-501564.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-501564.R1.H1.R1.H1.R1
-- Credit: @seionwon
-- H2 := ∀ (d k : ℤ), 0 < d → 0 < k → ¬ IsSquare d →
--   (leastX d < leastX (d*k^2) ↔ ∃ f : Solution₁ d, IsFundamental f ∧ ¬ k ∣ f.y)

theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1_H1_R1.H2 := by
  intro d k hd hk hns
  obtain ⟨f, hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hd hns
  have hd' : 0 < d * k ^ 2 := mul_pos hd (sq_pos_of_pos hk)
  have hns' : ¬ IsSquare (d * k ^ 2) :=
    OMA.R_mo_501564_R1_H1_R1_H1_R1.scaledNotSquare hns hk.ne'
  obtain ⟨g, hg⟩ := Pell.IsFundamental.exists_of_not_isSquare hd' hns'
  rw [OMA.R_mo_501564_R1_H1_R1_H1_R1.leastX_eq hf,
      OMA.R_mo_501564_R1_H1_R1_H1_R1.leastX_eq hg]
  let g' : Pell.Solution₁ d := Pell.Solution₁.mk g.x (k * g.y) (by linear_combination g.prop)
  have hle : f.x ≤ g.x := by
    have h1 : 1 < g'.x := by dsimp only [g']; rw [Pell.Solution₁.x_mk]; exact hg.1
    have h2 : f.x ≤ g'.x := hf.x_le_x h1
    dsimp only [g'] at h2
    rwa [Pell.Solution₁.x_mk] at h2
  constructor
  · intro hlt
    refine ⟨f, hf, ?_⟩
    rintro ⟨y₀, hy₀⟩
    have hprop : f.x ^ 2 - d * k ^ 2 * y₀ ^ 2 = 1 := by
      have hfp := f.prop
      rw [hy₀] at hfp
      linear_combination hfp
    let f' : Pell.Solution₁ (d * k ^ 2) := Pell.Solution₁.mk f.x y₀ hprop
    have hge : g.x ≤ f.x := by
      have h1 : 1 < f'.x := by dsimp only [f']; rw [Pell.Solution₁.x_mk]; exact hf.1
      have h2 : g.x ≤ f'.x := hg.x_le_x h1
      dsimp only [f'] at h2
      rwa [Pell.Solution₁.x_mk] at h2
    exact not_lt_of_ge hge hlt
  · rintro ⟨f₀, hf₀, hndvd⟩
    rw [hf₀.subsingleton hf] at hndvd
    refine lt_of_le_of_ne hle ?_
    intro hxeq
    have h1 : g.x ^ 2 - 1 = d * (k * g.y) ^ 2 := by linear_combination g.prop
    have h2 : f.x ^ 2 - 1 = d * f.y ^ 2 := by linear_combination f.prop
    rw [hxeq] at h2
    have hsq : d * (k * g.y) ^ 2 = d * f.y ^ 2 := h1.symm.trans h2
    have hysq : (k * g.y) ^ 2 = f.y ^ 2 := Int.eq_of_mul_eq_mul_left hd.ne' hsq
    have hfac : (f.y - k * g.y) * (f.y + k * g.y) = 0 := by linear_combination -hysq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hndvd ⟨g.y, by linear_combination hsub⟩
    · exact hndvd ⟨-g.y, by linear_combination hadd⟩
