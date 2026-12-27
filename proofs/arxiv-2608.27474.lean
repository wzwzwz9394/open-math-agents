import OMAStatements.S_arxiv_2608_27474

open Matrix OMA.S_arxiv_2608_27474

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27474.main := by
  intro n L K a b d s lam hKL hLK hl hba ρ η α β γ hr
  let u := K *ᵥ b
  let Q := L + lam • vecMulVec b b
  let y := d + lam • a
  let z := K *ᵥ y
  have hden : 1 + lam * ρ ≠ 0 := by positivity
  let c := (β + lam * γ) / (1 + lam * ρ)
  have hc : c + lam * c * ρ = β + lam * γ := by
    dsimp only [c]
    field_simp
  have hz : b ⬝ᵥ z = β + lam * γ := by
    simp [z, y, β, γ, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul]
  have hpush (g : Vec n) : K *ᵥ (Q *ᵥ g) = g + (lam * (b ⬝ᵥ g)) • u := by
    simp [Q, u, add_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, hKL, smul_smul]
  have hsys (g : Vec n) : Q *ᵥ g = y ↔ g + (lam * (b ⬝ᵥ g)) • u = z := by
    refine ⟨fun h => by rw [← hpush, h], fun h => ?_⟩
    have he : K *ᵥ (Q *ᵥ g) = K *ᵥ y := by rw [hpush, h]
    simpa [mulVec_mulVec, ← Matrix.mul_assoc, hLK] using congrArg (L *ᵥ ·) he
  let w : Vec n := z - (lam * c) • u
  have hd : b ⬝ᵥ w = c := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hz]
    change β + lam * γ - lam * c * ρ = c
    linarith only [hc]
  have hw : Q *ᵥ w = y := (hsys w).2 (by rw [hd]; exact sub_add_cancel _ _)
  have huniq (g : Vec n) (hg : Q *ᵥ g = y) : g = w := by
    have he := (hsys g).1 hg
    have h := congrArg (b ⬝ᵥ ·) he
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hz] at h
    change (b ⬝ᵥ g) + lam * (b ⬝ᵥ g) * ρ = β + lam * γ at h
    have hgc : (b ⬝ᵥ g) = c :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h - hc : ((b ⬝ᵥ g) - c) * (1 + lam * ρ) = 0)).resolve_right hden)
    rw [hgc] at he
    exact eq_sub_of_add_eq he
  refine ⟨⟨w, hw, huniq⟩, fun g hg => ?_⟩
  rw [huniq g hg]
  constructor
  · have he : w s - (K *ᵥ d) s = lam * η - (lam * c) * α := by
      simp [w, z, y, u, η, α, mulVec_add, mulVec_smul]
      ring
    rw [he]
    dsimp only [c]
    field_simp
    ring
  · intro hb
    simp [w, u, z, y, hb, hba hb]
