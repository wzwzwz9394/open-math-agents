import OMAStatements.S_mo_472291

/-!
# Disproof of MathOverflow 472291

We disprove smoothness of the Slodowy-type incidence variety `Z_{α, e}` for `G = SL₃(ℂ)` with
simple Lie algebra `𝔤 = 𝔰𝔩₃(ℂ)`, diagonal Cartan subalgebra `𝔥`, standard upper-triangular Borel
subalgebra `𝔟₀`, simple root `α = ε₁ - ε₂` (so `𝔟_* := s_α(𝔟₀)` stabilizes the flag
`⟨e₂⟩ ⊂ ⟨e₁, e₂⟩ ⊂ ℂ³`), and the minimal nilpotent `𝔰𝔩₂`-triple `e = E₁₃`, `f = E₃₁`,
`h = E₁₁ - E₃₃`.

In the standard Grassmannian affine graph chart around `(e, 𝔟_*, 𝔟_*)`, Lie's theorem yields two
complex-linear functionals `f_lin(X, L₁, L₂) = (L₁ H₂₃)₁₂ - (L₂ H₂₃)₁₂` and `g_lin(X, L₁, L₂) = X₂₁`
whose product `f_lin · g_lin` vanishes identically on the chart intersection of `Z_{α, e}`, while
the two curves `τ ↦ (e, 𝔟_*, Ad(I + τ E₁₂) 𝔟_*)` and `υ ↦ (e + υ E₂₁, 𝔟_*, 𝔟_*)` lie in
`Z_{α, e}`, pass through `(e, 𝔟_*, 𝔟_*)` at `0`, and achieve `f_lin = -τ ≠ 0` and `g_lin = υ ≠ 0`
arbitrarily close to `(e, 𝔟_*, 𝔟_*)`. By the holomorphic identity principle, `Z_{α, e}` is not
locally irreducible (and hence not a complex submanifold or smooth variety) at `(e, 𝔟_*, 𝔟_*)`.
-/

namespace MO472291Disproof

open OMA.S_mo_472291 Matrix Filter Topology
open scoped Matrix

abbrev G3 := LieAlgebra.SpecialLinear.sl (Fin 3) ℂ

private def mkSl (M : Matrix (Fin 3) (Fin 3) ℂ) (h : M.trace = 0) : G3 :=
  ⟨M, LinearMap.mem_ker.mpr h⟩

private lemma trace_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.trace = M 0 0 + M 1 1 + M 2 2 := by
  simp [Matrix.trace, Fin.sum_univ_three, add_assoc]

private lemma sl_trace (A : G3) : A.1 0 0 + A.1 1 1 + A.1 2 2 = 0 := by
  have h : A.1.trace = 0 := LinearMap.mem_ker.mp A.2
  rwa [trace_eq] at h

private lemma sl_ext {A B : G3} (h : ∀ i j : Fin 3, A.1 i j = B.1 i j) : A = B :=
  Subtype.ext (Matrix.ext h)

private lemma mul_entry (A B : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

private lemma lie_entry (A B : G3) (i j : Fin 3) :
    (⁅A, B⁆ : G3).1 i j =
      (A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j + A.1 i 2 * B.1 2 j) -
      (B.1 i 0 * A.1 0 j + B.1 i 1 * A.1 1 j + B.1 i 2 * A.1 2 j) := by
  change (A.1 * B.1 - B.1 * A.1) i j = _
  simp [Matrix.sub_apply, mul_entry]

private def Eij (i j : Fin 3) (hij : i ≠ j) : G3 :=
  mkSl (Matrix.single i j (1 : ℂ)) (by
    rw [trace_eq]
    simp [show ¬(i = 0 ∧ j = 0) from fun h => hij (h.1.trans h.2.symm),
      show ¬(i = 1 ∧ j = 1) from fun h => hij (h.1.trans h.2.symm),
      show ¬(i = 2 ∧ j = 2) from fun h => hij (h.1.trans h.2.symm)])

private def diagSl (d0 d1 d2 : ℂ) (h : d0 + d1 + d2 = 0) : G3 :=
  mkSl (Matrix.diagonal fun i : Fin 3 => if i = 0 then d0 else if i = 1 then d1 else d2)
    (by rw [trace_eq]; simpa using h)

private def H01 : G3 := diagSl 1 (-1) 0 (by norm_num)
private def H12 : G3 := diagSl 0 1 (-1) (by norm_num)
private def H02 : G3 := diagSl 1 0 (-1) (by norm_num)

private lemma Eij_apply (i j : Fin 3) (hij : i ≠ j) (r s : Fin 3) :
    (Eij i j hij).1 r s = if r = i ∧ s = j then 1 else 0 := by
  simp [Eij, mkSl, Matrix.single_apply, eq_comm]

private lemma diagSl_apply (d0 d1 d2 : ℂ) (h : d0 + d1 + d2 = 0) (r s : Fin 3) :
    (diagSl d0 d1 d2 h).1 r s =
      if r = s then (if r = 0 then d0 else if r = 1 then d1 else d2) else 0 := by
  simp [diagSl, mkSl, Matrix.diagonal_apply]

private lemma lie_diagSl (d0 d1 d2 : ℂ) (h : d0 + d1 + d2 = 0) (A : G3) (r s : Fin 3) :
    let d : Fin 3 → ℂ := fun i => if i = 0 then d0 else if i = 1 then d1 else d2
    (⁅diagSl d0 d1 d2 h, A⁆ : G3).1 r s = (d r - d s) * A.1 r s := by
  intro d
  rw [lie_entry]
  fin_cases r <;> fin_cases s <;> simp [d, diagSl_apply] <;> ring

private lemma lie_Eij_Eij {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ⁅Eij a b hab, Eij b c hbc⁆ = Eij a c hac := by
  apply Subtype.ext
  change (Matrix.single a b (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single b c 1 -
    Matrix.single b c 1 * Matrix.single a b 1 = Matrix.single a c 1
  have h0 : (Matrix.single b c (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single a b 1 = 0 :=
    Matrix.ext fun r s => by rw [mul_entry]; fin_cases c <;> fin_cases a <;>
      first | exact absurd rfl hac | simp [Matrix.single_apply]
  rw [Matrix.single_mul_single_same, h0, sub_zero, one_mul]

private lemma lie_Eij_Eji {a b : Fin 3} (hab : a ≠ b) :
    (⁅Eij a b hab, Eij b a hab.symm⁆ : G3).1 =
      Matrix.single a a 1 - Matrix.single b b 1 := by
  change (Matrix.single a b (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.single b a 1 -
    Matrix.single b a 1 * Matrix.single a b 1 = _
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul]

private lemma sl_decomp (A : G3) :
    A = A.1 0 0 • H01 + (A.1 0 0 + A.1 1 1) • H12 +
      A.1 0 1 • Eij 0 1 (by decide) + A.1 0 2 • Eij 0 2 (by decide) +
      A.1 1 0 • Eij 1 0 (by decide) + A.1 1 2 • Eij 1 2 (by decide) +
      A.1 2 0 • Eij 2 0 (by decide) + A.1 2 1 • Eij 2 1 (by decide) := by
  have htr := sl_trace A
  apply sl_ext; intro i j
  change A.1 i j = A.1 0 0 * H01.1 i j + (A.1 0 0 + A.1 1 1) * H12.1 i j +
    A.1 0 1 * (Eij 0 1 (by decide)).1 i j + A.1 0 2 * (Eij 0 2 (by decide)).1 i j +
    A.1 1 0 * (Eij 1 0 (by decide)).1 i j + A.1 1 2 * (Eij 1 2 (by decide)).1 i j +
    A.1 2 0 * (Eij 2 0 (by decide)).1 i j + A.1 2 1 * (Eij 2 1 (by decide)).1 i j
  fin_cases i <;> fin_cases j <;> simp [H01, H12, diagSl_apply, Eij_apply]
  linear_combination htr

private lemma finrank_G3 : Module.finrank ℂ G3 = 8 := by
  let v : Fin 8 → G3 :=
    ![H01, H12, Eij 0 1 (by decide), Eij 0 2 (by decide),
      Eij 1 0 (by decide), Eij 1 2 (by decide), Eij 2 0 (by decide), Eij 2 1 (by decide)]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hent : ∀ i j : Fin 3, (∑ k : Fin 8, c k * (v k).1 i j) = 0 := fun i j => by
      have := congrArg (fun X : G3 => X.1 i j) hc
      simpa [Finset.sum_apply, Matrix.sum_apply] using this
    have h00 := hent 0 0; have h22 := hent 2 2
    have h01 := hent 0 1; have h02 := hent 0 2
    have h10 := hent 1 0; have h12 := hent 1 2
    have h20 := hent 2 0; have h21 := hent 2 1
    simp [Fin.sum_univ_eight, v, H01, H12, diagSl_apply, Eij_apply] at h00 h22 h01 h02 h10 h12 h20 h21
    intro k
    fin_cases k
    · exact h00
    · exact h22
    · exact h01
    · exact h02
    · exact h10
    · exact h12
    · exact h20
    · exact h21
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro A _
    rw [sl_decomp A]
    have mem : ∀ k : Fin 8, v k ∈ Submodule.span ℂ (Set.range v) := fun k =>
      Submodule.subset_span ⟨k, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem 0)) (Submodule.smul_mem _ _ (mem 1)))
        (Submodule.smul_mem _ _ (mem 2))) (Submodule.smul_mem _ _ (mem 3)))
        (Submodule.smul_mem _ _ (mem 4))) (Submodule.smul_mem _ _ (mem 5)))
        (Submodule.smul_mem _ _ (mem 6))) (Submodule.smul_mem _ _ (mem 7))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- Project an off-diagonal entry `A_{ij} ≠ 0` of `A ∈ I` to `E_{ji} ∈ I`. -/
private lemma mem_ideal_Eji_of_offdiag (I : LieIdeal ℂ G3) (A : G3) (hA : A ∈ I)
    (i j : Fin 3) (hij : i ≠ j) (hnz : A.1 i j ≠ 0) :
    Eij j i hij.symm ∈ I := by
  have dbl : ∀ (u v : Fin 3) (huv : u ≠ v) (p q : ℂ), p ≠ 0 →
      p • Eij u v huv + q • Eij v u huv.symm ∈ I → Eij v u huv.symm ∈ I := by
    intro u v huv p q hp hm
    have hm2 : ⁅Eij v u huv.symm, ⁅Eij v u huv.symm, p • Eij u v huv + q • Eij v u huv.symm⁆⁆ ∈ I :=
      I.lie_mem (I.lie_mem hm)
    have heq : ⁅Eij v u huv.symm, ⁅Eij v u huv.symm, p • Eij u v huv + q • Eij v u huv.symm⁆⁆ =
        (-2 * p) • Eij v u huv.symm := by
      rw [lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, lie_smul]
      have hbr : ⁅Eij v u huv.symm, ⁅Eij v u huv.symm, Eij u v huv⁆⁆ =
          (-2 : ℂ) • Eij v u huv.symm := sl_ext fun r s => by
        rw [lie_entry, lie_Eij_Eji]
        change _ = (-2 : ℂ) * (Eij v u huv.symm).1 r s
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          (fin_cases r <;> fin_cases s <;> (simp [Eij_apply]; try norm_num))
      rw [hbr, smul_smul, mul_comm]
    rw [heq] at hm2
    have hcnz : (-2 * p : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp
    have hm3 := I.smul_mem (-2 * p)⁻¹ hm2
    rwa [smul_smul, inv_mul_cancel₀ hcnz, one_smul] at hm3
  let D01 : G3 := diagSl 1 1 (-2) (by norm_num)
  let D02 : G3 := diagSl 1 (-2) 1 (by norm_num)
  let D12 : G3 := diagSl (-2) 1 1 (by norm_num)
  have hpair01 : (-9 * A.1 0 1) • Eij 0 1 (by decide) + (-9 * A.1 1 0) • Eij 1 0 (by decide) ∈ I := by
    have hm : ⁅D02, ⁅D12, A⁆⁆ ∈ I := I.lie_mem (I.lie_mem hA)
    have heq : ⁅D02, ⁅D12, A⁆⁆ =
        (-9 * A.1 0 1) • Eij 0 1 (by decide) + (-9 * A.1 1 0) • Eij 1 0 (by decide) :=
      sl_ext fun r s => by
        rw [lie_diagSl, lie_diagSl]
        change _ = (-9 * A.1 0 1) * (Eij 0 1 (by decide)).1 r s +
          (-9 * A.1 1 0) * (Eij 1 0 (by decide)).1 r s
        fin_cases r <;> fin_cases s <;> (simp [Eij_apply]; try ring)
    rwa [heq] at hm
  have hpair02 : (-9 * A.1 0 2) • Eij 0 2 (by decide) + (-9 * A.1 2 0) • Eij 2 0 (by decide) ∈ I := by
    have hm : ⁅D01, ⁅D12, A⁆⁆ ∈ I := I.lie_mem (I.lie_mem hA)
    have heq : ⁅D01, ⁅D12, A⁆⁆ =
        (-9 * A.1 0 2) • Eij 0 2 (by decide) + (-9 * A.1 2 0) • Eij 2 0 (by decide) :=
      sl_ext fun r s => by
        rw [lie_diagSl, lie_diagSl]
        change _ = (-9 * A.1 0 2) * (Eij 0 2 (by decide)).1 r s +
          (-9 * A.1 2 0) * (Eij 2 0 (by decide)).1 r s
        fin_cases r <;> fin_cases s <;> (simp [Eij_apply]; try ring)
    rwa [heq] at hm
  have hpair12 : (-9 * A.1 1 2) • Eij 1 2 (by decide) + (-9 * A.1 2 1) • Eij 2 1 (by decide) ∈ I := by
    have hm : ⁅D01, ⁅D02, A⁆⁆ ∈ I := I.lie_mem (I.lie_mem hA)
    have heq : ⁅D01, ⁅D02, A⁆⁆ =
        (-9 * A.1 1 2) • Eij 1 2 (by decide) + (-9 * A.1 2 1) • Eij 2 1 (by decide) :=
      sl_ext fun r s => by
        rw [lie_diagSl, lie_diagSl]
        change _ = (-9 * A.1 1 2) * (Eij 1 2 (by decide)).1 r s +
          (-9 * A.1 2 1) * (Eij 2 1 (by decide)).1 r s
        fin_cases r <;> fin_cases s <;> (simp [Eij_apply]; try ring)
    rwa [heq] at hm
  have h9 : ∀ x : ℂ, x ≠ 0 → -9 * x ≠ 0 := fun _ hx => mul_ne_zero (by norm_num) hx
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dbl 0 1 (by decide) _ _ (h9 _ hnz) hpair01
  · exact dbl 0 2 (by decide) _ _ (h9 _ hnz) hpair02
  · exact dbl 1 0 (by decide) _ _ (h9 _ hnz) (by rwa [add_comm] at hpair01)
  · exact absurd rfl hij
  · exact dbl 1 2 (by decide) _ _ (h9 _ hnz) hpair12
  · exact dbl 2 0 (by decide) _ _ (h9 _ hnz) (by rwa [add_comm] at hpair02)
  · exact dbl 2 1 (by decide) _ _ (h9 _ hnz) (by rwa [add_comm] at hpair12)
  · exact absurd rfl hij

private lemma ideal_eq_top_of_Eij (I : LieIdeal ℂ G3) (i j : Fin 3) (hij : i ≠ j)
    (hmem : Eij i j hij ∈ I) : I = ⊤ := by
  have stepL : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      Eij b c hbc ∈ I → Eij a c hac ∈ I := fun _ _ _ hab hbc hac h =>
    lie_Eij_Eij hab hbc hac ▸ I.lie_mem h
  have stepR : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
      Eij a b hab ∈ I → Eij a c hac ∈ I := fun _ _ _ hab hbc hac h => by
    rw [← lie_Eij_Eij hab hbc hac, ← lie_skew]
    exact I.neg_mem (I.lie_mem h)
  have h01 : Eij 0 1 (by decide) ∈ I := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hmem
    · exact stepR 0 2 1 (by decide) (by decide) (by decide) hmem
    · exact stepR 0 2 1 (by decide) (by decide) (by decide)
        (stepL 0 1 2 (by decide) (by decide) (by decide)
          (stepR 1 0 2 (by decide) (by decide) (by decide) hmem))
    · exact absurd rfl hij
    · exact stepR 0 2 1 (by decide) (by decide) (by decide)
        (stepL 0 1 2 (by decide) (by decide) (by decide) hmem)
    · exact stepL 0 2 1 (by decide) (by decide) (by decide)
        (stepR 2 0 1 (by decide) (by decide) (by decide) hmem)
    · exact stepL 0 2 1 (by decide) (by decide) (by decide) hmem
    · exact absurd rfl hij
  have h02 : Eij 0 2 (by decide) ∈ I := stepR 0 1 2 (by decide) (by decide) (by decide) h01
  have h21 : Eij 2 1 (by decide) ∈ I := stepL 2 0 1 (by decide) (by decide) (by decide) h01
  have h12 : Eij 1 2 (by decide) ∈ I := stepL 1 0 2 (by decide) (by decide) (by decide) h02
  have h20 : Eij 2 0 (by decide) ∈ I := stepR 2 1 0 (by decide) (by decide) (by decide) h21
  have h10 : Eij 1 0 (by decide) ∈ I := stepR 1 2 0 (by decide) (by decide) (by decide) h12
  have hH01 : H01 ∈ I := by
    have heq : ⁅Eij 0 1 (by decide), Eij 1 0 (by decide)⁆ = H01 := by
      apply sl_ext; intro r s; rw [lie_Eij_Eji]
      fin_cases r <;> fin_cases s <;> simp [H01, diagSl_apply]
    exact heq ▸ I.lie_mem h10
  have hH12 : H12 ∈ I := by
    have heq : ⁅Eij 1 2 (by decide), Eij 2 1 (by decide)⁆ = H12 := by
      apply sl_ext; intro r s; rw [lie_Eij_Eji]
      fin_cases r <;> fin_cases s <;> simp [H12, diagSl_apply]
    exact heq ▸ I.lie_mem h21
  rw [eq_top_iff]
  intro A _
  rw [sl_decomp A]
  exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
    (I.smul_mem _ hH01) (I.smul_mem _ hH12)) (I.smul_mem _ h01)) (I.smul_mem _ h02))
    (I.smul_mem _ h10)) (I.smul_mem _ h12)) (I.smul_mem _ h20)) (I.smul_mem _ h21)

private theorem isSimple_G3 : LieAlgebra.IsSimple ℂ G3 := by
  have hna : ¬ IsLieAbelian G3 := fun hab => by
    have h := hab.trivial (Eij 0 1 (by decide)) (Eij 1 2 (by decide))
    rw [lie_Eij_Eij (by decide) (by decide) (by decide)] at h
    have := congrArg (fun X : G3 => X.1 0 2) h; simp [Eij_apply] at this
  refine { eq_bot_or_eq_top := ?_, non_abelian := hna }
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · refine Or.inr ?_
    obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by
      by_contra h; push Not at h
      exact hI ((LieSubmodule.eq_bot_iff I).mpr fun x hx => h x hx)
    by_cases hoff : ∃ i j : Fin 3, ∃ _ : i ≠ j, A.1 i j ≠ 0
    · obtain ⟨i, j, hij, hnz⟩ := hoff
      exact ideal_eq_top_of_Eij I j i hij.symm (mem_ideal_Eji_of_offdiag I A hAI i j hij hnz)
    · push Not at hoff
      have hdiag : A.1 0 0 ≠ A.1 1 1 ∨ A.1 1 1 ≠ A.1 2 2 := by
        by_contra hd; push Not at hd
        have htr := sl_trace A
        have h0 : A.1 0 0 = 0 := by linear_combination (htr + 2 * hd.1 + hd.2) / 3
        apply hA0; apply sl_ext; intro i j
        fin_cases i <;> fin_cases j
        · exact h0
        · exact hoff 0 1 (by decide)
        · exact hoff 0 2 (by decide)
        · exact hoff 1 0 (by decide)
        · change A.1 1 1 = 0; linear_combination h0 - hd.1
        · exact hoff 1 2 (by decide)
        · exact hoff 2 0 (by decide)
        · exact hoff 2 1 (by decide)
        · change A.1 2 2 = 0; linear_combination h0 - hd.1 - hd.2
      rcases hdiag with h01 | h12
      · have hB : ⁅Eij 0 1 (by decide), A⁆ ∈ I := I.lie_mem hAI
        have hnz : (⁅Eij 0 1 (by decide), A⁆ : G3).1 0 1 ≠ 0 := by
          rw [lie_entry]; simp [Eij_apply, hoff 0 1 (by decide), sub_ne_zero]
          exact Ne.symm h01
        exact ideal_eq_top_of_Eij I 1 0 (by decide)
          (mem_ideal_Eji_of_offdiag I _ hB 0 1 (by decide) hnz)
      · have hB : ⁅Eij 1 2 (by decide), A⁆ ∈ I := I.lie_mem hAI
        have hnz : (⁅Eij 1 2 (by decide), A⁆ : G3).1 1 2 ≠ 0 := by
          rw [lie_entry]; simp [Eij_apply, hoff 1 2 (by decide), sub_ne_zero]
          exact Ne.symm h12
        exact ideal_eq_top_of_Eij I 2 1 (by decide)
          (mem_ideal_Eji_of_offdiag I _ hB 1 2 (by decide) hnz)

/-- The diagonal Cartan subalgebra `𝔥 ≤ 𝔰𝔩₃(ℂ)`. -/
private def cartanH : LieSubalgebra ℂ G3 where
  carrier := {A : G3 | ∀ i j : Fin 3, i ≠ j → A.1 i j = 0}
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' _ {_} ha i j hij := by simp [ha i j hij]
  lie_mem' {a b} ha hb i j hij := by
    have hdiag : ∀ X : G3, (∀ r s : Fin 3, r ≠ s → X.1 r s = 0) →
        X = diagSl (X.1 0 0) (X.1 1 1) (X.1 2 2) (sl_trace X) := fun X hX =>
      sl_ext fun r s => by
        fin_cases r <;> fin_cases s <;> simp [diagSl_apply] <;> exact hX _ _ (by decide)
    rw [hdiag a ha, lie_diagSl, hb i j hij, mul_zero]

private lemma lie_cartan_entry (H : cartanH) (A : G3) (i j : Fin 3) :
    (⁅H.1, A⁆ : G3).1 i j = (H.1.1 i i - H.1.1 j j) * A.1 i j := by
  have hH : H.1 = diagSl (H.1.1 0 0) (H.1.1 1 1) (H.1.1 2 2) (sl_trace H.1) :=
    sl_ext fun r s => by
      fin_cases r <;> fin_cases s <;> simp [diagSl_apply] <;> exact H.2 _ _ (by decide)
  conv_lhs => rw [hH]
  rw [lie_diagSl]
  fin_cases i <;> fin_cases j <;> simp

private lemma diagSl_mem_H (d0 d1 d2 : ℂ) (h : d0 + d1 + d2 = 0) :
    diagSl d0 d1 d2 h ∈ cartanH := fun i j hij => by
  simp [diagSl_apply, hij]

private instance isCartan_H : cartanH.IsCartanSubalgebra := by
  have hab : IsLieAbelian cartanH := ⟨fun x y => Subtype.ext (sl_ext fun i j => by
    change (⁅x.1, y.1⁆ : G3).1 i j = 0
    rw [lie_cartan_entry]
    by_cases hij : i = j
    · subst hij; simp
    · simp [y.2 i j hij])⟩
  refine { nilpotent := inferInstance, self_normalizing := le_antisymm ?_ cartanH.le_normalizer }
  intro A hA i j hij
  rw [LieSubalgebra.mem_normalizer_iff] at hA
  have test : ∀ (d0 d1 d2 : ℂ) (hd : d0 + d1 + d2 = 0),
      ((if i = 0 then d0 else if i = 1 then d1 else d2) -
       (if j = 0 then d0 else if j = 1 then d1 else d2)) * A.1 i j = 0 := by
    intro d0 d1 d2 hd
    have hm := hA (diagSl d0 d1 d2 hd) (diagSl_mem_H d0 d1 d2 hd) i j hij
    rw [← lie_skew] at hm
    change -(⁅diagSl d0 d1 d2 hd, A⁆ : G3).1 i j = 0 at hm
    rw [neg_eq_zero, lie_diagSl] at hm; exact hm
  have h1 := test 1 0 (-1) (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (simp at h1; norm_num at h1; exact h1)

/-- The standard upper-triangular Borel subalgebra `𝔟₀ ≤ 𝔰𝔩₃(ℂ)`. -/
private def borelB0 : LieSubalgebra ℂ G3 where
  carrier := {A : G3 | A.1 1 0 = 0 ∧ A.1 2 0 = 0 ∧ A.1 2 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' _ {_} ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
  lie_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [lie_entry] <;>
      simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

private lemma not_solvable_of_sl2 (B : LieSubalgebra ℂ G3) (h e f : G3)
    (hh : h ∈ B) (he : e ∈ B) (hf : f ∈ B) (h_ne : h ≠ 0)
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : ℂ) • e) (hhf : ⁅h, f⁆ = (-2 : ℂ) • f) :
    ¬ LieAlgebra.IsSolvable B := by
  intro hsolv
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff (R := ℂ) (L := B)).mp hsolv
  have hsub : ∀ n : ℕ,
      (⟨h, hh⟩ : B) ∈ LieAlgebra.derivedSeries ℂ B n ∧
      (⟨e, he⟩ : B) ∈ LieAlgebra.derivedSeries ℂ B n ∧
      (⟨f, hf⟩ : B) ∈ LieAlgebra.derivedSeries ℂ B n := by
    intro n
    induction n with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ n ih =>
      obtain ⟨ihh, ihe, ihf⟩ := ih
      have hds : ∀ x y : B, x ∈ LieAlgebra.derivedSeries ℂ B n →
          y ∈ LieAlgebra.derivedSeries ℂ B n →
          ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℂ B (n + 1) := fun x y hx hy => by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie hx hy
      refine ⟨?_, ?_, ?_⟩
      · have h1 := hds ⟨e, he⟩ ⟨f, hf⟩ ihe ihf
        have heq : (⁅(⟨e, he⟩ : B), ⟨f, hf⟩⁆ : B) = ⟨h, hh⟩ := Subtype.ext hef
        rwa [heq] at h1
      · have h1 := hds ⟨h, hh⟩ ⟨e, he⟩ ihh ihe
        have h2 := (LieAlgebra.derivedSeries ℂ B (n + 1)).smul_mem (2⁻¹ : ℂ) h1
        have heq : (2⁻¹ : ℂ) • (⁅(⟨h, hh⟩ : B), ⟨e, he⟩⁆ : B) = ⟨e, he⟩ := by
          apply Subtype.ext; change (2⁻¹ : ℂ) • ⁅h, e⁆ = e
          rw [hhe, smul_smul]; norm_num
        rwa [heq] at h2
      · have h1 := hds ⟨h, hh⟩ ⟨f, hf⟩ ihh ihf
        have h2 := (LieAlgebra.derivedSeries ℂ B (n + 1)).smul_mem ((-2 : ℂ)⁻¹) h1
        have heq : ((-2 : ℂ)⁻¹) • (⁅(⟨h, hh⟩ : B), ⟨f, hf⟩⁆ : B) = ⟨f, hf⟩ := by
          apply Subtype.ext; change ((-2 : ℂ)⁻¹) • ⁅h, f⁆ = f
          rw [hhf, smul_smul]; norm_num
        rwa [heq] at h2
  have hh_mem := (hsub k).1
  rw [hk] at hh_mem
  have hh0 : (⟨h, hh⟩ : B) = 0 := (LieSubmodule.mem_bot _).mp hh_mem
  exact h_ne (congrArg Subtype.val hh0)

private lemma isBorel_B0 : IsBorelSubalgebra borelB0 := by
  have hsolv : LieAlgebra.IsSolvable borelB0 := by
    let I1 : LieIdeal ℂ borelB0 :=
      { carrier := {x | x.1.1 0 0 = 0 ∧ x.1.1 1 1 = 0 ∧ x.1.1 2 2 = 0}
        add_mem' := fun ha hb =>
          ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        zero_mem' := ⟨rfl, rfl, rfl⟩
        smul_mem' := fun _ {_} ha => ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
        lie_mem := fun {a b} _ => by
          have ha := a.2; have hb := b.2
          refine ⟨?_, ?_, ?_⟩ <;>
            (change (⁅a.1, b.1⁆ : G3).1 _ _ = 0; rw [lie_entry];
             simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]; ring) }
    let I2 : LieIdeal ℂ borelB0 :=
      { carrier := {x | x ∈ I1 ∧ x.1.1 0 1 = 0 ∧ x.1.1 1 2 = 0}
        add_mem' := fun ha hb =>
          ⟨I1.add_mem ha.1 hb.1, by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
        zero_mem' := ⟨I1.zero_mem, rfl, rfl⟩
        smul_mem' := fun c {_} ha =>
          ⟨I1.smul_mem c ha.1, by simp [ha.2.1], by simp [ha.2.2]⟩
        lie_mem := fun {a b} hb2 => by
          have ha := a.2; have hb := b.2; have hbd := hb2.1
          refine ⟨I1.lie_mem hb2.1, ?_, ?_⟩ <;>
            (change (⁅a.1, b.1⁆ : G3).1 _ _ = 0; rw [lie_entry];
             simp [ha.1, ha.2.2, hb.1, hb.2.2,
                   hbd.1, hbd.2.1, hbd.2.2, hb2.2.1, hb2.2.2]) }
    have hle1 : LieAlgebra.derivedSeries ℂ borelB0 1 ≤ I1 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro a _ b _
      have ha := a.2; have hb := b.2
      refine ⟨?_, ?_, ?_⟩ <;>
        (change (⁅a.1, b.1⁆ : G3).1 _ _ = 0; rw [lie_entry];
         simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]; ring)
    have hle2 : LieAlgebra.derivedSeries ℂ borelB0 2 ≤ I2 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro a ha b hb
      have had := hle1 ha; have hbd := hle1 hb
      have ha' := a.2; have hb' := b.2
      refine ⟨I1.lie_mem hbd, ?_, ?_⟩ <;>
        (change (⁅a.1, b.1⁆ : G3).1 _ _ = 0; rw [lie_entry];
         simp [ha'.1, ha'.2.2, hb'.1, hb'.2.2,
               had.1, had.2.1, had.2.2, hbd.1, hbd.2.1, hbd.2.2])
    have hle3 : LieAlgebra.derivedSeries ℂ borelB0 3 ≤ ⊥ := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_le_iff]
      intro a ha b hb
      have had := hle2 ha; have hbd := hle2 hb
      have ha' := a.2; have hb' := b.2
      rw [LieSubmodule.mem_bot]
      apply Subtype.ext; apply sl_ext; intro i j
      change (⁅a.1, b.1⁆ : G3).1 i j = 0; rw [lie_entry]
      fin_cases i <;> fin_cases j <;>
        simp [ha'.1, ha'.2.1, ha'.2.2, hb'.1, hb'.2.1, hb'.2.2,
              had.1.1, had.1.2.1, had.1.2.2, had.2.1, had.2.2,
              hbd.1.1, hbd.1.2.1, hbd.1.2.2, hbd.2.1, hbd.2.2]
    exact (LieAlgebra.isSolvable_iff (R := ℂ) (L := borelB0)).mpr ⟨3, eq_bot_iff.mpr hle3⟩
  refine ⟨hsolv, fun B hBsolv hle => le_antisymm hle ?_⟩
  intro A hA
  have hH01 : H01 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hH12 : H12 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hH02 : H02 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hE01 : Eij 0 1 (by decide) ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hE02 : Eij 0 2 (by decide) ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hE12 : Eij 1 2 (by decide) ∈ B := hle ⟨rfl, rfl, rfl⟩
  set L : G3 := A.1 1 0 • Eij 1 0 (by decide) + A.1 2 0 • Eij 2 0 (by decide) +
    A.1 2 1 • Eij 2 1 (by decide)
  have hLB : L ∈ B := by
    have hup : A.1 0 0 • H01 + (A.1 0 0 + A.1 1 1) • H12 +
        A.1 0 1 • Eij 0 1 (by decide) + A.1 0 2 • Eij 0 2 (by decide) +
        A.1 1 2 • Eij 1 2 (by decide) ∈ B :=
      B.add_mem (B.add_mem (B.add_mem (B.add_mem (B.smul_mem _ hH01) (B.smul_mem _ hH12))
        (B.smul_mem _ hE01)) (B.smul_mem _ hE02)) (B.smul_mem _ hE12)
    have heq : L = A - (A.1 0 0 • H01 + (A.1 0 0 + A.1 1 1) • H12 +
        A.1 0 1 • Eij 0 1 (by decide) + A.1 0 2 • Eij 0 2 (by decide) +
        A.1 1 2 • Eij 1 2 (by decide)) := by
      apply eq_sub_iff_add_eq.mpr
      conv_rhs => rw [sl_decomp A]
      dsimp only [L]; abel
    rw [heq]; exact B.sub_mem hA hup
  let D01 : G3 := diagSl 1 1 (-2) (by norm_num)
  let D02 : G3 := diagSl 1 (-2) 1 (by norm_num)
  let D12 : G3 := diagSl (-2) 1 1 (by norm_num)
  have hD01 : D01 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hD02 : D02 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have hD12 : D12 ∈ B := hle ⟨rfl, rfl, rfl⟩
  have h10 : A.1 1 0 = 0 := by
    by_contra hnz
    have hm : ⁅D02, ⁅D12, L⁆⁆ ∈ B := B.lie_mem hD02 (B.lie_mem hD12 hLB)
    have heq : ⁅D02, ⁅D12, L⁆⁆ = (-9 * A.1 1 0) • Eij 1 0 (by decide) := sl_ext fun i j => by
      change (⁅D02, ⁅D12, L⁆⁆ : G3).1 i j = (-9 * A.1 1 0) * (Eij 1 0 (by decide)).1 i j
      rw [lie_diagSl, lie_diagSl]
      change _ * (_ * (A.1 1 0 * _ + A.1 2 0 * _ + A.1 2 1 * _)) = _
      fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try ring)
    rw [heq] at hm
    have hcnz : (-9 * A.1 1 0 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hnz
    have hE10 : Eij 1 0 (by decide) ∈ B := by
      have hm2 := B.smul_mem (-9 * A.1 1 0)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hcnz, one_smul] at hm2
    refine not_solvable_of_sl2 B H01 (Eij 0 1 (by decide)) (Eij 1 0 (by decide))
      hH01 hE01 hE10
      (fun h => by have := congrArg (fun X : G3 => X.1 0 0) h; simp [H01, diagSl_apply] at this)
      (sl_ext fun i j => by
        rw [lie_Eij_Eji]; fin_cases i <;> fin_cases j <;>
          simp [H01, diagSl_apply])
      (sl_ext fun i j => by
        change (⁅H01, _⁆ : G3).1 i j = 2 * _; simp only [H01, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num))
      (sl_ext fun i j => by
        change (⁅H01, _⁆ : G3).1 i j = (-2) * _; simp only [H01, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num)) hBsolv
  have h21 : A.1 2 1 = 0 := by
    by_contra hnz
    have hm : ⁅D01, ⁅D02, L⁆⁆ ∈ B := B.lie_mem hD01 (B.lie_mem hD02 hLB)
    have heq : ⁅D01, ⁅D02, L⁆⁆ = (-9 * A.1 2 1) • Eij 2 1 (by decide) := sl_ext fun i j => by
      change (⁅D01, ⁅D02, L⁆⁆ : G3).1 i j = (-9 * A.1 2 1) * (Eij 2 1 (by decide)).1 i j
      rw [lie_diagSl, lie_diagSl]
      change _ * (_ * (A.1 1 0 * _ + A.1 2 0 * _ + A.1 2 1 * _)) = _
      fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try ring)
    rw [heq] at hm
    have hcnz : (-9 * A.1 2 1 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hnz
    have hE21 : Eij 2 1 (by decide) ∈ B := by
      have hm2 := B.smul_mem (-9 * A.1 2 1)⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hcnz, one_smul] at hm2
    refine not_solvable_of_sl2 B H12 (Eij 1 2 (by decide)) (Eij 2 1 (by decide))
      hH12 hE12 hE21
      (fun h => by have := congrArg (fun X : G3 => X.1 1 1) h; simp [H12, diagSl_apply] at this)
      (sl_ext fun i j => by
        rw [lie_Eij_Eji]; fin_cases i <;> fin_cases j <;>
          simp [H12, diagSl_apply])
      (sl_ext fun i j => by
        change (⁅H12, _⁆ : G3).1 i j = 2 * _; simp only [H12, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num))
      (sl_ext fun i j => by
        change (⁅H12, _⁆ : G3).1 i j = (-2) * _; simp only [H12, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num)) hBsolv
  have h20 : A.1 2 0 = 0 := by
    by_contra hnz
    have hL : L = A.1 2 0 • Eij 2 0 (by decide) := by simp [L, h10, h21]
    rw [hL] at hLB
    have hE20 : Eij 2 0 (by decide) ∈ B := by
      have hm2 := B.smul_mem (A.1 2 0)⁻¹ hLB
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hm2
    refine not_solvable_of_sl2 B H02 (Eij 0 2 (by decide)) (Eij 2 0 (by decide))
      hH02 hE02 hE20
      (fun h => by have := congrArg (fun X : G3 => X.1 0 0) h; simp [H02, diagSl_apply] at this)
      (sl_ext fun i j => by
        rw [lie_Eij_Eji]; fin_cases i <;> fin_cases j <;>
          simp [H02, diagSl_apply])
      (sl_ext fun i j => by
        change (⁅H02, _⁆ : G3).1 i j = 2 * _; simp only [H02, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num))
      (sl_ext fun i j => by
        change (⁅H02, _⁆ : G3).1 i j = (-2) * _; simp only [H02, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [Eij_apply]; try norm_num)) hBsolv
  exact ⟨h10, h20, h21⟩

/-- Conjugation by an invertible `3 × 3` matrix as a Lie algebra automorphism of `𝔰𝔩₃(ℂ)`. -/
private def conjAut (g ginv : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : g * ginv = 1) (h2 : ginv * g = 1) : G3 ≃ₗ⁅ℂ⁆ G3 :=
  { toFun := fun A => mkSl (g * A.1 * ginv) (by
      rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
      exact LinearMap.mem_ker.mp A.2)
    invFun := fun A => mkSl (ginv * A.1 * g) (by
      rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
      exact LinearMap.mem_ker.mp A.2)
    left_inv := fun A => Subtype.ext (by
      change ginv * (g * A.1 * ginv) * g = A.1
      calc ginv * (g * A.1 * ginv) * g = (ginv * g) * A.1 * (ginv * g) := by
            simp only [Matrix.mul_assoc]
        _ = A.1 := by rw [h2, Matrix.one_mul, Matrix.mul_one])
    right_inv := fun A => Subtype.ext (by
      change g * (ginv * A.1 * g) * ginv = A.1
      calc g * (ginv * A.1 * g) * ginv = (g * ginv) * A.1 * (g * ginv) := by
            simp only [Matrix.mul_assoc]
        _ = A.1 := by rw [h1, Matrix.one_mul, Matrix.mul_one])
    map_add' := fun A B => Subtype.ext (by
      change g * (A.1 + B.1) * ginv = g * A.1 * ginv + g * B.1 * ginv
      rw [Matrix.mul_add, Matrix.add_mul])
    map_smul' := fun c A => Subtype.ext (by
      change g * (c • A.1) * ginv = c • (g * A.1 * ginv)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    map_lie' := fun {A B} => Subtype.ext (by
      change g * (A.1 * B.1 - B.1 * A.1) * ginv =
        (g * A.1 * ginv) * (g * B.1 * ginv) - (g * B.1 * ginv) * (g * A.1 * ginv)
      have hmul : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
          (g * X * ginv) * (g * Y * ginv) = g * (X * Y) * ginv := fun X Y => by
        calc (g * X * ginv) * (g * Y * ginv) = g * (X * ((ginv * g) * Y)) * ginv := by
              simp only [Matrix.mul_assoc]
          _ = g * (X * Y) * ginv := by rw [h2, Matrix.one_mul]
      rw [hmul, hmul, Matrix.mul_sub, Matrix.sub_mul]) }

private lemma solvable_map (φ : G3 ≃ₗ⁅ℂ⁆ G3) (B : LieSubalgebra ℂ G3)
    (hB : LieAlgebra.IsSolvable B) : LieAlgebra.IsSolvable (B.map φ.toLieHom) := by
  have : LieAlgebra.IsSolvable B := hB
  let f : B →ₗ⁅ℂ⁆ B.map φ.toLieHom :=
    { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x.1)
      map_lie' := fun {x y} => Subtype.ext (φ.map_lie (x := x.1) (y := y.1)) }
  have hsurj : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  exact Function.Surjective.lieAlgebra_isSolvable hsurj

private lemma isBorel_map (φ : G3 ≃ₗ⁅ℂ⁆ G3) {B : LieSubalgebra ℂ G3}
    (hB : IsBorelSubalgebra B) : IsBorelSubalgebra (B.map φ.toLieHom) := by
  refine ⟨solvable_map φ B hB.1, fun B' hB' hle => le_antisymm hle ?_⟩
  have hle' : B ≤ B'.map φ.symm.toLieHom := fun x hx =>
    ⟨φ x, hle ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  have heq := hB.2 _ (solvable_map φ.symm B' hB') hle'
  intro y hy
  have : φ.symm y ∈ B := heq.symm ▸ ⟨y, hy, rfl⟩
  exact ⟨φ.symm y, this, φ.apply_symm_apply y⟩

/-- The reflected Borel subalgebra `𝔟_* = s_{α₁}(𝔟₀)`, stabilizing `<e₁> ⊂ <e₀, e₁>`. -/
private def borelBs : LieSubalgebra ℂ G3 where
  carrier := {A : G3 | A.1 0 1 = 0 ∧ A.1 2 0 = 0 ∧ A.1 2 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' _ {_} ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩
  lie_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [lie_entry] <;>
      simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

private lemma isBorel_Bs : IsBorelSubalgebra borelBs := by
  let s : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have hs : s * s = 1 := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [s, mul_entry]
  have hmap : borelB0.map (conjAut s s hs hs).toLieHom = borelBs := by
    ext A; constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hB
      change (s * B.1 * s) 0 1 = 0 ∧ (s * B.1 * s) 2 0 = 0 ∧ (s * B.1 * s) 2 1 = 0
      refine ⟨by simp only [mul_entry]; simpa [s] using h1,
        by simp only [mul_entry]; simpa [s] using h3,
        by simp only [mul_entry]; simpa [s] using h2⟩
    · intro hA
      obtain ⟨h1, h2, h3⟩ := hA
      refine ⟨(conjAut s s hs hs).symm A, ?_, (conjAut s s hs hs).apply_symm_apply A⟩
      change (s * A.1 * s) 1 0 = 0 ∧ (s * A.1 * s) 2 0 = 0 ∧ (s * A.1 * s) 2 1 = 0
      refine ⟨by simp only [mul_entry]; simpa [s] using h1,
        by simp only [mul_entry]; simpa [s] using h3,
        by simp only [mul_entry]; simpa [s] using h2⟩
  rw [← hmap]
  exact isBorel_map (conjAut s s hs hs) isBorel_B0

private def rootWt (i j : Fin 3) (H : cartanH) : ℂ :=
  H.1.1 i i - H.1.1 j j

private lemma cartan_le_B0 : cartanH ≤ borelB0 := fun _ hA =>
  ⟨hA 1 0 (by decide), hA 2 0 (by decide), hA 2 1 (by decide)⟩

private lemma cartan_le_Bs : cartanH ≤ borelBs := fun _ hA =>
  ⟨hA 0 1 (by decide), hA 2 0 (by decide), hA 2 1 (by decide)⟩

private lemma shifted_end_pow (H : cartanH) (c : ℂ) (k : ℕ) (A : G3) (i j : Fin 3) :
    let T : Module.End ℂ G3 := LieModule.toEnd ℂ cartanH G3 H - c • (1 : Module.End ℂ G3)
    ((T ^ k) A).1 i j = (H.1.1 i i - H.1.1 j j - c) ^ k * A.1 i j := by
  intro T
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (⁅H.1, (T ^ k) A⁆ : G3).1 i j - c * (((T ^ k) A).1 i j) = _
    rw [lie_cartan_entry, ih]; ring

private lemma mem_rootSpace_entry (α : cartanH → ℂ) (A : G3)
    (hA : A ∈ LieAlgebra.rootSpace cartanH α) (i j : Fin 3) (h : A.1 i j ≠ 0) :
    α = rootWt i j := by
  rw [LieModule.mem_genWeightSpace] at hA
  funext H
  obtain ⟨k, hk⟩ := hA H
  have hent := shifted_end_pow H (α H) k A i j
  dsimp only at hent
  rw [hk] at hent
  change (0 : ℂ) = _ at hent
  have hsub := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hent.symm).resolve_right h)
  simp only [rootWt]; linear_combination -hsub

private lemma Eij_mem_rootSpace (i j : Fin 3) (hij : i ≠ j) :
    Eij i j hij ∈ LieAlgebra.rootSpace cartanH (rootWt i j) := by
  rw [LieModule.mem_genWeightSpace]
  intro H
  refine ⟨1, sl_ext fun r s => ?_⟩
  have hent := shifted_end_pow H (rootWt i j H) 1 (Eij i j hij) r s
  dsimp only at hent
  change _ = (0 : ℂ)
  rw [hent, pow_one, Eij_apply]
  by_cases hrs : r = i ∧ s = j
  · rcases hrs with ⟨rfl, rfl⟩; simp [rootWt]
  · simp [hrs]

private lemma rootWt_inj {i j r s : Fin 3} (hij : i ≠ j) (heq : rootWt r s = rootWt i j) :
    r = i ∧ s = j := by
  have h1 := congrFun heq ⟨H01, diagSl_mem_H 1 (-1) 0 (by norm_num)⟩
  have h2 := congrFun heq ⟨H12, diagSl_mem_H 0 1 (-1) (by norm_num)⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (fin_cases r <;> fin_cases s <;>
      (simp [rootWt, H01, H12, diagSl_apply] at h1 h2 ⊢; try norm_num at h1; try norm_num at h2))

private lemma rootSpace_eq_span (i j : Fin 3) (hij : i ≠ j) :
    (LieAlgebra.rootSpace cartanH (rootWt i j) : Submodule ℂ G3) =
      Submodule.span ℂ {Eij i j hij} := by
  apply le_antisymm
  · intro A hA
    have hAeq : A = A.1 i j • Eij i j hij := sl_ext fun r s => by
      change A.1 r s = A.1 i j * (Eij i j hij).1 r s
      rw [Eij_apply]
      by_cases hrs : r = i ∧ s = j
      · rcases hrs with ⟨rfl, rfl⟩; simp
      · simp only [hrs, ↓reduceIte, mul_zero]
        by_contra hnz
        exact hrs (rootWt_inj hij (mem_rootSpace_entry _ A hA r s hnz).symm)
    rw [hAeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Eij_mem_rootSpace i j hij

private lemma isPositiveRoot_iff (β : cartanH → ℂ) :
    IsPositiveRoot cartanH borelB0 β ↔
      β = rootWt 0 1 ∨ β = rootWt 0 2 ∨ β = rootWt 1 2 := by
  constructor
  · rintro ⟨hβ0, hne, hle⟩
    obtain ⟨A, hA, hA0⟩ : ∃ A ∈ LieAlgebra.rootSpace cartanH β, A ≠ 0 := by
      by_contra h; push Not at h
      exact hne ((LieSubmodule.eq_bot_iff _).mpr fun x hx => h x hx)
    obtain ⟨h10, h20, h21⟩ := hle hA
    by_cases h01 : A.1 0 1 ≠ 0
    · exact Or.inl (mem_rootSpace_entry β A hA 0 1 h01)
    · by_cases h02 : A.1 0 2 ≠ 0
      · exact Or.inr (Or.inl (mem_rootSpace_entry β A hA 0 2 h02))
      · by_cases h12 : A.1 1 2 ≠ 0
        · exact Or.inr (Or.inr (mem_rootSpace_entry β A hA 1 2 h12))
        · push Not at h01 h02 h12
          have hdiag : ∃ i : Fin 3, A.1 i i ≠ 0 := by
            by_contra hd; push Not at hd
            apply hA0; apply sl_ext; intro r s
            fin_cases r <;> fin_cases s <;>
              first | exact hd _ | assumption
          obtain ⟨i, hi⟩ := hdiag
          exact (hβ0 ((mem_rootSpace_entry β A hA i i hi).trans (funext fun H => sub_self _))).elim
  · have mk_pos : ∀ (i j : Fin 3) (hij : i ≠ j), Eij i j hij ∈ borelB0 →
        IsPositiveRoot cartanH borelB0 (rootWt i j) := fun i j hij hB => by
      refine ⟨fun h0 => ?_, fun hbot => ?_, ?_⟩
      · have h2 := congrFun h0 ⟨H02, diagSl_mem_H 1 0 (-1) (by norm_num)⟩
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
          (simp [rootWt, H02, diagSl_apply] at h2; try norm_num at h2)
      · have hm : Eij i j hij ∈ LieAlgebra.rootSpace cartanH (rootWt i j) :=
          Eij_mem_rootSpace i j hij
        rw [hbot, LieSubmodule.mem_bot] at hm
        have := congrArg (fun X : G3 => X.1 i j) hm
        simp [Eij_apply] at this
      · rw [rootSpace_eq_span i j hij, Submodule.span_singleton_le_iff_mem]; exact hB
    rintro (rfl | rfl | rfl)
    · exact mk_pos 0 1 (by decide) ⟨rfl, rfl, rfl⟩
    · exact mk_pos 0 2 (by decide) ⟨rfl, rfl, rfl⟩
    · exact mk_pos 1 2 (by decide) ⟨rfl, rfl, rfl⟩

private lemma isSimpleRoot_01 : IsSimpleRoot cartanH borelB0 (rootWt 0 1) := by
  refine ⟨(isPositiveRoot_iff _).mpr (Or.inl rfl), ?_⟩
  rintro ⟨β, γ, hβ, hγ, heq⟩
  let h02 : cartanH := ⟨H02, diagSl_mem_H 1 0 (-1) (by norm_num)⟩
  have val : ∀ δ, IsPositiveRoot cartanH borelB0 δ → δ h02 = 1 ∨ δ h02 = 2 := by
    intro δ hδ
    rcases (isPositiveRoot_iff δ).mp hδ with rfl | rfl | rfl
    · exact Or.inl (by simp [rootWt, h02, H02, diagSl_apply])
    · exact Or.inr (by simp [rootWt, h02, H02, diagSl_apply]; norm_num)
    · exact Or.inl (by simp [rootWt, h02, H02, diagSl_apply])
  have hsum : rootWt 0 1 h02 = β h02 + γ h02 := congrFun heq h02
  have hv : rootWt 0 1 h02 = 1 := by simp [rootWt, h02, H02, diagSl_apply]
  rcases val β hβ with hb | hb <;> rcases val γ hγ with hc | hc <;>
    rw [hv, hb, hc] at hsum <;> norm_num at hsum

private lemma isSimpleRefl_Bs :
    IsSimpleReflectionBorel cartanH borelB0 (rootWt 0 1) borelBs := by
  refine ⟨isBorel_Bs, cartan_le_Bs, ?_, ?_⟩
  · have hneg : -rootWt 0 1 = rootWt 1 0 := by funext H; simp [rootWt]
    rw [hneg, rootSpace_eq_span 1 0 (by decide), Submodule.span_singleton_le_iff_mem]
    exact ⟨rfl, rfl, rfl⟩
  · intro β hβ hne
    rcases (isPositiveRoot_iff β).mp hβ with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [rootSpace_eq_span 0 2 (by decide), Submodule.span_singleton_le_iff_mem]
      exact ⟨rfl, rfl, rfl⟩
    · rw [rootSpace_eq_span 1 2 (by decide), Submodule.span_singleton_le_iff_mem]
      exact ⟨rfl, rfl, rfl⟩

/-- Elementary transvection automorphisms `Ad(1 + c E_{ij}) = exp(ad(c E_{ij}))` lie in
`innerAutGroup G3`. -/
private lemma conj_transvection_mem_inner (i j : Fin 3) (hij : i ≠ j) (c : ℂ) :
    let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single i j c
    ∃ h1 : (1 + N) * (1 - N) = 1, ∃ h2 : (1 - N) * (1 + N) = 1,
      (conjAut (1 + N) (1 - N) h1 h2).toLinearEquiv ∈ innerAutGroup G3 := by
  intro N
  have hN2 : N * N = 0 := Matrix.ext fun r s => by
    rw [mul_entry]; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [N, Matrix.single_apply]
  have h1 : (1 + N) * (1 - N) = 1 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hN2]; abel
  have h2 : (1 - N) * (1 + N) = 1 := by
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hN2]; abel
  let φ := conjAut (1 + N) (1 - N) h1 h2
  refine ⟨h1, h2, Subgroup.subset_closure ⟨fun a b => φ.map_lie (x := a) (y := b), ?_⟩⟩
  let y : G3 := c • Eij i j hij
  have hy : y.1 = N := Matrix.ext fun r s => by
    change c * (Eij i j hij).1 r s = Matrix.single i j c r s
    simp [Eij_apply, Matrix.single_apply, eq_comm]
  have had2 : ∀ x : G3, ((LieAlgebra.ad ℂ G3 y ^ 2) x).1 = -((2 : ℂ) • (N * x.1 * N)) := by
    intro x
    have hst : (LieAlgebra.ad ℂ G3 y ^ 2) x = ⁅y, ⁅y, x⁆⁆ := by
      rw [sq, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
    rw [hst]
    change y.1 * (y.1 * x.1 - x.1 * y.1) - (y.1 * x.1 - x.1 * y.1) * y.1 = _
    rw [hy, two_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hN2, Matrix.zero_mul]
    simp only [Matrix.mul_assoc, hN2, Matrix.mul_zero]
    abel
  have had3_apply : ∀ x : G3, (LieAlgebra.ad ℂ G3 y ^ 3) x = 0 := fun x => by
    have hstep : (LieAlgebra.ad ℂ G3 y ^ 3) x = ⁅y, (LieAlgebra.ad ℂ G3 y ^ 2) x⁆ := by
      rw [pow_succ' _ 2, Module.End.mul_apply, LieAlgebra.ad_apply]
    rw [hstep]; apply Subtype.ext
    change y.1 * ((LieAlgebra.ad ℂ G3 y ^ 2) x).1 - ((LieAlgebra.ad ℂ G3 y ^ 2) x).1 * y.1 = 0
    rw [had2, hy, Matrix.mul_neg, Matrix.neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hL : N * (N * x.1 * N) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hN2, Matrix.zero_mul, Matrix.zero_mul]
    have hR : N * x.1 * N * N = 0 := by rw [Matrix.mul_assoc, hN2, Matrix.mul_zero]
    rw [hL, hR, smul_zero, neg_zero, sub_zero]
  have had3 : LieAlgebra.ad ℂ G3 y ^ 3 = 0 := LinearMap.ext had3_apply
  have hexp : ∀ x : G3, φ x =
      ∑ k ∈ Finset.range (Module.finrank ℂ G3 + 1),
        ((k.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ G3 y ^ k) x) := by
    intro x
    let T := LieAlgebra.ad ℂ G3 y
    have hsplit : ∑ k ∈ Finset.range (Module.finrank ℂ G3 + 1),
        ((k.factorial : ℂ)⁻¹) • ((T ^ k) x) =
        ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹) • ((T ^ k) x) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by rw [finrank_G3]; omega)) fun k _ hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hT0 : (T ^ (3 + m)) x = 0 := by rw [pow_add, had3, zero_mul, LinearMap.zero_apply]
      rw [hT0, smul_zero]
    change φ x = ∑ k ∈ Finset.range (Module.finrank ℂ G3 + 1),
      ((k.factorial : ℂ)⁻¹) • ((T ^ k) x)
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ((Nat.factorial 0 : ℂ)⁻¹) • ((T ^ 0) x) = x := by simp
    have h1t : ((Nat.factorial 1 : ℂ)⁻¹) • ((T ^ 1) x) = ⁅y, x⁆ := by simp [T]
    have h2c : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
    rw [h0, h1t, h2c]
    apply Subtype.ext
    have h2m : (((2 : ℂ)⁻¹ • ((T ^ 2) x)) : G3).1 = -(N * x.1 * N) := by
      change (2 : ℂ)⁻¹ • ((LieAlgebra.ad ℂ G3 y ^ 2) x).1 = _
      rw [had2, smul_neg, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    have hval : (x + ⁅y, x⁆ + (2 : ℂ)⁻¹ • ((T ^ 2) x)).1 =
        x.1 + (N * x.1 - x.1 * N) + -(N * x.1 * N) := by
      change x.1 + (y.1 * x.1 - x.1 * y.1) + (((2 : ℂ)⁻¹ • ((T ^ 2) x)) : G3).1 = _
      rw [hy, h2m]
    change (1 + N) * x.1 * (1 - N) = (x + ⁅y, x⁆ + (2 : ℂ)⁻¹ • ((T ^ 2) x)).1
    rw [hval, add_mul, one_mul, mul_sub, add_mul, mul_one, mul_one, add_mul]
    abel
  exact ⟨y, ⟨3, had3⟩, hexp⟩

/-- Complementary subspace `Q_* = span{E₀₁, E₂₀, E₂₁}` to `borelBs`. -/
private def compQs : Submodule ℂ G3 where
  carrier := {A : G3 | A.1 0 0 = 0 ∧ A.1 1 1 = 0 ∧ A.1 2 2 = 0 ∧
    A.1 0 2 = 0 ∧ A.1 1 0 = 0 ∧ A.1 1 2 = 0}
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
     by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2.1, hb.2.2.2.2.1],
     by simp [ha.2.2.2.2.2, hb.2.2.2.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  smul_mem' _ {_} ha :=
    ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1],
     by simp [ha.2.2.2.1], by simp [ha.2.2.2.2.1], by simp [ha.2.2.2.2.2]⟩

private lemma isCompl_Bs_Qs : IsCompl borelBs.toSubmodule compQs := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · intro A hB hQ
    apply sl_ext; intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact hB.1 | exact hB.2.1 | exact hB.2.2 |
        exact hQ.1 | exact hQ.2.1 | exact hQ.2.2.1 |
        exact hQ.2.2.2.1 | exact hQ.2.2.2.2.1 | exact hQ.2.2.2.2.2
  · intro A _
    let q : G3 := A.1 0 1 • Eij 0 1 (by decide) + A.1 2 0 • Eij 2 0 (by decide) +
      A.1 2 1 • Eij 2 1 (by decide)
    have hq : q ∈ compQs := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [q, Eij_apply]
    have hb : A - q ∈ borelBs.toSubmodule := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [q, Eij_apply]
    rw [show A = (A - q) + q from (sub_add_cancel A q).symm]
    exact Submodule.add_mem_sup hb hq

private def L1Aux : borelBs.toSubmodule →ₗ[ℂ] compQs where
  toFun M := ⟨(M.1.1 1 1 - M.1.1 0 0) • Eij 0 1 (by decide),
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Eij_apply]⟩
  map_add' M N := Subtype.ext (sl_ext fun i j => by
    change _ = (M.1.1 1 1 - M.1.1 0 0) * _ + (N.1.1 1 1 - N.1.1 0 0) * _
    by_cases h : i = 0 ∧ j = 1 <;> simp [Eij_apply, h]; ring)
  map_smul' c M := Subtype.ext (sl_ext fun i j => by
    change _ = c * ((M.1.1 1 1 - M.1.1 0 0) * _)
    by_cases h : i = 0 ∧ j = 1 <;> simp [Eij_apply, h]; ring)

private def L2Aux : borelBs.toSubmodule →ₗ[ℂ] compQs where
  toFun M := ⟨M.1.1 1 0 • Eij 0 1 (by decide),
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Eij_apply]⟩
  map_add' M N := Subtype.ext (sl_ext fun i j => by
    change _ = M.1.1 1 0 * _ + N.1.1 1 0 * _
    by_cases h : i = 0 ∧ j = 1 <;> simp [Eij_apply, h])
  map_smul' c M := Subtype.ext (sl_ext fun i j => by
    change _ = c * (M.1.1 1 0 * _)
    by_cases h : i = 0 ∧ j = 1 <;> simp [Eij_apply, h])

private def Ltau (τ : ℂ) : borelBs.toSubmodule →ₗ[ℂ] compQs :=
  τ • L1Aux + (τ ^ 2) • L2Aux

private lemma Ltau_zero : Ltau 0 = 0 := by simp [Ltau]

private lemma graph_zero :
    graphSubmodule (0 : borelBs.toSubmodule →ₗ[ℂ] compQs) = borelBs.toSubmodule := by
  ext A; simp [graphSubmodule]

private def transv01 (τ : ℂ) : G3 ≃ₗ⁅ℂ⁆ G3 :=
  let N : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 τ
  have hN2 : N * N = 0 := Matrix.ext fun r s => by
    rw [mul_entry]; simp [N, Matrix.single_apply]
  conjAut (1 + N) (1 - N)
    (by rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hN2]; abel)
    (by rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hN2]; abel)

private def borelBtau (τ : ℂ) : LieSubalgebra ℂ G3 :=
  borelBs.map (transv01 τ).toLieHom

private lemma borelBtau_toSubmodule (τ : ℂ) :
    (borelBtau τ).toSubmodule = graphSubmodule (Ltau τ) := by
  ext A
  simp only [borelBtau, graphSubmodule, LinearMap.mem_range, LinearMap.add_apply,
    LinearMap.comp_apply, Submodule.coe_subtype]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hB1, hB2, hB3⟩ := hB
    let A0 : G3 := transv01 τ B
    let P0 : Matrix (Fin 3) (Fin 3) ℂ :=
      (1 + Matrix.single 0 1 τ) * B.1 * (1 - Matrix.single 0 1 τ)
    have hA0 : ∀ i j : Fin 3, A0.1 i j = P0 i j := fun _ _ => rfl
    let M : G3 := A0 - A0.1 0 1 • Eij 0 1 (by decide)
    have hMv : ∀ i j : Fin 3, M.1 i j = A0.1 i j - A0.1 0 1 * (Eij 0 1 (by decide)).1 i j :=
      fun _ _ => rfl
    have hM : M ∈ borelBs.toSubmodule :=
      ⟨by simp [hMv, Eij_apply],
       by simp [hMv, hA0, P0, Eij_apply, mul_entry, hB2, hB3],
       by simp [hMv, hA0, P0, Eij_apply, mul_entry, hB2, hB3]⟩
    refine ⟨⟨M, hM⟩, sl_ext fun i j => ?_⟩
    have hL : (Ltau τ ⟨M, hM⟩).1.1 i j =
        (τ * (M.1 1 1 - M.1 0 0) + τ ^ 2 * M.1 1 0) * (Eij 0 1 (by decide)).1 i j := by
      change τ * ((M.1 1 1 - M.1 0 0) * _) + τ ^ 2 * (M.1 1 0 * _) = _; ring
    change M.1 i j + (Ltau τ ⟨M, hM⟩).1.1 i j = A0.1 i j
    rw [hL]
    fin_cases i <;> fin_cases j <;>
      (simp [hMv, hA0, P0, Eij_apply, mul_entry, hB1, hB2, hB3]; try ring)
  · rintro ⟨⟨M, hM⟩, rfl⟩
    obtain ⟨hM1, hM2, hM3⟩ := hM
    let A1 : G3 := M + (Ltau τ ⟨M, ⟨hM1, hM2, hM3⟩⟩).1
    refine ⟨(transv01 τ).symm A1, ?_, (transv01 τ).apply_symm_apply A1⟩
    let P : Matrix (Fin 3) (Fin 3) ℂ := (1 - Matrix.single 0 1 τ) * A1.1 * (1 + Matrix.single 0 1 τ)
    change P 0 1 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0
    have hA1 : ∀ i j : Fin 3, A1.1 i j = M.1 i j +
        (τ * (M.1 1 1 - M.1 0 0) + τ ^ 2 * M.1 1 0) * (Eij 0 1 (by decide)).1 i j :=
      fun i j => by
        change M.1 i j + (τ * ((M.1 1 1 - M.1 0 0) * _) + τ ^ 2 * (M.1 1 0 * _)) = _
        ring
    exact ⟨by simp [P, mul_entry, hA1, Eij_apply, hM1]; ring,
      by simp [P, mul_entry, hA1, Eij_apply, hM2, hM3],
      by simp [P, mul_entry, hA1, Eij_apply, hM2, hM3]⟩

private lemma pair_mem_orbitClosureY (τ : ℂ) :
    (borelBs, borelBtau τ) ∈ orbitClosureY borelB0 borelBs := by
  let tG : TopologicalSpace (Submodule ℂ G3) :=
    ⨆ (W : Submodule ℂ G3) (Q : Submodule ℂ G3) (_ : IsCompl W Q),
      @TopologicalSpace.coinduced (W →ₗ[ℂ] Q) (Submodule ℂ G3) graphSubmodule (moduleTopology ℂ _)
  let _ : TopologicalSpace (Submodule ℂ G3) := tG
  let orb : Set (Submodule ℂ G3 × Submodule ℂ G3) :=
    {r | ∃ φ ∈ innerAutGroup G3,
      r = (Submodule.map (φ : G3 →ₗ[ℂ] G3) borelB0.toSubmodule,
           Submodule.map (φ : G3 →ₗ[ℂ] G3) borelBs.toSubmodule)}
  have hmem_ne : ∀ t : ℂ, t ≠ 0 → (borelBs.toSubmodule, (borelBtau t).toSubmodule) ∈ orb := by
    intro t ht
    obtain ⟨h1a, h2a, hφa⟩ := conj_transvection_mem_inner 0 1 (by decide) t
    obtain ⟨h1b, h2b, hφb⟩ := conj_transvection_mem_inner 1 0 (by decide) (-t⁻¹)
    let φa := (conjAut _ _ h1a h2a).toLinearEquiv
    let φb := (conjAut _ _ h1b h2b).toLinearEquiv
    refine ⟨φa * φb, Subgroup.mul_mem _ hφa hφb, ?_⟩
    let g : Matrix (Fin 3) (Fin 3) ℂ := !![0, t, 0; -t⁻¹, 1, 0; 0, 0, 1]
    let gi : Matrix (Fin 3) (Fin 3) ℂ := !![1, -t, 0; t⁻¹, 0, 0; 0, 0, 1]
    have hL : (1 + Matrix.single 0 1 t) * (1 + Matrix.single 1 0 (-t⁻¹)) = g :=
      Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [g, mul_entry, mul_inv_cancel₀ ht]
    have hR : (1 - Matrix.single 1 0 (-t⁻¹)) * (1 - Matrix.single 0 1 t) = gi :=
      Matrix.ext fun i j => by
        fin_cases i <;> fin_cases j <;> simp [gi, mul_entry, inv_mul_cancel₀ ht]
    have hmul_val : ∀ X : G3, ((φa * φb) X).1 = g * X.1 * gi := fun X => by
      change (1 + Matrix.single 0 1 t) *
        ((1 + Matrix.single 1 0 (-t⁻¹)) * X.1 * (1 - Matrix.single 1 0 (-t⁻¹))) *
        (1 - Matrix.single 0 1 t) = _
      calc _ = ((1 + Matrix.single 0 1 t) * (1 + Matrix.single 1 0 (-t⁻¹))) * X.1 *
            ((1 - Matrix.single 1 0 (-t⁻¹)) * (1 - Matrix.single 0 1 t)) := by
            simp only [Matrix.mul_assoc]
        _ = g * X.1 * gi := by rw [hL, hR]
    have hg1 : gi * g = 1 := Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [g, gi, mul_entry, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht]
    have hinv_val : ∀ X : G3, ((φa * φb).symm X).1 = gi * X.1 * g := fun X => by
      have hY := hmul_val ((φa * φb).symm X)
      rw [LinearEquiv.apply_symm_apply] at hY
      symm
      calc gi * X.1 * g = (gi * g) * ((φa * φb).symm X).1 * (gi * g) := by
            rw [hY]; simp only [Matrix.mul_assoc]
        _ = ((φa * φb).symm X).1 := by rw [hg1, Matrix.one_mul, Matrix.mul_one]
    refine Prod.ext ?_ ?_
    · ext A; constructor
      · rintro ⟨hA1, hA2, hA3⟩
        refine ⟨(φa * φb).symm A, ?_, (φa * φb).apply_symm_apply A⟩
        show ((φa * φb).symm A).1 1 0 = 0 ∧ ((φa * φb).symm A).1 2 0 = 0 ∧
          ((φa * φb).symm A).1 2 1 = 0
        rw [hinv_val]
        refine ⟨by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hA1],
          by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hA2, hA3],
          by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hA2, hA3]⟩
      · rintro ⟨B, ⟨hB1, hB2, hB3⟩, rfl⟩
        show ((φa * φb) B).1 0 1 = 0 ∧ ((φa * φb) B).1 2 0 = 0 ∧ ((φa * φb) B).1 2 1 = 0
        rw [hmul_val]
        refine ⟨by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hB1],
          by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hB2, hB3],
          by rw [mul_entry, mul_entry, mul_entry, mul_entry]; simp [g, gi, hB2, hB3]⟩
    · ext A; constructor
      · rintro ⟨B, ⟨hB1, hB2, hB3⟩, rfl⟩
        refine ⟨φb.symm B, ?_, by change φa (φb (φb.symm B)) = φa B; simp⟩
        let Qm : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 - Matrix.single 1 0 (-t⁻¹)) * B.1 * (1 + Matrix.single 1 0 (-t⁻¹))
        change Qm 0 1 = 0 ∧ Qm 2 0 = 0 ∧ Qm 2 1 = 0
        refine ⟨by simp [Qm, mul_entry, hB1], by simp [Qm, mul_entry, hB2, hB3],
          by simp [Qm, mul_entry, hB3]⟩
      · rintro ⟨B, ⟨hB1, hB2, hB3⟩, rfl⟩
        refine ⟨φb B, ?_, rfl⟩
        let Qp : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 + Matrix.single 1 0 (-t⁻¹)) * B.1 * (1 - Matrix.single 1 0 (-t⁻¹))
        change Qp 0 1 = 0 ∧ Qp 2 0 = 0 ∧ Qp 2 1 = 0
        refine ⟨by simp [Qp, mul_entry, hB1], by simp [Qp, mul_entry, hB2, hB3],
          by simp [Qp, mul_entry, hB3]⟩
  refine ⟨isBorel_Bs, isBorel_map (transv01 τ) isBorel_Bs, ?_⟩
  by_cases hτ : τ = 0
  · subst hτ
    let _ : TopologicalSpace (borelBs.toSubmodule →ₗ[ℂ] compQs) := moduleTopology ℂ _
    have : IsModuleTopology ℂ (borelBs.toSubmodule →ₗ[ℂ] compQs) := ⟨rfl⟩
    have : ContinuousAdd (borelBs.toSubmodule →ₗ[ℂ] compQs) := IsModuleTopology.toContinuousAdd ℂ _
    have : ContinuousSMul ℂ (borelBs.toSubmodule →ₗ[ℂ] compQs) := inferInstance
    have hcont_g : Continuous (graphSubmodule :
        (borelBs.toSubmodule →ₗ[ℂ] compQs) → Submodule ℂ G3) :=
      continuous_iff_coinduced_le.mpr
        (le_iSup_of_le borelBs.toSubmodule
          (le_iSup_of_le compQs (le_iSup_of_le isCompl_Bs_Qs le_rfl)))
    have hcont_L : Continuous Ltau :=
      (continuous_id.smul continuous_const).add ((continuous_pow 2).smul continuous_const)
    have hcont_pair : Continuous (fun t : ℂ =>
        (borelBs.toSubmodule, (borelBtau t).toSubmodule)) := by
      have heq : (fun t : ℂ => (borelBs.toSubmodule, (borelBtau t).toSubmodule)) =
          fun t : ℂ => (borelBs.toSubmodule, graphSubmodule (Ltau t)) :=
        funext fun t => by rw [borelBtau_toSubmodule]
      rw [heq]
      exact continuous_const.prodMk (hcont_g.comp hcont_L)
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ => (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa using h0
    refine mem_closure_of_tendsto (hcont_pair.continuousAt.tendsto.comp hseq)
      (Eventually.of_forall fun n => hmem_ne (((n : ℂ) + 1)⁻¹)
        (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)))
  · exact subset_closure (hmem_ne τ hτ)

/-- Every ad-nilpotent element of `𝔰𝔩₃(ℂ)` kills any eigenvector in `ℂ³`. -/
private lemma eigenvalue_eq_zero_of_nilpotentCone {X : G3} (hX : X ∈ nilpotentCone G3)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) {μ : ℂ} (hXv : X.1 *ᵥ v = μ • v) : μ = 0 := by
  have hsame : ∀ ν : ℂ, ∀ w : Fin 3 → ℂ, w ≠ 0 → X.1ᵀ *ᵥ w = ν • w → ν = μ := by
    intro ν w hw hXw
    by_contra hne
    let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => v i * w j
    have htrM : M.trace = 0 := by
      have h1 : dotProduct (X.1 *ᵥ v) w = μ * dotProduct v w := by
        rw [hXv, smul_dotProduct, smul_eq_mul]
      have h2 : dotProduct (X.1 *ᵥ v) w = ν * dotProduct v w := by
        have hw' : w ᵥ* X.1 = ν • w := by rw [← Matrix.mulVec_transpose, hXw]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, hw', smul_dotProduct, smul_eq_mul,
          dotProduct_comm]
      have hd : dotProduct v w = 0 :=
        (mul_eq_zero.mp (show (ν - μ) * dotProduct v w = 0 by linear_combination h1 - h2)).resolve_left
          (sub_ne_zero.mpr hne)
      rw [trace_eq]; simpa [M, dotProduct, Fin.sum_univ_three, add_assoc] using hd
    let Ms : G3 := mkSl M htrM
    have hM0 : M ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      intro h0
      exact mul_ne_zero hi hj (congrFun (congrFun h0 i) j)
    have had_pow : ∀ k : ℕ, ((LieAlgebra.ad ℂ G3 X ^ k) Ms).1 = (μ - ν) ^ k • M := by
      intro k
      induction k with
      | zero => simp [Ms, mkSl]
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        change X.1 * ((LieAlgebra.ad ℂ G3 X ^ k) Ms).1 -
          ((LieAlgebra.ad ℂ G3 X ^ k) Ms).1 * X.1 = _
        rw [ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, pow_succ, mul_smul]
        have hXM : X.1 * M - M * X.1 = (μ - ν) • M := Matrix.ext fun i j => ?_
        · rw [hXM]
        have hvi : (X.1 *ᵥ v) i = μ * v i := by rw [hXv]; simp
        have hwj : (X.1ᵀ *ᵥ w) j = ν * w j := by rw [hXw]; simp
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply] at hvi hwj
        simp only [M, Matrix.sub_apply, mul_entry, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination w j * hvi - v i * hwj
    obtain ⟨k, hk⟩ := hX
    have h0 : ((LieAlgebra.ad ℂ G3 X ^ k) Ms).1 = 0 := by rw [hk]; rfl
    rw [had_pow] at h0
    exact pow_ne_zero k (sub_ne_zero.mpr (Ne.symm hne)) ((smul_eq_zero.mp h0).resolve_right hM0)
  have hsplit : X.1.charpoly.Splits := IsAlgClosed.splits _
  have hroot : ∀ ν : ℂ, ν ∈ X.1.charpoly.roots → ν = μ := by
    intro ν hν
    have his : X.1.charpoly.IsRoot ν := Polynomial.isRoot_of_mem_roots hν
    have hd1 : (ν • (1 : Matrix (Fin 3) (Fin 3) ℂ) - X.1).det = 0 := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly] at his
      have hsc : Matrix.scalar (Fin 3) ν = ν • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]
      rwa [← hsc]
    have hd2 : (X.1ᵀ - ν • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
      have : (X.1 - ν • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
        rw [show X.1 - ν • (1 : Matrix (Fin 3) (Fin 3) ℂ) = -(ν • 1 - X.1) by abel,
          Matrix.det_neg, hd1, mul_zero]
      rw [← Matrix.det_transpose] at this
      simpa [Matrix.transpose_sub, Matrix.transpose_smul] using this
    obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd2
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hsame ν w hw hker
  have hcard : X.1.charpoly.roots.card = 3 := by
    simpa [Matrix.charpoly_natDegree_eq_dim] using hsplit.natDegree_eq_card_roots.symm
  have hroots : X.1.charpoly.roots = Multiset.replicate 3 μ :=
    Multiset.eq_replicate.mpr ⟨hcard, hroot⟩
  have hsum : X.1.trace = X.1.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly X.1
  have htr0 : X.1.trace = 0 := LinearMap.mem_ker.mp X.2
  rw [hroots, Multiset.sum_replicate, htr0] at hsum
  norm_num at hsum
  exact hsum

/-- Every Borel subalgebra of `𝔰𝔩₃(ℂ)` has a nonzero common eigenvector in `ℂ³` (Lie's theorem). -/
private lemma exists_common_eigenvector (B : LieSubalgebra ℂ G3) (hB : IsBorelSubalgebra B) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ ∀ A ∈ B, ∃ c : ℂ, A.1 *ᵥ v = c • v := by
  have : LieAlgebra.IsSolvable B := hB.1
  let _ : LieRingModule B (Fin 3 → ℂ) :=
    { bracket := fun A v => A.1.1 *ᵥ v
      add_lie := fun A C v => Matrix.add_mulVec A.1.1 C.1.1 v
      lie_add := fun A v w => Matrix.mulVec_add A.1.1 v w
      leibniz_lie := fun A C v => by
        change A.1.1 *ᵥ (C.1.1 *ᵥ v) =
          (A.1.1 * C.1.1 - C.1.1 * A.1.1) *ᵥ v + C.1.1 *ᵥ (A.1.1 *ᵥ v)
        rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel] }
  let _ : LieModule ℂ B (Fin 3 → ℂ) :=
    { smul_lie := fun c A v => Matrix.smul_mulVec c A.1.1 v
      lie_smul := fun c A v => Matrix.mulVec_smul A.1.1 c v }
  obtain ⟨χ, hne⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ B (Fin 3 → ℂ)
  obtain ⟨⟨v, hv⟩, hv0⟩ := @exists_ne _ hne 0
  refine ⟨v, fun h => hv0 (Subtype.ext h), fun A hA => ⟨χ ⟨A, hA⟩, ?_⟩⟩
  rw [LieModule.mem_weightSpace] at hv; exact hv ⟨A, hA⟩

/-- Every Borel `B` in the affine graph chart around `borelBs` admits a common eigenvector
`v` with `v 0 = (L H12) 0 1` and `v 1 = 1`. -/
private lemma borel_invariant_vec (L : borelBs.toSubmodule →ₗ[ℂ] compQs)
    (B : LieSubalgebra ℂ G3) (hB : IsBorelSubalgebra B)
    (hBsub : B.toSubmodule = graphSubmodule L) :
    let H12s : borelBs.toSubmodule := ⟨H12, ⟨rfl, rfl, rfl⟩⟩
    ∃ v : Fin 3 → ℂ, v 0 = (L H12s).1.1 0 1 ∧ v 1 = 1 ∧
      ∀ A ∈ B, ∃ c : ℂ, A.1 *ᵥ v = c • v := by
  intro H12s
  let N10s : borelBs.toSubmodule := ⟨Eij 1 0 (by decide), ⟨rfl, rfl, rfl⟩⟩
  let N02s : borelBs.toSubmodule := ⟨Eij 0 2 (by decide), ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨w, hw, heig⟩ := exists_common_eigenvector B hB
  have mem_graph : ∀ M : borelBs.toSubmodule, M.1 + (L M).1 ∈ B := fun M => by
    change M.1 + (L M).1 ∈ B.toSubmodule; rw [hBsub]; exact ⟨M, rfl⟩
  obtain ⟨c, hc⟩ := heig _ (mem_graph H12s)
  obtain ⟨hq00, hq11, _, hq02, hq10, hq12⟩ := (L H12s).2
  have hc0 : (L H12s).1.1 0 1 * w 1 = c * w 0 := by
    have h : (H12.1 0 0 + (L H12s).1.1 0 0) * w 0 + (H12.1 0 1 + (L H12s).1.1 0 1) * w 1 +
        (H12.1 0 2 + (L H12s).1.1 0 2) * w 2 = c * w 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hc 0
    rw [hq00, hq02] at h; simpa [H12, diagSl_apply] using h
  have hc1 : w 1 = c * w 1 := by
    have h : (H12.1 1 0 + (L H12s).1.1 1 0) * w 0 + (H12.1 1 1 + (L H12s).1.1 1 1) * w 1 +
        (H12.1 1 2 + (L H12s).1.1 1 2) * w 2 = c * w 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hc 1
    rw [hq10, hq11, hq12] at h; simpa [H12, diagSl_apply] using h
  by_cases hw1 : w 1 ≠ 0
  · have hc_eq : c = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (c - 1) * w 1 = 0 by linear_combination -hc1)).resolve_right hw1)
    rw [hc_eq, one_mul] at hc0
    refine ⟨(w 1)⁻¹ • w, ?_, by simp [inv_mul_cancel₀ hw1], fun A hA => ?_⟩
    · change (w 1)⁻¹ * w 0 = (L H12s).1.1 0 1
      rw [← hc0, mul_left_comm, inv_mul_cancel₀ hw1, mul_one]
    · obtain ⟨d, hd⟩ := heig A hA
      exact ⟨d, by rw [Matrix.mulVec_smul, hd, smul_comm]⟩
  · push Not at hw1
    by_cases hw0 : w 0 ≠ 0
    · obtain ⟨d, hd⟩ := heig _ (mem_graph N10s)
      obtain ⟨_, hn11, _, _, hn10, hn12⟩ := (L N10s).2
      have hd1 : ((Eij 1 0 (by decide)).1 1 0 + (L N10s).1.1 1 0) * w 0 +
          ((Eij 1 0 (by decide)).1 1 1 + (L N10s).1.1 1 1) * w 1 +
          ((Eij 1 0 (by decide)).1 1 2 + (L N10s).1.1 1 2) * w 2 = d * w 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hd 1
      rw [hn10, hn11, hn12, hw1] at hd1; simp [Eij_apply] at hd1
      exact (hw0 hd1).elim
    · push Not at hw0
      have hw2 : w 2 ≠ 0 := fun hw2 => hw (funext fun i => by fin_cases i <;> assumption)
      obtain ⟨d, hd⟩ := heig _ (mem_graph N02s)
      obtain ⟨hm00, _, _, hm02, _, _⟩ := (L N02s).2
      have hd0 : ((Eij 0 2 (by decide)).1 0 0 + (L N02s).1.1 0 0) * w 0 +
          ((Eij 0 2 (by decide)).1 0 1 + (L N02s).1.1 0 1) * w 1 +
          ((Eij 0 2 (by decide)).1 0 2 + (L N02s).1.1 0 2) * w 2 = d * w 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using congrFun hd 0
      rw [hm00, hm02, hw0, hw1] at hd0; simp [Eij_apply] at hd0
      exact (hw2 hd0).elim

/-- Identity principle for a vanishing product of two holomorphic functions on a ball in `ℂⁿ`. -/
private lemma holomorphic_mul_eq_zero_ball {n : ℕ} {v₀ : Fin n → ℂ} {δ : ℝ}
    {F G : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball v₀ δ))
    (hG : DifferentiableOn ℂ G (Metric.ball v₀ δ))
    (hFG : ∀ y ∈ Metric.ball v₀ δ, F y * G y = 0)
    {y₁ y₂ : Fin n → ℂ} (hy₁ : y₁ ∈ Metric.ball v₀ δ) (hy₂ : y₂ ∈ Metric.ball v₀ δ)
    (hFy₁ : F y₁ ≠ 0) : G y₂ = 0 := by
  let γ : ℂ → (Fin n → ℂ) := fun t => y₁ + t • (y₂ - y₁)
  have hγ : Differentiable ℂ γ :=
    (differentiable_const y₁).add (differentiable_id.smul_const (y₂ - y₁))
  let D : Set ℂ := γ ⁻¹' Metric.ball v₀ δ
  have hD_open : IsOpen D := Metric.isOpen_ball.preimage hγ.continuous
  have hD_conv : Convex ℝ D := by
    intro a ha b hb r s hr hs hrs
    change γ (r • a + s • b) ∈ Metric.ball v₀ δ
    have heq : γ (r • a + s • b) = r • γ a + s • γ b := by
      funext i
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      have hrs' : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
      linear_combination -y₁ i * hrs'
    rw [heq]
    exact convex_ball v₀ δ ha hb hr hs hrs
  have h0D : (0 : ℂ) ∈ D := by simpa [D, γ] using hy₁
  have h1D : (1 : ℂ) ∈ D := by simpa [D, γ] using hy₂
  have hf_diff : DifferentiableOn ℂ (F ∘ γ) D := hF.comp hγ.differentiableOn (fun _ h => h)
  have hg_diff : DifferentiableOn ℂ (G ∘ γ) D := hG.comp hγ.differentiableOn (fun _ h => h)
  have hg_an : AnalyticOnNhd ℂ (G ∘ γ) D :=
    (Complex.analyticOnNhd_iff_differentiableOn hD_open).mpr hg_diff
  have hf_ne : ∀ᶠ t in 𝓝 (0 : ℂ), (F ∘ γ) t ≠ 0 :=
    (hf_diff.continuousOn.continuousAt (hD_open.mem_nhds h0D)).eventually_ne
      (by simpa [γ] using hFy₁)
  have hg_ev : ∀ᶠ t in 𝓝 (0 : ℂ), (G ∘ γ) t = 0 := by
    filter_upwards [hf_ne, hD_open.mem_nhds h0D] with t hft htD
    exact (mul_eq_zero.mp (hFG (γ t) htD)).resolve_left hft
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (G ∘ γ) t = 0 :=
    (hg_ev.filter_mono nhdsWithin_le_nhds).frequently
  have hzero :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_conv.isPreconnected h0D hfreq
  simpa [γ] using hzero h1D

private lemma ad_nilpotent_of_cube_zero {x : G3} (hx3 : x.1 * x.1 * x.1 = 0) :
    x ∈ nilpotentCone G3 := by
  have expand : ∀ (A : Matrix (Fin 3) (Fin 3) ℂ),
      let ad1 := fun M => x.1 * M - M * x.1
      ad1 (ad1 (ad1 (ad1 (ad1 A)))) = 0 := by
    intro A ad1
    have h3R : ∀ M, M * x.1 * x.1 * x.1 = 0 := fun M => by
      calc M * x.1 * x.1 * x.1 = M * (x.1 * x.1 * x.1) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hx3, Matrix.mul_zero]
    dsimp only [ad1]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    simp only [← Matrix.mul_assoc, hx3, Matrix.zero_mul, Matrix.mul_zero, h3R]
    abel
  refine ⟨5, ?_⟩
  ext A : 1; apply Subtype.ext
  exact expand A.1

private lemma quad_lin_cont {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (f : M →ₗ[ℂ] (Fin n → ℂ)) (a b c : M) {g : ℂ → M}
    (hg : ∀ t : ℂ, g t = a + (t • b + (t ^ 2) • c)) :
    Continuous (fun t : ℂ => f (g t)) := by
  have heq : (fun t : ℂ => f (g t)) = fun t : ℂ => f a + (t • f b + (t ^ 2) • f c) :=
    funext fun t => by rw [hg t, map_add, map_add, map_smul, map_smul]
  rw [heq]
  exact continuous_const.add ((continuous_id.smul continuous_const).add
    ((continuous_pow 2).smul continuous_const))

theorem disproof_main :
    ¬ (∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Module.Finite ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤]
        (𝔥 𝔟₀ 𝔟_α : LieSubalgebra ℂ 𝔤) [𝔥.IsCartanSubalgebra] (α : 𝔥 → ℂ),
        IsBorelSubalgebra 𝔟₀ → 𝔥 ≤ 𝔟₀ →
        IsSimpleRoot 𝔥 𝔟₀ α → IsSimpleReflectionBorel 𝔥 𝔟₀ α 𝔟_α →
        ∀ (e h f : 𝔤), e ∈ nilpotentCone 𝔤 → IsSl2Triple h e f →
        IsSmoothVarietyZ 𝔟₀ 𝔟_α h f) := by
  intro hmain
  have : LieAlgebra.IsSimple ℂ G3 := isSimple_G3
  let e0 : G3 := Eij 0 2 (by decide)
  let f0 : G3 := Eij 2 0 (by decide)
  let h0 : G3 := H02
  have he0_nil : e0 ∈ nilpotentCone G3 := ad_nilpotent_of_cube_zero (by
    have : e0.1 * e0.1 = 0 := Matrix.ext fun i j => by rw [mul_entry]; simp [e0, Eij_apply]
    rw [this, Matrix.zero_mul])
  have hsl2 : IsSl2Triple h0 e0 f0 :=
    { h_ne_zero := fun hh => by
        have := congrArg (fun X : G3 => X.1 0 0) hh; simp [h0, H02, diagSl_apply] at this
      lie_e_f := sl_ext fun i j => by
        rw [lie_Eij_Eji]; fin_cases i <;> fin_cases j <;>
          simp [h0, H02, diagSl_apply]
      lie_h_e_nsmul := sl_ext fun i j => by
        rw [two_smul]
        change (⁅H02, e0⁆ : G3).1 i j = e0.1 i j + e0.1 i j
        simp only [H02, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [e0, Eij_apply]; try norm_num)
      lie_h_f_nsmul := sl_ext fun i j => by
        rw [two_smul]
        change (⁅H02, f0⁆ : G3).1 i j = -(f0.1 i j + f0.1 i j)
        simp only [H02, lie_diagSl]
        fin_cases i <;> fin_cases j <;> (simp [f0, Eij_apply]; try norm_num) }
  have hsmooth := hmain G3 cartanH borelB0 borelBs (rootWt 0 1)
    isBorel_B0 cartan_le_B0 isSimpleRoot_01 isSimpleRefl_Bs
    e0 h0 f0 he0_nil hsl2 borelBs borelBs compQs compQs
    isBorel_Bs isBorel_Bs isCompl_Bs_Qs isCompl_Bs_Qs
  let E := G3 × (borelBs.toSubmodule →ₗ[ℂ] compQs) × (borelBs.toSubmodule →ₗ[ℂ] compQs)
  let S : Set E :=
    {p : E | ∃ b₁ b₂ : LieSubalgebra ℂ G3,
      b₁.toSubmodule = graphSubmodule p.2.1 ∧
      b₂.toSubmodule = graphSubmodule p.2.2 ∧
      (p.1, b₁, b₂) ∈ slodowyIncidenceZ borelB0 borelBs h0 f0}
  let c₁ : ℂ → E := fun τ => (e0, 0, Ltau τ)
  have hc₁_mem : ∀ τ : ℂ, c₁ τ ∈ S := fun τ => by
    refine ⟨borelBs, borelBtau τ, graph_zero.symm, borelBtau_toSubmodule τ,
      he0_nil, pair_mem_orbitClosureY τ, ⟨rfl, rfl, rfl⟩, ?_, hsl2.lie_e_f⟩
    change e0 ∈ (borelBtau τ).toSubmodule
    rw [borelBtau_toSubmodule τ]
    refine ⟨⟨e0, ⟨rfl, rfl, rfl⟩⟩, sl_ext fun i j => ?_⟩
    simp [Ltau, L1Aux, L2Aux, e0, Eij_apply]
  let c₂ : ℂ → E := fun υ => (e0 + υ • Eij 1 0 (by decide), 0, 0)
  have hY0 : (borelBs, borelBs) ∈ orbitClosureY borelB0 borelBs := by
    have h := pair_mem_orbitClosureY 0
    have heq : borelBtau 0 = borelBs := by
      ext A; change A ∈ (borelBtau 0).toSubmodule ↔ A ∈ borelBs.toSubmodule
      rw [borelBtau_toSubmodule, Ltau_zero, graph_zero]
    rwa [heq] at h
  have hc₂_mem : ∀ υ : ℂ, c₂ υ ∈ S := fun υ => by
    let x : G3 := e0 + υ • Eij 1 0 (by decide)
    have hx3 : x.1 * x.1 * x.1 = 0 := Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [x, e0, mul_entry, Eij_apply]
    have hx_B : x ∈ borelBs := ⟨by simp [x, e0, Eij_apply], by simp [x, e0, Eij_apply],
      by simp [x, e0, Eij_apply]⟩
    have hx_sl : ⁅x, f0⁆ = h0 := sl_ext fun i j => by
      rw [lie_entry]; fin_cases i <;> fin_cases j <;>
        simp [x, e0, f0, h0, H02, diagSl_apply, Eij_apply]
    exact ⟨borelBs, borelBs, graph_zero.symm, graph_zero.symm,
      ad_nilpotent_of_cube_zero hx3, hY0, hx_B, hx_B, hx_sl⟩
  let p₀ : E := (e0, 0, 0)
  have hp₀ : p₀ ∈ S := by simpa [p₀, c₁, Ltau_zero] using hc₁_mem 0
  let H12s : borelBs.toSubmodule := ⟨H12, ⟨rfl, rfl, rfl⟩⟩
  let f_lin : E →ₗ[ℂ] ℂ :=
    { toFun := fun p => (p.2.1 H12s).1.1 0 1 - (p.2.2 H12s).1.1 0 1
      map_add' := fun p q => by
        change ((p.2.1 H12s).1.1 0 1 + (q.2.1 H12s).1.1 0 1) -
          ((p.2.2 H12s).1.1 0 1 + (q.2.2 H12s).1.1 0 1) = _; ring
      map_smul' := fun c p => by
        change c * (p.2.1 H12s).1.1 0 1 - c * (p.2.2 H12s).1.1 0 1 =
          c * ((p.2.1 H12s).1.1 0 1 - (p.2.2 H12s).1.1 0 1); ring }
  let g_lin : E →ₗ[ℂ] ℂ :=
    { toFun := fun p => p.1.1 1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfg_zero : ∀ p ∈ S, f_lin p * g_lin p = 0 := by
    rintro ⟨X, L₁, L₂⟩ ⟨b₁, b₂, hb₁, hb₂, hXnil, hY, hXb₁, hXb₂, hXf⟩
    obtain ⟨v₁, hv₁0, hv₁1, heig₁⟩ := borel_invariant_vec L₁ b₁ hY.1 hb₁
    obtain ⟨v₂, hv₂0, hv₂1, heig₂⟩ := borel_invariant_vec L₂ b₂ hY.2.1 hb₂
    have hv₁_ne : v₁ ≠ 0 := fun h => one_ne_zero (hv₁1.symm.trans (congrFun h 1))
    have hv₂_ne : v₂ ≠ 0 := fun h => one_ne_zero (hv₂1.symm.trans (congrFun h 1))
    obtain ⟨μ₁, hμ₁⟩ := heig₁ X hXb₁
    obtain ⟨μ₂, hμ₂⟩ := heig₂ X hXb₂
    rw [eigenvalue_eq_zero_of_nilpotentCone hXnil hv₁_ne hμ₁, zero_smul] at hμ₁
    rw [eigenvalue_eq_zero_of_nilpotentCone hXnil hv₂_ne hμ₂, zero_smul] at hμ₂
    have hX12 : X.1 1 2 = 0 := by
      have := congrArg (fun A : G3 => A.1 1 0) hXf
      rw [lie_entry] at this
      simpa [f0, h0, H02, diagSl_apply, Eij_apply] using this
    have hk₁ := congrFun hμ₁ 1
    have hk₂ := congrFun hμ₂ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv₁0, hv₁1, hX12,
      mul_one, zero_mul, add_zero, Pi.zero_apply] at hk₁
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv₂0, hv₂1, hX12,
      mul_one, zero_mul, add_zero, Pi.zero_apply] at hk₂
    change ((L₁ H12s).1.1 0 1 - (L₂ H12s).1.1 0 1) * X.1 1 0 = 0
    linear_combination hk₁ - hk₂
  obtain ⟨n, d, e, U, V, φ, ψ, _, hU, hV, hep₀, hφ, hψ, hφUV, hψVU, hψφ, hφψ, hslice⟩ :=
    hsmooth p₀ hp₀
  let v₀ : Fin n → ℂ := φ (e p₀)
  have hv₀_zero : ∀ i : Fin n, d ≤ i.val → v₀ i = 0 :=
    (hslice (e p₀) hep₀).mp (by rw [LinearEquiv.symm_apply_apply]; exact hp₀)
  obtain ⟨δ, hδ, hballV⟩ := Metric.isOpen_iff.mp hV v₀ (hφUV hep₀)
  let proj : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toFun := fun y i => if i.val < d then y i else 0
      map_add' := fun y z => funext fun i => by by_cases h : i.val < d <;> simp [h]
      map_smul' := fun c y => funext fun i => by by_cases h : i.val < d <;> simp [h]
      cont := continuous_pi fun i => by
        by_cases h : i.val < d
        · simpa [h] using continuous_apply i
        · simpa [h] using continuous_const }
  have hproj_v₀ : proj v₀ = v₀ := funext fun i => by
    by_cases h : i.val < d
    · simp [proj, h]
    · simp [proj, h, hv₀_zero i (Nat.le_of_not_lt h)]
  have hproj_ball : Set.MapsTo proj (Metric.ball v₀ δ) (Metric.ball v₀ δ) := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [← hproj_v₀, ← map_sub]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) hy
    by_cases h : i.val < d
    · simpa [proj, h] using norm_le_pi_norm (y - v₀) i
    · simp [proj, h]
  have hproj_S : ∀ y ∈ Metric.ball v₀ δ, e.symm (ψ (proj y)) ∈ S := fun y hy => by
    have hpV : proj y ∈ V := hballV (hproj_ball hy)
    refine (hslice (ψ (proj y)) (hψVU hpV)).mpr fun i hi => ?_
    rw [hφψ (proj y) hpV]; simp [proj, Nat.not_lt.mpr hi]
  let fC : (Fin n → ℂ) →L[ℂ] ℂ := (f_lin.comp e.symm.toLinearMap).toContinuousLinearMap
  let gC : (Fin n → ℂ) →L[ℂ] ℂ := (g_lin.comp e.symm.toLinearMap).toContinuousLinearMap
  let F : (Fin n → ℂ) → ℂ := fun y => fC (ψ (proj y))
  let G : (Fin n → ℂ) → ℂ := fun y => gC (ψ (proj y))
  have hψp : DifferentiableOn ℂ (fun y => ψ (proj y)) (Metric.ball v₀ δ) :=
    hψ.comp proj.differentiable.differentiableOn (fun y hy => hballV (hproj_ball hy))
  have hF_diff : DifferentiableOn ℂ F (Metric.ball v₀ δ) :=
    fC.differentiable.comp_differentiableOn hψp
  have hG_diff : DifferentiableOn ℂ G (Metric.ball v₀ δ) :=
    gC.differentiable.comp_differentiableOn hψp
  have hFG : ∀ y ∈ Metric.ball v₀ δ, F y * G y = 0 := fun y hy => hfg_zero _ (hproj_S y hy)
  have hφ_cont : ContinuousAt φ (e p₀) := hφ.continuousOn.continuousAt (hU.mem_nhds hep₀)
  let v1a : Fin n → ℂ := e (0, 0, L1Aux)
  let v1b : Fin n → ℂ := e (0, 0, L2Aux)
  let v2a : Fin n → ℂ := e (Eij 1 0 (by decide), 0, 0)
  have hc₁_cont : Continuous (fun τ : ℂ => e (c₁ τ)) :=
    quad_lin_cont e.toLinearMap p₀ (0, 0, L1Aux) (0, 0, L2Aux) fun τ =>
      Prod.ext (by change e0 = e0 + (τ • (0 : G3) + (τ ^ 2) • 0); simp)
        (Prod.ext (by change (0 : borelBs.toSubmodule →ₗ[ℂ] compQs) = 0 + (τ • 0 + (τ ^ 2) • 0); simp)
          (zero_add (Ltau τ)).symm)
  have hc₂_cont : Continuous (fun υ : ℂ => e (c₂ υ)) :=
    quad_lin_cont e.toLinearMap p₀ (Eij 1 0 (by decide), 0, 0) 0 fun υ =>
      Prod.ext (by change e0 + υ • Eij 1 0 (by decide) = e0 + (υ • Eij 1 0 (by decide) + (υ ^ 2) • 0); simp)
        (Prod.ext (by change (0 : borelBs.toSubmodule →ₗ[ℂ] compQs) = 0 + (υ • 0 + (υ ^ 2) • 0); simp)
          (by change (0 : borelBs.toSubmodule →ₗ[ℂ] compQs) = 0 + (υ • 0 + (υ ^ 2) • 0); simp))
  have hev₁ : ∀ᶠ τ : ℂ in 𝓝 0, e (c₁ τ) ∈ U ∧ φ (e (c₁ τ)) ∈ Metric.ball v₀ δ := by
    have ht : Tendsto (fun τ : ℂ => e (c₁ τ)) (𝓝 0) (𝓝 (e p₀)) := by
      simpa [c₁, p₀, Ltau_zero] using (hc₁_cont.continuousAt (x := 0)).tendsto
    exact (ht.eventually (hU.mem_nhds hep₀)).and
      ((hφ_cont.tendsto.comp ht).eventually (Metric.ball_mem_nhds v₀ hδ))
  have hev₂ : ∀ᶠ υ : ℂ in 𝓝 0, e (c₂ υ) ∈ U ∧ φ (e (c₂ υ)) ∈ Metric.ball v₀ δ := by
    have ht : Tendsto (fun υ : ℂ => e (c₂ υ)) (𝓝 0) (𝓝 (e p₀)) := by
      simpa [c₂, p₀] using (hc₂_cont.continuousAt (x := 0)).tendsto
    exact (ht.eventually (hU.mem_nhds hep₀)).and
      ((hφ_cont.tendsto.comp ht).eventually (Metric.ball_mem_nhds v₀ hδ))
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.eventually_nhds_iff.mp hev₁
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hev₂
  let τ₀ : ℂ := ((r₁ / 2 : ℝ) : ℂ)
  have hτ₀_ne : τ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr₁).ne'
  obtain ⟨hτU, hy₁B⟩ := hsub₁ (y := τ₀) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr₁).le]; linarith)
  let υ₀ : ℂ := ((r₂ / 2 : ℝ) : ℂ)
  have hυ₀_ne : υ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr₂).ne'
  obtain ⟨hυU, hy₂B⟩ := hsub₂ (y := υ₀) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr₂).le]; linarith)
  have hproj_eq : ∀ q ∈ S, e q ∈ U → proj (φ (e q)) = φ (e q) := fun q hq hqU => by
    have hz := (hslice (e q) hqU).mp (by rw [LinearEquiv.symm_apply_apply]; exact hq)
    exact funext fun i => by
      by_cases h : i.val < d
      · simp [proj, h]
      · simp [proj, h, hz i (Nat.le_of_not_lt h)]
  have hFy₁ : F (φ (e (c₁ τ₀))) ≠ 0 := by
    change fC (ψ (proj (φ (e (c₁ τ₀))))) ≠ 0
    rw [hproj_eq _ (hc₁_mem τ₀) hτU, hψφ _ hτU]
    have hfe : fC (e (c₁ τ₀)) = f_lin (c₁ τ₀) := by simp [fC]
    rw [hfe]
    simp [f_lin, c₁, Ltau, L1Aux, L2Aux, H12s, H12, diagSl_apply, Eij_apply, hτ₀_ne]
  have hGy₂_zero : G (φ (e (c₂ υ₀))) = 0 :=
    holomorphic_mul_eq_zero_ball hF_diff hG_diff hFG hy₁B hy₂B hFy₁
  have hGy₂_ne : G (φ (e (c₂ υ₀))) ≠ 0 := by
    change gC (ψ (proj (φ (e (c₂ υ₀))))) ≠ 0
    rw [hproj_eq _ (hc₂_mem υ₀) hυU, hψφ _ hυU]
    have hge : gC (e (c₂ υ₀)) = g_lin (c₂ υ₀) := by simp [gC]
    rw [hge]
    change (e0 + υ₀ • Eij 1 0 (by decide)).1 1 0 ≠ 0
    simp [e0, Eij_apply, hυ₀_ne]
  exact hGy₂_ne hGy₂_zero

end MO472291Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472291.main) :=
  MO472291Disproof.disproof_main
