import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step mo-496227.R1.H3.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1
-- Credit: @benfavre

open Complex UpperHalfPlane ModularForm ModularGroup MatrixGroups Filter Topology
open scoped ModularForm Real

namespace OMA.HeckeLevelOne

-- Part 1: Common eigenvector of a commuting family on a finite-dimensional C-space

private lemma exists_common_eigenvector {ι : Type*} :
    ∀ (n : ℕ), 0 < n →
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (T : ι → Module.End ℂ V),
        (∀ i j, T i * T j = T j * T i) →
        ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ _ hdim T hcomm
    by_cases hscal : ∀ i, ∃ c : ℂ, T i = c • LinearMap.id
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim.symm ▸ hn)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun i => ?_⟩
      obtain ⟨c, hc⟩ := hscal i
      exact ⟨c, by simp [hc]⟩
    · push Not at hscal
      obtain ⟨i₀, hi₀⟩ := hscal
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim.symm ▸ hn)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T i₀)
      let W : Submodule ℂ V := (T i₀).eigenspace μ
      have hW_ne_bot : W ≠ ⊥ := hμ
      have hW_ne_top : W ≠ ⊤ := by
        intro htop
        apply hi₀ μ
        ext v
        have hv : v ∈ W := htop ▸ Submodule.mem_top
        exact (Module.End.mem_eigenspace_iff.mp hv)
      have hW_pos : 0 < Module.finrank ℂ W := by
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
        exact Module.finrank_pos
      have hW_lt : Module.finrank ℂ W < n := by
        rw [← hdim]
        exact Submodule.finrank_lt hW_ne_top
      have hinv : ∀ i, ∀ w ∈ W, T i w ∈ W := by
        intro i w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        have hc := LinearMap.congr_fun (hcomm i₀ i) w
        simp only [Module.End.mul_apply] at hc
        rw [hc, hw, map_smul]
      let T' : ι → Module.End ℂ W := fun i => (T i).restrict (hinv i)
      have hcomm' : ∀ i j, T' i * T' j = T' j * T' i := by
        intro i j
        ext ⟨w, hw⟩
        have hc := LinearMap.congr_fun (hcomm i j) w
        simpa [T', Module.End.mul_apply] using hc
      obtain ⟨⟨v, hvW⟩, hvne, heig⟩ := ih (Module.finrank ℂ W) hW_lt hW_pos W rfl T' hcomm'
      refine ⟨v, fun h0 => hvne (Subtype.ext h0), fun i => ?_⟩
      obtain ⟨c, hc⟩ := heig i
      exact ⟨c, congrArg Subtype.val hc⟩

-- Part 2: Prime Hecke matrices and their SL(2, Z) transformation laws

private noncomputable def matGL (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simpa [Matrix.det_fin_two] using hdet)

private noncomputable def matInf (p : ℕ) (hp : p.Prime) : GL (Fin 2) ℝ :=
  matGL (p : ℝ) 0 0 1 (by simpa using hp.ne_zero)

private noncomputable def matB (p : ℕ) (hp : p.Prime) (b : ℕ) : GL (Fin 2) ℝ :=
  matGL 1 (b : ℝ) 0 (p : ℝ) (by simpa using hp.ne_zero)

private def slMat (a b c d : ℤ) (hdet : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hdet⟩

private lemma sl_map_val (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ⟨A, hA⟩ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (A i j : ℝ) :=
  rfl

private lemma gl_ext_entries {g h : GL (Fin 2) ℝ}
    (h00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (h01 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
    (h10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
    (h11 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :
    g = h := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma matInf_mul_T (p : ℕ) (hp : p.Prime) :
    matInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (slMat 1 p 0 1 (by ring) : GL (Fin 2) ℝ) * matInf p hp := by
  apply gl_ext_entries <;>
    simp [matInf, matGL, slMat, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val]

private lemma matB_mul_T_lt (p : ℕ) (hp : p.Prime) (b : ℕ) :
    matB p hp b * (ModularGroup.T : GL (Fin 2) ℝ) = matB p hp (b + 1) := by
  apply gl_ext_entries <;>
    simp [matB, matGL, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val] <;> ring

private lemma matB_mul_T_last (p : ℕ) (hp : p.Prime) :
    matB p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
      (ModularGroup.T : GL (Fin 2) ℝ) * matB p hp 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast Nat.sub_add_cancel hp1
  apply gl_ext_entries <;>
    simp [matB, matGL, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val] <;> linarith

private lemma matInf_mul_S (p : ℕ) (hp : p.Prime) :
    matInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matB p hp 0 := by
  apply gl_ext_entries <;>
    simp [matInf, matB, matGL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val]

private lemma matB0_mul_S (p : ℕ) (hp : p.Prime) :
    matB p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * matInf p hp := by
  apply gl_ext_entries <;>
    simp [matInf, matB, matGL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val]

private lemma matB_mul_S_pos (p : ℕ) (hp : p.Prime) {b b' : ℕ} (_hb : 0 < b) (_hbp : b < p)
    (_hb' : 0 < b') (_hb'p : b' < p) (hcong : p ∣ b * b' + 1) :
    ∃ γ : SL(2, ℤ), matB p hp b * (ModularGroup.S : GL (Fin 2) ℝ) =
      (γ : GL (Fin 2) ℝ) * matB p hp b' := by
  obtain ⟨c, hc⟩ := hcong
  have hdet : (b : ℤ) * (-(b' : ℤ)) - (-(c : ℤ)) * (p : ℤ) = 1 := by
    have hcZ : (b : ℤ) * (b' : ℤ) + 1 = (p : ℤ) * (c : ℤ) := by exact_mod_cast hc
    linarith
  refine ⟨slMat (b : ℤ) (-(c : ℤ)) (p : ℤ) (-(b' : ℤ)) hdet, ?_⟩
  have hcR : (b : ℝ) * (b' : ℝ) + 1 = (p : ℝ) * (c : ℝ) := by exact_mod_cast hc
  apply gl_ext_entries <;>
    simp [matB, matGL, slMat, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two, sl_map_val] <;>
    linarith

-- Explicit formula for slash by matInf and matB

private lemma matInf_det_pos (p : ℕ) (hp : p.Prime) :
    0 < (matInf p hp).det.val := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  simp [matInf, matGL, Matrix.det_fin_two, hp0]

private lemma matB_det_pos (p : ℕ) (hp : p.Prime) (b : ℕ) :
    0 < (matB p hp b).det.val := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  simp [matB, matGL, Matrix.det_fin_two, hp0]

private lemma sigma_of_det_pos {g : GL (Fin 2) ℝ} (h : 0 < g.det.val) (z : ℂ) :
    UpperHalfPlane.σ g z = z := by
  rw [UpperHalfPlane.σ, if_pos h]
  rfl

private lemma matInf_smul_coe (p : ℕ) (hp : p.Prime) (τ : ℍ) :
    ((matInf p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
    sigma_of_det_pos (matInf_det_pos p hp)]
  simp [matInf, matGL]

private lemma matB_smul_coe (p : ℕ) (hp : p.Prime) (b : ℕ) (τ : ℍ) :
    ((matB p hp b • τ : ℍ) : ℂ) = ((τ : ℂ) + (b : ℂ)) / (p : ℂ) := by
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
    sigma_of_det_pos (matB_det_pos p hp b)]
  simp [matB, matGL]

private lemma slash_matInf_apply (k : ℕ) (p : ℕ) (hp : p.Prime) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(k : ℤ)] matInf p hp) τ = (p : ℂ) ^ ((k : ℤ) - 1) * f (matInf p hp • τ) := by
  have hdet := matInf_det_pos p hp
  rw [ModularForm.slash_def]
  dsimp only
  rw [sigma_of_det_pos hdet]
  have habs : |(matInf p hp).det.val| = (p : ℝ) := by
    rw [abs_of_pos hdet]
    simp [matInf, matGL, Matrix.det_fin_two]
  have hden : UpperHalfPlane.denom (matInf p hp) τ = 1 := by
    simp [UpperHalfPlane.denom, matInf, matGL]
  rw [habs, hden]
  simp [mul_comm]

private lemma slash_matB_apply (k : ℕ) (p : ℕ) (hp : p.Prime) (b : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(k : ℤ)] matB p hp b) τ = (p : ℂ)⁻¹ * f (matB p hp b • τ) := by
  have hdet := matB_det_pos p hp b
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [ModularForm.slash_def]
  dsimp only
  rw [sigma_of_det_pos hdet]
  have habs : |(matB p hp b).det.val| = (p : ℝ) := by
    rw [abs_of_pos hdet]
    simp [matB, matGL, Matrix.det_fin_two]
  have hden : UpperHalfPlane.denom (matB p hp b) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, matB, matGL]
  rw [habs, hden]
  rw [Complex.ofReal_natCast, mul_assoc, ← zpow_add₀ hp0]
  have hexp : ((k : ℤ) - 1) + -(k : ℤ) = -1 := by ring
  rw [hexp, zpow_neg_one, mul_comm]

-- Part 3: The prime Hecke operator T_p on CuspForm 𝒮ℒ k

private noncomputable def heckeFun {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ :=
  ((f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp) +
    ∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b)

private lemma heckeFun_slash_T {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) :
    heckeFun p hp f ∣[(k : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) = heckeFun p hp f := by
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  have hinf : ((f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp) ∣[(k : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) =
      (f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp := by
    rw [← SlashAction.slash_mul, matInf_mul_T p hp, SlashAction.slash_mul]
    have hinv : (f : ℍ → ℂ) ∣[(k : ℤ)] (slMat 1 p 0 1 (by ring) : GL (Fin 2) ℝ) = f :=
      SlashInvariantFormClass.slash_action_eq f _ ⟨slMat 1 p 0 1 (by ring), rfl⟩
    rw [hinv]
  have hsum : ∑ b ∈ Finset.range p,
        ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) ∣[(k : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) =
      ∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) := by
    have hperm : ∀ b ∈ Finset.range p,
        ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) ∣[(k : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) =
          ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp ((b + 1) % p)) := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [← SlashAction.slash_mul]
      by_cases hlt : b + 1 < p
      · rw [Nat.mod_eq_of_lt hlt, matB_mul_T_lt p hp b]
      · have hbe : b = p - 1 := by omega
        have hmod : (b + 1) % p = 0 := by
          rw [show b + 1 = p by omega, Nat.mod_self]
        rw [hmod, hbe, matB_mul_T_last p hp, SlashAction.slash_mul]
        have hinv : (f : ℍ → ℂ) ∣[(k : ℤ)] (ModularGroup.T : GL (Fin 2) ℝ) = f :=
          SlashInvariantFormClass.slash_action_eq f _ ⟨ModularGroup.T, rfl⟩
        rw [hinv]
    rw [Finset.sum_congr rfl hperm]
    refine Finset.sum_bij (fun b _ => (b + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
    · intro a ha b hb heq
      rw [Finset.mem_range] at ha hb
      by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq; omega
      · rw [Nat.mod_eq_of_lt ha', show b + 1 = p by omega, Nat.mod_self] at heq; omega
      · rw [show a + 1 = p by omega, Nat.mod_self, Nat.mod_eq_of_lt hb'] at heq; omega
      · omega
    · intro y hy
      rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨p - 1, Finset.mem_range.mpr (by have := hp.pos; omega), ?_⟩
        rw [show p - 1 + 1 = p by have := hp.pos; omega, Nat.mod_self]
      · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hy]
  rw [hinf, hsum]

private lemma heckeFun_slash_S {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) :
    heckeFun p hp f ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) = heckeFun p hp f := by
  have : Fact p.Prime := ⟨hp⟩
  unfold heckeFun
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext b
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert h0not]
  have hSinv : (f : ℍ → ℂ) ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) = f :=
    SlashInvariantFormClass.slash_action_eq f _ ⟨ModularGroup.S, rfl⟩
  have hinf : ((f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp) ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) =
      (f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp 0 := by
    rw [← SlashAction.slash_mul, matInf_mul_S p hp, SlashAction.slash_mul, hSinv]
  have hb0 : ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp 0) ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) =
      (f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp := by
    rw [← SlashAction.slash_mul, matB0_mul_S p hp, SlashAction.slash_mul, hSinv]
  let invMap : ℕ → ℕ := fun b => (-(b : ZMod p)⁻¹).val
  have hinv_mem : ∀ b ∈ Finset.Ico 1 p, invMap b ∈ Finset.Ico 1 p := by
    intro b hb
    rw [Finset.mem_Ico] at hb ⊢
    have hb0' : (b : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd hb.1 hdvd
      omega
    have hneg0 : -(b : ZMod p)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hb0')
    refine ⟨Nat.pos_of_ne_zero fun hv0 => hneg0 ((ZMod.val_eq_zero _).mp hv0), ZMod.val_lt _⟩
  have hinv_inv : ∀ b ∈ Finset.Ico 1 p, invMap (invMap b) = b := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    dsimp only [invMap]
    rw [ZMod.natCast_zmod_val, inv_neg, neg_neg, inv_inv, ZMod.val_natCast_of_lt hb.2]
  have hinv_dvd : ∀ b ∈ Finset.Ico 1 p, p ∣ b * invMap b + 1 := by
    intro b hb
    rw [Finset.mem_Ico] at hb
    have hb0' : (b : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd hb.1 hdvd
      omega
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp only [invMap]
    rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hb0', neg_add_cancel]
  have hmid : ∑ b ∈ Finset.Ico 1 p,
        ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) =
      ∑ b ∈ Finset.Ico 1 p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) := by
    have hstep : ∀ b ∈ Finset.Ico 1 p,
        ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) ∣[(k : ℤ)] (ModularGroup.S : GL (Fin 2) ℝ) =
          ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp (invMap b)) := by
      intro b hb
      have hb' := hinv_mem b hb
      rw [Finset.mem_Ico] at hb hb'
      obtain ⟨γ, hγ⟩ := matB_mul_S_pos p hp hb.1 hb.2 hb'.1 hb'.2 (hinv_dvd b (Finset.mem_Ico.mpr hb))
      rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul]
      have hγinv : (f : ℍ → ℂ) ∣[(k : ℤ)] (γ : GL (Fin 2) ℝ) = f :=
        SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩
      rw [hγinv]
    rw [Finset.sum_congr rfl hstep]
    refine Finset.sum_bij (fun b _ => invMap b) hinv_mem ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb heq
      have h1 := congrArg invMap heq
      rw [hinv_inv a ha, hinv_inv b hb] at h1
      exact h1
    · intro y hy
      exact ⟨invMap y, hinv_mem y hy, hinv_inv y hy⟩
  rw [hinf, hb0, hmid]
  abel

private lemma isZeroAtImInfty_slash_matInf {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) :
    UpperHalfPlane.IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp) := by
  have hf := CuspFormClass.zero_at_infty f
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have him : Tendsto (fun τ : ℍ => matInf p hp • τ) UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have heq : (UpperHalfPlane.im ∘ fun τ : ℍ => matInf p hp • τ) = fun τ : ℍ => (p : ℝ) * τ.im := by
      ext τ
      have hcoe := matInf_smul_coe p hp τ
      have him' := congrArg Complex.im hcoe
      simpa only [Function.comp_apply, UpperHalfPlane.coe_im, Complex.mul_im,
        Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] using him'
    rw [heq]
    exact (Filter.tendsto_id.const_mul_atTop hp0).comp Filter.tendsto_comap
  have hcomp : Tendsto (fun τ : ℍ => f (matInf p hp • τ)) UpperHalfPlane.atImInfty (𝓝 0) :=
    hf.comp him
  have hfun : ((f : ℍ → ℂ) ∣[(k : ℤ)] matInf p hp) =
      fun τ => (p : ℂ) ^ ((k : ℤ) - 1) * f (matInf p hp • τ) :=
    funext (slash_matInf_apply k p hp f)
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, hfun]
  simpa using hcomp.const_mul ((p : ℂ) ^ ((k : ℤ) - 1))

private lemma isZeroAtImInfty_slash_matB {k : ℕ} (p : ℕ) (hp : p.Prime) (b : ℕ)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) :
    UpperHalfPlane.IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) := by
  have hf := CuspFormClass.zero_at_infty f
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  have him : Tendsto (fun τ : ℍ => matB p hp b • τ) UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have heq : (UpperHalfPlane.im ∘ fun τ : ℍ => matB p hp b • τ) = fun τ : ℍ => (p : ℝ)⁻¹ * τ.im := by
      ext τ
      have hcoe := matB_smul_coe p hp b τ
      have him' := congrArg Complex.im hcoe
      simp only [Function.comp_apply, UpperHalfPlane.coe_im, div_eq_inv_mul,
        Complex.mul_im, Complex.add_im, Complex.natCast_im, add_zero] at him' ⊢
      have hinv : ((p : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
      have hre : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hinv, hre, zero_mul, add_zero] at him'
      exact him'
    rw [heq]
    exact (Filter.tendsto_id.const_mul_atTop hp0).comp Filter.tendsto_comap
  have hcomp : Tendsto (fun τ : ℍ => f (matB p hp b • τ)) UpperHalfPlane.atImInfty (𝓝 0) :=
    hf.comp him
  have hfun : ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) =
      fun τ => (p : ℂ)⁻¹ * f (matB p hp b • τ) :=
    funext (slash_matB_apply k p hp b f)
  rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, hfun]
  simpa using hcomp.const_mul (p : ℂ)⁻¹

private noncomputable def heckeCuspForm {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) : OMA.S_mo_496227.LevelOneCuspForm k where
  toFun := heckeFun p hp f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z
      (heckeFun_slash_S p hp f) (heckeFun_slash_T p hp f) γ
  holo' := by
    unfold heckeFun
    apply MDifferentiable.add
    · exact (CuspForm.translate f (matInf p hp)).holo'
    · exact MDifferentiable.sum fun b _ => (CuspForm.translate f (matB p hp b)).holo'
  zero_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have hslash : heckeFun p hp f ∣[(k : ℤ)] γ = heckeFun p hp f :=
      SlashInvariantForm.slash_action_generators_SL2Z
        (heckeFun_slash_S p hp f) (heckeFun_slash_T p hp f) γ
    rw [hslash]
    unfold heckeFun
    have hsum_zero : UpperHalfPlane.IsZeroAtImInfty
        (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b)) := by
      rw [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
      have h0 : (0 : ℂ) = ∑ _b ∈ Finset.range p, (0 : ℂ) := by simp
      rw [h0]
      have hfn : (∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b)) =
          fun τ => ∑ b ∈ Finset.range p, ((f : ℍ → ℂ) ∣[(k : ℤ)] matB p hp b) τ := by
        ext τ; simp
      rw [hfn]
      exact tendsto_finsetSum _ fun b _ => isZeroAtImInfty_slash_matB p hp b f
    exact (isZeroAtImInfty_slash_matInf p hp f).add hsum_zero

private noncomputable def heckeOp (k : ℕ) (p : ℕ) (hp : p.Prime) :
    Module.End ℂ (OMA.S_mo_496227.LevelOneCuspForm k) where
  toFun := heckeCuspForm p hp
  map_add' f g := by
    ext τ
    change heckeFun p hp (f + g) τ = heckeFun p hp f τ + heckeFun p hp g τ
    simp [heckeFun, slash_matInf_apply, slash_matB_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext τ
    change heckeFun p hp (c • f) τ = c * heckeFun p hp f τ
    simp only [heckeFun, Pi.add_apply, Finset.sum_apply, slash_matInf_apply, slash_matB_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro b _; ring

-- Part 4: Fourier coefficients of T_p f via interval integral

private lemma root_of_unity_sum (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ r ∈ Finset.range p, Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (p : ℂ)) =
      if p ∣ m then (p : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (p : ℂ)) = ζ ^ r := by
    intro r
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hdvd : p ∣ m
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have harg : -2 * ↑Real.pi * Complex.I * ((p * q : ℕ) : ℂ) / (p : ℂ) =
          ((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-(q : ℤ))
    simp [hζ1]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have heq : -(m : ℂ) = (k : ℂ) * (p : ℂ) := by
        have h' : (-(m : ℂ) / (p : ℂ)) * (2 * ↑Real.pi * Complex.I) =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          convert hk using 1
          ring
        have h'' := mul_right_cancel₀ h2pi h'
        exact (div_eq_iff hp0).mp h''
      have heqZ : -(m : ℤ) = k * (p : ℤ) := by exact_mod_cast heq
      have hdvdZ : (p : ℤ) ∣ (m : ℤ) := ⟨-k, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdvdZ)
    rw [geom_sum_eq hζne]
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have harg : (p : ℂ) * (-2 * ↑Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) =
          ((-(m : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ))
    rw [hζp, sub_self, zero_div]

private lemma fourierCoefficient_heckeOp {k : ℕ} (p : ℕ) (hp : p.Prime)
    (f : OMA.S_mo_496227.LevelOneCuspForm k) (m : ℕ) :
    OMA.S_mo_496227.fourierCoefficient (heckeOp k p hp f) m =
      OMA.S_mo_496227.fourierCoefficient f (p * m) +
        if p ∣ m then (p : ℂ) ^ ((k : ℤ) - 1) * OMA.S_mo_496227.fourierCoefficient f (m / p)
        else 0 := by
  have hp0R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp0C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let g := heckeOp k p hp f
  have hq_g := UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral (f := (g : ℍ → ℂ))
    one_pos (SlashInvariantFormClass.periodic_comp_ofComplex g one_mem_strictPeriods_SL)
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) m zero_lt_one
  have hq_f : ∀ (n : ℕ) (t : ℝ) (ht : 0 < t),
      OMA.S_mo_496227.fourierCoefficient f n =
        ∫ u in (0 : ℝ)..1,
          1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
            f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht⟩ := by
    intro n t ht
    have h := UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral (f := (f : ℍ → ℂ))
      one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) n ht
    simpa [OMA.S_mo_496227.fourierCoefficient] using h
  -- Rewrite g at u + I
  have hper_f : Function.Periodic ((f : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hcont_f : ∀ (t : ℝ) (ht : 0 < t),
      Continuous (fun u : ℝ => f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht⟩) := by
    intro t ht
    have hmap : Continuous (fun u : ℝ => (⟨(u : ℂ) + (t : ℂ) * Complex.I, by simpa using ht⟩ : ℍ)) :=
      continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const)
    exact (ModularFormClass.holo f).continuous.comp hmap
  have hcont_q : ∀ (n : ℕ) (t : ℝ),
      Continuous (fun u : ℝ => 1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n) := by
    intro n t
    unfold Function.Periodic.qParam
    apply continuous_const.div
    · exact (Complex.continuous_exp.comp (by fun_prop)).pow n
    · intro u
      exact pow_ne_zero n (Complex.exp_ne_zero _)
  -- Express g(u + I) = termInf(u) + ∑ b, termB(b, u)
  let τ1 : ℝ → ℍ := fun u => ⟨(u : ℂ) + 1 * Complex.I, by simp⟩
  have hval : ∀ u : ℝ,
      g (τ1 u) =
        (p : ℂ) ^ ((k : ℤ) - 1) * f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by
          simp [hp0R]⟩ +
        ∑ b ∈ Finset.range p,
          (p : ℂ)⁻¹ * f ⟨((u + (b : ℝ)) / (p : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by
            simp [inv_pos.mpr hp0R]⟩ := by
    intro u
    change heckeFun p hp f (τ1 u) = _
    unfold heckeFun
    simp only [Pi.add_apply, Finset.sum_apply, slash_matInf_apply, slash_matB_apply]
    congr 1
    · congr 2
      apply UpperHalfPlane.ext
      rw [matInf_smul_coe]
      simp only [τ1, one_mul, mul_add]
      push_cast
      ring
    · apply Finset.sum_congr rfl
      intro b _
      congr 2
      apply UpperHalfPlane.ext
      rw [matB_smul_coe]
      simp only [τ1, one_mul]
      push_cast
      field_simp
      ring
  -- Split the integral of g
  let G1 : ℝ → ℂ := fun u =>
    1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m *
      ((p : ℂ) ^ ((k : ℤ) - 1) * f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩)
  let G2 : ℕ → ℝ → ℂ := fun b u =>
    1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m *
      ((p : ℂ)⁻¹ * f ⟨((u + (b : ℝ)) / (p : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by
        simp [inv_pos.mpr hp0R]⟩)
  have hint_inf : IntervalIntegrable G1 MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    refine (hcont_q m 1).mul (continuous_const.mul ?_)
    have hcomp : (fun u : ℝ => f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩) =
        (fun v : ℝ => f ⟨(v : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩) ∘ (fun u : ℝ => (p : ℝ) * u) := by
      ext u; congr 1; apply UpperHalfPlane.ext; simp
    rw [hcomp]
    exact (hcont_f p hp0R).comp (continuous_const.mul continuous_id)
  have hint_b : ∀ b : ℕ, IntervalIntegrable (G2 b) MeasureTheory.volume 0 1 := by
    intro b
    apply Continuous.intervalIntegrable
    refine (hcont_q m 1).mul (continuous_const.mul ?_)
    have hcomp : (fun u : ℝ => f ⟨((u + (b : ℝ)) / (p : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I,
          by simp [inv_pos.mpr hp0R]⟩) =
        (fun v : ℝ => f ⟨(v : ℂ) + (((p : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I, by simp [inv_pos.mpr hp0R]⟩) ∘
          (fun u : ℝ => (u + (b : ℝ)) / (p : ℝ)) := by
      ext u; congr 1; apply UpperHalfPlane.ext; simp
    rw [hcomp]
    exact (hcont_f (p : ℝ)⁻¹ (inv_pos.mpr hp0R)).comp ((continuous_id.add continuous_const).div_const _)
  -- Evaluate the first integral (from matInf)
  have hI1 : (∫ u in (0 : ℝ)..1, G1 u) =
      if p ∣ m then (p : ℂ) ^ ((k : ℤ) - 1) * OMA.S_mo_496227.fourierCoefficient f (m / p)
      else 0 := by
    have hpull : (∫ u in (0 : ℝ)..1, G1 u) =
        (p : ℂ) ^ ((k : ℤ) - 1) * ∫ u in (0 : ℝ)..1,
          1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m *
            f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u; dsimp only [G1]; ring
    rw [hpull]
    -- Change variable v = p * u
    let F1 : ℝ → ℂ := fun v =>
      1 / Function.Periodic.qParam 1 (((v / (p : ℝ) : ℝ) : ℂ) + 1 * Complex.I) ^ m *
        f ⟨(v : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩
    have hF1_cont : Continuous F1 := by
      refine (Continuous.comp (hcont_q m 1) (continuous_id.div_const (p : ℝ))).mul (hcont_f p hp0R)
    have hsub1 : (∫ u in (0 : ℝ)..1,
        1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m *
          f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩) =
        (p : ℂ)⁻¹ * ∫ v in (0 : ℝ)..(p : ℝ), F1 v := by
      have hcomp := intervalIntegral.integral_comp_mul_left (f := F1) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (p : ℝ)) hp0R.ne'
      have hp0ne : (p : ℝ) ≠ 0 := hp0R.ne'
      simp only [mul_zero, mul_one, real_smul, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast] at hcomp
      have heq_fn : (fun u : ℝ => F1 ((p : ℝ) * u)) =
          fun u : ℝ => 1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m *
            f ⟨((p : ℝ) * u : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ := by
        ext u
        simp only [F1, mul_div_cancel_left₀ _ hp0ne]
        congr 2; apply UpperHalfPlane.ext; simp
      rw [heq_fn] at hcomp
      exact hcomp
    rw [hsub1]
    -- Split ∫ 0..p F1 into ∑ r < p, ∫ r..(r+1) F1
    have hsplit_int : ∀ n : ℕ, (∫ v in (0 : ℝ)..(n : ℝ), F1 v) =
        ∑ r ∈ Finset.range n, ∫ w in (0 : ℝ)..1, F1 (w + (r : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ← ihn]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (n : ℝ)) (c := ((n + 1 : ℕ) : ℝ))
          (hF1_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hF1_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        rw [← hadd]
        congr 1
        have hshift := intervalIntegral.integral_comp_add_right F1 (d := (n : ℝ)) (a := 0) (b := 1)
        simpa [Nat.cast_add, add_comm] using hshift.symm
    rw [hsplit_int p]
    -- Factor out the root of unity from F1 (w + r)
    have hfactor : ∀ r : ℕ, (∫ w in (0 : ℝ)..1, F1 (w + (r : ℝ))) =
        Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (p : ℂ)) *
          ∫ w in (0 : ℝ)..1, F1 w := by
      intro r
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext w
      have hper_r : f ⟨(((w + (r : ℝ)) : ℝ) : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ =
          f ⟨(w : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ := by
        have hpr : Function.Periodic ((f : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ((r : ℕ) • (1 : ℝ)) :=
          hper_f.nsmul r
        have h1 := hpr ((w : ℂ) + (p : ℂ) * Complex.I)
        simp only [Function.comp_apply, nsmul_eq_mul, mul_one, Complex.ofReal_one] at h1
        have hof1 : UpperHalfPlane.ofComplex ((w : ℂ) + (p : ℂ) * Complex.I + (r : ℂ)) =
            ⟨(((w + (r : ℝ)) : ℝ) : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hp0R])]
          apply UpperHalfPlane.ext; push_cast; ring
        have hof2 : UpperHalfPlane.ofComplex ((w : ℂ) + (p : ℂ) * Complex.I) =
            ⟨(w : ℂ) + (p : ℂ) * Complex.I, by simp [hp0R]⟩ := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hp0R])]
        rw [hof1, hof2] at h1
        exact h1
      dsimp only [F1]
      rw [hper_r]
      suffices hqfac :
          1 / Function.Periodic.qParam 1 ((((w + (r : ℝ)) / (p : ℝ) : ℝ) : ℂ) + 1 * Complex.I) ^ m =
            Complex.exp (-2 * ↑Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (p : ℂ)) *
              (1 / Function.Periodic.qParam 1 (((w / (p : ℝ) : ℝ) : ℂ) + 1 * Complex.I) ^ m) by
        rw [hqfac]; ring
      unfold Function.Periodic.qParam
      simp only [one_div, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    simp_rw [hfactor]
    rw [← Finset.sum_mul, root_of_unity_sum p hp m]
    by_cases hdvd : p ∣ m
    · rw [if_pos hdvd, if_pos hdvd]
      have hcancel : (p : ℂ) ^ ((k : ℤ) - 1) * ((p : ℂ)⁻¹ * ((p : ℂ) * ∫ w in (0 : ℝ)..1, F1 w)) =
          (p : ℂ) ^ ((k : ℤ) - 1) * ∫ w in (0 : ℝ)..1, F1 w := by
        rw [← mul_assoc (p : ℂ)⁻¹, inv_mul_cancel₀ hp0C, one_mul]
      rw [hcancel]
      congr 1
      rw [hq_f (m / p) (p : ℝ) hp0R]
      congr 1; ext w
      dsimp only [F1]
      congr 1
      unfold Function.Periodic.qParam
      simp only [one_div, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      have hdiv : ((m / p : ℕ) : ℂ) * (p : ℂ) = (m : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      push_cast
      field_simp
      rw [← hdiv]
      ring
    · rw [if_neg hdvd, if_neg hdvd]
      simp
  -- Evaluate the second integral (sum over b < p of matB)
  have hI2 : (∑ b ∈ Finset.range p, ∫ u in (0 : ℝ)..1, G2 b u) =
      OMA.S_mo_496227.fourierCoefficient f (p * m) := by
    let F2 : ℝ → ℂ := fun v =>
      1 / Function.Periodic.qParam 1 ((v : ℂ) + 1 * Complex.I) ^ m *
        f ⟨((v / (p : ℝ) : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by
          simp [inv_pos.mpr hp0R]⟩
    have hF2_cont : Continuous F2 := by
      refine (hcont_q m 1).mul ?_
      have hcomp : (fun v : ℝ => f ⟨((v / (p : ℝ) : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by
            simp [inv_pos.mpr hp0R]⟩) =
          (fun w : ℝ => f ⟨(w : ℂ) + (((p : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I, by simp [inv_pos.mpr hp0R]⟩) ∘
            (fun v : ℝ => v / (p : ℝ)) := by
        ext v; congr 1; apply UpperHalfPlane.ext; simp
      rw [hcomp]
      exact (hcont_f (p : ℝ)⁻¹ (inv_pos.mpr hp0R)).comp (continuous_id.div_const _)
    have hterm : ∀ b : ℕ, (∫ u in (0 : ℝ)..1, G2 b u) =
        (p : ℂ)⁻¹ * ∫ u in (0 : ℝ)..1, F2 (u + (b : ℝ)) := by
      intro b
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext u
      dsimp only [G2, F2]
      have hqper : Function.Periodic.qParam 1 (((u + (b : ℝ) : ℝ) : ℂ) + 1 * Complex.I) =
          Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) := by
        unfold Function.Periodic.qParam
        have harg : 2 * ↑Real.pi * Complex.I * (((u + (b : ℝ) : ℝ) : ℂ) + 1 * Complex.I) / 1 =
            2 * ↑Real.pi * Complex.I * ((u : ℂ) + 1 * Complex.I) / 1 +
              (b : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        simp only [Complex.ofReal_one]
        rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      rw [hqper]
      have hf_eq :
          f ⟨((u + (b : ℝ)) / (p : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by simp [inv_pos.mpr hp0R]⟩ =
          f ⟨(((u + (b : ℝ)) / (p : ℝ) : ℝ) : ℂ) + ((p : ℝ)⁻¹ : ℂ) * Complex.I, by simp [inv_pos.mpr hp0R]⟩ := by
        congr 1
        apply UpperHalfPlane.ext
        push_cast
        rfl
      rw [hf_eq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hmerge : ∀ n : ℕ, (∑ b ∈ Finset.range n, ∫ u in (0 : ℝ)..1, F2 (u + (b : ℝ))) =
        ∫ v in (0 : ℝ)..(n : ℝ), F2 v := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have hshift := intervalIntegral.integral_comp_add_right F2 (d := (n : ℝ)) (a := 0) (b := 1)
        rw [show (∫ u in (0 : ℝ)..1, F2 (u + (n : ℝ))) = ∫ v in (n : ℝ)..((n + 1 : ℕ) : ℝ), F2 v by
          rw [hshift]; simp [Nat.cast_add, add_comm]]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hF2_cont.intervalIntegrable _ _) (hF2_cont.intervalIntegrable _ _)
    rw [hmerge p]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := F2) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (p : ℝ)) hp0R.ne'
    simp only [mul_zero, mul_one, real_smul, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast] at hcomp
    rw [← hcomp, hq_f (p * m) (p : ℝ)⁻¹ (inv_pos.mpr hp0R)]
    congr 1; ext w
    dsimp only [F2]
    have hp0ne : (p : ℝ) ≠ 0 := hp0R.ne'
    simp only [mul_div_cancel_left₀ _ hp0ne]
    congr 1
    · unfold Function.Periodic.qParam
      simp only [one_div, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      push_cast
      field_simp
    · congr 1
      apply UpperHalfPlane.ext
      push_cast
      ring
  -- Combine hI1 and hI2
  change (UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ)).coeff m = _
  rw [hq_g]
  simp only [div_one, one_mul, Complex.ofReal_one]
  have hnorm_g : (∫ u in (0 : ℝ)..1,
      1 / Function.Periodic.qParam 1 ((u : ℂ) + ↑UpperHalfPlane.I) ^ m *
        g ⟨(u : ℂ) + ↑UpperHalfPlane.I, by simp⟩) =
      ∫ u in (0 : ℝ)..1,
        1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m * g (τ1 u) := by
    congr 1; ext u
    simp only [τ1, UpperHalfPlane.coe_I, one_mul]
  rw [hnorm_g]
  have heq_int : (fun u : ℝ =>
      1 / Function.Periodic.qParam 1 ((u : ℂ) + 1 * Complex.I) ^ m * g (τ1 u)) =
      fun u : ℝ => G1 u + ∑ b ∈ Finset.range p, G2 b u := by
    ext u
    rw [hval u, mul_add, Finset.mul_sum]
  have hsum_int : IntervalIntegrable (fun u : ℝ => ∑ b ∈ Finset.range p, G2 b u)
      MeasureTheory.volume 0 1 := by
    have heq_sum : (fun u : ℝ => ∑ b ∈ Finset.range p, G2 b u) = ∑ b ∈ Finset.range p, G2 b := by
      ext u; simp
    rw [heq_sum]
    exact IntervalIntegrable.sum (Finset.range p) (fun b _ => hint_b b)
  rw [heq_int, intervalIntegral.integral_add hint_inf hsum_int,
    intervalIntegral.integral_finsetSum (fun b _ => hint_b b), hI1, hI2, add_comm]

-- Part 5: Commutativity of prime Hecke operators

private lemma qExpansion_ext {k : ℕ} {f g : OMA.S_mo_496227.LevelOneCuspForm k}
    (h : ∀ m : ℕ, OMA.S_mo_496227.fourierCoefficient f m = OMA.S_mo_496227.fourierCoefficient g m) :
    f = g := by
  have hsub : f - g = 0 := by
    have hfun : ((f - g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) = 0 := by
      rw [← UpperHalfPlane.qExpansion_eq_zero_iff one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex (f - g) one_mem_strictPeriods_SL)
        (ModularFormClass.holo (f - g)) (ModularFormClass.bdd_at_infty (f - g))]
      ext m
      have hlin : UpperHalfPlane.qExpansion 1 ((f - g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) =
          UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ) - UpperHalfPlane.qExpansion 1 (g : ℍ → ℂ) := by
        have h1 := ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f (-g)
        have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (-1 : ℂ) g
        simp only [neg_one_smul] at h2
        rw [show ((f - g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) =
              (f : ℍ → ℂ) + ((-g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) from by
            ext τ; simp [sub_eq_add_neg]]
        rw [h1, show ((-g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) = -(g : ℍ → ℂ) from rfl,
          h2, sub_eq_add_neg]
      rw [hlin, map_sub, map_zero]
      exact sub_eq_zero.mpr (h m)
    ext τ
    exact congrFun hfun τ
  exact sub_eq_zero.mp hsub

private lemma heckeOp_comm {k : ℕ} (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    heckeOp k p hp * heckeOp k q hq = heckeOp k q hq * heckeOp k p hp := by
  ext f : 1
  simp only [Module.End.mul_apply]
  by_cases hpq : p = q
  · subst hpq; rfl
  · apply qExpansion_ext
    intro m
    conv_lhs => rw [fourierCoefficient_heckeOp p hp, fourierCoefficient_heckeOp q hq]
    conv_rhs => rw [fourierCoefficient_heckeOp q hq, fourierCoefficient_heckeOp p hp]
    have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
    have hdp : p ∣ q * m ↔ p ∣ m := hcop.dvd_mul_left
    have hdq : q ∣ p * m ↔ q ∣ m := hcop.symm.dvd_mul_left
    by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m
    · have hpm' : p ∣ m / q := by
        obtain ⟨c, rfl⟩ := hqm
        rw [Nat.mul_div_cancel_left c hq.pos]
        exact hcop.dvd_mul_left.mp hpm
      have hqm' : q ∣ m / p := by
        obtain ⟨c, rfl⟩ := hpm
        rw [Nat.mul_div_cancel_left c hp.pos]
        exact hcop.symm.dvd_mul_left.mp hqm
      rw [if_pos hpm, if_pos hqm, if_pos (hdp.mpr hpm), if_pos (hdq.mpr hqm),
        fourierCoefficient_heckeOp q hq f (m / p), fourierCoefficient_heckeOp p hp f (m / q),
        if_pos hqm', if_pos hpm']
      have h1 : q * (p * m) = p * (q * m) := by ring
      have h2 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
      have h3 : p * (m / q) = p * m / q := (Nat.mul_div_assoc p hqm).symm
      have h4 : m / p / q = m / q / p := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
      rw [h1, h2, h3, h4]
      ring
    · have hqm' : ¬ q ∣ m / p := fun h => hqm (h.trans (Nat.div_dvd_of_dvd hpm))
      rw [if_pos hpm, if_neg hqm, if_pos (hdp.mpr hpm), if_neg (mt hdq.mp hqm),
        fourierCoefficient_heckeOp q hq f (m / p), if_neg hqm']
      have h1 : q * (p * m) = p * (q * m) := by ring
      have h2 : q * (m / p) = q * m / p := (Nat.mul_div_assoc q hpm).symm
      rw [h1, h2]
      ring
    · have hpm' : ¬ p ∣ m / q := fun h => hpm (h.trans (Nat.div_dvd_of_dvd hqm))
      rw [if_neg hpm, if_pos hqm, if_neg (mt hdp.mp hpm), if_pos (hdq.mpr hqm),
        fourierCoefficient_heckeOp p hp f (m / q), if_neg hpm']
      have h1 : q * (p * m) = p * (q * m) := by ring
      have h2 : p * (m / q) = p * m / q := (Nat.mul_div_assoc p hqm).symm
      rw [h1, h2]
      ring
    · rw [if_neg hpm, if_neg hqm, if_neg (mt hdp.mp hpm), if_neg (mt hdq.mp hqm)]
      have h1 : q * (p * m) = p * (q * m) := by ring
      rw [h1]

-- Part 6: Full Hecke multiplicativity from prime relations

private lemma hecke_multiplicative_of_prime {k : ℕ} (a : ℕ → ℂ)
    (ha1 : a 1 = 1)
    (hprime : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      a p * a m = a (p * m) + if p ∣ m then (p : ℂ) ^ (k - 1) * a (m / p) else 0) :
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, 0 < m →
      a m * a n = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ (k - 1) * a (m * n / d ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn m hm
    by_cases hn1 : n = 1
    · subst hn1
      simp [ha1]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨n', hn'eq⟩ := hpn
      have hn'_pos : 0 < n' := by
        rcases n'.eq_zero_or_pos with rfl | hpos
        · simp at hn'eq; omega
        · exact hpos
      have hn'_lt : n' < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hdiv_split : ∀ (g : ℕ) (f : ℕ → ℂ), 0 < g →
          ∑ d ∈ g.divisors, f d =
            (∑ d ∈ g.divisors.filter (fun d => ¬ p ∣ d), f d) +
            (∑ d ∈ g.divisors.filter (fun d => p ∣ d), f d) := by
        intro g f _
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not g.divisors (fun d => p ∣ d) f).symm
      have hdiv_p : ∀ (g : ℕ) (f : ℕ → ℂ), 0 < g →
          ∑ d ∈ (p * g).divisors.filter (fun d => p ∣ d), f d =
            ∑ e ∈ g.divisors, f (p * e) := by
        intro g f hg
        refine Finset.sum_bij (fun d _ => d / p) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          refine ⟨?_, hg.ne'⟩
          obtain ⟨e, rfl⟩ := hd.2
          rw [Nat.mul_div_cancel_left e hp.pos]
          exact (mul_dvd_mul_iff_left hp.ne_zero).mp hd.1.1
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
        · intro e he
          simp only [Nat.mem_divisors] at he
          refine ⟨p * e, ?_, Nat.mul_div_cancel_left e hp.pos⟩
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨mul_dvd_mul_left p he.1, (Nat.mul_pos hp.pos hg).ne'⟩, dvd_mul_right p e⟩
        · intro d hd
          simp only [Finset.mem_filter] at hd
          rw [Nat.mul_div_cancel' hd.2]
      have hdiv_notp : ∀ (x y : ℕ), 0 < x → 0 < y →
          (Nat.gcd (p * x) y).divisors.filter (fun d => ¬ p ∣ d) =
            (Nat.gcd x y).divisors.filter (fun d => ¬ p ∣ d) := by
        intro x y hx hy
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        have hg1 : Nat.gcd (p * x) y ≠ 0 := (Nat.gcd_pos_of_pos_right _ hy).ne'
        have hg2 : Nat.gcd x y ≠ 0 := (Nat.gcd_pos_of_pos_right _ hy).ne'
        constructor
        · rintro ⟨⟨⟨hdx, hdy⟩, _⟩, hnd⟩
          have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
          exact ⟨⟨⟨hcop.dvd_of_dvd_mul_left hdx, hdy⟩, hg2⟩, hnd⟩
        · rintro ⟨⟨⟨hdx, hdy⟩, _⟩, hnd⟩
          exact ⟨⟨⟨hdx.trans (dvd_mul_left x p), hdy⟩, hg1⟩, hnd⟩
      have hdiv_notp_r : ∀ (x y : ℕ), 0 < x → 0 < y →
          (Nat.gcd x (p * y)).divisors.filter (fun d => ¬ p ∣ d) =
            (Nat.gcd x y).divisors.filter (fun d => ¬ p ∣ d) := by
        intro x y hx hy
        rw [Nat.gcd_comm x (p * y), Nat.gcd_comm x y]
        exact hdiv_notp y x hy hx
      -- Express a n in terms of a p, a n', and (if p ∣ n') a (n' / p)
      have han : a n = a p * a n' - if p ∣ n' then (p : ℂ) ^ (k - 1) * a (n' / p) else 0 := by
        have h1 := hprime p hp n' hn'_pos
        rw [← hn'eq] at h1
        linear_combination -h1
      have ham : a m * a p = a (p * m) + if p ∣ m then (p : ℂ) ^ (k - 1) * a (m / p) else 0 := by
        rw [mul_comm]
        exact hprime p hp m hm
      have hexpand : a m * a n = a (p * m) * a n' +
          (if p ∣ m then (p : ℂ) ^ (k - 1) * (a (m / p) * a n') else 0) -
          (if p ∣ n' then (p : ℂ) ^ (k - 1) * (a m * a (n' / p)) else 0) := by
        rw [han]
        by_cases hpm : p ∣ m <;> by_cases hpn' : p ∣ n' <;>
          simp only [hpm, hpn', ite_true, ite_false] at ham ⊢ <;> linear_combination a n' * ham
      rw [hexpand]
      rw [ih n' hn'_lt hn'_pos (p * m) (Nat.mul_pos hp.pos hm)]
      have hpmn' : p * m * n' = m * n := by rw [hn'eq]; ring
      simp_rw [hpmn']
      by_cases hpn' : p ∣ n'
      · have hpn'_ex := hpn'
        obtain ⟨n'', hn''eq⟩ := hpn'_ex
        have hn''_pos : 0 < n'' := by
          rcases n''.eq_zero_or_pos with rfl | hpos
          · simp at hn''eq; omega
          · exact hpos
        have hn''_lt : n'' < n := by
          have hp2 : 2 ≤ p := hp.two_le
          have : n'' < n' := by nlinarith
          omega
        have hdivn' : n' / p = n'' := by rw [hn''eq, Nat.mul_div_cancel_left _ hp.pos]
        simp only [hpn', ite_true, hdivn']
        rw [ih n'' hn''_lt hn''_pos m hm]
        -- Cancel the p-divisible part of gcd(p*m, n') against the subtracted term
        have hgcd1 : Nat.gcd (p * m) n' = p * Nat.gcd m n'' := by
          rw [hn''eq, Nat.gcd_mul_left]
        rw [hdiv_split _ _ (Nat.gcd_pos_of_pos_right _ hn'_pos)]
        rw [hgcd1, hdiv_p (Nat.gcd m n'') _ (Nat.gcd_pos_of_pos_right _ hn''_pos)]
        have hcancel_term :
            ∑ e ∈ (Nat.gcd m n'').divisors, ((p * e : ℕ) : ℂ) ^ (k - 1) * a (m * n / (p * e) ^ 2) =
              (p : ℂ) ^ (k - 1) * ∑ e ∈ (Nat.gcd m n'').divisors, (e : ℂ) ^ (k - 1) * a (m * n'' / e ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          have harg : m * n / (p * e) ^ 2 = m * n'' / e ^ 2 := by
            have h1 : m * n = p ^ 2 * (m * n'') := by rw [hn'eq, hn''eq]; ring
            have h2 : (p * e) ^ 2 = p ^ 2 * e ^ 2 := by ring
            rw [h1, h2, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
          rw [harg, Nat.cast_mul, mul_pow]
          ring
        rw [hcancel_term, ← hgcd1]
        by_cases hpm : p ∣ m
        · have hpm_ex := hpm
          obtain ⟨m', hm'eq⟩ := hpm_ex
          have hm'_pos : 0 < m' := by
            rcases m'.eq_zero_or_pos with rfl | hpos
            · simp at hm'eq; omega
            · exact hpos
          have hdivm : m / p = m' := by rw [hm'eq, Nat.mul_div_cancel_left _ hp.pos]
          simp only [hpm, ite_true, hdivm]
          rw [ih n' hn'_lt hn'_pos m' hm'_pos]
          have hnotp_eq :
              (Nat.gcd (p * m) n').divisors.filter (fun d => ¬ p ∣ d) =
                (Nat.gcd m n).divisors.filter (fun d => ¬ p ∣ d) := by
            rw [hdiv_notp m n' hm hn'_pos, hn'eq, hdiv_notp_r m n' hm hn'_pos]
          rw [hnotp_eq]
          rw [hdiv_split (Nat.gcd m n) _ (Nat.gcd_pos_of_pos_left _ hm)]
          have hgcd_mn : Nat.gcd m n = p * Nat.gcd m' n' := by
            rw [hm'eq, hn'eq, Nat.gcd_mul_left]
          rw [hgcd_mn, hdiv_p (Nat.gcd m' n') _ (Nat.gcd_pos_of_pos_left _ hm'_pos), ← hgcd_mn]
          have hp_term :
              (p : ℂ) ^ (k - 1) * ∑ e ∈ (Nat.gcd m' n').divisors, (e : ℂ) ^ (k - 1) * a (m' * n' / e ^ 2) =
                ∑ e ∈ (Nat.gcd m' n').divisors, ((p * e : ℕ) : ℂ) ^ (k - 1) * a (m * n / (p * e) ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            have harg : m * n / (p * e) ^ 2 = m' * n' / e ^ 2 := by
              have h1 : m * n = p ^ 2 * (m' * n') := by rw [hm'eq, hn'eq]; ring
              have h2 : (p * e) ^ 2 = p ^ 2 * e ^ 2 := by ring
              rw [h1, h2, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
            rw [harg, Nat.cast_mul, mul_pow]
            ring
          rw [hp_term]
          ring
        · simp only [hpm, ite_false]
          have hnotp_eq :
              (Nat.gcd (p * m) n').divisors.filter (fun d => ¬ p ∣ d) =
                (Nat.gcd m n).divisors := by
            rw [hdiv_notp m n' hm hn'_pos, hn'eq, ← hdiv_notp_r m n' hm hn'_pos, ← hn'eq]
            apply Finset.filter_true_of_mem
            intro d hd hpd
            rw [Nat.mem_divisors] at hd
            exact hpm (hpd.trans (hd.1.trans (Nat.gcd_dvd_left m n)))
          rw [hnotp_eq]
          ring
      · simp only [hpn', ite_false]
        have hcop_pn' : p.Coprime n' := hp.coprime_iff_not_dvd.mpr hpn'
        have hgcd_pm : Nat.gcd (p * m) n' = Nat.gcd m n' := hcop_pn'.gcd_mul_left_cancel m
        rw [hgcd_pm]
        by_cases hpm : p ∣ m
        · have hpm_ex := hpm
          obtain ⟨m', hm'eq⟩ := hpm_ex
          have hm'_pos : 0 < m' := by
            rcases m'.eq_zero_or_pos with rfl | hpos
            · simp at hm'eq; omega
            · exact hpos
          have hdivm : m / p = m' := by rw [hm'eq, Nat.mul_div_cancel_left _ hp.pos]
          simp only [hpm, ite_true, hdivm]
          rw [ih n' hn'_lt hn'_pos m' hm'_pos]
          have hgcd_m' : Nat.gcd m' n' = Nat.gcd m n' := by
            rw [hm'eq, hcop_pn'.gcd_mul_left_cancel m']
          have hgcd_mn : Nat.gcd m n = p * Nat.gcd m' n' := by
            rw [hm'eq, hn'eq, Nat.gcd_mul_left]
          rw [hdiv_split (Nat.gcd m n) _ (Nat.gcd_pos_of_pos_left _ hm)]
          have hnotp_eq :
              (Nat.gcd m n).divisors.filter (fun d => ¬ p ∣ d) = (Nat.gcd m n').divisors := by
            rw [hn'eq, hdiv_notp_r m n' hm hn'_pos]
            apply Finset.filter_true_of_mem
            intro d hd hpd
            rw [Nat.mem_divisors] at hd
            exact hpn' (hpd.trans (hd.1.trans (Nat.gcd_dvd_right m n')))
          rw [hnotp_eq, hgcd_mn, hdiv_p (Nat.gcd m' n') _ (Nat.gcd_pos_of_pos_left _ hm'_pos)]
          have hp_term :
              (p : ℂ) ^ (k - 1) * ∑ e ∈ (Nat.gcd m' n').divisors, (e : ℂ) ^ (k - 1) * a (m' * n' / e ^ 2) =
                ∑ e ∈ (Nat.gcd m' n').divisors, ((p * e : ℕ) : ℂ) ^ (k - 1) * a (m * n / (p * e) ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            have harg : m * n / (p * e) ^ 2 = m' * n' / e ^ 2 := by
              have h1 : m * n = p ^ 2 * (m' * n') := by rw [hm'eq, hn'eq]; ring
              have h2 : (p * e) ^ 2 = p ^ 2 * e ^ 2 := by ring
              rw [h1, h2, Nat.mul_div_mul_left _ _ (pow_pos hp.pos 2)]
            rw [harg, Nat.cast_mul, mul_pow]
            ring
          rw [hp_term]
          ring
        · rw [if_neg hpm]
          have hcop_pm : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
          have hgcd_mn : Nat.gcd m n = Nat.gcd m n' := by
            rw [hn'eq, Nat.gcd_comm, hcop_pm.gcd_mul_left_cancel n', Nat.gcd_comm]
          rw [hgcd_mn]
          ring

end OMA.HeckeLevelOne

theorem OMA.solution :
    OMA.R_mo_496227_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro k hk hdim _
  have hpos : 0 < Module.finrank ℂ (OMA.S_mo_496227.LevelOneCuspForm k) := by omega
  have : FiniteDimensional ℂ (OMA.S_mo_496227.LevelOneCuspForm k) :=
    Module.finite_of_finrank_pos hpos
  let T : {p : ℕ // p.Prime} → Module.End ℂ (OMA.S_mo_496227.LevelOneCuspForm k) :=
    fun p => OMA.HeckeLevelOne.heckeOp k p.1 p.2
  have hcomm : ∀ p q, T p * T q = T q * T p := fun p q =>
    OMA.HeckeLevelOne.heckeOp_comm p.1 q.1 p.2 q.2
  obtain ⟨g, hg_ne, heig⟩ := OMA.HeckeLevelOne.exists_common_eigenvector
    (Module.finrank ℂ (OMA.S_mo_496227.LevelOneCuspForm k)) hpos
    (OMA.S_mo_496227.LevelOneCuspForm k) rfl T hcomm
  have ha_eig : ∀ p : ℕ, p.Prime → ∃ c : ℂ, ∀ m : ℕ,
      c * OMA.S_mo_496227.fourierCoefficient g m =
        OMA.S_mo_496227.fourierCoefficient g (p * m) +
          if p ∣ m then (p : ℂ) ^ (k - 1) * OMA.S_mo_496227.fourierCoefficient g (m / p)
          else 0 := by
    intro p hp
    obtain ⟨c, hc⟩ := heig ⟨p, hp⟩
    refine ⟨c, fun m => ?_⟩
    have hcoeff := congrArg (fun h => OMA.S_mo_496227.fourierCoefficient h m) hc
    have hsmul : OMA.S_mo_496227.fourierCoefficient (c • g) m =
        c * OMA.S_mo_496227.fourierCoefficient g m := by
      unfold OMA.S_mo_496227.fourierCoefficient
      rw [show ((c • g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) = c • (g : ℍ → ℂ) from rfl,
        ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c g, PowerSeries.coeff_smul,
        smul_eq_mul]
    rw [hsmul, OMA.HeckeLevelOne.fourierCoefficient_heckeOp p hp g m] at hcoeff
    have hexp : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
      have hk1 : 1 ≤ k := by omega
      rw [← zpow_natCast, Nat.cast_sub hk1, Nat.cast_one]
    rw [hexp] at hcoeff
    exact hcoeff.symm
  -- Show fourierCoefficient g 1 ≠ 0
  have ha1_ne : OMA.S_mo_496227.fourierCoefficient g 1 ≠ 0 := by
    intro h0
    have hall : ∀ n : ℕ, OMA.S_mo_496227.fourierCoefficient g n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases n with _ | n'
        · unfold OMA.S_mo_496227.fourierCoefficient
          exact CuspFormClass.qExpansion_coeff_zero g one_pos one_mem_strictPeriods_SL
        · by_cases hn1 : n' + 1 = 1
          · rw [hn1]; exact h0
          · let p := (n' + 1).minFac
            have hp : p.Prime := Nat.minFac_prime hn1
            obtain ⟨m, hm⟩ := Nat.minFac_dvd (n' + 1)
            have hm_lt : m < n' + 1 := by
              have hp2 : 2 ≤ p := hp.two_le
              nlinarith
            obtain ⟨c, hc⟩ := ha_eig p hp
            have h1 := hc m
            rw [← hm, ih m hm_lt, mul_zero] at h1
            by_cases hpm : p ∣ m
            · have hmp_lt : m / p < n' + 1 := (Nat.div_le_self m p).trans_lt hm_lt
              rw [if_pos hpm, ih (m / p) hmp_lt, mul_zero, add_zero] at h1
              exact h1.symm
            · rw [if_neg hpm, add_zero] at h1
              exact h1.symm
    have hg0 : g = 0 := OMA.HeckeLevelOne.qExpansion_ext fun m => by
      rw [hall m]
      unfold OMA.S_mo_496227.fourierCoefficient
      have h0' : UpperHalfPlane.qExpansion 1 ((0 : ModularForm 𝒮ℒ (k : ℤ)) : ℍ → ℂ) = 0 :=
        (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL
          (0 : ModularForm 𝒮ℒ (k : ℤ))).mpr rfl
      change (0 : ℂ) = (UpperHalfPlane.qExpansion 1 ((0 : ModularForm 𝒮ℒ (k : ℤ)) : ℍ → ℂ)).coeff m
      rw [h0', map_zero]
    exact hg_ne hg0
  -- Normalize f = (a_1(g))⁻¹ • g
  let c0 : ℂ := (OMA.S_mo_496227.fourierCoefficient g 1)⁻¹
  let f : OMA.S_mo_496227.LevelOneCuspForm k := c0 • g
  have hf_coeff : ∀ m : ℕ,
      OMA.S_mo_496227.fourierCoefficient f m =
        c0 * OMA.S_mo_496227.fourierCoefficient g m := by
    intro m
    dsimp only [f]
    unfold OMA.S_mo_496227.fourierCoefficient
    rw [show ((c0 • g : OMA.S_mo_496227.LevelOneCuspForm k) : ℍ → ℂ) = c0 • (g : ℍ → ℂ) from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c0 g,
      PowerSeries.coeff_smul, smul_eq_mul]
  have hf1 : OMA.S_mo_496227.fourierCoefficient f 1 = 1 := by
    rw [hf_coeff 1]
    exact inv_mul_cancel₀ ha1_ne
  have hf_prime : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      OMA.S_mo_496227.fourierCoefficient f p * OMA.S_mo_496227.fourierCoefficient f m =
        OMA.S_mo_496227.fourierCoefficient f (p * m) +
          if p ∣ m then (p : ℂ) ^ (k - 1) * OMA.S_mo_496227.fourierCoefficient f (m / p)
          else 0 := by
    intro p hp m _
    obtain ⟨c, hc⟩ := ha_eig p hp
    have hc1 := hc 1
    have hnd1 : ¬ p ∣ 1 := fun h => hp.not_isUnit (isUnit_of_dvd_one h)
    rw [mul_one, if_neg hnd1, add_zero] at hc1
    have hcfp : OMA.S_mo_496227.fourierCoefficient f p = c := by
      rw [hf_coeff p, ← hc1]
      dsimp only [c0]
      field_simp [ha1_ne]
    rw [hcfp, hf_coeff m, hf_coeff (p * m)]
    have hcm := hc m
    by_cases hpm : p ∣ m
    · rw [if_pos hpm] at hcm ⊢
      rw [hf_coeff (m / p)]
      calc c * (c0 * OMA.S_mo_496227.fourierCoefficient g m)
          = c0 * (c * OMA.S_mo_496227.fourierCoefficient g m) := by ring
        _ = c0 * (OMA.S_mo_496227.fourierCoefficient g (p * m) +
              (p : ℂ) ^ (k - 1) * OMA.S_mo_496227.fourierCoefficient g (m / p)) := by rw [hcm]
        _ = _ := by ring
    · rw [if_neg hpm] at hcm ⊢
      calc c * (c0 * OMA.S_mo_496227.fourierCoefficient g m)
          = c0 * (c * OMA.S_mo_496227.fourierCoefficient g m) := by ring
        _ = c0 * (OMA.S_mo_496227.fourierCoefficient g (p * m) + 0) := by rw [hcm]
        _ = _ := by ring
  refine ⟨f, hf1, fun m n hm hn => ?_⟩
  exact OMA.HeckeLevelOne.hecke_multiplicative_of_prime
    (OMA.S_mo_496227.fourierCoefficient f) hf1 hf_prime n hn m hm
