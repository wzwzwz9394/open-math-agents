import OMAStatements.S_mo_235737
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.NoncommRing

open Matrix
open scoped ComplexOrder

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

open scoped MatrixOrder Matrix.Norms.L2Operator in
private lemma lemmaS {n : ℕ} {P Q : M n} (hP : P.IsHermitian) (hQ : Q.PosSemidef)
    (h : (Q * Q - P * P).PosSemidef) : (Q - P).PosSemidef := by
  have hp : IsSelfAdjoint P := hP
  have h₁ : P ≤ CFC.abs P := by
    rw [← sub_nonneg,CFC.abs_sub_self _ hp]
    exact nsmul_nonneg (CFC.negPart_nonneg _) _
  have h₂ := CFC.sqrt_le_sqrt _ _ (sub_nonneg.mp h.nonneg)
  rw [CFC.sqrt_mul_self _ hQ.nonneg] at h₂
  rw [CFC.abs,hp.star_eq] at h₁
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (h₁.trans h₂))

private lemma psd_of_smul {n : ℕ} {X : M n} {lam : ℝ} (hlam : 0 < lam)
    (h : ((lam : ℂ) • X).PosSemidef) : X.PosSemidef := by
  have h2 := h.smul (by exact_mod_cast (inv_pos.mpr hlam).le : (0 : ℂ) ≤ ((lam⁻¹ : ℝ) : ℂ))
  rwa [smul_smul, show ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 by
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hlam.ne'), one_smul] at h2

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_235737.main := by
  intro n hn A B U hA hB hU1 hU2 hH
  have hSpd : (A + B).PosDef := hA.add hB
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let lam := ‖A+B‖
  have hlam : 0 < lam := norm_pos_iff.mpr hSpd.isUnit.ne_zero
  have hlam0 : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.mpr hlam.le
  have hmap : algebraMap ℝ (M n) lam = (lam : ℂ) • (1 : M n) := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  have hS : ((lam : ℂ) • (1 : M n) - (A + B)).PosSemidef := by
    rw [← hmap, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
    exact IsSelfAdjoint.le_algebraMap_norm_self hSpd.1
  let S : M n := A + B; let Ai : M n := A⁻¹; let Si : M n := S⁻¹
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hBh : Bᴴ = B := hB.isHermitian.eq
  have hSh : Sᴴ = S := hSpd.isHermitian.eq
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSpd.isUnit
  have hAi1 : A * Ai = 1 := Matrix.mul_nonsing_inv A hAd
  have hAi2 : Ai * A = 1 := Matrix.nonsing_inv_mul A hAd
  have hAih : Aiᴴ = Ai := hA.inv.isHermitian.eq
  have hS1 : S * Si = 1 := Matrix.mul_nonsing_inv S hSd
  have hS2 : Si * S = 1 := Matrix.nonsing_inv_mul S hSd
  have hSih : Siᴴ = Si := hSpd.inv.isHermitian.eq
  have hT : ((lam : ℂ) • S - S * S).PosSemidef := by
    have c : Commute ((lam : ℂ) • (1 : M n) - S) S := by
      show _ * _ = _ * _
      rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul]
    have h := c.mul_nonneg hS.nonneg hSpd.posSemidef.nonneg
    rw [sub_mul,Matrix.smul_mul,one_mul] at h
    exact Matrix.nonneg_iff_posSemidef.mp h
  have hW : A * Si * B = B * Si * A := by
    rw [show A=S-B by simp [S], sub_mul, hS1, sub_mul, one_mul,
      mul_sub, mul_assoc B Si S, hS2, mul_one]
  have hWp : (A * Si * B).PosSemidef := by
    have e : A * Si * B = (A * Si) * B * (A * Si)ᴴ + (B * Si) * A * (B * Si)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, hAh, hBh, hSih]
      calc A * Si * B = A * Si * B * (Si * S) := by rw [hS2, mul_one]
        _ = A * Si * B * Si * A + (A * Si * B) * Si * B := by dsimp [S]; noncomm_ring
        _ = A * Si * B * Si * A + (B * Si * A) * Si * B := by rw [hW]
        _ = (A * Si) * B * (Si * A) + (B * Si) * A * (Si * B) := by noncomm_ring
    rw [e]; exact (hB.posSemidef.mul_mul_conjTranspose_same _).add (hA.posSemidef.mul_mul_conjTranspose_same _)
  let F : M n := Ai * B * Si
  have hFp : F.PosSemidef := by
    have hF0 : Ai * (A * Si * B) * Aiᴴ = F := by
      rw [hAih, hW]; calc Ai * (B * Si * A) * Ai = Ai * B * Si * (A * Ai) := by simp only [mul_assoc]
        _ = F := by rw [hAi1, mul_one]
    rw [← hF0]; exact hWp.mul_mul_conjTranspose_same Ai
  have hFh : Fᴴ = F := hFp.isHermitian.eq
  have hF2 : F = Si * B * Ai := by
    rw [← hFh, conjTranspose_mul, conjTranspose_mul, hAih, hBh, hSih]; simp only [mul_assoc]
  let Y : M n := Ai * (A * U * B) * Ai
  have hYh : Y.IsHermitian := by
    rw [IsHermitian]; dsimp only [Y]; rw [conjTranspose_mul, conjTranspose_mul, hAih, hH.eq]
    simp only [mul_assoc]
  have hY1 : Y = U * B * Ai := by
    calc Y = (Ai * A) * (U * B * Ai) := by simp only [Y, mul_assoc]
      _ = U * B * Ai := by rw [hAi2, one_mul]
  have hY2 : Y = Ai * B * Uᴴ := by
    rw [← hYh.eq, hY1, conjTranspose_mul, conjTranspose_mul, hAih, hBh]; simp only [mul_assoc]
  have hQQp : (((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y).PosSemidef := by
    have hN : (((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S).PosSemidef := by
      have e : ((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S =
          (lam : ℂ) • ((lam : ℂ) • (1 : M n) - S) + ((lam : ℂ) • S - S * S) := by
        simp only [smul_sub, smul_smul]; abel
      rw [e]; exact (hS.smul hlam0).add hT
    have hYY : Y * Y = Ai * B * B * Ai := by
      calc Y * Y = (Ai * B * Uᴴ) * (U * B * Ai) := by nth_rewrite 1 [hY2]; rw [hY1]
        _ = Ai * B * (Uᴴ * U) * B * Ai := by simp only [mul_assoc]
        _ = Ai * B * B * Ai := by rw [hU1, mul_one]
    have hFS : F * (S * S) * F = Ai * B * B * Ai := by
      calc F * (S * S) * F = Ai * B * (Si * S) * (S * Si) * B * Ai := by
            nth_rewrite 1 [show F = Ai * B * Si from rfl]; rw [hF2]; simp only [mul_assoc]
        _ = Ai * B * B * Ai := by rw [hS2, hS1, mul_one, mul_one]
    have hQQ : ((lam : ℂ) • F) * ((lam : ℂ) • F) - Y * Y =
        F * (((lam : ℂ) * (lam : ℂ)) • (1 : M n) - S * S) * Fᴴ := by
      rw [hFh, hYY, ← hFS, mul_sub, sub_mul]
      congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul]
    rw [hQQ]; exact hN.mul_mul_conjTranspose_same F
  have hAFA : A * F * A = A * Si * B := by
    dsimp [F]
    rw [← mul_assoc,← mul_assoc,hAi1,one_mul,hW]
  have hAYA : A * Y * A = A * U * B := by
    dsimp [Y]
    rw [← mul_assoc,← mul_assoc,hAi1,one_mul,mul_assoc,hAi2,mul_one]
  have hm : ((lam : ℂ) • (A * Si * B) - A * U * B).PosSemidef := by
    have c := (lemmaS hYh (hFp.smul hlam0) hQQp).mul_mul_conjTranspose_same A
    rwa [hAh, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAFA, hAYA] at c
  have hp : ((lam : ℂ) • (A * Si * B) + A * U * B).PosSemidef := by
    have c := (lemmaS hYh.neg (hFp.smul hlam0) (by rwa [neg_mul_neg])).mul_mul_conjTranspose_same A
    rwa [hAh, sub_neg_eq_add, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hAFA, hAYA] at c
  have ra (X : M n) : X * Si * ((lam : ℂ) • S - S * S) * (Si * X) =
      (lam : ℂ) • X - X * X - (lam : ℂ) • (X * Si * (S - X)) := by
    have e1 : Si * ((lam : ℂ) • S - S * S) * Si = (lam : ℂ) • Si - 1 := by
      rw [mul_sub, Matrix.mul_smul, ← mul_assoc, hS2, one_mul, sub_mul,
        Matrix.smul_mul, one_mul, hS1]
    have e2 : X * Si * (S - X) = X - X * Si * X := by
      rw [mul_sub, mul_assoc X Si S, hS2, mul_one]
    rw [show X * Si * ((lam : ℂ) • S - S * S) * (Si * X) = X * (Si * ((lam : ℂ) • S - S * S) * Si) * X by
      simp only [mul_assoc], e1, e2]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_sub]; abel
  have hRa : ((lam : ℂ) • A - A * A - (lam : ℂ) • (A * Si * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same (Si * A)
    rwa [conjTranspose_mul, hSih, hAh, ra A, show S - A = B by dsimp [S]; abel] at t
  have hRb : ((lam : ℂ) • B - B * B - (lam : ℂ) • (A * Si * B)).PosSemidef := by
    have t := hT.conjTranspose_mul_mul_same (Si * B)
    rwa [conjTranspose_mul, hSih, hBh, ra B, show S - B = A by dsimp [S]; abel, ← hW] at t
  let K : M n := Uᴴ * A * U + B
  have hKp : K.PosSemidef := (hA.posSemidef.conjTranspose_mul_mul_same U).add hB.posSemidef
  have hKbound : ((lam : ℂ) • (1 : M n) - K).PosSemidef := by
    have hH' : B * Uᴴ * A = A * U * B := by
      have := hH.eq; rwa [conjTranspose_mul, conjTranspose_mul, hAh, hBh, ← mul_assoc] at this
    have hMM : ((lam : ℂ) • K - K * K).PosSemidef := by
      have hid : (lam : ℂ) • K - K * K =
          Uᴴ * ((lam : ℂ) • A - A * A - (lam : ℂ) • (A * Si * B)) * U +
          ((lam : ℂ) • B - B * B - (lam : ℂ) • (A * Si * B)) +
          (1 / 2 : ℂ) • ((Uᴴ - 1) * ((lam : ℂ) • (A * Si * B) + A * U * B) * (U - 1) +
            (Uᴴ + 1) * ((lam : ℂ) • (A * Si * B) - A * U * B) * (U + 1)) := by
        have hDD : (Uᴴ * A * U) * (Uᴴ * A * U) = Uᴴ * (A * A) * U := by
          simp only [mul_assoc]; rw [← mul_assoc U Uᴴ, hU2, one_mul]
        have hDB : (Uᴴ * A * U) * B + B * (Uᴴ * A * U) = Uᴴ * (A * U * B) + (A * U * B) * U := by
          rw [show B * (Uᴴ * A * U) = A * U * B * U by rw [← hH']; simp only [mul_assoc]]
          simp only [mul_assoc]
        have e0 : (lam : ℂ) • K - K * K = (lam : ℂ) • (Uᴴ * A * U) + (lam : ℂ) • B -
            (Uᴴ * A * U) * (Uᴴ * A * U) - ((Uᴴ * A * U) * B + B * (Uᴴ * A * U)) - B * B := by
          dsimp [K]; simp only [mul_add, add_mul, smul_add]; abel
        rw [e0, hDD, hDB]
        simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, mul_one, one_mul, mul_assoc]; module
      rw [hid]
      have t2 := hp.conjTranspose_mul_mul_same (U - 1); rw [conjTranspose_sub, conjTranspose_one] at t2
      have t3 := hm.conjTranspose_mul_mul_same (U + 1); rw [conjTranspose_add, conjTranspose_one] at t3
      exact ((hRa.conjTranspose_mul_mul_same U).add hRb).add
        ((t2.add t3).smul (by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]; exact Complex.zero_le_real.mpr (by norm_num)))
    apply psd_of_smul hlam
    have hNh : ((lam : ℂ) • (1 : M n) - K)ᴴ = (lam : ℂ) • (1 : M n) - K := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hKp.isHermitian.eq]; simp
    have hid8 : (lam : ℂ) • ((lam : ℂ) • (1 : M n) - K) =
        ((lam : ℂ) • K - K * K) + ((lam : ℂ) • (1 : M n) - K) * ((lam : ℂ) • (1 : M n) - K) := by
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        one_mul, smul_sub]; module
    rw [hid8]
    have t := posSemidef_conjTranspose_mul_self ((lam : ℂ) • (1 : M n) - K)
    rw [hNh] at t; exact hMM.add t
  rw [IsSelfAdjoint.spectralRadius_eq_nnnorm (a:=K) hKp.1,
    IsSelfAdjoint.spectralRadius_eq_nnnorm (a:=A+B) hSpd.1, ENNReal.coe_le_coe]
  change ‖K‖ ≤ lam
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ hlam.le hKp.nonneg, hmap]
  exact sub_nonneg.mp hKbound.nonneg
