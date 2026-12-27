import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H3.R1.H2.R1.H1.lean#L1-L947
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d253d0d38264fbdc117f47904f15683c54f59/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c5324b196306fdeb428b13551b30df65ba7917c/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H2.lean

namespace OMA.P_HasseWeil_QuadTwistOp

section PartUp
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
noncomputable section
namespace HasseWeilUp

abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable {p N : ℕ} [NeZero p]

def Dq (i : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (i.val : ℚ); 0, (p : ℚ)]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def D (i : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Dq i)

lemma matrixD (i : Fin p) : (D i).val = !![1, (i.val : ℝ); 0, (p : ℝ)] := by
  ext a b
  rw [D, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (i.val : ℚ); 0, (p : ℚ)] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detD (i : Fin p) : ((D i).det.val : ℝ) = (p : ℝ) := by
  change (D i).val.det = _
  rw [matrixD]
  simp [Matrix.det_fin_two]

lemma actD (i : Fin p) (z : ℍ) : ((D i • z : ℍ) : ℂ) = ((z : ℂ) + i.val) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixD]

lemma slashD (f : ℍ → ℂ) (i : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] D i) z = f (D i • z) / p := by
  have hd : 0 < (D i).det.val := by rw [detD]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixD, Nat.cast_pos, NeZero.pos p]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

def U (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ := ∑ i : Fin p, f ∣[(2 : ℤ)] D i

lemma zero [NeZero N] (f : CuspForm (G N) 2) {c : OnePoint ℝ} (hc : IsCusp c (G N)) :
    c.IsZeroAt (U p f) 2 := by
  have aux (i : Fin p) : c.IsZeroAt ((f : ℍ → ℂ) ∣[(2 : ℤ)] D i) 2 := by
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Dq i • x, OnePoint.map_smul (Rat.castHom ℝ) (Dq i) x⟩
  unfold U
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G N) 2) hc
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux i).add ih

lemma permute (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hpN : p ∣ N) :
    ∃ e : Fin p → Fin p, Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, D i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * D (e i) := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  have hc' : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr <|
      dvd_trans (by exact_mod_cast hpN : (p : ℤ) ∣ (N : ℤ))
        ((ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc)
  have had : (a : ZMod p) * d = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hc'] using h
  let e : Fin p → Fin p := fun i =>
    ⟨(((b : ZMod p) + i.val * d) * d).val, ZMod.val_lt _⟩
  have he (i : Fin p) : ((e i).val : ZMod p) = ((b : ZMod p) + i.val * d) * d :=
    ZMod.natCast_zmod_val _
  have hrel (i : Fin p) : (a : ZMod p) * (e i).val = b + (i.val : ZMod p) * d := by
    rw [he, mul_left_comm, had, mul_one]
  refine ⟨e, Finite.injective_iff_bijective.mp ?_, ?_⟩
  · intro i j hij
    have h := hrel i
    rw [hij, hrel j] at h
    have h' := congrArg (fun x : ZMod p => (a : ZMod p) * x) (add_left_cancel h)
    have heq : (j.val : ZMod p) = i.val := by
      rwa [mul_left_comm, had, mul_one, mul_left_comm, had, mul_one] at h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq.symm) i.isLt j.isLt)
  · intro i
    let x : ℤ := i.val
    let y : ℤ := (e i).val
    have divis : (p : ℤ) ∣ b + x*d - (a+x*c)*y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [x, y, hc', hrel]
    obtain ⟨t, ht⟩ := divis
    let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
      simp [Matrix.det_fin_two]
      linear_combination hd + c * ht⟩
    have hB : B ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change (((p : ℤ) * c : ℤ) : ZMod N) = 0
      simp [hc]
    refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
    have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
    dsimp [x, y, a, b, c, d] at ht'
    push_cast at ht'
    apply GeneralLinearGroup.ext
    intro r s
    simp only [GeneralLinearGroup.coe_mul, matrixD, Matrix.mul_apply, Fin.sum_univ_two]
    have cast (C : SL(2, ℤ)) (u v : Fin 2) :
        (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
    simp only [cast]
    fin_cases r <;> fin_cases s <;> simp [B, a,c,d,x,y] <;>
      first | ring1 | linear_combination ht'

lemma invariant (f : CuspForm (G N) 2) (hpN : p ∣ N) (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (U p f) ∣[(2 : ℤ)] γ = U p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute A hA hpN
  unfold U
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def up [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) : CuspForm (G N) 2 where
  toFun := U p f
  slash_action_eq' := invariant f hpN
  holo' := MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun i _ => (CuspFormClass.holo f).slash 2 (D i))
  zero_at_cusps' hc := zero f hc

open Function.Periodic

lemma q_act (i : Fin p) (z : ℍ) :
    qParam 1 ((D i • z : ℍ) : ℂ) = qParam 1 ((z : ℂ) / p) *
      Complex.exp (2 * Real.pi * Complex.I / p) ^ i.val := by
  rw [← Complex.exp_nat_mul]
  simp only [qParam, actD, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma q_pow (z : ℍ) : qParam 1 ((z : ℂ) / p) ^ p = qParam 1 z := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  field_simp

lemma sum_q (z : ℍ) (m : ℕ) (a : ℂ) :
    (∑ i : Fin p, a * qParam 1 ((D i • z : ℍ) : ℂ) ^ m / p) =
      if p ∣ m then a * qParam 1 ((z : ℂ) / p) ^ m else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have pow (i : Fin p) : qParam 1 ((D i • z : ℍ) : ℂ) ^ m =
      qParam 1 ((z : ℂ) / p) ^ m * (ζ ^ m) ^ i.val := by
    rw [q_act, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [pow, ← mul_assoc]
  rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m)^i)]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd m).mp h), ← pow_mul, Nat.mul_comm, pow_mul,
      hζ.pow_eq_one]
    simp

lemma coeff [NeZero N] (f : CuspForm (G N) 2) (hpN : p ∣ N) (n : ℕ) :
    (qExpansion 1 (up f hpN)).coeff n = (qExpansion 1 f).coeff (p*n) := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun n => (qExpansion 1 f).coeff (p*n))
    (f := up f hpN) (by norm_num : (0 : ℝ) < 1) period _ n
  intro z
  have S := hasSum_sum (s := Finset.univ) (fun (i : Fin p) _ =>
    (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (D i • z)).div_const (p : ℂ))
  simp_rw [sum_q] at S
  have hi : Function.Injective (fun m : ℕ => p*m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  have S' := (hi.hasSum_iff (f := fun m : ℕ => if p ∣ m then
    (qExpansion 1 f).coeff m * qParam 1 ((z : ℂ) / p) ^ m else 0)
    (by intro m hm; exact if_neg (fun h => hm (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)))).mpr S
  change HasSum _ ((U p f) z)
  simp only [U, Finset.sum_apply, slashD]
  simpa only [Function.comp_def, dvd_mul_right, if_true, pow_mul, q_pow, smul_eq_mul] using S'

end HasseWeilUp
end
end PartUp

section LiftPrime
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp
noncomputable section
namespace WeakModularity
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]

def Vq (p : ℕ) [NeZero p] : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℚ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

def V (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Vq p)

lemma matrixV (p : ℕ) [NeZero p] : (V p).val = !![(p : ℝ), 0; 0, 1] := by
  ext a b
  rw [V, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![(p : ℚ), 0; 0, 1] a b) = _
  fin_cases a <;> fin_cases b <;> simp

lemma detV (p : ℕ) [NeZero p] : ((V p).det.val : ℝ) = (p : ℝ) := by
  change (V p).val.det = _
  rw [matrixV]
  simp [Matrix.det_fin_two]

lemma actV (p : ℕ) [NeZero p] (z : ℍ) : ((V p • z : ℍ) : ℂ) = p * (z : ℂ) := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixV]

lemma slashV (p : ℕ) [NeZero p] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] V p) z = f (V p • z) * p := by
  have hd : 0 < (V p).det.val := by rw [detV]; exact_mod_cast NeZero.pos p
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixV, Nat.cast_pos, NeZero.pos p]

omit [NeZero N] in
lemma conjV (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p*N)) :
    ∃ B ∈ G N, V p * Matrix.SpecialLinearGroup.mapGL ℝ A = B * V p := by
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod (p*N)) = 0 := Gamma0_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c (p*N)).mp hc
  push_cast at ht
  let B : SL(2, ℤ) := ⟨!![a, p * b; N * t, d], by
    simp [Matrix.det_fin_two]
    rw [ht] at hd
    linear_combination hd⟩
  have hB : B ∈ Gamma0 N := by
    rw [Gamma0_mem]
    change (((N : ℤ) * t : ℤ) : ZMod N) = 0
    simp
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  dsimp [c] at ht'
  push_cast at ht'
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixV, Matrix.mul_apply, Fin.sum_univ_two]
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  simp only [cast]
  fin_cases r <;> fin_cases s <;> simp [B,a,b,d,ht'] <;> ring

def old (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    apply SlashInvariantFormClass.slash_action_eq f
    refine ⟨A, Gamma0_mem.mpr ?_, rfl⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
      ((show (N : ℤ) ∣ ((p*N : ℕ) : ℤ) by simp).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (p*N)).mp (Gamma0_mem.mp hA)))
  holo' := CuspFormClass.holo f
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

def shifted (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 where
  toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] V p
  slash_action_eq' := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨B,hB,e⟩ := conjV A hA
    rw [← SlashAction.slash_mul, e, SlashAction.slash_mul,
      SlashInvariantFormClass.slash_action_eq f B hB]
  holo' := (CuspFormClass.holo f).slash 2 (V p)
  zero_at_cusps' := by
    intro c hc
    apply OnePoint.IsZeroAt.smul_iff.mp
    apply CuspFormClass.zero_at_cusps
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    exact ⟨Vq p • x, OnePoint.map_smul (Rat.castHom ℝ) (Vq p) x⟩

lemma shifted_coeff (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) (m : ℕ) :
    (qExpansion 1 (shifted p f)).coeff m =
    if p ∣ m then (qExpansion 1 f).coeff (m/p) * p else 0 := by
  have period : (1 : ℝ) ∈ (G N).strictPeriods := by simp [G]
  have period' : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun n => if p ∣ n then (qExpansion 1 f).coeff (n/p) * p else 0)
    (f := shifted p f) (by norm_num : (0 : ℝ) < 1) period' _ m
  intro z
  have hi : Function.Injective (fun n : ℕ => p*n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff (by
    intro n hn
    have h : ¬ p ∣ n := fun h => hn (by obtain ⟨k,rfl⟩ := h; exact ⟨k,rfl⟩)
    simp [h])).mp
  have hq : qParam 1 ((V p • z : ℍ) : ℂ) = qParam 1 z ^ p := by
    simp only [qParam, actV, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  change HasSum _ (((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) z)
  rw [slashV]
  simpa only [Function.comp_def, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (NeZero.pos p),
    pow_mul, hq, smul_eq_mul, mul_right_comm _ (p : ℂ)] using
      (ModularForm.hasSum_qExpansion f (by norm_num : (0 : ℝ) < 1) period (V p • z)).mul_right (p : ℂ)

end WeakModularity
end
end LiftPrime

section GoodCosetsSec
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup HasseWeilUp
noncomputable section
namespace GoodCosets
open scoped Classical
variable {p N : ℕ} [NeZero p]

def E (p : ℕ) [NeZero p] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two, NeZero.ne p])

lemma matrixE (p : ℕ) [NeZero p] : (E p).val = !![(p : ℝ), 0; 0, 1] := rfl

def Dext : Option (Fin p) → GL (Fin 2) ℝ
  | some i => D i
  | none => E p

section Slopes
variable [Fact p.Prime]

private def slope (x y : ZMod p) : Option (Fin p) :=
  if x = 0 then none else some ⟨(y / x).val, ZMod.val_lt _⟩

private lemma slope_none {x y : ZMod p} (h : slope x y = none) : x = 0 := by
  by_contra hn
  simp [slope, hn] at h

private lemma slope_some {x y : ZMod p} {j : Fin p} (h : slope x y = some j) :
    y = x * j.val := by
  by_cases hn : x = 0
  · simp [slope, hn] at h
  · simp only [slope, if_neg hn, Option.some.injEq] at h
    subst j
    rw [ZMod.natCast_zmod_val]
    field_simp

private lemma cross {x y z w : ZMod p} (h : slope x y = slope z w) :
    x * w - y * z = 0 := by
  cases hj : slope z w with
  | none => rw [slope_none (h.trans hj), slope_none hj]; ring
  | some j => rw [slope_some (h.trans hj), slope_some hj]; ring

private lemma inj (a b c d : ZMod p) (hd : a*d-b*c=1) :
    Function.Injective (fun i : Option (Fin p) => match i with
      | none => slope c d
      | some k => slope (a + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)) := by
  have neq (i : Fin p) : slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) ≠ slope c d := by
    intro h
    have h' := cross h
    have : (1 : ZMod p) = 0 := by linear_combination h' - hd
    exact one_ne_zero this
  intro i j
  cases i <;> cases j
  · simp
  · intro h; exact (neq _ h.symm).elim
  · intro h; exact (neq _ h).elim
  · rename_i i j
    change slope (a + (i.val : ZMod p)*c) (b + (i.val : ZMod p)*d) =
      slope (a + (j.val : ZMod p)*c) (b + (j.val : ZMod p)*d) → _
    intro h
    have h' := cross h
    have eq : (i.val : ZMod p) = j.val := by
      linear_combination ((j.val : ZMod p) - i.val) * hd - h'
    exact congrArg some (Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) i.isLt j.isLt))

end Slopes

theorem permute_good (A : SL(2, ℤ)) (hA : A ∈ Gamma0 N) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ e : Option (Fin p) → Option (Fin p), Function.Bijective e ∧ ∀ i,
      ∃ B ∈ G N, Dext i * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Dext (e i) := by
  let : Fact p.Prime := ⟨hp⟩
  let a : ℤ := A 0 0
  let b : ℤ := A 0 1
  let c : ℤ := A 1 0
  let d : ℤ := A 1 1
  have hd : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c : ZMod N) = 0 := Gamma0_mem.mp hA
  let e : Option (Fin p) → Option (Fin p) := fun i => match i with
    | none => slope (c : ZMod p) d
    | some k => slope ((a : ZMod p) + (k.val : ZMod p)*c) (b + (k.val : ZMod p)*d)
  have detp : (a : ZMod p) * d - b * c = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hd
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  refine ⟨e, Finite.injective_iff_bijective.mp (inj (p := p) a b c d detp), ?_⟩
  intro i
  cases hi : e i with
  | none =>
    cases i with
    | none =>
      change slope (c : ZMod p) d = none at hi
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (slope_none hi)
      have tn : (N : ℤ) ∣ t := by
        have hcop : IsCoprime (N : ℤ) (p : ℤ) :=
          (hp.coprime_iff_not_dvd.mpr hpN).symm.isCoprime
        apply hcop.dvd_of_dvd_mul_left
        rw [← ht]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd c N).mp hc
      let B : SL(2, ℤ) := ⟨!![a, p*b; t, d], by
        simp [Matrix.det_fin_two]
        linear_combination hd + b * ht⟩
      have hB : B ∈ Gamma0 N := by
        apply Gamma0_mem.mpr
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mpr tn
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,d] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = none at hi
      have divis : (p : ℤ) ∣ a + x*c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x] using slope_none hi
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![t, b+x*d; c, p*d], by
        simp [Matrix.det_fin_two]
        linear_combination hd - d * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,a,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,b,c,d,x] <;> first | ring1 | linear_combination ht'
  | some j =>
    let y : ℤ := j.val
    cases i with
    | none =>
      change slope (c : ZMod p) d = some j at hi
      have divis : (p : ℤ) ∣ d-c*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![p*a, b-a*y; c, t], by
        simp [Matrix.det_fin_two]
        linear_combination hd - a * ht⟩
      have hB : B ∈ Gamma0 N := Gamma0_mem.mpr hc
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [y,d,c] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixE, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,b,c,y] <;> first | ring1 | linear_combination ht'
    | some i =>
      let x : ℤ := i.val
      change slope ((a : ZMod p) + (i.val : ZMod p)*(c : ZMod p)) ((b : ZMod p) + (i.val : ZMod p)*(d : ZMod p)) = some j at hi
      have divis : (p : ℤ) ∣ b+x*d - (a+x*c)*y := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [x,y] using sub_eq_zero.mpr (slope_some hi)
      obtain ⟨t, ht⟩ := divis
      let B : SL(2, ℤ) := ⟨!![a+x*c, t; (p : ℤ)*c, d-c*y], by
        simp [Matrix.det_fin_two]
        linear_combination hd + c * ht⟩
      have hB : B ∈ Gamma0 N := by
        rw [Gamma0_mem]
        change (((p : ℤ) * c : ℤ) : ZMod N) = 0
        simp [hc]
      refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
      have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
      dsimp [x,y,a,b,c,d] at ht'
      push_cast at ht'
      apply GeneralLinearGroup.ext
      intro r s
      simp only [GeneralLinearGroup.coe_mul, Dext, matrixD, Matrix.mul_apply, Fin.sum_univ_two, cast]
      fin_cases r <;> fin_cases s <;> simp [B,a,c,d,x,y] <;> first | ring1 | linear_combination ht'

end GoodCosets
end
end GoodCosetsSec

section HasseHeckeSec
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp GoodCosets WeakModularity
noncomputable section
namespace HasseHecke
open scoped Classical
variable {N p : ℕ} [NeZero N] [NeZero p]

lemma E_eq_V (p : ℕ) [NeZero p] : E p = V p := by
  apply GeneralLinearGroup.ext
  intro i j
  rw [matrixE, matrixV]

def slashSum (p : ℕ) [NeZero p] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (Fin p), f ∣[(2 : ℤ)] Dext i

omit [NeZero N] in
lemma invariant (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G N) :
    (slashSum p f) ∣[(2 : ℤ)] γ = slashSum p f := by
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, h⟩ := permute_good A hA hp hpN
  unfold slashSum
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro i _
  obtain ⟨B, hB, hAB⟩ := h i
  rw [← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f B hB]

def raised (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) : CuspForm (G (p*N)) 2 :=
  shifted p f + up (old p f) (dvd_mul_right p N)

lemma action (p : ℕ) [NeZero p] (f : CuspForm (G N) 2) :
    (raised p f : ℍ → ℂ) = slashSum p f := by
  unfold slashSum
  rw [Fintype.sum_option]
  simp only [Dext, E_eq_V]
  rfl

def hecke (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) : CuspForm (G N) 2 where
  toFun := raised p f
  slash_action_eq' := by
    intro γ hγ
    rw [action]
    exact invariant f hp hpN γ hγ
  holo' := CuspFormClass.holo (raised p f)
  zero_at_cusps' := by
    intro c hc
    apply CuspFormClass.zero_at_cusps (raised p f)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

lemma coeff (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ) :
    (qExpansion 1 (hecke f hp hpN)).coeff n = (qExpansion 1 f).coeff (p*n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  have period : (1 : ℝ) ∈ (G (p*N)).strictPeriods := by simp [G]
  change (qExpansion 1 (raised p f)).coeff n = _
  rw [raised, FunLike.coe_add, ModularForm.qExpansion_add one_pos period, map_add,
    shifted_coeff, HasseWeilUp.coeff]
  rw [add_comm, mul_comm _ (p : ℂ)]
  rfl

lemma hecke_apply (f : CuspForm (G N) 2) (hp : p.Prime) (hpN : ¬ p ∣ N) (z : ℍ) :
    hecke f hp hpN z = (p : ℂ) * f (ofComplex ((p : ℂ) * (z : ℂ))) +
      (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))) := by
  have hVz : V p • z = ofComplex ((p : ℂ) * (z : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [actV]
    have him : 0 < ((p : ℂ) * (z : ℂ)).im := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
      simpa [Complex.mul_im] using mul_pos hp_pos z.im_pos
    exact (congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)).symm
  have hDz (i : Fin p) : D i • z = ofComplex (((z : ℂ) + (i.val : ℂ)) / (p : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [actD]
    have him : 0 < (((z : ℂ) + (i.val : ℂ)) / (p : ℂ)).im := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
      rw [div_eq_mul_inv, Complex.mul_im]
      simp [Complex.inv_im, Complex.inv_re, Complex.normSq_natCast]
      exact div_pos z.im_pos hp_pos
    exact (congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)).symm
  change (raised p f) z = _
  rw [raised, _root_.add_apply]
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] V p) z + (HasseWeilUp.U p (old p f)) z = _
  rw [slashV, mul_comm _ (p : ℂ), hVz]
  congr 1
  simp only [HasseWeilUp.U, Finset.sum_apply, slashD]
  rw [← Finset.sum_div, div_eq_inv_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ))))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change f (D i • z) = _
  rw [hDz i]

end HasseHecke
end
end HasseHeckeSec

section QuadTwistSec
open scoped MatrixGroups UpperHalfPlane ModularForm Classical
open Matrix UpperHalfPlane CongruenceSubgroup Function.Periodic
open HasseWeilUp WeakModularity HasseHecke
noncomputable section
namespace HasseTwist

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

private lemma neZero_of_fact_prime (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

def Tq (p : ℕ) [NeZero p] (a : Fin p) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, (a.val : ℚ) / (p : ℚ); 0, 1]
    (by simp [Matrix.det_fin_two])

def Tmat (p : ℕ) [NeZero p] (a : Fin p) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (Tq p a)

lemma matrixT (p : ℕ) [NeZero p] (a : Fin p) :
    (Tmat p a).val = !![1, (a.val : ℝ) / (p : ℝ); 0, 1] := by
  ext r s
  rw [Tmat, GeneralLinearGroup.map_apply]
  change Rat.castHom ℝ (!![1, (a.val : ℚ) / (p : ℚ); 0, 1] r s) = _
  fin_cases r <;> fin_cases s <;> simp

lemma detT (p : ℕ) [NeZero p] (a : Fin p) : ((Tmat p a).det.val : ℝ) = 1 := by
  change (Tmat p a).val.det = _
  rw [matrixT]
  simp [Matrix.det_fin_two]

lemma actT (p : ℕ) [NeZero p] (a : Fin p) (z : ℍ) :
    ((Tmat p a • z : ℍ) : ℂ) = (z : ℂ) + (a.val : ℂ) / (p : ℂ) := by
  have hd : 0 < (Tmat p a).det.val := by rw [detT]; norm_num
  rw [coe_smul_of_det_pos hd]
  simp [num, denom, matrixT]

lemma slashT (p : ℕ) [NeZero p] (f : ℍ → ℂ) (a : Fin p) (z : ℍ) :
    (f ∣[(2 : ℤ)] Tmat p a) z = f (Tmat p a • z) := by
  have hd : 0 < (Tmat p a).det.val := by rw [detT]; norm_num
  rw [ModularForm.slash_def]
  simp [σ, denom, matrixT]

def twistFun (p : ℕ) [Fact p.Prime] (g : ℍ → ℂ) : ℍ → ℂ :=
  have : NeZero p := neZero_of_fact_prime p
  ∑ a : Fin p, (legendreSym p (a.val : ℤ) : ℂ) • (g ∣[(2 : ℤ)] Tmat p a)

private lemma legendreSym_eq_of_zmod_eq (p : ℕ) [Fact p.Prime] {x y : ℤ}
    (h : (x : ZMod p) = (y : ZMod p)) : legendreSym p x = legendreSym p y := by
  have hd : (p : ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp (by simp [h])
  have hmod : x % p = y % p := (Int.modEq_iff_dvd.mpr hd).symm
  rw [legendreSym.mod p x, legendreSym.mod p y, hmod]

lemma twist_permute (m p : ℕ) [Fact p.Prime] (A : SL(2, ℤ)) (hA : A ∈ Gamma0 (p ^ 2 * m)) :
    have : NeZero p := neZero_of_fact_prime p
    ∃ e : Fin p → Fin p, Function.Bijective e ∧
      (∀ a : Fin p, legendreSym p ((e a).val : ℤ) = legendreSym p (a.val : ℤ)) ∧
      ∀ a : Fin p, ∃ B ∈ G (p * m),
        Tmat p a * Matrix.SpecialLinearGroup.mapGL ℝ A = B * Tmat p (e a) := by
  have : NeZero p := neZero_of_fact_prime p
  have hp : p.Prime := Fact.out
  let a₀ : ℤ := A 0 0
  let b₀ : ℤ := A 0 1
  let c₀ : ℤ := A 1 0
  let d₀ : ℤ := A 1 1
  have hd : a₀ * d₀ - b₀ * c₀ = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have hc : (c₀ : ZMod (p ^ 2 * m)) = 0 := Gamma0_mem.mp hA
  have hcp2m : ((p ^ 2 * m : ℕ) : ℤ) ∣ c₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd c₀ (p ^ 2 * m)).mp hc
  have hcp2 : ((p : ℤ) ^ 2) ∣ c₀ := dvd_trans (by push_cast; exact dvd_mul_right _ _) hcp2m
  have hcpm : ((p * m : ℕ) : ℤ) ∣ c₀ := by
    refine dvd_trans ?_ hcp2m
    exact_mod_cast (show p * m ∣ p ^ 2 * m by rw [sq, mul_assoc]; exact dvd_mul_left _ _)
  obtain ⟨c₁, hc₁⟩ := hcp2
  have hcp : (c₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c₀ p).mpr
    (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) ⟨c₁, hc₁⟩)
  have had : (a₀ : ZMod p) * (d₀ : ZMod p) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod p)) hd
    simpa [hcp] using h
  have hd₀_ne : (d₀ : ZMod p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at had; exact zero_ne_one had
  let e : Fin p → Fin p := fun a => ⟨((a.val : ZMod p) * (d₀ : ZMod p) ^ 2).val, ZMod.val_lt _⟩
  have he (a : Fin p) : ((e a).val : ZMod p) = (a.val : ZMod p) * (d₀ : ZMod p) ^ 2 :=
    ZMod.natCast_zmod_val _
  have he_bij : Function.Bijective e := by
    refine Finite.injective_iff_bijective.mp ?_
    intro i j hij
    have h := congrArg (fun k : Fin p => (k.val : ZMod p)) hij
    rw [he i, he j] at h
    have h' := congrArg (fun x : ZMod p => x * (a₀ : ZMod p) ^ 2) h
    have had2 : (d₀ : ZMod p) ^ 2 * (a₀ : ZMod p) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, had, one_pow]
    have hmod : (i.val : ZMod p) = (j.val : ZMod p) := by
      simpa only [mul_assoc, had2, mul_one] using h'
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod) i.isLt j.isLt)
  have hleg (a : Fin p) : legendreSym p ((e a).val : ℤ) = legendreSym p (a.val : ℤ) := by
    have hcast : (((e a).val : ℤ) : ZMod p) = ((a.val * d₀ ^ 2 : ℤ) : ZMod p) := by
      push_cast; exact he a
    rw [legendreSym_eq_of_zmod_eq p hcast, legendreSym.mul, sq, legendreSym.mul, ← sq,
      legendreSym.sq_one p hd₀_ne, mul_one]
  refine ⟨e, he_bij, hleg, ?_⟩
  intro a
  let x : ℤ := a.val
  let y : ℤ := (e a).val
  have hdiv : (p : ℤ) ∣ x * d₀ - a₀ * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [x, y]
    rw [he a]
    have : (a₀ : ZMod p) * ((a.val : ZMod p) * (d₀ : ZMod p) ^ 2) =
        (a.val : ZMod p) * (d₀ : ZMod p) := by
      calc (a₀ : ZMod p) * ((a.val : ZMod p) * (d₀ : ZMod p) ^ 2)
          = (a.val : ZMod p) * (((a₀ : ZMod p) * (d₀ : ZMod p)) * (d₀ : ZMod p)) := by ring
        _ = (a.val : ZMod p) * (d₀ : ZMod p) := by rw [had, one_mul]
    rw [this, sub_self]
  obtain ⟨t, ht⟩ := hdiv
  let B : SL(2, ℤ) := ⟨!![a₀ + x * (p : ℤ) * c₁, b₀ + t - x * y * c₁; c₀, d₀ - y * (p : ℤ) * c₁], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination hd + (p : ℤ) * c₁ * ht + (x * y * c₁ - t) * hc₁⟩
  have hB : B ∈ Gamma0 (p * m) := by
    rw [Gamma0_mem]
    change (c₀ : ZMod (p * m)) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd c₀ (p * m)).mpr hcpm
  refine ⟨_, ⟨B, hB, rfl⟩, ?_⟩
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have htR : (x : ℝ) * (d₀ : ℝ) - (a₀ : ℝ) * (y : ℝ) = (p : ℝ) * (t : ℝ) := by exact_mod_cast ht
  have hc₁R : (c₀ : ℝ) = (p : ℝ) ^ 2 * (c₁ : ℝ) := by exact_mod_cast hc₁
  have cast (C : SL(2, ℤ)) (u v : Fin 2) :
      (Matrix.SpecialLinearGroup.mapGL ℝ C).val u v = (C u v : ℝ) := rfl
  apply GeneralLinearGroup.ext
  intro r s
  simp only [GeneralLinearGroup.coe_mul, matrixT, Matrix.mul_apply, Fin.sum_univ_two, cast]
  fin_cases r <;> fin_cases s <;>
    simp [B, a₀, b₀, c₀, d₀, x, y]
  · field_simp [hpR]; linear_combination (a.val : ℝ) * hc₁R
  · field_simp [hpR]; linear_combination htR
  · field_simp [hpR]; linear_combination -(e a).val * hc₁R

lemma twist_invariant (m p : ℕ) [Fact p.Prime] (g : CuspForm (G (p * m)) 2)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ G (p ^ 2 * m)) :
    (twistFun p g) ∣[(2 : ℤ)] γ = twistFun p g := by
  have : NeZero p := neZero_of_fact_prime p
  obtain ⟨A, hA, rfl⟩ := hγ
  obtain ⟨e, he, hleg, hB⟩ := twist_permute m p A hA
  unfold twistFun
  rw [SlashAction.sum_slash]
  apply Finset.sum_bijective e he (by simp)
  intro a _
  obtain ⟨B, hBm, hAB⟩ := hB a
  rw [ModularForm.smul_slash, ← SlashAction.slash_mul, hAB, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq g B hBm, hleg a]
  have hσ : σ (Matrix.SpecialLinearGroup.mapGL ℝ A) (legendreSym p (a.val : ℤ) : ℂ) =
      (legendreSym p (a.val : ℤ) : ℂ) := by
    simp only [σ]; split_ifs <;> simp
  rw [hσ]

lemma twist_zero (m p : ℕ) [NeZero m] [Fact p.Prime] (g : CuspForm (G (p * m)) 2)
    {c : OnePoint ℝ} (hc : IsCusp c (G (p ^ 2 * m))) :
    c.IsZeroAt (twistFun p g) 2 := by
  have : NeZero p := neZero_of_fact_prime p
  have aux (a : Fin p) : c.IsZeroAt ((legendreSym p (a.val : ℤ) : ℂ) • ((g : ℍ → ℂ) ∣[(2 : ℤ)] Tmat p a)) 2 := by
    have h0 : c.IsZeroAt ((g : ℍ → ℂ) ∣[(2 : ℤ)] Tmat p a) 2 := by
      apply OnePoint.IsZeroAt.smul_iff.mp
      apply CuspFormClass.zero_at_cusps
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
      obtain ⟨x, rfl⟩ := hc
      exact ⟨Tq p a • x, OnePoint.map_smul (Rat.castHom ℝ) (Tq p a) x⟩
    intro γ hγ
    rw [ModularForm.smul_slash]
    have hσ : σ γ (legendreSym p (a.val : ℤ) : ℂ) = (legendreSym p (a.val : ℤ) : ℂ) := by
      simp only [σ]; split_ifs <;> simp
    rw [hσ]
    have ht := h0 γ hγ
    change Filter.Tendsto (fun z => (legendreSym p (a.val : ℤ) : ℂ) * (((g : ℍ → ℂ) ∣[(2 : ℤ)] Tmat p a) ∣[(2 : ℤ)] γ) z)
      UpperHalfPlane.atImInfty (nhds 0)
    simpa using ht.const_mul (legendreSym p (a.val : ℤ) : ℂ)
  unfold twistFun
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact CuspFormClass.zero_at_cusps (0 : CuspForm (G (p ^ 2 * m)) 2) hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux a).add ih

def twistCusp (m p : ℕ) [NeZero m] [Fact p.Prime] (g : CuspForm (G (p * m)) 2) :
    CuspForm (G (p ^ 2 * m)) 2 where
  toFun := twistFun p g
  slash_action_eq' := twist_invariant m p g
  holo' := by
    have : NeZero p := neZero_of_fact_prime p
    exact MDifferentiable.sum (t := (Finset.univ : Finset (Fin p))) (fun a _ =>
      ((CuspFormClass.holo g).slash 2 (Tmat p a)).const_smul _)
  zero_at_cusps' hc := twist_zero m p g hc

def twistLin (m p : ℕ) [NeZero m] [Fact p.Prime] :
    CuspForm (G (p * m)) 2 →ₗ[ℂ] CuspForm (G (p ^ 2 * m)) 2 where
  toFun := twistCusp m p
  map_add' g₁ g₂ := by
    have : NeZero p := neZero_of_fact_prime p
    ext z
    change (twistFun p (g₁ + g₂)) z = (twistFun p g₁) z + (twistFun p g₂) z
    simp only [twistFun, Finset.sum_apply, Pi.smul_apply, slashT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    change (legendreSym p (a.val : ℤ) : ℂ) * (g₁ (Tmat p a • z) + g₂ (Tmat p a • z)) =
      (legendreSym p (a.val : ℤ) : ℂ) * g₁ (Tmat p a • z) +
      (legendreSym p (a.val : ℤ) : ℂ) * g₂ (Tmat p a • z)
    ring
  map_smul' c g := by
    have : NeZero p := neZero_of_fact_prime p
    ext z
    change (twistFun p (c • g)) z = c * (twistFun p g) z
    simp only [twistFun, Finset.sum_apply, Pi.smul_apply, slashT, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by
      change (legendreSym p (a.val : ℤ) : ℂ) * (c * g (Tmat p a • z)) =
        c * ((legendreSym p (a.val : ℤ) : ℂ) * g (Tmat p a • z))
      ring)

def gaussSum (p : ℕ) [Fact p.Prime] (n : ℕ) : ℂ :=
  ∑ a : Fin p, (legendreSym p (a.val : ℤ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I / p) ^ (a.val * n)

lemma twist_coeff (m p : ℕ) [NeZero m] [Fact p.Prime] (g : CuspForm (G (p * m)) 2) (n : ℕ) :
    (qExpansion 1 (twistCusp m p g)).coeff n = gaussSum p n * (qExpansion 1 g).coeff n := by
  have : NeZero p := neZero_of_fact_prime p
  have period1 : (1 : ℝ) ∈ (G (p * m)).strictPeriods := by simp [G]
  have period2 : (1 : ℝ) ∈ (G (p ^ 2 * m)).strictPeriods := by simp [G]
  symm
  apply ModularFormClass.qExpansion_coeff_unique
    (c := fun k => gaussSum p k * (qExpansion 1 g).coeff k)
    (f := twistCusp m p g) (by norm_num : (0 : ℝ) < 1) period2 _ n
  intro z
  have hterm (a : Fin p) :
      HasSum (fun k => ((legendreSym p (a.val : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I / p) ^ (a.val * k)) *
        (qExpansion 1 g).coeff k * qParam 1 z ^ k)
        ((legendreSym p (a.val : ℤ) : ℂ) * g (Tmat p a • z)) := by
    have hq : qParam 1 ((Tmat p a • z : ℍ) : ℂ) =
        qParam 1 z * Complex.exp (2 * Real.pi * Complex.I / p) ^ a.val := by
      rw [← Complex.exp_nat_mul]
      simp only [qParam, actT, Complex.ofReal_one, div_one, ← Complex.exp_add]
      congr 1; ring
    have hs := (ModularForm.hasSum_qExpansion g (by norm_num : (0 : ℝ) < 1) period1 (Tmat p a • z)).mul_left
      (legendreSym p (a.val : ℤ) : ℂ)
    refine hs.congr_fun (fun k => ?_)
    simp only [hq, mul_pow, ← pow_mul]
    ring
  have hsum := hasSum_sum (s := Finset.univ) (fun (a : Fin p) _ => hterm a)
  change HasSum _ ((twistFun p g) z)
  simp only [twistFun, Finset.sum_apply, Pi.smul_apply, slashT, smul_eq_mul]
  refine hsum.congr_fun (fun k => ?_)
  simp only [gaussSum, Finset.sum_mul]

private lemma exp_pow_mod_p (p : ℕ) [Fact p.Prime] {u v : ℕ} (h : (u : ZMod p) = (v : ZMod p)) :
    Complex.exp (2 * Real.pi * Complex.I / p) ^ u =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ v := by
  have hp : p.Prime := Fact.out
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hmod : u % p = v % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have hpow (k : ℕ) : ζ ^ k = ζ ^ (k % p) := by
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hpow u, hpow v, hmod]

lemma gaussSum_mul (p : ℕ) [Fact p.Prime] {q : ℕ} (hq : ¬ p ∣ q) (n : ℕ) :
    gaussSum p (q * n) = (legendreSym p (q : ℤ) : ℂ) * gaussSum p n := by
  have hp : p.Prime := Fact.out
  have : NeZero p := neZero_of_fact_prime p
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0; exact hq ((ZMod.natCast_eq_zero_iff q p).mp h0)
  have hqsq : (legendreSym p (q : ℤ) : ℂ) * (legendreSym p (q : ℤ) : ℂ) = 1 := by
    have h1 : legendreSym p (q : ℤ) * legendreSym p (q : ℤ) = 1 := by
      rw [← sq]; exact legendreSym.sq_one p (by exact_mod_cast hq0)
    exact_mod_cast h1
  let e : Fin p → Fin p := fun a => ⟨((a.val : ZMod p) * (q : ZMod p)).val, ZMod.val_lt _⟩
  have he (a : Fin p) : ((e a).val : ZMod p) = (a.val : ZMod p) * (q : ZMod p) :=
    ZMod.natCast_zmod_val _
  have he_bij : Function.Bijective e := by
    refine Finite.injective_iff_bijective.mp ?_
    intro i j hij
    have h := congrArg (fun k : Fin p => (k.val : ZMod p)) hij
    rw [he i, he j] at h
    have hmod : (i.val : ZMod p) = (j.val : ZMod p) := mul_right_cancel₀ hq0 h
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod) i.isLt j.isLt)
  have hreindex : gaussSum p n = (legendreSym p (q : ℤ) : ℂ) * gaussSum p (q * n) := by
    unfold gaussSum
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bijective e he_bij (by simp) (fun a _ => ?_)
    have hleg : legendreSym p ((e a).val : ℤ) = legendreSym p (a.val : ℤ) * legendreSym p (q : ℤ) := by
      have hc : (((e a).val : ℤ) : ZMod p) = ((a.val * q : ℤ) : ZMod p) := by
        push_cast; exact he a
      rw [legendreSym_eq_of_zmod_eq p hc, legendreSym.mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I / p) ^ ((e a).val * n) =
        Complex.exp (2 * Real.pi * Complex.I / p) ^ (a.val * (q * n)) := by
      apply exp_pow_mod_p p
      push_cast; rw [he a]; ring
    rw [hleg, hexp]
    push_cast; ring
  calc gaussSum p (q * n)
      = ((legendreSym p (q : ℤ) : ℂ) * (legendreSym p (q : ℤ) : ℂ)) * gaussSum p (q * n) := by
        rw [hqsq, one_mul]
    _ = (legendreSym p (q : ℤ) : ℂ) * gaussSum p n := by rw [mul_assoc, ← hreindex]

private lemma sum_legendreSym_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ) = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := neZero_of_fact_prime p
  have hneg1 : (-1 : (ZMod p)ˣ) ≠ (1 : (ZMod p)ˣ) := by
    intro h
    have hval : (-1 : ZMod p) = (1 : ZMod p) := congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  have hnot_inj : ¬ Function.Injective (fun x : (ZMod p)ˣ => x ^ 2) := by
    intro hinj
    exact hneg1 (hinj (by simp))
  have hnot_surj : ¬ Function.Surjective (fun x : (ZMod p)ˣ => x ^ 2) :=
    mt Finite.injective_iff_surjective.mpr hnot_inj
  have hex_rU : ∃ rU : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, x ^ 2 ≠ rU := by
    by_contra h
    apply hnot_surj
    intro y
    by_contra hy
    exact h ⟨y, fun x hx => hy ⟨x, hx⟩⟩
  obtain ⟨rU, hrU⟩ := hex_rU
  let r : ℤ := (rU : ZMod p).val
  have hr_cast : (r : ZMod p) = (rU : ZMod p) := by
    simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hr0 : (r : ZMod p) ≠ 0 := by rw [hr_cast]; exact rU.ne_zero
  have hr_nsq : ¬ IsSquare (r : ZMod p) := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hy; exact hr0 hy
    have heq : (Units.mk0 y hy0) ^ 2 = rU := by
      apply Units.ext
      simp only [sq, Units.val_mul, Units.val_mk0, ← hy, hr_cast]
    exact hrU (Units.mk0 y hy0) heq
  have hr : legendreSym p r = -1 := (legendreSym.eq_neg_one_iff p).mpr hr_nsq
  let e : Fin p → Fin p := fun u => ⟨((u.val : ZMod p) * (r : ZMod p)).val, ZMod.val_lt _⟩
  have he (u : Fin p) : ((e u).val : ZMod p) = (u.val : ZMod p) * (r : ZMod p) :=
    ZMod.natCast_zmod_val _
  have he_bij : Function.Bijective e := by
    refine Finite.injective_iff_bijective.mp ?_
    intro i j hij
    have h := congrArg (fun k : Fin p => (k.val : ZMod p)) hij
    rw [he i, he j] at h
    have hmod : (i.val : ZMod p) = (j.val : ZMod p) := mul_right_cancel₀ hr0 h
    exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod) i.isLt j.isLt)
  have hS : (∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ)) =
      -(∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bijective e he_bij (by simp) (fun u _ => ?_)
    have hc : (((e u).val : ℤ) : ZMod p) = ((u.val * r : ℤ) : ZMod p) := by
      push_cast; exact he u
    rw [legendreSym_eq_of_zmod_eq p hc, legendreSym.mul, hr]
    push_cast; ring
  have h2 : (2 : ℂ) * (∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ)) = 0 := by
    linear_combination hS
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma gaussSum_ne_zero (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {n : ℕ} (hn : ¬ p ∣ n) :
    gaussSum p n ≠ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := neZero_of_fact_prime p
  have hp2 : p ≠ 2 := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hstar_ζ : star ζ = ζ ^ (p - 1) := by
    have hconj : star ζ = Complex.exp (-(2 * Real.pi * Complex.I / p)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
      ring
    have hmul : star ζ * ζ = 1 := by
      rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hmul' : ζ ^ (p - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, hζ.pow_eq_one]
    have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
    exact mul_right_cancel₀ hζne (hmul.trans hmul'.symm)
  have hprod : gaussSum p n * star (gaussSum p n) = (p : ℂ) := by
    unfold gaussSum
    rw [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin p,
        (∑ a : Fin p, ((legendreSym p (a.val : ℤ) : ℂ) * ζ ^ (a.val * n)) *
          star ((legendreSym p (b.val : ℤ) : ℂ) * ζ ^ (b.val * n))) =
        if b.val ≠ 0 then
          ∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ) *
            ζ ^ ((((u.val : ZMod p) - 1) * (n : ZMod p)).val * b.val)
        else 0 := by
      intro b
      by_cases hb : b.val ≠ 0
      · rw [if_pos hb]
        have hb0 : (b.val : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ b.val := (ZMod.natCast_eq_zero_iff b.val p).mp h0
          have hle : p ≤ b.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd
          exact absurd b.isLt (not_lt.mpr hle)
        let e : Fin p → Fin p := fun u => ⟨((u.val : ZMod p) * (b.val : ZMod p)).val, ZMod.val_lt _⟩
        have he (u : Fin p) : ((e u).val : ZMod p) = (u.val : ZMod p) * (b.val : ZMod p) :=
          ZMod.natCast_zmod_val _
        have he_bij : Function.Bijective e := by
          refine Finite.injective_iff_bijective.mp ?_
          intro i j hij
          have h := congrArg (fun k : Fin p => (k.val : ZMod p)) hij
          rw [he i, he j] at h
          have hmod : (i.val : ZMod p) = (j.val : ZMod p) := mul_right_cancel₀ hb0 h
          exact Fin.val_injective (Nat.ModEq.eq_of_lt_of_lt
            ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod) i.isLt j.isLt)
        symm
        refine Finset.sum_bijective e he_bij (by simp) (fun u _ => ?_)
        rw [star_mul', star_pow, hstar_ζ, ← pow_mul]
        have hstar_leg : star (legendreSym p (b.val : ℤ) : ℂ) = (legendreSym p (b.val : ℤ) : ℂ) := by
          simp
        rw [hstar_leg]
        have hleg : legendreSym p ((e u).val : ℤ) * legendreSym p (b.val : ℤ) =
            legendreSym p (u.val : ℤ) := by
          have hc : (((e u).val : ℤ) : ZMod p) = ((u.val * b.val : ℤ) : ZMod p) := by
            push_cast; exact he u
          rw [legendreSym_eq_of_zmod_eq p hc, legendreSym.mul, mul_assoc, ← sq,
            legendreSym.sq_one p (by exact_mod_cast hb0), mul_one]
        have hexp : ζ ^ ((e u).val * n) * ζ ^ ((p - 1) * (b.val * n)) =
            ζ ^ ((((u.val : ZMod p) - 1) * (n : ZMod p)).val * b.val) := by
          rw [← pow_add]
          apply exp_pow_mod_p p
          push_cast
          rw [he u, ZMod.natCast_zmod_val]
          have hp_cast : ((p - 1 : ℕ) : ZMod p) = -1 := by
            rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [hp_cast]
          ring
        have hlegC : (legendreSym p ((e u).val : ℤ) : ℂ) * (legendreSym p (b.val : ℤ) : ℂ) =
            (legendreSym p (u.val : ℤ) : ℂ) := by exact_mod_cast hleg
        calc (legendreSym p (u.val : ℤ) : ℂ) * ζ ^ ((((u.val : ZMod p) - 1) * (n : ZMod p)).val * b.val)
            = ((legendreSym p ((e u).val : ℤ) : ℂ) * (legendreSym p (b.val : ℤ) : ℂ)) *
              (ζ ^ ((e u).val * n) * ζ ^ ((p - 1) * (b.val * n))) := by rw [hlegC, hexp]
          _ = (legendreSym p ((e u).val : ℤ) : ℂ) * ζ ^ ((e u).val * n) *
              ((legendreSym p (b.val : ℤ) : ℂ) * ζ ^ ((p - 1) * (b.val * n))) := by ring
      · rw [if_neg hb]
        push Not at hb
        refine Finset.sum_eq_zero (fun a _ => ?_)
        simp [hb]
    have hsum_eq : (∑ b : Fin p, ∑ a : Fin p,
        ((legendreSym p (a.val : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / p) ^ (a.val * n)) *
        star ((legendreSym p (b.val : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / p) ^ (b.val * n))) =
        ∑ b : Fin p, if b.val ≠ 0 then
          ∑ u : Fin p, (legendreSym p (u.val : ℤ) : ℂ) *
            ζ ^ ((((u.val : ZMod p) - 1) * (n : ZMod p)).val * b.val)
        else 0 :=
      Finset.sum_congr rfl (fun b _ => hinner b)
    rw [hsum_eq]
    rw [← Finset.sum_filter (p := fun b : Fin p => b.val ≠ 0)]
    rw [Finset.sum_comm]
    have hu_eval : ∀ u : Fin p,
        (∑ b ∈ Finset.univ.filter (fun b : Fin p => b.val ≠ 0),
          (legendreSym p (u.val : ℤ) : ℂ) *
            ζ ^ ((((u.val : ZMod p) - 1) * (n : ZMod p)).val * b.val)) =
        if u.val = 1 then (p : ℂ) - 1 else -(legendreSym p (u.val : ℤ) : ℂ) := by
      intro u
      rw [← Finset.mul_sum]
      by_cases hu1 : u.val = 1
      · rw [if_pos hu1]
        have hleg1 : legendreSym p (u.val : ℤ) = 1 := by
          rw [hu1]; exact legendreSym.at_one p
        rw [hleg1, Int.cast_one, one_mul]
        have hzero : (((u.val : ZMod p) - 1) * (n : ZMod p)).val = 0 := by
          rw [hu1, Nat.cast_one, sub_self, zero_mul, ZMod.val_zero]
        simp_rw [hzero, zero_mul, pow_zero]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun b : Fin p => b.val ≠ 0)).card = p - 1 := by
          have hcompl : Finset.univ.filter (fun b : Fin p => b.val ≠ 0) =
              Finset.univ.erase ⟨0, hp.pos⟩ := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
              ne_eq, Fin.ext_iff]
          rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        rw [hcard, Nat.cast_sub hp.pos, Nat.cast_one]
      · rw [if_neg hu1]
        by_cases hu0 : u.val = 0
        · rw [hu0]; simp [legendreSym.at_zero]
        · let k := (((u.val : ZMod p) - 1) * (n : ZMod p)).val
          have hk_ne : (k : ZMod p) ≠ 0 := by
            rw [ZMod.natCast_zmod_val]
            apply mul_ne_zero
            · intro hsub
              have heq : (u.val : ZMod p) = (1 : ZMod p) := sub_eq_zero.mp hsub
              have hval := Nat.ModEq.eq_of_lt_of_lt
                ((ZMod.natCast_eq_natCast_iff u.val 1 p).mp (by simpa using heq)) u.isLt hp.one_lt
              exact hu1 hval
            · intro hn0; exact hn ((ZMod.natCast_eq_zero_iff n p).mp hn0)
          have hzk_ne : ζ ^ k ≠ 1 := by
            intro h1
            have hdvd : p ∣ k := (hζ.pow_eq_one_iff_dvd k).mp h1
            exact hk_ne ((ZMod.natCast_eq_zero_iff k p).mpr hdvd)
          have hfull : ∑ b : Fin p, ζ ^ (k * b.val) = 0 := by
            simp_rw [pow_mul]
            rw [Fin.sum_univ_eq_sum_range (fun i => (ζ ^ k) ^ i),
              geom_sum_eq hzk_ne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow,
              sub_self, zero_div]
          have hsplit : ∑ b : Fin p, ζ ^ (k * b.val) =
              1 + ∑ b ∈ Finset.univ.filter (fun b : Fin p => b.val ≠ 0), ζ ^ (k * b.val) := by
            have h0mem : (⟨0, hp.pos⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ h0mem]
            have herase : Finset.univ.erase (⟨0, hp.pos⟩ : Fin p) =
                Finset.univ.filter (fun b : Fin p => b.val ≠ 0) := by
              ext b
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
                ne_eq, Fin.ext_iff]
            rw [herase, mul_zero, pow_zero]
          have hfilt : (∑ b ∈ Finset.univ.filter (fun b : Fin p => b.val ≠ 0), ζ ^ (k * b.val)) = -1 := by
            linear_combination hfull - hsplit
          change (legendreSym p (u.val : ℤ) : ℂ) *
            (∑ b ∈ Finset.univ.filter (fun b : Fin p => b.val ≠ 0), ζ ^ (k * b.val)) = _
          rw [hfilt]; ring
    simp_rw [hu_eval]
    have h1mem : (⟨1, hp.one_lt⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1val : (if (⟨1, hp.one_lt⟩ : Fin p).val = 1 then (p : ℂ) - 1
        else -(legendreSym p ((⟨1, hp.one_lt⟩ : Fin p).val : ℤ) : ℂ)) = (p : ℂ) - 1 := if_pos rfl
    rw [h1val]
    have herase : ∑ u ∈ Finset.univ.erase (⟨1, hp.one_lt⟩ : Fin p),
        (if u.val = 1 then (p : ℂ) - 1 else -(legendreSym p (u.val : ℤ) : ℂ)) =
        ∑ u ∈ Finset.univ.erase (⟨1, hp.one_lt⟩ : Fin p), -(legendreSym p (u.val : ℤ) : ℂ) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hne1 : u.val ≠ 1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      rw [if_neg hne1]
    rw [herase, Finset.sum_neg_distrib]
    have htot := sum_legendreSym_eq_zero p hp2
    rw [← Finset.add_sum_erase _ _ h1mem] at htot
    have hleg1 : (legendreSym p ((⟨1, hp.one_lt⟩ : Fin p).val : ℤ) : ℂ) = 1 := by
      change (legendreSym p (1 : ℤ) : ℂ) = 1
      rw [legendreSym.at_one, Int.cast_one]
    rw [hleg1] at htot
    linear_combination -htot
  intro h0
  rw [h0, zero_mul] at hprod
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact hp0 hprod.symm

def upLin (N p : ℕ) [NeZero N] [NeZero p] (hpN : p ∣ N) :
    Module.End ℂ (CuspForm (G N) 2) where
  toFun f := HasseWeilUp.up f hpN
  map_add' f₁ f₂ := by
    ext z
    change (HasseWeilUp.U p (f₁ + f₂)) z = (HasseWeilUp.U p f₁) z + (HasseWeilUp.U p f₂) z
    simp only [HasseWeilUp.U, Finset.sum_apply, slashD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (f₁ (D i • z) + f₂ (D i • z)) / (p : ℂ) = f₁ (D i • z) / p + f₂ (D i • z) / p
    ring
  map_smul' c f := by
    ext z
    change (HasseWeilUp.U p (c • f)) z = c * (HasseWeilUp.U p f) z
    simp only [HasseWeilUp.U, Finset.sum_apply, slashD, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (c * f (D i • z)) / (p : ℂ) = c * (f (D i • z) / p)
    ring

def oldLin (N p : ℕ) [NeZero N] [NeZero p] :
    CuspForm (G N) 2 →ₗ[ℂ] CuspForm (G (p * N)) 2 where
  toFun := WeakModularity.old p
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl

lemma upLin_pow_coeff (N p : ℕ) [NeZero N] [NeZero p] (hpN : p ∣ N)
    (r : ℕ) (g : CuspForm (G N) 2) (n : ℕ) :
    (qExpansion 1 ((upLin N p hpN ^ r) g)).coeff n = (qExpansion 1 g).coeff (p ^ r * n) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (qExpansion 1 (HasseWeilUp.up ((upLin N p hpN ^ r) g) hpN)).coeff n = _
    rw [HasseWeilUp.coeff, ih (p * n), pow_succ']
    congr 1; ring

def heckeEnd (m q : ℕ) [NeZero m] : Module.End ℂ (CuspForm (G m) 2) :=
  if h : q.Prime ∧ ¬ q ∣ m then
    have : NeZero q := ⟨h.1.ne_zero⟩
    { toFun := fun f => HasseHecke.hecke f h.1 h.2
      map_add' := fun f₁ f₂ => by
        ext z
        change HasseHecke.hecke (f₁ + f₂) h.1 h.2 z =
          HasseHecke.hecke f₁ h.1 h.2 z + HasseHecke.hecke f₂ h.1 h.2 z
        simp only [HasseHecke.hecke_apply]
        have hadd (w : ℍ) : (f₁ + f₂) w = f₁ w + f₂ w := rfl
        simp only [hadd, Finset.sum_add_distrib]
        ring
      map_smul' := fun c f => by
        ext z
        change HasseHecke.hecke (c • f) h.1 h.2 z = c * HasseHecke.hecke f h.1 h.2 z
        simp only [HasseHecke.hecke_apply]
        have hsmul (w : ℍ) : (c • f) w = c * f w := rfl
        simp only [hsmul, ← Finset.mul_sum]
        ring }
  else 0

theorem main :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro m hm p _ hp5
  have hp : p.Prime := Fact.out
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero hp.ne_zero hm.ne'⟩
  have : NeZero (p ^ 2 * m) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hm.ne'⟩
  refine ⟨fun q => heckeEnd m q, ?_, ?_⟩
  · intro q hq hqm f z
    have : NeZero q := ⟨hq.ne_zero⟩
    have hcond : q.Prime ∧ ¬ q ∣ m := ⟨hq, hqm⟩
    change (heckeEnd m q f) z = _
    simp only [heckeEnd, dif_pos hcond]
    exact HasseHecke.hecke_apply f hq hqm z
  · intro f hf
    have per_m : (1 : ℝ) ∈ (G m).strictPeriods := by simp [G]
    have hq_ne : qExpansion 1 f ≠ 0 := by
      intro h0
      apply hf
      have hz : (f : ModularForm (G m) 2) = 0 :=
        (ModularForm.qExpansion_eq_zero_iff one_pos per_m _).mp h0
      ext z
      exact congrFun (congrArg DFunLike.coe hz) z
    have hex : ∃ N : ℕ, (qExpansion 1 f).coeff N ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq_ne
      ext N; simp [hall N]
    obtain ⟨N, hN⟩ := hex
    have hN_ne : N ≠ 0 := by
      intro h0
      rw [h0] at hN
      have hc0 : (qExpansion 1 f).coeff 0 = 0 := by
        simpa using CuspFormClass.qExpansion_coeff_zero f one_pos per_m
      exact hN hc0
    let r := N.factorization p
    let n₀ := N / p ^ r
    have hpr_dvd : p ^ r ∣ N := Nat.ordProj_dvd N p
    have hN_eq : p ^ r * n₀ = N := Nat.mul_div_cancel' hpr_dvd
    have hn₀_ndvd : ¬ p ∣ n₀ := Nat.not_dvd_ordCompl hp hN_ne
    let L : CuspForm (G m) 2 →ₗ[ℂ] CuspForm (G (p ^ 2 * m)) 2 :=
      (twistLin m p).comp ((upLin (p * m) p (dvd_mul_right p m) ^ r).comp (oldLin m p))
    have hL_coeff : ∀ (g : CuspForm (G m) 2) (n : ℕ),
        (qExpansion 1 (L g)).coeff n = gaussSum p n * (qExpansion 1 g).coeff (p ^ r * n) := by
      intro g n
      change (qExpansion 1 (twistCusp m p ((upLin (p * m) p (dvd_mul_right p m) ^ r) (WeakModularity.old p g)))).coeff n = _
      rw [twist_coeff, upLin_pow_coeff]
      rfl
    refine ⟨L, ?_, ?_⟩
    · intro hLf
      have per2 : (1 : ℝ) ∈ (G (p ^ 2 * m)).strictPeriods := by simp [G]
      have h0 : (qExpansion 1 (0 : CuspForm (G (p ^ 2 * m)) 2)).coeff n₀ = 0 := by
        symm
        exact ModularFormClass.qExpansion_coeff_unique (c := fun _ => (0 : ℂ))
          (f := (0 : CuspForm (G (p ^ 2 * m)) 2)) one_pos per2 (fun z => by simp [hasSum_zero]) n₀
      have hc : (qExpansion 1 (L f)).coeff n₀ = 0 := by rw [hLf]; exact h0
      rw [hL_coeff, hN_eq] at hc
      exact (mul_ne_zero (gaussSum_ne_zero p hp5 hn₀_ndvd) hN) hc
    · intro q hq hqpm A hA g
      have hqm : ¬ q ∣ m := fun h => hqpm (dvd_mul_of_dvd_right h p)
      have hqp : ¬ q ∣ p := fun h => hqpm (dvd_mul_of_dvd_left h m)
      have hpq : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h ▸ dvd_rfl)
      have hqp2m : ¬ q ∣ p ^ 2 * m := by
        intro h
        rcases hq.dvd_mul.mp h with hp2 | hm'
        · exact hqp (hq.dvd_of_dvd_pow hp2)
        · exact hqm hm'
      have : NeZero q := ⟨hq.ne_zero⟩
      have hA_eq : A (L g) = HasseHecke.hecke (L g) hq hqp2m := by
        ext z
        rw [hA (L g) z, HasseHecke.hecke_apply (L g) hq hqp2m z]
      have hU_eq : heckeEnd m q g = HasseHecke.hecke g hq hqm := by
        have hcond : q.Prime ∧ ¬ q ∣ m := ⟨hq, hqm⟩
        simp only [heckeEnd, dif_pos hcond]; rfl
      have per2 : (1 : ℝ) ∈ (G (p ^ 2 * m)).strictPeriods := by simp [G]
      let f1 : CuspForm (G (p ^ 2 * m)) 2 := A (L g)
      let f2 : CuspForm (G (p ^ 2 * m)) 2 := (legendreSym p (q : ℤ) : ℂ) • L (heckeEnd m q g)
      have hcoeff_eq : ∀ n : ℕ, (qExpansion 1 f1).coeff n = (qExpansion 1 f2).coeff n := by
        intro n
        have hf2_coeff : (qExpansion 1 f2).coeff n =
            (legendreSym p (q : ℤ) : ℂ) * (qExpansion 1 (L (heckeEnd m q g))).coeff n := by
          change (qExpansion 1 ((legendreSym p (q : ℤ) : ℂ) • (L (heckeEnd m q g) : ℍ → ℂ))).coeff n = _
          rw [ModularForm.qExpansion_smul one_pos per2]
          simp [smul_eq_mul]
        rw [hf2_coeff]
        change (qExpansion 1 (A (L g))).coeff n = _
        rw [hA_eq, hU_eq, HasseHecke.coeff, hL_coeff, hL_coeff, hL_coeff, HasseHecke.coeff]
        have hpr_cop : ¬ q ∣ p ^ r := fun h => hqp (hq.dvd_of_dvd_pow h)
        have hdvd_iff : q ∣ p ^ r * n ↔ q ∣ n := by
          constructor
          · intro h; exact (hq.dvd_mul.mp h).resolve_left hpr_cop
          · intro h; exact dvd_mul_of_dvd_right h _
        have hqsq : (legendreSym p (q : ℤ) : ℂ) * (legendreSym p (q : ℤ) : ℂ) = 1 := by
          have hq0 : (q : ZMod p) ≠ 0 := fun h0 => hpq ((ZMod.natCast_eq_zero_iff q p).mp h0)
          have h1 : legendreSym p (q : ℤ) * legendreSym p (q : ℤ) = 1 := by
            rw [← sq]; exact legendreSym.sq_one p (by exact_mod_cast hq0)
          exact_mod_cast h1
        rw [gaussSum_mul p hpq n]
        by_cases hqn : q ∣ n
        · have hqn' : q ∣ p ^ r * n := hdvd_iff.mpr hqn
          have hdiv_eq : p ^ r * n / q = p ^ r * (n / q) := Nat.mul_div_assoc (p ^ r) hqn
          have hgnq : gaussSum p (n / q) = (legendreSym p (q : ℤ) : ℂ) * gaussSum p n := by
            have h1 := gaussSum_mul p hpq (n / q)
            rw [Nat.mul_div_cancel' hqn] at h1
            calc gaussSum p (n / q)
                = ((legendreSym p (q : ℤ) : ℂ) * (legendreSym p (q : ℤ) : ℂ)) * gaussSum p (n / q) := by
                  rw [hqsq, one_mul]
              _ = (legendreSym p (q : ℤ) : ℂ) * gaussSum p n := by rw [mul_assoc, ← h1]
          rw [if_pos hqn, if_pos hqn', hdiv_eq, hgnq]
          have hmul_comm : p ^ r * (q * n) = q * (p ^ r * n) := by ring
          rw [hmul_comm]
          ring
        · have hqn' : ¬ q ∣ p ^ r * n := mt hdvd_iff.mp hqn
          rw [if_neg hqn, if_neg hqn']
          have hmul_comm : p ^ r * (q * n) = q * (p ^ r * n) := by ring
          rw [hmul_comm]
          ring
      have hdiff : (f1 - f2 : ModularForm (G (p ^ 2 * m)) 2) = 0 := by
        apply (ModularForm.qExpansion_eq_zero_iff one_pos per2 _).mp
        let f2neg : CuspForm (G (p ^ 2 * m)) 2 := (-1 : ℂ) • f2
        have hsub : ((f1 - f2 : CuspForm (G (p ^ 2 * m)) 2) : ℍ → ℂ) =
            (f1 : ℍ → ℂ) + (f2neg : ℍ → ℂ) := by
          ext z; simp [f2neg, sub_eq_add_neg]
        change qExpansion 1 ((f1 - f2 : CuspForm (G (p ^ 2 * m)) 2) : ℍ → ℂ) = 0
        rw [hsub, ModularForm.qExpansion_add one_pos per2 (f := f1) (g := f2neg)]
        have hf2neg : qExpansion 1 (f2neg : ℍ → ℂ) = (-1 : ℂ) • qExpansion 1 (f2 : ℍ → ℂ) := by
          change qExpansion 1 ((-1 : ℂ) • (f2 : ℍ → ℂ)) = _
          exact ModularForm.qExpansion_smul one_pos per2 (-1 : ℂ) f2
        rw [hf2neg]
        ext n
        simp only [map_add, map_smul, smul_eq_mul, neg_one_mul, map_zero, hcoeff_eq n, add_neg_cancel]
      ext z
      have hz := congrFun (congrArg DFunLike.coe hdiff) z
      exact sub_eq_zero.mp hz

end HasseTwist
end
end QuadTwistSec

end OMA.P_HasseWeil_QuadTwistOp

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.P_HasseWeil_QuadTwistOp.HasseTwist.main
