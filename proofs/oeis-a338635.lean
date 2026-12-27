import OMAStatements.S_oeis_a338635
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination

namespace F338635

open PowerSeries OMA.S_oeis_a338635

lemma zmod2_ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [← map_ofNat (C (R := ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]

lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if n%2 = 0 then coeff (n / 2) f else 0 := by
  have h : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, coeff_expand]
  simp only [Nat.dvd_iff_mod_eq_zero]

lemma step (n : ℕ) : isFibbinary n ↔ n%4≠3 ∧ isFibbinary (n/2) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0,fun i => ?_⟩
    rw [Nat.div_div_eq_div_mul,← pow_succ']
    exact h _
  · rintro ⟨a,h⟩ (_|i)
    · simpa
    · rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact h _

end F338635

open PowerSeries F338635 OMA.S_oeis_a338635 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338635.main := by
  classical
  rintro A _ ⟨R,h0,hh⟩
  let φ := map (Int.castRingHom (ZMod 2))
  let a := φ A
  let b := φ (R 0)
  let r := φ (R 1)
  have e : r*a=1 := by
    have z : (6 : (ZMod 2)⟦X⟧) = 0 := by
      linear_combination 3*zmod2_ps_two
    simpa [r,a,φ,map_ofNat,z] using congrArg φ (hh 1)
  have f : b*(a-X*r)=1 := by
    have z : (3 : (ZMod 2)⟦X⟧) = 1 := by linear_combination zmod2_ps_two
    simpa [b,r,a,φ,map_ofNat,z] using congrArg φ (hh 0)
  have h : a-1=X*b := by simpa [a,φ,b] using congrArg φ h0
  have hb : b=r^2 := by
    linear_combination r*f+(r-b)*e-r^2*h+(r-r^2)*zmod2_ps_two
  rw [hb] at h
  have hr : r+X*r^3=1 := by linear_combination e-r*h
  have rr : r = r^2+X*r^4 := by linear_combination -r*hr
  have val (m : ℕ) : coeff m r = if isFibbinary m then 1 else 0 := by
    induction m using Nat.strong_induction_on with | _ m ih
    cases m with
    | zero =>
      have w := congrArg constantCoeff hr
      simp at w
      simp [w,isFibbinary]
    | succ m =>
      have i := ih ((m+1)/2) (by omega)
      have j := ih (m/2/2) (by omega)
      have f := step (m+1)
      have g := step ((m+1)/2)
      rw [rr,map_add,coeff_sq_zmod2,coeff_succ_X_mul,show r^4=(r^2)^2 by ring,
        coeff_sq_zmod2,coeff_sq_zmod2,i,j]
      split_ifs <;> grind
  rintro (_|n) hn
  · omega
  rw [← ZMod.intCast_eq_one_iff_odd,
      show ((coeff (n+1) A : ℤ) : ZMod 2) = coeff (n+1) a by simp [a,φ],
      sub_eq_iff_eq_add.mp h,map_add,coeff_one,if_neg (by omega),add_zero,coeff_succ_X_mul,coeff_sq_zmod2,val]
  split_ifs <;> grind
