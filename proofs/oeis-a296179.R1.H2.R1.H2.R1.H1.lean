import OMAReductions.R_oeis_a296179_R1_H2_R1_H2_R1

-- Step oeis-a296179.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a296179.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := let C := limUnder atTop (fun j : ℕ => phi j - 2 * Real.sqrt j)   ∀ k : ℕ, 1 ≤ k →     let y := phi (k+2) - C     0 ≤ y ∧ y ≤ 4 * Real.sqrt k ∧       |(k : ℝ) * (y^2 - 4*((k : ℝ)+2) - 2/3)| ≤ 1

open Finset Filter Real OMA.S_oeis_a296179
open scoped Topology

-- At x = 1/√n, spiralNext x = 1/√(n+1). The two remainders
-- compare spiralGap x with the differences of x/6 and (x - x^3)/6.
private noncomputable def spiralRad (x : ℝ) := √(1+x^2)
private noncomputable def spiralNext (x : ℝ) := x / spiralRad x
private noncomputable def spiralGap (x : ℝ) := 2*x/(1+spiralRad x) - arctan x
private noncomputable def remA (x : ℝ) := x/6 - spiralNext x/6 - spiralGap x
private noncomputable def remB (x : ℝ) := x^3/6 - (spiralNext x)^3/6 - remA x

private lemma radSq (x : ℝ) : spiralRad x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
private lemma radPos (x : ℝ) : 0 < spiralRad x := by unfold spiralRad; positivity

private lemma radD (x : ℝ) : HasDerivAt spiralRad (x / spiralRad x) x := by
  have hp := radPos x
  have h : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add 1
  refine (h.sqrt (by positivity)).congr_deriv ?_
  change 2*x / (2*spiralRad x) = x / spiralRad x
  field_simp

private lemma nxtD (x : ℝ) : HasDerivAt spiralNext (1 / spiralRad x ^ 3) x := by
  have hp := radPos x
  refine ((hasDerivAt_id' x).div (radD x) hp.ne').congr_deriv ?_
  field_simp
  nlinarith [radSq x]

private lemma gapD (x : ℝ) :
    HasDerivAt spiralGap ((spiralRad x - 1)/(spiralRad x^2*(spiralRad x+1))) x := by
  have hp := radPos x
  have h : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have h₁ : HasDerivAt (fun t => 2*t/(1+spiralRad t)) (2/(spiralRad x*(1+spiralRad x))) x := by
    refine (h.div ((radD x).const_add 1) (by positivity)).congr_deriv ?_
    field_simp
    nlinarith [radSq x]
  refine (h₁.sub (Real.hasDerivAt_arctan x)).congr_deriv ?_
  rw [← radSq x]
  field_simp
  ring

private lemma remAD (x : ℝ) :
    HasDerivAt remA ((spiralRad x-1)^2 * (spiralRad x^2 + 3*spiralRad x - 1) / (6*spiralRad x^3*(spiralRad x+1))) x := by
  have hp := radPos x
  refine ((((hasDerivAt_id' x).div_const 6).sub ((nxtD x).div_const 6)).sub (gapD x)).congr_deriv ?_
  field_simp
  ring

private lemma remBD (x : ℝ) :
    HasDerivAt remB ((spiralRad x-1)^2 * (3*spiralRad x^6 + 9*spiralRad x^5 + 11*spiralRad x^4 +
      9*spiralRad x^3 + 13*spiralRad x^2 + 9*spiralRad x + 3)/(6*spiralRad x^5*(spiralRad x+1))) x := by
  have hp := radPos x
  refine (((((hasDerivAt_id' x).pow 3).div_const 6).sub (((nxtD x).pow 3).div_const 6)).sub
    (remAD x)).congr_deriv ?_
  norm_num only [Nat.reduceSub]
  simp only [spiralNext, div_pow, show x^2 = spiralRad x^2 - 1 by linarith [radSq x]]
  field_simp
  ring

private lemma rem_bounds (x : ℝ) (hx : 0 ≤ x) : 0 ≤ remA x ∧ 0 ≤ remB x := by
  have mA : Monotone remA := by
    refine monotone_of_deriv_nonneg (fun t => (remAD t).differentiableAt) fun t => ?_
    have hp := radPos t
    have h : 0 ≤ spiralRad t^2 + 3*spiralRad t - 1 := by nlinarith [radSq t]
    rw [(remAD t).deriv]
    positivity
  have mB : Monotone remB := by
    refine monotone_of_deriv_nonneg (fun t => (remBD t).differentiableAt) fun t => ?_
    have hp := radPos t
    rw [(remBD t).deriv]
    positivity
  have h0 : remA 0 = 0 := by simp [remA,spiralNext,spiralGap]
  have h1 : remB 0 = 0 := by simp [remB,spiralNext,h0]
  exact ⟨h0 ▸ mA hx, h1 ▸ mB hx⟩

private noncomputable def spiralOffset (n : ℕ) : ℝ := phi n - 2 * √(n : ℝ)
private noncomputable def tVal (n : ℕ) : ℝ := 1 / √(n : ℝ)

private lemma transfer (n : ℕ) (hn : 1 ≤ n) :
    spiralNext (tVal n) = tVal (n+1) ∧ spiralGap (tVal n) = spiralOffset n - spiralOffset (n+1) := by
  let a := √(n : ℝ)
  let b := √((n+1 : ℕ) : ℝ)
  have hn' : 0 < n := hn
  have hA : 0 < a := by unfold a; positivity
  have hB : 0 < b := by unfold b; positivity
  have hs : b^2 = a^2+1 := by
    dsimp [a,b]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hr : spiralRad (1/a) = b/a := by
    have hp := radPos (1/a)
    have eq : spiralRad (1/a)^2 = (b/a)^2 := by
      rw [radSq,div_pow b,hs]
      field_simp
    nlinarith [show 0 < b/a by positivity]
  have aux : 2*(1/a)/(1+b/a) = 2*b-2*a := by
    field_simp
    nlinarith
  constructor
  · change (1/a)/spiralRad (1/a) = 1/b
    rw [hr]
    field_simp
  · change 2*(1/a)/(1+spiralRad (1/a)) - arctan (1/a) = (phi n-2*a)-(phi (n+1)-2*b)
    rw [hr,aux,OMA.R_oeis_a296179_R1_H2_R1_H2_R1.step n hn]
    change 2*b-2*a-arctan (1/a) = (phi n-2*a)-(phi n+arctan (1/a)-2*b)
    ring

-- The lower and upper corrected offsets are monotone in opposite directions.
private lemma correction (n : ℕ) :
    let c := limUnder atTop spiralOffset
    spiralOffset (n+1) - tVal (n+1)/6 ≤ c ∧
    c ≤ spiralOffset (n+1) - tVal (n+1)/6 + (tVal (n+1))^3/6 := by
  let A (i : ℕ) := spiralOffset (i+1) - tVal (i+1)/6
  let B (i : ℕ) := A i + (tVal (i+1))^3/6
  have h (i : ℕ) : A i ≤ A (i+1) ∧ B (i+1) ≤ B i := by
    obtain ⟨hu,hg⟩ := transfer (i+1) (by omega)
    obtain ⟨hl,hr⟩ := rem_bounds (tVal (i+1)) (by unfold tVal; positivity)
    unfold remB at hr
    unfold remA at hl hr
    rw [hu,hg] at hl hr
    dsimp [B,A]
    constructor <;> linarith
  have ma : Monotone A := monotone_nat_of_le_succ fun i => (h i).1
  have mb : Antitone B := antitone_nat_of_succ_le fun i => (h i).2
  have bdd : BddAbove (Set.range A) := by
    refine ⟨B 0, ?_⟩
    rintro _ ⟨i,rfl⟩
    refine le_trans ?_ (mb (Nat.zero_le i))
    unfold B
    exact le_add_of_nonneg_right (by unfold tVal; positivity)
  have hu : Tendsto (fun i : ℕ => tVal (i+1)) atTop (𝓝 0) := by
    rw [tendsto_add_atTop_iff_nat]
    change Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0)
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha := tendsto_atTop_ciSup ma bdd
  have hb : Tendsto B atTop (𝓝 (⨆ i, A i)) := by
    simpa [B] using ha.add ((hu.pow 3).div_const 6)
  have hz : Tendsto spiralOffset atTop (𝓝 (⨆ i, A i)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [A] using ha.add (hu.div_const 6)
  change A n ≤ limUnder atTop spiralOffset ∧ limUnder atTop spiralOffset ≤ B n
  rw [hz.limUnder_eq]
  exact ⟨le_ciSup bdd n, le_of_tendsto hb ((eventually_ge_atTop n).mono fun _ h => mb h)⟩

private lemma square_est (x s y : ℝ) (hx : 1 ≤ x) (hs : 0 < s) (he : s^2 = x+2)
    (hu : y - 2*s ≤ (1/s)/6) (hl : (1/s)/6 - (1/s)^3/6 ≤ y - 2*s) :
    0 ≤ y ∧ y ≤ 4 * √x ∧ |x * (y^2 - 4*(x+2) - 2/3)| ≤ 1 := by
  have hx' : 0 < x := by linarith
  have hp : 0 ≤ y-2*s := by
    apply le_trans _ hl
    field_simp
    nlinarith
  have up : 4*s*(y-2*s) ≤ 2/3 := by
    field_simp at hu
    linarith
  have lo : -(2/3) ≤ s^2 * (4*s*(y-2*s) - 2/3) := by
    field_simp at hl
    linarith
  have sq : s^2 * (y-2*s)^2 ≤ 1/36 := by
    have h : (s*(y-2*s))^2 ≤ (1/6 : ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg hs.le hp) (by linarith) _
    linarith
  have big : |s^2 * (y^2 - 4*(x+2) - 2/3)| ≤ 1 := by
    rw [← he,abs_le]
    constructor
    · linarith [sq_nonneg (s*(y-2*s))]
    · linarith [mul_le_mul_of_nonneg_left up (sq_nonneg s)]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at big
  have small : |x * (y^2 - 4*(x+2) - 2/3)| ≤ 1 := by
    rw [abs_mul,abs_of_pos hx']
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : x ≤ s^2) (abs_nonneg _)) big
  refine ⟨by linarith, ?_, small⟩
  have top : y^2 - 4*(x+2) - 2/3 ≤ 1 :=
    le_trans (le_abs_self _) (le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith : 1 ≤ s^2)) big)
  nlinarith [Real.sq_sqrt hx'.le, Real.sqrt_nonneg x]

theorem OMA.solution : OMA.R_oeis_a296179_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a296179_R1_H2_R1_H2_R1.H1
  intro c k hk y
  obtain ⟨hu,hl⟩ := correction (k+1)
  refine square_est (k : ℝ) √((k+2 : ℕ) : ℝ) y (by exact_mod_cast hk) (by positivity) ?_ ?_ ?_
  · rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  · change phi (k+2) - 2 * √((k+2 : ℕ) : ℝ) - (1/√((k+2 : ℕ) : ℝ))/6 ≤ c at hu
    unfold y
    linarith
  · change c ≤ phi (k+2) - 2 * √((k+2 : ℕ) : ℝ) - (1/√((k+2 : ℕ) : ℝ))/6 +
      (1/√((k+2 : ℕ) : ℝ))^3/6 at hl
    unfold y
    linarith
