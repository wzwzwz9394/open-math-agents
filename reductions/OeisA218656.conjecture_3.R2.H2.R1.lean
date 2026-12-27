import OMAReductions.R_OeisA218656_conjecture_3_R2
import Mathlib

/-! For @jackjusko's tail, put the even summand first and work
with half-indices. The low coordinate encodes (p-1)/16. Frequencies
divisible by 2n+1 see independent even and odd eighth powers, and
the other frequencies correct this average to the half-sum diagonal.
Adapted from my two-coordinate inversion for oeis-a232270.R1.H1. -/
-- Credit: @Zihanbubu

namespace OMA.R_OeisA218656_conjecture_3_R2_H2_R1
open Finset
open scoped Classical
noncomputable section

open AddChar
private def left (n : ℕ) := Icc 1 n
private def right (n : ℕ) := range n
private def evenPart (x : ℕ) := (2*x)^8 / 16
private def oddPart (y : ℕ) := (2*y+1)^8 / 16
private def good (p : ℕ) := Nat.Prime (16*p+1)
private def B (n : ℕ) := evenPart n + oddPart n + 1
private def Good (n : ℕ) := ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
  Nat.Prime (x^8+(2*n+1-x)^8)

private theorem liftSum (x y : ℕ) :
    16*(evenPart x + oddPart y)+1 = (2*x)^8+(2*y+1)^8 := by
  have z (u : ℕ) (hu : u < 16) : (2*u)^8 % 16 = 0 ∧ (2*u+1)^8 % 16 = 1 := by
    interval_cases u <;> decide
  have a : (2*x)^8 % 16 = 0 := by
    rw [Nat.pow_mod,show 2*x%16 = 2*(x%16)%16 by omega,← Nat.pow_mod]
    exact (z _ (Nat.mod_lt x (by decide))).1
  have b : (2*y+1)^8 % 16 = 1 := by
    rw [Nat.pow_mod,show (2*y+1)%16 = (2*(y%16)+1)%16 by omega,← Nat.pow_mod]
    exact (z _ (Nat.mod_lt y (by decide))).2
  unfold evenPart oddPart
  omega

private abbrev M (n : ℕ) := (2*n+1) * B n
private instance (n : ℕ) : NeZero (M n) := ⟨by unfold M B; positivity⟩
private abbrev F (n : ℕ) := ZMod (M n)

private def ps (n : ℕ) := (range (B n)).filter good
private def X (n x : ℕ) := x*B n + evenPart x
private def Y (n y : ℕ) := y*B n + oddPart y
private def Z (n p : ℕ) := n*B n + p

private def coeff (n : ℕ) (j : F n) : ℂ :=
  (∑ x ∈ left n, ZMod.stdAddChar ((X n x : F n)*j)) *
  (∑ y ∈ right n, ZMod.stdAddChar ((Y n y : F n)*j)) *
  (∑ p ∈ ps n, ZMod.stdAddChar (-((Z n p : F n)*j)))

private def low (n : ℕ) : Finset (F n) := univ.filter fun j => 2*n+1 ∣ j.val
private def mean (n : ℕ) := (∑ j ∈ low n, coeff n j).re
private def corr (n : ℕ) := (∑ j ∈ (low n)ᶜ, coeff n j).re

private theorem decode {n x y p : ℕ} (hx : x ∈ left n) (hy : y ∈ right n)
    (hp : p ∈ ps n) (eq : ((X n x + Y n y : ℕ) : F n) = (Z n p : F n)) :
    Good n := by
  obtain ⟨a,b⟩ := mem_Icc.mp hx
  have c := mem_range.mp hy
  obtain ⟨pr,prime⟩ := mem_filter.mp hp
  have pb := mem_range.mp pr
  have vl : evenPart x + oddPart y < B n := by
    exact Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega : 2*x ≤ 2*n) 8))
      (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega : 2*y+1 ≤ 2*n+1) 8)))
  have pack : X n x + Y n y = (x+y)*B n + (evenPart x + oddPart y) := by
    unfold X Y
    ring
  have lim (u v : ℕ) (hu : u ≤ 2*n) (hv : v < B n) :
      u*B n + v < M n := by
    unfold M
    rw [add_mul,one_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hu) hv
  have z := congrArg ZMod.val eq
  rw [pack,Z,ZMod.val_natCast_of_lt (lim _ _ (by omega) vl),
    ZMod.val_natCast_of_lt (lim _ _ (by omega) pb)] at z
  have d : x+y = n := by
    rcases lt_trichotomy (x+y) n with h|h|h
    · have l := Nat.mul_le_mul_right (B n) (show x+y+1 ≤ n from h)
      rw [add_mul,one_mul] at l
      omega
    · exact h
    · have l := Nat.mul_le_mul_right (B n) (show n+1 ≤ x+y from h)
      rw [add_mul,one_mul] at l
      omega
  rw [d] at z
  have e : evenPart x + oddPart y = p := by omega
  unfold good at prime
  rw [← e,liftSum] at prime
  by_cases h : 2*x ≤ n
  · exact ⟨2*x,by omega,h,by rwa [show 2*n+1-2*x=2*y+1 by omega]⟩
  · exact ⟨2*y+1,by omega,by omega,by rwa [show 2*n+1-(2*y+1)=2*x by omega,add_comm]⟩

private theorem vanish (n : ℕ) (no : ¬ Good n) :
    ∑ j : F n, coeff n j = 0 := by
  let t := fun x y p => ((X n x + Y n y : ℕ) : F n) - (Z n p : F n)
  have ex (j : F n) : coeff n j = ∑ x ∈ left n, ∑ y ∈ right n, ∑ p ∈ ps n,
      ZMod.stdAddChar (t x y p * j) := by
    unfold coeff
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [t,Nat.cast_add,neg_mul,sub_eq_add_neg,add_mul,map_add_eq_mul]
  simp only [ex]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun p hp => ?_
  have ne : t x y p ≠ 0 := fun h => no (decode hx hy hp (sub_eq_zero.mp h))
  exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ ne)

/-- Lower bound for the independent incidence mass in low-digit modes. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 100 < n →
  c * (B n : ℝ) * n ^ 2 ≤ (1 + Real.log (n : ℝ))^3 * mean n

/-- A logarithmic one-sided saving relative to the independent average. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, 100 < n →
  -((C : ℝ) * (1 + Real.log (n : ℝ))^2) * mean n ≤ (((C : ℝ) * (1 + Real.log (n : ℝ))^2)+1) * corr n

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_3_R2.H2 := by
  rintro ⟨c,hc,a⟩ ⟨C,b⟩ n hn
  have bn : 0 < B n := by unfold B; omega
  have pos : 0 < mean n := by
    have t : 0 < (1 + Real.log (n : ℝ))^3 * mean n := lt_of_lt_of_le (by positivity) (a n hn)
    exact pos_of_mul_pos_right t (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))) _)
  change Good n
  by_contra h
  have z := congrArg Complex.re (vanish n h)
  have e := congrArg Complex.re (sum_compl_add_sum (s := low n) (coeff n))
  rw [Complex.add_re] at e
  change corr n + mean n = _ at e
  rw [← e, Complex.zero_re] at z
  nlinarith [b n hn,congrArg (fun a : ℝ => ((C : ℝ) * (1 + Real.log (n : ℝ))^2)*a) z]


end
end OMA.R_OeisA218656_conjecture_3_R2_H2_R1

