import OMAReductions.R_oeis_a281980_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

namespace A281980SquareParameter

open OMA.S_oeis_a281980

private theorem sq_mod_two (x : ℕ) : x^2%2=x%2 := by
  rw [Nat.pow_mod]
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h | h <;> simp [h]

private theorem parameterization (x y : ℕ) :
    IsSquare (x^2+24*y) ↔ ∃ k : ℕ, k*(x+k)=6*y := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨z,hz⟩
    have hx : x ≤ z := (pow_le_pow_iff_left₀ (Nat.zero_le x) (Nat.zero_le z)
      (by decide : (2 : ℕ) ≠ 0)).mp (by omega)
    have hmod := congrArg (·%2) hz
    have hleft : (x^2+24*y)%2=x%2 := by
      rw [Nat.add_mod,sq_mod_two,Nat.mul_mod]
      norm_num
    rw [hleft,sq_mod_two] at hmod
    let k := (z-x)/2
    have hzk : z=x+2*k := by dsimp [k]; omega
    rw [hzk, show (x+2*k)^2=x^2+4*(k*(x+k)) by ring] at hz
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    refine ⟨x+2*k,?_⟩
    calc
      x^2+24*y = x^2+4*(k*(x+k)) := by rw [hk]; ring
      _ = (x+2*k)^2 := by ring

theorem result : OMA.R_oeis_a281980_R1_H2_R1_H2_R1.H1 := by
  intro n
  constructor
  · rintro ⟨a,b,t,⟨x,y,rfl,hs⟩,hn⟩
    obtain ⟨k,hk⟩ := (parameterization x y).mp hs
    have hy : k*(x+k)/6=y := by
      rw [hk,Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
    refine ⟨x,k,⟨y,hk⟩,?_⟩
    simp only [hy]
    exact ⟨by omega, Nat.eq_sq_add_sq_iff.mp ⟨a,b,by omega⟩⟩
  · rintro ⟨x,k,hk,hle,hs⟩
    let y := k*(x+k)/6
    have hy : k*(x+k)=6*y := (Nat.mul_div_cancel' hk).symm
    have hsq := (parameterization x y).mpr ⟨k,hy⟩
    obtain ⟨a,b,he⟩ := Nat.eq_sq_add_sq_iff.mpr hs
    exact ⟨a,b,x^4+y^2,⟨x,y,rfl,hsq⟩,by dsimp only [y]; omega⟩

end A281980SquareParameter

theorem OMA.solution : OMA.R_oeis_a281980_R1_H2_R1_H2_R1.H1 :=
  A281980SquareParameter.result
