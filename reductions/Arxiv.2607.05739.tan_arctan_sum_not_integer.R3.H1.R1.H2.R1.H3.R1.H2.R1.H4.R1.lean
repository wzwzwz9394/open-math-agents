import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! A dyadic residue test for the squared exponential window. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1

open Arxiv.«2607.05739»

private noncomputable def phaseConstant : ℝ :=
  -Real.log (1/2) -
    ∑' j : ℕ, (Real.log (1+1/((j:ℝ)+1)/2) -
      Real.log (1-1/((j:ℝ)+1)/2) - Real.arctan (1/((j:ℝ)+1)))

private noncomputable def squarePhase (k : ℕ) : ℝ :=
  4 * Real.exp (-2*phaseConstant) * (Real.exp (2*Real.pi))^k

private def scale (k : ℕ) : ℕ := 2^(4*k)

def H1 : Prop :=
  let c := -Real.log (1/2) - ∑' j : ℕ, (Real.log (1+1/((j:ℝ)+1)/2) -
    Real.log (1-1/((j:ℝ)+1)/2) - Real.arctan (1/((j:ℝ)+1)))
  ∀ k : ℕ, 509 ≤ k →
    let q := 4 * Real.exp (-2*c) * (Real.exp (2*Real.pi))^k
    let m := ⌊q⌋₊
    let r := Nat.sqrt (m-1)
    let n := (r-1)/2
    let d := (2:ℕ)^(4*k)
    r^2+1 = m → r%4 = 3 → 2^96 ≤ n →
    (∀ p : ℕ, p.Prime → p%4=3 → ¬ (p:ℤ) ∣ A (n%p)) →
    let residue := ⌊3*q*(d:ℝ)⌋₊ % (24*d)
    residue ≠ 8*d-1 ∧ residue ≠ 8*d

def H2 : Prop :=
  let c := -Real.log (1/2) - ∑' j : ℕ, (Real.log (1+1/((j:ℝ)+1)/2) -
    Real.log (1-1/((j:ℝ)+1)/2) - Real.arctan (1/((j:ℝ)+1)))
  ∀ k : ℕ, 509 ≤ k →
    let d : ℕ := 2^(4*k)
    4*(256*(d:ℝ)+1)^2 ≤ 4 * Real.exp (-2*c) * (Real.exp (2*Real.pi))^k

section
private theorem squarePhase_pos (k : ℕ) : 0 < squarePhase k := by
  unfold squarePhase
  positivity

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private theorem root_shape {r : ℕ} (h : r % 4 = 3) :
    r = 2*((r-1)/2)+1 ∧ ∃ a : ℕ, r^2 = 8*a+1 := by
  let b := r/4
  have hb : r = 4*b+3 := by dsimp only [b]; omega
  refine ⟨by omega, ⟨2*b^2+3*b+1, ?_⟩⟩
  rw [hb]
  ring

private theorem phase_error {N q : ℝ} (hN : 64 ≤ N)
    (hlo : (24*N^3+12*N^2+5*N-48)^2 ≤ q*(12*N^2)^2)
    (hhi : q*(12*N^2)^2 ≤ (24*N^3+12*N^2+5*N+48)^2) :
    |q - (2*N+1)^2 - 5/3| ≤ 18/N := by
  have hp : 0 < N := by linarith
  have hs : 0 < (12*N^2)^2 := by positivity
  let u : ℝ := 5/(24*N)-2/N^2
  let v : ℝ := 5/(24*N)+2/N^2
  have hu : N*u = 5/24-2/N := by dsimp [u]; field_simp <;> ring
  have hv : N*v = 5/24+2/N := by dsimp [v]; field_simp <;> ring
  have hd : 2/N ≤ 1/32 := (div_le_iff₀ hp).2 (by linarith)
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith only [hu, hd]) hp
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_right (by linarith only [hv, show 0 ≤ 2/N by positivity]) hp
  have hv1 : v ≤ 1/(4*N) := by
    apply le_of_mul_le_mul_left _ hp
    calc
      N*v ≤ 1/4 := by linarith only [hv, hd]
      _ = N*(1/(4*N)) := by field_simp
  have hb : 1/(4*N) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*N)).2 (by linarith)
  have hv2 : v^2 ≤ v := by nlinarith only [mul_nonneg hv0 (sub_nonneg.mpr (hv1.trans hb))]
  have hu_scaled : (2*(N+1/2+u))*(12*N^2) = 24*N^3+12*N^2+5*N-48 := by
    dsimp [u]
    field_simp <;> ring
  have hv_scaled : (2*(N+1/2+v))*(12*N^2) = 24*N^3+12*N^2+5*N+48 := by
    dsimp [v]
    field_simp <;> ring
  have hL : (2*(N+1/2+u))^2 ≤ q := by
    apply le_of_mul_le_mul_right _ hs
    rw [← mul_pow, hu_scaled]
    exact hlo
  have hU : q ≤ (2*(N+1/2+v))^2 := by
    apply le_of_mul_le_mul_right _ hs
    rw [← mul_pow, hv_scaled]
    exact hhi
  have expand (e : ℝ) : (2*(N+1/2+e))^2 = (2*N+1)^2+8*(N*e)+4*e+4*e^2 := by ring
  rw [expand, hu] at hL
  rw [expand, hv] at hU
  have hv3 : 4*v ≤ 1/N := by linarith only [hv1, show 4*(1/(4*N)) = 1/N by ring]
  have h₂ : 2/N = 2*(1/N) := by ring
  have h₁₈ : 18/N = 18*(1/N) := by ring
  apply abs_le.mpr
  constructor
  · linarith only [hL, hu0, sq_nonneg u, h₂, h₁₈, show 0 ≤ 1/N by positivity]
  · linarith only [hU, hv2, hv3, h₂, h₁₈]

private theorem candidate_scale {k r m : ℕ} (growth : 4*(256*(scale k:ℝ)+1)^2 ≤ squarePhase k)
    (hm : ⌊squarePhase k⌋₊ = m) (hr : r^2+1 = m) (hshape : r = 2*((r-1)/2)+1) :
    (256:ℝ)*(scale k:ℝ) ≤ (((r-1)/2 : ℕ):ℝ) := by
  let d : ℕ := scale k
  let n : ℕ := (r-1)/2
  have hq := Nat.lt_floor_add_one (squarePhase k)
  rw [hm, ← hr] at hq
  push_cast at hq
  have hrR : (r:ℝ) = 2*(n:ℝ)+1 := by exact_mod_cast hshape
  rw [hrR] at hq
  by_contra! h
  change (n:ℝ) < 256*(d:ℝ) at h
  have hi : (n:ℝ)+1 ≤ 256*(d:ℝ) := by exact_mod_cast (show n+1 ≤ 256*d by exact_mod_cast h)
  have bound := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ 256*(d:ℝ)+1 by linarith only [hi]) 2
  have aux : (2*(n:ℝ)+1)^2+1+1 ≤ 4*((n:ℝ)+1)^2 := by
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  change 4*(256*(d:ℝ)+1)^2 ≤ squarePhase k at growth
  linarith only [growth, hq, bound, aux]

private theorem floor_residue {x : ℝ} {d a : ℕ} (hd : 0 < d) (hx : 0 ≤ x)
    (h : |x-((24*a+8)*d : ℕ)| < 1) :
    ⌊x⌋₊ % (24*d) = 8*d-1 ∨ ⌊x⌋₊ % (24*d) = 8*d := by
  let M := 24*a+8
  have hs : 0 < 8*d := by positivity
  have hM : 0 < M*d := by dsimp [M]; positivity
  have hsub : ((M*d-1 : ℕ):ℝ) = ((M*d : ℕ):ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have low : M*d-1 ≤ ⌊x⌋₊ := by
    apply (Nat.le_floor_iff hx).2
    rw [hsub]
    linarith only [(abs_lt.mp h).1]
  have high : ⌊x⌋₊ ≤ M*d := by
    have hh : x < ((M*d : ℕ):ℝ)+1 := by linarith only [(abs_lt.mp h).2]
    have hz : ⌊x⌋₊ < M*d+1 := (Nat.floor_lt hx).2 (by simpa only [Nat.cast_add, Nat.cast_one] using hh)
    omega
  have heq : M*d = a*(24*d)+8*d := by dsimp only [M]; ring
  rcases (show ⌊x⌋₊ = M*d-1 ∨ ⌊x⌋₊ = M*d by omega) with hf | hf
  · left
    rw [hf, heq, show a*(24*d)+8*d-1 = a*(24*d)+(8*d-1) by omega,
      Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega : 8*d-1 < 24*d)]
  · right
    rw [hf, heq, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega : 8*d < 24*d)]

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro avoid growth
  unfold OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1.H4
  intro cdef c k hk q m r n hroot hmod hn sieve w s
  have hq : q = squarePhase k := rfl
  have hm : ⌊squarePhase k⌋₊ = m := rfl
  obtain ⟨hshape, a, ha⟩ := root_shape hmod
  have hD := candidate_scale (growth k hk) hm hroot hshape
  let d := (2:ℕ)^(4*k)
  have hd : 0 < d := scale_pos k
  change (256:ℝ)*(d:ℝ) ≤ (n:ℝ) at hD
  have hN : (64:ℝ) ≤ n := by exact_mod_cast (show 64 ≤ n by omega)
  have hNp : (0:ℝ) < n := by linarith only [hN]
  by_contra! h
  change (24*(n:ℝ)^3+12*(n:ℝ)^2+5*(n:ℝ)-48)^2 ≤ q*(12*(n:ℝ)^2)^2 ∧
    q*(12*(n:ℝ)^2)^2 ≤ (24*(n:ℝ)^3+12*(n:ℝ)^2+5*(n:ℝ)+48)^2 at h
  have err := phase_error hN h.1 h.2
  have hrR : (r:ℝ) = 2*(n:ℝ)+1 := by exact_mod_cast hshape
  have har : (r:ℝ)^2 = 8*(a:ℝ)+1 := by exact_mod_cast ha
  rw [← hrR, har] at err
  have dx : |3*q*(d:ℝ)-((24*a+8)*d : ℕ)| < 1 := by
    have eq : 3*q*(d:ℝ)-((24*a+8)*d : ℕ) =
        (q-(8*(a:ℝ)+1)-5/3)*(3*(d:ℝ)) := by push_cast; ring
    rw [eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*(d:ℝ))]
    calc
      _ ≤ (18/(n:ℝ))*(3*(d:ℝ)) := mul_le_mul_of_nonneg_right err (by positivity)
      _ < 1 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hNp]
        have hdR : (0:ℝ) < d := by exact_mod_cast hd
        linarith only [hD, hdR]
  have hx : 0 ≤ 3*q*(d:ℝ) := by rw [hq]; exact mul_nonneg (mul_nonneg (by norm_num) (squarePhase_pos k).le) (Nat.cast_nonneg _)
  have forbidden := avoid k hk hroot hmod hn sieve
  exact (floor_residue hd hx dx).elim forbidden.1 forbidden.2

end

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R3_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
