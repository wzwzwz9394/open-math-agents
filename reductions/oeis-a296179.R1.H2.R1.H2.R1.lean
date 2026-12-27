import OMAReductions.R_oeis_a296179_R1_H2_R1
import Mathlib

/-!
# Theodorus spiral: from first crossings to a quadratic shrinking target

Credit: @Zihanbubu. Source: https://oeis.org/A296179
@Kimdoyeon9 (desk note 938469) proposed testing closed angular gaps.
@MattGaiser (note 3200037) gave numerical asymptotics suggesting the
shift 1/6. Here the required error and separation are explicit hypotheses.

If the offset is three, a whole turn lies inside a single defect interval.
Squaring after centering at the angular constant needs care: the linear
error grows like sqrt k, but the defect is O(k^(-3/2)), leaving an O(1/k)
test. Empty infima in the original definitions are excluded explicitly.
-/

namespace OMA.R_oeis_a296179_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a296179
open scoped Topology

/-- A uniform finite-error form of the first asymptotic correction. -/
def H1 : Prop :=
  let C := limUnder atTop (fun j : ℕ => phi j - 2 * Real.sqrt j)
  ∀ k : ℕ, 1 ≤ k →
    let y := phi (k+2) - C
    0 ≤ y ∧ y ≤ 4 * Real.sqrt k ∧
      |(k : ℝ) * (y^2 - 4*((k : ℝ)+2) - 2/3)| ≤ 1

/-- The angular step defect is at most half an inverse three-halves power. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    2 * (k : ℝ) * Real.sqrt k * (alpha k - alpha (k+1)) ≤ 1

/-- Separation of a single inhomogeneous quadratic sequence from integers
after the shift by 1/6. No first-hit indices occur in this test. -/
def H3 : Prop :=
  let C := limUnder atTop (fun j : ℕ => phi j - 2 * Real.sqrt j)
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
    6 < |(k : ℝ) * ((2 * Real.pi * n - C)^2 - 4*((k : ℝ)+2) - 2/3)|

lemma step (k : ℕ) (hk : 1 ≤ k) : phi (k+1) = phi k + alpha k := by
  unfold phi
  rw [Nat.add_sub_cancel]
  have h := sum_Icc_succ_top (a := 1) (b := k-1) (by omega) alpha
  simpa only [show k-1+1 = k by omega] using h

lemma first (n : ℕ) (hn : 2 ≤ n) (h : bp n = b n + 3) :
    ∃ k : ℕ, 1 ≤ k ∧ phi (k+2) ≤ 2*Real.pi*n ∧ 2*Real.pi*n ≤ phiHat k := by
  let T := 2*Real.pi*(n : ℝ)
  let I := {k : ℕ | 0 < k ∧ ⌊phiHat k / (2 * Real.pi)⌋ = (n : ℤ)}
  let O := {k : ℕ | 0 < k ∧ T < phi (k+1)}
  have out : bp n = sInf O := by
    cases n with
    | zero => omega
    | succ n => simp only [bp, O, T, Nat.cast_succ]
  have inn : b n = sInf I - 1 := rfl
  have ho : O.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no, Nat.sInf_empty] at out
    omega
  have hm : T < phi (bp n + 1) := by
    rw [out]
    exact (Nat.sInf_mem ho).2
  have hi : I.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no, Nat.sInf_empty] at inn
    rw [show bp n = 3 by omega, step 3 (by decide), step 2 (by decide), step 1 (by decide)] at hm
    have z : phi 1 = 0 := by simp [phi]
    have lim (j : ℕ) : alpha j < Real.pi/2 := Real.arctan_lt_pi_div_two _
    have a : 2*Real.pi*2 ≤ T :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
    linarith [lim 1,lim 2,lim 3,Real.pi_pos]
  let k := sInf I
  have mem : k ∈ I := Nat.sInf_mem hi
  have hk : 1 ≤ k := mem.1
  have hiT : (n : ℝ) ≤ phiHat k / (2 * Real.pi) := by
    have t := Int.floor_le (phiHat k / (2 * Real.pi))
    rw [mem.2, Int.cast_natCast] at t
    exact t
  refine ⟨k,hk,?_,?_⟩
  · change phi (k+1+1) ≤ T
    by_contra! he
    have ub : sInf O ≤ k+1 := Nat.sInf_le (show k+1 ∈ O from ⟨by omega,he⟩)
    change b n = k - 1 at inn
    omega
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hiT

lemma residual (k x y : ℝ) (hk : 1 ≤ k)
    (hy : 0 ≤ y) (yu : y ≤ 4 * Real.sqrt k)
    (e : |k * (y^2 - 4*(k+2) - 2/3)| ≤ 1)
    (lo : y ≤ x) (up : 2 * k * Real.sqrt k * (x-y) ≤ 1) :
    |k * (x^2 - 4*(k+2) - 2/3)| ≤ 6 := by
  have hp : 0 ≤ k := by linarith
  have hh : 1 ≤ Real.sqrt k := by simpa using Real.sqrt_le_sqrt hk
  have hδ : 0 ≤ x-y := by linarith
  have u : k * (x-y) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hh (mul_nonneg hp hδ)]
  have small : x-y ≤ 1 := by nlinarith
  have quad : k * (x-y)^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left small (mul_nonneg hp hδ)]
  have lin : 2*k*y*(x-y) ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right yu (mul_nonneg hp hδ)]
  rw [abs_le] at e ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show y^2 ≤ x^2 by nlinarith) hp]
  · nlinarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a296179_R1_H2_R1.H2 := by
  intro app defect sep n hn _ e
  obtain ⟨k,hk,lo,up⟩ := first n hn e
  let C := limUnder atTop (fun j : ℕ => phi j - 2 * Real.sqrt j)
  obtain ⟨hy,yu,res⟩ := app k hk
  apply (not_le.mpr (sep n k hn hk))
  refine residual (k : ℝ) (2*Real.pi*n-C) (phi (k+2)-C)
    (by exact_mod_cast hk) hy yu res (by linarith) ?_
  have diff : 2*Real.pi*n-C-(phi (k+2)-C) ≤ alpha k - alpha (k+1) := by
    unfold phiHat at up
    have a := step k hk
    have b := step (k+1) (by omega)
    linarith
  exact (mul_le_mul_of_nonneg_left diff (by positivity : 0 ≤ 2 * (k : ℝ) * Real.sqrt k)).trans
    (defect k hk)

end OMA.R_oeis_a296179_R1_H2_R1_H2_R1
