import OMAReductions.R_oeis_a087666_R1_H3_R2
import Mathlib

-- Credit: @rongou

/-!
For each nonzero ternary digit r, the map q -> (3q+r)q permutes the
residues modulo every power of three. The difference for two inputs
has the unit factor 3(q+q')+r. This gives the exact number of surviving
numerators in every complete period and implies that nonterminating
orbits have natural density zero.
-/

namespace ThirdSurvivors

open Finset

abbrev step (x : ℕ) := x * (x / 3)
abbrev alive (k x : ℕ) : ℕ := if 3 ∣ step^[k] x then 0 else 1

theorem step_congr (m : ℕ) {x y : ℕ} (h : x ≡ y [MOD 3*m]) :
    step x ≡ step y [MOD m] := by
  apply (h.of_dvd (dvd_mul_left _ _)).mul
  change x / 3 % m = y / 3 % m
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  exact congrArg (· / 3) h

theorem alive_congr (k : ℕ) {x y : ℕ} (h : x ≡ y [MOD 3^(k+1)]) :
    alive k x = alive k y := by
  induction k generalizing x y with
  | zero =>
    have he : x % 3 = y % 3 := h
    simp only [alive, Function.iterate_zero_apply, Nat.dvd_iff_mod_eq_zero, he]
  | succ k ih =>
    simp only [alive, Function.iterate_succ_apply]
    apply ih
    exact step_congr _ (by simpa only [pow_succ' 3 (k+1)] using h)

theorem persistent {x : ℕ} (h : 3 ∣ x) (k : ℕ) : 3 ∣ step^[k] x := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_mul_of_dvd_left ih _

abbrev branch (r q : ℕ) := (3*q+r)*q

theorem branch_separates {r a b k : ℕ} (hr : r = 1 ∨ r = 2) (hab : a ≤ b)
    (h : branch r a ≡ branch r b [MOD 3^k]) : a ≡ b [MOD 3^k] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  let c := 6*a+3*t+r
  have eqn : branch r (a+t) = branch r a+t*c := by dsimp [branch,c]; ring
  have hd : 3^k ∣ t*c := by
    rw [eqn] at h
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h
  have hu : Nat.Coprime 3 c := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [c]
    omega
  apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
  simpa using (hu.pow_left k).dvd_of_dvd_mul_right hd

def branchMap (k r : ℕ) (q : Fin (3^k)) : Fin (3^k) :=
  ⟨branch r q.val % 3^k, Nat.mod_lt _ (pow_pos (by decide) _)⟩

theorem branch_bijective (k r : ℕ) (hr : r=1 ∨ r=2) : Function.Bijective (branchMap k r) := by
  have hi : Function.Injective (branchMap k r) := by
    intro a b h
    have he : branch r a.val ≡ branch r b.val [MOD 3^k] := congrArg Fin.val h
    apply Fin.ext
    rcases le_total a.val b.val with hle|hle
    · exact (branch_separates hr hle he).eq_of_lt_of_lt a.isLt b.isLt
    · exact ((branch_separates hr hle he.symm).eq_of_lt_of_lt b.isLt a.isLt).symm
  exact ⟨hi, Finite.surjective_of_injective hi⟩

theorem branch_sum (k r : ℕ) (hr : r=1 ∨ r=2) :
    (∑ q ∈ range (3^(k+1)), alive k (branch r q)) =
      ∑ q ∈ range (3^(k+1)), alive k q := by
  let e := Equiv.ofBijective (branchMap (k+1) r) (branch_bijective _ _ hr)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ q : Fin (3^(k+1)), alive k (e q).val := by
      apply sum_congr rfl
      intro q _
      exact alive_congr k (Nat.mod_modEq _ _).symm
    _ = _ := Equiv.sum_comp e (fun q => alive k q.val)

theorem sum_triples (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (3*m), f i) =
      ∑ q ∈ range m, (f (3*q) + f (3*q+1) + f (3*q+2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [sum_range_succ, ih]
    omega

theorem count_alive (k : ℕ) : (∑ x ∈ range (3^(k+1)), alive k x) = 2^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ' 3 (k+1), sum_triples]
    have zero (q : ℕ) : alive (k+1) (3*q) = 0 := if_pos (persistent (dvd_mul_right _ _) _)
    have next (q r : ℕ) (hr : r=1 ∨ r=2) : alive (k+1) (3*q+r) = alive k (branch r q) := by
      change alive k (step (3*q+r)) = alive k (branch r q)
      apply congrArg (alive k)
      dsimp [step,branch]
      rw [show (3*q+r)/3=q by omega]
    simp_rw [zero, zero_add, next _ 1 (Or.inl rfl), next _ 2 (Or.inr rfl)]
    rw [sum_add_distrib, branch_sum _ 1 (Or.inl rfl), branch_sum _ 2 (Or.inr rfl), ih, pow_succ]
    omega

open Filter Topology
open scoped Classical

theorem period_alive (k m : ℕ) : alive k (3^(k+1)+m) = alive k m := by
  apply alive_congr
  simp only [Nat.ModEq, Nat.add_mod_left]

/-- Starting numerators whose rational orbit never reaches an integer. -/
noncomputable def exceptional (N : ℕ) : ℕ :=
  ((range N).filter fun m => ∀ j : ℕ, (OMA.S_oeis_a087666.b m j).den ≠ 1).card

theorem exceptional_le_alive (N k : ℕ) :
    exceptional N ≤ ∑ m ∈ range N, alive k m := by
  classical
  unfold exceptional
  rw [Finset.card_filter]
  apply sum_le_sum
  intro m _
  by_cases h : ∀ j : ℕ, (OMA.S_oeis_a087666.b m j).den ≠ 1
  · rw [if_pos h]
    have nonzero : ¬ 3 ∣ step^[k] m := by
      intro hd
      apply h k
      rw [OMA.R_oeis_a087666_R1.b_eq]
      exact OMA.R_oeis_a087666_R1.den_third _ (Nat.mod_eq_zero_of_dvd hd)
    simp only [alive, if_neg nonzero, le_refl]
  · simp [h]

/-- Nonterminating starting numerators have natural density zero. -/
theorem exceptional_density_zero :
    Tendsto (fun N : ℕ => (exceptional N : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by linarith)
    (show (2/3:ℝ)<1 by norm_num)
  let rho := (2/3:ℝ)^(k+1)
  let B : ℕ := 2^(k+1)
  have hρ : rho < ε/2 := by
    dsimp [rho]
    rw [pow_succ]
    linarith [show 0 ≤ (2/3:ℝ)^k by positivity]
  have vanish : Tendsto (fun N : ℕ => (B:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [vanish.eventually_lt_const (show 0 < ε/2 by linarith),
    eventually_gt_atTop 0] with N hrem hN
  have hP := OMA.R_oeis_a087666_R1_H3_R2.prefix_error (3^(k+1)) B (alive k)
    (by positivity) (period_alive k) (count_alive k) N
  have hr : (B:ℝ)/(3^(k+1):ℕ) = rho := by simp [B,rho,div_pow]
  rw [hr] at hP
  have hcard : (exceptional N:ℝ) ≤ ∑ m ∈ range N, (alive k m:ℝ) := by
    exact_mod_cast exceptional_le_alive N k
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hNr).mpr
  have hB := (div_lt_iff₀ hNr).mp hrem
  have hρN := mul_lt_mul_of_pos_left hρ hNr
  linarith [(abs_le.mp hP).2]

/-- The censored stopping sum has a uniform square-root error at the
base-four logarithmic cutoff without any termination hypothesis. -/
theorem censored_bound (n : ℕ) (hn : 6 ≤ n) :
    let K := Nat.log 4 n
    |(∑ j ∈ range K, ∑ m ∈ Icc 6 n, (alive j m:ℝ)) -
      2*((n:ℝ)-5)*(1-(2/3:ℝ)^K)| ≤ 4*Real.sqrt n := by
  exact (OMA.R_oeis_a087666_R1_H3_R2.shallow_error alive
    (fun k => ⟨period_alive k, count_alive k⟩) n _ hn).trans (by
      linarith [OMA.R_oeis_a087666_R1_H3_R2.cutoff_le_sqrt n (by omega)])

end ThirdSurvivors

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R2.H1 :=
  fun k => ⟨ThirdSurvivors.period_alive k, ThirdSurvivors.count_alive k⟩
