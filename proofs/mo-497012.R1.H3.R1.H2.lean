import OMAReductions.R_mo_497012_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H2

private abbrev L := LaurentPolynomial ℤ

open LaurentPolynomial (T invert)

variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

-- The sign-twisted inversion of coefficients; the twist of the statement is `psi M (ℓ x)`.
private noncomputable def psi (n : ℕ) : (M.Group →₀ L) →+ (M.Group →₀ L) where
  toFun c := c.sum fun y p => Finsupp.single y ((-1) ^ (n + M.toCoxeterSystem.length y) * invert p)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp [mul_add])

@[simp] private theorem psi_single (n y) (p : L) : psi M n (Finsupp.single y p) =
    Finsupp.single y ((-1) ^ (n + M.toCoxeterSystem.length y) * invert p) := by
  simp [psi]

@[simp] private theorem psi_smul (n) (p : L) (c : M.Group →₀ L) :
    psi M n (p • c) = invert p • psi M n c := by
  simp [psi, Finsupp.sum_smul_index, Finsupp.smul_sum, mul_left_comm, -Finsupp.single_mul]

private theorem sign_right (n y s) : (-1 : L) ^ (n + M.toCoxeterSystem.length (y * M.simple s)) =
    -(-1) ^ (n + M.toCoxeterSystem.length y) := by
  rw [← CoxeterMatrix.toCoxeterSystem_simple]
  rcases M.toCoxeterSystem.length_mul_simple y s with h | h <;> [rw [h]; rw [← h]] <;> ring

-- One antispherical (`false`) or spherical (`true`) step on a standard basis vector.
open Classical in
private noncomputable def stepBasis (b : Bool) (s : Fin (r + 1)) (y : M.Group) : M.Group →₀ L :=
  let z := y * M.simple s
  if IsDominant M z then
    if M.toCoxeterSystem.length y < M.toCoxeterSystem.length z then
      Finsupp.single z 1 + Finsupp.single y (T 1) + Finsupp.single y (-T (-1))
    else Finsupp.single z 1
  else Finsupp.single y (if b then T 1 else -T (-1))

private noncomputable def step (b : Bool) (s : Fin (r + 1)) : (M.Group →₀ L) →ₗ[L] M.Group →₀ L :=
  Finsupp.linearCombination L (stepBasis M b s)

private theorem psi_stepBasis (n s y) : psi M n (stepBasis M true s y) =
    -((-1 : L) ^ (n + M.toCoxeterSystem.length y) • stepBasis M false s y) := by
  by_cases h : IsDominant M (y * M.simple s) <;> simp [stepBasis, h] <;> split_ifs <;>
    simp [sign_right] <;> abel

private theorem psi_step (n s) (c : M.Group →₀ L) :
    psi M n (step M true s c) = step M false s (psi M (n + 1) c) := by
  induction c using Finsupp.induction_linear <;>
    simp_all [step, psi_stepBasis, smul_smul, add_right_comm _ 1, pow_succ, mul_comm,
      -Finsupp.single_mul]

private theorem fold_smul (w : List (Fin (r + 1))) (p : L) (c : M.Group →₀ L) :
    w.foldl (fun v s => step M false s v) (p • c) = p • w.foldl (fun v s => step M false s v) c := by
  induction w generalizing c <;> simp [*]

private theorem psi_fold (n) (w : List (Fin (r + 1))) (c : M.Group →₀ L) :
    psi M n (w.foldl (fun v s => step M true s v) c) =
      w.foldl (fun v s => step M false s v) (psi M (n + w.length) c) := by
  induction w generalizing c <;> simp [*, psi_step, add_assoc]

theorem key (S : List (Fin (r + 1)) → M.Group →₀ L) (n) (c : M.Group →₀ L)
    (hS : ∀ w, S w = List.foldl (fun v s => step M true s v) (Finsupp.single 1 1) w)
    (hB : ∀ w, barOfWord M w = List.foldl (fun v s => step M false s v) (Finsupp.single 1 1) w)
    (hc : c = c.sum fun y p => invert p • S (Classical.choose (M.toCoxeterSystem.exists_isReduced y))) :
    IsBarInvariant M (psi M n c) := by
  have h (w) : psi M n (S w) = (-1 : L) ^ (n + List.length w) • barOfWord M w := by
    rw [hS, hB, psi_fold, ← fold_smul]
    simp
  unfold IsBarInvariant
  conv_lhs => rw [hc, map_finsuppSum]
  simp only [psi_smul, LaurentPolynomial.involutive_invert _, h, smul_smul]
  simp [psi, Finsupp.sum_sum_index, add_smul, LaurentPolynomial.involutive_invert _,
    -Finsupp.single_mul]
  refine Finsupp.sum_congr fun y _ => ?_
  obtain ⟨h1, h2⟩ := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced y)
  rw [← h1.eq, ← h2, mul_comm]

end OMA.P_mo_497012_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1.H2 := by
  intro d M hm x hx c hc
  -- Both bars unfold to folds whose single steps are `step`, checked on each basis vector.
  refine OMA.P_mo_497012_R1_H3_R1_H2.key M _ _ c ?_ ?_ hc.2.2 <;> intro w <;>
    show List.foldl _ _ _ = _ <;> congr 1 <;> funext c s <;>
    simp only [OMA.P_mo_497012_R1_H3_R1_H2.step, Finsupp.linearCombination_apply] <;>
    refine Finsupp.sum_congr fun y _ => ?_ <;> by_cases hd : IsDominant M (y * M.simple s) <;>
    simp [hd, inverseSimpleTerms, OMA.P_mo_497012_R1_H3_R1_H2.stepBasis, -Finsupp.single_mul] <;>
    split_ifs <;> simp [-Finsupp.single_mul]
