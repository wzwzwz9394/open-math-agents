import OMAStatements.S_mo_403038
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Problem: mo-403038, is there a member of the family
--   x^2 + (x^2 + 1)(a x^8 + b x^6 + c x^5 + d x^4 + e x^3 + f x^2 + g),  a < 0 < g,
-- with ten distinct real roots?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Yes: a = -1/25000, b = 1/64, c = e = -4/25, d = 1/2, f = -65/64, g = 1/25000.
-- (Found from ten roots u_j, -1/u_j with u_j = cot(t_j / 2), sum t_j = 3 pi / 2 and
-- sum cot t_j = 0, then rounded; only the sign pattern below is used.)
-- The polynomial F has alternating signs at -100, -1, -3/10, -1/5, -1/10, 0, 1, 33/10, 5, 10,
-- 100, so the intermediate value theorem gives ten roots in ten disjoint intervals. Since F has
-- degree at most 10 and is not zero, these are all its roots.

namespace l

open Polynomial

noncomputable def F (x : ℝ) : ℝ :=
  x ^ 2 + (x ^ 2 + 1) * ((-1 / 25000) * x ^ 8 + (1 / 64) * x ^ 6 + (-4 / 25) * x ^ 5 +
    (1 / 2) * x ^ 4 + (-4 / 25) * x ^ 3 + (-65 / 64) * x ^ 2 + 1 / 25000)

lemma n : Continuous F := by
  unfold F
  fun_prop

lemma k (u v : ℝ) (B : u < v) (h : F u * F v < 0) : ∃ x, u < x ∧ x < v ∧ F x = 0 := by
  rcases mul_neg_iff.mp h with ⟨hu,hv⟩|⟨hu,hv⟩
  · obtain ⟨x,hx,z⟩ := intermediate_value_Ioo' B.le n.continuousOn ⟨hv,hu⟩
    exact ⟨x,hx.1,hx.2,z⟩
  · obtain ⟨x,hx,z⟩ := intermediate_value_Ioo B.le n.continuousOn ⟨hu,hv⟩
    exact ⟨x,hx.1,hx.2,z⟩

noncomputable def p : ℝ[X] :=
  X ^ 2 + (X ^ 2 + 1) * (C (-1 / 25000) * X ^ 8 + C (1 / 64) * X ^ 6 + C (-4 / 25) * X ^ 5 +
    C (1 / 2) * X ^ 4 + C (-4 / 25) * X ^ 3 + C (-65 / 64) * X ^ 2 + C (1 / 25000))

lemma m (x : ℝ) : p.eval x = F x := by
  simp [p, F]

lemma t : p.natDegree ≤ 10 := by
  unfold p
  compute_degree

lemma q : p ≠ 0 := by
  intro h
  have h0 := m 0
  rw [h] at h0
  simp [F] at h0

lemma E : ∃ r : Fin 10 → ℝ, Function.Injective r ∧ ∀ x : ℝ, F x = 0 ↔ ∃ j, r j = x := by
  let b (i : Fin 11) : ℝ := match i.val with
    | 0 => -100 | 1 => -1 | 2 => -3/10 | 3 => -1/5 | 4 => -1/10 | 5 => 0
    | 6 => 1 | 7 => 33/10 | 8 => 5 | 9 => 10 | _ => 100
  have h (i : Fin 10) := k (b i.castSucc) (b i.succ) (by fin_cases i <;> norm_num [b]) (by
    fin_cases i <;> norm_num [b,F])
  choose r lo hi o using h
  have w : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i =>
    (hi i.castSucc).trans (lo i.succ)
  have s := w.injective
  have D : ∀ j, r j ∈ p.roots := by
    intro j
    rw [Polynomial.mem_roots q, Polynomial.IsRoot, m]
    exact o j
  have y : (Finset.univ.image r).card = 10 := by
    rw [Finset.card_image_of_injective _ s]
    simp
  have A : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (D j)
  have H : p.roots.toFinset.card ≤ 10 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans t)
  have J : Finset.univ.image r = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le A (by rw [y]; exact H)
  refine ⟨r,s,fun x => ?_⟩
  have h := Finset.ext_iff.mp J x
  simpa [Polynomial.mem_roots q,Polynomial.IsRoot,m] using h.symm

end l

theorem OMA.solution : type_of% @OMA.S_mo_403038.main := by
  refine ⟨-1 / 25000, 1 / 64, -4 / 25, 1 / 2, -4 / 25, -65 / 64, 1 / 25000, by norm_num,
    by norm_num, ?_⟩
  exact l.E
