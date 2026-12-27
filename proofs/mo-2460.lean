import OMAStatements.S_mo_2460
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Problem: mo-2460
-- Upstream: formal-conjectures statements/mo-2460.lean:0 (declaration OMA.S_mo_2460.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/2460 (Spinorbundle)
-- Crux: the sum of the off-diagonal route counts is the second
-- degree moment. Two square deficits then force equality everywhere.

open OMA.S_mo_2460 Finset
namespace Hits
open SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private lemma row (x : Fin n) : ∑ y, G.adjMatrix ℤ x y = G.degree x := by
  simp [adjMatrix_apply, ← neighborFinset_eq_filter]

private lemma total :
    ∑ x, ∑ y, routes G x y = ∑ x, (G.degree x : ℤ)^2 := by
  let A := G.adjMatrix ℤ
  have entry (x y : Fin n) : routes G x y =
      (A * A) x y + A x y - (if x = y then (G.degree x : ℤ) else 0) := by
    by_cases h : x = y
    · subst y
      unfold A
      rw [adjMatrix_mul_self_apply_self]
      simp [routes]
    · unfold A
      rw [← sq, adjMatrix_pow_apply_eq_card_walk,
        @Fintype.card_congr _ _ (G.fintypeSetWalkLength x y 2) _
          (G.walkLengthTwoEquivCommonNeighbors x y)]
      simp [routes, h, adjMatrix_apply]
  have sums (x : Fin n) : ∑ y, routes G x y = ∑ y, (A*A) x y := by
    simp only [entry, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    rw [show ∑ y, A x y = (G.degree x : ℤ) from row G x, add_sub_cancel_right]
  simp_rw [sums, Matrix.mul_apply]
  rw [sum_comm]
  have cols (z : Fin n) : ∑ x, A x z = (G.degree z : ℤ) := by
    simp_rw [show ∀ x, A x z = A z x from fun x => by
      simp only [A, adjMatrix_apply, adj_comm (v := x)]]
    exact row G z
  have calcRow (y : Fin n) : ∑ x, ∑ z, A x z * A z y = ∑ z, (G.degree z : ℤ) * A z y := by
    rw [sum_comm]
    simp_rw [← sum_mul, cols]
  simp_rw [calcRow]
  rw [sum_comm]
  simp_rw [← mul_sum, show ∀ z, ∑ y, A z y = (G.degree z : ℤ) from row G, sq]

private lemma squares {ι : Type} [Fintype ι] (f : ι → ℤ) (b : ℤ) :
    (∑ i, (f i - b)^2) =
      (∑ i, (f i)^2) - 2*b*(∑ i, f i) + Fintype.card ι * b^2 := by
  simp_rw [show ∀ i, (f i - b)^2 = (f i)^2 - 2*b*f i + b^2 from fun i => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

private def err (u : ℤ) (x y : Fin n) : ℤ :=
  if x = y then 0 else (routes G x y - u)^2

private lemma errSum (u : ℤ) :
    ∑ x, ∑ y, err G u x y = collisions G - 2*u*(∑ x, (G.degree x : ℤ)^2) +
      (n : ℤ)*(n-1 : ℤ)*u^2 := by
  have each (x y : Fin n) : err G u x y = (routes G x y - u)^2 -
        (if x = y then u^2 else 0) := by
    by_cases h : x = y <;> simp [h, err, routes]
  simp_rw [each, sum_sub_distrib, squares, sum_ite_eq, if_pos (mem_univ _)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, total, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, collisions]
  ring

private lemma attain (k μ : ℕ) (hu : 1 ≤ μ)
    (hk : (k : ℤ)^2 = (n-1 : ℤ)*μ) : challenge n k (μ-1) μ ((n : ℤ)*k^2*μ) := by
  intro G inst hd
  have hd' : ∑ x, (G.degree x : ℤ) = (n : ℤ)*k := by
    rw [← Nat.cast_sum, hd, Nat.cast_mul]
  let D := ∑ x, ((G.degree x : ℤ) - k)^2
  let E := ∑ x, ∑ y, err G μ x y
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hn (x y : Fin n) : 0 ≤ err G μ x y := by
    unfold err
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hE : 0 ≤ E := sum_nonneg fun x _ => sum_nonneg fun y _ => hn x y
  have pos : 0 < 2*(μ : ℤ) := by omega
  have eqn : collisions G = (n : ℤ)*k^2*μ + E + 2*μ*D := by
    unfold E D
    rw [errSum, squares, hd', Fintype.card_fin]
    linear_combination (n : ℤ)*μ*hk
  have hd0 : D = 0 ↔ G.IsRegularOfDegree k := by
    unfold D
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sq_eq_zero_iff, sub_eq_zero, IsRegularOfDegree]
  have he0 : E = 0 ↔ ∀ x y, x ≠ y → routes G x y = μ := by
    unfold E
    rw [sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => hn x y)]
    simp only [mem_univ, forall_const, sum_eq_zero_iff_of_nonneg (fun _ _ => hn _ _)]
    constructor
    · intro h x y ne
      simpa [err, ne, sq_eq_zero_iff, sub_eq_zero] using h x y
    · intro h x y
      by_cases ne : x = y
      · simp [err, ne]
      · simp [err, ne, h x y ne]
  have hh := mul_nonneg pos.le hD
  constructor
  · omega
  constructor
  · intro h
    have d0 := hd0.mp ((mul_eq_zero.mp (show 2*(μ : ℤ)*D = 0 by omega)).resolve_left pos.ne')
    have e0 := he0.mp (by omega)
    refine ⟨Fintype.card_fin _, d0, ?_, ?_⟩
    · intro x y ha
      have hh := e0 x y ha.ne
      simp only [routes, if_neg ha.ne, if_pos ha] at hh
      omega
    · intro x y hxy hno
      have hh := e0 x y hxy
      simp only [routes, if_neg hxy, if_neg hno] at hh
      omega
  · intro h
    have d0 := hd0.mpr h.regular
    have e0 : E = 0 := by
      refine he0.mpr fun x y hxy => ?_
      by_cases ha : G.Adj x y
      · simp only [routes, if_neg hxy, if_pos ha, h.of_adj x y ha]
        omega
      · simp [routes, hxy, ha, h.of_not_adj hxy ha]
    rw [eqn, d0, e0, mul_zero, add_zero, add_zero]

end Hits

theorem OMA.solution : type_of% @OMA.S_mo_2460.main := by
  constructor
  · exact Hits.attain (n := 99) 14 2 (by decide) (by decide)
  · exact Hits.attain (n := 3250) 57 1 (by decide) (by decide)
