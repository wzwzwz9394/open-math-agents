import OMAReductions.R_mo_210576_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_210576_R1_H2_R1_H2_R1

open OMA.S_mo_210576
open scoped BigOperators

private theorem surplus {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cubic : G.IsRegularOfDegree 3) (f : V → V → ZMod 3)
    (hAdj : ∀ u v, f u v ≠ 0 → G.Adj u v) (skew : ∀ u v, f v u = -f u v)
    (hSum : ∀ v, ∑ u, f u v = 2) :
    3 * (∑ v, (Finset.univ.filter fun u => f v u = 1).card) =
      2 * Fintype.card V +
        3 * (Finset.univ.filter fun v => (Finset.univ.filter fun u => f v u ≠ 0).card = 3).card := by
  let out (v : V) := (Finset.univ.filter fun u => f v u = 1).card
  let inc (v : V) := (Finset.univ.filter fun u => f u v = 1).card
  let deg (v : V) := (Finset.univ.filter fun u => f v u ≠ 0).card
  have hd (v : V) : deg v = out v + inc v := by
    have pair (u : V) :
        (if f v u ≠ 0 then (1 : ℕ) else 0) =
          (if f v u = 1 then 1 else 0) + (if f u v = 1 then 1 else 0) := by
      rw [skew v u]
      generalize f v u = z
      fin_cases z <;> decide +kernel
    simpa only [Finset.sum_boole, Nat.cast_id, Finset.sum_add_distrib, deg, out, inc] using
      (Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun u _ => pair u))
  have bound (v : V) : deg v ≤ 3 := by
    have hsub : (Finset.univ.filter fun u => f v u ≠ 0) ⊆ G.neighborFinset v := by
      intro u hu
      exact (G.mem_neighborFinset v u).mpr (hAdj v u (Finset.mem_filter.mp hu).2)
    exact (Finset.card_le_card hsub).trans_eq (cubic v)
  have modSum (v : V) : (inc v : ZMod 3) - (out v : ZMod 3) = 2 := by
    have point (u : V) :
        f u v = (if f u v = 1 then (1 : ZMod 3) else 0) - (if f v u = 1 then 1 else 0) := by
      rw [skew u v]
      generalize f u v = z
      apply ZMod.val_injective 3
      fin_cases z <;> decide +kernel
    calc
      _ = ∑ u, ((if f u v = 1 then (1 : ZMod 3) else 0) - (if f v u = 1 then 1 else 0)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_boole, inc, out]
      _ = _ := by simp only [← point, hSum]
  have table (a b : ℕ) (h : a + b ≤ 3) (z : (b : ZMod 3) - a = 2) :
      2 * a + b = 2 + 3 * (if a + b = 3 then 1 else 0) := by
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | (revert z; decide +kernel)
  have atVertex (v : V) : 2 * out v + inc v = 2 + 3 * (if deg v = 3 then 1 else 0) := by
    rw [hd]
    exact table _ _ ((hd v).symm.trans_le (bound v)) (modSum v)
  have transpose : (∑ v, inc v) = ∑ v, out v := by
    have swap : (∑ v : V, ∑ u : V, if f u v = 1 then (1 : ℕ) else 0) =
        ∑ v : V, ∑ u : V, if f v u = 1 then (1 : ℕ) else 0 := Finset.sum_comm
    simpa only [Finset.sum_boole, Nat.cast_id, inc, out] using swap
  change 3 * (∑ v, out v) = 2 * Fintype.card V + 3 * (Finset.univ.filter fun v => deg v = 3).card
  calc
    _ = ∑ v, (2 * out v + inc v) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, transpose]
      omega
    _ = _ := by
      simp only [atVertex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.sum_boole, Nat.cast_id]
      omega

/-- Subtracting a circulation improves the balance when more entries are canceled than added. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f k : V → V → ZMod 3),
    let balanced (g : V → V → ZMod 3) :=
      ((∀ u v, g u v ≠ 0 → G.Adj u v) ∧ (∀ u v, g v u = -g u v)) ∧
      ∀ v, ∑ u, g u v = 2
    let cost (g : V → V → ZMod 3) := ∑ v, (Finset.univ.filter fun u => g v u = 1).card
    balanced f → (∀ u v, k u v ≠ 0 → G.Adj u v) → (∀ u v, k v u = -k u v) →
    (∀ v, ∑ u, k u v = 0) →
    (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
      (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0) →
    ∃ g, balanced g ∧ cost g < cost f

/-- Find Hall centers when no circulation with at most two branch vertices gives an improvement. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ p : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ p i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (p i) (p (i + 1))) →
    ∀ f : V → V → ZMod 3,
      (((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
        ∀ v, ∑ u, f u v = 2) →
      (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic →
      (∃ v, (Finset.univ.filter fun u => f v u ≠ 0).card = 3) →
      (¬ ∃ k : V → V → ZMod 3,
        (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 ∧
        (∀ u v, k u v ≠ 0 → G.Adj u v) ∧
        (∀ u v, k v u = -k u v) ∧ (∀ v, ∑ u, k u v = 0) ∧
        (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
          (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0)) →
      ∃ C : Finset V, 3 * C.card = Fintype.card V ∧
        ∀ S : Finset (↥C × Fin 2), S.card ≤
          (S.biUnion fun i => (Finset.univ : Finset {u : V // u ∉ C}).filter
            fun u => G.Adj u.val i.1.val).card

/-- Hall's condition for two slots per center gives a balance at the budget. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ C : Finset V, 3 * C.card = Fintype.card V →
      (∀ S : Finset (↥C × Fin 2), S.card ≤
        (S.biUnion fun i => (Finset.univ : Finset {u : V // u ∉ C}).filter
          fun u => G.Adj u.val i.1.val).card) →
      ∃ g : V → V → ZMod 3,
        (((∀ u v, g u v ≠ 0 → G.Adj u v) ∧ (∀ u v, g v u = -g u v)) ∧
          ∀ v, ∑ u, g u v = 2) ∧
        3 * (∑ v, (Finset.univ.filter fun u => g v u = 1).card) = 2 * Fintype.card V

theorem main : H1 → H2 → H3 → OMA.R_mo_210576_R1_H2_R1.H2 := by
  intro move centers decode V _ _ G _ cubic connected div noPath targetBalanced targetCost f hf forest hOver
  classical
  by_cases h : ∃ k : V → V → ZMod 3,
        (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 ∧
        (∀ u v, k u v ≠ 0 → G.Adj u v) ∧
        (∀ u v, k v u = -k u v) ∧ (∀ v, ∑ u, k u v = 0) ∧
        (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
          (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0)
  · obtain ⟨k, _, hEdges, skew, sum, gain⟩ := h
    exact move V G f k hf hEdges skew sum gain
  · have hBranch : ∃ v, (Finset.univ.filter fun u => f v u ≠ 0).card = 3 := by
      have hSize := surplus G cubic f hf.1.1 hf.1.2 hf.2
      dsimp only [targetCost] at hOver
      by_contra! hNone
      simp [hNone] at hSize
      omega
    obtain ⟨C, hC, hall⟩ := centers V G cubic connected div noPath f hf forest hBranch h
    obtain ⟨g, hg, budget⟩ := decode V G C hC hall
    refine ⟨g, hg, ?_⟩
    dsimp only [targetCost] at hOver ⊢
    omega

end OMA.R_mo_210576_R1_H2_R1_H2_R1
