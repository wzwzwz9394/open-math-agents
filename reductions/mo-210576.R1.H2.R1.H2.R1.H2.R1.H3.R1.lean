import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.S_mo_210576
open scoped BigOperators

private theorem testOfSparse {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (len : V → ℕ) (shift : V → ℕ → ZMod 3)
    (closed : ∀ v, shift v (len v) = 0)
    (sparse : ∀ v i j, i < len v → j < len v → y ((n ^ i) v) ≠ 0 →
      y ((n ^ j) v) ≠ 0 → i = j) :
    ∀ v, shift v (len v) = 0 ∧ ∃ a : ZMod 3, ∀ i < len v,
      (y ((n ^ i) v) = 1 → a + shift v i = 0) ∧
      (y ((n ^ i) v) = 2 → a + shift v i ≠ 2) := by
  classical
  intro v
  refine ⟨closed v, ?_⟩
  have idle : ∀ a : ZMod 3,
      ((0 : ZMod 3) = 1 → a = 0) ∧ ((0 : ZMod 3) = 2 → a ≠ 2) := by
    decide +kernel
  by_cases existsMark : ∃ j < len v, y ((n ^ j) v) ≠ 0
  · obtain ⟨j, hj, marked⟩ := existsMark
    refine ⟨-shift v j, fun k hk => ?_⟩
    by_cases hz : y ((n ^ k) v) = 0
    · rw [hz]
      exact idle _
    · obtain rfl := sparse v k j hk hj hz marked
      refine ⟨fun _ => neg_add_cancel _, fun _ => ?_⟩
      rw [neg_add_cancel]
      decide +kernel
  · refine ⟨0, fun k hk => ?_⟩
    have hz : y ((n ^ k) v) = 0 := by
      by_contra h
      exact existsMark ⟨k, hk, h⟩
    rw [hz]
    exact idle _

private theorem testOfConstraints {V : Type} (n : Equiv.Perm V) (y : V → ZMod 3)
    (len : V → ℕ) (shift : V → ℕ → ZMod 3)
    (h : ∀ v,
      let e (i : ℕ) := y ((n ^ i) v)
      shift v (len v) = 0 ∧
        (∀ i j, i < len v → j < len v → e i = 1 →
          (e j = 1 → shift v j = shift v i) ∧ (e j = 2 → shift v j - shift v i ≠ 2)) ∧
        (¬ ∀ d : ZMod 3, ∃ i < len v, e i = 2 ∧ shift v i = d)) :
    ∀ v, shift v (len v) = 0 ∧ ∃ a : ZMod 3, ∀ i < len v,
      (y ((n ^ i) v) = 1 → a + shift v i = 0) ∧
      (y ((n ^ i) v) = 2 → a + shift v i ≠ 2) := by
  classical
  intro v
  obtain ⟨closed, leafChecks, centerChecks⟩ := h v
  refine ⟨closed, ?_⟩
  by_cases leaf : ∃ i < len v, y ((n ^ i) v) = 1
  · obtain ⟨i, hi, hLeaf⟩ := leaf
    refine ⟨-shift v i, fun j hj => ⟨?_, ?_⟩⟩
    · intro hOther
      rw [(leafChecks i j hi hj hLeaf).1 hOther, neg_add_cancel]
    · intro hCenter bad
      exact (leafChecks i j hi hj hLeaf).2 hCenter
        (by simpa only [sub_eq_add_neg, add_comm] using bad)
  · obtain ⟨d, hd⟩ := not_forall.mp centerChecks
    refine ⟨2 - d, fun k hk => ⟨?_, ?_⟩⟩
    · intro hLeaf
      exact False.elim (leaf ⟨k, hk, hLeaf⟩)
    · intro hCenter bad
      apply hd
      refine ⟨k, hk, hCenter, ?_⟩
      linear_combination bad

/-- Choose matching labels when the cycles cannot close with at most one mark per cycle.
    A mark with label one fixes the phase. The label-two marks cannot forbid all three phases. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let N := Fintype.card V
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ N →
    (¬ ∃ p : ℕ → V, (∀ v, ∃! i, i < N ∧ p i = v) ∧
      ∀ i, i + 1 < N → G.Adj (p i) (p (i + 1))) →
    ∀ f : V → V → ZMod 3,
    (∀ u v, f u v ≠ 0 → G.Adj u v) → (∀ u v, f v u = -f u v) → (∀ v, ∑ u, f u v = 2) →
    (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic →
    (∃ v, (Finset.univ.filter fun u => f v u ≠ 0).card = 3) →
    (¬ ∃ k : V → V → ZMod 3,
      (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 ∧
      (∀ u v, k u v ≠ 0 → G.Adj u v) ∧ (∀ u v, k v u = -k u v) ∧ (∀ v, ∑ u, k u v = 0) ∧
      (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
        (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0)) →
    ∀ m : V → V, Function.Involutive m → (∀ v, G.Adj v (m v)) →
    ∀ n : Equiv.Perm V, (∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v) →
    let L := Function.minimalPeriod (n : V → V)
    let D (y : V → ZMod 3) (v : V) (k : ℕ) :=
      ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
    (¬ ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧ (∀ v, D y v (L v) = 0) ∧
      ∀ v i j, i < L v → j < L v → y ((n ^ i) v) ≠ 0 → y ((n ^ j) v) ≠ 0 → i = j) →
    ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧ ∀ v,
      let e (i : ℕ) := y ((n ^ i) v)
      D y v (L v) = 0 ∧
      (∀ i j, i < L v → j < L v → e i = 1 →
        (e j = 1 → D y v j = D y v i) ∧ (e j = 2 → D y v j - D y v i ≠ 2)) ∧
      (¬ ∀ d : ZMod 3, ∃ i < L v, e i = 2 ∧ D y v i = d)

/-- Assemble the cycle tests into a single phase at each vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (n : Equiv.Perm V) (y : V → ZMod 3),
    let L := Function.minimalPeriod (n : V → V)
    let D (v : V) (k : ℕ) := ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
    (∀ v, D v (L v) = 0 ∧ ∃ a : ZMod 3, ∀ i < L v,
      (y ((n ^ i) v) = 1 → a + D v i = 0) ∧ (y ((n ^ i) v) = 2 → a + D v i ≠ 2)) →
    ∃ a : V → ZMod 3, ∀ v,
      ((y v = 1 → a v = 0) ∧ (y v = 2 → a v ≠ 2)) ∧ a (n v) = a v + (1 - y v)

/-- Decode the phases and matching labels into the eight vertex roles. -/
def H3 : Prop :=
  ∀ (V : Type) (n : Equiv.Perm V) (m : V → V) (y a : V → ZMod 3),
    (∀ v, y (m v) = -y v) →
    (∀ v, ((y v = 1 → a v = 0) ∧ (y v = 2 → a v ≠ 2)) ∧
      a (n v) = a v + (1 - y v)) →
    ∃ r : V → Fin 8, ∀ v,
      (r v = 0 ↔ r (n v) = 1) ∧ (r v = 1 ↔ r (n v) = 2) ∧
      (r v = 3 ↔ r (n v) = 4) ∧ (r v = 6 ↔ r (n v) = 5) ∧
      (r v = 7 ↔ r (m v) = 3 ∨ r (m v) = 5)

theorem main : H1 → H2 → H3 → OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro chooseLabels assemble decode V _ _ G _ cubic connected div noPath f hf forest
    branch noGain m hm mAdj n hn _
  classical
  let L := Function.minimalPeriod (n : V → V)
  let D (y : V → ZMod 3) (v : V) (k : ℕ) :=
    ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
  have labels : ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧
      ∀ v, D y v (L v) = 0 ∧ ∃ a : ZMod 3, ∀ i < L v,
        (y ((n ^ i) v) = 1 → a + D y v i = 0) ∧ (y ((n ^ i) v) = 2 → a + D y v i ≠ 2) := by
    by_cases hs : ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧
        (∀ v, D y v (L v) = 0) ∧
        ∀ v i j, i < L v → j < L v → y ((n ^ i) v) ≠ 0 → y ((n ^ j) v) ≠ 0 → i = j
    · obtain ⟨y, skew, closed, sparse⟩ := hs
      exact ⟨y, skew, testOfSparse n y L (D y) closed sparse⟩
    · obtain ⟨y, skew, constraints⟩ :=
        chooseLabels V G cubic connected div noPath f hf.1.1 hf.1.2 hf.2
          forest branch noGain m hm mAdj n hn hs
      exact ⟨y, skew, testOfConstraints n y L (D y) constraints⟩
  obtain ⟨y, skew, test⟩ := labels
  obtain ⟨a, ha⟩ := assemble V n y test
  exact decode V n m y a skew ha

end OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1
