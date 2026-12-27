import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open OMA.S_mo_210576
open scoped BigOperators

private theorem acyclicOfMinimal {V : Type} [Fintype V]
    (f : V → V → ZMod 3)
    (fSkew : ∀ u v, f v u = -f u v)
    (minimal : ∀ g : V → V → ZMod 3,
      (∀ u v, g u v ≠ 0 → f u v ≠ 0) →
      (∀ u v, g v u = -g u v) →
      (∀ v, ∑ u, g u v = ∑ u, f u v) →
      (∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0) ≤
        ∑ v, ∑ u, if g v u ≠ 0 then (1 : ℕ) else 0) :
    (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic := by
  classical
  let S := SimpleGraph.fromRel (fun u v => f u v ≠ 0)
  have hS (u v : V) (h : S.Adj u v) : f u v ≠ 0 := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with hu | hv
    · exact hu
    · rw [fSkew, neg_ne_zero] at hv
      exact hv
  intro a p cycle
  obtain ⟨k, kSkew, kSum, kSupport, kTrail⟩ := OMA.R_mo_210576_R1_H2_R1.walkFlux p
  have kAdj (u v : V) (h : k u v ≠ 0) : S.Adj u v :=
    (SimpleGraph.mem_edgeSet S).mp (p.edges_subset_edgeSet (kSupport u v h))
  let d := p.firstDart cycle.not_nil
  have edgeMem : s(d.fst, d.snd) ∈ p.edges :=
    List.mem_map.mpr ⟨d, p.firstDart_mem_darts _, rfl⟩
  have kNonzero : k d.fst d.snd ≠ 0 := kTrail cycle.isTrail _ _ edgeMem
  let scale := f d.fst d.snd / k d.fst d.snd
  let g (u v : V) := f u v - scale * k u v
  have subset (u v : V) (h : g u v ≠ 0) : f u v ≠ 0 := by
    by_contra! hz
    have hk : k u v = 0 := by
      by_contra hkn
      exact hS u v (kAdj u v hkn) hz
    exact h (by simp [g, hz, hk])
  have gSkew (u v : V) : g v u = -g u v := by
    dsimp only [g]
    rw [fSkew, kSkew, mul_neg, neg_sub]
    abel
  have gSum (v : V) : ∑ u, g u v = ∑ u, f u v := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, kSum, sub_self, mul_zero, sub_zero]
  have gZero : g d.fst d.snd = 0 := by
    dsimp only [g, scale]
    rw [div_mul_cancel₀ _ kNonzero, sub_self]
  have lePair (u v : V) : (if g u v ≠ 0 then (1 : ℕ) else 0) ≤
      (if f u v ≠ 0 then 1 else 0) := by
    by_cases h : g u v ≠ 0
    · simp [h, subset u v h]
    · simp [h]
  have hStrictPair : (if g d.fst d.snd ≠ 0 then (1 : ℕ) else 0) <
      (if f d.fst d.snd ≠ 0 then 1 else 0) := by
    simp [gZero, hS _ _ d.adj]
  have strict :
      (∑ v, ∑ u, if g v u ≠ 0 then (1 : ℕ) else 0) <
      ∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0 :=
    Finset.sum_lt_sum (fun v _ => Finset.sum_le_sum fun u _ => lePair v u)
      ⟨d.fst, Finset.mem_univ _, Finset.sum_lt_sum (fun u _ => lePair d.fst u)
        ⟨d.snd, Finset.mem_univ _, hStrictPair⟩⟩
  exact (Nat.not_lt_of_ge (minimal g subset gSkew gSum)) strict

-- Break support ties by maximizing the number of completed triples.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ p : ℕ → V, (∀ v, ∃! i, i < Fintype.card V ∧ p i = v) ∧
      ∀ i, i + 1 < Fintype.card V → G.Adj (p i) (p (i + 1))) →
    ∀ m : V → V, Function.Involutive m → (∀ v, G.Adj v (m v)) →
    ∀ n : Equiv.Perm V, (∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v) →
    let L := Function.minimalPeriod (n : V → V)
    let D (y : V → ZMod 3) (v : V) (k : ℕ) := ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
    let compatible (y : V → ZMod 3) (v : V) :=
      ∀ i j, i < L v → j < L v → y ((n ^ i) v) = 1 →
        (y ((n ^ j) v) = 1 → D y v j = D y v i) ∧
        (y ((n ^ j) v) = 2 → D y v j - D y v i ≠ 2)
    let balance (f : V → V → ZMod 3) :=
      (∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v) ∧ (∀ v, ∑ u, f u v = 2)
    let size (f : V → V → ZMod 3) := ∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0
    let deg (f : V → V → ZMod 3) (v : V) := (Finset.univ.filter fun u => f v u ≠ 0).card
    let triples (f : V → V → ZMod 3) :=
      (Finset.univ.filter fun v => deg f v = 2 ∧ ∀ u, f v u ≠ 0 → deg f u = 1).card
    (¬ ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧ (∀ v, D y v (L v) = 0 ∧ compatible y v ∧
        ((∃ i < L v, y ((n ^ i) v) = 1) ∨
          ∀ i j k, i < L v → j < L v → k < L v →
            y ((n ^ i) v) = 2 → y ((n ^ j) v) = 2 → y ((n ^ k) v) = 2 →
              i = j ∨ i = k ∨ j = k))) →
    ∀ f, balance f → (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic →
    (∀ g, balance g → size f ≤ size g) →
    (∀ g, balance g → size g = size f → triples g ≤ triples f) → ∀ v, deg f v ≠ 3

def H2 : Prop :=
  ∀ (V : Type) (n : Equiv.Perm V) (y : V → ZMod 3),
    let L := Function.minimalPeriod (n : V → V)
    let D (y : V → ZMod 3) (v : V) (k : ℕ) := ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
    let compatible (y : V → ZMod 3) (v : V) :=
      ∀ i j, i < L v → j < L v → y ((n ^ i) v) = 1 →
        (y ((n ^ j) v) = 1 → D y v j = D y v i) ∧
        (y ((n ^ j) v) = 2 → D y v j - D y v i ≠ 2)
    (∀ v, D y v (L v) = 0 ∧ compatible y v ∧
        ((∃ i < L v, y ((n ^ i) v) = 1) ∨
          ∀ i j k, i < L v → j < L v → k < L v →
            y ((n ^ i) v) = 2 → y ((n ^ j) v) = 2 → y ((n ^ k) v) = 2 →
              i = j ∨ i = k ∨ j = k)) →
    ∀ v, D y v (L v) = 0 ∧ compatible y v ∧
      (¬ ∀ d : ZMod 3, ∃ i < L v, y ((n ^ i) v) = 2 ∧ D y v i = d)

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 →
    ∀ (m : V → V), Function.Involutive m → (∀ v, G.Adj v (m v)) →
    ∀ n : Equiv.Perm V, (∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v) →
    let L := Function.minimalPeriod (n : V → V)
    let D (y : V → ZMod 3) (v : V) (k : ℕ) := ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
    let compatible (y : V → ZMod 3) (v : V) :=
      ∀ i j, i < L v → j < L v → y ((n ^ i) v) = 1 →
        (y ((n ^ j) v) = 1 → D y v j = D y v i) ∧
        (y ((n ^ j) v) = 2 → D y v j - D y v i ≠ 2)
    let balance (f : V → V → ZMod 3) :=
      (∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v) ∧ (∀ v, ∑ u, f u v = 2)
    ∀ f, balance f → (∀ v, (Finset.univ.filter fun u => f v u ≠ 0).card ≠ 3) →
    ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧ ∀ v, D y v (L v) = 0 ∧ compatible y v ∧
      (¬ ∀ d : ZMod 3, ∃ i < L v, y ((n ^ i) v) = 2 ∧ D y v i = d)

theorem main : H1 → H2 → H3 → OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro hMin hBounded hExtract V _ _ G _ N cubic conn div noPath
    initial adj skew sum _ _ _ m hm ma n hn L₀ D₀ _
  let L := Function.minimalPeriod (n : V → V)
  let D (y : V → ZMod 3) (v : V) (k : ℕ) := ∑ i ∈ Finset.range k, (1 - y ((n ^ i) v))
  let compatible (y : V → ZMod 3) (v : V) :=
    ∀ i j, i < L v → j < L v → y ((n ^ i) v) = 1 →
      (y ((n ^ j) v) = 1 → D y v j = D y v i) ∧
      (y ((n ^ j) v) = 2 → D y v j - D y v i ≠ 2)
  let balance (f : V → V → ZMod 3) :=
    (∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v) ∧ (∀ v, ∑ u, f u v = 2)
  let size (f : V → V → ZMod 3) := ∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0
  let deg (f : V → V → ZMod 3) (v : V) := (Finset.univ.filter fun u => f v u ≠ 0).card
  let triples (f : V → V → ZMod 3) :=
    (Finset.univ.filter fun v => deg f v = 2 ∧ ∀ u, f v u ≠ 0 → deg f u = 1).card
  by_cases hb : ∃ y : V → ZMod 3, (∀ v, y (m v) = -y v) ∧ (∀ v, D y v (L v) = 0 ∧ compatible y v ∧
        ((∃ i < L v, y ((n ^ i) v) = 1) ∨
          ∀ i j k, i < L v → j < L v → k < L v →
            y ((n ^ i) v) = 2 → y ((n ^ j) v) = 2 → y ((n ^ k) v) = 2 →
              i = j ∨ i = k ∨ j = k))
  · obtain ⟨y, hy, ht⟩ := hb
    exact ⟨y, hy, hBounded V n y ht⟩
  let P (s : ℕ) := ∃ f : V → V → ZMod 3, balance f ∧ size f = s
  have hExists : ∃ s, P s := ⟨size initial, initial, ⟨adj, skew, sum⟩, rfl⟩
  let Q (s : ℕ) := ∃ f : V → V → ZMod 3,
    balance f ∧ size f = Nat.find hExists ∧ Fintype.card V - triples f = s
  have hTies : ∃ s, Q s := by
    obtain ⟨g, hg, hs⟩ := Nat.find_spec hExists
    exact ⟨_, g, hg, hs, rfl⟩
  obtain ⟨f, hf, hsize, htriples⟩ := Nat.find_spec hTies
  have maxTriples (g : V → V → ZMod 3) (hg : balance g) (hs : size g = size f) :
      triples g ≤ triples f := by
    have hCompare := Nat.find_min' hTies
      (show Q (Fintype.card V - triples g) from ⟨g, hg, hs.trans hsize, rfl⟩)
    rw [← htriples] at hCompare
    have bound (j : V → V → ZMod 3) : triples j ≤ Fintype.card V :=
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    have hfBound := bound f
    have hgBound := bound g
    omega
  have optimal (g : V → V → ZMod 3) (hg : balance g) : size f ≤ size g := by
    rw [hsize]
    exact Nat.find_min' hExists ⟨g, hg, rfl⟩
  have forest : (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic := by
    apply acyclicOfMinimal f hf.2.1
    intro g subset skewG sumG
    exact optimal g ⟨fun u v h => hf.1 u v (subset u v h), skewG,
      fun v => (sumG v).trans (hf.2.2 v)⟩
  have free := hMin V G cubic conn div noPath m hm ma n hn hb f hf forest optimal maxTriples
  exact hExtract V G cubic m hm ma n hn f hf free

end OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
