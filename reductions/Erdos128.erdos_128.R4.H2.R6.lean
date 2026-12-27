import OMAReductions.R_Erdos128_erdos_128_R4

/-!
# Paired bipartite components of arbitrary sizes with a common independent outside set

Suppose each pair has equal opposing wing sizes, different pairs are anticomplete,
and every outside vertex has neighbors in at most one wing of each pair. The outside
set is independent. There is no bound on the number of pairs or outside-neighbor
patterns, no equality constraint across distinct pairs, and allowed model edges
may be absent. H1 closes this class at the sharp Erdős constant (the Petersen graph
is an example of equality). H2 is the untouched minimum-counterexample problem
restricted to graphs with no such layout. Not a proof of unrestricted Erdős #128.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R4_H2_R6

/-- The complete arbitrary-rank balanced paired-family theorem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ (E I : Type) [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]
      (bits : E → I → Bool) (f : V → E ⊕ I × Bool),
      (∀ u v, G.Adj u v → (match f u, f v with
        | .inl _, .inl _ => false
        | .inl e, .inr (i,b) => decide (bits e i = b)
        | .inr (i,b), .inl e => decide (bits e i = b)
        | .inr (i,b), .inr (j,c) => decide (i = j ∧ b ≠ c)) = true) →
      (∀ i : I, (Finset.univ.filter (fun v => f v = Sum.inr (i,false))).card =
        (Finset.univ.filter (fun v => f v = Sum.inr (i,true))).card) →
      ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
        50 * (G.induce (T : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The merged minimum-counterexample target after eliminating all balanced paired layouts. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.CliqueFree 3 →
    Even (Fintype.card V) →
    (∀ R : Finset V, R.card < Fintype.card V →
      ∃ S : Finset V, S ⊆ R ∧ 2 * S.card + 1 ≥ R.card ∧
        50 * (G.induce (S : Set V)).edgeSet.ncard ≤ R.card ^ 2) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (∀ (E I : Type) [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]
      (bits : E → I → Bool) (f : V → E ⊕ I × Bool),
      (∀ u v, G.Adj u v → (match f u, f v with
        | .inl _, .inl _ => false
        | .inl e, .inr (i,b) => decide (bits e i = b)
        | .inr (i,b), .inl e => decide (bits e i = b)
        | .inr (i,b), .inr (j,c) => decide (i = j ∧ b ≠ c)) = true) →
      (∀ i : I, (Finset.univ.filter (fun v => f v = Sum.inr (i,false))).card =
        (Finset.univ.filter (fun v => f v = Sum.inr (i,true))).card) →
      False) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R4.H2 := by
  intro good residual V inst G tf even smaller saturated alpha gain low bad
  classical
  apply residual V G tf even smaller saturated alpha gain low _ bad
  intro E I ie ii de di bits f map balanced
  obtain ⟨T, ts, tc⟩ := good V G tf E I bits f map balanced
  exact (not_lt_of_ge tc) (bad (T : Set V) (by rw [Set.ncard_coe_finset, ts]; omega))

end OMA.R_Erdos128_erdos_128_R4_H2_R6
