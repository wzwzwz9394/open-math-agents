import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1

-- Credit: @amp2600. Circulation improvement for @bigdegenenergy's reduction.
-- Count both orientations, as in twiceSize in mo-210576.R1.H2.R1.
open Finset

private lemma changeAtEdge : ∀ x y : ZMod 3,
    ((if x - y = 1 then 1 else 0) + (if -x - -y = 1 then 1 else 0) +
      (if y ≠ 0 ∧ x = y then 1 else 0) : ℕ) =
    (if x = 1 then 1 else 0) + (if -x = 1 then 1 else 0) +
      (if y ≠ 0 ∧ x = 0 then 1 else 0) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1.H1 := by
  intro V _ G f k balanced cost hf hk hsk hsum hlt
  let g (u v : V) := f u v - k u v
  have hg : balanced g := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u v h
      by_cases e : f u v = 0
      · apply hk u v
        intro h0
        exact h (by simp [g, e, h0])
      · exact hf.1.1 u v e
    · intro u v
      simp only [g, hf.1.2 u v, hsk u v, neg_sub_neg, neg_sub]
    · intro v
      simp only [g, sum_sub_distrib, hf.2, hsum, sub_zero]
  refine ⟨g, hg, ?_⟩
  let hits (a : V → V → ZMod 3) (v u : V) : ℕ := if a v u = 1 then 1 else 0
  have forward (a : V → V → ZMod 3) : (∑ v, ∑ u, hits a v u) = cost a := by
    simp only [cost, hits, sum_boole, Nat.cast_id]
  have reverse (a : V → V → ZMod 3) : (∑ v, ∑ u, hits a u v) = cost a :=
    sum_comm.trans (forward a)
  have point (v u : V) :
      hits g v u + hits g u v + (if k v u ≠ 0 ∧ f v u = k v u then 1 else 0) =
      hits f v u + hits f u v + (if k v u ≠ 0 ∧ f v u = 0 then 1 else 0) := by
    unfold hits g
    rw [hf.1.2 v u, hsk v u]
    exact changeAtEdge _ _
  have total := sum_congr (s₁ := (univ : Finset V)) rfl fun v _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun u _ => point v u
  simp only [sum_add_distrib, forward, reverse] at total
  omega
