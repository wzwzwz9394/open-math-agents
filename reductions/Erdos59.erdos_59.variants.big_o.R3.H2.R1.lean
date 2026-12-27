import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R3

open Filter SimpleGraph

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1

/-- Shearer's inequality on edge coordinates. Each edge occurs in half of the
cuts. For a down-set the projection onto a cut equals the family across it.
Taking the largest projection gives the square bound. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Set (SimpleGraph (Fin n))), IsLowerSet F →
    ∃ c : Fin n → Bool, (F.ncard : ℝ) ≤ ({G : SimpleGraph (Fin n) | G ∈ F ∧ ∀ u v : Fin n, G.Adj u v → c u ≠ c v}.ncard : ℝ) ^ 2

/-- Finite covering bound. Extend each member to a maximal one and count
subsets of its edge set, which has size at most the extremal number. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (H : SimpleGraph (Fin k)) (F : Set (SimpleGraph (Fin n))),
    (∀ G ∈ F, H.Free G) →
    (F.ncard : ℝ) ≤ ({G : SimpleGraph (Fin n) | Maximal (· ∈ F) G}.ncard : ℝ) * (2 : ℝ) ^ (extremalNumber n H : ℝ)

/-- The remaining enumeration problem only counts saturated subgraphs of
complete bipartite hosts. Saturation here tests missing cross edges only. -/
def H3 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), H.IsBipartite → ¬ H.IsAcyclic →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Fin n → Bool,
      ({G : SimpleGraph (Fin n) | Maximal (fun J : SimpleGraph (Fin n) =>
        H.Free J ∧ ∀ u v : Fin n, J.Adj u v → c u ≠ c v) G}.ncard : ℝ) ≤
        (2 : ℝ) ^ (C * (extremalNumber n H : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos59_erdos_59_variants_big_o_R3.H2 := by
  intro hcut hcover hsat k H hb ha
  obtain ⟨C, hC, h⟩ := hsat k H hb ha
  refine ⟨(C + 1) * 2, by positivity, ?_⟩
  filter_upwards [h] with n hn
  let F : Set (SimpleGraph (Fin n)) := {G | H.Free G}
  have hF : IsLowerSet F := by
    intro G J hGJ hJ
    exact fun h => hJ (SimpleGraph.IsContained.mono_right h hGJ)
  obtain ⟨c, hc⟩ := hcut n F hF
  have hu := hcover k n H {G : SimpleGraph (Fin n) | G ∈ F ∧ ∀ u v : Fin n, G.Adj u v → c u ≠ c v} (fun _ hg => hg.1)
  have hv := hu.trans (mul_le_mul_of_nonneg_right (hn c) (by positivity))
  refine hc.trans ((pow_le_pow_left₀ (by positivity) hv 2).trans ?_)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_of_eq (congrArg (fun x : ℝ => (2 : ℝ) ^ x) (by push_cast; ring))

end OMA.R_Erdos59_erdos_59_variants_big_o_R3_H2_R1
