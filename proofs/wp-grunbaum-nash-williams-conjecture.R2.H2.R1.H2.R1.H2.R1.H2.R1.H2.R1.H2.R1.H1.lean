import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.PDisc
open Classical
open DLinkDg
variable {V : Type*} {n : ℕ}

private theorem _proof_7 (D : PDisc V n) (P : Pairing n) (R : V → V → Prop)
    (hadj : ∀ {u v}, R u v → D.Γ.adj u v)
    (hω : ∀ u, ¬ R u D.ω)
    (hout : ∀ {u v w}, R u v → R u w → v = w)
    (hin : ∀ {u v w}, R u w → R v w → u = v)
    (hbal : ∀ v, (∀ i, D.t i ≠ v) → ((∃ u, R u v) ↔ ∃ w, R v w))
    (hend : ∀ i, (∃ u, R u (D.t i)) → ∀ w, ¬ R (D.t i) w)
    (hpair : ∀ i, (∃ w, R (D.t i) w) → Relation.TransGen R (D.t i) (D.t (P.π i)))
    (hfix : ∀ i, (∀ w, ¬ R (D.t i) w) → (∀ u, ¬ R u (D.t i)) → P.π i = i) : ∃ L : D.Linkage P, ∀ i, (L.path i).IsChain R ∨ (L.path i).reverse.IsChain R := by

  obtain ⟨Q, L, h1, h2, h3⟩ := D.exists_linkage_of_digraph R hadj hω hout hin hbal hend
  have hsrc : ∀ i, (∃ w, R (D.t i) w) → Q.π i = P.π i := by
    intro i hi
    obtain ⟨hc, hlast⟩ := h1 i hi
    have hp := L.isPath i
    obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hp.2.1
    have hno : ∀ w, ¬ R (D.t (Q.π i)) w := hend _ hlast
    have hmemP : D.t (P.π i) ∈ r := by
      refine mem_of_transGen (R := R) hout r (D.t i) (by rw [← hr]; exact hc) ?_ _ (hpair i hi)
      rw [← hr, hp.2.2]
      intro e he
      obtain rfl : D.t (Q.π i) = e := Option.some_inj.1 (Option.mem_def.1 he)
      exact hno
    have hinP : ∃ u, R u (D.t (P.π i)) := by
      obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 (hpair i hi)
      exact ⟨b, hb⟩
    have hl := getLast?_of_noOut (hend _ hinP) (L.path i) hc
      (by rw [hr]; exact List.mem_cons_of_mem _ hmemP)
    rw [hp.2.2, Option.some_inj] at hl
    exact D.t_inj hl
  have hQP : ∀ i, Q.π i = P.π i := by
    intro i
    by_cases hi : ∃ w, R (D.t i) w
    · exact hsrc i hi
    · by_cases hj : ∃ u, R u (D.t i)
      · have hs : ∃ w, R (D.t (Q.π i)) w := (h2 i hj).2
        have := hsrc _ hs
        rw [Q.invol] at this
        calc Q.π i = P.π (P.π (Q.π i)) := (P.invol _).symm
          _ = P.π i := by rw [← this]
      · have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
        have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
        rw [h3 i hfi hfu, hfix i hfi hfu]
  have hQeq : Q = P := by
    obtain ⟨πq, iq⟩ := Q
    obtain ⟨πp, ip⟩ := P
    congr 1
    funext i
    exact hQP i
  subst hQeq
  refine ⟨L, fun i => ?_⟩
  by_cases hi : ∃ w, R (D.t i) w
  · exact Or.inl (h1 i hi).1
  · by_cases hj : ∃ u, R u (D.t i)
    · exact Or.inr (h2 i hj).1
    · left
      have hfi : ∀ w, ¬ R (D.t i) w := fun w hw => hi ⟨w, hw⟩
      have hfu : ∀ u, ¬ R u (D.t i) := fun u hu => hj ⟨u, hu⟩
      have hp := L.isPath i
      rw [h3 i hfi hfu] at hp
      rw [hp.eq_singleton]
      exact List.isChain_singleton _

end GNW.PDisc
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @GNW.PDisc._proof_7
