import OMAStatements.S_b2_tcs_7035
import Mathlib

namespace OMA.S_b2_tcs_7035

/- Exactness and the `3^(k+1)` call bound of `solveTournamentDFVS`. With no directed triangle
outside `S`, the edge relation of a tournament outside `S` is transitive, so it has no cycle. -/
lemma dfvs_spec {n : ℕ} {G : Digraph n} (hT : IsTournament G) (k : ℕ) (S : Finset (Fin n)) :
    ((solveTournamentDFVS G k S).1 = true ↔
        ∃ T : Finset (Fin n), S ⊆ T ∧ T.card ≤ S.card + k ∧ IsDFVS G T) ∧
      2 * (solveTournamentDFVS G k S).2 + 1 ≤ 3 ^ (k + 1) := by
  have N : ∀ {S}, findTriangle G S = none → IsDFVS G S := by
    intro S h
    have : IsTrans (Fin n) (inducedRel G S) := by
      refine ⟨fun a b c ⟨ha, hb, hab⟩ ⟨_, hc, hbc⟩ => ⟨ha, hc, ?_⟩⟩
      rcases eq_or_ne a c with rfl | hne
      · simp [(hT.2 _ _ (by rintro rfl; simp [hT.1] at hab)).1 hab] at hbc
      · refine (hT.2 a c hne).2 (Bool.eq_false_iff.2 fun hca => ?_)
        simpa [ha, hb, hc, hab, hbc, hca] using List.find?_eq_none.1 h (a, b, c) (by simp)
    intro v hv
    rw [Relation.transGen_eq_self] at hv
    exact absurd hv.2.2 (by simp [hT.1])
  have Sm : ∀ {S a b c}, findTriangle G S = some (a, b, c) → ∀ T, IsDFVS G T →
      a ∈ T ∧ a ∉ S ∨ b ∈ T ∧ b ∉ S ∨ c ∈ T ∧ c ∉ S := by
    intro S a b c h T hD
    have := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hbc⟩, hca⟩ := this
    simp only [ha, hb, hc, not_false_eq_true, and_true]
    by_contra! h'
    exact hD a (.head ⟨h'.1, h'.2.1, hab⟩ (.head ⟨h'.2.1, h'.2.2, hbc⟩ (.single ⟨h'.2.2, h'.1, hca⟩)))
  induction k generalizing S <;> unfold solveTournamentDFVS <;>
    rcases hf : findTriangle G S with _ | ⟨a, b, c⟩
  any_goals exact ⟨iff_of_true rfl ⟨S, subset_rfl, by omega, N hf⟩, Nat.le_self_pow (by omega) 3⟩
  · exact ⟨iff_of_false Bool.false_ne_true fun ⟨T, h1, h2, h3⟩ => by
      rcases Sm hf T h3 with ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx⟩ <;>
        exact hx (Finset.eq_of_subset_of_card_le h1 h2 ▸ h), Nat.le_self_pow (by omega) 3⟩
  · rename_i k ih
    have := (ih (insert a S)).2
    have := (ih (insert b S)).2
    have := (ih (insert c S)).2
    refine ⟨?_, by dsimp only; rw [pow_succ]; omega⟩
    simp only [Bool.or_eq_true]
    refine ⟨?_, fun ⟨T, h1, h2, h3⟩ => ?_⟩
    · rintro ((h | h) | h) <;> obtain ⟨T, h1, h2, h3⟩ := (ih _).1.1 h <;>
        exact ⟨T, (Finset.subset_insert _ S).trans h1,
          h2.trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) k).trans_eq (by omega)), h3⟩
    · rcases Sm hf T h3 with ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx⟩ <;>
        simp [(ih _).1.2 ⟨T, Finset.insert_subset h h1,
          by rw [Finset.card_insert_of_notMem hx]; omega, h3⟩]

end OMA.S_b2_tcs_7035

/- Parts 2-4: topological numbering (count of predecessors), forced self-loops, the
source/sink rule (`v` is never an inner vertex of a walk) and the cycle-packing bound. -/
theorem OMA.solution :
    type_of% @OMA.S_b2_tcs_7035.main :=
  open OMA.S_b2_tcs_7035 in
  ⟨fun G k hT => by simpa using dfvs_spec hT k ∅,
    fun G S => by
      classical
      exact ⟨fun h => ⟨fun v => (Finset.univ.filter (Relation.TransGen (inducedRel G S) · v)).card,
        fun u v hu hv huv => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
          simp at hx ⊢; exact hx.tail ⟨hu, hv, huv⟩).2
            ⟨u, by simp; exact .single ⟨hu, hv, huv⟩, by simpa using h u⟩)⟩,
        fun ⟨f, hf⟩ v hv => lt_irrefl _ (Relation.transGen_eq_self.le _ _
          (Relation.TransGen.lift (p := (· < ·)) f (fun a b h => hf a b h.1 h.2.1 h.2.2) _ _ hv))⟩,
    fun G S v => ⟨fun h hD => not_not.1 fun hv => hD v (.single ⟨hv, hv, h⟩), fun hdeg => by
      have K : ∀ {a b}, inducedRel G (S.erase v) a b → a ≠ v → b ≠ v → inducedRel G S a b :=
        fun h ha hb => ⟨by simpa [ha] using h.1, by simpa [hb] using h.2.1, h.2.2⟩
      have M : ∀ {a b c}, inducedRel G (S.erase v) a b →
          Relation.TransGen (inducedRel G (S.erase v)) b c → b ≠ v := fun h1 h2 e => by
        obtain ⟨_, h, -⟩ := Relation.TransGen.head'_iff.1 h2
        rcases hdeg with hd | hd <;> simp [inducedRel, e, hd] at h1 h
      refine ⟨fun h x hx => h x ?_, fun h x hx => h x (Relation.TransGen.mono (r := inducedRel G S)
        (fun a b h => ⟨by simp [h.1], by simp [h.2.1], h.2.2⟩) _ _ hx)⟩
      obtain ⟨p, -, hp⟩ := Relation.TransGen.tail'_iff.1 hx
      exact (Relation.TransGen.head_induction_on
        (motive := fun a _ => a ≠ v → Relation.TransGen (inducedRel G S) a x) hx
        (fun h ha => .single (K h ha (M hp hx)))
        fun h h' ih ha => .head (K h ha (M h h')) (ih (M h h'))) (M hp hx)⟩,
    fun G F hdisj hcyc S hD => by
      have : ∀ i, ∃ u ∈ F i, u ∈ S := fun i => by
        by_contra! h
        obtain ⟨v, -, hv⟩ := hcyc i
        exact hD v (Relation.TransGen.mono (fun a b h' => ⟨h a h'.1, h b h'.2.1, h'.2.2⟩) _ _ hv)
      choose f hf hS using this
      simpa using Finset.card_le_card_of_injOn (s := .univ) f (fun i _ => hS i) fun i _ j _ h =>
        not_not.1 fun hne => Finset.disjoint_left.1 (hdisj i j hne) (hf i) (h ▸ hf j)⟩
