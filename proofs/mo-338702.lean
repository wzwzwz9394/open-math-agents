import OMAStatements.S_mo_338702
/-!
# Side conditions are absorbed by a Laver working part, but not by a Cohen working part

Source: https://mathoverflow.net/questions/338702
Credit: @Kay0k1
-/
-- The pruned tree is written inline; the finite union of small sets comes from Finset.sup_induction.
open OMA.S_mo_338702 List
theorem OMA.solution : type_of% @OMA.S_mo_338702.main := by
  classical
  have R {Φ bad F s} : @Respects Φ bad F s s := fun f _ t n h h' => absurd (h'.trans h).length_le (by simp)
  have N {Φ bad s t} : @Respects Φ bad ∅ s t := by simp [Respects]
  refine ⟨fun U I h Φ bad hb => ⟨⟨fun c => ⟨⟨subset_rfl, prefix_rfl⟩, subset_rfl, R⟩, fun c d e h k => ⟨⟨h.1.1.trans k.1.1, k.1.2.trans h.1.2⟩, k.2.1.trans h.2.1, fun f hf t n a b => ?_⟩⟩, fun p q => ⟨fun h => ⟨h, subset_rfl, N⟩, And.left⟩, fun p q ⟨c, h, k⟩ => ⟨c.1, h.1, k.1⟩, fun p F => ⟨⟨{t ∈ p.nodes | Respects bad F p.stem t}, p.stem, ⟨p.3, R⟩, fun t h s k => ⟨p.4 t h.1 s k, fun f hf u n a b => h.2 f hf u n a (b.trans k)⟩, fun t h => p.5 t h.1, fun t k a => ?_⟩, ⟨fun t => And.left, prefix_rfl⟩, rfl, ?_, ?_⟩⟩,
    ⟨Set.finite_empty, fun _ h _ => h.union, fun _ h _ => h.sdiff⟩, fun f t => Set.finite_lt_nat _, by simp,
    fun G => ⟨⟨by simp, fun A a B b => by simpa using G.inter_mem a b, fun _ a _ => G.inter_mem a⟩, by simp⟩,
    fun J a => ⟨⟨∅, by simp⟩, fun A ⟨s, h⟩ B ⟨t, k⟩ => ⟨s ∪ t, (h.union k).subset fun x => ?_⟩, fun A l B ⟨t, k⟩ ⟨s, h⟩ => l ⟨s ∪ t, (h.union k).subset fun x => ?_⟩⟩,
    fun Φ bad f hf s s' h => ?_⟩
  · rcases prefix_or_prefix_of_prefix h.1.2 b with l | l
    · rcases prefix_concat_iff.1 l with l | l
      · exact k.2.2 f hf t n a (l ▸ prefix_rfl)
      · exact h.2.2 f (k.2.1 hf) t n l b
    · exact k.2.2 f hf t n a l
  · convert h.3 _ (p.6 t k.1 a) _ (Finset.sup_induction (s := F) (f := (bad · t)) h.1 h.2 fun f _ => hb f t) using 1
    ext n
    have := k.2
    simp [Finset.sup_set_eq_biUnion, Respects, prefix_concat_iff] at *
    grind
  · rintro ⟨r, G⟩ ⟨h, -⟩
    exact ⟨(r, G ∪ F), ⟨⟨subset_rfl, prefix_rfl⟩, Finset.subset_union_left, R⟩, ⟨fun t k => (h.1 k).1, h.2⟩, Finset.subset_union_right, (h.1 r.3).2⟩
  · intro x hx f hf k hk
    refine (hx (k + 1)).2 f hf _ _ ?_ (by rw [ofFn_succ', concat_eq_append]; exact prefix_rfl)
    rcases p.5 _ (hx k).1 with h | h
    · rw [h.eq_of_length_le (by simpa)]
    · exact h
  · simp
    grind
  · simp
    grind
  · obtain ⟨e, a, b⟩ := h (s', ∅) ⟨prefix_rfl, subset_rfl, R⟩
    obtain ⟨n, hn⟩ := hf e.1
    obtain ⟨c, k, l⟩ := h (e.1 ++ [n], ∅) ⟨a.1.trans (prefix_append ..), subset_rfl, N⟩
    exact l.2.2 f (by simp) e.1 n b.1 k.1 hn
