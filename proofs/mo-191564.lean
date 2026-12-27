import OMAStatements.S_mo_191564

open LinearMap

-- Each exactness hypothesis is used as an equality kernel = range; the dimension formula is rank-nullity three times.
theorem OMA.solution : type_of% @OMA.S_mo_191564.main := by
  intro k _ A0 B0 H1 A1 B1 _ _ _ _ _ _ _ _ _ _ f0 i p f1 h0 h1 h2
  have a := h0.linearMap_ker_eq
  have b := h1.linearMap_ker_eq
  have c := h2.linearMap_ker_eq
  refine ⟨⟨f0.range.liftQ i a.ge, p.codRestrict _ fun x => (h2 _).2 ⟨x, rfl⟩, ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ a.le), fun ⟨y, t⟩ => ((h2 y).1 t).imp fun x => Subtype.ext, fun x => ?_⟩, ?_, fun _ _ => ?_⟩
  · rw [Submodule.range_liftQ, ← b, Subtype.ext_iff]
    rfl
  · rw [← ker_eq_bot, ← range_eq_top, a, ← c, range_eq_bot, ker_eq_top]
  · have : Module.Finite k H1 := .of_exact (g := p.rangeRestrict) (fun x => Subtype.ext_iff.trans (h1 x)) p.surjective_rangeRestrict
    have r := a ▸ i.finrank_range_add_finrank_ker
    have s := b ▸ p.finrank_range_add_finrank_ker
    have t := c ▸ f1.finrank_range_add_finrank_ker
    simp only [ne_eq, ← range_eq_bot, ← Submodule.finrank_eq_zero (R := k)]
    omega
