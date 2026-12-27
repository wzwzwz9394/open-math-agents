import OMAStatements.S_mo_208647
-- Ulam matrix: X is the countable union of the sets in one row and of the singletons up to y,
-- so each row has a positive set, and one column is chosen uncountably often.
open OMA.S_mo_208647 Set
theorem OMA.solution : type_of% @OMA.S_mo_208647.main := by
  have U : ¬ (univ : Set Omega1).Countable := by simp [Cardinal.countable_iff_lt_aleph_one, Omega1]
  refine (fun P => ⟨P, (fun Q => ⟨Q, fun I h p => ?_⟩) fun I h => ?_⟩) ?_
  · intro X _ c u I h
    choose f z using fun x => countable_iff_exists_injOn.1 (c x)
    have g y : ∃ n, {x | y < x ∧ f x y = n} ∉ I.carrier := by
      by_contra! g
      obtain ⟨e, k⟩ := ((countable_range fun n => {x | y < x ∧ f x y = n}).union (((c y).insert y).image singleton)).exists_eq_range ⟨_, .inl ⟨0, rfl⟩⟩
      refine h.2 (I.down _ _ (I.iUnion_mem e fun n => ?_) fun x _ => ?_)
      · obtain ⟨m, e⟩ | ⟨x, _, e⟩ := k ▸ mem_range_self n
        · exact e ▸ g m
        · exact e ▸ h.1 x
      · rw [← sUnion_range, ← k]
        obtain h | h := lt_or_ge y x
        · exact ⟨_, .inl ⟨f x y, rfl⟩, h, rfl⟩
        · exact ⟨{x}, .inr ⟨x, h.eq_or_lt, rfl⟩, rfl⟩
    choose g k using g
    have ⟨n, t⟩ : ∃ n, ¬ {y | g y = n}.Countable := by
      by_contra! h
      exact u ((countable_iUnion h).mono fun x _ => mem_iUnion.2 ⟨g x, rfl⟩)
    refine ⟨_, t, fun y => {x | y < x ∧ f x y = n}, ?_, ?_⟩
    · rintro y rfl
      exact k y
    · exact fun y _ w _ e => disjoint_left.2 fun x a b => e (z x a.1 b.1 (a.2.trans b.2.symm))
  · have ⟨S, s, A, a, d⟩ := P Omega1 (fun x => (Cardinal.countable_iff_lt_aleph_one _).2 (Cardinal.mk_Iio_ord_toType x)) U I h
    have ⟨e⟩ : Nonempty (Omega1 ↪ S) := by
      rw [← Cardinal.le_def, Cardinal.mk_ord_toType]
      exact not_lt.1 (s <| (Cardinal.countable_iff_lt_aleph_one _).2 ·)
    exact ⟨fun x => A (e x), fun x => a _ (e x).2, fun x y h => d _ (e x).2 _ (e y).2 (h <| e.injective <| Subtype.ext ·)⟩
  · have ⟨A, a, d⟩ := Q I h
    have ⟨x, _, y, _, e⟩ := not_subsingleton_iff.1 fun h => U h.countable
    exact (p (A x)).elim (a x) fun h => a y (I.down _ _ h (d x y e).subset_compl_left)
