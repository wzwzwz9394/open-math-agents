import OMAStatements.S_mo_394605

open LinearMap

-- For A → B → C exact, |B| = |im f| |im g|.
theorem h {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (e : Function.Exact f g) : Nat.card B = Nat.card (Set.range f) * Nat.card (Set.range g) :=
  Nat.card_congr g.quotKerEquivRange.toEquiv ▸ e.linearMap_ker_eq ▸ g.ker.card_eq_card_quotient_mul_card

theorem OMA.solution : type_of% @OMA.S_mo_394605.main := by
  refine ⟨fun i q d j a b c e s => have B := surjective_iff_eq_zero_of_exact b
    ⟨fun t => have u := (injective_iff_eq_zero_of_exact c).2 (B.1 t); ⟨u, e, s, ?_⟩, ?_, fun _ => ⟨⟨.ofBijective i ⟨a, B.2 (Subsingleton.elim _ _)⟩⟩, ⟨.ofBijective j ⟨(injective_iff_eq_zero_of_exact e).2 (Subsingleton.elim _ _), s⟩⟩⟩⟩, fun i q d j a b c e s => ?_, fun f a b => ⟨.ofBijective f ⟨a, b⟩⟩⟩
  · simp [h e, Nat.card_range_of_injective u, s.range_eq]
  · simp [h b, h c, h e, Nat.card_range_of_injective a, s.range_eq, mul_assoc]
  linarith [finrank_range_of_inj a, b.linearMap_ker_eq ▸ q.finrank_range_add_finrank_ker, c.linearMap_ker_eq ▸ d.finrank_range_add_finrank_ker, (e.linearEquivOfSurjective s).finrank_eq, d.range.finrank_quotient_add_finrank]
