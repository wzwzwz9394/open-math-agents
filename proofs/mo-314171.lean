import OMAStatements.S_mo_314171

open OMA.S_mo_314171

def imp (p q : Fm) := Fm.neg (.and p (.neg q))

def tr := Fm.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.mem 0 2))))

def od := Fm.and tr (.all (imp (.mem 0 1) tr))

variable {M : Type} {E : M → M → Prop}

lemma so {v x} : Sat E (cons x v) od ↔ Ord E x := by
  simp only [od, tr, imp, Sat, not_and, not_not]
  rfl

lemma om {x y} (h : Ord E x) (i : E y x) : Ord E y :=
  ⟨h.2 y i, fun z j => h.2 z (h.1 y i z j)⟩

-- Every natural number of the model lies in the infinite set I: take a minimal counterexample.
lemma oe (h : IsZF E) : ∃ I, ∀ t, Nat' E t → E t I := by
  obtain ⟨I, ⟨e, a, b⟩, c⟩ := h.infinity
  refine ⟨I, fun t i => ?_⟩
  have s y (j : y = t ∨ E y t) (k : ∀ k, E k y → E k I) : E y I := by
    obtain l | ⟨m, l⟩ := i.2 y j
    · rwa [h.ext y e fun z => by simp [l, b]]
    · obtain ⟨s, p, q⟩ := c m (k m ((l m).2 (.inr rfl)))
      rwa [h.ext y s fun z => by rw [l, q]]
  refine s t (.inl rfl) ?_
  by_contra! ⟨k, l, m⟩
  obtain ⟨d, n⟩ := h.separation (.neg (.mem 0 1)) (fun _ => I) t
  obtain ⟨y, p, q⟩ := h.foundation d ⟨k, (n k).2 ⟨l, m⟩⟩
  obtain ⟨u, w⟩ := (n y).1 p
  exact w (s y (.inr u) fun k j => by_contra fun o => q k j ((n k).2 ⟨i.1.1 y u k j, o⟩))

-- Collection turns the names in I into a set of all ordinals (Burali-Forti).
lemma nn (m : Nonempty M) (h : IsZF E) (φ : Fm) (f : Functional E φ) : ¬AllNamed E φ := by
  intro a
  let v (_ : ℕ) := m.some
  obtain ⟨I, i⟩ := oe h
  obtain ⟨N, n⟩ := h.separation (.neg (.all (.neg (.and od φ)))) v I
  simp only [Sat, so, not_forall, not_not] at n
  obtain ⟨b, j⟩ := h.replacement (.and od φ) v N fun x k => by simpa only [Sat, so] using ((n x).1 k).2
  obtain ⟨c, k⟩ := h.separation od v b
  have l x : E x c ↔ Ord E x := by
    rw [k, so]
    refine ⟨And.right, fun o => ⟨?_, o⟩⟩
    obtain ⟨t, p, q⟩ := a v x o
    obtain ⟨y, r, s, u⟩ := j t ((n t).2 ⟨i t p, x, o, q⟩)
    exact f v t x y p o (so.1 s) q u ▸ r
  have o := (l c).2 ⟨fun y i z j => (l z).2 (om ((l y).1 i) j), fun y i => ((l y).1 i).1⟩
  obtain ⟨s, p⟩ := h.pair c c
  simp only [or_self] at p
  obtain ⟨y, q, r⟩ := h.foundation s ⟨c, (p c).2 rfl⟩
  cases (p y).1 q
  exact r _ o q

theorem OMA.solution : type_of% @OMA.S_mo_314171.main := by
  refine ⟨fun T φ h => ?_, fun M E s φ f a u i D r c d w j k x o => ?_⟩
  · have k M E m i : ¬AllNamed E φ := nn m (h M E m i).1 φ (h M E m i).2
    exact ⟨k, fun C c p q => c p q fun M E m i a => (k M E m i a).elim⟩
  · have (b : {b // E b x}) : ∃ n : {n // D n}, Sat E (cons b.1 (cons (u n) fun _ => x)) φ := by
      obtain ⟨t, p, q⟩ := a (fun _ => x) b (om o b.2)
      obtain ⟨n, rfl⟩ := (i t).1 p
      exact ⟨⟨n, j _ _ _ (om o b.2) q⟩, q⟩
    choose g l using this
    have m b c (h : r (g b) (g c)) : E b.1 c.1 := k _ _ _ _ _ (g b).2 (g c).2 h (om o b.2) (om o c.2) (l b) (l c)
    have n : g.Injective := fun b c h => Subtype.ext (f _ (u (g c)) b c ((i _).2 ⟨_, rfl⟩) (om o b.2) (om o c.2) (h ▸ l b) (l c))
    let e : (fun b c : {b // E b x} => E b.1 c.1) ↪r (fun a b : {n // D n} => r a.1 b.1) := ⟨⟨g, n⟩, fun {b c} => ⟨m b c, fun h => by
      rcases trichotomous_of (fun a b : {n // D n} => r a.1 b.1) (g b) (g c) with i | i | i
      · exact i
      · cases n i
        exact (s _ _ h h).elim
      · exact (s _ _ h (m _ _ i)).elim⟩⟩
    refine ⟨e.isWellOrder, ?_⟩
    have := e.isWellOrder
    rcases (Ordinal.type_le_iff'.2 ⟨e⟩).eq_or_lt with h | h
    · exact ⟨D, r, c, d, w, h.symm⟩
    · obtain ⟨y, h⟩ := Ordinal.typein_surj _ h
      let q : (fun a b : {n // D n ∧ r n y} => r a.1 b.1) ≃r Subrel (fun a b : {n // D n} => r a.1 b.1) (r · y) := ⟨(Equiv.subtypeSubtypeEquivSubtypeInter D (r · y)).symm, .rfl⟩
      have z := q.toRelEmbedding.isWellOrder
      obtain ⟨_, c⟩ := c
      obtain ⟨_, d⟩ := id d
      exact ⟨_, r, ⟨Classical.decPred _, (Primrec.and.to_comp.comp c (d.comp (Computable.id.pair (.const y.1)))).of_eq fun n => Bool.eq_iff_iff.2 (by simp)⟩, ‹_›, z, h ▸ Ordinal.type_eq.2 ⟨q⟩⟩
