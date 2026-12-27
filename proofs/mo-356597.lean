import OMAStatements.S_mo_356597
-- Idea: one lemma M (from Mathlib's maximal chain of a relation): every family W has a subfamily V of size below c
-- such that A minus the union of V lies in I for all A in W. It gives both genericity and uniform covering.
open Cardinal OMA.S_mo_356597 Set

theorem OMA.solution : type_of% @OMA.S_mo_356597.main := by
  intro X c l B r s b
  have J {S : Set (Set X)} (h : S.Finite) : #S < c := (lt_aleph0_iff_set_finite.2 h).trans_le r.1
  have Q A (a : A ∈ B) V (v : V ⊆ B) (w : #V < c) : A \ ⋃₀ V ∈ B := by
    simpa [Set.sdiff_eq] using b.compl _ (b.union (insert Aᶜ V) (insert_subset (b.compl _ a) v)
      ((mk_insert_le.trans_lt (add_lt_of_lt r.1 w (one_lt_aleph0.trans_le r.1))).trans s))
  have G I (i : IsIdeal l B I) (d : ChainCond c B I) :
      (∀ W ⊆ B, ∃ V ⊆ W, #V < c ∧ ∀ A ∈ W, A \ ⋃₀ V ∈ I) ∧ ∀ x, IsGeneric B I x ↔ ∀ A ∈ I, x ∉ A := by
    have M W (w : W ⊆ B) : ∃ V ⊆ W, #V < c ∧ ∀ A ∈ W, A \ ⋃₀ V ∈ I := by
      let P := {C // C ∈ B \ I ∧ ∃ A ∈ W, C ⊆ A}
      choose f g h using fun C : P => C.2.2
      let R (C D : P) := C.1 ∩ D.1 ∈ I
      let ⟨m, n⟩ := maxChain_spec (r := R)
      have k : #(f '' maxChain R) < c := mk_image_le.trans_lt (mk_image_eq Subtype.val_injective ▸
        d (Subtype.val '' maxChain R) (by grind) (by
          rintro _ ⟨p, a, rfl⟩ _ ⟨q, e, rfl⟩ t
          have := m a e (by grind)
          grind [inter_comm]))
      have o := i.union ∅ (by simp) ((J finite_empty).trans s)
      refine ⟨_, by grind, k, fun A a => by_contra fun e => ?_⟩
      have z q (t : q ∈ maxChain R) : (A \ ⋃₀ (f '' maxChain R)) ∩ q.1 = (⋃₀ ∅ : Set X) := by
        ext x
        simp
        grind
      have := n (m.insert (a := ⟨_, ⟨Q A (w a) _ (by grind) k, e⟩, A, a, sdiff_subset⟩)
        fun q t _ => .inl (z q t ▸ o)) (subset_insert _ _)
      exact e (inter_self (A \ _) ▸ z _ (this ▸ mem_insert _ _) ▸ o)
    refine ⟨M, fun x => ⟨fun h A a e => h.1 A (i.sub a) e a, fun h => ⟨fun A _ a e => h A e a,
      fun A _ C _ a e => by_contra (h _ e ⟨a, ·⟩), fun A a C e j k => ⟨?_, (h _ · ⟨j, k⟩)⟩, fun D d => ?_⟩⟩⟩
    · simpa [Set.sdiff_eq] using Q A a {Cᶜ} (by simpa using b.compl _ e) (J (toFinite _))
    · have p := d.1.trans sdiff_subset
      let ⟨V, v, w, m⟩ := M D p
      by_contra n
      let ⟨C, e, f⟩ := d.2 (⋃₀ V)ᶜ ⟨b.compl _ (b.union _ (v.trans p) (w.trans s)), fun e => h _ e fun ⟨A, a, q⟩ => n ⟨A, v a, q⟩⟩
      apply (d.1 e).2
      convert i.union {_, _} (insert_subset f (singleton_subset_iff.2 (m C e))) ((J (toFinite _)).trans s)
      simp
  refine ⟨fun I i d => (G I i d).2, fun Y => ⟨fun ⟨F, f⟩ => ?_, fun ⟨I, i, d, h⟩ => ?_⟩⟩
  · have i : IsIdeal l B {A | A ∈ B ∧ ∀ y ∈ Y, y ∉ A} :=
      ⟨by grind, by grind, fun W w a => ⟨b.union W (by grind) a, fun y h ⟨A, p, q⟩ => (w p).2 y h q⟩⟩
    suffices d : ChainCond c B _ from ⟨_, i, d, fun x h => ((G _ i d).2 x).2 fun A a => a.2 x h⟩
    intro W w h
    by_contra! n
    let ⟨V, v, n⟩ := le_mk_iff_exists_subset.1 n
    let ⟨p, q, e⟩ := f V (by grind) (n ▸ s)
    let ⟨A, a, m⟩ := not_subset.1 fun h => (mk_le_mk_of_subset h).not_gt (n ▸ q)
    exact (w (v a)).2 ⟨(w (v a)).1, fun y t k =>
      let ⟨C, m, o⟩ := e y t ⟨A, a, k⟩
      (h A (v a) C (v (p m)) (by grind)).2 y t ⟨k, o⟩⟩
  · choose! F f g j using (G I i d).1
    exact ⟨F, fun W w _ => ⟨f W w, g W w, fun x a ⟨A, p, q⟩ =>
      by_contra fun n => (h x a).1 _ (i.sub (j W w A p)) ⟨q, n⟩ (j W w A p)⟩⟩
