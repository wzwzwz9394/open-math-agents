import OMAStatements.S_mo_427685

namespace OMA.P427685

open FirstOrder FirstOrder.Language OMA.S_mo_427685

variable {L : FirstOrder.Language.{0, 0}} {M N I I' : Type} [L.Structure M] [L.Structure N] [LinearOrder I] [LinearOrder I']

theorem elem_of_skolem (h : Skolem L M) (S : L.Substructure M) : S.IsElementary :=
  S.isElementary_of_exists fun n φ x a ha => (h n φ).elim fun t ht => ⟨⟨_, t.realize_mem _ fun i => (x i).2⟩, ht _ a ha⟩

/-- formulas with arbitrary index variables -/
theorem same_on {c : I → M} {d : I' → N} (h : SameType L c d) {α : Type} [LinearOrder α] (φ : L.Formula α)
    {g : α → I} {g' : α → I'} (hg : StrictMonoOn g φ.freeVarFinset) (hg' : StrictMonoOn g' φ.freeVarFinset) :
    φ.Realize (c ∘ g) ↔ φ.Realize (d ∘ g') := by
  let e := φ.freeVarFinset.orderIsoOfFin rfl
  exact (BoundedFormula.realize_restrictFreeVar (c ∘ g) (by simp)).symm.trans ((h _ (φ.restrictFreeVar e.symm)
    (fun k => g (e k)) (fun k => g' (e k)) (fun a b hab => hg (e a).2 (e b).2 (e.strictMono hab))
    fun a b hab => hg' (e a).2 (e b).2 (e.strictMono hab)).trans (BoundedFormula.realize_restrictFreeVar (d ∘ g') (by simp)))

theorem same {c : I → M} {d : I' → N} (h : SameType L c d) (φ : L.Formula I) {f : I → I'} (hf : StrictMono f) :
    φ.Realize c ↔ φ.Realize (d ∘ f) :=
  same_on h φ (g := id) (strictMono_id.strictMonoOn _) (hf.strictMonoOn _)

theorem mem_hull {α : Type} {v : α → M} {s : Set M} {x : M} (hx : x ∈ Substructure.closure L s) (hs : s ⊆ Set.range v) :
    ∃ t : L.Term α, t.realize v = x := by
  obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.1 (Substructure.closure_mono hs hx)
  exact ⟨t.relabel (Set.rangeSplitting v), by simp⟩

theorem embed {c : I → M} (hM : Skolem L M) {d : I' → N} (h : SameType L c d) {f : I → I'} (hf : StrictMono f) :
    ∃ j : hull L c Set.univ ↪ₑ[L] N,
      (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j x = d (f i)) ∧ Set.range j = hull L d (Set.range f) ∧
      ∀ j' : hull L c Set.univ ↪ₑ[L] N, (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j' x = d (f i)) → j' = j := by
  have hc (i : I) : c i ∈ hull L c Set.univ := Substructure.subset_closure ⟨i, trivial, rfl⟩
  have hx (x : hull L c Set.univ) : ∃ t : L.Term I, t.realize c = x := mem_hull x.2 (Set.image_subset_range _ _)
  choose T hT using hx
  let j : hull L c Set.univ ↪ₑ[L] N :=
    { toFun := fun x => (T x).realize (d ∘ f)
      map_formula' := fun n φ x => by
        rw [← elem_of_skolem hM _ φ x]
        simpa [Formula.Realize, hT, Function.comp_def] using (same h (φ.subst (T ∘ x)) hf).symm }
  have hj (x : hull L c Set.univ) (t : L.Term I) (ht : t.realize c = x) : (T x).realize (d ∘ f) = t.realize (d ∘ f) := by
    simpa [hT, ht] using same h ((T x).equal t) hf
  refine ⟨j, fun x i hi => hj x (Term.var i) hi.symm, Set.ext fun y => ⟨?_, fun (hy : y ∈ hull L d (Set.range f)) => ?_⟩,
    fun j' hj' => ?_⟩
  · rintro ⟨x, rfl⟩
    exact (T x).realize_mem _ fun i => Substructure.subset_closure ⟨f i, ⟨i, rfl⟩, rfl⟩
  · obtain ⟨s, rfl⟩ := mem_hull hy (Set.range_comp d f).ge
    exact ⟨⟨_, s.realize_mem _ hc⟩, hj _ s rfl⟩
  · ext x
    exact (congrArg j' (Subtype.ext ((hT x).symm.trans (realize_term_substructure (fun i => ⟨c i, hc i⟩) _)))).trans
      ((HomClass.realize_term j').symm.trans (congrArg (T x).realize (funext fun i => hj' _ i rfl)))

theorem no_skip [SuccOrder I] [NoMaxOrder I] {c : I → M} (h : Indisc L c) (hc : Function.Injective c) (J : Set I) (i : I) :
    c i ∈ hull L c J ↔ i ∈ J := by
  refine ⟨fun hi => ?_, fun hi => Substructure.subset_closure ⟨i, hi, rfl⟩⟩
  by_contra hn
  obtain ⟨t, ht⟩ := mem_hull hi (Set.image_eq_range c J).le
  have key (k : I) : t.realize (fun x : J => c (if x < k then x else Order.succ x)) = c (if i < k then i else Order.succ i) := by
    simpa [Function.comp_def] using (same h ((t.relabel Subtype.val).equal (Term.var i)) (strictMono_id.ite
      Order.succ_strictMono (fun _ _ => lt_trans) Order.le_succ : StrictMono fun x => if x < k then x else Order.succ x)).1
      (by simpa [Function.comp_def] using ht)
  have e : (fun x : J => c (if x < i then x else Order.succ x)) = fun x : J => c (if x < Order.succ i then x else Order.succ x) :=
    funext fun x => by simp [Order.lt_succ_iff, le_iff_lt_or_eq, ne_of_mem_of_not_mem x.2 hn]
  have := hc ((key i).symm.trans (e ▸ key (Order.succ i)))
  simp at this

/-! ### stretching -/

theorem same_sentence {c : I → M} {d : I' → N} (h : SameType L c d) (σ : L.Sentence) : M ⊨ σ ↔ N ⊨ σ := by
  have h1 := h 0 (Formula.relabel Empty.elim σ) Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0)
  rw [Formula.realize_relabel, Formula.realize_relabel] at h1
  have e1 : ((c ∘ Fin.elim0) ∘ Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have e2 : ((d ∘ Fin.elim0) ∘ Empty.elim : Empty → N) = default := Subsingleton.elim _ _
  rw [e1, e2] at h1
  exact h1

theorem skolem_transfer (hM : Skolem L M) (h : ∀ σ : L.Sentence, M ⊨ σ → N ⊨ σ) : Skolem L N := by
  intro n φ
  obtain ⟨t, ht⟩ := hM n φ
  have := h (φ.ex.imp ((t.relabel (Sum.inr ∘ Fin.castSucc)).bdEqual (Term.var (Sum.inr (Fin.last n))) ⊓ φ).ex).alls
  simp [Sentence.Realize, Function.comp_def] at this
  exact ⟨t, this ht⟩

theorem exists_mono [Infinite I] (s : Finset I') : ∃ g : I' → I, StrictMonoOn g s := by
  obtain ⟨u, hu⟩ := Infinite.exists_subset_card_eq I s.card
  let e := (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (u.orderEmbOfFin hu)
  exact ⟨fun x => if hx : x ∈ s then e ⟨x, hx⟩ else Classical.arbitrary I,
    fun x (hx : x ∈ s) y (hy : y ∈ s) hxy => by simpa [hx, hy] using hxy⟩

theorem stretch [Nonempty M] [Infinite I] {c : I → M} (hM : Skolem L M) (hc : Indisc L c) (I' : Type) [LinearOrder I'] :
    ∃ (N : Type) (_ : L.Structure N) (d : I' → N),
      Skolem L N ∧ L.ElementarilyEquivalent M N ∧ Indisc L d ∧ SameType L c d := by
  let P : L.Formula I' → Prop := fun φ => ∃ s : Finset I', ∀ g : I' → I, StrictMonoOn g s → φ.Realize (c ∘ g)
  let T : L[[I']].Theory := {σ | P (Formula.equivSentence.symm σ)}
  have hT : T.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T0 hT0
    have : ∀ σ : T0, ∃ s : Finset I', ∀ g : I' → I, StrictMonoOn g s →
        (Formula.equivSentence.symm σ.1).Realize (c ∘ g) := fun σ => hT0 σ.2
    choose s hs using this
    obtain ⟨g, hg⟩ := exists_mono (I := I) (Finset.univ.biUnion s)
    letI := constantsOn.structure (c ∘ g)
    haveI : M ⊨ (T0 : L[[I']].Theory) := ⟨fun σ hσ => (Formula.realize_equivSentence_symm M σ (c ∘ g)).1
      (hs ⟨σ, hσ⟩ g (hg.mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem s (Finset.mem_univ _)))))⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hT
  letI : L.Structure N := (L.lhomWithConstants I').reduct N
  let d : I' → N := fun i => (L.con i : N)
  have hd (φ : L.Formula I') (hφ : P φ) : φ.Realize d :=
    (Formula.realize_equivSentence N φ).1 (N.is_model.realize_of_mem _ (by simpa [T] using hφ))
  have hS : SameType L c d := by
    intro n φ a b ha hb
    have h1 (g : I' → I) (hg : StrictMonoOn g (Finset.univ.image b)) :
        (φ.relabel b).Realize (c ∘ g) ↔ φ.Realize (c ∘ a) := by
      rw [Formula.realize_relabel]
      exact hc n φ (g ∘ b) a (fun x y hxy => hg (by simp) (by simp) (hb hxy)) ha
    by_cases h : φ.Realize (c ∘ a)
    · exact iff_of_true h (Formula.realize_relabel.1 (hd _ ⟨_, fun g hg => (h1 g hg).2 h⟩))
    · exact iff_of_false h (mt Formula.realize_relabel.2 (hd (φ.relabel b).not ⟨_, fun g hg => mt (h1 g hg).1 h⟩))
  refine ⟨N, inferInstance, d, skolem_transfer hM fun σ => (same_sentence hS σ).1,
    elementarilyEquivalent_iff.2 (same_sentence hS), fun n φ a b ha hb => ?_, hS⟩
  obtain ⟨g, hg⟩ := exists_mono (I := I) (Finset.univ.image a)
  have h1 : StrictMono (g ∘ a) := fun x y hxy => hg (by simp) (by simp) (ha hxy)
  exact (hS n φ _ a h1 ha).symm.trans (hS n φ _ b h1 hb)

theorem shift (hM : Skolem L M) {e : ℕ → M} (he : Function.Injective e) (h : Indisc L e) :
    ∃ j : hull L e Set.univ ↪ₑ[L] hull L e Set.univ,
      (∀ (x : hull L e Set.univ) (n : ℕ), (x : M) = e n → (j x : M) = e (n + 1)) ∧
      (∀ x : hull L e Set.univ, (x : M) ∈ hull L e {n | 1 ≤ n} ↔ x ∈ Set.range j) ∧ e 0 ∉ hull L e {n | 1 ≤ n} := by
  obtain ⟨j, h1, h2, -⟩ := embed hM h (f := Nat.succ) fun _ _ => Nat.succ_lt_succ
  rw [show Set.range Nat.succ = {n | 1 ≤ n} from Nat.range_succ] at h2
  have h3 (x) : j x ∈ (hull L e {n | 1 ≤ n} : Set M) := h2 ▸ ⟨x, rfl⟩
  refine ⟨⟨fun x => ⟨j x, Substructure.closure_mono (Set.image_mono (Set.subset_univ _)) (h3 x)⟩,
    fun n φ x => (elem_of_skolem hM _ φ _).symm.trans (j.map_formula φ x)⟩, h1, fun x => ?_, by simp [no_skip h he]⟩
  rw [← SetLike.mem_coe, ← h2]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩, fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩⟩

end OMA.P427685

open OMA.P427685 in
theorem OMA.solution : type_of% @OMA.S_mo_427685.main := by
  intro L M _ _ I _ c hM hc
  exact ⟨fun _ => elem_of_skolem hM _, fun N _ I' _ d _ h f hf => embed hM h hf, fun _ => stretch hM hc, no_skip hc,
    fun _ => shift hM⟩
