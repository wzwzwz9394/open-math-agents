import OMAStatements.S_mo_283780

section
open OMA.S_mo_283780

private lemma key {n : ℕ} (b : Bool) (a : Fin n → Bool) (φ : CNF (Fin (n + 1))) :
    evalCNF (Fin.cons b a) φ = true ↔ evalCNF a (restrictCNF b φ) = true := by
  simp only [evalCNF, restrictCNF, List.all_filterMap, List.all_eq_true]
  refine forall₂_congr fun c _ => ?_
  unfold restrictClause
  split_ifs with h <;> simp_all [evalClause, evalLit, Prod.exists, Fin.exists_fin_succ]
  exact exists_congr fun i => by cases a i <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_283780.main :=
  ⟨fun T _ hM vM => ⟨fun ⟨f, hfH, hfV⟩ n => ⟨f, fun x y _ _ _ _ => hfH x y, fun x y _ _ _ _ => hfV x y⟩,
    fun h => by
      let : TopologicalSpace T := ⊥
      have : DiscreteTopology T := ⟨rfl⟩
      have hc : ∀ p q (R : T → T → Prop), IsClosed {f : ℤ × ℤ → T | R (f p) (f q)} := fun p q R =>
        (isClosed_discrete {x : T × T | R x.1 x.2}).preimage (by fun_prop : Continuous fun f : ℤ × ℤ → T => (f p, f q))
      have hS : ∀ n : ℕ, IsClosed {f | IsValidBoxTiling hM vM n f} := fun n => by
        simp only [IsValidBoxTiling, Set.ofPred_and, Set.ofPred_forall]
        refine .inter ?_ ?_ <;> repeat refine isClosed_iInter fun _ => ?_
        exacts [hc _ _ hM, hc _ _ vM]
      obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => {f | IsValidBoxTiling hM vM n f}) (fun i f h => by
          refine ⟨fun x y _ _ _ _ => h.1 x y ?_ ?_ ?_ ?_, fun x y _ _ _ _ => h.2 x y ?_ ?_ ?_ ?_⟩ <;> omega)
        h (hS 0).isCompact hS
      have H := fun x y : ℤ => Set.mem_iInter.1 hf (x.natAbs + y.natAbs + 1)
      refine ⟨f, fun x y => (H x y).1 x y ?_ ?_ ?_ ?_, fun x y => (H x y).2 x y ?_ ?_ ?_ ?_⟩ <;> omega⟩,
  fun T hM vM p q hp hq => by
    have := NeZero.of_pos hp
    have := NeZero.of_pos hq
    refine ⟨fun ⟨f, ⟨hfH, hfV⟩, hper⟩ => ?_, fun ⟨g, hgH, hgV⟩ => ⟨fun z => g (z.1, z.2),
      ⟨fun x y => by simpa using hgH x y, fun x y => by simpa using hgV x y⟩, fun x y => by simp⟩⟩
    have hx : ∀ y, Function.Periodic (fun x => f (x, y)) p := fun y x => (hper x y).1
    have hy : ∀ x, Function.Periodic (fun y => f (x, y)) q := fun x y => (hper x y).2
    have key : ∀ x y : ℤ, f ((x : ZMod p).val, (y : ZMod q).val) = f (x, y) := fun x y => by
      have h1 := (hx (y % q)).int_mul (x / p) (x % p)
      have h2 := (hy x).int_mul (y / q) (y % q)
      simp only [Int.cast_id, Int.emod_add_ediv_mul] at h1 h2
      simp only [ZMod.val_intCast, h1, h2]
    exact ⟨fun z => f (z.1.val, z.2.val), fun a b => by simpa [← key (_ + 1)] using hfH a.val b.val,
      fun a b => by simpa [← key _ (_ + 1)] using hfV a.val b.val⟩,
  fun oracle h n => by
    induction n with
    | zero => exact fun φ => ⟨rfl, fun ⟨a, ha⟩ => by convert ha⟩
    | succ m ih =>
      intro φ
      cases hb : oracle m (restrictCNF true φ) <;> simp [satWitness, hb, (ih _).1, key]
      · rintro ⟨a, ha⟩
        apply (ih _).2
        have hs : IsSat (restrictCNF (a 0) φ) := ⟨Fin.tail a, by rwa [← key, Fin.cons_self_tail]⟩
        cases h0 : a 0 <;> rw [h0] at hs
        · exact hs
        · exact absurd ((h _ _).2 hs) (by simp [hb])
      · exact fun _ => (ih _).2 ((h _ _).1 hb),
  fun n k G _ => ⟨fun ⟨c⟩ => ⟨fun p => decide (c p.1 = p.2), by
      simp [coloringCNF, evalCNF, evalClause, evalLit]
      rintro u v _ h x rfl
      by_cases hu : c u = x
      exacts [⟨v, x, .inl ⟨by simp, fun hv => c.valid h (hu.trans hv.symm)⟩⟩, ⟨u, x, .inl ⟨by simp, hu⟩⟩]⟩,
    fun ⟨a, ha⟩ => by
      simp [coloringCNF, evalCNF, evalClause, evalLit] at ha
      choose f hf using ha.1
      refine ⟨⟨f, fun {u v} h e => ?_⟩⟩
      obtain ⟨_, _, hm⟩ := ha.2 u v _ h (f u) rfl
      simp at hm
      rcases hm with ⟨⟨rfl, rfl⟩, hm⟩ | ⟨⟨rfl, rfl⟩, hm⟩
      · simp [hf] at hm
      · simp [e, hf] at hm⟩,
  fun n m φ => ⟨fun ⟨a, ha⟩ => by
      choose r hr using ha
      refine ⟨Finset.univ.image fun i => (i, r i), (Finset.card_image_of_injective _ (f := fun i => (i, r i))
        fun _ _ => congrArg Prod.fst).trans (Finset.card_fin m), ?_⟩
      simp only [evalLit, beq_iff_eq] at hr
      rintro _ hp _ hq hpq
      simp at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      exact ⟨fun h => hpq (by simp_all), fun ⟨h1, h2⟩ => h2 (by rw [← hr, h1, hr])⟩,
    fun ⟨S, hS, hc⟩ => by
      have hcons : ∀ p ∈ S, ∀ q ∈ S, (φ p.1 p.2).1 = (φ q.1 q.2).1 → (φ p.1 p.2).2 = (φ q.1 q.2).2 :=
        fun p hp q hq e => of_not_not fun h => (hc hp hq (by rintro rfl; exact h rfl)).2 ⟨e, h⟩
      refine ⟨fun v => decide (∃ q ∈ S, φ q.1 q.2 = (v, true)), fun i => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.surjOn_of_injOn_of_card_le Prod.fst (fun _ _ => Finset.mem_univ _)
        (fun p hp q hq h => of_not_not fun hne => (hc hp hq hne).1 h) (by simp [hS]) (Finset.mem_univ i)
      refine ⟨p.2, ?_⟩
      generalize hl : φ p.1 p.2 = l
      obtain ⟨v, _ | _⟩ := l
      exacts [beq_iff_eq.2 (decide_eq_false fun ⟨q, hq, e⟩ => by simpa [hl, e] using hcons p hp q hq),
        beq_iff_eq.2 (decide_eq_true ⟨p, hp, hl⟩)]⟩,
  fun n G => by
    classical
    have hex : ∃ k, G.Colorable k := ⟨n, ⟨G.selfColoring⟩⟩
    exact ⟨_, Nat.find_min' hex ⟨G.selfColoring⟩, fun k => ⟨Nat.find_min' hex, fun h => (Nat.find_spec hex).mono h⟩,
      fun S hS => hS.card_le_of_colorable (Nat.find_spec hex)⟩⟩

end
