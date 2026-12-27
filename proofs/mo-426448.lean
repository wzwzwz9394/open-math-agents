import OMAStatements.S_mo_426448
open OMA.S_mo_426448 Ordinal

-- The machine that writes the current oracle bit to output cell 0 and moves the oracle head to the right.
noncomputable def T : Machine := ⟨0, fun p ↦ (0, p.2.2.2, false, .stay, .stay, .right)⟩

theorem E (M O t) : run M O (t + 1) = next M O (run M O t) := limitRecOn_add_one ..

theorem R {O B} (h : ∀ x ∈ O, x < B) (t) : (run T O t).headOut = 0 ∧ (run T O t).headOracle = t ∧ ∀ m, (run T O t).out m = true → m = 0 ∧ t ≤ B := by
  induction t using limitRecOn with
  | zero =>
    rw [run, limitRecOn_zero]
    simp [start]
  | add_one t i =>
    rw [E]
    simp [next, T, Move.apply, Function.update_apply] at *
    grind
  | limit t k i =>
    rw [run, limitRecOn_limit _ _ _ _ k]
    refine ⟨le_antisymm (Ordinal.iSup_le fun s ↦ csInf_le' ⟨s, s.2, le_rfl, Subsingleton.elim (α := Fin 1) _ _, (i s s.2).1.symm⟩) zero_le,
      .trans (iSup_congr fun s ↦ IsLeast.csInf_eq ⟨⟨s, s.2, le_rfl, Subsingleton.elim (α := Fin 1) _ _, (i s s.2).2.1.symm⟩, ?_⟩) k.iSup_Iio, fun m e ↦ ?_⟩
    · rintro _ ⟨r, j, l, _, rfl⟩
      exact l.trans_eq (i r j).2.1.symm
    · obtain ⟨s, j, e⟩ := @of_decide_eq_true _ (_) e
      refine ⟨((i s j).2.2 m (e s j le_rfl)).1, le_of_not_gt fun l ↦ ?_⟩
      have q := max_lt j (k.succ_lt l)
      exact ((i _ q).2.2 m (e _ q (le_max_left ..))).2.not_gt ((Order.lt_succ B).trans_le (le_max_right ..))

theorem L {O : Set Ordinal.{0}} (h : BddAbove O) x (k : x ∈ O) : x < supStab O := by
  obtain ⟨B, h⟩ := h
  have r := R fun x k ↦ Order.lt_add_one_iff.2 (h k)
  have z t (l : B + 1 + 1 ≤ t) m : (run T O t).out m = false :=
    Bool.eq_false_iff.2 fun e ↦ ((r t).2.2 m e).2.not_gt (Order.add_one_le_iff.1 l)
  have S : Stable T O (B + 1 + 1) := fun b l m ↦ by rw [z b l, z _ le_rfl]
  refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ T)
  rw [stabTime, if_pos ⟨_, S⟩, Order.lt_add_one_iff]
  by_contra! l
  have C := csInf_mem (s := {a | Stable T O a}) ⟨_, S⟩
  have a := (C (x + 1) (l.le.trans (Order.le_succ x)) 0).trans (C _ (csInf_le' S) 0).symm
  have := r x
  rw [E, z _ le_rfl] at a
  simp [next, T] at *
  grind

theorem OMA.solution : type_of% @OMA.S_mo_426448.main := by
  let F := lt_wf.fix fun b (f : ∀ c < b, Ordinal.{0}) ↦ supStab {x | ∃ c h, f c h = x}
  have H : IsSigma F := fun b ↦ (lt_wf.fix_eq _ b).trans (congrArg supStab (by simp [F, Set.image]))
  refine ⟨⟨F, H, fun f h ↦ funext fun b ↦ ?_⟩, fun O ↦ L, fun f h ↦ ?_⟩
  · induction b using WellFoundedLT.induction with
    | ind b i => rw [h, H, Set.image_congr (s := Set.Iio b) i]
  have m : StrictMono f := fun c b k ↦ by
    rw [h b]
    exact L bddAbove_of_small _ ⟨c, k, rfl⟩
  refine ⟨m, m.not_bddAbove_range_of_wellFoundedLT, ?_⟩
  have : Countable Move := ⟨Move.ctorIdx, by rintro ⟨⟩ ⟨⟩ <;> simp [Move.ctorIdx]⟩
  have : Countable Machine := by unfold Machine; infer_instance
  choose M b h c using fun a : {a | a < omega 1 ∧ EventuallyWritable (Set.range f) a} ↦ a.2.2
  have : Countable {a | a < omega 1 ∧ EventuallyWritable (Set.range f) a} := Function.Injective.countable (f := M) fun p q e ↦ Subtype.ext <| by
    have i := h q
    have u := c p
    have v := c q
    rw [← e] at i v
    simp only [← h p _ (le_max_left _ (b q)), ← i _ (le_max_right (b p) _)] at u v
    obtain ⟨g, u⟩ := u
    obtain ⟨k, v⟩ := v
    simpa using (OrderIso.toRelIsoLT (α := Set.Iio p.1) (β := Set.Iio q.1) (RelIso.trans (.symm ⟨g, (u _ _).symm⟩) ⟨k, (v _ _).symm⟩)).ordinalType_congr
  rw [sSup_eq_iSup']
  exact iSup_lt_omega_one fun i ↦ i.2.1
