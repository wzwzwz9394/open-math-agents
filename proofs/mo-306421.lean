import OMAStatements.S_mo_306421

namespace OMA.P306421

open OMA.S_mo_306421 FirstOrder

variable {V : Type} {G : SimpleGraph V}

/-- two families with the same equalities and the same edges -/
def Same (G : SimpleGraph V) {ι : Type} (u w : ι → V) : Prop :=
  ∀ i j, (u i = u j ↔ w i = w j) ∧ (G.Adj (u i) (u j) ↔ G.Adj (w i) (w j))

theorem extend (hG : IsRandom G) {ι : Type} [Finite ι] {u w : ι → V} {x : V}
    (H1 : ∀ i j, w i = w j → u i = u j)
    (H2 : ∀ i j, u i = x → (u j = x → w j = w i) ∧ (G.Adj (u i) (u j) ↔ G.Adj (w i) (w j))) :
    ∃ y, ∀ i, (u i = x ↔ w i = y) ∧ (G.Adj (u i) x ↔ G.Adj (w i) y) := by
  classical
  have := Fintype.ofFinite ι
  by_cases h : ∃ i, u i = x
  · obtain ⟨i, rfl⟩ := h
    exact ⟨w i, fun j => ⟨⟨(H2 i j rfl).1, H1 j i⟩, by rw [G.adj_comm, (H2 i j rfl).2, G.adj_comm]⟩⟩
  obtain ⟨y, h1, h2, h3, h4⟩ := hG ((Finset.univ.filter fun i => G.Adj (u i) x).image w)
    ((Finset.univ.filter fun i => ¬ G.Adj (u i) x).image w) (Finset.disjoint_left.2 fun v hv hv' => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 hv'
      exact (Finset.mem_filter.1 hj).2 (H1 _ _ e ▸ (Finset.mem_filter.1 hi).2))
  simp at h1 h2 h3 h4
  exact ⟨y, fun i => ⟨⟨fun e => (h ⟨i, e⟩).elim, fun e => (h2 i (h1 i · e) e).elim⟩, h3 i,
    fun e => not_not.1 (h4 i · e)⟩⟩

theorem snoc_index {α : Type} {l : ℕ} (t : α ⊕ Fin (l + 1)) :
    (∃ s : α ⊕ Fin l, ∀ (v : α → V) (xs : Fin l → V) (x : V),
      Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V) t = Sum.elim v xs s) ∨
    ∀ (v : α → V) (xs : Fin l → V) (x : V), Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V) t = x := by
  rcases t with a | i
  · exact .inl ⟨.inl a, fun _ _ _ => rfl⟩
  · induction i using Fin.lastCases with
    | last => exact .inr fun v xs x => by simp
    | cast i => exact .inl ⟨.inr i, fun v xs x => by simp⟩

theorem assemble {α : Type} {l : ℕ} {v w : α → V} {xs ys : Fin l → V} {x y : V}
    (h : Same G (Sum.elim v xs) (Sum.elim w ys))
    (hy : ∀ i, (Sum.elim v xs i = x ↔ Sum.elim w ys i = y) ∧ (G.Adj (Sum.elim v xs i) x ↔ G.Adj (Sum.elim w ys i) y)) :
    Same G (Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V)) (Sum.elim w (Fin.snoc ys y : Fin (l + 1) → V)) := by
  intro i j
  rcases snoc_index (V := V) i with ⟨i', hi⟩ | hi <;> rcases snoc_index (V := V) j with ⟨j', hj⟩ | hj <;>
    rw [hi, hi, hj, hj]
  · exact h i' j'
  · exact hy i'
  · rw [eq_comm, G.adj_comm x, eq_comm (a := y), G.adj_comm y]
    exact hy j'
  · simp

theorem same_snoc (hG : IsRandom G) {α : Type} [Finite α] {l : ℕ} {v w : α → V} {xs ys : Fin l → V}
    (h : Same G (Sum.elim v xs) (Sum.elim w ys)) (x : V) :
    ∃ y, Same G (Sum.elim v (Fin.snoc xs x : Fin (l + 1) → V)) (Sum.elim w (Fin.snoc ys y : Fin (l + 1) → V)) :=
  (extend hG (x := x) (fun i j => (h i j).1.2) fun i j hi =>
    ⟨fun hj => (h j i).1.1 (hj.trans hi.symm), (h i j).2⟩).imp fun _ => assemble h

theorem term_var {β : Type} (t : Language.graph.Term β) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func f => exact Empty.elim f

theorem same_realize (hG : IsRandom G) {α : Type} [Finite α] {l : ℕ} (φ : Language.graph.BoundedFormula α l) :
    ∀ (v w : α → V) (xs ys : Fin l → V), Same G (Sum.elim v xs) (Sum.elim w ys) →
      (@Language.BoundedFormula.Realize Language.graph V G.structure α l φ v xs ↔
        @Language.BoundedFormula.Realize Language.graph V G.structure α l φ w ys) := by
  let := G.structure
  induction φ with
  | falsum => exact fun _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := term_var t₁
    obtain ⟨j, rfl⟩ := term_var t₂
    exact fun v w xs ys h => (h i j).1
  | rel R ts =>
    cases R
    obtain ⟨i, hi⟩ := term_var (ts 0)
    obtain ⟨j, hj⟩ := term_var (ts 1)
    intro v w xs ys h
    show G.Adj ((ts 0).realize _) ((ts 1).realize _) ↔ G.Adj ((ts 0).realize _) ((ts 1).realize _)
    rw [hi, hj]
    exact (h i j).2
  | imp f₁ f₂ ih₁ ih₂ => exact fun v w xs ys h => imp_congr (ih₁ v w xs ys h) (ih₂ v w xs ys h)
  | all f ih =>
    exact fun v w xs ys h => ⟨fun hv y => (same_snoc hG (fun i j => (h i j).imp Iff.symm Iff.symm) y).elim
      fun x hx => (ih _ _ _ _ hx).2 (hv x), fun hw x => (same_snoc hG h x).elim fun y hy => (ih _ _ _ _ hy).2 (hw y)⟩

theorem same_holds (hG : IsRandom G) {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m))
    {c c' : Fin n → V} {b b' : Fin m → V} (h : Same G (Sum.elim b c) (Sum.elim b' c')) :
    Holds G φ c b → Holds G φ c' b' := by
  refine (same_realize hG φ _ _ _ _ ?_).1
  rintro ((i | i) | i) ((j | j) | j)
  exacts [h (.inr i) (.inr j), h (.inr i) (.inl j), j.elim0, h (.inl i) (.inr j), h (.inl i) (.inl j), j.elim0,
    i.elim0, i.elim0, i.elim0]

section node

open Filter

theorem ev_iff (P : ℕ → Prop) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), (P j ↔ ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), P i) := by
  by_cases h : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), P i
  exacts [h.mono fun j hj => iff_of_true hj h, (Ultrafilter.eventually_not.2 h).mono fun j hj => iff_of_false hj h]

/-- the data of a node: the constant coordinates, their values, and the common type -/
structure Good (G : SimpleGraph V) {m : ℕ} (f : ℕ → Fin m → V) (R : Fin m → Prop) (r : Fin m → V)
    (E D : Fin m → Fin m → Prop) (j : ℕ) : Prop where
  root : ∀ q, R q → f j q = r q
  eq : ∀ q q', f j q = f j q' ↔ E q q'
  adj : ∀ q q', G.Adj (f j q) (f j q') ↔ D q q'

theorem node (G : SimpleGraph V) {m : ℕ} (f : ℕ → Fin m → V) : ∃ R r E D, ∀ (Q : Finset V) (F : Finset ℕ),
    ∃ j, j ∉ F ∧ Good G f R r E D j ∧ ∀ q, ¬ R q → f j q ∉ Q := by
  let U : Filter ℕ := hyperfilter ℕ
  let r q := @Classical.epsilon _ ⟨f 0 q⟩ fun v => ∀ᶠ j in U, f j q = v
  refine ⟨fun q => ∃ v, ∀ᶠ j in U, f j q = v, r, fun q q' => ∀ᶠ j in U, f j q = f j q',
    fun q q' => ∀ᶠ j in U, G.Adj (f j q) (f j q'), fun Q F => ?_⟩
  have h2 : ∀ᶠ j in U, ∀ q, (∃ v, ∀ᶠ j in U, f j q = v) → f j q = r q :=
    eventually_all.2 fun q => eventually_imp_distrib_left.2 Classical.epsilon_spec
  have h5 : ∀ᶠ j in U, ∀ q, (¬ ∃ v, ∀ᶠ j in U, f j q = v) → f j q ∉ Q := eventually_all.2 fun q =>
    eventually_imp_distrib_left.2 fun h => (Q.eventually_all.2 fun v _ =>
      Ultrafilter.eventually_not.2 fun h7 => h ⟨v, h7⟩).mono fun j hj hj' => hj _ hj' rfl
  obtain ⟨j, g1, g2, g3, g4, g5⟩ := ((F.finite_toSet.eventually_cofinite_notMem.filter_mono
    hyperfilter_le_cofinite).and (h2.and ((eventually_all.2 fun q => eventually_all.2 fun q' =>
      ev_iff fun j => f j q = f j q').and ((eventually_all.2 fun q => eventually_all.2 fun q' =>
      ev_iff fun j => G.Adj (f j q) (f j q')).and h5)))).exists
  exact ⟨j, g1, ⟨g2, g3, g4⟩, g5⟩

end node

section amalgam

variable {m : ℕ} {f : ℕ → Fin m → V} {R : Fin m → Prop} {r : Fin m → V} {E D : Fin m → Fin m → Prop}

theorem siblings (H : ∀ (Q : Finset V) (F : Finset ℕ), ∃ j, j ∉ F ∧ Good G f R r E D j ∧ ∀ q, ¬ R q → f j q ∉ Q)
    (k : ℕ) : ∃ F : Finset ℕ, F.card = k ∧ (∀ j ∈ F, Good G f R r E D j) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ q q', ¬ R q → f i q ≠ f j q' := by
  classical
  induction k with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    obtain ⟨j, hj, hg, hq⟩ := H (F.biUnion fun i => Finset.univ.image (f i)) F
    have h4 : ∀ i ∈ F, ∀ q q', ¬ R q → f j q ≠ f i q' := fun i hi q q' hr h =>
      hq q hr (h ▸ Finset.mem_biUnion.2 ⟨i, hi, by simp⟩)
    refine ⟨insert j F, by simp [hj, h1], ?_⟩
    simp only [Finset.forall_mem_insert]
    refine ⟨⟨hg, h2⟩, ⟨fun h => (h rfl).elim, fun i hi _ => h4 i hi⟩, fun i hi => ⟨fun _ q q' hr h => ?_, h3 i hi⟩⟩
    by_cases hr' : R q'
    · exact h4 i hi q q hr (((hg.eq q q').2 (((h2 i hi).eq q q').1
        (h.trans ((hg.root _ hr').trans ((h2 i hi).root _ hr').symm)))).trans h.symm)
    · exact h4 i hi q' q hr' h.symm

theorem amalgam (hG : IsRandom G) {F : Finset ℕ} (h2 : ∀ j ∈ F, Good G f R r E D j)
    (h3 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ q q', ¬ R q → f i q ≠ f j q') {b : ℕ} (hb : Good G f R r E D b) {n : ℕ}
    (c : Fin n → V) (hc : ∀ l q, ¬ R q → c l ≠ f b q) :
    ∃ c' : Fin n → V, ∀ j ∈ F, Same G (Sum.elim (f b) c) (Sum.elim (f j) c') := by
  induction n with
  | zero =>
    refine ⟨c, fun j hj => ?_⟩
    rintro (q | i) (q' | i')
    exacts [⟨(hb.eq q q').trans ((h2 j hj).eq q q').symm, (hb.adj q q').trans ((h2 j hj).adj q q').symm⟩,
      i'.elim0, i.elim0, i.elim0]
  | succ n ih =>
    obtain ⟨c', hc'⟩ := ih (Fin.init c) fun l q => hc _ q
    obtain ⟨y, hy⟩ := extend hG (ι := {j // j ∈ F} × (Fin m ⊕ Fin n)) (u := fun p => Sum.elim (f b) (Fin.init c) p.2)
      (w := fun p => Sum.elim (f p.1) c' p.2) (x := c (Fin.last n)) (by
        rintro ⟨⟨i, hi⟩, q | l⟩ ⟨⟨j, hj⟩, t⟩ h
        · rcases t with q' | l'
          · rcases eq_or_ne i j with rfl | hij
            · exact (hb.eq q q').2 (((h2 _ hi).eq q q').1 h)
            have r1 : R q := not_not.1 fun hr => h3 i hi j hj hij q q' hr h
            have r2 : R q' := not_not.1 fun hr => h3 j hj i hi hij.symm q' q hr h.symm
            exact (hb.root _ r1).trans (((h2 i hi).root _ r1).symm.trans
              (h.trans (((h2 j hj).root _ r2).trans (hb.root _ r2).symm)))
          · exact (hc' i hi (.inl q) (.inr l')).1.2 h
        · exact (hc' j hj (.inr l) t).1.2 h) (by
        rintro ⟨⟨i, hi⟩, q | l⟩ ⟨⟨j, hj⟩, t⟩ h
        · rcases t with q' | l'
          · have r1 : R q := not_not.1 fun hr => hc _ q hr h.symm
            have e1 : f j q = f i q := ((h2 j hj).root _ r1).trans ((h2 i hi).root _ r1).symm
            exact ⟨fun h' => (((h2 j hj).eq q' q).2 ((hb.eq q' q).1 (h'.trans h.symm))).trans e1,
              (hb.adj q q').trans (e1 ▸ (h2 j hj).adj q q' : G.Adj (f i q) (f j q') ↔ D q q').symm⟩
          · exact ⟨fun h' => ((hc' i hi _ _).1.1 (h.trans h'.symm)).symm, (hc' i hi _ _).2⟩
        · exact ⟨fun h' => ((hc' j hj _ _).1.1 (h.trans h'.symm)).symm, (hc' j hj _ _).2⟩)
    exact ⟨Fin.snoc c' y, fun j hj => Fin.snoc_init_self c ▸ assemble (hc' j hj) fun t => hy (⟨j, hj⟩, t)⟩

end amalgam

theorem no_tree (hG : IsRandom G) {n m : ℕ} (φ : Language.graph.Formula (Fin n ⊕ Fin m)) :
    ¬ TreeProperty (Holds G φ) := by
  classical
  rintro ⟨k, a, hk, hp⟩
  choose R r E D H using fun s : List ℕ => node G fun j => a (s ++ [j])
  choose pick hpick using fun (s : List ℕ) (Q : Finset V) => H s Q ∅
  let st : ℕ → List ℕ × Finset V := fun i => Nat.rec ([], ∅)
    (fun _ p => (p.1 ++ [pick p.1 p.2], p.2 ∪ Finset.univ.image (a (p.1 ++ [pick p.1 p.2])))) i
  let g i := pick (st i).1 (st i).2
  have s3 : ∀ i, (List.range i).map g = (st i).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.map_append, ih]; rfl
  have s4 : Monotone fun i => (st i).2 := monotone_nat_of_le_succ fun i => Finset.subset_union_left
  obtain ⟨c, hc⟩ := hp g (n + 1)
  have key : ∀ i : Fin (n + 1), ∃ l q, ¬ R (st i).1 q ∧ c l = a (st (i.1 + 1)).1 q := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨F, f1, f2, f3⟩ := siblings (H (st i).1) k
    obtain ⟨c', hc'⟩ := amalgam hG f2 f3 (hpick (st i).1 (st i).2).2.1 c hcon
    exact hk (st i).1 F f1 ⟨c', fun j hj => same_holds hG φ (hc' j hj) (s3 (i.1 + 1) ▸ hc i i.2 :)⟩
  choose l q hq hl using key
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt l (by simp)
  have main : ∀ i j : Fin (n + 1), i < j → l i = l j → False := fun i j hij he =>
    (hpick (st j).1 (st j).2).2.2 _ (hq j) (hl j ▸ he ▸ hl i ▸ s4 (Nat.succ_le_of_lt hij)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  exact (Ne.lt_or_gt hij).elim (main i j · he) (main j i · he.symm)

theorem indep (hG : IsRandom G) : ∃ φ : Language.graph.Formula (Fin 1 ⊕ Fin 1), IndependenceProperty (Holds G φ) := by
  have : Infinite V := .of_not_fintype fun _ => by
    obtain ⟨z, h, -⟩ := hG .univ ∅ (Finset.disjoint_empty_right _)
    exact h (Finset.mem_univ z)
  let e := Infinite.natEmbedding V
  refine ⟨Language.adj.formula₂ (.var (.inr 0)) (.var (.inl 0)), fun j _ => e j, fun F S => ?_⟩
  obtain ⟨z, -, -, h1, h2⟩ := hG (S.map e) ((F \ S).map e) ((Finset.disjoint_map e).2 Finset.disjoint_sdiff)
  exact ⟨fun _ => z, fun j hj => ⟨fun h => not_not.1 fun hs => h2 _ (Finset.mem_map_of_mem e
    (Finset.mem_sdiff.2 ⟨hj, hs⟩)) h, fun hs => h1 _ (Finset.mem_map_of_mem e hs)⟩⟩

theorem exists_random : ∃ G : SimpleGraph ℕ, IsRandom G := by
  refine ⟨.fromRel fun x y => x < y ∧ y.testBit x, fun A B hAB => ?_⟩
  let N := (A ∪ B).sup id + 1
  have hN : ∀ x ∈ A ∪ B, x < N := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  let z := Nat.ofBits fun i : Fin (N + 1) => decide (i.1 = N ∨ i.1 ∈ A)
  have hz : ∀ i < N + 1, z.testBit i = decide (i = N ∨ i ∈ A) := fun i hi => Nat.testBit_ofBits_lt _ _ hi
  have hzN : N < z := Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit (by simp [hz N N.lt_succ_self]))
  have hadj : ∀ x ∈ A ∪ B, ((SimpleGraph.fromRel fun x y : ℕ => x < y ∧ y.testBit x).Adj x z ↔ x ∈ A) :=
    fun x hx => by
      have := hN x hx
      simp [SimpleGraph.fromRel_adj, hz x (by omega), (by omega : x < z), eq_false (by omega : x ≠ z),
        eq_false (by omega : x ≠ N), eq_false (by omega : ¬ z < x)]
  exact ⟨z, fun h => lt_asymm (hN z (by simp [h])) hzN, fun h => lt_asymm (hN z (by simp [h])) hzN,
    fun x hx => (hadj x (by simp [hx])).2 hx, fun x hx h => Finset.disjoint_left.1 hAB ((hadj x (by simp [hx])).1 h) hx⟩

end OMA.P306421

theorem OMA.solution : type_of% @OMA.S_mo_306421.main :=
  ⟨OMA.P306421.exists_random, fun _ _ hG => ⟨fun _ _ φ => OMA.P306421.no_tree hG φ, OMA.P306421.indep hG⟩⟩
