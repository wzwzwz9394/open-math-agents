import OMAStatements.S_mo_342341

/-!
Source: https://mathoverflow.net/questions/342341
Credit: @Kay0k1

A relation on M is well-founded iff each nonempty countable set, an element of M, has a minimal
element.  So being a well-order is first-order, and all well-orders of a family can be added up.
-/

namespace OMA.S_mo_342341

open FirstOrder

variable {M : Set ZFSet.{0}} {L : FirstOrder.Language.{0, 0}} [L.Structure M] (E : L.Relations 2)
  {α : Type}

/-! ### Definability toolkit: implication, falsity and universal quantification suffice -/

variable (L) in
def D (P : (α → M) → Prop) : Prop := ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v

lemma D_imp {P Q : (α → M) → Prop} (hP : D L P) (hQ : D L Q) : D L fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ.imp ψ, fun v => imp_congr (h v) (k v)⟩

lemma D_bot : D L fun _ : α → M => False := ⟨⊥, fun _ => Iff.rfl⟩

lemma D_all {P : (α → M) → M → Prop}
    (hP : D L (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D L fun v => ∀ x, P v x := by
  obtain ⟨φ, h⟩ := hP
  refine ⟨φ.iAlls Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  exact ⟨fun H x => (h (Sum.elim v fun _ => x)).1 (H _), fun H i => (h _).2 (H _)⟩

def me (x y : M) : Prop := Language.Structure.RelMap E ![x, y]

lemma D_me (a b : α) : D L fun v : α → M => me E (v a) (v b) :=
  ⟨E.formula₂ (.var a) (.var b), fun _ => Language.Formula.realize_rel₂⟩

lemma D_eqv (a b : α) : D L fun v : α → M => v a = v b :=
  ⟨(Language.Term.var a).equal (.var b), fun _ => Language.Formula.realize_equal⟩

lemma D_Fam (σ : L.Formula (Fin 3)) (a b c : α) :
    D L fun v : α → M => Fam σ (v a) (v b) (v c) := by
  refine ⟨σ.relabel ![a, b, c], fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  unfold Fam
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i <;> rfl

lemma D_Rel (w : L.Formula (Fin 2)) (a b : α) : D L fun v : α → M => Rel w (v a) (v b) := by
  refine ⟨w.relabel ![a, b], fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  unfold Rel
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i <;> rfl

def UP (z x y : M) : Prop := ∀ w, me E w z ↔ w = x ∨ w = y

def OP (p x y : M) : Prop := ∀ z, me E z p ↔ UP E z x x ∨ UP E z x y

def Emp (z : M) : Prop := ∀ w, ¬ me E w z

def Str (σ : L.Formula (Fin 3)) (p x y : M) : Prop := Fam σ p x y ∧ x ≠ y

/-- first-order form of: the relation given by p is a well-order (transitivity follows) -/
def WO (σ : L.Formula (Fin 3)) (p : M) : Prop :=
  (∀ x y, Fam σ p x x → Fam σ p y y → (Str σ p x y ∨ x = y ∨ Str σ p y x)) ∧
  ∀ c, (∃ x, me E x c) → (∀ x, me E x c → Fam σ p x x) →
    ∃ x, me E x c ∧ ∀ y, me E y c → ¬ Str σ p y x

/-- the sum of all well-orders of the family, with a top element -/
def Sum' (σ : L.Formula (Fin 3)) (w : L.Formula (Fin 2)) (z z' : M) : Prop :=
  (Emp E z' ∧ (Emp E z ∨ ∃ p x, OP E z p x ∧ WO E σ p ∧ Fam σ p x x)) ∨
  ∃ p x p' x', OP E z p x ∧ OP E z' p' x' ∧ WO E σ p ∧ WO E σ p' ∧ Fam σ p x x ∧ Fam σ p' x' x' ∧
    (Rel w p p' ∨ (p = p' ∧ Fam σ p x x'))

variable (hne : M.Nonempty) (htr : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
  (hcl : ∀ f : ℕ → ZFSet.{0}, (∀ n, f n ∈ M) → ∃ c ∈ M, ∀ z, z ∈ c ↔ ∃ n, z = f n)
  (hE : ∀ x y : M, Language.Structure.RelMap E ![x, y] ↔ x.1 ∈ y.1)

include htr hE in
lemma ext' {x y : M} (h : ∀ z, me E z x ↔ me E z y) : x = y :=
  Subtype.ext <| ZFSet.ext fun z => ⟨fun hz => (hE ⟨z, htr _ x.2 _ hz⟩ y).1 ((h _).1 ((hE _ _).2 hz)),
    fun hz => (hE ⟨z, htr _ y.2 _ hz⟩ x).1 ((h _).2 ((hE _ _).2 hz))⟩

include hcl hE in
lemma range_ex (f : ℕ → M) : ∃ c : M, ∀ z, me E z c ↔ ∃ n, z = f n := by
  obtain ⟨c, hc, h⟩ := hcl (fun n => (f n).1) fun n => (f n).2
  exact ⟨⟨c, hc⟩, fun z => (hE _ _).trans ((h _).trans (exists_congr fun n => Subtype.ext_iff.symm))⟩

include hcl hE in
lemma UP_ex (x y : M) : ∃ z, UP E z x y := by
  obtain ⟨c, hc⟩ := range_ex E hcl hE fun n => if n = 0 then x else y
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    by_cases h : n = 0 <;> simp [h]
  · rintro (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]

include htr hcl hE in
lemma OP_ex (x y : M) : ∃ p, OP E p x y := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  obtain ⟨t, ht⟩ := UP_ex E hcl hE x y
  obtain ⟨p, hp⟩ := UP_ex E hcl hE s t
  refine ⟨p, fun z => (hp z).trans ⟨?_, fun h => h.imp
    (fun h => ext' E htr hE fun w => (h w).trans (hs w).symm)
    fun h => ext' E htr hE fun w => (h w).trans (ht w).symm⟩⟩
  rintro (rfl | rfl)
  exacts [Or.inl hs, Or.inr ht]

include hcl hE in
lemma OP_inj {p x y x' y' : M} (h1 : OP E p x y) (h2 : OP E p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  obtain ⟨t, ht⟩ := UP_ex E hcl hE x y
  obtain ⟨t', ht'⟩ := UP_ex E hcl hE x' y'
  have a1 := (h2 s).1 ((h1 s).2 (Or.inl hs))
  have a2 := (h2 t).1 ((h1 t).2 (Or.inr ht))
  have a3 := (h1 t').1 ((h2 t').2 (Or.inr ht'))
  have ha : x = x' := by
    rcases a1 with a1 | a1 <;> have := (hs x').1 ((a1 x').2 (Or.inl rfl)) <;> tauto
  subst ha
  have hb : y = x ∨ y = y' := by
    rcases a2 with a2 | a2 <;> have := (a2 y).1 ((ht y).2 (Or.inr rfl)) <;> tauto
  have hb' : y' = x ∨ y' = y := by
    rcases a3 with a3 | a3 <;> have := (a3 y').1 ((ht' y').2 (Or.inr rfl)) <;> tauto
  exact ⟨rfl, hb.elim (fun hb => hb'.elim (fun hb' => hb.trans hb'.symm) Eq.symm) id⟩

include hcl hE in
lemma OP_not_emp {p x y : M} (h1 : OP E p x y) : ¬ Emp E p := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  exact fun h => h s ((h1 s).2 (Or.inl hs))

/-- in a well-order, an embedding of a well-order below one point gives a shorter type -/
lemma type_lt_of_below {X Y : Type 1} (r : X → X → Prop) (s : Y → Y → Prop) [IsWellOrder X r]
    [IsWellOrder Y s] (f : X → Y) (hf : ∀ a b, r a b → s (f a) (f b)) (t : Y) (ht : ∀ a, s (f a) t) :
    Ordinal.type r < Ordinal.type s :=
  (RelEmbedding.ofMonotone (s := Subrel s (s · t)) (fun a => ⟨f a, ht a⟩) hf).ordinal_type_le.trans_lt
    ((Ordinal.type_subrel s t).trans_lt (Ordinal.typein_lt_type s t))

include hne htr hcl hE in
lemma part1 (w : L.Formula (Fin 2)) (hw : IsWellOrder M (Rel w)) (σ : L.Formula (Fin 3)) :
    ∃ (ψ : L.Formula (Fin 2)) (o : Ordinal.{1}), HasType (Rel (M := M) ψ) o ∧
      ∀ (p : M) (o' : Ordinal.{1}), HasType (Fam σ p) o' → o' < o := by
  classical
  obtain ⟨ψ, hψ⟩ : D L fun v : Fin 2 → M => Sum' E σ w (v 0) (v 1) := by
    simp only [Sum', OP, UP, Emp, WO, Str, iff_iff_implies_and_implies, and_iff_not_or_not,
      or_iff_not_imp_left, ← not_forall_not]
    repeat' first
      | exact D_me _ _ _
      | exact D_eqv _ _
      | exact D_Fam _ _ _ _
      | exact D_Rel _ _ _
      | exact D_bot
      | refine D_all ?_
      | refine D_imp ?_ ?_
  refine ⟨ψ, ?_⟩
  rw [show Rel ψ = Sum' E σ w by funext x y; exact propext (hψ ![x, y])]
  -- ranks in each well-order of the family
  have hwf : ∀ p : M, WellFounded fun x y : M => WO E σ p ∧ Fam σ p y y ∧ Str σ p x y := fun p => by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    obtain ⟨c, hc⟩ := range_ex E hcl hE f
    obtain ⟨x, hx, hm⟩ := (hf 0).1.2 c ⟨f 0, (hc _).2 ⟨0, rfl⟩⟩ fun x hx => by
      obtain ⟨n, rfl⟩ := (hc x).1 hx; exact (hf n).2.1
    obtain ⟨n, rfl⟩ := (hc x).1 hx
    exact hm _ ((hc _).2 ⟨n + 1, rfl⟩) (hf n).2.2
  -- coordinates of a code
  have : ∀ z : M, ∃ q : M × Ordinal.{1}, ∀ p x, OP E z p x → q = (p, ((hwf p).apply x).rank) :=
    fun z => by
    rcases em (∃ p x, OP E z p x) with ⟨p, x, h⟩ | h
    · exact ⟨(p, ((hwf p).apply x).rank), fun p' x' h' => by
        obtain ⟨rfl, rfl⟩ := OP_inj E hcl hE h h'; rfl⟩
    · exact ⟨(z, 0), fun p x h' => (h ⟨p, x, h'⟩).elim⟩
  choose F hF using this
  let r : {z : M // Sum' E σ w z z} → {z : M // Sum' E σ w z z} → Prop :=
    fun a b => Sum' E σ w a.1 b.1 ∧ a ≠ b
  have hdom : ∀ z : M, Sum' E σ w z z → Emp E z ∨ ∃ p x, OP E z p x ∧ WO E σ p ∧ Fam σ p x x := by
    rintro z (⟨h, -⟩ | ⟨p, x, p', x', h1, h2, h3, h4, h5, h6, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, x, h1, h3, h5⟩
  have hcode : ∀ {z z' p x : M}, OP E z p x → OP E z' p x → z = z' := fun h1 h2 =>
    ext' E htr hE fun u => (h1 u).trans (h2 u).symm
  -- well-foundedness
  have hwr : WellFounded r := by
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (Prod.Lex (Rel (M := M) w) (· < ·)))
      fun z : {z // Sum' E σ w z z} => ((if Emp E z.1 then 1 else 0 : ℕ), F z.1)) ?_
      (InvImage.wf _ (wellFounded_lt.prod_lex (hw.wf.prod_lex wellFounded_lt)))
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨⟨h, h' | ⟨p, x, h1, -⟩⟩ | ⟨p, x, p', x', h1, h2, h3, h4, h5, h6, h7⟩, hne'⟩
    · exact (hne' (Subtype.ext (ext' E htr hE fun u => ⟨fun k => (h' u k).elim,
        fun k => (h u k).elim⟩))).elim
    · exact Prod.Lex.left _ _ (by simp [h, OP_not_emp E hcl hE h1])
    · simp only [InvImage, if_neg (OP_not_emp E hcl hE h1), if_neg (OP_not_emp E hcl hE h2),
        hF _ _ _ h1, hF _ _ _ h2]
      refine Prod.Lex.right _ ?_
      rcases h7 with h7 | ⟨rfl, h7⟩
      · exact Prod.Lex.left _ _ h7
      · exact Prod.Lex.right _ (Acc.rank_lt_of_rel _
          ⟨h3, h6, h7, fun e => hne' (Subtype.ext (hcode h1 (e ▸ h2)))⟩)
  -- trichotomy
  have inst : IsWellOrder _ r := {
    wf := hwr
    trichotomous := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab hba
      by_contra n1
      rcases hdom b hb with hb' | ⟨p', x', h1', h2', h3'⟩
      · exact hab ⟨Or.inl ⟨hb', hdom a ha⟩, n1⟩
      rcases hdom a ha with ha' | ⟨p, x, h1, h2, h3⟩
      · exact hba ⟨Or.inl ⟨ha', hdom b hb⟩, Ne.symm n1⟩
      rcases trichotomous_of (Rel (M := M) w) p p' with h | rfl | h
      · exact hab ⟨Or.inr ⟨p, x, p', x', h1, h1', h2, h2', h3, h3', Or.inl h⟩, n1⟩
      · rcases h2.1 x x' h3 h3' with h | rfl | h
        · exact hab ⟨Or.inr ⟨p, x, p, x', h1, h1', h2, h2', h3, h3', Or.inr ⟨rfl, h.1⟩⟩, n1⟩
        · exact n1 (Subtype.ext (hcode h1 h1'))
        · exact hba ⟨Or.inr ⟨p, x', p, x, h1', h1, h2', h2, h3', h3, Or.inr ⟨rfl, h.1⟩⟩, Ne.symm n1⟩
      · exact hba ⟨Or.inr ⟨p', x', p, x, h1', h1, h2', h2, h3', h3, Or.inl h⟩, Ne.symm n1⟩ }
  refine ⟨@Ordinal.type _ r inst, ⟨inst, rfl⟩, ?_⟩
  rintro p _ ⟨hp, rfl⟩
  have hWO : WO E σ p := by
    refine ⟨fun x y hx hy => ?_, fun c hc hs => ?_⟩
    · simpa [Str] using trichotomous_of (fun a b : {x // Fam σ p x x} => Fam σ p a.1 b.1 ∧ a ≠ b)
        ⟨x, hx⟩ ⟨y, hy⟩
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨m, hm, hmin⟩ := hp.wf.has_min {a : {x // Fam σ p x x} | me E a.1 c}
        ⟨⟨x, hs x hx⟩, hx⟩
      exact ⟨m.1, hm, fun y hy hyx => hmin ⟨y, hs y hy⟩ hy ⟨hyx.1, fun e => hyx.2 (congrArg Subtype.val e)⟩⟩
  obtain ⟨e, he, h0⟩ := ZFSet.mem_wf.has_min M hne
  have E0 : Emp E ⟨e, he⟩ := fun w hw => h0 w.1 w.2 ((hE _ _).1 hw)
  choose c hc using fun x : {x // Fam σ p x x} => OP_ex E htr hcl hE p x.1
  exact type_lt_of_below _ r
    (fun x => ⟨c x, Or.inr ⟨p, x.1, p, x.1, hc x, hc x, hWO, hWO, x.2, x.2, Or.inr ⟨rfl, x.2⟩⟩⟩)
    (fun a b ⟨hab, hne'⟩ => ⟨Or.inr ⟨p, a.1, p, b.1, hc a, hc b, hWO, hWO, a.2, b.2, Or.inr ⟨rfl, hab⟩⟩,
      fun h => hne' (Subtype.ext (OP_inj E hcl hE (hc a) (Subtype.mk.inj h ▸ hc b)).2)⟩)
    ⟨⟨e, he⟩, Or.inl ⟨E0, Or.inl E0⟩⟩
    fun a => ⟨Or.inl ⟨E0, Or.inr ⟨p, a.1, hc a, hWO, a.2⟩⟩,
      fun h => OP_not_emp E hcl hE (hc a) (Subtype.mk.inj h ▸ E0)⟩

end OMA.S_mo_342341

open OMA.S_mo_342341 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_342341.main := by
  intro M hne htr hcl L _ E hE w hw
  have P := part1 E hne htr hcl hE w hw
  refine ⟨P, fun _ => ?_⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (L.Formula (Fin 3))
  choose ψ o ho hlt using fun n => P (e n)
  have up : ∀ n, ∃ m, o n < o m := fun n => by
    obtain ⟨φ, hφ⟩ := D_Rel (M := M) (ψ n) (1 : Fin 3) 2
    obtain ⟨m, rfl⟩ := he φ
    refine ⟨m, hlt m ⟨_, hne.some_mem⟩ _ ?_⟩
    convert ho n using 1
    funext x y
    exact propext (hφ _)
  have up2 : ∀ n k, ∃ m, o n < o m ∧ o k < o m := fun n k => by
    rcases le_total (o n) (o k) with h | h
    · obtain ⟨m, hm⟩ := up k; exact ⟨m, h.trans_lt hm, hm⟩
    · obtain ⟨m, hm⟩ := up n; exact ⟨m, hm, h.trans_lt hm⟩
  choose nx h1 h2 using up2
  let g : ℕ → ℕ := fun n => Nat.rec 0 (fun k a => nx a k) n
  refine ⟨fun n => o (g n), strictMono_nat_of_lt_succ fun n => h1 (g n) n,
    fun n => ⟨ψ (g n), ho _⟩, fun σ p o' h => ?_⟩
  obtain ⟨n, rfl⟩ := he σ
  exact ⟨n + 1, (hlt n p o' h).trans (h2 (g n) n)⟩
