import OMAStatements.S_mo_416997

section

open OMA.S_mo_416997

namespace OMA.P416997

/-! ### Countable closure -/

def code : Fm → ℕ
  | .mem i j => 5 * i.pair j
  | .eq i j => 5 * i.pair j + 1
  | .neg f => 5 * code f + 2
  | .and f g => 5 * (code f).pair (code g) + 3
  | .ex f => 5 * code f + 4

lemma code_inj (f : Fm) : ∀ g, code f = code g ↔ f = g := by
  induction f <;> intro g <;> cases g <;> simp [code, *] <;> omega

instance : Countable Fm := Function.Injective.countable fun f g => (code_inj f g).1

abbrev Z := ZFSet.{0} ⊕ Ordinal.{0}

lemma list_countable {S : Set ZFSet.{0}} (hS : S.Countable) :
    {l : List ZFSet.{0} | ∀ p ∈ l, p ∈ S}.Countable :=
  have := hS.to_subtype
  (Set.countable_range (List.map ((↑) : S → ZFSet.{0}))).mono fun l hl => CanLift.prf l hl

lemma exists_closed (F : Ordinal.{0} → List ZFSet.{0} → Set Z) (hF : ∀ δ e, (F δ e).Countable)
    (X₀ : Set Z) (h₀ : X₀.Countable) : ∃ X : Set Z, X₀ ⊆ X ∧ X.Countable ∧
      ∀ δ e, Sum.inr δ ∈ X → (∀ p ∈ e, Sum.inl p ∈ X) → F δ e ⊆ X := by
  let X : ℕ → Set Z := fun k => Nat.rec X₀ (fun _ Y => Y ∪ ⋃ δ ∈ Sum.inr ⁻¹' Y,
    ⋃ e ∈ {e : List ZFSet.{0} | ∀ p ∈ e, Sum.inl p ∈ Y}, F δ e) k
  have hm : Monotone X := monotone_nat_of_le_succ fun k => Set.subset_union_left
  have hc : ∀ k, (X k).Countable := fun k => by
    induction k with
    | zero => exact h₀
    | succ k ih => exact ih.union ((ih.preimage Sum.inr_injective).biUnion fun δ _ =>
        (list_countable (ih.preimage Sum.inl_injective)).biUnion fun e _ => hF δ e)
  have hev : ∀ z ∈ ⋃ k, X k, ∀ᶠ k in Filter.atTop, z ∈ X k := fun z hz =>
    (Set.mem_iUnion.1 hz).elim fun j hj => Filter.eventually_atTop.2 ⟨j, fun k h => hm h hj⟩
  refine ⟨⋃ k, X k, Set.subset_iUnion X 0, Set.countable_iUnion hc, fun δ e hδ he => ?_⟩
  obtain ⟨k, hk, hk'⟩ :=
    ((hev _ hδ).and ((List.finite_toSet e).eventually_all.2 fun p hp => hev _ (he p hp))).exists
  exact fun z hz => Set.subset_iUnion X (k + 1) (Or.inr (Set.mem_biUnion hk (Set.mem_biUnion hk' hz)))

lemma getD_mem {T : Set ZFSet.{0}} (h0 : ∅ ∈ T) {e : List ZFSet.{0}} (he : ∀ p ∈ e, p ∈ T) (j : ℕ) :
    e.getD j ∅ ∈ T := by
  rw [List.getD_eq_getElem?_getD]
  cases h : e[j]?
  exacts [h0, he _ (List.mem_of_getElem? h)]

/-! ### The Mostowski collapse of the range of `g` -/

noncomputable def coll (g : ℕ → ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.fix fun x ih => ZFSet.range fun n : {n : ℕ // g n ∈ x} => ih (g n.1) n.2

lemma mem_coll (g : ℕ → ZFSet.{0}) (x z : ZFSet.{0}) :
    z ∈ coll g x ↔ ∃ y ∈ Set.range g, y ∈ x ∧ coll g y = z := by
  rw [coll, WellFounded.fix_eq]
  simp

lemma coll_empty (g : ℕ → ZFSet.{0}) : coll g ∅ = ∅ := by
  ext
  simp [mem_coll]

lemma coll_fix (g : ℕ → ZFSet.{0}) (c : Set ZFSet.{0}) (hc : ∀ x ∈ c, ∀ y ∈ x, y ∈ c)
    (hg : c ⊆ Set.range g) (x : ZFSet.{0}) : x ∈ c → coll g x = x := by
  induction x using ZFSet.mem_wf.induction with
  | _ x ih =>
    intro hx
    ext z
    rw [mem_coll]
    constructor
    · rintro ⟨y, -, hy, rfl⟩
      rwa [ih y hy (hc x hx y hy)]
    · exact fun hz => ⟨z, hg (hc x hx z hz), hz, ih z hz (hc x hx z hz)⟩

section

variable {g : ℕ → ZFSet.{0}} {T : Set ZFSet.{0}}
  (hext : ∀ x ∈ T, ∀ y ∈ T, (∀ z ∈ Set.range g, z ∈ x ↔ z ∈ y) → x = y)
  (hdown : ∀ x ∈ T, ∀ z ∈ Set.range g, z ∈ x → z ∈ T)

include hext hdown

lemma coll_inj (x : ZFSet.{0}) : x ∈ T → ∀ y ∈ T, coll g x = coll g y → x = y := by
  induction x using ZFSet.mem_wf.induction with
  | _ x ih =>
    intro hx y hy h
    refine hext x hx y hy fun z hz => ⟨fun hzx => ?_, fun hzy => ?_⟩
    · obtain ⟨u, hu, huy, e⟩ := (mem_coll g y _).1 (h ▸ (mem_coll g x _).2 ⟨z, hz, hzx, rfl⟩)
      rwa [ih z hzx (hdown x hx z hz hzx) u (hdown y hy u hu huy) e.symm]
    · obtain ⟨u, hu, hux, e⟩ := (mem_coll g x _).1 (h ▸ (mem_coll g y _).2 ⟨z, hz, hzy, rfl⟩)
      rwa [← ih u hux (hdown x hx u hu hux) z (hdown y hy z hz hzy) e]

lemma coll_mem_iff (hT : T ⊆ Set.range g) {x y : ZFSet.{0}} (hx : x ∈ T) (hy : y ∈ T) :
    coll g x ∈ coll g y ↔ x ∈ y := by
  rw [mem_coll]
  exact ⟨fun ⟨z, hz, hzy, e⟩ => coll_inj hext hdown z (hdown y hy z hz hzy) x hx e ▸ hzy,
    fun h => ⟨x, hT hx, h, rfl⟩⟩

/-- Truth in the image of `U` under the collapse is truth in `M`, if `U` has the Skolem property. -/
lemma coll_iso (hT : T ⊆ Set.range g) (h0 : ∅ ∈ T) {U M : Set ZFSet.{0}} (hU : U ⊆ T) (hM : U ⊆ M)
    (h : ∀ f e, (∀ p ∈ e, p ∈ T) → (∃ x ∈ M, Fm.Holds M f (x :: e)) → ∃ x ∈ U, Fm.Holds M f (x :: e))
    (f : Fm) : ∀ e, (∀ p ∈ e, p ∈ T) →
      (Fm.Holds (coll g '' U) f (e.map (coll g)) ↔ Fm.Holds M f e) := by
  have hget : ∀ (e : List ZFSet.{0}) i, (e.map (coll g)).getD i ∅ = coll g (e.getD i ∅) :=
    fun e i => by rw [← List.getD_map _ _ (coll g), coll_empty]
  induction f with
  | mem i j =>
    intro e he
    simp only [Fm.Holds, hget]
    exact coll_mem_iff hext hdown hT (getD_mem h0 he i) (getD_mem h0 he j)
  | eq i j =>
    intro e he
    simp only [Fm.Holds, hget]
    exact ⟨coll_inj hext hdown _ (getD_mem h0 he i) _ (getD_mem h0 he j), congrArg _⟩
  | neg f ih => exact fun e he => not_congr (ih e he)
  | and f f' ih ih' => exact fun e he => and_congr (ih e he) (ih' e he)
  | ex f ih =>
    intro e he
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h'⟩
      exact ⟨x, hM hx, (ih (x :: e) (List.forall_mem_cons.2 ⟨hU hx, he⟩)).1 h'⟩
    · intro h'
      obtain ⟨x, hx, h'⟩ := h f e he h'
      exact ⟨_, ⟨x, hx, rfl⟩, (ih (x :: e) (List.forall_mem_cons.2 ⟨hU hx, he⟩)).2 h'⟩

end

/-! ### The constructible hierarchy -/

lemma mem_L {a : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ L a ↔ ∃ b < a, x ∈ Def (L b) := by
  rw [L]; simp

lemma L_mono {a b : Ordinal.{0}} (h : a ≤ b) : L a ⊆ L b := fun x hx =>
  let ⟨c, hc, hx⟩ := mem_L.1 hx
  mem_L.2 ⟨c, hc.trans_le h, hx⟩

lemma L_trans {a : Ordinal.{0}} {x z : ZFSet.{0}} (hx : x ∈ L a) (hz : z ∈ x) : z ∈ L a := by
  obtain ⟨b, hb, f, e, he, h⟩ := mem_L.1 hx
  exact L_mono hb.le ((h z).1 hz).1

lemma L_sub_Def (a : Ordinal.{0}) : L a ⊆ Def (L a) := fun x hx =>
  ⟨.mem 0 1, [x], by simpa using hx, fun z => ⟨fun h => ⟨L_trans hx h, h⟩, fun h => h.2⟩⟩

lemma L_set (a : Ordinal.{0}) : ∃ s : ZFSet.{0}, ∀ z, z ∈ s ↔ z ∈ L a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    choose s hs using ih
    refine ⟨ZFSet.sep (· ∈ L a) (ZFSet.sUnion (ZFSet.range fun b : Set.Iio a =>
      ZFSet.powerset (s b.1 b.2))), fun z => ZFSet.mem_sep.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨b, hb, f, e, he, hz⟩ := mem_L.1 h
    exact ZFSet.mem_sUnion.2 ⟨_, ZFSet.mem_range.2 ⟨⟨b, hb⟩, rfl⟩,
      ZFSet.mem_powerset.2 fun y hy => (hs b hb y).2 ((hz y).1 hy).1⟩

lemma list_lift (h : ZFSet.{0} → ZFSet.{0}) (U : Set ZFSet.{0}) (l : List ZFSet.{0}) :
    (∀ p ∈ l, p ∈ h '' U) → ∃ l' : List ZFSet.{0}, (∀ p ∈ l', p ∈ U) ∧ l'.map h = l := by
  induction l with
  | nil => exact fun _ => ⟨[], by simp, rfl⟩
  | cons a l ih =>
    intro hl
    obtain ⟨⟨b, hb, rfl⟩, hl'⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l', h1, rfl⟩ := ih hl'
    exact ⟨b :: l', List.forall_mem_cons.2 ⟨hb, h1⟩, rfl⟩

/-- A countable class of sets and ordinals with the closure properties used for condensation. -/
structure Hull (κ : Ordinal.{0}) (A : Set ZFSet.{0}) (B : Set Ordinal.{0}) : Prop where
  empty : ∅ ∈ A
  top : κ ∈ B
  sk : ∀ δ ∈ B, ∀ f e, (∀ p ∈ e, p ∈ A) →
    (∃ x ∈ L δ, Fm.Holds (L δ) f (x :: e)) → ∃ x ∈ A ∩ L δ, Fm.Holds (L δ) f (x :: e)
  df : ∀ δ ∈ B, ∀ f e, (∀ p ∈ e, p ∈ A) → ∃ y ∈ A, ∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e
  st : ∀ β ∈ B, ∀ y ∈ A, y ∈ L β → ∃ δ ∈ B, δ < β ∧ ∃ f e,
    (∀ p ∈ e, p ∈ A ∩ L δ) ∧ ∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e

lemma exists_hull (κ : Ordinal.{0}) (c : Set ZFSet.{0}) (hc : c.Countable) :
    ∃ A B, c ⊆ A ∧ A.Countable ∧ B.Countable ∧ Hull κ A B := by
  choose sL hsL using L_set
  obtain ⟨X, hX0, hXc, hX⟩ := exists_closed (fun δ e =>
    let δ' := Classical.epsilon fun b => b < δ ∧ e.getD 0 ∅ ∈ Def (L b)
    insert (Sum.inr δ') (Sum.inl '' (Set.range (fun f => Classical.epsilon fun x =>
      x ∈ L δ ∧ Fm.Holds (L δ) f (x :: e)) ∪ Set.range (fun f => ZFSet.sep
        (fun z => Fm.Holds (L δ) f (z :: e)) (sL δ)) ∪ {p | p ∈ Classical.epsilon fun e' =>
          ∃ f, (∀ p ∈ e', p ∈ L δ') ∧ ∀ z, z ∈ e.getD 0 ∅ ↔ z ∈ defSet (L δ') f e'})))
    (fun δ e => ((((Set.countable_range _).union (Set.countable_range _)).union
      (List.finite_toSet _).countable).image _).insert _)
    (insert (Sum.inr κ) (Sum.inl '' insert ∅ c)) (((hc.insert _).image _).insert _)
  refine ⟨Sum.inl ⁻¹' X, Sum.inr ⁻¹' X, fun x hx => hX0 (Or.inr ⟨x, Or.inr hx, rfl⟩),
    hXc.preimage Sum.inl_injective, hXc.preimage Sum.inr_injective,
    hX0 (Or.inr ⟨∅, Or.inl rfl, rfl⟩), hX0 (Or.inl rfl),
    fun δ hδ f e he h => ⟨_, ⟨hX δ e hδ he (Or.inr ⟨_, Or.inl (Or.inl ⟨f, rfl⟩), rfl⟩),
      (Classical.epsilon_spec h).1⟩, (Classical.epsilon_spec h).2⟩,
    fun δ hδ f e he => ⟨_, hX δ e hδ he (Or.inr ⟨_, Or.inl (Or.inr ⟨f, rfl⟩), rfl⟩),
      fun z => ZFSet.mem_sep.trans (and_congr_left' (hsL δ z))⟩, fun β hβ y hy hyβ => ?_⟩
  have h6 := hX β [y] hβ (by simpa using hy)
  obtain ⟨h3, h4⟩ := Classical.epsilon_spec (mem_L.1 hyβ)
  obtain ⟨f, h7, h8⟩ := Classical.epsilon_spec (exists_comm.1 h4)
  exact ⟨_, h6 (Or.inl rfl), h3, f, _, fun p hp => ⟨h6 (Or.inr ⟨p, Or.inr hp, rfl⟩), h7 p hp⟩, h8⟩

end OMA.P416997

open OMA.P416997

theorem OMA.solution : type_of% @OMA.S_mo_416997.main := by
  intro c hc hct
  refine Iff.mpr (and_iff_left_of_imp fun H T hT => ⟨fun ⟨α, _, h⟩ => ⟨α, h⟩, fun ⟨κ, h1, h2⟩ =>
    (H κ h1).imp fun α ⟨hα, h3, h4⟩ => ⟨hα, h3, fun t ht => (h4 t.1 t.2 (hT t ht)).2 (h2 t ht)⟩⟩)
    fun κ hcκ => ?_
  obtain ⟨A, B, hcA, hAc, hBc, H⟩ := exists_hull κ c hc
  obtain ⟨g, hg⟩ := hAc.exists_eq_range ⟨∅, H.empty⟩
  let T := A ∩ insert ∅ (L κ)
  have hmemκ : ∀ x ∈ T, ∀ z ∈ x, z ∈ L κ := by
    rintro x ⟨-, rfl | hx⟩ z hz
    · simp at hz
    · exact L_trans hx hz
  have hsub : ∀ x ∈ T, ∀ y ∈ T, (∀ z ∈ Set.range g, z ∈ x → z ∈ y) → ∀ z ∈ x, z ∈ y := by
    intro x hx y hy h z hz
    by_contra hzy
    obtain ⟨z', h1, h2⟩ := H.sk κ H.top (.and (.mem 0 1) (.neg (.mem 0 2))) [x, y]
      (by simp [hx.1, hy.1]) ⟨z, hmemκ x hx z hz, by simpa [Fm.Holds] using ⟨hz, hzy⟩⟩
    simp [Fm.Holds] at h2
    exact h2.2 (h z' (hg ▸ h1.1) h2.1)
  have hext : ∀ x ∈ T, ∀ y ∈ T, (∀ z ∈ Set.range g, z ∈ x ↔ z ∈ y) → x = y := fun x hx y hy h =>
    ZFSet.ext fun z => ⟨hsub x hx y hy (fun z hz => (h z hz).1) z, hsub y hy x hx (fun z hz => (h z hz).2) z⟩
  have hdown : ∀ x ∈ T, ∀ z ∈ Set.range g, z ∈ x → z ∈ T := fun x hx z hz hzx =>
    ⟨hg ▸ hz, Or.inr (hmemκ x hx z hzx)⟩
  have hUT : ∀ δ ≤ κ, A ∩ L δ ⊆ T := fun δ hδ x hx => ⟨hx.1, Or.inr (L_mono hδ hx.2)⟩
  -- truth in a level and in the image of its part in the hull
  have htruth := fun δ (hδ : δ ∈ B) (hδκ : δ ≤ κ) =>
    coll_iso hext hdown (fun x hx => hg ▸ hx.1) ⟨H.empty, Or.inl rfl⟩ (hUT δ hδκ)
      Set.inter_subset_right fun f e he => H.sk δ hδ f e fun p hp => (he p hp).1
  -- the image of a definable set
  have hdef : ∀ δ ∈ B, δ ≤ κ → ∀ (f : Fm) (e : List ZFSet.{0}), (∀ p ∈ e, p ∈ A ∩ L δ) →
      ∀ y, (∀ z, z ∈ y ↔ z ∈ defSet (L δ) f e) →
      ∀ v, v ∈ coll g y ↔ v ∈ defSet (coll g '' (A ∩ L δ)) f (e.map (coll g)) := by
    intro δ hδ hδκ f e he y hy v
    have he' : ∀ p ∈ e, p ∈ T := fun p hp => hUT δ hδκ (he p hp)
    rw [mem_coll, ← hg]
    constructor
    · rintro ⟨z, hzA, hzy, rfl⟩
      have h1 := (hy z).1 hzy
      exact ⟨⟨z, ⟨hzA, h1.1⟩, rfl⟩, (htruth δ hδ hδκ f (z :: e)
        (List.forall_mem_cons.2 ⟨hUT δ hδκ ⟨hzA, h1.1⟩, he'⟩)).2 h1.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, hz.1, (hy z).2 ⟨hz.2, (htruth δ hδ hδκ f (z :: e)
        (List.forall_mem_cons.2 ⟨hUT δ hδκ hz, he'⟩)).1 h⟩, rfl⟩
  -- condensation
  have key : ∀ β, β ∈ B → β ≤ κ → ∃ α < Ordinal.omega.{0} 1, coll g '' (A ∩ L β) = L α := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ hβκ
      let I := ↥(B ∩ Set.Iio β)
      have : Countable I := (hBc.mono Set.inter_subset_left).to_subtype
      choose a ha haL using fun i : I => ih i.1 i.2.2 i.2.1 ((le_of_lt i.2.2).trans hβκ)
      refine ⟨⨆ i, a i + 1, Ordinal.iSup_lt_omega_one fun i =>
        (Cardinal.isSuccLimit_omega 1).add_one_lt (ha i), ?_⟩
      ext u
      constructor
      · rintro ⟨y, ⟨hyA, hyβ⟩, rfl⟩
        obtain ⟨δ, hδ, hδβ, f, e, he, hy⟩ := H.st β hβ y hyA hyβ
        let i : I := ⟨δ, hδ, hδβ⟩
        refine mem_L.2 ⟨a i, Ordinal.lt_iSup_add_one a i, f, e.map (coll g),
          List.forall_mem_map.2 fun q hq => (haL i).subset ⟨q, he q hq, rfl⟩, ?_⟩
        rw [← haL i]
        exact hdef δ hδ (hδβ.le.trans hβκ) f e he y hy
      · intro hu
        obtain ⟨ξ, hξ, hu⟩ := mem_L.1 hu
        obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hξ
        obtain ⟨f, e', he', hu'⟩ : u ∈ Def (L (a i)) := (Order.lt_add_one_iff.1 hi).lt_or_eq.elim
          (fun h => L_sub_Def _ (mem_L.2 ⟨ξ, h, hu⟩)) (· ▸ hu)
        rw [← haL i] at he' hu'
        obtain ⟨e, he, rfl⟩ := list_lift _ _ e' he'
        obtain ⟨y, hyA, hy⟩ := H.df i.1 i.2.1 f e fun p hp => (he p hp).1
        exact ⟨y, ⟨hyA, mem_L.2 ⟨i.1, i.2.2, f, e, fun p hp => (he p hp).2, hy⟩⟩, ZFSet.ext fun v =>
          (hdef i.1 i.2.1 ((le_of_lt i.2.2).trans hβκ) f e he y hy v).trans (hu' v).symm⟩
  obtain ⟨α, hα, hL⟩ := key κ H.top le_rfl
  have hfix := coll_fix g c hct (hg ▸ hcA)
  refine ⟨α, hα, fun x hx => hL ▸ ⟨x, ⟨hcA hx, hcκ hx⟩, hfix x hx⟩, fun f e he => ?_⟩
  have h1 := htruth κ H.top le_rfl f e fun p hp => ⟨hcA (he p hp), Or.inr (hcκ (he p hp))⟩
  rwa [(List.map_congr_left fun p hp => hfix p (he p hp)).trans e.map_id', hL] at h1

end
