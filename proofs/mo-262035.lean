import OMAStatements.S_mo_262035

namespace OMA.P_mo_262035

open Cardinal OMA.S_mo_262035

universe u

lemma bdd {l : Cardinal.{u}} (hl : l.IsRegular) (Y : Set (L l)) (hY : #Y < l) : ∃ b, ∀ y ∈ Y, y < b :=
  not_isCofinal_iff.1 fun h => (Order.cof_le h).not_gt (by rwa [Ordinal.cof_toType, hl.cof_ord])

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {k : Cardinal.{u}} {U : Ultrafilter (Set A)}
  {Nn : Set (Set A)} {Nc : Set (Set A → Set A)}

lemma bounded_of (hW : WeakExtender k U Nn Nc) (Y : Set A) (hY : #Y < k) : ∃ b, ∀ y ∈ Y, y < b :=
  let ⟨t, h2, h3, h4⟩ := ((hW.1.3 Y (fun a x => a.1 ∈ x) hY fun a => hW.1.2 a.1).and (hW.2.and hW.1.1)).exists
  (hW.3 t h3 h4).imp fun b hb y hy => hb y (h2 ⟨y, hy⟩)

variable (hk : ℵ₀ < k) (hb : ∀ Y : Set A, #Y < k → ∃ b, ∀ y ∈ Y, y < b)

include hb in
/-- A least strict upper bound. -/
lemma exists_sup (Y : Set A) (hY : #Y < k) : ∃ d, (∀ y ∈ Y, y < d) ∧ ∀ c < d, ∃ y ∈ Y, c ≤ y :=
  let ⟨d, hd, h⟩ := wellFounded_lt.has_min {b | ∀ y ∈ Y, y < b} (hb Y hY)
  ⟨d, hd, fun c hc => by by_contra h'; push Not at h'; exact h c h' hc⟩

include hk hb

lemma no_top (a : A) : ∃ b, a < b :=
  (hb {a} (by simpa using one_lt_aleph0.trans hk)).imp fun b h => h a rfl

/-- The points closed under a step relation form a closed unbounded set. -/
lemma closure_club {R : A → A → Prop} (hR : ∀ a, ∃ b, R a b) (hmono : ∀ a a' b, a' ≤ a → R a b → R a' b) :
    Club Set.univ {d : A | (∃ a, a < d) ∧ ∀ a < d, ∃ b < d, R a b} := by
  refine ⟨Set.subset_univ _, fun a _ => ?_, fun d _ hd => ⟨hd.1, fun b hb =>
    let ⟨e, ⟨_, he⟩, h1, h2⟩ := hd.2 b hb; (he b h1).imp fun c h => ⟨h.1.trans h2, h.2⟩⟩⟩
  choose g hg using hR
  choose st hst using fun x => no_top hk hb (g x)
  let x : ℕ → A := fun n => Nat.rec a (fun _ => st) n
  obtain ⟨d, hd, hd2⟩ := exists_sup hb (Set.range x) ((Set.countable_range x).le_aleph0.trans_lt hk)
  refine ⟨d, ⟨⟨a, hd _ ⟨0, rfl⟩⟩, fun b hbd => ?_⟩, hd _ ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd2 b hbd
  exact ⟨g (x n), (hst _).trans (hd _ ⟨n + 1, rfl⟩), hmono _ _ _ hn (hg _)⟩

variable (hU : NormalFine k U)
include hU

lemma ae_nat {p : ℕ → Set A → Prop} (h : ∀ n, ∀ᶠ t in U.1, p n t) : ∀ᶠ t in U.1, ∀ n, p n t :=
  (hU.3 (ULift ℕ) (fun n => p n.1) (by simpa using hk) fun n => h n.1).mono fun _ h n => h ⟨n⟩

/-- Normality: a choice of members of almost every t is almost always the same. -/
lemma press {q : A → Set A → Prop} (h : ∀ᶠ t in U.1, ∃ a ∈ t, q a t) : ∃ a, ∀ᶠ t in U.1, q a t :=
  let ⟨f, hf⟩ := h.choice
  let ⟨a, ha⟩ := hU.4 f (hf.mono fun _ h => h.1)
  ⟨a, (hf.and ha).mono fun _ h => h.2 ▸ h.1.2⟩

/-- Diagonal intersections of sets of measure one have measure one. -/
lemma diag {p : A → Set A → Prop} (h : ∀ a, ∀ᶠ t in U.1, p a t) : ∀ᶠ t in U.1, ∀ a ∈ t, p a t := by
  refine (U.em _).resolve_right fun hc => ?_
  push Not at hc
  exact (press hk hb hU hc).elim fun a ha => (ha.and (h a)).exists.elim fun _ h => h.1 h.2

lemma ae_nomax : ∀ᶠ t in U.1, ∀ a ∈ t, ∃ b ∈ t, a < b :=
  diag hk hb hU fun a => let ⟨b, h⟩ := no_top hk hb a; (hU.2 b).mono fun _ ht => ⟨b, ht, h⟩

/-- Almost every t contains its limit points of cofinality omega. -/
lemma ae_closed : ∀ᶠ t in U.1, ∀ x, CofOmega x → Lim t x → x ∈ t := by
  refine (U.em _).resolve_right fun hc => ?_
  have : ∀ᶠ t in U.1, ∃ b : ℕ → A, (∀ n, b n ∈ t) ∧ ∃ x ∉ t, ∀ a, a < x ↔ ∃ n, a < b n := by
    filter_upwards [hc] with t h
    push Not at h
    obtain ⟨x, ⟨e, he1, he2⟩, h2, h3⟩ := h
    choose b hb1 hb2 using fun n => h2.2 (e n) (he1 n)
    exact ⟨b, hb1, x, h3, fun a => ⟨fun h => (he2 a h).imp fun n hn => hn.trans_lt (hb2 n).1,
      fun ⟨n, h⟩ => h.trans (hb2 n).2⟩⟩
  obtain ⟨B, hB⟩ := this.choice
  choose c h4 using fun n => hU.4 _ (hB.mono fun _ h => h.1 n)
  have H := (ae_nat hk hb hU h4).and hB
  obtain ⟨t0, h0, -, x, -, hx⟩ := H.exists
  obtain ⟨t, ⟨h1, -, y, hy, hy'⟩, h2⟩ := (H.and (hU.2 x)).exists
  have : y = x := eq_of_forall_lt_iff fun a => by simp only [hy', hx, h0, h1]
  exact hy (this ▸ h2)

lemma card_eq (hW : WeakExtender k U Nn Nc) (Y : Set A) (hY : ∀ a, ∃ y ∈ Y, a < y) : k ≤ #Y ∧ #Y = #A := by
  have hkY : k ≤ #Y := not_lt.1 fun h => let ⟨b, h1⟩ := hb Y h; let ⟨y, h2, h3⟩ := hY b; (h1 y h2).asymm h3
  refine ⟨hkY, le_antisymm (mk_set_le _) ?_⟩
  -- almost every t has a supremum, in which its members are cofinal
  have : ∀ᶠ t in U.1, ∃ d, (∀ a ∈ t, a < d) ∧ (∀ c < d, ∃ a ∈ t, c < a) ∧ IsLUB t d := by
    filter_upwards [hU.1, ae_nomax hk hb hU] with t h1 h2
    obtain ⟨d, h3, h4⟩ := exists_sup hb t h1
    have h5 : ∀ c < d, ∃ a ∈ t, c < a := fun c hc =>
      let ⟨a, ha, h5⟩ := h4 c hc; let ⟨b, hb, h6⟩ := h2 a ha; ⟨b, hb, h5.trans_lt h6⟩
    exact ⟨d, h3, h5, fun a ha => (h3 a ha).le, fun u hu => not_lt.1 fun h =>
      let ⟨a, ha, h6⟩ := h5 u h; (hu ha).not_gt h6⟩
  obtain ⟨δ, hδ⟩ := this.choice
  obtain ⟨S, hS, hdis, hst, hch⟩ := hW.5
  -- a set which is stationary in the sense of N reflects to the supremum of almost every t
  have h1 : ∀ a, ∀ᶠ t in U.1, Stat Nn (Set.Iio (δ t)) (S a) := fun a => by
    refine (U.em _).resolve_right fun hcon => ?_
    obtain ⟨C, hCN, hC⟩ := hch a ((hcon.and hδ).mono fun t ht d hd => hd.unique ht.2.2.2 ▸ ht.1)
    have hg : ∀ a, ∃ b, ∀ᶠ t in U.1, ∃ x ∈ C t, a < x ∧ x < b := fun a => press hk hb hU (by
      filter_upwards [hC, hδ, hU.2 a] with t h1 ⟨h2, h3, h4⟩ h5
      obtain ⟨x, hx, h6⟩ := (h1 _ h4).1.2.1 a (h2 a h5)
      obtain ⟨b, hb, h7⟩ := h3 x ((h1 _ h4).1.1 hx)
      exact ⟨b, hb, x, hx, h6, h7⟩)
    obtain ⟨d, hdS, hd0, hdg⟩ := hst a _ (hW.6 C hCN) (closure_club hk hb hg fun a a' b haa h =>
      h.mono fun t ⟨x, h1, h2, h3⟩ => ⟨x, h1, haa.trans_lt h2, h3⟩)
    obtain ⟨e, he1, he2⟩ := hS a d hdS
    choose g hg1 hg2 using fun n => hdg (e n) (he1 n)
    obtain ⟨t, h2, h3, ⟨h4, -, h5⟩, h6⟩ := ((ae_nat hk hb hU hg2).and (hC.and (hδ.and (hU.2 d)))).exists
    exact (h3 _ h5).2 d hdS ((h3 _ h5).1.2.2 d (h4 d h6) ⟨hd0, fun a ha =>
      let ⟨n, hn⟩ := he2 a ha; let ⟨x, hx, h7, h8⟩ := h2 n; ⟨x, hx, hn.trans_lt h7, h8.trans (hg1 n)⟩⟩)
  -- Solovay: almost every t is determined by its supremum
  have h2 : ∀ᶠ t in U.1, ∀ a, Stat Nn (Set.Iio (δ t)) (S a) → a ∈ t := by
    refine (U.em _).resolve_right fun hcon => ?_
    have : ∀ᶠ t in U.1, ∃ x ∈ t, ∃ a, a ∉ t ∧ x ∈ S a := by
      filter_upwards [hcon, hW.2, hδ, ae_closed hk hb hU] with t h1 h2 ⟨h3, h4, _⟩ h6
      push Not at h1
      obtain ⟨a, h7, h8⟩ := h1
      obtain ⟨x, hxS, hx⟩ := h7 _ (hW.4 t h2) ⟨fun x ⟨⟨b, hb, h⟩, _⟩ => h.trans_lt (h3 b hb),
        fun c hc => let ⟨b, hb, h⟩ := h4 c hc; ⟨b, ⟨⟨b, hb, le_rfl⟩, .inl hb⟩, h⟩,
        fun d hd hl => let ⟨b, hb, h⟩ := h4 d hd; ⟨⟨b, hb, h.le⟩, .inr ⟨hl.1, fun c hc =>
          let ⟨y, hy, h1, h2⟩ := hl.2 c hc; hy.2.elim (⟨y, ·, h1, h2⟩) fun hy =>
            let ⟨w, hw, h5, h6⟩ := hy.2 c h1; ⟨w, hw, h5, h6.trans h2⟩⟩⟩⟩
      exact ⟨x, hx.2.elim id (h6 x (hS a x hxS)), a, h8, hxS⟩
    obtain ⟨y, hy⟩ := press hk hb hU this
    obtain ⟨t0, a, -, ha⟩ := hy.exists
    obtain ⟨t, ⟨b, hb, hb'⟩, h⟩ := (hy.and (hU.2 a)).exists
    exact hb (hdis _ _ _ ha hb' ▸ h)
  have hlim : ∀ᶠ t in U.1, ∀ a ∈ t, ∃ y ∈ Y, a < y ∧ y ∈ t :=
    diag hk hb hU fun a => let ⟨y, h1, h2⟩ := hY a; (hU.2 y).mono fun t ht => ⟨y, h1, h2, ht⟩
  let X : Set (Set A) := {t | #t < k ∧ (∀ a, a ∈ t ↔ Stat Nn (Set.Iio (δ t)) (S a)) ∧
    ∀ c < δ t, ∃ y ∈ Y, c < y ∧ y < δ t}
  have hX : ∀ᶠ t in U.1, t ∈ X := by
    filter_upwards [hU.1, hδ, diag hk hb hU h1, h2, hlim] with t h3 h4 h5 h6 h7
    exact ⟨h3, fun a => ⟨h5 a, h6 a⟩, fun c hc => let ⟨a, ha, h8⟩ := h4.2.1 c hc;
      let ⟨y, h9, h10, h11⟩ := h7 a ha; ⟨y, h9, h8.trans h10, h4.1 y h11⟩⟩
  -- the first member of Y above the supremum determines t
  choose ν h3 h4 using fun d : A =>
    wellFounded_lt.has_min {y : Y | d ≤ y} (let ⟨y, h1, h2⟩ := hY d; ⟨⟨y, h1⟩, h2.le⟩)
  have key : ∀ t ∈ X, ∀ s ∈ X, ν (δ t) = ν (δ s) → δ s ≤ δ t := fun t _ s hs h => not_lt.1 fun hlt =>
    let ⟨y, h1, h2, h5⟩ := hs.2.2 _ hlt;
    h4 (δ t) ⟨y, h1⟩ h2.le (show y < ν (δ t) from h ▸ h5.trans_le (h3 (δ s)))
  calc #A ≤ #(⋃₀ X) := mk_univ.symm.trans_le (mk_le_mk_of_subset fun a _ => (hX.and (hU.2 a)).exists)
    _ ≤ #X * ⨆ t : X, #t.1 := mk_sUnion_le X
    _ ≤ #Y * #Y := mul_le_mul' (mk_le_of_injective (f := fun t : X => ν (δ t.1)) fun x y h =>
      Subtype.ext (Set.ext fun a => by
        rw [x.2.2.1, y.2.2.1, (key _ y.2 _ x.2 h.symm).antisymm (key _ x.2 _ y.2 h)]))
      (ciSup_le' fun t => t.2.1.le.trans hkY)
    _ = #Y := mul_eq_self (hk.le.trans hkY)

omit hb hU in
lemma regular_of (hW : WeakExtender k U Nn Nc) : (#A).IsRegular := by
  have hb := bounded_of hW
  obtain ⟨Y, h1, h2⟩ := Order.exists_cof_eq A
  have h := card_eq hk hb hW.1 hW Y fun a =>
    let ⟨b, h3⟩ := no_top hk hb a; let ⟨y, h4, h5⟩ := h1 b; ⟨y, h4, h3.trans_le h5⟩
  have h3 := (Ordinal.cof_type A).trans (h2.symm.trans h.2)
  exact h3 ▸ isRegular_cof (Ordinal.one_lt_cof_iff.1 (h3 ▸ one_lt_aleph0.trans (hk.trans_le (h.1.trans h.2.le))))

end

lemma ulam {c : Cardinal.{u}} {B : Type u} (hc : ℵ₀ ≤ c) (hB : #B = c)
    (e : L (Order.succ c) → L (Order.succ c) → B) {S : Set (L (Order.succ c))} (hS : Stat Set.univ Set.univ S) :
    ∃ i : B, #{a | Stat Set.univ Set.univ {d | d ∈ S ∧ a < d ∧ e d a = i}} = Order.succ c := by
  have hl := isRegular_succ hc
  have hcl := Order.lt_succ c
  have hk := hc.trans_lt hcl
  have hb := bdd hl
  have h1 : ∀ a, ∃ i : B, Stat Set.univ Set.univ {d | d ∈ S ∧ a < d ∧ e d a = i} := by
    intro a
    by_contra hcon
    simp only [Stat, not_exists, not_forall] at hcon
    choose C _ hC hdis using hcon
    have hR : ∀ x : L (Order.succ c), ∃ b, a < b ∧ ∀ i, ∃ y ∈ C i, x < y ∧ y < b := fun x => by
      choose n hn1 hn2 using fun i => (hC i).2.1 x (Set.mem_univ _)
      obtain ⟨b, h2⟩ := hb (insert a (Set.range n)) (mk_insert_le.trans_lt
        (add_lt_of_lt hl.1 (mk_range_le.trans_lt (hB ▸ hcl)) (one_lt_aleph0.trans hk)))
      exact ⟨b, h2 a (Set.mem_insert _ _), fun i => ⟨n i, hn1 i, hn2 i, h2 _ (Or.inr ⟨i, rfl⟩)⟩⟩
    obtain ⟨d, hdS, ⟨x, hx⟩, hd⟩ := hS _ (Set.mem_univ _) (closure_club hk hb hR
      fun x x' b hx h => ⟨h.1, fun i => let ⟨y, h1, h2, h3⟩ := h.2 i; ⟨y, h1, hx.trans_lt h2, h3⟩⟩)
    obtain ⟨b, h2, h3, -⟩ := hd x hx
    exact hdis (e d a) d ⟨⟨hdS, h3.trans h2, rfl⟩, (hC (e d a)).2.2 d (Set.mem_univ _) ⟨⟨x, hx⟩, fun z hz =>
      let ⟨b', h4, _, h5⟩ := hd z hz; let ⟨y, h6, h7, h8⟩ := h5 (e d a); ⟨y, h6, h7, h8.trans h4⟩⟩⟩
  choose f hf using h1
  obtain ⟨i, hi⟩ := infinite_pigeonhole_card f (Order.succ c) (by simp) hk.le (by rwa [hl.cof_ord, hB])
  exact ⟨i, le_antisymm ((mk_set_le _).trans (by simp))
    (hi.trans (mk_le_mk_of_subset fun a (h : f a = i) => h ▸ hf a))⟩

end OMA.P_mo_262035

theorem OMA.solution : type_of% @OMA.S_mo_262035.main :=
  fun k _ hk => ⟨fun A _ _ U Nn Nc hW Y hY =>
    (OMA.P_mo_262035.card_eq hk (OMA.P_mo_262035.bounded_of hW) hW.1 hW Y hY).2,
    fun A _ _ U Nn Nc hW => OMA.P_mo_262035.regular_of hk hW,
    fun c B hc hB e he S hS => (OMA.P_mo_262035.ulam hc hB e hS).imp fun i hi =>
      ⟨hi, fun a b hab => Set.disjoint_left.2 fun d ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => hab (he d h1 h3 (h2.trans h4.symm))⟩⟩
