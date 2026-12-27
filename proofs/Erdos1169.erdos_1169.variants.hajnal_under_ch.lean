import FormalConjectures.ErdosProblems.«1169»

namespace OMA.E1169
open Cardinal Ordinal Set
open scoped Cardinal

universe u v

noncomputable abbrev W := (ω_ (1 : Ordinal.{u})).ToType
noncomputable abbrev WSquare := (ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)
abbrev lexSq (x y : W.{u} × W.{u}) : Prop := Prod.Lex (· < ·) (· < ·) x y

lemma countable_below (b : W.{u}) : (Iio b).Countable := by
  apply le_aleph0_iff_set_countable.1; apply lt_aleph_one_iff.1
  have h := mk_Iio_lt b (by change (mk (ω_ (1 : Ordinal.{u})).ToType).ord = typeLT (ω_ (1 : Ordinal.{u})).ToType; rw [mk_toType, card_omega, ord_aleph, type_toType])
  simpa only [W, mk_toType, card_omega] using h

lemma countable_atMost (b : W.{u}) : (Iic b).Countable :=
  ((countable_below b).insert b).mono fun _ ha => ha.lt_or_eq.elim Or.inr Or.inl

lemma not_countable_W : ¬ (univ : Set W.{u}).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff, mk_univ, W, mk_toType, card_omega]; exact lt_irrefl _

lemma countable_bddAbove {s : Set W.{u}} (hs : s.Countable) : BddAbove s := by
  by_contra h
  have hbig : ∀ b : W.{u}, ∃ c ∈ s, b < c := fun b => by by_contra! hn; exact h ⟨b, fun _ hc => hn _ hc⟩
  let _ : Countable s := hs.to_subtype
  exact not_countable_W ((countable_iUnion fun c : s => countable_below c.val).mono fun b _ => by obtain ⟨c, hc, hbc⟩ := hbig b; exact mem_iUnion.2 ⟨⟨c, hc⟩, hbc⟩)

def OnePerCol {A : Type*} (X : Set (A × A)) : Prop := X.InjOn Prod.snd
def DoubleLimit {A : Type*} [LinearOrder A] (Y : Set (A × A)) (μ : A) : Prop :=
  (Iio μ).Nonempty ∧ ∀ b < μ, ∃ c, b < c ∧ c < μ ∧ ∀ a < μ, ∃ t, a < t ∧ t < μ ∧ (t, c) ∈ Y
def FreeFor {A : Type*} (F : A × A → Set (A × A)) (X : Set (A × A)) : Prop := ∀ ⦃p q⦄, p ∈ X → q ∈ X → p ∉ F q

lemma finiteBound {A : Type*} [LinearOrder A] {μ b : A} (hb : b < μ) {s : Set A} (hs : s.Finite) :
    ∃ t, b ≤ t ∧ t < μ ∧ ∀ x ∈ s, x < μ → x ≤ t := by
  let S := insert b (s ∩ Iio μ)
  obtain ⟨t, ht⟩ := ((hs.subset inter_subset_left).insert b).exists_maximal ⟨b, mem_insert _ _⟩
  exact ⟨t, le_of_not_gt fun h => not_lt_of_ge (ht.2 (mem_insert _ _) h.le) h,
    ht.1.elim (· ▸ hb) (·.2), fun x hx hxμ => le_of_not_gt fun h => not_lt_of_ge (ht.2 (mem_insert_of_mem _ ⟨hx, hxμ⟩) h.le) h⟩

lemma restrict_dl {A : Type*} [LinearOrder A] (F : A × A → Set (A × A)) (hF : ∀ p, OnePerCol (F p))
    {ι : Type*} [Finite ι] (q : ι → A × A) {Y : Set (A × A)} {b μ : A} (hY : DoubleLimit Y μ) (hb : b < μ) :
    DoubleLimit {p ∈ Y | b < p.1 ∧ b < p.2 ∧ ∀ i, p ∉ F (q i)} μ := ⟨hY.1, fun u hu => by
  obtain ⟨c, huc, hcμ, hcol⟩ := hY.2 (max u b) (max_lt hu hb)
  refine ⟨c, (le_max_left _ _).trans_lt huc, hcμ, fun a ha => ?_⟩
  have hfin : {t | ∃ i, (t, c) ∈ F (q i)}.Finite := by
    rw [setOf_exists]; exact finite_iUnion fun i => Subsingleton.finite fun _ hx _ hy => congrArg Prod.fst (hF (q i) hx hy rfl)
  obtain ⟨w, hwab, hwμ, hw⟩ := finiteBound (max_lt ha hb) hfin
  obtain ⟨t, hwt, htμ, hty⟩ := hcol w hwμ
  exact ⟨t, ((le_max_left _ _).trans hwab).trans_lt hwt, htμ, hty, ((le_max_right _ _).trans hwab).trans_lt hwt,
    (le_max_right _ _).trans_lt huc, fun i ht => not_lt_of_ge (hw t ⟨i, ht⟩ htμ) hwt⟩⟩

lemma exists_transversal {A : Type*} [LinearOrder A] [WellFoundedLT A] (hCount : ∀ μ : A, (Iio μ).Countable)
    (F : A × A → Set (A × A)) (hF : ∀ p, OnePerCol (F p)) (hDir : ∀ p q, p ∈ F q → p.1 < q.1 ∧ q.2 < p.2) (μ : A) :
    ∀ {ι : Type v} [Countable ι] (Y : ι → Set (A × A)) (tag : ι → A),
      (∀ i, tag i ≤ μ) → (∀ i, DoubleLimit (Y i) (tag i)) → (∀ i, ∀ p ∈ Y i, p.1 < tag i ∧ p.2 < tag i) →
      ∃ X : Set (A × A), X ⊆ ⋃ i, Y i ∧ OnePerCol X ∧ FreeFor F X ∧ ∀ i, (X ∩ Y i).Nonempty := by
  classical
  induction μ using WellFounded.induction (wellFounded_lt (α := A)) with
  | h μ ih =>
    intro ι hι Y tag htag hY hBelow
    by_cases hNonempty : (Iio μ).Nonempty
    · by_cases hAbove : ∀ b < μ, ∃ c, b < c ∧ c < μ
      · let _ : Countable (Iio μ) := hCount μ; let _ : Nonempty (Iio μ) := hNonempty.to_subtype
        obtain ⟨e, he⟩ := exists_surjective_nat (Iio μ)
        let T := {i : ι // tag i = μ}; obtain ⟨enum, henum⟩ := exists_surjective_nat (Option T)
        let topD (n : ℕ) : Set (A × A) := (enum n).elim univ fun i => Y i
        have hTopD : ∀ n, DoubleLimit (topD n) μ := fun n => by
          unfold topD; cases enum n with
          | none => exact ⟨hNonempty, fun b hb => by obtain ⟨c, hbc, hcμ⟩ := hAbove b hb; exact ⟨c, hbc, hcμ, fun a ha => by obtain ⟨t, hat, htμ⟩ := hAbove a ha; exact ⟨t, hat, htμ, mem_univ _⟩⟩⟩
          | some i => simpa only [Option.elim_some, ← i.2] using hY i
        let Below := {p : A × A // p.2 < μ}
        let spec (n : ℕ) (prev : ∀ i < n, Below) (p : Below) : Prop :=
          p.1 ∈ topD n ∧ (e n).1 < p.1.2 ∧ p.1.2 < p.1.1 ∧ p.1.1 < μ ∧ ∀ (i : ℕ) (hi : i < n), (prev i hi).1.2 < p.1.2 ∧ p.1 ∉ F (prev i hi).1
        have hpick : ∀ n (prev : ∀ i < n, Below), ∃ p, spec n prev p := fun n prev => by
          obtain ⟨b, hen, hbμ, hb⟩ := finiteBound (e n).2 (finite_range fun i : Fin n => (prev i i.2).1.2)
          obtain ⟨c, hbc, hcμ, hcol⟩ := (restrict_dl F hF (fun i : Fin n => (prev i i.2).1) (hTopD n) hbμ).2 b hbμ
          obtain ⟨t, hct, htμ, htY, _, _, htF⟩ := hcol c hcμ
          exact ⟨⟨(t, c), hcμ⟩, htY, hen.trans_lt hbc, hct, htμ, fun i hi => ⟨(hb _ ⟨⟨i, hi⟩, rfl⟩ (prev i hi).2).trans_lt hbc, htF ⟨i, hi⟩⟩⟩
        let p : ℕ → Below := Nat.lt_wfRel.wf.fix fun n prev => (hpick n prev).choose
        have hp : ∀ n, spec n (fun i _ => p i) (p n) := fun n => by
          have h : p n = (hpick n (fun i _ => p i)).choose := WellFounded.fix_eq _ _ _
          rw [h]; exact (hpick n (fun i _ => p i)).choose_spec
        let f (n : ℕ) := (p n).1.2
        have hmono : StrictMono f := fun _ _ h => ((hp _).2.2.2.2 _ h).1
        have hCover : ∀ {t : A}, t < μ → ∃ n, t ≤ f n := fun {t} ht => by
          obtain ⟨n, hn⟩ := he ⟨t, ht⟩; exact ⟨n, (congrArg Subtype.val hn).symm.trans_le (hp n).2.1.le⟩
        let gap (n : ℕ) := {i : ι // tag i ≤ f n ∧ ∀ k < n, f k < tag i}
        let gapD (n : ℕ) (i : gap n) : Set (A × A) := {q ∈ Y i | ∀ k : Fin n, f k < q.1 ∧ f k < q.2 ∧ q ∉ F (p k).1}
        have hGap : ∀ n, ∃ X : Set (A × A), X ⊆ ⋃ i : gap n, gapD n i ∧ OnePerCol X ∧ FreeFor F X ∧ ∀ i : gap n, (X ∩ gapD n i).Nonempty := fun n =>
          ih (f n) ((hp n).2.2.1.trans (hp n).2.2.2.1) (gapD n) (fun i => tag i) (fun i => i.2.1)
            (fun i => ⟨(hY i).1, fun u hu => by
              obtain ⟨w, _, hwμ, hw⟩ := finiteBound hu (finite_range fun k : Fin n => f k)
              obtain ⟨c, huc, hcμ, hc⟩ := (restrict_dl F hF (fun k : Fin n => (p k).1) (hY i) hwμ).2 u hu
              exact ⟨c, huc, hcμ, fun a ha => by obtain ⟨t, hat, htμ, htY, h1, h2, h3⟩ := hc a ha; exact ⟨t, hat, htμ, htY, fun k => ⟨(hw _ ⟨k, rfl⟩ (i.2.2 k k.2)).trans_lt h1, (hw _ ⟨k, rfl⟩ (i.2.2 k k.2)).trans_lt h2, h3 k⟩⟩⟩⟩)
            (fun i q hq => hBelow i q hq.1)
        choose X hXsub hXone hXfree hXhit using hGap
        have hXlow : ∀ {n q}, q ∈ X n → q.1 < f n ∧ q.2 < f n := fun hq => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hXsub _ hq); obtain ⟨h1, h2⟩ := hBelow i _ hi.1; exact ⟨h1.trans_le i.2.1, h2.trans_le i.2.1⟩
        have hXhigh : ∀ {n k q}, q ∈ X n → k < n → f k < q.1 ∧ f k < q.2 ∧ q ∉ F (p k).1 := fun hq hkn => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hXsub _ hq); exact hi.2 ⟨_, hkn⟩
        let part : Option ℕ → Set (A × A) := fun o => o.elim (range fun n => (p n).1) X
        have hpart : ∀ o, OnePerCol (part o) ∧ FreeFor F (part o) := fun o => by
          cases o with
          | none => exact ⟨by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact congrArg (fun n => (p n).1) (hmono.injective hij),
              by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hij; exact ((hp i).2.2.2.2 j (hmono.lt_iff_lt.1 (hDir _ _ hij).2)).2 hij⟩
          | some n => exact ⟨hXone n, hXfree n⟩
        have hLG : ∀ {n k q}, q ∈ X n → q.2 ≠ f k ∧ q ∉ F (p k).1 ∧ (p k).1 ∉ F q := fun {n k q} hq => by
          rcases lt_or_ge k n with hkn | hnk
          · obtain ⟨_, hc, hav⟩ := hXhigh hq hkn; exact ⟨hc.ne', hav, fun h => hc.not_gt (hDir _ _ h).2⟩
          · obtain ⟨hh, hc⟩ := hXlow hq; have hnk' := hmono.monotone hnk
            exact ⟨(hc.trans_le hnk').ne, fun h => (hc.trans_le hnk').not_gt (hDir _ _ h).2, fun h => (hh.trans (hnk'.trans_lt (hp k).2.2.1)).not_gt (hDir _ _ h).1⟩
        have hcross : ∀ o o', o ≠ o' → ∀ q ∈ part o, ∀ r ∈ part o', q.2 ≠ r.2 ∧ q ∉ F r := fun o o' hne q hq r hr => by
          cases o with
          | none => cases o' with
            | none => exact (hne rfl).elim
            | some n => obtain ⟨k, rfl⟩ := hq; exact ⟨(hLG hr).1.symm, (hLG hr).2.2⟩
          | some n => cases o' with
            | none => obtain ⟨k, rfl⟩ := hr; exact ⟨(hLG hq).1, (hLG hq).2.1⟩
            | some m =>
              rcases lt_or_gt_of_ne (fun h => hne (congrArg some h)) with hnm | hmn
              · have hc := (hXlow hq).2.trans (hXhigh hr hnm).2.1; exact ⟨hc.ne, fun h => hc.not_gt (hDir _ _ h).2⟩
              · have hc := (hXlow hr).2.trans (hXhigh hq hmn).2.1; have hr' := (hXlow hr).1.trans (hXhigh hq hmn).1
                exact ⟨hc.ne', fun h => hr'.not_gt (hDir _ _ h).1⟩
        have hUone : OnePerCol (⋃ o, part o) := fun q hq r hr heq => by
          obtain ⟨o, ho⟩ := mem_iUnion.1 hq; obtain ⟨o', ho'⟩ := mem_iUnion.1 hr
          by_cases h : o = o'
          · subst h; exact (hpart o).1 ho ho' heq
          · exact ((hcross o o' h q ho r ho').1 heq).elim
        have hUfree : FreeFor F (⋃ o, part o) := fun q r hq hr => by
          obtain ⟨o, ho⟩ := mem_iUnion.1 hq; obtain ⟨o', ho'⟩ := mem_iUnion.1 hr
          by_cases h : o = o'
          · subst h; exact (hpart o).2 ho ho'
          · exact (hcross o o' h q ho r ho').2
        refine ⟨(⋃ o, part o) ∩ ⋃ i, Y i, inter_subset_right, hUone.mono inter_subset_left, fun _ _ hq hr => hUfree hq.1 hr.1, fun i => ?_⟩
        rcases lt_or_eq_of_le (htag i) with hi | hi
        · let n := Nat.find (hCover hi)
          obtain ⟨q, hq, hqY⟩ := hXhit n ⟨i, Nat.find_spec (hCover hi), fun k hk => lt_of_not_ge fun h => not_le_of_gt hk (Nat.find_min' (hCover hi) h)⟩
          exact ⟨q, ⟨mem_iUnion_of_mem (some n) hq, mem_iUnion_of_mem i hqY.1⟩, hqY.1⟩
        · obtain ⟨n, hn⟩ := henum (some ⟨i, hi⟩)
          have hpi : (p n).1 ∈ Y i := by simpa only [topD, hn, Option.elim_some] using (hp n).1
          exact ⟨(p n).1, ⟨mem_iUnion_of_mem none ⟨n, rfl⟩, mem_iUnion_of_mem i hpi⟩, hpi⟩
      · push Not at hAbove; obtain ⟨b, hb, hmax⟩ := hAbove
        exact ih b hb Y tag (fun i => (lt_or_eq_of_le (htag i)).elim (fun hlt => le_of_not_gt fun h => hlt.not_ge (hmax _ h))
          fun heq => (hY i).2 b (heq.symm ▸ hb) |>.elim fun c ⟨hbc, hc, _⟩ => ((heq ▸ hc : c < μ).not_ge (hmax c hbc)).elim) hY hBelow
    · exact ⟨∅, empty_subset _, injOn_empty _, by simp [FreeFor], fun i => by obtain ⟨a, ha⟩ := (hY i).1; exact (hNonempty ⟨a, ha.trans_le (htag i)⟩).elim⟩

lemma exists_graph {A : Type*} [LinearOrder A] [WellFoundedLT A] (hCount : ∀ μ : A, (Iio μ).Countable)
    {ι : Type v} (code : ι ↪ A) (Y : ι → Set (A × A)) (tag : ι → A)
    (hY : ∀ i, DoubleLimit (Y i) (tag i)) (hBelow : ∀ i, ∀ p ∈ Y i, p.1 < tag i ∧ p.2 < tag i) :
    ∃ G : SimpleGraph (A × A), (∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False) ∧
      ∀ i x, code i < x.1 → tag i ≤ x.1 → (∀ p ∈ Y i, x.2 < p.2) → ∃ p ∈ Y i, G.Adj x p := by
  classical
  let Active (x : A × A) := {i : ι // code i < x.1 ∧ tag i ≤ x.1 ∧ ∀ p ∈ Y i, x.2 < p.2}
  let Local (x : A × A) := {N : Set (A × A) // OnePerCol N ∧ ∀ y ∈ N, y.1 < x.1 ∧ x.2 < y.2}
  let wf : WellFounded (fun a b : A × A => a.1 < b.1) := InvImage.wf Prod.fst wellFounded_lt
  let prior (x : A × A) (prev : ∀ y : A × A, y.1 < x.1 → Local y) (y : A × A) : Set (A × A) := if h : y.1 < x.1 then (prev y h).1 else ∅
  have hpick : ∀ (x : A × A) (prev : ∀ y : A × A, y.1 < x.1 → Local y), ∃ N : Local x, FreeFor (prior x prev) N.1 ∧ ∀ i : Active x, (N.1 ∩ Y i).Nonempty := fun x prev => by
    let _ : Countable (Iio x.1) := hCount x.1
    let _ : Countable (Active x) := (show Function.Injective fun i : Active x => (⟨code i, i.2.1⟩ : Iio x.1) from fun _ _ heq => Subtype.ext (code.injective (congrArg Subtype.val heq))).countable
    obtain ⟨N, hNsub, hNOne, hNFree, hNHit⟩ := exists_transversal hCount (prior x prev)
      (fun y => by
        by_cases hy : y.1 < x.1
        · simpa only [prior, dif_pos hy] using (prev y hy).2.1
        · simpa only [OnePerCol, prior, dif_neg hy] using injOn_empty (Prod.snd : A × A → A))
      (fun p q hp => by
        by_cases hq : q.1 < x.1
        · exact (prev q hq).2.2 p (by simpa only [prior, dif_pos hq] using hp)
        · simp [prior, hq] at hp)
      x.1 (fun i : Active x => Y i) (fun i => tag i) (fun i => i.2.2.1) (fun i => hY i) (fun i => hBelow i)
    exact ⟨⟨N, hNOne, fun y hy => by obtain ⟨i, hi⟩ := mem_iUnion.1 (hNsub hy); exact ⟨(hBelow i y hi).1.trans_le i.2.2.1, i.2.2.2 y hi⟩⟩, hNFree, hNHit⟩
  let N : ∀ x : A × A, Local x := wf.fix fun x prev => (hpick x prev).choose
  have hspec (x : A × A) : FreeFor (prior x fun y _ => N y) (N x).1 ∧ ∀ i : Active x, ((N x).1 ∩ Y i).Nonempty := by
    have h : N x = (hpick x fun y _ => N y).choose := WellFounded.fix_eq wf _ x; simpa only [h] using (hpick x fun y _ => N y).choose_spec
  have hfree (x y z : A × A) (hy : y ∈ (N x).1) (hz : z ∈ (N x).1) : y ∉ (N z).1 := by
    simpa only [prior, dif_pos ((N x).2.2 z hz).1] using (hspec x).1 hy hz
  let G : SimpleGraph (A × A) := ⟨fun x y => y ∈ (N x).1 ∨ x ∈ (N y).1, ⟨fun _ _ => Or.symm⟩, ⟨fun x h => h.elim (fun hh => lt_irrefl _ ((N x).2.2 x hh).1) (fun hh => lt_irrefl _ ((N x).2.2 x hh).1)⟩⟩
  have hmax (x y z : A × A) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) (hy : y.1 ≤ x.1) (hz : z.1 ≤ x.1) : False :=
    hyz.elim (hfree x z y (hxz.resolve_right fun h => hz.not_gt ((N z).2.2 x h).1) (hxy.resolve_right fun h => hy.not_gt ((N y).2.2 x h).1))
      (hfree x y z (hxy.resolve_right fun h => hy.not_gt ((N y).2.2 x h).1) (hxz.resolve_right fun h => hz.not_gt ((N z).2.2 x h).1))
  refine ⟨G, fun x y z hxy hyz hzx => ?_, fun i x hi ht hcols => by obtain ⟨p, hpx, hpY⟩ := (hspec x).2 ⟨i, hi, ht, hcols⟩; exact ⟨p, hpY, Or.inl hpx⟩⟩
  by_cases hy : y.1 ≤ x.1
  · by_cases hz : z.1 ≤ x.1
    · exact hmax x y z hxy hzx.symm hyz hy hz
    · exact hmax z x y hzx hyz.symm hxy (le_of_not_ge hz) (hy.trans (le_of_not_ge hz))
  · by_cases hz : z.1 ≤ y.1
    · exact hmax y z x hyz hxy.symm hzx hz (le_of_not_ge hy)
    · exact hmax z x y hzx hyz.symm hxy ((le_of_not_ge hy).trans (le_of_not_ge hz)) (le_of_not_ge hz)

lemma exists_code {A : Type u} [LinearOrder A] (hA : mk A = aleph (1 : Ordinal.{u}))
    (hCH : (continuum : Cardinal.{v}) = aleph (1 : Ordinal.{v})) :
    Nonempty ({d : A × Set (A × A) // d.2.Countable ∧ DoubleLimit d.2 d.1 ∧ ∀ p ∈ d.2, p.1 < d.1 ∧ p.2 < d.1} ↪ A) := by
  have hCHu : (continuum : Cardinal.{u}) = aleph (1 : Ordinal.{u}) :=
    Cardinal.lift_injective.{v, u} (by simpa only [lift_continuum, lift_aleph, Ordinal.lift_one] using congrArg Cardinal.lift.{u, v} hCH)
  let D := {d : A × Set (A × A) // d.2.Countable ∧ DoubleLimit d.2 d.1 ∧ ∀ p ∈ d.2, p.1 < d.1 ∧ p.2 < d.1}
  have hEnum : ∀ d : D, ∃ s : ℕ → A × A, range s = d.1.2 := fun d => by
    obtain ⟨b, hb⟩ := d.2.2.1.1; obtain ⟨c, _, _, hc⟩ := d.2.2.1.2 b hb; obtain ⟨t, _, _, ht⟩ := hc b hb
    let _ : Countable d.1.2 := d.2.1; let _ : Nonempty d.1.2 := ⟨⟨(t, c), ht⟩⟩
    obtain ⟨s, hs⟩ := exists_surjective_nat d.1.2
    exact ⟨fun n => (s n).1, Subset.antisymm (by rintro _ ⟨n, rfl⟩; exact (s n).2) fun p hp => by obtain ⟨n, hn⟩ := hs ⟨p, hp⟩; exact ⟨n, congrArg Subtype.val hn⟩⟩
  choose seq hseq using hEnum
  let enc : D ↪ A × (ℕ → A × A) := ⟨fun d => (d.1.1, seq d), fun a b h =>
    Subtype.ext (Prod.ext (Prod.mk.inj h).1 ((hseq a).symm.trans ((congrArg range (Prod.mk.inj h).2).trans (hseq b))))⟩
  have hA' : mk A = continuum := hA.trans hCHu.symm
  have hPair : mk (A × A) = continuum := by simp only [mk_prod, Cardinal.lift_id, hA', mul_eq_self aleph0_le_continuum]
  have hSeq : mk (ℕ → A × A) = continuum := by simp [hPair, continuum_power_aleph0]
  have hFinal : mk (A × (ℕ → A × A)) = mk A := by simp only [mk_prod, Cardinal.lift_id, hA', hSeq, mul_eq_self aleph0_le_continuum]
  obtain ⟨dec⟩ := (Cardinal.le_def _ _).1 hFinal.le
  exact ⟨enc.trans dec⟩

end OMA.E1169

open OMA.E1169 Ordinal Cardinal Set

theorem OMA.solution : type_of% @Erdos1169.erdos_1169.variants.hajnal_under_ch := fun hCH k hk h => by
  classical
  have h3 : OrdinalRamsey WSquare WSquare (3 : Ordinal) := Erdos1169.ordinalRamsey_mono_blue h (by exact_mod_cast hk)
  have hprod : type lexSq = WSquare := by change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _; simp [WSquare, pow_two]
  let e : ((· < ·) : WSquare.ToType → WSquare.ToType → Prop) ≃r lexSq := Classical.choice (type_eq.1 ((type_toType _).trans hprod.symm))
  have hcard : mk W = aleph (1 : Ordinal) := by rw [W, mk_toType, card_omega]
  obtain ⟨code⟩ := exists_code hcard hCH
  obtain ⟨G, htri, hhit⟩ := exists_graph countable_below code (fun d => d.val.2) (fun d => d.val.1) (fun d => d.property.2.1) (fun d => d.property.2.2)
  rcases h3 ((G.comap Prod.swap).comap e)ᶜ ((G.comap Prod.swap).comap e) isCompl_compl.symm with ⟨s, hred, ht⟩ | ⟨s, hblue, ht⟩
  · let g : ((· < ·) : WSquare.ToType → WSquare.ToType → Prop) ≃r ((· < ·) : s → s → Prop) := Classical.choice (type_eq.1 ((type_toType _).trans ht.symm))
    let f : lexSq ↪r lexSq := e.symm.toRelEmbedding.trans (g.toRelEmbedding.trans ((⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩ : ((· < ·) : s → s → Prop) ↪r _).trans e.toRelEmbedding))
    have hfib : ∀ a : W, ∃ c, ¬ ({b | (f (a, b)).1 = c} : Set W).Countable := fun a => by
      let _ : NoMaxOrder W := isSuccPrelimit_type_lt_iff.1 (by rw [type_toType]; exact (isSuccLimit_omega _).isSuccPrelimit)
      obtain ⟨a', haa'⟩ := exists_gt a; let last := (f (a', a)).1
      have hbd : ∀ b, (f (a, b)).1 ≤ last := fun b => (Prod.lex_def.1 (f.map_rel_iff.2 (Prod.lex_def.2 (Or.inl haa')))).elim le_of_lt (·.1.le)
      by_contra! h'
      let _ : Countable (Iic last) := (countable_atMost last).to_subtype
      exact not_countable_W ((countable_iUnion fun c : Iic last => h' c.val).mono fun b _ => mem_iUnion.2 ⟨⟨(f (a, b)).1, hbd b⟩, rfl⟩)
    have hunb : ∀ a c b₀, ¬ ({b | (f (a, b)).1 = c} : Set W).Countable → ∃ b, (f (a, b)).1 = c ∧ b₀ < (f (a, b)).2 := fun a c b₀ hnc => by
      by_contra! hn
      have hinj : Function.Injective fun b : ({b | (f (a, b)).1 = c} : Set W) => (f (a, b.val)).2 := fun i j hij =>
        Subtype.ext (congrArg Prod.snd (f.injective (Prod.ext (i.2.trans j.2.symm) hij)))
      exact hnc (countable_univ_iff.1 (((countable_atMost b₀).preimage hinj).mono fun b _ => hn b.1 b.2)).to_set
    choose c hc using hfib
    have hcm : StrictMono c := fun a a' haa' => by
      obtain ⟨b', hc', _⟩ := hunb a' (c a') a (hc a')
      obtain ⟨b, hcb, hrow⟩ := hunb a (c a) (f (a', b')).2 (hc a)
      have hlex : lexSq (a, b) (a', b') := Prod.lex_def.2 (Or.inl haa')
      rcases Prod.lex_def.1 (f.map_rel_iff.2 hlex) with hh | ⟨_, hh⟩
      · exact hcb ▸ hc' ▸ hh
      · exact (hrow.not_gt hh).elim
    choose row hcol hrow using fun a b₀ => hunb a (c a) b₀ (hc a)
    have hbound_ex : ∀ z, ∃ v, ∀ a, c a ≤ z → (f (a, row a z)).2 ≤ v := fun z => by
      obtain ⟨v, hv⟩ := countable_bddAbove (((countable_atMost z).preimage hcm.injective).image fun a => (f (a, row a z)).2)
      exact ⟨v, fun a ha => hv (mem_image_of_mem _ ha)⟩
    choose bound hbound using hbound_ex
    have hnext_ex : ∀ b, ∃ a, b < c a := fun b => by by_contra! hb; exact not_countable_W (((countable_atMost b).preimage hcm.injective).mono fun a _ => hb a)
    choose next hnext using hnext_ex
    obtain ⟨a₀⟩ := nonempty_toType_iff.2 (omega_pos (1 : Ordinal)).ne'
    let idx : ℕ → W := Nat.rec (next (c a₀)) fun _ a => next (max (c a) (bound (c a)))
    let lvl (n : ℕ) := c (idx n)
    have hlevels : StrictMono lvl := strictMono_nat_of_lt_succ fun n => (le_max_left _ _).trans_lt (hnext _)
    obtain ⟨z, hz⟩ := countable_bddAbove (countable_range lvl)
    let B := upperBounds (range lvl); let μ := wellFounded_lt.min B ⟨z, hz⟩
    have hμ : μ ∈ B := wellFounded_lt.min_mem B ⟨z, hz⟩
    have hlvl (n : ℕ) : lvl n < μ := (hlevels (Nat.lt_succ_self n)).trans_le (hμ (mem_range_self (n + 1)))
    have hcof : ∀ a < μ, ∃ n, a < lvl n := fun a ha => by by_contra! hn; exact wellFounded_lt.not_lt_min B (fun _ ⟨n, e⟩ => e ▸ hn n) ha
    let pt (i n : ℕ) : W × W := ((f (idx i, row (idx i) (lvl n))).2, lvl i)
    let Y := range fun p : {q : ℕ × ℕ // q.1 ≤ q.2} => pt p.1.1 p.1.2
    have hpt : ∀ i n, i ≤ n → (pt i n).1 < μ := fun i n hin => (hbound (lvl n) (idx i) (hlevels.monotone hin)).trans_lt ((le_max_right _ _).trans_lt ((hnext _).trans (hlvl (n + 1))))
    let d : {d : W × Set (W × W) // d.2.Countable ∧ DoubleLimit d.2 d.1 ∧ ∀ p ∈ d.2, p.1 < d.1 ∧ p.2 < d.1} := ⟨(μ, Y), countable_range _, ⟨⟨lvl 0, hlvl 0⟩, fun z hz => by
      obtain ⟨i, hi⟩ := hcof z hz; exact ⟨lvl i, hi, hlvl i, fun y hy => by
        obtain ⟨j, hj⟩ := hcof y hy; let n := max i j
        exact ⟨(pt i n).1, hj.trans ((hlevels.monotone (le_max_right _ _)).trans_lt (hrow (idx i) (lvl n))), hpt i n (le_max_left _ _), ⟨⟨(i, n), le_max_left _ _⟩, rfl⟩⟩⟩⟩,
      by rintro _ ⟨⟨⟨i, n⟩, hin⟩, rfl⟩; exact ⟨hpt i n hin, hlvl i⟩⟩
    let v := max (code d) μ
    let x := (a₀, row a₀ v)
    have hxbelow : ∀ q ∈ Y, (f x).swap.2 < q.2 := by
      rintro _ ⟨⟨⟨i, _⟩, _⟩, rfl⟩; change (f x).1 < lvl i; rw [hcol a₀ v]; exact (hnext (c a₀)).trans_le (hlevels.monotone (Nat.zero_le i))
    obtain ⟨p, hp, hadj⟩ := hhit d (f x).swap ((le_max_left _ _).trans_lt (hrow a₀ v)) ((le_max_right _ _).trans (hrow a₀ v).le) hxbelow
    obtain ⟨⟨⟨i, n⟩, _⟩, rfl⟩ := hp
    let y := (idx i, row (idx i) (lvl n))
    have hpy : (f y).swap = pt i n := Prod.ext rfl (hcol (idx i) (lvl n))
    have hadj' : G.Adj (f x).swap (f y).swap := hpy ▸ hadj
    have hne : (g (e.symm x)).val ≠ (g (e.symm y)).val := fun heq => G.ne_of_adj hadj' (congrArg (Prod.swap ∘ e) heq)
    exact ((SimpleGraph.compl_adj _ _ _).1 (hred (g (e.symm x)).2 (g (e.symm y)).2 hne)).2 hadj'
  · have hfin : type ((· < ·) : ULift (Fin 3) → ULift (Fin 3) → Prop) = (3 : Ordinal) := by rw [type_fintype, Fintype.card_ulift, Fintype.card_fin]; rfl
    let g : ((· < ·) : ULift (Fin 3) → ULift (Fin 3) → Prop) ≃r ((· < ·) : s → s → Prop) := Classical.choice (type_eq.1 (hfin.trans ht.symm))
    have hadj : ∀ {i j : ULift (Fin 3)}, i ≠ j → G.Adj (e (g i).val).swap (e (g j).val).swap := fun hij =>
      hblue (g _).2 (g _).2 fun heq => hij (g.injective (Subtype.ext heq))
    exact htri _ _ _ (hadj (i := ⟨0⟩) (j := ⟨1⟩) fun h => by cases h) (hadj (i := ⟨1⟩) (j := ⟨2⟩) fun h => by cases h) (hadj (i := ⟨2⟩) (j := ⟨0⟩) fun h => by cases h)
