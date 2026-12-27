import OMAStatements.S_mo_368240
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Hom.BoundedLattice

/-
For each δ, let τδ be the automorphism of the completion flipping the bit at δ.
On names put F(A)(δ) = τδ(A(δ)). This involution exchanges the two colors.

To see why F preserves the Boolean value of nonstationarity, suppose v forces
that C is a club missing A. Thin C to a club D whose membership value at δ
is built entirely from conditions supported below δ and forcing v. Then
D(δ) ≤ v ⊓ C(δ) and τδ fixes D(δ), so D also misses F(A) under the same v.
-/

open OMA.S_mo_368240

namespace CohenFlip

noncomputable section

variable {B : Type} [CompleteBooleanAlgebra B] {e : Condition → B}

/- Test inequalities on a dense set, allowing a further strengthening. -/
private theorem dense_le (he : presentsCompletion e) {x y : B}
    (h : ∀ p, e p ≤ x → ∃ q, e q ≤ e p ∧ e q ≤ y) : x ≤ y := by
  by_contra hn
  have hne : x ⊓ yᶜ ≠ ⊥ := by rwa [← sdiff_eq, Ne, sdiff_eq_bot_iff]
  obtain ⟨p, hp⟩ := he.2.2 _ hne
  obtain ⟨q, hq, hqy⟩ := h p (hp.trans inf_le_left)
  apply he.1 q
  apply le_bot_iff.mp
  exact (le_inf hqy (hq.trans (hp.trans inf_le_right))).trans inf_compl_eq_bot.le

private theorem refine_sup (he : presentsCompletion e) {ι : Type} (f : ι → B)
    {p : Condition} (hp : e p ≤ ⨆ i, f i) :
    ∃ (i : ι) (q : Condition), e q ≤ e p ∧ e q ≤ f i := by
  have hn : ∃ i, e p ⊓ f i ≠ ⊥ := by
    by_contra h
    apply he.1 p
    rw [← inf_eq_left.mpr hp, inf_iSup_eq]
    exact le_bot_iff.mp (iSup_le fun i => (of_not_not fun hne => h ⟨i, hne⟩).le)
  obtain ⟨i, hi⟩ := hn
  obtain ⟨q, hq⟩ := he.2.2 _ hi
  exact ⟨i, q, hq.trans inf_le_left, hq.trans inf_le_right⟩

/- Flip just the bit at δ. The domain of the condition is unchanged. -/
private def toggle (δ : Index) (p : Condition) : Condition where
  bits i := if i = δ then (p.bits i).map Bool.not else p.bits i
  countable := p.countable.mono (by
    intro i hi h
    exact hi (by simp [h]))

private theorem toggle_twice (δ : Index) (p : Condition) :
    toggle δ (toggle δ p) = p := by
  suffices h : (toggle δ (toggle δ p)).bits = p.bits by
    exact Condition.mk.injEq .. |>.mpr h
  funext i
  by_cases h : i = δ
  · subst i
    cases hb : p.bits δ <;> simp [toggle, hb]
  · simp [toggle, h]

private theorem toggle_le (he : presentsCompletion e) (δ : Index) {p q : Condition}
    (hp : e p ≤ e q) : e (toggle δ p) ≤ e (toggle δ q) := by
  apply (he.2.1 _ _).2
  have h := (he.2.1 _ _).1 hp
  intro i b hb
  by_cases hi : i = δ
  · subst i
    cases hq : q.bits δ with
    | none => simp [toggle, hq] at hb
    | some c => simpa only [toggle, h δ c hq, hq] using hb
  · simp only [toggle, if_neg hi] at hb ⊢
    exact h i b hb

private def turn (e : Condition → B) (δ : Index) (b : B) : B :=
  ⨆ p : {p : Condition // e p ≤ b}, e (toggle δ p.val)

private theorem le_turn (he : presentsCompletion e) (δ : Index) (p : Condition) (b : B) :
    e p ≤ turn e δ b ↔ e (toggle δ p) ≤ b := by
  constructor
  · intro hp
    apply dense_le he
    intro q hq
    have ht := toggle_le he δ hq
    rw [toggle_twice] at ht
    obtain ⟨r, s, hs, hr⟩ := refine_sup he
      (fun r : {r : Condition // e r ≤ b} => e (toggle δ r.val)) (ht.trans hp)
    have h₁ := toggle_le he δ hs
    have h₂ := toggle_le he δ hr
    rw [toggle_twice] at h₁ h₂
    exact ⟨_, h₁, h₂.trans r.property⟩
  · intro h
    exact le_iSup_of_le (⟨toggle δ p, h⟩ : {p : Condition // e p ≤ b})
      (by simp only [toggle_twice, le_refl])

private theorem turn_twice (he : presentsCompletion e) (δ : Index) (b : B) :
    turn e δ (turn e δ b) = b := by
  apply le_antisymm
  · apply dense_le he
    intro p hp
    rw [le_turn he, le_turn he, toggle_twice] at hp
    exact ⟨p, le_rfl, hp⟩
  · apply dense_le he
    intro p hp
    exact ⟨p, le_rfl, by rwa [le_turn he, le_turn he, toggle_twice]⟩

private theorem turn_mono (he : presentsCompletion e) (δ : Index) :
    Monotone (turn e δ) := by
  intro a b hab
  apply dense_le he
  intro p hp
  exact ⟨p, le_rfl, (le_turn he _ _ _).2 (((le_turn he _ _ _).1 hp).trans hab)⟩

private def flipIso (he : presentsCompletion e) (δ : Index) : B ≃o B where
  toFun := turn e δ
  invFun := turn e δ
  left_inv := turn_twice he δ
  right_inv := turn_twice he δ
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have ht := (turn_mono he δ) (a := turn e δ a) (b := turn e δ b) h
      rwa [turn_twice he, turn_twice he] at ht
    · exact fun h => turn_mono he δ h

private theorem flip_condition (he : presentsCompletion e) (δ : Index) (p : Condition) :
    flipIso he δ (e p) = e (toggle δ p) := by
  change turn e δ (e p) = _
  apply le_antisymm
  · exact iSup_le fun q => toggle_le he δ q.property
  · rw [le_turn he, toggle_twice]

/- A countable family of indices has a least upper bound in ω₁. -/
private theorem countable_bound {ι : Type} [Countable ι] (f : ι → Index) :
    ∃ δ : Index, (∀ i, f i ≤ δ) ∧ ∀ a, a < δ → ∃ i, a < f i := by
  let u : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ≃o Index := Ordinal.ToType.mk
  let g := fun i => (u.symm (f i)).val
  let d : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) :=
    ⟨⨆ i, g i, Ordinal.iSup_lt_omega_one (fun i => (u.symm (f i)).property)⟩
  refine ⟨u d, fun i => ?_, fun a ha => ?_⟩
  · apply u.symm.le_iff_le.mp
    rw [u.symm_apply_apply]
    exact Ordinal.le_iSup g i
  · have h := u.symm.strictMono ha
    rw [u.symm_apply_apply] at h
    obtain ⟨i, hi⟩ := (Ordinal.lt_iSup_iff (f := g) (a := (u.symm a).val)).mp h
    exact ⟨i, u.symm.lt_iff_lt.mp hi⟩

private def Below (p : Condition) (δ : Index) : Prop :=
  ∀ i, p.bits i ≠ none → i < δ

private theorem index_no_max : NoMaxOrder Index := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_omega 1).isSuccPrelimit

private theorem bound_bits (p : Condition) (a : Index) :
    ∃ d : Index, a < d ∧ Below p d := by
  let s := {i | p.bits i ≠ none}
  let : Countable s := p.countable.to_subtype
  obtain ⟨b, hb, _⟩ := countable_bound (fun i : s => i.val)
  let : NoMaxOrder Index := index_no_max
  obtain ⟨d, hd⟩ := exists_gt (max a b)
  exact ⟨d, lt_of_le_of_lt (le_max_left _ _) hd, fun i hi =>
    lt_of_le_of_lt ((hb ⟨i, hi⟩).trans (le_max_right _ _)) hd⟩

/- The union of a descending sequence is a countable common extension. -/
private theorem fusion (he : presentsCompletion e) (p : ℕ → Condition)
    (hp : Antitone (fun n => e (p n))) : ∃ q, ∀ n, e q ≤ e (p n) := by
  classical
  let bits := fun i : Index =>
    if h : ∃ b, ∃ n, (p n).bits i = some b then some h.choose else none
  have hc : {i | bits i ≠ none}.Countable := by
    apply (Set.countable_iUnion (fun n => (p n).countable)).mono
    intro i hi
    by_cases h : ∃ b, ∃ n, (p n).bits i = some b
    · obtain ⟨b, n, hn⟩ := h
      exact Set.mem_iUnion.mpr ⟨n, by change (p n).bits i ≠ none; simp [hn]⟩
    · exact (hi (by simp only [bits, dif_neg h])).elim
  refine ⟨⟨bits, hc⟩, fun n => (he.2.1 _ _).mpr ?_⟩
  intro i b hb
  have h : ∃ c, ∃ m, (p m).bits i = some c := ⟨b, n, hb⟩
  change bits i = _
  rw [show bits i = some h.choose by simp only [bits, dif_pos h]]
  obtain ⟨m, hm⟩ := h.choose_spec
  have hl := (he.2.1 _ _).mp (hp (le_max_left m n)) i _ hm
  have hr := (he.2.1 _ _).mp (hp (le_max_right m n)) i _ hb
  exact hl.symm.trans hr

/- At δ, require cofinally many points of C below δ to be witnessed
   by conditions supported below δ which also force v. -/
private def witnessValue (e : Condition → B) (v : B) (C : SubsetName B)
    (a δ : Index) : B :=
  ⨆ p : {p : Condition // Below p δ ∧ e p ≤ v ∧
    ∃ b, a < b ∧ b < δ ∧ e p ≤ C b}, e p.val

private def innerClub (e : Condition → B) (v : B) (C : SubsetName B) : SubsetName B :=
  fun δ => ⨆ _ : ∃ i, i < δ, ⨅ a : {a : Index // a < δ}, witnessValue e v C a.val δ

private theorem inner_le_witness {v : B} {C : SubsetName B} {a δ : Index} (ha : a < δ) :
    innerClub e v C δ ≤ witnessValue e v C a δ :=
  iSup_le fun _ => iInf_le _ (⟨a, ha⟩ : {i : Index // i < δ})

private theorem inner_closed (e : Condition → B) (v : B) (C : SubsetName B)
    (δ : Index) (hd : ∃ i, i < δ) :
    cofinalBelow (innerClub e v C) δ ≤ innerClub e v C δ := by
  apply le_iSup_of_le hd
  apply le_iInf
  intro a
  apply le_trans (iInf_le _ a)
  apply iSup_le
  intro b
  apply le_trans (inner_le_witness b.property.1)
  apply iSup_le
  intro p
  obtain ⟨hbelow, hv, c, hac, hcb, hc⟩ := p.property
  exact le_iSup_of_le ⟨p.val, fun i hi => (hbelow i hi).trans b.property.2,
    hv, c, hac, hcb.trans b.property.2, hc⟩ le_rfl

private theorem inner_subset {v : B} {C : SubsetName B} (hv : v ≤ clubValue C)
    (δ : Index) : innerClub e v C δ ≤ v ⊓ C δ := by
  apply iSup_le
  intro hd
  let t := ⨅ a : {a : Index // a < δ}, witnessValue e v C a.val δ
  have ht : t ≤ v := by
    obtain ⟨i, hi⟩ := hd
    exact (iInf_le _ (⟨i, hi⟩ : {i : Index // i < δ})).trans
      (iSup_le fun p => p.property.2.1)
  have hco : t ≤ cofinalBelow C δ := by
    apply le_iInf
    intro a
    apply le_trans (iInf_le _ a)
    apply iSup_le
    intro p
    obtain ⟨b, hl, hr, hb⟩ := p.property.2.2
    exact le_iSup_of_le ⟨b, hl, hr⟩ hb
  have hcl : v ≤ (cofinalBelow C δ)ᶜ ⊔ C δ :=
    hv.trans (inf_le_right.trans (iInf_le _ (⟨δ, hd⟩ : {d : Index // ∃ i, i < d})))
  rw [sup_comm, ← himp_eq, le_himp_iff] at hcl
  exact le_inf ht ((le_inf ht hco).trans hcl)

private theorem flip_inner (he : presentsCompletion e) (v : B) (C : SubsetName B)
    (δ : Index) : flipIso he δ (innerClub e v C δ) = innerClub e v C δ := by
  unfold innerClub
  rw [OrderIso.map_iSup]
  apply iSup_congr
  intro _
  rw [OrderIso.map_iInf]
  apply iInf_congr
  intro a
  unfold witnessValue
  rw [OrderIso.map_iSup]
  apply iSup_congr
  intro p
  rw [flip_condition]
  have h : p.val.bits δ = none := by
    by_contra hn
    exact (lt_irrefl δ) (p.property.1 δ hn)
  have heq : toggle δ p.val = p.val := by
    apply (Condition.mk.injEq ..).mpr
    funext i
    by_cases hi : i = δ
    · subst i
      simp [h]
    · simp [hi]
  rw [heq]

/- Alternate deciding a point of C and going above the entire support
   of the deciding condition. At the limit every decision is local. -/
private theorem inner_unbounded (he : presentsCompletion e) {v : B} {C : SubsetName B}
    (hv : v ≤ clubValue C) (a : Index) :
    v ≤ ⨆ d : {d : Index // a < d}, innerClub e v C d.val := by
  apply dense_le he
  intro p hp
  let X := {q : Condition // e q ≤ v} × Index
  have step : ∀ x : X, ∃ y : X, e y.1.val ≤ e x.1.val ∧ Below y.1.val y.2 ∧
      ∃ b, x.2 < b ∧ b < y.2 ∧ e y.1.val ≤ C b := by
    intro x
    have hu : e x.1.val ≤ ⨆ b : {b : Index // x.2 < b}, C b.val :=
      x.1.property.trans (hv.trans (inf_le_left.trans (iInf_le _ x.2)))
    obtain ⟨b, q, hq, hb⟩ := refine_sup he (fun b : {b : Index // x.2 < b} => C b.val) hu
    obtain ⟨d, hd, hbelow⟩ := bound_bits q b.val
    exact ⟨(⟨q, hq.trans x.1.property⟩, d), hq, hbelow, b.val, b.property, hd, hb⟩
  choose next hnext using step
  let s : ℕ → X := Nat.rec (motive := fun _ => X) (⟨p, hp⟩, a) (fun _ x => next x)
  have hs : ∀ n : ℕ, e (s (n+1)).1.val ≤ e (s n).1.val ∧ Below (s (n+1)).1.val (s (n+1)).2 ∧
      ∃ b, (s n).2 < b ∧ b < (s (n+1)).2 ∧ e (s (n+1)).1.val ≤ C b :=
    fun n => hnext (s n)
  obtain ⟨q, hq⟩ := fusion he (fun n => (s n).1.val)
    (antitone_nat_of_succ_le fun n => (hs n).1)
  obtain ⟨δ, hδ, hco⟩ := countable_bound (fun n => (s n).2)
  have ha : a < δ := by
    obtain ⟨b, hl, hr, _⟩ := (hs 0).2.2
    exact (hl.trans hr).trans_le (hδ 1)
  refine ⟨q, hq 0, le_iSup_of_le (⟨δ, ha⟩ : {d : Index // a < d}) ?_⟩
  apply le_iSup_of_le (show ∃ i, i < δ from ⟨a, ha⟩)
  apply le_iInf
  intro i
  obtain ⟨n, hn⟩ := hco i.val i.property
  obtain ⟨_, hbelow, b, hl, hr, hb⟩ := hs n
  exact le_iSup_of_le ⟨(s (n+1)).1.val, fun j hj => (hbelow j hj).trans_le (hδ (n+1)),
    (s (n+1)).1.property, b, hn.trans hl, hr.trans_le (hδ (n+1)), hb⟩ (hq (n+1))

private theorem inner_club (he : presentsCompletion e) {v : B} {C : SubsetName B}
    (hv : v ≤ clubValue C) : v ≤ clubValue (innerClub e v C) := by
  refine le_inf (le_iInf (inner_unbounded he hv)) (le_iInf fun δ => ?_)
  rw [sup_comm, ← himp_eq, le_himp_iff]
  exact inf_le_right.trans (inner_closed e v C δ.val δ.property)

private def transform (he : presentsCompletion e) (A : SubsetName B) : SubsetName B :=
  fun δ => flipIso he δ (A δ)

private theorem transform_twice (he : presentsCompletion e) (A : SubsetName B) :
    transform he (transform he A) = A :=
  funext fun δ => turn_twice he δ (A δ)

/- The local club is fixed at each coordinate. Thus the *same* v
   witnesses nonstationarity after applying the diagonal transformation. -/
private theorem ns_le (he : presentsCompletion e) (A : SubsetName B) :
    nonstationaryValue A ≤ nonstationaryValue (transform he A) := by
  apply iSup_le
  intro C
  let v := clubValue C ⊓ (⨅ i : Index, (A i ⊓ C i)ᶜ)
  have hv : v ≤ clubValue C := inf_le_left
  apply le_iSup_of_le (innerClub e v C)
  refine le_inf (inner_club he hv) (le_iInf fun δ => ?_)
  have hsub : innerClub e v C δ ≤ v ⊓ C δ := inner_subset hv δ
  have hneg : v ≤ (A δ ⊓ C δ)ᶜ := inf_le_right.trans (iInf_le _ δ)
  have hz : A δ ⊓ innerClub e v C δ = ⊥ := by
    apply le_bot_iff.mp
    have h₁ : A δ ⊓ innerClub e v C δ ≤ A δ ⊓ C δ :=
      inf_le_inf_left _ (hsub.trans inf_le_right)
    have h₂ : A δ ⊓ innerClub e v C δ ≤ (A δ ⊓ C δ)ᶜ :=
      inf_le_right.trans (hsub.trans (inf_le_left.trans hneg))
    exact (le_inf h₁ h₂).trans inf_compl_eq_bot.le
  have hz' := congrArg (flipIso he δ) hz
  rw [OrderIso.map_inf, flip_inner, map_bot] at hz'
  change v ≤ (flipIso he δ (A δ) ⊓ innerClub e v C δ)ᶜ
  rw [hz', compl_bot]
  exact le_top

private theorem ns_eq (he : presentsCompletion e) (A : SubsetName B) :
    nonstationaryValue A = nonstationaryValue (transform he A) := by
  apply le_antisymm (ns_le he A)
  simpa only [transform_twice] using ns_le he (transform he A)

private theorem flip_color (he : presentsCompletion e) (δ : Index) :
    flipIso he δ (color e false δ) = color e true δ := by
  unfold color
  rw [OrderIso.map_iSup]
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [flip_condition]
    exact le_iSup_of_le ⟨toggle δ p.val, by simp [toggle, p.property]⟩ le_rfl
  · apply iSup_le
    intro p
    apply le_iSup_of_le ⟨toggle δ p.val, by simp [toggle, p.property]⟩
    rw [flip_condition, toggle_twice]

private theorem quotient_preserved (he : presentsCompletion e) (A D : SubsetName B) :
    quotientLE (color e false) A D =
      quotientLE (color e true) (transform he A) (transform he D) := by
  unfold quotientLE
  rw [ns_eq he]
  apply congrArg nonstationaryValue
  funext δ
  unfold transform
  rw [OrderIso.map_inf, OrderIso.map_inf, flip_color, map_compl']

private theorem quotient_refl (X D : SubsetName B) : quotientLE X D D = ⊤ := by
  let : NoMaxOrder Index := index_no_max
  apply top_le_iff.mp
  apply le_iSup_of_le (fun _ : Index => (⊤ : B))
  refine le_inf (le_inf (le_iInf fun a => ?_) (le_iInf fun δ => ?_)) (le_iInf fun i => ?_)
  · obtain ⟨b, hb⟩ := exists_gt a
    exact le_iSup_of_le ⟨b, hb⟩ le_rfl
  · exact le_sup_right
  · simp only [inf_assoc, inf_compl_eq_bot, inf_bot_eq, bot_inf_eq, compl_bot, le_refl]

end
end CohenFlip

open CohenFlip

theorem OMA.solution : type_of% @OMA.S_mo_368240.main := by
  intro B inst e he
  refine ⟨transform he, quotient_preserved he, fun D => ⟨transform he D, ?_⟩⟩
  rw [transform_twice]
  exact ⟨quotient_refl _ _, quotient_refl _ _⟩
