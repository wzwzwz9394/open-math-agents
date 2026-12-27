import OMAStatements.S_arxiv_2309_16252
universe u

-- Reduction arxiv-2309.16252.R4 of On the finite images of finitely generated perfect groups
-- Credit: @para1lel
-- Relative abelianization supplies a single cover for arbitrary abelian-kernel extensions.
namespace NikolovLamp
theorem tuple_of_generators {H : Type*} [Group H] {s : Finset H} {d : ℕ}
    (hd : s.card ≤ d) (hs : Subgroup.closure (s:Set H) = ⊤) :
    ∃ a : Fin d → H, Subgroup.closure (Set.range a) = ⊤ := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)
  let a (i : Fin d) : H := if h : i.val < s.card then (e.symm ⟨i.val,h⟩).val else 1
  refine ⟨a,top_unique (hs ▸ Subgroup.closure_mono ?_)⟩
  intro x hx
  let j := e ⟨x,hx⟩
  refine ⟨⟨j.val,j.isLt.trans_le hd⟩,?_⟩
  change (if h : j.val < s.card then (e.symm ⟨j.val,h⟩).val else 1) = x
  rw [dif_pos j.isLt]; exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
theorem restrict_surjective {W H : Type*} [Group W] [Group H] (f : W →* H)
    (hf : Function.Surjective f) (hp : commutator H = ⊤) :
    Function.Surjective (f.comp (commutator W).subtype) := by
  apply MonoidHom.range_eq_top.mp
  rw [MonoidHom.range_comp,Subgroup.range_subtype,map_commutator_eq,MonoidHom.range_eq_top.mpr hf]
  exact hp
end NikolovLamp

namespace NikolovLift

/-- A group with a perfect quotient and abelian kernel has perfect derived subgroup. -/
theorem commutator_commutator_eq_top_of_surjective {E Γ : Type*} [Group E] [Group Γ]
    (f : E →* Γ) (hf : Function.Surjective f) (hK : IsMulCommutative f.ker)
    (hΓ : commutator Γ = ⊤) : commutator (commutator E) = ⊤ := by
  apply Group.isPerfect_def.mp
  rw [Subgroup.isPerfect_iff]
  let D := commutator E
  change ⁅D, D⁆ = D
  have hD : D.map f = ⊤ := by
    change (commutator E).map f = ⊤
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hf, ← commutator_def, hΓ]
  have hD₂ : ⁅D, D⁆.map f = ⊤ := by
    rw [Subgroup.map_commutator, hD, ← commutator_def, hΓ]
  -- The second derived subgroup still surjects, so the kernel generates its quotient.
  have hsup : ⁅D, D⁆ ⊔ f.ker = ⊤ := by
    apply top_unique
    intro x _
    have hx : f x ∈ ⁅D, D⁆.map f := hD₂.symm ▸ Subgroup.mem_top (f x)
    obtain ⟨y, hy, hyx⟩ := hx
    have hker : y⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
    simpa using Subgroup.mul_mem_sup hy hker
  exact le_antisymm (Subgroup.commutator_le_self D)
    (Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup hK)

end NikolovLift

namespace NikolovSplit

open scoped commutatorElement

/-- A finitely generated group with an abelian normal subgroup and perfect quotient has
finitely generated derived subgroup. -/
theorem commutator_fg_of_surjective {E Γ : Type*} [Group E] [Group Γ]
    (p : E →* Γ) (hp : Function.Surjective p) (hfg : Group.FG E)
    (hperfect : commutator Γ = ⊤) (hker : IsMulCommutative p.ker) :
    Group.FG (commutator E) := by
  classical
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp hfg
  have hmap : (commutator E).map p = ⊤ := by
    rw [map_commutator_eq E p, MonoidHom.range_eq_top.mpr hp, ← commutator_def, hperfect]
  have hlift (x : S) : ∃ d : E, d ∈ commutator E ∧ p d = p x := by
    have h : p x ∈ (commutator E).map p := by rw [hmap]; trivial
    exact h
  choose d hd hpdx using hlift
  let c (x : S) := x.val * (d x)⁻¹
  have hc (x : S) : c x ∈ p.ker := by
    simp [c, MonoidHom.mem_ker, hpdx]
  have hcd (x : S) : c x * d x = x := by simp [c]
  let w (z : S × S) := ⁅c z.1, d z.2⁆
  have hw (z : S × S) : w z ∈ p.ker := by
    simp [w, MonoidHom.mem_ker.mp (hc z.1), MonoidHom.mem_ker]
  let T := Set.range d ∪ Set.range w
  let L := Subgroup.closure T
  have hdL (x : S) : d x ∈ L := Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hwL (z : S × S) : w z ∈ L := Subgroup.subset_closure (Or.inr ⟨z, rfl⟩)
  have hcomm {a b : E} (ha : a ∈ p.ker) (hb : b ∈ p.ker) : Commute a b :=
    isMulCommutative_iff_of_setLike.mp hker a ha b hb
  have hconj (a : E) (ha : a ∈ p.ker) (had : ∀ y, a * d y * a⁻¹ ∈ L) :
      ∀ z ∈ L, a * z * a⁻¹ ∈ L := by
    apply Subgroup.closure_le (K := L.comap (MulAut.conj a).toMonoidHom) |>.mpr
    rintro _ (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact had y
    · change a * w z * a⁻¹ ∈ L
      rw [(hcomm ha (hw z)).eq, mul_inv_cancel_right]
      exact hwL z
  have hnorm (x : S) : c x ∈ Subgroup.normalizer L := by
    have he (y : S) : w (x, y) * d y = c x * d y * (c x)⁻¹ := by
      simp [w, commutatorElement_def, mul_assoc]
    have hpos (y : S) : c x * d y * (c x)⁻¹ ∈ L := by
      rw [← he y]
      exact L.mul_mem (hwL (x, y)) (hdL y)
    have hneg (y : S) : (c x)⁻¹ * d y * ((c x)⁻¹)⁻¹ ∈ L := by
      have h : Commute (c x)⁻¹ (w (x, y))⁻¹ := (hcomm (hc x) (hw (x, y))).inv_inv
      have he' : (c x)⁻¹ * d y * ((c x)⁻¹)⁻¹ = (w (x, y))⁻¹ * d y := by
        calc
          _ = (c x)⁻¹ * ((w (x, y))⁻¹ * (w (x, y) * d y)) * ((c x)⁻¹)⁻¹ := by group
          _ = (w (x, y))⁻¹ * ((c x)⁻¹ * (w (x, y) * d y) * ((c x)⁻¹)⁻¹) := by
            simp only [← mul_assoc, h.eq]
          _ = _ := by rw [he y]; group
      rw [he']
      exact L.mul_mem (L.inv_mem (hwL (x, y))) (hdL y)
    apply Subgroup.mem_normalizer_iff.mpr
    intro z
    constructor
    · exact hconj (c x) (hc x) hpos z
    · intro hz
      simpa [mul_assoc] using hconj (c x)⁻¹ (p.ker.inv_mem (hc x)) hneg _ hz
  have : L.Normal := Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp (by
    rw [← hS, Subgroup.closure_le]
    intro x hx
    let y : S := ⟨x, hx⟩
    have hm : c y * d y ∈ Subgroup.normalizer (L : Set E) :=
      (Subgroup.normalizer (L : Set E)).mul_mem (hnorm y) (L.le_normalizer (hdL y))
    rwa [hcd y] at hm))
  let q := QuotientGroup.mk' L
  have hquot (a : E) : q a ∈ p.ker.map q := by
    have htop : (⊤ : Subgroup E) ≤ (p.ker.map q).comap q := by
      rw [← hS, Subgroup.closure_le]
      intro x hx
      let y : S := ⟨x, hx⟩
      have e : q (d y) = 1 := (QuotientGroup.eq_one_iff _).mpr (hdL y)
      have ex : q (c y) = q (y : E) := by
        simp only [c, map_mul, map_inv, e, inv_one, mul_one]
      exact ⟨c y, hc y, ex⟩
    exact htop (Subgroup.mem_top a)
  have hle : commutator E ≤ L := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    obtain ⟨ak, hak, ea⟩ := hquot a
    obtain ⟨bk, hbk, eb⟩ := hquot b
    rw [← ea, ← eb]
    exact (hcomm hak hbk).map q
  have heq : L = commutator E := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) hle
    rintro _ (⟨y, rfl⟩ | ⟨z, rfl⟩)
    · exact hd y
    · rw [commutator_eq_closure]
      exact Subgroup.subset_closure (commutator_mem_commutatorSet (c z.1) (d z.2))
  have : Finite S := hSfin.to_subtype
  have : Finite T := ((Set.finite_range d).union (Set.finite_range w)).to_subtype
  rw [← heq]
  exact Group.closure_finite_fg T

end NikolovSplit

namespace NikolovLift
variable {F Γ H Q : Type*} [Group F] [Group Γ] [Group H] [Group Q] {π : F →* Γ}
theorem commutator_ker_le (f : F →* H) (h : H →* Q) (τ : Γ →* Q)
    (hK : IsMulCommutative h.ker) (hcomm : h.comp f = τ.comp π) : ⁅π.ker, π.ker⁆ ≤ f.ker := by
  have hmap : π.ker.map f ≤ h.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hxcomm : h (f x) = τ (π x) := DFunLike.congr_fun hcomm x
    rw [MonoidHom.mem_ker, hxcomm, MonoidHom.mem_ker.mp hx, map_one]
  have hle : ⁅π.ker, π.ker⁆.map f ≤ (⊥ : Subgroup H) := by
    rw [Subgroup.map_commutator, ← Subgroup.commutator_self_eq_bot_iff.mpr hK]
    exact Subgroup.commutator_mono hmap hmap
  intro x hx
  exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp (hle ⟨x, hx, rfl⟩))
end NikolovLift

namespace NikolovUniversal
theorem base_surjective {I G : Type*} [Group G] {x : I → G}
    (hx : Subgroup.closure (Set.range x) = ⊤) (d : ℕ) : Function.Surjective (FreeGroup.lift (Sum.elim x fun _ : Fin d ↦ 1)) := by
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply top_unique
  refine hx ▸ Subgroup.closure_mono ?_
  rintro _ ⟨i,rfl⟩; exact ⟨Sum.inl i,rfl⟩

/-- Lift all d target generators simultaneously, using d spare free generators which
are trivial in the fixed base presentation. No finiteness or splitting is required. -/
theorem lifts {I G Q H : Type*} [Group G] [Group Q] [Group H] {d : ℕ} {x : I → G}
    (hx : Subgroup.closure (Set.range x) = ⊤) (τ : G →* Q) (hτ : Function.Surjective τ)
    (h : H →* Q) (hh : Function.Surjective h) (s : Fin d → H)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ f : FreeGroup (I ⊕ Fin d) →* H, Function.Surjective f ∧ h.comp f = τ.comp (FreeGroup.lift (Sum.elim x fun _ : Fin d ↦ 1)) := by
  classical
  choose t ht using fun i ↦ hh (τ (x i))
  let v := FreeGroup.lift t
  have hv : h.comp v = τ.comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom; intro i; simpa [v] using ht i
  have huv := hτ.comp (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hx)
  choose w hw using fun i ↦ huv (h (s i))
  have hwv (i) : h (v (w i)) = h (s i) := (DFunLike.congr_fun hv (w i)).trans (hw i)
  let a : I ⊕ Fin d → H := Sum.elim t (fun i ↦ s i * (v (w i))⁻¹)
  let f := FreeGroup.lift a
  refine ⟨f,?_,?_⟩
  · have inc : f.comp (FreeGroup.map (Sum.inl : I → I ⊕ Fin d)) = v := by
      apply FreeGroup.ext_hom; intro i; simp [f,a,v]
    apply MonoidHom.range_eq_top.mp; apply top_unique
    refine hs ▸ (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i,rfl⟩
    have h1 : s i * (v (w i))⁻¹ ∈ f.range := ⟨FreeGroup.of (Sum.inr i),by simp [f,a]⟩
    have h2 : v (w i) ∈ f.range := ⟨FreeGroup.map Sum.inl (w i),DFunLike.congr_fun inc _⟩
    simpa using f.range.mul_mem h1 h2
  · apply FreeGroup.ext_hom; intro z; cases z with
    | inl i => simpa [f,a] using ht i
    | inr i => simp [f,a,hwv]
end NikolovUniversal

namespace NikolovUniversal
open NikolovLift

/-- For this fixed free presentation the derived subgroup covers every boundedly
 generated perfect abelian extension above every quotient of its base. -/
theorem fixed_cover {I G H Q : Type*} [Group G] [Group H] [Group Q] {d : ℕ} {x : I → G}
    (hx : Subgroup.closure (Set.range x) = ⊤) (τ : G →* Q) (hτ : Function.Surjective τ)
    (h : H →* Q) (hh : Function.Surjective h) (hK : IsMulCommutative h.ker)
    (hp : commutator H = ⊤) (s : Fin d → H) (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ f : commutator ((FreeGroup (I ⊕ Fin d) ⧸ ⁅(FreeGroup.lift (Sum.elim x fun _ : Fin d ↦ 1)).ker, (FreeGroup.lift (Sum.elim x fun _ : Fin d ↦ 1)).ker⁆)) →* H, Function.Surjective f := by
  obtain ⟨f,hf,hcomm⟩ := lifts hx τ hτ h hh s hs
  exact ⟨_,NikolovLamp.restrict_surjective _ (QuotientGroup.lift_surjective_of_surjective _ f hf (NikolovLift.commutator_ker_le f h τ hK hcomm)) hp⟩

/-- Epimorphic images preserve the same generator bound and perfectness. -/
theorem quotient_data {H Q : Type*} [Group H] [Group Q] {d : ℕ} (h : H →* Q)
    (hh : Function.Surjective h) (hp : commutator H = ⊤)
    (hs : ∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) :
    commutator Q = ⊤ ∧ ∃ t : Finset Q, t.card ≤ d ∧ Subgroup.closure (t : Set Q) = ⊤ := by
  classical
  obtain ⟨s,hd,hgen⟩ := hs
  have hr := MonoidHom.range_eq_top.mpr hh
  constructor
  · have eqn := map_commutator_eq H h
    rw [hp,←MonoidHom.range_eq_map,hr,←commutator_def] at eqn
    exact eqn.symm
  · refine ⟨s.image h,Finset.card_image_le.trans hd,?_⟩
    rw [Finset.coe_image,←MonoidHom.map_closure,hgen,←MonoidHom.range_eq_map,hr]
end NikolovUniversal

namespace NikolovUniversal
open NikolovLift

/-- A single fg perfect group covers all boundedly generated perfect extensions by
an abelian group of any quotient of G, including infinite targets. -/
theorem universal (G : Type) [Group G] (fg : Group.FG G) (gp : commutator G = ⊤) (d : ℕ) :
    ∃ (U : Type) (_ : Group U), Group.FG U ∧ commutator U = ⊤ ∧
      ∀ (H Q : Type) [Group H] [Group Q] (h : H →* Q), Function.Surjective h →
        IsMulCommutative h.ker → commutator H = ⊤ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        (∃ τ : G →* Q, Function.Surjective τ) → ∃ f : U →* H, Function.Surjective f := by
  classical
  obtain ⟨S,hS,hfin⟩ := Group.fg_iff.mp fg
  let _ : Finite S := hfin.to_subtype
  let x : S → G := Subtype.val
  have hx : Subgroup.closure (Set.range x) = ⊤ := by simpa [x] using hS
  let π := FreeGroup.lift (Sum.elim x fun _ : Fin d ↦ 1)
  let E := FreeGroup (S ⊕ Fin d) ⧸ ⁅π.ker, π.ker⁆
  let ρ : E →* G := QuotientGroup.lift _ π (Subgroup.commutator_le_self π.ker)
  have onto : Function.Surjective ρ := QuotientGroup.lift_surjective_of_surjective _ π (base_surjective hx d) _
  have ab : IsMulCommutative ρ.ker := by
    rw [← Subgroup.commutator_self_eq_bot_iff]
    change ⁅(QuotientGroup.lift _ π _).ker, (QuotientGroup.lift _ π _).ker⁆ = ⊥
    rw [QuotientGroup.ker_lift, ← Subgroup.map_commutator, QuotientGroup.map_mk'_self]
  have fe : Group.FG E := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  refine ⟨commutator E,inferInstance,NikolovSplit.commutator_fg_of_surjective ρ onto fe gp ab,
    NikolovLift.commutator_commutator_eq_top_of_surjective ρ onto ab gp,?_⟩
  intro H Q _ _ h hh hK hp ⟨s,hd,hs⟩ ⟨τ,hτ⟩
  obtain ⟨a,ha⟩ := NikolovLamp.tuple_of_generators hd hs
  exact fixed_cover hx τ hτ h hh hK hp a ha
end NikolovUniversal

namespace NikolovLift

/-- Every finite group admits a chain of proper abelian-kernel quotients to a group with no
nontrivial abelian normal subgroup. A proper quotient step reverses the parity of the length of a
chosen chain. The positive even lengths are represented by the transitive closure of paired
steps. -/
theorem finite_abelian_quotient_chain_and_parity (G : FiniteGrp.{u}) :
    let terminal := fun H : FiniteGrp.{u} =>
      ∀ A : Subgroup H, A.Normal → IsMulCommutative A → A = ⊥
    let step := fun H K : FiniteGrp.{u} =>
      ∃ f : H →* K, Function.Surjective f ∧ IsMulCommutative f.ker ∧ f.ker ≠ ⊥
    let pair := fun H K => ∃ J, step H J ∧ step J K
    let positiveEven := fun H => ∃ T, terminal T ∧ Relation.TransGen pair H T
    (∃ T, terminal T ∧ Relation.ReflTransGen step G T) ∧
      (terminal G ∨ positiveEven G ∨ ∃ K, step G K ∧ (terminal K ∨ positiveEven K)) := by
  classical
  intro terminal step pair positiveEven
  induction G using (measure fun H : FiniteGrp.{u} => Nat.card H).wf.induction with
  | h G ih =>
    by_cases hG : terminal G
    · exact ⟨⟨G, hG, Relation.ReflTransGen.refl⟩, Or.inl hG⟩
    · simp only [terminal, not_forall] at hG
      obtain ⟨A, hAn, hAc, hA⟩ := hG
      let : A.Normal := hAn
      let : Finite (G ⧸ A) := Finite.of_surjective _ (QuotientGroup.mk'_surjective A)
      let Q := FiniteGrp.of (G ⧸ A)
      let f : G →* Q := QuotientGroup.mk' A
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective A
      have hker : f.ker = A := QuotientGroup.ker_mk' A
      have hstep : step G Q := ⟨f, hf, hker.symm ▸ hAc, hker.symm ▸ hA⟩
      have hlt : Nat.card Q < Nat.card G := by
        let : Fintype G := Fintype.ofFinite G
        let : Fintype Q := Fintype.ofFinite Q
        simpa only [Nat.card_eq_fintype_card] using
          Fintype.card_lt_of_surjective_not_injective f hf
            (fun hinj => hA (hker.symm.trans (f.ker_eq_bot_iff.mpr hinj)))
      obtain ⟨⟨T, hT, hchain⟩, hparity⟩ := ih Q hlt
      refine ⟨⟨T, hT, Relation.ReflTransGen.head hstep hchain⟩, Or.inr ?_⟩
      rcases hparity with hQ | hQ | ⟨J, hQJ, hJ⟩
      · exact Or.inr ⟨Q, hstep, Or.inl hQ⟩
      · exact Or.inr ⟨Q, hstep, Or.inr hQ⟩
      · have hpair : pair G J := ⟨Q, hstep, hQJ⟩
        rcases hJ with hJ | ⟨U, hU, hpairs⟩
        · exact Or.inl ⟨J, hJ, Relation.TransGen.single hpair⟩
        · exact Or.inl ⟨U, hU, Relation.TransGen.head hpair hpairs⟩

end NikolovLift

namespace OMA.R_arxiv_2309_16252_R4

/-- Cover finite perfect groups that have no nontrivial abelian normal subgroup. -/
def H1 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
  ∀ H : FiniteGrp.{0}, commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    (∀ A : Subgroup H, A.Normal → IsMulCommutative A → A = ⊥) →
    ∃ f : Γ →* H, Function.Surjective f

/-- Cover finite perfect groups admitting a positive even-length chain of proper
abelian-kernel quotients ending at a group without abelian normal subgroups. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
  ∀ H : FiniteGrp.{0}, commutator H = ⊤ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    let step := fun X Y : FiniteGrp.{0} =>
      ∃ f : X →* Y, Function.Surjective f ∧ IsMulCommutative f.ker ∧ f.ker ≠ ⊥
    (∃ T : FiniteGrp.{0}, (∀ A : Subgroup T, A.Normal → IsMulCommutative A → A = ⊥) ∧
      Relation.TransGen (fun X Y => ∃ J, step X J ∧ step J Y) H T) →
    ∃ f : Γ →* H, Function.Surjective f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro one two d hd
  obtain ⟨U,_,fu,pu,hu⟩ := one d hd
  obtain ⟨V,_,fv,pv,hv⟩ := two d hd
  let _ : Group.FG U := fu
  let _ : Group.FG V := fv
  have pp : commutator (U × V) = ⊤ := by
    have eqn := Subgroup.commutator_prod_prod (⊤ : Subgroup U) ⊤ (⊤ : Subgroup V) ⊤
    simpa only [Subgroup.top_prod_top,← commutator_def,pu,pv] using eqn
  obtain ⟨P,_,pf,ppf,lift⟩ := NikolovUniversal.universal (U × V) inferInstance pp d
  refine ⟨P,inferInstance,pf,ppf,?_⟩
  intro H _ _ hp hs
  let step := fun X Y : FiniteGrp.{0} =>
    ∃ f : X →* Y, Function.Surjective f ∧ IsMulCommutative f.ker ∧ f.ker ≠ ⊥
  let terminal := fun X : FiniteGrp.{0} => ∀ A : Subgroup X, A.Normal → IsMulCommutative A → A = ⊥
  let pair := fun X Y => ∃ J, step X J ∧ step J Y
  let even := fun X => ∃ T, terminal T ∧ Relation.TransGen pair X T
  have covered (X : FiniteGrp.{0}) (hpX : commutator X = ⊤)
      (hsX : ∃ s : Finset X, s.card ≤ d ∧ Subgroup.closure (s : Set X) = ⊤)
      (hX : terminal X ∨ even X) : ∃ f : U × V →* X, Function.Surjective f := by
    rcases hX with t|e
    · obtain ⟨f,hf⟩ := hu X hpX hsX t
      exact ⟨f.comp (MonoidHom.fst _ _),hf.comp Prod.fst_surjective⟩
    · obtain ⟨f,hf⟩ := hv X hpX hsX e
      exact ⟨f.comp (MonoidHom.snd _ _),hf.comp Prod.snd_surjective⟩
  let X := FiniteGrp.of H
  have choice : terminal X ∨ even X ∨ ∃ K, step X K ∧ (terminal K ∨ even K) :=
    (NikolovLift.finite_abelian_quotient_chain_and_parity X).2
  by_cases hX : terminal X ∨ even X
  · exact lift H H (MonoidHom.id H) Function.surjective_id
      (by rw [MonoidHom.ker_id]; infer_instance) hp hs (covered X hp hs hX)
  · obtain ⟨K,⟨h,hh,hK,_⟩,hk⟩ := choice.resolve_left (fun a => hX (Or.inl a)) |>.resolve_left (fun a => hX (Or.inr a))
    obtain ⟨pk,sk⟩ := NikolovUniversal.quotient_data h hh hp hs
    exact lift H K h hh hK hp hs (covered K pk sk hk)
end OMA.R_arxiv_2309_16252_R4
