import OMAStatements.S_mo_342181
import Mathlib

-- Problem: Generating the monoid of injective endomorphisms of the free group
-- Upstream: formal-conjectures statements/mo-342181.lean:0 (declaration OMA.S_mo_342181.main)

namespace OMA.Work342
open OMA.S_mo_342181
abbrev V (K : Subgroup F) := F ⧸ K
def root (K : Subgroup F) : V K := QuotientGroup.mk 1
abbrev gen : Fin 2 → F := FreeGroup.of

lemma root_fix {K : Subgroup F} (g : F) : g • root K = root K ↔ g ∈ K := by
  change g • QuotientGroup.mk (1 : F) = QuotientGroup.mk 1 ↔ _
  simp [MulAction.Quotient.smul_mk, QuotientGroup.eq]

inductive Walk {X : Type} [MulAction F X] (S : Set X) : X → F → X → Prop
  | nil (v) : v ∈ S → Walk S v 1 v
  | edge (v i) : v ∈ S → gen i • v ∈ S → Walk S v (gen i) (gen i • v)
  | inv {v w g} : Walk S v g w → Walk S w g⁻¹ v
  | mul {u v w g h} : Walk S v g w → Walk S u h v → Walk S u (g*h) w

lemma Walk.ends {X : Type} [MulAction F X] {S : Set X} {v w : X} {g : F} (p : Walk S v g w) : v ∈ S ∧ w ∈ S := by
  induction p <;> aesop

lemma Walk.map {X Y : Type} [MulAction F X] [MulAction F Y] {S : Set X} {T : Set Y}
    {v w : X} {g : F} (p : Walk S v g w) (f : X → Y) (hf : ∀ (a : F) x, f (a • x) = a • f x)
    (h : Set.MapsTo f S T) : Walk T (f v) g (f w) := by
  induction p with
  | nil v hv => exact .nil _ (h hv)
  | edge v i hv hw => rw [hf]; exact .edge _ _ (h hv) (hf _ _ ▸ h hw)
  | inv _ ih => exact .inv ih
  | mul _ _ ih ih' => exact .mul ih ih'

lemma Walk.mono {X : Type} [MulAction F X] {S T : Set X} {v w : X} {g : F}
    (p : Walk S v g w) (h : S ⊆ T) : Walk T v g w :=
  p.map id (fun _ _ => rfl) h

lemma supports (g : F) : ∃ R : Set F, R.Finite ∧ 1 ∈ R ∧ g ∈ R ∧ ∀ r ∈ R, Walk R 1 r r := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨{1}, Set.finite_singleton _, rfl, rfl, by simp; exact .nil _ rfl⟩
  | of i =>
    refine ⟨{1, gen i}, (Set.finite_singleton _).insert _, by simp, by simp, ?_⟩
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact .nil _ (by simp)
    · simpa only [smul_eq_mul, mul_one] using
        (Walk.edge (S := ({1, gen i} : Set F)) 1 i (by simp) (by simp [smul_eq_mul]))
  | inv_of i _ =>
    refine ⟨{1, (gen i)⁻¹}, (Set.finite_singleton _).insert _, by simp, by simp, ?_⟩
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact .nil _ (by simp)
    · exact (show Walk ({1, (gen i)⁻¹} : Set F) (gen i)⁻¹ (gen i) 1 by
          simpa only [smul_eq_mul, mul_inv_cancel] using
            (Walk.edge (S := ({1, (gen i)⁻¹} : Set F)) (gen i)⁻¹ i (by simp) (by simp [smul_eq_mul]))).inv
  | mul x y hx hy =>
    obtain ⟨A, hA, h1A, hxA, hAp⟩ := hx
    obtain ⟨B, hB, h1B, hyB, hBp⟩ := hy
    let T := B ∪ (fun a : F => a*y) '' A
    refine ⟨T, hB.union (hA.image _), Or.inl h1B, Or.inr ⟨x,hxA,rfl⟩, ?_⟩
    intro r hr
    rcases hr with hr | ⟨a,ha,rfl⟩
    · exact (hBp r hr).mono (fun _ hs => Or.inl hs)
    · have p := (hAp a ha).map (T := T) (fun g => g*y)
          (fun _ _ => mul_assoc _ _ _) (fun b hb => Or.inr ⟨b,hb,rfl⟩)
      rw [one_mul] at p
      exact p.mul ((hBp y hyB).mono (fun _ hs => Or.inl hs))

-- Complete the finite partial generator permutations along a walk.
lemma sep (g : F) (hg : g ≠ 1) : ∃ (X : Type) (_ : Finite X) (f : F →* Equiv.Perm X), f g ≠ 1 := by
  classical
  obtain ⟨S,hS,h1,hgS,hp⟩ := supports g
  letI : Finite S := hS
  have hex (i : Fin 2) : ∃ p : Equiv.Perm S, ∀ (x : S) (hx : gen i * x.val ∈ S),
      p x = ⟨gen i * x.val,hx⟩ := by
    let D := {x : S // gen i * x.val ∈ S}
    let a : D → S := Subtype.val
    let b : D → S := fun x => ⟨gen i * x.val.val,x.property⟩
    obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair a b Subtype.val_injective (by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val hxy))))
    exact ⟨p, fun x hx => h ⟨x,hx⟩⟩
  choose p hp' using hex
  let f : F →* Equiv.Perm S := FreeGroup.lift p
  have run {v w : F} {u : F} (h : Walk S v u w) (hv : v ∈ S) (hw : w ∈ S) :
      f u ⟨v,hv⟩ = ⟨w,hw⟩ := by
    induction h with
    | nil => simp
    | edge v i hv' hw' =>
      have he : f (gen i) = p i := congrFun (FreeGroup.lift.left_inv p) i
      rw [he]; exact hp' i _ hw
    | inv _ ih =>
      rw [map_inv]
      apply (f _).injective
      exact ((f _).apply_symm_apply _).trans (ih hw hv).symm
    | mul a b ih ih' => rw [map_mul, Equiv.Perm.mul_apply, ih' hv b.ends.2, ih b.ends.2 hw]
  refine ⟨S, hS, f, fun he => hg ?_⟩
  have h := run (hp g hgS) h1 hgS
  rw [he] at h
  exact (congrArg Subtype.val h).symm

lemma hopf (f : Monoid.End F) (hf : Function.Surjective f) : Function.Injective f := by
  apply (MonoidHom.ker_eq_bot_iff f).mp
  rw [eq_bot_iff]
  intro g hg
  change g = 1
  by_contra hn
  obtain ⟨X,hX,p,hp⟩ := sep g hn
  letI : Finite X := hX
  letI : Finite (F →* Equiv.Perm X) := Finite.of_equiv _ (FreeGroup.lift : (Fin 2 → Equiv.Perm X) ≃ _)
  let T : (F →* Equiv.Perm X) → (F →* Equiv.Perm X) := fun q => q.comp f
  have hT : Function.Injective T := by
    intro u v h
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hf x
    exact DFunLike.congr_fun h y
  obtain ⟨q,hq⟩ := Finite.surjective_of_injective hT p
  apply hp
  rw [← hq]
  exact (congrArg q (MonoidHom.mem_ker.mp hg)).trans (map_one q)

lemma free_comm {A : Type} [Subsingleton A] (x y : FreeGroup A) : Commute x y := by
  induction x using FreeGroup.induction_on with
  | C1 => exact Commute.one_left _
  | of i =>
    induction y using FreeGroup.induction_on with
    | C1 => exact Commute.one_right _
    | of j => rw [Subsingleton.elim j i]
    | inv_of j ih => exact ih.inv_right
    | mul a b ha hb => exact ha.mul_right hb
  | inv_of i ih => exact ih.inv_left
  | mul a b ha hb => exact ha.mul_left hb

lemma rank_two {G : Type} [Group G] [IsFreeGroup G] (f : F →* G)
    (hf : Function.Surjective f) {a b : G} (hab : ¬ Commute a b) : Nonempty (G ≃* F) := by
  classical
  let A := IsFreeGroup.Generators G
  let C := Multiplicative (ZMod 2)
  let p : (A → C) → (Fin 2 → C) := fun v => FreeGroup.lift.symm ((IsFreeGroup.lift v).comp f)
  have hp : Function.Injective p := by
    intro u v h
    apply IsFreeGroup.lift.injective
    apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hf x
    exact DFunLike.congr_fun (FreeGroup.lift.symm.injective h) y
  letI : Finite (A → C) := Finite.of_injective p hp
  let s : A → A → C := fun x y => if y = x then Multiplicative.ofAdd 1 else 1
  have hs : Function.Injective s := by
    intro x y h
    by_contra hn
    have h' := congrFun h x
    simp [s, hn] at h'
    exact one_ne_zero (congrArg Multiplicative.toAdd h' : (1 : ZMod 2) = 0)
  letI : Finite A := Finite.of_injective s hs
  letI := Fintype.ofFinite A
  have h := Fintype.card_le_of_injective p hp
  have hC : Fintype.card C = 2 := ZMod.card 2
  simp only [Fintype.card_fun, Fintype.card_fin, hC] at h
  have hle : Fintype.card A ≤ 2 := by
    by_contra! hn
    have hh : 2 ^ 2 < 2 ^ Fintype.card A := Nat.pow_lt_pow_right (by decide) hn
    omega
  have hlo : 2 ≤ Fintype.card A := by
    by_contra! hn
    haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e := IsFreeGroup.toFreeGroup G
    apply hab
    exact e.injective (by simpa only [map_mul] using (free_comm (A := A) (e a) (e b)).eq)
  have he : Fintype.card A = 2 := Nat.le_antisymm hle hlo
  exact ⟨(IsFreeGroup.toFreeGroup G).trans (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq he))⟩

lemma range_inj (f : Monoid.End F) (hn : ¬ Commute (f (gen 0)) (f (gen 1))) : Function.Injective f := by
  let q := f.rangeRestrict
  obtain ⟨e⟩ := rank_two q f.rangeRestrict_surjective (a := q (gen 0)) (b := q (gen 1))
    (fun h => hn (congrArg Subtype.val h.eq))
  have hi := hopf (e.toMonoidHom.comp q) (e.surjective.comp f.rangeRestrict_surjective)
  intro x y h
  exact hi (congrArg e (Subtype.ext h))

lemma unequal (n : ℕ) (hn : n ≠ 0) : ¬ Commute (gen 0 ^ n) (gen 1) := by
  intro h
  have h' := congrArg FreeGroup.toWord h.eq
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_mul, FreeGroup.toWord_of_pow, FreeGroup.toWord_of] at h'
  have red (l : List (Fin 2 × Bool)) (hl : ∀ x ∈ l, x.2 = true) : FreeGroup.IsReduced l := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
        rw [FreeGroup.isReduced_cons_cons]
        exact ⟨fun _ => (hl _ (by simp)).trans (hl _ (by simp)).symm,
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))⟩
  rw [(red _ (by simp +contextual)).reduce_eq, (red _ (by simp +contextual)).reduce_eq] at h'
  cases n with
  | zero => contradiction
  | succ n => simpa [List.replicate_succ] using congrArg List.head? h'

section
variable {X G : Type} [MulAction F X] [Group G]

def weighted (m : Fin 2 → X → G) (i : Fin 2) : Equiv.Perm (X × G) where
  toFun p := (gen i • p.1, m i p.1 * p.2)
  invFun p := ((gen i)⁻¹ • p.1, (m i ((gen i)⁻¹ • p.1))⁻¹ * p.2)
  left_inv := by rintro ⟨v,z⟩; simp
  right_inv := by rintro ⟨v,z⟩; simp

def travel (m : Fin 2 → X → G) : F →* Equiv.Perm (X × G) := FreeGroup.lift (weighted m)

@[simp] lemma travel_gen (m : Fin 2 → X → G) (i : Fin 2) : travel m (gen i) = weighted m i :=
  congrFun (FreeGroup.lift.left_inv (weighted m)) i

lemma travel_apply (m : Fin 2 → X → G) (g : F) (v : X) (z : G) :
    travel m g (v,z) = (g • v, (travel m g (v,1)).2 * z) := by
  induction g using FreeGroup.induction_on generalizing v z with
  | C1 => simp
  | of i => rw [travel_gen]; change (_, _) = (_, (_ * 1) * _); rw [mul_one]
  | inv_of i _ =>
    rw [map_inv, travel_gen]
    change (_, _) = (_, (_ * 1) * _); rw [mul_one]
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, hy v z, hx, Equiv.Perm.mul_apply, hy v 1, hx]
    simp only [mul_smul, mul_one, Prod.mk.injEq, true_and]
    rw [hx (y • v) ((travel m y (v, 1)).2)]
    exact mul_assoc _ _ _ |>.symm

lemma travel_walk {S : Set X} (m : Fin 2 → X → G) (q : G →* F) (r : X → F)
    (hm : ∀ i v, v ∈ S → gen i • v ∈ S → q (m i v) = (r (gen i • v))⁻¹ * gen i * r v)
    {v w : X} {g : F} (p : Walk S v g w) (z : G) :
    (travel m g (v,z)).1 = w ∧ q (travel m g (v,z)).2 = (r w)⁻¹ * g * r v * q z := by
  induction p generalizing z with
  | nil => simp
  | edge v i h₁ h₂ =>
    rw [travel_gen]
    change _ ∧ q (m i v * z) = _
    exact ⟨rfl, by rw [map_mul, hm i v h₁ h₂]⟩
  | @inv v w g p ih =>
    rw [map_inv]
    let y := (travel m g)⁻¹ (w,z)
    have he : travel m g y = (w,z) := (travel m g).apply_symm_apply _
    have hv : y.1 = v := by
      have h := travel_apply m g y.1 y.2
      rw [Prod.mk.eta, he] at h
      have h' := (congrArg Prod.fst h).symm.trans (ih (1 : G)).1.symm
      have hc := travel_apply m g v (1 : G)
      rw [hc] at h'
      exact (MulAction.injective g) h'
    have h := ih y.2
    rw [← hv, Prod.mk.eta, he] at h
    refine ⟨hv, ?_⟩
    change q y.2 = _
    rw [h.2, hv]
    group
  | @mul u v w g h a b ih ih' =>
    rw [map_mul, Equiv.Perm.mul_apply]
    rw [show travel m h (u,z) = (v,(travel m h (u,z)).2) from Prod.ext (ih' z).1 rfl]
    exact ⟨(ih _).1, by rw [(ih _).2, (ih' z).2]; group⟩
end

def bd (R : Set F) : Set F := (fun t : F × Fin 2 × F => t.1⁻¹ * gen t.2.1 * t.2.2) '' (R ×ˢ ((Set.univ : Set (Fin 2)) ×ˢ R))

-- Keep the labels of Schreier edges inside the finite support and erase the other edges.
lemma retract_eq {R : Set F} (h1 : 1 ∈ R) (hp : ∀ r ∈ R, Walk R 1 r r)
    {K : Subgroup F} (e : K ≃* F) {a b : F} (ha : a ∈ R) (hb : b ∈ R) (haK : a ∈ K) (hbK : b ∈ K)
    (hab : ¬ Commute a b) : K = Subgroup.closure (bd R ∩ (K : Set F)) := by
  classical
  let T : Set F := bd R ∩ (K : Set F)
  let J := Subgroup.closure T
  have hJK : J ≤ K := (Subgroup.closure_le K).mpr (fun _ hx => hx.2)
  let ι := Subgroup.inclusion hJK
  let π : F → V K := fun x => x • root K
  let S := π '' R
  have hπ1 : π 1 = root K := one_smul _ _
  have hpath (x : F) (hx : x ∈ R) : Walk S (root K) x (π x) := by
    simpa only [hπ1] using (hp x hx).map (T := S) π (fun g y => mul_smul g y _) (fun _ hy => Set.mem_image_of_mem π hy)
  let r : V K → F := fun v => if v = root K then 1 else if h : v ∈ S then h.choose else 1
  have hr (v : V K) (hv : v ∈ S) : r v ∈ R ∧ π (r v) = v := by
    by_cases hv' : v = root K
    · simp [r, hv', h1, hπ1]
    · simp only [r, if_neg hv', dif_pos hv]
      exact hv.choose_spec
  have hr1 : r (root K) = 1 := if_pos rfl
  have wmem (i : Fin 2) (v : V K) (hv : v ∈ S) (hw : gen i • v ∈ S) :
      (r (gen i • v))⁻¹ * gen i * r v ∈ J := by
    apply Subgroup.subset_closure
    refine ⟨⟨(r (gen i • v),i,r v), ⟨(hr _ hw).1,Set.mem_univ _,(hr _ hv).1⟩,rfl⟩, ?_⟩
    apply (root_fix _).mp
    rw [mul_smul, mul_smul, show r v • root K = v from (hr _ hv).2]
    calc
      (r (gen i • v))⁻¹ • (gen i • v) = (r (gen i • v))⁻¹ • π (r (gen i • v)) :=
        congrArg ((r (gen i • v))⁻¹ • ·) (hr _ hw).2.symm
      _ = _ := inv_smul_smul _ _
  let m : Fin 2 → V K → J := fun i v => if h : v ∈ S ∧ gen i • v ∈ S then ⟨_,wmem i v h.1 h.2⟩ else 1
  have hm (i : Fin 2) (v : V K) (hv : v ∈ S) (hw : gen i • v ∈ S) :
      J.subtype (m i v) = (r (gen i • v))⁻¹ * gen i * r v := by simp [m, hv, hw]
  let ρ : K →* J := {
    toFun := fun k => (travel m k.val (root K,1)).2
    map_one' := by simp
    map_mul' x y := by
      change (travel m (x.val*y.val) (root K,1)).2 = _
      rw [map_mul, Equiv.Perm.mul_apply, travel_apply m y.val, (root_fix _).mpr y.property, mul_one, travel_apply m x.val] }
  have fix (x : F) (hx : x ∈ K) (p : Walk S (root K) x (root K)) : (ρ ⟨x,hx⟩ : F) = x := by
    simpa [ρ, hr1] using (travel_walk m J.subtype r hm p 1).2
  have hloop (x : F) (hx : x ∈ T) : Walk S (root K) x (root K) := by
    obtain ⟨⟨b,i,a⟩, ⟨hb',-,ha'⟩, rfl⟩ := hx.1
    have he : gen i • π a = π b := by
      have hfix := (root_fix _).mpr hx.2
      change (b⁻¹ * gen i * a) • root K = _ at hfix
      rw [mul_smul, mul_smul] at hfix
      exact (MulAction.injective b⁻¹) (hfix.trans (inv_smul_smul b (root K)).symm)
    have hstep : Walk S (π a) (gen i) (π b) := by
      rw [← he]
      exact .edge _ _ ⟨a,ha',rfl⟩ (he ▸ (show π b ∈ S from ⟨b,hb',rfl⟩))
    simpa only [mul_assoc] using (hpath b hb').inv.mul (hstep.mul (hpath a ha'))
  let c : J →* J := ρ.comp ι
  have hleft (y : J) : c y = y := by
    obtain ⟨x,hx⟩ := y
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact Subtype.ext (fix x hx.2 (hloop x hx))
    | one => exact c.map_one
    | mul x y hx hy ex ey => exact (c.map_mul ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (· * ·) ex ey)
    | inv x hx ex => exact (c.map_inv ⟨x,hx⟩).trans (congrArg Inv.inv ex)
  have haJ : a ∈ J := by
    have he := fix a haK (by simpa only [π, (root_fix a).mpr haK] using hpath a ha)
    exact he ▸ (ρ ⟨a,haK⟩).property
  have hbJ : b ∈ J := by
    have he := fix b hbK (by simpa only [π, (root_fix b).mpr hbK] using hpath b hb)
    exact he ▸ (ρ ⟨b,hbK⟩).property
  have hsurj : Function.Surjective ρ := fun y => ⟨ι y,hleft y⟩
  obtain ⟨eJ⟩ := rank_two (ρ.comp e.symm.toMonoidHom) (hsurj.comp e.symm.surjective)
    (a := ⟨a,haJ⟩) (b := ⟨b,hbJ⟩) (fun h => hab (congrArg Subtype.val h.eq))
  let f : Monoid.End F := eJ.toMonoidHom.comp (ρ.comp e.symm.toMonoidHom)
  have hi := hopf f (eJ.surjective.comp (hsurj.comp e.symm.surjective))
  apply le_antisymm _ hJK
  intro x hx
  have he := hleft (ρ ⟨x,hx⟩)
  change ρ (ι (ρ ⟨x,hx⟩)) = ρ ⟨x,hx⟩ at he
  have he' : ι (ρ ⟨x,hx⟩) = ⟨x,hx⟩ := by
    apply e.injective
    apply hi
    change eJ (ρ (e.symm (e (ι (ρ ⟨x,hx⟩))))) = eJ (ρ (e.symm (e ⟨x,hx⟩)))
    simpa only [MulEquiv.symm_apply_apply] using congrArg eJ he
  have hval : (ρ ⟨x,hx⟩ : F) = x := congrArg (fun k : K => (k : F)) he'
  exact hval ▸ (ρ ⟨x,hx⟩).property

lemma finite_over (f : Monoid.End F) (hf : Function.Injective f) : (overgroups f.range).Finite := by
  obtain ⟨A,hA,h1,ha,hp⟩ := supports (f (gen 0))
  obtain ⟨B,hB,_,hb,hq⟩ := supports (f (gen 1))
  let R := A ∪ B
  have hR : R.Finite := hA.union hB
  have hr (r : F) (h : r ∈ R) : Walk R 1 r r := h.elim
    (fun h => (hp r h).mono Set.subset_union_left) (fun h => (hq r h).mono Set.subset_union_right)
  have hbR : (bd R).Finite := (hR.prod (Set.finite_univ.prod hR)).image _
  refine (hbR.finite_subsets.image (Subgroup.closure : Set F → Subgroup F)).subset ?_
  rintro K ⟨hle,⟨e⟩⟩
  refine ⟨bd R ∩ (K : Set F), Set.inter_subset_left, ?_⟩
  symm
  apply retract_eq (Or.inl h1) hr e (Or.inl ha) (Or.inr hb) (hle ⟨_,rfl⟩) (hle ⟨_,rfl⟩)
  intro h
  apply unequal 1 (by decide)
  rw [pow_one]
  exact hf (by simpa only [map_mul] using h.eq)

lemma generate (f : Monoid.End F) : f ∈ Submonoid.closure generators ↔ Function.Injective f := by
  classical
  constructor
  · intro h
    induction h using Submonoid.closure_induction with
    | mem x h => exact h.1
    | one => exact Function.injective_id
    | mul x y _ _ hx hy => exact hx.comp hy
  · suffices h : ∀ n : ℕ, ∀ f : Monoid.End F, Function.Injective f → (overgroups f.range).ncard = n → f ∈ Submonoid.closure generators from
      fun hf => h _ f hf rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu hn
      by_cases hs : Function.Surjective u
      · exact Submonoid.subset_closure ⟨hu,Or.inl hs⟩
      by_cases hp : primeImage u
      · exact Submonoid.subset_closure ⟨hu,Or.inr hp⟩
      have htop : u.range ≠ ⊤ := fun ht => hs (MonoidHom.range_eq_top.mp ht)
      unfold primeImage at hp
      push Not at hp
      obtain ⟨K,hK,hne,hne'⟩ := hp htop
      rcases hK with ⟨hle,⟨e⟩⟩
      let v : Monoid.End F := K.subtype.comp e.symm.toMonoidHom
      let w : Monoid.End F := e.toMonoidHom.comp (u.codRestrict K (fun x => hle ⟨x,rfl⟩))
      have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
      have hw : Function.Injective w := e.injective.comp (fun _ _ he => hu (congrArg Subtype.val he))
      have huv : v*w = u := by apply MonoidHom.ext; intro x; exact congrArg Subtype.val (e.symm_apply_apply _)
      have hr : v.range = K := by
        ext x; constructor
        · rintro ⟨y,rfl⟩; exact (e.symm y).property
        · intro hx; exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
      have hvlt : (overgroups v.range).ncard < n := by
        rw [hr, ← hn]
        apply Set.ncard_lt_ncard _ (finite_over u hu)
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun L hL => ⟨hle.trans hL.1,hL.2⟩, fun he => ?_⟩
        have hself : u.range ∈ overgroups u.range := ⟨le_rfl,⟨(MulEquiv.ofBijective u.rangeRestrict
          ⟨fun _ _ he => hu (congrArg Subtype.val he), u.rangeRestrict_surjective⟩).symm⟩⟩
        have hb : u.range ∈ overgroups K := he ▸ hself
        exact hne (le_antisymm hb.1 hle)
      have hwlt : (overgroups w.range).ncard < n := by
        rw [← hn]
        let m : Subgroup F → Subgroup F := fun L => L.map v
        have hmap : m '' overgroups w.range ⊆ overgroups u.range := by
          rintro _ ⟨L,⟨hL,⟨eL⟩⟩,rfl⟩
          refine ⟨?_,⟨(Subgroup.equivMapOfInjective L v hv).symm.trans eL⟩⟩
          rintro x ⟨y,rfl⟩
          rw [← huv]
          exact ⟨w y,hL ⟨y,rfl⟩,rfl⟩
        have hm : Function.Injective m := Subgroup.map_injective hv
        rw [← Set.ncard_image_of_injective _ hm]
        apply Set.ncard_lt_ncard _ (finite_over u hu)
        refine Set.ssubset_iff_subset_ne.mpr ⟨hmap, fun he => ?_⟩
        have hself : (⊤ : Subgroup F) ∈ overgroups u.range := ⟨le_top,⟨Subgroup.topEquiv⟩⟩
        obtain ⟨L,-,hL⟩ := he ▸ hself
        apply hne' (top_unique ?_)
        rw [← hr, ← hL]
        rintro x ⟨y,hy,rfl⟩
        exact ⟨y,rfl⟩
      rw [← huv]
      exact Submonoid.mul_mem _ (ih _ hvlt v hv rfl) (ih _ hwlt w hw rfl)

open Matrix

def exp (i : Fin 2) : F →* Multiplicative ℤ := FreeGroup.lift (fun j => Multiplicative.ofAdd (if i = j then 1 else 0))

@[simp] lemma exp_gen (i j : Fin 2) : (exp i (gen j)).toAdd = if i = j then 1 else 0 :=
  congrArg Multiplicative.toAdd (congrFun (FreeGroup.lift.left_inv _) j)

@[simp] lemma exp_mul (i : Fin 2) (x y : F) : (exp i (x*y)).toAdd = (exp i x).toAdd + (exp i y).toAdd := by
  rw [map_mul]; rfl

@[simp] lemma exp_inv (i : Fin 2) (x : F) : (exp i x⁻¹).toAdd = -(exp i x).toAdd := by
  rw [map_inv]; rfl

@[simp] lemma exp_pow (i : Fin 2) (x : F) (n : ℕ) : (exp i (x^n)).toAdd = (n : ℤ) * (exp i x).toAdd := by
  rw [map_pow]; change n • (exp i x).toAdd = _; exact nsmul_eq_mul _ _

def mat (f : Monoid.End F) : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (exp i (f (gen j))).toAdd

lemma mat_action (f : Monoid.End F) (x : F) (i : Fin 2) :
    (exp i (f x)).toAdd = ∑ j : Fin 2, mat f i j * (exp j x).toAdd := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of k => simp [mat, mul_ite]
  | inv_of k ih => simp only [map_inv f, exp_inv, mul_neg, Finset.sum_neg_distrib, ih]
  | mul a b ha hb => simp only [map_mul f, exp_mul, mul_add, Finset.sum_add_distrib, ha, hb]

def disc : Monoid.End F →* ℤ where
  toFun f := (mat f).det
  map_one' := by
    change (mat 1).det = 1
    have he : mat 1 = 1 := by ext i j; simp [mat, Matrix.one_apply]
    rw [he, Matrix.det_one]
  map_mul' f g := by
    change (mat (f*g)).det = _
    have he : mat (f*g) = mat f * mat g := by
      ext i j
      exact mat_action f (g (gen j)) i
    rw [he, Matrix.det_mul]

def powEnd (n : ℕ) : Monoid.End F := FreeGroup.lift (fun i => if i = 0 then gen 0 ^ n else gen 1)

@[simp] lemma powEnd_gen (n : ℕ) (i : Fin 2) : powEnd n (gen i) = if i = 0 then gen 0 ^ n else gen 1 :=
  congrFun (FreeGroup.lift.left_inv _) i

@[simp] lemma disc_pow (n : ℕ) : disc (powEnd n) = (n : ℤ) := by
  change (mat (powEnd n)).det = _
  rw [Matrix.det_fin_two]
  norm_num [mat]

lemma pow_inj (n : ℕ) (hn : n ≠ 0) : Function.Injective (powEnd n) := by
  apply range_inj
  simpa using unequal n hn

lemma nonfinite (s : Finset (Monoid.End F)) :
    ¬ ∀ f : Monoid.End F, f ∈ Submonoid.closure (s : Set _) ↔ Function.Injective f := by
  classical
  intro h
  let B := ∏ f ∈ s, ((disc f).natAbs + 1)
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B+1)
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hB (f : Monoid.End F) (hf : f ∈ s) : (disc f).natAbs < p := by
    have h1 : (disc f).natAbs + 1 ≤ B := Finset.single_le_prod' (f := fun k => (disc k).natAbs + 1)
      (fun i hi => Nat.succ_le_succ (Nat.zero_le _)) hf
    omega
  have inv (f : Monoid.End F) (hf : f ∈ Submonoid.closure (s : Set _)) : disc f = 0 ∨ ¬ (p : ℤ) ∣ disc f := by
    induction hf using Submonoid.closure_induction with
    | mem x hx =>
      by_cases hz : disc x = 0
      · exact Or.inl hz
      · refine Or.inr (fun hd => ?_)
        have hh := Int.natAbs_dvd_natAbs.mpr hd
        simp only [Int.natAbs_natCast] at hh
        have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh
        exact (not_le_of_gt (hB x hx)) hl
    | one => exact Or.inr (by simpa using hp'.not_dvd_one)
    | mul x y _ _ hx hy =>
      rw [map_mul]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · simp [hx]
      · simp [hx]
      · simp [hy]
      · exact Or.inr (fun hd => (hp'.dvd_mul.mp hd).elim hx hy)
  have hh := inv (powEnd p) ((h _).mpr (pow_inj p hp.ne_zero))
  rw [disc_pow] at hh
  exact hh.elim (by exact_mod_cast hp.ne_zero) (fun hn => hn (dvd_refl _))

end OMA.Work342

theorem OMA.solution : type_of% @OMA.S_mo_342181.main := by
  exact ⟨OMA.Work342.finite_over, OMA.Work342.generate, OMA.Work342.nonfinite⟩