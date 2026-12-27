import OMAReductions.R_Erdos617_erdos_617_R3

/-!
Adjoin a point, assigning unused spokes to the reserve colour. Prune each
colour separately. The remaining packing problem only concerns critical
graphs: every edge is the unique edge on some set of order r+1.
-/

namespace OMA.R_Erdos617_erdos_617_R3_H2_R1

def H1 : Prop :=
  ∀ {W : Type} (X : Finset W) (r : ℕ) (E : Finset (Sym2 W)),
    let inside := fun (S : Finset W) (e : Sym2 W) =>
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u,v)
    let covers := fun (D : Finset (Sym2 W)) =>
      ∀ S ⊆ X, S.card = r + 1 → ∃ e ∈ D, inside S e
    let critical := fun (D : Finset (Sym2 W)) =>
      covers D ∧ ∀ e ∈ D, ∃ S ⊆ X, S.card = r + 1 ∧ inside S e ∧
        ∀ f ∈ D, inside S f → f = e
    covers E → ∃ D ⊆ E, critical D

def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ {W : Type} [DecidableEq W] (X : Finset W),
    X.card = r ^ 2 + 1 → ∀ G : Fin r → Finset (Sym2 W),
    let inside := fun (S : Finset W) (e : Sym2 W) =>
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u,v)
    let covers := fun (D : Finset (Sym2 W)) =>
      ∀ S ⊆ X, S.card = r + 1 → ∃ e ∈ D, inside S e
    let critical := fun (D : Finset (Sym2 W)) =>
      covers D ∧ ∀ e ∈ D, ∃ S ⊆ X, S.card = r + 1 ∧ inside S e ∧
        ∀ f ∈ D, inside S f → f = e
    (∀ i, critical (G i)) →
    (∀ i j, i ≠ j → Disjoint (G i) (G j)) →
    ∀ i, ∀ x ∈ X, r ≤ (X.filter fun y => s(x,y) ∈ G i).card

theorem pruning : H1 := by
  classical
  intro W X r E inside covers critical hc
  obtain ⟨D, hd, hm⟩ := (E.powerset.filter (covers)).exists_min_image Finset.card
    ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hc⟩⟩
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hd
  have sub := Finset.mem_powerset.mp hs
  refine ⟨D, sub, hd, ?_⟩
  intro e he
  have hn : ¬ covers (D.erase e) := by
    intro h
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem he))
      (hm _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), h⟩))
  unfold covers at hn
  push Not at hn
  obtain ⟨S, hS, size, miss⟩ := hn
  have uniq : ∀ f ∈ D, inside S f → f = e := by
    intro f hf hi
    by_contra ne
    exact miss f (Finset.mem_erase.mpr ⟨ne, hf⟩) hi
  obtain ⟨f, hf, hi⟩ := hd S hS size
  exact ⟨S, hS, size, (uniq f hf hi) ▸ hi, uniq⟩

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R3.H2 := by
  classical
  intro prune pack r hr V _ A ha c h B free test dense bh sub dis small _ hit _
  by_contra fail
  let U := Finset.univ.biUnion B
  let d (v : V) := if hv : ∃ i, v ∈ B i then hv.choose else h
  have assigned (i : Fin r) (v : V) (hv : v ∈ B i) : d v = i := by
    have ex : ∃ j, v ∈ B j := ⟨i, hv⟩
    unfold d
    rw [dif_pos ex]
    by_contra ne
    exact Finset.disjoint_left.mp (dis _ _ ne) ex.choose_spec hv
  have outside (v : V) (hv : v ∉ U) : d v = h := by
    have hn : ¬ ∃ i, v ∈ B i := by
      rintro ⟨i, hi⟩
      exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [d, hn]
  let col : Option V → Option V → Fin r
    | none, none => h
    | some v, none | none, some v => d v
    | some u, some v => c s(u,v)
  have sym : ∀ a b, col a b = col b a := by
    intro a b
    cases a <;> cases b <;> simp [col]
    rw [Sym2.eq_swap]
  let X : Finset (Option V) := insert none (A.image some)
  have inj : Function.Injective (some : V → Option V) := fun _ _ e => Option.some.inj e
  have size : X.card = r ^ 2 + 1 := by
    simp [X, Finset.card_image_of_injective _ inj, ha]
  let E (i : Fin r) := ((X ×ˢ X).filter fun p =>
    p.1 ≠ p.2 ∧ col p.1 p.2 = i).image fun p => s(p.1,p.2)
  have edge (i : Fin r) (a b : Option V) (he : s(a,b) ∈ E i) : col a b = i := by
    obtain ⟨⟨u,v⟩, hp, eq⟩ := Finset.mem_image.mp he
    have hc : col u v = i := (Finset.mem_filter.mp hp).2.2
    change s(u,v) = s(a,b) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hc
    · exact (sym _ _).trans hc
  let inside := fun (S : Finset (Option V)) (e : Sym2 (Option V)) =>
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u,v)
  let covers := fun (D : Finset (Sym2 (Option V))) =>
      ∀ S ⊆ X, S.card = r + 1 → ∃ e ∈ D, inside S e
  have cover (i : Fin r) : covers (E i) := by
    intro S hs sz
    by_contra! miss
    have avoid (a : Option V) (ha' : a ∈ S) (b : Option V) (hb : b ∈ S)
        (ne : a ≠ b) : col a b ≠ i := by
      intro eq
      apply miss s(a,b) _ ⟨a, ha', b, hb, ne, rfl⟩
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hs ha', hs hb⟩, ne, eq⟩, rfl⟩
    let T := A.filter fun v => some v ∈ S
    have mt (v : V) (hv : v ∈ T) : some v ∈ S := (Finset.mem_filter.mp hv).2
    have ft : free i T := fun u hu v hv ne =>
      avoid _ (mt u hu) _ (mt v hv) (fun e => ne (Option.some.inj e))
    have im : T.image some = S.erase none := by
      ext y
      cases y with
      | none => simp
      | some v =>
        have aux : some v ∈ S → v ∈ A := fun hv => by simpa [X] using hs hv
        simp [T] <;> grind
    have ct := congrArg Finset.card im
    rw [Finset.card_image_of_injective _ inj] at ct
    by_cases ns : none ∈ S
    · rw [Finset.card_erase_of_mem ns, sz] at ct
      have tt : test i T := ⟨Finset.filter_subset _ _, by omega, ft⟩
      have nd (v : V) (hv : v ∈ T) : d v ≠ i := avoid none ns _ (mt v hv) (by simp)
      by_cases eq : i = h
      · subst i
        apply fail
        refine ⟨T, tt, ?_⟩
        intro v hv
        by_contra hn
        exact nd v hv (outside v hn)
      obtain ⟨v, hv, vb⟩ := hit i eq T tt
      exact nd v hv (assigned i v vb)
    · rw [Finset.erase_eq_of_notMem ns, sz] at ct
      exact dense T (Finset.filter_subset _ _) ct i ft
  choose G gs gc using fun i => prune X r (E i) (cover i)
  have gd (i j : Fin r) (ne : i ≠ j) : Disjoint (G i) (G j) := by
    apply Finset.disjoint_left.mpr
    intro e hi hj
    induction e using Sym2.inductionOn with
    | _ a b => exact ne ((edge i a b (gs i hi)).symm.trans (edge j a b (gs j hj)))
  obtain ⟨i, ih, lt⟩ := small
  have lb := pack r hr X size G gc gd i none (by simp [X])
  apply (Nat.not_le_of_lt lt)
  refine lb.trans (le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := B i) (f := some)))
  intro y hy
  have eq := edge i none y (gs i (Finset.mem_filter.mp hy).2)
  cases y with
  | none => exact (ih eq.symm).elim
  | some v =>
    change d v = i at eq
    unfold d at eq
    split at eq
    · next ex =>
        exact Finset.mem_image.mpr ⟨v, eq ▸ ex.choose_spec, rfl⟩
    · exact (ih eq.symm).elim

end OMA.R_Erdos617_erdos_617_R3_H2_R1
