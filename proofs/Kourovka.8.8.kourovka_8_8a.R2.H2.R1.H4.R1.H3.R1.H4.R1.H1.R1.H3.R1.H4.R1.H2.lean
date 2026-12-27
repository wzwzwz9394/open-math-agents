import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-! A complete dual sweep leaves a closed walk on the residual primal tree. -/

open private Diagram Diagram.label Circuit DartSweep walkProduct Diagram.darts Diagram.vertices Diagram.outside Diagram.inside Diagram.flip Diagram.turn Diagram.letter Diagram.flip_ne Diagram.flip_twice Diagram.letter_flip Diagram.vertex_partition Diagram.vertex_circuits Diagram.face_partition Diagram.face_circuits Diagram.connected from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
  (tree_contour_product residual_length)

-- Credit: @bigdegenenergy

private theorem circuit_mem_step {D : Type} {f : D → D} {c : List D}
    (hc : Circuit f c) {d : D} (hd : d ∈ c) : f d ∈ c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  rw [hc.2 i]
  exact List.mem_iff_get.mpr ⟨_, rfl⟩

private theorem exists_vertex {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    ∃ v : Fin (Diagram.vertices D).length, d ∈ (Diagram.vertices D).get v := by
  have hm := (Diagram.vertex_partition D).mem_iff.mpr (List.mem_finRange d)
  obtain ⟨c, hc, hd⟩ := List.mem_flatten.mp hm
  obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hc
  exact ⟨v, hd⟩

private theorem unique_vertex {A : Type} (D : Diagram A) {d : Fin (Diagram.darts D)}
    {v w : Fin (Diagram.vertices D).length} (hv : d ∈ (Diagram.vertices D).get v) (hw : d ∈ (Diagram.vertices D).get w) :
    v = w := by
  have hnd := (Diagram.vertex_partition D).nodup_iff.mpr (List.nodup_finRange _)
  have hp := (List.nodup_flatten.mp hnd).2
  rcases lt_trichotomy v w with h | h | h
  · exact (List.disjoint_left.mp (hp.rel_get_of_lt h) hv hw).elim
  · exact h
  · exact (List.disjoint_left.mp (hp.rel_get_of_lt h) hw hv).elim

private noncomputable def mapVertex {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    Fin (Diagram.vertices D).length :=
  (exists_vertex D d).choose

private theorem vertex_mem {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    d ∈ (Diagram.vertices D).get ((mapVertex D) d) :=
  (exists_vertex D d).choose_spec

private theorem vertex_surj {A : Type} (D : Diagram A) : Function.Surjective (mapVertex D) := by
  intro i
  have hi := (Diagram.vertex_circuits D) ((Diagram.vertices D).get i) (List.mem_iff_get.mpr ⟨i, rfl⟩)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hi.1
  exact ⟨d, unique_vertex D (vertex_mem D d) hd⟩

theorem vertex_turn {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    (mapVertex D) ((Diagram.turn D) d) = (mapVertex D) d := by
  have hc := (Diagram.vertex_circuits D) _ (List.mem_iff_get.mpr ⟨(mapVertex D) d, rfl⟩)
  exact unique_vertex D (vertex_mem D ((Diagram.turn D) d)) (circuit_mem_step hc (vertex_mem D d))

/-- The primal simple graph on the original vertices. Only the selected
darts can contribute edges. Loops and parallel edges are forgotten here. -/
private def primal {A : Type} (D : Diagram A) (selected : List (Fin (Diagram.darts D))) :
    SimpleGraph (Fin (Diagram.vertices D).length) where
  Adj u v := u ≠ v ∧ ∃ d ∈ selected,
    ((mapVertex D) d = u ∧ (mapVertex D) ((Diagram.flip D) d) = v) ∨
      ((mapVertex D) d = v ∧ (mapVertex D) ((Diagram.flip D) d) = u)
  symm := ⟨by
    rintro u v ⟨hne, d, hd, h⟩
    exact ⟨hne.symm, d, hd, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem primal_dart_reachable {A : Type} (D : Diagram A) (selected : List (Fin (Diagram.darts D)))
    {d : Fin (Diagram.darts D)} (hd : d ∈ selected) :
    (primal D selected).Reachable ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)) := by
  by_cases h : (mapVertex D) d = (mapVertex D) ((Diagram.flip D) d)
  · rw [h]
  · exact SimpleGraph.Adj.reachable (G := primal D selected)
      ⟨h, d, hd, Or.inl ⟨rfl, rfl⟩⟩

theorem primal_initial_connected {A : Type} (D : Diagram A) :
    (primal D (List.finRange (Diagram.darts D))).Connected := by
  let g := primal D (List.finRange (Diagram.darts D))
  obtain ⟨d, _⟩ := List.exists_mem_of_ne_nil (Diagram.outside D)
    ((Diagram.face_circuits D) _ List.mem_cons_self).1
  have hg (d e : Fin (Diagram.darts D)) : g.Reachable ((mapVertex D) d) ((mapVertex D) e) := by
    induction (Diagram.connected D) d e with
    | refl => rfl
    | @tail x y _ he ih =>
      rcases he with h | h
      · rw [h, vertex_turn]
        exact ih
      · rw [h]
        exact ih.trans (primal_dart_reachable D _ (List.mem_finRange x))
  letI : Nonempty (Fin (Diagram.vertices D).length) := ⟨(mapVertex D) d⟩
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  obtain ⟨a, rfl⟩ := vertex_surj D u
  obtain ⟨b, rfl⟩ := vertex_surj D v
  exact hg a b

/-- Traversing the rest of a facial circuit replaces the deleted edge. The
induction follows the facial cycle from the dart after the deleted one. -/
theorem complementary_reachable {A : Type} (D : Diagram A) {c selected : List (Fin (Diagram.darts D))}
    (hc : Circuit ((Diagram.turn D) ∘ (Diagram.flip D)) c) (hnd : c.Nodup) {d : Fin (Diagram.darts D)} (hd : d ∈ c)
    (hsel : ∀ e ∈ c, e ≠ d → e ∈ selected) :
    (primal D selected).Reachable ((mapVertex D) ((Diagram.flip D) d)) ((mapVertex D) d) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  let dart (j : ℕ) : Fin (Diagram.darts D) :=
    c.get ⟨(i.val + j) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hd0 : dart 0 = c.get i := by simp [dart, Nat.mod_eq_of_lt i.isLt]
  have hdlast : dart c.length = c.get i := by simp [dart, Nat.mod_eq_of_lt i.isLt]
  have hnext (j : ℕ) : (mapVertex D) ((Diagram.flip D) (dart j)) = (mapVertex D) (dart (j + 1)) := by
    have h := hc.2 ⟨(i.val + j) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    change (Diagram.turn D) ((Diagram.flip D) (dart j)) =
      c.get ⟨((i.val + j) % c.length + 1) % c.length, _⟩ at h
    have hi' : (⟨((i.val + j) % c.length + 1) % c.length, by
        exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin c.length) =
        ⟨(i.val + (j + 1)) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
      Fin.ext (by simp only [Nat.mod_add_mod, Nat.add_assoc])
    rw [hi'] at h
    change (Diagram.turn D) ((Diagram.flip D) (dart j)) = dart (j + 1) at h
    simpa only [vertex_turn] using congrArg (mapVertex D) h
  have hreach (j : ℕ) (hj : j < c.length) :
      (primal D selected).Reachable ((mapVertex D) (dart 1)) ((mapVertex D) (dart (j + 1))) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hne : dart (j + 1) ≠ c.get i := by
        intro he
        have hp := congrArg Fin.val (hnd.injective_get he)
        have he' : i.val + (j + 1) ≡ i.val + 0 [MOD c.length] := by
          exact hp.trans (by simp [Nat.mod_eq_of_lt i.isLt])
        have hz := Nat.ModEq.add_left_cancel' i.val he'
        have : j + 1 = 0 := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hj] using hz
        omega
      have hs := hsel _ (List.mem_iff_get.mpr ⟨_, rfl⟩) hne
      exact (ih (by omega)).trans ((hnext (j + 1)) ▸ primal_dart_reachable D selected hs)
  have hlen : c.length - 1 + 1 = c.length :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have h := hreach (c.length - 1) (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by decide))
  have hs : (mapVertex D) (dart 1) = (mapVertex D) ((Diagram.flip D) (c.get i)) := by
    simpa only [hd0, Nat.zero_add] using (hnext 0).symm
  rw [hs, hlen, hdlast] at h
  exact h

/-- Replacing any primal edge by a walk preserves reachability. -/
theorem primal_reachable_replace {A : Type} (D : Diagram A)
    {old next : List (Fin (Diagram.darts D))}
    (he : ∀ d ∈ old, (primal D next).Reachable ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)))
    {u v : Fin (Diagram.vertices D).length} (h : (primal D old).Reachable u v) :
    (primal D next).Reachable u v := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨_, d, hd, hp | hp⟩ := hadj
    · exact (hp.1 ▸ hp.2 ▸ he d hd).trans ih
    · exact (hp.1 ▸ hp.2 ▸ (he d hd).symm).trans ih

private def activeDarts {D : Type}
    (faces : List (Bool × List D)) (root : List D) : List D :=
  root ++ (faces.map Prod.snd).flatten

private def FlipClosed {A : Type} (D : Diagram A) (live : List (Fin (Diagram.darts D))) : Prop :=
  ∀ d ∈ live, (Diagram.flip D) d ∈ live

theorem sweep_preserves_connectivity {A : Type} {D : Diagram A} {faces root rest}
    (h : DartSweep D faces root rest) (hnd : (activeDarts faces root).Nodup)
    (hfc : FlipClosed D (activeDarts faces root))
    (hcircuits : ∀ f ∈ faces, Circuit ((Diagram.turn D) ∘ (Diagram.flip D)) f.2)
    (hconn : (primal D (activeDarts faces root)).Connected) :
    rest.Nodup ∧ FlipClosed D rest ∧ (primal D rest).Connected := by
  induction h with
  | done w => simpa [activeDarts] using And.intro hnd (And.intro hfc hconn)
  | @glue faces pre post left right rest d mark _ ih =>
    let c := left ++ (Diagram.flip D) d :: right
    let old := activeDarts ((mark, c) :: faces) (pre ++ d :: post)
    let next := activeDarts faces (pre ++ right ++ left ++ post)
    have hp : old.Perm (d :: (Diagram.flip D) d :: next) := by
      rw [← Multiset.coe_eq_coe]
      have hcons (x : Fin (Diagram.darts D)) (xs : List (Fin (Diagram.darts D))) :
          ((x :: xs : List (Fin (Diagram.darts D))) : Multiset (Fin (Diagram.darts D))) =
            {x} + (xs : Multiset (Fin (Diagram.darts D))) :=
        (Multiset.singleton_add x (xs : Multiset (Fin (Diagram.darts D)))).symm
      simp only [old, next, c, activeDarts, List.map_cons, List.flatten_cons,
        ← Multiset.coe_add, hcons]
      ac_rfl
    have hndFace : c.Nodup := by
      change ((pre ++ d :: post) ++ (c ++ (faces.map Prod.snd).flatten)).Nodup at hnd
      exact (List.nodup_append'.mp (List.nodup_append'.mp hnd).2.1).1
    have hnodup : (d :: (Diagram.flip D) d :: next).Nodup := hp.nodup_iff.mp hnd
    have hpair (x : Fin (Diagram.darts D)) (hx : x ∈ next) : (Diagram.flip D) x ∈ next := by
      have hxOld : x ∈ old := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have hfOld : (Diagram.flip D) x ∈ old := hfc x hxOld
      rcases List.mem_cons.mp (hp.mem_iff.mp hfOld) with he | hr
      · have hx' : x = (Diagram.flip D) d := by simpa only [(Diagram.flip_twice D)] using congrArg (Diagram.flip D) he
        subst x
        exact ((List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 hx).elim
      · rcases List.mem_cons.mp hr with he | hr
        · have hx' : x = d := by simpa only [(Diagram.flip_twice D)] using congrArg (Diagram.flip D) he
          subst x
          exact ((List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem _ hx)).elim
        · exact hr
    have hreach : (primal D next).Reachable ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)) := by
      have hc := hcircuits (mark, c) List.mem_cons_self
      have hd : (Diagram.flip D) d ∈ c := List.mem_append_cons_self
      have hh := complementary_reachable D hc hndFace hd (selected := next) (by
        intro x hx hne
        simp only [c, List.mem_append, List.mem_cons] at hx
        simp only [next, activeDarts, List.mem_append]
        tauto)
      simpa only [(Diagram.flip_twice D)] using hh
    have hreplace (x : Fin (Diagram.darts D)) (hx : x ∈ old) :
        (primal D next).Reachable ((mapVertex D) x) ((mapVertex D) ((Diagram.flip D) x)) := by
      rcases List.mem_cons.mp (hp.mem_iff.mp hx) with h | h
      · simpa only [h] using hreach
      · rcases List.mem_cons.mp h with hf | hf
        · simpa only [hf, (Diagram.flip_twice D)] using hreach.symm
        · exact primal_dart_reachable D next hf
    have hconnNext : (primal D next).Connected := by
      letI := hconn.nonempty
      exact SimpleGraph.Connected.mk (fun u v =>
        primal_reachable_replace D hreplace (hconn u v))
    exact ih (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2 hpair
      (fun f hf => hcircuits f (List.mem_cons_of_mem _ hf)) hconnNext

private def Follows {A : Type} (D : Diagram A) :
    Fin (Diagram.vertices D).length → List (Fin (Diagram.darts D)) → Fin (Diagram.vertices D).length → Prop
  | u, [], v => u = v
  | u, d :: tail, v => u = (mapVertex D) d ∧ Follows D ((mapVertex D) ((Diagram.flip D) d)) tail v

private theorem follows_append {A : Type} (D : Diagram A)
    (left right : List (Fin (Diagram.darts D))) (u v : Fin (Diagram.vertices D).length) :
    Follows D u (left ++ right) v ↔
      ∃ w, Follows D u left w ∧ Follows D w right v := by
  induction left generalizing u with
  | nil => simp [Follows]
  | cons d tail ih =>
    simp only [List.cons_append, Follows, ih]
    aesop

private theorem follows_chain {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D))
    (tail : List (Fin (Diagram.darts D)))
    (h : (d :: tail).IsChain (fun a b => (mapVertex D) ((Diagram.flip D) a) = (mapVertex D) b)) :
    Follows D ((mapVertex D) d) (d :: tail)
      ((mapVertex D) ((Diagram.flip D) ((d :: tail).getLast (by simp)))) := by
  induction tail generalizing d with
  | nil => simp [Follows]
  | cons e tail ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
    simp only [Follows, List.getLast_cons_cons, true_and]
    exact he.symm ▸ ih e ht

theorem facial_walk {A : Type} (D : Diagram A) {l : List (Fin (Diagram.darts D))}
    (h : Circuit ((Diagram.turn D) ∘ (Diagram.flip D)) l) : ∃ u, Follows D u l u := by
  obtain ⟨d, tail, rfl⟩ := List.exists_cons_of_ne_nil h.1
  have hchain : (d :: tail).IsChain (fun a b => (mapVertex D) ((Diagram.flip D) a) = (mapVertex D) b) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hs := h.2 ⟨i, by omega⟩
    simp only [Function.comp_apply, List.get_eq_getElem,
      Nat.mod_eq_of_lt hi] at hs
    simpa only [vertex_turn] using congrArg (mapVertex D) hs
  have hi : (d :: tail).length - 1 < (d :: tail).length := by simp
  have hlast := h.2 ⟨(d :: tail).length - 1, hi⟩
  simp only [Function.comp_apply, List.get_eq_getElem,
    List.length_cons, Nat.add_sub_cancel, Nat.mod_self, List.getElem_cons_zero] at hlast
  have hlastIdx : (d :: tail).getLast (by simp) = (d :: tail)[tail.length] := by
    simpa only [List.length_cons, Nat.add_sub_cancel] using
      (List.getLast_eq_getElem (l := d :: tail) (by simp))
  rw [← hlastIdx] at hlast
  have he := congrArg (mapVertex D) hlast
  rw [vertex_turn] at he
  exact ⟨(mapVertex D) d, he ▸ follows_chain D d tail hchain⟩

theorem sweep_contour_closed {A : Type} {D : Diagram A} {faces root rest}
    (h : DartSweep D faces root rest) (hroot : ∃ u, Follows D u root u)
    (hcircuits : ∀ f ∈ faces, Circuit ((Diagram.turn D) ∘ (Diagram.flip D)) f.2) :
    ∃ u, Follows D u rest u := by
  induction h with
  | done => exact hroot
  | @glue faces pre post left right rest d mark _ ih =>
    obtain ⟨u, hu⟩ := hroot
    obtain ⟨v, hpre, hpost⟩ := (follows_append D pre (d :: post) u u).mp hu
    change v = (mapVertex D) d ∧ Follows D ((mapVertex D) ((Diagram.flip D) d)) post u at hpost
    obtain ⟨rfl, hpost⟩ := hpost
    obtain ⟨w, hw⟩ := facial_walk D (hcircuits (mark, left ++ (Diagram.flip D) d :: right) List.mem_cons_self)
    obtain ⟨z, hleft, hright⟩ := (follows_append D left ((Diagram.flip D) d :: right) w w).mp hw
    change z = (mapVertex D) ((Diagram.flip D) d) ∧ Follows D ((mapVertex D) ((Diagram.flip D) ((Diagram.flip D) d))) right w at hright
    obtain ⟨rfl, hright⟩ := hright
    rw [(Diagram.flip_twice D)] at hright
    have htail := (follows_append D left post w u).mpr
      ⟨(mapVertex D) ((Diagram.flip D) d), hleft, hpost⟩
    have hsegment := (follows_append D right (left ++ post) ((mapVertex D) d) u).mpr
      ⟨w, hright, htail⟩
    have hroot' := (follows_append D pre (right ++ (left ++ post)) u u).mpr
      ⟨(mapVertex D) d, hpre, hsegment⟩
    exact ih ⟨u, by simpa only [List.append_assoc] using hroot'⟩
      (fun f hf => hcircuits f (List.mem_cons_of_mem _ hf))
private noncomputable def edgeKey {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    Sym2 (Fin (Diagram.vertices D).length) :=
  s((mapVertex D) d, (mapVertex D) ((Diagram.flip D) d))

private theorem edgeKey_flip {A : Type} (D : Diagram A) (d : Fin (Diagram.darts D)) :
    edgeKey D ((Diagram.flip D) d) = edgeKey D d := by
  unfold edgeKey
  rw [(Diagram.flip_twice D)]
  exact Sym2.eq_swap

theorem residual_tree {A : Type} (D : Diagram A) (live : List (Fin (Diagram.darts D)))
    (hnd : live.Nodup) (hc : FlipClosed D live) (hl : live.length + 2 = 2 * (Diagram.vertices D).length)
    (hconn : (primal D live).Connected) :
    (primal D live).IsTree ∧
      (∀ d ∈ live, (mapVertex D) d ≠ (mapVertex D) ((Diagram.flip D) d)) ∧
      ∀ d ∈ live, ∀ e ∈ live, edgeKey D d = edgeKey D e → d = e ∨ d = (Diagram.flip D) e := by
  classical
  let half := live.toFinset.filter (fun d => d < (Diagram.flip D) d)
  have half_mem (d : Fin (Diagram.darts D)) : d ∈ half ↔ d ∈ live ∧ d < (Diagram.flip D) d := by
    simp [half]
  have hrep (d : Fin (Diagram.darts D)) (hd : d ∈ live) :
      ∃ e ∈ half, (e = d ∨ e = (Diagram.flip D) d) ∧ edgeKey D e = edgeKey D d := by
    rcases lt_or_gt_of_ne ((Diagram.flip_ne D) d).symm with h | h
    · exact ⟨d, (half_mem d).mpr ⟨hd, h⟩, Or.inl rfl, rfl⟩
    · exact ⟨(Diagram.flip D) d, (half_mem _).mpr ⟨hc d hd, by simpa only [(Diagram.flip_twice D)] using h⟩,
        Or.inr rfl, edgeKey_flip D d⟩
  have hsplit : live.toFinset = half ∪ half.image (Diagram.flip D) := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨e, he, rfl | rfl, _⟩ := hrep d hd
      · exact Or.inl he
      · exact Or.inr ⟨(Diagram.flip D) d, he, (Diagram.flip_twice D) d⟩
    · rintro (h | ⟨e, he, rfl⟩)
      · exact ((half_mem d).mp h).1
      · exact hc e ((half_mem e).mp he).1
  have hdisj : Disjoint half (half.image (Diagram.flip D)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
    have ha := ((half_mem e).mp he).2
    have hb := ((half_mem ((Diagram.flip D) e)).mp hd).2
    rw [(Diagram.flip_twice D)] at hb
    exact (not_lt_of_ge ha.le) hb
  have hhalf : 2 * half.card = live.length := by
    have h := List.toFinset_card_of_nodup hnd
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Diagram.flip D).injective] at h
    omega
  let g := primal D live
  have hsubset : g.edgeFinset ⊆ half.image (edgeKey D) := by
    intro e he
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
    have hu : g.Adj u v := (SimpleGraph.mem_edgeSet (G := g)).mp (SimpleGraph.mem_edgeFinset.mp he)
    obtain ⟨_, d, hd, hdv⟩ := hu
    have hkey : edgeKey D d = s(u, v) := Sym2.eq_iff.mpr hdv
    obtain ⟨rep, hrep, _, heq⟩ := hrep d hd
    exact Finset.mem_image.mpr ⟨rep, hrep, heq.trans hkey⟩
  have hle := Finset.card_mono hsubset
  have himage : (half.image (edgeKey D)).card ≤ half.card := Finset.card_image_le
  have hcardEdge : Nat.card g.edgeSet = g.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hcardVertex : Nat.card (Fin (Diagram.vertices D).length) =
      (Diagram.vertices D).length := by simp
  have hlo : (Diagram.vertices D).length ≤ g.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    change Nat.card (Fin (Diagram.vertices D).length) ≤ Nat.card g.edgeSet + 1 at h
    rwa [hcardVertex, hcardEdge] at h
  have htreeCard : g.edgeFinset.card + 1 = (Diagram.vertices D).length := by omega
  have htree : g.IsTree := by
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨hconn, ?_⟩
    rw [hcardEdge, hcardVertex]
    exact htreeCard
  have hfin : g.edgeFinset = half.image (edgeKey D) :=
    Finset.eq_of_subset_of_card_le hsubset (by omega)
  have hinj : Set.InjOn (edgeKey D) half := Finset.card_image_iff.mp (by omega)
  refine ⟨htree, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, _, his⟩ := hrep d hd
    have hmem : edgeKey D d ∈ g.edgeFinset := by
      rw [hfin, ← his]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    have hadj : g.Adj ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)) :=
      (SimpleGraph.mem_edgeSet (G := g)).mp (SimpleGraph.mem_edgeFinset.mp hmem)
    exact hadj.ne
  · intro d hd e he hde
    obtain ⟨x, hx, hxd, hxk⟩ := hrep d hd
    obtain ⟨y, hy, hye, hyk⟩ := hrep e he
    have hxy := hinj hx hy ((hxk.trans hde).trans hyk.symm)
    have eith : x = e ∨ x = (Diagram.flip D) e := hxy ▸ hye
    rcases hxd with h | h
    · exact h ▸ eith
    · rcases eith with h' | h'
      · exact Or.inr (by simpa only [(Diagram.flip_twice D)] using congrArg (Diagram.flip D) (h.symm.trans h'))
      · exact Or.inl ((Diagram.flip D).injective (h.symm.trans h'))

theorem residue_word_trivial {A : Type} (D : Diagram A) (rest : List (Fin (Diagram.darts D)))
    (hnd : rest.Nodup) (hfc : FlipClosed D rest)
    (hlen : rest.length + 2 = 2 * (Diagram.vertices D).length) (hconn : (primal D rest).Connected)
    (hclosed : ∃ u, Follows D u rest u) :
    FreeGroup.mk ((Diagram.label D) rest) = 1 := by
  classical
  let g := primal D rest
  obtain ⟨htree, hnoloop, hparallel⟩ := residual_tree D rest hnd hfc hlen hconn
  have hadj {d : Fin (Diagram.darts D)} (hd : d ∈ rest) :
      g.Adj ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)) :=
    ⟨hnoloop d hd, d, hd, Or.inl ⟨rfl, rfl⟩⟩
  have horient {u v : Fin (Diagram.vertices D).length} (h : g.Adj u v) :
      ∃ d ∈ rest, (mapVertex D) d = u ∧ (mapVertex D) ((Diagram.flip D) d) = v := by
    obtain ⟨_, d, hd, hh | hh⟩ := h
    · exact ⟨d, hd, hh⟩
    · exact ⟨(Diagram.flip D) d, hfc d hd, hh.2, by simpa only [(Diagram.flip_twice D)] using hh.1⟩
  let label (u v : Fin (Diagram.vertices D).length) : FreeGroup A :=
    if h : g.Adj u v then FreeGroup.mk [(Diagram.letter D) (horient h).choose] else 1
  have hlabel_dart {d : Fin (Diagram.darts D)} (hd : d ∈ rest) :
      label ((mapVertex D) d) ((mapVertex D) ((Diagram.flip D) d)) = FreeGroup.mk [(Diagram.letter D) d] := by
    dsimp only [label]
    rw [dif_pos (hadj hd)]
    obtain ⟨hm, hs, ht⟩ := (horient (hadj hd)).choose_spec
    have hkey : edgeKey D (horient (hadj hd)).choose = edgeKey D d :=
      Sym2.eq_iff.mpr (Or.inl ⟨hs, ht⟩)
    rcases hparallel _ hm d hd hkey with he | he
    · rw [he]
    · rw [he] at hs
      exact (hnoloop d hd hs.symm).elim
  have hsymm {u v : Fin (Diagram.vertices D).length} (h : g.Adj u v) :
      label v u = (label u v)⁻¹ := by
    obtain ⟨d, hd, rfl, rfl⟩ := horient h
    have hl := hlabel_dart (hfc d hd)
    rw [(Diagram.flip_twice D)] at hl
    rw [hl, hlabel_dart hd, (Diagram.letter_flip D), FreeGroup.inv_mk]
    rfl
  have toWalk {s t : Fin (Diagram.vertices D).length} (l : List (Fin (Diagram.darts D)))
      (hwalk : Follows D s l t) (hm : ∀ d ∈ l, d ∈ rest) :
      ∃ w : g.Walk s t, walkProduct label w = FreeGroup.mk ((Diagram.label D) l) := by
    induction l generalizing s with
    | nil =>
      change s = t at hwalk
      subst s
      exact ⟨.nil, rfl⟩
    | cons d tail ih =>
      change s = (mapVertex D) d ∧ Follows D ((mapVertex D) ((Diagram.flip D) d)) tail t at hwalk
      obtain ⟨rfl, htail⟩ := hwalk
      have hd := hm d List.mem_cons_self
      obtain ⟨w, hw⟩ := ih htail (fun e he => hm e (List.mem_cons_of_mem _ he))
      refine ⟨.cons (hadj hd) w, ?_⟩
      simp only [walkProduct, hlabel_dart hd, hw, Diagram.label, List.map_cons, FreeGroup.mul_mk]
      rfl
  obtain ⟨u, hu⟩ := hclosed
  obtain ⟨walk, hw⟩ := toWalk rest hu (fun _ h => h)
  exact hw ▸ tree_contour_product htree label (fun h => hsymm h) walk

theorem OMA.solution :
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro A D ordered rest horder h
  have hactive : (activeDarts ordered (Diagram.outside D)).Perm (List.finRange (Diagram.darts D)) :=
    (((horder.map Prod.snd).cons (Diagram.outside D)).flatten).trans (Diagram.face_partition D)
  have hn : (activeDarts ordered (Diagram.outside D)).Nodup :=
    hactive.nodup_iff.mpr (List.nodup_finRange _)
  have hflip : FlipClosed D (activeDarts ordered (Diagram.outside D)) :=
    fun d _ => hactive.mem_iff.mpr (List.mem_finRange ((Diagram.flip D) d))
  have hf : ∀ f ∈ ordered, Circuit ((Diagram.turn D) ∘ (Diagram.flip D)) f.2 := by
    intro f hf
    exact (Diagram.face_circuits D) f.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem (horder.mem_iff.mp hf)))
  letI := (primal_initial_connected D).nonempty
  have hi : (primal D (activeDarts ordered (Diagram.outside D))).Connected :=
    SimpleGraph.Connected.mk (fun u v =>
      primal_reachable_replace D (fun d _ =>
        primal_dart_reachable D _ (hactive.mem_iff.mpr (List.mem_finRange d)))
        (primal_initial_connected D u v))
  obtain ⟨hnd, hrflip, hconn⟩ := sweep_preserves_connectivity h hn hflip hf hi
  have hclosed := sweep_contour_closed h (facial_walk D ((Diagram.face_circuits D) _ List.mem_cons_self)) hf
  exact residue_word_trivial D rest hnd hrflip (residual_length horder h) hconn hclosed
