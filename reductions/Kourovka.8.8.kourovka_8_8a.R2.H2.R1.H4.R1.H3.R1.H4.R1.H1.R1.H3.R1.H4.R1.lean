import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
The word filling is transported to a minimal planar map. A dual sweep gives
the face words with their orientations. The endpoint estimate on the map
then gives the required connectors on the original word.
-/

open private SignedWord invWord cyclicWords RelativeQuasigeodesic SmallCancellation from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private HalfGeodesic from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
open private evalG relDist Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private shortWords shortNulls Fills fillsElement StablePaths LongPolygon from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1 (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (eval_append eval_inv relDist_le_word relDist_symm fills_of_eval_eq)

-- Credit: @bigdegenenergy

open scoped BigOperators

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1

/-- A nonempty cyclic list in the order of a given permutation. -/
private def Circuit {D : Type} (f : D → D) (c : List D) : Prop :=
  c ≠ [] ∧ ∀ i : Fin c.length,
    f (c.get i) = c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A connected genus-zero map with a distinguished exterior face.
A dart is an oriented edge incidence. The face successor first reverses the
dart, then turns around its new initial vertex. The exterior list has a fixed
starting dart, so exterior subwords cannot cross the chosen boundary cut. -/
private structure Diagram (A : Type) where
  darts : ℕ
  flip : Equiv.Perm (Fin darts)
  turn : Equiv.Perm (Fin darts)
  letter : Fin darts → A × Bool
  vertices : List (List (Fin darts))
  outside : List (Fin darts)
  inside : List (Bool × List (Fin darts))
  flip_twice : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  letter_flip : ∀ d, letter (flip d) = ((letter d).1, !(letter d).2)
  vertex_partition : vertices.flatten.Perm (List.finRange darts)
  face_partition : (outside :: inside.map Prod.snd).flatten.Perm (List.finRange darts)
  vertex_circuits : ∀ c ∈ vertices, Circuit turn c
  face_circuits : ∀ c ∈ outside :: inside.map Prod.snd, Circuit (turn ∘ flip) c
  connected : ∀ d e, Relation.ReflTransGen (fun x y => y = turn x ∨ y = flip x) d e
  euler : 2 * (vertices.length + inside.length) = darts + 2

private theorem circuit_mem_step {D : Type} {f : D → D} {c : List D}
    (hc : Circuit f c) {d : D} (hd : d ∈ c) : f d ∈ c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  rw [hc.2 i]
  exact List.mem_iff_get.mpr ⟨_, rfl⟩

/-- Any nontrivial partition of the facial cycles has an edge across the
partition in the dual graph. This applies to the set of faces already swept
and the faces that remain. -/
theorem dual_cut {A : Type} (D : Diagram A) {swept pending : List (List (Fin D.darts))}
    (hp : (swept ++ pending).Perm (D.outside :: D.inside.map Prod.snd))
    (hs : swept ≠ []) (ht : pending ≠ []) :
    ∃ d ∈ swept.flatten, D.flip d ∈ pending.flatten := by
  classical
  have hparts := hp.flatten.trans D.face_partition
  rw [List.flatten_append] at hparts
  have hnd := hparts.nodup_iff.mpr (List.nodup_finRange _)
  have mem_or (d : Fin D.darts) : d ∈ swept.flatten ∨ d ∈ pending.flatten :=
    List.mem_append.mp (hparts.mem_iff.mpr (List.mem_finRange d))
  have face_step {d} (hd : d ∈ swept.flatten) : D.turn (D.flip d) ∈ swept.flatten := by
    obtain ⟨face, hf, hdf⟩ := List.mem_flatten.mp hd
    have hc := D.face_circuits face (hp.mem_iff.mp (List.mem_append_left _ hf))
    exact List.mem_flatten.mpr ⟨face, hf, circuit_mem_step hc hdf⟩
  by_contra! hbad
  have hflip {d} (hd : d ∈ swept.flatten) : D.flip d ∈ swept.flatten :=
    (mem_or (D.flip d)).resolve_right (hbad d hd)
  have hturn {d} (hd : d ∈ swept.flatten) : D.turn d ∈ swept.flatten := by
    simpa only [D.flip_twice] using face_step (hflip hd)
  obtain ⟨face, hf⟩ := List.exists_mem_of_ne_nil swept hs
  have hc := D.face_circuits face (hp.mem_iff.mp (List.mem_append_left _ hf))
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil face hc.1
  have hswept : d ∈ swept.flatten := List.mem_flatten.mpr ⟨face, hf, hd⟩
  have hall (e : Fin D.darts) : e ∈ swept.flatten := by
    induction D.connected d e with
    | refl => exact hswept
    | tail _ hstep ih =>
      rcases hstep with h | h
      · exact h ▸ hturn ih
      · exact h ▸ hflip ih
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil pending ht
  have hcf := D.face_circuits f (hp.mem_iff.mp (List.mem_append_right _ hf))
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil f hcf.1
  exact List.disjoint_left.mp hnd.disjoint (hall e) (List.mem_flatten.mpr ⟨f, hf, he⟩)

/-- When there is just one face, Euler's formula forces a vertex of degree
one. Its two incident exterior darts are consecutive in cyclic order. -/
theorem leaf_dart {A : Type} (D : Diagram A) (h : D.inside = []) :
    ∃ d, D.turn d = d := by
  classical
  by_contra! hbad
  have hlen : ∀ c ∈ D.vertices, 2 ≤ c.length := by
    intro c hc
    have hcv := D.vertex_circuits c hc
    have hpos : 0 < c.length := List.length_pos_iff.mpr hcv.1
    by_contra! hn
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (show c.length = 1 by omega)
    exact hbad d (by simpa using hcv.2 ⟨0, by simp⟩)
  have aux (v : List (List (Fin D.darts))) :
      (∀ c ∈ v, 2 ≤ c.length) → 2 * v.length ≤ v.flatten.length := by
    induction v with
    | nil => simp
    | cons c v ih =>
      intro hv
      have hc := hv c List.mem_cons_self
      have hv' := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  have hdegs := aux D.vertices hlen
  have hparts := D.vertex_partition.length_eq
  have he := D.euler
  simp only [List.length_finRange] at hparts
  simp only [h, List.length_nil, Nat.add_zero] at he
  omega

private def Diagram.label {A : Type} (D : Diagram A) (c : List (Fin D.darts)) : SignedWord A :=
  c.map D.letter

private def Diagram.faces {A : Type} (D : Diagram A) : List (Bool × SignedWord A) :=
  D.inside.map fun c => (c.1, D.label c.2)

private def Diagram.cost {A : Type} (D : Diagram A) : ℕ :=
  D.faces.countP Prod.fst

private def FaceAllowed {A G : Type} [Group G] (X : A → G) (r : SignedWord A)
    (face : Bool × SignedWord A) : Prop :=
  if face.1 then face.2 ∈ cyclicWords r else evalG X face.2 = 1

private def Fits {A G : Type} [Group G] (X : A → G) (r l : SignedWord A)
    (D : Diagram A) : Prop :=
  D.label D.outside = l ∧ ∀ face ∈ D.faces, FaceAllowed X r face

private abbrev FaceTerm (A : Type) := SignedWord A × (Bool × SignedWord A)

private def faceFactor {A : Type} (t : FaceTerm A) : FreeGroup A :=
  FreeGroup.mk t.1 * (FreeGroup.mk t.2.2)⁻¹ * (FreeGroup.mk t.1)⁻¹

/-- Peel the faces along a tree in the dual graph. In a gluing step the
exterior dart and the reversed dart on the new face disappear. The new
contour traverses the remaining darts of the new face in cyclic order. -/
private inductive Sweep {A : Type} : List (Bool × SignedWord A) → SignedWord A → Prop
  | done {w} : FreeGroup.mk w = 1 → Sweep [] w
  | glue {faces pre post left right} (a : A × Bool) (mark : Bool) :
      Sweep faces (pre ++ right ++ left ++ post) →
      Sweep ((mark, left ++ [(a.1, !a.2)] ++ right) :: faces) (pre ++ [a] ++ post)

private theorem glue_face_word {A : Type} (pre post left right : SignedWord A)
    (a : A × Bool) (mark : Bool) :
    FreeGroup.mk (pre ++ [a] ++ post) =
      faceFactor (pre ++ FreeGroup.invRev (left ++ [(a.1, !a.2)]),
        mark, left ++ [(a.1, !a.2)] ++ right) *
        FreeGroup.mk (pre ++ right ++ left ++ post) := by
  have hs : FreeGroup.mk [(a.1, !a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk]
    rfl
  simp only [faceFactor, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hs]
  group

private theorem equation_of_sweep {A : Type} {faces : List (Bool × SignedWord A)}
    {l : SignedWord A} (h : Sweep faces l) :
    ∃ terms : List (FaceTerm A), terms.map Prod.snd = faces ∧
      FreeGroup.mk l = (terms.map faceFactor).prod := by
  induction h with
  | done hw => exact ⟨[], rfl, hw⟩
  | @glue faces pre post left right a mark _ ih =>
    obtain ⟨terms, hfaces, hprod⟩ := ih
    let term : FaceTerm A := (pre ++ FreeGroup.invRev (left ++ [(a.1, !a.2)]),
      mark, left ++ [(a.1, !a.2)] ++ right)
    refine ⟨term :: terms, by simp [term, hfaces], ?_⟩
    rw [List.map_cons, List.prod_cons, ← hprod]
    exact glue_face_word pre post left right a mark

/-- Multiply the oriented edge labels of a walk. -/
private def walkProduct {V K : Type} [Group K] {T : SimpleGraph V}
    (label : V → V → K) {a b : V} (p : T.Walk a b) : K :=
  match p with
  | .nil => 1
  | .cons (u := a) (v := c) _ q => label a c * walkProduct label q

private theorem walkProduct_concat {V K : Type} [Group K] {T : SimpleGraph V}
    (label : V → V → K) {a b c : V} (p : T.Walk a b) (h : T.Adj b c) :
    walkProduct label (p.concat h) = walkProduct label p * label b c := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat, walkProduct]
  | @cons u v w _ p ih =>
    change label u v * walkProduct label (p.concat h) =
      (label u v * walkProduct label p) * label w c
    rw [ih, mul_assoc]

/-- The final contour of a dual sweep has trivial label product once its
remaining paired darts have been identified with the edges of a tree. -/
theorem tree_contour_product {V K : Type} [Group K] {T : SimpleGraph V}
    (hT : T.IsTree) (label : V → V → K)
    (hlabel : ∀ {u v}, T.Adj u v → label v u = (label u v)⁻¹)
    {root : V} (p : T.Walk root root) : walkProduct label p = 1 := by
  classical
  let q (v : V) : T.Walk root v := (hT.existsUnique_path root v).exists.choose
  have hq (v : V) : (q v).IsPath := (hT.existsUnique_path root v).exists.choose_spec
  let potential (v : V) := walkProduct label (q v)
  have hedge {a b : V} (hab : T.Adj a b) :
      label a b = (potential a)⁻¹ * potential b := by
    change label a b = (walkProduct label (q a))⁻¹ * walkProduct label (q b)
    by_cases ha : a ∈ (q b).support
    · rw [hT.isAcyclic.path_concat (hq a) (hq b) hab ha, walkProduct_concat]
      group
    · have hb := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hq a) (hq b) hab ha
      rw [hT.isAcyclic.path_concat (hq b) (hq a) hab.symm hb, walkProduct_concat, hlabel hab]
      group
  have hwalk {a b : V} (w : T.Walk a b) :
      walkProduct label w = (potential a)⁻¹ * potential b := by
    induction w with
    | nil => simp [walkProduct]
    | cons h _ ih =>
      simp only [walkProduct, ih, hedge h]
      group
  simpa using hwalk p

/-- Uniform face perimeters make it sufficient to count internal contacts.
Each contributes two arcs, and each arc has length less than one 256th of
the perimeter. -/
theorem bound_inner_arcs (n perimeter : ℕ) (contacts : List (ℕ × ℕ))
    (hcount : contacts.length ≤ 5 * n)
    (hlen : ∀ p ∈ contacts, 256 * p.1 < perimeter ∧ 256 * p.2 < perimeter) :
    256 * (contacts.map fun p => p.1 + p.2).sum ≤ 10 * n * perimeter := by
  have aux (l : List (ℕ × ℕ)) :
      (∀ p ∈ l, 256 * p.1 < perimeter ∧ 256 * p.2 < perimeter) →
      256 * (l.map fun p => p.1 + p.2).sum ≤ l.length * (2 * perimeter) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hall
      obtain ⟨hp, hp'⟩ := hall p List.mem_cons_self
      have htail := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.mul_add]
      omega
  calc
    _ ≤ contacts.length * (2 * perimeter) := aux contacts hlen
    _ ≤ (5 * n) * (2 * perimeter) := Nat.mul_le_mul_right _ hcount
    _ = 10 * n * perimeter := by ring

/-- Osin's perimeter averaging step with piece ratio one over 256.
The loss of ten parts from internal contacts and one part from unpaired arcs
leaves a face with exterior coverage strictly above 245 parts. -/
theorem exterior_averaging (n perimeter : ℕ) (outer inner unpaired : Fin n → ℕ)
    (hparts : ∀ i, outer i + inner i + unpaired i = perimeter)
    (hi : 256 * (∑ i, inner i) ≤ 10 * n * perimeter)
    (hu : 256 * (∑ i, unpaired i) < n * perimeter) :
    ∃ i, 245 * perimeter < 256 * outer i := by
  classical
  by_contra! hbad
  have hf : 256 * (∑ i, outer i) ≤ 245 * n * perimeter := by
    calc
      _ = ∑ i, 256 * outer i := Finset.mul_sum ..
      _ ≤ ∑ _i : Fin n, 245 * perimeter := Finset.sum_le_sum (fun i _ => hbad i)
      _ = _ := by simp; ring
  have hsum : (∑ i, outer i) + (∑ i, inner i) + (∑ i, unpaired i) = n * perimeter := by
    calc
      _ = ∑ i, (outer i + inner i + unpaired i) := by simp only [Finset.sum_add_distrib]
      _ = ∑ _i : Fin n, perimeter := Finset.sum_congr rfl (fun i _ => hparts i)
      _ = _ := by simp
  have hscaled := congrArg (256 * ·) hsum
  simp only [Nat.mul_add] at hscaled
  rw [show 256 * (n * perimeter) = 245 * n * perimeter + 10 * n * perimeter +
      n * perimeter by ring] at hscaled
  omega

/-- The sweep records the two deleted darts at each step and the final
contour. A face can be attached at any paired dart in the current contour. -/
private inductive DartSweep {A : Type} (D : Diagram A) :
    List (Bool × List (Fin D.darts)) → List (Fin D.darts) → List (Fin D.darts) → Prop
  | done (w) : DartSweep D [] w w
  | glue {faces pre post left right rest} (d : Fin D.darts) (mark : Bool) :
      DartSweep D faces (pre ++ right ++ left ++ post) rest →
      DartSweep D ((mark, left ++ D.flip d :: right) :: faces) (pre ++ d :: post) rest

/-- Crossing the dual cut always finds a dart still present on the current
contour. Removed darts have both incident faces on the swept side. -/
private theorem build_sweep {A : Type} (D : Diagram A)
    (swept : List (List (Fin D.darts))) (pending : List (Bool × List (Fin D.darts)))
    (root : List (Fin D.darts))
    (hparts : (swept ++ pending.map Prod.snd).Perm (D.outside :: D.inside.map Prod.snd))
    (hs : swept ≠ [])
    (hroot : ∀ d ∈ root, d ∈ swept.flatten)
    (hremoved : ∀ d ∈ swept.flatten, d ∉ root → D.flip d ∈ swept.flatten) :
    ∃ ordered rest, ordered.Perm pending ∧ DartSweep D ordered root rest := by
  classical
  by_cases hp : pending = []
  · subst pending
    exact ⟨[], root, List.Perm.refl _, DartSweep.done root⟩
  obtain ⟨d, hd, hflip⟩ := dual_cut D hparts hs (by simpa using hp)
  have hn := (hparts.flatten.trans D.face_partition).nodup_iff.mpr (List.nodup_finRange _)
  rw [List.flatten_append] at hn
  have hdroot : d ∈ root := by
    by_contra h
    exact List.disjoint_left.mp hn.disjoint (hremoved d hd h) hflip
  obtain ⟨f, hf, hdf⟩ := List.mem_flatten.mp hflip
  obtain ⟨face, hface, rfl⟩ := List.mem_map.mp hf
  obtain ⟨xs, ys, hpending, _⟩ := List.eq_append_cons_of_mem hface
  obtain ⟨pre, post, hrootEq, _⟩ := List.eq_append_cons_of_mem hdroot
  obtain ⟨left, right, hfaceEq, _⟩ := List.eq_append_cons_of_mem hdf
  have horder : (face :: (xs ++ ys)).Perm pending := by
    rw [hpending]
    exact List.perm_middle.symm
  have hparts' : ((face.2 :: swept) ++ (xs ++ ys).map Prod.snd).Perm
      (D.outside :: D.inside.map Prod.snd) := by
    have hm : (face.2 :: (xs ++ ys).map Prod.snd).Perm (pending.map Prod.snd) :=
      horder.map Prod.snd
    exact List.perm_middle.symm.trans ((hm.append_left swept).trans hparts)
  have hroot' : ∀ x ∈ pre ++ right ++ left ++ post, x ∈ (face.2 :: swept).flatten := by
    intro x hx
    simp only [List.mem_append, List.flatten_cons, hfaceEq, List.mem_cons] at hx ⊢
    have ha (h : x ∈ pre ∨ x ∈ post) : x ∈ swept.flatten := by
      apply hroot
      rw [hrootEq]
      simp only [List.mem_append, List.mem_cons]
      tauto
    tauto
  have hremoved' : ∀ x ∈ (face.2 :: swept).flatten,
      x ∉ pre ++ right ++ left ++ post → D.flip x ∈ (face.2 :: swept).flatten := by
    intro x hmem hnot
    simp only [List.mem_append, List.flatten_cons, hfaceEq, List.mem_cons] at hmem hnot ⊢
    by_cases hx : x = d
    · subst x
      tauto
    by_cases hfx : x = D.flip d
    · subst x
      rw [D.flip_twice]
      tauto
    have hx' : x ∈ swept.flatten := by tauto
    have hn' : x ∉ root := by
      rw [hrootEq]
      simp only [List.mem_append, List.mem_cons]
      tauto
    exact Or.inr (hremoved x hx' hn')
  obtain ⟨ordered, rest, hord, htrace⟩ :=
    build_sweep D (face.2 :: swept) (xs ++ ys) (pre ++ right ++ left ++ post)
      hparts' (by simp) hroot' hremoved'
  have hg := DartSweep.glue d face.1 htrace
  rw [← hrootEq, ← hfaceEq] at hg
  exact ⟨face :: ordered, rest, (hord.cons _).trans horder, by simpa using hg⟩
termination_by pending.length
decreasing_by
  rw [hpending]
  simp

private theorem word_sweep_of_trace {A : Type} {D : Diagram A}
    {faces : List (Bool × List (Fin D.darts))} {root rest : List (Fin D.darts)}
    (h : DartSweep D faces root rest) (hrest : FreeGroup.mk (D.label rest) = 1) :
    Sweep (faces.map fun f => (f.1, D.label f.2)) (D.label root) := by
  induction h with
  | done w => exact Sweep.done hrest
  | @glue faces pre post left right rest d mark _ ih =>
    have hword : D.label (pre ++ right ++ left ++ post) =
        D.label pre ++ D.label right ++ D.label left ++ D.label post := by
      simp [Diagram.label]
    have ih' := ih hrest
    rw [hword] at ih'
    simpa [Diagram.label, D.letter_flip, List.append_assoc] using Sweep.glue (D.letter d) mark ih'

private theorem sweep_length {A : Type} {D : Diagram A} {faces root rest}
    (h : DartSweep D faces root rest) :
    rest.length + 2 * faces.length = root.length + (faces.map fun f => f.2.length).sum := by
  induction h with
  | done => simp
  | glue _ _ _ ih =>
    simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Deleting a dual edge removes two darts from the final contour. Euler's
identity leaves twice as many darts as the vertex count minus one. -/
theorem residual_length {A : Type} {D : Diagram A} {ordered rest}
    (hp : ordered.Perm D.inside) (h : DartSweep D ordered D.outside rest) :
    rest.length + 2 = 2 * D.vertices.length := by
  have htrace := sweep_length h
  have hfaces := D.face_partition.length_eq
  simp only [List.flatten_cons, List.length_append, List.length_finRange,
    List.length_flatten, List.map_map] at hfaces
  rw [hp.length_eq, (hp.map (fun f => f.2.length)).sum_eq] at htrace
  change D.outside.length + (D.inside.map fun f => f.2.length).sum = D.darts at hfaces
  have he := D.euler
  omega

/-- Prefix evaluation interprets a word as a discrete path. The word-level
quasigeodesic bound gives the exact path inequalities used by stability. -/
theorem quasi_prefix_bounds {A G : Type} [Group G] (X : A → G)
    (hs : Function.Surjective (evalG X)) (w : SignedWord A) (start : G)
    (hw : ∀ u v z q, w = u ++ v ++ z → evalG X v = evalG X q →
      v.length ≤ 3 * (q.length + 2)) :
    ∀ i j, i ≤ w.length → j ≤ w.length →
      let d := relDist X (start * evalG X (w.take i)) (start * evalG X (w.take j))
      d ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) ∧
        Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ 3 * (d + 2) := by
  have hforward (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length) :
      let d := relDist X (start * evalG X (w.take i)) (start * evalG X (w.take j))
      d ≤ j - i ∧ j - i ≤ 3 * (d + 2) := by
    let mid := (w.drop i).take (j - i)
    have hlen : mid.length = j - i := by
      simp only [mid, List.length_take, List.length_drop]
      omega
    have hpre : w.take i ++ mid = w.take j := by
      dsimp only [mid]
      rw [← List.take_add, Nat.add_sub_of_le hij]
    have hsplit : w = w.take i ++ mid ++ w.drop j := by
      rw [hpre, List.take_append_drop]
    have hcomp : start * evalG X (w.take i) * evalG X mid = start * evalG X (w.take j) := by
      rw [mul_assoc, ← eval_append, hpre]
    obtain ⟨q, hqLen, hqEval⟩ := relDist_exists_word X hs
      (start * evalG X (w.take i)) (start * evalG X (w.take j))
    have hsame : evalG X mid = evalG X q := mul_left_cancel (hcomp.trans hqEval.symm)
    refine ⟨?_, ?_⟩
    · simpa only [hlen] using relDist_le_word X mid hcomp
    · have hb := hw (w.take i) mid (w.drop j) q hsplit hsame
      simpa only [hlen, hqLen] using hb
  intro i j hi hj
  dsimp only
  rcases le_total i j with hij | hji
  · have hgap : Int.natAbs ((i : ℤ) - (j : ℤ)) = j - i := by omega
    rw [hgap]
    exact hforward i j hij hj
  · have hgap : Int.natAbs ((i : ℤ) - (j : ℤ)) = i - j := by omega
    rw [hgap, relDist_symm X hs]
    exact hforward j i hji hi

/-- A contiguity arc opposite a short side is short even when the relator
is only quasigeodesic. The two connectors and the opposite side give the
three contributions to the comparison word. -/
theorem short_contact {A G : Type} [Group G] {X : A → G}
    {r s arc rem a b q : SignedWord A} {ε : ℕ}
    (h : RelativeQuasigeodesic (evalG X) r) (hs : s ∈ cyclicWords r)
    (hdecomp : s = arc ++ rem)
    (heq : evalG X arc = evalG X (a ++ q ++ b))
    (ha : a.length ≤ ε) (hb : b.length ≤ ε) (hq : q.length ≤ ε)
    (hper : 512 * (3 * (3 * ε + 2)) < s.length) :
    512 * arc.length < s.length := by
  have hbound := h s hs [] arc rem (a ++ q ++ b) (by simpa using hdecomp) heq
  simp only [List.length_append] at hbound
  omega

/-- Realize a nonempty word filling as a planar map. A fold may discard cells
from a component that no longer meets the exterior, so only an upper bound
on the marked face count is needed. -/
def H1 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (B : ℕ) (r l : SignedWord A) (n : ℕ),
    l ≠ [] → Fills (shortWords X B) {r} l n →
    ∃ D : Diagram A, Fits X r l D ∧ D.cost ≤ n

/-- The remaining primal edges of a complete dual sweep form a tree.
Deleting a paired dart leaves the complementary walk on the next face,
so the remaining primal edges are still connected. The Euler count then
rules out loops and parallel edges. Tree contour evaluation gives the
claimed identity. -/
def H2 : Prop :=
  ∀ (A : Type) (D : Diagram A) (ordered : List (Bool × List (Fin D.darts)))
    (rest : List (Fin D.darts)), ordered.Perm D.inside →
      DartSweep D ordered D.outside rest → FreeGroup.mk (D.label rest) = 1

/-- The geometric estimate on a reduced planar map. This is the one-section
case of Osin 2010, Lemma 9.7. The exterior has a linear order fixed by its
based contour. O-equivalent replacement of old cells preserves that order. -/
def H3 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G),
    Function.Surjective (evalG X) → Thin X → StablePaths X → LongPolygon X →
    ∃ ε ρ : ℕ, ∀ (r : SignedWord A), SmallCancellation (evalG X) 255 ε ρ r →
      ∀ (l : SignedWord A) (D : Diagram A),
        HalfGeodesic (evalG X) l → Fits X r l D → 0 < D.cost →
        (∀ E : Diagram A, Fits X r l E → D.cost ≤ E.cost) →
        ∃ (pre front rest s arc rem : SignedWord A) (v : G),
          l = pre ++ front ++ rest ∧ s ∈ cyclicWords r ∧ s = arc ++ rem ∧
          256 * rem.length < 13 * s.length ∧
          relDist X (evalG X pre) v ≤ ε ∧
          relDist X (v * evalG X arc) (evalG X pre * evalG X front) ≤ ε

/-- Assemble a word filling from the oriented face words of a planar map.
Its cost counts the marked faces, including faces met with inverse orientation. -/
def H4 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (B : ℕ) (r l : SignedWord A)
    (terms : List (FaceTerm A)),
    (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B) →
    (∀ t ∈ terms, FaceAllowed X r t.2) →
    FreeGroup.mk l = (terms.map faceFactor).prod →
    Fills (shortWords X B) {r} l (terms.countP fun t => t.2.1)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
  classical
  intro h₁ h₂ h₃ h₄ A G inst X B hsurj ht hstable hpoly hker
  obtain ⟨ε, ρ, hgeo⟩ := h₃ A G X hsurj ht hstable hpoly
  refine ⟨ε, ρ, fun r hr l n hl hn hfill hmin => ?_⟩
  have hlne : l ≠ [] := by
    intro he
    subst l
    have hf : Fills (shortWords X B) {r} [] 0 := Fills.empty
    have hh := hmin [] 0 rfl hf
    omega
  obtain ⟨D, hD, hcost⟩ := h₁ A G X B r l n hlne hfill
  have lower (E : Diagram A) (hE : Fits X r l E) : n ≤ E.cost := by
    obtain ⟨ordered, rest, hordered, htrace⟩ :=
      build_sweep E [E.outside] E.inside E.outside (by simp) (by simp)
        (by simp) (by intro d hd hn; exact (hn (by simpa using hd)).elim)
    have hsweep := word_sweep_of_trace htrace (h₂ A E ordered rest hordered htrace)
    obtain ⟨terms, hfaces, hprod⟩ := equation_of_sweep hsweep
    have hperm : (terms.map Prod.snd).Perm E.faces := by
      rw [hfaces]
      exact hordered.map (fun f => (f.1, E.label f.2))
    have hall : ∀ t ∈ terms, FaceAllowed X r t.2 := by
      intro t ht'
      exact hE.2 _ (hperm.mem_iff.mp (List.mem_map_of_mem ht'))
    rw [hE.1] at hprod
    have hw := h₄ A G X B r l terms hker hall hprod
    have hcount := hperm.countP_eq Prod.fst
    simp only [List.countP_map] at hcount
    change terms.countP (fun t => t.2.1) = E.cost at hcount
    rw [hcount] at hw
    exact hmin l E.cost rfl hw
  have heq : D.cost = n := le_antisymm hcost (lower D hD)
  obtain ⟨pre, front, rest, s, arc, rem, v, he, hs, har, hrem, ha, hb⟩ :=
    hgeo r hr l D hl hD (by omega) (fun E hE => hcost.trans (lower E hE))
  obtain ⟨a, haLen, haEval⟩ := relDist_exists_word X hsurj (evalG X pre) v
  obtain ⟨b, hbLen, hbEval⟩ :=
    relDist_exists_word X hsurj (v * evalG X arc) (evalG X pre * evalG X front)
  refine ⟨pre, front, rest, s, arc, rem, a, b, he, hs, har, hrem,
    haLen.le.trans ha, hbLen.le.trans hb, ?_⟩
  have hf : evalG X a * evalG X arc * evalG X b = evalG X front := by
    apply mul_left_cancel (a := evalG X pre)
    rw [← mul_assoc, ← mul_assoc, haEval, hbEval]
  simp only [eval_append, eval_inv]
  rw [hf, mul_inv_cancel]

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
