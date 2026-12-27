import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Join two based planar diagrams at the initial exterior vertices. -/

-- Credit: @bigdegenenergy

open private Circuit Diagram Diagram.mk Diagram.darts Diagram.flip Diagram.turn Diagram.letter Diagram.vertices Diagram.outside Diagram.inside Diagram.flip_twice Diagram.flip_ne Diagram.letter_flip Diagram.vertex_partition Diagram.face_partition Diagram.vertex_circuits Diagram.face_circuits Diagram.connected Diagram.euler Diagram.label Diagram.faces Diagram.cost from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open private circuit_rotate Realized from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1 (H2)

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

private theorem circuit_iff_chain {V : Type} {f : V → V} {c : List V} :
    Circuit f c ↔ ∃ hn : c ≠ [], c.IsChain (fun x y => f x = y) ∧
      f (c.getLast hn) = c.head hn := by
  constructor
  · intro hc
    refine ⟨hc.1, List.isChain_iff_getElem.mpr ?_, ?_⟩
    · intro i hi
      simpa [List.get_eq_getElem, Nat.mod_eq_of_lt hi] using
        hc.2 ⟨i, by omega⟩
    · have hp : 0 < c.length := List.length_pos_iff.mpr hc.1
      have hmod : ((c.length - 1) + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simpa [List.get_eq_getElem, List.getLast_eq_getElem, List.head_eq_getElem, hmod] using
        hc.2 ⟨c.length - 1, by omega⟩
  · rintro ⟨hn, hc, hend⟩
    refine ⟨hn, fun i => ?_⟩
    by_cases hi : i.val + 1 < c.length
    · simpa [List.get_eq_getElem, Nat.mod_eq_of_lt hi] using
        List.isChain_iff_getElem.mp hc i.val hi
    · have hi' : i.val + 1 = c.length := by omega
      have hm : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have he : i.val = c.length - 1 := by omega
      simpa only [List.get_eq_getElem, List.getLast_eq_getElem, List.head_eq_getElem, hm, he] using hend

private theorem circuit_map {V W : Type} {f : V → V} {g : W → W} {c : List V}
    (h : Circuit f c) (e : V → W) (he : ∀ x, g (e x) = e (f x)) :
    Circuit g (c.map e) := by
  obtain ⟨hn, hc, hh⟩ := circuit_iff_chain.mp h
  apply circuit_iff_chain.mpr
  refine ⟨by simpa using hn, List.isChain_map_of_isChain e ?_ hc, ?_⟩
  · intro a b hab
    rw [he, hab]
  · simpa [he, hh]

private theorem circuit_congr_on {V : Type} {f g : V → V} {c : List V}
    (h : Circuit f c) (he : ∀ x ∈ c, f x = g x) : Circuit g c := by
  refine ⟨h.1, fun i => ?_⟩
  rw [← he _ (List.mem_iff_get.mpr ⟨i, rfl⟩), h.2]

private theorem circuit_closed {V : Type} {f : V → V} {c : List V}
    (h : Circuit f c) {x : V} (hx : x ∈ c) : f x ∈ c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  rw [h.2]
  exact List.mem_iff_get.mpr ⟨_, rfl⟩

private theorem circuit_route {V : Type} {f : V → V} {r : V → V → Prop}
    (hf : ∀ x, r x (f x)) {c : List V} (hc : Circuit f c)
    {x y : V} (hx : x ∈ c) (hy : y ∈ c) : Relation.ReflTransGen r x y := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
  have hrot := circuit_rotate hc i.val
  obtain ⟨hn, hh, _⟩ := circuit_iff_chain.mp hrot
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_rotate.mpr hy : y ∈ c.rotate i.val)
  have hhead : (c.rotate i.val).head hn = x := by
    rw [List.head_eq_getElem]
    simpa [List.get_eq_getElem, Nat.mod_eq_of_lt i.isLt] using hi
  have route (m : ℕ) (hm : m < (c.rotate i.val).length) :
      Relation.ReflTransGen r x (c.rotate i.val)[m] := by
    induction m with
    | zero =>
      rw [← List.head_eq_getElem hn, hhead]
    | succ m ih =>
      have he := List.isChain_iff_getElem.mp hh m hm
      rw [← he]
      exact (ih (by omega)).tail (hf _)
  simpa only [← hj, List.get_eq_getElem] using route j.val j.isLt

private theorem chain_swap {V : Type} [DecidableEq V] {f : V → V} {a b : V}
    {t : List V} (hn : (a :: t).Nodup) (hb : b ∉ a :: t)
    (hc : (a :: t).IsChain (fun x y => f x = y)) :
      (a :: t).IsChain (fun x y => Equiv.swap a b (f x) = y) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rw [List.isChain_iff_getElem.mp hc i hi]
  apply Equiv.swap_apply_of_ne_of_ne
  · rw [List.getElem_cons_succ]
    exact fun he => (List.nodup_cons.mp hn).1 (he ▸ List.getElem_mem (l := t) _)
  · exact fun he => hb (he ▸ List.getElem_mem (l := a :: t) _)

private theorem stitch {V : Type} [DecidableEq V] {f : V → V} {a b : V} {s t : List V}
    (hs : Circuit f (a :: s)) (ht : Circuit f (b :: t))
    (hn : ((a :: s) ++ (b :: t)).Nodup) :
    Circuit (Equiv.swap a b ∘ f) ((a :: s) ++ (b :: t)) := by
  obtain ⟨hsa, hsc, hsend⟩ := circuit_iff_chain.mp hs
  obtain ⟨hta, htc, htend⟩ := circuit_iff_chain.mp ht
  have hsend' : f ((a :: s).getLast hsa) = a := hsend
  have htend' : f ((b :: t).getLast hta) = b := htend
  obtain ⟨hns, hnt, hd⟩ := List.nodup_append'.mp hn
  have hb : b ∉ a :: s := fun hb => hd hb List.mem_cons_self
  have ha : a ∉ b :: t := hd List.mem_cons_self
  apply circuit_iff_chain.mpr
  refine ⟨by simp, ?_, ?_⟩
  · apply (chain_swap hns hb hsc).append
    · simpa only [Equiv.swap_comm b a] using chain_swap hnt ha htc
    · intro x hx y hy
      have hxe : (a :: s).getLast hsa = x := by
        simpa [List.getLast?_eq_getLast_of_ne_nil hsa] using hx
      have hye : b = y := by simpa using hy
      rw [← hxe, ← hye, hsend', Equiv.swap_apply_left]
  · have he : ((a :: s) ++ (b :: t)).getLast (by simp) = (b :: t).getLast hta :=
      List.getLast_append_of_ne_nil _ hta
    change Equiv.swap a b (f (((a :: s) ++ (b :: t)).getLast _)) = a
    rw [he, htend', Equiv.swap_apply_right]

private theorem stitch_keep {V : Type} [DecidableEq V] {f : V → V} {a b : V} {c : List V}
    (hc : Circuit f c) (ha : a ∉ c) (hb : b ∉ c) :
    Circuit (Equiv.swap a b ∘ f) c :=
  circuit_congr_on hc (fun x hx => by
    have hf := circuit_closed hc hx
    change f x = Equiv.swap a b (f x)
    have hfa : f x ≠ a := fun h => ha (h ▸ hf)
    have hfb : f x ≠ b := fun h => hb (h ▸ hf)
    rw [Equiv.swap_apply_of_ne_of_ne hfa hfb])
private theorem expose_vertex {V : Type} {f : V → V} (v : List (List V))
    (hc : ∀ c ∈ v, Circuit f c) {a : V} (ha : a ∈ v.flatten) :
    ∃ t rest, ((a :: t) :: rest).flatten.Perm v.flatten ∧
      Circuit f (a :: t) ∧ rest.length + 1 = v.length ∧ ∀ c ∈ rest, c ∈ v := by
  obtain ⟨c, hcv, hac⟩ := List.mem_flatten.mp ha
  obtain ⟨pre, post, hv⟩ := List.append_of_mem hcv
  obtain ⟨u, t, hct⟩ := List.append_of_mem hac
  have hrot : c.rotate u.length = a :: (t ++ u) := by
    rw [hct, List.rotate_append_length_eq]
    rfl
  refine ⟨t ++ u, pre ++ post, ?_, hrot ▸ circuit_rotate (hc c hcv) _, ?_, ?_⟩
  · have hp : (a :: (t ++ u)).Perm c := hrot ▸ List.rotate_perm c u.length
    refine (hp.append_right (pre ++ post).flatten).trans ?_
    rw [hv]
    exact (List.perm_middle (a := c)).symm.flatten
  · simp [hv]
    omega
  · intro l hl
    rw [hv]
    rcases List.mem_append.mp hl with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)

private theorem wedge_diagrams {A : Type} (D E : Diagram A) :
    ∃ W : Diagram A, Diagram.label W (Diagram.outside W) = Diagram.label D (Diagram.outside D) ++ Diagram.label E (Diagram.outside E) ∧
      Diagram.faces W = Diagram.faces D ++ Diagram.faces E := by
  classical
  let e : Fin (Diagram.darts D) ⊕ Fin (Diagram.darts E) ≃ Fin ((Diagram.darts D) + (Diagram.darts E)) := finSumFinEquiv
  let L : Fin (Diagram.darts D) → Fin ((Diagram.darts D) + (Diagram.darts E)) := fun d => e (.inl d)
  let R : Fin (Diagram.darts E) → Fin ((Diagram.darts D) + (Diagram.darts E)) := fun d => e (.inr d)
  have dis (d g) : L d ≠ R g := fun h => Sum.inl_ne_inr (e.injective h)
  have cover (d) : (∃ x, d = L x) ∨ ∃ y, d = R y := by
    cases h : e.symm d with
    | inl x => exact Or.inl ⟨x, by simpa [L] using congrArg e h⟩
    | inr y => exact Or.inr ⟨y, by simpa [R] using congrArg e h⟩
  let lift (p : Equiv.Perm (Fin (Diagram.darts D))) (q : Equiv.Perm (Fin (Diagram.darts E))) :
      Equiv.Perm (Fin ((Diagram.darts D) + (Diagram.darts E))) := (e.symm.trans (Equiv.sumCongr p q)).trans e
  have liftL (p q d) : lift p q (L d) = L (p d) := by simp [lift, L]
  have liftR (p q d) : lift p q (R d) = R (q d) := by simp [lift, R]
  let flip := lift (Diagram.flip D) (Diagram.flip E)
  let turn₀ := lift (Diagram.turn D) (Diagram.turn E)
  let letter (d : Fin ((Diagram.darts D) + (Diagram.darts E))) := (e.symm d).elim (Diagram.letter D) (Diagram.letter E)
  have letterL (d) : letter (L d) = (Diagram.letter D) d := by simp [letter, L]
  have letterR (d) : letter (R d) = (Diagram.letter E) d := by simp [letter, R]
  let vL := (Diagram.vertices D).map (List.map L)
  let vR := (Diagram.vertices E).map (List.map R)
  let oL := (Diagram.outside D).map L
  let oR := (Diagram.outside E).map R
  let iL := (Diagram.inside D).map (Prod.map id (List.map L))
  let iR := (Diagram.inside E).map (Prod.map id (List.map R))
  have dFace := (Diagram.face_circuits D) (Diagram.outside D) List.mem_cons_self
  have eFace := (Diagram.face_circuits E) (Diagram.outside E) List.mem_cons_self
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil dFace.1
  obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil eFace.1
  let a := L x
  let b := R y
  have hoL : oL = a :: xs.map L := by simp [oL, hx, a]
  have hoR : oR = b :: ys.map R := by simp [oR, hy, b]
  let turn := turn₀.trans (Equiv.swap a b)
  have vLC (c) (hc : c ∈ vL) : Circuit turn₀ c := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact circuit_map ((Diagram.vertex_circuits D) t ht) L (liftL _ _)
  have vRC (c) (hc : c ∈ vR) : Circuit turn₀ c := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact circuit_map ((Diagram.vertex_circuits E) t ht) R (liftR _ _)
  have joinFin {l : List (Fin (Diagram.darts D))} {r : List (Fin (Diagram.darts E))}
      (hl : l.Perm (List.finRange (Diagram.darts D))) (hr : r.Perm (List.finRange (Diagram.darts E))) :
      ((l.map L) ++ (r.map R)).Perm (List.finRange ((Diagram.darts D) + (Diagram.darts E))) := by
    have hnd : ((l.map L) ++ (r.map R)).Nodup := by
      refine List.nodup_append'.mpr ⟨(hl.nodup_iff.mpr (List.nodup_finRange _)).map ?_,
        (hr.nodup_iff.mpr (List.nodup_finRange _)).map ?_, ?_⟩
      · exact fun _ _ h => Sum.inl.inj (e.injective h)
      · exact fun _ _ h => Sum.inr.inj (e.injective h)
      · intro d hl' hr'
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl'
        obtain ⟨g, _, hg⟩ := List.mem_map.mp hr'
        exact dis d g hg.symm
    apply (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr
    intro d
    rw [iff_true_intro (List.mem_finRange d), iff_true, List.mem_append]
    rcases cover d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact Or.inl (List.mem_map_of_mem (hl.mem_iff.mpr (List.mem_finRange d)))
    · exact Or.inr (List.mem_map_of_mem (hr.mem_iff.mpr (List.mem_finRange d)))
  have vpart : (vL.flatten ++ vR.flatten).Perm (List.finRange ((Diagram.darts D) + (Diagram.darts E))) := by
    simpa only [vL, vR, List.map_flatten] using joinFin (Diagram.vertex_partition D) (Diagram.vertex_partition E)
  have av : a ∈ vL.flatten := by
    simp only [vL, ← List.map_flatten]
    exact List.mem_map_of_mem ((Diagram.vertex_partition D).mem_iff.mpr (List.mem_finRange _))
  have bv : b ∈ vR.flatten := by
    simp only [vR, ← List.map_flatten]
    exact List.mem_map_of_mem ((Diagram.vertex_partition E).mem_iff.mpr (List.mem_finRange _))
  obtain ⟨t, tRest, hvt, ht, htLen, htRest⟩ := expose_vertex vL vLC av
  obtain ⟨s, sRest, hvs, hs, hsLen, hsRest⟩ := expose_vertex vR vRC bv
  have vperm := (hvt.append hvs).trans vpart
  let joined := (a :: t) ++ (b :: s)
  let vertices := joined :: (tRest ++ sRest)
  have vertexOrder : vertices.flatten.Perm
      (((a :: t) :: tRest).flatten ++ ((b :: s) :: sRest).flatten) := by
    simp only [vertices, joined, List.flatten_cons, List.flatten_append, List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := b :: s) (l₂ := tRest.flatten)).append_right
        sRest.flatten).append_left (a :: t)
  have vc : Circuit turn joined := by
    apply stitch ht hs
    exact (vertexOrder.trans vperm).nodup_iff.mpr (List.nodup_finRange _) |>.sublist
      (List.sublist_append_left _ _)
  have vertexCircuit (c) (hc : c ∈ vertices) : Circuit turn c := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact vc
    apply stitch_keep
    · rcases List.mem_append.mp hc with hm | hm
      · exact vLC _ (htRest _ hm)
      · exact vRC _ (hsRest _ hm)
    · have hd := List.disjoint_left.mp ((vertexOrder.trans vperm).nodup_iff.mpr
        (List.nodup_finRange _)).disjoint
      exact fun ha => hd (by simp [joined]) (List.mem_flatten.mpr ⟨c, hc, ha⟩)
    · have hd := List.disjoint_left.mp ((vertexOrder.trans vperm).nodup_iff.mpr
        (List.nodup_finRange _)).disjoint
      exact fun hb => hd (by simp [joined]) (List.mem_flatten.mpr ⟨c, hc, hb⟩)
  let fL := iL.map Prod.snd
  let fR := iR.map Prod.snd
  have fL_eq : fL = ((Diagram.inside D).map Prod.snd).map (List.map L) := by
    simp [fL, iL, List.map_map, Function.comp_def]
  have fR_eq : fR = ((Diagram.inside E).map Prod.snd).map (List.map R) := by
    simp [fR, iR, List.map_map, Function.comp_def]
  have fpart : ((oL :: fL).flatten ++ (oR :: fR).flatten).Perm
      (List.finRange ((Diagram.darts D) + (Diagram.darts E))) := by
    simpa only [oL, oR, fL_eq, fR_eq, ← List.map_cons, List.map_flatten] using
      joinFin (Diagram.face_partition D) (Diagram.face_partition E)
  have faceOrder : (((oL ++ oR) :: (fL ++ fR)).flatten).Perm
      ((oL :: fL).flatten ++ (oR :: fR).flatten) := by
    simp only [List.flatten_cons, List.flatten_append, List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := oR) (l₂ := fL.flatten)).append_right fR.flatten).append_left oL
  have oLC : Circuit (turn₀ ∘ flip) oL :=
    circuit_map dFace L (by intro d; simp [turn₀, flip, liftL])
  have oRC : Circuit (turn₀ ∘ flip) oR :=
    circuit_map eFace R (by intro d; simp [turn₀, flip, liftR])
  have outer : Circuit (turn ∘ flip) (oL ++ oR) := by
    rw [hoL] at oLC
    rw [hoR] at oRC
    rw [hoL, hoR]
    apply stitch oLC oRC
    exact (faceOrder.trans fpart).nodup_iff.mpr (List.nodup_finRange _) |>.sublist
      (by simpa [hoL, hoR] using List.sublist_append_left (oL ++ oR) (fL ++ fR).flatten)
  have inner (c) (hc : c ∈ fL ++ fR) : Circuit (turn ∘ flip) c := by
    apply stitch_keep
    · rcases List.mem_append.mp hc with hc' | hc'
      · rw [fL_eq] at hc'
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc'
        exact circuit_map ((Diagram.face_circuits D) _ (List.mem_cons_of_mem _ hz)) L
          (by intro d; simp [turn₀, flip, liftL])
      · rw [fR_eq] at hc'
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc'
        exact circuit_map ((Diagram.face_circuits E) _ (List.mem_cons_of_mem _ hz)) R
          (by intro d; simp [turn₀, flip, liftR])
    · have hd := List.disjoint_left.mp ((faceOrder.trans fpart).nodup_iff.mpr
        (List.nodup_finRange _)).disjoint
      exact fun ha => hd (by simp [hoL]) (List.mem_flatten.mpr ⟨c, hc, ha⟩)
    · have hd := List.disjoint_left.mp ((faceOrder.trans fpart).nodup_iff.mpr
        (List.nodup_finRange _)).disjoint
      exact fun hb => hd (by simp [hoR]) (List.mem_flatten.mpr ⟨c, hc, hb⟩)
  let S : Fin ((Diagram.darts D) + (Diagram.darts E)) → Fin ((Diagram.darts D) + (Diagram.darts E)) → Prop :=
    fun d g => g = turn d ∨ g = flip d
  have joinedRoute {d g} (hd : d ∈ joined) (hg : g ∈ joined) :
      Relation.ReflTransGen S d g :=
    circuit_route (r := S) (fun _ => Or.inl rfl) vc hd hg
  have ha : a ∈ joined := by simp [joined]
  have hb : b ∈ joined := by simp [joined]
  have oldTurn (d) : Relation.ReflTransGen S d (turn₀ d) := by
    by_cases ha' : turn₀ d = a
    · rw [ha']
      exact (Relation.ReflTransGen.single
        (show S d b from Or.inl (by simp [turn, ha']))).trans (joinedRoute hb ha)
    by_cases hb' : turn₀ d = b
    · rw [hb']
      exact (Relation.ReflTransGen.single
        (show S d a from Or.inl (by simp [turn, hb']))).trans (joinedRoute ha hb)
    exact .single (Or.inl (by simp [turn, Equiv.swap_apply_of_ne_of_ne ha' hb']))
  have oldL (d g) : Relation.ReflTransGen S (L d) (L g) := by
    refine ((Diagram.connected D) d g).lift' L (fun d g hg => ?_)
    rcases hg with rfl | rfl
    · simpa [turn₀, liftL] using oldTurn (L d)
    · exact .single (Or.inr (by simp [flip, liftL]))
  have oldR (d g) : Relation.ReflTransGen S (R d) (R g) := by
    refine ((Diagram.connected E) d g).lift' R (fun d g hg => ?_)
    rcases hg with rfl | rfl
    · simpa [turn₀, liftR] using oldTurn (R d)
    · exact .single (Or.inr (by simp [flip, liftR]))
  let W : Diagram A :=
    Diagram.mk
      ((Diagram.darts D) + (Diagram.darts E))
      (flip)
      (turn)
      (letter)
      (vertices)
      (oL ++ oR)
      (iL ++ iR)
      (by
        intro d
        rcases cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · simp [flip, liftL, (Diagram.flip_twice D)]
        · simp [flip, liftR, (Diagram.flip_twice E)])
      (by
        intro d
        rcases cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · intro he
          have hL : L ((Diagram.flip D) x) = L x := by simpa only [flip, liftL] using he
          exact (Diagram.flip_ne D) x (Sum.inl.inj (e.injective hL))
        · intro he
          have hR : R ((Diagram.flip E) y) = R y := by simpa only [flip, liftR] using he
          exact (Diagram.flip_ne E) y (Sum.inr.inj (e.injective hR)))
      (by
        intro d
        rcases cover d with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · simp [flip, liftL, letterL, (Diagram.letter_flip D)]
        · simp [flip, liftR, letterR, (Diagram.letter_flip E)])
      (vertexOrder.trans vperm)
      (by simpa only [List.map_append] using faceOrder.trans fpart)
      (vertexCircuit)
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hf
        · exact outer
        · exact inner c (by simpa only [List.map_append] using hf))
      (by
        intro d g
        rcases cover d with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> rcases cover g with ⟨g, rfl⟩ | ⟨g, rfl⟩
        · exact oldL d g
        · exact (oldL d x).trans ((joinedRoute ha hb).trans (oldR y g))
        · exact (oldR d y).trans ((joinedRoute hb ha).trans (oldL x g))
        · exact oldR d g)
      (by
        have hD := (Diagram.euler D)
        have hE := (Diagram.euler E)
        simp only [vL, vR, List.length_map] at htLen hsLen
        simp only [vertices, iL, iR, List.length_cons, List.length_append, List.length_map]
        omega)
  refine ⟨W, ?_, ?_⟩
  · simp [W, Diagram.label, oL, oR, List.map_map, Function.comp_def, letterL, letterR]
  · simp [W, Diagram.faces, Diagram.label, iL, iR, List.map_map, Function.comp_def, letterL, letterR]

private theorem wedge_realized : H2 := by
  intro A G inst X r u w m n hu hw
  rcases hu with rfl | ⟨D, hD, hd⟩
  · rcases hw with rfl | ⟨E, hE, he⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E, by simpa using hE, by omega⟩
  rcases hw with rfl | ⟨E, hE, he⟩
  · exact Or.inr ⟨D, by simpa using hD, by omega⟩
  obtain ⟨W, hWout, hW⟩ := wedge_diagrams D E
  refine Or.inr ⟨W, ⟨hWout.trans (congrArg₂ List.append hD.1 hE.1), ?_⟩, ?_⟩
  · intro f hf
    rw [hW, List.mem_append] at hf
    exact hf.elim (hD.2 f) (hE.2 f)
  · simp only [Diagram.cost, hW, List.countP_append]
    change Diagram.cost D + Diagram.cost E ≤ m + n
    omega

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  exact wedge_realized
