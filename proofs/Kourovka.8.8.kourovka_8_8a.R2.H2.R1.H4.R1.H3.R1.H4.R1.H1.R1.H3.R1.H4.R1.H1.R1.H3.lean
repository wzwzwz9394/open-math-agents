import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Delete a terminal edge from the exterior contour of a planar map. -/

-- Credit: @bigdegenenergy

open private Circuit Diagram Diagram.mk Diagram.darts Diagram.flip Diagram.turn Diagram.letter Diagram.vertices Diagram.outside Diagram.inside Diagram.flip_twice Diagram.flip_ne Diagram.letter_flip Diagram.vertex_partition Diagram.face_partition Diagram.vertex_circuits Diagram.face_circuits Diagram.connected Diagram.euler Diagram.label Diagram.faces from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open private circuit_rotate from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3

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

private theorem circuit_form {V : Type} [DecidableEq V] {c : List V}
    (hn : c.Nodup) (he : c ≠ []) : Circuit c.formPerm c := by
  refine ⟨he, fun i => ?_⟩
  simpa only [List.get_eq_getElem] using List.formPerm_apply_getElem c hn i.val i.isLt

private theorem form_agrees {V : Type} [DecidableEq V] {f : V → V} {c : List V}
    (hc : Circuit f c) (hn : c.Nodup) {d : V} (hd : d ∈ c) : f d = c.formPerm d := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  exact (hc.2 i).trans ((circuit_form hn hc.1).2 i).symm

private def bypass {V : Type} [DecidableEq V] (f : Equiv.Perm V) (x : V) : Equiv.Perm V :=
  f.trans (Equiv.swap x (f x))

private theorem bypass_self {V : Type} [DecidableEq V] (f : Equiv.Perm V) (x : V) :
    bypass f x x = x := by simp [bypass]

private theorem bypass_of_next_eq {V : Type} [DecidableEq V] (f : Equiv.Perm V)
    {x d : V} (h : f d = x) : bypass f x d = f x := by simp [bypass, h]

private theorem bypass_of_ne {V : Type} [DecidableEq V] (f : Equiv.Perm V)
    {x d : V} (hxd : d ≠ x) (h : f d ≠ x) : bypass f x d = f d := by
  exact Equiv.swap_apply_of_ne_of_ne h (f.injective.ne hxd)

private theorem bypass_other_cycle {V : Type} [DecidableEq V] {f : Equiv.Perm V} {c : List V}
    (hc : Circuit f c) {x : V} (hx : x ∉ c) : Circuit (bypass f x) c :=
  circuit_congr_on hc (fun d hd => by
    have hn : d ≠ x := fun h => hx (h ▸ hd)
    have hfn : f d ≠ x := fun h => hx (h ▸ circuit_closed hc hd)
    exact (bypass_of_ne f hn hfn).symm)

private theorem bypass_head {V : Type} [DecidableEq V] {f : Equiv.Perm V} {x y : V}
    {s : List V} (hc : Circuit f (x :: y :: s)) (hn : (x :: y :: s).Nodup) :
    Circuit (bypass f x) (y :: s) := by
  apply circuit_congr_on (circuit_form (List.nodup_cons.mp hn).2 (by simp))
  intro d hd
  have hfx : f x = y := by
    rw [form_agrees hc hn List.mem_cons_self, List.formPerm_apply_head _ _ _ hn]
  have hfd := form_agrees hc hn (List.mem_cons_of_mem _ hd)
  rw [List.formPerm_cons_cons, Equiv.Perm.mul_apply] at hfd
  change (y :: s).formPerm d = Equiv.swap x (f x) (f d)
  rw [hfx, hfd, Equiv.swap_apply_self]

private theorem bypass_adjacent {V : Type} [DecidableEq V] {f : Equiv.Perm V}
    {x y : V} {pre post : List V} (hc : Circuit f (pre ++ x :: y :: post))
    (hn : (pre ++ x :: y :: post).Nodup) (hne : pre ++ post ≠ []) :
    Circuit (bypass (bypass f x) y) (pre ++ post) := by
  have hr : (pre ++ x :: y :: post).rotate pre.length = x :: y :: (post ++ pre) := by
    rw [List.rotate_append_length_eq]
    rfl
  have hc' := hr ▸ circuit_rotate hc pre.length
  have hn' := hr ▸ ((List.rotate_perm _ pre.length).nodup_iff.mpr hn)
  have hne' : post ++ pre ≠ [] := by simpa [List.append_eq_nil_iff, and_comm] using hne
  obtain ⟨a, t, h⟩ := List.exists_cons_of_ne_nil hne'
  have h' : post ++ pre = a :: t := h
  rw [h] at hc' hn'
  have h₁ := bypass_head hc' hn'
  have h₂ := bypass_head h₁ (List.nodup_cons.mp hn').2
  have h₃ : Circuit (bypass (bypass f x) y) (post ++ pre) := h'.symm ▸ h₂
  simpa only [List.rotate_append_length_eq] using circuit_rotate h₃ post.length

private theorem perm_filter_pair {V : Type} [DecidableEq V] {p q : V}
    {u v s : List V} (h : s.Perm (u ++ p :: q :: v)) (hn : s.Nodup) :
    (s.filter (fun d => d ≠ p ∧ d ≠ q)).Perm (u ++ v) := by
  have hnd := h.nodup_iff.mp hn
  have hd := List.disjoint_left.mp hnd.disjoint
  have hqv := (List.nodup_cons.mp (List.nodup_cons.mp hnd.of_append_right).2).1
  have hpv := (List.nodup_cons.mp hnd.of_append_right).1
  have hu : ∀ d ∈ u, d ≠ p ∧ d ≠ q := by
    intro d hd'
    exact ⟨fun he => hd hd' (by simp [he]), fun he => hd hd' (by simp [he])⟩
  have hv : ∀ d ∈ v, d ≠ p ∧ d ≠ q := by
    intro d hd'
    exact ⟨fun he => hpv (List.mem_cons_of_mem _ (he ▸ hd')), fun he => hqv (he ▸ hd')⟩
  let keep (d : V) : Bool := decide (d ≠ p ∧ d ≠ q)
  have huf : u.filter keep = u := List.filter_eq_self.mpr (by simpa [keep] using hu)
  have hvf : v.filter keep = v := List.filter_eq_self.mpr (by simpa [keep] using hv)
  have hh := h.filter keep
  rw [List.filter_append, huf] at hh
  simpa only [List.filter_cons, show keep p = false by simp [keep],
    show keep q = false by simp [keep], Bool.false_eq_true, ↓reduceIte, hvf] using hh

private theorem circuit_map_on {V W : Type} {f : V → V} {g : W → W} {c : List V}
    (h : Circuit f c) (e : V → W) (he : ∀ x ∈ c, g (e x) = e (f x)) :
    Circuit g (c.map e) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i
  let j : Fin c.length := ⟨i.val, by simpa using i.isLt⟩
  have hj := (he (c.get j) (List.mem_iff_get.mpr ⟨j, rfl⟩)).trans (congrArg e (h.2 j))
  simpa [List.get_eq_getElem, j] using hj

private theorem fixed_cycle {V : Type} {f : V → V} {x : V} {t : List V}
    (h : Circuit f (x :: t)) (hn : (x :: t).Nodup) (hx : f x = x) : t = [] := by
  cases t with
  | nil => rfl
  | cons y ys =>
    have he := List.isChain_iff_getElem.mp (circuit_iff_chain.mp h).choose_spec.1 0
      (show 0 + 1 < (x :: y :: ys).length by simp)
    change f x = y at he
    have hey : x = y := hx.symm.trans he
    exact ((List.nodup_cons.mp hn).1 (by rw [hey]; exact List.mem_cons_self)).elim

private theorem fix_kept {V : Type} {g : Equiv.Perm V} {p q : V}
    (hp : g p = p) (hq : g q = q) (d : V) :
    (g d ≠ p ∧ g d ≠ q) ↔ (d ≠ p ∧ d ≠ q) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₁ (h ▸ hp), fun h => h₂ (h ▸ hq)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun h => h₁ (g.injective (h.trans hp.symm)),
      fun h => h₂ (g.injective (h.trans hq.symm))⟩
private theorem paired_fold {A : Type} (D : Diagram A)
    (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D))
    (hout : (Diagram.outside D) = pre ++ p :: q :: post) (hpair : (Diagram.flip D) p = q)
    (hne : pre ++ post ≠ []) :
    ∃ E : Diagram A, Diagram.label E (Diagram.outside E) = Diagram.label D (pre ++ post) ∧ Diagram.faces E = Diagram.faces D := by
  classical
  let V := Fin (Diagram.darts D)
  let f : Equiv.Perm V := (Diagram.flip D).trans (Diagram.turn D)
  have hf d : f d = (Diagram.turn D) ((Diagram.flip D) d) := rfl
  have hqp : (Diagram.flip D) q = p := by rw [← hpair, (Diagram.flip_twice D)]
  have hpq : p ≠ q := fun he => (Diagram.flip_ne D) p (hpair.trans he.symm)
  have oc := (Diagram.face_circuits D) _ List.mem_cons_self
  change Circuit f (Diagram.outside D) at oc
  rw [hout] at oc
  have oface : f p = q := by
    have hchain := (circuit_iff_chain.mp oc).choose_spec.1
    have hi : pre.length + 1 < (pre ++ p :: q :: post).length := by simp
    simpa using List.isChain_iff_getElem.mp hchain pre.length hi
  have qfix : (Diagram.turn D) q = q := by simpa [hf, hpair] using oface
  have oq := (Diagram.face_partition D).nodup_iff.mpr (List.nodup_finRange _)
  rw [List.flatten_cons, hout] at oq
  have on := oq.of_append_left
  have keep_out (x : V) (hx : x ∈ pre ++ post) : x ≠ p ∧ x ≠ q := by
    obtain ⟨hpre, hpqpost, hd⟩ := List.nodup_append'.mp on
    have hp := (List.nodup_cons.mp hpqpost).1
    have hq := (List.nodup_cons.mp (List.nodup_cons.mp hpqpost).2).1
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨fun h => hd hx (by simp [h]), fun h => hd hx (by simp [h])⟩
    · exact ⟨fun h => hp (List.mem_cons_of_mem _ (h ▸ hx)), fun h => hq (h ▸ hx)⟩
  have tpne : (Diagram.turn D) p ≠ p := by
    intro hfix
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    have hpqpath : ∀ z, Relation.ReflTransGen
        (fun x y => y = (Diagram.turn D) x ∨ y = (Diagram.flip D) x) p z → z = p ∨ z = q := by
      intro z hz
      induction hz with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        rcases ih with rfl | rfl <;> rcases hstep with rfl | rfl <;>
          simp [hfix, qfix, hpair, hqp]
    exact (hpqpath d ((Diagram.connected D) p d)).elim (keep_out d hd).1 (keep_out d hd).2
  let K := {d : V // d ≠ p ∧ d ≠ q}
  let a : K := ⟨(Diagram.turn D) p, tpne, fun h => hpq ((Diagram.turn D).injective (h.trans qfix.symm))⟩
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let cut (d : V) : K := if h : d ≠ p ∧ d ≠ q then ⟨d, h⟩ else a
  have cut_ok {d : V} (h : d ≠ p ∧ d ≠ q) : (cut d).val = d := by simp [cut, h]
  have cut_p : cut p = a := by simp [cut]
  have cut_q : cut q = a := by simp [cut]
  have cut_kept (d : K) : cut d.val = d := by simp [cut, d.property]
  let encode (d : V) := e (cut d)
  have decode {d : V} (h : d ≠ p ∧ d ≠ q) : (e.symm (encode d)).val = d := by
    simpa [encode] using cut_ok h
  have enc_inj {d g : V} (hd : d ≠ p ∧ d ≠ q) (hg : g ≠ p ∧ g ≠ q)
      (h : encode d = encode g) : d = g := by
    rw [← decode hd, ← decode hg, h]
  let flip₀ := bypass (Diagram.flip D) p
  let turn₀ := bypass (Diagram.turn D) p
  have ffixq : flip₀ q = q := by
    rw [show flip₀ q = (Diagram.flip D) p from bypass_of_next_eq (Diagram.flip D) hqp, hpair]
  have tfixq : turn₀ q = q := by
    rw [show turn₀ q = (Diagram.turn D) q from bypass_of_ne (Diagram.turn D) hpq.symm (by simpa only [qfix] using hpq.symm), qfix]
  let flip := e.permCongr (flip₀.subtypePerm (fix_kept (bypass_self (Diagram.flip D) p) ffixq))
  let turn := e.permCongr (turn₀.subtypePerm (fix_kept (bypass_self (Diagram.turn D) p) tfixq))
  have mapFlip (d : V) (h : d ≠ p ∧ d ≠ q) : flip (encode d) = encode ((Diagram.flip D) d) := by
    have hdp : (Diagram.flip D) d ≠ p := fun he => h.2 ((Diagram.flip D).injective (he.trans hqp.symm))
    have hdq : (Diagram.flip D) d ≠ q := fun he => h.1 ((Diagram.flip D).injective (he.trans hpair.symm))
    simp only [flip, encode, Equiv.permCongr_apply, Equiv.symm_apply_apply, cut, dif_pos h,
      dif_pos (And.intro hdp hdq), Equiv.apply_eq_iff_eq]
    apply Subtype.ext
    exact bypass_of_ne (Diagram.flip D) h.1 hdp
  have mapTurn (d : V) (h : d ≠ p ∧ d ≠ q) : turn (encode d) = encode (turn₀ d) := by
    have he : turn₀ d ≠ p ∧ turn₀ d ≠ q := (fix_kept (bypass_self (Diagram.turn D) p) tfixq d).mpr h
    simp only [turn, encode, Equiv.permCongr_apply, Equiv.symm_apply_apply, cut, dif_pos h,
      dif_pos he, Equiv.apply_eq_iff_eq]
    rfl
  have mapFace (d : V) (h : d ≠ p ∧ d ≠ q) :
      (turn ∘ flip) (encode d) = encode (bypass (bypass f p) q d) := by
    have hp : (Diagram.flip D) d ≠ p := fun he => h.2 ((Diagram.flip D).injective (he.trans hqp.symm))
    have hq : (Diagram.flip D) d ≠ q := fun he => h.1 ((Diagram.flip D).injective (he.trans hpair.symm))
    rw [Function.comp_apply, mapFlip d h, mapTurn _ ⟨hp, hq⟩]
    congr 1
    have hfq : f q = (Diagram.turn D) p := by rw [hf, hqp]
    by_cases hdp : f d = p
    · have h₁ := bypass_of_next_eq f hdp
      have h₂ : bypass f p q = f q := bypass_of_ne f hpq.symm (by rwa [hfq])
      rw [bypass_of_next_eq _ (h₁.trans oface), h₂, hfq]
      exact bypass_of_next_eq (Diagram.turn D) hdp
    · have hdq : f d ≠ q := fun he => h.1 (f.injective (he.trans oface.symm))
      have hh : bypass f p d = f d := bypass_of_ne f h.1 hdp
      rw [bypass_of_ne _ h.2 (by rwa [hh]), hh]
      exact bypass_of_ne (Diagram.turn D) hp hdp
  have finpart {l : List V} (hl : l.Nodup) (hk : ∀ d, d ∈ l ↔ d ≠ p ∧ d ≠ q) :
      (l.map encode).Perm (List.finRange (Fintype.card K)) := by
    have hn : (l.map encode).Nodup :=
      List.Nodup.map_on (fun x hx y hy he => enc_inj ((hk x).mp hx) ((hk y).mp hy) he) hl
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
    intro d
    rw [iff_true_intro (List.mem_finRange d), iff_true]
    exact List.mem_map.mpr ⟨(e.symm d).val, (hk _).mpr (e.symm d).property,
      by simp [encode, cut_kept]⟩
  have partition {l l' : List V} (hp : l.Perm (List.finRange (Diagram.darts D)))
      (hl : (l.filter (fun d => d ≠ p ∧ d ≠ q)).Perm l') :
      (l'.map encode).Perm (List.finRange (Fintype.card K)) := by
    apply finpart (hl.nodup_iff.mp ((hp.nodup_iff.mpr (List.nodup_finRange _)).filter _))
    intro d
    rw [← hl.mem_iff]
    simp [hp.mem_iff, List.mem_finRange d]
  obtain ⟨u, rest, hV, hu, hlen, hr⟩ :=
    expose_vertex (Diagram.vertices D) (Diagram.vertex_circuits D) ((Diagram.vertex_partition D).mem_iff.mpr (List.mem_finRange p))
  have hcN := (hV.trans (Diagram.vertex_partition D)).nodup_iff.mpr (List.nodup_finRange _)
  have pu : u ≠ [] := fun he => tpne (by simpa [he] using hu.2 ⟨0, by simp [he]⟩)
  have qu : q ∉ p :: u := by
    intro h
    have hroute := circuit_route (r := fun x y => y = (Diagram.turn D) x) (fun _ => rfl) hu h
      (List.mem_cons_self : p ∈ p :: u)
    have eq : ∀ x, Relation.ReflTransGen (fun x y => y = (Diagram.turn D) x) q x → x = q := by
      intro x h
      induction h with
      | refl => rfl
      | tail _ he ih => rw [he, ih, qfix]
    exact hpq (eq _ hroute)
  have qrest : q ∈ rest.flatten := by
    have hm := (hV.trans (Diagram.vertex_partition D)).mem_iff.mpr (List.mem_finRange q)
    exact (List.mem_append.mp hm).resolve_left qu
  obtain ⟨v, keepV, hVV, hv, hvlen, hvr⟩ :=
    expose_vertex rest (fun c hc => (Diagram.vertex_circuits D) c (hr c hc)) qrest
  have vperm : ((p :: u) ++ (q :: v) ++ keepV.flatten).Perm (List.finRange (Diagram.darts D)) := by
    simpa only [List.flatten_cons, List.append_assoc] using
      ((hVV.append_left (p :: u)).trans (hV.trans (Diagram.vertex_partition D)))
  have vN := vperm.nodup_iff.mpr (List.nodup_finRange _)
  have vIsNil := fixed_cycle hv ((List.nodup_append'.mp vN.of_append_left).2.1) qfix
  subst v
  let v' := u :: keepV
  have vFilt : (((p :: u) ++ [q] ++ keepV.flatten).filter (fun d => d ≠ p ∧ d ≠ q)).Perm
      v'.flatten := by
    have hnd := vN
    have hpNo : p ∉ u ++ q :: keepV.flatten := by
      simpa [List.append_assoc] using (List.nodup_cons.mp (by simpa [List.append_assoc] using hnd :
        (p :: (u ++ q :: keepV.flatten)).Nodup)).1
    have hqNo : q ∉ u ++ keepV.flatten := by
      intro h
      rcases List.mem_append.mp h with hu | hr
      · exact qu (List.mem_cons_of_mem _ hu)
      · exact List.disjoint_left.mp hnd.disjoint (by simp) hr
    have hh : ∀ d ∈ u ++ keepV.flatten, d ≠ p ∧ d ≠ q := by
      intro d hd
      have hp : d ≠ p := by
        intro he
        apply hpNo
        rcases List.mem_append.mp (he ▸ hd) with hl | hr
        · exact List.mem_append_left _ hl
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
      exact ⟨hp, fun h => hqNo (h ▸ hd)⟩
    have hUf : u.filter (fun d => d ≠ p ∧ d ≠ q) = u :=
      List.filter_eq_self.mpr (by intro d hd; simpa using hh d (List.mem_append_left _ hd))
    have hRf : keepV.flatten.filter (fun d => d ≠ p ∧ d ≠ q) = keepV.flatten :=
      List.filter_eq_self.mpr (by intro d hd; simpa using hh d (List.mem_append_right _ hd))
    have hp : decide (p ≠ p ∧ p ≠ q) = false := by simp
    have hq : decide (q ≠ p ∧ q ≠ q) = false := by simp
    change (List.filter _ (p :: (u ++ [q] ++ keepV.flatten))).Perm (u ++ keepV.flatten)
    simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.filter_append,
      hUf, hRf, List.filter_nil, List.append_nil]
    exact List.Perm.refl _
  have vpart := partition vperm vFilt
  have ofilt := perm_filter_pair (List.Perm.refl _) on
  let f' := (Diagram.inside D).map Prod.snd
  have hkInner (c) (hc : c ∈ f') (d) (hd : d ∈ c) : d ≠ p ∧ d ≠ q := by
    have hm : d ∈ f'.flatten := List.mem_flatten.mpr ⟨c, hc, hd⟩
    have ho : p ∈ pre ++ p :: q :: post := by simp
    have hq : q ∈ pre ++ p :: q :: post := by simp
    exact ⟨fun h => List.disjoint_left.mp oq.disjoint ho (h ▸ hm),
      fun h => List.disjoint_left.mp oq.disjoint hq (h ▸ hm)⟩
  have fp' : ((pre ++ p :: q :: post) ++ f'.flatten).Perm (List.finRange (Diagram.darts D)) := by
    simpa [f', List.flatten_cons, hout] using (Diagram.face_partition D)
  have fFilt : (((pre ++ p :: q :: post) ++ f'.flatten).filter (fun d => d ≠ p ∧ d ≠ q)).Perm
      ((pre ++ post) ++ f'.flatten) := by
    rw [List.filter_append]
    have hp : f'.flatten.filter (fun d => d ≠ p ∧ d ≠ q) = f'.flatten := by
      apply List.filter_eq_self.mpr
      intro d hd
      obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp hd
      simpa using hkInner c hc d hdc
    rw [hp]
    exact ofilt.append_right _
  have fpart := partition fp' fFilt
  have hkeepV (d) (hd : d ∈ v'.flatten) : d ≠ p ∧ d ≠ q := by
    have h := vFilt.mem_iff.mpr hd
    simpa using (List.mem_filter.mp h).2
  have hcOut := bypass_adjacent oc on hne
  have outCircuit := circuit_map_on hcOut encode (fun d hd => mapFace d (keep_out d hd))
  have vc (c) (hc : c ∈ v') : Circuit turn (c.map encode) := by
    have hkeep (d) (hd : d ∈ c) : d ≠ p ∧ d ≠ q :=
      hkeepV d (List.mem_flatten.mpr ⟨c, hc, hd⟩)
    apply circuit_map_on ?_ encode (fun d hd => mapTurn d (hkeep d hd))
    rcases List.mem_cons.mp hc with rfl | hm
    · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil pu
      apply bypass_head hu
      simpa only [List.flatten_cons] using hcN.of_append_left
    · exact bypass_other_cycle ((Diagram.vertex_circuits D) _ (hr _ (hvr _ hm))) (fun h => (hkeep p h).1 rfl)
  have ic (c) (hc : c ∈ f') : Circuit (turn ∘ flip) (c.map encode) := by
    apply circuit_map_on ?_ encode (fun d hd => mapFace d (hkInner c hc d hd))
    have hh : Circuit f c := (Diagram.face_circuits D) _ (List.mem_cons_of_mem _ hc)
    exact bypass_other_cycle (bypass_other_cycle hh (fun h => (hkInner c hc p h).1 rfl))
      (fun h => (hkInner c hc q h).2 rfl)
  let S : Fin (Fintype.card K) → Fin (Fintype.card K) → Prop :=
    fun d g => g = turn d ∨ g = flip d
  have encEqP : encode p = encode ((Diagram.turn D) p) := by
    rw [show encode p = e a by exact congrArg e cut_p]
    exact (congrArg e (cut_kept a)).symm
  have encEqQ : encode q = encode p := by simp [encode, cut_q, cut_p]
  have turnPath (d : V) : Relation.ReflTransGen S (encode d) (encode ((Diagram.turn D) d)) := by
    by_cases h₁ : d = p
    · subst d
      rw [encEqP]
    by_cases h₂ : d = q
    · subst d
      rw [qfix]
    apply Relation.ReflTransGen.single
    refine Or.inl ?_
    rw [mapTurn d ⟨h₁, h₂⟩]
    by_cases ht : (Diagram.turn D) d = p
    · rw [show turn₀ d = (Diagram.turn D) p from bypass_of_next_eq (Diagram.turn D) ht, ht, encEqP]
    · rw [show turn₀ d = (Diagram.turn D) d from bypass_of_ne (Diagram.turn D) h₁ ht]
  have flipPath (d : V) : Relation.ReflTransGen S (encode d) (encode ((Diagram.flip D) d)) := by
    by_cases h₁ : d = p
    · subst d
      rw [hpair, encEqQ]
    by_cases h₂ : d = q
    · subst d
      rw [hqp, encEqQ]
    exact .single (Or.inr (mapFlip d ⟨h₁, h₂⟩).symm)
  have cover (d : Fin (Fintype.card K)) : encode (e.symm d).val = d := by
    simp [encode, cut_kept]
  let letter (d : Fin (Fintype.card K)) := (Diagram.letter D) (e.symm d).val
  have letterMap {d : V} (h : d ≠ p ∧ d ≠ q) : letter (encode d) = (Diagram.letter D) d := by
    change (Diagram.letter D) (e.symm (encode d)).val = (Diagram.letter D) d
    rw [decode h]
  have fk {d : V} (h : d ≠ p ∧ d ≠ q) : (Diagram.flip D) d ≠ p ∧ (Diagram.flip D) d ≠ q :=
    ⟨fun he => h.2 ((Diagram.flip D).injective (he.trans hqp.symm)),
      fun he => h.1 ((Diagram.flip D).injective (he.trans hpair.symm))⟩
  let W : Diagram A :=
    Diagram.mk
      (Fintype.card K)
      (flip)
      (turn)
      (letter)
      (v'.map (List.map encode))
      ((pre ++ post).map encode)
      ((Diagram.inside D).map (Prod.map id (List.map encode)))
      (by
        intro d
        rw [← cover d, mapFlip _ (e.symm d).property, mapFlip _ (fk (e.symm d).property),
          (Diagram.flip_twice D)])
      (by
        intro d
        rw [← cover d, mapFlip _ (e.symm d).property]
        exact fun he => (Diagram.flip_ne D) _ (enc_inj (fk (e.symm d).property) (e.symm d).property he))
      (by
        intro d
        rw [← cover d, mapFlip _ (e.symm d).property, letterMap (e.symm d).property,
          letterMap (fk (e.symm d).property), (Diagram.letter_flip D)])
      (by simpa only [List.map_flatten] using vpart)
      (by
        simpa [f', List.flatten_cons, List.map_append, List.map_flatten, List.map_map,
          Function.comp_def] using fpart)
      (by
        intro c hc
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
        exact vc l hl)
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact outCircuit
        · have hm : c ∈ f'.map (List.map encode) := by
            simpa [f', List.map_map, Function.comp_def] using hc
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
          exact ic l hl)
      (by
        intro d g
        have h := ((Diagram.connected D) (e.symm d).val (e.symm g).val).lift' encode
          (p := S) (fun x y h => by
            rcases h with rfl | rfl
            · exact turnPath x
            · exact flipPath x)
        change Relation.ReflTransGen S (encode (e.symm d).val) (encode (e.symm g).val) at h
        rwa [cover, cover] at h)
      (by
        have he := (Diagram.euler D)
        have hl := fpart.length_eq
        have hl' := fp'.length_eq
        simp only [List.length_map, List.length_finRange, List.length_append,
          List.length_cons] at hl hl'
        simp only [List.length_map, v', List.length_cons]
        omega)
  have labels (l : List V) (hk : ∀ d ∈ l, d ≠ p ∧ d ≠ q) :
      (l.map encode).map letter = l.map (Diagram.letter D) := by
    rw [List.map_map]
    exact List.map_congr_left (fun d hd => letterMap (hk d hd))
  refine ⟨W, labels _ keep_out, ?_⟩
  change ((Diagram.inside D).map (Prod.map id (List.map encode))).map _ = _
  simp only [Diagram.faces, Diagram.label, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro c hc
  have hc' : c.2 ∈ f' := List.mem_map.mpr ⟨c, hc, rfl⟩
  exact congrArg (Prod.mk c.1) (labels _ (hkInner _ hc'))

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro A D pre post p q hout hpair hne
  exact paired_fold D pre post p q hout hpair hne
