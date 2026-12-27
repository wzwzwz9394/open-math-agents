import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Fold two distinct exterior edges. The new vertex rotation is the old one times three swaps.
Orbit counts and the genus bound show that the exterior component is again planar. -/

open private SignedWord invWord cyclicWords from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalG from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private shortWords Fills from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Circuit Diagram Diagram.mk Diagram.darts Diagram.flip Diagram.turn Diagram.letter Diagram.vertices Diagram.outside Diagram.inside Diagram.flip_twice Diagram.flip_ne Diagram.letter_flip Diagram.vertex_partition Diagram.face_partition Diagram.vertex_circuits Diagram.face_circuits Diagram.connected Diagram.euler Diagram.label Diagram.faces Diagram.cost Fits FaceAllowed from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1

open Equiv

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

private def Circ {D : Type} (f : D → D) (c : List D) : Prop :=
  c ≠ [] ∧ ∀ i : Fin c.length,
    f (c.get i) = c.get ⟨(i.val + 1) % c.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private abbrev Orb {D : Type} (f : D → D) : Type := Quot (fun x y => y = f x)
private abbrev Rel {D : Type} (s a : D → D) : D → D → Prop := fun x y => y = s x ∨ y = a x

private theorem qs {D : Type} (r : D → D → Prop) {x y : D} (h : r x y) : Quot.mk r x = Quot.mk r y :=
  Quot.sound h

private theorem card_le_of_rel {D : Type} [Finite D] {r r' : D → D → Prop}
    (h : ∀ x y, r x y → Quot.mk r' x = Quot.mk r' y) :
    Nat.card (Quot r') ≤ Nat.card (Quot r) := by
  refine Nat.card_le_card_of_surjective (Quot.lift (Quot.mk r') h) ?_
  rintro ⟨x⟩
  exact ⟨Quot.mk r x, rfl⟩

private theorem card_lt_of_rel {D : Type} [Finite D] {r r' : D → D → Prop}
    (h : ∀ x y, r x y → Quot.mk r' x = Quot.mk r' y) {a b : D}
    (hab : Quot.mk r a ≠ Quot.mk r b) (hab' : Quot.mk r' a = Quot.mk r' b) :
    Nat.card (Quot r') + 1 ≤ Nat.card (Quot r) := by
  classical
  letI := Fintype.ofFinite (Quot r)
  letI := Fintype.ofFinite (Quot r')
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_surjective_not_injective (Quot.lift (Quot.mk r') h) ?_ ?_
  · rintro ⟨x⟩
    exact ⟨Quot.mk r x, rfl⟩
  · intro hi
    exact hab (hi hab')

private theorem card_le_add {D : Type} [Finite D] {r r' : D → D → Prop} (a b : D)
    (h : ∀ x y, r' x y → Quot.mk r x = Quot.mk r y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    Nat.card (Quot r) ≤ Nat.card (Quot r') + 1 := by
  classical
  let k : D → Quot r := fun x => if Quot.mk r x = Quot.mk r b then Quot.mk r a else Quot.mk r x
  have hk : ∀ x y, r' x y → k x = k y := by
    intro x y hxy
    rcases h x y hxy with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k, e]
    · simp [k]
    · simp [k]
  have := Nat.card_le_card_of_surjective (α := Option (Quot r'))
    (fun o => o.elim (Quot.mk r b) (Quot.lift k hk)) (by
      rintro ⟨x⟩
      by_cases hx : Quot.mk r x = Quot.mk r b
      · exact ⟨none, hx.symm⟩
      · exact ⟨some (Quot.mk r' x), by simp [k, hx]⟩)
  simpa [Finite.card_option] using this

private theorem orb_step {D : Type} (f : D → D) (x : D) :
    (Quot.mk _ (f x) : Orb f) = Quot.mk _ x := Eq.symm (qs (fun x y => y = f x) rfl)

private theorem orb_iter {D : Type} (f : D → D) (k : ℕ) (x : D) :
    (Quot.mk _ (f^[k] x) : Orb f) = Quot.mk _ x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', orb_step, ih]


private theorem swap_up {D : Type} [Finite D] [DecidableEq D] (f : Perm D) (a b : D) :
    Nat.card (Orb (f * swap a b)) ≤ Nat.card (Orb f) + 1 := by
  let r1 : D → D → Prop := fun x y => y = (f * swap a b) x ∨ (x = a ∧ y = b)
  have h1 : Nat.card (Orb (f * swap a b)) ≤ Nat.card (Quot r1) + 1 := by
    refine card_le_add a b ?_
    rintro x y (h | h)
    · exact Or.inl (Quot.sound h)
    · exact Or.inr (Or.inl h)
  have e : (Quot.mk r1 a) = Quot.mk r1 b := Quot.sound (Or.inr ⟨rfl, rfl⟩)
  have ha : (Quot.mk r1 a) = Quot.mk r1 (f b) := Quot.sound (Or.inl (by simp))
  have hb : (Quot.mk r1 b) = Quot.mk r1 (f a) := Quot.sound (Or.inl (by simp))
  have h2 : Nat.card (Quot r1) ≤ Nat.card (Orb f) := by
    refine card_le_of_rel ?_
    rintro x y rfl
    by_cases hx : x = a
    · subst hx; exact e.trans hb
    by_cases hy : x = b
    · subst hy; exact e.symm.trans ha
    exact Quot.sound (Or.inl (by simp [swap_apply_of_ne_of_ne hx hy]))
  omega

private theorem swap_down {D : Type} [Finite D] [DecidableEq D] (f : Perm D) (a b : D)
    (h : (Quot.mk _ a : Orb f) ≠ Quot.mk _ b) :
    Nat.card (Orb (f * swap a b)) + 1 ≤ Nat.card (Orb f) := by
  let g := f * swap a b
  have hgb : g b = f a := by simp [g]
  have hga : g a = f b := by simp [g]
  have hg (x : D) (h1 : x ≠ a) (h2 : x ≠ b) : g x = f x := by
    simp [g, swap_apply_of_ne_of_ne h1 h2]
  have hab : (Quot.mk _ a : Orb g) = Quot.mk _ b := by
    by_contra hn
    have key : ∀ k : ℕ, (Quot.mk _ (f^[k+1] b) : Orb g) = Quot.mk _ a := by
      intro k
      induction k with
      | zero =>
        have := orb_step g a
        rw [hga] at this
        simpa using this
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have n1 : f^[k+1] b ≠ a := by
          intro e
          apply h
          rw [← orb_iter f (k+1) b, e]
        have n2 : f^[k+1] b ≠ b := by
          intro e
          apply hn
          rw [← ih, e]
        rw [← hg _ n1 n2, orb_step, ih]
    have hk := key (orderOf f - 1)
    have hp : 0 < orderOf f := orderOf_pos f
    rw [Nat.sub_add_cancel hp, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one] at hk
    exact hn hk.symm
  refine card_lt_of_rel (r := fun x y => y = f x) (r' := fun x y => y = g x) ?_ h hab
  rintro x y rfl
  by_cases hx : x = a
  · subst hx
    rw [← hgb, orb_step]
    exact hab
  by_cases hy : x = b
  · subst hy
    rw [← hga, orb_step]
    exact hab.symm
  rw [← hg x hx hy, orb_step]

private theorem swap_mul_eq {D : Type} [DecidableEq D] (f : Perm D) (a b : D) :
    swap a b * f = f * swap (f⁻¹ a) (f⁻¹ b) := by
  ext x
  simp only [Perm.mul_apply, swap_apply_def, Perm.eq_inv_iff_eq]
  split_ifs <;> simp

private theorem swap_down_left {D : Type} [Finite D] [DecidableEq D] (f : Perm D) (a b : D)
    (h : (Quot.mk _ a : Orb f) ≠ Quot.mk _ b) :
    Nat.card (Orb (swap a b * f)) + 1 ≤ Nat.card (Orb f) := by
  rw [swap_mul_eq]
  apply swap_down
  intro e
  apply h
  rw [← orb_step f (f⁻¹ a), ← orb_step f (f⁻¹ b)] at e
  simpa using e

private theorem genus {D : Type} [Fintype D] [DecidableEq D] (s : Perm D) :
    ∀ (k : ℕ) (a : Perm D), (∀ x, a (a x) = x) → a.support.card = k →
      2 * (Nat.card (Orb s) + Nat.card (Orb (s * a))) ≤ k + 4 * Nat.card (Quot (Rel s a)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a ha hk
  by_cases h1 : a = 1
  · subst h1
    have : Nat.card (Orb s) ≤ Nat.card (Quot (Rel s (1 : Perm D))) := by
      refine card_le_of_rel ?_
      rintro x y (rfl | rfl)
      · exact Quot.sound rfl
      · rfl
    simp only [mul_one]
    omega
  obtain ⟨u, hu⟩ : ∃ u, a u ≠ u := by
    by_contra! h
    exact h1 (Equiv.ext h)
  let a0 := a * swap u (a u)
  have a0u : a0 u = u := by simp [a0, ha]
  have a0v : a0 (a u) = a u := by simp [a0]
  have a0x (x : D) (h1 : x ≠ u) (h2 : x ≠ a u) : a0 x = a x := by
    simp [a0, swap_apply_of_ne_of_ne h1 h2]
  have hinv : ∀ x, a0 (a0 x) = x := by
    intro x
    by_cases h1 : x = u
    · rw [h1, a0u, a0u]
    by_cases h2 : x = a u
    · rw [h2, a0v, a0v]
    rw [a0x x h1 h2, a0x, ha]
    · intro h; apply h2; rw [← h, ha]
    · intro h; exact h1 (a.injective h)
  have hsup : a.support = insert u (insert (a u) a0.support) := by
    ext x
    simp only [Finset.mem_insert, Perm.mem_support]
    by_cases h1 : x = u
    · simp [h1, hu]
    by_cases h2 : x = a u
    · simp [h2, ha, hu.symm]
    simp [h1, h2, a0x x h1 h2]
  have hcard : a.support.card = a0.support.card + 2 := by
    rw [hsup, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · simp [a0v]
    · simp [a0u, hu.symm]
  have hI := ih a0.support.card (by omega) a0 hinv rfl
  have hφ : s * a = (s * a0) * swap u (a u) := by
    simp [a0, mul_assoc]
  have hrel : ∀ x y, Rel s a x y → Quot.mk (Rel s a0) x = Quot.mk (Rel s a0) y ∨
      (x = u ∧ y = a u) ∨ (x = a u ∧ y = u) := by
    rintro x y (h | h)
    · exact Or.inl (Quot.sound (Or.inl h))
    by_cases h1 : x = u
    · exact Or.inr (Or.inl ⟨h1, by rw [h, h1]⟩)
    by_cases h2 : x = a u
    · exact Or.inr (Or.inr ⟨h2, by rw [h, h2, ha]⟩)
    exact Or.inl (Quot.sound (Or.inr (by rw [h, a0x x h1 h2])))
  by_cases hc : (Quot.mk _ u : Orb (s * a0)) = Quot.mk _ (a u)
  · have hN := swap_up (s * a0) u (a u)
    rw [← hφ] at hN
    have hs : ∀ x, Quot.mk (Rel s a0) (s x) = Quot.mk (Rel s a0) x :=
      fun x => Eq.symm (qs (Rel s a0) (Or.inl rfl))
    have hc' : Quot.mk (Rel s a0) u = Quot.mk (Rel s a0) (a u) := by
      let F : Orb (s * a0) → Quot (Rel s a0) := Quot.lift (Quot.mk _) (by
        rintro x y rfl
        exact (qs (Rel s a0) (Or.inr rfl : Rel s a0 x (a0 x))).trans
          (qs (Rel s a0) (Or.inl rfl : Rel s a0 (a0 x) (s (a0 x)))))
      exact congrArg F hc
    have hK : Nat.card (Quot (Rel s a0)) ≤ Nat.card (Quot (Rel s a)) := by
      refine card_le_of_rel ?_
      intro x y hxy
      rcases hrel x y hxy with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact hc'
      · exact hc'.symm
    omega
  · have hN := swap_down (s * a0) u (a u) hc
    rw [← hφ] at hN
    have hK := card_le_add (r := Rel s a0) (r' := Rel s a) u (a u) hrel
    omega


private theorem circ_iff {D : Type} (f : D → D) (c : List D) :
    Circ f c ↔ c ≠ [] ∧ c.map f = c.rotate 1 := by
  refine and_congr_right fun hne => ⟨fun h => ?_, fun h i => ?_⟩
  · apply List.ext_get (by simp)
    intro i h1 h2
    have := h ⟨i, by simpa using h1⟩
    simpa [List.getElem_rotate] using this
  · have h1 : i.val < (c.map f).length := by simp
    have h2 : (c.map f)[i.val] = (c.rotate 1)[i.val]'(by simp) := by simp [h]
    simpa [List.getElem_rotate] using h2

private theorem circ_rotate {D : Type} {f : D → D} {c : List D} (h : Circ f c) (n : ℕ) :
    Circ f (c.rotate n) := by
  rw [circ_iff] at h ⊢
  refine ⟨by simpa using h.1, ?_⟩
  rw [List.map_rotate, h.2, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

private theorem circ_mem {D : Type} {f : D → D} {c : List D} (hc : Circ f c) {d : D} (hd : d ∈ c) :
    f d ∈ c := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  rw [hc.2 i]
  exact List.get_mem _ _

private theorem circ_congr {D : Type} {f h : D → D} {c : List D} (hc : Circ f c)
    (e : ∀ x ∈ c, h x = f x) : Circ h c :=
  ⟨hc.1, fun i => (e _ (List.get_mem _ _)).trans (hc.2 i)⟩

private theorem circ_cut {D : Type} [DecidableEq D] (f : D → D) (p : D) (pre post : List D)
    (h : Circ f (pre ++ p :: post)) (hn : (pre ++ p :: post).Nodup) (hne : pre ++ post ≠ []) :
    Circ (fun x => swap p (f p) (f x)) (pre ++ post) := by
  have h' := circ_rotate h pre.length
  rw [List.rotate_append_length_eq, List.cons_append] at h'
  have hn' : (p :: (post ++ pre)).Nodup := by
    have := (List.nodup_rotate (n := pre.length)).mpr hn
    rwa [List.rotate_append_length_eq, List.cons_append] at this
  suffices hs : Circ (fun x => swap p (f p) (f x)) (post ++ pre) by
    have := circ_rotate hs post.length
    rwa [List.rotate_append_length_eq] at this
  have hne' : post ++ pre ≠ [] := by
    intro e; apply hne
    simp only [List.append_eq_nil_iff] at e ⊢
    exact e.symm
  generalize post ++ pre = l at *
  cases l with
  | nil => exact absurd rfl hne'
  | cons z l =>
    rw [circ_iff] at h' ⊢
    refine ⟨hne', ?_⟩
    have hm := h'.2
    simp only [List.map_cons, List.rotate_cons_succ, List.rotate_zero, List.cons_append] at hm
    obtain ⟨h1, h2⟩ := List.cons.inj hm
    have e : (z :: l).map (fun x => swap p (f p) (f x)) = ((z :: l).map f).map (swap p (f p)) := by
      simp
    rw [e, List.map_cons, h2, h1]
    simp only [List.map_append, List.map_cons, List.map_nil, swap_apply_left,
      List.rotate_cons_succ, List.rotate_zero]
    congr 1
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn'
    refine swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl; exact hn'.1.2 hx
    · rintro rfl; exact hn'.2.1 hx

private theorem circ_keep {D : Type} [DecidableEq D] (f : D → D) (hf : Function.Injective f) (p : D)
    (c : List D) (h : Circ f c) (hp : p ∉ c) :
    Circ (fun x => swap p (f p) (f x)) c := by
  refine circ_congr h fun x hx => swap_apply_of_ne_of_ne ?_ ?_
  · intro e; exact hp (e ▸ circ_mem h hx)
  · intro e; exact hp (hf e ▸ hx)

private theorem circ_orb {D : Type} {f : D → D} {l : List D} (h : Circ f l) {x y : D}
    (hx : x ∈ l) (hy : y ∈ l) : (Quot.mk _ x : Orb f) = Quot.mk _ y := by
  have key : ∀ (i : ℕ) (hi : i < l.length),
      (Quot.mk _ l[i] : Orb f) = Quot.mk _ (l[0]'(by omega)) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have := h.2 ⟨i, by omega⟩
      simp only [List.get_eq_getElem, Nat.mod_eq_of_lt hi] at this
      rw [← this, orb_step, ih]
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [key i hi, key j hj]

private theorem count_circ {D : Type} [Finite D] (f : D → D) (L : List (List D))
    (hn : L.flatten.Nodup) (hall : ∀ d, d ∈ L.flatten) (hc : ∀ c ∈ L, Circ f c) :
    Nat.card (Orb f) = L.length := by
  classical
  have hex (d : D) : ∃ i : Fin L.length, d ∈ L.get i := by
    obtain ⟨c, hc, hd⟩ := List.mem_flatten.mp (hall d)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    exact ⟨i, hd⟩
  have huniq {d : D} {i j : Fin L.length} (hi : d ∈ L.get i) (hj : d ∈ L.get j) : i = j := by
    by_contra hij
    have hp := (List.nodup_flatten.mp hn).2
    rw [List.pairwise_iff_get] at hp
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp i j h hi hj
    · exact hp j i h hj hi
  choose ix hix using hex
  have hstep : ∀ x y, y = f x → ix x = ix y := by
    rintro x y rfl
    exact huniq (circ_mem (hc _ (List.get_mem _ _)) (hix x)) (hix (f x))
  let F : Orb f → Fin L.length := Quot.lift ix hstep
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      have h' : ix x = ix y := h
      exact circ_orb (hc _ (List.get_mem _ _)) (hix x) (h' ▸ hix y)
    · intro i
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (hc _ (List.get_mem L i)).1
      exact ⟨Quot.mk _ d, huniq (hix d) hd⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb), Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem exists_circ {D : Type} [Finite D] (f : Perm D) :
    ∃ L : List (List D), L.flatten.Nodup ∧ (∀ d, d ∈ L.flatten) ∧ ∀ c ∈ L, Circ f c := by
  classical
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (Orb f)
  have hpos (x : D) : 0 < Function.minimalPeriod f x := by
    apply Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos f)
    change f^[orderOf f] x = x
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  let cyc (x : D) : List D := (List.range (Function.minimalPeriod f x)).map (fun i => f^[i] x)
  have hcirc (x : D) : Circ f (cyc x) := by
    refine ⟨?_, ?_⟩
    · simpa [cyc] using (hpos x).ne'
    · rintro ⟨i, hi⟩
      simp only [cyc, List.get_eq_getElem, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  have horb {x d : D} (hd : d ∈ cyc x) : (Quot.mk _ d : Orb f) = Quot.mk _ x := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    exact orb_iter f i x
  have hself (x : D) : x ∈ cyc x := List.mem_map.mpr ⟨0, by simpa using hpos x, rfl⟩
  have hmem (x y : D) (h : (Quot.mk _ x : Orb f) = Quot.mk _ y) : x ∈ cyc y := by
    let P : Orb f → Prop := Quot.lift (fun z => z ∈ cyc y) (by
      rintro a b rfl
      refine propext ⟨circ_mem (hcirc y), fun h => ?_⟩
      have : ∀ k, f^[k+1] a ∈ cyc y := by
        intro k
        induction k with
        | zero => exact h
        | succ k ih => rw [Function.iterate_succ_apply']; exact circ_mem (hcirc y) ih
      have := this (orderOf f - 1)
      rw [Nat.sub_add_cancel (orderOf_pos f), Equiv.Perm.iterate_eq_pow,
        pow_orderOf_eq_one] at this
      exact this)
    have : P (Quot.mk _ x) := by rw [h]; exact hself y
    exact this
  refine ⟨(Finset.univ : Finset (Orb f)).toList.map (fun c => cyc c.out), ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj h
      exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) h
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList _).imp ?_
      intro a b hab x hx hy
      apply hab
      rw [← Quot.out_eq a, ← Quot.out_eq b]
      exact (horb hx).symm.trans (horb hy)
  · intro d
    refine List.mem_flatten.mpr ⟨cyc (Quot.mk _ d : Orb f).out, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, by simp, rfl⟩
    · exact hmem _ _ (Quot.out_eq _).symm
  · intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact hcirc _

/-- Restrict to an invariant set. -/
private theorem restrict {n : ℕ} (C : Fin n → Prop) :
    ∃ (m : ℕ) (g : Fin m → Fin n), Function.Injective g ∧ (∀ x, C x ↔ ∃ y, g y = x) ∧
      ∀ f : Perm (Fin n), (∀ x, C x ↔ C (f x)) →
        ∃ f' : Perm (Fin m), ∀ y, g (f' y) = f (g y) := by
  classical
  let e := Fintype.equivFin {x // C x}
  refine ⟨_, fun y => (e.symm y).1, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro x
    exact ⟨fun h => ⟨e ⟨x, h⟩, by simp⟩, by rintro ⟨y, rfl⟩; exact (e.symm y).2⟩
  · intro f hf
    refine ⟨(e.symm.trans (f.subtypePerm fun x => (hf x).symm)).trans e, fun y => ?_⟩
    simp

private theorem lift_list {α β : Type} (g : α → β) (l : List β) (h : ∀ x ∈ l, ∃ y, g y = x) :
    ∃ l' : List α, l'.map g = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨y, rfl⟩ := h a (by simp)
    obtain ⟨l', rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨y :: l', rfl⟩

private theorem lift_faces {α β : Type} (g : α → β) (l : List (Bool × List β))
    (h : ∀ c ∈ l, ∀ x ∈ c.2, ∃ y, g y = x) :
    ∃ l' : List (Bool × List α), l'.map (fun c => (c.1, c.2.map g)) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := lift_list g a.2 (h a (by simp))
    obtain ⟨l', rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨(a.1, b) :: l', by simp [hb]⟩

private theorem circ_lift {α β : Type} {g : α → β} (hg : Function.Injective g) {f : β → β} {f' : α → α}
    (h : ∀ y, g (f' y) = f (g y)) {c : List α} (hc : Circ f (c.map g)) : Circ f' c := by
  rw [circ_iff] at hc ⊢
  refine ⟨by simpa using hc.1, ?_⟩
  apply List.map_injective_iff.mpr hg
  rw [List.map_rotate, ← hc.2]
  simp [Function.comp_def, h]

private theorem reach {D : Type} [Finite D] (s a : Perm D) {x y : D}
    (h : Quot.mk (Rel s a) x = Quot.mk (Rel s a) y) : Relation.ReflTransGen (Rel s a) x y := by
  have it (f : Perm D) (hf : ∀ z, Rel s a z (f z)) (z : D) :
      Relation.ReflTransGen (Rel s a) (f z) z := by
    have : ∀ k, Relation.ReflTransGen (Rel s a) (f z) (f^[k+1] z) := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tail (hf _)
    have := this (orderOf f - 1)
    rw [Nat.sub_add_cancel (orderOf_pos f), Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one] at this
    exact this
  have h' := Quot.eqvGen_exact h
  clear h
  have : Relation.ReflTransGen (Rel s a) x y ∧ Relation.ReflTransGen (Rel s a) y x := by
    induction h' with
    | rel x y h =>
      refine ⟨.single h, ?_⟩
      rcases h with rfl | rfl
      · exact it s (fun _ => Or.inl rfl) x
      · exact it a (fun _ => Or.inr rfl) x
    | refl => exact ⟨.refl, .refl⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, ih2.2.trans ih1.2⟩
  exact this.1

/-- Classes inside an invariant set are not merged outside it. -/
private theorem pull_rel {α β : Type} {g : α → β} (hg : Function.Injective g) {r : β → β → Prop}
    {r' : α → α → Prop} (hr : ∀ x y, r (g x) (g y) → r' x y)
    (hC : ∀ x y, r x y → ((∃ u, g u = x) ↔ ∃ u, g u = y)) {x y : α}
    (h : Quot.mk r (g x) = Quot.mk r (g y)) : Quot.mk r' x = Quot.mk r' y := by
  classical
  let k : β → Option (Quot r') := fun z => if h : ∃ u, g u = z then some (Quot.mk r' h.choose) else none
  have hk (u : α) : k (g u) = some (Quot.mk r' u) := by
    have h : ∃ v, g v = g u := ⟨u, rfl⟩
    have := hg h.choose_spec
    simp only [k, dif_pos h, this]
  let F : Quot r → Option (Quot r') := Quot.lift k (by
    intro a b hab
    by_cases ha : ∃ u, g u = a
    · obtain ⟨v, rfl⟩ := (hC a b hab).mp ha
      obtain ⟨u, rfl⟩ := ha
      rw [hk, hk]
      exact congrArg some (Quot.sound (hr _ _ hab))
    · have hb : ¬ ∃ u, g u = b := fun h => ha ((hC a b hab).mpr h)
      simp only [k, dif_neg ha, dif_neg hb])
  have := congrArg F h
  change k (g x) = k (g y) at this
  rw [hk, hk] at this
  exact Option.some.inj this

private theorem quot_swap {D : Type} [DecidableEq D] {r : D → D → Prop} {a b : D}
    (h : Quot.mk r a = Quot.mk r b) (z : D) : Quot.mk r (swap a b z) = Quot.mk r z := by
  by_cases h1 : z = a
  · rw [h1, swap_apply_left, h]
  by_cases h2 : z = b
  · rw [h2, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne h1 h2]

private theorem f2_facts {D : Type} [DecidableEq D] (f : Perm D) (p q : D) (hff : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) (h1 : p ≠ q) (h2 : f p ≠ q) (f2 : Perm D)
    (hf2 : f2 = swap (f p) (f q) * swap p (f p) * swap q (f q) * f) :
    f2 p = p ∧ f2 q = q ∧ f2 (f p) = f q ∧ f2 (f q) = f p ∧
      ∀ z, z ≠ p → z ≠ q → z ≠ f p → z ≠ f q → f2 z = f z := by
  have h3 : f p ≠ f q := fun h => h1 (f.injective h)
  have h4 : p ≠ f q := fun h => h2 (by rw [h, hff])
  have h5 := hne p
  have h6 := hne q
  subst hf2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne h2 h3, swap_apply_right, swap_apply_of_ne_of_ne h5.symm h4]
  · simp only [Perm.mul_apply]
    rw [swap_apply_right, swap_apply_of_ne_of_ne h1.symm h2.symm,
      swap_apply_of_ne_of_ne h2.symm h6.symm]
  · simp only [Perm.mul_apply]
    rw [hff, swap_apply_of_ne_of_ne h1 h4, swap_apply_left, swap_apply_left]
  · simp only [Perm.mul_apply]
    rw [hff, swap_apply_left, swap_apply_of_ne_of_ne h4.symm h3.symm, swap_apply_right]
  · intro z a1 a2 a3 a4
    simp only [Perm.mul_apply]
    have b1 : f z ≠ p := fun h => a3 (by rw [← h, hff])
    have b2 : f z ≠ q := fun h => a4 (by rw [← h, hff])
    have b3 : f z ≠ f p := fun h => a1 (f.injective h)
    have b4 : f z ≠ f q := fun h => a2 (f.injective h)
    rw [swap_apply_of_ne_of_ne b2 b4, swap_apply_of_ne_of_ne b1 b3,
      swap_apply_of_ne_of_ne b3 b4]

private theorem t3_facts {D : Type} [DecidableEq D] (f t : Perm D) (p q y : D) (hff : ∀ x, f (f x) = x)
    (hne : ∀ x, f x ≠ x) (h1 : p ≠ q) (h2 : f p ≠ q) (hq : t (f p) = q) (hy : t (f q) = y)
    (hyp : y ≠ p) (hyq : y ≠ q) (f2 t3 : Perm D)
    (hf2 : f2 = swap (f p) (f q) * swap p (f p) * swap q (f q) * f)
    (ht3 : t3 = swap p y * (t * swap (f p) q * swap p (f q))) :
    t3 p = p ∧ t3 q = q ∧ ∀ z, t3 (f2 z) = swap q y (swap p q (t (f z))) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := f2_facts f p q hff hne h1 h2 f2 hf2
  have h3 : f p ≠ f q := fun h => h1 (f.injective h)
  have h4 : p ≠ f q := fun h => h2 (by rw [h, hff])
  have h5 := hne p
  have h6 := hne q
  have k (z : D) : t3 z = swap p y (t (swap (f p) q (swap p (f q) z))) := by
    rw [ht3]; rfl
  have kp : t3 p = p := by
    rw [k, swap_apply_left, swap_apply_of_ne_of_ne h3.symm h6, hy, swap_apply_right]
  have kq : t3 q = q := by
    rw [k, swap_apply_of_ne_of_ne h1.symm h6.symm, swap_apply_right, hq,
      swap_apply_of_ne_of_ne h1.symm hyq.symm]
  refine ⟨kp, kq, fun z => ?_⟩
  by_cases a1 : z = p
  · rw [a1, e1, kp, hq, swap_apply_right, swap_apply_of_ne_of_ne h1 hyp.symm]
  by_cases a2 : z = q
  · rw [a2, e2, kq, hy, swap_apply_of_ne_of_ne hyp hyq, swap_apply_right]
  have c1 : t (f z) ≠ q := by
    rw [← hq]; exact fun h => a1 (f.injective (t.injective h))
  have c2 : t (f z) ≠ y := by
    rw [← hy]; exact fun h => a2 (f.injective (t.injective h))
  have key : swap p y (t (f z)) = swap q y (swap p q (t (f z))) := by
    by_cases c3 : t (f z) = p
    · rw [c3, swap_apply_left, swap_apply_left, swap_apply_left]
    · rw [swap_apply_of_ne_of_ne c3 c2, swap_apply_of_ne_of_ne c3 c1,
        swap_apply_of_ne_of_ne c1 c2]
  rw [← key, k]
  by_cases a3 : z = f p
  · rw [a3, e3, swap_apply_right, swap_apply_of_ne_of_ne h5.symm h1, hff]
  by_cases a4 : z = f q
  · rw [a4, e4, swap_apply_of_ne_of_ne h5 h3, swap_apply_left, hff]
  rw [e5 z a1 a2 a3 a4]
  have b1 : f z ≠ p := fun h => a3 (by rw [← h, hff])
  have b2 : f z ≠ q := fun h => a4 (by rw [← h, hff])
  have b3 : f z ≠ f p := fun h => a1 (f.injective h)
  have b4 : f z ≠ f q := fun h => a2 (f.injective h)
  rw [swap_apply_of_ne_of_ne b1 b4, swap_apply_of_ne_of_ne b3 b2]

private theorem fixed_ne {D : Type} {r : D → D → Prop} {p z : D} (h : ∀ x y, r x y → (x = p ↔ y = p))
    (hz : z ≠ p) : Quot.mk r z ≠ Quot.mk r p := by
  intro e
  have := congrArg (Quot.lift (fun x => x = p) (fun x y hxy => propext (h x y hxy))) e
  exact hz (by simpa using this)

private theorem fixed_iff {D : Type} (f : Perm D) {p : D} (hp : f p = p) (x : D) : x = p ↔ f x = p :=
  ⟨fun h => by rw [h, hp], fun h => f.injective (h.trans hp.symm)⟩

private theorem t3_count {D : Type} [Finite D] [DecidableEq D] (t t3 : Perm D) (p q y a b : D)
    (h1 : a ≠ q) (hyp : y ≠ p) (hq : t a = q) (hp3 : t3 p = p)
    (hbp : b ≠ p) 
    (ht3 : t3 = swap p y * (t * swap a q * swap p b)) :
    Nat.card (Orb t) + 1 ≤ Nat.card (Orb t3) ∧
      (Nat.card (Orb t) + 3 ≤ Nat.card (Orb t3) ∨ (Quot.mk _ y : Orb t3) = Quot.mk _ b) := by
  let t1 := t * swap a q
  let t2 := t1 * swap p b
  have r1 : t = t1 * swap a q := by simp [t1, mul_assoc]
  have r2 : t1 = t2 * swap p b := by simp [t2, mul_assoc]
  have r3 : t2 = swap p y * t3 := by rw [ht3, ← mul_assoc, swap_mul_self, one_mul]
  have f1 : t1 q = q := by simp [t1, hq]
  have s1 := swap_down t1 a q (fixed_ne (fun x y h => by rw [h]; exact fixed_iff t1 f1 x) h1)
  rw [← r1] at s1
  have s3 := swap_down_left t3 p y
    (fixed_ne (fun x y h => by rw [h]; exact fixed_iff t3 hp3 x) hyp).symm
  rw [← r3] at s3
  by_cases hc : (Quot.mk _ p : Orb t2) = Quot.mk _ b
  · have s2 := swap_up t2 p b
    rw [← r2] at s2
    refine ⟨by omega, Or.inr ?_⟩
    let F : Orb t2 → Orb t3 := Quot.lift
      (fun z => if z = p then (Quot.mk _ y : Orb t3) else Quot.mk _ z) (by
        rintro x z rfl
        have hx : t3 x = swap p y (t2 x) := by rw [ht3]; rfl
        have hy2 : t2 p = y := by
          have : t3 p = swap p y (t2 p) := by rw [ht3]; rfl
          rw [hp3] at this
          have := congrArg (swap p y) this
          simpa using this.symm
        by_cases h1 : x = p
        · rw [if_pos h1, h1, hy2, if_neg hyp]
        rw [if_neg h1, ← orb_step t3 x, hx]
        by_cases h2 : t2 x = p
        · rw [if_pos h2, h2, swap_apply_left]
        have h3 : t2 x ≠ y := by rw [← hy2]; exact fun h => h1 (t2.injective h)
        rw [if_neg h2, swap_apply_of_ne_of_ne h2 h3])
    have := congrArg F hc
    simpa [F, hbp] using this
  · have s2 := swap_down t2 p b hc
    rw [← r2] at s2
    exact ⟨by omega, Or.inl (by omega)⟩

private theorem K_bound {D : Type} [Finite D] [DecidableEq D] (f t f2 t3 : Perm D) (p q y : D)
    (hf2 : f2 = swap (f p) (f q) * swap p (f p) * swap q (f q) * f)
    (ht3 : t3 = swap p y * (t * swap (f p) q * swap p (f q)))
    (e3 : f2 (f p) = f q)
    (conn : ∀ d e, Relation.ReflTransGen (fun x y => y = t x ∨ y = f x) d e) :
    Nat.card (Quot (Rel t3 f2)) ≤ 4 ∧
      ((Quot.mk _ y : Orb t3) = Quot.mk _ (f q) → Nat.card (Quot (Rel t3 f2)) ≤ 3) := by
  let r1 : D → D → Prop := fun a b => Rel t3 f2 a b ∨ (a = y ∧ b = f q)
  let r2 : D → D → Prop := fun a b => r1 a b ∨ (a = p ∧ b = y)
  let r3 : D → D → Prop := fun a b => r2 a b ∨ (a = q ∧ b = f q)
  have k1 : Nat.card (Quot (Rel t3 f2)) ≤ Nat.card (Quot r1) + 1 :=
    card_le_add y (f q) fun a b h => h.imp Quot.sound Or.inl
  have k2 : Nat.card (Quot r1) ≤ Nat.card (Quot r2) + 1 :=
    card_le_add p y fun a b h => h.imp Quot.sound Or.inl
  have k3 : Nat.card (Quot r2) ≤ Nat.card (Quot r3) + 1 :=
    card_le_add q (f q) fun a b h => h.imp Quot.sound Or.inl
  have T (z : D) : Quot.mk r3 (t3 z) = Quot.mk r3 z :=
    Eq.symm (qs r3 (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
  have F (z : D) : Quot.mk r3 (f2 z) = Quot.mk r3 z :=
    Eq.symm (qs r3 (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  have q1 : Quot.mk r3 y = Quot.mk r3 (f q) := Quot.sound (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))
  have q2 : Quot.mk r3 p = Quot.mk r3 y := Quot.sound (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have q3 : Quot.mk r3 q = Quot.mk r3 (f q) := Quot.sound (Or.inr ⟨rfl, rfl⟩)
  have q4 : Quot.mk r3 (f p) = Quot.mk r3 (f q) := by rw [← e3, F]
  have hf (z : D) : Quot.mk r3 (f z) = Quot.mk r3 z := by
    rw [← F z, hf2]
    simp only [Perm.mul_apply]
    rw [quot_swap q4, quot_swap ((q2.trans q1).trans q4.symm), quot_swap q3]
  have ht (z : D) : Quot.mk r3 (t z) = Quot.mk r3 z := by
    have h := T (swap p (f q) (swap (f p) q z))
    rw [ht3] at h
    simp only [Perm.mul_apply, swap_apply_self] at h
    rw [quot_swap q2, quot_swap (q2.trans q1), quot_swap (q4.trans q3.symm)] at h
    exact h
  have k4 : Nat.card (Quot r3) ≤ 1 := by
    have : Subsingleton (Quot r3) := by
      refine ⟨?_⟩
      rintro ⟨a⟩ ⟨b⟩
      induction conn a b with
      | refl => rfl
      | tail _ h ih =>
        rcases h with rfl | rfl
        · exact ih.trans (ht _).symm
        · exact ih.trans (hf _).symm
    exact Finite.card_le_one_iff_subsingleton.mpr this
  refine ⟨by omega, fun h => ?_⟩
  have : Nat.card (Quot (Rel t3 f2)) ≤ Nat.card (Quot r1) := by
    refine card_le_of_rel ?_
    rintro a b (h' | ⟨rfl, rfl⟩)
    · exact Quot.sound h'
    · exact congrArg (Quot.lift (Quot.mk (Rel t3 f2)) fun a b h => Quot.sound (Or.inl h)) h
  omega
private theorem circ_next {D : Type} {f : D → D} {pre post : List D} {a b : D}
    (h : Circ f (pre ++ a :: b :: post)) : f a = b := by
  have h' := (circ_iff _ _).mp (circ_rotate h pre.length)
  rw [List.rotate_append_length_eq] at h'
  have := h'.2
  simp only [List.cons_append, List.map_cons, List.rotate_cons_succ, List.rotate_zero] at this
  exact (List.cons.inj this).1

private theorem split_orb {α β γ : Type} [Finite α] [Finite β] (g : α → γ) (g' : β → γ)
    (hcov : ∀ z, (∃ u, g u = z) ∨ ∃ u, g' u = z) (f : γ → γ) (fa : α → α) (fb : β → β)
    (ha : ∀ u, g (fa u) = f (g u)) (hb : ∀ u, g' (fb u) = f (g' u)) :
    Nat.card (Orb f) ≤ Nat.card (Orb fa) + Nat.card (Orb fb) := by
  rw [← Nat.card_sum]
  let F : Orb fa → Orb f := Quot.lift (fun u => Quot.mk _ (g u)) (by
    rintro x y rfl
    show (Quot.mk _ (g x) : Orb f) = Quot.mk _ (g (fa x))
    rw [ha, orb_step])
  let F' : Orb fb → Orb f := Quot.lift (fun u => Quot.mk _ (g' u)) (by
    rintro x y rfl
    show (Quot.mk _ (g' x) : Orb f) = Quot.mk _ (g' (fb x))
    rw [hb, orb_step])
  refine Nat.card_le_card_of_surjective (Sum.elim F F') ?_
  rintro ⟨z⟩
  rcases hcov z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨Sum.inl (Quot.mk _ u), rfl⟩
  · exact ⟨Sum.inr (Quot.mk _ u), rfl⟩

private theorem core {n : ℕ} (f t : Perm (Fin n)) (hff : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x)
    (vs : List (List (Fin n))) (inside : List (Bool × List (Fin n)))
    (pre post : List (Fin n)) (p q : Fin n)
    (hv : vs.flatten.Perm (List.finRange n))
    (hF : ((pre ++ p :: q :: post) :: inside.map Prod.snd).flatten.Perm (List.finRange n))
    (hvc : ∀ c ∈ vs, Circ t c)
    (hfc : ∀ c ∈ (pre ++ p :: q :: post) :: inside.map Prod.snd, Circ (t ∘ f) c)
    (conn : ∀ d e, Relation.ReflTransGen (fun x y => y = t x ∨ y = f x) d e)
    (eul : 2 * (vs.length + inside.length) = n + 2) (hpq : f p ≠ q) (hnil : pre ++ post ≠ []) :
    ∃ (m : ℕ) (g : Fin m → Fin n) (f' t' : Perm (Fin m)) (vs' : List (List (Fin m)))
      (out' : List (Fin m)) (ins' : List (Bool × List (Fin m))),
      (∀ z, f' (f' z) = z) ∧ (∀ z, f' z ≠ z) ∧
      (∀ z, g (f' z) = f (g z) ∨ (g z = f p ∧ g (f' z) = f q) ∨ (g z = f q ∧ g (f' z) = f p)) ∧
      vs'.flatten.Perm (List.finRange m) ∧
      (out' :: ins'.map Prod.snd).flatten.Perm (List.finRange m) ∧
      (∀ c ∈ vs', Circ t' c) ∧
      (∀ c ∈ out' :: ins'.map Prod.snd, Circ (t' ∘ f') c) ∧
      (∀ d e, Relation.ReflTransGen (fun x y => y = t' x ∨ y = f' x) d e) ∧
      2 * (vs'.length + ins'.length) = m + 2 ∧
      out'.map g = pre ++ post ∧
      (ins'.map fun c => (c.1, c.2.map g)).Sublist inside := by
  classical
  have hnd := hF.nodup_iff.mpr (List.nodup_finRange n)
  rw [List.flatten_cons] at hnd
  have hno : (pre ++ p :: q :: post).Nodup := (List.nodup_append.mp hnd).1
  have hdis := (List.nodup_append'.mp hnd).2.2
  have hco := hfc _ List.mem_cons_self
  have hq : t (f p) = q := circ_next (f := t ∘ f) hco
  obtain ⟨y, hyq', hymem⟩ : ∃ y, t (f q) = y ∧ y ∈ pre ++ post := by
    have hr := circ_rotate hco pre.length
    rw [List.rotate_append_length_eq] at hr
    cases hl : post ++ pre with
    | nil =>
      simp only [List.append_eq_nil_iff] at hl
      exact absurd (List.append_eq_nil_iff.mpr hl.symm) hnil
    | cons b l =>
      simp only [List.cons_append, hl] at hr
      refine ⟨b, circ_next (f := t ∘ f) (pre := [p]) hr, ?_⟩
      have : b ∈ post ++ pre := by rw [hl]; simp
      simpa [or_comm] using this
  have hperm : (pre ++ p :: q :: post).Perm (p :: q :: (pre ++ post)) :=
    List.perm_middle.trans (List.perm_middle.cons p)
  have hno2 := hperm.nodup_iff.mp hno
  simp only [List.nodup_cons, List.mem_cons, not_or] at hno2
  obtain ⟨⟨h1, hp0⟩, hq0, hno3⟩ := hno2
  have hyp : y ≠ p := fun h => hp0 (h ▸ hymem)
  have hyq : y ≠ q := fun h => hq0 (h ▸ hymem)
  let f2 : Perm (Fin n) := swap (f p) (f q) * swap p (f p) * swap q (f q) * f
  let t3 : Perm (Fin n) := swap p y * (t * swap (f p) q * swap p (f q))
  obtain ⟨e1, e2, e3, e4, e5⟩ := f2_facts f p q hff hne h1 hpq f2 rfl
  obtain ⟨u1, u2, u3⟩ := t3_facts f t p q y hff hne h1 hpq hq hyq' hyp hyq f2 t3 rfl rfl
  have h3 : f p ≠ f q := fun h => h1 (f.injective h)
  have h4 : f q ≠ p := fun h => hpq (by rw [← h, hff])
  have hN := t3_count t t3 p q y (f p) (f q) hpq hyp hq u1 h4 rfl
  have hK := K_bound f t f2 t3 p q y rfl rfl e3 conn
  -- faces of the folded map
  let φ : Fin n → Fin n := fun z => t3 (f2 z)
  have hφ : φ = fun x => swap q ((fun x => swap p ((t ∘ f) p) ((t ∘ f) x)) q)
      ((fun x => swap p ((t ∘ f) p) ((t ∘ f) x)) x) := by
    funext x
    simp only [φ, Function.comp_apply, hq, hyq', u3]
    rw [swap_apply_of_ne_of_ne hyp hyq]
  have hinj : Function.Injective (t ∘ f) := t.injective.comp f.injective
  have hco' : Circ φ (pre ++ post) := by
    rw [hφ]
    have c1 := circ_cut (t ∘ f) p pre (q :: post) hco hno (by simp)
    refine circ_cut _ q pre post c1 ?_ hnil
    exact ((List.perm_middle (l₁ := pre) (a := p) (l₂ := q :: post)).nodup_iff.mp hno).of_cons
  have hci' : ∀ c ∈ inside.map Prod.snd, Circ φ c := by
    intro c hc
    have hpc : p ∉ c := fun h => hdis (a := p) (by simp) (List.mem_flatten.mpr ⟨c, hc, h⟩)
    have hqc : q ∉ c := fun h => hdis (a := q) (by simp) (List.mem_flatten.mpr ⟨c, hc, h⟩)
    rw [hφ]
    exact circ_keep _ ((swap _ _).injective.comp hinj) q c
      (circ_keep _ hinj p c (hfc c (List.mem_cons_of_mem _ hc)) hpc) hqc
  let L : List (List (Fin n)) := [p] :: [q] :: (pre ++ post) :: inside.map Prod.snd
  have hLp : L.flatten.Perm (List.finRange n) := by
    refine List.Perm.trans ?_ hF
    simp only [L, List.flatten_cons]
    exact (hperm.symm.append_right _)
  have hNφ : Nat.card (Orb φ) = inside.length + 3 := by
    rw [count_circ φ L (hLp.nodup_iff.mpr (List.nodup_finRange n))
      (fun d => hLp.mem_iff.mpr (List.mem_finRange d))]
    · simp [L]
    · intro c hc
      simp only [L, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · rw [circ_iff]; simp [φ, e1, u1]
      · rw [circ_iff]; simp [φ, e2, u2]
      · exact hco'
      · exact hci' c hc
  have hNt : Nat.card (Orb t) = vs.length :=
    count_circ t vs (hv.nodup_iff.mpr (List.nodup_finRange n))
      (fun d => hv.mem_iff.mpr (List.mem_finRange d)) hvc
  -- the exterior component
  let R := Rel t3 f2
  have Rt (z : Fin n) : Quot.mk R (t3 z) = Quot.mk R z := Eq.symm (qs R (Or.inl rfl))
  have Rf (z : Fin n) : Quot.mk R (f2 z) = Quot.mk R z := Eq.symm (qs R (Or.inr rfl))
  have Rφ {x z : Fin n} (h : (Quot.mk _ x : Orb φ) = Quot.mk _ z) : Quot.mk R x = Quot.mk R z :=
    congrArg (Quot.lift (Quot.mk R) (by rintro a b rfl; exact ((Rt _).trans (Rf a)).symm)) h
  let C : Fin n → Prop := fun z => Quot.mk R z = Quot.mk R y
  have Ct (z : Fin n) : C z ↔ C (t3 z) := by simp only [C, Rt]
  have Cf (z : Fin n) : C z ↔ C (f2 z) := by simp only [C, Rf]
  obtain ⟨m, g, hg, hgC, hgl⟩ := restrict C
  obtain ⟨m', g', hg', hgC', hgl'⟩ := restrict fun z => ¬ C z
  obtain ⟨tC, htC⟩ := hgl t3 Ct
  obtain ⟨fC, hfC⟩ := hgl f2 Cf
  obtain ⟨tR, htR⟩ := hgl' t3 fun z => not_congr (Ct z)
  obtain ⟨fR, hfR⟩ := hgl' f2 fun z => not_congr (Cf z)
  have hCp : ¬ C p := fun h => fixed_ne (r := R) (p := p) (z := y) (by
    rintro a b (rfl | rfl)
    · exact fixed_iff t3 u1 a
    · exact fixed_iff f2 e1 a) hyp h.symm
  have hCq : ¬ C q := fun h => fixed_ne (r := R) (p := q) (z := y) (by
    rintro a b (rfl | rfl)
    · exact fixed_iff t3 u2 a
    · exact fixed_iff f2 e2 a) hyq h.symm
  have hcov : ∀ z, (∃ u, g u = z) ∨ ∃ u, g' u = z := by
    intro z
    by_cases h : C z
    · exact Or.inl ((hgC z).mp h)
    · exact Or.inr ((hgC' z).mp h)
  have hsz : m + m' = n := by
    have hb : Function.Bijective (Sum.elim g g') := by
      constructor
      · refine Function.Injective.sumElim hg hg' fun a b h => ?_
        exact (hgC' _).mpr ⟨b, rfl⟩ ((hgC _).mpr ⟨a, h⟩)
      · intro z
        rcases hcov z with ⟨u, h⟩ | ⟨u, h⟩
        · exact ⟨Sum.inl u, h⟩
        · exact ⟨Sum.inr u, h⟩
    simpa using Fintype.card_of_bijective hb
  have inv2 (z : Fin n) : f2 (f2 z) = z := by
    by_cases a1 : z = p
    · rw [a1, e1, e1]
    by_cases a2 : z = q
    · rw [a2, e2, e2]
    by_cases a3 : z = f p
    · rw [a3, e3, e4]
    by_cases a4 : z = f q
    · rw [a4, e4, e3]
    rw [e5 z a1 a2 a3 a4, e5, hff]
    · exact fun h => a3 (by rw [← h, hff])
    · exact fun h => a4 (by rw [← h, hff])
    · exact fun h => a1 (f.injective h)
    · exact fun h => a2 (f.injective h)
  have iC (z) : fC (fC z) = z := hg (by rw [hfC, hfC, inv2])
  have iR (z) : fR (fR z) = z := hg' (by rw [hfR, hfR, inv2])
  have gp (z) : g z ≠ p := fun h => hCp ((hgC p).mpr ⟨z, h⟩)
  have gq (z) : g z ≠ q := fun h => hCq ((hgC q).mpr ⟨z, h⟩)
  have hcase (z) : g (fC z) = f (g z) ∨ (g z = f p ∧ g (fC z) = f q) ∨
      (g z = f q ∧ g (fC z) = f p) := by
    rw [hfC]
    by_cases a3 : g z = f p
    · exact Or.inr (Or.inl ⟨a3, by rw [a3, e3]⟩)
    by_cases a4 : g z = f q
    · exact Or.inr (Or.inr ⟨a4, by rw [a4, e4]⟩)
    exact Or.inl (e5 _ (gp z) (gq z) a3 a4)
  have nC (z) : fC z ≠ z := by
    intro h
    rcases hcase z with h' | ⟨h', h''⟩ | ⟨h', h''⟩
    · rw [h] at h'; exact hne _ h'.symm
    · rw [h, h'] at h''; exact h3 h''
    · rw [h, h'] at h''; exact h3 h''.symm
  have φC (z) : g ((tC ∘ fC) z) = φ (g z) := by simp only [Function.comp_apply, htC, hfC, φ]
  have φR (z) : g' ((tR ∘ fR) z) = φ (g' z) := by simp only [Function.comp_apply, htR, hfR, φ]
  have n1 := split_orb g g' hcov t3 tC tR htC htR
  have n2 := split_orb g g' hcov φ (tC ∘ fC) (tR ∘ fR) φC φR
  have G1 := genus tC _ fC iC rfl
  have G2 := genus tR _ fR iR rfl
  rw [Perm.coe_mul] at G1 G2
  have s1 : fC.support.card ≤ m := by simpa using Finset.card_le_univ fC.support
  have s2 : fR.support.card + 2 ≤ m' := by
    obtain ⟨p', hp'⟩ := (hgC' p).mp hCp
    obtain ⟨q', hq'⟩ := (hgC' q).mp hCq
    have h12 : p' ≠ q' := by rintro rfl; exact h1 (hp'.symm.trans hq')
    have a1 : fR p' = p' := hg' (by rw [hfR, hp', e1])
    have a2 : fR q' = q' := hg' (by rw [hfR, hq', e2])
    have b1 : q' ∉ fR.support := by simp [a2]
    have b2 : p' ∉ insert q' fR.support := by simp [a1, h12]
    have := Finset.card_le_univ (insert p' (insert q' fR.support))
    rwa [Finset.card_insert_of_notMem b2, Finset.card_insert_of_notMem b1, Fintype.card_fin] at this
  have pullC {x z : Fin m} : Quot.mk (Rel tC fC) x = Quot.mk (Rel tC fC) z :=
    pull_rel hg (r := R) (r' := Rel tC fC) (by
      rintro a b (h | h)
      · exact Or.inl (hg (h.trans (htC a).symm))
      · exact Or.inr (hg (h.trans (hfC a).symm))) (by
      rintro a b (rfl | rfl)
      · rw [← hgC, ← hgC]; exact Ct a
      · rw [← hgC, ← hgC]; exact Cf a)
      (((hgC _).mpr ⟨x, rfl⟩ : C _).trans ((hgC _).mpr ⟨z, rfl⟩ : C _).symm)
  have k1 : Nat.card (Quot (Rel tC fC)) ≤ 1 := by
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
    rintro ⟨a⟩ ⟨b⟩
    exact pullC
  have k2 : Nat.card (Quot (Rel tR fR)) + 1 ≤ Nat.card (Quot R) := by
    rw [← Finite.card_option]
    let F : Quot (Rel tR fR) → Quot R := Quot.lift (fun u => Quot.mk R (g' u)) (by
      rintro a b (rfl | rfl)
      · show Quot.mk R _ = Quot.mk R _
        rw [htR, Rt]
      · show Quot.mk R _ = Quot.mk R _
        rw [hfR, Rf])
    refine Nat.card_le_card_of_injective (fun o => o.elim (Quot.mk R y) F) ?_
    rintro (_ | ⟨⟨a⟩⟩) (_ | ⟨⟨b⟩⟩) h
    · rfl
    · exact absurd (Eq.symm h) ((hgC' _).mpr ⟨b, rfl⟩)
    · exact absurd h ((hgC' _).mpr ⟨a, rfl⟩)
    · refine congrArg some (pull_rel hg' (r := R) (r' := Rel tR fR) ?_ ?_ h)
      · rintro a b (h | h)
        · exact Or.inl (hg' (h.trans (htR a).symm))
        · exact Or.inr (hg' (h.trans (hfR a).symm))
      · rintro a b (rfl | rfl)
        · rw [← hgC', ← hgC']; exact not_congr (Ct a)
        · rw [← hgC', ← hgC']; exact not_congr (Cf a)
  -- faces of the exterior component
  have hoC : ∀ x ∈ pre ++ post, ∃ u, g u = x := fun x hx =>
    (hgC x).mp (Rφ (circ_orb hco' hx hymem))
  obtain ⟨out', hout⟩ := lift_list g (pre ++ post) hoC
  let ins := inside.filter fun c => decide (∀ x ∈ c.2, C x)
  obtain ⟨ins', hins⟩ := lift_faces g ins (by
    intro c hc x hx
    have := (List.mem_filter.mp hc).2
    exact (hgC x).mp (of_decide_eq_true this x hx))
  have hsub : ins.Sublist inside := List.filter_sublist
  have hmapL : (out' :: ins'.map Prod.snd).map (List.map g) =
      (pre ++ post) :: ins.map Prod.snd := by
    rw [← hins, List.map_cons, hout]
    simp [Function.comp_def]
  have hnC : (out' :: ins'.map Prod.snd).flatten.Nodup := by
    apply List.Nodup.of_map g
    rw [List.map_flatten, hmapL]
    have hLn := hLp.nodup_iff.mpr (List.nodup_finRange n)
    refine hLn.sublist (List.Sublist.flatten ?_)
    exact (((hsub.map _).cons_cons _).cons _).cons _
  have hcC : ∀ c ∈ out' :: ins'.map Prod.snd, Circ (tC ∘ fC) c := by
    intro c hc
    refine circ_lift hg φC ?_
    have hm : c.map g ∈ (pre ++ post) :: ins.map Prod.snd := by
      rw [← hmapL]; exact List.mem_map_of_mem hc
    rcases List.mem_cons.mp hm with h | h
    · rw [h]; exact hco'
    · exact hci' _ ((hsub.map _).subset h)
  have haC : ∀ d, d ∈ (out' :: ins'.map Prod.snd).flatten := by
    intro d
    have hd : g d ∈ (out' :: ins'.map Prod.snd).flatten.map g := by
      rw [List.map_flatten, hmapL]
      have := hLp.mem_iff.mpr (List.mem_finRange (g d))
      simp only [L, List.flatten_cons, List.mem_append, List.mem_singleton, gp, gq,
        false_or] at this ⊢
      refine this.imp_right fun h => ?_
      obtain ⟨c, hc, hdc⟩ := List.mem_flatten.mp h
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      refine List.mem_flatten.mpr ⟨c'.2, List.mem_map_of_mem ?_, hdc⟩
      refine List.mem_filter.mpr ⟨hc', decide_eq_true fun x hx => ?_⟩
      exact (Rφ (circ_orb (hci' _ hc) hx hdc)).trans ((hgC _).mpr ⟨d, rfl⟩ : C _)
    obtain ⟨d', hd', h⟩ := List.mem_map.mp hd
    exact hg h ▸ hd'
  have n3 := count_circ (tC ∘ fC) _ hnC haC hcC
  obtain ⟨vs', w1, w2, w3⟩ := exists_circ tC
  have n4 := count_circ tC vs' w1 w2 w3
  refine ⟨m, g, fC, tC, vs', out', ins', iC, nC, hcase, ?_, ?_, w3, hcC, ?_, ?_, hout, ?_⟩
  · exact (List.perm_ext_iff_of_nodup w1 (List.nodup_finRange m)).mpr fun a =>
      ⟨fun _ => List.mem_finRange a, fun _ => w2 a⟩
  · exact (List.perm_ext_iff_of_nodup hnC (List.nodup_finRange m)).mpr fun a =>
      ⟨fun _ => List.mem_finRange a, fun _ => haC a⟩
  · intro d e
    exact reach tC fC pullC
  · simp only [List.length_cons, List.length_map] at n3
    have hK1 := hK.1
    have k3 : Nat.card (Quot (Rel tR fR)) + 1 ≤ Nat.card (Quot (Rel t3 f2)) := k2
    rcases hN with ⟨a1, a2 | a2⟩
    · omega
    · have := hK.2 a2
      omega
  · rw [hins]; exact hsub

private theorem fold_distinct {A G : Type} [Group G] (X : A → G) (r : SignedWord A)
    (D : Diagram A) (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D))
    (hout : Diagram.outside D = pre ++ p :: q :: post) (hpq : Diagram.flip D p ≠ q)
    (hlet : Diagram.letter D q = ((Diagram.letter D p).1, !(Diagram.letter D p).2))
    (hfit : Fits X r (Diagram.label D (Diagram.outside D)) D) (hnil : pre ++ post ≠ []) :
    ∃ E : Diagram A, Fits X r (Diagram.label D (pre ++ post)) E ∧
      Diagram.cost E ≤ Diagram.cost D := by
  have hF := Diagram.face_partition D
  have hfc := Diagram.face_circuits D
  rw [hout] at hF hfc
  obtain ⟨m, g, f', t', vs', out', ins', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    core (Diagram.flip D) (Diagram.turn D) (Diagram.flip_twice D) (Diagram.flip_ne D)
      (Diagram.vertices D) (Diagram.inside D) pre post p q (Diagram.vertex_partition D) hF
      (Diagram.vertex_circuits D) hfc (Diagram.connected D) (Diagram.euler D) hpq hnil
  have hl : ∀ d, Diagram.letter D (g (f' d)) =
      ((Diagram.letter D (g d)).1, !(Diagram.letter D (g d)).2) := by
    intro d
    rcases h3 d with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [h, Diagram.letter_flip]
    · rw [ha, hb, Diagram.letter_flip, Diagram.letter_flip, hlet]
    · rw [ha, hb, Diagram.letter_flip, Diagram.letter_flip, hlet]
      simp
  let E : Diagram A := Diagram.mk m f' t' (fun d => Diagram.letter D (g d)) vs' out' ins'
    h1 h2 hl h4 h5 h6 h7 h8 h9
  have hlab : Diagram.label E (Diagram.outside E) = Diagram.label D (pre ++ post) := by
    show out'.map (fun d => Diagram.letter D (g d)) = (pre ++ post).map (Diagram.letter D)
    rw [← h10, List.map_map]
    rfl
  have hfaces : (Diagram.faces E).Sublist (Diagram.faces D) := by
    have := h11.map (fun c => (c.1, c.2.map (Diagram.letter D)))
    rw [List.map_map] at this
    simp only [Function.comp_def, List.map_map] at this
    exact this
  exact ⟨E, ⟨hlab, fun face hf => hfit.2 face (hfaces.subset hf)⟩, hfaces.countP_le⟩


end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro A G inst X r D pre post p q h1 h2 h3 h4 h5
  exact OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4.fold_distinct X r D pre post p q h1 h2 h3 h4 h5
