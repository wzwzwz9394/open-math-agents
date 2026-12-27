import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Construct a polygon from two oppositely oriented dart circuits. -/

-- Credit: @bigdegenenergy

open private Circuit Diagram Diagram.mk Diagram.darts Diagram.flip Diagram.turn Diagram.letter Diagram.vertices Diagram.outside Diagram.inside Diagram.flip_twice Diagram.flip_ne Diagram.letter_flip Diagram.vertex_partition Diagram.face_partition Diagram.vertex_circuits Diagram.face_circuits Diagram.connected Diagram.euler Diagram.label Diagram.faces from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

private theorem circuit_ofFn {D : Type} {k : ℕ} [NeZero k] (f : D → D) (g : Fin k → D)
    (h : ∀ i, f (g i) = g (finRotate k i)) : Circuit f (List.ofFn g) := by
  refine ⟨?_, ?_⟩
  · intro he
    have := congrArg List.length he
    exact NeZero.ne k (by simpa using this)
  · intro i
    let j : Fin k := Fin.cast (by simp) i
    have hj : (finRotate k j).val = (i.val + 1) % k := by
      simp [finRotate_apply, Fin.add_def, j]
    simpa only [List.get_ofFn, List.length_ofFn] using
      (h j).trans (congrArg g (Fin.ext hj))

private theorem rotate_rev {k : ℕ} [NeZero k] (i : Fin k) :
    finRotate k (Fin.rev (finRotate k i)) = Fin.rev i := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne k) with ⟨m, rfl⟩
  have him : i.val ≤ m := by omega
  apply Fin.ext
  rw [coe_finRotate]
  split
  · rename_i h
    have hv := congrArg Fin.val h
    simp only [Fin.val_rev, Fin.val_last] at hv
    rw [coe_finRotate] at hv
    split at hv
    · rename_i hi
      subst i
      simp
    · have hi := i.isLt
      omega
  · rename_i h
    rw [Fin.val_rev, coe_finRotate, Fin.val_rev]
    split
    · rename_i hi
      subst i
      exfalso
      apply h
      apply Fin.ext
      rw [Fin.val_rev, finRotate_last, Fin.val_zero, Fin.val_last]
      omega
    · have hi := i.isLt
      have hlt : i.val < m := by
        by_contra! hn
        exact ‹i ≠ Fin.last m› (Fin.ext (by simpa using (show i.val = m by omega)))
      omega

private theorem polygon {A : Type} (w : List (A × Bool)) (mark : Bool) (hw : w ≠ []) :
    ∃ D : Diagram A, Diagram.label D (Diagram.outside D) = w ∧ Diagram.faces D = [(mark, FreeGroup.invRev w)] := by
  classical
  let k := w.length
  let _ : NeZero k := ⟨by simpa [k] using hw⟩
  let e : Fin k ⊕ Fin k ≃ Fin (k + k) := finSumFinEquiv
  let o : Fin k → Fin (k + k) := fun i => e (.inl i)
  let p : Fin k → Fin (k + k) := fun i => e (.inr i)
  let flip : Equiv.Perm (Fin (k + k)) := (e.symm.trans (Equiv.sumComm _ _)).trans e
  let f := Equiv.sumCongr (finRotate k) (finRotate k).symm
  let turn : Equiv.Perm (Fin (k + k)) := (flip.trans (e.symm.trans f)).trans e
  have fo (i) : flip (o i) = p i := by simp [flip, o, p]
  have fp (i) : flip (p i) = o i := by simp [flip, o, p]
  have turn_o (i) : turn (o i) = p ((finRotate k).symm i) := by simp [turn, f, fo, o, p, flip]
  have tp (i) : turn (p i) = o (finRotate k i) := by simp [turn, f, fp, o, p, flip]
  have cover (d) : (∃ i, d = o i) ∨ ∃ i, d = p i := by
    cases h : e.symm d with
    | inl i => exact Or.inl ⟨i, by simpa [o] using congrArg e h⟩
    | inr i => exact Or.inr ⟨i, by simpa [p] using congrArg e h⟩
  have oi : Function.Injective o := fun _ _ h => Sum.inl.inj (e.injective h)
  have pi : Function.Injective p := fun _ _ h => Sum.inr.inj (e.injective h)
  have op (i j) : o i ≠ p j := fun h => Sum.inl_ne_inr (e.injective h)
  let letter : Fin (k + k) → A × Bool := fun d =>
    (e.symm d).elim w.get (fun i => ((w.get i).1, !(w.get i).2))
  have lo (i) : letter (o i) = w.get i := by simp [letter, o]
  have lp (i) : letter (p i) = ((w.get i).1, !(w.get i).2) := by simp [letter, p]
  let c (i : Fin k) := [o (finRotate k i), p i]
  let verts := List.ofFn c
  let outside := List.ofFn o
  let inside := List.ofFn (p ∘ Fin.rev)
  have hn (i) : (c i).Nodup := by simp [c, op]
  have hdis (i j : Fin k) (h : i < j) : List.Disjoint (c i) (c j) := by
    have hij : i ≠ j := ne_of_lt h
    simp [List.disjoint_left, c, op, fun a b => (op b a).symm, oi.eq_iff, pi.eq_iff, hij]
  have vpart : verts.flatten.Perm (List.finRange (k + k)) := by
    have hv : verts.flatten.Nodup := by
      rw [List.nodup_flatten]
      exact ⟨by simpa [verts, List.forall_mem_ofFn_iff] using hn,
        by simpa [verts, List.pairwise_ofFn] using hdis⟩
    apply (List.perm_ext_iff_of_nodup hv (List.nodup_finRange _)).mpr
    intro d
    rw [iff_true_intro (List.mem_finRange d), iff_true]
    rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact List.mem_flatten.mpr ⟨c ((finRotate k).symm i), List.mem_ofFn.mpr ⟨(finRotate k).symm i, rfl⟩,
        by simp [c]⟩
    · exact List.mem_flatten.mpr ⟨c i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp [c]⟩
  have fpart : (outside ++ inside).Perm (List.finRange (k + k)) := by
    have hn : (outside ++ inside).Nodup := by
      apply List.nodup_append'.mpr
      refine ⟨List.nodup_ofFn.mpr oi, List.nodup_ofFn.mpr (pi.comp Fin.rev_injective), ?_⟩
      intro d hd hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hf
      exact op i (Fin.rev j) hj.symm
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
    intro d
    rw [iff_true_intro (List.mem_finRange d), iff_true, List.mem_append]
    rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · exact Or.inr (List.mem_ofFn.mpr ⟨Fin.rev i, by change p (Fin.rev (Fin.rev i)) = p i; rw [Fin.rev_rev]⟩)
  let R : Fin (k + k) → Fin (k + k) → Prop := fun d g => g = turn d ∨ g = flip d
  have flip2 (d) : flip (flip d) = d := by
    rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [fo, fp]
  have turn2 (d) : turn (turn d) = d := by
    rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [turn_o, tp]
  have rSym {d g} (h : R d g) : R g d := by
    rcases h with h | h
    · exact Or.inl (by rw [h, turn2])
    · exact Or.inr (by rw [h, flip2])
  have revPath {d g} (h : Relation.ReflTransGen R d g) :
      Relation.ReflTransGen R g d := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (rSym hstep)).trans ih
  let zero : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩
  have route (m : ℕ) (hm : m < k) : Relation.ReflTransGen R (o zero) (o ⟨m, hm⟩) := by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      let i : Fin k := ⟨m, by omega⟩
      have hnext : finRotate k i = ⟨m + 1, hm⟩ := by
        apply Fin.ext
        simp [finRotate_apply, Fin.add_def, i, Nat.mod_eq_of_lt hm]
      exact ((ih i.isLt).tail (Or.inr (fo i).symm)).tail (Or.inl (by rw [tp, hnext]))
  have reach (d) : Relation.ReflTransGen R (o zero) d := by
    rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact route i.val i.isLt
    · exact (route i.val i.isLt).tail (Or.inr (fo i).symm)
  let D : Diagram A :=
    Diagram.mk
      (k + k)
      (flip)
      (turn)
      (letter)
      (verts)
      (outside)
      ([(mark, inside)])
      (flip2)
      (fun d => by
        rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simpa [fo] using (op i i).symm
        · simpa [fp] using op i i)
      (fun d => by
        rcases cover d with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [fo, fp, lo, lp])
      (vpart)
      (by simpa using fpart)
      (by
        intro xs hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        refine ⟨by simp [c], ?_⟩
        intro j
        have hj : j.val < 2 := by simpa [c] using j.isLt
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h <;>
          simp [c, List.get_eq_getElem, h, turn_o, tp])
      (by
        intro xs hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact circuit_ofFn _ o (by intro i; simp [fo, tp])
        · apply circuit_ofFn
          intro i
          simp only [Function.comp_apply, fp, turn_o]
          apply congrArg p
          apply (finRotate k).injective
          rw [Equiv.apply_symm_apply, rotate_rev])
      (fun d g => (revPath (reach d)).trans (reach g))
      (by simp [verts]; omega)
  refine ⟨D, ?_, ?_⟩
  · change (List.ofFn o).map letter = w
    rw [List.map_ofFn]
    simp only [Function.comp_def, lo]
    exact List.ofFn_get w
  · change [(mark, (List.ofFn (p ∘ Fin.rev)).map letter)] = _
    have hr : (List.ofFn (p ∘ Fin.rev)).map letter = FreeGroup.invRev w := by
      rw [List.map_ofFn]
      apply List.ext_get
      · simp [k]
      · intro i hi hj
        simp [Function.comp_def, lp, FreeGroup.invRev, List.get_eq_getElem, Fin.rev, k, Nat.sub_sub, Nat.add_comm]
    rw [hr]

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

open OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro A w mark hw
  exact polygon w mark hw
