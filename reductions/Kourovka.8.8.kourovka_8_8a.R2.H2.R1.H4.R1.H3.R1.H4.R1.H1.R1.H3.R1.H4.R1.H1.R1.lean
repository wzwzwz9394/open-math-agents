import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
import Mathlib
/-! Realization of word fillings via polygons, based wedges, and exterior folds. -/

-- Credit: @bigdegenenergy

open private SignedWord invWord cyclicWords from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalG from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private shortWords Fills from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open private Circuit Diagram Diagram.mk Diagram.darts Diagram.flip Diagram.turn Diagram.letter Diagram.vertices Diagram.outside Diagram.inside Diagram.flip_twice Diagram.flip_ne Diagram.letter_flip Diagram.vertex_partition Diagram.face_partition Diagram.vertex_circuits Diagram.face_circuits Diagram.connected Diagram.euler Diagram.label Diagram.faces Diagram.cost Fits FaceAllowed from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1 (eval_inv)

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1

private theorem circuit_rotate {D : Type} {f : D → D} {c : List D}
    (hc : Circuit f c) (n : ℕ) : Circuit f (c.rotate n) := by
  refine ⟨fun h => hc.1 (List.rotate_eq_nil_iff.mp h), ?_⟩
  intro i
  rw [List.get_rotate, List.get_rotate]
  rw [hc.2]
  congr 1
  apply Fin.ext
  dsimp
  simp only [List.length_rotate, Nat.mod_add_mod]
  congr 1
  omega

private theorem rebase {A : Type} (D : Diagram A) (n : ℕ) :
    ∃ E : Diagram A, Diagram.faces E = Diagram.faces D ∧
      Diagram.label E (Diagram.outside E) = (Diagram.label D (Diagram.outside D)).rotate n := by
  let E : Diagram A :=
    Diagram.mk (Diagram.darts D) (Diagram.flip D) (Diagram.turn D) (Diagram.letter D)
      (Diagram.vertices D) ((Diagram.outside D).rotate n) (Diagram.inside D)
      (Diagram.flip_twice D) (Diagram.flip_ne D) (Diagram.letter_flip D)
      (Diagram.vertex_partition D)
      (by
        simp only [List.flatten_cons]
        exact ((List.rotate_perm _ _).append_right _).trans (Diagram.face_partition D))
      (Diagram.vertex_circuits D)
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hi
        · exact circuit_rotate (Diagram.face_circuits D _ List.mem_cons_self) n
        · exact Diagram.face_circuits D _ (List.mem_cons_of_mem _ hi))
      (Diagram.connected D) (Diagram.euler D)
  exact ⟨E, rfl, List.map_rotate _ _ _⟩

private theorem edge {A : Type} (a : A × Bool) :
    ∃ D : Diagram A, Diagram.label D (Diagram.outside D) = [a, (a.1, !a.2)] ∧ Diagram.faces D = [] := by
  let D : Diagram A :=
    Diagram.mk
      (2)
      (finRotate 2)
      (Equiv.refl _)
      (fun d => if d = 0 then a else (a.1, !a.2))
      ([[0], [1]])
      ([0, 1])
      ([])
      (fun d => by fin_cases d <;> decide +kernel)
      (fun d => by fin_cases d <;> decide +kernel)
      (fun d => by fin_cases d <;> simp)
      (by decide +kernel)
      (by decide +kernel)
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> unfold Circuit <;> decide +kernel)
      (by
        intro c hc
        simp only [List.map_nil, List.mem_singleton] at hc
        subst c
        unfold Circuit
        decide +kernel)
      (by
        intro d e
        fin_cases d <;> fin_cases e
        · exact .refl
        · exact .single (Or.inr rfl)
        · exact .single (Or.inr rfl)
        · exact .refl)
      (by decide +kernel)
  exact ⟨D, rfl, rfl⟩

private def Realized {A G : Type} [Group G] (X : A → G) (r w : SignedWord A) (n : ℕ) :
    Prop :=
  w = [] ∨ ∃ D : Diagram A, Fits X r w D ∧ Diagram.cost D ≤ n

private theorem realized_rotate {A G : Type} [Group G] {X : A → G} {r w : SignedWord A}
    {n : ℕ} (h : Realized X r w n) (k : ℕ) : Realized X r (w.rotate k) n := by
  rcases h with rfl | ⟨D, ⟨hout, hfaces⟩, hcost⟩
  · exact Or.inl (List.rotate_nil _)
  obtain ⟨E, hface, he⟩ := rebase D k
  refine Or.inr ⟨E, ⟨he.trans (congrArg (fun v => v.rotate k) hout), ?_⟩, ?_⟩
  · simpa only [hface] using hfaces
  · simpa only [Diagram.cost, hface] using hcost

private theorem realized_rotate_append {A G : Type} [Group G] {X : A → G}
    {r u v : SignedWord A} {n : ℕ} (h : Realized X r (u ++ v) n) :
    Realized X r (v ++ u) n := by
  simpa only [List.rotate_append_length_eq] using realized_rotate h u.length

private theorem realized_spur {A G : Type} [Group G] (X : A → G) (r : SignedWord A)
    (a : A × Bool) : Realized X r [a, (a.1, !a.2)] 0 := by
  obtain ⟨D, hout, hface⟩ := edge a
  exact Or.inr ⟨D, ⟨hout, by simp [hface]⟩, by simp [Diagram.cost, hface]⟩

private theorem realized_conjugate
    (wedge : ∀ (A G : Type) [Group G] (X : A → G) (r u w : SignedWord A) (m n : ℕ),
      Realized X r u m → Realized X r w n → Realized X r (u ++ w) (m + n))
    {A G : Type} [Group G] {X : A → G} {r w : SignedWord A} {n : ℕ}
    (u : SignedWord A) (hw : Realized X r w n) :
    Realized X r (u ++ w ++ FreeGroup.invRev u) n := by
  induction u with
  | nil => simpa using hw
  | cons a u ih =>
    let b := (a.1, !a.2)
    have hspur := realized_spur X r b
    have hb := wedge A G X r [b, (b.1, !b.2)] _ 0 n hspur ih
    have hb' : Realized X r ([b] ++ ([a] ++ (u ++ w ++ FreeGroup.invRev u))) n := by
      simpa [b] using hb
    have hc := realized_rotate_append hb'
    simpa [b, FreeGroup.invRev_cons, FreeGroup.invRev, List.append_assoc] using hc

private theorem realized_expand_pair
    (wedge : ∀ (A G : Type) [Group G] (X : A → G) (r u w : SignedWord A) (m n : ℕ),
      Realized X r u m → Realized X r w n → Realized X r (u ++ w) (m + n))
    {A G : Type} [Group G] {X : A → G} {r : SignedWord A} {n : ℕ}
    {left right : SignedWord A} {a : A} {b : Bool}
    (hw : Realized X r (left ++ right) n) :
    Realized X r (left ++ (a, b) :: (a, !b) :: right) n := by
  have hrot := realized_rotate_append (u := left) (v := right) hw
  have hs := wedge A G X r [(a, b), (a, !b)] (right ++ left) 0 n
    (realized_spur X r (a, b)) hrot
  have hs' : Realized X r (([(a, b), (a, !b)] ++ right) ++ left) n := by
    simpa only [List.append_assoc, Nat.zero_add] using hs
  simpa [List.append_assoc] using realized_rotate_append hs'

private theorem realized_expand
    (wedge : ∀ (A G : Type) [Group G] (X : A → G) (r u w : SignedWord A) (m n : ℕ),
      Realized X r u m → Realized X r w n → Realized X r (u ++ w) (m + n))
    {A G : Type} [Group G] {X : A → G} {r u w : SignedWord A} {n : ℕ}
    (h : FreeGroup.Red.Step u w) (hw : Realized X r w n) : Realized X r u n := by
  cases h
  exact realized_expand_pair wedge hw

private theorem signed_inv_append {A : Type} (u w : SignedWord A) :
    FreeGroup.invRev (u ++ w) = FreeGroup.invRev w ++ FreeGroup.invRev u :=
  FreeGroup.invRev_append

private theorem signed_inv_inv {A : Type} (w : SignedWord A) :
    FreeGroup.invRev (FreeGroup.invRev w) = w :=
  FreeGroup.invRev_invRev

private theorem realized_face (polygon :
      ∀ (A : Type) (w : SignedWord A) (mark : Bool), w ≠ [] →
        ∃ D : Diagram A, Diagram.label D (Diagram.outside D) = w ∧ Diagram.faces D = [(mark, FreeGroup.invRev w)]) {A G : Type} [Group G] (X : A → G)
    (r w : SignedWord A) (mark : Bool) (n : ℕ)
    (hw : FaceAllowed X r (mark, FreeGroup.invRev w))
    (hn : (if mark then 1 else 0) ≤ n) : Realized X r w n := by
  by_cases he : w = []
  · exact Or.inl he
  obtain ⟨D, hout, hface⟩ := polygon A w mark he
  refine Or.inr ⟨D, ⟨hout, ?_⟩, ?_⟩
  · intro face hmem
    rw [hface] at hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact hw
  · cases mark <;> simpa [Diagram.cost, hface] using hn

private def DistinctFoldAdmissible : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (r : SignedWord A) (D : Diagram A)
    (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D)),
    (Diagram.outside D) = pre ++ p :: q :: post → (Diagram.flip D) p ≠ q →
    Diagram.letter D q = (((Diagram.letter D p)).1, !((Diagram.letter D p)).2) →
    Fits X r (Diagram.label D (Diagram.outside D)) D → pre ++ post ≠ [] →
    ∃ E : Diagram A, Fits X r (Diagram.label D (pre ++ post)) E ∧ Diagram.cost E ≤ Diagram.cost D

private def PairedFoldAdmissible : Prop :=
  ∀ (A : Type) (D : Diagram A) (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D)),
    (Diagram.outside D) = pre ++ p :: q :: post → (Diagram.flip D) p = q → pre ++ post ≠ [] →
    ∃ E : Diagram A, Diagram.label E (Diagram.outside E) = Diagram.label D (pre ++ post) ∧ Diagram.faces E = Diagram.faces D

private theorem realized_fold
    (hPaired : PairedFoldAdmissible) (hDistinct : DistinctFoldAdmissible) {A G : Type} [Group G] {X : A → G} {r u w : SignedWord A} {n : ℕ}
    (h : FreeGroup.Red.Step u w) (hw : Realized X r u n) : Realized X r w n := by
  cases h
  rename_i left right a b
  by_cases he : left ++ right = []
  · exact Or.inl he
  rcases hw with hu | ⟨D, ⟨hout, hFace⟩, hCost⟩
  · simp at hu
  have hl : (Diagram.outside D).map (Diagram.letter D) = left ++ (a, b) :: (a, !b) :: right := hout
  obtain ⟨pre, tail, h₁, lpre, hTail⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨p, tail', h₂, lp, hTail'⟩ := List.map_eq_cons_iff.mp hTail
  obtain ⟨q, post, h₃, lq, lpost⟩ := List.map_eq_cons_iff.mp hTail'
  have hshape : (Diagram.outside D) = pre ++ p :: q :: post := by rw [h₁, h₂, h₃]
  have hword : Diagram.label D (pre ++ post) = left ++ right := by
    simp [Diagram.label, lpre, lpost]
  have hne : pre ++ post ≠ [] := fun h => he (by simpa [h, Diagram.label] using hword.symm)
  by_cases hpair : (Diagram.flip D) p = q
  · obtain ⟨E, hE, hfaces⟩ := hPaired A D pre post p q hshape hpair hne
    exact Or.inr ⟨E, ⟨hE.trans hword, by simpa only [hfaces] using hFace⟩,
      by simpa only [Diagram.cost, hfaces] using hCost⟩
  have hletters : Diagram.letter D q = (((Diagram.letter D p)).1, !((Diagram.letter D p)).2) := by rw [lp, lq]
  obtain ⟨E, hE, hle⟩ := hDistinct A G X r D pre post p q hshape hpair hletters
    ⟨rfl, hFace⟩ hne
  exact Or.inr ⟨E, hword ▸ hE, hle.trans hCost⟩

/-- The two face contours of a polygon read opposite words. -/
def H1 : Prop :=
  ∀ (A : Type) (w : SignedWord A) (mark : Bool), w ≠ [] →
    ∃ D : Diagram A, Diagram.label D (Diagram.outside D) = w ∧ Diagram.faces D = [(mark, FreeGroup.invRev w)]

/-- Wedge two based maps at the initial vertices of their exterior contours. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (r u w : SignedWord A) (m n : ℕ),
    Realized X r u m → Realized X r w n → Realized X r (u ++ w) (m + n)

/-- Remove an exterior spur whose two incidences belong to the same edge. -/
def H3 : Prop :=
  ∀ (A : Type) (D : Diagram A) (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D)),
    (Diagram.outside D) = pre ++ p :: q :: post → (Diagram.flip D) p = q → pre ++ post ≠ [] →
    ∃ E : Diagram A, Diagram.label E (Diagram.outside E) = Diagram.label D (pre ++ post) ∧ Diagram.faces E = Diagram.faces D

/-- Fold two distinct edges. Retain the component with the surviving exterior contour. -/
def H4 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G) (r : SignedWord A) (D : Diagram A)
    (pre post : List (Fin (Diagram.darts D))) (p q : Fin (Diagram.darts D)),
    (Diagram.outside D) = pre ++ p :: q :: post → (Diagram.flip D) p ≠ q →
    (Diagram.letter D) q = (((Diagram.letter D) p).1, !((Diagram.letter D) p).2) →
    Fits X r (Diagram.label D (Diagram.outside D)) D → pre ++ post ≠ [] →
    ∃ E : Diagram A, Fits X r (Diagram.label D (pre ++ post)) E ∧ Diagram.cost E ≤ Diagram.cost D


theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro h₁ h₂ h₃ h₄ A G inst X B r l n hl hf
  have hbase (w : SignedWord A) (hw : w ∈ shortWords X B) :
      Realized X r w 0 ∧ Realized X r (FreeGroup.invRev w) 0 := by
    have he : evalG X w = 1 := hw.2
    refine ⟨realized_face h₁ X r w false 0 ?_ (by decide),
      realized_face h₁ X r (FreeGroup.invRev w) false 0 ?_ (by decide)⟩
    · simp [FaceAllowed, eval_inv, he]
    · simpa [FaceAllowed, signed_inv_inv] using he
  have hnew : Realized X r r 1 ∧ Realized X r (FreeGroup.invRev r) 1 := by
    refine ⟨realized_face h₁ X r r true 1 ?_ (by decide),
      realized_face h₁ X r (FreeGroup.invRev r) true 1 ?_ (by decide)⟩
    · change FreeGroup.invRev r ∈ cyclicWords r
      exact ⟨[], FreeGroup.invRev r, Or.inr (by simp [invWord, FreeGroup.invRev, List.map_reverse]), by simp⟩
    · change FreeGroup.invRev (FreeGroup.invRev r) ∈ cyclicWords r
      rw [signed_inv_inv]
      exact ⟨[], r, Or.inl rfl, by simp⟩
  have hboth : Realized X r l n ∧ Realized X r (FreeGroup.invRev l) n := by
    clear hl
    induction hf with
    | empty => exact ⟨Or.inl rfl, Or.inl rfl⟩
    | baseFace hw => exact hbase _ hw
    | newFace hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact hnew
    | join hu hw ihu ihw =>
      refine ⟨h₂ A G X r _ _ _ _ ihu.1 ihw.1, ?_⟩
      rw [signed_inv_append, Nat.add_comm]
      exact h₂ A G X r _ _ _ _ ihw.2 ihu.2
    | conjugate u hw ih =>
      refine ⟨realized_conjugate h₂ u ih.1, ?_⟩
      simp only [signed_inv_append, signed_inv_inv, List.append_assoc]
      simpa only [List.append_assoc] using realized_conjugate h₂ u ih.2
    | inverse hw ih => exact ⟨ih.2, by simpa [signed_inv_inv] using ih.1⟩
    | fold hstep hw ih =>
      exact ⟨realized_fold h₃ h₄ hstep ih.1,
        realized_fold h₃ h₄ hstep.invRev ih.2⟩
    | expand hstep hw ih =>
      exact ⟨realized_expand h₂ hstep ih.1,
        realized_expand h₂ hstep.invRev ih.2⟩
  exact hboth.1.resolve_left hl

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
