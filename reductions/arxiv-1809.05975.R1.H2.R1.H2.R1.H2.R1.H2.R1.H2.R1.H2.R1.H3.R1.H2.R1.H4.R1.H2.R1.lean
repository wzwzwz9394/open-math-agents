import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1

open Equiv
private theorem stepCycle {α : Type} (p : Perm α) (x : α) : p.SameCycle x (p x) :=
  (Perm.SameCycle.refl p x).apply_right

private theorem invariantCycle {α β : Type} [Finite α] (p : Perm α) (f : α → β)
    (hf : ∀ x, f (p x) = f x) {x y : α} (h : p.SameCycle x y) : f x = f y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

private theorem cardinalOfFibers {α β : Type} (s : Setoid α) (f : α → β)
    (respect : ∀ x y, s.r x y → f x = f y)
    (reflect : ∀ x y, f x = f y → s.r x y) (onto : Function.Surjective f) :
    Nat.card (Quotient s) = Nat.card β := by
  let g : Quotient s → β := Quotient.lift f respect
  have injective : Function.Injective g := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun h => Quotient.sound (reflect _ _ h)
  have surjective : Function.Surjective g := by
    intro b
    obtain ⟨a, ha⟩ := onto b
    exact ⟨Quotient.mk s a, ha⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨injective, surjective⟩)

/-- The Four Color Theorem for planar bridgeless cubic maps with two darts per edge. -/
def H1 : Prop :=
  ∀ (D : Type) [Finite D] (face edge : Perm D),
    Function.Involutive edge →
    (∀ x, (face * edge) ((face * edge) ((face * edge) x)) = x) →
    (∀ x, (face * edge) x ≠ x) →
    (∀ x, ¬ face.SameCycle x (edge x)) →
    (let cycles (p : Perm D) := Nat.card (Quotient (Perm.SameCycle.setoid p))
     let comp : Setoid D :=
       ⟨Relation.EqvGen (fun x y => y = face x ∨ y = edge x),
         Relation.EqvGen.is_equivalence _⟩
     Nat.card D + 2 * Nat.card (Quotient comp) =
       cycles face + cycles edge + cycles (face * edge)) →
    ∃ label : D → Fin 4,
      (∀ x, label (face x) = label x) ∧ (∀ x, label x ≠ label (edge x))

/-- The orbit count when a permutation swaps two tags and preserves the third. -/
def H2 : Prop :=
  ∀ (D : Type) [Finite D] (p : Perm (Fin 3 × D))
    (a b c : Fin 3) (u v w : Perm D), a ≠ b → b ≠ c → a ≠ c →
    (∀ x, p (a, x) = (b, u x)) → (∀ x, p (b, x) = (a, v x)) →
    (∀ x, p (c, x) = (c, w x)) →
    Nat.card (Quotient (Perm.SameCycle.setoid p)) =
      Nat.card (Quotient (Perm.SameCycle.setoid (v * u))) +
      Nat.card (Quotient (Perm.SameCycle.setoid w))

/-- Truncate each node into a cycle, using three new darts per original dart. -/
theorem main : H1 → H2 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro cubic count D _ r e he separate euler
  let X := Fin 3 × D
  let q := r * e
  let edgeFun (d : X) : X :=
    if d.1 = 0 then (0, e d.2) else if d.1 = 1 then (2, q.symm d.2) else (1, q d.2)
  have edgeInv : Function.Involutive edgeFun := by
    rintro ⟨i, x⟩
    fin_cases i
    · change edgeFun (edgeFun (0, x)) = (0, x)
      simp [edgeFun, he x]
    · change edgeFun (edgeFun (1, x)) = (1, x)
      simp [edgeFun]
    · change edgeFun (edgeFun (2, x)) = (2, x)
      simp [edgeFun]
  let E := edgeInv.toPerm edgeFun
  let shift : Perm X := (Equiv.addRight (-1 : Fin 3)).prodCongr (Equiv.refl D)
  let F := shift * E
  let N := F * E
  have e0 (x : D) : E (0, x) = (0, e x) := by simp [E, edgeFun]
  have e1 (x : D) : E (1, x) = (2, q.symm x) := by simp [E, edgeFun]
  have e2 (x : D) : E (2, x) = (1, q x) := by simp [E, edgeFun]
  have shift0 (x : D) : shift (0, x) = (2, x) := rfl
  have shift1 (x : D) : shift (1, x) = (0, x) := rfl
  have shift2 (x : D) : shift (2, x) = (1, x) := rfl
  have f0 (x : D) : F (0, x) = (2, e x) := by rw [show F = shift * E from rfl,
    Perm.mul_apply, e0, shift0]
  have f1 (x : D) : F (1, x) = (1, q.symm x) := by rw [show F = shift * E from rfl,
    Perm.mul_apply, e1, shift2]
  have f2 (x : D) : F (2, x) = (0, q x) := by rw [show F = shift * E from rfl,
    Perm.mul_apply, e2, shift1]
  have nShift (d : X) : N d = shift d := congrArg shift (edgeInv d)
  have n0 (x : D) : N (0, x) = (2, x) := (nShift _).trans (shift0 x)
  have n1 (x : D) : N (1, x) = (0, x) := (nShift _).trans (shift1 x)
  have n2 (x : D) : N (2, x) = (1, x) := (nShift _).trans (shift2 x)
  have nSnd (d : X) : (N d).2 = d.2 := by
    rw [nShift]
    rfl
  have nCycle (i : Fin 3) (x : D) : N.SameCycle (i, x) (0, x) := by
    fin_cases i
    · exact Perm.SameCycle.refl _ _
    · have h := stepCycle N (1, x)
      rwa [n1] at h
    · have h := (stepCycle N (2, x)).apply_right
      rwa [n2, n1] at h
  have triple (d : X) : N (N (N d)) = d := by
    obtain ⟨i, x⟩ := d
    fin_cases i
    · exact (congrArg (fun d => N (N d)) (n0 x)).trans
        ((congrArg N (n2 x)).trans (n1 x))
    · exact (congrArg (fun d => N (N d)) (n1 x)).trans
        ((congrArg N (n0 x)).trans (n2 x))
    · exact (congrArg (fun d => N (N d)) (n2 x)).trans
        ((congrArg N (n1 x)).trans (n0 x))
  have nonfixed (d : X) : N d ≠ d := by
    obtain ⟨i, x⟩ := d
    fin_cases i
    · change N (0, x) ≠ (0, x)
      rw [n0]
      exact fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
    · change N (1, x) ≠ (1, x)
      rw [n1]
      exact fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)
    · change N (2, x) ≠ (2, x)
      rw [n2]
      exact fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
  have qEdge (x : D) : q (e x) = r x := congrArg r (he x)
  have backF (x : D) : F (F (0, x)) = (0, r x) := by
    rw [f0, f2, qEdge]
  let rs := Perm.SameCycle.setoid r
  let boundary (d : X) : Option (Quotient rs) :=
    if d.1 = 0 then some (Quotient.mk rs d.2)
    else if d.1 = 2 then some (Quotient.mk rs (e d.2))
    else none
  have b0 (x : D) : boundary (0, x) = some (Quotient.mk rs x) := by simp [boundary]
  have b1 (x : D) : boundary (1, x) = none := by simp [boundary]
  have b2 (x : D) : boundary (2, x) = some (Quotient.mk rs (e x)) := by simp [boundary]
  have bStep (d : X) : boundary (F d) = boundary d := by
    obtain ⟨i, x⟩ := d
    fin_cases i
    · change boundary (F (0, x)) = boundary (0, x)
      rw [f0, b2, b0, he]
    · change boundary (F (1, x)) = boundary (1, x)
      rw [f1, b1, b1]
    · change boundary (F (2, x)) = boundary (2, x)
      rw [f2, b0, b2]
      exact congrArg some (Quotient.sound (stepCycle r (e x)).symm)
  have noLoop (d : X) : ¬ F.SameCycle d (E d) := by
    intro h
    have hh := invariantCycle F boundary bStep h
    obtain ⟨i, x⟩ := d
    fin_cases i
    · change boundary (0, x) = boundary (E (0, x)) at hh
      rw [e0, b0, b0] at hh
      exact separate x (Quotient.exact (Option.some.inj hh))
    · change boundary (1, x) = boundary (E (1, x)) at hh
      rw [e1, b1, b2] at hh
      cases hh
    · change boundary (2, x) = boundary (E (2, x)) at hh
      rw [e2, b2, b1] at hh
      cases hh
  let oldStep (x y : D) := y = r x ∨ y = e x
  let newStep (x y : X) := y = F x ∨ y = E x
  let oldComp : Setoid D := ⟨Relation.EqvGen oldStep, Relation.EqvGen.is_equivalence _⟩
  let newComp : Setoid X := ⟨Relation.EqvGen newStep, Relation.EqvGen.is_equivalence _⟩
  have oldR (x : D) : oldComp.r x (r x) := .rel _ _ (.inl rfl)
  have oldE (x : D) : oldComp.r x (e x) := .rel _ _ (.inr rfl)
  have oldQ (x : D) : oldComp.r x (q x) := oldComp.trans' (oldE x) (oldR _)
  have oldQinv (x : D) : oldComp.r x (q.symm x) := by
    have h := oldComp.symm' (oldQ (q.symm x))
    rwa [q.apply_symm_apply] at h
  have newF (x : X) : newComp.r x (F x) := .rel _ _ (.inl rfl)
  have newE (x : X) : newComp.r x (E x) := .rel _ _ (.inr rfl)
  have newN (x : X) : newComp.r x (N x) := newComp.trans' (newE x) (newF _)
  have newTag (i : Fin 3) (x : D) : newComp.r (i, x) (0, x) := by
    fin_cases i
    · exact newComp.refl' _
    · have h := newN (1, x)
      rwa [n1] at h
    · have h := newComp.trans' (newN (2, x)) (newN _)
      rwa [n2, n1] at h
  have projectF (d : X) : oldComp.r d.2 (F d).2 := by
    obtain ⟨i, x⟩ := d
    fin_cases i
    · change oldComp.r x ((F (0, x)).2)
      rw [f0]
      exact oldE x
    · change oldComp.r x ((F (1, x)).2)
      rw [f1]
      exact oldQinv x
    · change oldComp.r x ((F (2, x)).2)
      rw [f2]
      exact oldQ x
  have projectE (d : X) : oldComp.r d.2 (E d).2 := by
    obtain ⟨i, x⟩ := d
    fin_cases i
    · change oldComp.r x ((E (0, x)).2)
      rw [e0]
      exact oldE x
    · change oldComp.r x ((E (1, x)).2)
      rw [e1]
      exact oldQinv x
    · change oldComp.r x ((E (2, x)).2)
      rw [e2]
      exact oldQ x
  have project {x y : X} (h : newComp.r x y) : oldComp.r x.2 y.2 := by
    change Relation.EqvGen newStep x y at h
    induction h with
    | rel a b h => rcases h with rfl | rfl; exact projectF a; exact projectE a
    | refl a => exact oldComp.refl' _
    | symm _ _ _ ih => exact oldComp.symm' ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact oldComp.trans' ih₁ ih₂
  have liftOld {x y : D} (h : oldComp.r x y) : newComp.r (0, x) (0, y) := by
    change Relation.EqvGen oldStep x y at h
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · have hh := newComp.trans' (newF (0, a)) (newF _)
        rwa [backF] at hh
      · have hh := newE (0, a)
        rwa [e0] at hh
    | refl a => exact newComp.refl' _
    | symm _ _ _ ih => exact newComp.symm' ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact newComp.trans' ih₁ ih₂
  have componentCount : Nat.card (Quotient newComp) = Nat.card (Quotient oldComp) := by
    refine cardinalOfFibers newComp (fun x => Quotient.mk oldComp x.2)
      (fun _ _ h => Quotient.sound (project h)) (fun x y h => ?_) ?_
    · exact newComp.trans' (newTag x.1 x.2)
        (newComp.trans' (liftOld (Quotient.exact h)) (newComp.symm' (newTag y.1 y.2)))
    · intro x
      induction x using Quotient.inductionOn with
      | h y => exact ⟨(0, y), rfl⟩
  have nodeCount : Nat.card (Quotient (Perm.SameCycle.setoid N)) = Nat.card D :=
    cardinalOfFibers _ Prod.snd (fun _ _ => invariantCycle N Prod.snd nSnd)
      (by rintro ⟨i, x⟩ ⟨j, y⟩ (rfl : x = y)
          exact (nCycle i x).trans (nCycle j x).symm)
      (fun x => ⟨(0, x), rfl⟩)
  have edgeCount := count D E 1 2 0 q.symm q e (by decide) (by decide) (by decide) e1 e2 e0
  have faceCount := count D F 0 2 1 e q q.symm (by decide) (by decide) (by decide) f0 f2 f1
  have cancelQ : q * q.symm = 1 := mul_inv_cancel q
  have cancelE : q * e = r := by ext x; exact qEdge x
  have singletons : Nat.card (Quotient (Perm.SameCycle.setoid (1 : Perm D))) = Nat.card D := by
    exact cardinalOfFibers _ id (fun _ _ => Perm.sameCycle_one.mp)
      (fun _ _ => Perm.sameCycle_one.mpr) Function.surjective_id
  rw [cancelQ, singletons] at edgeCount
  rw [cancelE] at faceCount
  have inverseCount : Nat.card (Quotient (Perm.SameCycle.setoid q.symm)) =
      Nat.card (Quotient (Perm.SameCycle.setoid q)) := by
    congr 2
    ext x y
    exact Perm.sameCycle_inv
  rw [inverseCount] at faceCount
  have newCard : Nat.card X = 3 * Nat.card D := by
    dsimp [X]
    rw [Nat.card_prod, Nat.card_fin]
  change Nat.card D + 2 * Nat.card (Quotient oldComp) =
    Nat.card (Quotient (Perm.SameCycle.setoid r)) +
    Nat.card (Quotient (Perm.SameCycle.setoid e)) +
    Nat.card (Quotient (Perm.SameCycle.setoid q)) at euler
  have newEuler : Nat.card X + 2 * Nat.card (Quotient newComp) =
      Nat.card (Quotient (Perm.SameCycle.setoid F)) +
      Nat.card (Quotient (Perm.SameCycle.setoid E)) +
      Nat.card (Quotient (Perm.SameCycle.setoid N)) := by
    rw [newCard, componentCount, faceCount, edgeCount, nodeCount]
    omega
  obtain ⟨label, invariant, proper⟩ := cubic X F E edgeInv triple nonfixed noLoop newEuler
  refine ⟨fun x => label (0, x), fun x => ?_, fun x => ?_⟩
  · change label (0, r x) = label (0, x)
    rw [← backF, invariant, invariant]
  · have hh := proper (0, x)
    rwa [e0] at hh

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
