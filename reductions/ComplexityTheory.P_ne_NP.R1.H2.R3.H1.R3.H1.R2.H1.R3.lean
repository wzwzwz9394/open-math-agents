import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1
-- Credit: @rara-error

/-!
A forest with components of order at most four. Nonempty strings are rows.
The two rows in a bin are adjacent and come with distinct two-bit labels.
There are also two leaf vertices per bin, each attached to at most one
of the rows by a predicate on that row. Isolated leaves are allowed.
The question is whether the forest can be properly two-coloured in P.
No orientation is prescribed, even on one component. U,V have no time bound.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3
open ComplexityTheory

def H1 : Prop :=
  ∃ (f U V : List Bool → List Bool) (a b g h : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime a ∧ IsPolyTime b ∧ IsPolyTime g ∧ IsPolyTime h ∧
    (∀ i x, (f (i :: x)).length = x.length) ∧
    (∀ y, U y ≠ [] ∧ V y ≠ [] ∧ f (U y) = y ∧ f (V y) = y ∧
      [a (U y), b (U y)] ≠ [a (V y), b (V y)] ∧
      ¬ (g (U y) = true ∧ g (V y) = true) ∧ ¬ (h (U y) = true ∧ h (V y) = true)) ∧
    ¬ ∃ r s t : List Bool → Bool, IsPolyTime r ∧ IsPolyTime s ∧ IsPolyTime t ∧
      ∀ y, r (U y) ≠ r (V y) ∧
        (g (U y) = true → s y ≠ r (U y)) ∧ (g (V y) = true → s y ≠ r (V y)) ∧
        (h (U y) = true → t y ≠ r (U y)) ∧ (h (V y) = true → t y ≠ r (V y))

/-- Closure under two Boolean operations and a conditional on a computed word. -/
def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (p q r : List Bool → Bool),
    IsPolyTime f → IsPolyTime p → IsPolyTime q → IsPolyTime r →
    IsPolyTime (fun x => !(p x)) ∧ IsPolyTime (fun x => p x && !(q x)) ∧
    IsPolyTime (fun x => if p (f x) then q x else r x)

lemma leaf : ∀ a b u v : Bool, ¬ (a = true ∧ b = true) →
    (a = true → ((a && !u) || (b && !v)) ≠ u) ∧
    (b = true → ((a && !u) || (b && !v)) ≠ v) := by decide

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2.H1 := by
  rintro ⟨f,U,V,a,b,g,h,hf,ha,hb,hg,hh,len,pair,no⟩ close
  by_contra easy
  have image (m : List Bool → Bool) (hm : IsPolyTime m) :
      IsPolyTime (fun y => m (U y) || m (V y)) := by
    by_contra hard
    apply easy
    refine ⟨f,U,V,a,b,m,hf,ha,hb,hm,len,?_,hard⟩
    intro y
    obtain ⟨u,v,e,d,n,_⟩ := pair y
    exact ⟨u,v,e,d,n⟩
  let p y := a (U y) || a (V y)
  let q y := !a (U y) || !a (V y)
  have hp : IsPolyTime p := image a ha
  have hq : IsPolyTime q := image _ (close f a a b hf ha ha hb).1
  let r x := if p (f x) then (if q (f x) then a x else b x) else b x
  have hr : IsPolyTime r :=
    (close f p _ b hf hp (close f q a b hf hq ha hb).2.2 hb).2.2
  let side (m : List Bool → Bool) y :=
    (m (U y) && !r (U y)) || (m (V y) && !r (V y))
  have hs (m : List Bool → Bool) (hm : IsPolyTime m) : IsPolyTime (side m) :=
    image _ (close f m r b hf hm hr hb).2.1
  apply no
  refine ⟨r,side g,side h,hr,hs g hg,hs h hh,?_⟩
  intro y
  obtain ⟨_,_,e,d,n,i,j⟩ := pair y
  have l := leaf _ _ (r (U y)) (r (V y)) i
  refine ⟨?_,l.1,l.2,leaf _ _ _ _ j⟩
  unfold r
  rw [e,d]
  unfold p q
  revert n
  generalize a (U y) = w
  generalize b (U y) = x
  generalize a (V y) = z
  generalize b (V y) = t
  revert w x z t
  decide

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R3
