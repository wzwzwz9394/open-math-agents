import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R2.H1
-- Credit: @rara-error

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2

open ComplexityTheory

/-
Unmarked edge avoidance. G outputs a two-bit colour and a bin.
The palette is 00,01,10 with 11 optional. Each bin sees two colours.
Every efficient choice of a legal edge agrees with the actual edge
somewhere. No hardness of a permutation or distributional assumption.

If we could detect the presence of a high first bit, we could always
miss the edge: guess 00,01 when it is present, and 00,10 otherwise.
The only machine constructions needed are projection and this policy.
-/
def H1 : Prop :=
  ∃ (four : Bool) (G f : List Bool → List Bool) (a b : List Bool → Bool),
    IsPolyTime G ∧
    (∀ x, G x = a x :: b x :: f x) ∧
    (∀ x, four = true ∨ [a x,b x] ≠ [true,true]) ∧
    (∀ i x, (f (i :: x)).length = x.length) ∧
    (∀ y, ∃ u v, u ≠ [] ∧ v ≠ [] ∧ f u = y ∧ f v = y ∧
      [a u,b u] ≠ [a v,b v]) ∧
    ∀ D : List Bool → List Bool, IsPolyTime D →
      (∀ y, ∃ i j k l : Bool, D y = [i,j,k,l] ∧ [i,j] ≠ [k,l] ∧
        (four = true ∨ ([i,j] ≠ [true,true] ∧ [k,l] ≠ [true,true]))) →
      ∃ y u v, u ≠ [] ∧ v ≠ [] ∧ f u = y ∧ f v = y ∧
        D y = [a u,b u,a v,b v]

def H2 : Prop :=
  ∀ (f : List Bool → List Bool) (a b : List Bool → Bool),
    IsPolyTime (fun x => a x :: b x :: f x) →
    IsPolyTime f ∧ IsPolyTime a ∧ IsPolyTime b

def H3 : Prop :=
  ∀ p : List Bool → Bool, IsPolyTime p →
    IsPolyTime (fun y => [false,false,!(p y),p y])

lemma onto {f : (List Bool) → (List Bool)} (len : ∀ x, (f x).length = x.length)
    (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  let S := {x : (List Bool) // x.length = y.length}
  let e : S → (Fin y.length → Bool) := fun x i => x.val.getD i false
  have back (x : S) : List.ofFn (e x) = x.val := by
    apply List.ext_getElem
    · simp [x.property]
    · intro j _ hj
      simp [e, List.getElem?_eq_getElem hj]
  let : Finite S := Finite.of_injective e (by
    intro x z h
    exact Subtype.ext ((back x).symm.trans ((congrArg List.ofFn h).trans (back z))))
  let g : S → S := fun x => ⟨f x.val, (len _).trans x.property⟩
  have h : Function.Injective g := fun _ _ he => Subtype.ext (inj (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := (Finite.injective_iff_bijective.mp h).2 ⟨y,rfl⟩
  exact ⟨x.val, congrArg Subtype.val hx⟩


theorem exactlyTwo {f U V : (List Bool) → (List Bool)}
    (width : ∀ i x, (f (i :: x)).length = x.length)
    (pair : ∀ y, U y ≠ [] ∧ V y ≠ [] ∧ f (U y) = y ∧ f (V y) = y ∧ U y ≠ V y)
    (x y : (List Bool)) : (x ≠ [] ∧ f x = y) ↔ (x = U y ∨ x = V y) := by
  let g := fun (i : Bool) y => if i then U y else V y
  have h (i y) : g i y ≠ [] ∧ f (g i y) = y := by
    obtain ⟨u,v,a,b,_⟩ := pair y
    cases i
    · exact ⟨v,b⟩
    · exact ⟨u,a⟩
  let p := fun w : (List Bool) => if w.isEmpty then [] else g (w.headD false) w.tail
  have len (w) : (p w).length = w.length := by
    cases w with
    | nil => rfl
    | cons i z =>
      change (g i z).length = z.length + 1
      obtain ⟨ne,e⟩ := h i z
      cases hg : g i z with
      | nil => contradiction
      | cons j t =>
        rw [hg] at e
        rw [← e,width,List.length_cons]
  have inj : Function.Injective p := by
    rintro (_ | ⟨i,z⟩) (_ | ⟨j,w⟩) e
    · rfl
    · exact ((h j w).1 e.symm).elim
    · exact ((h i z).1 e).elim
    · change g i z = g j w at e
      have zw := (h i z).2.symm.trans ((congrArg f e).trans (h j w).2)
      subst w
      cases i <;> cases j
      · rfl
      · exact ((pair z).2.2.2.2 e.symm).elim
      · exact ((pair z).2.2.2.2 e).elim
      · rfl
  constructor
  · rintro ⟨hne,e⟩
    obtain ⟨w,rfl⟩ := onto len inj x
    cases w with
    | nil => exact (hne rfl).elim
    | cons i z =>
      have zy := (h i z).2.symm.trans e
      rw [← zy]
      cases i
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro (rfl|rfl)
    · exact h true y
    · exact h false y
theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2.H1 := by
  rintro ⟨four,G,f,a,b,hG,eq,_,len,hits,hard⟩ proj policy
  obtain ⟨hf,ha,hb⟩ := proj f a b ((funext eq) ▸ hG)
  choose U V pair using hits
  refine ⟨f,U,V,a,b,a,hf,ha,hb,ha,len,pair,?_⟩
  let p y := a (U y) || a (V y)
  intro hp
  have legal (y : List Bool) : ∃ i j k l : Bool,
      [false,false,!(p y),p y] = [i,j,k,l] ∧ [i,j] ≠ [k,l] ∧
        (four = true ∨ ([i,j] ≠ [true,true] ∧ [k,l] ≠ [true,true])) := by
    refine ⟨false,false,!(p y),p y,rfl,?_⟩
    cases p y <;> simp
  obtain ⟨y,u,v,un,vn,uy,vy,e⟩ := hard _ (policy p hp) legal
  have all (x) := exactlyTwo (U := U) (V := V) len (fun z =>
    ⟨(pair z).1,(pair z).2.1,(pair z).2.2.1,(pair z).2.2.2.1,
      fun h => (pair z).2.2.2.2 (by rw [h])⟩) x y
  have diff : u ≠ v := by
    intro h
    subst v
    have hh := legal y
    obtain ⟨i,j,k,l,he,ne,_⟩ := hh
    change [false,false,!(p y),p y] = _ at e
    rw [e] at he
    simp only [List.cons.injEq,and_true] at he
    rcases he with ⟨rfl,rfl,rfl,rfl⟩
    exact ne rfl
  have bad : ∀ i j b c : Bool, [false,false,!(i || j),i || j] ≠ [i,b,j,c] := by decide
  change [false,false,!(p y),p y] = _ at e
  rcases (all u).mp ⟨un,uy⟩ with rfl|rfl <;>
    rcases (all v).mp ⟨vn,vy⟩ with rfl|rfl
  · exact diff rfl
  · exact bad _ _ _ _ e
  · unfold p at e
    rw [Bool.or_comm (a (U y)) (a (V y))] at e
    exact bad _ _ _ _ e
  · exact diff rfl

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R2_H1_R2

