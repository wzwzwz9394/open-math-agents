import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open OMA.S_arxiv_2509_13432

-- Generic quotient/deck completion, independent of vertex-transitivity.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ F : Fin 2 → Equiv.Perm (Fin n),(∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,let G:=Subgroup.closure (Set.range F);
    ∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧
    ∃ L:Fin k→Equiv.Perm (Fin n),(∀ i,L i∈G)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧
    ∃ D:Fin m→Equiv.Perm (Fin n),(∀ j,D j∈G)∧(∀ j x,(e (D j x)).1=(e x).1)∧
      (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧
      (∀ g:Equiv.Perm (Fin n),g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j)) →
    ∃ P:Fin n→Equiv.Perm (Fin n),(∀ i,P i∈Subgroup.closure (Set.range F))∧
      (∀ x y,∃! i,P i x=y)∧(1:Equiv.Perm (Fin n))∈Set.range P∧F 0∈Set.range P∧F 1∈Set.range P

-- Exact complementary residual; all previous conditions remain in force.
def H2 : Prop :=
  ∀ n:ℕ,0 < n → let A:=Fin n; let T:=Equiv.Perm A; ∀ E:A → A → Prop,let V (F:Fin 2 → T):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → T):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:A ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (∃ F:Fin 2 → T,V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:A → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C (t:Bool):Prop:=∃ F:Fin 2 → T,V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:T,X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:T,g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (T), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); (¬ C false) → let W:Prop:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧k < n∧1 < m∧∃ e:A≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g ∈ G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1)); (¬ W) → (¬ ∃ F:Fin 2→T,V F ∧ (∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m, ∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j))) → ∃ F:Fin 2 → T,V F ∧ ∃ P:A → T,(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:T) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n hn E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hblock C hnoC W hnoW
  let B : (Fin 2 → Equiv.Perm (Fin n)) → Prop := fun F =>
    ∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,let G:=Subgroup.closure (Set.range F);
        ∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧
        ∃ L:Fin k→Equiv.Perm (Fin n),(∀ i,L i∈G)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧
        ∃ D:Fin m→Equiv.Perm (Fin n),(∀ j,D j∈G)∧(∀ j x,(e (D j x)).1=(e x).1)∧
          (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧
          (∀ g:Equiv.Perm (Fin n),g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j)
  by_cases hb : ∃ F:Fin 2→Equiv.Perm (Fin n),V F∧B F
  · obtain ⟨F,hV,hD⟩ := hb
    exact ⟨F,hV,h1 n hn F hD⟩
  · exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hblock hnoC hnoW hb
end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
