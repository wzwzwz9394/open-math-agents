import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Exclude twice an odd prime power by the phase branch, and composite odd prime powers by the deck branch.
-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.S_arxiv_2509_13432

def H1 : Prop :=
  ∀ n:ℕ,(∃ p a:ℕ,p.Prime ∧ p≠2 ∧ 0<a ∧ n=2*p^a) → let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop, let V (F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G (F:Fin 2→T):=Subgroup.closure (Set.range F);(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∃ F:Fin 2→T,V F)→∃ F:Fin 2 → T,V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:T,X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:T,g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1)))

def H2 : Prop :=
  ∀ n:ℕ,(∃ p a:ℕ,p.Prime ∧ p≠2 ∧ 1<a ∧ n=p^a) → let A:=Fin n;let T:=Equiv.Perm A;∀ E:A→A→Prop, let V (F:Fin 2→T):=(∀ v i,E v (F i v))∧(∀ v u,E v u→∃! i,F i v=u);let G (F:Fin 2→T):=Subgroup.closure (Set.range F);(∀ x y,Relation.ReflTransGen E x y)→vertexTransitive E→(∃ F:Fin 2→T,V F)→∃ F:Fin 2→T,V F ∧ (∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m, ∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j))

def H3 : Prop :=
    ∀ n:ℕ,0 < n → let A:=Fin n; let T:=Equiv.Perm A; ∀ E:A → A → Prop,let V (F:Fin 2 → T):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → T):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:A ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (¬ ∃ p a:ℕ,p.Prime∧p≠2∧0<a∧n=2*p^a) → (¬ ∃ p a:ℕ,p.Prime∧p≠2∧1<a∧n=p^a) → (∃ F:Fin 2 → T,V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:A → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C:Prop:=∃ F:Fin 2 → T,V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:T,X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:T,g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))); (¬ C) → let W:Prop:=∃ F:Fin 2→T,V F∧∃ k m:ℕ,1 < k∧k < n∧1 < m∧∃ e:A≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g ∈ G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1)); (¬ W) → (¬ ∃ F:Fin 2→T,V F ∧ (∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:A≃Fin k×Fin m, ∃ q:Fin k→Equiv.Perm (Fin k),(∀ u v,∃! i,q i u=v)∧ ∃ L:Fin k→T,(∀ i,L i∈G F)∧(∀ i x,(e (L i x)).1=q i (e x).1)∧ ∃ D:Fin m→T,(∀ j,D j∈G F)∧(∀ j x,(e (D j x)).1=(e x).1)∧ (∀ x y,(e x).1=(e y).1→∃! j,D j x=y)∧ (∀ g:T,g=1∨g=F 0∨g=F 1→∃ i j,g=L i*D j))) → ∃ F:Fin 2 → T,V F ∧ ∃ P:A → T,(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:T) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 n hn A T E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hblock C hnoC W hnoW hnoD
  by_cases hsize : ∃ p a : ℕ, p.Prime ∧ p≠2 ∧ 0<a ∧ n=2*p^a
  · obtain ⟨F,hF,k,m,hk,hkn,hm,e,q,X,Y,Z,hX,hY,hZ,hpins,hquot,hphase⟩ :=
      h1 n hsize E hconn hvt ⟨hblock.choose,hblock.choose_spec.1⟩
    exact (hnoC ⟨F,hF,k,m,hk,hkn,hm,e,q,X,Y,Z,hX,hY,hZ,hpins,hquot,hphase,by intro h; cases h⟩).elim
  by_cases hs : ∃ p a : ℕ, p.Prime ∧ p≠2 ∧ 1<a ∧ n=p^a
  · exact (hnoD (h2 n hs E hconn hvt ⟨hblock.choose,hblock.choose_spec.1⟩)).elim
  · apply h3 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hsize hs hblock _ hnoW hnoD
    rintro ⟨F,hF,k,m,hk,hkn,hm,e,q,X,Y,Z,hX,hY,hZ,hpins,hquot,hphase⟩
    exact hnoC ⟨F,hF,k,m,hk,hkn,hm,e,q,X,Y,Z,hX,hY,hZ,hpins,hquot,hphase,by intro h; cases h⟩
end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
