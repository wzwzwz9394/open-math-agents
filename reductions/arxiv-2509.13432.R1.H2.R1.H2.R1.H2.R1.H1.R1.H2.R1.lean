import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step arxiv-2509.13432.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open OMA.S_arxiv_2509_13432

-- H1 is the labelled complete-bipartite matching completion in a full
-- translation wreath chart. Pins need only be disjoint upstairs.
def H1 : Prop :=
  ∀ n k m:ℕ,0 < n→1 < k→k < n→1 < m→∀ F:Fin 2→Equiv.Perm (Fin n),∀ e:Fin n≃Fin k×ZMod m,let G:=Subgroup.closure (Set.range F); (∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g ∈ G,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))→(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1))→(∀ x i,F i x ≠ x)→(∀ x,F 0 x ≠ F 1 x)→∃ P:Fin n→Equiv.Perm (Fin n),(∀ i,P i ∈ G)∧(∀ x y,∃! i,P i x=y)∧(1:Equiv.Perm (Fin n))∈Set.range P∧F 0∈Set.range P∧F 1∈Set.range P

-- The complementary exact graph residual: no such translation chart.
def H2 : Prop :=
  ∀ n:ℕ,0 < n → ∀ E:Fin n → Fin n → Prop,let V (F:Fin 2 → Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); (¬ C false) → let W:Prop:=∃ F:Fin 2→Equiv.Perm (Fin n),V F∧∃ k m:ℕ,1 < k∧k < n∧1 < m∧∃ e:Fin n≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g ∈ G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1)); (¬ W) → ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n → Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 n hn E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hblock C hnoC
  let W:Prop:=∃ F:Fin 2→Equiv.Perm (Fin n),V F∧∃ k m:ℕ,1 < k∧k < n∧1 < m∧∃ e:Fin n≃Fin k×ZMod m,(∀ q:Equiv.Perm (Fin k),∀ c:Fin k→ZMod m,∃ g ∈ G F,∀ x,e (g x)=(q (e x).1,(e x).2+c (e x).1))∧(∀ i,∃ q:Equiv.Perm (Fin k),∃ c:Fin k→ZMod m,∀ x,e (F i x)=(q (e x).1,(e x).2+c (e x).1))
  by_cases hw : W
  · obtain ⟨F,hV,k,m,hk,hkn,hm,e,hfull,hf⟩ := hw
    have hfixed : ∀ x i,F i x ≠ x := by
      intro x i he
      have h := hV.1 x i
      rw [he] at h
      exact hloop x h
    have hsep : ∀ x,F 0 x ≠ F 1 x := by
      intro x he
      obtain ⟨i,hi,hu⟩ := hV.2 x (F 0 x) (hV.1 x 0)
      have h0 : (0:Fin 2)=i := hu 0 rfl
      have h1' : (1:Fin 2)=i := hu 1 he.symm
      exact (by decide : (0:Fin 2)≠1) (h0.trans h1'.symm)
    exact ⟨F,hV,h1 n k m hn hk hkn hm F e hfull hf hfixed hsep⟩
  · exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hblock hnoC hw

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
