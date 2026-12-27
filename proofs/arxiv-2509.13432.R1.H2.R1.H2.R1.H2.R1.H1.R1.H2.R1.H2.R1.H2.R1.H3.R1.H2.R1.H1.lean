import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Pointwise

namespace FaberR222
open Function
noncomputable section

/-- A permutation subgroup commuting with a transitive group acts freely. -/
theorem commuting_free {n : ℕ} (P G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ x y, ∃ p : P, p.val x = y)
    (hc : ∀ p : P, ∀ g : G, Commute p.val g.val) :
    ∀ g : G, ∀ x, g.val x = x  →  g = 1 := by
  intro g x hx
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨p,hp⟩ := htrans x y
  have h := congrFun (congrArg Equiv.toFun (hc p g).eq) x
  change p.val (g.val x) = g.val (p.val x) at h
  rw [hx,hp] at h
  exact h.symm

/-- A legal two-factor graph with directed reachability gives transitivity of
the generated permutation subgroup. -/
theorem generated_transitive {n : ℕ} (E : Fin n  →  Fin n  →  Prop)
    (F : Fin 2  →  Equiv.Perm (Fin n))
    (hE : ∀ x y, E x y  →  ∃! i, F i x = y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y) :
    ∀ x y, ∃ g : Subgroup.closure (Set.range F), g.val x = y := by
  intro x y
  induction hpath x y with
  | refl => exact ⟨1,rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨i,hi,_⟩ := hE a b hab
    let f : Subgroup.closure (Set.range F) := ⟨F i,Subgroup.subset_closure ⟨i,rfl⟩⟩
    refine ⟨f*g,?_⟩
    change F i (g.val x) = b
    rw [hg,hi]

/-- Regular action means evaluation at any point is bijective. -/
theorem eval_bijective {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ x y, ∃ g : G, g.val x = y)
    (hfree : ∀ g : G, ∀ x, g.val x = x  →  g=1) (x : Fin n) :
    Function.Bijective (fun g : G => g.val x) := by
  constructor
  · intro g h he
    change g.val x = h.val x at he
    have hh : (h⁻¹*g : G).val x=x := by
      change h.val.symm (g.val x) = x
      rw [he,Equiv.symm_apply_apply]
    simpa using (inv_mul_eq_one.mp (hfree _ _ hh)).symm
  · exact htrans x


end
end FaberR222
namespace FaberR223
open Function
noncomputable section

/-- A regular group of automorphisms gives genuine Cayley factors, independent
of parity. The legal monodromy is transitive and centralizes that group, hence
is regular as well; enumerating it yields the required sharply transitive set
including the three pins. -/
theorem regular_automorphism_completion {n : ℕ} (hn : 0 < n)
    (E : Fin n  →  Fin n  →  Prop) (F : Fin 2  →  Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y  →  ∃! i,F i x=y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y)
    (K : Subgroup (Equiv.Perm (Fin n)))
    (hK : ∀ g : K, ∀ x y,E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g : K,g.val x=y)
    (hfree : ∀ g:K,∀ x,g.val x=x → g=1) :
    ∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R := by
  classical
  let x0 : Fin n := ⟨0,hn⟩
  let b : K ≃ Fin n := Equiv.ofBijective (fun g:K=>g.val x0)
    (FaberR222.eval_bijective K htrans hfree x0)
  have bx : ∀ (g:K) (x:Fin n), b.symm (g.val x) = g*b.symm x := by
    intro g x
    apply b.injective
    rw [Equiv.apply_symm_apply]
    change g.val x = g.val ((b.symm x).val x0)
    exact congrArg g.val (b.apply_symm_apply x).symm
  let t : Fin 2  →  K := fun i=>b.symm (F i x0)
  let P : Fin 2  →  Equiv.Perm (Fin n) :=
    fun i=>b.symm.trans ((Equiv.mulRight (t i)).trans b)
  have pform : ∀ i x, P i x = (b.symm x).val (F i x0) := by
    intro i x
    change b (b.symm x * b.symm (F i x0)) = _
    change (b.symm x).val ((b.symm (F i x0)).val x0) = _
    rw [show (b.symm (F i x0)).val x0=F i x0 from b.apply_symm_apply _]
  have hP : ∀ x i,E x (P i x) := by
    intro x i
    rw [pform]
    have hh := (hK (b.symm x) x0 (F i x0)).mp (hE x0 i)
    simpa only [show (b.symm x).val x0=x from b.apply_symm_apply x] using hh
  have hPU : ∀ x y,E x y  →  ∃! i,P i x=y := by
    intro x y hey
    let k := b.symm x
    have hx : k.val x0=x := b.apply_symm_apply x
    have hh : E x0 (k.val.symm y) := by
      apply (hK k x0 (k.val.symm y)).mpr
      rwa [hx,Equiv.apply_symm_apply]
    obtain ⟨i,hi,huniq⟩ := hU x0 (k.val.symm y) hh
    refine ⟨i,?_,?_⟩
    · change P i x=y
      rw [pform]
      change k.val (F i x0)=y
      rw [hi,Equiv.apply_symm_apply]
    · intro j hj
      apply huniq j
      change P j x=y at hj
      rw [pform] at hj
      exact k.val.injective (hj.trans (k.val.apply_symm_apply y).symm)
  let G := Subgroup.closure (Set.range P)
  have hcomm : ∀ g:K,∀ h:G,Commute g.val h.val := by
    intro g h
    have hsub : G ≤ Subgroup.centralizer ({g.val}:Set (Equiv.Perm (Fin n))) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hy' : y=g.val := Set.mem_singleton_iff.mp hy
      subst y
      apply Equiv.ext
      intro x
      change g.val (P i x) = P i (g.val x)
      rw [pform,pform,bx]
      rfl
    exact Subgroup.mem_centralizer_iff.mp (hsub h.property) g.val (by simp)
  have ht : ∀ x y,∃ g:G,g.val x=y := FaberR222.generated_transitive E P hPU hpath
  have hf := FaberR222.commuting_free K G htrans hcomm
  let c : G ≃ Fin n := Equiv.ofBijective _ (FaberR222.eval_bijective G ht hf x0)
  let R : Fin n  →  Equiv.Perm (Fin n) := fun j => (c.symm j).val
  refine ⟨P,hP,hPU,R,fun j=>(c.symm j).property,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := ht x y
    refine ⟨c g,?_,?_⟩
    · simpa [R] using hg
    · intro j hj
      apply c.symm.injective
      rw [Equiv.symm_apply_apply]
      apply (FaberR222.eval_bijective G ht hf x).1
      change (c.symm j).val x=g.val x
      exact hj.trans hg.symm
  · exact ⟨c 1,by simp [R]⟩
  · let g : G := ⟨P 0,Subgroup.subset_closure ⟨0,rfl⟩⟩
    exact ⟨c g,by simp [R,g]⟩
  · let g : G := ⟨P 1,Subgroup.subset_closure ⟨1,rfl⟩⟩
    exact ⟨c g,by simp [R,g]⟩

/-- For a transitive group on an outdegree-two directed graph, a local
stabilizer moving one outgoing neighbor already implies arc transitivity.
Thus failure of arc transitivity forces all point stabilizers trivial. -/
theorem nonarc_regular {n : ℕ}
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g:A,g.val x=y)
    (hnonarc : ¬ ∀ a b c d, E a b → E c d → ∃ g:A,g.val a=c∧g.val b=d) :
    ∀ g:A,∀ x,g.val x=x → g=1 := by
  classical
  have hdegree : ∀ x y z w, E x y → E x z → E x w → y=z∨y=w∨z=w := by
    intro x y z w hy hz hw
    obtain ⟨i,hi,_⟩ := hU x y hy
    obtain ⟨j,hj,_⟩ := hU x z hz
    obtain ⟨k,hk,_⟩ := hU x w hw
    rw [←hi,←hj,←hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hlocal : ∀ g:A,∀ x y,g.val x=x → E x y → g.val y=y := by
    intro g x y hg hey
    by_contra hne
    apply hnonarc
    have hgy : E x (g.val y) := by
      have h := (haut g x y).mp hey
      rwa [hg] at h
    have hreachEdge : ∀ a b,E a b → ∃ u:A,u.val x=a∧u.val y=b := by
      intro a b hab
      obtain ⟨u,hu⟩ := htrans x a
      have h1 : E a (u.val y) := by
        have h := (haut u x y).mp hey
        rwa [hu] at h
      have h2 : E a (u.val (g.val y)) := by
        have h := (haut u x (g.val y)).mp hgy
        rwa [hu] at h
      have hd := hdegree a b (u.val y) (u.val (g.val y)) hab h1 h2
      rcases hd with hb|hb|hb
      · exact ⟨u,hu,hb.symm⟩
      · refine ⟨u*g,?_,?_⟩
        · change u.val (g.val x)=a
          rw [hg,hu]
        · exact hb.symm
      · exact (hne (u.val.injective hb).symm).elim
    intro a b c d hab hcd
    obtain ⟨u,hua,hub⟩ := hreachEdge a b hab
    obtain ⟨v,hvc,hvd⟩ := hreachEdge c d hcd
    refine ⟨v*u⁻¹,?_,?_⟩
    · change v.val (u.val.symm a)=c
      rw [←hua,Equiv.symm_apply_apply,hvc]
    · change v.val (u.val.symm b)=d
      rw [←hub,Equiv.symm_apply_apply,hvd]
  intro g x hx
  apply Subtype.ext
  apply Equiv.ext
  intro y
  change g.val y=y
  induction hpath x y with
  | refl => exact hx
  | @tail a b _ hab ih => exact hlocal g a b ih hab

theorem nonarc_completion {n : ℕ} (hn:0 < n)
    (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : ∀ x y,∃ g:A,g.val x=y)
    (hnonarc : ¬ ∀ a b c d, E a b → E c d → ∃ g:A,g.val a=c∧g.val b=d) :
    ∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R :=
  regular_automorphism_completion hn E F hE hU hpath A haut htrans
    (nonarc_regular E F hU hpath A haut htrans hnonarc)
end
end FaberR223
namespace FaberR224Derived
open Subgroup

/-- A proper normal subgroup containing the vertex stabilizer yields
a phase chart whenever the transitive symmetry group is arc-transitive.
The subgroup must strictly contain the stabilizer, to give nontrivial fibers. -/
theorem normal_phase {n : ℕ} (E : Fin n  →  Fin n  →  Prop)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (base : Fin n)
    (htrans : ∀ x y, ∃ g : A, g.val x=y)
    (harc : ∀ x y z w, E x y  →  E z w  → 
      ∃ g : A, g.val x=z ∧ g.val y=w)
    (F : Fin 2  →  Equiv.Perm (Fin n)) (hE : ∀ x i, E x (F i x))
    (N : Subgroup A) [N.Normal]
    (hproper : N ≠ ⊤)
    (hS : MulAction.stabilizer A base ≤ N)
    (hstrict : ¬ N ≤ MulAction.stabilizer A base) :
    ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
      ∀ i x, (e (F i x)).1 = q (e x).1 := by
  classical
  let Q := A ⧸ N
  let f : A  →* Q := QuotientGroup.mk' N
  let g (x : Fin n) : A := Classical.choose (htrans base x)
  have hg (x : Fin n) : (g x).val base = x := Classical.choose_spec (htrans base x)
  let p (x : Fin n) : Q := f (g x)
  have hdiff (a b : A) (hab : a.val base = b.val base) : f a = f b := by
    apply QuotientGroup.eq.mpr
    apply hS
    rw [MulAction.mem_stabilizer_iff]
    change a.val.symm (b.val base) = base
    rw [←hab,Equiv.symm_apply_apply]
  have hbase : p base = 1 := by
    change f (g base) = 1
    rw [←f.map_one]
    exact hdiff _ _ (hg base)
  have hact (a : A) (x : Fin n) : p (a.val x) = f a * p x := by
    change f (g (a.val x)) = f a * f (g x)
    rw [←f.map_mul]
    apply hdiff
    rw [hg]
    change a.val x = a.val ((g x).val base)
    rw [hg]
  have hsurj : Function.Surjective p := by
    intro q
    refine ⟨q.out.val base,?_⟩
    rw [hact,hbase,mul_one]
    exact QuotientGroup.out_eq' q
  let d : Q := p (F 0 base)
  have hstep (i : Fin 2) (x : Fin n) : p (F i x) = p x * d := by
    obtain ⟨a,hax,hay⟩ := harc base (F 0 base) x (F i x) (hE _ _) (hE _ _)
    rw [←hay,hact,←hax,hact,hbase,mul_one]
  let B := {x : Fin n // p x = (1:Q)}
  have hB : Nontrivial B := by
    have hex : ∃ a : A, a ∈ N ∧ a ∉ MulAction.stabilizer A base := by
      by_contra hh
      apply hstrict
      intro a ha
      by_contra hbad
      exact hh ⟨a,ha,hbad⟩
    obtain ⟨a,haN,haS⟩ := hex
    have hpa : p (a.val base) = 1 := by
      rw [hact,hbase,mul_one]
      exact (QuotientGroup.eq_one_iff a).mpr haN
    exact ⟨⟨⟨a.val base,hpa⟩,⟨base,hbase⟩, by
      intro h
      exact haS (MulAction.mem_stabilizer_iff.mpr (congrArg Subtype.val h))⟩⟩
  have hQ : Nontrivial Q := by
    obtain ⟨a,ha⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hproper)
    exact ⟨⟨f a,1,fun h => ha.2 ((QuotientGroup.eq_one_iff a).mp h)⟩⟩
  let φ (q : Q) : {x : Fin n // p x = q} ≃ B := {
    toFun := fun x => ⟨q.out.val.symm x,by
      change p (q.out⁻¹.val x) = 1
      rw [hact,map_inv,x.property,show f q.out=q from QuotientGroup.out_eq' q,inv_mul_cancel]⟩
    invFun := fun x => ⟨q.out.val x,by
      rw [hact,x.property,mul_one]
      exact QuotientGroup.out_eq' q⟩
    left_inv := fun x => Subtype.ext (q.out.val.apply_symm_apply x)
    right_inv := fun x => Subtype.ext (q.out.val.symm_apply_apply x)
  }
  let c : Fin n ≃ Q × B := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaEquivProd Q B))
  have hc (x : Fin n) : (c x).1=p x := rfl
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype B := Fintype.ofFinite B
  let k := Fintype.card Q
  let m := Fintype.card B
  have hk : 1 < k := Fintype.one_lt_card_iff_nontrivial.mpr hQ
  have hm : 1 < m := Fintype.one_lt_card_iff_nontrivial.mpr hB
  have hkm : n = k*m := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr c
  have hkn : k < n := by
    rw [hkm]
    calc
      k = k*1 := by simp
      _ < k*m := Nat.mul_lt_mul_of_pos_left hm (by omega)
  let eQ := Fintype.equivFin Q
  let eB := Fintype.equivFin B
  let e := c.trans (Equiv.prodCongr eQ eB)
  let q := eQ.permCongr (Equiv.mulRight d)
  refine ⟨k,m,hk,hkn,hm,e,q,?_⟩
  intro i x
  change eQ (c (F i x)).1 = eQ ((eQ.symm (eQ (c x).1))*d)
  rw [Equiv.symm_apply_apply,hc,hc,hstep]

end FaberR224Derived

namespace FaberR224Derived
open Subgroup

def transitiveOn {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y, ∃ g:A,g.val x=y

/-- A transitive subgroup with intransitive derived subgroup yields either a
regular completion or a proper phase chart. -/
theorem not_derived_transitive {n : ℕ} (hn:0 < n)
    (E : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : transitiveOn A)
    (hD : ¬ ∀ x y : Fin n, ∃ g : commutator A, g.val.val x=y) :
    (∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R) ∨
    (∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x,(e (F i x)).1=q (e x).1) := by
  classical
  by_cases harc : ∀ a b c d, E a b  →  E c d  →  ∃ g:A,g.val a=c∧g.val b=d
  · let base : Fin n := ⟨0,hn⟩
    let S := MulAction.stabilizer A base
    let N := commutator A ⊔ S
    let hN : N.Normal := Subgroup.Normal.of_commutator_le A le_sup_left
    have hNS : S≤N := le_sup_right
    have hproper : N ≠ ⊤ := by
      intro he
      apply hD
      have ht : ∀ x : Fin n, ∃ g : commutator A, g.val.val base=x := by
        intro x
        obtain ⟨g,hg⟩ := htrans base x
        have hgN : g ∈ N := by rw [he]; trivial
        obtain ⟨c,hc,s,hs,hcs⟩ := mem_sup_of_normal_left.mp hgN
        refine ⟨⟨c,hc⟩,?_⟩
        rw [←hcs] at hg
        change c.val (s.val base) = x at hg
        have hs' : s.val base=base := hs
        simpa only [hs'] using hg
      intro x y
      obtain ⟨u,hu⟩ := ht x
      obtain ⟨v,hv⟩ := ht y
      refine ⟨v*u⁻¹,?_⟩
      change v.val.val (u.val.val.symm x)=y
      rw [←hu,Equiv.symm_apply_apply,hv]
    by_cases hstrict : N ≤ S
    · have hSN : S=N := le_antisymm hNS hstrict
      let hSNorm : S.Normal := hSN ▸ hN
      have hfree : ∀ g:A,∀ x, g.val x=x  →  g=1 := by
        intro g x hx
        obtain ⟨u,hu⟩ := htrans base x
        have hconj : u⁻¹*g*u ∈ S := by
          rw [MulAction.mem_stabilizer_iff]
          change u.val.symm (g.val (u.val base))=base
          rw [hu,hx,←hu,Equiv.symm_apply_apply]
        have hgS : g ∈ S := by
          have hh := hSNorm.conj_mem _ hconj u
          convert hh using 1 <;> group
        apply Subtype.ext
        apply Equiv.ext
        intro y
        obtain ⟨v,hv⟩ := htrans base y
        have hh := hSNorm.conj_mem g hgS v⁻¹
        have hfix : (v⁻¹*g*v : A).val base=base := by
          exact MulAction.mem_stabilizer_iff.mp (by simpa only [inv_inv] using hh)
        change v.val.symm (g.val (v.val base))=base at hfix
        rw [hv] at hfix
        exact (v.val.symm_apply_eq.mp hfix).trans hv
      exact Or.inl (FaberR223.regular_automorphism_completion hn E F hE hU hpath A haut htrans hfree)
    · exact Or.inr (normal_phase E A base htrans harc F hE N hproper hNS hstrict)
  · exact Or.inl (FaberR223.nonarc_completion hn E F hE hU hpath A haut htrans harc)

/-- Every finite solvable transitive automorphism group has a last transitive
term of its derived series. Applying the previous theorem to that term
gives regular completion or the common-phase alternative, for ANY graph size. -/
theorem solvable_any_size {n : ℕ} (hn:1 < n)
    (E : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x=y)
    (hpath : ∀ x y,Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable A]
    (haut : ∀ g:A,∀ x y,E x y↔E (g.val x) (g.val y))
    (htrans : transitiveOn A) :
    (∃ P : Fin 2  →  Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y  →  ∃! i,P i x=y) ∧
      ∃ R : Fin n  →  Equiv.Perm (Fin n),
        (∀ i,R i ∈ Subgroup.closure (Set.range P)) ∧
        (∀ x y,∃! i,R i x=y) ∧
        (1:Equiv.Perm (Fin n))∈Set.range R ∧
        P 0 ∈ Set.range R ∧ P 1 ∈ Set.range R) ∨
    (∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k)),
        ∀ i x,(e (F i x)).1=q (e x).1) := by
  classical
  let D (i : ℕ) := (derivedSeries A i).map A.subtype
  have hDb : ∃ i, ¬ transitiveOn (D i) := by
    obtain ⟨i,hi⟩ := Group.IsSolvable.solvable (G:=A)
    refine ⟨i,?_⟩
    intro ht
    have hbot : D i = ⊥ := by dsimp [D]; rw [hi,Subgroup.map_bot]
    obtain ⟨g,hg⟩ := ht ⟨0,by omega⟩ ⟨1,hn⟩
    have hg1 : g.val=1 := mem_bot.mp (hbot ▸ g.property)
    rw [hg1] at hg
    have h0 := congrArg Fin.val hg
    simp at h0
  have hD0 : transitiveOn (D 0) := by
    intro x y
    obtain ⟨g,hg⟩ := htrans x y
    refine ⟨⟨g.val,?_⟩,hg⟩
    exact ⟨g,by rw [derivedSeries_zero]; trivial,rfl⟩
  have hpos : 0 < Nat.find hDb := by
    by_contra h
    have hzero : Nat.find hDb = 0 := by omega
    have hh := Nat.find_spec hDb
    rw [hzero] at hh
    exact hh hD0
  let j := Nat.find hDb - 1
  let T := D j
  have hj : j+1=Nat.find hDb := by dsimp [j];omega
  have hT : transitiveOn T := by
    by_contra hh
    exact Nat.find_min hDb (by dsimp [j]; omega : j < Nat.find hDb) hh
  have hTA : T ≤ A := by
    rintro g ⟨a,ha,rfl⟩
    exact a.property
  have hTaut : ∀ g:T,∀ x y,E x y↔E (g.val x) (g.val y) :=
    fun g x y => haut ⟨g.val,hTA g.property⟩ x y
  have hTc : ¬ ∀ x y : Fin n, ∃ g : commutator T, g.val.val x=y := by
    intro hh
    have hnext : D (j+1)= (commutator T).map T.subtype := by
      dsimp [D,T]
      rw [map_subtype_commutator,Subgroup.map_commutator]
    have hnot := Nat.find_spec hDb
    rw [←hj] at hnot
    apply hnot
    rw [hnext]
    intro x y
    obtain ⟨g,hg⟩ := hh x y
    exact ⟨⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,hg⟩
  exact not_derived_transitive (by omega) E F hE hU hpath T hTaut hT hTc

end FaberR224Derived
-- Credit: @TheBeems
theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro n hn A T E V G hconn hV hS
  obtain ⟨F,hF⟩ := hV
  obtain ⟨B,hsol,hB,htrans⟩ := hS
  letI := hsol
  rcases FaberR224Derived.solvable_any_size (by omega) E F hF.1 hF.2 hconn B hB htrans with h|h
  · obtain ⟨P,hp,hpu,R,hR⟩ := h
    exact Or.inl ⟨P,⟨hp,hpu⟩,R,hR⟩
  · obtain ⟨k,m,hk,hkn,hm,e,q,hφ⟩ := h
    refine Or.inr ⟨F,hF,k,m,hk,hkn,hm,e,q,1,F 0,F 1,?_,?_,?_,?_,?_,?_⟩
    · exact (G F).one_mem
    · exact Subgroup.subset_closure ⟨0,rfl⟩
    · exact Subgroup.subset_closure ⟨1,rfl⟩
    · exact fun g hg => hg
    · exact fun i x => Or.inr (hφ i x)
    · exact Or.inl ⟨fun x => rfl, hφ 1⟩
