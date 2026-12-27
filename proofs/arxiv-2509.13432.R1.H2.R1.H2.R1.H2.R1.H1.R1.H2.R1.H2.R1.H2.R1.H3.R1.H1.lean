import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Data.Nat.Factors
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Basic


open scoped Pointwise

namespace FaberR221

variable {V G : Type*} [Group G] [MulAction G V]

/-- An odd-order graph automorphism of a forward-binary graph which fixes one
vertex fixes all vertices reachable from it. No transitivity or finiteness
assumption is needed for this local propagation. -/
theorem odd_fixed_reachable (r : V → V → Prop)
    (hdegree : ∀ x y z w, r x y → r x z → r x w → y = z ∨ y = w ∨ z = w)
    (g : G) (k : ℕ) (hpow : g ^ (2*k+1) = 1)
    (haut : ∀ x y, r x y → r (g • x) (g • y))
    {x y : V} (hx : g • x = x) (hxy : Relation.ReflTransGen r x y) :
    g • y = y := by
  induction hxy with
  | refl => exact hx
  | @tail u v hxu huv ih =>
    by_contra hne
    have h₁ : r u (g • v) := by simpa [ih] using haut u v huv
    have h₂ : r u (g • (g • v)) := by simpa [ih] using haut u (g • v) h₁
    have hne₂ : g • (g • v) ≠ g • v := by
      intro he
      exact hne (MulAction.injective g he)
    have hs : g • (g • v) = v := by
      rcases hdegree u v (g • v) (g • (g • v)) huv h₁ h₂ with e | e | e
      · exact (hne e.symm).elim
      · exact e.symm
      · exact (hne₂ e.symm).elim
    have heven : ∀ m : ℕ, (g ^ (2*m)) • v = v := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        rw [show 2*(m+1) = 2*m+2 by omega, pow_add, mul_smul,
          pow_two, mul_smul, hs, hm]
    have hodd : (g ^ (2*k+1)) • v = g • v := by
      rw [pow_succ', mul_smul, heven]
    rw [hpow, one_smul] at hodd
    exact hne hodd.symm

/-- In a strongly connected forward-binary graph, an odd-exponent group
 element fixing a vertex acts trivially; for a faithful action it is identity. -/
theorem odd_fixed_eq_one [FaithfulSMul G V] (r : V → V → Prop)
    (hdegree : ∀ x y z w, r x y → r x z → r x w → y = z ∨ y = w ∨ z = w)
    (hconn : ∀ x y, Relation.ReflTransGen r x y)
    (g : G) (k : ℕ) (hpow : g ^ (2*k+1) = 1)
    (haut : ∀ x y, r x y → r (g • x) (g • y))
    (x : V) (hx : g • x = x) : g = 1 := by
  apply eq_of_smul_eq_smul (α := V)
  intro y
  rw [one_smul]
  exact odd_fixed_reachable r hdegree g k hpow haut hx (hconn x y)

/-- A finite faithful automorphism group's vertex stabilizer has no odd prime
factor, hence its cardinality is a power of two. -/
theorem stabilizer_card_pow_two [Finite G] [FaithfulSMul G V] (r : V → V → Prop)
    (hdegree : ∀ x y z w, r x y → r x z → r x w → y = z ∨ y = w ∨ z = w)
    (hconn : ∀ x y, Relation.ReflTransGen r x y)
    (haut : ∀ g : G, ∀ x y, r x y → r (g • x) (g • y)) (x : V) :
    ∃ m : ℕ, Nat.card (MulAction.stabilizer G x) = 2^m := by
  let S := MulAction.stabilizer G x
  have hpos : Nat.card S ≠ 0 := Nat.ne_of_gt Nat.card_pos
  refine ⟨(Nat.card S).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hpos ?_⟩
  intro p hp hdvd
  by_contra hp2
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := S) p hdvd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hpowS : g ^ (2*k+1) = 1 := by
    rw [← hk, ← hg, pow_orderOf_eq_one]
  have hpow : (g : G) ^ (2*k+1) = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg (fun z : S => (z : G)) hpowS
  have hx : (g : G) • x = x := g.property
  have h1 : (g : G) = 1 := odd_fixed_eq_one r hdegree hconn (g : G) k hpow (haut g) x hx
  have h1S : g = 1 := Subtype.ext h1
  have hp1 : p = 1 := hg.symm.trans (orderOf_eq_one_iff.mpr h1S)
  exact hp.ne_one hp1

end FaberR221

namespace FaberR223

open Subgroup MulAction

/-- Every proper subgroup of a finite 2-group is contained in a subgroup of index two. -/
theorem index_two_over {G : Type*} [Group G] [Finite G]
    (hp : IsPGroup 2 G) (S : Subgroup G) (hS : S ≠ ⊤) :
    ∃ M : Subgroup G, S ≤ M ∧ M.index = 2 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M,hmax,hle⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
  let : Group.IsNilpotent G := hp.isNilpotent
  let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hmax
  have hP : IsPGroup 2 (G ⧸ M) := hp.to_quotient M
  have hneq : Nat.card (G ⧸ M) ≠ 1 := by
    intro h
    apply hmax.1
    exact Subgroup.index_eq_one.mp (M.index_eq_card.trans h)
  have hdvd := hP.card_eq_or_dvd.resolve_left hneq
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) 2 hdvd
  let Z := Subgroup.zpowers g
  have hZ : Z ≠ ⊥ := by
    apply Subgroup.zpowers_ne_bot.mpr
    intro he
    rw [he,orderOf_one] at hg
    omega
  let φ := QuotientGroup.mk' M
  have hk : φ.ker = M := QuotientGroup.ker_mk' M
  have hsurj : Function.Surjective φ := QuotientGroup.mk'_surjective M
  have hklt : φ.ker < Z.comap φ := by
    refine lt_of_le_of_ne (Subgroup.ker_le_comap φ Z) ?_
    intro he
    apply hZ
    apply (Subgroup.comap_injective hsurj)
    -- ker is the preimage of bottom.
    rw [← he]
    rfl
  have hlt : M < Z.comap φ := by simpa only [hk] using hklt
  have htop : Z.comap φ = ⊤ := hmax.2 _ hlt
  have hZtop : Z = ⊤ := (Subgroup.comap_injective hsurj) (by simpa using htop)
  have hcard : Nat.card (G ⧸ M) = 2 := by
    have hc := Nat.card_zpowers g
    change Nat.card Z = orderOf g at hc
    rw [hZtop,Subgroup.card_top,hg] at hc
    exact hc
  exact ⟨M,hle,M.index_eq_card.trans hcard⟩

/-- An index-two subgroup over a point stabilizer yields an invariant binary
partition with equal-size fibers, using the quotient-product equivalence. -/
theorem binary_chart
    (n : ℕ) (A : Subgroup (Equiv.Perm (Fin n))) (base : Fin n)
    (htrans : ∀ x y : Fin n, ∃ g : A, g.val x = y)
    (M : Subgroup A) (hM : MulAction.stabilizer A base ≤ M)
    (hidx : M.index = 2) (hn : 2 < n) :
    ∃ m : ℕ, 1 < m ∧ ∃ e : Fin n ≃ Fin 2 × Fin m,
      ∀ g : A, ∀ x y, (e (g.val x)).1 = (e (g.val y)).1 ↔ (e x).1 = (e y).1 := by
  classical
  let S := MulAction.stabilizer A base
  let : M.Normal := Subgroup.normal_of_index_eq_two hidx
  let oe : MulAction.orbit A base ≃ Fin n := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, by
      intro v
      obtain ⟨g,hg⟩ := htrans base v
      exact ⟨⟨v,⟨g,hg⟩⟩,rfl⟩⟩
  let f : Fin n ≃ A ⧸ S := oe.symm.trans (MulAction.orbitEquivQuotientStabilizer A base)
  have f_on (g : A) : f (g.val base) = (g : A ⧸ S) := by
    apply f.symm.injective
    rw [Equiv.symm_apply_apply]
    change g.val base = ((MulAction.orbitEquivQuotientStabilizer A base).symm (g : A ⧸ S)).val
    exact (MulAction.orbitEquivQuotientStabilizer_symm_apply A base g).symm
  let p : A ⧸ S ≃ (A ⧸ M) × (M ⧸ S.subgroupOf M) :=
    Subgroup.quotientEquivProdOfLE hM
  let : Fintype (A ⧸ M) := Fintype.ofFinite _
  let : Fintype (M ⧸ S.subgroupOf M) := Fintype.ofFinite _
  have hc : Fintype.card (A ⧸ M) = 2 := by
    rw [← Nat.card_eq_fintype_card,← M.index_eq_card,hidx]
  let eq1 : (A ⧸ M) ≃ Fin 2 := (Fintype.equivFin _).trans (finCongr hc)
  let m := Fintype.card (M ⧸ S.subgroupOf M)
  let eq2 : (M ⧸ S.subgroupOf M) ≃ Fin m := Fintype.equivFin _
  let e := (f.trans p).trans (Equiv.prodCongr eq1 eq2)
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_prod] at hcard
  have hm : 1 < m := by omega
  have e_on (g : A) : (e (g.val base)).1 = eq1 (g : A ⧸ M) := by
    change eq1 (p (f (g.val base))).1 = eq1 (g : A ⧸ M)
    rw [f_on]
    rfl
  refine ⟨m,hm,e,?_⟩
  intro g x y
  obtain ⟨a,ha⟩ := htrans base x
  obtain ⟨b,hb⟩ := htrans base y
  rw [← ha,← hb,← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply]
  change (e ((g*a).val base)).1 = (e ((g*b).val base)).1 ↔
    (e (a.val base)).1 = (e (b.val base)).1
  simp only [e_on,eq1.injective.eq_iff,QuotientGroup.mk_mul]
  exact mul_left_cancel_iff

end FaberR223

namespace FaberR223

open MulAction

theorem two_power_chart
    (n a : ℕ) (hsize : n = 2^a) (hn : 2 < n)
    (E : Fin n → Fin n → Prop)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y : Fin n, ∃ g : A, g.val x = y)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hV : (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u)) :
    ∃ m : ℕ, 1 < m ∧ ∃ e : Fin n ≃ Fin 2 × Fin m,
      ∀ g : A, ∀ x y, (e (g.val x)).1 = (e (g.val y)).1 ↔ (e x).1 = (e y).1 := by
  classical
  let base : Fin n := ⟨0,by omega⟩
  have hdegree : ∀ x y z w, E x y → E x z → E x w → y=z ∨ y=w ∨ z=w := by
    intro x y z w hy hz hw
    obtain ⟨i, hi, _⟩ := hV.2 x y hy
    obtain ⟨j, hj, _⟩ := hV.2 x z hz
    obtain ⟨k, hk, _⟩ := hV.2 x w hw
    rw [← hi, ← hj, ← hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hpres : ∀ g : A, ∀ x y : Fin n, E x y → E (g • x) (g • y) := by
    intro g x y he
    exact (haut g x y).mp he
  obtain ⟨s,hs⟩ := FaberR221.stabilizer_card_pow_two E hdegree hconn hpres base
  let oe : MulAction.orbit A base ≃ Fin n := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, by
      intro v
      obtain ⟨g,hg⟩ := htrans base v
      exact ⟨⟨v,⟨g,hg⟩⟩,rfl⟩⟩
  have hgroup : Nat.card A = 2^(a+s) := by
    have hc := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup A base)
    rw [Nat.card_prod, Nat.card_congr oe, hs] at hc
    simpa [hsize,pow_add] using hc.symm
  let S := MulAction.stabilizer A base
  have hSn : S ≠ ⊤ := by
    intro h
    let w : Fin n := ⟨1,by omega⟩
    obtain ⟨g,hg⟩ := htrans base w
    have hmem : g ∈ S := by
      rw [h]
      trivial
    have hfix : g.val base = base := MulAction.mem_stabilizer_iff.mp hmem
    have he : base = w := hfix.symm.trans hg
    have hv := congrArg Fin.val he
    simp [base,w] at hv
  obtain ⟨M,hle,hidx⟩ := index_two_over (IsPGroup.of_card hgroup) S hSn
  exact binary_chart n A base htrans M hle hidx hn

end FaberR223

namespace FaberR223

/-- An invariant binary partition in a strongly connected vertex-transitive
2-factor graph can always be respected by a legal recoloring. -/
theorem binary_partition_recolor {V : Type*} [Finite V]
    (E : V → V → Prop) (b : V → Fin 2) (hb : Function.Surjective b)
    (hc : ∀ x y, Relation.ReflTransGen E x y)
    (ht : ∀ x y, ∃ g : Equiv.Perm V, g x = y ∧
      (∀ u v,E (g u) (g v) ↔ E u v) ∧
      (∀ u v,b (g u) = b (g v) ↔ b u = b v))
    (F : Fin 2 → Equiv.Perm V)
    (hE : ∀ x i,E x (F i x))
    (hU : ∀ x y,E x y → ∃! i,F i x = y) :
    ∃ P : Fin 2 → Equiv.Perm V,
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y → ∃! i,P i x = y) ∧
      ∃ σ : Fin 2 → Equiv.Perm (Fin 2),∀ i x,b (P i x) = σ i (b x) := by
  classical
  let q : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hswap : ∀ a c : Fin 2, a ≠ c → c = q a := by decide
  by_cases hall : ∀ x y,E x y → b x ≠ b y
  · exact ⟨F,hE,hU,fun _ => q,fun i x => hswap _ _ (hall x (F i x) (hE x i))⟩
  push Not at hall
  obtain ⟨a,z,haz,hstay⟩ := hall
  have hcrossSome : ∃ x y,E x y ∧ b x ≠ b y := by
    by_contra hn
    push Not at hn
    have hpath : ∀ x y, Relation.ReflTransGen E x y → b x = b y := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | tail _ he ih => exact ih.trans (hn _ _ he)
    obtain ⟨x,hx⟩ := hb 0
    obtain ⟨y,hy⟩ := hb 1
    exact (by decide : (0 : Fin 2) ≠ 1) (hx.symm.trans ((hpath x y (hc x y)).trans hy))
  obtain ⟨c,d,hcd,hcross⟩ := hcrossSome
  have crossOut (x : V) : ∃ y,E x y ∧ b x ≠ b y := by
    obtain ⟨g,hgx,hgE,hgb⟩ := ht c x
    refine ⟨g d,?_ ,?_⟩
    · rw [← hgx]; exact (hgE c d).2 hcd
    · rw [← hgx]; exact fun he => hcross ((hgb c d).1 he)
  have stayOut (x : V) : ∃ y,E x y ∧ b x = b y := by
    obtain ⟨g,hgx,hgE,hgb⟩ := ht a x
    refine ⟨g z,?_ ,?_⟩
    · rw [← hgx]; exact (hgE a z).2 haz
    · rw [← hgx]; exact (hgb a z).2 hstay
  have crossIn (y : V) : ∃ x,E x y ∧ b x ≠ b y := by
    obtain ⟨g,hgy,hgE,hgb⟩ := ht d y
    refine ⟨g c,?_ ,?_⟩
    · rw [← hgy]; exact (hgE c d).2 hcd
    · rw [← hgy]; exact fun he => hcross ((hgb c d).1 he)
  have stayIn (y : V) : ∃ x,E x y ∧ b x = b y := by
    obtain ⟨g,hgy,hgE,hgb⟩ := ht z y
    refine ⟨g a,?_ ,?_⟩
    · rw [← hgy]; exact (hgE a z).2 haz
    · rw [← hgy]; exact (hgb a z).2 hstay
  have outTwo (x y z w : V) (hy:E x y) (hz:E x z) (hw:E x w) :
      y=z ∨ y=w ∨ z=w := by
    obtain ⟨i,hi,_⟩ := hU x y hy
    obtain ⟨j,hj,_⟩ := hU x z hz
    obtain ⟨k,hk,_⟩ := hU x w hw
    rw [← hi,← hj,← hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have inTwo (x z w y : V) (hx:E x y) (hz:E z y) (hw:E w y) :
      x=z ∨ x=w ∨ z=w := by
    obtain ⟨i,hi,_⟩ := hU x y hx
    obtain ⟨j,hj,_⟩ := hU z y hz
    obtain ⟨k,hk,_⟩ := hU w y hw
    have hi' : x = (F i).symm y := by rw [← hi,Equiv.symm_apply_apply]
    have hj' : z = (F j).symm y := by rw [← hj,Equiv.symm_apply_apply]
    have hk' : w = (F k).symm y := by rw [← hk,Equiv.symm_apply_apply]
    rw [hi',hj',hk']
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have crossOutUnique (x y z : V) (hy:E x y) (hz:E x z)
      (hby:b x ≠ b y) (hbz:b x ≠ b z) : y=z := by
    obtain ⟨w,hw,hbw⟩ := stayOut x
    rcases outTwo x y z w hy hz hw with h|h|h
    · exact h
    · exact (hby (h ▸ hbw)).elim
    · exact (hbz (h ▸ hbw)).elim
  have stayOutUnique (x y z : V) (hy:E x y) (hz:E x z)
      (hby:b x = b y) (hbz:b x = b z) : y=z := by
    obtain ⟨w,hw,hbw⟩ := crossOut x
    rcases outTwo x y z w hy hz hw with h|h|h
    · exact h
    · exact (hbw (h ▸ hby)).elim
    · exact (hbw (h ▸ hbz)).elim
  have crossInUnique (x z y : V) (hx:E x y) (hz:E z y)
      (hbx:b x ≠ b y) (hbz:b z ≠ b y) : x=z := by
    obtain ⟨w,hw,hbw⟩ := stayIn y
    rcases inTwo x z w y hx hz hw with h|h|h
    · exact h
    · exact (hbx (h ▸ hbw)).elim
    · exact (hbz (h ▸ hbw)).elim
  have stayInUnique (x z y : V) (hx:E x y) (hz:E z y)
      (hbx:b x = b y) (hbz:b z = b y) : x=z := by
    obtain ⟨w,hw,hbw⟩ := crossIn y
    rcases inTwo x z w y hx hz hw with h|h|h
    · exact h
    · exact (hbw (h ▸ hbx)).elim
    · exact (hbw (h ▸ hbz)).elim
  let A (x:V) := (crossOut x).choose
  let B (x:V) := (stayOut x).choose
  have hA (x:V) : E x (A x) ∧ b x ≠ b (A x) := (crossOut x).choose_spec
  have hB (x:V) : E x (B x) ∧ b x = b (B x) := (stayOut x).choose_spec
  have hAi : Function.Injective A := by
    intro x z he
    exact crossInUnique x z (A x) (hA x).1 (by simpa only [he] using (hA z).1)
      (hA x).2 (by simpa only [he] using (hA z).2)
  have hBi : Function.Injective B := by
    intro x z he
    exact stayInUnique x z (B x) (hB x).1 (by simpa only [he] using (hB z).1)
      (hB x).2 (by simpa only [he] using (hB z).2)
  let A' : Equiv.Perm V := Equiv.ofBijective A ⟨hAi,Finite.surjective_of_injective hAi⟩
  let B' : Equiv.Perm V := Equiv.ofBijective B ⟨hBi,Finite.surjective_of_injective hBi⟩
  let P : Fin 2 → Equiv.Perm V := Fin.cases A' (fun _ => B')
  let σ : Fin 2 → Equiv.Perm (Fin 2) := Fin.cases q (fun _ => 1)
  have hP0 (x:V) : P 0 x=A x := rfl
  have hP1 (x:V) : P 1 x=B x := rfl
  refine ⟨P,?_,?_,σ,?_⟩
  · intro x i
    fin_cases i
    · exact (hA x).1
    · exact (hB x).1
  · intro x y hy
    by_cases hby : b x=b y
    · refine ⟨1,stayOutUnique x (B x) y (hB x).1 hy (hB x).2 hby,?_⟩
      intro i hi
      fin_cases i
      · have h0 : A x = y := hi
        exact ((hA x).2 (h0 ▸ hby)).elim
      · rfl
    · refine ⟨0,crossOutUnique x (A x) y (hA x).1 hy (hA x).2 hby,?_⟩
      intro i hi
      fin_cases i
      · rfl
      · have h1 : B x = y := hi
        exact (hby (h1 ▸ (hB x).2)).elim
  · intro i x
    fin_cases i
    · exact hswap _ _ (hA x).2
    · exact (hB x).2.symm

end FaberR223

namespace FaberR221

theorem twoBlockPhase
    (n m : ℕ) (hm : 1 < m) (E : Fin n → Fin n → Prop)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hV : (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u))
    (e : Fin n ≃ Fin 2 × Fin m)
    (σ : Fin 2 → Equiv.Perm (Fin 2))
    (hσ : ∀ i x, (e (F i x)).1 = σ i (e x).1) :
    ∃ (F' : Fin 2 → Equiv.Perm (Fin n)),
      ((∀ v i, E v (F' i v)) ∧ (∀ v u, E v u → ∃! i, F' i v = u)) ∧
      ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k))
        (X Y Z : Equiv.Perm (Fin n)),
      let G := Subgroup.closure (Set.range F')
      X ∈ G ∧ Y ∈ G ∧ Z ∈ G ∧
      (∀ g : Equiv.Perm (Fin n), g = 1 ∨ g = F' 0 ∨ g = F' 1 →
        g = X ∨ g = Y ∨ g = Z) ∧
      (∀ i x, (e (F' i x)).1 = (e x).1 ∨ (e (F' i x)).1 = q (e x).1) ∧
      (((∀ x, (e (X x)).1 = (e x).1) ∧ (∀ x, (e (Z x)).1 = q (e x).1)) ∨
        ((∀ x, (e (X x)).1 = q (e x).1) ∧ (∀ x, (e (Z x)).1 = (e x).1))) := by
  classical
  have hnon : ∃ i, σ i ≠ 1 := by
    by_contra h
    have hh (i : Fin 2) : σ i = 1 := by
      by_contra hi
      exact h ⟨i,hi⟩
    have hkeep : ∀ a b, E a b → (e a).1 = (e b).1 := by
      intro a b hab
      obtain ⟨i, hi, _⟩ := hV.2 a b hab
      rw [← hi, hσ, hh i]
      rfl
    have hpath (a b : Fin n) (hab : Relation.ReflTransGen E a b) : (e a).1 = (e b).1 := by
      induction hab with
      | refl => rfl
      | tail _ he ih => exact ih.trans (hkeep _ _ he)
    let a := e.symm (0, (⟨0, by omega⟩ : Fin m))
    let b := e.symm (1, (⟨0, by omega⟩ : Fin m))
    have hh := hpath a b (hconn a b)
    have h01 : (0 : Fin 2) = 1 := by simpa [a,b] using hh
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  obtain ⟨j,hj⟩ := hnon
  let j' : Fin 2 := if j=0 then 1 else 0
  have hjj : ∀ i : Fin 2, i=j ∨ i=j' := by
    intro i
    fin_cases i <;> fin_cases j <;> simp [j']
  have htwo : ∀ q r : Equiv.Perm (Fin 2), q ≠ 1 → r=1 ∨ r=q := by decide
  have hcard := Fintype.card_congr e
  simp at hcard
  have hn : 2 < n := by omega
  refine ⟨F,hV,2,m,by decide,hn,hm,e,σ j,1,F j',F j,?_⟩
  dsimp
  refine ⟨Subgroup.one_mem _, Subgroup.subset_closure ⟨j',rfl⟩,
    Subgroup.subset_closure ⟨j,rfl⟩, ?_, ?_, Or.inl ⟨?_,?_⟩⟩
  · intro g hg
    rcases hg with hg | hg | hg
    · exact Or.inl hg
    · rcases hjj 0 with h0|h0
      · exact Or.inr (Or.inr (hg.trans (congrArg F h0)))
      · exact Or.inr (Or.inl (hg.trans (congrArg F h0)))
    · rcases hjj 1 with h1|h1
      · exact Or.inr (Or.inr (hg.trans (congrArg F h1)))
      · exact Or.inr (Or.inl (hg.trans (congrArg F h1)))
  · intro i x
    rcases htwo (σ j) (σ i) hj with hi|hi
    · left
      rw [hσ,hi]
      rfl
    · right
      rw [hσ,hi]
  · intro x
    rfl
  · intro x
    exact hσ j x

end FaberR221


namespace FaberR223

theorem two_power_phase (n a : ℕ) (hsize : n=2^a) (hn : 2 < n) (E : Fin n → Fin n → Prop)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y : Fin n, ∃ g : A, g.val x = y)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hV : (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u)) :
    ∃ (F' : Fin 2 → Equiv.Perm (Fin n)),
      ((∀ v i, E v (F' i v)) ∧ (∀ v u, E v u → ∃! i, F' i v = u)) ∧
      ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      ∃ (e : Fin n ≃ Fin k × Fin m) (q : Equiv.Perm (Fin k))
        (X Y Z : Equiv.Perm (Fin n)),
      let G := Subgroup.closure (Set.range F')
      X ∈ G ∧ Y ∈ G ∧ Z ∈ G ∧
      (∀ g : Equiv.Perm (Fin n), g = 1 ∨ g = F' 0 ∨ g = F' 1 →
        g = X ∨ g = Y ∨ g = Z) ∧
      (∀ i x, (e (F' i x)).1 = (e x).1 ∨ (e (F' i x)).1 = q (e x).1) ∧
      (((∀ x, (e (X x)).1 = (e x).1) ∧ (∀ x, (e (Z x)).1 = q (e x).1)) ∨
        ((∀ x, (e (X x)).1 = q (e x).1) ∧ (∀ x, (e (Z x)).1 = (e x).1))) := by

  classical
  obtain ⟨m,hm,e,he⟩ := two_power_chart n a hsize hn E hconn A haut htrans F hV
  let b : Fin n → Fin 2 := fun x => (e x).1
  have hb : Function.Surjective b := by
    intro i
    refine ⟨e.symm (i, (⟨0, by omega⟩ : Fin m)),?_⟩
    simp [b]
  have ht : ∀ x y, ∃ g : Equiv.Perm (Fin n), g x = y ∧
      (∀ u v,E (g u) (g v) ↔ E u v) ∧
      (∀ u v,b (g u) = b (g v) ↔ b u = b v) := by
    intro x y
    obtain ⟨g,hg⟩ := htrans x y
    exact ⟨g.val,hg,fun u v => (haut g u v).symm,he g⟩
  obtain ⟨P,hP,hPU,σ,hσ⟩ :=
    binary_partition_recolor E b hb hconn ht F hV.1 hV.2
  exact FaberR221.twoBlockPhase n m hm E hconn P ⟨hP,hPU⟩ e σ hσ

end FaberR223


-- Credit: @TheBeems
open OMA.S_arxiv_2509_13432

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n hn A T E V G hconn hvt hex
  obtain ⟨a,ha,hsize⟩ := hn
  have htwo : 2 < n := by
    rw [hsize]
    have hp : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let Aut : Subgroup (Equiv.Perm (Fin n)) := {
    carrier := {g | ∀ x y, E x y ↔ E (g x) (g y)}
    one_mem' := by simp
    mul_mem' := by
      intro g h hg hh x y
      exact (hh x y).trans (hg (h x) (h y))
    inv_mem' := by
      intro g hg x y
      simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm }
  have haut (g : Aut) (x y : Fin n) : E x y ↔ E (g.val x) (g.val y) := g.property x y
  have htrans (x y : Fin n) : ∃ g : Aut, g.val x = y := by
    obtain ⟨g,hxy,hg⟩ := hvt x y
    exact ⟨⟨g,fun u v => (hg u v).symm⟩,hxy⟩
  obtain ⟨F,hV⟩ := hex
  exact FaberR223.two_power_phase n a hsize htwo E hconn Aut haut htrans F hV
