import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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


namespace FaberR221

variable {α : Type*}


-- Parity averaging of the colors of an existing two-factorization.
theorem odd_equivariant_factorization
    [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (K : Subgroup (Equiv.Perm α)) [Fintype K]
    (hcard : (Fintype.card K : ZMod 2) = 1)
    (hK : ∀ g : K, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (F : Fin 2 → Equiv.Perm α)
    (hF : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y) :
    ∃ P : Fin 2 → Equiv.Perm α,
      (∀ x i, E x (P i x)) ∧
      (∀ x y, E x y → ∃! i, P i x = y) ∧
      (∀ g : K, ∀ i x, P i (g.val x) = g.val (P i x)) := by
  classical
  let c : α → α → ZMod 2 := fun x y => if y = F 0 x then 0 else 1
  have hdiff (x : α) : F 0 x ≠ F 1 x := by
    intro h
    obtain ⟨i, _, hi⟩ := hU x (F 0 x) (hF x 0)
    have h0 := hi 0 rfl
    have h1 := hi 1 h.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.trans h1.symm)
  have ec : ∀ x y, E x y → y = F 0 x ∨ y = F 1 x := by
    intro x y h
    obtain ⟨i, hi, _⟩ := hU x y h
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  have cout : ∀ x y z, E x y → E x z → y ≠ z → c x y + c x z = 1 := by
    intro x y z hy hz hn
    by_cases hy0 : y = F 0 x
    · have hz0 : z ≠ F 0 x := fun h => hn (hy0.trans h.symm)
      simp [c, hy0, hz0]
    · have hz0 : z = F 0 x := by
        by_contra hz0
        have hy1 := (ec x y hy).resolve_left hy0
        have hz1 := (ec x z hz).resolve_left hz0
        exact hn (hy1.trans hz1.symm)
      simp [c, hy0, hz0]
  have cin : ∀ x z y, E x y → E z y → x ≠ z → c x y + c z y = 1 := by
    intro x z y hx hz hn
    by_cases hx0 : y = F 0 x
    · have hz0 : y ≠ F 0 z := fun h => hn ((F 0).injective (hx0.symm.trans h))
      simp only [c, if_pos hx0, if_neg hz0, zero_add]
    · have hz0 : y = F 0 z := by
        by_contra hz0
        have hx1 := (ec x y hx).resolve_left hx0
        have hz1 := (ec z y hz).resolve_left hz0
        exact hn ((F 1).injective (hx1.symm.trans hz1))
      simp only [c, if_neg hx0, if_pos hz0, add_zero]
  let av : α → α → ZMod 2 := fun x y => ∑ g : K, c (g.val x) (g.val y)
  have avinv (h : K) (x y : α) : av (h.val x) (h.val y) = av x y := by
    calc
      av (h.val x) (h.val y) =
          ∑ g : K, c ((g*h).val x) ((g*h).val y) := by
        simp [av, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      _ = av x y := by
        exact Equiv.sum_comp (Equiv.mulRight h) (fun g : K => c (g.val x) (g.val y))
  have aout : ∀ x y z, E x y → E x z → y ≠ z → av x y + av x z = 1 := by
    intro x y z hy hz hn
    change (∑ g : K, c (g.val x) (g.val y)) + (∑ g : K, c (g.val x) (g.val z)) = 1
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _g : K, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro g _
        exact cout _ _ _ ((hK g _ _).mp hy) ((hK g _ _).mp hz) (fun h => hn (g.val.injective h))
      _ = 1 := by simpa using hcard
  have ain : ∀ x z y, E x y → E z y → x ≠ z → av x y + av z y = 1 := by
    intro x z y hx hz hn
    change (∑ g : K, c (g.val x) (g.val y)) + (∑ g : K, c (g.val z) (g.val y)) = 1
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _g : K, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro g _
        exact cin _ _ _ ((hK g _ _).mp hx) ((hK g _ _).mp hz) (fun h => hn (g.val.injective h))
      _ = 1 := by simpa using hcard
  let ci (i : Fin 2) : ZMod 2 := i.val
  have cij : Function.Injective ci := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have ccover (v : ZMod 2) : ∃ i : Fin 2, ci i = v := by
    fin_cases v
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have cneq (i : Fin 2) : ci i + ci i ≠ 1 := by
    fin_cases i <;> decide
  have bit_unique : ∀ i j l : Fin 2, ci j + ci l = 1 → ci j ≠ ci i → ci l = ci i := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> decide
  let f (i : Fin 2) (x : α) : α :=
    if av x (F 0 x) = ci i then F 0 x else F 1 x
  have fe (i : Fin 2) (x : α) : E x (f i x) := by
    simp only [f]
    split <;> exact hF x _
  have fc (i : Fin 2) (x : α) : av x (f i x) = ci i := by
    have hs := aout x (F 0 x) (F 1 x) (hF x 0) (hF x 1) (hdiff x)
    simp only [f]
    split
    · assumption
    · rename_i hn
      have ⟨j,hj⟩ := ccover (av x (F 0 x))
      have ⟨l,hl⟩ := ccover (av x (F 1 x))
      rw [← hj, ← hl] at hs
      rw [← hj] at hn
      rw [← hl]
      exact bit_unique i j l hs hn
  have fj (i : Fin 2) : Function.Injective (f i) := by
    intro x z he
    by_contra hn
    have hh : E z (f i x) := by simpa only [he] using fe i z
    have hs := ain x z (f i x) (fe i x) hh hn
    have hz : av z (f i x) = ci i := by simpa only [he] using fc i z
    rw [fc i x, hz] at hs
    exact cneq i hs
  let P (i : Fin 2) : Equiv.Perm α :=
    Equiv.ofBijective (f i) ⟨fj i, Finite.surjective_of_injective (fj i)⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x i
    exact fe i x
  · intro x y hy
    obtain ⟨i,hi⟩ := ccover (av x y)
    have he : f i x = y := by
      by_contra hn
      have hs := aout x (f i x) y (fe i x) hy hn
      rw [fc i x, ← hi] at hs
      exact cneq i hs
    refine ⟨i, he, ?_⟩
    intro j hj
    apply cij
    have hcol := fc j x
    change f j x = y at hj
    rw [hj, ← hi] at hcol
    exact hcol.symm
  · intro g i x
    change f i (g.val x) = g.val (f i x)
    by_contra hn
    have hh := aout (g.val x) (f i (g.val x)) (g.val (f i x))
      (fe i _) ((hK g _ _).mp (fe i x)) hn
    rw [fc i _, avinv g, fc i x] at hh
    exact cneq i hh

theorem odd_card_zmod_two {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨r, hr⟩ := h
  rw [hr, Nat.cast_add, Nat.cast_mul]
  have ht : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [ht]
  simp



variable {α : Type*}

/-- Orbits under the natural permutation action, without requiring an action instance. -/
def orbitSetoid (K : Subgroup (Equiv.Perm α)) : Setoid α where
  r x y := ∃ g : K, g.val x = y
  iseqv := ⟨fun x => ⟨1,rfl⟩, by
    rintro x y ⟨g,hg⟩
    exact ⟨g⁻¹, by rw [← hg]; exact g.val.symm_apply_apply x⟩,
    by
      rintro x y z ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨h*g, by simp [Subgroup.coe_mul, Equiv.Perm.mul_apply,hg,hh]⟩⟩

/-- An equivariant permutation of a free finite subgroup action has genuine
right-translation chart coordinates. -/
theorem free_commuting_chart [Finite α] (K : Subgroup (Equiv.Perm α))
    (hfree : ∀ g : K, ∀ x : α, g.val x = x → g = 1)
    (P : Fin 2 → Equiv.Perm α)
    (hcomm : ∀ g : K, ∀ i x, P i (g.val x) = g.val (P i x)) :
    ∃ e : α ≃ Quotient (orbitSetoid K) × K,
      ∀ i, ∃ q : Equiv.Perm (Quotient (orbitSetoid K)),
      ∃ c : Quotient (orbitSetoid K) → K,
      ∀ x, e (P i x) = (q (e x).1, (e x).2 * c (e x).1) := by
  classical
  let Ω := Quotient (orbitSetoid K)
  let π (x : α) : Ω := Quotient.mk _ x
  let base (o : Ω) : α := Quotient.out o
  have base_eq (o : Ω) : π (base o) = o := Quotient.out_eq _
  have πeq (x y : α) : π x = π y ↔ ∃ g : K, g.val x = y := Quotient.eq
  have gclass (g : K) (x : α) : π (g.val x) = π x :=
    ((πeq x (g.val x)).2 ⟨g,rfl⟩).symm
  let f (og : Ω × K) : α := og.2.val (base og.1)
  have fclass (og : Ω × K) : π (f og) = og.1 := by
    exact (gclass og.2 (base og.1)).trans (base_eq og.1)
  have fj : Function.Injective f := by
    rintro ⟨o,g⟩ ⟨o',h⟩ he
    have ho : o = o' := by
      simpa only [fclass] using congrArg π he
    subst o'
    change g.val (base o) = h.val (base o) at he
    have hh : (h⁻¹*g).val (base o) = base o := by
      simp [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply,he]
    have hgh : h⁻¹*g = 1 := hfree _ _ hh
    have hg : g = h := (inv_mul_eq_one.mp hgh).symm
    subst h
    rfl
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := (πeq (base (π x)) x).mp (base_eq (π x))
    exact ⟨(π x,g), hg⟩
  let ef : Ω × K ≃ α := Equiv.ofBijective f ⟨fj,fs⟩
  let e := ef.symm
  have ef_apply (o : Ω) (g : K) : ef (o,g) = g.val (base o) := rfl
  have e_pair (o : Ω) (g : K) : e (g.val (base o)) = (o,g) := ef.symm_apply_apply (o,g)
  have eclass (x : α) : (e x).1 = π x := by
    have hh := ef.apply_symm_apply x
    change f (e x) = x at hh
    exact (fclass (e x)).symm.trans (congrArg π hh)
  refine ⟨e, ?_⟩
  intro i
  let qf (o : Ω) := π (P i (base o))
  have q_on (x : α) : qf (π x) = π (P i x) := by
    obtain ⟨g,hg⟩ := (πeq (base (π x)) x).mp (base_eq (π x))
    change π (P i (base (π x))) = π (P i x)
    conv_rhs => rw [← hg, hcomm]
    exact (gclass g (P i (base (π x)))).symm
  have qj : Function.Injective qf := by
    intro o o' h
    change π (P i (base o)) = π (P i (base o')) at h
    obtain ⟨g,hg⟩ := (πeq _ _).mp h
    have hg' : g.val (base o) = base o' := (P i).injective (by simpa only [hcomm] using hg)
    have h' := (πeq (base o) (base o')).2 ⟨g,hg'⟩
    simpa only [base_eq] using h'
  have qs : Function.Surjective qf := by
    intro o
    refine ⟨π ((P i).symm (base o)), ?_⟩
    rw [q_on]
    simp only [Equiv.apply_symm_apply,base_eq]
  let q : Equiv.Perm Ω := Equiv.ofBijective qf ⟨qj,qs⟩
  let c (o : Ω) : K := (e (P i (base o))).2
  have ec (o : Ω) : e (P i (base o)) = (q o,c o) := by
    apply Prod.ext
    · exact eclass _
    · rfl
  have bp (o : Ω) : (c o).val (base (q o)) = P i (base o) := by
    have hh := ef.apply_symm_apply (P i (base o))
    change ef (e (P i (base o))) = P i (base o) at hh
    rw [ec o,ef_apply] at hh
    exact hh
  refine ⟨q,c, ?_⟩
  intro x
  let o := (e x).1
  let g := (e x).2
  have hx : g.val (base o) = x := by
    have hh := ef.apply_symm_apply x
    change f (e x) = x at hh
    exact hh
  change e (P i x) = (q o,g*c o)
  rw [← hx,hcomm,← bp o]
  have hm : g.val ((c o).val (base (q o))) = (g*c o).val (base (q o)) := by
    simp [Subgroup.coe_mul,Equiv.Perm.mul_apply]
  rw [hm]
  exact e_pair (q o) (g*c o)


/-- The same actual chart in the finite-cardinality coordinates used by the Faber parent. -/
theorem free_commuting_fin_chart (n : ℕ) (K : Subgroup (Equiv.Perm (Fin n))) [Fintype K]
    (hm : 1 < Fintype.card K) (hmn : Fintype.card K < n)
    (hfree : ∀ g : K, ∀ x : Fin n, g.val x = x → g = 1)
    (P : Fin 2 → Equiv.Perm (Fin n))
    (hcomm : ∀ g : K, ∀ i x, P i (g.val x) = g.val (P i x)) :
    ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧
      m = Fintype.card K ∧ ∃ e : Fin n ≃ Fin k × Fin m,
      ∃ σ : Fin 2 → Equiv.Perm (Fin k),
      ∀ i x, (e (P i x)).1 = σ i (e x).1 := by
  classical
  obtain ⟨e,hchart⟩ := free_commuting_chart K hfree P hcomm
  let Ω := Quotient (orbitSetoid K)
  letI : Fintype Ω := Fintype.ofFinite Ω
  let k := Fintype.card Ω
  let m := Fintype.card K
  have hcard : n = k*m := by
    simpa [k,m] using Fintype.card_congr e
  have hk : 1 < k := by
    by_contra hk
    have hkl : k ≤ 1 := by omega
    have hle := Nat.mul_le_mul_right m hkl
    omega
  have hkn : k < n := by
    have hpos : 0 < k := by omega
    have hl : k*1 < k*m := Nat.mul_lt_mul_of_pos_left hm hpos
    omega
  let eq1 : Ω ≃ Fin k := Fintype.equivFin Ω
  let eq2 : K ≃ Fin m := Fintype.equivFin K
  let q (i : Fin 2) : Equiv.Perm Ω := Classical.choose (hchart i)
  let c (i : Fin 2) : Ω → K := Classical.choose (Classical.choose_spec (hchart i))
  have hc (i : Fin 2) (x : Fin n) :
      e (P i x) = (q i (e x).1,(e x).2*c i (e x).1) :=
    Classical.choose_spec (Classical.choose_spec (hchart i)) x
  let e' := e.trans (Equiv.prodCongr eq1 eq2)
  let σ (i : Fin 2) : Equiv.Perm (Fin k) := (eq1.symm.trans (q i)).trans eq1
  refine ⟨k,m,hk,hkn,hm,rfl,e',σ,?_⟩
  intro i x
  change eq1 (e (P i x)).1 = eq1 (q i (eq1.symm (eq1 (e x).1)))
  rw [hc]
  simp


/-- Direct graph recognition from a free odd automorphism subgroup, with an already
available legal factorization. The output is a new legal invariant factorization and
a proper finite equal-fiber quotient. -/
theorem odd_free_proper_chart (n : ℕ) (E : Fin n → Fin n → Prop)
    (K : Subgroup (Equiv.Perm (Fin n))) [Fintype K]
    (hm : 1 < Fintype.card K) (hmn : Fintype.card K < n)
    (hodd : Odd (Fintype.card K))
    (hfree : ∀ g : K, ∀ x : Fin n, g.val x = x → g = 1)
    (hK : ∀ g : K, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hF : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y) :
    ∃ P : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i, E x (P i x)) ∧
      (∀ x y, E x y → ∃! i, P i x = y) ∧
      ∃ k m : ℕ, 1 < k ∧ k < n ∧ 1 < m ∧ m = Fintype.card K ∧
        ∃ e : Fin n ≃ Fin k × Fin m,
        ∃ σ : Fin 2 → Equiv.Perm (Fin k), ∀ i x, (e (P i x)).1 = σ i (e x).1 := by
  obtain ⟨P,hP,hPU,hcomm⟩ := odd_equivariant_factorization E K
    (odd_card_zmod_two hodd) hK F hF hU
  exact ⟨P,hP,hPU,free_commuting_fin_chart n K hm hmn hfree P hcomm⟩

/-- The important half-order case: if the free odd subgroup has size n/2, the
new legal factorization has a genuine two-block chart, the input of twoBlockPhase. -/
theorem odd_free_half_chart (n m : ℕ) (E : Fin n → Fin n → Prop)
    (K : Subgroup (Equiv.Perm (Fin n))) [Fintype K]
    (hm : 1 < m) (hn : n = 2*m) (hcard : Fintype.card K = m) (hodd : Odd m)
    (hfree : ∀ g : K, ∀ x : Fin n, g.val x = x → g = 1)
    (hK : ∀ g : K, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hF : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y) :
    ∃ P : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i, E x (P i x)) ∧
      (∀ x y, E x y → ∃! i, P i x = y) ∧
      ∃ e : Fin n ≃ Fin 2 × Fin m,
      ∃ σ : Fin 2 → Equiv.Perm (Fin 2), ∀ i x, (e (P i x)).1 = σ i (e x).1 := by
  have hm' : 1 < Fintype.card K := by simpa [hcard] using hm
  have hmn : Fintype.card K < n := by omega
  have hodd' : Odd (Fintype.card K) := by simpa [hcard] using hodd
  obtain ⟨P,hP,hPU,k,m',hk,hkn,hmm,heq,e,σ,hσ⟩ :=
    odd_free_proper_chart n E K hm' hmn hodd' hfree hK F hF hU
  have hmeq : m'=m := heq.trans hcard
  have he' : n = k*m' := by simpa using Fintype.card_congr e
  have he : n = k*m := by simpa [hmeq] using he'
  have hk2 : k = 2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (he.symm.trans hn)
  subst k
  cases hmeq
  exact ⟨P,hP,hPU,e,σ,hσ⟩


end FaberR221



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
  let j' : Fin 2 := if j = 0 then 1 else 0
  have hjj : ∀ i : Fin 2, i = j ∨ i = j' := by
    intro i
    fin_cases i <;> fin_cases j <;> simp [j']
  have htwo : ∀ q r : Equiv.Perm (Fin 2), q ≠ 1 → r = 1 ∨ r = q := by decide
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

namespace FaberR222

open MulAction

variable {V : Type*}

/-- A generic finite directed relation with at most two outgoing neighbors has
an odd Sylow subgroup of the entire odd prime power dividing the vertex count,
acting freely, provided the ambient permutation group acts transitively. -/
theorem odd_sylow_free_card [Finite V] (r : V → V → Prop)
    (hdegree : ∀ x y z w, r x y → r x z → r x w → y = z ∨ y = w ∨ z = w)
    (hconn : ∀ x y, Relation.ReflTransGen r x y)
    (A : Subgroup (Equiv.Perm V))
    (haut : ∀ g : A, ∀ x y, r x y ↔ r (g.val x) (g.val y))
    (htrans : ∀ x y : V, ∃ g : A, g.val x = y) (base : V)
    (p a b : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsize : Nat.card V = b * p^a) (hb : ¬ p ∣ b) :
    ∃ K : Subgroup (Equiv.Perm V), K ≤ A ∧ Nat.card K = p^a ∧
      (∀ g : K, ∀ x : V, g.val x = x → g = 1) ∧
      (∀ g : K, ∀ x y, r x y ↔ r (g.val x) (g.val y)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hpres : ∀ g : A, ∀ x y, r x y → r (g • x) (g • y) := by
    intro g x y hr
    exact (haut g x y).mp hr
  obtain ⟨s, hs⟩ := FaberR221.stabilizer_card_pow_two r hdegree hconn hpres base
  let e : MulAction.orbit A base ≃ V := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, by
      intro v
      obtain ⟨g,hg⟩ := htrans base v
      exact ⟨⟨v,⟨g,hg⟩⟩,rfl⟩⟩
  have hgroup : Nat.card A = Nat.card V * 2^s := by
    have hc := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup A base)
    rw [Nat.card_prod, Nat.card_congr e, hs] at hc
    exact hc.symm
  have hb0 : b ≠ 0 := by
    intro hz
    exact hb (by rw [hz]; exact dvd_zero _)
  have hpow0 : p^a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have ht0 : (2:ℕ)^s ≠ 0 := pow_ne_zero _ (by decide)
  have htn : ¬ p ∣ (2:ℕ)^s := fun h => hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h)
  have hpval : (Nat.card A).factorization p = a := by
    rw [hgroup,hsize,Nat.factorization_mul (mul_ne_zero hb0 hpow0) ht0,
      Nat.factorization_mul hb0 hpow0]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hb,
      Nat.factorization_eq_zero_of_not_dvd htn, Nat.factorization_pow_self hp, zero_add, add_zero]
  let P : Sylow p A := default
  have hPcard : Nat.card P = p^a := by rw [P.card_eq_multiplicity,hpval]
  let K : Subgroup (Equiv.Perm V) := (P : Subgroup A).map A.subtype
  have hKA : K ≤ A := by
    rintro g ⟨a, ha, rfl⟩
    exact a.property
  have hKcard : Nat.card K = p^a := by
    rw [← hPcard]
    exact (Nat.card_congr ((P : Subgroup A).equivMapOfInjective A.subtype A.subtype_injective).toEquiv).symm
  have hfree : ∀ g : K, ∀ x : V, g.val x = x → g = 1 := by
    intro g x hg
    have hodd : Odd (Nat.card K) := by
      rw [hKcard]
      exact (hp.odd_of_ne_two hp2).pow
    obtain ⟨k,hk⟩ := hodd
    have hpow : g ^ (2*k+1) = 1 := by
      rw [← hk]
      exact pow_card_eq_one'
    have hKpres : ∀ y z, r y z → r (g • y) (g • z) := by
      intro y z h
      exact (haut ⟨g.val,hKA g.property⟩ y z).mp h
    exact FaberR221.odd_fixed_eq_one r hdegree hconn g k hpow hKpres x hg
  refine ⟨K,hKA,hKcard,hfree,?_⟩
  intro g x y
  exact haut ⟨g.val,hKA g.property⟩ x y


/-- Every strongly connected finite vertex-transitive two-factor graph on an
odd prime-power times two vertices admits the earlier phase alternative. -/
theorem two_prime_power_phase (n p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 0 < a) (hn : n = 2*p^a) (E : Fin n → Fin n → Prop)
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
  have hpow : 1 < p^a := one_lt_pow₀ hp.one_lt ha.ne'
  have hdegree : ∀ x y z w, E x y → E x z → E x w → y = z ∨ y = w ∨ z = w := by
    intro x y z w hy hz hw
    obtain ⟨i, hi, _⟩ := hV.2 x y hy
    obtain ⟨j, hj, _⟩ := hV.2 x z hz
    obtain ⟨k, hk, _⟩ := hV.2 x w hw
    rw [← hi, ← hj, ← hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hpos : 0 < n := by omega
  let base : Fin n := ⟨0,hpos⟩
  have hs : Nat.card (Fin n) = 2*p^a := by simpa using hn
  have hb : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨K,_,hcard,hfree,hK⟩ := odd_sylow_free_card E hdegree hconn A haut htrans base p a 2 hp hp2 hs hb
  letI : Fintype K := Fintype.ofFinite K
  have hcard' : Fintype.card K = p^a := by simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨P,hP,hPU,e,σ,hσ⟩ := FaberR221.odd_free_half_chart n (p^a) E K hpow hn hcard'
    ((hp.odd_of_ne_two hp2).pow) hfree hK F hV.1 hV.2
  exact FaberR221.twoBlockPhase n (p^a) hpow E hconn P ⟨hP,hPU⟩ e σ hσ

end FaberR222
namespace FaberR222
open Function
noncomputable section

/-- A permutation subgroup commuting with a transitive group acts freely. -/
theorem commuting_free {n : ℕ} (P G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : ∀ x y, ∃ p : P, p.val x = y)
    (hc : ∀ p : P, ∀ g : G, Commute p.val g.val) :
    ∀ g : G, ∀ x, g.val x = x → g = 1 := by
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
theorem generated_transitive {n : ℕ} (E : Fin n → Fin n → Prop)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x y, E x y → ∃! i, F i x = y)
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
    (hfree : ∀ g : G, ∀ x, g.val x = x → g = 1) (x : Fin n) :
    Function.Bijective (fun g : G => g.val x) := by
  constructor
  · intro g h he
    change g.val x = h.val x at he
    have hh : (h⁻¹*g : G).val x = x := by
      change h.val.symm (g.val x) = x
      rw [he,Equiv.symm_apply_apply]
    simpa using (inv_mul_eq_one.mp (hfree _ _ hh)).symm
  · exact htrans x

/-- A proper nontrivial normal subgroup of a regular permutation subgroup gives
the exact public H1 chart; all quotient lifts and deck rows belong to G. -/
theorem regular_normal_deck {n : ℕ} (hn : 0 < n)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G = Subgroup.closure (Set.range F))
    (htrans : ∀ x y, ∃ g : G, g.val x = y)
    (hfree : ∀ g : G, ∀ x, g.val x = x → g = 1)
    (K : Subgroup G) [K.Normal] (hK : K≠⊥) (hKt : K≠⊤) :
    ∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,
    ∃ q:Fin k → Equiv.Perm (Fin k),(∀ u v,∃! i,q i u = v)∧
    ∃ L:Fin k → Equiv.Perm (Fin n),(∀ i,L i∈G)∧(∀ i x,(e (L i x)).1 = q i (e x).1)∧
    ∃ D:Fin m → Equiv.Perm (Fin n),(∀ j,D j∈G)∧(∀ j x,(e (D j x)).1 = (e x).1)∧
      (∀ x y,(e x).1 = (e y).1 → ∃! j,D j x = y)∧
      (∀ g:Equiv.Perm (Fin n),g = 1∨g = F 0∨g = F 1 → ∃ i j,g = L i*D j) := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype K := Fintype.ofFinite K
  let Q := G ⧸ K
  letI : Fintype Q := Fintype.ofFinite Q
  let φ : G →* Q := QuotientGroup.mk' K
  have hs : Function.Surjective φ := QuotientGroup.mk'_surjective K
  let s : Q → G := fun q => Classical.choose (hs q)
  have hsprop : ∀ q, φ (s q) = q := fun q => Classical.choose_spec (hs q)
  have ker : ∀ g:G, φ g = 1 ↔ g∈K := fun g => QuotientGroup.eq_one_iff g
  let x0 : Fin n := ⟨0,hn⟩
  let b : G ≃ Fin n := Equiv.ofBijective (fun g : G => g.val x0) (eval_bijective G htrans hfree x0)
  have bx : ∀ (g:G) (x:Fin n), b.symm (g.val x) = g * b.symm x := by
    intro g x
    apply b.injective
    rw [Equiv.apply_symm_apply]
    change g.val x = g.val ((b.symm x).val x0)
    exact congrArg g.val (b.apply_symm_apply x).symm
  let h : Q×K → G := fun t => s t.1 * t.2.val
  have hproj : ∀ t, φ (h t) = t.1 := by
    intro t
    change φ (s t.1 * t.2.val) = t.1
    rw [map_mul,hsprop,(ker _).mpr t.2.property,mul_one]
  have hb : Function.Bijective h := by
    constructor
    · intro t u hh
      have hu : t.1 = u.1 := by rw [←hproj t,←hproj u,hh]
      apply Prod.ext hu
      apply Subtype.ext
      change s t.1 * t.2.val = s u.1 * u.2.val at hh
      rw [hu] at hh
      exact mul_left_cancel hh
    · intro g
      let d : K := ⟨(s (φ g))⁻¹*g,(ker _).mp (by rw [map_mul,map_inv,hsprop,inv_mul_cancel])⟩
      exact ⟨(φ g,d),by change s (φ g)*((s (φ g))⁻¹*g) = g; group⟩
  let c : G ≃ Q×K := (Equiv.ofBijective h hb).symm
  have cp : ∀ g:G, (c g).1 = φ g := by
    intro g
    have ht : h (c g) = g := (Equiv.ofBijective h hb).apply_symm_apply g
    rw [←hproj (c g),ht]
  let k := Fintype.card Q
  let m := Fintype.card K
  let ek : Q ≃ Fin k := Fintype.equivFin Q
  let em : K ≃ Fin m := Fintype.equivFin K
  let e : Fin n ≃ Fin k×Fin m := b.symm.trans (c.trans (Equiv.prodCongr ek em))
  have ep : ∀ x, (e x).1 = ek (φ (b.symm x)) := by
    intro x
    change ek (c (b.symm x)).1 = _
    rw [cp]
  have hm : 1 < m := by
    have hne : ∃ g:G, g∈K ∧ g≠1 := by
      by_contra hne
      apply hK
      ext g
      simp only [Subgroup.mem_bot]
      constructor
      · intro hg
        by_contra hh
        exact hne ⟨g,hg,hh⟩
      · rintro rfl
        exact K.one_mem
    obtain ⟨g,hg,hg1⟩ := hne
    letI : Nontrivial K := ⟨⟨⟨g,hg⟩,1,fun hh=>hg1 (congrArg Subtype.val hh)⟩⟩
    exact Fintype.one_lt_card
  have hk : 1 < k := by
    have hne : ∃ g:G, g∉K := by
      by_contra hne
      apply hKt
      ext g
      simp only [Subgroup.mem_top, iff_true]
      by_contra hh
      exact hne ⟨g,hh⟩
    obtain ⟨g,hg⟩ := hne
    letI : Nontrivial Q := ⟨⟨φ g,1,fun hh=>hg ((ker g).mp hh)⟩⟩
    exact Fintype.one_lt_card
  have hnkm : n = k*m := by simpa using Fintype.card_congr e
  have hkn : k < n := by nlinarith
  let q : Fin k → Equiv.Perm (Fin k) := fun i => ek.symm.trans ((Equiv.mulLeft (ek.symm i)).trans ek)
  let L : Fin k → Equiv.Perm (Fin n) := fun i => (s (ek.symm i)).val
  let D : Fin m → Equiv.Perm (Fin n) := fun j => (em.symm j).val.val
  refine ⟨k,m,hk,hkn,hm,e,q,?_,L,?_,?_,D,?_,?_,?_,?_⟩
  · intro u v
    let i := ek (ek.symm v * (ek.symm u)⁻¹)
    refine ⟨i,?_,?_⟩
    · change ek (ek.symm i * ek.symm u) = v
      simp [i]
    · intro j hj
      apply ek.symm.injective
      have hh : ek.symm j * ek.symm u = ek.symm v := by
        apply ek.injective
        simpa [q] using hj
      change ek.symm j = ek.symm i
      rw [show ek.symm i = ek.symm v*(ek.symm u)⁻¹ by simp [i]]
      exact eq_mul_inv_of_mul_eq hh
  · intro i
    exact (s _).property
  · intro i x
    rw [ep,ep]
    change ek (φ (b.symm ((s (ek.symm i)).val x))) = ek (ek.symm i * ek.symm (ek (φ (b.symm x))))
    rw [bx,map_mul,hsprop,Equiv.symm_apply_apply]
  · intro j
    exact (em.symm j).val.property
  · intro j x
    rw [ep,ep]
    change ek (φ (b.symm ((em.symm j).val.val x))) = _
    rw [bx,map_mul,(ker _).mpr (em.symm j).property,one_mul]
  · intro x y he
    have hh : φ (b.symm x) = φ (b.symm y) := ek.injective (by simpa [ep] using he)
    let d : K := ⟨b.symm y*(b.symm x)⁻¹,(ker _).mp (by rw [map_mul,map_inv,hh,mul_inv_cancel])⟩
    let j := em d
    refine ⟨j,?_,?_⟩
    · apply b.symm.injective
      change b.symm ((em.symm j).val.val x) = b.symm y
      rw [bx]
      simp [j,d]
    · intro j' hj
      apply em.symm.injective
      apply Subtype.ext
      have hb' := congrArg b.symm hj
      change b.symm ((em.symm j').val.val x) = b.symm y at hb'
      rw [bx] at hb'
      change (em.symm j').val = (em.symm j).val
      simp [j,d]
      exact eq_mul_inv_of_mul_eq hb'
  · intro g hg
    have hmem : g∈G := by
      rcases hg with rfl|rfl|rfl
      · exact G.one_mem
      · rw [hG]
        exact Subgroup.subset_closure ⟨0,rfl⟩
      · rw [hG]
        exact Subgroup.subset_closure ⟨1,rfl⟩
    let gg : G := ⟨g,hmem⟩
    let i := ek (c gg).1
    let j := em (c gg).2
    refine ⟨i,j,?_⟩
    have ht : h (c gg) = gg := (Equiv.ofBijective h hb).apply_symm_apply gg
    have ht' := congrArg Subtype.val ht
    change g = (s (ek.symm i)).val * (em.symm j).val.val
    simpa [h,i,j] using ht'.symm

/-- Nontrivial proper normal order-p subgroup in any finite group of order p^a,
a≥2. Use the center and Cauchy's theorem, not an assumed normal complement. -/
theorem prime_power_normal {G : Type*} [Group G] [Finite G]
    (p a : ℕ) (hp : p.Prime) (ha : 1 < a) (hcard : Nat.card G = p^a) :
    ∃ K:Subgroup G, K.Normal ∧ K≠⊥ ∧ K≠⊤ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,hcenter⟩ := IsPGroup.card_center_eq_prime_pow hcard (by omega : 0 < a)
  have hd : p ∣ Nat.card (Subgroup.center G) := by
    rw [hcenter]
    exact dvd_pow_self p (by omega)
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p hd
  let x : G := g.val
  have hx : orderOf x = p := (orderOf_injective (Subgroup.center G).subtype Subtype.coe_injective g).trans hg
  let K : Subgroup G := Subgroup.zpowers x
  have hc : K ≤ Subgroup.center G := Subgroup.zpowers_le.mpr g.property
  have hnorm : K.Normal := ⟨fun z hz y => by
    simpa [Subgroup.mem_center_iff.mp (hc hz) y] using hz⟩
  have hb : K≠⊥ := by
    intro h
    have h1 : x = 1 := Subgroup.zpowers_eq_bot.mp h
    rw [h1,orderOf_one] at hx
    exact hp.ne_one hx.symm
  have ht : K≠⊤ := by
    intro h
    have hKcard : Nat.card K = p := (Nat.card_zpowers x).trans hx
    rw [h,Subgroup.card_top,hcard] at hKcard
    have hlt : p < p^a := by
      simpa using (Nat.pow_lt_pow_right hp.one_lt ha : p^1 < p^a)
    omega
  exact ⟨K,hnorm,hb,ht⟩

/-- In a graph with a free transitive odd subgroup, parity averaging gives
factors whose generated permutation group is itself regular. -/
theorem regular_factors_of_odd_regular {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n))
    (hE : ∀ x i, E x (F i x))
    (hU : ∀ x y, E x y → ∃! i, F i x = y)
    (hpath : ∀ x y, Relation.ReflTransGen E x y)
    (K : Subgroup (Equiv.Perm (Fin n))) [Fintype K]
    (hodd : Odd (Fintype.card K))
    (hK : ∀ g : K, ∀ x y, E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : K, g.val x = y) :
    ∃ P : Fin 2 → Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y → ∃! i,P i x = y) ∧
      let G := Subgroup.closure (Set.range P)
      (∀ x y, ∃ g : G,g.val x = y) ∧
      (∀ g : G, ∀ x, g.val x = x → g = 1) ∧ Nat.card G = n := by
  obtain ⟨P,hP,hPU,hcomm⟩ := FaberR221.odd_equivariant_factorization E K
    (FaberR221.odd_card_zmod_two hodd) hK F hE hU
  let G := Subgroup.closure (Set.range P)
  have hcomm' : ∀ g : K,∀ h : G,Commute g.val h.val := by
    intro g h
    have hsub : G ≤ Subgroup.centralizer ({g.val}:Set (Equiv.Perm (Fin n))) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hy' : y = g.val := Set.mem_singleton_iff.mp hy
      subst y
      apply Equiv.ext
      intro x
      exact (hcomm g i x).symm
    have hc := Subgroup.mem_centralizer_iff.mp (hsub h.property) g.val (by simp)
    exact hc
  have hGt : ∀ x y,∃ g:G,g.val x = y := generated_transitive E P hPU hpath
  have hGf := commuting_free K G htrans hcomm'
  have hcard : Nat.card G = n := by
    let e := Equiv.ofBijective _ (eval_bijective G hGt hGf ⟨0,hn⟩)
    simpa using Nat.card_congr e
  exact ⟨P,hP,hPU,hGt,hGf,hcard⟩

/-- Prime-power graph recognition: an odd prime-power order (nonprime) and
vertex transitivity force a legal factorization with the entire DeckChart. -/
theorem odd_prime_power_deck (n p a:ℕ) (hp : p.Prime) (hp2 : p≠2)
    (ha : 1 < a) (hn : n = p^a)
    (E : Fin n → Fin n → Prop)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (A : Subgroup (Equiv.Perm (Fin n)))
    (haut : ∀ g : A, ∀ x y,E x y ↔ E (g.val x) (g.val y))
    (htrans : ∀ x y, ∃ g : A,g.val x = y)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hV : (∀ x i,E x (F i x)) ∧ (∀ x y,E x y → ∃! i,F i x = y)) :
    ∃ P:Fin 2 → Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y → ∃! i,P i x = y) ∧
      ∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,
      let G:=Subgroup.closure (Set.range P)
      ∃ q:Fin k → Equiv.Perm (Fin k),(∀ u v,∃! i,q i u = v)∧
      ∃ L:Fin k → Equiv.Perm (Fin n),(∀ i,L i∈G)∧(∀ i x,(e (L i x)).1 = q i (e x).1)∧
      ∃ D:Fin m → Equiv.Perm (Fin n),(∀ j,D j∈G)∧(∀ j x,(e (D j x)).1 = (e x).1)∧
      (∀ x y,(e x).1 = (e y).1 → ∃! j,D j x = y)∧
      (∀ g:Equiv.Perm (Fin n),g = 1∨g = P 0∨g = P 1 → ∃ i j,g = L i*D j) := by
  classical
  have hdegree : ∀ x y z w, E x y → E x z → E x w → y = z ∨ y = w ∨ z = w := by
    intro x y z w hy hz hw
    obtain ⟨i, hi, _⟩ := hV.2 x y hy
    obtain ⟨j, hj, _⟩ := hV.2 x z hz
    obtain ⟨k, hk, _⟩ := hV.2 x w hw
    rw [← hi, ← hj, ← hk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  have hpos : 0 < n := by rw [hn]; exact Nat.pow_pos hp.pos
  let base : Fin n := ⟨0,hpos⟩
  have hs : Nat.card (Fin n) = 1*p^a := by simpa using hn
  have hb : ¬p∣1 := fun hd=>hp.ne_one (Nat.dvd_one.mp hd)
  obtain ⟨K,_,hcard,hfree,hK⟩ := odd_sylow_free_card E hdegree hconn A haut htrans base p a 1 hp hp2 hs hb
  letI : Fintype K := Fintype.ofFinite K
  have hcard' : Fintype.card K = p^a := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hKT : ∀ x y,∃ g : K,g.val x = y := by
    intro x
    have hki : Function.Injective (fun g:K=>g.val x) := by
      intro g h he
      change g.val x = h.val x at he
      have hh : (h⁻¹*g : K).val x = x := by
        change h.val.symm (g.val x) = x
        rw [he,Equiv.symm_apply_apply]
      exact (inv_mul_eq_one.mp (hfree _ _ hh)).symm
    have hb' := (Fintype.bijective_iff_injective_and_card (fun g:K=>g.val x)).mpr ⟨hki,by simpa [hcard',hn]⟩
    exact hb'.2
  have hod : Odd (Fintype.card K) := by rw [hcard']; exact (hp.odd_of_ne_two hp2).pow
  obtain ⟨P,hP,hPU,hGT,hGF,hGcard⟩ := regular_factors_of_odd_regular hpos E F hV.1 hV.2 hconn K hod hK hKT
  let G := Subgroup.closure (Set.range P)
  obtain ⟨N,hN,hNb,hNt⟩ := prime_power_normal p a hp ha (hGcard.trans hn : Nat.card G = p^a)
  letI : N.Normal := hN
  exact ⟨P,hP,hPU,regular_normal_deck hpos P G rfl hGT hGF N hNb hNt⟩

/-- Prime-power graph recognition: an odd prime-power order (nonprime) and
vertex transitivity force a legal factorization with the entire DeckChart. -/
theorem odd_prime_power_deck_of_vertex_transitive (n p a:ℕ) (hp : p.Prime) (hp2 : p≠2)
    (ha : 1 < a) (hn : n = p^a)
    (E : Fin n → Fin n → Prop)
    (hconn : ∀ x y, Relation.ReflTransGen E x y)
    (hvt : ∀ x y, ∃ σ:Equiv.Perm (Fin n),σ x = y ∧ ∀ u v,E (σ u) (σ v) ↔ E u v)
    (F : Fin 2 → Equiv.Perm (Fin n))
    (hV : (∀ x i,E x (F i x)) ∧ (∀ x y,E x y → ∃! i,F i x = y)) :
    ∃ P:Fin 2 → Equiv.Perm (Fin n),
      (∀ x i,E x (P i x)) ∧ (∀ x y,E x y → ∃! i,P i x = y) ∧
      ∃ k m:ℕ,1 < k ∧ k < n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,
      let G:=Subgroup.closure (Set.range P)
      ∃ q:Fin k → Equiv.Perm (Fin k),(∀ u v,∃! i,q i u = v)∧
      ∃ L:Fin k → Equiv.Perm (Fin n),(∀ i,L i∈G)∧(∀ i x,(e (L i x)).1 = q i (e x).1)∧
      ∃ D:Fin m → Equiv.Perm (Fin n),(∀ j,D j∈G)∧(∀ j x,(e (D j x)).1 = (e x).1)∧
      (∀ x y,(e x).1 = (e y).1 → ∃! j,D j x = y)∧
      (∀ g:Equiv.Perm (Fin n),g = 1∨g = P 0∨g = P 1 → ∃ i j,g = L i*D j) := by

  classical
  let A : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {g | ∀ x y,E (g x) (g y) ↔ E x y}
      one_mem' := by intro x y; rfl
      mul_mem' := by
        intro g h hg hh x y
        change (E (g (h x)) (g (h y)) ↔ E x y)
        exact (hg (h x) (h y)).trans (hh x y)
      inv_mem' := by
        intro g hg x y
        have h := hg (g.symm x) (g.symm y)
        simpa using h.symm }
  have haut : ∀ g : A,∀ x y,E x y ↔ E (g.val x) (g.val y) :=
    fun g x y => (g.property x y).symm
  have ht : ∀ x y,∃ g : A,g.val x = y := by
    intro x y
    obtain ⟨g,hg,hgg⟩ := hvt x y
    exact ⟨⟨g,hgg⟩,hg⟩
  exact odd_prime_power_deck n p a hp hp2 ha hn E hconn A haut ht F hV

end
end FaberR222



-- The exact second structural child.
theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hs A T E V G hconn hvt hF
  obtain ⟨p,a,hp,hp2,ha,hn⟩ := hs
  obtain ⟨F,hV⟩ := hF
  obtain ⟨P, hP, hPU, hD⟩ := FaberR222.odd_prime_power_deck_of_vertex_transitive n p a hp hp2 ha hn E hconn hvt F hV
  exact ⟨P, ⟨hP, hPU⟩, hD⟩
