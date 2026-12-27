import OMAStatements.S_mo_503833
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-period polynomials via a residue prime in characteristic three

The first hypothesis gives the Frobenius orbit of a Cayley polynomial. The
second measures the order of the integral period polynomial at its unique
residue prime. The third treats prime periods outside this arithmetic family.
The proof establishes that the original integral period polynomial is
primitive, gives its leading coefficient and degree, and identifies its
reduction with a cubic power after the Cayley change of variables.

Uses: #876194 (the characteristic-three conjugacy, @zhoubobby), #1678036
(the precision-nine lifting result). The finite field and local hypotheses
have mathematical proofs in the linked companion for the stated prime
quotients, including periods 101, 167, and 191.

Source: https://mathoverflow.net/questions/503833

Companion: https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md
-/

namespace OMA.R_mo_503833_R3

open Polynomial

private theorem diagonal_step {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (a b : K[X]) :
    (a^2-b^2) + C i*(a*b) = (a-C i*b)^2 ∧
    (a^2-b^2) - C i*(a*b) = (a+C i*b)^2 := by
  have hI : (C i)^2 = (-1 : K[X]) := by rw [← map_pow,hi,map_neg,map_one]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  constructor
  · calc
      _ = a^2 + (C i)^2*b^2+C i*(a*b)-3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring
  · calc
      _ = a^2 + (C i)^2*b^2-C i*(a*b)+3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring

private theorem cayley_cube {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (k W : ℕ) (he : 2^(2*k+1)+1=3*W) :
    let q := (fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    C (2*i)*(q.1-X*q.2) = ((X+C i)^W-(X-C i)^W)^3 := by
  let T := fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun t : ℕ => T^[t] (X,1)
  have step (n : ℕ) : Q (n+1) = T (Q n) := Function.iterate_succ_apply' T n _
  have plus (n : ℕ) : (Q (n+1)).1+C i*(Q (n+1)).2=((Q n).1-C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).1
  have minus (n : ℕ) : (Q (n+1)).1-C i*(Q (n+1)).2=((Q n).1+C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).2
  have odd (t : ℕ) :
      (Q (2*t+1)).1+C i*(Q (2*t+1)).2=(X-C i)^(2^(2*t+1)) ∧
      (Q (2*t+1)).1-C i*(Q (2*t+1)).2=(X+C i)^(2^(2*t+1)) := by
    induction t with
    | zero =>
      change (Q (0+1)).1+C i*(Q (0+1)).2=_ ∧ (Q (0+1)).1-C i*(Q (0+1)).2=_
      rw [plus,minus]
      simp [Q]
    | succ t ih =>
      rw [show 2*(t+1)+1=(2*t+1)+1+1 by omega,plus (2*t+1+1),minus (2*t+1),
        minus (2*t+1+1),plus (2*t+1),ih.1,ih.2]
      simp only [pow_succ (2:ℕ) (2*t+1+1),pow_succ (2:ℕ) (2*t+1),pow_mul, and_self]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  change C (2*i)*((Q (2*k+1)).1-X*(Q (2*k+1)).2)=_
  have c2 : C (2*i) = (2:K[X])*C i := by rw [map_mul,show (2:K)=1+1 by ring,map_add,map_one]; ring
  calc
    _ = (X+C i)*((Q (2*k+1)).1-C i*(Q (2*k+1)).2) -
        (X-C i)*((Q (2*k+1)).1+C i*(Q (2*k+1)).2) := by rw [c2]; ring
    _ = (X+C i)^(2^(2*k+1)+1)-(X-C i)^(2^(2*k+1)+1) := by rw [(odd k).1,(odd k).2]; ring
    _ = ((X+C i)^W)^3-((X-C i)^W)^3 := by rw [he,Nat.mul_comm 3 W]; simp only [pow_mul]
    _ = _ := by
      let a := (X+C i)^W
      let b := (X-C i)^W
      change a^3-b^3=(a-b)^3
      calc
        _ = a^3-b^3-3*a*b*(a-b) := by rw [h3]; ring
        _ = _ := by ring

private theorem original_base_change {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    let qr := (fun q : R[X] × R[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    let qs := (fun q : S[X] × S[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    qr.1.map f = qs.1 ∧ qr.2.map f = qs.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, ih.1,ih.2,and_self]

private theorem period_original (n : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    (q.1-X*q.2).map (Int.castRingHom ℚ) = OMA.S_mo_503833.g n := by
  obtain ⟨h,j⟩ := original_base_change (Int.castRingHom ℚ) n
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_X,h,j,OMA.S_mo_503833.g,
    OMA.S_mo_503833.iter]

private theorem period_primitive (k : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[k+2] (X,1)
    (q.1-X*q.2).IsPrimitive := by
  let T := fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun j : ℕ => T^[j] (X,1)
  have step (j : ℕ) : Q (j+1) = T (Q j) := Function.iterate_succ_apply' T j _
  have val (j : ℕ) : (Q (j+2)).1.eval 0=1 ∧ (Q (j+2)).2.eval 0=0 := by
    induction j with
    | zero => norm_num [Q, T, Function.iterate_succ_apply']
    | succ j ih => rw [step (j+2)]; simp [T,ih.1,ih.2]
  change ((Q (k+2)).1-X*(Q (k+2)).2).IsPrimitive
  intro a ha
  obtain ⟨b,h⟩ := ha
  change (Q (k+2)).1-X*(Q (k+2)).2 = C a*b at h
  have e := congrArg (fun f : ℤ[X] => f.eval 0) h
  simp [(val k).1] at e
  exact isUnit_of_dvd_one ⟨_,e⟩

private theorem period_leading_data (t : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[t+1] (X,1)
    q.1.Monic ∧ q.2.Monic ∧ q.1.natDegree=2^(t+1) ∧ q.2.natDegree=2^(t+1)-1 ∧
      (q.1-X*q.2).natDegree=2^(t+1)-2 ∧ (q.1-X*q.2).leadingCoeff=-(t+1:ℤ) := by
  let T := fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun j : ℕ => T^[j] (X,1)
  have step (j : ℕ) : Q (j+1) = T (Q j) := Function.iterate_succ_apply' T j _
  change (Q (t+1)).1.Monic ∧ (Q (t+1)).2.Monic ∧ (Q (t+1)).1.natDegree=_ ∧
    (Q (t+1)).2.natDegree=_ ∧ ((Q (t+1)).1-X*(Q (t+1)).2).natDegree=_ ∧
    ((Q (t+1)).1-X*(Q (t+1)).2).leadingCoeff=_
  induction t with
  | zero =>
    have e : (X^2-1-X*X : ℤ[X]) = -1 := by ring
    have h : ((X:ℤ[X])^2-1).Monic := monic_X_pow_sub_C 1 (by decide : 2≠0)
    have hd : ((X:ℤ[X])^2-1).natDegree=2 := natDegree_X_pow_sub_C (r:=1)
    simp [Q,T,Function.iterate_succ_apply',e,h,hd]
  | succ t ih =>
    rw [step (t+1)]
    let a := (Q (t+1)).1
    let b := (Q (t+1)).2
    change a.Monic ∧ b.Monic ∧ a.natDegree=_ ∧ b.natDegree=_ ∧ (a-X*b).natDegree=_ ∧
      (a-X*b).leadingCoeff=_ at ih
    obtain ⟨ma,mb,da,db,dg,lg⟩ := ih
    change (a^2-b^2).Monic ∧ (a*b).Monic ∧ (a^2-b^2).natDegree=_ ∧ (a*b).natDegree=_ ∧
      (a^2-b^2-X*(a*b)).natDegree=_ ∧ (a^2-b^2-X*(a*b)).leadingCoeff=_
    have gne : a-X*b≠0 := by intro h; rw [h,leadingCoeff_zero] at lg; omega
    have hp : 2≤2^(t+1) := by have := Nat.two_pow_pos t; rw [pow_succ]; omega
    have lt : (b^2).degree < (a^2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero _ mb.ne_zero),degree_eq_natDegree (pow_ne_zero _ ma.ne_zero)]
      simp only [Nat.cast_lt, natDegree_pow, da, db]
      omega
    have d : (a*(a-X*b)).natDegree=(b^2).natDegree := by
      rw [natDegree_mul ma.ne_zero gne,natDegree_pow,da,db,dg]; omega
    have de : (a*(a-X*b)).degree=(b^2).degree := by
      rw [degree_eq_natDegree (mul_ne_zero ma.ne_zero gne),degree_eq_natDegree (pow_ne_zero _ mb.ne_zero),d]
    have l : (a*(a-X*b)).leadingCoeff-(b^2).leadingCoeff= -((t+1:ℕ)+1:ℤ) := by
      rw [leadingCoeff_mul,leadingCoeff_pow,ma.leadingCoeff,mb.leadingCoeff,lg]; push_cast; ring
    have ne : (a*(a-X*b)).leadingCoeff≠(b^2).leadingCoeff := by rw [←sub_ne_zero,l]; omega
    have e : a^2-b^2-X*(a*b)=a*(a-X*b)-b^2 := by ring
    refine ⟨(ma.pow _).sub_of_left lt,ma.mul mb,?_,?_,?_,?_⟩
    · rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt lt),natDegree_pow,da,pow_succ]; omega
    · rw [natDegree_mul ma.ne_zero mb.ne_zero,da,db,pow_succ]; omega
    · rw [e]
      have hn : (a*(a-X*b)).leadingCoeff + (-(b^2)).leadingCoeff ≠ 0 := by
        simpa [sub_eq_add_neg] using sub_ne_zero.mpr ne
      have eq : (a*(a-X*b)-b^2).degree = (b^2).degree := by
        rw [sub_eq_add_neg,degree_add_eq_of_leadingCoeff_add_ne_zero hn,degree_neg,de,max_self]
      rw [natDegree_eq_of_degree_eq eq,natDegree_pow,db,pow_succ]; omega
    · rw [e,leadingCoeff_sub_of_degree_eq de ne,l]

/-- The square of the residue prime detects nontrivial integral factorizations. -/
private theorem irreducible_outside_square {K : Type*} [Field K]
    (reduce : ℤ →+* K)
    (F : ℤ[X]) (hF : F.IsPrimitive) (deg : 0<F.natDegree) (lead : reduce F.leadingCoeff≠0)
    (G : K[X]) (prime : Irreducible G) (s : ℕ) (primary : F.map reduce ∣ G^s)
    (once : F ∉ (Ideal.comap (Polynomial.mapRingHom reduce) (Ideal.span {G}))^2) : Irreducible (F.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hF).mp
  refine ⟨not_isUnit_of_natDegree_pos _ deg,?_⟩
  intro A B eq
  by_contra! forbidden
  have hne : reduce A.leadingCoeff * reduce B.leadingCoeff ≠ 0 := by
    rwa [eq,leadingCoeff_mul,map_mul] at lead
  have forFactor (U : ℤ[X]) (hd : U∣F) (hu : ¬IsUnit U) (hl : reduce U.leadingCoeff≠0) : G ∣ U.map reduce := by
    have hpos : 0<U.natDegree := by
      by_contra! hd0
      have ee := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd0)
      have hcu : IsUnit (U.coeff 0) := hF _ (ee ▸ hd)
      exact hu (ee ▸ hcu.map C)
    have hdu : U.map reduce ∣ G^s := (map_dvd reduce hd).trans primary
    obtain ⟨i,_,assoc⟩ := (dvd_prime_pow prime.prime s).mp hdu
    cases i with
    | zero =>
      have hunit : IsUnit (U.map reduce) := assoc.isUnit_iff.mpr (by simp)
      have nz := natDegree_eq_zero_of_isUnit hunit
      rw [natDegree_map_of_leadingCoeff_ne_zero reduce hl] at nz
      omega
    | succ i => exact (dvd_pow_self G (Nat.succ_ne_zero _)).trans assoc.symm.dvd
  have a := forFactor A (eq ▸ dvd_mul_right A B) forbidden.1 (left_ne_zero_of_mul hne)
  have b := forFactor B (eq ▸ dvd_mul_left B A) forbidden.2 (right_ne_zero_of_mul hne)
  apply once
  rw [eq,pow_two]
  apply Ideal.mul_mem_mul
  · exact (Ideal.mem_span_singleton.mpr a : A.map reduce ∈ Ideal.span {G})
  · exact (Ideal.mem_span_singleton.mpr b : B.map reduce ∈ Ideal.span {G})

private theorem base_dvd {K : Type*} [Field K] (f : ZMod 3 →+* K) (F : ℤ[X]) (G : (ZMod 3)[X])
    (h : F.map (Int.castRingHom K) = -(G.map f)^3) : F.map (Int.castRingHom (ZMod 3)) ∣ G^3 := by
  refine ⟨-1,?_⟩
  apply Polynomial.map_injective f f.injective
  rw [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_neg,Polynomial.map_one]
  have fs : f.comp (Int.castRingHom (ZMod 3)) = Int.castRingHom K := Subsingleton.elim _ _
  rw [fs,h]; ring

set_option maxHeartbeats 700000 in
private theorem cayley_primary {K : Type*} [Field K] [CharP K 3] (f : ZMod 3 →+* K)
    (k W : ℕ) (he : 2^(2*k+1)+1=3*W) (i : K) (hi : i^2=-1) (G : (ZMod 3)[X])
    (hg : C (2*i)*G.map f=(X+C i)^W-(X-C i)^W) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    (q.1-X*q.2).map (Int.castRingHom (ZMod 3)) ∣ G^3 := by
  let n := 2*k+1
  let qi := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  let qe := (fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  have hc := cayley_cube i hi k W he
  change C (2*i)*(qe.1-X*qe.2)=_ at hc
  rw [←hg] at hc
  have ii : i≠0 := by intro e; simp [e] at hi
  have tw : (2:K)≠0 := fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have cn : (C (2*i) : K[X])≠0 := C_ne_zero.mpr (mul_ne_zero tw ii)
  have sq : (C (2*i):K[X])^2=-1 := by
    have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
    have h4 : (2:K)^2=1 := by calc
      (2:K)^2 = (3:K)+1 := by ring
      _ = 1 := by rw [h3]; simp
    rw [←map_pow,mul_pow,h4,hi,one_mul,map_neg,map_one]
  have L : qe.1-X*qe.2= -(G.map f)^3 := by
    apply mul_left_cancel₀ cn
    rw [hc,mul_pow,show (C (2*i):K[X])^3=C (2*i)*(C (2*i):K[X])^2 by ring,sq]; ring
  obtain ⟨h,j⟩ := original_base_change (Int.castRingHom K) n
  change qi.1.map (Int.castRingHom K)=qe.1 at h
  change qi.2.map (Int.castRingHom K)=qe.2 at j
  refine base_dvd f (qi.1-X*qi.2) G ?_
  calc
    _ = qi.1.map (Int.castRingHom K) - X*qi.2.map (Int.castRingHom K) := by
      rw [Polynomial.map_sub,Polynomial.map_mul,map_X]
    _ = qe.1-X*qe.2 := congrArg₂ (fun a b : K[X] => a-X*b) h j
    _ = _ := L

/-- Frobenius descent of the Cayley polynomial at a prime Wagstaff quotient. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3<p →
    let W := (2^p+1)/3
    W.Prime → orderOf (-3 : ZMod W) = W-1 →
    ∃ (i : AlgebraicClosure (ZMod 3)) (G : (ZMod 3)[X]), i^2=-1 ∧ Irreducible G ∧
      C (2*i) * G.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) =
        (X+C i)^W-(X-C i)^W

/-- At the unique residue factor, the integral period polynomial has first order. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3<p →
    let W := (2^p+1)/3
    W.Prime → orderOf (-3 : ZMod W) = W-1 →
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[p] (X,1)
    let F := q.1-X*q.2
    ∀ G : (ZMod 3)[X], Irreducible G → F.map (Int.castRingHom (ZMod 3)) ∣ G^3 →
      F ∉ (Ideal.comap (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) (Ideal.span {G}))^2

/-- Remaining periods, outside the one-orbit Frobenius criterion above. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime →
    let W := (2^p+1)/3
    ¬(3<p ∧ W.Prime ∧ orderOf (-3 : ZMod W)=W-1) → Irreducible (OMA.S_mo_503833.g p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_503833.main := by
  intro frobenius firstOrder other p hp
  let W := (2^p+1)/3
  by_cases test : 3<p ∧ W.Prime ∧ orderOf (-3 : ZMod W)=W-1
  · obtain ⟨gt,wp,ord⟩ := test
    obtain ⟨i,G,hi,ir,rel⟩ := frobenius p hp gt wp ord
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    have pe : p=2*k+1 := by omega
    have rem₄ (j : ℕ) : 4^j%3=1 := by
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
    have div3 : (2^p+1)%3=0 := by
      rw [pe,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
      rw [Nat.add_mod,Nat.mul_mod,rem₄]
    have wmul : 2^(2*k+1)+1=3*W := by dsimp [W]; rw [←pe];omega
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[p] (X,1)
    let F := q.1-X*q.2
    let red := Int.castRingHom (ZMod 3)
    have primary : F.map red ∣ G^3 := by
      dsimp only [F,q,red];rw [pe]
      exact cayley_primary _ k W wmul i hi G rel
    have once := firstOrder p hp gt wp ord G ir primary
    change F ∉ (Ideal.comap (Polynomial.mapRingHom red) (Ideal.span {G}))^2 at once
    have prim : F.IsPrimitive := by
      have ep : p-2+2=p := by omega
      simpa only [ep] using period_primitive (p-2)
    have dataL := period_leading_data (p-1)
    have ep : p-1+1=p := by omega
    simp only [ep,←Nat.cast_add_one] at dataL
    change _ ∧ _ ∧ _ ∧ _ ∧ F.natDegree=2^p-2 ∧ F.leadingCoeff= -(p:ℤ) at dataL
    have dp : 0<F.natDegree := by
      rw [dataL.2.2.2.2.1]
      have pp : 4≤2^p := by exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤p)
      omega
    have lead : red F.leadingCoeff≠0 := by
      rw [dataL.2.2.2.2.2,map_neg,neg_ne_zero]
      change (p:ZMod 3)≠0
      intro e
      exact (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        ((CharP.cast_eq_zero_iff (ZMod 3) 3 p).mp e))
    rw [←period_original p]
    exact irreducible_outside_square red F prim dp lead G ir 3 primary once
  · exact other p hp test

end OMA.R_mo_503833_R3
