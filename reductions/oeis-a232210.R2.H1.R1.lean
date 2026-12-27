import OMAReductions.R_oeis_a232210_R2
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
/-!
# Finite proper-factor coverings for append-three extensions

Crittenden–Vanden Eynden's covering bound and the sharper Mycielski cost
bound of Lettl and Sun, Acta Arith. 131 (2008), 341–350, Theorem 2.1
(doi:10.4064/aa131-4-3), imply a finite sieve for each possible covering size.
The proof below establishes the cost inequality by restriction to successive
prime multiples and applies it to the actual decimal sequence.

A prime prefix other than three has no eventual factor covering by eight or
fewer primes. The finite computation admits 28 orders and 55 candidate prime divisors.
The largest candidate has 33 digits. Lucas certificates and modular powering
verify the complete list. The two proposed exceptional prefixes 26293 and 86287 require
at least 319 and 270 primes, respectively. For the tested prefix 322403 the
minimum is at least 161201. Earlier work on this problem including the need
to cover exponent zero and the 3358-prime finite table is in the parent
reduction by @retiredrats. These bounds concern finite covering systems.
They leave the existence of a positive prime extension open.

For each K the two remaining tests involve only bounded prefixes, sets,
periods and extension lengths. One covers exact partitions of the periodic
exponents, the other covers overlapping irredundant systems. The final
equivalence proves that these tests together are necessary and sufficient.
-/

namespace OMA.R_oeis_a232210_R2_H1_R1

open Finset OMA.S_oeis_a232210

theorem cancel_prime {l d x y : ℕ} (hl : l.Prime) :
    (l*x ≡ l*y [MOD d]) ↔ x ≡ y [MOD if l∣d then d/l else d] := by
  split_ifs with hd
  · obtain ⟨v,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hl.pos]
    exact Nat.ModEq.mul_left_cancel_iff' hl.ne_zero
  · constructor
    · exact Nat.ModEq.cancel_left_of_coprime ((hl.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one)
    · exact Nat.ModEq.mul_left _

/-- A residue class which is the only class containing zero forces the
Mycielski lower bound. This proof successively restricts to prime multiples. -/
theorem essential_bound {ι : Type*} [DecidableEq ι] (a : ι) (factors : List ℕ)
    (F : Finset ι) (d : ι → ℕ) (hit : ι → ℕ → Prop) (ha : a∈F)
    (classes : ∀ i∈F, ∀ x y, hit i x → (hit i y ↔ x ≡ y [MOD d i]))
    (covered : ∀ x, ∃ i∈F, hit i x) (origin : ∀ i∈F, hit i 0 ↔ i=a)
    (prime : ∀ l∈factors, Nat.Prime l) (fac : factors.prod ∣ d a) :
    1 + (factors.map (fun l => l-1)).sum ≤ F.card := by
  classical
  induction factors generalizing F d hit with
  | nil => simpa using (card_pos.mpr ⟨a,ha⟩)
  | cons l ls ih =>
    have hl := prime l (List.mem_cons_self ..)
    have ldiv : l ∣ d a := dvd_trans (Dvd.intro ls.prod rfl) fac
    let G := F.filter (fun i => ∃ k, hit i (l*k))
    have sub : G ⊆ F := filter_subset _ _
    have haG : a∈G := mem_filter.mpr ⟨ha,0,by simpa using (origin a ha).2 rfl⟩
    let e (i : ι) := if l∣d i then d i/l else d i
    have ef : ls.prod ∣ e a := by
      obtain ⟨b,hb⟩ := fac
      simp only [List.prod_cons] at hb
      simp only [e,if_pos ldiv,hb,mul_assoc,Nat.mul_div_cancel_left _ hl.pos]
      exact dvd_mul_right _ _
    have next := ih G e (fun i x => hit i (l*x)) haG
      (fun i hi x y h => (classes i (sub hi) _ _ h).trans (cancel_prime hl))
      (fun x => by obtain ⟨i,hi,h⟩ := covered (l*x); exact ⟨i,mem_filter.mpr ⟨hi,x,h⟩,h⟩)
      (fun i hi => by simpa using origin i (sub hi)) (fun t ht => prime t (List.mem_cons_of_mem _ ht)) ef
    let U := F.filter (fun i => ¬l ∣ d i)
    let T := ∏ i ∈ U, d i
    have cop : l.Coprime T := Nat.Coprime.prod_right fun i hi =>
      hl.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
    choose pick member hits using fun j => covered (T*j)
    have heavy (j : ℕ) : l∣d (pick j) := by
      by_contra h
      have ht : d (pick j) ∣ T := dvd_prod_of_mem _ (mem_filter.mpr ⟨member j,h⟩ : pick j∈U)
      have hz := (classes _ (member j) _ 0 (hits j)).2 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht j))
      exact h ((origin _ (member j)).1 hz ▸ ldiv)
    have lost : (Ico 1 l).card ≤ (F\G).card := by
      apply card_le_card_of_injOn pick
      · intro j hj
        obtain ⟨lo,up⟩ := mem_Ico.mp hj
        apply mem_sdiff.mpr
        refine ⟨member j,fun hg => ?_⟩
        obtain ⟨k,hk⟩ := (mem_filter.mp hg).2
        have h := ((classes _ (member j) _ _ (hits j)).1 hk).of_dvd (heavy j)
        have hz : T*j ≡ 0 [MOD l] := h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
        have dj := cop.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp hz)
        exact (Nat.not_dvd_of_pos_of_lt lo up) dj
      · intro i hi j hj eq
        have h := ((classes _ (member i) _ _ (hits i)).1 (eq ▸ hits j)).of_dvd (heavy i)
        exact (Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one h).eq_of_lt_of_lt
          (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
    rw [Nat.card_Ico,card_sdiff_of_subset sub] at lost
    have le := card_le_card sub
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cleared (p k : ℕ) : 3 * append3 p k + 1 = (3*p+1)*10^k := by
  have hm : 10^k ≡ 1 [MOD 3] := by simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  have hp : 0<(10:ℕ)^k := by positivity
  unfold append3 threes
  have h : 3*((10^k-1)/3)+1=10^k := by change 10^k%3=1 at hm; omega
  nlinarith

theorem hit_iff (p k q : ℕ) : q ∣ append3 p k ↔
    (3*(p : ZMod (3*q))+1)*10^k=1 := by
  have h : q ∣ append3 p k ↔ (3*p+1)*10^k ≡ 1 [MOD 3*q] := by
    rw [← cleared]
    constructor
    · intro h
      simpa using ((Nat.modEq_zero_iff_dvd.mpr h).mul_left' 3).add_right 1
    · intro h
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.mul_left_cancel' (c:=3) (by decide)
      exact Nat.ModEq.add_right_cancel' 1 (by simpa using h)
  rw [h,← ZMod.natCast_eq_natCast_iff]
  simp

theorem orbit_finite {q : ℕ} (pos : 0<q) (cop : Nat.Coprime 10 q) :
    IsOfFinOrder (10 : ZMod (3*q)) := by
  have : NeZero (3*q) := ⟨Nat.ne_of_gt (by omega)⟩
  let cg := ZMod.unitOfCoprime 10 (Nat.coprime_mul_iff_right.mpr ⟨(by decide : Nat.Coprime 10 3),cop⟩)
  exact (show IsUnit (10 : ZMod (3*q)) from ⟨cg,by simp [cg]⟩).isOfFinOrder

theorem hit_class {p q x : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q)
    (hit : q ∣ append3 p x) (y : ℕ) :
    q ∣ append3 p y ↔ x ≡ y [MOD orderOf (10:ZMod (3*q))] := by
  rw [hit_iff] at hit ⊢
  rw [← (orbit_finite hq cop).pow_eq_pow_iff_modEq]
  constructor
  · intro hy
    calc
      _ = (10 : ZMod (3*q))^x * ((3*p+1)*10^y) := by rw [hy,mul_one]
      _ = (10 : ZMod (3*q))^y * ((3*p+1)*10^x) := by ring
      _ = _ := by rw [hit,mul_one]
  · intro e
    rwa [← e]

/-- Eventual factor covering can be pulled back to every exponent by a
common multiple of the periods. -/
theorem total_cover {p cutoff : ℕ} {D : Finset ℕ}
    (valid : ∀ q∈D, 0<q ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 p k) :
    ∀ k, ∃ q∈D, q∣append3 p k := by
  let L := ∏ q ∈ D, orderOf (10:ZMod (3*q))
  have pos : 0<L := prod_pos fun q h => (orbit_finite (valid q h).1 (valid q h).2).orderOf_pos
  intro k
  obtain ⟨q,hq,h⟩ := cover (k+L*(cutoff+1)) (by nlinarith)
  refine ⟨q,hq,(hit_class (valid q hq).1 (valid q hq).2 h k).2 ?_⟩
  have dvd : orderOf (10:ZMod (3*q)) ∣ L := dvd_prod_of_mem _ hq
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd (cutoff+1))).add_left k

/-- The prime factors of the order give independent costs for any finite covering
of the tail of the decimal extensions, including overlapping coverings. -/
theorem append_cover_bound {p cutoff : ℕ} (hp : p.Prime) (D : Finset ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 p k)
    (ls : List ℕ) (pr : ∀ l∈ls, l.Prime)
    (fac : ls.prod ∣ orderOf (10:ZMod (3*p))) :
    1 + (ls.map (fun l => l-1)).sum ≤ D.card := by
  have all := total_cover (fun q h => ⟨(valid q h).1.pos,(valid q h).2⟩) cover
  have zero (q) (hq : q∈D) : q∣append3 p 0 ↔ q=p := by
    simpa [append3,threes] using Nat.prime_dvd_prime_iff_eq (valid q hq).1 hp
  obtain ⟨q,hq,h⟩ := all 0
  exact essential_bound p ls D (fun q => orderOf (10:ZMod (3*q))) (fun q k => q∣append3 p k)
    ((zero q hq).1 h ▸ hq) (fun q hq _ y h => hit_class (valid q hq).1.pos (valid q hq).2 h y)
    all zero pr fac

theorem prod_cost (l : List ℕ) : l.prod ≤ 2 ^ (l.map (fun q => q-1)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,List.map_cons,List.sum_cons,pow_add]
    apply Nat.mul_le_mul _ ih
    have h := (q-1).lt_two_pow_self
    omega

theorem bounded_subcover (p : ℕ) (D : Finset ℕ)
    (cov : ∀ k, ∃ q∈D, q∣append3 p k) :
    ∃ F ⊆ D, (∀ k, ∃ q∈F, q∣append3 p k) ∧
      ∀ q∈F, ∃ x, ∀ r∈F, r∣append3 p x ↔ r=q := by
  classical
  let S := D.powerset.filter (fun G => ∀ k, ∃ q∈G, q∣append3 p k)
  have DD : D∈S := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),cov⟩
  obtain ⟨F,hF,minimal⟩ := exists_min_image S card ⟨D,DD⟩
  have sub := mem_powerset.mp (mem_filter.mp hF).1
  have all := (mem_filter.mp hF).2
  refine ⟨F,sub,all,?_⟩
  intro q hq
  have bad : ¬(∀ k, ∃ r∈F.erase q, r∣append3 p k) := by
    intro smaller
    have lower := minimal (F.erase q) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset q F).trans sub),smaller⟩)
    have st := card_erase_lt_of_mem hq
    omega
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  obtain ⟨v,hv,hvx⟩ := all x
  have eq {r : ℕ} (hr : r∈F) (hit : r∣append3 p x) : r=q := by
    by_contra ne; exact hx r (mem_erase.mpr ⟨ne,hr⟩) hit
  exact ⟨x,fun r hr => ⟨eq hr,fun h => by rw [h,← eq hv hvx];exact hvx⟩⟩

theorem order_private {p q : ℕ} (F : Finset ℕ)
    (valid : ∀ r∈F, r.Prime ∧ Nat.Coprime 10 r)
    (cov : ∀ k, ∃ r∈F, r∣append3 p k) (hq : q∈F) (x : ℕ)
    (solo : ∀ r∈F, r∣append3 p x ↔ r=q) :
    let m := orderOf (10:ZMod (3*q))
    1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ F.card ∧ m ≤ 2^(F.card-1) := by
  let m := orderOf (10:ZMod (3*q))
  have mf : m.primeFactorsList.prod=m := Nat.prod_primeFactorsList
    (orbit_finite (valid q hq).1.pos (valid q hq).2).orderOf_pos.ne'
  have bound := essential_bound q m.primeFactorsList F (fun r => orderOf (10:ZMod (3*r)))
    (fun r k => r∣append3 p (x+k)) hq
    (fun r hr i j hi => (hit_class (valid r hr).1.pos (valid r hr).2 hi (x+j)).trans
      ⟨Nat.ModEq.add_left_cancel' x,Nat.ModEq.add_left x⟩)
    (fun k => cov (x+k)) (fun r hr => by simpa using solo r hr)
    (fun l hl => Nat.prime_of_mem_primeFactorsList hl) (by rw [mf])
  refine ⟨bound,?_⟩
  calc
    m = m.primeFactorsList.prod := mf.symm
    _ ≤ _ := prod_cost _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega)

theorem candidate_size {q : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q) :
    q < 10 ^ orderOf (10:ZMod (3*q)) := by
  let m := orderOf (10:ZMod (3*q))
  have P : 0 < m := (orbit_finite hq cop).orderOf_pos
  have v : (10:ℕ)^m ≡ 1 [MOD 3*q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp; push_cast
    exact pow_orderOf_eq_one _
  have l : 10 ≤ (10:ℕ)^m := by simpa using Nat.pow_le_pow_right (by decide : 0<10) P
  have dv := (Nat.modEq_iff_dvd' (by omega : 1≤(10:ℕ)^m)).mp (v.symm.of_dvd (dvd_mul_left q 3))
  have le := Nat.le_of_dvd (by omega : 0 < (10:ℕ)^m-1) dv
  change q < 10^m; omega

theorem binary_value (p a : ℕ) (ds : List ℕ) :
    (a:ZMod p)^(Nat.ofDigits 2 ds) =
      ((ds.foldr (fun b y : ℕ => (a^b*y*y)%p) 1 : ℕ) : ZMod p) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons b ds ih =>
    rw [Nat.ofDigits_cons,List.foldr_cons,ZMod.natCast_mod]
    push_cast
    rw [pow_add,pow_mul',ih]
    ring

theorem binary_one (p a e : ℕ) : (a:ZMod p)^e=1 ↔
    ((Nat.digits 2 e).foldr (fun b y : ℕ => (a^b*y*y)%p) 1)%p = 1%p := by
  have hk := binary_value p a (Nat.digits 2 e)
  rw [Nat.ofDigits_digits] at hk
  rw [hk]
  simpa only [Nat.cast_one,Nat.ModEq] using (ZMod.natCast_eq_natCast_iff ((Nat.digits 2 e).foldr (fun b y : ℕ => (a^b*y*y)%p) 1) 1 p)

theorem pratt {p a : ℕ} (ls : List ℕ)
    (prod : ls.prod=p-1) (pr : ∀ q∈ls, Nat.Prime q)
    (fermat : ((Nat.digits 2 (p-1)).foldr (fun b y : ℕ => (a^b*y*y)%p) 1)%p=1%p)
    (proper : ∀ q∈ls, ((Nat.digits 2 ((p-1)/q)).foldr (fun b y : ℕ => (a^b*y*y)%p) 1)%p≠1%p) :
    p.Prime := by
  apply lucas_primality p (a:ZMod p) ((binary_one p a _).2 fermat)
  intro r hr rd
  rw [← prod] at rd
  have aux (l : List ℕ) (d : r∣l.prod) : ∃ v∈l, r∣v := by
    induction l with
    | nil => simp at d;exact (hr.ne_one d).elim
    | cons b bs ih =>
      rcases hr.dvd_mul.mp d with h|h
      · exact ⟨b,List.mem_cons_self ..,h⟩
      · obtain ⟨v,hm,dv⟩ := ih h;exact ⟨v,List.mem_cons_of_mem _ hm,dv⟩
  obtain ⟨v,hv,div⟩ := aux ls rd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (pr v hv)).mp div
  exact fun h => proper r hv ((binary_one p a _).1 h)

private theorem prime_3 : Nat.Prime 3 := by norm_num1

private theorem prime_7 : Nat.Prime 7 := by norm_num1

private theorem prime_11 : Nat.Prime 11 := by norm_num1

private theorem prime_13 : Nat.Prime 13 := by norm_num1

private theorem prime_17 : Nat.Prime 17 := by norm_num1

private theorem prime_19 : Nat.Prime 19 := by norm_num1

private theorem prime_31 : Nat.Prime 31 := by norm_num1

private theorem prime_37 : Nat.Prime 37 := by norm_num1

private theorem prime_41 : Nat.Prime 41 := by norm_num1

private theorem prime_73 : Nat.Prime 73 := by norm_num1

private theorem prime_97 : Nat.Prime 97 := by norm_num1

private theorem prime_101 : Nat.Prime 101 := by norm_num1

private theorem prime_137 : Nat.Prime 137 := by norm_num1

private theorem prime_211 : Nat.Prime 211 := by norm_num1

private theorem prime_239 : Nat.Prime 239 := by norm_num1

private theorem prime_241 : Nat.Prime 241 := by norm_num1

private theorem prime_271 : Nat.Prime 271 := by norm_num1

private theorem prime_353 : Nat.Prime 353 := by norm_num1

private theorem prime_449 : Nat.Prime 449 := by norm_num1

private theorem prime_641 : Nat.Prime 641 := by norm_num1

private theorem prime_757 : Nat.Prime 757 := by norm_num1

private theorem prime_1409 : Nat.Prime 1409 := by norm_num1

private theorem prime_2161 : Nat.Prime 2161 := by norm_num1

private theorem prime_3169 : Nat.Prime 3169 := by norm_num1

private theorem prime_3541 : Nat.Prime 3541 := by norm_num1

private theorem prime_4649 : Nat.Prime 4649 := by norm_num1

private theorem prime_9091 : Nat.Prime 9091 := by norm_num1

private theorem prime_9901 : Nat.Prime 9901 := by norm_num1

private theorem prime_19841 : Nat.Prime 19841 := by norm_num1

private theorem prime_27961 : Nat.Prime 27961 := by norm_num1

private theorem prime_52579 : Nat.Prime 52579 := by norm_num1

private theorem prime_69857 : Nat.Prime 69857 := by norm_num1

private theorem prime_98641 : Nat.Prime 98641 := by norm_num1

private theorem prime_206209 : Nat.Prime 206209 := by norm_num1

private theorem prime_333667 : Nat.Prime 333667 := by norm_num1

private theorem prime_909091 : Nat.Prime 909091 := by norm_num1

private theorem prime_976193 : Nat.Prime 976193 := by norm_num1

private theorem prime_2 : Nat.Prime 2 := by norm_num1

private theorem prime_5 : Nat.Prime 5 := by norm_num1

private theorem prime_10477 : Nat.Prime 10477 := by norm_num1

private theorem prime_1676321 : Nat.Prime 1676321 := by
  apply pratt (a:=3) [2, 2, 2, 2, 2, 5, 10477] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_5 | exact prime_10477

private theorem prime_12109 : Nat.Prime 12109 := by norm_num1

private theorem prime_2906161 : Nat.Prime 2906161 := by
  apply pratt (a:=7) [2, 2, 2, 2, 3, 5, 12109] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_12109

private theorem prime_61 : Nat.Prime 61 := by norm_num1

private theorem prime_5882353 : Nat.Prime 5882353 := by
  apply pratt (a:=15) [2, 2, 2, 2, 3, 7, 7, 41, 61] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_41 | exact prime_61

private theorem prime_47 : Nat.Prime 47 := by norm_num1

private theorem prime_6187457 : Nat.Prime 6187457 := by
  apply pratt (a:=3) [2, 2, 2, 2, 2, 2, 11, 11, 17, 47] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_11 | exact prime_17 | exact prime_47

private theorem prime_131 : Nat.Prime 131 := by norm_num1

private theorem prime_277 : Nat.Prime 277 := by norm_num1

private theorem prime_70541929 : Nat.Prime 70541929 := by
  apply pratt (a:=7) [2, 2, 2, 3, 3, 3, 3, 3, 131, 277] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_131 | exact prime_277

private theorem prime_99990001 : Nat.Prime 99990001 := by
  apply pratt (a:=13) [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 101] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11 | exact prime_101

private theorem prime_197 : Nat.Prime 197 := by norm_num1

private theorem prime_227 : Nat.Prime 227 := by norm_num1

private theorem prime_1265011073 : Nat.Prime 1265011073 := by
  apply pratt (a:=3) [2, 2, 2, 2, 2, 2, 2, 13, 17, 197, 227] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_13 | exact prime_17 | exact prime_197 | exact prime_227

private theorem prime_59 : Nat.Prime 59 := by norm_num1

private theorem prime_163 : Nat.Prime 163 := by norm_num1

private theorem prime_7753 : Nat.Prime 7753 := by norm_num1

private theorem prime_5964848081 : Nat.Prime 5964848081 := by
  apply pratt (a:=6) [2, 2, 2, 2, 5, 59, 163, 7753] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_5 | exact prime_59 | exact prime_163 | exact prime_7753

private theorem prime_563 : Nat.Prime 563 := by norm_num1

private theorem prime_14175966169 : Nat.Prime 14175966169 := by
  apply pratt (a:=11) [2, 2, 2, 3, 3, 3, 3, 7, 7, 13, 61, 563] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_13 | exact prime_61 | exact prime_563

private theorem prime_23 : Nat.Prime 23 := by norm_num1

private theorem prime_991 : Nat.Prime 991 := by norm_num1

private theorem prime_1901 : Nat.Prime 1901 := by norm_num1

private theorem prime_66554101249 : Nat.Prime 66554101249 := by
  apply pratt (a:=7) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 991, 1901] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_23 | exact prime_991 | exact prime_1901

private theorem prime_999999000001 : Nat.Prime 999999000001 := by
  apply pratt (a:=31) [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 5, 5, 5, 5, 7, 11, 13, 37] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_11 | exact prime_13 | exact prime_37

private theorem prime_38693 : Nat.Prime 38693 := by norm_num1

private theorem prime_14703341 : Nat.Prime 14703341 := by
  apply pratt (a:=2) [2, 2, 5, 19, 38693] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_5 | exact prime_19 | exact prime_38693

private theorem prime_29406683 : Nat.Prime 29406683 := by
  apply pratt (a:=2) [2, 14703341] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl <;> first | exact prime_2 | exact prime_14703341

private theorem prime_75118313082913 : Nat.Prime 75118313082913 := by
  apply pratt (a:=20) [2, 2, 2, 2, 2, 3, 11, 41, 59, 29406683] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_11 | exact prime_41 | exact prime_59 | exact prime_29406683

private theorem prime_31249 : Nat.Prime 31249 := by norm_num1

private theorem prime_186391 : Nat.Prime 186391 := by norm_num1

private theorem prime_52189481 : Nat.Prime 52189481 := by
  apply pratt (a:=6) [2, 2, 2, 5, 7, 186391] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_186391

private theorem prime_440334654777631 : Nat.Prime 440334654777631 := by
  apply pratt (a:=11) [2, 3, 3, 3, 5, 31249, 52189481] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_31249 | exact prime_52189481

private theorem prime_653 : Nat.Prime 653 := by norm_num1

private theorem prime_19267 : Nat.Prime 19267 := by norm_num1

private theorem prime_34543 : Nat.Prime 34543 := by norm_num1

private theorem prime_834427406578561 : Nat.Prime 834427406578561 := by
  apply pratt (a:=19) [2, 2, 2, 2, 2, 2, 2, 3, 5, 653, 19267, 34543] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_653 | exact prime_19267 | exact prime_34543

private theorem prime_397 : Nat.Prime 397 := by norm_num1

private theorem prime_887 : Nat.Prime 887 := by norm_num1

private theorem prime_3319 : Nat.Prime 3319 := by norm_num1

private theorem prime_21037488139 : Nat.Prime 21037488139 := by
  apply pratt (a:=2) [2, 3, 3, 397, 887, 3319] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_397 | exact prime_887 | exact prime_3319

private theorem prime_1851298956233 : Nat.Prime 1851298956233 := by
  apply pratt (a:=3) [2, 2, 2, 11, 21037488139] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_11 | exact prime_21037488139

private theorem prime_22215587474797 : Nat.Prime 22215587474797 := by
  apply pratt (a:=2) [2, 2, 3, 1851298956233] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_1851298956233

private theorem prime_3199044596370769 : Nat.Prime 3199044596370769 := by
  apply pratt (a:=14) [2, 2, 2, 2, 3, 3, 22215587474797] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_22215587474797

private theorem prime_9999999900000001 : Nat.Prime 9999999900000001 := by
  apply pratt (a:=7) [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 11, 73, 101, 137] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11 | exact prime_73 | exact prime_101 | exact prime_137

private theorem prime_401 : Nat.Prime 401 := by norm_num1

private theorem prime_611603 : Nat.Prime 611603 := by norm_num1

private theorem prime_1223207 : Nat.Prime 1223207 := by
  apply pratt (a:=5) [2, 611603] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl <;> first | exact prime_2 | exact prime_611603

private theorem prime_53 : Nat.Prime 53 := by norm_num1

private theorem prime_127412531 : Nat.Prime 127412531 := by
  apply pratt (a:=2) [2, 5, 7, 53, 61, 563] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_53 | exact prime_61 | exact prime_563

private theorem prime_15343168188889137818369 : Nat.Prime 15343168188889137818369 := by
  apply pratt (a:=3) [2, 2, 2, 2, 2, 2, 2, 2, 7, 137, 401, 1223207, 127412531] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_7 | exact prime_137 | exact prime_401 | exact prime_1223207 | exact prime_127412531

private theorem prime_491 : Nat.Prime 491 := by norm_num1

private theorem prime_54647 : Nat.Prime 54647 := by norm_num1

private theorem prime_167 : Nat.Prime 167 := by norm_num1

private theorem prime_27241 : Nat.Prime 27241 := by norm_num1

private theorem prime_4367277121 : Nat.Prime 4367277121 := by
  apply pratt (a:=23) [2, 2, 2, 2, 2, 2, 3, 5, 167, 27241] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_167 | exact prime_27241

private theorem prime_159119 : Nat.Prime 159119 := by norm_num1

private theorem prime_43370747593 : Nat.Prime 43370747593 := by
  apply pratt (a:=7) [2, 2, 2, 3, 41, 277, 159119] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_41 | exact prime_277 | exact prime_159119

private theorem prime_13637669305217379822217 : Nat.Prime 13637669305217379822217 := by
  apply pratt (a:=7) [2, 2, 2, 3, 3, 4367277121, 43370747593] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_3 | exact prime_4367277121 | exact prime_43370747593

private theorem prime_515217525265213267447869906815873 : Nat.Prime 515217525265213267447869906815873 := by
  apply pratt (a:=3) [2, 2, 2, 2, 2, 2, 2, 11, 491, 54647, 13637669305217379822217] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro q h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_2 | exact prime_11 | exact prime_491 | exact prime_54647 | exact prime_13637669305217379822217


theorem small_modulus_8 {q : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q)
    (small : orderOf (10:ZMod (3*q)) ≤ 128)
    (cost : ((orderOf (10:ZMod (3*q))).primeFactorsList.map (fun l => l-1)).sum ≤ 7) :
    q∣1000001010101000203010104030303040506030509070409090909091014091015151014161614151520161418221516192117171721191615221814162015141416151309141508061309050606060499010599939900949393939490869391848590868483858584798385817784838078828282788083847781858379848485838385898484899085899090909090959290949693949596969695989896979998989898999999 := by
  let m := orderOf (10:ZMod (3*q))
  have e : (10:ℕ)^m ≡ 1 [MOD 3*q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp; push_cast;exact pow_orderOf_eq_one _
  have le : 1≤(10:ℕ)^m := Nat.succ_le_of_lt (by positivity)
  have h := (Nat.modEq_iff_dvd' le).mp (e.symm.of_dvd (dvd_mul_left q 3))
  have table : ∀ i : Fin 129, (0 < (i : ℕ)) →
      (i.val.primeFactorsList.map (fun l => l-1)).sum ≤ 7 → ((10 : ℕ)^(i:ℕ)-1) ∣ 1000001010101000203010104030303040506030509070409090909091014091015151014161614151520161418221516192117171721191615221814162015141416151309141508061309050606060499010599939900949393939490869391848590868483858584798385817784838078828282788083847781858379848485838385898484899085899090909090959290949693949596969695989896979998989898999999 := by decide +kernel
  exact h.trans (table ⟨m,by omega⟩ (orbit_finite hq cop).orderOf_pos cost)

theorem impossible_8 {p : ℕ} (hp : p.Prime) (h3 : p≠3)
    (D : Finset ℕ) (size : D.card ≤ 8)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cov : ∀ k, ∃ q∈D, q∣append3 p k) : False := by
  classical
  obtain ⟨F,sub,total,solo⟩ := bounded_subcover p D cov
  have fs := (card_le_card sub).trans size
  have divides (q) (hq:q∈F) : q∣1000001010101000203010104030303040506030509070409090909091014091015151014161614151520161418221516192117171721191615221814162015141416151309141508061309050606060499010599939900949393939490869391848590868483858584798385817784838078828282788083847781858379848485838385898484899085899090909090959290949693949596969695989896979998989898999999 := by
    obtain ⟨x,hx⟩ := solo q hq
    obtain ⟨cost,bd⟩ := order_private F (fun q h => valid q (sub h)) total hq x hx
    apply small_modulus_8 (valid q (sub hq)).1.pos (valid q (sub hq)).2
    · exact bd.trans (Nat.pow_le_pow_right (by decide : 0<2) (j:=7) (by omega))
    · omega
  obtain ⟨r,hr,hit⟩ := total 0
  have rd : r∣p := by simpa [append3,threes] using hit
  have eq := (Nat.prime_dvd_prime_iff_eq (valid r (sub hr)).1 hp).mp rd
  have dp := divides p (eq ▸ hr)
  let factors : List ℕ := [3, 3, 3, 3, 3, 7, 11, 13, 17, 19, 31, 37, 41, 73, 97, 101, 137, 211, 239, 241, 271, 353, 449, 641, 757, 1409, 2161, 3169, 3541, 4649, 9091, 9901, 19841, 27961, 52579, 69857, 98641, 206209, 333667, 909091, 976193, 1676321, 2906161, 5882353, 6187457, 70541929, 99990001, 1265011073, 5964848081, 14175966169, 66554101249, 999999000001, 75118313082913, 440334654777631, 834427406578561, 3199044596370769, 9999999900000001, 15343168188889137818369, 515217525265213267447869906815873]
  have prodval : factors.prod=1000001010101000203010104030303040506030509070409090909091014091015151014161614151520161418221516192117171721191615221814162015141416151309141508061309050606060499010599939900949393939490869391848590868483858584798385817784838078828282788083847781858379848485838385898484899085899090909090959290949693949596969695989896979998989898999999 := by decide +kernel
  rw [← prodval] at dp
  have primes : ∀ v∈factors, Nat.Prime v := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false]
    intro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_3 | exact prime_7 | exact prime_11 | exact prime_13 | exact prime_17 | exact prime_19 | exact prime_31 | exact prime_37 | exact prime_41 | exact prime_73 | exact prime_97 | exact prime_101 | exact prime_137 | exact prime_211 | exact prime_239 | exact prime_241 | exact prime_271 | exact prime_353 | exact prime_449 | exact prime_641 | exact prime_757 | exact prime_1409 | exact prime_2161 | exact prime_3169 | exact prime_3541 | exact prime_4649 | exact prime_9091 | exact prime_9901 | exact prime_19841 | exact prime_27961 | exact prime_52579 | exact prime_69857 | exact prime_98641 | exact prime_206209 | exact prime_333667 | exact prime_909091 | exact prime_976193 | exact prime_1676321 | exact prime_2906161 | exact prime_5882353 | exact prime_6187457 | exact prime_70541929 | exact prime_99990001 | exact prime_1265011073 | exact prime_5964848081 | exact prime_14175966169 | exact prime_66554101249 | exact prime_999999000001 | exact prime_75118313082913 | exact prime_440334654777631 | exact prime_834427406578561 | exact prime_3199044596370769 | exact prime_9999999900000001 | exact prime_15343168188889137818369 | exact prime_515217525265213267447869906815873
  have idx (l : List ℕ) (h : p ∣ l.prod) : ∃ g∈l, p∣g := by
    induction l with
    | nil => simp at h; exact (hp.ne_one h).elim
    | cons a l ih =>
      rcases hp.dvd_mul.mp h with ha|ht
      · exact ⟨a,List.mem_cons_self ..,ha⟩
      · obtain ⟨g,hg,dg⟩ := ih ht;exact ⟨g,List.mem_cons_of_mem _ hg,dg⟩
  have member : p∈factors := by
    obtain ⟨g,hg,dg⟩ := idx factors dp
    exact ((Nat.prime_dvd_prime_iff_eq hp (primes g hg)).mp dg).symm ▸ hg
  have tab : ∀ v∈factors, v≠3 → ∃ k : Fin 5, (append3 v k).Coprime 1000001010101000203010104030303040506030509070409090909091014091015151014161614151520161418221516192117171721191615221814162015141416151309141508061309050606060499010599939900949393939490869391848590868483858584798385817784838078828282788083847781858379848485838385898484899085899090909090959290949693949596969695989896979998989898999999 := by decide +kernel
  obtain ⟨k,ck⟩ := tab p member h3
  obtain ⟨q,hq,hx⟩ := total k
  have u := Nat.dvd_gcd hx (divides q hq)
  rw [ck.gcd_eq_one] at u
  exact (valid q (sub hq)).1.ne_one (Nat.dvd_one.mp u)

theorem six_impossible {p : ℕ} (hp : p.Prime) (h3 : p≠3)
    (D : Finset ℕ) (size : D.card ≤ 6)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cov : ∀ k, ∃ q∈D, q∣append3 p k) : False :=
  impossible_8 hp h3 D (by omega) valid cov

private theorem residue {m e r : ℕ} (ev : (10:ℕ)^e % m = r % m) :
    (10:ZMod m)^e = (r:ℕ) := by
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ev
theorem order_26293 : orderOf (10:ZMod (3*26293))=2191 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*26293) (e:=2191) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ (7*313) := hd
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 7)).mp h
    subst r; change (10:ZMod (3*26293))^313≠1; rw [(residue (m:=3*26293) (e:=313) (r:=32281) (by decide +kernel))]; decide +kernel
  have eq : r=313 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 313)).mp h
  subst r; change (10:ZMod (3*26293))^7≠1; rw [(residue (m:=3*26293) (e:=7) (r:=61246) (by decide +kernel))]; decide +kernel
theorem cover_26293 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 26293 k) :
    319 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 26293) D valid cover [7, 313] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl|rfl <;> norm_num1) (by rw [order_26293]; decide)
theorem order_86287 : orderOf (10:ZMod (3*86287))=28762 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*86287) (e:=28762) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ (2*(73*197)) := hd
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)).mp h
    subst r; change (10:ZMod (3*86287))^14381≠1; rw [(residue (m:=3*86287) (e:=14381) (r:=172573) (by decide +kernel))]; decide +kernel
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 73)).mp h
    subst r; change (10:ZMod (3*86287))^394≠1; rw [(residue (m:=3*86287) (e:=394) (r:=8593) (by decide +kernel))]; decide +kernel
  have eq : r=197 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 197)).mp h
  subst r; change (10:ZMod (3*86287))^146≠1; rw [(residue (m:=3*86287) (e:=146) (r:=100858) (by decide +kernel))]; decide +kernel
theorem cover_86287 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 86287 k) :
    270 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 86287) D valid cover [2, 73, 197] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl|rfl|rfl <;> norm_num1) (by rw [order_86287]; decide)
theorem order_322403 : orderOf (10:ZMod (3*322403))=161201 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*322403) (e:=161201) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ 161201 := hd
  have eq : r=161201 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 161201)).mp h
  subst r; change (10:ZMod (3*322403))^1≠1; rw [(residue (m:=3*322403) (e:=1) (r:=10) (by decide +kernel))]; decide +kernel
theorem cover_322403 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 322403 k) :
    161201 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 322403) D valid cover [161201] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl; norm_num1) (by rw [order_322403]; decide)

/-- A disjoint covering of one full period. All searches are finite for each K. -/
def H1 : Prop := ∀ K : ℕ, 9≤K →
    let B := 2^(K-1)
    ∀ F : Finset ℕ, F ⊆ range (10^B) → F.card=K → ∀ p∈F, 5≤p →
    (∀ q∈F, q.Prime ∧ Nat.Coprime 10 q) →
    (∀ q∈F, ∃ m, 0 < m ∧ m≤B ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K) →
    (∀ t<B.factorial, ∃ q∈F, q∣append3 p t) →
    (∀ q∈F, ∃ t<B.factorial, ∀ r∈F, r∣append3 p t ↔ r=q) →
    (∀ t<B.factorial, ∀ q∈F, ∀ r∈F, q∣append3 p t → r∣append3 p t → q=r) → ∃ k<B, 0<k ∧ (append3 p k).Prime

/-- An irredundant covering with an overlap in its period. -/
def H2 : Prop := ∀ K : ℕ, 9≤K →
    let B := 2^(K-1)
    ∀ F : Finset ℕ, F ⊆ range (10^B) → F.card=K → ∀ p∈F, 5≤p →
    (∀ q∈F, q.Prime ∧ Nat.Coprime 10 q) →
    (∀ q∈F, ∃ m, 0 < m ∧ m≤B ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K) →
    (∀ t<B.factorial, ∃ q∈F, q∣append3 p t) →
    (∀ q∈F, ∃ t<B.factorial, ∀ r∈F, r∣append3 p t ↔ r=q) →
    (∃ t<B.factorial, ∃ q∈F, ∃ r∈F, q≠r ∧ q∣append3 p t ∧ r∣append3 p t) → ∃ k<B, 0<k ∧ (append3 p k).Prime
theorem main : H1 → H2 → OMA.R_oeis_a232210_R2.H1 := by
  intro disjoint overlapCase n hn D _mem _extra valid
  let p := Nat.nth Nat.Prime (n-1)
  have pp : p.Prime := Nat.prime_nth_prime _
  have p5 : 5≤p := Nat.nth_prime_two_eq_five ▸
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 2≤n-1)
  by_contra! bad
  have full : ∀ k, ∃ q∈D, q∣append3 p k := total_cover
    (fun q h => ⟨(valid q h).1.pos,(valid q h).2⟩) (cutoff:=0) (fun k hk => by
      obtain ⟨q,hq,hdiv,lt⟩ := bad k hk;exact ⟨q,hq,hdiv⟩)
  obtain ⟨F,sub,cov,solo⟩ := bounded_subcover p D full
  have vf (q) (h : q∈F) := valid q (sub h)
  have Kbig : 9≤F.card := by
    by_contra! lo
    exact impossible_8 pp (by omega) F (by omega) vf cov
  obtain ⟨r,hr,hit⟩ := cov 0
  have rd : r∣p := by simpa [append3,threes] using hit
  have pm : p∈F := (Nat.prime_dvd_prime_iff_eq (vf r hr).1 pp).mp rd ▸ hr
  let B := 2^(F.card-1)
  let m (q : ℕ) := orderOf (10:ZMod (3*q))
  have mpos (q) (h:q∈F) : 0 < m q := (orbit_finite (vf q h).1.pos (vf q h).2).orderOf_pos
  have restrict (q) (h:q∈F) : 1+((m q).primeFactorsList.map (fun l => l-1)).sum ≤ F.card ∧ m q≤B := by
    obtain ⟨x,hx⟩ := solo q h;exact order_private F vf cov h x hx
  have domain : F⊆range (10^B) := by
    intro q h;exact mem_range.mpr ((candidate_size (vf q h).1.pos (vf q h).2).trans_le
      (Nat.pow_le_pow_right (by decide) (restrict q h).2))
  have cert (q) (h:q∈F) : ∃ v, 0<v ∧ v≤B ∧ (3*q)∣10^v-1 ∧
      1+(v.primeFactorsList.map (fun l => l-1)).sum ≤ F.card := by
    have e : (10:ℕ)^(m q) ≡ 1 [MOD 3*q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp;push_cast;exact pow_orderOf_eq_one _
    exact ⟨m q,mpos q h,(restrict q h).2,(Nat.modEq_iff_dvd' (Nat.succ_le_of_lt
      (by positivity : 0<(10:ℕ)^(m q)))).mp e.symm,(restrict q h).1⟩
  have one (q) (hq:q∈F) : ∃ y<B.factorial, ∀ r∈F, r∣append3 p y ↔ r=q := by
    obtain ⟨x,hx⟩ := solo q hq
    refine ⟨x%B.factorial,Nat.mod_lt _ (Nat.factorial_pos _),fun r rh => ?_⟩
    have mo := (Nat.mod_modEq x B.factorial).of_dvd (Nat.dvd_factorial (mpos r rh) (restrict r rh).2)
    have eq := (orbit_finite (vf r rh).1.pos (vf r rh).2).pow_eq_pow_iff_modEq.mpr mo
    rw [← hx r rh,hit_iff,hit_iff,eq]
  have assigned : ∃ k<B, 0<k ∧ (append3 p k).Prime := by
    by_cases h : ∀ t<B.factorial, ∀ q∈F, ∀ r∈F, q∣append3 p t → r∣append3 p t → q=r
    · exact disjoint _ Kbig F domain rfl p pm p5 vf cert (fun t _ => cov t) one h
    · push Not at h
      obtain ⟨t,ht,q,hq,r,hr,dq,dr,ne⟩ := h
      exact overlapCase _ Kbig F domain rfl p pm p5 vf cert (fun t _ => cov t) one
        ⟨t,ht,q,hq,r,hr,ne,dq,dr⟩
  obtain ⟨k,_,hk,pn⟩ := assigned
  obtain ⟨q,hq,di,small⟩ := bad k hk
  have hitEq := (Nat.prime_dvd_prime_iff_eq (valid q hq).1 pn).mp di
  change q<append3 p k at small
  omega

theorem finite_converse (solved : OMA.R_oeis_a232210_R2.H1) (K : ℕ)
    (F : Finset ℕ) (dom : F⊆range (10^(2^(K-1)))) (p : ℕ) (pm : p∈F) (p5 : 5≤p)
    (valid : ∀ q∈F, q.Prime ∧ Nat.Coprime 10 q)
    (cert : ∀ q∈F, ∃ m, 0 < m ∧ m≤2^(K-1) ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K)
    (period : ∀ t<(2^(K-1)).factorial, ∃ q∈F, q∣append3 p t) :
    ∃ k<2^(K-1), 0<k ∧ (append3 p k).Prime := by
  let B := 2^(K-1)
  let n := Nat.count Nat.Prime p+1
  have pp := (valid p pm).1
  have idx : Nat.nth Nat.Prime (n-1)=p := by simp [n,Nat.nth_count pp]
  have n3 : 3≤n := by
    by_contra! h
    have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : n-1≤1)
    rw [idx,Nat.nth_prime_one_eq_three] at h';omega
  have covered (k) : ∃ q∈F, q∣append3 p k := by
    obtain ⟨q,hq,h⟩ := period (k%B.factorial) (Nat.mod_lt _ (Nat.factorial_pos _))
    obtain ⟨m,hm,mb,dv,_⟩ := cert q hq
    have e : (10:ZMod (3*q))^m=1 := by
      have a : 1≤(10:ℕ)^m := Nat.succ_le_of_lt (by positivity)
      simpa using (ZMod.natCast_eq_natCast_iff (10^m) 1 (3*q)).mpr ((Nat.modEq_iff_dvd' a).mpr dv).symm
    have ord := (orderOf_dvd_of_pow_eq_one e).trans (Nat.dvd_factorial hm mb)
    exact ⟨q,hq,(hit_class (valid q hq).1.pos (valid q hq).2 h k).2 ((Nat.mod_modEq _ _).of_dvd ord)⟩
  have glue {C : List ℕ}
      (outside : (∃ q∈F, q∉C) → ∃ k, 0<k ∧ ∀ q∈F, q∣append3 p k → append3 p k≤q)
      (inside : (∀ q∈F, q∈C) → ∃ k, 0<k ∧ ∀ q∈F, ¬q∣append3 p k) :
      ∃ k, 0<k ∧ ∀ q∈F, q∣append3 p k → append3 p k≤q := by
    by_cases h : ∃ q∈F, q∉C
    · exact outside h
    · push Not at h
      obtain ⟨k,hk,no⟩ := inside h
      exact ⟨k,hk,fun q hq h => (no q hq h).elim⟩
  have s := solved n n3 F (idx ▸ pm)
  rw [idx] at s
  obtain ⟨k,hk,small⟩ := glue (fun h => s h valid)
    (OMA.R_oeis_a232210_R2.catalogue_does_not_cover p pp F valid)
  obtain ⟨q,hq,hdiv⟩ := covered k
  have eq : q=append3 p k := le_antisymm (Nat.le_of_dvd (by unfold append3; positivity) hdiv) (small q hq hdiv)
  have low : 10^k ≤ append3 p k := by unfold append3; nlinarith [Nat.mul_le_mul_right (10^k) (by omega : 1≤p)]
  have bound := mem_range.mp (dom hq)
  exact ⟨k,(Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (low.trans_lt (eq ▸ bound)),hk,eq ▸ (valid q hq).1⟩

theorem exact_finite_reduction : OMA.R_oeis_a232210_R2.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro s
    constructor <;> intro K _ _B F dom _ p pm p5 valid cert period _ _ <;>
      exact finite_converse s K F dom p pm p5 valid cert period
  · rintro ⟨a,b⟩;exact main a b

end OMA.R_oeis_a232210_R2_H1_R1
