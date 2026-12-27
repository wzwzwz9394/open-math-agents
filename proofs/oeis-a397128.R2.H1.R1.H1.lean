import OMAReductions.R_oeis_a397128_R2_H1_R1
import Mathlib

-- Step oeis-a397128.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a397128.R2.H1.R1
-- Credit: @Falcury
-- H1 := ∀ a : ℕ → ℕ, IsLexLeast a →   ∃ Z : Finset ℕ, ∀ b : ℕ, ∃ i, b < a i ∧ (a i).primeFactors = Z

/-!
# Recurrence of a prime support

Use the coverage and greedy criteria of @jh005479-sudo in R2 and
the blocking lemma of @vavo in R2.H1.R1. Suppose no support recurs
at unbounded values. Then every fixed candidate support is eventually
blocked. For a term having at most three prime divisors above 27, this
forces the set of newly opening primes to contain a large prime.

The next term therefore cannot be cheap (at most 27 times one of the
opening primes). This excludes both 4q and 9q throughout the sequence
for all sufficiently large primes q. At the first appearance of a new
large prime p, deleting redundant factors bounds the number of opening
primes twice in succession. Now 4q or 9q is available for the third
term, where q is the sole prime opening at the second. This gives
the forbidden cheap continuation.
-/

namespace SupportRecurrence
open Finset
open OMA.S_oeis_a397128 ParallelPrimeRuns OMA.R_oeis_a397128_R2_H1_R1 Filter
open scoped Classical
variable {a : ℕ → ℕ} {i p q r : ℕ}

def supp (a : ℕ → ℕ) (i : ℕ) := (a i).primeFactors
def fresh (a : ℕ → ℕ) (i : ℕ) := supp a i \ supp a (i-1)
def Fits (a : ℕ → ℕ) (i : ℕ) (T : Finset ℕ) :=
  ∀ p ∈ supp a i, p ∈ T ↔ p ∈ fresh a i

lemma memS (ha : IsLexLeast a) (hp : p.Prime) : p ∈ supp a i ↔ p ∣ a i :=
  factor (ha.1.2.1 i) hp

lemma actual (ha : IsLexLeast a) (hi : 0 < i) : Fits a i (supp a (i+1)) := by
  obtain ⟨g,hg,hfull,hpre⟩ := finite_prefix_completion a ha.1 (i+2)
  have adm := ((admissible_next_iff a ha.1 (i+1) (a (i+1))).mp
    ⟨g,hg,hfull,hpre _ (by omega),fun j hj => hpre j (by omega)⟩).2.2
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  simpa [mem_sdiff, fresh, h, memS ha hp, hi.ne', (memS ha hp).mp h] using
    adm p hp (by omega) ((memS ha hp).mp h)

lemma choose_bound (ha : IsLexLeast a) (hi : 0 < i) {z : ℕ}
    (hz : S z) (hu : ∀ j ≤ i, a j ≠ z) (hf : Fits a i z.primeFactors) :
    a (i+1) ≤ z := by
  apply local_greedy_minimum a ha _ z hz (fun j hj => hu j (by omega))
  intro p hp _ hd
  have h := (memS (i := i) ha hp).mpr (by simpa using hd)
  simpa [fresh, h, factor hz hp, memS ha hp, hi.ne', (memS ha hp).mp h] using hf p h

def Escapes (a : ℕ → ℕ) := ¬ ∃ Z : Finset ℕ, ∀ b : ℕ, ∃ i, b < a i ∧ supp a i = Z

lemma incompatible (ha : IsLexLeast a) (he : Escapes a) (C : ℕ) :
    ∀ᶠ i in atTop, ∀ T ∈ (Iic C).powerset, 2 ≤ T.card →
      (∀ p ∈ T, Nat.Prime p) → ¬ Fits a i T := by
  refine (eventually_all_finset _).mpr fun T _ => ?_
  by_cases ok : 2 ≤ T.card ∧ ∀ p ∈ T, Nat.Prime p
  · obtain ⟨m,hm,em⟩ := (possible_prime_supports T).mpr ok
    have miss : ¬ (∀ x : ℕ, S x → x.primeFactors = m.primeFactors → ∃ j, a j = x) :=
      fun h => he ⟨_,(coverage_of_each_prime_support a ha m hm).mp h⟩
    push Not at miss
    obtain ⟨z,hz,ez,hmiss⟩ := miss
    have blk := blocked ha hz (by simpa using hmiss)
    obtain ⟨N,hN⟩ := eventually_atTop.mp blk
    filter_upwards [eventually_gt_atTop N] with i hi _ _ hf
    apply hN (i+1) (by omega)
    intro p hp _ hd
    have h := (memS (i := i) ha hp).mpr (by simpa using hd)
    rw [← factor hz hp, ez, em]
    have pos : 0 < i := by omega
    simpa [fresh, memS ha hp, pos.ne', (memS ha hp).mp h] using hf p h
  · exact Eventually.of_forall fun _ h h' => (ok ⟨h,h'⟩).elim


/-- If the term contains at most three primes above 27, at least two of
the five reserve primes are available to pad the required support. -/
def Sparse (a : ℕ → ℕ) (i : ℕ) := ∃ x y z : ℕ,
  ∀ p ∈ supp a i, p ≤ 27 ∨ p = x ∨ p = y ∨ p = z

lemma escape_bound (ha : IsLexLeast a) (he : Escapes a) (C : ℕ) :
    ∀ᶠ i in atTop, Sparse a i → ∃ p ∈ fresh a i, C < p := by
  let P : Finset ℕ := {29,31,37,41,43}
  have props : ∀ p ∈ P, 27 < p ∧ p ≤ 43 ∧ Nat.Prime p := by decide
  filter_upwards [incompatible ha he (max C 43)] with i hi hs
  obtain ⟨x,y,z,h⟩ := hs
  by_contra! bounded
  let D := P \ ({x,y,z} : Finset ℕ)
  have size : 2 ≤ D.card := by
    have h1 : P.card = 5 := by decide
    have h2 : ({x,y,z} : Finset ℕ).card ≤ 3 := by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (by simp)) 1)
    have h3 := card_le_card (show P ⊆ D ∪ {x,y,z} from by
      intro p hp
      by_cases hh : p ∈ ({x,y,z} : Finset ℕ)
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hh⟩))
    have h4 := card_union_le D {x,y,z}
    omega
  apply hi (fresh a i ∪ D) (mem_powerset.mpr ?_)
    (size.trans (card_le_card subset_union_right)) ?_ ?_
  · intro p hp
    apply mem_Iic.mpr
    rcases mem_union.mp hp with hf|hd
    · exact le_max_of_le_left (bounded p hf)
    · exact le_max_of_le_right (props p (mem_sdiff.mp hd).1).2.1
  · intro p hp
    rcases mem_union.mp hp with hf|hd
    · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp hf).1
    · exact (props p (mem_sdiff.mp hd).1).2.2
  · intro p hp
    have hd : p ∉ D := by
      intro hd
      obtain ⟨hP,hout⟩ := mem_sdiff.mp hd
      exact hout (by simpa using (h p hp).resolve_left (props p hP).1.not_ge)
    simp [hd]

lemma cheap (ha : IsLexLeast a) (hi : 0 < i)
    (late : Sparse a (i+1) → ∃ p ∈ fresh a (i+1), 27 < p)
    (hq : q ∈ fresh a i) (bound : a (i+1) ≤ q * 27) : False := by
  have jq := (mem_sdiff.mp hq).1
  have hprime := Nat.prime_of_mem_primeFactors jq
  have hdiv := (memS ha hprime).mp ((actual ha hi q jq).mpr hq)
  have small : ∀ p ∈ supp a (i+1), p ≤ 27 ∨ p = q := by
    intro p hp
    by_cases e : p = q
    · exact Or.inr e
    have cop := (Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors hp)).mpr (Ne.symm e)
    have d := cop.mul_dvd_of_dvd_of_dvd hdiv (Nat.dvd_of_mem_primeFactors hp)
    exact Or.inl (Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd (ha.1.2.1 _).1 d).trans bound) hprime.pos)
  obtain ⟨p,hp,gt⟩ := late ⟨q,q,q,fun p h => (small p h).imp_right Or.inl⟩
  have e := (small p (mem_sdiff.mp hp).1).resolve_left gt.not_ge
  exact (mem_sdiff.mp hp).2 (e.symm ▸ jq)

-- The following three auxiliary lemmas are adapted from the local
-- lemmas of @jh005479-sudo in ParallelPrimeRuns.prefix_and_support.
lemma pair_ok {u v e:ℕ} (hu:u.Prime) (hv:v.Prime) (uv:u≠v) (he:2≤ e) : S (u^e*v) := by
  refine ⟨Nat.mul_pos (pow_pos hu.pos _) hv.pos,?_,?_⟩
  · intro square
    apply (Nat.squarefree_iff_prime_squarefree.mp square u hu)
    rw [←pow_two]
    exact dvd_mul_of_dvd_left (pow_dvd_pow u he) _
  · intro powerful
    have bad := powerful v hv (dvd_mul_left v (u^e))
    rw [pow_two,mul_comm (u^e) v] at bad
    have vd := Nat.dvd_of_mul_dvd_mul_left hv.pos bad
    exact uv ((Nat.prime_dvd_prime_iff_eq hv hu).mp (hv.dvd_of_dvd_pow vd)).symm

lemma pair_support {u v r e:ℕ} (hu:u.Prime) (hv:v.Prime) (hr:r.Prime) (pos:0< e) :
    r∣u^e*v ↔ r=u ∨ r=v := by
  rw [hr.dvd_mul]
  constructor
  · rintro (h|h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hu).mp (hr.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hv).mp h)
  · rintro (rfl|rfl)
    · exact Or.inl (dvd_pow_self _ pos.ne')
    · exact Or.inr dvd_rfl

lemma explicit_value (T:Finset ℕ) (size:2≤ T.card) (primes:∀p∈T,p.Prime) {u:ℕ} (hu:u∈T) :
    S (u*T.prod id) ∧ (u*T.prod id).primeFactors=T := by
  classical
  have pu:=primes u hu
  have prodpos : 0< T.prod id := Finset.prod_pos (fun p hp => (primes p hp).pos)
  have mpos : 0< u*T.prod id := Nat.mul_pos pu.pos prodpos
  have ps (p:ℕ) (hp:p.Prime) : p∣T.prod id ↔ p∈T := by
    constructor
    · intro h;obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp div]
    · exact fun h => Finset.dvd_prod_of_mem id h
  have extra : ∃v∈T,v≠u := by
    obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp size
    by_cases e:j=u
    · exact ⟨k,hk,by omega⟩
    · exact ⟨j,hj,e⟩
  obtain ⟨v,hv,vu⟩ := extra
  have pv:=primes v hv
  refine ⟨⟨mpos,?_,?_⟩,?_⟩
  · intro sq
    exact (Nat.squarefree_iff_prime_squarefree.mp sq u pu) (Nat.mul_dvd_mul_left u ((ps u pu).mpr hu))
  · intro power
    have bad := power v pv (dvd_mul_of_dvd_right ((ps v pv).mpr hv) u)
    have prod_e := T.mul_prod_erase id hv
    change v*(T.erase v).prod id=T.prod id at prod_e
    have form : u*T.prod id=v*(u*(T.erase v).prod id) := by rw [←prod_e];ring
    rw [form,pow_two] at bad
    have dv := Nat.dvd_of_mul_dvd_mul_left pv.pos bad
    rcases pv.dvd_mul.mp dv with du|rest
    · exact vu ((Nat.prime_dvd_prime_iff_eq pv pu).mp du)
    · obtain ⟨q,hq,d⟩ := (pv.prime.dvd_finsetProd_iff id).mp rest
      have eq := (Nat.prime_dvd_prime_iff_eq pv (primes q (mem_erase.mp hq).2)).mp d
      exact (mem_erase.mp hq).1 eq.symm
  · ext p
    constructor
    · intro h
      obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
      rcases hp.dvd_mul.mp d with du|rest
      · rwa [(Nat.prime_dvd_prime_iff_eq hp pu).mp du]
      · exact (ps p hp).mp rest
    · intro h
      exact Nat.mem_primeFactors.mpr ⟨primes p h,dvd_mul_of_dvd_right ((ps p (primes p h)).mpr h) u,mpos.ne'⟩

lemma pair {e : ℕ} (hq : q.Prime) (hr : r = 2 ∨ r = 3) (big : 27 < q) (he : 2 ≤ e) :
    S (r^e*q) ∧ (r^e*q).primeFactors = {q,r} := by
  have pr : r.Prime := by rcases hr with rfl|rfl <;> decide
  have ok := pair_ok pr hq (by omega) he
  refine ⟨ok,?_⟩
  ext p
  by_cases hp : p.Prime
  · rw [factor ok hp, pair_support pr hq hp (by omega)]
    simp [or_comm]
  · have ne1 : p ≠ q := by rintro rfl; contradiction
    have ne2 : p ≠ r := by rintro rfl; contradiction
    simp [Nat.mem_primeFactors,hp,ne1,ne2]

lemma small_sq (hr : r = 2 ∨ r = 3) : r ^ 2 ≤ 27 := by
  rcases hr with rfl|rfl <;> decide

def Short (q n : ℕ) := ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ n = r^2*q

/- If q is large, even its first short multiple would force a second
cheap term. When both primes have just opened, use the next power.
Otherwise switch from 2 to 3 or conversely. -/
set_option maxHeartbeats 800000 in
lemma no_short (ha : IsLexLeast a) (he : Escapes a) :
    ∃ B : ℕ, ∀ q > B, Nat.Prime q → ∀ j, ¬ Short q (a j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (escape_bound ha he 27)
  refine ⟨max 27 ((range (N+1)).sup a),?_⟩
  intro q hq pq
  have big : 27 < q := lt_of_le_of_lt (le_max_left _ _) hq
  by_contra! h
  let i := Nat.find h
  obtain ⟨r,hr,er⟩ := (show Short q (a i) from Nat.find_spec h)
  have past : N < i := by
    by_contra! hi
    have le : a i ≤ (range (N+1)).sup a := le_sup (f := a) (mem_range.mpr (by omega))
    have d : q ∣ a i := er.symm ▸ dvd_mul_left _ _
    have := Nat.le_of_dvd (ha.1.2.1 i).1 d
    omega
  have hi : 0 < i := by omega
  have E : supp a i = {q,r} := by
    unfold supp
    rw [er, (pair pq hr big le_rfl).2]
  have sp : Sparse a i := by
    refine ⟨q,r,r,?_⟩
    rw [E]
    simp
  obtain ⟨p,hp,gt⟩ := hN i past.le sp
  have ep : p = q := by
    have hmem := (mem_sdiff.mp hp).1
    rw [E,mem_insert,mem_singleton] at hmem
    omega
  subst p
  apply cheap ha hi (hN (i+1) (by omega)) hp
  by_cases fr : r ∈ fresh a i
  · obtain ⟨hz,ez⟩ := pair pq hr big (show 2 ≤ 3 by decide)
    have less : a i < r^3*q := by
      rw [er]
      exact Nat.mul_lt_mul_of_pos_right (by rcases hr with rfl|rfl <;> decide) pq.pos
    have unused : ∀ j ≤ i, a j ≠ r^3*q := by
      intro j hj ej
      have es : (a j).primeFactors = (a i).primeFactors := by rw [ej,ez]; exact E.symm
      obtain ⟨k,hk,hval⟩ := smaller_values_already_occur a ha j (a i) (ha.1.2.1 i)
        (fun t pt => by rw [← factor (ha.1.2.1 i) pt, ← factor (ha.1.2.1 j) pt, es])
        (by rwa [ej])
      have := ha.1.1 hval
      omega
    refine (choose_bound ha hi hz unused ?_).trans ?_
    · intro t ht
      rw [E,mem_insert,mem_singleton] at ht
      rw [ez]
      rcases ht with e|e <;> subst t <;> simp [hp,fr]
    · rw [mul_comm q]
      exact Nat.mul_le_mul_right _ (by rcases hr with rfl|rfl <;> decide)
  · obtain ⟨s,hs,ne⟩ : ∃ s : ℕ, (s = 2 ∨ s = 3) ∧ s ≠ r := by
      rcases hr with rfl|rfl
      · exact ⟨3,by decide⟩
      · exact ⟨2,by decide⟩
    obtain ⟨hz,ez⟩ := pair pq hs big le_rfl
    have unused : ∀ j ≤ i, a j ≠ s^2*q := by
      intro j hj ej
      rcases hj.eq_or_lt with rfl|lt
      · have eq : r^2*q = s^2*q := er.symm.trans ej
        have := Nat.eq_of_mul_eq_mul_right pq.pos eq
        rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num at *
      · exact Nat.find_min h lt ⟨s,hs,ej⟩
    refine (choose_bound ha hi hz unused ?_).trans ?_
    · intro t ht
      rw [E,mem_insert,mem_singleton] at ht
      rw [ez]
      rcases ht with e|e <;> subst t
      · simp [hp]
      · simp [fr, Ne.symm ne, show r ≠ q by omega]
    · rw [mul_comm q]
      exact Nat.mul_le_mul_right _ (small_sq hs)


lemma prune {n x y : ℕ} (hn : S n) (hr : r.Prime) (sq : r*r ∣ n)
    (hx : x ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hy : y ∈ n.primeFactors)
    (xr : x ≠ r) (px : p ≠ x) (yx : y ≠ x) (py : p ≠ y) :
    ∃ z, S z ∧ z.primeFactors = n.primeFactors.erase x ∧ z < n := by
  let T := n.primeFactors.erase x
  have size : 2 ≤ T.card := one_lt_card.mpr
    ⟨p,mem_erase.mpr ⟨px,hp⟩,y,mem_erase.mpr ⟨yx,hy⟩,py⟩
  have dr := (dvd_mul_right r r).trans sq
  have inside : r ∈ T := mem_erase.mpr ⟨Ne.symm xr,(factor hn hr).mpr dr⟩
  obtain ⟨ok,eq⟩ := explicit_value T size
    (fun t ht => Nat.prime_of_mem_primeFactors (mem_erase.mp ht).2) inside
  refine ⟨_,ok,eq,?_⟩
  have sub : T ⊆ (n / r).primeFactors := by
    intro t ht
    obtain ⟨pt,dt,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp ht).2
    have e := Nat.mul_div_cancel' dr
    refine Nat.mem_primeFactors.mpr ⟨pt,?_,fun h => hn.1.ne' (by rw [← e,h,mul_zero])⟩
    rw [← e] at dt sq
    rcases pt.dvd_mul.mp dt with d|d
    · rw [(Nat.prime_dvd_prime_iff_eq pt hr).mp d]
      exact Nat.dvd_of_mul_dvd_mul_left hr.pos sq
    · exact d
  have dvd := (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd (n / r))
  have divides : r*T.prod id ∣ n := (Nat.mul_div_cancel' dr) ▸ Nat.mul_dvd_mul_left r dvd
  refine lt_of_le_of_ne (Nat.le_of_dvd hn.1 divides) fun e => ?_
  rw [e] at eq
  have bad : x ∈ T := by rw [← eq]; exact hx
  exact (mem_erase.mp bad).1 rfl


/-- In a term carrying a prime absent before the previous position,
two further new primes would allow a strict improvement. Keep one
of the two to separate the candidate from the previous term. -/
lemma narrow (ha : IsLexLeast a) (hi : 1 < i) (hp : p ∈ supp a i)
    (early : ∀ j, j+1 < i → p ∉ supp a j) :
    ∃ t, ∀ x ∈ fresh a i, x = p ∨ x = t := by
  by_cases no : ∀ x ∈ fresh a i, x = p
  · exact ⟨p,fun x hx => Or.inl (no x hx)⟩
  push Not at no
  obtain ⟨y,hy,yp⟩ := no
  refine ⟨y,?_⟩
  intro x hx
  by_contra! h
  obtain ⟨xp,xy⟩ := h
  have hn := ha.1.2.1 i
  have sq := hn.2.1
  rw [Nat.squarefree_iff_prime_squarefree] at sq
  push Not at sq
  obtain ⟨r,hr,sq⟩ := sq
  suffices bad : ∀ u v, u ∈ fresh a i → v ∈ fresh a i → u ≠ r →
      p ≠ u → v ≠ u → p ≠ v → False by
    by_cases xr : x = r
    · exact bad y x hy hx (by omega) yp.symm xy xp.symm
    · exact bad x y hx hy xr xp.symm xy.symm yp.symm
  intro u v hu hv ur pu vu pv
  obtain ⟨z,hz,ez,lt⟩ := prune hn hr sq (mem_sdiff.mp hu).1 hp
    (mem_sdiff.mp hv).1 ur pu vu pv
  have hu' := (mem_sdiff.mp hu).2
  have unused : ∀ j ≤ i-1, a j ≠ z := by
    intro j hj ej
    have e : supp a j = (supp a i).erase u := by unfold supp; rw [ej,ez]
    rcases hj.eq_or_lt with h|h
    · subst j
      exact (mem_sdiff.mp hv).2 (by rw [e]; exact mem_erase.mpr ⟨vu,(mem_sdiff.mp hv).1⟩)
    · exact early j (by omega) (by rw [e]; exact mem_erase.mpr ⟨pu,hp⟩)
  have f : Fits a (i-1) z.primeFactors := by
    intro t ht
    have ne : t ≠ u := fun h => hu' (h ▸ ht)
    rw [ez,mem_erase,and_iff_right ne]
    have eq := actual ha (show 0 < i-1 by omega) t ht
    rwa [show i-1+1 = i by omega] at eq
  have le := choose_bound ha (show 0 < i-1 by omega) hz unused f
  rw [show i-1+1 = i by omega] at le
  exact lt.not_ge le

lemma first_prime (ha : IsLexLeast a) (he : Escapes a) (N : ℕ) :
    ∃ i > N, ∃ p > 27, p ∈ supp a i ∧ ∀ j < i, p ∉ supp a j := by
  let C := max 27 ((range (N+1)).sup a)
  have ex : ∃ n, ∃ p ∈ supp a n, C < p := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (incompatible ha he C)
    by_contra! h
    have ok := (possible_prime_supports (supp a (k+2))).mp ⟨_,ha.1.2.1 _,rfl⟩
    exact hk (k+1) (by omega) _ (mem_powerset.mpr (fun p hp => mem_Iic.mpr (h _ p hp)))
      ok.1 ok.2 (actual ha (Nat.succ_pos k))
  let i := Nat.find ex
  obtain ⟨p,hp,gt⟩ := (show ∃ p ∈ supp a i, C < p from Nat.find_spec ex)
  refine ⟨i,?_,p,lt_of_le_of_lt (le_max_left _ _) gt,hp,?_⟩
  · by_contra! hi
    have h := Nat.le_of_dvd (ha.1.2.1 i).1 (Nat.dvd_of_mem_primeFactors hp)
    exact gt.not_ge (h.trans (le_max_of_le_right (le_sup (f := a) (mem_range.mpr (by omega)))))
  · exact fun j hj h => Nat.find_min ex hj ⟨p,h,gt⟩


/-- Take the first appearance of a sufficiently large prime p.
In the next term p is old, with at most one other old and one new prime.
The latter must be large and forces a cheap continuation. -/
lemma recurrence : H1 := by
  intro a ha
  by_contra he
  obtain ⟨B,hB⟩ := no_short ha he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (escape_bound ha he (max B 27))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (escape_bound ha he 27)
  obtain ⟨i,hi,p,big,hp,first⟩ := first_prime ha he (N+M+2)
  have pos : 0 < i := by omega
  have fp : p ∈ fresh a i := mem_sdiff.mpr ⟨hp,first _ (by omega)⟩
  have jp := (actual ha pos p hp).mpr fp
  obtain ⟨t,ht⟩ := narrow ha (by omega : 1 < i) hp (fun j hj => first j (by omega))
  obtain ⟨u,hu⟩ := narrow ha (by omega : 1 < i+1) jp (fun j hj => first j (by omega))
  have sp : Sparse a (i+1) := by
    refine ⟨p,t,u,?_⟩
    intro x hx
    by_cases h : x ∈ supp a i
    · exact Or.inr ((ht x ((actual ha pos x h).mp hx)).imp_right Or.inl)
    · have h' : x ∈ fresh a (i+1) := mem_sdiff.mpr ⟨hx,by simpa using h⟩
      exact Or.inr ((hu x h').imp_right Or.inr)
  obtain ⟨q,hq,gt⟩ := hN (i+1) (by omega) sp
  have pq := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  have unique : ∀ x ∈ fresh a (i+1), x = q := by
    have ne : ∀ x ∈ fresh a (i+1), x ≠ p := by
      intro x hx eq
      subst x
      exact (mem_sdiff.mp hx).2 (by simpa using hp)
    intro x hx
    exact ((hu x hx).resolve_left (ne x hx)).trans ((hu q hq).resolve_left (ne q hq)).symm
  obtain ⟨r,hr,rt⟩ : ∃ r : ℕ, (r = 2 ∨ r = 3) ∧ r ≠ t := by
    by_cases h : 2 = t
    · exact ⟨3,Or.inr rfl,by omega⟩
    · exact ⟨2,Or.inl rfl,h⟩
  obtain ⟨hz,ez⟩ := pair pq hr (by omega) le_rfl
  have unused : ∀ j ≤ i+1, a j ≠ r^2*q :=
    fun j _ e => hB q (by omega) pq j ⟨r,hr,e⟩
  have fit : Fits a (i+1) (r^2*q).primeFactors := by
    intro x hx
    rw [ez,mem_insert,mem_singleton]
    constructor
    · rintro (e|e)
      · exact e.symm ▸ hq
      · by_cases h : x ∈ supp a i
        · have := ht x ((actual ha pos x h).mp hx)
          omega
        · exact mem_sdiff.mpr ⟨hx,by simpa using h⟩
    · exact fun h => Or.inl (unique x h)
  apply cheap ha (Nat.succ_pos i) (hM (i+1+1) (by omega)) hq
  refine (choose_bound ha (Nat.succ_pos i) hz unused fit).trans ?_
  rw [mul_comm q]
  exact Nat.mul_le_mul_right _ (small_sq hr)

end SupportRecurrence

theorem OMA.solution : OMA.R_oeis_a397128_R2_H1_R1.H1 := by
  exact SupportRecurrence.recurrence
