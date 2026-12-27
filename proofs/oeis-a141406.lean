import OMAStatements.S_oeis_a141406
import Mathlib
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Credit: @rongou
-- A141406 and A141037. For each square beyond the initial records, an
-- earlier integer has a strict divisor sum at least as large as its inclusive sum.

section
open OMA.S_oeis_a141406

namespace DivBank

def square_upper (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) ≤ k*((k*k).divisors.card+1) := by
  let ds := (k*k).divisors
  let low := ds.filter (· ≤ k)
  let strict := low.erase k
  let mate (d : ℕ) := k*k/d
  have kn : k*k≠0 := by positivity
  have center : k∈low := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simp,kn⟩,le_rfl⟩
  have data {d : ℕ} (hd : d∈strict) : d∣k*k ∧ d<k := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨div,le⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.dvd_of_mem_divisors div,lt_of_le_of_ne le ne⟩
  have high {d : ℕ} (hd : d ∈ strict) : k < mate d := by
    obtain ⟨div,lt⟩ := data hd
    have eq : mate d*d=k*k := Nat.div_mul_cancel div
    by_contra! le
    exact (Nat.mul_lt_mul_of_pos_left lt hk).not_ge (eq ▸ Nat.mul_le_mul_right d le)
  have inj : Set.InjOn mate ↑strict := by
    intro d hd e he eq
    exact (Nat.div_div_self (data hd).1 kn).symm.trans ((congrArg (fun v => k*k/v) eq).trans (Nat.div_div_self (data he).1 kn))
  have sep : Disjoint low (strict.image mate) := by
    apply Finset.disjoint_left.mpr
    rintro d hlo him
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp him
    exact (high he).not_ge (Finset.mem_filter.mp hlo).2
  have sub : low ∪ strict.image mate ⊆ ds := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (data he).1,kn⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injOn inj] at count
  have er : strict.card=low.card-1 := Finset.card_erase_of_mem center
  have card : 2*low.card≤ds.card+1 := by omega
  have total : S2 (k*k)≤low.card*k := by
    simp only [S2,Nat.mul_self_le_mul_self_iff]
    exact Finset.sum_le_card_nsmul low id k (fun _ h => (Finset.mem_filter.mp h).2)
  change 2*S2 (k*k) ≤ k*(ds.card+1)
  nlinarith [Nat.mul_le_mul_left k card]

def scale_lower (q B : ℕ) (hq : 0<q) (hB : 0<B) : q*S1 B≤S1 (q*q*B) := by
  let ds := B.divisors.filter (fun d => d*d<B)
  let m (d : ℕ) := q*d
  have inj : Set.InjOn m ↑ds := fun _ _ _ _ he => Nat.mul_left_cancel hq he
  have sub : ds.image m ⊆ (q*q*B).divisors.filter (fun x => x*x<q*q*B) := by
    rintro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨dv,lt⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (by simp) (Nat.dvd_of_mem_divisors dv),by positivity⟩,?_⟩
    have hi := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hq hq)
    dsimp [m]; nlinarith
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj] at lower
  change q*(∑ d∈ds,d)≤_
  simpa only [Finset.mul_sum,m,id_eq,S1] using lower

def product_certificate (A B : ℕ) (pos : 0<A*B) (cop : A.Coprime B) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (dx : ∀ a∈xs,a∣A) (dy : ∀ b∈ys,b∣B) :
    (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<A*B then a*b else 0)).sum)).sum ≤ S1 (A*B) := by
  let s := xs.toFinset ×ˢ ys.toFinset
  let val (z : ℕ×ℕ) := z.1*z.2
  let f (n : ℕ) := if n*n<A*B then n else 0
  have factors {z : ℕ×ℕ} (h : z∈s) : z.1∣A ∧ z.2∣B := by
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    exact ⟨dx _ (List.mem_toFinset.mp a),dy _ (List.mem_toFinset.mp b)⟩
  have fst {z : ℕ×ℕ} (h : z∈s) : (val z).gcd A=z.1 := by
    have eq := (cop.symm.coprime_dvd_left (factors h).2).gcd_mul_right_cancel z.1
    exact eq.trans (Nat.gcd_eq_left (factors h).1)
  have inj : Set.InjOn val ↑s := by
    intro z hz w hw eq
    have same := (fst hz).symm.trans ((congrArg (fun v => v.gcd A) eq).trans (fst hw))
    apply Prod.ext same
    have nz := Nat.pos_of_dvd_of_pos (factors hw).1 (by by_contra! h; simp [show A=0 by omega] at pos)
    change z.1*z.2=w.1*w.2 at eq
    rw [same] at eq
    exact Nat.mul_left_cancel nz eq
  have sub : s.image val ⊆ (A*B).divisors := by
    rintro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (factors hz).1 (factors hz).2,pos.ne'⟩
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj,Finset.sum_product] at lower
  simp only [List.sum_toFinset _ hx,List.sum_toFinset _ hy] at lower
  simpa only [S1,Finset.sum_filter,f,val] using lower

end DivBank
end

section
open OMA.S_oeis_a141406

namespace DivBank

def centered_sum (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) = (∑ d∈(k*k).divisors, min d (k*k/d))+k := by
  let f (d : ℕ) := if d≤k then d else 0
  let ds := (k*k).divisors
  have center : k∈ds := Nat.mem_divisors.mpr ⟨by simp,by positivity⟩
  have cut : S2 (k*k)=∑ d∈ds, f d := by simp only [S2,Nat.mul_self_le_mul_self_iff,Finset.sum_filter,ds,f]
  have symm : (∑ d∈ds, f (k*k/d))=∑ d∈ds,f d := Nat.sum_div_divisors _ _
  have pt {d e : ℕ} (eq : e*d=k*k) :
      f d+f e=min d e+(if d=k then k else 0) := by
    rcases lt_trichotomy d k with small | rfl | big
    · have high : k<e := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left small hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,small.le,high.not_ge,small.ne,(small.trans high).le]
    · have he : e=d := Nat.eq_of_mul_eq_mul_right hk eq
      simp [he,f]
    · have short : e<k := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left big hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,big.not_ge,short.le,big.ne',min_eq_right (short.trans big).le]
  calc 2*S2 (k*k) = (∑ d∈ds,f d)+(∑ d∈ds,f (k*k/d)) := by rw [cut,symm]; omega
       _ = ∑ d∈ds, (f d+f (k*k/d)) := Finset.sum_add_distrib.symm
       _ = ∑ d∈ds, (min d (k*k/d)+(if d=k then k else 0)) := by
            apply Finset.sum_congr rfl
            intro d h
            exact pt (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h))
       _ = _ := by rw [Finset.sum_add_distrib]; simp [ds,Finset.sum_ite_eq',center]

private def triple_ordered (p m d e : ℕ) (_hp : 0<p) (hd : 0<d) (dm : d ≤ m)
    (eq : d*e=m*m) : (p+1)*d+min (p^2*d) e ≤ (p+2)*m := by
  by_cases small : p*d ≤ m
  · have h := Nat.mul_le_mul_left p small
    nlinarith [min_le_left (p^2*d) e]
  · have above : m≤(p+1)*d := by nlinarith
    have other : (p+1)*d+e ≤ (p+2)*m := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ hd
      zify at dm above eq ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr dm) (sub_nonneg.mpr above)]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans other

private def triple_sum (p m d e : ℕ) (hp : 0<p) (hm : 0 < m) (eq : d*e=m*m) :
    min d (p^2*e) + p*min d e + min (p^2*d) e ≤ (p+2)*m := by
  have pos : 0<d*e := eq ▸ Nat.mul_pos hm hm
  have pd : d≤p^2*d := Nat.le_mul_of_pos_left _ (by positivity)
  have pe : e≤p^2*e := Nat.le_mul_of_pos_left _ (by positivity)
  rcases le_total d e with h|h
  · have dm := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_left d h).trans_eq eq)
    rw [min_eq_left h,min_eq_left (h.trans pe)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m d e hp (Nat.pos_of_mul_pos_right pos) dm eq
  · have em := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_right e h).trans_eq eq)
    rw [min_eq_right h,min_eq_right (h.trans pd),min_comm d (p^2*e)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m e d hp (Nat.pos_of_mul_pos_left pos) em ((Nat.mul_comm e d).trans eq)

def prime_upper (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    2*S2 ((p*m)*(p*m)) ≤ p*m+(p+2)*m*(m*m).divisors.card := by
  let k := p*m
  let weight (x : ℕ) := min x (k*k/x)
  have kk : k*k=(m*m)*p^2 := by dsimp [k]; ring
  have all : (∑ x∈(k*k).divisors,weight x) ≤ ∑ d∈(m*m).divisors,∑ j∈(p^2).divisors, weight (d*j) := by
    rw [kk,Nat.divisors_mul,Finset.mul_def,← Finset.sum_product (m*m).divisors (p^2).divisors (fun z => weight (z.1*z.2))]
    apply Finset.sum_image_le_of_nonneg
    intros; exact Nat.zero_le _
  have row {d : ℕ} (hd : d∈(m*m).divisors) :
      (∑ j∈(p^2).divisors,weight (d*j)) ≤ (p+2)*m := by
    let e := m*m/d
    have de : d*e=m*m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have dpos := Nat.pos_of_mem_divisors hd
    have val₁ : k*k/d=p^2*e := Nat.div_eq_of_eq_mul_right dpos (by rw [kk,←de]; ring)
    have val₂ : k*k/(d*p)=p*e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos hp.pos) (by rw [kk,←de]; ring)
    have val₃ : k*k/(d*p^2)=e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos (pow_pos hp.pos 2)) (by rw [kk,←de]; ring)
    have big : p<p^2 := by nlinarith [hp.two_le]
    have e₁ : p^2 ∉ ({p,1} : Finset ℕ) := by simp [big.ne',hp.ne_one]
    have e₂ : p ∉ ({1} : Finset ℕ) := by simp [hp.ne_one]
    rw [hp.divisors_sq,Finset.sum_insert e₁,Finset.sum_insert e₂,Finset.sum_singleton]
    simp only [weight,mul_one,val₁,val₂,val₃]
    rw [Nat.mul_comm d p,Nat.mul_comm d (p^2),Nat.mul_min_mul_left]
    simpa only [add_comm,add_left_comm,add_assoc] using triple_sum p m d e hp.pos hm de
  have lower := Finset.sum_le_card_nsmul (m*m).divisors (fun d => ∑ j∈(p^2).divisors,weight (d*j)) ((p+2)*m) (fun _ hd => row hd)
  have both := all.trans lower
  rw [centered_sum (p*m) (Nat.mul_pos hp.pos hm)]
  change (∑ x∈(k*k).divisors, weight x)+p*m ≤ _
  change (∑ x∈(k*k).divisors,weight x) ≤ (m*m).divisors.card*((p+2)*m) at both
  rw [Nat.mul_comm (m*m).divisors.card ((p+2)*m)] at both
  omega

end DivBank
end

section
open OMA.S_oeis_a141406

namespace DivBank

def card_prod (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [Nat.divisors_mul,Finset.mul_def,← Finset.card_product]
  exact Finset.card_image_le

def prime_power_card {p : ℕ} (h : p.Prime) (n : ℕ) :
    (p^n).divisors.card=n+1 := by simp [Nat.divisors_prime_pow h]

def product_upper (ps : List ℕ) (primes : ∀ p∈ps, p.Prime) :
    (ps.prod*ps.prod).divisors.card ≤ 3^ps.length := by
  induction ps with
  | nil => simp
  | cons p xs ih =>
    have hp := primes p (by simp)
    have tail := ih (fun x h => primes x (by simp [h]))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    rw [show p*xs.prod*(p*xs.prod)=p^2*(xs.prod*xs.prod) by ring]
    exact (card_prod _ _).trans (by rw [prime_power_card hp]; nlinarith)

def clipped_root (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (bound : p+(p+2)*(m*m).divisors.card ≤ 2432*p) :
    S2 ((p*m)*(p*m)) ≤ 1216*(p*m) := by
  have h₁ := prime_upper p m hp hm
  have h₂ := Nat.mul_le_mul_right m bound
  nlinarith

def small_count (k : ℕ) (hk : 0<k) (bound : (k*k).divisors.card≤2431) :
    S2 (k*k)≤1216*k := by
  have upper := square_upper k hk
  have mult := Nat.mul_le_mul_left k (show (k*k).divisors.card+1≤2432 by omega)
  nlinarith

def eight_factors (ps : List ℕ) (hp : ∀ p∈ps,p.Prime) (pos : 0<ps.prod)
    (len : ps.length≤8) : S2 (ps.prod*ps.prod)≤1216*ps.prod := by
  by_cases few : ps.length≤7
  · apply small_count _ pos
    exact (product_upper ps hp).trans ((Nat.pow_le_pow_right (by decide) few).trans (by decide))
  by_cases unique : ps.Nodup
  · have large : ∃ p∈ps,19≤p := by
      by_contra! small
      let primesBelow := (Finset.range 19).filter Nat.Prime
      have cnt : primesBelow.card=7 := by decide
      have sub : ps.toFinset⊆primesBelow := by
        intro p h
        have hmem := List.mem_toFinset.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small p hmem),hp _ hmem⟩
      have hh := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup unique,cnt] at hh
      omega
    obtain ⟨p,mem,big⟩ := large
    let xs := ps.erase p
    have eq : ps.prod=p*xs.prod := (List.perm_cons_erase mem).prod_eq
    have xl : xs.length≤7 := by dsimp [xs]; rw [List.length_erase_of_mem mem]; omega
    have bound := (product_upper xs (fun q h => hp q (List.mem_of_mem_erase h))).trans (Nat.pow_le_pow_right (by decide) xl)
    rw [eq] at pos ⊢
    apply clipped_root p xs.prod (hp p mem) (Nat.pos_of_mul_pos_left pos)
    have b : (xs.prod*xs.prod).divisors.card≤2187 := bound
    nlinarith [Nat.mul_le_mul_left (p+2) b]
  · have twice : ∃ p, 2≤ps.count p := by
      by_contra! h
      exact unique (List.nodup_iff_count_le_one.mpr (fun p => by have := h p; omega))
    obtain ⟨p,two⟩ := twice
    have mem : p∈ps := List.count_pos_iff.mp (by omega)
    have mem' : p∈ps.erase p := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
    have perm := (List.perm_cons_erase mem).trans ((List.perm_cons_erase mem').cons p)
    cases hh : (ps.erase p).erase p with
    | nil => simp [hh] at perm; have := perm.length_eq; simp at this; omega
    | cons q ys =>
      rw [hh] at perm
      have len' := perm.length_eq
      simp only [List.length_cons] at len'
      have yslen : ys.length≤5 := by omega
      have qprime : q.Prime := hp q (perm.mem_iff.mpr (by simp))
      have pprime : p.Prime := hp p mem
      have tail := (product_upper ys (fun a ha => hp a (perm.mem_iff.mpr (by simp [ha])))).trans (Nat.pow_le_pow_right (by decide) yslen)
      let m := p*p*ys.prod
      have eq : ps.prod=q*m := by simpa [m,mul_assoc,mul_comm,mul_left_comm] using perm.prod_eq
      have arith : m*m=p^4*(ys.prod*ys.prod) := by dsimp [m]; ring
      have small : (m*m).divisors.card≤1215 := by
        rw [arith]
        apply (card_prod _ _).trans
        rw [prime_power_card pprime]
        change (ys.prod*ys.prod).divisors.card≤243 at tail
        omega
      rw [eq] at pos ⊢
      apply clipped_root q m qprime (Nat.pos_of_mul_pos_left pos)
      nlinarith [Nat.mul_le_mul_left (q+2) small,qprime.two_le]

end DivBank
end

section
namespace DivisorCertificate

/-- The potential at an individual divisor in a multiplicatively separated chain. -/
def chainPotential (q k d : ℕ) : ℕ :=
  if d ≤ k then q*d else (q+1)*k-k*k/d

private def crossing_bound (q k x y : ℕ) (hk : 0 < k) (hx : x ≤ k) (hy : y ≤ k)
    (product : q*x*y ≤ k*k) : q*(x+y) ≤ (q+1)*k := by
  have a : k*(x+y) ≤ k*k+x*y := by
    zify at hx hy ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have d := Nat.mul_le_mul_left q a
  exact Nat.le_of_mul_le_mul_left (show k*(q*(x+y)) ≤ k*((q+1)*k) by nlinarith only [d,product]) hk

private def complement_small {k d : ℕ} (hk : 0 < k) (hi : k < d) (dv : d ∣ k*k) :
    k*k/d ≤ k := by
  have eq := Nat.div_mul_cancel dv
  by_contra! large
  exact (Nat.mul_lt_mul_of_pos_right large (by omega : 0<d)).not_ge
    (eq.le.trans (Nat.mul_le_mul_left k hi.le))

private def chain_initial (q k d : ℕ) (hq : 1 ≤ q) (hk : 0 < k) (dv : d ∣ k*k) :
    (q-1)*min d (k*k/d) ≤ chainPotential q k d := by
  have step : q-1+1=q := Nat.sub_add_cancel hq
  unfold chainPotential
  by_cases low : d ≤ k
  · rw [if_pos low]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_le_mul_right d (by omega))
  · rw [if_neg low]
    have cap := complement_small hk (by omega) dv
    have add : (q-1)*(k*k/d)+k*k/d=q*(k*k/d) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,step]
    have val := Nat.mul_le_mul_left q cap
    have endcap : q*k ≤ (q+1)*k := Nat.mul_le_mul_right k (by omega)
    have le := Nat.mul_le_mul_left (q-1) (min_le_right d (k*k/d))
    omega

private def chain_step (q k x y : ℕ) (hq : 1 ≤ q) (hk : 0 < k)
    (dx : x ∣ k*k) (dy : y ∣ k*k) (spaced : q*x ≤ y) :
    (q-1)*min y (k*k/y) + chainPotential q k x ≤ chainPotential q k y := by
  have qstep : q-1+1=q := Nat.sub_add_cancel hq
  have smallx : x ≤ y := (Nat.le_mul_of_pos_left x (by omega)).trans spaced
  have ex := Nat.div_mul_cancel dx
  have ey := Nat.div_mul_cancel dy
  by_cases low : y ≤ k
  · simp only [chainPotential,if_pos low,if_pos (smallx.trans low)]
    have part := Nat.mul_le_mul_left (q-1) (min_le_left y (k*k/y))
    have add : (q-1)*y+y=q*y := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,qstep]
    omega
  · have short := complement_small hk (by omega : k < y) dy
    have budget : q*x*(k*k/y) ≤ k*k := by
      exact (Nat.mul_le_mul_right (k*k/y) spaced).trans_eq ((Nat.mul_comm _ _).trans ey)
    have part := Nat.mul_le_mul_left (q-1) (min_le_right y (k*k/y))
    have add : (q-1)*(k*k/y)+k*k/y=q*(k*k/y) := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,qstep]
    simp only [chainPotential,if_neg low]
    by_cases earlier : x ≤ k
    · rw [if_pos earlier]
      have cross := crossing_bound q k x (k*k/y) hk earlier short budget
      rw [Nat.mul_add] at cross
      omega
    · rw [if_neg earlier]
      have xpos : 0 < x := by omega
      have comp : q*(k*k/y) ≤ k*k/x := by
        exact Nat.le_of_mul_le_mul_right (show q*(k*k/y)*x ≤ k*k/x*x by
          calc
            q*(k*k/y)*x = q*x*(k*k/y) := by ring
            _ ≤ k*k := budget
            _ = k*k/x*x := ex.symm) xpos
      have xx := complement_small hk (by omega : k < x) dx
      have full : k ≤ (q+1)*k := Nat.le_mul_of_pos_left k (by omega)
      omega

private def chain_head_bound (q k : ℕ) (hq : 1 ≤ q) (hk : 0 < k) (d : ℕ) (ds : List ℕ)
    (chain : (d::ds).IsChain (fun x y => q*y ≤ x))
    (divides : ∀ x∈d::ds,x ∣ k*k) :
    (q-1)*((d::ds).map (fun x => min x (k*k/x))).sum ≤ chainPotential q k d := by
  induction ds generalizing d with
  | nil =>
    simpa using chain_initial q k d hq hk (divides d (by simp))
  | cons e ds ih =>
    obtain ⟨spaced,chain⟩ := List.isChain_cons_cons.mp chain
    have prev := ih e chain (fun x h => divides x (List.mem_cons_of_mem d h))
    have step := chain_step q k e d hq hk (divides e (by simp)) (divides d (by simp)) spaced
    change (q-1)*(min d (k*k/d)+((e::ds).map _).sum) ≤ _
    rw [Nat.mul_add]
    omega

/-- Every finite divisor chain with adjacent ratios at least q contributes at most
    (q+1)k/(q-1) to the sum of complementary-divisor minima. -/
def chain_sum_bound (q k : ℕ) (hq : 1 ≤ q) (hk : 0 < k) (ds : List ℕ)
    (chain : ds.IsChain (fun x y => q*y ≤ x)) (divides : ∀ x∈ds,x ∣ k*k) :
    (q-1)*(ds.map (fun x => min x (k*k/x))).sum ≤ (q+1)*k := by
  cases ds with
  | nil => simp
  | cons d ds =>
    apply (chain_head_bound q k hq hk d ds chain divides).trans
    unfold chainPotential
    split
    · exact (Nat.mul_le_mul_left _ (by assumption)).trans (Nat.mul_le_mul_right k (by omega))
    · exact Nat.sub_le _ _

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def tally {α : Type*} (xs : List α) (f : α→ℕ) := (xs.map f).sum

def tally_le {α : Type*} (xs : List α) (f g : α→ℕ) (le : ∀ x, f x ≤ g x) :
    tally xs f ≤ tally xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (le x) ih

def tally_congr {α : Type*} (xs : List α) (f g : α→ℕ) (eq : ∀ x, f x=g x) :
    tally xs f=tally xs g := congrArg (tally xs) (funext eq)

def tally_mul {α : Type*} (xs : List α) (f : α→ℕ) (d : ℕ) :
    tally xs (fun x => d*f x)=d*tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    change d*f x+tally xs (fun x => d*f x)=d*(f x+tally xs f)
    rw [ih,Nat.mul_add]

private def tally_modEq {α : Type*} (n : ℕ) (xs : List α) (f g : α→ℕ)
    (eq : ∀ x, f x ≡ g x [MOD n]) : tally xs f ≡ tally xs g [MOD n] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (eq x).add ih

/-- Low digits contain precisely the terms below the weight cutoff.
    A radix larger than the total mass prevents carries, and reduction
    modulo radix minus one adds the remaining digits. -/
def extract_digits (xs : List (ℕ×ℕ)) (R c : ℕ) (room : tally xs Prod.snd < R-1) :
    (tally xs (fun a => a.2*R^a.1) % R^(c+1)) % (R-1) =
      tally xs (fun a => if a.1 ≤ c then a.2 else 0) := by
  let low (a : ℕ×ℕ) := if a.1 ≤ c then a.2*R^a.1 else 0
  let val (a : ℕ×ℕ) := if a.1 ≤ c then a.2 else 0
  have rp : 0 < R := by omega
  have small (a : ℕ×ℕ) : low a ≤ R^c*a.2 := by
    dsimp [low]
    split
    · simpa only [Nat.mul_comm a.2] using Nat.mul_le_mul_right a.2 (Nat.pow_le_pow_right rp (by assumption))
    · omega
  have diff := tally_le xs low (fun a => R^c*a.2) small
  rw [tally_mul xs Prod.snd] at diff
  have fit : tally xs low < R^(c+1) := by
    rw [pow_succ]
    exact diff.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos rp))
  have quot := tally_modEq (R^(c+1)) xs (fun a => a.2*R^a.1) low (fun a => by
    dsimp [low]
    split
    · rfl
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_right (pow_dvd_pow R (by omega : c+1 ≤ a.1)) _)
  have large : tally xs (fun a => a.2*R^a.1)%R^(c+1)=tally xs low :=
    Eq.trans quot (Nat.mod_eq_of_lt fit)
  have one : R ≡ 1 [MOD R-1] := by
    change R%(R-1)=1%(R-1)
    conv_lhs => lhs; rw [show R=1+(R-1) by omega]
    exact Nat.add_mod_right _ _
  have last := tally_modEq (R-1) xs low val (fun a => by
    dsimp [low,val]
    split
    · simpa using (one.pow a.1).mul_left a.2
    · rfl)
  have endfit : tally xs val < R-1 := (tally_le xs val Prod.snd (fun a => by dsimp [val]; split <;> omega)).trans_lt room
  rw [large]
  exact Eq.trans last (Nat.mod_eq_of_lt endfit)

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

/-- Extend one divisor chain by successive powers above its first entry. -/
def extendChain (p : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0,a,ds => a :: ds
  | e+1,a,ds => extendChain p e (a*p) (a::ds)

def extend_chain_spaced {p q : ℕ} (pq : q ≤ p) (e a : ℕ) (ds : List ℕ)
    (ok : (a::ds).IsChain (fun x y => q*y ≤ x)) :
    (extendChain p e a ds).IsChain (fun x y => q*y ≤ x) := by
  induction e generalizing a ds with
  | zero => exact ok
  | succ e ih =>
    apply ih
    apply List.isChain_cons_cons.mpr
    exact ⟨(Nat.mul_le_mul_right a pq).trans_eq (Nat.mul_comm p a),ok⟩

def extend_length (p e a : ℕ) (ds : List ℕ) :
    (extendChain p e a ds).length = ds.length+e+1 := by
  induction e generalizing a ds with
  | zero => simp [extendChain]
  | succ e ih => simp only [extendChain,ih,List.length_cons]; omega

private def tower_shift (f : ℕ → ℕ) (p a e : ℕ) :
    (∑ j∈range (e+2),f (a*p^j)) = f a + ∑ j∈range (e+1),f ((a*p)*p^j) := by
  rw [Finset.sum_range_succ' _ (e+1)]
  simp only [pow_zero,mul_one,pow_succ',←Nat.mul_assoc]
  omega

def extend_sum (f : ℕ → ℕ) (p e a : ℕ) (ds : List ℕ) :
    tally (extendChain p e a ds) f = (∑ j∈range (e+1),f (a*p^j)) + tally ds f := by
  induction e generalizing a ds with
  | zero => simp [extendChain,tally]
  | succ e ih =>
    rw [extendChain,ih,tower_shift]
    change _+(f a+tally ds f)=_
    omega

/-- Peel the top row and final column of a product of chains. The interior
    rectangle is a smaller product, scaled by p. -/
def rectangle (p : ℕ) : ℕ → List ℕ → List (List ℕ)
  | _,[] => []
  | 0,a::ds => [a::ds]
  | e+1,a::ds => extendChain p (e+1) a ds :: (rectangle p e ds).map (List.map (·*p))

def rectangle_spaced {q p : ℕ} (pq : q ≤ p) (e : ℕ) (ds : List ℕ)
    (ok : ds.IsChain (fun x y => q*y ≤ x)) :
    ∀ s∈rectangle p e ds,s.IsChain (fun x y => q*y ≤ x) := by
  induction e generalizing ds with
  | zero =>
    cases ds with
    | nil => simp [rectangle]
    | cons a ds => simpa only [rectangle,List.mem_singleton,forall_eq] using ok
  | succ e ih =>
    cases ds with
    | nil => simp [rectangle]
    | cons a ds =>
      intro s hs
      rcases List.mem_cons.mp hs with first | rest
      · exact first ▸ extend_chain_spaced pq _ _ _ ok
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
        have fine := ih ds (List.isChain_cons.mp ok).2 u hu
        rw [List.isChain_map]
        exact fine.imp (fun {x y} h => by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right p h)

/-- The lengths of the new chains depend only on the two side lengths. -/
def rectangleLengths : ℕ → ℕ → List ℕ
  | _,0 => []
  | 0,n+1 => [n+1]
  | e+1,n+1 => (n+(e+1)+1)::rectangleLengths e n

def rectangle_lengths (p e : ℕ) (ds : List ℕ) :
    (rectangle p e ds).map List.length = rectangleLengths e ds.length := by
  induction e generalizing ds with
  | zero => cases ds <;> simp [rectangle,rectangleLengths]
  | succ e ih =>
    cases ds with
    | nil => simp [rectangle,rectangleLengths]
    | cons a ds => simp [rectangle,rectangleLengths,extend_length,List.map_map,Function.comp_def,←ih]

private def sum_shifted_grid (p e : ℕ) (f : ℕ→ℕ) (ds : List ℕ) :
    tally ds (fun a => ∑ j∈range (e+2), f (a*p^j)) =
      tally ds f + tally ds (fun a => ∑ j∈range (e+1), f ((a*p^j)*p)) := by
  induction ds with
  | nil => simp [tally]
  | cons a ds ih =>
    change (∑ j∈range (e+2),f (a*p^j)) + tally ds _ = (f a+tally ds f)+((∑ j∈range (e+1),f (a*p^j*p))+tally ds _)
    rw [tower_shift,ih]
    simp only [Nat.mul_right_comm a p]
    omega

/-- All entries of the product are counted with the same multiplicities in
    its chain partition, as witnessed by every additive test function. -/
def rectangle_sum (p e : ℕ) (ds : List ℕ) (f : ℕ → ℕ) :
    tally (rectangle p e ds) (fun c => tally c f) =
      tally ds (fun a => ∑ j∈range (e+1), f (a*p^j)) := by
  induction e generalizing ds f with
  | zero => cases ds <;> simp [rectangle,tally]
  | succ e ih =>
    cases ds with
    | nil => simp [rectangle,tally]
    | cons a ds =>
      change tally (extendChain p (e+1) a ds) f +
        tally ((rectangle p e ds).map (List.map (·*p))) (fun c => tally c f) =
        (∑ j∈range (e+2),f (a*p^j)) + tally ds _
      have equiv :
          tally ((rectangle p e ds).map (List.map (·*p))) (fun c => tally c f) =
          tally (rectangle p e ds) (fun c => tally c (fun x => f (x*p))) := by
        simp [tally,List.map_map,Function.comp_def]
      rw [extend_sum,equiv,ih ds (fun x => f (x*p))]
      rw [sum_shifted_grid p e f ds]
      exact Nat.add_assoc _ _ _

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def divisorGrid : List (ℕ×ℕ) → (ℕ→ℕ) → ℕ
  | [],f => f 1
  | (p,e)::xs,f => divisorGrid xs (fun a => ∑ j∈range (e+1), f (a*p^j))

def chainPartition : List (ℕ×ℕ) → List (List ℕ)
  | [] => [[1]]
  | (p,e)::xs => (chainPartition xs).flatMap (rectangle p e)

def shapeLengths : List ℕ → List ℕ
  | [] => [1]
  | e::es => (shapeLengths es).flatMap (rectangleLengths e)

def partition_lengths (xs : List (ℕ×ℕ)) :
    (chainPartition xs).map List.length=shapeLengths (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    simp only [chainPartition,shapeLengths,List.map_cons,List.map_flatMap,←ih,List.flatMap_map]
    simp [rectangle_lengths]

def partition_spaced (xs : List (ℕ×ℕ)) (q : ℕ) (large : ∀ f∈xs, q ≤ f.1) :
    ∀ c∈chainPartition xs,c.IsChain (fun x y => q*y ≤ x) := by
  induction xs with
  | nil => simp [chainPartition]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    intro c hc
    obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hc
    exact rectangle_spaced (large (p,e) (by simp)) e u
      (ih (fun _ h => large _ (List.mem_cons_of_mem _ h)) u hu) c mem

private def tally_flatten_map {α β : Type*} (xs : List α) (g : α→List β) (f : β→ℕ) :
    tally (xs.flatMap g) f=tally xs (fun x => tally (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [tally,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      using congrArg (fun n => tally (g a) f+n) ih

def partition_sum (xs : List (ℕ×ℕ)) (f : ℕ→ℕ) :
    tally (chainPartition xs) (fun c => tally c f)=divisorGrid xs f := by
  induction xs generalizing f with
  | nil => simp [chainPartition,divisorGrid,tally]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    rw [chainPartition,divisorGrid,tally_flatten_map]
    simpa only [rectangle_sum] using ih (fun a => ∑ j∈range (e+1), f (a*p^j))

def factorProduct : List (ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => factorProduct xs*p^e

def primeFactors : List (ℕ×ℕ) → Prop
  | [] => True
  | (p,e)::xs => p.Prime ∧ (factorProduct xs).Coprime (p^e) ∧ primeFactors xs

def divisor_grid_sum (xs : List (ℕ×ℕ)) (valid : primeFactors xs) (f : ℕ→ℕ) :
    divisorGrid xs f = ∑ d∈(factorProduct xs).divisors, f d := by
  induction xs generalizing f with
  | nil => simp [divisorGrid,factorProduct]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    obtain ⟨hp,cop,rest⟩ := valid
    rw [divisorGrid,ih rest,factorProduct,Nat.divisors_mul,Finset.mul_def,
      Finset.sum_image cop.mul_injOn_divisors,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    rw [Nat.sum_divisors_prime_pow hp]

def partition_divides (xs : List (ℕ×ℕ)) (valid : primeFactors xs) {c : List ℕ}
    (hc : c∈chainPartition xs) {d : ℕ} (hd : d∈c) : d ∣ factorProduct xs := by
  let bad (n : ℕ) := if n ∣ factorProduct xs then 0 else 1
  have total : tally (chainPartition xs) (fun c => tally c bad)=0 := by
    rw [partition_sum,divisor_grid_sum xs valid]
    exact Finset.sum_eq_zero (fun x h => if_pos (Nat.dvd_of_mem_divisors h))
  have member {α : Type} (u : List α) (f : α→ℕ) (x : α) (mem : x∈u) : f x ≤ tally u f :=
    List.le_sum_of_mem (List.mem_map_of_mem mem)
  have one : bad d ≤ tally c bad := member c bad d hd
  have two : tally c bad ≤ tally (chainPartition xs) (fun u => tally u bad) :=
    member (chainPartition xs) (fun u : List ℕ => tally u bad) c hc
  have gap := one.trans two
  rw [total] at gap
  by_contra h
  simp [bad,h] at gap

/-- The size of the central rank bounds the contribution from an arbitrary
    coprime group of prime powers, after multiplying each divisor by u. -/
def product_chain_bound (k q u : ℕ) (xs : List (ℕ×ℕ)) (hk : 0 < k) (hq : 1 ≤ q)
    (large : ∀ f∈xs, q ≤ f.1) (valid : primeFactors xs) (fits : factorProduct xs*u ∣ k*k) :
    (q-1)*(∑ d∈(factorProduct xs).divisors,min (d*u) (k*k/(d*u))) ≤
      (shapeLengths (xs.map Prod.snd)).length*((q+1)*k) := by
  let f (d : ℕ) := min (d*u) (k*k/(d*u))
  have each (s : List ℕ) (mem : s∈chainPartition xs) : (q-1)*tally s f ≤ (q+1)*k := by
    have ordered := partition_spaced xs q large s mem
    have scaled : (s.map (·*u)).IsChain (fun x y => q*y ≤ x) := by
      rw [List.isChain_map]
      exact ordered.imp (fun {x y} h => by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right u h)
    have dv (v : ℕ) (hv : v∈s.map (·*u)) : v ∣ k*k := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
      exact (Nat.mul_dvd_mul (partition_divides xs valid mem hd) (dvd_refl u)).trans fits
    simpa only [tally,List.map_map,Function.comp_def,f] using chain_sum_bound q k hq hk _ scaled dv
  have sum_le (cs : List (List ℕ)) (hs : ∀ c∈cs, (q-1)*tally c f ≤ (q+1)*k) :
      (q-1)*tally cs (fun c => tally c f) ≤ cs.length*((q+1)*k) := by
    induction cs with
    | nil => simp [tally]
    | cons c cs ih =>
      have h := Nat.add_le_add (hs c (by simp)) (ih (fun z hz => hs z (List.mem_cons_of_mem c hz)))
      simp only [tally,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul] at h ⊢
      omega
  have bound := sum_le _ each
  rw [partition_sum,divisor_grid_sum xs valid] at bound
  have len := congrArg List.length (partition_lengths xs)
  simpa only [List.length_map] using (show (q-1)*_ ≤ _ from bound.trans_eq
    (congrArg (fun z => z*((q+1)*k)) (by simpa only [List.length_map] using len)))

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset OMA.S_oeis_a141406

/-- An upper weight bound for a divisor, tested with integer powers. -/
def boundedSum (n L c : ℕ) : ℕ :=
  ∑ d∈n.divisors, if d^L ≤ 2^c then d else 0

def bounded_strict (n L c : ℕ) (cut : 2^(2*c) < n^L) : boundedSum n L c ≤ S1 n := by
  unfold boundedSum S1
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d _
  by_cases kept : d^L ≤ 2^c
  · have sq : d*d < n := by
      by_contra! h
      have lhs := Nat.pow_le_pow_left h L
      rw [mul_pow] at lhs
      have rhs := Nat.mul_self_le_mul_self kept
      rw [←pow_add (2:ℕ) c c,show c+c=2*c by omega] at rhs
      omega
    simp [kept,sq]
  · simp [kept]

def stepSum (p w e c : ℕ) (f : ℕ→ℕ) : ℕ :=
  ∑ j∈range (e+1), if w*j ≤ c then p^j*f (c-w*j) else 0

def bounded_step (p e n w c L : ℕ) (hp : p.Prime) (cop : (p^e).Coprime n)
    (cost : p^L ≤ 2^w) :
    stepSum p w e c (boundedSum n L) ≤ boundedSum (p^e*n) L c := by
  rw [stepSum,boundedSum,Nat.divisors_mul,Finset.mul_def,Finset.sum_image cop.mul_injOn_divisors,
    Finset.sum_product,Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_le_sum
  intro j _
  by_cases paid : w*j ≤ c
  · rw [if_pos paid,boundedSum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    by_cases kept : d^L ≤ 2^(c-w*j)
    · have both : (p^j*d)^L ≤ 2^c := calc
        _ = (p^L)^j*d^L := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j L]
        _ ≤ (2^w)^j*2^(c-w*j) := Nat.mul_le_mul (Nat.pow_le_pow_left cost j) kept
        _ = 2^c := by rw [←pow_mul,←pow_add,Nat.add_sub_of_le paid]
      simp [kept,both]
    · simp [kept]
  · simp [paid]

/-- Each triple records a prime, its exponent and an upper bound on its
    logarithmic weight at the chosen precision. -/
def witnessBase : List (ℕ×ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e,_)::xs => p^e*witnessBase xs

def validFactors (L : ℕ) : List (ℕ×ℕ×ℕ) → Bool
  | [] => true
  | (p,e,w)::xs =>
      decide (p.Prime ∧ 0 < w ∧ (p^e).Coprime (witnessBase xs) ∧ p^L ≤ 2^w) && validFactors L xs

def lowerSum : List (ℕ×ℕ×ℕ) → ℕ → ℕ
  | [],_ => 1
  | (p,e,w)::xs,c => stepSum p w e c (lowerSum xs)

def lower_sound (xs : List (ℕ×ℕ×ℕ)) (c L : ℕ) (valid : validFactors L xs=true) :
    lowerSum xs c ≤ boundedSum (witnessBase xs) L c := by
  induction xs generalizing c with
  | nil => simp [lowerSum,boundedSum,witnessBase,show 1 ≤ (2:ℕ)^c from Nat.one_le_pow _ _ (by decide)]
  | cons row xs ih =>
    obtain ⟨p,e,w⟩ := row
    simp only [validFactors,Bool.and_eq_true,decide_eq_true_eq] at valid
    change stepSum p w e c (lowerSum xs) ≤ boundedSum (p^e*witnessBase xs) L c
    apply le_trans _ (bounded_step p e _ w c L valid.1.1 valid.1.2.2.1 valid.1.2.2.2)
    unfold stepSum
    apply Finset.sum_le_sum
    intro j _
    split
    · exact Nat.mul_le_mul_left _ (ih _ valid.2)
    · rfl

def witness_value (xs : List (ℕ×ℕ×ℕ)) (c L : ℕ) (valid : validFactors L xs=true)
    (cut : 2^(2*c)<(witnessBase xs)^L) : lowerSum xs c ≤ S1 (witnessBase xs) :=
  (lower_sound xs c L valid).trans (bounded_strict _ _ _ cut)
end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

private def tally_map {α β : Type*} (xs : List α) (f : α→β) (g : β→ℕ) :
    tally (xs.map f) g = tally xs (fun x => g (f x)) := by simp [tally,List.map_map,Function.comp_def]

private def tally_flat {α β : Type*} (xs : List α) (f : α→List β) (g : β→ℕ) :
    tally (xs.flatMap f) g = tally xs (fun x => tally (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [tally,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
      using congrArg (fun n => tally (f x) g+n) ih

private def tally_range (n : ℕ) (f : ℕ→ℕ) : tally (List.range n) f = ∑ j∈range n,f j := by
  simpa only [tally,List.toFinset_range] using (List.sum_toFinset f List.nodup_range).symm

def termList : List (ℕ×ℕ×ℕ) → List (ℕ×ℕ)
  | [] => [(0,1)]
  | (p,e,w)::xs => (List.range (e+1)).flatMap fun j =>
      (termList xs).map fun z => (w*j+z.1,p^j*z.2)

def fullCode (R : ℕ) : List (ℕ×ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e,w)::xs => (∑ j∈range (e+1),p^j*R^(w*j))*fullCode R xs

def encode_terms (xs : List (ℕ×ℕ×ℕ)) (R : ℕ) :
    tally (termList xs) (fun z => z.2*R^z.1) = fullCode R xs := by
  induction xs with
  | nil => simp [termList,tally,fullCode]
  | cons item xs ih =>
    obtain ⟨p,e,w⟩ := item
    rw [termList,tally_flat,tally_range,fullCode,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [tally_map,←ih,←tally_mul]
    apply tally_congr
    intro z
    dsimp only
    rw [pow_add]
    ring

def below_terms (xs : List (ℕ×ℕ×ℕ)) (c : ℕ) :
    tally (termList xs) (fun z => if z.1 ≤ c then z.2 else 0) = lowerSum xs c := by
  induction xs generalizing c with
  | nil => simp [termList,tally,lowerSum]
  | cons item xs ih =>
    obtain ⟨p,e,w⟩ := item
    rw [termList,tally_flat,tally_range,lowerSum,stepSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [tally_map]
    by_cases paid : w*j ≤ c
    · rw [if_pos paid,←ih,←tally_mul]
      apply tally_congr
      intro z
      dsimp only
      by_cases ok : z.1 ≤ c-w*j
      · simp [ok,show w*j+z.1 ≤ c by omega]
      · simp [ok,show ¬w*j+z.1 ≤ c by omega]
    · rw [if_neg paid]
      have eq := tally_congr (termList xs) (fun z => if w*j+z.1 ≤ c then p^j*z.2 else 0) (fun _ => 0) (fun z => by
        rw [if_neg (by omega)])
      exact eq.trans (by simp [tally])

def decode_factors (xs : List (ℕ×ℕ×ℕ)) (R c : ℕ) (room : fullCode 1 xs < R-1) :
    (fullCode R xs % R^(c+1))%(R-1)=lowerSum xs c := by
  have total : tally (termList xs) Prod.snd = fullCode 1 xs := by
    simpa only [one_pow,mul_one] using encode_terms xs 1
  rw [←encode_terms,←below_terms]
  exact extract_digits _ _ _ (total ▸ room)

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def geom (z : ℕ) : ℕ→ℕ
  | 0 => 1
  | e+1 => 1+z*geom z e

private def geom_eq_sum (z e : ℕ) : geom z e=∑ j∈range (e+1),z^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom,ih,Finset.sum_range_succ' (fun j => z^j) (e+1),Finset.mul_sum]
    simp only [pow_zero,pow_succ']
    omega

def repeatCode (x p shift mask : ℕ) : ℕ→ℕ
  | 0 => x
  | e+1 => (x+p*((repeatCode x p shift mask e) <<< shift)) &&& mask

def packedCode (bits mask : ℕ) : List (ℕ×ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e,w)::xs => repeatCode (packedCode bits mask xs) p (bits*w) mask e

private def repeat_correct (x p s W e : ℕ) :
    repeatCode x p s (2^W-1) e ≡ x*geom (p*2^s) e [MOD 2^W] := by
  induction e with
  | zero => simp only [geom,repeatCode,Nat.mul_one]; rfl
  | succ e ih =>
    rw [repeatCode,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq,geom]
    apply (Nat.mod_modEq _ _).trans
    have q := (((ih.mul_right (2^s)).mul_left p).add_left x)
    convert q using 1
    ring

def packed_correct (xs : List (ℕ×ℕ×ℕ)) (bits W : ℕ) :
    packedCode bits (2^W-1) xs ≡ fullCode (2^bits) xs [MOD 2^W] := by
  induction xs with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨p,e,w⟩ := item
    rw [packedCode,fullCode]
    apply (repeat_correct _ _ _ _ _).trans
    have unit : geom (p*2^(bits*w)) e = ∑ j∈range (e+1),p^j*(2^bits)^(w*j) := by
      rw [geom_eq_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_assoc]
    rw [unit,mul_comm (packedCode bits _ xs)]
    exact ih.mul_left _

def checkedValue (bits c : ℕ) (xs : List (ℕ×ℕ×ℕ)) : ℕ :=
  let width := bits*(c+1)
  let mask := (1 <<< width)-1
  ((packedCode bits mask xs) &&& mask) % ((1 <<< bits)-1)

def checked_value_eq (bits c : ℕ) (xs : List (ℕ×ℕ×ℕ))
    (room : fullCode 1 xs < 2^bits-1) : checkedValue bits c xs = lowerSum xs c := by
  unfold checkedValue
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  have eq := packed_correct xs bits (bits*(c+1))
  change (packedCode bits (2^(bits*(c+1))-1) xs)%(2^(bits*(c+1))) =
    fullCode (2^bits) xs%(2^(bits*(c+1))) at eq
  rw [eq,pow_mul (2:ℕ) bits (c+1)]
  exact decode_factors xs (2^bits) c room

def certified_lower (xs : List (ℕ×ℕ×ℕ)) (bits c L : ℕ)
    (valid : validFactors L xs=true) (cut : 2^(2*c)<(witnessBase xs)^L)
    (room : fullCode 1 xs < 2^bits-1) :
    checkedValue bits c xs ≤ OMA.S_oeis_a141406.S1 (witnessBase xs) := by
  rw [checked_value_eq _ _ _ room]
  exact witness_value xs c L valid cut

end DivisorCertificate
end

section
namespace DivisorCertificate

/-- Trial division only through the integer square root. -/
def primeTrial (p : ℕ) : Bool :=
  decide (2≤p) && (List.range (p.sqrt+1)).all (fun a => decide (a<2 ∨ p%a≠0))

def prime_of_trial (p : ℕ) (h : primeTrial p=true) : p.Prime := by
  simp only [primeTrial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1,?_⟩
  intro a lo hi dvd
  have x := h.2 a (List.mem_range.mpr (by omega))
  exact (x.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dvd)

def fastFactors (L : ℕ) : List (ℕ×ℕ×ℕ) → Bool
  | [] => true
  | (p,_,w)::xs => primeTrial p &&
      decide (0 < w ∧ witnessBase xs%p≠0 ∧ p^L ≤ 2^w) && fastFactors L xs

def fast_valid {xs : List (ℕ×ℕ×ℕ)} {L : ℕ} (test : fastFactors L xs=true) :
    validFactors L xs=true := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨p,e,w⟩ := row
    simp only [fastFactors,Bool.and_eq_true,decide_eq_true_eq] at test
    have hp := prime_of_trial p test.1.1
    have cop := hp.coprime_iff_not_dvd.mpr (fun h => test.1.2.2.1 (Nat.mod_eq_zero_of_dvd h))
    simp only [validFactors,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hp,test.1.2.1,cop.pow_left e,test.1.2.2.2⟩,ih test.2⟩

end DivisorCertificate
end

section
namespace DivisorCertificate

def mergeBySize (rel : ℕ→ℕ→Bool) : ℕ → List ℕ → List ℕ → List ℕ
  | 0,xs,ys => xs++ys
  | _+1,[],ys => ys
  | _+1,x::xs,[] => x::xs
  | n+1,x::xs,y::ys =>
    if rel x y then x :: mergeBySize rel n xs (y::ys) else y :: mergeBySize rel n (x::xs) ys

def merge_by_size_eq (rel : ℕ→ℕ→Bool) (n : ℕ) (xs ys : List ℕ) (bound : xs.length+ys.length≤n) :
    mergeBySize rel n xs ys=xs.merge ys rel := by
  induction n generalizing xs ys with
  | zero =>
    have ex : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have ey : ys=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ex,ey,mergeBySize]
  | succ n ih =>
    cases xs with
    | nil => simp [mergeBySize]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeBySize]
      | cons y ys =>
        rw [mergeBySize,List.merge]
        split
        · rw [ih xs (y::ys) (by simp only [List.length_cons] at bound ⊢; omega)]
        · rw [ih (x::xs) ys (by simp only [List.length_cons] at bound ⊢; omega)]

def sortBySize (rel : ℕ→ℕ→Bool) : ℕ → List ℕ → List ℕ
  | 0,xs => xs
  | _+1,[] => []
  | _+1,[a] => [a]
  | n+1,a::b::xs =>
    let u := a::b::xs
    let mid := (u.length+1)/2
    mergeBySize rel u.length (sortBySize rel n (u.take mid)) (sortBySize rel n (u.drop mid))

def sort_by_size_eq (rel : ℕ→ℕ→Bool) (fuel : ℕ) (xs : List ℕ) (bound : xs.length≤fuel) :
    sortBySize rel fuel xs=xs.mergeSort rel := by
  induction fuel generalizing xs with
  | zero =>
    have ex : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [ex,sortBySize]
  | succ n ih =>
    cases xs with
    | nil => simp [sortBySize]
    | cons a xs =>
      cases xs with
      | nil => simp [sortBySize]
      | cons b xs =>
        let u := a::b::xs
        let mid := (u.length+1)/2
        have hl : (u.take mid).length≤n := by
          simp only [u,mid,List.length_take,List.length_cons] at bound ⊢; omega
        have hr : (u.drop mid).length≤n := by
          simp only [u,mid,List.length_drop,List.length_cons] at bound ⊢; omega
        rw [sortBySize,List.mergeSort]
        rw [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
        change mergeBySize rel u.length (sortBySize rel n (u.take mid)) (sortBySize rel n (u.drop mid)) =
          (List.mergeSort (u.take mid) rel).merge (List.mergeSort (u.drop mid) rel) rel
        rw [ih _ hl,ih _ hr,merge_by_size_eq rel u.length _ _ (by
          simp only [List.length_mergeSort,List.length_take,List.length_drop];omega)]

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset OMA.S_oeis_a141406

def cappedRow (cap a : ℕ) (bs : List ℕ) := tally bs (fun b => if a*b≤cap then a*b else 0)

def cappedGrid (cap : ℕ) (as bs : List ℕ) := tally as (fun a => cappedRow cap a bs)

private def tally_on {α : Type*} (u : List α) (f g : α→ℕ)
    (same : ∀ x∈u,f x=g x) : tally u f=tally u g := by
  exact congrArg List.sum (List.map_congr_left same)

private def complete_row (cap a : ℕ) (bs : List ℕ) (fit : ∀ b∈bs,a*b≤cap) :
    cappedRow cap a bs=a*bs.sum := by
  rw [cappedRow,tally_on _ _ (fun b => a*b) (fun b hb => if_pos (fit b hb))]
  simpa only [tally,id_eq,List.map_id_fun] using tally_mul bs id a

private def rejected_column (cap b : ℕ) (as bs : List ℕ) (large : ∀ a∈as,cap < a*b) :
    cappedGrid cap as (b::bs)=cappedGrid cap as bs := by
  apply tally_on
  intro a h
  change (if a*b≤cap then a*b else 0)+cappedRow cap a bs=cappedRow cap a bs
  rw [if_neg (large a h).not_ge,zero_add]

/-- The left divisors increase and the right divisors decrease. After dropping
    one that exceeds the current cutoff, it can never be used again. -/
def sweep (cap : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | _+1,[],_,_ => 0
  | _+1,_::_,[],_ => 0
  | n+1,a::as,b::bs,total =>
    if a*b≤cap then a*total+sweep cap n as (b::bs) total
    else sweep cap n (a::as) bs (total-b)

def sweep_correct (cap n : ℕ) (as bs : List ℕ) (up : as.Pairwise (·≤·))
    (down : bs.Pairwise (·≥·)) (fuel : as.length+bs.length≤n) :
    sweep cap n as bs bs.sum=cappedGrid cap as bs := by
  induction n generalizing as bs with
  | zero =>
    have empty : as=[] := List.length_eq_zero_iff.mp (by omega)
    subst as
    simp [sweep,cappedGrid,tally]
  | succ n ih =>
    cases as with
    | nil => simp [sweep,cappedGrid,tally]
    | cons a as =>
      cases bs with
      | nil => simp [sweep,cappedGrid,cappedRow,tally]
      | cons b bs =>
        have aMin := (List.pairwise_cons.mp up).1
        have bMax := (List.pairwise_cons.mp down).1
        simp only [sweep]
        by_cases h : a*b≤cap
        · rw [if_pos h,ih as (b::bs) (List.pairwise_cons.mp up).2 down (by simp only [List.length_cons] at fuel ⊢; omega)]
          change a*(b::bs).sum+cappedGrid cap as (b::bs) =
            cappedRow cap a (b::bs)+cappedGrid cap as (b::bs)
          rw [complete_row cap a (b::bs) (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | tail
            · exact h
            · exact (Nat.mul_le_mul_left a (bMax x tail)).trans h)]
        · rw [if_neg h,show (b::bs).sum-b=bs.sum by simp,
            ih (a::as) bs up (List.pairwise_cons.mp down).2 (by simp only [List.length_cons] at fuel ⊢; omega)]
          apply (rejected_column cap b (a::as) bs _).symm
          intro x hx
          rcases List.mem_cons.mp hx with rfl | tail
          · omega
          · exact (lt_of_not_ge h).trans_le (Nat.mul_le_mul_right b (aMin x tail))

def products : List (ℕ×ℕ) → List ℕ
  | [] => [1]
  | (p,e)::xs => (products xs).flatMap (fun d => (List.range (e+1)).map (fun j => d*p^j))

private def flat_tally {α β : Type*} (xs : List α) (g : α→List β) (f : β→ℕ) :
    tally (xs.flatMap g) f=tally xs (fun x => tally (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [tally,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      using congrArg (fun n => tally (g a) f+n) ih

def product_tally (xs : List (ℕ×ℕ)) (f : ℕ→ℕ) : tally (products xs) f=divisorGrid xs f := by
  induction xs generalizing f with
  | nil => simp [products,tally,divisorGrid]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    rw [products,flat_tally,divisorGrid,←ih]
    apply tally_congr
    intro d
    simpa only [tally,List.map_map,Function.comp_def,List.toFinset_range] using
      (List.sum_toFinset (fun j => f (d*p^j)) List.nodup_range).symm

def sortedFor (rel : ℕ→ℕ→Bool) (xs : List ℕ) := sortBySize rel xs.length xs

private def sorted_for_eq (rel : ℕ→ℕ→Bool) (xs : List ℕ) : sortedFor rel xs=xs.mergeSort rel :=
  sort_by_size_eq _ _ _ le_rfl

def exactBySweep (cap : ℕ) (l r : List (ℕ×ℕ)) :=
  let a := sortedFor (fun x y => decide (x≤y)) (products l)
  let b := sortedFor (fun x y => decide (x≥y)) (products r)
  sweep cap (a.length+b.length) a b b.sum

def primeRowsB : List (ℕ×ℕ) → Bool
  | [] => true
  | (p,_)::xs => primeTrial p && decide (factorProduct xs%p≠0) && primeRowsB xs

def valid_rows {xs : List (ℕ×ℕ)} (h : primeRowsB xs=true) : primeFactors xs := by
  induction xs with
  | nil => trivial
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    simp only [primeRowsB,Bool.and_eq_true,decide_eq_true_eq] at h
    have prime := prime_of_trial p h.1.1
    have cop := prime.coprime_iff_not_dvd.mpr (fun d => h.1.2 (Nat.mod_eq_zero_of_dvd d))
    exact ⟨prime,cop.symm.pow_right e,ih h.2⟩

def sweep_square (k : ℕ) (l r : List (ℕ×ℕ)) (vl : primeRowsB l=true) (vr : primeRowsB r=true)
    (cop : (factorProduct l).Coprime (factorProduct r)) (eq : factorProduct l*factorProduct r=k*k) :
    exactBySweep k l r=S2 (k*k) := by
  have perm (u : List ℕ) (f : ℕ→ℕ) (rel : ℕ→ℕ→Bool) :
      tally (u.mergeSort rel) f=tally u f := ((List.mergeSort_perm u rel).map f).sum_eq
  simp only [exactBySweep,sorted_for_eq]
  rw [sweep_correct _ _ _ _ List.sortedLE_mergeSort.pairwise List.sortedGE_mergeSort.pairwise le_rfl]
  rw [cappedGrid,perm]
  have inner (d : ℕ) : cappedRow k d ((products r).mergeSort (·≥·)) =
      ∑ x∈(factorProduct r).divisors,if d*x≤k then d*x else 0 := by
    rw [cappedRow,perm,product_tally,divisor_grid_sum _ (valid_rows vr)]
  simp_rw [inner]
  rw [product_tally,divisor_grid_sum _ (valid_rows vl)]
  unfold S2
  simp only [Nat.mul_self_le_mul_self_iff,Finset.sum_filter]
  let g (x : ℕ) := if x≤k then x else 0
  change _=∑ x∈(k*k).divisors,g x
  rw [←eq,Nat.divisors_mul,Finset.mul_def,Finset.sum_image cop.mul_injOn_divisors,Finset.sum_product]

end DivisorCertificate
end

section
namespace DivisorCertificate

/-- Specialize every prime base of the product grid to two. Its entries
    become powers of two and the exponent records the rank. -/
def rankPowers (lo : ℕ) : ℕ → List ℕ
  | 0 => [2^lo]
  | n+1 => 2^(lo+n+1) :: rankPowers lo n

private def rank_head {lo n a : ℕ} {ds : List ℕ} (h : rankPowers lo n=a::ds) :
    a=2^(lo+n) := by
  cases n <;> simp [rankPowers] at h ⊢ <;> exact h.1.symm

private def extend_powers (e lo n a : ℕ) (ds : List ℕ) (h : rankPowers lo n=a::ds) :
    extendChain 2 e a ds=rankPowers lo (n+e) := by
  induction e generalizing n a ds with
  | zero => simpa [extendChain] using h.symm
  | succ e ih =>
    have next : rankPowers lo (n+1)=a*2::a::ds := by
      rw [rankPowers,pow_succ,h,rank_head h]
    rw [extendChain,ih (n+1) (a*2) (a::ds) next,show n+1+e=n+(e+1) by omega]

private def shift_powers (lo n : ℕ) :
    (rankPowers lo n).map (·*2)=rankPowers (lo+1) n := by
  induction n with
  | zero => simp [rankPowers,pow_succ]
  | succ n ih =>
    simp only [rankPowers,List.map_cons,ih,List.cons.injEq,and_true]
    rw [←pow_succ,show lo+n+1+1=lo+1+n+1 by omega]

private def rectangle_centered (e lo n : ℕ) (s : List ℕ)
    (mem : s∈rectangle 2 e (rankPowers lo n)) :
    ∃ a d, 2*a+d=2*lo+n+e ∧ s=rankPowers a d := by
  induction e generalizing lo n s with
  | zero =>
    cases n with
    | zero => exact ⟨lo,0,by omega,by simpa [rankPowers,rectangle] using mem⟩
    | succ n => exact ⟨lo,n+1,by omega,by simpa [rankPowers,rectangle] using mem⟩
  | succ e ih =>
    cases n with
    | zero =>
      have same : s=extendChain 2 (e+1) (2^lo) [] := by simpa [rankPowers,rectangle] using mem
      exact ⟨lo,e+1,by omega,same.trans (by simpa using extend_powers (e+1) lo 0 (2^lo) [] rfl)⟩
    | succ n =>
      change s ∈ extendChain 2 (e+1) (2^(lo+n+1)) (rankPowers lo n) ::
        (rectangle 2 e (rankPowers lo n)).map (List.map (·*2)) at mem
      rcases List.mem_cons.mp mem with first | interior
      · exact ⟨lo,n+1+(e+1),by omega,first.trans (extend_powers _ lo (n+1) _ _ rfl)⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp interior
        obtain ⟨a,d,center,rfl⟩ := ih lo n c hc
        exact ⟨a+1,d,by omega,shift_powers a d⟩

def partition_centered (dims : List ℕ) (s : List ℕ)
    (mem : s∈chainPartition (dims.map (fun n => (2,n)))) :
    ∃ lo n, 2*lo+n=dims.sum ∧ s=rankPowers lo n := by
  induction dims generalizing s with
  | nil =>
    exact ⟨0,0,rfl,by simpa [chainPartition,rankPowers] using mem⟩
  | cons e es ih =>
    obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp mem
    obtain ⟨lo,n,old,rfl⟩ := ih c hc
    obtain ⟨a,d,now,h⟩ := rectangle_centered e lo n s hr
    exact ⟨a,d,by simp only [List.sum_cons]; omega,h⟩

private def power_mass (lo n i : ℕ) :
    tally (rankPowers lo n) (fun x => if x=2^i then 1 else 0) =
      if lo ≤ i ∧ i ≤ lo+n then 1 else 0 := by
  have eq (a b : ℕ) : (2:ℕ)^a=2^b ↔ a=b :=
    (Nat.pow_right_injective (by decide : 2≤2)).eq_iff
  induction n with
  | zero =>
    simp only [rankPowers,tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,eq]
    split_ifs <;> omega
  | succ n ih =>
    change (if 2^(lo+n+1)=2^i then 1 else 0) + tally (rankPowers lo n) _ = _
    simp only [ih,eq]
    split_ifs <;> omega

/-- The number of chains equals the coefficient at the middle of the
    unweighted divisor polynomial. -/
def width_as_rank (dims : List ℕ) (middle : ℕ) (even : dims.sum=2*middle) :
    (shapeLengths dims).length =
      divisorGrid (dims.map (fun e => (2,e))) (fun x => if x=2^middle then 1 else 0) := by
  let xs := dims.map (fun e => (2,e))
  have rep (s : List ℕ) (mem : s∈chainPartition xs) :
      tally s (fun x => if x=2^middle then 1 else 0)=1 := by
    obtain ⟨lo,n,balance,rfl⟩ := partition_centered dims s mem
    rw [power_mass,if_pos (by omega)]
  have count {cs : List (List ℕ)} (all : ∀ c∈cs,tally c (fun x => if x=2^middle then 1 else 0)=1) :
      tally cs (fun c => tally c (fun x => if x=2^middle then 1 else 0))=cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      change tally c _ + tally cs _ = cs.length+1
      rw [all c (by simp),ih (fun x h => all x (List.mem_cons_of_mem c h)),Nat.add_comm]
  have lengths := congrArg List.length (partition_lengths xs)
  have same : xs.map Prod.snd=dims := by simp [xs,List.map_map,Function.comp_def]
  rw [List.length_map,same] at lengths
  rw [←partition_sum, count rep,lengths]

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

private def swap_grid (a b : ℕ×ℕ) (xs : List (ℕ×ℕ)) (f : ℕ→ℕ) :
    divisorGrid (a::b::xs) f=divisorGrid (b::a::xs) f := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,h⟩ := b
  simp only [divisorGrid]
  apply congrArg (divisorGrid xs)
  funext n
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  rw [Nat.mul_right_comm]

def grid_perm {xs ys : List (ℕ×ℕ)} (h : xs.Perm ys) (f : ℕ→ℕ) :
    divisorGrid xs f=divisorGrid ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih => obtain ⟨p,e⟩ := x; exact ih _
  | swap a b l => exact swap_grid _ _ _ _
  | trans _ _ h₁ h₂ => exact (h₁ f).trans (h₂ f)

def squareWidth (exps : List ℕ) := (shapeLengths (exps.map (2*·))).length

def squareCount (exps : List ℕ) := (exps.map (fun e => 2*e+1)).prod

def width_perm {xs ys : List ℕ} (h : xs.Perm ys) : squareWidth xs=squareWidth ys := by
  have twice (v : List ℕ) : (v.map (2*·)).sum=2*v.sum := by
    induction v with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  have same : xs.sum=ys.sum := h.sum_eq
  rw [squareWidth,squareWidth,width_as_rank _ xs.sum (twice _),width_as_rank _ ys.sum (twice _),same]
  exact grid_perm ((h.map _).map _) _

def count_perm {xs ys : List ℕ} (h : xs.Perm ys) : squareCount xs=squareCount ys :=
  (h.map _).prod_eq

def rectangles_count (e n : ℕ) : (rectangleLengths e n).length=min (e+1) n := by
  induction e generalizing n with
  | zero => cases n <;> simp [rectangleLengths]
  | succ e ih =>
    cases n with
    | zero => simp [rectangleLengths]
    | succ n => simp only [rectangleLengths,List.length_cons,ih]; omega

def width_cons (e : ℕ) (es : List ℕ) : squareWidth (e::es) =
    tally (shapeLengths (es.map (2*·))) (fun n => min (2*e+1) n) := by
  simp only [squareWidth,List.map_cons,shapeLengths,List.length_flatMap,tally,
    rectangles_count]

def count_cons (e : ℕ) (es : List ℕ) : squareCount (e::es)=(2*e+1)*squareCount es := rfl

private def min_ratio (a b n : ℕ) (h : a ≤ b) : a*min b n ≤ b*min a n := by
  by_cases small : n ≤ a
  · simp only [min_eq_right small,min_eq_right (small.trans h)]
    exact Nat.mul_le_mul_right _ h
  by_cases large : b ≤ n
  · simp only [min_eq_left large,min_eq_left (h.trans large),Nat.mul_comm a b,le_refl]
  · rw [min_eq_left (by omega : a ≤ n),min_eq_right (by omega : n ≤ b),Nat.mul_comm b a]
    exact Nat.mul_le_mul_left a (by omega)

def width_ratio_head (a b : ℕ) (h : a ≤ b) (xs : List ℕ) :
    (2*a+1)*squareWidth (b::xs) ≤ (2*b+1)*squareWidth (a::xs) := by
  rw [width_cons,width_cons,←tally_mul,←tally_mul]
  exact tally_le _ _ _ (fun n => min_ratio _ _ n (by omega))

def count_pos (es : List ℕ) : 0 < squareCount es := by
  induction es with
  | nil => decide
  | cons e _ ih => rw [count_cons]; exact Nat.mul_pos (by omega) ih

def concentration (es : List ℕ) : ℚ := (squareWidth es:ℚ)/(squareCount es:ℚ)

def concentration_perm {xs ys : List ℕ} (perm : xs.Perm ys) :
    concentration xs=concentration ys := by
  rw [concentration,concentration,width_perm perm,count_perm perm]

def concentration_head (a b : ℕ) (h : a≤b) (es : List ℕ) :
    concentration (b::es) ≤ concentration (a::es) := by
  unfold concentration
  rw [div_le_div_iff₀ (by exact_mod_cast count_pos (b::es)) (by exact_mod_cast count_pos (a::es))]
  exact_mod_cast (show squareWidth (b::es)*squareCount (a::es) ≤ squareWidth (a::es)*squareCount (b::es) by
    have le := Nat.mul_le_mul_right (squareCount es) (width_ratio_head a b h es)
    simp only [count_cons]
    nlinarith only [le])

/-- Appending a coordinate cannot increase the relative central coefficient. -/
def concentration_extend (e : ℕ) (es : List ℕ) :
    concentration (e::es) ≤ concentration es := by
  have point (l : List ℕ) : tally l (fun n => min (2*e+1) n) ≤ l.length*(2*e+1) := by
    induction l with
    | nil => simp [tally]
    | cons a l ih =>
      change min (2*e+1) a + tally l _ ≤ (l.length+1)*(2*e+1)
      rw [Nat.add_mul,one_mul,Nat.add_comm (l.length*_)]
      exact Nat.add_le_add (min_le_left _ _) ih
  have less : squareWidth (e::es) ≤ squareWidth es*(2*e+1) := width_cons e es ▸ point _
  unfold concentration
  rw [div_le_div_iff₀ (by exact_mod_cast count_pos (e::es)) (by exact_mod_cast count_pos es)]
  exact_mod_cast (show squareWidth (e::es)*squareCount es ≤ squareWidth es*squareCount (e::es) by
    rw [count_cons,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ less)

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset OMA.S_oeis_a141406

def doubled (xs : List (ℕ×ℕ)) := xs.map (fun a => (a.1,2*a.2))

def doubled_product (xs : List (ℕ×ℕ)) : factorProduct (doubled xs)=(factorProduct xs)^2 := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    change factorProduct (doubled xs)*p^(2*e)=(factorProduct xs*p^e)^2
    rw [ih,mul_pow,←pow_mul,Nat.mul_comm e 2]

def doubled_valid (xs : List (ℕ×ℕ)) (valid : primeFactors xs) : primeFactors (doubled xs) := by
  induction xs with
  | nil => trivial
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    obtain ⟨hp,cop,rest⟩ := valid
    refine ⟨hp,?_,ih rest⟩
    change (factorProduct (doubled xs)).Coprime (p^(2*e))
    rw [doubled_product,Nat.mul_comm 2 e,pow_mul]
    exact (cop.pow_left 2).pow_right 2

private def grid_constant (xs : List (ℕ×ℕ)) (v : ℕ) :
    divisorGrid xs (fun _ => v)=(xs.map (fun row => row.2+1)).prod*v := by
  induction xs generalizing v with
  | nil => simp [divisorGrid]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    simp only [divisorGrid,Finset.sum_const,Finset.card_range,nsmul_eq_mul,ih,List.map_cons,List.prod_cons,Nat.cast_id]
    ring

def square_factor_count (xs : List (ℕ×ℕ)) (valid : primeFactors xs) :
    ((factorProduct xs)^2).divisors.card=squareCount (xs.map Prod.snd) := by
  have val := divisor_grid_sum (doubled xs) (doubled_valid xs valid) (fun _ => 1)
  rw [grid_constant,doubled_product] at val
  simpa [doubled,squareCount,List.map_map,Function.comp_def] using val.symm

def prime_group_upper (k q u : ℕ) (xs : List (ℕ×ℕ)) (hk : 0 < k) (hq : 1 ≤ q)
    (large : ∀ f∈xs,q ≤ f.1) (valid : primeFactors xs)
    (fits : (factorProduct xs)^2*u ∣ k*k) :
    (q-1)*(∑ d∈((factorProduct xs)^2).divisors,min (d*u) (k*k/(d*u))) ≤
      squareWidth (xs.map Prod.snd)*((q+1)*k) := by
  have big (f : ℕ×ℕ) (hf : f∈doubled xs) : q ≤ f.1 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    exact large z hz
  have ans := product_chain_bound k q u (doubled xs) hk hq big (doubled_valid xs valid)
    (by rwa [doubled_product])
  rw [doubled_product] at ans
  simpa [doubled,squareWidth,List.map_map,Function.comp_def] using ans

/-- Fixing the exponents outside a chosen group multiplies the centered
    chain bound by the divisor count of the remaining square. -/
def inclusive_chain_bound (outer q : ℕ) (xs : List (ℕ×ℕ)) (hq : 1 ≤ q)
    (large : ∀ f∈xs,q ≤ f.1) (valid : primeFactors xs)
    (cop : outer.Coprime (factorProduct xs)) (k : ℕ) (hk : 0<k)
    (prod : k=outer*factorProduct xs) :
    2*(q-1)*S2 (k*k) ≤ k*((q-1)+(q+1)*(outer^2).divisors.card*squareWidth (xs.map Prod.snd)) := by
  let g (d : ℕ) := min d (k*k/d)
  let b := factorProduct xs
  have split : k*k=outer^2*b^2 := by rw [prod]; dsimp only [b]; ring
  have cp : (outer^2).Coprime (b^2) := (cop.pow_left 2).pow_right 2
  have eq : (∑ d∈(k*k).divisors,g d) =
      ∑ u∈(outer^2).divisors,∑ d∈(b^2).divisors,g (d*u) := by
    rw [split,Nat.divisors_mul,Finset.mul_def,Finset.sum_image cp.mul_injOn_divisors,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro d _
    rw [Nat.mul_comm d u]
  have point (u : ℕ) (hu : u∈(outer^2).divisors) :
      (q-1)*(∑ d∈(b^2).divisors,g (d*u)) ≤ squareWidth (xs.map Prod.snd)*((q+1)*k) := by
    apply prime_group_upper _ _ _ _ hk hq large valid
    rw [split,Nat.mul_comm (outer^2) (b^2)]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.dvd_of_mem_divisors hu)
  have all := Finset.sum_le_sum point
  rw [←Finset.mul_sum,←eq,Finset.sum_const,nsmul_eq_mul] at all
  have centered := DivBank.centered_sum k hk
  change 2*S2 (k*k)=(∑ d∈(k*k).divisors,g d)+k at centered
  have lift := congrArg ((q-1)*·) centered
  nlinarith only [all,lift]

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def singleChainTest (k V p e : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  let a:=factorProduct fs
  let d:=squareCount (fs.map Prod.snd)
  decide (k*((p-1)+(p+1)*d) ≤ 2*V*(p-1)) && primeTrial p && primeRowsB fs &&
    decide (1 < p ∧ 0 < k ∧ a.Coprime (p^e) ∧ k=a*p^e)

def single_chain_sound (k V p e : ℕ) (fs : List (ℕ×ℕ)) (pass : singleChainTest k V p e fs=true) :
    S2 (k*k) ≤ V := by
  simp only [singleChainTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨budget,trial⟩,rows⟩,hp,hk,cop,prod⟩ := pass
  have prime := prime_of_trial p trial
  have fac : factorProduct [(p,e)]=p^e := by simp [factorProduct]
  have val : primeFactors [(p,e)] := by simp [primeFactors,factorProduct,prime]
  have width : squareWidth [e]=1 := by
    rw [width_cons]; simp [tally,shapeLengths]
  have res := inclusive_chain_bound (factorProduct fs) p [(p,e)] hp.le (by simp) val
    (by rwa [fac]) k hk (by rwa [fac])
  rw [square_factor_count fs (valid_rows rows)] at res
  simp only [List.map_cons, List.map_nil, width, Nat.mul_one] at res
  have both : (2*(p-1))*S2 (k*k) ≤ (2*(p-1))*V := by nlinarith only [res,budget]
  exact Nat.le_of_mul_le_mul_left both (by omega)

def anySingleCut (k V : ℕ) (fs : List (ℕ×ℕ)) :=
  fs.any (fun row => singleChainTest k V row.1 row.2 (fs.erase row))

def any_single_sound (k V : ℕ) (fs : List (ℕ×ℕ)) (pass : anySingleCut k V fs=true) : S2 (k*k) ≤ V := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp pass
  exact single_chain_sound k V r.1 r.2 _ h

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406 Finset

def sweep_strict (B cap : ℕ) (l r : List (ℕ×ℕ)) (vl : primeRowsB l=true) (vr : primeRowsB r=true)
    (cop : (factorProduct l).Coprime (factorProduct r)) (eq : factorProduct l*factorProduct r=B)
    (floor : cap*cap < B) (next : B ≤ (cap+1)*(cap+1)) : exactBySweep cap l r=S1 B := by
  have perm (u : List ℕ) (f : ℕ→ℕ) (rel : ℕ→ℕ→Bool) :
      tally (u.mergeSort rel) f=tally u f := ((List.mergeSort_perm u rel).map f).sum_eq
  have sort (xs : List ℕ) (rel : ℕ→ℕ→Bool) : sortedFor rel xs=xs.mergeSort rel := sort_by_size_eq _ _ _ le_rfl
  simp only [exactBySweep,sort]
  rw [sweep_correct _ _ _ _ List.sortedLE_mergeSort.pairwise List.sortedGE_mergeSort.pairwise le_rfl]
  rw [cappedGrid,perm]
  have inner (d : ℕ) : cappedRow cap d ((products r).mergeSort (·≥·)) =
      ∑ x∈(factorProduct r).divisors,if d*x ≤ cap then d*x else 0 := by
    rw [cappedRow,perm,product_tally,divisor_grid_sum _ (valid_rows vr)]
  simp_rw [inner]
  rw [product_tally,divisor_grid_sum _ (valid_rows vl)]
  unfold S1
  simp only [Finset.sum_filter]
  have cutoff (d : ℕ) : d*d < B ↔ d ≤ cap := ⟨fun h => by
      by_contra! large
      exact h.not_ge (next.trans (Nat.mul_self_le_mul_self large)),
    fun h => (Nat.mul_self_le_mul_self h).trans_lt floor⟩
  simp_rw [cutoff]
  let g (d : ℕ) := if d ≤ cap then d else 0
  change _=∑ x∈B.divisors,g x
  rw [←eq,Nat.divisors_mul,Finset.mul_def,Finset.sum_image cop.mul_injOn_divisors,Finset.sum_product]

end DivisorCertificate
end

section
open OMA.S_oeis_a141406
namespace FiniteDivisors

def factVal : List (ℕ×ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => p^e*factVal xs

def splitFactors (scale : ℕ) : List (ℕ×ℕ) → ℕ → ℕ → List (ℕ×ℕ) → List (ℕ×ℕ) → List (ℕ×ℕ) × List (ℕ×ℕ)
  | [],_,_,l,r => (l,r)
  | (p,n)::xs,a,b,l,r =>
    let e:=scale*n
    if a ≤ b then splitFactors scale xs (a*(e+1)) b ((p,e)::l) r
    else splitFactors scale xs a (b*(e+1)) l ((p,e)::r)

def smallExact (k V : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  let z:=splitFactors 2 fs.reverse 1 1 [] []
  let a:=DivisorCertificate.factorProduct z.1
  let b:=DivisorCertificate.factorProduct z.2
  DivisorCertificate.primeRowsB z.1 && DivisorCertificate.primeRowsB z.2 &&
    decide (a.Coprime b ∧ a*b=k*k ∧ DivisorCertificate.exactBySweep k z.1 z.2 ≤ V)

def small_exact_bound (k V : ℕ) (fs : List (ℕ×ℕ)) (pass : smallExact k V fs=true) : S2 (k*k) ≤ V := by
  simp only [smallExact,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨left,right⟩,cop,eq,val⟩ := pass
  exact (DivisorCertificate.sweep_square k _ _ left right cop eq).ge.trans val

def gate (hi V i a T : ℕ) : Bool :=
  let maxK := hi/a*a
  let levels := Nat.log i (hi/a)
  decide (hi<a*i ∨ maxK*(T*3^levels+1)≤2*V ∨
    maxK*(i+(i+2)*(T*3^(levels-1)))≤2*V*i)

def leaf (lo V a T p e : ℕ) (fs : List (ℕ×ℕ)) : Bool :=
  let k := a*p^e
  decide (k<lo ∨ k*(T*(2*e+1)+1)≤2*V ∨
    k+(p+2)*(a*p^(e-1))*(T*(2*e-1))≤2*V ∨ DivisorCertificate.anySingleCut k V ((p,e)::fs)=true ∨ smallExact k V ((p,e)::fs)=true)

def scan (lo hi V : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ×ℕ) → Bool
  | 0,i,a,T,_ => gate hi V i a T
  | n+1,i,a,T,fs => gate hi V i a T ||
      (scan lo hi V n (i+1) a T fs &&
       (!decide i.Prime || (List.range (Nat.log i (hi/a))).all (fun j =>
         let e := j+1
         leaf lo V a T i e fs && scan lo hi V n (i+1) (a*i^e) (T*(2*e+1)) ((i,e)::fs))))


def noPrimeBetween (lo hi : ℕ) := (List.range' lo (hi-lo)).all (fun q => !decide q.Prime)

private def no_prime_mem (lo hi q : ℕ) (check : noPrimeBetween lo hi=true) (l : lo ≤ q) (h : q < hi) :
    ¬q.Prime := by
  have pos : q∈List.range' lo (hi-lo) := List.mem_range'.mpr ⟨q-lo,by omega,by omega⟩
  simpa using List.all_eq_true.mp check q pos

def includesPrimes (hi : ℕ) : ℕ → List ℕ → Bool
  | i,[] => decide (i ≤ hi) && noPrimeBetween i hi
  | i,p::ps => decide (i ≤ p ∧ p < hi) && noPrimeBetween i p && includesPrimes hi (p+1) ps

def primeStages (lo hi V stop : ℕ) : List ℕ → ℕ → ℕ → List (ℕ×ℕ) → Bool
  | [],a,T,_ => gate hi V stop a T
  | p::ps,a,T,fs => gate hi V p a T ||
    (primeStages lo hi V stop ps a T fs &&
      (List.range (Nat.log p (hi/a))).all (fun j => let e:=j+1
        leaf lo V a T p e fs && primeStages lo hi V stop ps (a*p^e) (T*(2*e+1)) ((p,e)::fs)))

private def skip_composites (lo hi V gap tail i a T : ℕ) (fs : List (ℕ×ℕ))
    (none : ∀ q, i ≤ q → q < i+gap → ¬q.Prime)
    (next : scan lo hi V tail (i+gap) a T fs=true) : scan lo hi V (gap+tail) i a T fs=true := by
  induction gap generalizing i with
  | zero => simpa using next
  | succ n ih =>
    rw [Nat.succ_add,scan,Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    refine ⟨ih (i+1) (fun q l h => none q (by omega) (by omega)) ?_,?_⟩
    · simpa only [show i+1+n=i+(n+1) by omega] using next
    · simp [none i le_rfl (by omega)]

private def skip_to (lo hi V i p stop a T : ℕ) (fs : List (ℕ×ℕ)) (ip : i ≤ p) (ps : p ≤ stop)
    (blank : noPrimeBetween i p=true) (next : scan lo hi V (stop-p) p a T fs=true) :
    scan lo hi V (stop-i) i a T fs=true := by
  rw [show stop-i=(p-i)+(stop-p) by omega]
  apply skip_composites
  · exact fun q l h => no_prime_mem i p q blank l (by omega)
  · simpa only [show i+(p-i)=p by omega] using next

def prime_stages_sound (lo hi V stop : ℕ) (ps : List ℕ) (i a T : ℕ) (fs : List (ℕ×ℕ))
    (cover : includesPrimes stop i ps=true) (pass : primeStages lo hi V stop ps a T fs=true) :
    scan lo hi V (stop-i) i a T fs=true := by
  induction ps generalizing i a T fs with
  | nil =>
    simp only [includesPrimes,Bool.and_eq_true,decide_eq_true_eq] at cover
    apply skip_to lo hi V i stop stop a T fs cover.1 le_rfl cover.2
    simpa only [Nat.sub_self,scan,primeStages] using pass
  | cons p ps ih =>
    simp only [includesPrimes,Bool.and_eq_true,decide_eq_true_eq] at cover
    obtain ⟨⟨⟨ip,high⟩,blank⟩,rest⟩ := cover
    apply skip_to lo hi V i p stop a T fs ip high.le blank
    rw [show stop-p=(stop-(p+1))+1 by omega,scan,Bool.or_eq_true]
    simp only [primeStages,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at pass
    rcases pass with done|⟨advance,more⟩
    · exact Or.inl done
    · right
      rw [Bool.and_eq_true,Bool.or_eq_true]
      refine ⟨ih (p+1) a T fs rest advance,Or.inr ?_⟩
      apply List.all_eq_true.mpr
      intro j hj
      rw [Bool.and_eq_true]
      obtain ⟨leafOK,sub⟩ := more j hj
      exact ⟨leafOK,ih (p+1) _ _ _ rest sub⟩

def smallScanPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211]

private def all_small_primes : includesPrimes 222 2 smallScanPrimes=true := by decide +kernel

private def small_scan_check (lo hi V : ℕ) (tested : primeStages lo hi V 222 smallScanPrimes 1 1 []=true) :
    scan lo hi V 220 2 1 1 []=true := prime_stages_sound lo hi V 222 smallScanPrimes 2 1 1 [] all_small_primes tested

end FiniteDivisors

open OMA.S_oeis_a141406 DivBank
namespace FiniteDivisors

def extend_count (a T p e : ℕ) (card : (a*a).divisors.card ≤ T) (prime : p.Prime) :
    ((a*p^e)*(a*p^e)).divisors.card ≤ T*(2*e+1) := by
  rw [show a*p^e*(a*p^e)=(a*a)*p^(2*e) by rw [two_mul,pow_add]; ring]
  exact (card_prod _ _).trans (by rw [prime_power_card prime]; exact Nat.mul_le_mul_right _ card)

def leaf_sound (lo V a T p e : ℕ) (fs : List (ℕ×ℕ))
    (ha : 0<a) (card : (a*a).divisors.card ≤ T) (eq : factVal fs=a)
    (good : ∀ z∈fs,z.1.Prime) (pr : p.Prime) (ep : 0<e) (low : lo ≤ a*p^e)
    (valid : leaf lo V a T p e fs=true) : S2 ((a*p^e)*(a*p^e)) ≤ V := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change decide _=true at valid
  rcases of_decide_eq_true valid with off|simple|clip|chain|full
  · omega
  · have both := square_upper (a*p^(j+1)) (Nat.mul_pos ha (pow_pos pr.pos _))
    have bound := Nat.mul_le_mul_left (a*p^(j+1)) (Nat.add_le_add_right (extend_count a T p (j+1) card pr) 1)
    have done_ : 2*S2 ((a*p^(j+1))*(a*p^(j+1))) ≤ 2*V := both.trans (bound.trans simple)
    exact Nat.le_of_mul_le_mul_left done_ (by decide)
  · have eq' : p*(a*p^j)=a*p^(j+1) := by rw [pow_succ]; ring
    have pp := prime_upper p (a*p^j) pr (Nat.mul_pos ha (pow_pos pr.pos _))
    have upper := Nat.mul_le_mul_left ((p+2)*(a*p^j)) (extend_count a T p j card pr)
    rw [eq'] at pp
    simp only [Nat.succ_sub_one] at clip
    rw [show 2*(j+1)-1=2*j+1 by omega] at clip
    have done_ : 2*S2 ((a*p^(j+1))*(a*p^(j+1))) ≤ 2*V := pp.trans ((Nat.add_le_add_left upper _).trans clip)
    exact Nat.le_of_mul_le_mul_left done_ (by decide)
  · exact DivisorCertificate.any_single_sound _ _ _ chain
  · exact small_exact_bound _ _ _ full

private def prod_lower (ps : List ℕ) (i : ℕ) (h : ∀ p∈ps, i ≤ p) : i^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p xs ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    exact (Nat.mul_le_mul (ih (fun t ht => h t (by simp [ht]))) (h p (by simp))).trans_eq (Nat.mul_comm _ _)

private def slope_bound (q i m D K V : ℕ) (hp : q.Prime) (hm : 0 < m) (ip : 0 < i)
    (iq : i ≤ q) (count : (m*m).divisors.card ≤ D) (size : q*m ≤ K)
    (cap : K*(i+(i+2)*D) ≤ 2*V*i) : S2 ((q*m)*(q*m)) ≤ V := by
  have natural : i*(q+(q+2)*(m*m).divisors.card) ≤ q*(i+(i+2)*D) := by
    nlinarith [Nat.mul_le_mul_left (i*(q+2)) count,Nat.mul_le_mul_right (2*D) iq]
  have upper := prime_upper q m hp hm
  have scaled : 2*S2 ((q*m)*(q*m))*i ≤ 2*V*i := calc
    _ ≤ (q*m+(q+2)*m*(m*m).divisors.card)*i := Nat.mul_le_mul_right i upper
    _ = m*(i*(q+(q+2)*(m*m).divisors.card)) := by ring
    _ ≤ m*(q*(i+(i+2)*D)) := Nat.mul_le_mul_left m natural
    _ = (q*m)*(i+(i+2)*D) := by ring
    _ ≤ K*(i+(i+2)*D) := Nat.mul_le_mul_right _ size
    _ ≤ _ := cap
  have := Nat.le_of_mul_le_mul_right scaled ip
  omega

def gate_sound (hi V i a T r : ℕ) (ha : 0<a) (ii : 1 < i)
    (rr : 1<r) (size : a*r ≤ hi) (count : (a*a).divisors.card ≤ T)
    (rough : ∀ p, p.Prime → p∣r → i ≤ p) (valid : gate hi V i a T=true) :
    S2 ((a*r)*(a*r)) ≤ V := by
  obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd rr.ne'
  let s := r/q
  let xs := s.primeFactorsList
  have qs : q*s=r := Nat.mul_div_cancel' dvd
  have spos : 0<s := Nat.pos_of_mul_pos_left (qs ▸ (by omega : 0<r))
  have xf : xs.prod=s := Nat.prod_primeFactorsList spos.ne'
  have prime : ∀ p∈xs,p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  have low := rough q hq dvd
  have ix : i^xs.length ≤ s := (prod_lower xs i (fun p h => rough p (prime _ h)
    ((Nat.dvd_of_mem_primeFactorsList h).trans (Nat.div_dvd_of_dvd dvd)))).trans_eq xf
  have n_le : r ≤ hi/a := (Nat.le_div_iff_mul_le ha).2 (by simpa only [Nat.mul_comm] using size)
  have level : xs.length+1 ≤ Nat.log i (hi/a) := Nat.le_log_of_pow_le ii <| calc
    i^(xs.length+1) = i*i^xs.length := by rw [pow_succ,Nat.mul_comm]
    _ ≤ q*s := Nat.mul_le_mul low ix
    _ ≤ hi/a := qs ▸ n_le
  have K : a*r ≤ hi/a*a := by simpa only [Nat.mul_comm a] using Nat.mul_le_mul_right a n_le
  have countS : (s*s).divisors.card ≤ 3^xs.length := by simpa only [xf] using product_upper xs prime
  have countAS : ((a*s)*(a*s)).divisors.card ≤ T*3^(Nat.log i (hi/a)-1) := by
    rw [show a*s*(a*s)=(a*a)*(s*s) by ring]
    exact (card_prod _ _).trans (Nat.mul_le_mul count (countS.trans (Nat.pow_le_pow_right (by decide) (by omega))))
  have iden : q*(a*s)=a*r := by rw [←qs]; ring
  have countR : (r*r).divisors.card ≤ 3^(Nat.log i (hi/a)) := by
    have upper := product_upper (q::xs) (fun p hp => by rcases List.mem_cons.mp hp with rfl|h; exact hq; exact prime p h)
    simpa only [List.prod_cons,xf,qs,List.length_cons] using (upper.trans (Nat.pow_le_pow_right (by decide) level))
  change decide _=true at valid
  rcases of_decide_eq_true valid with off|total|clip
  · nlinarith [Nat.mul_le_mul_left a (low.trans (Nat.le_of_dvd (by omega) dvd))]
  · have all : ((a*r)*(a*r)).divisors.card ≤ T*3^(Nat.log i (hi/a)) := by
      rw [show a*r*(a*r)=(a*a)*(r*r) by ring]
      exact (card_prod _ _).trans (Nat.mul_le_mul count countR)
    have up := square_upper (a*r) (Nat.mul_pos ha (by omega))
    have byK := Nat.mul_le_mul K (Nat.add_le_add_right all 1)
    omega
  · rw [←iden]
    exact slope_bound q i (a*s) _ _ V hq (Nat.mul_pos ha spos) (by omega) low countAS (iden ▸ K) clip

end FiniteDivisors

open OMA.S_oeis_a141406 DivBank
namespace FiniteDivisors

def scan_sound (lo hi V n i a T : ℕ) (fs : List (ℕ×ℕ)) (r : ℕ)
    (ii : 1 < i) (ha : 0 < a) (rr : 1 < r) (low : lo ≤ a*r) (high : a*r ≤ hi)
    (rough : ∀ q, q.Prime → q∣r → i ≤ q) (primes : ∀ z∈fs, z.1.Prime)
    (eq : factVal fs=a) (card : (a*a).divisors.card ≤ T)
    (valid : scan lo hi V n i a T fs=true) : S2 ((a*r)*(a*r)) ≤ V := by
  induction n generalizing i a T fs r with
  | zero => exact gate_sound hi V i a T r ha ii rr high card rough valid
  | succ n ih =>
    rw [scan,Bool.or_eq_true,Bool.and_eq_true] at valid
    rcases valid with stop|⟨skip,split⟩
    · exact gate_sound hi V i a T r ha ii rr high card rough stop
    by_cases hit : i.Prime ∧ i∣r
    · obtain ⟨prime,dvd⟩ := hit
      let e := r.factorization i
      let s := r/i^e
      have posr : r≠0 := by omega
      have ep : 0 < e := prime.factorization_pos_of_dvd posr dvd
      have sp : 0 < s := Nat.ordCompl_pos i posr
      have ord : i^e*s=r := Nat.ordProj_mul_ordCompl_eq_self r i
      have total : a*i^e*s=a*r := by rw [Nat.mul_assoc,ord]
      have n_le : r ≤ hi/a := (Nat.le_div_iff_mul_le ha).2 (by simpa only [Nat.mul_comm] using high)
      have cap : e ≤ Nat.log i (hi/a) := Nat.le_log_of_pow_le ii ((Nat.ordProj_le i posr).trans n_le)
      have children := split
      simp only [prime,decide_true,Bool.not_true,Bool.false_or,List.all_eq_true] at children
      have child := children (e-1) (List.mem_range.mpr (by omega))
      simp only [Nat.sub_add_cancel ep,Bool.and_eq_true] at child
      by_cases one : s=1
      · have same : a*r=a*i^e := by simpa [one] using total.symm
        rw [same] at low ⊢
        exact leaf_sound lo V a T i e fs ha card eq primes prime ep low child.1
      · have nextRough : ∀ q, q.Prime → q∣s → i+1 ≤ q := by
          intro q hq hdiv
          have le := rough q hq (hdiv.trans (Nat.ordCompl_dvd r i))
          have ne : q≠i := by
            intro he
            subst q
            exact Nat.not_dvd_ordCompl prime posr hdiv
          omega
        rw [←total] at low high ⊢
        apply ih (i+1) (a*i^e) (T*(2*e+1)) ((i,e)::fs) s (by omega) (Nat.mul_pos ha (pow_pos prime.pos _)) (by omega) low high nextRough
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|h
          · exact prime
          · exact primes z h
        · simp only [factVal,eq,Nat.mul_comm]
        · exact extend_count a T i e card prime
        · exact child.2
    · apply ih (i+1) a T fs r (by omega) ha rr low high _ primes eq card skip
      intro q hq hdiv
      have le := rough q hq hdiv
      have ne : q≠i := by rintro rfl; exact hit ⟨hq,hdiv⟩
      omega

def band_sound (lo hi B V : ℕ) (pos : 0<B) (earlier : B<lo*lo) (value : V ≤ S1 B)
    (checked : scan lo hi V 220 2 1 1 []=true) (k : ℕ) (hk : 1<k) (low : lo ≤ k) (high : k ≤ hi) :
    ∃ t : ℕ, 1 ≤ t ∧ t<k*k ∧ S2 (k*k) ≤ S1 t := by
  refine ⟨B,pos,earlier.trans_le (Nat.mul_self_le_mul_self low),?_⟩
  have upper := scan_sound lo hi V 220 2 1 1 [] k (by decide) (by decide) hk (by simpa using low) (by simpa using high)
    (fun _ hp _ => hp.two_le) (by simp) rfl (by simp) checked
  simpa only [one_mul] using upper.trans value

end FiniteDivisors

namespace FiniteDivisors
open OMA.S_oeis_a141406 DivBank

private def Covered_DivInitialRange (lo hi : ℕ) := ∀ k : ℕ, lo ≤ k → k ≤ hi →
  ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t

private def join_intervals (lo cut hi : ℕ) (left : Covered_DivInitialRange lo cut)
    (right : Covered_DivInitialRange (cut+1) hi) : Covered_DivInitialRange lo hi := by
  intro k low high
  by_cases h : k ≤ cut
  · exact left k low h
  · exact right k (by omega) high

private def checked_interval (lo hi B V : ℕ) (start : 2 ≤ lo) (pos : 0<B)
    (early : B<lo*lo) (lower : V≤S1 B) (verified : scan lo hi V 220 2 1 1 []=true) : Covered_DivInitialRange lo hi := by
  intro k low high
  exact band_sound lo hi B V pos early lower verified k (start.trans low) low high


private def smallStrict (B V : ℕ) (xs : List (ℕ×ℕ)) :=
  let z:=splitFactors 1 xs 1 1 [] []
  let l:=DivisorCertificate.factorProduct z.1
  let r:=DivisorCertificate.factorProduct z.2
  let c:=(B-1).sqrt
  DivisorCertificate.primeRowsB z.1 && DivisorCertificate.primeRowsB z.2 &&
    decide (l.Coprime r ∧ l*r=B ∧ c*c < B ∧ B ≤ (c+1)*(c+1) ∧ V ≤ DivisorCertificate.exactBySweep c z.1 z.2)

private def strict_bound (B V : ℕ) (xs : List (ℕ×ℕ)) (run : smallStrict B V xs=true) : V ≤ S1 B := by
  simp only [smallStrict,Bool.and_eq_true,decide_eq_true_eq] at run
  obtain ⟨⟨left,right⟩,cop,eq,lo,hi,score⟩ := run
  exact score.trans_eq (DivisorCertificate.sweep_strict _ _ _ _ left right cop eq lo hi)

private def bandCheck (lo hi B V : ℕ) (rows : List (ℕ×ℕ)) : Bool :=
  smallStrict B V rows && decide (2 ≤ lo ∧ 0 < B ∧ B < lo*lo) && primeStages lo hi V 222 smallScanPrimes 1 1 []

private def verified_band {lo hi : ℕ} (B V : ℕ) (rows : List (ℕ×ℕ))
    (h : bandCheck lo hi B V rows=true) : Covered_DivInitialRange lo hi := by
  simp only [bandCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨score,start,pos,prior⟩,tested⟩ := h
  exact checked_interval lo hi B V start pos prior (strict_bound _ _ _ score) (small_scan_check _ _ _ tested)

private def merge_bands {lo cut hi : ℕ} (a : Covered_DivInitialRange lo cut) (b : Covered_DivInitialRange (cut+1) hi) : Covered_DivInitialRange lo hi :=
  join_intervals _ _ _ a b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand00 : Covered_DivInitialRange 62 83 :=
  verified_band 3780 504 [(2,2),(3,3),(5,1),(7,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand01 : Covered_DivInitialRange 84 119 :=
  verified_band 6720 753 [(2,6),(3,1),(5,1),(7,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand02 : Covered_DivInitialRange 120 167 :=
  verified_band 13860 1352 [(2,2),(3,2),(5,1),(7,1),(11,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand03 : Covered_DivInitialRange 168 209 :=
  verified_band 27720 2477 [(2,3),(3,2),(5,1),(7,1),(11,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand04 : Covered_DivInitialRange 210 329 :=
  verified_band 43680 3013 [(2,5),(3,1),(5,1),(7,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand05 : Covered_DivInitialRange 330 419 :=
  verified_band 98280 5837 [(2,3),(3,3),(5,1),(7,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand06 : Covered_DivInitialRange 420 629 :=
  verified_band 166320 9400 [(2,4),(3,3),(5,1),(7,1),(11,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand07 : Covered_DivInitialRange 630 839 :=
  verified_band 393120 16529 [(2,5),(3,3),(5,1),(7,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand08 : Covered_DivInitialRange 840 1259 :=
  verified_band 665280 24620 [(2,6),(3,3),(5,1),(7,1),(11,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand09 : Covered_DivInitialRange 1260 1679 :=
  verified_band 1441440 45819 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand10 : Covered_DivInitialRange 1680 2309 :=
  verified_band 2162160 61325 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand11 : Covered_DivInitialRange 2310 2785 :=
  verified_band 5266800 101572 [(2,4),(3,2),(5,2),(7,1),(11,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand12 : Covered_DivInitialRange 2786 3359 :=
  verified_band 7207200 144429 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand13 : Covered_DivInitialRange 3360 4619 :=
  verified_band 10810800 193948 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand14 : Covered_DivInitialRange 4620 5657 :=
  verified_band 20540520 273632 [(2,3),(3,3),(5,1),(7,1),(11,1),(13,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand15 : Covered_DivInitialRange 5658 6929 :=
  verified_band 31600800 380117 [(2,5),(3,3),(5,2),(7,1),(11,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand16 : Covered_DivInitialRange 6930 9239 :=
  verified_band 43243200 518686 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand17 : Covered_DivInitialRange 9240 11316 :=
  verified_band 82162080 793434 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand18 : Covered_DivInitialRange 11317 13859 :=
  verified_band 122522400 1081317 [(2,5),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand19 : Covered_DivInitialRange 13860 17397 :=
  verified_band 183783600 1455286 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand20 : Covered_DivInitialRange 17398 21839 :=
  verified_band 294053760 1928388 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand21 : Covered_DivInitialRange 21840 26748 :=
  verified_band 465585120 2701364 [(2,5),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand22 : Covered_DivInitialRange 26749 32759 :=
  verified_band 698377680 3635208 [(2,4),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand23 : Covered_DivInitialRange 32760 36678 :=
  verified_band 1029188160 4561138 [(2,6),(3,3),(5,1),(7,2),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand24 : Covered_DivInitialRange 36679 41066 :=
  verified_band 1286485200 5443382 [(2,4),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand25 : Covered_DivInitialRange 41067 51479 :=
  verified_band 1643241600 6524970 [(2,7),(3,3),(5,2),(7,1),(11,1),(13,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand26 : Covered_DivInitialRange 51480 65429 :=
  verified_band 2572970400 9088010 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand27 : Covered_DivInitialRange 65430 73763 :=
  verified_band 4227022800 12758540 [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand28 : Covered_DivInitialRange 73764 83159 :=
  verified_band 5145940800 14721294 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand29 : Covered_DivInitialRange 83160 99945 :=
  verified_band 6763236480 16898428 [(2,7),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand30 : Covered_DivInitialRange 99946 120119 :=
  verified_band 9777287520 22748801 [(2,5),(3,3),(5,1),(7,2),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand31 : Covered_DivInitialRange 120120 147115 :=
  verified_band 13967553600 31799301 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand32 : Covered_DivInitialRange 147116 180179 :=
  verified_band 20951330400 41175713 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand33 : Covered_DivInitialRange 180180 206559 :=
  verified_band 32125373280 53414414 [(2,5),(3,3),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand34 : Covered_DivInitialRange 206560 236802 :=
  verified_band 41902660800 66831165 [(2,6),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand35 : Covered_DivInitialRange 236803 271473 :=
  verified_band 55870214400 78322424 [(2,8),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand36 : Covered_DivInitialRange 271474 311219 :=
  verified_band 73329656400 92867398 [(2,4),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand37 : Covered_DivInitialRange 311220 345231 :=
  verified_band 96376119840 112775678 [(2,5),(3,4),(5,1),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand38 : Covered_DivInitialRange 345232 382960 :=
  verified_band 107084577600 124849323 [(2,6),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand39 : Covered_DivInitialRange 382961 424813 :=
  verified_band 139675536000 143332611 [(2,7),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand40 : Covered_DivInitialRange 424814 471239 :=
  verified_band 160626866400 173598081 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand41 : Covered_DivInitialRange 471240 524050 :=
  verified_band 214169155200 198374861 [(2,7),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand42 : Covered_DivInitialRange 524051 582779 :=
  verified_band 240940299600 218842138 [(2,4),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand43 : Covered_DivInitialRange 582780 648089 :=
  verified_band 321253732800 282338322 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand44 : Covered_DivInitialRange 648090 720719 :=
  verified_band 419026608000 302517701 [(2,7),(3,4),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand45 : Covered_DivInitialRange 720720 826240 :=
  verified_band 481880599200 366930556 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand46 : Covered_DivInitialRange 826241 947211 :=
  verified_band 642507465600 449398743 [(2,7),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand47 : Covered_DivInitialRange 947212 1085893 :=
  verified_band 879955876800 510133911 [(2,6),(3,5),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand48 : Covered_DivInitialRange 1085894 1244879 :=
  verified_band 1124388064800 660981069 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand49 : Covered_DivInitialRange 1244880 1408839 :=
  verified_band 1499184086400 754542262 [(2,7),(3,2),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand50 : Covered_DivInitialRange 1408840 1498748 :=
  verified_band 1927522396800 950045496 [(2,7),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand51 : Covered_DivInitialRange 1498749 1594394 :=
  verified_band 1927522396800 950045496 [(2,7),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand52 : Covered_DivInitialRange 1594395 1696144 :=
  verified_band 2248776129600 1075498332 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand53 : Covered_DivInitialRange 1696145 1804388 :=
  verified_band 2810970162000 1127616213 [(2,4),(3,3),(5,3),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand54 : Covered_DivInitialRange 1804389 1919539 :=
  verified_band 3212537328000 1287496997 [(2,7),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand55 : Covered_DivInitialRange 1919540 2042039 :=
  verified_band 3373164194400 1397616148 [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand56 : Covered_DivInitialRange 2042040 2259888 :=
  verified_band 3855044793600 1485638965 [(2,8),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand57 : Covered_DivInitialRange 2259889 2500977 :=
  verified_band 4658179125600 1738774045 [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand58 : Covered_DivInitialRange 2500978 2767786 :=
  verified_band 6210905500800 1984020529 [(2,7),(3,2),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand59 : Covered_DivInitialRange 2767787 3063059 :=
  verified_band 6746328388800 2276515615 [(2,6),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand60 : Covered_DivInitialRange 3063060 3329462 :=
  verified_band 9316358251200 2832578167 [(2,6),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand61 : Covered_DivInitialRange 3329463 3619034 :=
  verified_band 10869084626400 2919791783 [(2,5),(3,2),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand62 : Covered_DivInitialRange 3619035 3933791 :=
  verified_band 12850149312000 3104062176 [(2,9),(3,3),(5,3),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand63 : Covered_DivInitialRange 3933792 4275923 :=
  verified_band 13974537376800 3680199692 [(2,5),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand64 : Covered_DivInitialRange 4275924 4647811 :=
  verified_band 17990209036800 4131533399 [(2,9),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand65 : Covered_DivInitialRange 4647812 5052044 :=
  verified_band 20238985166400 4607165130 [(2,6),(3,5),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand66 : Covered_DivInitialRange 5052045 5491434 :=
  verified_band 24736537425600 5044053371 [(2,6),(3,3),(5,2),(7,2),(11,2),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand67 : Covered_DivInitialRange 5491435 5969039 :=
  verified_band 27949074753600 5998908494 [(2,6),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand68 : Covered_DivInitialRange 5969040 6366729 :=
  verified_band 32607253879200 6639893441 [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand69 : Covered_DivInitialRange 6366730 6790916 :=
  verified_band 40477970332800 7345714985 [(2,7),(3,5),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand70 : Covered_DivInitialRange 6790917 7243364 :=
  verified_band 44975522592000 7711985592 [(2,8),(3,3),(5,3),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand71 : Covered_DivInitialRange 7243365 7725956 :=
  verified_band 48910880818800 8380014567 [(2,4),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand72 : Covered_DivInitialRange 7725957 8240701 :=
  verified_band 55898149507200 9564439113 [(2,7),(3,4),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand73 : Covered_DivInitialRange 8240702 8789742 :=
  verified_band 65214507758400 10830649279 [(2,6),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand74 : Covered_DivInitialRange 8789743 9375362 :=
  verified_band 74530866009600 10888652815 [(2,9),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private def initialBand75 : Covered_DivInitialRange 9375363 10000000 :=
  verified_band 83847224260800 12147645571 [(2,6),(3,5),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1)] (by decide +kernel)

private def all_small_bands : Covered_DivInitialRange 62 10000000 := (merge_bands (merge_bands (merge_bands (merge_bands (merge_bands (merge_bands initialBand00 initialBand01) (merge_bands initialBand02 initialBand03)) (merge_bands (merge_bands initialBand04 initialBand05) (merge_bands initialBand06 (merge_bands initialBand07 initialBand08)))) (merge_bands (merge_bands (merge_bands initialBand09 initialBand10) (merge_bands initialBand11 (merge_bands initialBand12 initialBand13))) (merge_bands (merge_bands initialBand14 initialBand15) (merge_bands initialBand16 (merge_bands initialBand17 initialBand18))))) (merge_bands (merge_bands (merge_bands (merge_bands initialBand19 initialBand20) (merge_bands initialBand21 initialBand22)) (merge_bands (merge_bands initialBand23 initialBand24) (merge_bands initialBand25 (merge_bands initialBand26 initialBand27)))) (merge_bands (merge_bands (merge_bands initialBand28 initialBand29) (merge_bands initialBand30 (merge_bands initialBand31 initialBand32))) (merge_bands (merge_bands initialBand33 initialBand34) (merge_bands initialBand35 (merge_bands initialBand36 initialBand37)))))) (merge_bands (merge_bands (merge_bands (merge_bands (merge_bands initialBand38 initialBand39) (merge_bands initialBand40 initialBand41)) (merge_bands (merge_bands initialBand42 initialBand43) (merge_bands initialBand44 (merge_bands initialBand45 initialBand46)))) (merge_bands (merge_bands (merge_bands initialBand47 initialBand48) (merge_bands initialBand49 (merge_bands initialBand50 initialBand51))) (merge_bands (merge_bands initialBand52 initialBand53) (merge_bands initialBand54 (merge_bands initialBand55 initialBand56))))) (merge_bands (merge_bands (merge_bands (merge_bands initialBand57 initialBand58) (merge_bands initialBand59 initialBand60)) (merge_bands (merge_bands initialBand61 initialBand62) (merge_bands initialBand63 (merge_bands initialBand64 initialBand65)))) (merge_bands (merge_bands (merge_bands initialBand66 initialBand67) (merge_bands initialBand68 (merge_bands initialBand69 initialBand70))) (merge_bands (merge_bands initialBand71 initialBand72) (merge_bands initialBand73 (merge_bands initialBand74 initialBand75)))))))
end FiniteDivisors

namespace DivisorCertificate
def small_range_witness (k : ℕ) (lo : 62 ≤ k) (hi : k ≤ 10000000) :
    ∃ B : ℕ, 1 ≤ B ∧ B < k*k ∧ S2 (k*k) ≤ S1 B :=
  FiniteDivisors.all_small_bands k lo hi
end DivisorCertificate
end

section
namespace DivisorCertificate

private def concentration_inside (pre es : List ℕ) (a b : ℕ) (h : a≤b) :
    concentration (pre ++ b::es) ≤ concentration (pre ++ a::es) := by
  have left : (pre ++ b::es).Perm (b::pre++es) := List.perm_middle
  have right : (pre ++ a::es).Perm (a::pre++es) := List.perm_middle
  rw [concentration_perm left,concentration_perm right]
  exact concentration_head a b h (pre++es)

def concentration_mono {a b : List ℕ} (low : List.Forall₂ (·≤·) a b) (pre : List ℕ) :
    concentration (pre++b) ≤ concentration (pre++a) := by
  induction low generalizing pre with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    have fixed : concentration (pre++y::ys) ≤ concentration (pre++y::xs) := by
      simpa only [List.append_assoc,List.singleton_append] using ih (pre++[y])
    exact fixed.trans (concentration_inside pre xs x y h)

private def embedding_upper {n m : ℕ} (le : n ≤ m) (f : Fin n ↪o Fin m) (i : Fin n) :
    (f i).val ≤ m-n+i.val := by
  have growth (r : ℕ) (fit : i.val+r<n) : (f i).val+r ≤ (f ⟨i.val+r,fit⟩).val := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hr : i.val+r<n := by omega
      have step := f.strictMono (show (⟨i.val+r,hr⟩ : Fin n) < ⟨i.val+(r+1),fit⟩ by
        change i.val+r < i.val+(r+1); omega)
      have prev := ih hr
      change (f ⟨i.val+r,hr⟩).val < (f ⟨i.val+(r+1),fit⟩).val at step
      omega
  have cap : i.val+(n-1-i.val)<n := by omega
  have atEnd := growth (n-1-i.val) cap
  have endlt := (f ⟨i.val+(n-1-i.val),cap⟩).isLt
  omega

def suffix_dominated {sub whole : List ℕ} (keep : sub.Sublist whole) (desc : whole.Pairwise (·≥·)) :
    List.Forall₂ (·≤·) (whole.drop (whole.length-sub.length)) sub := by
  have le := keep.length_le
  obtain ⟨f,same⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp keep
  apply List.forall₂_iff_get.mpr
  constructor
  · simp only [List.length_drop]; omega
  · intro i il ir
    let pos : Fin sub.length := ⟨i,ir⟩
    let last : Fin whole.length := ⟨whole.length-sub.length+i,by omega⟩
    have b := embedding_upper le f pos
    have comp := desc.rel_get_of_le (show f pos ≤ last from b)
    calc
      (whole.drop (whole.length-sub.length)).get ⟨i,il⟩ = whole.get last := by
        simp only [List.get_eq_getElem,List.getElem_drop,last]
      _ ≤ whole.get (f pos) := comp
      _ = sub.get ⟨i,ir⟩ := (same pos).symm

/-- Any group of a given number of exponents has relative middle
    coefficient at most that of the same number of smallest exponents. -/
def concentration_subset {group sorted : List ℕ} (selection : group.Subperm sorted)
    (desc : sorted.SortedGE) : concentration group ≤ concentration (sorted.drop (sorted.length-group.length)) := by
  let g := group.mergeSort (·≥·)
  have perm : g.Perm group := List.mergeSort_perm _ _
  have sub : g.Subperm sorted := perm.subperm.trans selection
  have ss : g.Sublist sorted := List.sublist_of_subperm_of_sortedGE sub (List.sortedGE_mergeSort (l:=group)) desc
  have step := concentration_mono (suffix_dominated ss desc.pairwise) []
  simpa only [List.nil_append,perm.length_eq,concentration_perm perm] using step

end DivisorCertificate
end

section
namespace DivisorCertificate

/-- Pair the bases with the exponents in order. -/
def zipPowers : List ℕ → List ℕ → ℕ
  | p::ps,e::es => p^e * zipPowers ps es
  | _,_ => 1

private def exchange (p q e f : ℕ) (pq : p ≤ q) (ef : e ≤ f) :
    p^f*q^e ≤ p^e*q^f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ef
  have mono := Nat.mul_le_mul_left (p^e*q^e) (Nat.pow_le_pow_left pq j)
  rw [pow_add,pow_add]
  nlinarith only [mono]

private def insert_minimum (p e : ℕ) (ps es : List ℕ) (same : ps.length=es.length)
    (ordered : (p::ps).Pairwise (·≤·)) :
    zipPowers (p::ps) (es.orderedInsert (·≥·) e) ≤ p^e*zipPowers ps es := by
  induction es generalizing p ps with
  | nil => have : ps=[] := List.length_eq_zero_iff.mp (by omega); subst ps; rfl
  | cons f es ih =>
    cases ps with
    | nil => simp at same
    | cons q qs =>
      have ns : qs.length=es.length := by simpa using same
      have tail := (List.pairwise_cons.mp ordered).2
      have pq := (List.pairwise_cons.mp ordered).1 q (by simp)
      by_cases large : f≤e
      · rw [List.orderedInsert_cons,if_pos large]
        rfl
      · rw [List.orderedInsert_cons,if_neg large]
        change p^f*zipPowers (q::qs) (es.orderedInsert (·≥·) e) ≤ p^e*(q^f*zipPowers qs es)
        have first := Nat.mul_le_mul_left (p^f) (ih q qs ns tail)
        have second := Nat.mul_le_mul_right (zipPowers qs es) (exchange p q e f pq (by omega))
        nlinarith only [first,second]

/-- Among assignments of a fixed exponent profile to increasing bases,
    the least product puts the largest exponents first. -/
def sorted_minimum (ps es : List ℕ) (same : ps.length=es.length)
    (ordered : ps.Pairwise (·≤·)) :
    zipPowers ps (es.insertionSort (·≥·)) ≤ zipPowers ps es := by
  induction es generalizing ps with
  | nil => rfl
  | cons e es ih =>
    cases ps with
    | nil => simp at same
    | cons p ps =>
      have ns : ps.length=es.length := by simpa using same
      have first := insert_minimum p e ps (es.insertionSort (·≥·)) (by simpa using ns) ordered
      exact first.trans (Nat.mul_le_mul_left _ (ih ps ns (List.pairwise_cons.mp ordered).2))

def zip_base_mono {as bs : List ℕ} (below : List.Forall₂ (·≤·) as bs) (es : List ℕ) :
    zipPowers as es ≤ zipPowers bs es := by
  induction below generalizing es with
  | nil => rfl
  | cons h _ ih =>
    cases es with
    | nil => rfl
    | cons e es => exact Nat.mul_le_mul (Nat.pow_le_pow_left h e) (ih es)

/-- Each member of an increasing list of distinct primes is bounded below
    by the prime at its position in the complete list. -/
def indices_below (ps : List ℕ) (ordered : ps.Pairwise (·<·))
    (hp : ∀ p∈ps,p.Prime) (i : ℕ) (before : ∀ p∈ps,i ≤ Nat.count Nat.Prime p) :
    List.Forall₂ (·≤·) ((List.range' i ps.length).map (Nat.nth Nat.Prime)) ps := by
  have strict := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    have pm : p∈p::ps := by simp
    have atP := Nat.nth_count (hp p pm)
    simp only [List.length_cons,List.range'_succ,List.map_cons]
    apply List.Forall₂.cons
    · exact (strict.monotone (before p pm)).trans_eq atP
    · apply ih (List.pairwise_cons.mp ordered).2 (fun a ha => hp a (List.mem_cons_of_mem p ha))
      intro a ha
      have atA := Nat.nth_count (hp a (List.mem_cons_of_mem p ha))
      have small := (List.pairwise_cons.mp ordered).1 a ha
      have lt := strict.lt_iff_lt.mp (show Nat.nth Nat.Prime (Nat.count Nat.Prime p) <
          Nat.nth Nat.Prime (Nat.count Nat.Prime a) by rwa [atP,atA])
      have ip := before p pm
      omega

def profile_minimum (ps es : List ℕ) (eq : ps.length=es.length)
    (ordered : ps.Pairwise (·<·)) (hp : ∀ p∈ps,p.Prime) :
    zipPowers ((List.range' 0 ps.length).map (Nat.nth Nat.Prime)) (es.insertionSort (·≥·)) ≤
      zipPowers ps es := by
  exact (zip_base_mono (indices_below ps ordered hp 0 (fun _ _ => Nat.zero_le _)) _).trans
    (sorted_minimum ps es eq (ordered.imp (fun h => h.le)))

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def factor_product_list (xs : List (ℕ×ℕ)) : factorProduct xs=(xs.map (fun z => z.1^z.2)).prod := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    simp only [factorProduct,List.map_cons,List.prod_cons,ih,Nat.mul_comm (p^e)]

def factor_product_append (xs ys : List (ℕ×ℕ)) :
    factorProduct (xs++ys)=factorProduct xs*factorProduct ys := by
  simp only [factor_product_list,List.map_append,List.prod_append]

def product_missing (p : ℕ) (hp : p.Prime) (xs : List (ℕ×ℕ))
    (pr : ∀ z∈xs,z.1.Prime) (missing : p∉xs.map Prod.fst) : p.Coprime (factorProduct xs) := by
  induction xs with
  | nil => simp [factorProduct]
  | cons row xs ih =>
    obtain ⟨q,e⟩ := row
    have pq : p≠q := fun h => missing (by simp [h])
    have qq := pr (q,e) (by simp)
    have tail := ih (fun z hz => pr z (List.mem_cons_of_mem _ hz)) (by simpa [pq] using missing)
    exact tail.mul_right (((Nat.coprime_primes hp qq).mpr pq).pow_right e)

def factors_of_distinct (xs : List (ℕ×ℕ)) (pr : ∀ z∈xs,z.1.Prime)
    (distinct : (xs.map Prod.fst).Nodup) : primeFactors xs := by
  induction xs with
  | nil => trivial
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    have hp := pr (p,e) (by simp)
    have rest (z) (h : z∈xs) := pr z (List.mem_cons_of_mem (p,e) h)
    exact ⟨hp,(product_missing p hp xs rest absent).symm.pow_right e,ih rest nd⟩

def coprime_groups (xs ys : List (ℕ×ℕ)) (pr : ∀ z∈xs++ys,z.1.Prime)
    (distinct : ((xs++ys).map Prod.fst).Nodup) : (factorProduct xs).Coprime (factorProduct ys) := by
  induction xs with
  | nil => simp [factorProduct]
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp distinct
    have hp := pr (p,e) (by simp)
    have tail := ih (fun z h => pr z (by simpa only [List.cons_append] using List.mem_cons_of_mem (p,e) h)) nd
    have others (z : ℕ×ℕ) (hz : z∈ys) := pr z (by simp [hz])
    have neq : p∉ys.map Prod.fst := fun h => absent (by simp [h])
    exact tail.mul_left ((product_missing p hp ys others neq).pow_left e)

def naturalRows (k : ℕ) : List (ℕ×ℕ) :=
  k.primeFactors.sort.map (fun p => (p,k.factorization p))

def natural_primes {k : ℕ} {z : ℕ×ℕ} (mem : z∈naturalRows k) :
    z.1.Prime ∧ 0 < z.2 := by
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  have inSet : p∈k.primeFactors := by simpa using h
  exact ⟨Nat.prime_of_mem_primeFactors inSet,Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp inSet)⟩

def natural_bases (k : ℕ) : (naturalRows k).map Prod.fst=k.primeFactors.sort := by
  simp [naturalRows,List.map_map,Function.comp_def]

def natural_ordered (k : ℕ) : ((naturalRows k).map Prod.fst).Pairwise (·<·) := by
  rw [natural_bases]
  exact k.primeFactors.sortedLT_sort.pairwise

def natural_nodup (k : ℕ) : ((naturalRows k).map Prod.fst).Nodup := by
  rw [natural_bases]
  exact Finset.sort_nodup _ _

def natural_valid (k : ℕ) : primeFactors (naturalRows k) :=
  factors_of_distinct _ (fun _ h => (natural_primes h).1) (natural_nodup k)

def natural_product (k : ℕ) (hk : k≠0) : factorProduct (naturalRows k)=k := by
  rw [factor_product_list]
  simp only [naturalRows,List.map_map,Function.comp_def]
  rw [←List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hk).symm

def zip_as_product (xs : List (ℕ×ℕ)) :
    zipPowers (xs.map Prod.fst) (xs.map Prod.snd) = factorProduct xs := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    simp only [List.map_cons,zipPowers,factorProduct,ih,Nat.mul_comm (p^e)]

def profile (k : ℕ) := ((naturalRows k).map Prod.snd).insertionSort (·≥·)

def natural_minimum (k : ℕ) (hk : k≠0) :
    zipPowers ((List.range' 0 (naturalRows k).length).map (Nat.nth Nat.Prime)) (profile k) ≤ k := by
  have pr (p : ℕ) (h : p∈(naturalRows k).map Prod.fst) : p.Prime := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (natural_primes hz).1
  have bound := profile_minimum ((naturalRows k).map Prod.fst) ((naturalRows k).map Prod.snd)
    (by simp) (natural_ordered k) pr
  simpa only [List.length_map,zip_as_product,natural_product k hk,profile] using bound

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def count_append (xs ys : List ℕ) : squareCount (xs++ys)=squareCount xs*squareCount ys := by
  simp only [squareCount,List.map_append,List.prod_append]

def ordered_count_width (outer inner sorted : List ℕ) (all : sorted.Perm (outer++inner))
    (desc : sorted.SortedGE) :
    squareCount outer*squareWidth inner ≤
      squareCount (sorted.take outer.length)*squareWidth (sorted.drop outer.length) := by
  let a := sorted.take outer.length
  let b := sorted.drop outer.length
  have sel : inner.Subperm sorted := (List.sublist_append_right outer inner).subperm.trans all.symm.subperm
  have len : sorted.length=outer.length+inner.length := by simpa using all.length_eq
  have norm := concentration_subset sel desc
  rw [show sorted.length-inner.length=outer.length by omega] at norm
  have rat := (div_le_div_iff₀ (by exact_mod_cast count_pos inner : (0:ℚ)<squareCount inner)
    (by exact_mod_cast count_pos b : (0:ℚ)<squareCount b)).mp norm
  have diff : squareWidth inner*squareCount b ≤ squareWidth b*squareCount inner := by exact_mod_cast rat
  have sizes : squareCount outer*squareCount inner=squareCount a*squareCount b := by
    rw [←count_append,←count_append,←count_perm all]
    dsimp only [a,b]
    rw [List.take_append_drop]
  have weighted := Nat.mul_le_mul_left (squareCount outer) diff
  have same := congrArg (·*squareWidth b) sizes
  exact Nat.le_of_mul_le_mul_right (show
    (squareCount outer*squareWidth inner)*squareCount b ≤
    (squareCount a*squareWidth b)*squareCount b by nlinarith only [weighted,same]) (count_pos b)

private def prime_after (k j : ℕ) (f : ℕ×ℕ) (mem : f∈(naturalRows k).drop j) :
    Nat.nth Nat.Prime j ≤ f.1 := by
  let rows := naturalRows k
  let ps := rows.map Prod.fst
  have hp (p : ℕ) (h : p∈ps) : p.Prime := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (natural_primes hz).1
  have bounds := indices_below ps (natural_ordered k) hp 0 (fun _ _ => Nat.zero_le _)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have inside : j+i<rows.length := by
    rw [List.length_drop] at hi
    dsimp only [rows]; omega
  have h₁ : j+i < ((List.range' 0 ps.length).map (Nat.nth Nat.Prime)).length := by simpa [ps] using inside
  have h₂ : j+i < ps.length := by simpa [ps] using inside
  have bound := bounds.get h₁ h₂
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range',zero_add,one_mul,ps] at bound
  have strict := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [←eq,List.getElem_drop]
  exact (strict.monotone (show j≤j+i by omega)).trans bound

/-- The exponent-profile bound for the inclusive divisor sum. The exponent
    list is sorted by size, independently of the order of the prime bases. -/
def profile_upper (k : ℕ) (hk : 0 < k) (j : ℕ) (fit : j < (profile k).length) :
    let q := Nat.nth Nat.Prime j
    2*(q-1)*S2 (k*k) ≤ k*((q-1)+(q+1)*squareCount ((profile k).take j)*squareWidth ((profile k).drop j)) := by
  let rows := naturalRows k
  let l := rows.take j
  let r := rows.drop j
  let q := Nat.nth Nat.Prime j
  have pair : l++r=rows := List.take_append_drop _ _
  have all : (profile k).Perm ((l.map Prod.snd)++(r.map Prod.snd)) := by
    rw [←List.map_append,pair]
    exact List.perm_insertionSort _ _
  have desc : (profile k).SortedGE := List.sortedGE_insertionSort
  have count := ordered_count_width _ _ _ all desc
  have size : (profile k).length=rows.length := by
    simpa only [profile,rows,List.length_map] using (List.perm_insertionSort (·≥·) (rows.map Prod.snd)).length_eq
  have len : (l.map Prod.snd).length=j := by simp only [l,List.length_map,List.length_take]; omega
  rw [len] at count
  have primes (f : ℕ×ℕ) (h : f∈l++r) : f.1.Prime := (natural_primes (pair ▸ h)).1
  have nd : ((l++r).map Prod.fst).Nodup := pair ▸ natural_nodup k
  have vl : primeFactors l := factors_of_distinct l (fun _ h => primes _ (List.mem_append_left _ h))
    (by rw [List.map_append] at nd; exact (List.nodup_append.mp nd).1)
  have vr : primeFactors r := factors_of_distinct r (fun _ h => primes _ (List.mem_append_right _ h))
    (by rw [List.map_append] at nd; exact (List.nodup_append.mp nd).2.1)
  have prod : k=factorProduct l*factorProduct r := by
    rw [←factor_product_append,pair]; exact (natural_product k hk.ne').symm
  have bound := inclusive_chain_bound (factorProduct l) q r (Nat.prime_nth_prime j).one_lt.le
    (prime_after k j) vr (coprime_groups l r primes nd) k hk prod
  rw [square_factor_count l vl] at bound
  have u := Nat.mul_le_mul_left (q+1) count
  have hi := Nat.mul_le_mul_left k (Nat.add_le_add_left u (q-1))
  apply bound.trans
  simpa only [Nat.mul_assoc] using hi

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def allRanks : List ℕ → List ℕ
  | [] => [0]
  | e::es => (allRanks es).flatMap (fun i => (List.range (e+1)).map (i+·))

private def tally_combine {α β : Type*} (xs : List α) (g : α→List β) (f : β→ℕ) :
    tally (xs.flatMap g) f=tally xs (fun a => tally (g a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simpa only [tally,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      using congrArg (fun n => tally (g a) f+n) ih

private def rank_recur (e : ℕ) (es : List ℕ) (f : ℕ→ℕ) :
    tally (allRanks (e::es)) f = tally (allRanks es) (fun i => ∑ j∈range (e+1),f (i+j)) := by
  rw [allRanks,tally_combine]
  apply tally_congr
  intro i
  simpa only [tally,List.map_map,Function.comp_def,List.toFinset_range] using
    (List.sum_toFinset (fun j => f (i+j)) List.nodup_range).symm

def ranks_grid (es : List ℕ) (f : ℕ→ℕ) :
    tally (allRanks es) (fun n => f (2^n)) = divisorGrid (es.map (fun e => (2,e))) f := by
  induction es generalizing f with
  | nil => simp [tally,allRanks,divisorGrid]
  | cons e es ih =>
    rw [rank_recur]
    simpa only [pow_add,List.map_cons,divisorGrid] using
      ih (fun a => ∑ j∈range (e+1),f (a*2^j))

def rankCode (R : ℕ) : List ℕ → ℕ
  | [] => 1
  | e::es => geom R e*rankCode R es

private def geometric_total (R e : ℕ) : geom R e = ∑ j∈range (e+1), R^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom,ih,Finset.sum_range_succ' (fun j => R^j) (e+1),Finset.mul_sum]
    simp only [pow_zero,pow_succ']
    omega

def encode_rank (R : ℕ) (es : List ℕ) :
    tally (allRanks es) (fun i => R^i)=rankCode R es := by
  induction es with
  | nil => simp [tally,allRanks,rankCode]
  | cons e es ih =>
    rw [rank_recur,rankCode,←ih,←tally_mul]
    apply tally_congr
    intro i
    rw [geometric_total,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add,Nat.mul_comm]

private def rank_total (es : List ℕ) :
    tally (allRanks es) (fun _ => 1)=(es.map (·+1)).prod := by
  have code : rankCode 1 es=(es.map (·+1)).prod := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [rankCode,geometric_total,ih]
  simpa only [one_pow] using (encode_rank 1 es).trans code

def cumulative (R value c : ℕ) := (value % R^(c+1))%(R-1)

def cumulative_rank (R : ℕ) (es : List ℕ) (c : ℕ) (room : (es.map (·+1)).prod<R-1) :
    cumulative R (rankCode R es) c = tally (allRanks es) (fun i => if i≤c then 1 else 0) := by
  let u := (allRanks es).map (fun i => (i,1))
  have mass : tally u Prod.snd < R-1 := by
    simpa only [u,tally,List.map_map,Function.comp_def] using (rank_total es).trans_lt room
  have enc : tally u (fun z => z.2*R^z.1)=rankCode R es := by
    simpa only [u,tally,List.map_map,Function.comp_def,one_mul] using encode_rank R es
  rw [cumulative,←enc,extract_digits u R c mass]
  simp only [u,tally,List.map_map,Function.comp_def]

private def tally_add {α : Type*} (u : List α) (f g : α→ℕ) :
    tally u (fun a => f a+g a)=tally u f+tally u g := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change f a+g a+tally u _=(f a+tally u f)+(g a+tally u g)
    rw [ih]
    omega

private def point_from_cumulative (u : List ℕ) (c : ℕ) :
    tally u (fun i => if i=c then 1 else 0) =
      tally u (fun i => if i≤c then 1 else 0) -
        (if c=0 then 0 else tally u (fun i => if i≤c-1 then 1 else 0)) := by
  cases c with
  | zero => simp
  | succ c =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    have equal := tally_congr u (fun i => (if i=c+1 then 1 else 0)+(if i≤c then 1 else 0))
      (fun i => if i≤c+1 then 1 else 0) (fun i => by split_ifs <;> omega)
    rw [tally_add] at equal
    omega

def computedWidth (es : List ℕ) :=
  let R := squareCount es+2
  let code := rankCode R (es.map (2*·))
  let c := es.sum
  cumulative R code c - (if c=0 then 0 else cumulative R code (c-1))

def computed_width_eq (es : List ℕ) : computedWidth es=squareWidth es := by
  let ds := es.map (2*·)
  let R := squareCount es+2
  have room : (ds.map (·+1)).prod<R-1 := by
    simp [ds,R,squareCount,List.map_map,Function.comp_def]
  have twice (l : List ℕ) : (l.map (2*·)).sum=2*l.sum := by
    induction l with
    | nil => rfl
    | cons a es ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  have w := width_as_rank ds es.sum (twice es)
  have poly := ranks_grid ds (fun x => if x=2^es.sum then 1 else 0)
  have eql (a b : ℕ) : (2:ℕ)^a=2^b ↔ a=b := (Nat.pow_right_injective (by decide : 2≤2)).eq_iff
  simp only [eql] at poly
  change cumulative R (rankCode R ds) es.sum - (if es.sum=0 then 0 else cumulative R (rankCode R ds) (es.sum-1)) = _
  rw [cumulative_rank R ds _ room,cumulative_rank R ds _ room,←point_from_cumulative,poly]
  exact w.symm

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def firstPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

def primeAt (i : ℕ) : ℕ := firstPrimes.getD i 2

private def prime_index_cert (p i : ℕ) (prime : p.Prime) (count : Nat.count Nat.Prime p=i) :
    primeAt i=p → Nat.nth Nat.Prime i=primeAt i := by
  intro value
  rw [value,←count]
  exact Nat.nth_count prime

def index_table (i : ℕ) (hi : i<20) : Nat.nth Nat.Prime i = primeAt i := by
  interval_cases i
  · exact prime_index_cert 2 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 3 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 5 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 7 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 11 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 13 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 17 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 19 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 23 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 29 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 31 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 37 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 41 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 43 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 47 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 53 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 59 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 61 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 67 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact prime_index_cert 71 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

def profileCuts (value : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,_,[] => false
  | i,earlierCount,e::es =>
    let p := primeAt i
    decide ((p-1)+(p+1)*earlierCount*computedWidth (e::es) ≤ 2*(p-1)*value) ||
      profileCuts value (i+1) (earlierCount*(2*e+1)) es

private def find_cut (value i m : ℕ) (es : List ℕ) (h : profileCuts value i m es=true) :
    ∃ a e b, es=a++e::b ∧
      let p := primeAt (i+a.length)
      (p-1)+(p+1)*(m*squareCount a)*squareWidth (e::b) ≤ 2*(p-1)*value := by
  induction es generalizing i m with
  | nil => simp [profileCuts] at h
  | cons e es ih =>
    simp only [profileCuts,Bool.or_eq_true,decide_eq_true_eq,computed_width_eq] at h
    rcases h with leaf | more
    · exact ⟨[],e,es,rfl,by simpa [squareCount] using leaf⟩
    · obtain ⟨a,f,b,eq,cut⟩ := ih (i+1) (m*(2*e+1)) more
      refine ⟨e::a,f,b,by simp [eq],?_⟩
      simpa only [List.length_cons,show i+(a.length+1)=i+1+a.length by omega,count_cons,
        Nat.mul_assoc] using cut

def profilePass (es : List ℕ) (value : ℕ) : Bool :=
  decide (squareCount es+1 ≤ 2*value) || profileCuts value 0 1 es

def count_profile (k : ℕ) (hk : 0 < k) : (k*k).divisors.card=squareCount (profile k) := by
  have pc := square_factor_count (naturalRows k) (natural_valid k)
  rw [natural_product k hk.ne',pow_two] at pc
  apply pc.trans
  exact (count_perm (List.perm_insertionSort (·≥·) ((naturalRows k).map Prod.snd))).symm

def profile_pass_sound (k value : ℕ) (hk : 0 < k) (short : (profile k).length≤20)
    (h : profilePass (profile k) value=true) : S2 (k*k) ≤ value*k := by
  simp only [profilePass,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with tau | cuts
  · have up := DivBank.square_upper k hk
    rw [count_profile k hk] at up
    have big := Nat.mul_le_mul_left k tau
    nlinarith only [up,big]
  · obtain ⟨a,e,b,eq,cmp⟩ := find_cut value 0 1 (profile k) cuts
    have proper : a.length < (profile k).length := by simp [eq]
    have top := profile_upper k hk a.length proper
    have atIndex := index_table a.length (by omega)
    dsimp only at top
    rw [atIndex,eq,List.take_left,List.drop_left] at top
    simp only [zero_add,one_mul] at cmp
    have out := top.trans (Nat.mul_le_mul_left k cmp)
    have pos : 1<primeAt a.length := atIndex ▸ (Nat.prime_nth_prime a.length).one_lt
    exact Nat.le_of_mul_le_mul_left (show 2*(primeAt a.length-1)*S2 (k*k) ≤
      (2*(primeAt a.length-1))*(value*k) by nlinarith only [out]) (by omega)

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

inductive Levels where
  | constant (level : ℕ)
  | branch (boundary : ℕ) (below above : Levels)

def Levels.atRoot : Levels → ℕ → ℕ
  | .constant n, _ => n
  | .branch b lower upper, k => if k < b then lower.atRoot k else upper.atRoot k

def Covered (pred : ℕ → ℕ → Prop) (lo hi : ℕ) (levels : Levels) :=
  ∀ k, lo ≤ k → k < hi → pred k (levels.atRoot k)

def join_covered {pred : ℕ → ℕ → Prop} {lo mid hi : ℕ} {l r : Levels}
    (left : Covered pred lo mid l) (right : Covered pred mid hi r) :
    Covered pred lo hi (.branch mid l r) := by
  intro k lk kh
  by_cases small : k < mid
  · simpa only [Levels.atRoot,if_pos small] using left k lk small
  · simpa only [Levels.atRoot,if_neg small] using right k (by omega) kh

def earlierBound (k level : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ B < k*k ∧ level*k ≤ S1 B

def scaledBound (k level : ℕ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ B.sqrt+1 ≤ k ∧ level*k ≤ (k/(B.sqrt+1))*S1 B

def fixed_interval {lo hi B level V : ℕ} (pos : 0 < B) (before : B < lo*lo)
    (height : level*(hi-1) ≤ V) (value : V ≤ S1 B) :
    Covered earlierBound lo hi (.constant level) := by
  intro k lk kh
  exact ⟨B,pos,before.trans_le (Nat.mul_self_le_mul_self lk),
    (Nat.mul_le_mul_left level (show k ≤ hi-1 by omega)).trans (height.trans value)⟩

private def scale_margin (x v w q : ℕ) (base : (w+1)*x ≤ w*v) (big : w ≤ q) :
    (q+1)*x ≤ q*v := by
  have xv : x ≤ v := by
    by_contra! gt
    have more := Nat.mul_le_mul_left (w+1) gt.le
    rw [Nat.add_mul,one_mul] at more base
    have positive : 0 < x := by omega
    nlinarith only [more,base,positive,gt]
  have tail := Nat.mul_le_mul_left (q-w) xv
  have split : q=w+(q-w) := by omega
  nth_rw 1 [split]
  nth_rw 2 [split]
  nlinarith only [base,tail]

def scaled_interval {lo hi level B V w c : ℕ} (pos : 0 < B) (rad : B.sqrt+1=c)
    (start : c ≤ lo) (scale : w=lo/c) (height : (w+1)*(level*c) ≤ w*V)
    (value : V ≤ S1 B) : Covered scaledBound lo hi (.constant level) := by
  intro k lk _
  change scaledBound k level
  refine ⟨B,pos,rad ▸ start.trans lk,?_⟩
  rw [rad]
  have cp : 0 < c := rad ▸ Nat.zero_lt_succ _
  have wq : w ≤ k/c := scale ▸ Nat.div_le_div_right lk
  have marg := scale_margin (level*c) V w (k/c) height wq
  have upper := Nat.div_add_mod k c
  have rem := Nat.mod_lt k cp
  have ceiling : k ≤ (k/c+1)*c := by nlinarith only [upper,rem]
  have first := Nat.mul_le_mul_left level ceiling
  exact (first.trans (by nlinarith only [marg] : level*((k/c+1)*c) ≤ k/c*V)).trans
    (Nat.mul_le_mul_left _ value)

end DivisorCertificate
end

section
namespace DivisorCertificate

structure BoundedLevels (grid : Levels) (lo hi : ℕ) : Prop where
  lower : ∀ k, lo ≤ grid.atRoot k
  upper : ∀ k, grid.atRoot k ≤ hi
  monotone : Monotone grid.atRoot

def flat_levels (n : ℕ) : BoundedLevels (.constant n) n n :=
  ⟨fun _ => le_rfl,fun _ => le_rfl,fun _ _ _ => le_rfl⟩

def rising_levels {l r : Levels} {a b c d cut : ℕ} (left : BoundedLevels l a b)
    (right : BoundedLevels r c d) (joint : b ≤ c) : BoundedLevels (.branch cut l r) a d := by
  have ab := (left.lower 0).trans (left.upper 0)
  have cd := (right.lower 0).trans (right.upper 0)
  constructor
  · intro k
    dsimp only [Levels.atRoot]
    split
    · exact left.lower k
    · exact ab.trans (joint.trans (right.lower k))
  · intro k
    dsimp only [Levels.atRoot]
    split
    · exact (left.upper k).trans (joint.trans cd)
    · exact right.upper k
  · intro x y xy
    dsimp only [Levels.atRoot]
    split_ifs with hx hy hy
    · exact left.monotone xy
    · exact (left.upper x).trans (joint.trans (right.lower y))
    · omega
    · exact right.monotone xy

def below_leaf {g : Levels} (incr : Monotone g.atRoot) {lo hi h : ℕ}
    (ceiling : g.atRoot (hi-1) ≤ h) :
    Covered (fun k v => g.atRoot k≤v) lo hi (.constant h) := by
  intro k _ kh
  exact (incr (show k ≤ hi-1 by omega)).trans ceiling

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

inductive ProductTree where
  | unit
  | factor (p e w : ℕ)
  | product (left right : ProductTree)

def ProductTree.rows : ProductTree → List (ℕ × ℕ × ℕ)
  | .unit => []
  | .factor p e w => [(p,e,w)]
  | .product l r => l.rows ++ r.rows

def ProductTree.code (bits : ℕ) : ProductTree → ℕ
  | .unit => 1
  | .factor p e w => geom (p <<< (bits*w)) e
  | .product l r => l.code bits * r.code bits

private def code_append (R : ℕ) (xs ys : List (ℕ×ℕ×ℕ)) :
    fullCode R (xs++ys)=fullCode R xs*fullCode R ys := by
  induction xs with
  | nil => simp [fullCode]
  | cons row xs ih =>
    obtain ⟨p,e,w⟩ := row
    simp only [List.cons_append,fullCode,ih,Nat.mul_assoc]

private def geometric_factor (bits p e w : ℕ) :
    geom (p <<< (bits*w)) e = ∑ j∈range (e+1),p^j*(2^bits)^(w*j) := by
  have sum (z n : ℕ) : geom z n = ∑ j∈range (n+1),z^j := by
    induction n with
    | zero => simp [geom]
    | succ n ih =>
      rw [geom,ih,Finset.sum_range_succ' (fun j => z^j) (n+1),Finset.mul_sum]
      simp only [pow_zero,pow_succ']
      omega
  rw [sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.shiftLeft_eq,mul_pow,←pow_mul,←pow_mul,Nat.mul_assoc]

def tree_code_eq (t : ProductTree) (b : ℕ) : t.code b=fullCode (2^b) t.rows := by
  induction t with
  | unit => rfl
  | factor p e w => simp [ProductTree.code,ProductTree.rows,fullCode,geometric_factor]
  | product l r hl hr => rw [ProductTree.rows,code_append,ProductTree.code,hl,hr]

def treeValue (bits c : ℕ) (tree : ProductTree) :=
  (tree.code bits &&& ((1 <<< (bits*(c+1)))-1))%((1 <<< bits)-1)

def tree_lower (t : ProductTree) (b c L : ℕ) (valid : validFactors L t.rows=true)
    (cut : 2^(2*c)<(witnessBase t.rows)^L) (room : fullCode 1 t.rows < 2^b-1) :
    treeValue b c t ≤ OMA.S_oeis_a141406.S1 (witnessBase t.rows) := by
  dsimp only [treeValue]
  rw [tree_code_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul,decode_factors _ _ _ room]
  exact witness_value _ _ _ valid cut

end DivisorCertificate
end

section
namespace DivisorPairs
open Real
private def sqrt_ge_int {x a : ℝ} (ha : 0≤a) (hx : a^2 ≤ x) : a ≤ √x :=
  (Real.le_sqrt ha (by nlinarith [sq_nonneg a])).mpr hx

def counting_upper (n : ℕ) (large : 262144 ≤ n) :
    (n.primeCounting : ℝ)*log n ≤ 3*n := by
  let x : ℝ := n
  have X : (262144:ℝ)≤x := by dsimp [x]; exact_mod_cast large
  have xp : 0 < x := by linarith
  have lp : 0 < log x := Real.log_pos (by linarith)
  have upper := Chebyshev.pi_le_log4_mul_div (x:=x) (by linarith)
  have fl : ⌊x⌋₊=n := Nat.floor_natCast n
  rw [fl,Real.log_sqrt xp.le] at upper
  have main : (n.primeCounting : ℝ)*log x ≤ 2*log 4*x + √x*log x := by
    have g := mul_le_mul_of_nonneg_right upper lp.le
    rw [add_mul] at g
    calc _ ≤ _ := g
         _ = _ := by field_simp
  have r : 20 ≤ √(√x) := sqrt_ge_int (by norm_num) (sqrt_ge_int (by norm_num) (by nlinarith))
  have s₁ := Real.log_sqrt xp.le
  have s₂ := Real.log_sqrt (Real.sqrt_nonneg x)
  have small := Real.log_le_self (Real.sqrt_nonneg (√x))
  have rr := Real.sq_sqrt (Real.sqrt_nonneg x)
  have w : 5*log x ≤ √x := by
    nlinarith only [s₁,s₂,small,rr,mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg (√x))]
  have sx := mul_le_mul_of_nonneg_left w (Real.sqrt_nonneg x)
  have logfour : log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  change (n.primeCounting : ℝ)*log x ≤ 3*x
  nlinarith only [main,sx,Real.sq_sqrt xp.le,mul_le_mul_of_nonneg_right logfour xp.le]

def counting_lower (n : ℕ) (large : 65536 ≤ n) :
    (2/3 : ℝ)*n ≤ n.primeCounting*log n := by
  let x : ℝ := n
  have X : (65536:ℝ)≤x := by dsimp [x]; exact_mod_cast large
  have xp : 1<x := by linarith
  have bound := Chebyshev.pi_ge n
  have lp := Real.log_pos xp
  have core : x*log 2 - log (x+1) ≤ n.primeCounting*log x := (div_le_iff₀ lp).mp bound
  have ss := Real.log_sqrt (show 0≤x+1 by linarith)
  have rough := Real.log_le_self (Real.sqrt_nonneg (x+1))
  have root : 256 ≤ √(x+1) := sqrt_ge_int (by norm_num) (by nlinarith)
  have quad := Real.sq_sqrt (show 0≤x+1 by linarith)
  have err : 64*log (x+1) ≤ x := by
    nlinarith only [ss,rough,quad,mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg (x+1)),root]
  have l2 : (11/16:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  change (2/3 : ℝ)*x ≤ n.primeCounting*log x
  nlinarith only [core,err,mul_le_mul_of_nonneg_left l2 (by linarith : 0≤x),X]
end DivisorPairs
end

section
namespace DivisorPairs
open Real

def counting_ratio (n : ℕ) (large : 262144 ≤ n) :
    20*n.primeCounting ≤ 9*(12*n).primeCounting := by
  have upper := counting_upper n large
  have lower := counting_lower (12*n) (by omega)
  have nr : 262144 ≤ (n:ℝ) := by exact_mod_cast large
  have lp : 0 < log (n:ℝ) := Real.log_pos (by linarith)
  have powle : (12:ℝ)^5 ≤ n := by linarith
  have logp := Real.log_le_log (by norm_num : 0 < (12:ℝ)^5) powle
  rw [Real.log_pow] at logp
  norm_num1 at logp
  have newlog : log (12*(n:ℝ)) ≤ 6/5*log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  push_cast at lower
  have combined := mul_le_mul_of_nonneg_left newlog (show 0 ≤ ((12*n).primeCounting:ℝ) by positivity)
  have rr : (20*(n.primeCounting:ℝ))*log n ≤ (9*((12*n).primeCounting:ℝ))*log n := by
    nlinarith only [upper,lower,combined]
  exact_mod_cast (le_of_mul_le_mul_right rr lp)

private def counting_nth (i : ℕ) : (Nat.nth Nat.Prime i).primeCounting=i+1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime i+1) = i+1
  simp [Nat.count_succ,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

def nth_large (i : ℕ) (bound : 65535 ≤ i) : 262144 ≤ Nat.nth Nat.Prime i := by
  have up := counting_upper 262144 (by decide)
  have lo : (12:ℝ) < log 262144 := by
    rw [show (262144:ℝ) = 2^18 by norm_num,Real.log_pow]
    norm_num1
    linarith [Real.log_two_gt_d9]
  have cnt : (262144:ℕ).primeCounting < 65536 := by
    by_contra! bad
    have lb : (65536:ℝ) ≤ (262144:ℕ).primeCounting := by exact_mod_cast bad
    have m := mul_le_mul_of_nonneg_right lb (le_of_lt (lt_trans (by norm_num) lo))
    norm_num only [Nat.cast_ofNat] at up
    nlinarith only [m,up,lo]
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  have weak : (262144:ℕ).primeCounting' ≤ (262144:ℕ).primeCounting := Nat.monotone_primeCounting' (Nat.le_succ _)
  change (262144:ℕ).primeCounting' ≤ i
  omega

def nth_double_bound (i : ℕ) (bound : 65535 ≤ i) :
    Nat.nth Nat.Prime (2*i+11) ≤ 12*Nat.nth Nat.Prime i := by
  let p := Nat.nth Nat.Prime i
  have r := counting_ratio p (nth_large i bound)
  have pc : p.primeCounting=i+1 := counting_nth i
  have more : 2*i+11 < (12*p).primeCounting := by omega
  have o := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp more
  exact Nat.le_of_lt_succ o

def nth_power_bound (t : ℕ) (ht : 65536 ≤ t) : (Nat.nth Nat.Prime t)^3 ≤ t^4 := by
  let n := Nat.nth Nat.Prime t
  let x : ℝ := n
  let w := √(√x)
  have h := nth_large t (by omega)
  have X : (262144:ℝ) ≤ x := by dsimp [x,n]; exact_mod_cast h
  have xp : 0<x := by linarith
  have wp : 0<w := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos xp)
  have w22 : 22 ≤ w := by
    apply (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)).mpr
    apply (Real.le_sqrt (by norm_num) xp.le).mpr
    linarith
  have logs := Real.log_le_sub_one_of_pos (show 0<w/16 by positivity)
  rw [Real.log_div wp.ne' (by norm_num)] at logs
  have l16 : log 16 ≤ 14/5 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have lw : log x ≤ 3/5*w := by
    have a := Real.log_sqrt xp.le
    have b := Real.log_sqrt (Real.sqrt_nonneg x)
    change log w = log (√x)/2 at b
    linarith
  have lower := counting_lower n (by dsimp [n]; omega)
  rw [show n.primeCounting=t+1 from counting_nth t] at lower
  push_cast at lower
  change (2/3:ℝ)*x ≤ ((t:ℝ)+1)*log x at lower
  have le := mul_le_mul_of_nonneg_left lw (show 0≤(t:ℝ)+1 by positivity)
  have t9 : (9:ℝ) ≤ t := by exact_mod_cast (show 9 ≤ t by omega)
  have small := mul_le_mul_of_nonneg_right (show (3/5:ℝ)*((t:ℝ)+1) ≤ (2/3:ℝ)*t by linarith) wp.le
  have tx : x≤(t:ℝ)*w := by nlinarith only [lower,le,small]
  have w2 : w^2=√x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have w4 : w^4=x := by rw [show w^4=(w^2)^2 by ring,w2,Real.sq_sqrt xp.le]
  have w3 : w^3 ≤ (t:ℝ) := le_of_mul_le_mul_right (by nlinarith only [tx,w4] : w^3*w ≤ (t:ℝ)*w) wp
  have result := pow_le_pow_left₀ (by positivity : 0≤w^3) w3 4
  have x3 : x^3=(w^3)^4 := by rw [←w4]; ring
  rw [←x3] at result
  dsimp [x,n] at result
  exact_mod_cast result
end DivisorPairs
end

section
namespace DivisorPairs
open Real Finset

private def logarithm_sqrt_bound (T : ℝ) (hT : 65536 ≤ T) :
    log (2*T) ≤ (3/64)*√T := by
  have pos : 0 < T := by linarith
  have v := Real.le_sqrt (show (0:ℝ) ≤ 256 by norm_num) pos.le
  have low : 256 ≤ √T := v.mpr (by linarith)
  have hp : 0 < √T := by linarith
  have l256 : log 256 = 8*log 2 := by
    rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow]; norm_num
  have ln := Real.log_le_sub_one_of_pos (show 0 < √T/256 by positivity)
  rw [Real.log_div hp.ne' (by norm_num),l256,Real.log_sqrt pos.le] at ln
  rw [Real.log_mul (by norm_num) pos.ne']
  linarith [Real.log_two_lt_d9]

def double_prime_square (t : ℕ) (ht : 65536 ≤ t) :
    27*(Nat.nth Nat.Prime (2*t))^2 < t^3 := by
  let n := Nat.nth Nat.Prime (2*t)
  have T : (65536:ℝ) ≤ t := by exact_mod_cast ht
  have np : (0:ℝ) < n := by exact_mod_cast (Nat.prime_nth_prime (2*t)).pos
  have ng : 262144 ≤ n := nth_large (2*t) (by omega)
  have powcap : (n:ℝ)^3 ≤ (2*(t:ℝ))^4 := by exact_mod_cast nth_power_bound (2*t) (by omega)
  have logn := Real.log_le_log (show 0 < (n:ℝ)^3 by positivity) powcap
  rw [Real.log_pow,Real.log_pow] at logn
  norm_num1 at logn
  have low := counting_lower n (by omega)
  have count : n.primeCounting=2*t+1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (2*t)
  rw [count] at low
  push_cast at low
  have q := mul_le_mul_of_nonneg_left logn (show (0:ℝ) ≤ 2*t+1 by positivity)
  have nup : (n:ℝ) ≤ (4*(t:ℝ)+2)*log (2*t) := by nlinarith only [q,low]
  have nx : (n:ℝ) ≤ (195/1024)*(t:ℝ)*√(t:ℝ) := calc
    _ ≤ _ := nup
    _ ≤ ((65/16)*(t:ℝ))*((3/64)*√(t:ℝ)) := mul_le_mul
      (by linarith) (logarithm_sqrt_bound _ T) (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring
  have sq := pow_le_pow_left₀ np.le nx 2
  have v := Real.sq_sqrt (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  have val := congrArg (fun z : ℝ => (t:ℝ)^2*z) v
  change (t:ℝ)^2*(√(t:ℝ))^2=(t:ℝ)^2*t at val
  have final : 27*(n:ℝ)^2 < (t:ℝ)^3 := by
    nlinarith only [sq,val,show (0:ℝ)<(t:ℝ)^3 by positivity]
  exact_mod_cast final

def factorial_cost (t : ℕ) : t^t ≤ 3^t*t.factorial := by
  have pos : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have bound := (div_le_iff₀ pos).mp (Real.pow_div_factorial_le_exp (t:ℝ) (Nat.cast_nonneg t) t)
  have le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have ex : exp (t:ℝ) = (exp 1)^t := by simpa using (Real.exp_nat_mul 1 t)
  rw [ex] at bound
  have mul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le le t) pos.le
  exact_mod_cast (bound.trans mul)

end DivisorPairs
end

section
namespace DivisorPairs
open Finset

noncomputable abbrev indexedPrime (i : ℕ) := Nat.nth Nat.Prime i
noncomputable def initialProduct (n : ℕ) := ∏ i∈range n,indexedPrime i

def initial_succ (n : ℕ) : initialProduct (n+1)=initialProduct n*indexedPrime n :=
  Finset.prod_range_succ _ _
def initial_zero : initialProduct 0=1 := by simp [initialProduct]
def index_prime_mono : StrictMono indexedPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
def initial_pos (t : ℕ) : 0 < initialProduct t :=
  Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
def initial_mono : StrictMono initialProduct := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [initial_succ]
  exact lt_mul_of_one_lt_right (initial_pos t) (Nat.prime_nth_prime t).one_lt

def indexed_cutoff (k : ℕ) (hk : 0 < k) :
    ∃ t, initialProduct t ≤ k ∧ k < initialProduct (t+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k=0
    · subst k
      exact ⟨0,by rw [initial_zero],by simpa only [initial_zero] using (initial_mono (by decide : 0<1))⟩
    obtain ⟨t,low,high⟩ := ih (by omega)
    by_cases ok : k+1 < initialProduct (t+1)
    · exact ⟨t,by omega,ok⟩
    · have eq : initialProduct (t+1)=k+1 := by omega
      exact ⟨t+1,eq.le,eq ▸ initial_mono (Nat.lt_succ_self (t+1))⟩

def primes_below_index (t : ℕ) :
    ((range (indexedPrime t)).filter Nat.Prime) = (range t).image indexedPrime := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨lt,hp⟩
    have eq : indexedPrime (Nat.count Nat.Prime p)=p := Nat.nth_count hp
    exact ⟨_,index_prime_mono.lt_iff_lt.mp (eq.symm ▸ lt),eq⟩
  · rintro ⟨i,ilt,rfl⟩
    exact ⟨index_prime_mono ilt,Nat.prime_nth_prime i⟩

def primorial_as_product (t : ℕ) :
    (∏ p∈(range (indexedPrime t)).filter Nat.Prime,p)=initialProduct t := by
  rw [primes_below_index,Finset.prod_image (fun _ _ _ _ eq => index_prime_mono.injective eq)]
  rfl

def primorial_as_count (t : ℕ) :
    ((range (indexedPrime t)).filter Nat.Prime).card=t := by
  rw [primes_below_index,Finset.card_image_of_injective _ index_prime_mono.injective,Finset.card_range]

private def factorial_le_primorial (t : ℕ) : t.factorial ≤ initialProduct t := by
  have ip (i : ℕ) : i+1 ≤ indexedPrime i := by
    induction i with
    | zero => exact (Nat.prime_nth_prime 0).one_lt.le
    | succ i ih => exact ih.trans_lt (index_prime_mono (Nat.lt_succ_self i))
  induction t with
  | zero => simp [initial_zero]
  | succ t ih =>
    rw [Nat.factorial_succ,initial_succ,mul_comm (t+1)]
    exact Nat.mul_le_mul ih (ip t)

private def truncation_cost (t M F e : ℕ) (ht : 0 < t) (hM : 0 < M)
    (size : 27*M^2 < t^3) (cost : t^t ≤ 3^t*F) (span : 3*e ≤ 2*t) : M^e < F := by
  have ls := Nat.pow_lt_pow_left size ht.ne'
  have rs := Nat.pow_le_pow_left cost 3
  have ex : (27*M^2)^t=27^t*M^(2*t) := by rw [mul_pow,←pow_mul]
  have ey : (t^t)^3=(t^3)^t := by rw [←pow_mul,←pow_mul,mul_comm]
  have ez : (3^t*F)^3=27^t*F^3 := by
    rw [mul_pow,←pow_mul,show t*3=3*t by omega,pow_mul]
    rfl
  rw [ex] at ls
  rw [ey,ez] at rs
  have strict := Nat.lt_of_mul_lt_mul_left (ls.trans_le rs)
  have power : (M^e)^3 ≤ M^(2*t) := by
    rw [←pow_mul,show e*3=3*e by omega]
    exact Nat.pow_le_pow_right hM span
  exact lt_of_not_ge (fun h => (Nat.pow_le_pow_left h 3).not_gt (power.trans_lt strict))

def primorial_contraction (t : ℕ) (ht : 65536 ≤ t) :
    initialProduct (2*(5*t/6)) < (initialProduct t)^2 := by
  let m := 5*t/6
  let e := 2*m-t
  let M := indexedPrime (2*t)
  have te : 2*m=t+e := by dsimp [m,e]; omega
  have cost := (factorial_cost t).trans (Nat.mul_le_mul_left (3^t) (factorial_le_primorial t))
  have val := truncation_cost t M (initialProduct t) e (by omega) (Nat.prime_nth_prime _).pos
    (double_prime_square t ht) cost (by dsimp [e,m]; omega)
  change initialProduct (2*m) < (initialProduct t)^2
  rw [te,initialProduct,Finset.prod_range_add]
  have up : (∏ i∈range e,indexedPrime (t+i)) ≤ M^e := by
    calc
      _ ≤ ∏ _i∈range e,M := Finset.prod_le_prod' (fun i hi =>
        index_prime_mono.monotone (by have := Finset.mem_range.mp hi; dsimp [e,m] at this; omega))
      _ = _ := by simp
  change initialProduct t*(∏ i∈range e,indexedPrime (t+i)) < (initialProduct t)^2
  rw [pow_two]
  exact Nat.mul_lt_mul_of_pos_left (up.trans_lt val) (initial_pos t)

end DivisorPairs
end

section
namespace DivisorCertificate

private def trial_ok (p : ℕ) (prime : p.Prime) : primeTrial p=true := by
  simp only [primeTrial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨prime.two_le,?_⟩
  intro a ha
  have high := List.mem_range.mp ha
  by_cases small : a<2
  · exact Or.inl small
  · exact Or.inr (fun eq => (Nat.prime_def_le_sqrt.mp prime).2 a (by omega) (by omega) (Nat.dvd_of_mod_eq_zero eq))

def trialBases : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private def trial_bases_correct : trialBases=(List.range 225).filter primeTrial := by decide +kernel

def smallTest (n : ℕ) := decide (2≤n) && trialBases.all (fun p => decide (n<p*p ∨ n%p≠0))

def small_test_iff {n : ℕ} (upper : n<45000) : smallTest n=true ↔ n.Prime := by
  simp only [smallTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨two,good⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨two,?_⟩
    intro d dt ds dvd
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have pd : p≤d := Nat.minFac_le (by omega)
    have ps : p*p≤n := (Nat.mul_self_le_mul_self (pd.trans ds)).trans (Nat.sqrt_le n)
    have small : p<225 := by by_contra! h; have := Nat.mul_self_le_mul_self h; omega
    have member : p∈trialBases := by
      rw [trial_bases_correct]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr small,trial_ok p hp⟩
    exact ((good p member).resolve_left ps.not_gt) (Nat.mod_eq_zero_of_dvd ((Nat.minFac_dvd d).trans dvd))
  · intro prime
    refine ⟨prime.two_le,?_⟩
    intro p mem
    rw [trial_bases_correct] at mem
    have hp := prime_of_trial p (List.mem_filter.mp mem).2
    by_cases big : n<p*p
    · exact Or.inl big
    · have below : p<n := by nlinarith only [hp.two_le,le_of_not_gt big]
      exact Or.inr (fun eq => (Nat.prime_def_lt'.mp prime).2 p hp.two_le below (Nat.dvd_of_mod_eq_zero eq))

def filtered_indices (n : ℕ) (upper : n≤45000) :
    (List.range n).filter smallTest = (List.range (Nat.count Nat.Prime n)).map (Nat.nth Nat.Prime) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih (by omega),Nat.count_succ]
    by_cases hp : n.Prime
    · simp [hp,(small_test_iff (by omega)).mpr hp,List.range_succ,Nat.nth_count hp]
    · have hn : smallTest n=false := Bool.eq_false_iff.mpr (fun h => hp ((small_test_iff (by omega)).mp h))
      simp [hp,hn]

end DivisorCertificate
end

section
namespace DivisorCertificate

def primeWords : Array ℕ := #[0x83007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002,0x13701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b0089,0x1f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139,0x2cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd,0x3ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d7,0x48b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b3,0x58f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493,0x653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593,0x7550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b0655,0x8510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d07610757,0x94909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d08590853,0xa610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d,0xb2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a63,0xc5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f,0xd550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c61,0xe570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d69,0xf530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e59,0x107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f59,0x1181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079,0x128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d1183,0x13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297,0x14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d,0x15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb,0x16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd,0x17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db,0x18eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff,0x1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f5,0x1b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f,0x1c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b41,0x1d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c73,0x1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d95,0x1fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb,0x20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe7,0x221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff,0x2333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221,0x245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b236323592353235123452335,0x2573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467,0x2681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d2581,0x27b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f2683,0x28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b9,0x2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df,0x2b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d,0x2c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b55,0x2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c93,0x2eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf,0x3023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f05,0x312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b30373029,0x326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139,0x33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f,0x34bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f,0x35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c9,0x373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef,0x387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745,0x39a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f,0x3ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a7,0x3be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae5,0x3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf5,0x3e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f,0x3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e33,0x40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d,0x421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df,0x434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223,0x446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357,0x45c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483,0x46df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d9,0x4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e5,0x4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b,0x4aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d,0x4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b07,0x4d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f,0x4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d59,0x4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b,0x510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf,0x52435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d,0x5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b5245,0x549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f,0x55ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9,0x57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f3,0x586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b,0x599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f,0x5abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1,0x5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad3,0x5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f,0x5e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f,0x5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e57,0x614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf,0x6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155,0x63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b,0x65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef,0x665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f,0x6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661,0x68d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab,0x6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e1,0x6b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b,0x6cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b95,0x6e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc7,0x6f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e17,0x70797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f83,0x71db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d7087,0x730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e1,0x748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d,0x75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b,0x77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb,0x788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b,0x79cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895,0x7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d5,0x7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b,0x7dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b,0x7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de9,0x803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb,0x817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041,0x82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f,0x83e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf,0x855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e9,0x86998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563,0x87c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a5,0x89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c7,0x8a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d,0x8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a85,0x8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b,0x8eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b,0x8fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb1,0x9113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd5,0x92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d91339127,0x93b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d,0x9535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c7,0x96a996a796a1969d968f9665963d963b96359631962f961f95f995e995e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b9539,0x97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d96fd96fb96ef96e596d396d196cb96c1,0x9929991f9917990d98fb98f998f598e398dd98cf98c998c398bf98b998b198a7988798839881986f986b98519841983b982f98299815980b9809980597f797eb,0x9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b9931,0x9bbd9bb79bb19ba79ba19b9f9b959b939b8d9b779b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f,0x9d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c979c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc5,0x9e959e8f9e879e819e6f9e5f9e539e519e479e3b9e339e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d27,0x9ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f619f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea1,0xa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0dba0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da001,0xa28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12f,0xa3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291,0xa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3db,0xa60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1a5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ff,0xa759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649a63da625,0xa8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829a81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765,0xaa59aa57aa4daa47aa3baa39aa35aa17aa15a9fda9eba9dfa9d9a9c1a9bba9b1a9a3a993a98ba987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7,0xabc5abc1abbbabb9abafaba7ab9dab89ab73ab71ab5bab4dab19ab11ab0dab0bab07ab05ab01aaefaae9aac9aac5aabfaaabaa95aa8daa83aa81aa71aa6baa5d,0xacedacebace7ace1acd9acbdacafacabaca9ac9dac93ac8bac7fac63ac61ac5bac57ac4fac45ac39ac37ac27ac1bac15ac09abfdabfbabf5abf1abddabd7abd3,0xae61ae59ae4fae4dae49ae2bae23ae13ae05adffadf9adf5adf3ade7addbadd5add1adcbadc3ada5ada1ad81ad65ad5fad5dad53ad45ad3fad05acf9acf7acf1,0xafa3af9faf99af8baf7faf75af6daf5daf57af4faf43af33af2baf27af13af09aefdaef5aee9aee5aee3aed1aec5aeb9aea7ae9dae9bae8fae8bae71ae6bae67,0xafbbafb7afab]

def primeNum (i : ℕ) := (primeWords[i/32]?.getD 0 >>> (16*(i%32))) % 65536


def SliceEq (a n i c : ℕ) := (List.range' a n).filter smallTest=(List.range' i c).map primeNum
def fuse_indices {a n m i c d : ℕ} (left : SliceEq a n i c) (right : SliceEq (a+n) m (i+c) d) :
    SliceEq a (n+m) i (c+d) := by
  unfold SliceEq at *
  have t₁ : List.range' a (n+m)=List.range' a n++List.range' (a+n) m := by
    simpa only [one_mul] using (@List.range'_append a n m 1).symm
  have t₂ : List.range' i (c+d)=List.range' i c++List.range' (i+c) d := by
    simpa only [one_mul] using (@List.range'_append i c d 1).symm
  rw [t₁,t₂,List.map_append,List.filter_append,left,right]
end DivisorCertificate
end

section
namespace DivisorCertificate

/-- The base uses the first count primes. Each hexadecimal digit stores the exponent minus one.
    Digits beyond the stored word specify exponent one. -/
structure WindowInput where
  count : ℕ
  exponents : ℕ
  precision : ℕ
  bits : ℕ
  cutoff : ℕ
  deriving Inhabited

def factorTree (word precision : ℕ) : ℕ → ℕ → ℕ → ProductTree
  | 0,_,_ => .unit
  | fuel+1,start,n =>
    if n=0 then .unit else if n=1 then
      let p:=primeNum start
      .factor p (((word >>> (4*start))%16)+1) ((p^precision-1).log2+1)
    else .product (factorTree word precision fuel start (n/2))
      (factorTree word precision fuel (start+n/2) (n-n/2))

def windowTest (scaled : Bool) (lo hi level : ℕ) (input : WindowInput) : Bool :=
  let t:=factorTree input.exponents input.precision 9 0 input.count
  let B:=witnessBase t.rows
  let V:=treeValue input.bits input.cutoff t
  fastFactors input.precision t.rows && decide (2^(2*input.cutoff)<B^input.precision ∧
    fullCode 1 t.rows < 2^input.bits-1 ∧ 0 < B) &&
    (if scaled then
      let c:=B.sqrt+1
      let w:=lo/c
      decide (c ≤ lo ∧ (w+1)*(level*c) ≤ w*V)
     else decide (B < lo*lo ∧ level*(hi-1) ≤ V))

def tested_leaf (scaled : Bool) (lo hi level : ℕ) (input : WindowInput)
    (h : windowTest scaled lo hi level input=true) :
    Covered (if scaled then scaledBound else earlierBound) lo hi (.constant level) := by
  let t:=factorTree input.exponents input.precision 9 0 input.count
  let B:=witnessBase t.rows
  let V:=treeValue input.bits input.cutoff t
  have val (v : fastFactors input.precision t.rows=true)
      (cut : 2^(2*input.cutoff) < B^input.precision) (room : fullCode 1 t.rows < 2^input.bits-1) :
      V ≤ OMA.S_oeis_a141406.S1 B := tree_lower t _ _ _ (fast_valid v) cut room
  cases scaled with
  | false =>
    simp only [windowTest,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,if_false] at h
    exact fixed_interval h.1.2.2.2 h.2.1 h.2.2 (val h.1.1 h.1.2.1 h.1.2.2.1)
  | true =>
    simp only [windowTest,Bool.and_eq_true,decide_eq_true_eq,if_true] at h
    exact scaled_interval h.1.2.2.2 rfl h.2.1 rfl h.2.2 (val h.1.1 h.1.2.1 h.1.2.2.1)

def levelCount : Levels → ℕ
  | .constant _ => 1
  | .branch _ l r => levelCount l+levelCount r

def windowGridTest (scaled : Bool) (data : Array WindowInput) : ℕ → ℕ → ℕ → Levels → Bool
  | lo,hi,i,.constant level => windowTest scaled lo hi level (data[i]?.getD default)
  | lo,hi,i,.branch cut l r => windowGridTest scaled data lo cut i l &&
      windowGridTest scaled data cut hi (i+levelCount l) r

def checked_window (scaled : Bool) (data : Array WindowInput) (lo hi i : ℕ) (g : Levels)
    (h : windowGridTest scaled data lo hi i g=true) :
    Covered (if scaled then scaledBound else earlierBound) lo hi g := by
  induction g generalizing lo hi i with
  | constant level => exact tested_leaf _ _ _ _ _ h
  | branch cut l r left right =>
    simp only [windowGridTest,Bool.and_eq_true] at h
    obtain ⟨a,b⟩ := h
    exact join_covered (left _ _ _ a) (right _ _ _ b)

end DivisorCertificate
end

section
namespace DivisorCertificate
private def inputsGridLow : Array WindowInput := #[⟨9,0x1147,128,49,2956⟩,
⟨9,0x1139,128,50,2983⟩,
⟨10,0x1126,128,50,3000⟩,
⟨10,0x1126,128,50,3000⟩,
⟨9,0x1229,128,50,3030⟩,
⟨10,0x1135,128,51,3038⟩,
⟨10,0x1135,128,51,3038⟩,
⟨10,0x1127,128,51,3064⟩,
⟨10,0x1225,128,51,3085⟩,
⟨10,0x1136,128,52,3102⟩,
⟨10,0x1128,128,52,3128⟩,
⟨10,0x1145,128,52,3139⟩,
⟨10,0x1226,128,52,3149⟩,
⟨10,0x1137,128,53,3166⟩,
⟨10,0x1235,128,53,3187⟩,
⟨10,0x1235,128,53,3187⟩,
⟨10,0x1227,128,53,3213⟩,
⟨10,0x1138,128,54,3230⟩,
⟨10,0x1236,128,54,3251⟩,
⟨10,0x1147,128,54,3267⟩,
⟨10,0x1245,128,54,3288⟩,
⟨10,0x1139,128,55,3294⟩,
⟨10,0x1237,128,55,3315⟩,
⟨10,0x1237,128,55,3315⟩,
⟨10,0x1229,128,55,3341⟩,
⟨11,0x1135,128,56,3355⟩,
⟨10,0x1238,128,56,3379⟩,
⟨10,0x1336,128,56,3399⟩,
⟨10,0x1247,128,56,3416⟩,
⟨11,0x1136,128,57,3419⟩,
⟨10,0x1239,128,57,3443⟩,
⟨10,0x1256,128,57,3453⟩,
⟨11,0x1145,128,57,3456⟩,
⟨11,0x1137,128,58,3483⟩,
⟨11,0x1235,128,58,3504⟩,
⟨11,0x1146,128,58,3520⟩,
⟨10,0x1249,128,59,3544⟩,
⟨11,0x1155,128,59,3558⟩,
⟨11,0x1236,128,59,3568⟩,
⟨11,0x1236,128,59,3568⟩,
⟨11,0x1245,128,59,3605⟩,
⟨11,0x1156,128,60,3622⟩,
⟨11,0x1237,128,60,3632⟩,
⟨11,0x1148,128,60,3648⟩,
⟨11,0x1246,128,60,3669⟩,
⟨11,0x1157,128,61,3686⟩,
⟨11,0x1238,128,61,3696⟩,
⟨11,0x1255,128,61,3706⟩,
⟨11,0x1247,128,61,3733⟩,
⟨12,0x1136,128,62,3752⟩,
⟨12,0x1136,128,62,3752⟩,
⟨11,0x1337,128,62,3780⟩,
⟨11,0x1248,128,63,3797⟩,
⟨11,0x1159,128,63,3814⟩,
⟨12,0x1137,128,63,3816⟩,
⟨11,0x1257,128,63,3834⟩,
⟨12,0x1146,128,63,3854⟩,
⟨12,0x1138,128,64,3880⟩,
⟨12,0x1138,128,64,3880⟩,
⟨12,0x1236,128,64,3901⟩,
⟨12,0x1147,128,64,3918⟩,
⟨12,0x1147,128,64,3918⟩,
⟨12,0x1156,128,65,3955⟩,
⟨12,0x1237,128,65,3965⟩,
⟨12,0x1148,128,65,3982⟩,
⟨12,0x1246,128,66,4002⟩,
⟨12,0x1157,128,66,4019⟩,
⟨12,0x1238,128,66,4029⟩,
⟨12,0x1336,128,66,4050⟩,
⟨12,0x1247,128,67,4066⟩,
⟨12,0x1158,128,67,4083⟩,
⟨13,0x1136,128,67,4095⟩,
⟨12,0x1337,128,67,4114⟩,
⟨12,0x1248,128,68,4130⟩,
⟨12,0x1346,128,68,4151⟩,
⟨13,0x1137,128,68,4159⟩,
⟨12,0x1338,128,68,4178⟩,
⟨13,0x1146,128,69,4197⟩,
⟨13,0x1146,128,69,4197⟩,
⟨13,0x1138,128,69,4223⟩,
⟨13,0x1236,128,70,4244⟩,
⟨13,0x1147,128,70,4261⟩,
⟨12,0x1348,128,70,4279⟩,
⟨13,0x1156,128,70,4298⟩,
⟨13,0x1237,128,71,4308⟩,
⟨13,0x1148,128,71,4325⟩,
⟨13,0x1148,128,71,4325⟩,
⟨13,0x1246,128,71,4345⟩,
⟨13,0x1238,128,72,4372⟩,
⟨13,0x1336,128,72,4392⟩,
⟨13,0x1247,128,72,4409⟩,
⟨13,0x1158,128,72,4426⟩,
⟨13,0x1239,128,73,4436⟩,
⟨14,0x1136,128,73,4443⟩,
⟨14,0x1136,128,73,4443⟩,
⟨13,0x1248,128,73,4473⟩,
⟨13,0x123a,128,74,4500⟩,
⟨14,0x1137,128,74,4507⟩,
⟨13,0x1249,128,74,4537⟩,
⟨14,0x1146,128,74,4544⟩,
⟨14,0x1146,128,74,4544⟩,
⟨14,0x1138,128,75,4571⟩,
⟨14,0x1236,128,75,4591⟩,
⟨14,0x1236,128,75,4591⟩,
⟨14,0x1147,128,75,4608⟩,
⟨14,0x1156,128,76,4645⟩,
⟨14,0x1237,128,76,4655⟩,
⟨14,0x1148,128,76,4672⟩,
⟨14,0x1246,128,77,4693⟩,
⟨14,0x1157,128,77,4709⟩,
⟨14,0x1238,128,77,4719⟩,
⟨14,0x1238,128,77,4719⟩,
⟨14,0x1247,128,78,4757⟩,
⟨14,0x1158,128,78,4773⟩,
⟨14,0x1256,128,78,4794⟩,
⟨15,0x1136,128,78,4798⟩,
⟨14,0x1248,128,79,4821⟩,
⟨14,0x1159,128,79,4837⟩,
⟨14,0x123a,128,79,4847⟩,
⟨15,0x1137,128,79,4862⟩,
⟨14,0x1249,128,80,4885⟩,
⟨15,0x1146,128,80,4899⟩,
⟨14,0x1258,128,80,4922⟩,
⟨15,0x1138,128,80,4926⟩,
⟨15,0x1236,128,81,4947⟩,
⟨15,0x1147,128,81,4963⟩,
⟨15,0x1147,128,81,4963⟩,
⟨15,0x1139,128,81,4990⟩,
⟨15,0x1237,128,82,5011⟩,
⟨15,0x1148,128,82,5027⟩,
⟨15,0x1246,128,82,5048⟩,
⟨15,0x1157,128,82,5065⟩,
⟨15,0x1238,128,83,5075⟩,
⟨15,0x1149,128,83,5091⟩,
⟨15,0x1336,128,83,5095⟩,
⟨15,0x1247,128,83,5112⟩,
⟨15,0x1239,128,84,5139⟩,
⟨15,0x1337,128,84,5159⟩,
⟨15,0x1248,128,84,5176⟩,
⟨15,0x1159,128,84,5193⟩,
⟨15,0x123a,128,85,5203⟩,
⟨15,0x1257,128,85,5214⟩,
⟨15,0x1338,128,85,5223⟩,
⟨15,0x1249,128,85,5240⟩,
⟨15,0x1347,128,86,5261⟩,
⟨15,0x1339,128,86,5287⟩,
⟨15,0x124a,128,86,5304⟩,
⟨16,0x1236,128,86,5313⟩,
⟨16,0x1236,128,86,5313⟩,
⟨15,0x1259,128,87,5342⟩,
⟨15,0x1357,128,87,5362⟩,
⟨15,0x124b,128,87,5368⟩,
⟨16,0x1237,128,87,5377⟩,
⟨16,0x1246,128,88,5415⟩,
⟨16,0x1246,128,88,5415⟩,
⟨16,0x1238,128,88,5441⟩,
⟨16,0x1336,128,89,5462⟩,
⟨16,0x1247,128,89,5479⟩,
⟨16,0x1247,128,89,5479⟩,
⟨16,0x1247,128,89,5479⟩,
⟨16,0x1256,128,90,5516⟩,
⟨16,0x1248,128,90,5543⟩,
⟨16,0x1248,128,90,5543⟩,
⟨16,0x123a,128,90,5569⟩,
⟨16,0x1338,128,91,5590⟩,
⟨16,0x1249,128,91,5607⟩,
⟨16,0x1266,128,91,5618⟩,
⟨16,0x1347,128,91,5627⟩,
⟨16,0x1258,128,92,5644⟩,
⟨16,0x124a,128,92,5671⟩,
⟨17,0x1236,128,92,5690⟩,
⟨17,0x1236,128,92,5690⟩,
⟨16,0x133a,128,93,5718⟩,
⟨16,0x124b,128,93,5735⟩,
⟨16,0x1268,128,93,5746⟩,
⟨17,0x1237,128,93,5754⟩,
⟨16,0x125a,128,94,5772⟩,
⟨17,0x1246,128,94,5791⟩,
⟨17,0x1238,128,94,5818⟩,
⟨17,0x1238,128,94,5818⟩,
⟨17,0x1336,128,95,5838⟩,
⟨17,0x1247,128,95,5855⟩,
⟨17,0x1247,128,95,5855⟩,
⟨17,0x1239,128,95,5882⟩,
⟨17,0x1337,128,96,5902⟩,
⟨17,0x1248,128,96,5919⟩,
⟨17,0x123a,128,96,5946⟩,
⟨17,0x1257,128,96,5957⟩,
⟨17,0x11237,128,97,5975⟩,
⟨17,0x1249,128,97,5983⟩,
⟨17,0x1266,128,97,5994⟩,
⟨17,0x1347,128,97,6004⟩,
⟨17,0x1339,128,98,6030⟩,
⟨17,0x11238,128,98,6039⟩,
⟨17,0x1348,128,98,6068⟩,
⟨17,0x11247,128,98,6077⟩,
⟨17,0x11239,128,99,6103⟩,
⟨17,0x11239,128,99,6103⟩,
⟨17,0x11337,128,99,6124⟩,
⟨17,0x11248,128,99,6141⟩,
⟨17,0x11248,128,99,6141⟩,
⟨17,0x11257,128,100,6178⟩,
⟨17,0x11338,128,100,6188⟩,
⟨17,0x11249,128,100,6205⟩,
⟨17,0x11347,128,101,6225⟩,
⟨17,0x11258,128,101,6242⟩,
⟨17,0x11339,128,101,6252⟩,
⟨17,0x1124a,128,101,6269⟩,
⟨17,0x11348,128,102,6289⟩,
⟨17,0x11259,128,102,6306⟩,
⟨17,0x11357,128,102,6327⟩,
⟨17,0x11268,128,102,6343⟩,
⟨18,0x11237,128,103,6355⟩,
⟨17,0x1125a,128,103,6370⟩,
⟨17,0x11277,128,103,6381⟩,
⟨17,0x11358,128,103,6391⟩,
⟨18,0x11238,128,104,6419⟩,
⟨18,0x11238,128,104,6419⟩,
⟨18,0x11247,128,104,6456⟩,
⟨18,0x11247,128,104,6456⟩,
⟨18,0x11239,128,105,6483⟩,
⟨18,0x11239,128,105,6483⟩,
⟨18,0x11337,128,105,6503⟩,
⟨18,0x11248,128,105,6520⟩,
⟨18,0x1123a,128,106,6547⟩,
⟨18,0x11338,128,106,6567⟩,
⟨18,0x11249,128,106,6584⟩,
⟨18,0x11249,128,106,6584⟩,
⟨18,0x11347,128,107,6605⟩,
⟨18,0x11258,128,107,6622⟩,
⟨18,0x11339,128,107,6631⟩,
⟨18,0x1124a,128,107,6648⟩,
⟨18,0x11348,128,108,6669⟩,
⟨18,0x1133a,128,108,6695⟩,
⟨18,0x1124b,128,108,6712⟩,
⟨18,0x11268,128,108,6723⟩,
⟨18,0x11349,128,109,6733⟩,
⟨18,0x1125a,128,109,6750⟩,
⟨18,0x11358,128,109,6770⟩,
⟨18,0x11358,128,109,6770⟩,
⟨18,0x1134a,128,110,6797⟩,
⟨18,0x11278,128,110,6824⟩,
⟨18,0x11359,128,110,6834⟩,
⟨19,0x11247,128,110,6844⟩,
⟨18,0x11368,128,111,6872⟩,
⟨18,0x11449,128,111,6881⟩,
⟨18,0x1135a,128,111,6898⟩,
⟨19,0x11248,128,111,6908⟩,
⟨19,0x11248,128,111,6908⟩,
⟨19,0x11257,128,112,6946⟩,
⟨19,0x11257,128,112,6946⟩,
⟨19,0x11249,128,112,6972⟩,
⟨19,0x11347,128,113,6993⟩,
⟨19,0x11258,128,113,7010⟩,
⟨19,0x11258,128,113,7010⟩,
⟨19,0x1124a,128,113,7036⟩,
⟨19,0x11348,128,114,7057⟩,
⟨19,0x11259,128,114,7074⟩,
⟨19,0x11357,128,114,7094⟩,
⟨19,0x11268,128,115,7111⟩,
⟨19,0x11349,128,115,7121⟩,
⟨19,0x1125a,128,115,7138⟩,
⟨19,0x11277,128,115,7149⟩,
⟨19,0x11358,128,115,7158⟩,
⟨19,0x1134a,128,116,7185⟩,
⟨19,0x11448,128,116,7206⟩,
⟨19,0x11359,128,116,7222⟩,
⟨20,0x11247,128,117,7238⟩,
⟨20,0x11247,128,117,7238⟩,
⟨19,0x11449,128,117,7270⟩,
⟨19,0x11279,128,117,7277⟩,
⟨19,0x1135a,128,117,7286⟩,
⟨20,0x11248,128,118,7302⟩,
⟨19,0x1144a,128,118,7334⟩,
⟨20,0x11257,128,118,7339⟩,
⟨20,0x11249,128,119,7366⟩,
⟨20,0x11249,128,119,7366⟩,
⟨20,0x11347,128,119,7387⟩,
⟨20,0x11258,128,119,7403⟩,
⟨20,0x11258,128,119,7403⟩,
⟨20,0x11267,128,120,7441⟩,
⟨20,0x11348,128,120,7451⟩,
⟨20,0x11259,128,120,7467⟩,
⟨20,0x1124b,128,121,7494⟩,
⟨20,0x11268,128,121,7505⟩,
⟨20,0x11349,128,121,7515⟩,
⟨20,0x1125a,128,121,7531⟩,
⟨20,0x11277,128,121,7542⟩,
⟨20,0x11269,128,122,7569⟩,
⟨20,0x11367,128,122,7589⟩,
⟨20,0x11278,128,122,7606⟩,
⟨20,0x11359,128,122,7616⟩,
⟨21,0x11247,128,123,7634⟩,
⟨20,0x11368,128,123,7653⟩,
⟨20,0x11449,128,123,7663⟩,
⟨20,0x11279,128,123,7670⟩,
⟨21,0x11248,128,124,7698⟩,
⟨20,0x11369,128,124,7717⟩,
⟨21,0x11257,128,124,7736⟩,
⟨21,0x11257,128,124,7736⟩,
⟨21,0x11249,128,125,7762⟩,
⟨21,0x11347,128,125,7783⟩,
⟨21,0x11347,128,125,7783⟩,
⟨21,0x11258,128,125,7800⟩,
⟨21,0x1124a,128,126,7826⟩,
⟨21,0x11348,128,126,7847⟩,
⟨21,0x11259,128,126,7864⟩,
⟨21,0x11259,128,126,7864⟩,
⟨21,0x1124b,128,127,7890⟩,
⟨21,0x11349,128,127,7911⟩,
⟨21,0x11349,128,127,7911⟩,
⟨21,0x1125a,128,127,7928⟩,
⟨21,0x11358,128,128,7948⟩,
⟨21,0x1134a,128,128,7975⟩,
⟨21,0x1125b,128,128,7992⟩,
⟨21,0x11278,128,128,8002⟩,
⟨21,0x11359,128,129,8012⟩,
⟨22,0x11247,128,129,8038⟩,
⟨22,0x11247,128,129,8038⟩,
⟨21,0x11449,128,129,8059⟩,
⟨21,0x1135a,128,130,8076⟩,
⟨22,0x11248,128,130,8102⟩,
⟨22,0x11248,128,130,8102⟩,
⟨21,0x11467,128,131,8134⟩,
⟨22,0x11257,128,131,8139⟩,
⟨22,0x11249,128,131,8166⟩,
⟨22,0x11249,128,131,8166⟩,
⟨22,0x11347,128,131,8186⟩,
⟨22,0x11258,128,132,8203⟩,
⟨22,0x1124a,128,132,8230⟩,
⟨22,0x11348,128,132,8250⟩,
⟨22,0x11348,128,132,8250⟩,
⟨22,0x111247,128,133,8274⟩,
⟨22,0x1124b,128,133,8294⟩,
⟨22,0x11268,128,133,8304⟩,
⟨22,0x11349,128,133,8314⟩,
⟨22,0x111248,128,134,8338⟩,
⟨22,0x11358,128,134,8352⟩,
⟨22,0x111257,128,134,8376⟩,
⟨22,0x11367,128,135,8389⟩,
⟨22,0x111249,128,135,8402⟩,
⟨22,0x11359,128,135,8416⟩,
⟨22,0x111347,128,135,8423⟩,
⟨22,0x111258,128,135,8440⟩,
⟨22,0x11124a,128,136,8466⟩,
⟨22,0x111348,128,136,8487⟩,
⟨22,0x111259,128,136,8504⟩,
⟨22,0x11369,128,137,8517⟩,
⟨22,0x11124b,128,137,8530⟩,
⟨22,0x111268,128,137,8541⟩,
⟨22,0x111349,128,137,8551⟩,
⟨22,0x11125a,128,137,8568⟩,
⟨22,0x111358,128,138,8588⟩,
⟨22,0x11134a,128,138,8615⟩,
⟨22,0x11125b,128,138,8632⟩,
⟨22,0x111278,128,139,8643⟩,
⟨22,0x111359,128,139,8652⟩,
⟨22,0x111457,128,139,8673⟩,
⟨23,0x111247,128,139,8682⟩,
⟨22,0x111449,128,139,8700⟩,
⟨22,0x11135a,128,140,8716⟩,
⟨22,0x11134c,128,140,8743⟩,
⟨23,0x111248,128,140,8746⟩,
⟨22,0x111467,128,141,8774⟩,
⟨23,0x111257,128,141,8784⟩,
⟨23,0x111257,128,141,8784⟩,
⟨23,0x111249,128,141,8810⟩,
⟨23,0x111347,128,141,8831⟩,
⟨23,0x111258,128,142,8848⟩,
⟨23,0x111258,128,142,8848⟩,
⟨23,0x111267,128,142,8885⟩,
⟨23,0x111348,128,142,8895⟩,
⟨23,0x111259,128,143,8912⟩,
⟨23,0x111357,128,143,8932⟩,
⟨23,0x11124b,128,143,8938⟩,
⟨23,0x111349,128,143,8959⟩,
⟨23,0x11125a,128,144,8976⟩,
⟨23,0x111358,128,144,8996⟩,
⟨23,0x111269,128,144,9013⟩,
⟨23,0x111367,128,145,9034⟩,
⟨23,0x111448,128,145,9044⟩,
⟨23,0x111359,128,145,9060⟩,
⟨23,0x111359,128,145,9060⟩,
⟨23,0x11134b,128,145,9087⟩,
⟨24,0x111247,128,146,9097⟩,
⟨23,0x11135a,128,146,9124⟩,
⟨23,0x111458,128,146,9145⟩,
⟨24,0x111248,128,147,9161⟩,
⟨24,0x111248,128,147,9161⟩,
⟨23,0x11135b,128,147,9188⟩,
⟨24,0x111257,128,147,9198⟩,
⟨24,0x111257,128,147,9198⟩,
⟨24,0x111249,128,148,9225⟩,
⟨24,0x111347,128,148,9245⟩,
⟨24,0x111258,128,148,9262⟩,
⟨24,0x11124a,128,149,9289⟩,
⟨24,0x111267,128,149,9300⟩,
⟨24,0x111348,128,149,9309⟩,
⟨24,0x111259,128,149,9326⟩,
⟨24,0x111259,128,149,9326⟩,
⟨24,0x111268,128,150,9364⟩,
⟨24,0x111349,128,150,9373⟩,
⟨24,0x111277,128,150,9401⟩,
⟨24,0x111358,128,151,9411⟩,
⟨24,0x111269,128,151,9428⟩,
⟨24,0x11134a,128,151,9437⟩,
⟨24,0x111448,128,151,9458⟩,
⟨24,0x111278,128,151,9465⟩,
⟨24,0x11126a,128,152,9492⟩,
⟨24,0x111368,128,152,9512⟩,
⟨24,0x111279,128,152,9529⟩,
⟨24,0x11135a,128,153,9539⟩,
⟨24,0x111458,128,153,9559⟩,
⟨24,0x11134c,128,153,9565⟩,
⟨25,0x111248,128,153,9583⟩,
⟨25,0x111248,128,153,9583⟩,
⟨24,0x11126c,128,154,9620⟩,
⟨24,0x11136a,128,154,9640⟩,
⟨25,0x111249,128,154,9647⟩,
⟨24,0x11135c,128,155,9667⟩,
⟨25,0x111258,128,155,9685⟩,
⟨25,0x111258,128,155,9685⟩,
⟨25,0x11124a,128,155,9711⟩,
⟨25,0x11124a,128,155,9711⟩,
⟨25,0x111259,128,156,9749⟩,
⟨25,0x111259,128,156,9749⟩,
⟨25,0x111268,128,156,9786⟩,
⟨25,0x111349,128,157,9796⟩,
⟨25,0x11125a,128,157,9813⟩,
⟨25,0x11125a,128,157,9813⟩,
⟨25,0x111358,128,157,9833⟩,
⟨25,0x111269,128,157,9850⟩,
⟨25,0x11125b,128,158,9877⟩,
⟨25,0x111278,128,158,9888⟩,
⟨25,0x11126a,128,158,9914⟩,
⟨25,0x11134b,128,159,9924⟩,
⟨25,0x111449,128,159,9944⟩,
⟨25,0x111279,128,159,9952⟩,
⟨25,0x11135a,128,159,9961⟩,
⟨25,0x111458,128,159,9982⟩,
⟨25,0x111369,128,160,9999⟩,
⟨26,0x111248,128,160,10009⟩,
⟨25,0x11126c,128,160,10042⟩,
⟨25,0x11134d,128,161,10052⟩,
⟨25,0x11144b,128,161,10072⟩,
⟨26,0x111249,128,161,10073⟩,
⟨25,0x11135c,128,161,10089⟩,
⟨26,0x111258,128,162,10111⟩,
⟨25,0x11136b,128,162,10127⟩,
⟨26,0x11124a,128,162,10137⟩,
⟨26,0x111348,128,162,10158⟩,
⟨26,0x111259,128,163,10175⟩,
⟨26,0x111259,128,163,10175⟩,
⟨26,0x111268,128,163,10212⟩,
⟨26,0x111349,128,163,10222⟩,
⟨26,0x11125a,128,164,10239⟩,
⟨26,0x111358,128,164,10259⟩,
⟨26,0x111269,128,164,10276⟩,
⟨26,0x11134a,128,164,10286⟩,
⟨26,0x111278,128,165,10314⟩,
⟨26,0x111359,128,165,10323⟩,
⟨26,0x11126a,128,165,10340⟩,
⟨26,0x11134b,128,165,10350⟩,
⟨26,0x11125c,128,166,10367⟩,
⟨26,0x11135a,128,166,10387⟩,
⟨26,0x111458,128,166,10408⟩,
⟨26,0x111369,128,166,10425⟩,
⟨27,0x111248,128,167,10437⟩,
⟨26,0x11135b,128,167,10451⟩,
⟨26,0x11126c,128,167,10468⟩,
⟨26,0x11134d,128,167,10478⟩,
⟨26,0x11136a,128,167,10489⟩,
⟨27,0x111249,128,168,10501⟩,
⟨26,0x11145a,128,168,10536⟩,
⟨27,0x111258,128,168,10539⟩,
⟨27,0x11124a,128,169,10565⟩,
⟨27,0x11124a,128,169,10565⟩,
⟨27,0x111348,128,169,10586⟩,
⟨27,0x111259,128,169,10603⟩,
⟨27,0x111259,128,169,10603⟩,
⟨27,0x111268,128,170,10640⟩,
⟨27,0x111349,128,170,10650⟩,
⟨27,0x11125a,128,170,10667⟩,
⟨27,0x111358,128,171,10687⟩,
⟨27,0x111269,128,171,10704⟩,
⟨27,0x11134a,128,171,10714⟩,
⟨27,0x111448,128,171,10734⟩,
⟨27,0x111359,128,172,10751⟩,
⟨27,0x11126a,128,172,10768⟩,
⟨27,0x111368,128,172,10789⟩,
⟨27,0x111279,128,172,10806⟩,
⟨27,0x11135a,128,173,10815⟩,
⟨27,0x111458,128,173,10836⟩,
⟨27,0x111369,128,173,10853⟩,
⟨27,0x11144a,128,173,10862⟩,
⟨28,0x111248,128,173,10869⟩,
⟨27,0x111459,128,174,10900⟩,
⟨27,0x11136a,128,174,10917⟩,
⟨28,0x111249,128,174,10933⟩,
⟨27,0x111379,128,175,10954⟩,
⟨27,0x11145a,128,175,10964⟩,
⟨28,0x111258,128,175,10970⟩,
⟨28,0x111258,128,175,10970⟩,
⟨28,0x11124a,128,175,10997⟩,
⟨28,0x111348,128,176,11017⟩,
⟨28,0x112248,128,176,11048⟩,
⟨28,0x11124b,128,176,11061⟩,
⟨28,0x111349,128,177,11081⟩,
⟨28,0x111349,128,177,11081⟩,
⟨28,0x11125a,128,177,11098⟩,
⟨28,0x111358,128,177,11119⟩,
⟨28,0x111358,128,177,11119⟩,
⟨28,0x112258,128,178,11150⟩,
⟨28,0x11224a,128,178,11176⟩,
⟨28,0x111359,128,178,11183⟩,
⟨28,0x11134b,128,179,11209⟩,
⟨28,0x111368,128,179,11220⟩,
⟨28,0x111279,128,179,11237⟩,
⟨28,0x112268,128,179,11251⟩]
private def gridGridLow000 : Levels := (.branch 18874368 (.branch 13631488 (.branch 11534336 (.branch 10485760 (.constant 1079) (.constant 1140)) (.branch 12582912 (.constant 1343) (.constant 1240))) (.branch 15728640 (.branch 14680064 (.constant 1216) (.constant 1434)) (.branch 16777216 (.constant 1344) (.constant 1405)))) (.branch 27262976 (.branch 23068672 (.branch 20971520 (.constant 1460) (.constant 1563)) (.branch 25165824 (.constant 1629) (.constant 1680))) (.branch 31457280 (.branch 29360128 (.constant 1665) (.constant 1795)) (.branch 33554432 (.constant 1945) (.constant 1729)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow000 : Covered earlierBound 10000001 37748736 gridGridLow000 :=
  checked_window false inputsGridLow _ _ 0 gridGridLow000 (by decide +kernel)
private def gridGridLow016 : Levels := (.branch 75497472 (.branch 54525952 (.branch 46137344 (.branch 41943040 (.constant 1829) (.constant 1896)) (.branch 50331648 (.constant 2070) (.constant 2103))) (.branch 62914560 (.branch 58720256 (.constant 2252) (.constant 2125)) (.branch 67108864 (.constant 2441) (.constant 2170)))) (.branch 109051904 (.branch 92274688 (.branch 83886080 (.constant 2165) (.constant 2565)) (.branch 100663296 (.constant 2518) (.constant 2554))) (.branch 125829120 (.branch 117440512 (.constant 2828) (.constant 3002)) (.branch 134217728 (.constant 2891) (.constant 2755)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow016 : Covered earlierBound 37748736 150994944 gridGridLow016 :=
  checked_window false inputsGridLow _ _ 16 gridGridLow016 (by decide +kernel)
private def gridGridLow032 : Levels := (.branch 301989888 (.branch 218103808 (.branch 184549376 (.branch 167772160 (.constant 2863) (.constant 3220)) (.branch 201326592 (.constant 3404) (.constant 3518))) (.branch 251658240 (.branch 234881024 (.constant 3356) (.constant 3776)) (.branch 268435456 (.constant 4084) (.constant 3630)))) (.branch 436207616 (.branch 369098752 (.branch 335544320 (.constant 4148) (.constant 4115)) (.branch 402653184 (.constant 4280) (.constant 4288))) (.branch 503316480 (.branch 469762048 (.constant 4748) (.constant 4752)) (.branch 536870912 (.constant 4981) (.constant 4542)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow032 : Covered earlierBound 150994944 603979776 gridGridLow032 :=
  checked_window false inputsGridLow _ _ 32 gridGridLow032 (by decide +kernel)
private def gridGridLow048 : Levels := (.branch 1207959552 (.branch 872415232 (.branch 738197504 (.branch 671088640 (.constant 5223) (.constant 5867)) (.branch 805306368 (.constant 5378) (.constant 5317))) (.branch 1006632960 (.branch 939524096 (.constant 5794) (.constant 5657)) (.branch 1073741824 (.constant 6347) (.constant 5722)))) (.branch 1744830464 (.branch 1476395008 (.branch 1342177280 (.constant 6603) (.constant 7163)) (.branch 1610612736 (.constant 6566) (.constant 7223))) (.branch 2013265920 (.branch 1879048192 (.constant 7426) (.constant 6931)) (.branch 2147483648 (.constant 8140) (.constant 8206)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow048 : Covered earlierBound 603979776 2415919104 gridGridLow048 :=
  checked_window false inputsGridLow _ _ 48 gridGridLow048 (by decide +kernel)
private def gridGridLow064 : Levels := (.branch 4831838208 (.branch 3489660928 (.branch 2952790016 (.branch 2684354560 (.constant 8072) (.constant 8697)) (.branch 3221225472 (.constant 8553) (.constant 8827))) (.branch 4026531840 (.branch 3758096384 (.constant 9085) (.constant 10037)) (.branch 4294967296 (.constant 9961) (.constant 10874)))) (.branch 6979321856 (.branch 5905580032 (.branch 5368709120 (.constant 10028) (.constant 10640)) (.branch 6442450944 (.constant 10808) (.constant 11858))) (.branch 8053063680 (.branch 7516192768 (.constant 11125) (.constant 13380)) (.branch 8589934592 (.constant 12544) (.constant 13318)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow064 : Covered earlierBound 2415919104 9663676416 gridGridLow064 :=
  checked_window false inputsGridLow _ _ 64 gridGridLow064 (by decide +kernel)
private def gridGridLow080 : Levels := (.branch 19327352832 (.branch 13958643712 (.branch 11811160064 (.branch 10737418240 (.constant 14278) (.constant 14376)) (.branch 12884901888 (.constant 13246) (.constant 15276))) (.branch 16106127360 (.branch 15032385536 (.constant 16072) (.constant 16393)) (.branch 17179869184 (.constant 15369) (.constant 16193)))) (.branch 27917287424 (.branch 23622320128 (.branch 21474836480 (.constant 17498) (.constant 17558)) (.branch 25769803776 (.constant 19141) (.constant 18722))) (.branch 32212254720 (.branch 30064771072 (.constant 19219) (.constant 20416)) (.branch 34359738368 (.constant 19140) (.constant 19846)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow080 : Covered earlierBound 9663676416 38654705664 gridGridLow080 :=
  checked_window false inputsGridLow _ _ 80 gridGridLow080 (by decide +kernel)
private def gridGridLow096 : Levels := (.branch 77309411328 (.branch 55834574848 (.branch 47244640256 (.branch 42949672960 (.constant 20500) (.constant 21948)) (.branch 51539607552 (.constant 22901) (.constant 24065))) (.branch 64424509440 (.branch 60129542144 (.constant 22346) (.constant 25035)) (.branch 68719476736 (.constant 27824) (.constant 24732)))) (.branch 111669149696 (.branch 94489280512 (.branch 85899345920 (.constant 24668) (.constant 28164)) (.branch 103079215104 (.constant 29256) (.constant 29530))) (.branch 128849018880 (.branch 120259084288 (.constant 32680) (.constant 32587)) (.branch 137438953472 (.constant 34149) (.constant 30354)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow096 : Covered earlierBound 38654705664 154618822656 gridGridLow096 :=
  checked_window false inputsGridLow _ _ 96 gridGridLow096 (by decide +kernel)
private def gridGridLow112 : Levels := (.branch 223338299392 (.branch 188978561024 (.branch 171798691840 (.constant 36093) (.constant 34588)) (.branch 206158430208 (.constant 37786) (.constant 38388))) (.branch 257698037760 (.branch 240518168576 (.constant 40131) (.constant 39057)) (.branch 274877906944 (.constant 40086) (.constant 43761))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow112 : Covered earlierBound 154618822656 309237645312 gridGridLow112 :=
  checked_window false inputsGridLow _ _ 112 gridGridLow112 (by decide +kernel)
private def gridGridLow120 : Levels := (.branch 446676598784 (.branch 377957122048 (.branch 343597383680 (.constant 43252) (.constant 46418)) (.branch 412316860416 (.constant 46430) (.constant 47178))) (.branch 515396075520 (.branch 481036337152 (.constant 52210) (.constant 53732)) (.branch 549755813888 (.constant 50374) (.branch 618475290624 (.constant 52495) (.constant 57686)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow120 : Covered earlierBound 309237645312 687194767360 gridGridLow120 :=
  checked_window false inputsGridLow _ _ 120 gridGridLow120 (by decide +kernel)
private def gridGridLow129 : Levels := (.branch 1374389534720 (.branch 962072674304 (.branch 824633720832 (.branch 755914244096 (.constant 57059) (.constant 62329)) (.branch 893353197568 (.constant 61867) (.constant 64190))) (.branch 1099511627776 (.branch 1030792151040 (.constant 64466) (.constant 62096)) (.branch 1236950581248 (.constant 65604) (.constant 69235)))) (.branch 1924145348608 (.branch 1649267441664 (.branch 1511828488192 (.constant 71308) (.constant 76669)) (.branch 1786706395136 (.constant 74262) (.constant 75507))) (.branch 2199023255552 (.branch 2061584302080 (.constant 78597) (.constant 76383)) (.branch 2473901162496 (.constant 78771) (.constant 80758)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow129 : Covered earlierBound 687194767360 2748779069440 gridGridLow129 :=
  checked_window false inputsGridLow _ _ 129 gridGridLow129 (by decide +kernel)
private def gridGridLow145 : Levels := (.branch 5497558138880 (.branch 3848290697216 (.branch 3298534883328 (.branch 3023656976384 (.constant 85623) (.constant 90230)) (.branch 3573412790272 (.constant 97404) (.constant 90446))) (.branch 4398046511104 (.branch 4123168604160 (.constant 94420) (.constant 100287)) (.branch 4947802324992 (.constant 91153) (.constant 100004)))) (.branch 7696581394432 (.branch 6597069766656 (.branch 6047313952768 (.constant 118569) (.constant 108689)) (.branch 7146825580544 (.constant 119907) (.constant 123779))) (.branch 8796093022208 (.branch 8246337208320 (.constant 137355) (.constant 128771)) (.branch 9895604649984 (.constant 114463) (.constant 129610)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow145 : Covered earlierBound 2748779069440 10995116277760 gridGridLow145 :=
  checked_window false inputsGridLow _ _ 145 gridGridLow145 (by decide +kernel)
private def gridGridLow161 : Levels := (.branch 21990232555520 (.branch 15393162788864 (.branch 13194139533312 (.branch 12094627905536 (.constant 146020) (.constant 133851)) (.branch 14293651161088 (.constant 141262) (.constant 152516))) (.branch 17592186044416 (.branch 16492674416640 (.constant 165139) (.constant 158303)) (.branch 19791209299968 (.constant 155940) (.constant 159702)))) (.branch 30786325577728 (.branch 26388279066624 (.branch 24189255811072 (.constant 172101) (.constant 194662)) (.branch 28587302322176 (.constant 179688) (.constant 179855))) (.branch 35184372088832 (.branch 32985348833280 (.constant 191409) (.constant 195148)) (.branch 39582418599936 (.constant 205104) (.constant 188336)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow161 : Covered earlierBound 10995116277760 43980465111040 gridGridLow161 :=
  checked_window false inputsGridLow _ _ 161 gridGridLow161 (by decide +kernel)
private def gridGridLow177 : Levels := (.branch 61572651155456 (.branch 52776558133248 (.branch 48378511622144 (.constant 217745) (.constant 239979)) (.branch 57174604644352 (.constant 221519) (.constant 227605))) (.branch 70368744177664 (.branch 65970697666560 (.constant 252413) (.constant 236638)) (.branch 79164837199872 (.constant 246886) (.constant 251848))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow177 : Covered earlierBound 43980465111040 87960930222080 gridGridLow177 :=
  checked_window false inputsGridLow _ _ 177 gridGridLow177 (by decide +kernel)
private def gridGridLow185 : Levels := (.branch 123145302310912 (.branch 105553116266496 (.branch 96757023244288 (.constant 268497) (.constant 283192)) (.branch 114349209288704 (.constant 291463) (.constant 319787))) (.branch 140737488355328 (.branch 131941395333120 (.constant 303911) (.constant 291522)) (.branch 158329674399744 (.constant 288651) (.branch 175921860444160 (.constant 303247) (.constant 317540)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow185 : Covered earlierBound 87960930222080 193514046488576 gridGridLow185 :=
  checked_window false inputsGridLow _ _ 185 gridGridLow185 (by decide +kernel)
private def gridGridLow194 : Levels := (.branch 387028092977152 (.branch 263882790666240 (.branch 228698418577408 (.branch 211106232532992 (.constant 337844) (.constant 355300)) (.branch 246290604621824 (.constant 385157) (.constant 359480))) (.branch 316659348799488 (.branch 281474976710656 (.constant 384164) (.constant 400445)) (.branch 351843720888320 (.constant 360400) (.constant 418124)))) (.branch 527765581332480 (.branch 457396837154816 (.branch 422212465065984 (.constant 399727) (.constant 428052)) (.branch 492581209243648 (.constant 450622) (.constant 478586))) (.branch 633318697598976 (.branch 562949953421312 (.constant 462931) (.constant 473046)) (.branch 703687441776640 (.constant 492377) (.constant 503904)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow194 : Covered earlierBound 193514046488576 774056185954304 gridGridLow194 :=
  checked_window false inputsGridLow _ _ 194 gridGridLow194 (by decide +kernel)
private def gridGridLow210 : Levels := (.branch 1548112371908608 (.branch 1055531162664960 (.branch 914793674309632 (.branch 844424930131968 (.constant 526576) (.constant 537863)) (.branch 985162418487296 (.constant 601402) (.constant 565544))) (.branch 1266637395197952 (.branch 1125899906842624 (.constant 538749) (.constant 548066)) (.branch 1407374883553280 (.constant 657229) (.constant 597481)))) (.branch 2111062325329920 (.branch 1829587348619264 (.branch 1688849860263936 (.constant 720371) (.constant 664958)) (.branch 1970324836974592 (.constant 725078) (.constant 676739))) (.branch 2533274790395904 (.branch 2251799813685248 (.constant 719391) (.constant 749860)) (.branch 2814749767106560 (.constant 776989) (.constant 816950)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow210 : Covered earlierBound 774056185954304 3096224743817216 gridGridLow210 :=
  checked_window false inputsGridLow _ _ 210 gridGridLow210 (by decide +kernel)
private def gridGridLow226 : Levels := (.branch 6192449487634432 (.branch 4222124650659840 (.branch 3659174697238528 (.branch 3377699720527872 (.constant 868761) (.constant 801934)) (.branch 3940649673949184 (.constant 849056) (.constant 901842))) (.branch 5066549580791808 (.branch 4503599627370496 (.constant 867744) (.constant 886753)) (.branch 5629499534213120 (.constant 928176) (.constant 966329)))) (.branch 8444249301319680 (.branch 7318349394477056 (.branch 6755399441055744 (.constant 1010579) (.constant 1014458)) (.branch 7881299347898368 (.constant 1024418) (.constant 1066848))) (.branch 10133099161583616 (.branch 9007199254740992 (.constant 1156842) (.constant 1028304)) (.branch 11258999068426240 (.constant 1098179) (.constant 1148801)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow226 : Covered earlierBound 3096224743817216 12384898975268864 gridGridLow226 :=
  checked_window false inputsGridLow _ _ 226 gridGridLow226 (by decide +kernel)
private def gridGridLow242 : Levels := (.branch 16888498602639360 (.branch 14636698788954112 (.branch 13510798882111488 (.constant 1191866) (.constant 1309132)) (.branch 15762598695796736 (.constant 1296535) (.constant 1251687))) (.branch 20266198323167232 (.branch 18014398509481984 (.constant 1369153) (.constant 1476920)) (.branch 22517998136852480 (.constant 1329228) (.constant 1551640))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow242 : Covered earlierBound 12384898975268864 24769797950537728 gridGridLow242 :=
  checked_window false inputsGridLow _ _ 242 gridGridLow242 (by decide +kernel)
private def gridGridLow250 : Levels := (.branch 33776997205278720 (.branch 29273397577908224 (.branch 27021597764222976 (.constant 1422336) (.constant 1580335)) (.branch 31525197391593472 (.constant 1673481) (.constant 1777651))) (.branch 40532396646334464 (.branch 36028797018963968 (.constant 1666548) (.constant 1748430)) (.branch 45035996273704960 (.constant 1830264) (.branch 49539595901075456 (.constant 1873534) (.constant 1947922)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow250 : Covered earlierBound 24769797950537728 54043195528445952 gridGridLow250 :=
  checked_window false inputsGridLow _ _ 250 gridGridLow250 (by decide +kernel)
private def gridGridLow259 : Levels := (.branch 108086391056891904 (.branch 72057594037927936 (.branch 63050394783186944 (.branch 58546795155816448 (.constant 2001380) (.constant 2020909)) (.branch 67553994410557440 (.constant 2104998) (.constant 2007102))) (.branch 90071992547409920 (.branch 81064793292668928 (.constant 2029135) (.constant 2167544)) (.branch 99079191802150912 (.constant 2192529) (.constant 2352857)))) (.branch 144115188075855872 (.branch 126100789566373888 (.branch 117093590311632896 (.constant 2664725) (.constant 2474387)) (.branch 135107988821114880 (.constant 2486138) (.constant 2424934))) (.branch 180143985094819840 (.branch 162129586585337856 (.constant 2403699) (.constant 2706721)) (.branch 198158383604301824 (.constant 2597844) (.constant 2881187)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow259 : Covered earlierBound 54043195528445952 216172782113783808 gridGridLow259 :=
  checked_window false inputsGridLow _ _ 259 gridGridLow259 (by decide +kernel)
private def gridGridLow275 : Levels := (.branch 432345564227567616 (.branch 288230376151711744 (.branch 252201579132747776 (.branch 234187180623265792 (.constant 3219334) (.constant 2989382)) (.branch 270215977642229760 (.constant 3182423) (.constant 3377181))) (.branch 360287970189639680 (.branch 324259173170675712 (.constant 3001938) (.constant 3394190)) (.branch 396316767208603648 (.constant 3391327) (.constant 3481659)))) (.branch 576460752303423488 (.branch 504403158265495552 (.branch 468374361246531584 (.constant 3752603) (.constant 3789543)) (.branch 540431955284459520 (.constant 3846091) (.constant 4002523))) (.branch 720575940379279360 (.branch 648518346341351424 (.constant 3619801) (.constant 4102682)) (.branch 792633534417207296 (.constant 4231333) (.constant 4244042)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow275 : Covered earlierBound 216172782113783808 864691128455135232 gridGridLow275 :=
  checked_window false inputsGridLow _ _ 275 gridGridLow275 (by decide +kernel)
private def gridGridLow291 : Levels := (.branch 1729382256910270464 (.branch 1152921504606846976 (.branch 1008806316530991104 (.branch 936748722493063168 (.constant 4431399) (.constant 5102001)) (.branch 1080863910568919040 (.constant 4850868) (.constant 4731992))) (.branch 1441151880758558720 (.branch 1297036692682702848 (.constant 4376618) (.constant 5583037)) (.branch 1585267068834414592 (.constant 5116093) (.constant 5977280)))) (.branch 2305843009213693952 (.branch 2017612633061982208 (.branch 1873497444986126336 (.constant 5517489) (.constant 6168643)) (.branch 2161727821137838080 (.constant 6568042) (.constant 6157539))) (.branch 2882303761517117440 (.branch 2594073385365405696 (.constant 6229940) (.constant 6620695)) (.branch 3170534137668829184 (.constant 7001561) (.constant 7228193)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow291 : Covered earlierBound 864691128455135232 3458764513820540928 gridGridLow291 :=
  checked_window false inputsGridLow _ _ 291 gridGridLow291 (by decide +kernel)
private def gridGridLow307 : Levels := (.branch 4611686018427387904 (.branch 4035225266123964416 (.branch 3746994889972252672 (.constant 6672178) (.constant 7196956)) (.branch 4323455642275676160 (.constant 7943310) (.constant 7446853))) (.branch 5764607523034234880 (.branch 5188146770730811392 (.constant 7389275) (.constant 7694064)) (.branch 6341068275337658368 (.constant 8305322) (.constant 8434949))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow307 : Covered earlierBound 3458764513820540928 6917529027641081856 gridGridLow307 :=
  checked_window false inputsGridLow _ _ 307 gridGridLow307 (by decide +kernel)
private def gridGridLow315 : Levels := (.branch 9223372036854775808 (.branch 8070450532247928832 (.branch 7493989779944505344 (.constant 8097525) (.constant 8503016)) (.branch 8646911284551352320 (.constant 10280328) (.constant 9637808))) (.branch 11529215046068469760 (.branch 10376293541461622784 (.constant 8696087) (.constant 9128561)) (.branch 12682136550675316736 (.constant 10960833) (.branch 13835058055282163712 (.constant 10047430) (.constant 9775378)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow315 : Covered earlierBound 6917529027641081856 14987979559889010688 gridGridLow315 :=
  checked_window false inputsGridLow _ _ 315 gridGridLow315 (by decide +kernel)
private def gridGridLow324 : Levels := (.branch 29975959119778021376 (.branch 20752587082923245568 (.branch 17293822569102704640 (.branch 16140901064495857664 (.constant 11006071) (.constant 12437530)) (.branch 18446744073709551616 (.constant 11660184) (.constant 11760947))) (.branch 25364273101350633472 (.branch 23058430092136939520 (.constant 12048539) (.constant 13007009)) (.branch 27670116110564327424 (.constant 13795144) (.constant 12733979)))) (.branch 41505174165846491136 (.branch 34587645138205409280 (.branch 32281802128991715328 (.constant 14558318) (.constant 14521870)) (.branch 36893488147419103232 (.constant 14725321) (.constant 14232642))) (.branch 50728546202701266944 (.branch 46116860184273879040 (.constant 15938595) (.constant 15124605)) (.branch 55340232221128654848 (.constant 17069664) (.constant 16002801)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow324 : Covered earlierBound 14987979559889010688 59951918239556042752 gridGridLow324 :=
  checked_window false inputsGridLow _ _ 324 gridGridLow324 (by decide +kernel)
private def gridGridLow340 : Levels := (.branch 119903836479112085504 (.branch 83010348331692982272 (.branch 69175290276410818560 (.branch 64563604257983430656 (.constant 17619506) (.constant 17166187)) (.branch 73786976294838206464 (.constant 17591484) (.constant 17799539))) (.branch 101457092405402533888 (.branch 92233720368547758080 (.constant 18921372) (.constant 20012045)) (.branch 110680464442257309696 (.constant 20662214) (.constant 19372678)))) (.branch 166020696663385964544 (.branch 138350580552821637120 (.branch 129127208515966861312 (.constant 20580895) (.constant 20890715)) (.branch 147573952589676412928 (.constant 21295517) (.constant 21134371))) (.branch 202914184810805067776 (.branch 184467440737095516160 (.constant 22008573) (.constant 23763381)) (.branch 221360928884514619392 (.constant 24139668) (.constant 23308091)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow340 : Covered earlierBound 59951918239556042752 239807672958224171008 gridGridLow340 :=
  checked_window false inputsGridLow _ _ 340 gridGridLow340 (by decide +kernel)
private def gridGridLow356 : Levels := (.branch 479615345916448342016 (.branch 332041393326771929088 (.branch 276701161105643274240 (.branch 258254417031933722624 (.constant 24334456) (.constant 24813003)) (.branch 295147905179352825856 (.constant 28096478) (.constant 25039764))) (.branch 405828369621610135552 (.branch 368934881474191032320 (.constant 26138486) (.constant 27384851)) (.branch 442721857769029238784 (.constant 29303576) (.constant 28013449)))) (.branch 664082786653543858176 (.branch 553402322211286548480 (.branch 516508834063867445248 (.constant 32286235) (.constant 30133819)) (.branch 590295810358705651712 (.constant 34023780) (.constant 34513374))) (.branch 811656739243220271104 (.branch 737869762948382064640 (.constant 35359321) (.constant 32144837)) (.branch 885443715538058477568 (.constant 36857336) (.constant 37384230)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow356 : Covered earlierBound 239807672958224171008 959230691832896684032 gridGridLow356 :=
  checked_window false inputsGridLow _ _ 356 gridGridLow356 (by decide +kernel)
private def gridGridLow372 : Levels := (.branch 1328165573307087716352 (.branch 1106804644422573096960 (.branch 1033017668127734890496 (.constant 39102834) (.constant 41422711)) (.branch 1180591620717411303424 (.constant 39769331) (.constant 41803031))) (.branch 1623313478486440542208 (.branch 1475739525896764129280 (.constant 42009340) (.constant 44191384)) (.branch 1770887431076116955136 (.constant 44646062) (.constant 47033350))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow372 : Covered earlierBound 959230691832896684032 1918461383665793368064 gridGridLow372 :=
  checked_window false inputsGridLow _ _ 372 gridGridLow372 (by decide +kernel)
private def gridGridLow380 : Levels := (.branch 2656331146614175432704 (.branch 2213609288845146193920 (.branch 2066035336255469780992 (.constant 45950296) (.constant 50178443)) (.branch 2361183241434822606848 (.constant 47042290) (.constant 48874065))) (.branch 3246626956972881084416 (.branch 2951479051793528258560 (.constant 51660220) (.constant 52514052)) (.branch 3541774862152233910272 (.constant 53631413) (.branch 3836922767331586736128 (.constant 62184000) (.constant 57742286)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow380 : Covered earlierBound 1918461383665793368064 4132070672510939561984 gridGridLow380 :=
  checked_window false inputsGridLow _ _ 380 gridGridLow380 (by decide +kernel)
private def gridGridLow389 : Levels := (.branch 8264141345021879123968 (.branch 5902958103587056517120 (.branch 4722366482869645213696 (.branch 4427218577690292387840 (.constant 58675504) (.constant 64601961)) (.branch 5312662293228350865408 (.constant 57423965) (.constant 62590635))) (.branch 7083549724304467820544 (.branch 6493253913945762168832 (.constant 64587038) (.constant 67397836)) (.branch 7673845534663173472256 (.constant 73908976) (.constant 72674092)))) (.branch 11805916207174113034240 (.branch 9444732965739290427392 (.branch 8854437155380584775680 (.constant 74122759) (.constant 78280545)) (.branch 10625324586456701730816 (.constant 69582707) (.constant 79615858))) (.branch 14167099448608935641088 (.branch 12986507827891524337664 (.constant 78267342) (.constant 81622002)) (.branch 15347691069326346944512 (.constant 86049204) (.constant 88074671)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow389 : Covered earlierBound 4132070672510939561984 16528282690043758247936 gridGridLow389 :=
  checked_window false inputsGridLow _ _ 389 gridGridLow389 (by decide +kernel)
private def gridGridLow405 : Levels := (.branch 33056565380087516495872 (.branch 23611832414348226068480 (.branch 18889465931478580854784 (.branch 17708874310761169551360 (.constant 88117094) (.constant 92050470)) (.branch 21250649172913403461632 (.constant 85166982) (.constant 94655957))) (.branch 28334198897217871282176 (.branch 25973015655783048675328 (.constant 99579465) (.constant 98934672)) (.branch 30695382138652693889024 (.constant 102308553) (.constant 105285687)))) (.branch 47223664828696452136960 (.branch 37778931862957161709568 (.branch 35417748621522339102720 (.constant 101679083) (.constant 120655860)) (.branch 42501298345826806923264 (.constant 107249654) (.constant 109235967))) (.branch 56668397794435742564352 (.branch 51946031311566097350656 (.constant 118413334) (.constant 124590814)) (.branch 61390764277305387778048 (.constant 118072709) (.constant 138768937)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow405 : Covered earlierBound 16528282690043758247936 66113130760175032991744 gridGridLow405 :=
  checked_window false inputsGridLow _ _ 405 gridGridLow405 (by decide +kernel)
private def gridGridLow421 : Levels := (.branch 132226261520350065983488 (.branch 94447329657392904273920 (.branch 75557863725914323419136 (.branch 70835497243044678205440 (.constant 129517675) (.constant 143482766)) (.branch 85002596691653613846528 (.constant 127540236) (.constant 150467933))) (.branch 113336795588871485128704 (.branch 103892062623132194701312 (.constant 136789030) (.constant 158574281)) (.branch 122781528554610775556096 (.constant 159151241) (.constant 165042284)))) (.branch 188894659314785808547840 (.branch 151115727451828646838272 (.branch 141670994486089356410880 (.constant 154039465) (.constant 167121749)) (.branch 170005193383307227693056 (.constant 163765815) (.constant 176107952))) (.branch 226673591177742970257408 (.branch 207784125246264389402624 (.constant 167543293) (.constant 188623005)) (.branch 245563057109221551112192 (.constant 186282583) (.constant 194851192)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow421 : Covered earlierBound 66113130760175032991744 264452523040700131966976 gridGridLow421 :=
  checked_window false inputsGridLow _ _ 421 gridGridLow421 (by decide +kernel)
private def gridGridLow437 : Levels := (.branch 377789318629571617095680 (.branch 302231454903657293676544 (.branch 283341988972178712821760 (.constant 190345182) (.constant 198797896)) (.branch 340010386766614455386112 (.constant 196949989) (.constant 204019907))) (.branch 453347182355485940514816 (.branch 415568250492528778805248 (.constant 214054751) (.constant 217801758)) (.branch 491126114218443102224384 (.constant 212555761) (.constant 228121224))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow437 : Covered earlierBound 264452523040700131966976 528905046081400263933952 gridGridLow437 :=
  checked_window false inputsGridLow _ _ 437 gridGridLow437 (by decide +kernel)
private def gridGridLow445 : Levels := (.branch 755578637259143234191360 (.branch 604462909807314587353088 (.branch 566683977944357425643520 (.constant 243193736) (.constant 229560838)) (.branch 680020773533228910772224 (.constant 263376758) (.constant 238864684))) (.branch 906694364710971881029632 (.branch 831136500985057557610496 (.constant 254670959) (.constant 271649998)) (.branch 982252228436886204448768 (.constant 282504797) (.branch 1057810092162800527867904 (.constant 262325883) (.constant 309688288)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow445 : Covered earlierBound 528905046081400263933952 1133367955888714851287040 gridGridLow445 :=
  checked_window false inputsGridLow _ _ 445 gridGridLow445 (by decide +kernel)
private def gridGridLow454 : Levels := (.branch 2266735911777429702574080 (.branch 1662273001970115115220992 (.branch 1360041547066457821544448 (.branch 1208925819614629174706176 (.constant 315668582) (.constant 313386566)) (.branch 1511157274518286468382720 (.constant 326417491) (.constant 327166821))) (.branch 1964504456873772408897536 (.branch 1813388729421943762059264 (.constant 323248216) (.constant 346235811)) (.branch 2115620184325601055735808 (.constant 361266487) (.constant 368539125)))) (.branch 3324546003940230230441984 (.branch 2720083094132915643088896 (.branch 2417851639229258349412352 (.constant 369664955) (.constant 362002453)) (.branch 3022314549036572936765440 (.constant 388459508) (.constant 393658924))) (.branch 3929008913747544817795072 (.branch 3626777458843887524118528 (.constant 415335463) (.constant 447915148)) (.branch 4231240368651202111471616 (.constant 423111243) (.constant 425774054)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow454 : Covered earlierBound 1133367955888714851287040 4533471823554859405148160 gridGridLow454 :=
  checked_window false inputsGridLow _ _ 454 gridGridLow454 (by decide +kernel)
private def gridGridLow470 : Levels := (.branch 9066943647109718810296320 (.branch 6649092007880460460883968 (.branch 5440166188265831286177792 (.branch 4835703278458516698824704 (.constant 422042689) (.constant 425358422)) (.branch 6044629098073145873530880 (.constant 451156391) (.constant 468571328))) (.branch 7858017827495089635590144 (.branch 7253554917687775048237056 (.constant 488654062) (.constant 533141663)) (.branch 8462480737302404222943232 (.constant 495060115) (.constant 537688209)))) (.branch 13298184015760920921767936 (.branch 10880332376531662572355584 (.branch 9671406556917033397649408 (.constant 567937092) (.constant 504832971)) (.branch 12089258196146291747061760 (.constant 574792929) (.constant 568128652))) (.branch 15716035654990179271180288 (.branch 14507109835375550096474112 (.constant 581687517) (.constant 621435329)) (.branch 16924961474604808445886464 (.constant 636273643) (.constant 640086993)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow470 : Covered earlierBound 4533471823554859405148160 18133887294219437620592640 gridGridLow470 :=
  checked_window false inputsGridLow _ _ 470 gridGridLow470 (by decide +kernel)
private def gridGridLow486 : Levels := (.branch 36267774588438875241185280 (.branch 26596368031521841843535872 (.branch 21760664753063325144711168 (.branch 19342813113834066795298816 (.constant 665361533) (.constant 695558737)) (.branch 24178516392292583494123520 (.constant 684301143) (.constant 723934785))) (.branch 31432071309980358542360576 (.branch 29014219670751100192948224 (.constant 719607146) (.constant 739853239)) (.branch 33849922949209616891772928 (.constant 765938826) (.constant 822792930)))) (.branch 53192736063043683687071744 (.branch 43521329506126650289422336 (.branch 38685626227668133590597632 (.constant 792211100) (.constant 818340160)) (.branch 48357032784585166988247040 (.constant 830987816) (.constant 861976987))) (.branch 62864142619960717084721152 (.branch 58028439341502200385896448 (.constant 951247960) (.constant 915441144)) (.branch 67699845898419233783545856 (.constant 912047061) (.constant 983811599)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow486 : Covered earlierBound 18133887294219437620592640 72535549176877750482370560 gridGridLow486 :=
  checked_window false inputsGridLow _ _ 486 gridGridLow486 (by decide +kernel)
private def gridGridLow502 : Levels := (.branch 106385472126087367374143488 (.branch 87042659012253300578844672 (.branch 77371252455336267181195264 (.constant 922323374) (.constant 974425471)) (.branch 96714065569170333976494080 (.constant 1015016513) (.constant 1163272706))) (.branch 125728285239921434169442304 (.branch 116056878683004400771792896 (.constant 1114765221) (.constant 1210198396)) (.branch 135399691796838467567091712 (.constant 1123755653) (.constant 1171565666))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow502 : Covered earlierBound 72535549176877750482370560 145071098353755500964741120 gridGridLow502 :=
  checked_window false inputsGridLow _ _ 502 gridGridLow502 (by decide +kernel)
private def gridGridLow510 : Levels := (.branch 212770944252174734748286976 (.branch 174085318024506601157689344 (.branch 154742504910672534362390528 (.constant 1278187053) (.constant 1136166270)) (.branch 193428131138340667952988160 (.constant 1289112047) (.constant 1385359073))) (.branch 251456570479842868338884608 (.branch 232113757366008801543585792 (.constant 1320832505) (.constant 1418437564)) (.branch 270799383593676935134183424 (.constant 1432544034) (.branch 290142196707511001929482240 (.constant 1450064208) (.constant 1580259303)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridLow510 : Covered earlierBound 145071098353755500964741120 309485009821345068724781056 gridGridLow510 :=
  checked_window false inputsGridLow _ _ 510 gridGridLow510 (by decide +kernel)
def lowerLevels : Levels := (.branch 54043195528445952 (.branch 687194767360 (.branch 2415919104 (.branch 150994944 (.branch 37748736 gridGridLow000 gridGridLow016) (.branch 603979776 gridGridLow032 gridGridLow048)) (.branch 38654705664 (.branch 9663676416 gridGridLow064 gridGridLow080) (.branch 154618822656 gridGridLow096 (.branch 309237645312 gridGridLow112 gridGridLow120)))) (.branch 193514046488576 (.branch 10995116277760 (.branch 2748779069440 gridGridLow129 gridGridLow145) (.branch 43980465111040 gridGridLow161 (.branch 87960930222080 gridGridLow177 gridGridLow185))) (.branch 3096224743817216 (.branch 774056185954304 gridGridLow194 gridGridLow210) (.branch 12384898975268864 gridGridLow226 (.branch 24769797950537728 gridGridLow242 gridGridLow250))))) (.branch 4132070672510939561984 (.branch 14987979559889010688 (.branch 864691128455135232 (.branch 216172782113783808 gridGridLow259 gridGridLow275) (.branch 3458764513820540928 gridGridLow291 (.branch 6917529027641081856 gridGridLow307 gridGridLow315))) (.branch 239807672958224171008 (.branch 59951918239556042752 gridGridLow324 gridGridLow340) (.branch 959230691832896684032 gridGridLow356 (.branch 1918461383665793368064 gridGridLow372 gridGridLow380)))) (.branch 1133367955888714851287040 (.branch 66113130760175032991744 (.branch 16528282690043758247936 gridGridLow389 gridGridLow405) (.branch 264452523040700131966976 gridGridLow421 (.branch 528905046081400263933952 gridGridLow437 gridGridLow445))) (.branch 18133887294219437620592640 (.branch 4533471823554859405148160 gridGridLow454 gridGridLow470) (.branch 72535549176877750482370560 gridGridLow486 (.branch 145071098353755500964741120 gridGridLow502 gridGridLow510))))))
set_option maxRecDepth 50000 in
def lowerLevels_witness : Covered earlierBound 10000001 309485009821345068724781056 lowerLevels := (join_covered (join_covered (join_covered (join_covered (join_covered wGridLow000 wGridLow016) (join_covered wGridLow032 wGridLow048)) (join_covered (join_covered wGridLow064 wGridLow080) (join_covered wGridLow096 (join_covered wGridLow112 wGridLow120)))) (join_covered (join_covered (join_covered wGridLow129 wGridLow145) (join_covered wGridLow161 (join_covered wGridLow177 wGridLow185))) (join_covered (join_covered wGridLow194 wGridLow210) (join_covered wGridLow226 (join_covered wGridLow242 wGridLow250))))) (join_covered (join_covered (join_covered (join_covered wGridLow259 wGridLow275) (join_covered wGridLow291 (join_covered wGridLow307 wGridLow315))) (join_covered (join_covered wGridLow324 wGridLow340) (join_covered wGridLow356 (join_covered wGridLow372 wGridLow380)))) (join_covered (join_covered (join_covered wGridLow389 wGridLow405) (join_covered wGridLow421 (join_covered wGridLow437 wGridLow445))) (join_covered (join_covered wGridLow454 wGridLow470) (join_covered wGridLow486 (join_covered wGridLow502 wGridLow510))))))
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def floorLevels : Levels := (.branch 29273397577908224 (.branch 1099511627776 (.branch 3758096384 (.branch 109051904 (.branch 29360128 (.branch 16777216 (.branch 11534336 (.branch 10485760 (.constant 1079) (.constant 1140)) (.branch 14680064 (.constant 1216) (.constant 1344))) (.branch 20971520 (.branch 18874368 (.constant 1405) (.constant 1460)) (.branch 23068672 (.constant 1563) (.branch 25165824 (.constant 1629) (.constant 1665))))) (.branch 50331648 (.branch 41943040 (.branch 37748736 (.constant 1729) (.constant 1829)) (.branch 46137344 (.constant 1896) (.constant 2070))) (.branch 62914560 (.branch 54525952 (.constant 2103) (.constant 2125)) (.branch 83886080 (.constant 2165) (.branch 100663296 (.constant 2518) (.constant 2554)))))) (.branch 603979776 (.branch 234881024 (.branch 167772160 (.branch 150994944 (.constant 2755) (.constant 2863)) (.branch 184549376 (.constant 3220) (.constant 3356))) (.branch 369098752 (.branch 301989888 (.constant 3630) (.constant 4115)) (.branch 402653184 (.constant 4280) (.branch 436207616 (.constant 4288) (.constant 4542))))) (.branch 1610612736 (.branch 872415232 (.branch 671088640 (.constant 5223) (.constant 5317)) (.branch 1006632960 (.constant 5657) (.branch 1207959552 (.constant 5722) (.constant 6566)))) (.branch 2684354560 (.branch 2013265920 (.constant 6931) (.constant 8072)) (.branch 3221225472 (.constant 8553) (.branch 3489660928 (.constant 8827) (.constant 9085))))))) (.branch 60129542144 (.branch 17179869184 (.branch 6442450944 (.branch 5368709120 (.branch 4294967296 (.constant 9961) (.constant 10028)) (.branch 5905580032 (.constant 10640) (.constant 10808))) (.branch 8589934592 (.branch 7516192768 (.constant 11125) (.constant 12544)) (.branch 12884901888 (.constant 13246) (.branch 13958643712 (.constant 15276) (.constant 15369))))) (.branch 27917287424 (.branch 21474836480 (.branch 19327352832 (.constant 16193) (.constant 17498)) (.branch 23622320128 (.constant 17558) (.constant 18722))) (.branch 38654705664 (.branch 34359738368 (.constant 19140) (.constant 19846)) (.branch 42949672960 (.constant 20500) (.branch 47244640256 (.constant 21948) (.constant 22346)))))) (.branch 257698037760 (.branch 111669149696 (.branch 94489280512 (.branch 85899345920 (.constant 24668) (.constant 28164)) (.branch 103079215104 (.constant 29256) (.constant 29530))) (.branch 188978561024 (.branch 154618822656 (.constant 30354) (.constant 34588)) (.branch 206158430208 (.constant 37786) (.branch 223338299392 (.constant 38388) (.constant 39057))))) (.branch 446676598784 (.branch 343597383680 (.branch 274877906944 (.constant 40086) (.constant 43252)) (.branch 377957122048 (.constant 46418) (.branch 412316860416 (.constant 46430) (.constant 47178)))) (.branch 618475290624 (.branch 549755813888 (.constant 50374) (.constant 52495)) (.branch 755914244096 (.constant 57059) (.branch 893353197568 (.constant 61867) (.constant 62096)))))))) (.branch 211106232532992 (.branch 14293651161088 (.branch 3023656976384 (.branch 1786706395136 (.branch 1374389534720 (.branch 1236950581248 (.constant 65604) (.constant 69235)) (.branch 1511828488192 (.constant 71308) (.constant 74262))) (.branch 2199023255552 (.branch 1924145348608 (.constant 75507) (.constant 76383)) (.branch 2473901162496 (.constant 78771) (.branch 2748779069440 (.constant 80758) (.constant 85623))))) (.branch 5497558138880 (.branch 3848290697216 (.branch 3298534883328 (.constant 90230) (.constant 90446)) (.branch 4947802324992 (.constant 91153) (.constant 100004))) (.branch 9895604649984 (.branch 6597069766656 (.constant 108689) (.constant 114463)) (.branch 10995116277760 (.constant 129610) (.branch 13194139533312 (.constant 133851) (.constant 141262)))))) (.branch 57174604644352 (.branch 24189255811072 (.branch 19791209299968 (.branch 15393162788864 (.constant 152516) (.constant 155940)) (.branch 21990232555520 (.constant 159702) (.constant 172101))) (.branch 30786325577728 (.branch 28587302322176 (.constant 179688) (.constant 179855)) (.branch 43980465111040 (.constant 188336) (.branch 48378511622144 (.constant 217745) (.constant 221519))))) (.branch 96757023244288 (.branch 70368744177664 (.branch 61572651155456 (.constant 227605) (.constant 236638)) (.branch 79164837199872 (.constant 246886) (.branch 87960930222080 (.constant 251848) (.constant 268497)))) (.branch 158329674399744 (.branch 105553116266496 (.constant 283192) (.constant 288651)) (.branch 175921860444160 (.constant 303247) (.branch 193514046488576 (.constant 317540) (.constant 337844))))))) (.branch 2251799813685248 (.branch 703687441776640 (.branch 422212465065984 (.branch 263882790666240 (.branch 228698418577408 (.constant 355300) (.constant 359480)) (.branch 351843720888320 (.constant 360400) (.constant 399727))) (.branch 492581209243648 (.branch 457396837154816 (.constant 428052) (.constant 450622)) (.branch 562949953421312 (.constant 462931) (.branch 633318697598976 (.constant 473046) (.constant 492377))))) (.branch 1125899906842624 (.branch 844424930131968 (.branch 774056185954304 (.constant 503904) (.constant 526576)) (.branch 914793674309632 (.constant 537863) (.constant 538749))) (.branch 1548112371908608 (.branch 1266637395197952 (.constant 548066) (.constant 597481)) (.branch 1829587348619264 (.constant 664958) (.branch 2111062325329920 (.constant 676739) (.constant 719391)))))) (.branch 6755399441055744 (.branch 3940649673949184 (.branch 2814749767106560 (.branch 2533274790395904 (.constant 749860) (.constant 776989)) (.branch 3659174697238528 (.constant 801934) (.constant 849056))) (.branch 5066549580791808 (.branch 4503599627370496 (.constant 867744) (.constant 886753)) (.branch 5629499534213120 (.constant 928176) (.branch 6192449487634432 (.constant 966329) (.constant 1010579))))) (.branch 12384898975268864 (.branch 7881299347898368 (.branch 7318349394477056 (.constant 1014458) (.constant 1024418)) (.branch 10133099161583616 (.constant 1028304) (.branch 11258999068426240 (.constant 1098179) (.constant 1148801)))) (.branch 16888498602639360 (.branch 13510798882111488 (.constant 1191866) (.constant 1251687)) (.branch 22517998136852480 (.constant 1329228) (.branch 27021597764222976 (.constant 1422336) (.constant 1580335))))))))) (.branch 2656331146614175432704 (.branch 14987979559889010688 (.branch 432345564227567616 (.branch 90071992547409920 (.branch 49539595901075456 (.branch 40532396646334464 (.branch 36028797018963968 (.constant 1666548) (.constant 1748430)) (.branch 45035996273704960 (.constant 1830264) (.constant 1873534))) (.branch 58546795155816448 (.branch 54043195528445952 (.constant 1947922) (.constant 2001380)) (.branch 72057594037927936 (.constant 2007102) (.branch 81064793292668928 (.constant 2029135) (.constant 2167544))))) (.branch 198158383604301824 (.branch 108086391056891904 (.branch 99079191802150912 (.constant 2192529) (.constant 2352857)) (.branch 162129586585337856 (.constant 2403699) (.constant 2597844))) (.branch 252201579132747776 (.branch 216172782113783808 (.constant 2881187) (.constant 2989382)) (.branch 324259173170675712 (.constant 3001938) (.branch 396316767208603648 (.constant 3391327) (.constant 3481659)))))) (.branch 2594073385365405696 (.branch 864691128455135232 (.branch 720575940379279360 (.branch 648518346341351424 (.constant 3619801) (.constant 4102682)) (.branch 792633534417207296 (.constant 4231333) (.constant 4244042))) (.branch 1585267068834414592 (.branch 1297036692682702848 (.constant 4376618) (.constant 5116093)) (.branch 1873497444986126336 (.constant 5517489) (.branch 2305843009213693952 (.constant 6157539) (.constant 6229940))))) (.branch 5764607523034234880 (.branch 3746994889972252672 (.branch 2882303761517117440 (.constant 6620695) (.constant 6672178)) (.branch 4035225266123964416 (.constant 7196956) (.branch 5188146770730811392 (.constant 7389275) (.constant 7694064)))) (.branch 8070450532247928832 (.branch 7493989779944505344 (.constant 8097525) (.constant 8503016)) (.branch 10376293541461622784 (.constant 8696087) (.branch 11529215046068469760 (.constant 9128561) (.constant 9775378))))))) (.branch 239807672958224171008 (.branch 69175290276410818560 (.branch 23058430092136939520 (.branch 18446744073709551616 (.branch 16140901064495857664 (.constant 11006071) (.constant 11660184)) (.branch 20752587082923245568 (.constant 11760947) (.constant 12048539))) (.branch 41505174165846491136 (.branch 29975959119778021376 (.constant 12733979) (.constant 14232642)) (.branch 50728546202701266944 (.constant 15124605) (.branch 59951918239556042752 (.constant 16002801) (.constant 17166187))))) (.branch 119903836479112085504 (.branch 83010348331692982272 (.branch 73786976294838206464 (.constant 17591484) (.constant 17799539)) (.branch 92233720368547758080 (.constant 18921372) (.constant 19372678))) (.branch 138350580552821637120 (.branch 129127208515966861312 (.constant 20580895) (.constant 20890715)) (.branch 166020696663385964544 (.constant 21134371) (.branch 184467440737095516160 (.constant 22008573) (.constant 23308091)))))) (.branch 885443715538058477568 (.branch 368934881474191032320 (.branch 276701161105643274240 (.branch 258254417031933722624 (.constant 24334456) (.constant 24813003)) (.branch 332041393326771929088 (.constant 25039764) (.constant 26138486))) (.branch 479615345916448342016 (.branch 405828369621610135552 (.constant 27384851) (.constant 28013449)) (.branch 553402322211286548480 (.constant 30133819) (.branch 811656739243220271104 (.constant 32144837) (.constant 36857336))))) (.branch 1475739525896764129280 (.branch 1033017668127734890496 (.branch 959230691832896684032 (.constant 37384230) (.constant 39102834)) (.branch 1180591620717411303424 (.constant 39769331) (.branch 1328165573307087716352 (.constant 41803031) (.constant 42009340)))) (.branch 1770887431076116955136 (.branch 1623313478486440542208 (.constant 44191384) (.constant 44646062)) (.branch 2066035336255469780992 (.constant 45950296) (.branch 2361183241434822606848 (.constant 47042290) (.constant 48874065)))))))) (.branch 2115620184325601055735808 (.branch 85002596691653613846528 (.branch 12986507827891524337664 (.branch 5312662293228350865408 (.branch 3246626956972881084416 (.branch 2951479051793528258560 (.constant 51660220) (.constant 52514052)) (.branch 3541774862152233910272 (.constant 53631413) (.constant 57423965))) (.branch 6493253913945762168832 (.branch 5902958103587056517120 (.constant 62590635) (.constant 64587038)) (.branch 7083549724304467820544 (.constant 67397836) (.branch 10625324586456701730816 (.constant 69582707) (.constant 78267342))))) (.branch 28334198897217871282176 (.branch 21250649172913403461632 (.branch 14167099448608935641088 (.constant 81622002) (.constant 85166982)) (.branch 23611832414348226068480 (.constant 94655957) (.constant 98934672))) (.branch 42501298345826806923264 (.branch 35417748621522339102720 (.constant 101679083) (.constant 107249654)) (.branch 47223664828696452136960 (.constant 109235967) (.branch 61390764277305387778048 (.constant 118072709) (.constant 127540236)))))) (.branch 491126114218443102224384 (.branch 207784125246264389402624 (.branch 141670994486089356410880 (.branch 103892062623132194701312 (.constant 136789030) (.constant 154039465)) (.branch 170005193383307227693056 (.constant 163765815) (.constant 167543293))) (.branch 283341988972178712821760 (.branch 245563057109221551112192 (.constant 186282583) (.constant 190345182)) (.branch 340010386766614455386112 (.constant 196949989) (.branch 377789318629571617095680 (.constant 204019907) (.constant 212555761))))) (.branch 1057810092162800527867904 (.branch 604462909807314587353088 (.branch 528905046081400263933952 (.constant 228121224) (.constant 229560838)) (.branch 755578637259143234191360 (.constant 238864684) (.branch 831136500985057557610496 (.constant 254670959) (.constant 262325883)))) (.branch 1360041547066457821544448 (.branch 1133367955888714851287040 (.constant 309688288) (.constant 313386566)) (.branch 1813388729421943762059264 (.constant 323248216) (.branch 1964504456873772408897536 (.constant 346235811) (.constant 361266487))))))) (.branch 29014219670751100192948224 (.branch 7253554917687775048237056 (.branch 3626777458843887524118528 (.branch 3022314549036572936765440 (.branch 2720083094132915643088896 (.constant 362002453) (.constant 388459508)) (.branch 3324546003940230230441984 (.constant 393658924) (.constant 415335463))) (.branch 5440166188265831286177792 (.branch 4835703278458516698824704 (.constant 422042689) (.constant 425358422)) (.branch 6044629098073145873530880 (.constant 451156391) (.branch 6649092007880460460883968 (.constant 468571328) (.constant 488654062))))) (.branch 15716035654990179271180288 (.branch 10880332376531662572355584 (.branch 8462480737302404222943232 (.constant 495060115) (.constant 504832971)) (.branch 13298184015760920921767936 (.constant 568128652) (.branch 14507109835375550096474112 (.constant 581687517) (.constant 621435329)))) (.branch 18133887294219437620592640 (.branch 16924961474604808445886464 (.constant 636273643) (.constant 640086993)) (.branch 19342813113834066795298816 (.constant 665361533) (.branch 24178516392292583494123520 (.constant 684301143) (.constant 719607146)))))) (.branch 87042659012253300578844672 (.branch 43521329506126650289422336 (.branch 33849922949209616891772928 (.branch 31432071309980358542360576 (.constant 739853239) (.constant 765938826)) (.branch 38685626227668133590597632 (.constant 792211100) (.constant 818340160))) (.branch 53192736063043683687071744 (.branch 48357032784585166988247040 (.constant 830987816) (.constant 861976987)) (.branch 67699845898419233783545856 (.constant 912047061) (.branch 77371252455336267181195264 (.constant 922323374) (.constant 974425471))))) (.branch 193428131138340667952988160 (.branch 116056878683004400771792896 (.branch 96714065569170333976494080 (.constant 1015016513) (.constant 1114765221)) (.branch 135399691796838467567091712 (.constant 1123755653) (.branch 174085318024506601157689344 (.constant 1136166270) (.constant 1289112047)))) (.branch 251456570479842868338884608 (.branch 232113757366008801543585792 (.constant 1320832505) (.constant 1418437564)) (.branch 270799383593676935134183424 (.constant 1432544034) (.branch 290142196707511001929482240 (.constant 1450064208) (.constant 1580259303))))))))))


private def firstLevel : Levels → ℕ
  | .constant n => n
  | .branch _ l _ => firstLevel l
private def lastLevel : Levels → ℕ
  | .constant n => n
  | .branch _ _ r => lastLevel r
private def orderedGrid : Levels → Bool
  | .constant _ => true
  | .branch _ l r => orderedGrid l && orderedGrid r && decide (lastLevel l ≤ firstLevel r)
private def grid_bounds {g : Levels} (h : orderedGrid g=true) :
    BoundedLevels g (firstLevel g) (lastLevel g) := by
  induction g with
  | constant _ => exact flat_levels _
  | branch _ _ _ left right =>
    simp only [orderedGrid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact rising_levels (left h.1.1) (right h.1.2) h.2
set_option maxRecDepth 30000 in
def floor_monotone : Monotone floorLevels.atRoot :=
  (grid_bounds (g:=floorLevels) (by decide +kernel)).monotone

private def floorCheck (f : Levels) : ℕ → Levels → Bool
  | hi,.constant level => decide (f.atRoot (hi-1) ≤ level)
  | hi,.branch cut l r => floorCheck f cut l && floorCheck f hi r
private def checked_floor (f : Levels) (mono : Monotone f.atRoot) (lo hi : ℕ) (g : Levels)
    (h : floorCheck f hi g=true) : Covered (fun k v => f.atRoot k ≤ v) lo hi g := by
  induction g generalizing lo hi with
  | constant _ => exact below_leaf mono (of_decide_eq_true h)
  | branch cut l r left right =>
    simp only [floorCheck,Bool.and_eq_true] at h
    exact join_covered (left _ _ h.1) (right _ _ h.2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
def floor_below_windows : Covered (fun k v => floorLevels.atRoot k ≤ v) 10000001 309485009821345068724781056 lowerLevels :=
  checked_floor _ floor_monotone _ _ _ (by decide +kernel)
end DivisorCertificate
end

section
namespace DivisorCertificate

def exceptions : List (List ℕ × ℕ) :=
  [([2, 1, 1, 1, 1, 1, 1, 1],20971519),
    ([2, 2, 1, 1, 1, 1, 1, 1],100663295),
    ([2, 2, 1, 1, 1, 1, 1, 1, 1],1610612735),
    ([2, 2, 2, 1, 1, 1, 1, 1],301989887),
    ([3, 1, 1, 1, 1, 1, 1, 1],62914559),
    ([3, 1, 1, 1, 1, 1, 1, 1, 1],1207959551),
    ([3, 2, 1, 1, 1, 1, 1],14680063),
    ([3, 2, 1, 1, 1, 1, 1, 1],234881023),
    ([3, 2, 1, 1, 1, 1, 1, 1, 1],3758096383),
    ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1],85899345919),
    ([3, 2, 2, 1, 1, 1, 1],41943039),
    ([3, 2, 2, 1, 1, 1, 1, 1],671088639),
    ([3, 3, 1, 1, 1, 1, 1],23068671),
    ([3, 3, 1, 1, 1, 1, 1, 1],603979775),
    ([3, 3, 1, 1, 1, 1, 1, 1, 1],12884901887),
    ([3, 3, 2, 1, 1, 1, 1],100663295),
    ([3, 3, 2, 1, 1, 1, 1, 1],2013265919),
    ([3, 3, 2, 1, 1, 1, 1, 1, 1],42949672959),
    ([4, 1, 1, 1, 1, 1, 1, 1],109051903),
    ([4, 1, 1, 1, 1, 1, 1, 1, 1],2013265919),
    ([4, 2, 1, 1, 1, 1, 1],29360127),
    ([4, 2, 1, 1, 1, 1, 1, 1],603979775),
    ([4, 2, 1, 1, 1, 1, 1, 1, 1],7516192767),
    ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],4947802324991),
    ([4, 2, 2, 1, 1, 1, 1],83886079),
    ([4, 2, 2, 1, 1, 1, 1, 1],1610612735),
    ([4, 2, 2, 1, 1, 1, 1, 1, 1],34359738367),
    ([4, 3, 1, 1, 1, 1, 1],50331647),
    ([4, 3, 1, 1, 1, 1, 1, 1],1207959551),
    ([4, 3, 1, 1, 1, 1, 1, 1, 1],19327352831),
    ([4, 3, 2, 1, 1, 1, 1],184549375),
    ([4, 3, 2, 1, 1, 1, 1, 1],3758096383),
    ([4, 3, 2, 1, 1, 1, 1, 1, 1],85899345919),
    ([5, 1, 1, 1, 1, 1, 1],10485759),
    ([5, 1, 1, 1, 1, 1, 1, 1],184549375),
    ([5, 1, 1, 1, 1, 1, 1, 1, 1],3758096383),
    ([5, 2, 1, 1, 1, 1, 1],37748735),
    ([5, 2, 1, 1, 1, 1, 1, 1],872415231),
    ([5, 2, 1, 1, 1, 1, 1, 1, 1],12884901887),
    ([5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],9895604649983),
    ([5, 2, 2, 1, 1, 1, 1],167772159),
    ([5, 2, 2, 1, 1, 1, 1, 1],2684354559),
    ([5, 2, 2, 1, 1, 1, 1, 1, 1],60129542143),
    ([5, 3, 1, 1, 1, 1, 1],83886079),
    ([5, 3, 1, 1, 1, 1, 1, 1],2013265919),
    ([5, 3, 1, 1, 1, 1, 1, 1, 1],42949672959),
    ([5, 3, 2, 1, 1, 1, 1, 1],7516192767),
    ([5, 3, 2, 1, 1, 1, 1, 1, 1, 1],4947802324991)]

def exceptionCap (es : List ℕ) := (exceptions.lookup es).getD 0

def profileGate (root : ℕ) (es : List ℕ) : Bool :=
  profilePass es (floorLevels.atRoot root) ||
    (decide (0 < exceptionCap es) && profilePass es (floorLevels.atRoot (exceptionCap es+1)))

def scanProfiles (gate : ℕ → List ℕ → Bool) (limit : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [],_,root,rev => gate root rev.reverse
  | p::ps,prev,root,rev => gate root rev.reverse &&
      (List.range prev).all (fun j =>
        let e := j+1
        let nextRoot := root*p^e
        decide (limit < nextRoot) || scanProfiles gate limit ps e nextRoot (e::rev))

end DivisorCertificate
end

section
namespace DivisorCertificate

def scan_children (gate : ℕ→List ℕ→Bool) (limit p : ℕ) (ps : List ℕ) (prev root : ℕ) (rev : List ℕ)
    (head : gate root rev.reverse=true)
    (next : ∀ e : ℕ, 1 ≤ e → e ≤ prev → root*p^e ≤ limit →
      scanProfiles gate limit ps e (root*p^e) (e::rev)=true) :
    scanProfiles gate limit (p::ps) prev root rev=true := by
  simp only [scanProfiles,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨head,?_⟩
  intro j hj
  have low := List.mem_range.mp hj
  by_cases fits : root*p^(j+1) ≤ limit
  · exact Or.inr (next (j+1) (by omega) (by omega) fits)
  · exact Or.inl (by omega)

def zip_positive (ps es : List ℕ) (pos : ∀ p∈ps,0 < p) : 0 < zipPowers ps es := by
  induction ps generalizing es with
  | nil => cases es <;> simp [zipPowers]
  | cons p ps ih =>
    cases es with
    | nil => simp [zipPowers]
    | cons e es => exact Nat.mul_pos (Nat.pow_pos (pos p (by simp))) (ih es (fun a h => pos a (by simp [h])))

def scan_follows (gate : ℕ→List ℕ→Bool) (limit : ℕ) (ps es : List ℕ) (prev root : ℕ)
    (rev : List ℕ) (order : (prev::es).Pairwise (·≥·)) (exps : ∀ e∈es,0 < e)
    (primes : ∀ p∈ps,0 < p) (room : es.length ≤ ps.length)
    (fits : root*zipPowers ps es ≤ limit) (check : scanProfiles gate limit ps prev root rev=true) :
    gate (root*zipPowers ps es) (rev.reverse++es)=true := by
  induction ps generalizing prev root es rev with
  | nil =>
    have eq : es=[] := List.length_eq_zero_iff.mp (by simpa using room)
    subst es
    simpa [scanProfiles,zipPowers] using check
  | cons p ps ih =>
    simp only [scanProfiles,Bool.and_eq_true,List.all_eq_true] at check
    obtain ⟨head,children⟩ := check
    cases es with
    | nil => simpa [zipPowers] using head
    | cons e es =>
      have ep := exps e (by simp)
      obtain ⟨le,sorted⟩ := List.pairwise_cons.mp order
      have em := le e (by simp)
      have np : ∀ a∈ps,0 < a := fun a h => primes a (by simp [h])
      have mass : (root*p^e)*zipPowers ps es ≤ limit := by simpa [zipPowers,Nat.mul_assoc] using fits
      have below := (Nat.le_mul_of_pos_right (root*p^e) (zip_positive ps es np)).trans mass
      have child := children (e-1) (List.mem_range.mpr (by omega))
      simp only [show e-1+1=e by omega,Bool.or_eq_true,decide_eq_true_eq] at child
      have run := ih es e (root*p^e) (e::rev) sorted (fun a h => exps a (by simp [h])) np
        (by simpa using room) mass (child.resolve_left below.not_gt)
      simpa only [zipPowers,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.mul_assoc] using run

end DivisorCertificate
end

section
namespace DivisorCertificate

def CheckSpan (test : ℕ → Bool) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → test i=true

def checked_span (test : ℕ → Bool) (lo n : ℕ)
    (run : (List.range' lo n).all test=true) : CheckSpan test lo (lo+n) := by
  intro i low hi
  exact List.all_eq_true.mp run i (List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩)

def join_span {test : ℕ→Bool} {lo cut hi : ℕ} (a : CheckSpan test lo cut) (b : CheckSpan test cut hi) :
    CheckSpan test lo hi := by
  intro i low high
  by_cases small : i < cut
  · exact a i low small
  · exact b i (by omega) high
end DivisorCertificate
end

section
namespace DivisorCertificate

def shapeCheckpoint (u : ℕ) : Bool :=
  let a:=u/88+1
  let b:=u%88
  let root:=2^a
  if b=0 then profileGate root [a]
  else if b ≤ a ∧ root*3^b ≤ 2^88-1 then
    scanProfiles profileGate (2^88-1) (firstPrimes.drop 2) b (root*3^b) [b,a]
  else true

def scan_of_checkpoints (all : CheckSpan shapeCheckpoint 0 (87*88)) :
    scanProfiles profileGate (2^88-1) firstPrimes 87 1 []=true := by
  apply scan_children profileGate (2^88-1) 2 (firstPrimes.drop 1) 87 1 [] (by decide +kernel)
  intro a pos top _
  rw [one_mul]
  have first := all (88*(a-1)) (by omega) (by omega)
  have div : (88*(a-1))/88+1=a := by omega
  have mod0 : 88*(a-1)%88=0 := by omega
  simp only [shapeCheckpoint,mod0,div,if_pos rfl] at first
  apply scan_children profileGate (2^88-1) 3 (firstPrimes.drop 2) a (2^a) [a] first
  intro b bp bt fits
  have h := all (88*(a-1)+b) (by omega) (by omega)
  have q : (88*(a-1)+b)/88+1=a := by omega
  have r : (88*(a-1)+b)%88=b := by omega
  simpa only [shapeCheckpoint,q,r,if_neg (show b≠0 by omega),if_pos (And.intro bt fits)] using h

end DivisorCertificate
end

section
namespace DivisorCertificate

def geometricTest (p limit : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (limit < x)
  | n+1,x,d => decide (limit < x) ||
      (decide (d+1 ≤ 2*floorLevels.atRoot x) && geometricTest p limit n (x*p) (d*3))

def GeometricBound (p limit x d : ℕ) := ∀ h : ℕ, x*p^h ≤ limit →
  d*3^h+1 ≤ 2*floorLevels.atRoot (x*p^h)

private def increment_power (a b h : ℕ) : a*b^(h+1)=a*b*b^h := by rw [pow_succ']; ac_rfl

def geometric_sound (p limit n x d : ℕ) (pos : 0 < p) (pass : geometricTest p limit n x d=true) :
    GeometricBound p limit x d := by
  induction n generalizing x d with
  | zero =>
    have off : limit < x := of_decide_eq_true pass
    intro h fits
    exact False.elim ((not_lt_of_ge (Nat.le_mul_of_pos_right x (pow_pos pos h) |>.trans fits)) off)
  | succ n ih =>
    simp only [geometricTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases pass with off|⟨first,tail⟩
    · intro h fits
      exact False.elim ((not_lt_of_ge (Nat.le_mul_of_pos_right x (pow_pos pos h) |>.trans fits)) off)
    · intro h fits
      cases h with
      | zero => simpa only [pow_zero,Nat.mul_one] using first
      | succ h =>
        rw [increment_power] at fits
        simpa only [increment_power] using ih (x*p) (d*3) tail h fits

private def linear_exp_bound (e : ℕ) : 2*e+1 ≤ 3^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

def geometric_scan (p limit : ℕ) (ps : List ℕ) (pos : 0 < p) (base : ∀ q∈ps,p ≤ q)
    (prev root : ℕ) (rev : List ℕ) (fits : root ≤ limit)
    (cone : GeometricBound p limit root (squareCount rev)) :
    scanProfiles profileGate limit ps prev root rev=true := by
  induction ps generalizing root rev prev with
  | nil =>
    have atRoot := cone 0 (by simpa only [pow_zero,Nat.mul_one] using fits)
    simp only [pow_zero,Nat.mul_one] at atRoot
    have same : squareCount rev.reverse=squareCount rev := count_perm (List.reverse_perm rev)
    simp [scanProfiles,profileGate,profilePass,same,atRoot]
  | cons q tail ih =>
    apply scan_children
    · have atRoot := cone 0 (by simpa only [pow_zero,Nat.mul_one] using fits)
      simp only [pow_zero,Nat.mul_one] at atRoot
      have same : squareCount rev.reverse=squareCount rev := count_perm (List.reverse_perm rev)
      simp [profileGate,profilePass,same,atRoot]
    · intro e _ _ efits
      apply ih (fun r hr => base r (by simp [hr])) e (root*q^e) (e::rev) efits
      intro h cap
      have bound : root*p^(e+h) ≤ root*q^e*p^h := by
        rw [pow_add,←Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base q (by simp)) _))
      have count : squareCount (e::rev)*3^h ≤ squareCount rev*3^(e+h) := by
        rw [count_cons,pow_add]
        calc (2*e+1)*squareCount rev*3^h ≤ 3^e*squareCount rev*3^h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (linear_exp_bound e))
             _ = _ := by ring
      exact ((Nat.add_le_add_right count 1).trans (cone (e+h) (bound.trans cap))).trans (Nat.mul_le_mul_left 2 (floor_monotone bound))

def guardedProfiles (limit : ℕ) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [],_,root,rev => profileGate root rev.reverse
  | p::ps,prev,root,rev => geometricTest p limit 88 root (squareCount rev) ||
      (profileGate root rev.reverse && (List.range prev).all (fun j =>
        let e:=j+1
        let x:=root*p^e
        decide (limit < x) || guardedProfiles limit ps e x (e::rev)))

def guarded_sound (limit : ℕ) (ps : List ℕ) (ord : ps.Pairwise (·≤·)) (pos : ∀ q∈ps,0 < q)
    (prev root : ℕ) (rev : List ℕ) (fits : root ≤ limit) (run : guardedProfiles limit ps prev root rev=true) :
    scanProfiles profileGate limit ps prev root rev=true := by
  induction ps generalizing prev root rev with
  | nil => exact run
  | cons p ps ih =>
    obtain ⟨low,order⟩ := List.pairwise_cons.mp ord
    have pp := pos p (by simp)
    simp only [guardedProfiles,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at run
    rcases run with quick|⟨head,more⟩
    · apply geometric_scan p limit _ pp _ prev root rev fits (geometric_sound _ _ _ _ _ pp quick)
      exact fun q h => (List.mem_cons.mp h).elim (fun eq => eq ▸ le_rfl) (low q)
    · apply scan_children _ _ _ _ _ _ _ head
      intro e ep emax inside
      have child := more (e-1) (List.mem_range.mpr (by omega))
      simp only [show e-1+1=e by omega,Bool.or_eq_true,decide_eq_true_eq] at child
      exact ih order (fun q h => pos q (by simp [h])) e (root*p^e) (e::rev) inside (child.resolve_left inside.not_gt)

end DivisorCertificate
end

section
namespace DivisorCertificate

def quickCheckpoint (u : ℕ) : Bool :=
  let a:=u/88+1
  let b:=u%88
  let root:=2^a
  if b=0 then profileGate root [a]
  else if b ≤ a ∧ root*3^b ≤ 2^88-1 then
    guardedProfiles (2^88-1) (firstPrimes.drop 2) b (root*3^b) [b,a]
  else true

def quick_checkpoint_sound (u : ℕ) (pass : quickCheckpoint u=true) : shapeCheckpoint u=true := by
  let a:=u/88+1
  let b:=u%88
  let root:=2^a
  by_cases empty : b=0
  · have modzero : u%88=0 := empty
    simpa only [quickCheckpoint,shapeCheckpoint,if_pos modzero] using pass
  · by_cases fits : b ≤ a ∧ root*3^b ≤ 2^88-1
    · change (if b=0 then _ else if b ≤ a ∧ root*3^b ≤ 2^88-1 then _ else true)=true at pass ⊢
      simp only [if_neg empty,if_pos fits] at pass ⊢
      apply guarded_sound _ _ (by decide +kernel) _ _ _ _ fits.2 pass
      intro q h
      have all : (firstPrimes.drop 2).all (fun p=>decide (0 < p))=true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all q h)
    · change (if b=0 then _ else if b ≤ a ∧ root*3^b ≤ 2^88-1 then _ else true)=true
      simp only [if_neg empty,if_neg fits]

def of_quick_checks (all : CheckSpan quickCheckpoint 0 (87*88)) :
    scanProfiles profileGate (2^88-1) firstPrimes 87 1 []=true :=
  scan_of_checkpoints (fun u lo hi => quick_checkpoint_sound u (all u lo hi))

end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan0 : CheckSpan quickCheckpoint 0 268 := checked_span _ 0 268 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan268 : CheckSpan quickCheckpoint 268 356 := checked_span _ 268 88 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan356 : CheckSpan quickCheckpoint 356 357 := checked_span _ 356 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan357 : CheckSpan quickCheckpoint 357 443 := checked_span _ 357 86 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan443 : CheckSpan quickCheckpoint 443 445 := checked_span _ 443 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan445 : CheckSpan quickCheckpoint 445 446 := checked_span _ 445 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan446 : CheckSpan quickCheckpoint 446 531 := checked_span _ 446 85 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan531 : CheckSpan quickCheckpoint 531 533 := checked_span _ 531 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan533 : CheckSpan quickCheckpoint 533 534 := checked_span _ 533 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan534 : CheckSpan quickCheckpoint 534 535 := checked_span _ 534 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan535 : CheckSpan quickCheckpoint 535 619 := checked_span _ 535 84 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan619 : CheckSpan quickCheckpoint 619 621 := checked_span _ 619 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan621 : CheckSpan quickCheckpoint 621 622 := checked_span _ 621 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan622 : CheckSpan quickCheckpoint 622 623 := checked_span _ 622 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan623 : CheckSpan quickCheckpoint 623 624 := checked_span _ 623 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan624 : CheckSpan quickCheckpoint 624 707 := checked_span _ 624 83 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan707 : CheckSpan quickCheckpoint 707 709 := checked_span _ 707 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan709 : CheckSpan quickCheckpoint 709 710 := checked_span _ 709 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan710 : CheckSpan quickCheckpoint 710 711 := checked_span _ 710 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan711 : CheckSpan quickCheckpoint 711 712 := checked_span _ 711 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan712 : CheckSpan quickCheckpoint 712 713 := checked_span _ 712 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan713 : CheckSpan quickCheckpoint 713 796 := checked_span _ 713 83 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan796 : CheckSpan quickCheckpoint 796 798 := checked_span _ 796 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan798 : CheckSpan quickCheckpoint 798 799 := checked_span _ 798 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan799 : CheckSpan quickCheckpoint 799 800 := checked_span _ 799 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan800 : CheckSpan quickCheckpoint 800 801 := checked_span _ 800 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan801 : CheckSpan quickCheckpoint 801 882 := checked_span _ 801 81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan882 : CheckSpan quickCheckpoint 882 885 := checked_span _ 882 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan885 : CheckSpan quickCheckpoint 885 886 := checked_span _ 885 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan886 : CheckSpan quickCheckpoint 886 887 := checked_span _ 886 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan887 : CheckSpan quickCheckpoint 887 888 := checked_span _ 887 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan888 : CheckSpan quickCheckpoint 888 890 := checked_span _ 888 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan890 : CheckSpan quickCheckpoint 890 971 := checked_span _ 890 81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan971 : CheckSpan quickCheckpoint 971 973 := checked_span _ 971 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan973 : CheckSpan quickCheckpoint 973 975 := checked_span _ 973 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan975 : CheckSpan quickCheckpoint 975 977 := checked_span _ 975 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan977 : CheckSpan quickCheckpoint 977 979 := checked_span _ 977 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan979 : CheckSpan quickCheckpoint 979 1060 := checked_span _ 979 81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1060 : CheckSpan quickCheckpoint 1060 1062 := checked_span _ 1060 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1062 : CheckSpan quickCheckpoint 1062 1064 := checked_span _ 1062 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1064 : CheckSpan quickCheckpoint 1064 1066 := checked_span _ 1064 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1066 : CheckSpan quickCheckpoint 1066 1069 := checked_span _ 1066 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1069 : CheckSpan quickCheckpoint 1069 1149 := checked_span _ 1069 80 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1149 : CheckSpan quickCheckpoint 1149 1151 := checked_span _ 1149 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1151 : CheckSpan quickCheckpoint 1151 1153 := checked_span _ 1151 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1153 : CheckSpan quickCheckpoint 1153 1156 := checked_span _ 1153 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1156 : CheckSpan quickCheckpoint 1156 1236 := checked_span _ 1156 80 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1236 : CheckSpan quickCheckpoint 1236 1238 := checked_span _ 1236 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1238 : CheckSpan quickCheckpoint 1238 1240 := checked_span _ 1238 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1240 : CheckSpan quickCheckpoint 1240 1243 := checked_span _ 1240 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1243 : CheckSpan quickCheckpoint 1243 1323 := checked_span _ 1243 80 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1323 : CheckSpan quickCheckpoint 1323 1326 := checked_span _ 1323 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1326 : CheckSpan quickCheckpoint 1326 1329 := checked_span _ 1326 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1329 : CheckSpan quickCheckpoint 1329 1333 := checked_span _ 1329 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1333 : CheckSpan quickCheckpoint 1333 1413 := checked_span _ 1333 80 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1413 : CheckSpan quickCheckpoint 1413 1416 := checked_span _ 1413 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1416 : CheckSpan quickCheckpoint 1416 1420 := checked_span _ 1416 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1420 : CheckSpan quickCheckpoint 1420 1500 := checked_span _ 1420 80 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1500 : CheckSpan quickCheckpoint 1500 1503 := checked_span _ 1500 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1503 : CheckSpan quickCheckpoint 1503 1507 := checked_span _ 1503 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1507 : CheckSpan quickCheckpoint 1507 1588 := checked_span _ 1507 81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1588 : CheckSpan quickCheckpoint 1588 1592 := checked_span _ 1588 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1592 : CheckSpan quickCheckpoint 1592 1599 := checked_span _ 1592 7 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1599 : CheckSpan quickCheckpoint 1599 1678 := checked_span _ 1599 79 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1678 : CheckSpan quickCheckpoint 1678 1683 := checked_span _ 1678 5 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1683 : CheckSpan quickCheckpoint 1683 1764 := checked_span _ 1683 81 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1764 : CheckSpan quickCheckpoint 1764 1769 := checked_span _ 1764 5 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1769 : CheckSpan quickCheckpoint 1769 1851 := checked_span _ 1769 82 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1851 : CheckSpan quickCheckpoint 1851 1857 := checked_span _ 1851 6 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1857 : CheckSpan quickCheckpoint 1857 1940 := checked_span _ 1857 83 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1940 : CheckSpan quickCheckpoint 1940 1947 := checked_span _ 1940 7 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan1947 : CheckSpan quickCheckpoint 1947 2030 := checked_span _ 1947 83 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2030 : CheckSpan quickCheckpoint 2030 2091 := checked_span _ 2030 61 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2091 : CheckSpan quickCheckpoint 2091 2125 := checked_span _ 2091 34 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2125 : CheckSpan quickCheckpoint 2125 2210 := checked_span _ 2125 85 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2210 : CheckSpan quickCheckpoint 2210 2297 := checked_span _ 2210 87 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2297 : CheckSpan quickCheckpoint 2297 2385 := checked_span _ 2297 88 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2385 : CheckSpan quickCheckpoint 2385 2477 := checked_span _ 2385 92 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2477 : CheckSpan quickCheckpoint 2477 2644 := checked_span _ 2477 167 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2644 : CheckSpan quickCheckpoint 2644 2741 := checked_span _ 2644 97 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2741 : CheckSpan quickCheckpoint 2741 2918 := checked_span _ 2741 177 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan2918 : CheckSpan quickCheckpoint 2918 3175 := checked_span _ 2918 257 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan3175 : CheckSpan quickCheckpoint 3175 3522 := checked_span _ 3175 347 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan3522 : CheckSpan quickCheckpoint 3522 4137 := checked_span _ 3522 615 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan4137 : CheckSpan quickCheckpoint 4137 6314 := checked_span _ 4137 2177 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private def quickSpan6314 : CheckSpan quickCheckpoint 6314 7656 := checked_span _ 6314 1342 (by decide +kernel)
def all_profiles_checked : scanProfiles profileGate (2^88-1) firstPrimes 87 1 []=true := of_quick_checks (join_span (join_span (join_span (join_span (join_span (join_span quickSpan0 quickSpan268) (join_span quickSpan356 (join_span quickSpan357 quickSpan443))) (join_span (join_span quickSpan445 quickSpan446) (join_span quickSpan531 (join_span quickSpan533 quickSpan534)))) (join_span (join_span (join_span quickSpan535 quickSpan619) (join_span quickSpan621 (join_span quickSpan622 quickSpan623))) (join_span (join_span quickSpan624 (join_span quickSpan707 quickSpan709)) (join_span quickSpan710 (join_span quickSpan711 quickSpan712))))) (join_span (join_span (join_span (join_span quickSpan713 quickSpan796) (join_span quickSpan798 (join_span quickSpan799 quickSpan800))) (join_span (join_span quickSpan801 (join_span quickSpan882 quickSpan885)) (join_span quickSpan886 (join_span quickSpan887 quickSpan888)))) (join_span (join_span (join_span quickSpan890 quickSpan971) (join_span quickSpan973 (join_span quickSpan975 quickSpan977))) (join_span (join_span quickSpan979 (join_span quickSpan1060 quickSpan1062)) (join_span quickSpan1064 (join_span quickSpan1066 quickSpan1069)))))) (join_span (join_span (join_span (join_span (join_span quickSpan1149 quickSpan1151) (join_span quickSpan1153 (join_span quickSpan1156 quickSpan1236))) (join_span (join_span quickSpan1238 quickSpan1240) (join_span quickSpan1243 (join_span quickSpan1323 quickSpan1326)))) (join_span (join_span (join_span quickSpan1329 quickSpan1333) (join_span quickSpan1413 (join_span quickSpan1416 quickSpan1420))) (join_span (join_span quickSpan1500 (join_span quickSpan1503 quickSpan1507)) (join_span quickSpan1588 (join_span quickSpan1592 quickSpan1599))))) (join_span (join_span (join_span (join_span quickSpan1678 quickSpan1683) (join_span quickSpan1764 (join_span quickSpan1769 quickSpan1851))) (join_span (join_span quickSpan1857 (join_span quickSpan1940 quickSpan1947)) (join_span quickSpan2030 (join_span quickSpan2091 quickSpan2125)))) (join_span (join_span (join_span quickSpan2210 quickSpan2297) (join_span quickSpan2385 (join_span quickSpan2477 quickSpan2644))) (join_span (join_span quickSpan2741 (join_span quickSpan2918 quickSpan3175)) (join_span quickSpan3522 (join_span quickSpan4137 quickSpan6314)))))))
end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def first_primes_match (n : ℕ) (small : n≤20) :
    firstPrimes.take n=(List.range' 0 n).map (Nat.nth Nat.Prime) := by
  have length : firstPrimes.length=20 := rfl
  apply List.ext_getElem
  · simp [length,small]
  · intro i hi hj
    have fit : i<n := by simpa using hj
    have tab := index_table i (by omega)
    rw [primeAt,List.getD_eq_getElem _ 2 (by omega)] at tab
    simpa only [List.getElem_take,List.getElem_map,List.getElem_range',zero_add,one_mul] using tab.symm

def zip_take_enough (ps es : List ℕ) (n : ℕ) (fits : es.length ≤ n) :
    zipPowers (ps.take n) es=zipPowers ps es := by
  induction es generalizing ps n with
  | nil => cases ps <;> cases n <;> rfl
  | cons e es ih =>
    cases n with
    | zero => simp at fits
    | succ n =>
      cases ps with
      | nil => rfl
      | cons p ps =>
        simp only [List.take_succ_cons,zipPowers,ih ps n (by simpa using fits)]

private def zip_contains_bases (ps es : List ℕ) (sz : ps.length=es.length)
    (positive : ∀ e∈es, 0 < e) : ps.prod ≤ zipPowers ps es := by
  induction ps generalizing es with
  | nil => have h : es=[] := List.length_eq_zero_iff.mp (by simpa using sz.symm); subst es; rfl
  | cons p ps ih =>
    cases es with
    | nil => simp at sz
    | cons e es =>
      exact Nat.mul_le_mul (Nat.le_self_pow (positive e (by simp)).ne' p)
        (ih es (by simpa using sz) (fun a h => positive a (by simp [h])))

private def list_primorial (n : ℕ) :
    ((List.range' 0 n).map (Nat.nth Nat.Prime)).prod=DivisorPairs.initialProduct n := by
  rw [←List.range_eq_range']
  simpa only [DivisorPairs.initialProduct,List.toFinset_range] using
    (List.prod_toFinset (Nat.nth Nat.Prime) (@List.nodup_range n)).symm

def profile_length (k : ℕ) : (profile k).length=(naturalRows k).length := by
  simpa only [profile,List.length_map] using
    (List.perm_insertionSort (·≥·) ((naturalRows k).map Prod.snd)).length_eq

def profile_exponent (k e : ℕ) (h : e∈profile k) :
    ∃ p, p.Prime ∧ 0<e ∧ p^e ∣ k := by
  have ex := (List.perm_insertionSort (·≥·) ((naturalRows k).map Prod.snd)).mem_iff.mp h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ex
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  have val := natural_primes (k:=k) (z:=(p,k.factorization p)) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨p,val.1,val.2,Nat.ordProj_dvd k p⟩

def short_profile (k : ℕ) (hk : 0<k) (upper : k < 2^88) : (profile k).length < 20 := by
  let n := (naturalRows k).length
  have size : (profile k).length=n := profile_length k
  have least := natural_minimum k hk.ne'
  have prim := zip_contains_bases ((List.range' 0 n).map (Nat.nth Nat.Prime)) (profile k)
    (by simpa using size.symm) (fun e h => (profile_exponent k e h).choose_spec.2.1)
  rw [list_primorial] at prim
  have small : DivisorPairs.initialProduct n < 2^88 := (prim.trans least).trans_lt upper
  have numeric : (2:ℕ)^88 ≤ DivisorPairs.initialProduct 20 := by
    rw [←list_primorial,←first_primes_match 20 (by decide)]
    decide +kernel
  by_contra! h
  have big := DivisorPairs.initial_mono.monotone (show 20≤n by omega)
  omega

def shape_minimum_small (k : ℕ) (hk : 0<k) (upper : k < 2^88) :
    zipPowers firstPrimes (profile k) ≤ k := by
  have L := profile_length k
  have small := short_profile k hk upper
  have h := natural_minimum k hk.ne'
  rw [←first_primes_match _ (by omega),zip_take_enough _ _ _ L.le] at h
  exact h

def checked_gate (check : scanProfiles profileGate (2^88-1) firstPrimes 87 1 []=true)
    (k : ℕ) (hk : 0<k) (upper : k < 2^88) : profileGate (zipPowers firstPrimes (profile k)) (profile k)=true := by
  have exp (e : ℕ) (h : e∈profile k) : 0<e ∧ e≤87 := by
    obtain ⟨p,hp,pos,dv⟩ := profile_exponent k e h
    have power := (Nat.pow_le_pow_left hp.two_le e).trans (Nat.le_of_dvd hk dv)
    refine ⟨pos,?_⟩
    by_contra! big
    have hit := Nat.pow_le_pow_right (by decide : 0<2) (show 88≤e by omega)
    omega
  have order : (87::profile k).Pairwise (·≥·) :=
    List.pairwise_cons.mpr ⟨fun e h => (exp e h).2,List.sortedGE_insertionSort.pairwise⟩
  have size := short_profile k hk upper
  have truth := scan_follows profileGate (2^88-1) firstPrimes (profile k) 87 1 [] order
    (fun e h => (exp e h).1) (by decide +kernel)
    (by change (profile k).length≤20;omega) (by
      rw [one_mul]; have h := shape_minimum_small k hk upper; omega) check
  simpa using truth

def outside_exceptions (check : scanProfiles profileGate (2^88-1) firstPrimes 87 1 []=true)
    (k : ℕ) (lo : 10000000<k) (hi : k<2^88) (out : exceptionCap (profile k)<k) :
    S2 (k*k) ≤ lowerLevels.atRoot k*k := by
  have kp : 0<k := by omega
  have short := short_profile k kp hi
  have tested := checked_gate check k kp hi
  simp only [profileGate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at tested
  have strength := floor_below_windows k (by omega) hi
  rcases tested with coarse | special
  · have got := profile_pass_sound k _ kp short.le coarse
    exact got.trans (Nat.mul_le_mul_right k ((floor_monotone (shape_minimum_small k kp hi)).trans strength))
  · have got := profile_pass_sound k _ kp short.le special.2
    exact got.trans (Nat.mul_le_mul_right k ((floor_monotone out).trans strength))

end DivisorCertificate
end

section
namespace DivisorCertificate

def lastRaised (n : ℕ) := (List.range n).map (fun i => if i+1=n then 53 else primeAt i)

private def lookup_member {entries : List (List ℕ×ℕ)} {s : List ℕ} {v : ℕ}
    (found : entries.lookup s=some v) : (s,v)∈entries := by
  induction entries with
  | nil => simp at found
  | cons z entries ih =>
    obtain ⟨a,b⟩ := z
    by_cases eq : s=a
    · subst a
      have hb : b=v := by simpa [List.lookup] using found
      simp [hb]
    · have different : (s==a)=false := by simpa using eq
      have tail : entries.lookup s=some v := by simpa [List.lookup,different] using found
      exact List.mem_cons_of_mem _ (ih tail)

def exception_member (es : List ℕ) (pos : 0<exceptionCap es) : (es,exceptionCap es)∈exceptions := by
  cases h : exceptions.lookup es with
  | none => simp [exceptionCap,h] at pos
  | some v => simpa [exceptionCap,h] using lookup_member h

def raised_exclusions : exceptions.all (fun z => decide (z.2 < zipPowers (lastRaised z.1.length) z.1))=true := by
  decide +kernel

def large_prime_cost (k : ℕ) (hk : 0<k) (small : k<2^88)
    (present : ∃ p∈(naturalRows k).map Prod.fst,53≤p) :
    zipPowers (lastRaised (profile k).length) (profile k) ≤ k := by
  let rows := naturalRows k
  let bs := rows.map Prod.fst
  let es := rows.map Prod.snd
  have size : (profile k).length=bs.length := by simpa [bs,rows] using profile_length k
  have short := short_profile k hk small
  have up := natural_ordered k
  have inc : bs.Pairwise (·≤·) := up.imp (fun x => x.le)
  have hp (p : ℕ) (mem : p∈bs) : p.Prime := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    exact (natural_primes hf).1
  have idx := indices_below bs up hp 0 (fun _ _ => Nat.zero_le _)
  have base : List.Forall₂ (·≤·) (lastRaised bs.length) bs := by
    refine List.forall₂_iff_get.mpr ⟨by simp [lastRaised],?_⟩
    intro i h₁ h₂
    simp only [lastRaised,List.get_eq_getElem,List.getElem_map,List.getElem_range]
    by_cases last : i+1=bs.length
    · rw [if_pos last]
      obtain ⟨p,mem,hp⟩ := present
      change p∈bs at mem
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
      have ordered := inc.rel_get_of_le (a:=⟨j,hj⟩) (b:=⟨i,h₂⟩) (by change j ≤ i; omega)
      calc
        53 ≤ p := hp
        _ = bs[j] := eq.symm
        _ ≤ bs[i] := ordered
    · rw [if_neg last,←index_table i (by omega)]
      have bound := idx.get (i:=i) (by simpa using h₂) h₂
      simpa only [List.get_eq_getElem,List.getElem_map,List.getElem_range',zero_add,one_mul] using bound
  rw [size]
  apply (zip_base_mono base (profile k)).trans
  have cost := sorted_minimum bs es (by simp [bs,es]) inc
  have endcap : zipPowers bs es=k := (zip_as_product rows).trans (natural_product k hk.ne')
  exact cost.trans_eq endcap

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def exceptional_support (k : ℕ) (hk : 0<k) (small : k<2^88)
    (exceptional : k≤exceptionCap (profile k)) : ((naturalRows k).map Prod.fst).Sublist smallPrimes := by
  have pos := hk.trans_le exceptional
  have all := raised_exclusions
  simp only [List.all_eq_true,decide_eq_true_eq] at all
  have cut := all _ (exception_member _ pos)
  change exceptionCap (profile k) < zipPowers (lastRaised (profile k).length) (profile k) at cut
  have tiny (p : ℕ) (mem : p∈(naturalRows k).map Prod.fst) : p<53 := by
    by_contra! big
    have h := large_prime_cost k hk small ⟨p,mem,big⟩
    omega
  have contained : ∀ p∈(naturalRows k).map Prod.fst,p∈smallPrimes := by
    intro p mem
    have lt := tiny p mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    have prime := (natural_primes hf).1
    have domain : ∀ i<53, Nat.Prime i → i∈smallPrimes := by decide +kernel
    exact domain _ lt prime
  exact List.sublist_of_subperm_of_sortedLE (List.subperm_of_subset (natural_nodup k) contained)
    ((natural_ordered k).imp (fun h => h.le)).sortedLE (by decide +kernel)

end DivisorCertificate
end

section
namespace DivisorCertificate
def knownRoots : List Nat := [10210200,10270260,10450440,10581480,10838520,11171160,11411400,12113640,12252240,12432420,12809160,13333320,13430340,13665960,13693680,13813800,14294280,14316120,14608440,16576560,17907120,18378360,19399380,20420400,20540520,20900880,21162960,21677040,22342320,22822800,24227280,24504480,25618320,26666640,27331920,27387360,27567540,27627600,28588560,28632240,29216880,30630600,33153120,34234200,35814240,36756720,38798760,41081040,41441400,46966920,49729680,52492440,58198140,59219160,61261200,68468400,70450380,73513440,77597520,78738660,82162080,82882800,88828740,91891800,93933840,94954860,96996900,99279180,104984880,116396280,122522400,136936800,140900760,155195040,157477320,165765600,174594420,177657480,183783600,189909720,193993800,198558360,205931880,211351140,212252040,226666440,232792560,234834600,281801520,290990700,314954640,349188840,355314960,379819440,387987600,397116720,411863760,422702280,424504080,453332880,465585120,469669200,472431960,480720240,486748080,502341840,506666160,513873360,519306480,523783260,524924400,526846320,532972440,543182640,555120720,561440880,563603040,569729160,575855280,581981400,588828240,592191600,595675080,629909280,698377680,710629920,759638880,775975200,794233440,823727520,845404560,849008160,892371480,944863920,1047566520,1065944880,1125164040,1139458320,1163962800,1191350160,1202761560,1338557220,1396755360,1409007600,1574773200,1690809120,1745944200,1784742960,1889727840,2327925600,2677114440,3375492120,3491888400,3569485920,3608284680,5354228880,6750984240,6983776800,7216569360,8031343320,10126476360,10708457760,10824854040,12258366120,16062686640,26771144400,32125373280,33754921200,40156716600,40505905440,53542288800,77636318760,80313433200,82990547640,4658179125600,4813451763120,9626903526240]
end DivisorCertificate
end

section
namespace DivisorCertificate

private def first_below {small full : List ℕ} (h : small.Sublist full) (asc : full.Pairwise (·≤·)) :
    List.Forall₂ (·≤·) (full.take small.length) small := by
  obtain ⟨f,same⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  have grow (i : ℕ) (hi : i<small.length) : i ≤ (f ⟨i,hi⟩).val := by
    induction i with
    | zero => omega
    | succ i ih =>
      have prev : i<small.length := by omega
      have step := f.strictMono (show (⟨i,prev⟩ : Fin small.length) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)
      have bound := ih prev
      change (f ⟨i,prev⟩).val < (f ⟨i+1,hi⟩).val at step
      omega
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp [h.length_le],?_⟩
  intro i il ir
  have fit : i<full.length := Nat.lt_of_lt_of_le ir h.length_le
  have first := asc.rel_get_of_le (a:=⟨i,fit⟩) (b:=f ⟨i,ir⟩) (grow i ir)
  calc
    (full.take small.length).get ⟨i,il⟩ = full.get ⟨i,fit⟩ := by simp only [List.get_eq_getElem,List.getElem_take]
    _ ≤ full.get (f ⟨i,ir⟩) := first
    _ = small.get ⟨i,ir⟩ := (same _).symm

def cheapest_completion (ps es : List ℕ) (fs : List (ℕ×ℕ)) (asc : ps.Pairwise (·≤·))
    (bases : (fs.map Prod.fst).Sublist ps) (order : es.SortedGE) (exps : es.Perm (fs.map Prod.snd)) :
    zipPowers ps es ≤ factorProduct fs := by
  have comp := zip_base_mono (first_below bases asc) es
  have len : es.length = (fs.map Prod.fst).length := by simpa using exps.length_eq
  rw [zip_take_enough _ _ _ len.le] at comp
  have sorted : es = (fs.map Prod.snd).insertionSort (·≥·) :=
    (exps.trans (List.perm_insertionSort _ _).symm).eq_of_sortedGE order List.sortedGE_insertionSort
  apply comp.trans
  rw [sorted,←zip_as_product fs]
  exact sorted_minimum _ _ (by simp) (asc.sublist bases)

def acceptRoot (k : ℕ) := decide (k≤10000000) || knownRoots.contains k

def scanRoots (accept : ℕ→Bool) (limit : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | _,[],root => decide (limit < root) || accept root
  | [],_::_,_ => true
  | p::ps,e::es,root =>
    let shape := e::es
    decide (ps.length+1 < shape.length ∨ limit < root*zipPowers (p::ps) shape) ||
      (scanRoots accept limit ps shape root &&
        shape.eraseDups.all (fun f => scanRoots accept limit ps (shape.erase f) (root*p^f)))

private def skip_if_different {p q : ℕ} {qs ps : List ℕ} (ne : q≠p) (sub : (q::qs).Sublist (p::ps)) :
    (q::qs).Sublist ps := by
  cases sub with
  | cons _ s => exact s
  | cons_cons _ _ => exact False.elim (ne rfl)

def scan_roots_sound (accept : ℕ→Bool) (limit : ℕ) (ps es : List ℕ) (fs : List (ℕ×ℕ)) (root : ℕ)
    (asc : ps.Pairwise (·≤·)) (bases : (fs.map Prod.fst).Sublist ps)
    (order : es.SortedGE) (per : es.Perm (fs.map Prod.snd)) (fits : root*factorProduct fs≤limit)
    (test : scanRoots accept limit ps es root=true) : accept (root*factorProduct fs)=true := by
  induction ps generalizing es fs root with
  | nil =>
    have empty : fs=[] := List.length_eq_zero_iff.mp (by simpa using bases.length_le)
    subst fs
    have emp : es=[] := List.length_eq_zero_iff.mp (by simpa using per.length_eq)
    subst es
    simpa [scanRoots,factorProduct,show ¬limit<root by simpa [factorProduct] using fits.not_gt] using test
  | cons p ps ih =>
    cases fs with
    | nil =>
      have emp : es=[] := List.length_eq_zero_iff.mp (by simpa using per.length_eq)
      subst es
      simpa [scanRoots,factorProduct,show ¬limit<root by simpa [factorProduct] using fits.not_gt] using test
    | cons row fs =>
      obtain ⟨q,f⟩ := row
      cases es with
      | nil => simp at per
      | cons e es =>
        have len := per.length_eq
        have noShort := bases.length_le
        simp only [List.length_cons,List.length_map] at len noShort
        have minCost := (Nat.mul_le_mul_left root (cheapest_completion (p::ps) (e::es) ((q,f)::fs) asc bases order per)).trans fits
        have can : ¬(ps.length+1 < (e::es).length ∨ limit < root*zipPowers (p::ps) (e::es)) := by
          simp only [List.length_cons];omega
        simp only [scanRoots,decide_eq_false can,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at test
        have tail := (List.pairwise_cons.mp asc).2
        by_cases same : q=p
        · subst q
          have sub := List.cons_sublist_cons.mp bases
          have mem : f∈e::es := per.mem_iff.mpr (by simp)
          have chosen := test.2 f (List.mem_eraseDups.mpr mem)
          have rest : ((e::es).erase f).Perm (fs.map Prod.snd) := by
            simpa only [List.map_cons,List.erase_cons_head] using per.erase f
          have remain : ((e::es).erase f).SortedGE := (order.pairwise.sublist List.erase_sublist).sortedGE
          have cost : root*p^f*factorProduct fs≤limit := by
            change root*(factorProduct fs*p^f)≤limit at fits
            nlinarith only [fits]
          have val := ih _ fs (root*p^f) tail sub remain rest cost chosen
          simpa only [factorProduct,Nat.mul_assoc,Nat.mul_comm (p^f) (factorProduct fs)] using val
        · exact ih _ ((q,f)::fs) root tail (skip_if_different same bases) order per fits test.1

end DivisorCertificate
end

section
namespace DivisorCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
def residual_tables_checked : exceptions.all
    (fun z => scanRoots acceptRoot z.2 smallPrimes z.1 1)=true := by
  decide +kernel

def residual_membership (k : ℕ) (lo : 10000000<k) (small : k<2^88)
    (ex : k≤exceptionCap (profile k)) : k∈knownRoots := by
  have kp : 0<k := by omega
  have each := residual_tables_checked
  simp only [List.all_eq_true] at each
  have tested := each _ (exception_member (profile k) (kp.trans_le ex))
  have inc : smallPrimes.Pairwise (·≤·) := by decide +kernel
  have below := scan_roots_sound acceptRoot (exceptionCap (profile k)) smallPrimes (profile k) (naturalRows k) 1
    inc (exceptional_support k kp small ex) List.sortedGE_insertionSort (List.perm_insertionSort _ _)
    (by simpa [natural_product k kp.ne'] using ex) tested
  simpa only [one_mul,natural_product k kp.ne',acceptRoot,decide_eq_false lo.not_ge,Bool.false_or,List.contains_iff_mem] using below

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

structure ResidualInput where
  root : ℕ
  left : List (ℕ×ℕ)
  right : List (ℕ×ℕ)
  deriving Inhabited

def residueTable : Array ResidualInput := #[⟨10210200,[(2,6),(7,2),(13,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨10270260,[(3,6),(7,2),(13,2)],[(2,4),(5,2),(11,2),(19,2)]⟩,
⟨10450440,[(2,6),(7,2),(13,2)],[(3,4),(5,2),(11,2),(29,2)]⟩,
⟨10581480,[(2,6),(7,2),(17,2)],[(3,4),(5,2),(13,2),(19,2)]⟩,
⟨10838520,[(2,6),(7,2),(17,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨11171160,[(2,6),(7,2),(13,2)],[(3,4),(5,2),(11,2),(31,2)]⟩,
⟨11411400,[(2,6),(7,2),(13,2)],[(5,4),(3,2),(11,2),(19,2)]⟩,
⟨12113640,[(2,6),(7,2),(19,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨12252240,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨12432420,[(3,6),(7,2),(13,2)],[(2,4),(5,2),(11,2),(23,2)]⟩,
⟨12809160,[(2,6),(7,2),(17,2)],[(3,4),(5,2),(13,2),(23,2)]⟩,
⟨13333320,[(2,6),(7,2),(13,2)],[(3,4),(5,2),(11,2),(37,2)]⟩,
⟨13430340,[(3,6),(7,2),(17,2)],[(2,4),(5,2),(11,2),(19,2)]⟩,
⟨13665960,[(2,6),(7,2),(17,2)],[(3,4),(5,2),(11,2),(29,2)]⟩,
⟨13693680,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨13813800,[(2,6),(7,2),(13,2)],[(5,4),(3,2),(11,2),(23,2)]⟩,
⟨14294280,[(2,6),(5,2),(13,2)],[(7,4),(3,2),(11,2),(17,2)]⟩,
⟨14316120,[(2,6),(7,2),(19,2)],[(3,4),(5,2),(13,2),(23,2)]⟩,
⟨14608440,[(2,6),(7,2),(17,2)],[(3,4),(5,2),(11,2),(31,2)]⟩,
⟨16576560,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨17907120,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨18378360,[(2,6),(5,2),(11,2),(17,2)],[(3,6),(7,2),(13,2)]⟩,
⟨19399380,[(2,4),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨20420400,[(2,8),(7,2),(13,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨20540520,[(2,6),(5,2),(11,2),(19,2)],[(3,6),(7,2),(13,2)]⟩,
⟨20900880,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(29,2)]⟩,
⟨21162960,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(13,2),(19,2)]⟩,
⟨21677040,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨22342320,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(31,2)]⟩,
⟨22822800,[(2,8),(7,2),(13,2)],[(5,4),(3,2),(11,2),(19,2)]⟩,
⟨24227280,[(2,8),(7,2),(19,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨24504480,[(2,10),(7,2),(13,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨25618320,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(13,2),(23,2)]⟩,
⟨26666640,[(2,8),(7,2),(13,2)],[(3,4),(5,2),(11,2),(37,2)]⟩,
⟨27331920,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(11,2),(29,2)]⟩,
⟨27387360,[(2,10),(7,2),(13,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨27567540,[(3,8),(7,2),(13,2)],[(2,4),(5,2),(11,2),(17,2)]⟩,
⟨27627600,[(2,8),(7,2),(13,2)],[(5,4),(3,2),(11,2),(23,2)]⟩,
⟨28588560,[(2,8),(5,2),(13,2)],[(7,4),(3,2),(11,2),(17,2)]⟩,
⟨28632240,[(2,8),(7,2),(19,2)],[(3,4),(5,2),(13,2),(23,2)]⟩,
⟨29216880,[(2,8),(7,2),(17,2)],[(3,4),(5,2),(11,2),(31,2)]⟩,
⟨30630600,[(2,6),(7,2),(11,2),(17,2)],[(3,4),(5,4),(13,2)]⟩,
⟨33153120,[(2,10),(7,2),(13,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨34234200,[(2,6),(7,2),(11,2),(19,2)],[(3,4),(5,4),(13,2)]⟩,
⟨35814240,[(2,10),(7,2),(17,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨36756720,[(2,8),(7,2),(13,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨38798760,[(2,6),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨41081040,[(2,8),(7,2),(13,2)],[(3,6),(5,2),(11,2),(19,2)]⟩,
⟨41441400,[(2,6),(7,2),(11,2),(23,2)],[(3,4),(5,4),(13,2)]⟩,
⟨46966920,[(2,6),(7,2),(13,2),(23,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨49729680,[(2,8),(7,2),(13,2)],[(3,6),(5,2),(11,2),(23,2)]⟩,
⟨52492440,[(2,6),(7,2),(13,2),(23,2)],[(3,2),(5,2),(11,2),(19,2)]⟩,
⟨58198140,[(2,4),(5,2),(11,2),(17,2)],[(3,4),(7,2),(13,2),(19,2)]⟩,
⟨59219160,[(2,6),(7,2),(13,2),(29,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨61261200,[(2,8),(7,2),(13,2)],[(3,4),(5,4),(11,2),(17,2)]⟩,
⟨68468400,[(2,8),(7,2),(13,2)],[(3,4),(5,4),(11,2),(19,2)]⟩,
⟨70450380,[(2,4),(5,2),(11,2),(17,2)],[(3,4),(7,2),(13,2),(23,2)]⟩,
⟨73513440,[(2,10),(7,2),(13,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨77597520,[(2,8),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨78738660,[(2,4),(5,2),(11,2),(19,2)],[(3,4),(7,2),(13,2),(23,2)]⟩,
⟨82162080,[(2,10),(7,2),(13,2)],[(3,6),(5,2),(11,2),(19,2)]⟩,
⟨82882800,[(2,8),(7,2),(13,2)],[(3,4),(5,4),(11,2),(23,2)]⟩,
⟨88828740,[(2,4),(5,2),(11,2),(17,2)],[(3,4),(7,2),(13,2),(29,2)]⟩,
⟨91891800,[(2,6),(5,4),(13,2)],[(3,6),(7,2),(11,2),(17,2)]⟩,
⟨93933840,[(2,8),(7,2),(13,2),(23,2)],[(3,2),(5,2),(11,2),(17,2)]⟩,
⟨94954860,[(2,4),(5,2),(11,2),(17,2)],[(3,4),(7,2),(13,2),(31,2)]⟩,
⟨96996900,[(2,4),(3,2),(11,2),(17,2)],[(5,4),(7,2),(13,2),(19,2)]⟩,
⟨99279180,[(2,4),(5,2),(11,2),(19,2)],[(3,4),(7,2),(13,2),(29,2)]⟩,
⟨104984880,[(2,8),(7,2),(13,2),(23,2)],[(3,2),(5,2),(11,2),(19,2)]⟩,
⟨116396280,[(2,6),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨122522400,[(2,10),(7,2),(13,2)],[(3,4),(5,4),(11,2),(17,2)]⟩,
⟨136936800,[(2,10),(7,2),(13,2)],[(3,4),(5,4),(11,2),(19,2)]⟩,
⟨140900760,[(2,6),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨155195040,[(2,10),(11,2),(17,2)],[(3,2),(5,2),(7,2),(13,2),(19,2)]⟩,
⟨157477320,[(2,6),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨165765600,[(2,10),(7,2),(13,2)],[(3,4),(5,4),(11,2),(23,2)]⟩,
⟨174594420,[(3,6),(7,2),(13,2),(19,2)],[(2,4),(5,2),(11,2),(17,2)]⟩,
⟨177657480,[(2,6),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨183783600,[(2,8),(7,2),(11,2),(17,2)],[(3,6),(5,4),(13,2)]⟩,
⟨189909720,[(2,6),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨193993800,[(2,6),(7,2),(13,2),(19,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨198558360,[(2,6),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨205931880,[(2,6),(7,2),(17,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨211351140,[(3,6),(7,2),(13,2),(23,2)],[(2,4),(5,2),(11,2),(17,2)]⟩,
⟨212252040,[(2,6),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨226666440,[(2,6),(7,2),(13,2),(37,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨232792560,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨234834600,[(2,6),(7,2),(13,2),(23,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨281801520,[(2,8),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨290990700,[(2,4),(5,4),(13,2),(19,2)],[(3,4),(7,2),(11,2),(17,2)]⟩,
⟨314954640,[(2,8),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨349188840,[(2,6),(5,2),(11,2),(17,2)],[(3,6),(7,2),(13,2),(19,2)]⟩,
⟨355314960,[(2,8),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨379819440,[(2,8),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨387987600,[(2,8),(7,2),(13,2),(19,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨397116720,[(2,8),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨411863760,[(2,8),(7,2),(17,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨422702280,[(2,6),(5,2),(11,2),(17,2)],[(3,6),(7,2),(13,2),(23,2)]⟩,
⟨424504080,[(2,8),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨453332880,[(2,8),(7,2),(13,2),(37,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨465585120,[(2,10),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨469669200,[(2,8),(7,2),(13,2),(23,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨472431960,[(2,6),(5,2),(11,2),(19,2)],[(3,6),(7,2),(13,2),(23,2)]⟩,
⟨480720240,[(2,8),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨486748080,[(2,8),(7,2),(17,2),(23,2)],[(3,4),(5,2),(13,2),(19,2)]⟩,
⟨502341840,[(2,8),(7,2),(13,2),(41,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨506666160,[(2,8),(7,2),(13,2),(37,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨513873360,[(2,8),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(23,2)]⟩,
⟨519306480,[(2,8),(7,2),(17,2),(29,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨523783260,[(3,8),(7,2),(13,2),(19,2)],[(2,4),(5,2),(11,2),(17,2)]⟩,
⟨524924400,[(2,8),(7,2),(13,2),(23,2)],[(5,4),(3,2),(11,2),(19,2)]⟩,
⟨526846320,[(2,8),(7,2),(13,2),(43,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨532972440,[(2,6),(5,2),(11,2),(17,2)],[(3,6),(7,2),(13,2),(29,2)]⟩,
⟨543182640,[(2,8),(5,2),(13,2),(19,2)],[(7,4),(3,2),(11,2),(17,2)]⟩,
⟨555120720,[(2,8),(7,2),(17,2),(31,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨561440880,[(2,8),(7,2),(13,2),(41,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨563603040,[(2,10),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨569729160,[(2,6),(5,2),(11,2),(17,2)],[(3,6),(7,2),(13,2),(31,2)]⟩,
⟨575855280,[(2,8),(7,2),(13,2),(47,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨581981400,[(2,6),(7,2),(11,2),(17,2)],[(3,4),(5,4),(13,2),(19,2)]⟩,
⟨588828240,[(2,8),(7,2),(13,2),(43,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨592191600,[(2,8),(7,2),(13,2),(29,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨595675080,[(2,6),(5,2),(11,2),(19,2)],[(3,6),(7,2),(13,2),(29,2)]⟩,
⟨629909280,[(2,10),(7,2),(13,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨698377680,[(2,8),(7,2),(13,2),(19,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨710629920,[(2,10),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨759638880,[(2,10),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(17,2)]⟩,
⟨775975200,[(2,10),(7,2),(13,2),(19,2)],[(5,4),(3,2),(11,2),(17,2)]⟩,
⟨794233440,[(2,10),(7,2),(13,2),(29,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨823727520,[(2,10),(7,2),(17,2),(23,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨845404560,[(2,8),(7,2),(13,2),(23,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨849008160,[(2,10),(7,2),(13,2),(31,2)],[(3,4),(5,2),(11,2),(19,2)]⟩,
⟨892371480,[(2,6),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨944863920,[(2,8),(7,2),(13,2),(23,2)],[(3,6),(5,2),(11,2),(19,2)]⟩,
⟨1047566520,[(3,8),(7,2),(13,2),(19,2)],[(2,6),(5,2),(11,2),(17,2)]⟩,
⟨1065944880,[(2,8),(7,2),(13,2),(29,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨1125164040,[(2,6),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2),(29,2)]⟩,
⟨1139458320,[(2,8),(7,2),(13,2),(31,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨1163962800,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,4),(11,2),(17,2)]⟩,
⟨1191350160,[(2,8),(7,2),(13,2),(29,2)],[(3,6),(5,2),(11,2),(19,2)]⟩,
⟨1202761560,[(2,6),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2),(31,2)]⟩,
⟨1338557220,[(2,4),(5,2),(11,2),(17,2),(23,2)],[(3,4),(7,2),(13,2),(19,2)]⟩,
⟨1396755360,[(2,10),(7,2),(13,2),(19,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨1409007600,[(2,8),(7,2),(13,2),(23,2)],[(3,4),(5,4),(11,2),(17,2)]⟩,
⟨1574773200,[(2,8),(7,2),(13,2),(23,2)],[(3,4),(5,4),(11,2),(19,2)]⟩,
⟨1690809120,[(2,10),(7,2),(13,2),(23,2)],[(3,6),(5,2),(11,2),(17,2)]⟩,
⟨1745944200,[(2,6),(5,4),(13,2),(19,2)],[(3,6),(7,2),(11,2),(17,2)]⟩,
⟨1784742960,[(2,8),(7,2),(13,2),(19,2)],[(3,2),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨1889727840,[(2,10),(7,2),(13,2),(23,2)],[(3,6),(5,2),(11,2),(19,2)]⟩,
⟨2327925600,[(2,10),(7,2),(13,2),(19,2)],[(3,4),(5,4),(11,2),(17,2)]⟩,
⟨2677114440,[(2,6),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨3375492120,[(2,6),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(29,2)]⟩,
⟨3491888400,[(2,8),(7,2),(11,2),(17,2)],[(3,6),(5,4),(13,2),(19,2)]⟩,
⟨3569485920,[(2,10),(11,2),(17,2),(23,2)],[(3,2),(5,2),(7,2),(13,2),(19,2)]⟩,
⟨3608284680,[(2,6),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(31,2)]⟩,
⟨5354228880,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨6750984240,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(29,2)]⟩,
⟨6983776800,[(2,10),(7,2),(11,2),(17,2)],[(3,6),(5,4),(13,2),(19,2)]⟩,
⟨7216569360,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(31,2)]⟩,
⟨8031343320,[(2,6),(5,2),(11,2),(17,2),(23,2)],[(3,6),(7,2),(13,2),(19,2)]⟩,
⟨10126476360,[(2,6),(5,2),(11,2),(17,2),(29,2)],[(3,6),(7,2),(13,2),(19,2)]⟩,
⟨10708457760,[(2,10),(7,2),(13,2),(19,2)],[(3,4),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨10824854040,[(2,6),(5,2),(11,2),(17,2),(31,2)],[(3,6),(7,2),(13,2),(19,2)]⟩,
⟨12258366120,[(2,6),(5,2),(11,2),(17,2),(29,2)],[(3,6),(7,2),(13,2),(23,2)]⟩,
⟨16062686640,[(2,8),(7,2),(13,2),(19,2)],[(3,6),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨26771144400,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,4),(11,2),(17,2),(23,2)]⟩,
⟨32125373280,[(2,10),(7,2),(13,2),(19,2)],[(3,6),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨33754921200,[(2,8),(7,2),(13,2),(19,2)],[(3,4),(5,4),(11,2),(17,2),(29,2)]⟩,
⟨40156716600,[(2,6),(5,4),(13,2),(19,2)],[(3,6),(7,2),(11,2),(17,2),(23,2)]⟩,
⟨40505905440,[(2,10),(7,2),(13,2),(19,2)],[(3,6),(5,2),(11,2),(17,2),(29,2)]⟩,
⟨53542288800,[(2,10),(7,2),(13,2),(19,2)],[(3,4),(5,4),(11,2),(17,2),(23,2)]⟩,
⟨77636318760,[(2,6),(7,2),(13,2),(19,2),(29,2)],[(3,4),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨80313433200,[(2,8),(7,2),(11,2),(17,2),(23,2)],[(3,6),(5,4),(13,2),(19,2)]⟩,
⟨82990547640,[(2,6),(7,2),(13,2),(19,2),(31,2)],[(3,4),(5,2),(11,2),(17,2),(23,2)]⟩,
⟨4658179125600,[(2,10),(7,2),(11,2),(17,2),(23,2)],[(3,6),(5,4),(13,2),(19,2),(29,2)]⟩,
⟨4813451763120,[(2,8),(7,2),(13,2),(19,2),(29,2)],[(3,4),(5,2),(11,2),(17,2),(23,2),(31,2)]⟩,
⟨9626903526240,[(2,10),(7,2),(13,2),(19,2),(29,2)],[(3,4),(5,2),(11,2),(17,2),(23,2),(31,2)]⟩]

def residueTest (i : ℕ) : Bool :=
  let z:=residueTable[i]?.getD default
  let A:=factorProduct z.left
  let B:=factorProduct z.right
  primeRowsB z.left && primeRowsB z.right && decide (A.Coprime B ∧ A*B=z.root*z.root ∧
    exactBySweep z.root z.left z.right ≤ lowerLevels.atRoot z.root*z.root)

def residue_sound (i : ℕ) (pass : residueTest i=true) :
    let k:=(residueTable[i]?.getD default).root
    S2 (k*k) ≤ lowerLevels.atRoot k*k := by
  let z:=residueTable[i]?.getD default
  change S2 (z.root*z.root) ≤ lowerLevels.atRoot z.root*z.root
  simp only [residueTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  rw [←sweep_square z.root z.left z.right pass.1.1 pass.1.2 pass.2.1 pass.2.2.1]
  exact pass.2.2.2

def roots_of_residue_span (all : CheckSpan residueTest 0 177) :
    ∀ k∈knownRoots,S2 (k*k) ≤ lowerLevels.atRoot k*k := by
  have eq : knownRoots=(List.range 177).map (fun i => (residueTable[i]?.getD default).root) := by decide +kernel
  rw [eq]
  intro k mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact residue_sound _ (all i (Nat.zero_le _) (List.mem_range.mp hi))

end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand0 : CheckSpan residueTest 0 4 := checked_span _ 0 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand1 : CheckSpan residueTest 4 8 := checked_span _ 4 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand2 : CheckSpan residueTest 8 12 := checked_span _ 8 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand3 : CheckSpan residueTest 12 16 := checked_span _ 12 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand4 : CheckSpan residueTest 16 20 := checked_span _ 16 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand5 : CheckSpan residueTest 20 24 := checked_span _ 20 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand6 : CheckSpan residueTest 24 28 := checked_span _ 24 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand7 : CheckSpan residueTest 28 32 := checked_span _ 28 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand8 : CheckSpan residueTest 32 36 := checked_span _ 32 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand9 : CheckSpan residueTest 36 40 := checked_span _ 36 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand10 : CheckSpan residueTest 40 44 := checked_span _ 40 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand11 : CheckSpan residueTest 44 48 := checked_span _ 44 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand12 : CheckSpan residueTest 48 52 := checked_span _ 48 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand13 : CheckSpan residueTest 52 56 := checked_span _ 52 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand14 : CheckSpan residueTest 56 60 := checked_span _ 56 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand15 : CheckSpan residueTest 60 64 := checked_span _ 60 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand16 : CheckSpan residueTest 64 68 := checked_span _ 64 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand17 : CheckSpan residueTest 68 72 := checked_span _ 68 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand18 : CheckSpan residueTest 72 76 := checked_span _ 72 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand19 : CheckSpan residueTest 76 80 := checked_span _ 76 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand20 : CheckSpan residueTest 80 84 := checked_span _ 80 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand21 : CheckSpan residueTest 84 88 := checked_span _ 84 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand22 : CheckSpan residueTest 88 92 := checked_span _ 88 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand23 : CheckSpan residueTest 92 96 := checked_span _ 92 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand24 : CheckSpan residueTest 96 100 := checked_span _ 96 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand25 : CheckSpan residueTest 100 104 := checked_span _ 100 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand26 : CheckSpan residueTest 104 108 := checked_span _ 104 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand27 : CheckSpan residueTest 108 112 := checked_span _ 108 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand28 : CheckSpan residueTest 112 116 := checked_span _ 112 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand29 : CheckSpan residueTest 116 120 := checked_span _ 116 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand30 : CheckSpan residueTest 120 124 := checked_span _ 120 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand31 : CheckSpan residueTest 124 128 := checked_span _ 124 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand32 : CheckSpan residueTest 128 132 := checked_span _ 128 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand33 : CheckSpan residueTest 132 136 := checked_span _ 132 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand34 : CheckSpan residueTest 136 140 := checked_span _ 136 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand35 : CheckSpan residueTest 140 144 := checked_span _ 140 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand36 : CheckSpan residueTest 144 148 := checked_span _ 144 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand37 : CheckSpan residueTest 148 152 := checked_span _ 148 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand38 : CheckSpan residueTest 152 156 := checked_span _ 152 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand39 : CheckSpan residueTest 156 160 := checked_span _ 156 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand40 : CheckSpan residueTest 160 164 := checked_span _ 160 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand41 : CheckSpan residueTest 164 168 := checked_span _ 164 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand42 : CheckSpan residueTest 168 172 := checked_span _ 168 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand43 : CheckSpan residueTest 172 176 := checked_span _ 172 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 35000000 in
private def residueBand44 : CheckSpan residueTest 176 177 := checked_span _ 176 1 (by decide +kernel)
def known_roots_bound : ∀ k∈knownRoots, OMA.S_oeis_a141406.S2 (k*k) ≤ lowerLevels.atRoot k*k := roots_of_residue_span (join_span (join_span (join_span (join_span (join_span residueBand0 residueBand1) (join_span residueBand2 (join_span residueBand3 residueBand4))) (join_span (join_span residueBand5 (join_span residueBand6 residueBand7)) (join_span residueBand8 (join_span residueBand9 residueBand10)))) (join_span (join_span (join_span residueBand11 residueBand12) (join_span residueBand13 (join_span residueBand14 residueBand15))) (join_span (join_span residueBand16 (join_span residueBand17 residueBand18)) (join_span residueBand19 (join_span residueBand20 residueBand21))))) (join_span (join_span (join_span (join_span residueBand22 residueBand23) (join_span residueBand24 (join_span residueBand25 residueBand26))) (join_span (join_span residueBand27 (join_span residueBand28 residueBand29)) (join_span residueBand30 (join_span residueBand31 residueBand32)))) (join_span (join_span (join_span residueBand33 (join_span residueBand34 residueBand35)) (join_span residueBand36 (join_span residueBand37 residueBand38))) (join_span (join_span residueBand39 (join_span residueBand40 residueBand41)) (join_span residueBand42 (join_span residueBand43 residueBand44))))))
end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def profile_range_witness (k : ℕ) (lo : 10000000 < k) (hi : k < 2^88) :
    ∃ B : ℕ, 0 < B ∧ B < k*k ∧ S2 (k*k) ≤ S1 B := by
  have bound : S2 (k*k) ≤ lowerLevels.atRoot k*k := by
    by_cases outside : exceptionCap (profile k) < k
    · exact outside_exceptions all_profiles_checked k lo hi outside
    · exact known_roots_bound k (residual_membership k lo hi (by omega))
  obtain ⟨B,pos,prior,value⟩ := lowerLevels_witness k (by omega) hi
  exact ⟨B,pos,prior,bound.trans value⟩

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

def RatioCut (d : ℕ) (es : List ℕ) : Prop :=
  ∃ j, j<es.length ∧
    let q:=Nat.nth Nat.Prime j
    d*(q+1)*squareWidth (es.drop j) ≤ (q-1)*squareCount (es.drop j)

def checkRatio (d : ℕ) (es : List ℕ) : Bool :=
  (List.range (min es.length 6)).any (fun j =>
    decide (d*(primeAt j+1)*computedWidth (es.drop j) ≤ (primeAt j-1)*squareCount (es.drop j)))

def check_ratio_sound (d : ℕ) (es : List ℕ) (h : checkRatio d es=true) : RatioCut d es := by
  obtain ⟨j,mem,good⟩ := List.any_eq_true.mp h
  have fit := List.mem_range.mp mem
  refine ⟨j,by omega,?_⟩
  dsimp only
  rw [index_table j (by omega)]
  simpa only [decide_eq_true_eq,computed_width_eq] using good

private def concentration_prefix (xs ys : List ℕ) : concentration (xs++ys) ≤ concentration ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (concentration_extend x (xs++ys)).trans ih

private def extend_ratio (a b : ℕ) (xs ys : List ℕ)
    (h : a*squareWidth xs ≤ b*squareCount xs) :
    a*squareWidth (xs++ys) ≤ b*squareCount (xs++ys) := by
  have c : concentration (xs++ys) ≤ concentration xs := by
    rw [concentration_perm (List.perm_append_comm (l₁:=xs) (l₂:=ys))]
    exact concentration_prefix ys xs
  have rat := (div_le_div_iff₀ (by exact_mod_cast count_pos (xs++ys) : (0:ℚ)<squareCount (xs++ys))
    (by exact_mod_cast count_pos xs : (0:ℚ)<squareCount xs)).mp c
  have int : squareWidth (xs++ys)*squareCount xs ≤ squareWidth xs*squareCount (xs++ys) := by exact_mod_cast rat
  apply Nat.le_of_mul_le_mul_right _ (count_pos xs)
  nlinarith only [Nat.mul_le_mul_left a int,Nat.mul_le_mul_right (squareCount (xs++ys)) h]

def extend_cut {d : ℕ} {es : List ℕ} (tail : List ℕ) (h : RatioCut d es) : RatioCut d (es++tail) := by
  obtain ⟨j,fit,w⟩ := h
  refine ⟨j,by simp only [List.length_append]; omega,?_⟩
  dsimp only at *
  rw [List.drop_append_of_le_length fit.le]
  exact extend_ratio _ _ _ _ w

def cut_upper (d k : ℕ) (hk : 0<k) (cut : RatioCut d (profile k)) :
    2*d*S2 (k*k) ≤ k*(d+squareCount (profile k)) := by
  obtain ⟨j,fit,cmp⟩ := cut
  let q:=Nat.nth Nat.Prime j
  let a:=squareCount ((profile k).take j)
  let b:=squareCount ((profile k).drop j)
  let w:=squareWidth ((profile k).drop j)
  change d*(q+1)*w ≤ (q-1)*b at cmp
  have orig := profile_upper k hk j fit
  change 2*(q-1)*S2 (k*k) ≤ k*((q-1)+(q+1)*a*w) at orig
  have cnt : squareCount (profile k)=a*b := by
    rw [←count_append,List.take_append_drop]
  rw [cnt]
  have qp : 0<q-1 := by have := (Nat.prime_nth_prime j).two_le; dsimp only [q]; omega
  apply Nat.le_of_mul_le_mul_right _ qp
  nlinarith only [Nat.mul_le_mul_left d orig,Nat.mul_le_mul_left (k*a) cmp]

end DivisorCertificate
end

section
namespace DivisorCertificate

def uniformWalk (d threshold : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0,_,pref => checkRatio d pref
  | fuel+1,prev,pref => checkRatio d pref ||
    (decide (squareCount pref≤threshold) && (List.range prev).all (fun i =>
      uniformWalk d threshold fuel (i+1) (pref++[i+1])))

def uniform_walk_sound (d threshold fuel prev : ℕ) (pref tail : List ℕ)
    (pos : ∀ e∈tail, 0<e) (order : (prev::tail).Pairwise (·≥·))
    (check : uniformWalk d threshold fuel prev pref=true) :
    squareCount (pref++tail) ≤ threshold ∨ RatioCut d (pref++tail) := by
  induction fuel generalizing prev pref tail with
  | zero => exact Or.inr (extend_cut tail (check_ratio_sound _ _ check))
  | succ fuel ih =>
    simp only [uniformWalk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    rcases check with cut | ⟨fit,sub⟩
    · exact Or.inr (extend_cut tail (check_ratio_sound _ _ cut))
    · cases tail with
      | nil => simpa using Or.inl fit
      | cons e es =>
        obtain ⟨le,sorted⟩ := List.pairwise_cons.mp order
        have ep := pos e (by simp)
        have top := le e (by simp)
        have child := sub (e-1) (List.mem_range.mpr (by omega))
        rw [show e-1+1=e by omega] at child
        simpa only [List.append_assoc,List.singleton_append] using
          ih e (pref++[e]) es (fun i hi => pos i (by simp [hi])) sorted child

private def one_cut (d e : ℕ) (h : 3*d ≤ 2*e+1) : RatioCut d [e] := by
  refine ⟨0,by simp,?_⟩
  have two := index_table 0 (by decide)
  change Nat.nth Nat.Prime 0=2 at two
  have width : squareWidth [e]=1 := by simp [width_cons,shapeLengths,tally]
  simp only [two,List.drop_zero,width,count_cons,show squareCount []=1 by rfl,Nat.reduceAdd,Nat.reduceSub,
    mul_one,one_mul]
  omega

def uniform_result (d threshold fuel u : ℕ) (large : 3*d≤2*(u+1)+1)
    (check : uniformWalk d threshold fuel u []=true) (es : List ℕ)
    (order : es.SortedGE) (pos : ∀ e∈es,0<e) : squareCount es≤threshold ∨ RatioCut d es := by
  cases es with
  | nil => exact uniform_walk_sound _ _ _ _ [] [] (by simp) (by simp) check
  | cons e es =>
    by_cases small : e≤u
    · have all : (u::e::es).Pairwise (·≥·) := by
        refine List.pairwise_cons.mpr ⟨?_,order.pairwise⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact small
        · exact ((List.pairwise_cons.mp order.pairwise).1 z mem).trans small
      exact uniform_walk_sound _ _ _ _ [] (e::es) pos all check
    · exact Or.inr (extend_cut es (one_cut d e (by omega)))

end DivisorCertificate
end

section
namespace DivisorCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private def verified : uniformWalk 6 677587275 16 8 []=true := by decide +kernel

def uniform6 (es : List ℕ) (order : es.SortedGE) (pos : ∀ e∈es,0<e) :
    squareCount es≤677587275 ∨ RatioCut 6 es :=
  uniform_result _ _ _ _ (by decide) verified es order pos

end DivisorCertificate
end

section
namespace DivisorCertificate

def gainStep : ℕ → ℕ
  | 0 => 406 | 1 => 189 | 2 => 125 | 3 => 93 | 4 => 75 | 5 => 62 | 6 => 53 | 7 => 47 | _ => 42

def gainTotal : ℕ → ℕ
  | 0 => 0
  | e+1 => gainTotal e + gainStep e

def later_gain (e : ℕ) (h : 8≤e) : gainStep e=42 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

def gain_le (e : ℕ) : gainStep e≤406 := by
  by_cases big : 8≤e
  · rw [later_gain e big]; decide
  · have small : e≤7 := by omega
    interval_cases e <;> decide

def one_gain_power (e : ℕ) : (2*(e+1)+1)^256 ≤ (2*e+1)^256 * 2^(gainStep e) := by
  by_cases small : e≤7
  · interval_cases e <;> decide +kernel
  rw [later_gain e (by omega)]
  have step : 17*(2*(e+1)+1)≤19*(2*e+1) := by omega
  have rate : (19:ℕ)^256 ≤ 17^256*2^42 := by decide +kernel
  have lhs := Nat.pow_le_pow_left step 256
  rw [mul_pow,mul_pow] at lhs
  have rhs := Nat.mul_le_mul_right ((2*e+1)^256) rate
  exact Nat.le_of_mul_le_mul_right (c:=17^256) (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lhs.trans rhs) (by decide)

def gain_power (e : ℕ) : (2*e+1)^256 ≤ 2^(gainTotal e) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [gainTotal,pow_add]
    exact (one_gain_power e).trans (Nat.mul_le_mul_right _ ih)

def bitCost (p : ℕ) := (p^256).log2

def cost_power (p : ℕ) (pos : 0<p) : 2^(bitCost p) ≤ p^256 :=
  Nat.log2_self_le (pow_ne_zero _ pos.ne')

def min_cost (p : ℕ) (two : 2≤p) : 256 ≤ bitCost p :=
  (Nat.le_log2 (pow_ne_zero _ (by omega : p≠0))).mpr (Nat.pow_le_pow_left two 256)

def large_cost (p : ℕ) (large : 1024≤p) : 2560 ≤ bitCost p := by
  apply (Nat.le_log2 (pow_ne_zero _ (by omega : p≠0))).mpr
  exact (show (2:ℕ)^2560 ≤ 1024^256 by decide +kernel).trans (Nat.pow_le_pow_left large 256)

def extraGain (W w : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => extraGain W w e + (W*gainStep e - 406*w)

def surcharge (W w : ℕ) := extraGain W w 8

def weighted_gain (W w e : ℕ) : W*gainTotal e ≤ 406*w*e + extraGain W w e := by
  induction e with
  | zero => simp [gainTotal,extraGain]
  | succ e ih =>
    rw [gainTotal,Nat.mul_add,extraGain,Nat.mul_succ]
    omega

def extra_bound (W w : ℕ) (maxW : W≤2404) (minw : 256≤w) (e : ℕ) :
    extraGain W w e ≤ surcharge W w := by
  have mono : Monotone (extraGain W w) := monotone_nat_of_le_succ (fun n => Nat.le_add_right _ _)
  by_cases small : e≤8
  · exact mono small
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 8≤e by omega)
    subst e
    clear small
    induction n with
    | zero => rfl
    | succ n ih =>
      change extraGain W w ((8+n)+1) ≤ _
      rw [extraGain,later_gain (8+n) (by omega),Nat.sub_eq_zero_of_le (show W*42≤406*w by omega),add_zero]
      exact ih

def zero_surcharge (W w : ℕ) (large : W≤w) : surcharge W w=0 := by
  have zero (e : ℕ) : extraGain W w e=0 := by
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [extraGain,ih,zero_add,Nat.sub_eq_zero_of_le]
      exact (Nat.mul_le_mul_left W (gain_le e)).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left 406 large)
  exact zero 8

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def rowCost (xs : List (ℕ×ℕ)) := tally xs (fun z => bitCost z.1*z.2)
def rowGain (xs : List (ℕ×ℕ)) := tally xs (fun z => gainTotal z.2)

def row_cost_power (xs : List (ℕ×ℕ)) (pr : ∀ z∈xs,z.1.Prime) :
    2^rowCost xs ≤ (factorProduct xs)^256 := by
  induction xs with
  | nil => decide
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    have ppos := (pr (p,e) (by simp)).pos
    have sub := ih (fun z hz => pr z (by simp [hz]))
    have pow : 2^(bitCost p*e)≤(p^e)^256 := calc
      _ = (2^bitCost p)^e := pow_mul 2 _ _
      _ ≤ (p^256)^e := Nat.pow_le_pow_left (cost_power p ppos) e
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm e 256]
    change 2^(bitCost p*e+rowCost xs) ≤ (factorProduct xs*p^e)^256
    rw [pow_add,mul_pow,mul_comm ((factorProduct xs)^256)]
    exact Nat.mul_le_mul pow sub

def row_gain_power (xs : List (ℕ×ℕ)) :
    squareCount (xs.map Prod.snd)^256 ≤ 2^rowGain xs := by
  induction xs with
  | nil => decide
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    change ((2*e+1)*squareCount (xs.map Prod.snd))^256 ≤ 2^(gainTotal e+rowGain xs)
    rw [mul_pow,pow_add]
    exact Nat.mul_le_mul (gain_power e) ih

def row_dual (W : ℕ) (maxW : W≤2404) (xs : List (ℕ×ℕ)) (pr : ∀ z∈xs,z.1.Prime) :
    W*rowGain xs ≤ 406*rowCost xs + tally (xs.map Prod.fst) (fun p => surcharge W (bitCost p)) := by
  induction xs with
  | nil => simp [rowGain,rowCost,tally]
  | cons z xs ih =>
    obtain ⟨p,e⟩ := z
    have base := (pr (p,e) (by simp)).two_le
    have extra := (weighted_gain W (bitCost p) e).trans
      (Nat.add_le_add_left (extra_bound W _ maxW (min_cost p base) e) _)
    have sub := ih (fun z hz => pr z (by simp [hz]))
    change W*(gainTotal e+rowGain xs) ≤ 406*(bitCost p*e+rowCost xs)+
      (surcharge W (bitCost p)+tally (xs.map Prod.fst) (fun p => surcharge W (bitCost p)))
    nlinarith only [extra,sub]

def primeBank := (List.range 1024).filter primeTrial

def trial_of_prime (p : ℕ) (prime : p.Prime) : primeTrial p=true := by
  simp only [primeTrial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨prime.two_le,?_⟩
  intro a ha
  have high := List.mem_range.mp ha
  by_cases small : a<2
  · exact Or.inl small
  · exact Or.inr (fun eq => (Nat.prime_def_le_sqrt.mp prime).2 a (by omega) (by omega) (Nat.dvd_of_mod_eq_zero eq))

def primeWeights : List ℕ := [256, 405, 594, 718, 885, 947, 1046, 1087, 1158, 1243, 1268, 1333, 1371, 1389, 1421, 1466, 1505, 1518, 1552, 1574, 1584, 1613, 1632, 1657, 1689, 1704, 1711, 1725, 1732, 1745, 1789, 1800, 1817, 1822, 1848, 1853, 1867, 1881, 1890, 1903, 1915, 1919, 1939, 1943, 1951, 1954, 1976, 1997, 2003, 2006, 2013, 2022, 2025, 2040, 2049, 2057, 2066, 2069, 2077, 2082, 2085, 2097, 2115, 2119, 2122, 2126, 2142, 2149, 2160, 2162, 2166, 2172, 2181, 2187, 2192, 2196, 2202, 2210, 2213, 2221, 2229, 2231, 2240, 2242, 2247, 2250, 2255, 2262, 2265, 2266, 2270, 2279, 2285, 2288, 2294, 2297, 2301, 2310, 2311, 2324, 2328, 2335, 2339, 2342, 2344, 2348, 2354, 2358, 2361, 2363, 2366, 2370, 2372, 2374, 2381, 2386, 2388, 2390, 2393, 2397, 2398, 2404, 2407, 2410, 2414, 2420, 2424, 2429, 2433, 2436, 2439, 2441, 2445, 2448, 2450, 2454, 2456, 2462, 2467, 2472, 2473, 2478, 2479, 2481, 2481, 2486, 2492, 2494, 2495, 2496, 2502, 2504, 2505, 2506, 2515, 2516, 2520, 2524, 2527, 2528, 2531, 2533, 2538, 2540, 2542, 2544, 2547, 2550, 2554, 2556, 2558, 2558]

private def weights_table : primeBank.map bitCost=primeWeights := by decide +kernel

def totalFees (W : ℕ) := tally primeWeights (surcharge W)

def fees_bound (W : ℕ) (maxW : W≤2404) (ps : List ℕ) (nd : ps.Nodup) (prime : ∀ p∈ps,p.Prime) :
    tally ps (fun p => surcharge W (bitCost p)) ≤ totalFees W := by
  let f := fun p => surcharge W (bitCost p)
  let s := ps.toFinset
  have limited : s.sum f = (s.filter (·<1024)).sum f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split
    · rfl
    · exact zero_surcharge _ _ (maxW.trans ((show 2404≤2560 by decide).trans (large_cost p (by omega))))
  have incl : s.filter (·<1024) ⊆ primeBank.toFinset := by
    intro p h
    obtain ⟨inside,small⟩ := Finset.mem_filter.mp h
    have mem : p∈ps := List.mem_toFinset.mp inside
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr small,trial_of_prime p (prime p mem)⟩)
  have bankNd : primeBank.Nodup := (@List.nodup_range 1024).filter _
  calc
    tally ps (fun p => surcharge W (bitCost p)) = s.sum f := (List.sum_toFinset f nd).symm
    _ = _ := limited
    _ ≤ primeBank.toFinset.sum f := Finset.sum_le_sum_of_subset incl
    _ = totalFees W := by
      rw [List.sum_toFinset _ bankNd,totalFees,tally,←weights_table,List.map_map]
      rfl

def knapsack_cap (k b W G cap : ℕ) (hk : 0<k) (upper : k≤2^b) (wpos : 0<W) (maxW : W≤2404)
    (fees : 406*(256*b)+totalFees W ≤ W*G) (size : 2^G ≤ cap^256) : squareCount (profile k)≤cap := by
  let xs:=naturalRows k
  have prime (z) (hz : z∈xs) := (natural_primes hz).1
  have primes (p) (h : p∈xs.map Prod.fst) : p.Prime := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact prime z hz
  have c := row_cost_power xs prime
  rw [natural_product k hk.ne'] at c
  have top := c.trans (Nat.pow_le_pow_left upper 256)
  rw [←pow_mul,Nat.mul_comm b 256] at top
  have cost := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp top
  have dual := row_dual W maxW xs prime
  have g := (dual.trans ((Nat.add_le_add (Nat.mul_le_mul_left 406 cost) (fees_bound W maxW _ (natural_nodup k) primes)).trans fees))
  have small : rowGain xs≤G := Nat.le_of_mul_le_mul_left g wpos
  have pow := (row_gain_power xs).trans ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small).trans size)
  change squareCount ((xs.map Prod.snd).insertionSort (·≥·))≤cap
  rw [count_perm (List.perm_insertionSort (·≥·) (xs.map Prod.snd))]
  exact (Nat.pow_le_pow_iff_left (by decide : 256≠0)).mp pow

end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

private def profile_positive (k e : ℕ) (h : e∈profile k) : 0<e := by
  have mem := (List.perm_insertionSort (·≥·) ((naturalRows k).map Prod.snd)).mem_iff.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  exact (natural_primes hz).2

def middle_leaf {lo b level W G : ℕ} (positive : 0<lo) (wpos : 0<W) (maxW : W≤2404)
    (fee : 406*(256*b)+totalFees W≤W*G) (power : 2^G≤(6*(2*level-1))^256)
    (threshold : 677587275+1≤2*level) :
    Covered (fun k a => S2 (k*k) ≤ a*k) lo (2^b) (.constant level) := by
  intro k lower upper
  change S2 (k*k) ≤ level*k
  have kp := positive.trans_le lower
  obtain thin | cut := uniform6 (profile k) List.sortedGE_insertionSort (profile_positive k)
  · have orig := DivBank.square_upper k kp
    rw [count_profile k kp] at orig
    have bound := Nat.mul_le_mul_left k (show squareCount (profile k)+1≤2*level by omega)
    nlinarith only [orig,bound]
  · have tau := knapsack_cap k b W G (6*(2*level-1)) kp upper.le wpos maxW fee power
    have orig := cut_upper 6 k kp cut
    have bound := Nat.mul_le_mul_left k (show 6+squareCount (profile k)≤12*level by omega)
    nlinarith only [orig,bound]

end DivisorCertificate
end

section
namespace DivisorCertificate
private def inputsGridMiddle : Array WindowInput := #[⟨28,0x112248,96,176,8286⟩,
⟨28,0x112248,96,176,8286⟩,
⟨29,0x112248,96,183,8611⟩,
⟨29,0x112248,96,183,8611⟩,
⟨29,0x112248,96,183,8611⟩,
⟨29,0x112248,96,183,8611⟩,
⟨29,0x112248,256,183,22964⟩,
⟨30,0x112248,96,190,8938⟩,
⟨30,0x112248,96,190,8938⟩,
⟨31,0x112248,96,197,9274⟩,
⟨31,0x1112248,96,201,9470⟩,
⟨31,0x1112248,96,201,9470⟩,
⟨32,0x1112248,96,208,9808⟩,
⟨32,0x1112248,96,208,9808⟩,
⟨33,0x1112248,96,215,10148⟩,
⟨34,0x1112248,96,222,10490⟩,
⟨34,0x1112258,96,224,10566⟩,
⟨35,0x1112258,96,231,10913⟩,
⟨36,0x1112258,96,238,11260⟩,
⟨36,0x1112358,32,241,3790⟩,
⟨37,0x1112358,32,248,3907⟩,
⟨37,0x11112359,32,253,3991⟩,
⟨38,0x11112359,32,260,4108⟩,
⟨39,0x11112359,32,268,4227⟩,
⟨40,0x11112359,32,275,4346⟩,
⟨41,0x11112359,32,283,4465⟩,
⟨42,0x11112359,32,290,4585⟩,
⟨44,0x11112359,32,306,4828⟩,
⟨45,0x11112359,32,313,4950⟩,
⟨47,0x11112359,32,329,5196⟩,
⟨48,0x111112359,32,341,5393⟩,
⟨50,0x111112359,32,357,5644⟩,
⟨52,0x111112359,32,372,5896⟩,
⟨54,0x111112359,32,388,6150⟩,
⟨57,0x11111235a,32,413,6552⟩,
⟨59,0x11111236a,32,431,6836⟩,
⟨62,0x11111236a,32,456,7228⟩,
⟨65,0x11112236a,32,484,7681⟩,
⟨68,0x111112236a,32,514,8159⟩,
⟨72,0x1111112236a,32,553,8780⟩,
⟨76,0x1111112236b,32,588,9343⟩,
⟨81,0x1111112236b,32,631,10036⟩,
⟨86,0x1111112336b,32,678,10781⟩,
⟨92,0x1111122346b,32,737,11728⟩,
⟨98,0x11111122346b,32,796,12672⟩,
⟨106,0x11111122346b,32,869,13839⟩,
⟨113,0x111111122346b,32,939,14959⟩,
⟨122,0x1111111122346b,32,1029,16391⟩,
⟨132,0x11111111122347c,32,1131,18037⟩,
⟨144,0x11111111122347c,32,1247,19885⟩,
⟨157,0x111111111222347c,32,1384,22075⟩,
⟨172,0x111111111222347d,32,1534,24474⟩,
⟨189,0x1111111111222347d,32,1711,27309⟩,
⟨200,0x11111111111111111122233458e,32,1910,30500⟩]
private def gridGridMiddle000 : Levels := (.branch 618970019642690137449562112 (.constant 929559178) (.branch 1237940039285380274899124224 (.constant 1062353347) (.constant 1210854876)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle000 : Covered scaledBound 309485009821345068724781056 2475880078570760549798248448 gridGridMiddle000 :=
  checked_window true inputsGridMiddle _ _ 0 gridGridMiddle000 (by decide +kernel)
private def gridGridMiddle003 : Levels := (.branch 4951760157141521099596496896 (.constant 1614473168) (.branch 9903520314283042199192993792 (.constant 1937367801) (.constant 2179538777)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle003 : Covered scaledBound 2475880078570760549798248448 19807040628566084398385987584 gridGridMiddle003 :=
  checked_window true inputsGridMiddle _ _ 3 gridGridMiddle003 (by decide +kernel)
private def gridGridMiddle006 : Levels := (.branch 39614081257132168796771975168 (.constant 2438275409) (.branch 158456325028528675187087900672 (.constant 3538528030) (.constant 4403501549)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle006 : Covered scaledBound 19807040628566084398385987584 316912650057057350374175801344 gridGridMiddle006 :=
  checked_window true inputsGridMiddle _ _ 6 gridGridMiddle006 (by decide +kernel)
private def gridGridMiddle009 : Levels := (.branch 5070602400912917605986812821504 (.branch 1267650600228229401496703205376 (.constant 6171969366) (.constant 9110261727)) (.branch 20282409603651670423947251286016 (.constant 12423084174) (.constant 20063464700)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle009 : Covered scaledBound 316912650057057350374175801344 81129638414606681695789005144064 gridGridMiddle009 :=
  checked_window true inputsGridMiddle _ _ 9 gridGridMiddle009 (by decide +kernel)
private def gridGridMiddle013 : Levels := (.branch 324518553658426726783156020576256 (.constant 24967867182) (.branch 2596148429267413814265248164610048 (.constant 41612489857) (.constant 76464279591)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle013 : Covered scaledBound 81129638414606681695789005144064 20769187434139310514121985316880384 gridGridMiddle013 :=
  checked_window true inputsGridMiddle _ _ 13 gridGridMiddle013 (by decide +kernel)
private def gridGridMiddle016 : Levels := (.branch 664613997892457936451903530140172288 (.branch 83076749736557242056487941267521536 (.constant 110640611508) (.constant 185128967687)) (.branch 10633823966279326983230456482242756608 (.constant 339310357180) (.constant 462952638818)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle016 : Covered scaledBound 20769187434139310514121985316880384 42535295865117307932921825928971026432 gridGridMiddle016 :=
  checked_window true inputsGridMiddle _ _ 16 gridGridMiddle016 (by decide +kernel)
private def gridGridMiddle020 : Levels := (.branch 340282366920938463463374607431768211456 (.constant 829938711712) (.branch 2722258935367507707706996859454145691648 (.constant 1391127831263) (.constant 2547547538563)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle020 : Covered scaledBound 42535295865117307932921825928971026432 43556142965880123323311949751266331066368 gridGridMiddle020 :=
  checked_window true inputsGridMiddle _ _ 20 gridGridMiddle020 (by decide +kernel)
private def gridGridMiddle023 : Levels := (.branch 11150372599265311570767859136324180752990208 (.branch 696898287454081973172991196020261297061888 (.constant 5168630612344) (.constant 10455287221739)) (.branch 178405961588244985132285746181186892047843328 (.constant 20329832602615) (.constant 40629349688404)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle023 : Covered scaledBound 43556142965880123323311949751266331066368 5708990770823839524233143877797980545530986496 gridGridMiddle023 :=
  checked_window true inputsGridMiddle _ _ 23 gridGridMiddle023 (by decide +kernel)
private def gridGridMiddle027 : Levels := (.branch 365375409332725729550921208179070754913983135744 (.constant 113762974119758) (.branch 23384026197294446691258957323460528314494920687616 (.constant 302568772145129) (.constant 968939790111924)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle027 : Covered scaledBound 5708990770823839524233143877797980545530986496 2993155353253689176481146537402947624255349848014848 gridGridMiddle027 :=
  checked_window true inputsGridMiddle _ _ 27 gridGridMiddle027 (by decide +kernel)
private def gridGridMiddle030 : Levels := (.branch 766247770432944429179173513575154591809369561091801088 (.constant 3124311072827420) (.branch 392318858461667547739736838950479151006397215279002157056 (.constant 12505876277079914) (.constant 52212138371488282)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle030 : Covered scaledBound 2993155353253689176481146537402947624255349848014848 200867255532373784442745261542645325315275374222849104412672 gridGridMiddle030 :=
  checked_window true inputsGridMiddle _ _ 30 gridGridMiddle030 (by decide +kernel)
private def gridGridMiddle033 : Levels := (.branch 102844034832575377634685573909834406561420991602098741459288064 (.constant 206906209602024053) (.branch 421249166674228746791672110734681729275580381602196445017243910144 (.constant 1176001828799392429) (.constant 7326257794903626483)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle033 : Covered scaledBound 200867255532373784442745261542645325315275374222849104412672 1725436586697640946858688965569256363112777243042596638790631055949824 gridGridMiddle033 :=
  checked_window true inputsGridMiddle _ _ 33 gridGridMiddle033 (by decide +kernel)
private def gridGridMiddle036 : Levels := (.constant 55609097320243321347)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle036 : Covered scaledBound 1725436586697640946858688965569256363112777243042596638790631055949824 14134776518227074636666380005943348126619871175004951664972849610340958208 gridGridMiddle036 :=
  checked_window true inputsGridMiddle _ _ 36 gridGridMiddle036 (by decide +kernel)
private def gridGridMiddle037 : Levels := (.constant 524214450875424208322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle037 : Covered scaledBound 14134776518227074636666380005943348126619871175004951664972849610340958208 926336713898529563388567880069503262826159877325124512315660672063305037119488 gridGridMiddle037 :=
  checked_window true inputsGridMiddle _ _ 37 gridGridMiddle037 (by decide +kernel)
private def gridGridMiddle038 : Levels := (.constant 6317922153459056567718)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle038 : Covered scaledBound 926336713898529563388567880069503262826159877325124512315660672063305037119488 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 gridGridMiddle038 :=
  checked_window true inputsGridMiddle _ _ 38 gridGridMiddle038 (by decide +kernel)
private def gridGridMiddle039 : Levels := (.constant 113182539399831120328327)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle039 : Covered scaledBound 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 gridGridMiddle039 :=
  checked_window true inputsGridMiddle _ _ 39 gridGridMiddle039 (by decide +kernel)
private def gridGridMiddle040 : Levels := (.constant 2296385841022500774353617)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle040 : Covered scaledBound 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 gridGridMiddle040 :=
  checked_window true inputsGridMiddle _ _ 40 gridGridMiddle040 (by decide +kernel)
private def gridGridMiddle041 : Levels := (.constant 67285133519573136175508361)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle041 : Covered scaledBound 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552 gridGridMiddle041 :=
  checked_window true inputsGridMiddle _ _ 41 gridGridMiddle041 (by decide +kernel)
private def gridGridMiddle042 : Levels := (.constant 2557151167068335200602813078)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle042 : Covered scaledBound 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353856 gridGridMiddle042 :=
  checked_window true inputsGridMiddle _ _ 42 gridGridMiddle042 (by decide +kernel)
private def gridGridMiddle043 : Levels := (.constant 172722336385748870893434397728)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle043 : Covered scaledBound 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353856 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688 gridGridMiddle043 :=
  checked_window true inputsGridMiddle _ _ 43 gridGridMiddle043 (by decide +kernel)
private def gridGridMiddle044 : Levels := (.constant 19909767167249737492131274803946)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle044 : Covered scaledBound 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688 44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184 gridGridMiddle044 :=
  checked_window true inputsGridMiddle _ _ 44 gridGridMiddle044 (by decide +kernel)
private def gridGridMiddle045 : Levels := (.constant 3529789249336134940184149706366113)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle045 : Covered scaledBound 44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184 24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 gridGridMiddle045 :=
  checked_window true inputsGridMiddle _ _ 45 gridGridMiddle045 (by decide +kernel)
private def gridGridMiddle046 : Levels := (.constant 909667136235290410465815390792707473)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle046 : Covered scaledBound 24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 214524926879081553593184399971293538039669853129478294043576983099548224481176751628829988770670454843040509730983776813660062124991145119142938384097345536 gridGridMiddle046 :=
  checked_window true inputsGridMiddle _ _ 46 gridGridMiddle046 (by decide +kernel)
private def gridGridMiddle047 : Levels := (.constant 608405307486356333737765787499920163257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle047 : Covered scaledBound 214524926879081553593184399971293538039669853129478294043576983099548224481176751628829988770670454843040509730983776813660062124991145119142938384097345536 483067190377157293086918986366498418037365916213304374832154406431439892786195053067024220822740322245307952003937772147170634832630373456967863584183385093587122601852928 gridGridMiddle047 :=
  checked_window true inputsGridMiddle _ _ 47 gridGridMiddle047 (by decide +kernel)
private def gridGridMiddle048 : Levels := (.constant 972334111974365319845599566563183425327124)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle048 : Covered scaledBound 483067190377157293086918986366498418037365916213304374832154406431439892786195053067024220822740322245307952003937772147170634832630373456967863584183385093587122601852928 139234637988958594318883410818490335842688858253435056475195084164406590796163250320615014993816265862385324388842602762167013693889631286567769205313788274787963704661873320009853338386432 gridGridMiddle048 :=
  checked_window true inputsGridMiddle _ _ 48 gridGridMiddle048 (by decide +kernel)
private def gridGridMiddle049 : Levels := (.constant 3551543668414425502179483216145846037223817832)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle049 : Covered scaledBound 139234637988958594318883410818490335842688858253435056475195084164406590796163250320615014993816265862385324388842602762167013693889631286567769205313788274787963704661873320009853338386432 10273702932711667006330058365000251299903007427389011444332579888806117488861485980690754953667164943802701111047223081470741078613640241920171513223929454785068796232672743355843093277117817807170494632296448 gridGridMiddle049 :=
  checked_window true inputsGridMiddle _ _ 49 gridGridMiddle049 (by decide +kernel)
private def gridGridMiddle050 : Levels := (.constant 36912279569908447362643389524437373359832142045592)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle050 : Covered scaledBound 10273702932711667006330058365000251299903007427389011444332579888806117488861485980690754953667164943802701111047223081470741078613640241920171513223929454785068796232672743355843093277117817807170494632296448 776259046150354467574489744231251277628443008558348305569526019013025476343188443165439204414323238975243865348565536603085790022057407195722143637520590569602227488010424952775132642815799222412631499596858234375446423426908028928 gridGridMiddle050 :=
  checked_window true inputsGridMiddle _ _ 50 gridGridMiddle050 (by decide +kernel)
private def gridGridMiddle051 : Levels := (.constant 1342754919887540869478935927428933858580303713218369904)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle051 : Covered scaledBound 776259046150354467574489744231251277628443008558348305569526019013025476343188443165439204414323238975243865348565536603085790022057407195722143637520590569602227488010424952775132642815799222412631499596858234375446423426908028928 240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012476965121271261522908882474772107196452653194239352573372884036938570849429907747816467644391667125314387968 gridGridMiddle051 :=
  checked_window true inputsGridMiddle _ _ 51 gridGridMiddle051 (by decide +kernel)
private def gridGridMiddle052 : Levels := (.constant 187274975899605851362936620547069170093325209790401169624339)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle052 : Covered scaledBound 240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012476965121271261522908882474772107196452653194239352573372884036938570849429907747816467644391667125314387968 304541062856249971261043199621099634714882089299843985214622076787904646586450815702050470808812820600790778632231520880733099058287596688955562103009770419360352428123639782183462176734064176511024987296225574339802674935168589842054573862983405175400866837597008673346307143437247315968 gridGridMiddle052 :=
  checked_window true inputsGridMiddle _ _ 52 gridGridMiddle052 (by decide +kernel)
private def gridGridMiddle053 : Levels := (.constant 93412906624997925926348881158309625437499426542702886215545369971)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 25000000 in
private def wGridMiddle053 : Covered scaledBound 304541062856249971261043199621099634714882089299843985214622076787904646586450815702050470808812820600790778632231520880733099058287596688955562103009770419360352428123639782183462176734064176511024987296225574339802674935168589842054573862983405175400866837597008673346307143437247315968 39916806190694396233127454260736771321349025208709150830050944848744237837379281315699159309852714021786848936883849904879448759767871873214783435965696628406400113459021713530350754428887259743653067134890878479866616209102417407777777105368960883150142418137515120832847169904606880198557696 gridGridMiddle053 :=
  checked_window true inputsGridMiddle _ _ 53 gridGridMiddle053 (by decide +kernel)
def middleLevels : Levels := (.branch 5708990770823839524233143877797980545530986496 (.branch 81129638414606681695789005144064 (.branch 19807040628566084398385987584 (.branch 2475880078570760549798248448 gridGridMiddle000 gridGridMiddle003) (.branch 316912650057057350374175801344 gridGridMiddle006 gridGridMiddle009)) (.branch 42535295865117307932921825928971026432 (.branch 20769187434139310514121985316880384 gridGridMiddle013 gridGridMiddle016) (.branch 43556142965880123323311949751266331066368 gridGridMiddle020 gridGridMiddle023))) (.branch 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336 (.branch 200867255532373784442745261542645325315275374222849104412672 (.branch 2993155353253689176481146537402947624255349848014848 gridGridMiddle027 gridGridMiddle030) (.branch 1725436586697640946858688965569256363112777243042596638790631055949824 gridGridMiddle033 (.branch 926336713898529563388567880069503262826159877325124512315660672063305037119488 (.branch 14134776518227074636666380005943348126619871175004951664972849610340958208 gridGridMiddle036 gridGridMiddle037) (.branch 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 gridGridMiddle038 gridGridMiddle039)))) (.branch 214524926879081553593184399971293538039669853129478294043576983099548224481176751628829988770670454843040509730983776813660062124991145119142938384097345536 (.branch 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353856 (.branch 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 gridGridMiddle040 (.branch 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552 gridGridMiddle041 gridGridMiddle042)) (.branch 44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184 (.branch 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688 gridGridMiddle043 gridGridMiddle044) (.branch 24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 gridGridMiddle045 gridGridMiddle046))) (.branch 10273702932711667006330058365000251299903007427389011444332579888806117488861485980690754953667164943802701111047223081470741078613640241920171513223929454785068796232672743355843093277117817807170494632296448 (.branch 483067190377157293086918986366498418037365916213304374832154406431439892786195053067024220822740322245307952003937772147170634832630373456967863584183385093587122601852928 gridGridMiddle047 (.branch 139234637988958594318883410818490335842688858253435056475195084164406590796163250320615014993816265862385324388842602762167013693889631286567769205313788274787963704661873320009853338386432 gridGridMiddle048 gridGridMiddle049)) (.branch 240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012476965121271261522908882474772107196452653194239352573372884036938570849429907747816467644391667125314387968 (.branch 776259046150354467574489744231251277628443008558348305569526019013025476343188443165439204414323238975243865348565536603085790022057407195722143637520590569602227488010424952775132642815799222412631499596858234375446423426908028928 gridGridMiddle050 gridGridMiddle051) (.branch 304541062856249971261043199621099634714882089299843985214622076787904646586450815702050470808812820600790778632231520880733099058287596688955562103009770419360352428123639782183462176734064176511024987296225574339802674935168589842054573862983405175400866837597008673346307143437247315968 gridGridMiddle052 gridGridMiddle053))))))
set_option maxRecDepth 50000 in
def middleLevels_witness : Covered scaledBound 309485009821345068724781056 39916806190694396233127454260736771321349025208709150830050944848744237837379281315699159309852714021786848936883849904879448759767871873214783435965696628406400113459021713530350754428887259743653067134890878479866616209102417407777777105368960883150142418137515120832847169904606880198557696 middleLevels := (join_covered (join_covered (join_covered (join_covered wGridMiddle000 wGridMiddle003) (join_covered wGridMiddle006 wGridMiddle009)) (join_covered (join_covered wGridMiddle013 wGridMiddle016) (join_covered wGridMiddle020 wGridMiddle023))) (join_covered (join_covered (join_covered wGridMiddle027 wGridMiddle030) (join_covered wGridMiddle033 (join_covered (join_covered wGridMiddle036 wGridMiddle037) (join_covered wGridMiddle038 wGridMiddle039)))) (join_covered (join_covered (join_covered wGridMiddle040 (join_covered wGridMiddle041 wGridMiddle042)) (join_covered (join_covered wGridMiddle043 wGridMiddle044) (join_covered wGridMiddle045 wGridMiddle046))) (join_covered (join_covered wGridMiddle047 (join_covered wGridMiddle048 wGridMiddle049)) (join_covered (join_covered wGridMiddle050 wGridMiddle051) (join_covered wGridMiddle052 wGridMiddle053))))))
end DivisorCertificate
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def middle_square_upper : Covered (fun k a => S2 (k*k)≤a*k) (2^88) (2^972) middleLevels := by
  have mid000 := middle_leaf (lo:=309485009821345068724781056) (b:=89) (level:=929559178) (W:=1552) (G:=8490) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid001 := middle_leaf (lo:=618970019642690137449562112) (b:=90) (level:=1062353347) (W:=1552) (G:=8557) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid002 := middle_leaf (lo:=1237940039285380274899124224) (b:=91) (level:=1210854876) (W:=1552) (G:=8624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid003 := middle_leaf (lo:=2475880078570760549798248448) (b:=92) (level:=1614473168) (W:=1552) (G:=8691) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid004 := middle_leaf (lo:=4951760157141521099596496896) (b:=93) (level:=1937367801) (W:=1552) (G:=8758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid005 := middle_leaf (lo:=9903520314283042199192993792) (b:=94) (level:=2179538777) (W:=1552) (G:=8825) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid006 := middle_leaf (lo:=19807040628566084398385987584) (b:=95) (level:=2438275409) (W:=1552) (G:=8892) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid007 := middle_leaf (lo:=39614081257132168796771975168) (b:=97) (level:=3538528030) (W:=1574) (G:=9024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid008 := middle_leaf (lo:=158456325028528675187087900672) (b:=98) (level:=4403501549) (W:=1574) (G:=9090) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid009 := middle_leaf (lo:=316912650057057350374175801344) (b:=100) (level:=6171969366) (W:=1574) (G:=9222) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid010 := middle_leaf (lo:=1267650600228229401496703205376) (b:=102) (level:=9110261727) (W:=1584) (G:=9353) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid011 := middle_leaf (lo:=5070602400912917605986812821504) (b:=104) (level:=12423084174) (W:=1584) (G:=9485) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid012 := middle_leaf (lo:=20282409603651670423947251286016) (b:=106) (level:=20063464700) (W:=1584) (G:=9616) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid013 := middle_leaf (lo:=81129638414606681695789005144064) (b:=108) (level:=24967867182) (W:=1613) (G:=9746) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid014 := middle_leaf (lo:=324518553658426726783156020576256) (b:=111) (level:=41612489857) (W:=1613) (G:=9940) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid015 := middle_leaf (lo:=2596148429267413814265248164610048) (b:=114) (level:=76464279591) (W:=1613) (G:=10133) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid016 := middle_leaf (lo:=20769187434139310514121985316880384) (b:=116) (level:=110640611508) (W:=1632) (G:=10260) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid017 := middle_leaf (lo:=83076749736557242056487941267521536) (b:=119) (level:=185128967687) (W:=1632) (G:=10451) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid018 := middle_leaf (lo:=664613997892457936451903530140172288) (b:=123) (level:=339310357180) (W:=1657) (G:=10703) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid019 := middle_leaf (lo:=10633823966279326983230456482242756608) (b:=125) (level:=462952638818) (W:=1657) (G:=10828) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid020 := middle_leaf (lo:=42535295865117307932921825928971026432) (b:=128) (level:=829938711712) (W:=1689) (G:=11015) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid021 := middle_leaf (lo:=340282366920938463463374607431768211456) (b:=131) (level:=1391127831263) (W:=1689) (G:=11200) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid022 := middle_leaf (lo:=2722258935367507707706996859454145691648) (b:=135) (level:=2547547538563) (W:=1704) (G:=11445) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid023 := middle_leaf (lo:=43556142965880123323311949751266331066368) (b:=139) (level:=5168630612344) (W:=1704) (G:=11689) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid024 := middle_leaf (lo:=696898287454081973172991196020261297061888) (b:=143) (level:=10455287221739) (W:=1704) (G:=11933) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid025 := middle_leaf (lo:=11150372599265311570767859136324180752990208) (b:=147) (level:=20329832602615) (W:=1711) (G:=12176) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid026 := middle_leaf (lo:=178405961588244985132285746181186892047843328) (b:=152) (level:=40629349688404) (W:=1725) (G:=12477) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid027 := middle_leaf (lo:=5708990770823839524233143877797980545530986496) (b:=158) (level:=113762974119758) (W:=1732) (G:=12838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid028 := middle_leaf (lo:=365375409332725729550921208179070754913983135744) (b:=164) (level:=302568772145129) (W:=1745) (G:=13196) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid029 := middle_leaf (lo:=23384026197294446691258957323460528314494920687616) (b:=171) (level:=968939790111924) (W:=1789) (G:=13610) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid030 := middle_leaf (lo:=2993155353253689176481146537402947624255349848014848) (b:=179) (level:=3124311072827420) (W:=1800) (G:=14073) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid031 := middle_leaf (lo:=766247770432944429179173513575154591809369561091801088) (b:=188) (level:=12505876277079914) (W:=1817) (G:=14591) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid032 := middle_leaf (lo:=392318858461667547739736838950479151006397215279002157056) (b:=197) (level:=52212138371488282) (W:=1822) (G:=15104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid033 := middle_leaf (lo:=200867255532373784442745261542645325315275374222849104412672) (b:=206) (level:=206906209602024053) (W:=1848) (G:=15611) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid034 := middle_leaf (lo:=102844034832575377634685573909834406561420991602098741459288064) (b:=218) (level:=1176001828799392429) (W:=1867) (G:=16281) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid035 := middle_leaf (lo:=421249166674228746791672110734681729275580381602196445017243910144) (b:=230) (level:=7326257794903626483) (W:=1890) (G:=16944) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid036 := middle_leaf (lo:=1725436586697640946858688965569256363112777243042596638790631055949824) (b:=243) (level:=55609097320243321347) (W:=1903) (G:=17656) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid037 := middle_leaf (lo:=14134776518227074636666380005943348126619871175004951664972849610340958208) (b:=259) (level:=524214450875424208322) (W:=1919) (G:=18524) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid038 := middle_leaf (lo:=926336713898529563388567880069503262826159877325124512315660672063305037119488) (b:=276) (level:=6317922153459056567718) (W:=1939) (G:=19436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid039 := middle_leaf (lo:=121416805764108066932466369176469931665150427440758720078238275608681517825325531136) (b:=296) (level:=113182539399831120328327) (W:=1976) (G:=20499) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid040 := middle_leaf (lo:=127314748520905380391777855525586135065716774604121015664758778084648831235208544136462336) (b:=317) (level:=2296385841022500774353617) (W:=2003) (G:=21594) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid041 := middle_leaf (lo:=266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072) (b:=341) (level:=67285133519573136175508361) (W:=2022) (G:=22832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid042 := middle_leaf (lo:=4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231552) (b:=368) (level:=2557151167068335200602813078) (W:=2049) (G:=24209) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid043 := middle_leaf (lo:=601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353856) (b:=399) (level:=172722336385748870893434397728) (W:=2077) (G:=25768) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid044 := middle_leaf (lo:=1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746688) (b:=434) (level:=19909767167249737492131274803946) (W:=2115) (G:=27505) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid045 := middle_leaf (lo:=44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184) (b:=473) (level:=3529789249336134940184149706366113) (W:=2149) (G:=29407) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid046 := middle_leaf (lo:=24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392) (b:=516) (level:=909667136235290410465815390792707473) (W:=2181) (G:=31470) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid047 := middle_leaf (lo:=214524926879081553593184399971293538039669853129478294043576983099548224481176751628829988770670454843040509730983776813660062124991145119142938384097345536) (b:=567) (level:=608405307486356333737765787499920163257) (W:=2210) (G:=33881) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid048 := middle_leaf (lo:=483067190377157293086918986366498418037365916213304374832154406431439892786195053067024220822740322245307952003937772147170634832630373456967863584183385093587122601852928) (b:=625) (level:=972334111974365319845599566563183425327124) (W:=2247) (G:=36579) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid049 := middle_leaf (lo:=139234637988958594318883410818490335842688858253435056475195084164406590796163250320615014993816265862385324388842602762167013693889631286567769205313788274787963704661873320009853338386432) (b:=691) (level:=3551543668414425502179483216145846037223817832) (W:=2279) (G:=39610) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid050 := middle_leaf (lo:=10273702932711667006330058365000251299903007427389011444332579888806117488861485980690754953667164943802701111047223081470741078613640241920171513223929454785068796232672743355843093277117817807170494632296448) (b:=767) (level:=36912279569908447362643389524437373359832142045592) (W:=2328) (G:=43039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid051 := middle_leaf (lo:=776259046150354467574489744231251277628443008558348305569526019013025476343188443165439204414323238975243865348565536603085790022057407195722143637520590569602227488010424952775132642815799222412631499596858234375446423426908028928) (b:=855) (level:=1342754919887540869478935927428933858580303713218369904) (W:=2361) (G:=46937) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid052 := middle_leaf (lo:=240240538521750407359077046256296219561976306993584113173692780504404210003815414654317126354570604187153728613910574803813846101321671784376366749012476965121271261522908882474772107196452653194239352573372884036938570849429907747816467644391667125314387968) (b:=955) (level:=187274975899605851362936620547069170093325209790401169624339) (W:=2393) (G:=51303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid053 := middle_leaf (lo:=304541062856249971261043199621099634714882089299843985214622076787904646586450815702050470808812820600790778632231520880733099058287596688955562103009770419360352428123639782183462176734064176511024987296225574339802674935168589842054573862983405175400866837597008673346307143437247315968) (b:=972) (level:=93412906624997925926348881158309625437499426542702886215545369971) (W:=2404) (G:=52038) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (join_covered (join_covered (join_covered (join_covered (join_covered mid000 (join_covered mid001 mid002)) (join_covered mid003 (join_covered mid004 mid005))) (join_covered (join_covered mid006 (join_covered mid007 mid008)) (join_covered (join_covered mid009 mid010) (join_covered mid011 mid012)))) (join_covered (join_covered (join_covered mid013 (join_covered mid014 mid015)) (join_covered (join_covered mid016 mid017) (join_covered mid018 mid019))) (join_covered (join_covered mid020 (join_covered mid021 mid022)) (join_covered (join_covered mid023 mid024) (join_covered mid025 mid026))))) (join_covered (join_covered (join_covered (join_covered mid027 (join_covered mid028 mid029)) (join_covered mid030 (join_covered mid031 mid032))) (join_covered (join_covered mid033 (join_covered mid034 mid035)) (join_covered (join_covered mid036 mid037) (join_covered mid038 mid039)))) (join_covered (join_covered (join_covered mid040 (join_covered mid041 mid042)) (join_covered (join_covered mid043 mid044) (join_covered mid045 mid046))) (join_covered (join_covered mid047 (join_covered mid048 mid049)) (join_covered (join_covered mid050 mid051) (join_covered mid052 mid053))))))

set_option maxRecDepth 100000 in
def middle_range_witness (k : ℕ) (lo : 2^88≤k) (hi : k<2^972) :
    ∃ B c : ℕ, 0<B ∧ B.sqrt+1≤k ∧ c*k≤(k/(B.sqrt+1))*S1 B ∧ S2 (k*k)≤c*k := by
  obtain ⟨B,pos,prior,lower⟩ := middleLevels_witness k lo hi
  exact ⟨B,_,pos,prior,lower,middle_square_upper k lo hi⟩
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice00000 : SliceEq 0 500 0 95 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice00500 : SliceEq 500 500 95 73 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice01000 : SliceEq 1000 500 168 71 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice01500 : SliceEq 1500 500 239 64 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice02000 : SliceEq 2000 500 303 64 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice02500 : SliceEq 2500 500 367 63 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice03000 : SliceEq 3000 500 430 59 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice03500 : SliceEq 3500 500 489 61 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice04000 : SliceEq 4000 500 550 60 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice04500 : SliceEq 4500 500 610 59 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice05000 : SliceEq 5000 500 669 56 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice05500 : SliceEq 5500 500 725 58 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice06000 : SliceEq 6000 500 783 59 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice06500 : SliceEq 6500 500 842 58 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice07000 : SliceEq 7000 500 900 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice07500 : SliceEq 7500 500 950 57 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice08000 : SliceEq 8000 500 1007 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice08500 : SliceEq 8500 500 1059 58 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice09000 : SliceEq 9000 500 1117 60 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice09500 : SliceEq 9500 500 1177 52 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice10000 : SliceEq 10000 500 1229 55 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice10500 : SliceEq 10500 500 1284 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice11000 : SliceEq 11000 500 1335 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice11500 : SliceEq 11500 500 1387 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice12000 : SliceEq 12000 500 1438 54 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice12500 : SliceEq 12500 500 1492 55 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice13000 : SliceEq 13000 500 1547 53 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice13500 : SliceEq 13500 500 1600 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice14000 : SliceEq 14000 500 1652 46 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice14500 : SliceEq 14500 500 1698 56 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice15000 : SliceEq 15000 500 1754 56 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice15500 : SliceEq 15500 500 1810 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice16000 : SliceEq 16000 500 1862 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice16500 : SliceEq 16500 500 1912 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice17000 : SliceEq 17000 500 1960 54 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice17500 : SliceEq 17500 500 2014 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice18000 : SliceEq 18000 500 2064 54 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice18500 : SliceEq 18500 500 2118 40 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice19000 : SliceEq 19000 500 2158 54 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice19500 : SliceEq 19500 500 2212 50 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice20000 : SliceEq 20000 500 2262 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice20500 : SliceEq 20500 500 2313 47 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice21000 : SliceEq 21000 500 2360 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice21500 : SliceEq 21500 500 2412 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice22000 : SliceEq 22000 500 2464 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice22500 : SliceEq 22500 500 2515 49 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice23000 : SliceEq 23000 500 2564 49 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice23500 : SliceEq 23500 500 2613 55 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice24000 : SliceEq 24000 500 2668 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice24500 : SliceEq 24500 500 2718 44 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice25000 : SliceEq 25000 500 2762 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice25500 : SliceEq 25500 500 2810 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice26000 : SliceEq 26000 500 2860 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice26500 : SliceEq 26500 500 2910 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice27000 : SliceEq 27000 500 2961 43 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice27500 : SliceEq 27500 500 3004 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice28000 : SliceEq 28000 500 3055 45 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice28500 : SliceEq 28500 500 3100 53 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice29000 : SliceEq 29000 500 3153 50 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice29500 : SliceEq 29500 500 3203 42 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice30000 : SliceEq 30000 500 3245 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice30500 : SliceEq 30500 500 3293 47 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice31000 : SliceEq 31000 500 3340 49 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice31500 : SliceEq 31500 500 3389 43 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice32000 : SliceEq 32000 500 3432 55 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice32500 : SliceEq 32500 500 3487 51 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice33000 : SliceEq 33000 500 3538 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice33500 : SliceEq 33500 500 3586 52 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice34000 : SliceEq 34000 500 3638 47 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice34500 : SliceEq 34500 500 3685 47 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice35000 : SliceEq 35000 500 3732 46 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice35500 : SliceEq 35500 500 3778 46 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice36000 : SliceEq 36000 500 3824 46 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice36500 : SliceEq 36500 500 3870 53 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice37000 : SliceEq 37000 500 3923 45 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice37500 : SliceEq 37500 500 3968 49 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice38000 : SliceEq 38000 500 4017 41 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice38500 : SliceEq 38500 500 4058 49 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice39000 : SliceEq 39000 500 4107 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice39500 : SliceEq 39500 500 4155 48 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice40000 : SliceEq 40000 500 4203 43 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice40500 : SliceEq 40500 500 4246 45 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice41000 : SliceEq 41000 500 4291 48 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice41500 : SliceEq 41500 500 4339 53 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice42000 : SliceEq 42000 500 4392 55 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice42500 : SliceEq 42500 500 4447 47 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice43000 : SliceEq 43000 500 4494 40 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice43500 : SliceEq 43500 500 4534 45 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice44000 : SliceEq 44000 500 4579 45 := by unfold SliceEq; decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
def slice44500 : SliceEq 44500 500 4624 51 := by unfold SliceEq; decide +kernel
end DivisorCertificate
end

section
namespace DivisorCertificate
private def all_slices : SliceEq 0 45000 0 4675 := (fuse_indices (fuse_indices (fuse_indices (fuse_indices (fuse_indices (fuse_indices slice00000 slice00500) (fuse_indices slice01000 (fuse_indices slice01500 slice02000))) (fuse_indices (fuse_indices slice02500 (fuse_indices slice03000 slice03500)) (fuse_indices slice04000 (fuse_indices slice04500 slice05000)))) (fuse_indices (fuse_indices (fuse_indices slice05500 slice06000) (fuse_indices slice06500 (fuse_indices slice07000 slice07500))) (fuse_indices (fuse_indices slice08000 (fuse_indices slice08500 slice09000)) (fuse_indices slice09500 (fuse_indices slice10000 slice10500))))) (fuse_indices (fuse_indices (fuse_indices (fuse_indices slice11000 slice11500) (fuse_indices slice12000 (fuse_indices slice12500 slice13000))) (fuse_indices (fuse_indices slice13500 (fuse_indices slice14000 slice14500)) (fuse_indices slice15000 (fuse_indices slice15500 slice16000)))) (fuse_indices (fuse_indices (fuse_indices slice16500 (fuse_indices slice17000 slice17500)) (fuse_indices slice18000 (fuse_indices slice18500 slice19000))) (fuse_indices (fuse_indices slice19500 (fuse_indices slice20000 slice20500)) (fuse_indices slice21000 (fuse_indices slice21500 slice22000)))))) (fuse_indices (fuse_indices (fuse_indices (fuse_indices (fuse_indices slice22500 slice23000) (fuse_indices slice23500 (fuse_indices slice24000 slice24500))) (fuse_indices (fuse_indices slice25000 (fuse_indices slice25500 slice26000)) (fuse_indices slice26500 (fuse_indices slice27000 slice27500)))) (fuse_indices (fuse_indices (fuse_indices slice28000 slice28500) (fuse_indices slice29000 (fuse_indices slice29500 slice30000))) (fuse_indices (fuse_indices slice30500 (fuse_indices slice31000 slice31500)) (fuse_indices slice32000 (fuse_indices slice32500 slice33000))))) (fuse_indices (fuse_indices (fuse_indices (fuse_indices slice33500 slice34000) (fuse_indices slice34500 (fuse_indices slice35000 slice35500))) (fuse_indices (fuse_indices slice36000 (fuse_indices slice36500 slice37000)) (fuse_indices slice37500 (fuse_indices slice38000 slice38500)))) (fuse_indices (fuse_indices (fuse_indices slice39000 (fuse_indices slice39500 slice40000)) (fuse_indices slice40500 (fuse_indices slice41000 slice41500))) (fuse_indices (fuse_indices slice42000 (fuse_indices slice42500 slice43000)) (fuse_indices slice43500 (fuse_indices slice44000 slice44500)))))))
private def numeric_indices : (List.range 45000).filter smallTest=(List.range 4675).map primeNum := by
  simpa only [SliceEq,←List.range_eq_range'] using all_slices
def early_index (i : ℕ) (fit : i<4675) : Nat.nth Nat.Prime i=primeNum i := by
  have eq := (filtered_indices 45000 (by decide)).symm.trans numeric_indices
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_range] at len
  rw [len] at eq
  have a : i<((List.range 4675).map (Nat.nth Nat.Prime)).length := by simpa using fit
  have b : i<((List.range 4675).map primeNum).length := by simpa using fit
  have v := congrArg (fun l : List ℕ => l.getD i 0) eq
  simpa only [List.getD_eq_getElem _ 0 a,List.getD_eq_getElem _ 0 b,List.getElem_map,List.getElem_range] using v

end DivisorCertificate
end

section
namespace DivisorPairs
open Finset

private def first_gain (q : ℝ) (hq : 3≤q) (e : ℕ) :
    2*(e:ℝ)+1≤q^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (le_of_lt (show 0<q by linarith))
    have h2 := mul_le_mul_of_nonneg_left hq (show 0≤2*(e:ℝ)+1 by positivity)
    linarith [show (0:ℝ)≤e by positivity]

private def later_gain_DivEnvelope (q : ℝ) (hq : 5≤3*q) (e : ℕ) :
    2*(e:ℝ)+3≤3*q^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (show 0≤q by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1≤q by linarith) (show 0≤2*(e:ℝ) by positivity)
    nlinarith only [h1,h2,hq]

private def local_envelope (q B : ℝ) (small middle : Prop) [Decidable small]
    [Decidable middle] (e : ℕ) (same : small → middle) (qn : 0≤q)
    (far : ¬middle → 3≤q) (near : middle → q≤3)
    (med : middle → ¬small → 5≤3*q)
    (bp : small → 1≤B) (localB : small → ∀ j : ℕ, 2*(j:ℝ)+3≤3*B*q^j) :
    (2*(e:ℝ)+1)*(if middle then q else 1) ≤
      q^e*(if middle then 3 else 1)*(if small then B else 1) := by
  by_cases m : middle
  · rw [if_pos m,if_pos m]
    by_cases s : small
    · rw [if_pos s]
      cases e with
      | zero =>
        simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul,pow_zero] using
          (show q≤3*B by linarith [near m,bp s])
      | succ j =>
        rw [pow_succ]
        push_cast
        have t := mul_le_mul_of_nonneg_right (localB s j) qn
        nlinarith only [t]
    · rw [if_neg s,mul_one]
      cases e with
      | zero => simpa using near m
      | succ j =>
        rw [pow_succ]
        push_cast
        have t := mul_le_mul_of_nonneg_right (later_gain_DivEnvelope q (med m s) j) qn
        nlinarith only [t]
  · have s : ¬small := fun hs => m (same hs)
    simpa only [if_neg m,if_neg s,mul_one] using first_gain q (far m) e

private def product_inside {s t : Finset ℕ} (sub : s⊆t) (f : ℕ→ℝ) :
    (∏ p∈t, if p∈s then f p else 1) = ∏ p∈s,f p := by
  rw [←Finset.prod_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨And.right,fun hp => ⟨sub hp,hp⟩⟩

def square_divisor_count (k : ℕ) (hk : k≠0) :
    ((k*k).divisors.card:ℝ)=∏ p∈k.primeFactors,(2*(k.factorization p:ℝ)+1) := by
  rw [Nat.card_divisors (mul_ne_zero hk hk),Nat.primeFactors_mul hk hk,Finset.union_self]
  push_cast
  apply Finset.prod_congr rfl
  intro p _
  simp [Nat.factorization_mul hk hk,two_mul]

/-- Compare every prime-power contribution with a weight, allowing an
    additional factor only at the primes in the smaller finite set. -/
def multiplicative_envelope (k : ℕ) (hk : k≠0) (L S : Finset ℕ) (sl : S⊆L)
    (w B : ℕ→ℝ) (wp : ∀ p, 0≤w p)
    (outside : ∀ p∈k.primeFactors, p∉L → 3≤w p)
    (within : ∀ p∈L, w p≤3)
    (between : ∀ p∈L, p∉S → 5≤3*w p)
    (bp : ∀ p∈S, 1≤B p)
    (localB : ∀ p∈S, ∀ e : ℕ, 2*(e:ℝ)+3≤3*B p*(w p)^e) :
    ((k*k).divisors.card:ℝ)*(∏ p∈L,w p) ≤
      (∏ p∈k.primeFactors,(w p)^k.factorization p)*3^L.card*(∏ p∈S,B p) := by
  classical
  let F := k.primeFactors
  let U := F∪L
  have fu : F⊆U := Finset.subset_union_left
  have lu : L⊆U := Finset.subset_union_right
  have su := sl.trans lu
  have ez (p : ℕ) (hp : p∉F) : k.factorization p=0 := by
    apply Finsupp.notMem_support_iff.mp
    rwa [Nat.support_factorization]
  have tau : (∏ p∈U,(2*(k.factorization p:ℝ)+1)) = (k*k).divisors.card := by
    rw [square_divisor_count k hk]
    exact (Finset.prod_subset fu (fun p _ hp => by simp [ez p hp])).symm
  have weight : (∏ p∈U,(w p)^k.factorization p) = ∏ p∈F,(w p)^k.factorization p := by
    exact (Finset.prod_subset fu (fun p _ hp => by simp [ez p hp])).symm
  have comp := Finset.prod_le_prod
    (s:=U) (f:=fun p => (2*(k.factorization p:ℝ)+1)*(if p∈L then w p else 1))
    (g:=fun p => (w p)^k.factorization p*(if p∈L then 3 else 1)*(if p∈S then B p else 1))
    (fun p _ => mul_nonneg (by positivity) (by split <;> first | exact wp _ | norm_num))
    (fun p hp => local_envelope (w p) (B p) (p∈S) (p∈L) (k.factorization p)
      (fun h => sl h) (wp p) (fun h => outside p ((Finset.mem_union.mp hp).resolve_right h) h)
      (within p) (between p) (bp p) (localB p))
  simp only [Finset.prod_mul_distrib] at comp
  rw [tau,weight,product_inside lu w,product_inside lu (fun _ => (3:ℝ)),product_inside su B] at comp
  simpa only [Finset.prod_const] using comp

end DivisorPairs
end

section
namespace DivisorPairs
open Finset Real

def factor_weight (k : ℕ) (hk : k≠0) (z : ℝ) :
    (∏ p∈k.primeFactors,((p:ℝ)^z)^k.factorization p)=(k:ℝ)^z := by
  calc
    _=∏ p∈k.primeFactors,((p:ℝ)^k.factorization p)^z := by
      apply Finset.prod_congr rfl
      intro p _
      rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _) z,←Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm]
    _=(∏ p∈k.primeFactors,(p:ℝ)^k.factorization p)^z :=
      Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _
    _=(k:ℝ)^z := by
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hk).symm

def unit_weight {y : ℕ} (hy : 1<y) :
    (y:ℝ)^(log 3/log y)=3 := by
  have yr : (1:ℝ)<y := by exact_mod_cast hy
  have ly := Real.log_pos yr
  rw [Real.rpow_def_of_pos (by linarith),show log (y:ℝ)*(log 3/log y)= log 3 by field_simp,Real.exp_log (by norm_num)]

/-- Euler product bound with a separate excess factor at each prime p below
    the square root of the next prime. -/
def euler_envelope (k y : ℕ) (hk : k≠0) (hy : 1<y) (B : ℕ→ℝ)
    (cb : ∀ p : ℕ, p.Prime → p*p≤y → 1≤B p)
    (Bval : ∀ p : ℕ, p.Prime → p*p≤y → ∀ e : ℕ,
      2*(e:ℝ)+3≤3*B p*((p:ℝ)^(log 3/log y))^e)
    (cap : k≤(∏ p∈(Finset.range y).filter Nat.Prime,p)*y) :
    ((k*k).divisors.card:ℝ)≤3^(((Finset.range y).filter Nat.Prime).card+1)*
      (∏ p∈((Finset.range y).filter Nat.Prime).filter (fun p => p*p≤y),B p) := by
  classical
  let L := (Finset.range y).filter Nat.Prime
  let S := L.filter (fun p => p*p≤y)
  let z := log 3/log y
  let w (p : ℕ) := (p:ℝ)^z
  let P := ∏ p∈L,p
  have yr : (1:ℝ)<y := by exact_mod_cast hy
  have zp : 0≤z := (div_pos (Real.log_pos (by norm_num)) (Real.log_pos yr)).le
  have wy : w y=3 := unit_weight hy
  have wp (p : ℕ) : 0≤w p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have mono : Monotone w := fun _ _ le => Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le) zp
  have bound := multiplicative_envelope k hk L S (Finset.filter_subset _ _)
    w B wp
    (fun p hp h => by
      have py : y≤p := by
        by_contra! small
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,Nat.prime_of_mem_primeFactors hp⟩)
      rw [←wy]
      exact mono py)
    (fun p hp => wy ▸ mono (Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)))
    (fun p hp hs => by
      have cp : y≤p*p := by
        by_contra! ht
        exact hs (Finset.mem_filter.mpr ⟨hp,ht.le⟩)
      have le := mono cp
      rw [wy] at le
      have sq : w (p*p)=w p*w p := by
        dsimp [w]
        rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [sq] at le
      by_contra! small
      nlinarith only [le,mul_nonneg (show 0≤5-3*w p by linarith) (show 0≤5+3*w p by linarith [wp p])])
    (fun p hp => cb p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2)
    (fun p hp => Bval p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2)
  have ps : 0<P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have weight : (∏ p∈L,w p)=(P:ℝ)^z := by
    dsimp [w,P]
    rw [Nat.cast_prod]
    exact Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _
  rw [weight,factor_weight k hk z] at bound
  have cap' : (k:ℝ)≤(P:ℝ)*y := by exact_mod_cast cap
  have kpower := Real.rpow_le_rpow (Nat.cast_nonneg _) cap' zp
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at kpower
  change (k:ℝ)^z≤(P:ℝ)^z*w y at kpower
  rw [wy] at kpower
  have Epos : 0≤∏ p∈S,B p := Finset.prod_nonneg (fun p hp => le_trans (by norm_num : (0:ℝ)≤1)
    (cb p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2))
  have scale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kpower
    (show 0≤(3:ℝ)^L.card by positivity)) Epos
  change ((k*k).divisors.card:ℝ)≤3^(L.card+1)*(∏ p∈S,B p)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (show (0:ℝ)<P by exact_mod_cast ps) z)
  rw [pow_succ]
  nlinarith only [bound,scale]

end DivisorPairs
end

section
namespace DivisorPairs
open Real Finset

private def bernoulli_excess (q C : ℝ) (qe : 1 ≤ q) (ce : 1 ≤ C)
    (slope : 2 ≤ 3*C*(q-1)) (j : ℕ) : 2*(j:ℝ)+3 ≤ 3*C*q^j := by
  have b := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) j
  rw [show 1+(q-1)=q by ring] at b
  have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 3*C by linarith)
  have c := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  nlinarith only [m,c,ce]

def uniform_local_excess (y s p : ℕ) (hy : 1 < y) (hs : 8 ≤ s) (hp : 2 ≤ p)
    (bound : y^3 ≤ 2^(4*(s+1))) (j : ℕ) :
    2*(j:ℝ)+3 ≤ 3*(s:ℝ)*((p:ℝ)^(log 3/log y))^j := by
  have yr : (1:ℝ) < y := by exact_mod_cast hy
  have pr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have sr : (8:ℝ) ≤ s := by exact_mod_cast hs
  have ly := Real.log_pos yr
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have lp : log 2 ≤ log (p:ℝ) := Real.log_le_log (by norm_num) pr
  have l3 : (1:ℝ) ≤ log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have powr : (y:ℝ)^3 ≤ (2:ℝ)^(4*(s+1)) := by exact_mod_cast bound
  have logy := Real.log_le_log (show 0 < (y:ℝ)^3 by positivity) powr
  rw [Real.log_pow,Real.log_pow] at logy
  push_cast at logy
  have t1 := mul_le_mul_of_nonneg_right (show (8:ℝ)*(s+1) ≤ 9*s by linarith) l2.le
  have t2 := mul_le_mul_of_nonneg_left lp (show 0 ≤ 3*(s:ℝ) by positivity)
  have t3 := mul_le_mul_of_nonneg_left l3 (show 0 ≤ 3*(s:ℝ)*log p by positivity)
  have base : 2*log (y:ℝ) ≤ 3*(s:ℝ)*log p*log 3 := by nlinarith only [logy,t1,t2,t3]
  let z := log 3/log y
  have sz : 2 ≤ 3*(s:ℝ)*(log p*z) := by
    dsimp [z]
    rw [←mul_div_assoc,←mul_div_assoc]
    apply (le_div_iff₀ ly).mpr
    linarith only [base]
  have expw := Real.add_one_le_exp (log p*z)
  rw [←Real.rpow_def_of_pos (by linarith : (0:ℝ) < p)] at expw
  have m := mul_le_mul_of_nonneg_left expw (show 0 ≤ 3*(s:ℝ) by positivity)
  apply bernoulli_excess _ _ _ (by linarith) _ j
  · exact Real.one_le_rpow (by linarith) (div_nonneg (by linarith) ly.le)
  · nlinarith only [sz,m]

def under_sqrt (y : ℕ) (hy : 1 < y) :
    ((range y).filter Nat.Prime).filter (fun p => p*p ≤ y) = Nat.primesLE y.sqrt := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_,pr⟩,small⟩
    exact ⟨Nat.le_sqrt.mpr small,pr⟩
  · rintro ⟨small,pr⟩
    exact ⟨⟨small.trans_lt (Nat.sqrt_lt_self hy),pr⟩,Nat.le_sqrt.mp small⟩

def uniform_envelope (k y s : ℕ) (hk : k ≠ 0) (hy : 1 < y) (hs : 8 ≤ s)
    (bound : y^3 ≤ 2^(4*(s+1))) (cap : k ≤ (∏ p∈(range y).filter Nat.Prime,p)*y) :
    (k*k).divisors.card ≤ 3^(((range y).filter Nat.Prime).card+1)*s^y.sqrt.primeCounting := by
  have E := euler_envelope k y hk hy (fun _ => (s:ℝ))
    (fun _ _ _ => by exact_mod_cast (show 1 ≤ s by omega))
    (fun p hp _ => uniform_local_excess y s p hy hs hp.two_le bound) cap
  rw [under_sqrt y hy,Finset.prod_const,Nat.primesLE_card_eq_primeCounting] at E
  exact_mod_cast E

end DivisorPairs
end

section
namespace DivisorPairs

def count_third (x : ℕ) (hx : 165 ≤ x) : 3*x.primeCounting ≤ x := by
  have up := Nat.primeCounting_add_le (a:=30) (k:=30) (by decide) (by decide) (x-30)
  rw [show 30+(x-30)=x by omega,show (30:ℕ).primeCounting=10 by decide,
    show Nat.totient 30=8 by decide] at up
  omega

def dyadic_slack (s : ℕ) (hs : 16 ≤ s) : s^4 ≤ 2^s ∧ (2*s)^3 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have step : 16*(s+1) ≤ 17*s := by omega
    have f := Nat.pow_le_pow_left step 4
    have c := Nat.pow_le_pow_left step 3
    rw [pow_succ 2 s]
    constructor
    · nlinarith only [f,ih.1,show 0 ≤ s^4 from Nat.zero_le _]
    · nlinarith only [c,ih.2,show 0 ≤ s^3 from Nat.zero_le _]

def excess_power (t y s : ℕ) (hs : 16 ≤ s) (dy : 2^s ≤ t)
    (large : 262144 ≤ y) (primeGrowth : y^3 ≤ t^4) :
    (s^y.sqrt.primeCounting)^24 ≤ 2^t := by
  let C := y.sqrt.primeCounting
  have ss := dyadic_slack s hs
  have root : 165 ≤ y.sqrt := Nat.le_sqrt'.mpr (by omega)
  have count : 3*C ≤ y.sqrt := count_third y.sqrt root
  have csq := Nat.le_sqrt'.mp count
  have cube : (3*C)^3 ≤ t^2 := by
    have bigger : ((3*C)^3)^2 ≤ (t^2)^2 := calc
      _ = ((3*C)^2)^3 := by ring
      _ ≤ y^3 := Nat.pow_le_pow_left csq 3
      _ ≤ t^4 := primeGrowth
      _ = (t^2)^2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp bigger
  have csize : 6*s*C ≤ t := by
    have bigger : (6*s*C)^3 ≤ t^3 := calc
      _=(2*s)^3*(3*C)^3 := by ring
      _≤t*t^2 := Nat.mul_le_mul (ss.2.trans dy) cube
      _=t^3 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp bigger
  change (s^C)^24 ≤ 2^t
  calc
    _=(s^4)^(6*C) := by rw [←pow_mul,←pow_mul]; congr 1; ring
    _≤(2^s)^(6*C) := Nat.pow_le_pow_left ss.1 _
    _=2^(6*s*C) := by rw [←pow_mul]; congr 1; ring
    _≤2^t := Nat.pow_le_pow_right (by decide) csize

end DivisorPairs
end

section
namespace DivisorPairs

def base_advantage (t : ℕ) : 3^t*2^(t/18) ≤ 4^(5*t/6+1) := by
  let q := t/18
  let r := t%18
  have decomp : t=18*q+r := by dsimp [q,r]; omega
  have mr : 5*t/6=15*q+5*r/6 := by dsimp [q,r]; omega
  have sm : r < 18 := Nat.mod_lt _ (by decide)
  have tail : 3^r ≤ 4^(5*r/6+1) := by interval_cases r <;> decide
  have bulk := Nat.pow_le_pow_left (by decide : 2*3^18 ≤ 4^15) q
  calc
    3^t*2^(t/18) = (2*3^18)^q*3^r := by
      change 3^t*2^q=_
      nth_rw 1 [decomp]
      rw [pow_add,pow_mul,mul_pow]
      ring
    _ ≤ (4^15)^q*4^(5*r/6+1) := Nat.mul_le_mul bulk tail
    _=4^(5*t/6+1) := by rw [←pow_mul,←pow_add,mr,Nat.add_assoc]

private def logarithmic_slack (s : ℕ) (hs : 16 ≤ s) : 72*(8+3*(s+1)) ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    omega

def numerical_tail (t s E T : ℕ) (hs : 16 ≤ s) (lo : 2^s ≤ t) (hi : t ≤ 2^(s+1))
    (ep : 1 ≤ E) (small : E^24 ≤ 2^t) (card : T ≤ 3^(t+1)*E) :
    4*t^3*(T+1) ≤ 4^(5*t/6) := by
  let j := (t+23)/24
  have ecap : E ≤ 2^j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 24 ≠ 0)).mp
    rw [←pow_mul]
    exact small.trans (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
  have slack := (logarithmic_slack s hs).trans lo
  have de : 6+3*(s+1)+j ≤ t/18 := by dsimp [j]; omega
  have space : 64*t^3*E ≤ 2^(t/18) := calc
    _ ≤ 64*(2^(s+1))^3*2^j := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 3)) ecap
    _=2^(6+3*(s+1)+j) := by
      rw [←pow_mul,show (s+1)*3=3*(s+1) by omega,show 64=(2:ℕ)^6 by decide,←pow_add,←pow_add]
    _≤2^(t/18) := Nat.pow_le_pow_right (by decide) de
  have pe : 1 ≤ 3^t*E := Nat.mul_pos (by positivity) ep
  rw [pow_succ] at card
  have card' : T+1 ≤ 4*(3^t*E) := by nlinarith only [card,pe]
  have one := Nat.mul_le_mul_left (16*t^3) card'
  have two := Nat.mul_le_mul_left (3^t) space
  have three := base_advantage t
  rw [pow_succ 4 (5*t/6)] at three
  nlinarith only [one,two,three]

end DivisorPairs
end

section
namespace DivisorPairs
open Finset

noncomputable def oddBlock (m : ℕ) := ∏ i∈range m,indexedPrime (2*i)
noncomputable def evenBlock (m : ℕ) := ∏ i∈range m,indexedPrime (2*i+1)

def blocks_product (m : ℕ) : oddBlock m*evenBlock m=initialProduct (2*m) := by
  induction m with
  | zero => simp [oddBlock,evenBlock,initialProduct]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,initial_succ,initial_succ,←ih]
    simp only [oddBlock,evenBlock,Finset.prod_range_succ]
    ring

private def blocks_ratio (m : ℕ) : evenBlock m ≤ oddBlock m*indexedPrime (2*m) := by
  induction m with
  | zero => simpa [evenBlock,oddBlock] using (Nat.prime_nth_prime 0).one_lt.le
  | succ m ih =>
    have last := index_prime_mono.monotone (show 2*m+1 ≤ 2*(m+1) by omega)
    simpa only [evenBlock,oddBlock,Finset.prod_range_succ] using Nat.mul_le_mul ih last

def index_sq_bound (t : ℕ) (ht : 65536 ≤ t) : indexedPrime (2*t) ≤ t^2 := by
  have tpos : 0<t := by omega
  have big := double_prime_square t ht
  have p : t^3≤t^4 := Nat.pow_le_pow_right tpos (by decide)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  change indexedPrime (2*t)^2 ≤ t^4
  dsimp only [indexedPrime] at *
  omega

private def bit_bound (t s m : ℕ) (ht : 65536 ≤ t) (hs : 16 ≤ s) (mt : m ≤ t)
    (lo : 2^s ≤ t) (hi : t ≤ 2^(s+1)) : Nat.log 2 (oddBlock m)+1 ≤ t^2 := by
  have mx := index_sq_bound t ht
  have bounded : oddBlock m ≤ (t^2)^m := by
    calc
      oddBlock m ≤ ∏ _i∈range m,t^2 := Finset.prod_le_prod' (fun i h =>
        (index_prime_mono.monotone (by have := Finset.mem_range.mp h; omega)).trans mx)
      _ = _ := by simp
  have bound := bounded.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hi 2) m)
  have two : ((2^(s+1))^2)^m=2^(2*(s+1)*m) := by rw [←pow_mul,←pow_mul]; congr 1; ring
  rw [two] at bound
  have b := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at b
  have ssmall := (dyadic_slack s hs).1.trans lo
  have sl : 2*(s+1)+1 ≤ t := by
    have sq : s^2 ≤ s^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have line := Nat.mul_le_mul_right s (show 3 ≤ s by omega)
    have ss : 2*(s+1)+1 ≤ s^4 := by nlinarith only [sq,line,hs]
    exact ss.trans ssmall
  have v := Nat.mul_le_mul_right t sl
  have w := Nat.mul_le_mul_left (2*(s+1)) mt
  rw [pow_two]
  nlinarith only [v,w,b,ht]

def tail_comparison (k t : ℕ) (ht : 65536 ≤ t) (lo : initialProduct t ≤ k)
    (hi : k < initialProduct (t+1)) :
    let m := 5*t/6
    oddBlock m*evenBlock m < k*k ∧
      16*(Nat.log 2 (oddBlock m)+1)^2*evenBlock m*((k*k).divisors.card+1)^2 ≤ oddBlock m*16^m := by
  let m := 5*t/6
  let s := Nat.log 2 t
  let y := indexedPrime t
  let T := (k*k).divisors.card
  let E := s^y.sqrt.primeCounting
  have kp := (initial_pos t).trans_le lo
  have tp : 0<t := by omega
  have mt : m ≤ t := by dsimp [m]; omega
  have ybig : 262144 ≤ y := nth_large t (by omega)
  have ysize : y^3 ≤ t^4 := nth_power_bound t ht
  have hs : 16 ≤ s := (Nat.le_log_iff_pow_le (by decide : 1<2) tp.ne').mpr ht
  have dy : 2^s ≤ t := Nat.pow_log_le_self 2 tp.ne'
  have smax : t ≤ 2^(s+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) t).le
  have ycap := ysize.trans (Nat.pow_le_pow_left smax 4)
  rw [←pow_mul,show (s+1)*4=4*(s+1) by omega] at ycap
  have val := uniform_envelope k y s kp.ne' (by omega) (by omega) ycap (by
    change k ≤ (∏ p∈(range (indexedPrime t)).filter Nat.Prime,p)*indexedPrime t
    rw [primorial_as_product,←initial_succ]
    exact hi.le)
  change T ≤ 3^(((range (indexedPrime t)).filter Nat.Prime).card+1)*E at val
  rw [primorial_as_count] at val
  have ee := excess_power t y s hs dy ybig ysize
  have adv := numerical_tail t s E T hs dy smax (Nat.pow_pos (by omega : 0 < s)) ee val
  have h := bit_bound t s m ht hs mt dy smax
  have pc := (index_prime_mono.monotone (show 2*m ≤ 2*t by omega)).trans (index_sq_bound t ht)
  have c := (blocks_ratio m).trans (Nat.mul_le_mul_left (oddBlock m) pc)
  change oddBlock m*evenBlock m < k*k ∧ 16*(Nat.log 2 (oddBlock m)+1)^2*evenBlock m*(T+1)^2 ≤ oddBlock m*16^m
  constructor
  · rw [blocks_product]
    exact (primorial_contraction t ht).trans_le (by simpa only [pow_two] using Nat.mul_le_mul lo lo)
  · calc
      _ ≤ 16*(t^2)^2*(oddBlock m*t^2)*(T+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h 2)) c)
      _ = oddBlock m*(4*t^3*(T+1))^2 := by ring
      _ ≤ oddBlock m*(4^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left adv 2)
      _ = oddBlock m*16^m := by rw [←pow_mul,show m*2=2*m by omega,pow_mul]; rfl

end DivisorPairs
end

section
namespace DivisorCertificate
open DivisorPairs Finset

def strideProduct (start step : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => strideProduct start step n * primeNum (start+step*n)

def stride_append (a d n m : ℕ) :
    strideProduct a d (n+m)=strideProduct a d n*strideProduct (a+d*n) d m := by
  induction m with
  | zero => simp [strideProduct]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [strideProduct,ih,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

def stride_true (a d n : ℕ) (room : a+d*n<4675) :
    strideProduct a d n=∏ j∈range n,Nat.nth Nat.Prime (a+d*j) := by
  induction n with
  | zero => simp [strideProduct]
  | succ n ih =>
    rw [Nat.mul_succ] at room
    rw [strideProduct,prod_range_succ,ih (by omega),early_index _ (by omega)]

private def oddChunks : Array ℕ := #[0x556ef0ecd45b478d9421eaebe66f81a2435dc226e03a858fa0a2,0x5e82eea5dfc414d7158e238411f2bb6b1cb5685d6b46f928bc6b9924fea6f8bd5baede21,0xb8e9699f1a6d30535d5814e94cf08ba917333380cfedb53c2b5c6f4bd48e280224d33beecdd8a13,0x482f43d68a6d5cf84b73bdb1459bdf791dbe3f8a7608e632d8527622df5a4900e044c98cbdff0588e1c9,0xe29f08eb04177fcc73daf6567b8011e1e67a9dafc5a6b91b663254dd4679328165b477bc56a5ed839368611,0x7113e74a6042aec899950821b866a6a5d7d9408d0ebe40ed28951dc84f5b9188ee317a146d8923bd7fde3e496f,0xcbe8c34fc4046d9d69a890e652fc0771c40f8652d8bc3a678e838327056c5b4e841fd0a6dc2011a182fcb88656c9,0xc189ed224a8e4c453d1a7e71455a62d0bc1aa64810280421e624063bad35ffae3e6bbbe53cc3c23209cb3d94c9d44f,0x422ce955909b9cd403ba3ebf25fa868772bd6a635a0f0d56c1a9f823658750b11025d50a67e6f4f5b5039b16f01e9e97,0x104774d4ed2fe67b92b8ca5634345ded6bd789f1adbc13b9bbf04dffa1f2f1e7a6c55dd8530ce8e0b8434734f364dcd779,0x2b630088fd0170540bc0942a1c7973b52a18a0ef0e39c80c1672ddf5896e5321fc479d4e145652ad443e200ddac690e95cb,0x4e88320c110616846e7d2001a90f089b2fd42b90cf224e18eea55b8598378076b2b06c1922e88f6c31dac94a2849df3359df,0x602d9d401a03b9c7f42cf1610b3f6a42d5f4442ac6202fdabe79c42d11a48bc6c1d17ba264d43e40beaf8763b80c89d6a2a29,0x6678900e7773b1278a9d9d7435893dac59e2fcb59db57178886de88199d8e833c0973e622dd684f728fdd83cc86261ca440e6d,0x5ab40748150210f5c03541cd2098bd9a6b8d69706285291152ade8490b3bc368e2fcd018e1e85dbb871522ad3c9d07c20d34b9d,0x400fbd5631db9bbfa3d6427330d9df0a91d3ed371fc3686c587f89a68eb3f53de284fc0f5b8ec92e1fd1680fe4657baa8dc8b469,0x2a812a4d69b859e74e8aec34f10b37b389f7b6cac7a209fa185bc8f87144da9ddb88ce2165c76d3fb4022adf0d76ddfcef7e3fde5,0x1524bc3a392781e479a2c886e4d2a53cc79178ecc80177973271327927dc7558aa5fbee666d522bba2212fb55480b10242e2d35473,0x95128601a1fd4522125d0b380c59c3ab86d9639b2efc283e0e6aba9b48fbdf777c4ffe07091fbedc2c0422896b0f7db79782eb5f91,0x3d7d888d1633e954fd09bd277c8a92d5ed25b9fff2c88f9bdae58f085d43a9a94bcfac47071b53f46a254be2201f0ab00680cb95daf,0x1910a0b67c4c8c474a88efa949b5080cb23100efd1275f8d8376a3dd44c6b5d1cff15f6d310412714c6654880041f0f7a5c6e461e5e7,0x9971a5923225ecd64d36c593e3aa634be5dabf20b38d5c3941541daf78725ad076dc2ef4adda8f8d200c966576cd2f5b33a5522e43af,0x346414e92971981bac6884f727d220777d0503e0adc54d08d93fa9ae32e85762c9eba2ac2396e621247e855a52e03e707a25c2d6981fd,0xeacbebb99d2c685b13e3247abdf0a7905699878c4cb8a035932a0ce3bcb9ae84a2838c8412429e749425ebf8cef3d88ae21973bf66071,0x3f3500dc071289671f5ba8aebe183b723d08304cb57532d744b5b54a36e6b1dd53869ca8f81bb2aca47aef8a3aa7c2005d6316dd15c1fb,0x113e68576cbb56d2a2bbfd951ec83e6cef39d1a7c7848f176cb7e2fe53cc876779af6cc35ae017ea4f5497e74d40b61fded227573ca9823,0x4bed95aa69b9776c96f098d96c2c010f652e6fc9bb7d6b7065f5af81dbc7e1b2d359c73cbfb5f251b8cf7381875f17ba02e05e11e34b9d1,0x10e993f26d8188969e15f47cdcb13b2a9155553f937743afe9600099f09db6588ac522ae7281bea200c45a74cbce0be4cea2f587f7c719a7,0x38d94c6a10662b368211564b578a46c222b36b316c89f1582b6f3e79f10681912f7665f1ae58a135a45d6b47d8df3a984ab72f66f3a47957,0xc6947f193db02f5b22c203bf521958afc1f315698e0cb9c3219e0fd5c3e2627c5a0244f089af67f7a72ba78ef6a4be65966d1537fa75bea5,0x2c551ee4930b4e0d78801f945718a82805bc928cdc0a3e0d433f1e07fcd864dac5da89f1d4f2d5241b39edbf4e91519e4cd2edb6ced1cb65b,0x8df685fb06bcf2bdf81925ca07e08ff9de38b6c8e969d0be902c9e502b828e56c28ca97d332b011908dd51adc69915706e6c48dcd0a1dc61b,0x1a6a3a8a7c877d9b35a34899085ca7defc3118d0d31c02429d678ff719f07bbc8aee55c783dda5207a6ef1c04c8444934fabb2fb7148fe9145]
private def evenChunks : Array ℕ := #[0x37484d28843cd57e0922fead43325a2f75bcd431b84f72da9be39,0x8e95fc5cf8ce4fe5431ea38299429ec4cf23de93c301a9076ae6331b7d0e64e913fbdd61,0xe9725970ffe6b485229b27c8c8400d169407ced71027d443f3905f2e2877fe377db6759395cbac7,0x5625a470eab3f8ebdaf52329b5152173f6a653025de07850e7bb6597b8c8b8e1faf55d0c6c5d73734a97,0x10849dbc3fb1cee31888412fe23ae7faa8f6a79b3135567bb68065d0409a4a696cf939ce2247b6cfd2bceb7b,0x7e542314d95cbe98b8be2b451ffa6310244cd2a3f054434a69fcd0879918df76cb4d603b547b95453d7a7c9817,0xde3ad40c156c17b7ebc070b27f4ed459f866583864a2e237e27ae29e2dcea0dbb62c0467b73106f9705ca68338cb,0xcf58556471b1f68cf1431a632db08b17a2e0d8b742d73130320946b160afa46a2d727bba55b3aea4e6f4657104b0d3,0x468d650f7d2c972bc1e4983a775d5e2187c3f35805991f52db7742e0aed371f3d3365d7f002c66115ae1a4f009773a17,0x116678db575a732518f5d2dc2fc48e4a9f9cf9914d8fb55e49d7413ab49e3a431dcae9f9ed5807a1cbe1e786f781fc0ee5,0x2e28caab28404ed7ab580bcc4dc85a8fbbf2e32401b7589b9c1281a0cb44e9f2d0ac2071ae36b9e5da0db901aaf8eaa73c7,0x524177219f712f02712c9e9a41744dc431676c715d9085e22bd7a7009139f282247911dbd79b8de83525697a3575d2bc21e3,0x64e0a35058b1a25dd79d46b112b50a21a1d1a51f11ffe6446e0f32b3c8126c64ca548a7b67594cada59e736466b09fcb35d73,0x6a9eac91f44649c88a93293c1e0cdb39833d73aca9db6569fd2e5d8b5547bb452029512ee83082dd367beba18b53c30c30c83b,0x5e8668829b32d5d94a898c85c3f2c4c4601223903890ac2665c40cd6687a9cee241324209fec06472c706d3d1d85c2bf0fc4025,0x42c72b94592ff7f2b5e5d3b3d8e783bfcede386a8141d9751d473b2352765cf98df62e1642b209f9097d4b9b33a36702b063a797,0x2c451baf554d921b119f80f339c1d1c264d9b634cfc5e68f158764ac177431dfef4bb3a6dd8a5859ba017738535aeb6f76a428c25,0x15d1f35c6aab8610ddcd72b34a5e7b4a04bac04c651f85ba2d064279544980cda90fc5821b65310d21345256667b7bb3a908fd621b,0x9992ec649df4901c94c779349155fd245434ddcadc702b4e375a9493423a3650a9c7dff48f7027861f24d8423b3ab30c8695f9edf7,0x3f6a04d05bf5a92b7d3b9eedb76219c99015aed1f3ffccc10e346121ad996cf9f91321ea5c50040e2fab384e1788202f6b807d23897,0x19cbb86d225c188d0c339b9ff49a2f367c374fd0157cc6d9cc501f423a61fba9c75f733a56f36e64d76bc77a95c1ac15ff528537f60d,0x9d9e998536e297b1dc5299cd71a131b8fed45dea75d8f57535e25ce4cac729d89689f5cbc4fac94db35cca090f9f660128492e0e0c4d,0x35b6fa00bb27e80f43e18635d266cd4400cb47d5e2ba7af98626b964e7f73149cf80f11b34e73ea4b42fc0180ae337d37b86ec21ac879,0xf09bd73d8f5ae32bacfc374b52a2b762754524a10548bd629ba7e7bfe1be3e906026254fa15dcf2a3728e28772abd7d8a358bf361e1a5,0x40ba3bf62b82877f887c33271f4c7540492aec2d01e720984407eb9d3cac0fd172274d21ca5e444f605a4e825bf9a76f752741bc298339,0x119b615963a0110cba5aca9405f9943918dcc5760818351176058a00af358e30363a6e115b28604e7825de8a168f2a442b7ec1da30a3fef,0x4d88c285e9411fec59929b51e0befda18db98617c77f3015dbf8d72925b4cb607a7d68ea2a8ec67ed7a5ea179478bb586f5c730e57a512f,0x11391a6a3316ba80b58b74ef43d9df9c472cceae1905883fa19f7a39c8d2d9c7211f07c4cf506c46479926fc73b6a96a990ec16b2d3c54ed,0x39e5f591e05c83ad962b248dd55717d9602f46ac51740713c84668e1f77c9b60b4ebc1b99bb3c8e6ffd45ba96dfbbb465e4055147bf2776d,0xcb47dd0c7d5c4b24dda98335be3fd15ecde825e477836e07a19fc2340030f8997e02530c2209600dd8c88a0ef98137260addab31f2c9610d,0x2d200813b237ef09c2f0f8e20307c23f1b5de3762b75984c1bf8fa2cae68dc626bdc928f042c0bed2b9a4a29b7ee101e7d8a523eacbad439f,0x904b999cbb550558c111059c26b346af70ebf8633d1e56056d4be8f30180894be7dd9c0792862f921c726c96cb52b63c1929bb7dc5603adb9,0x1ad4f18ef950041c6a4ada58f627f54c3384f462e8393abc76efd0cc39a1e313ad638d765392189b62508f51e7dba5bd488faa72b96ef169d1]
private def chunkProduct (a q : ℕ) := (if a=0 then oddChunks else evenChunks)[q]?.getD 1
def blockStart (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | q+1 => blockStart a q*chunkProduct a q

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private def blocks_checked : (List.range 2).all (fun a => (List.range 33).all (fun q =>
    decide (chunkProduct a q=strideProduct (a+2*(32*q)) 2 32)))=true := by decide +kernel

def start_sound (a q : ℕ) (par : a < 2) (cap : q ≤ 33) : blockStart a q=strideProduct a 2 (32*q) := by
  have all := blocks_checked
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at all
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [blockStart,all a par q (by omega),ih (by omega),Nat.mul_succ,stride_append]

def side (a m : ℕ) := blockStart a (m/32)*strideProduct (a+2*(32*(m/32))) 2 (m%32)

def side_true (a m : ℕ) (par : a<2) (cap : m≤1056) :
    side a m = ∏ j∈range m, Nat.nth Nat.Prime (2*j+a) := by
  unfold side
  rw [start_sound a _ par (by omega),←stride_append,Nat.div_add_mod m 32,stride_true _ _ _ (by omega)]
  simp only [Nat.add_comm a]

def odd_true (m : ℕ) (cap : m≤1056) : side 0 m=oddBlock m := by
  simpa only [Nat.add_zero,oddBlock] using side_true 0 m (by decide) cap

def even_true (m : ℕ) (cap : m≤1056) : side 1 m=evenBlock m := side_true 1 m (by decide) cap

def primAt (n : ℕ) := side 0 (n/2)*side 1 (n/2)*(if n%2=0 then 1 else primeNum (2*(n/2)))

def prim_true (n : ℕ) (cap : n≤2060) : primAt n=initialProduct n := by
  rw [primAt,odd_true _ (by omega),even_true _ (by omega),blocks_product]
  split
  · rw [mul_one,show 2*(n/2)=n by omega]
  · have eq : n=2*(n/2)+1 := by omega
    rw [←early_index _ (by omega),←initial_succ,←eq]

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def localValues : Array ℕ := #[256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 427, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 598, 285, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 768, 336, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 939, 394, 285, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 1110, 453, 305, 267, 256, 256, 256, 256, 256, 256, 256, 256, 256, 1280, 514, 336, 285, 256, 256, 256, 256, 256, 256, 256, 256, 256, 1451, 575, 362, 299, 272, 256, 256, 256, 256, 256, 256, 256, 256, 1622, 637, 394, 316, 285, 263, 256, 256, 256, 256, 256, 256, 256, 1792, 698, 421, 336, 296, 275, 256, 256, 256, 256, 256, 256, 256, 1963, 760, 453, 354, 305, 285, 267, 256, 256, 256, 256, 256, 256, 2134, 823, 482, 373, 322, 294, 277, 261, 256, 256, 256, 256, 256, 2304, 885, 514, 394, 336, 302, 285, 270, 256, 256, 256, 256, 256, 2475, 947, 543, 412, 350, 312, 292, 278, 265, 256, 256, 256, 256, 2646, 1010, 575, 432, 362, 325, 299, 285, 272, 260, 256, 256, 256, 2816, 1072, 605, 453, 378, 336, 305, 291, 279, 267, 256, 256, 256, 2987, 1135, 637, 473, 394, 347, 316, 297, 285, 274, 263, 256, 256, 3158, 1197, 666, 493, 408, 357, 327, 303, 291, 279, 269, 260, 256, 3328, 1260, 698, 514, 421, 369, 336, 310, 296, 285, 275, 265, 256, 3499, 1322, 729, 533, 438, 382, 346, 319, 301, 290, 280, 271, 262, 3670, 1385, 760, 554, 453, 394, 354, 328, 305, 295, 285, 276, 267, 3840, 1448, 791, 575, 468, 405, 362, 336, 314, 299, 290, 280, 272, 4011, 1510, 823, 595, 482, 416, 373, 344, 322, 303, 294, 285, 277, 4182, 1573, 853, 615, 498, 428, 384, 352, 329, 309, 298, 289, 281]

def localNum (b a : ℕ) := localValues[b*13+a]?.getD 256

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def checked_prices : (List.range 23).all (fun i => (List.range 13).all (fun a =>
    decide (256≤localNum (i+1) a) && (List.range (i+2)).all (fun j =>
      decide (256*(2*j+3)*(i+1)^j ≤ 3*localNum (i+1) a*(i+1+a)^j))))=true := by decide +kernel

def price_bounds (b a : ℕ) (bp : 0<b) (cap : b≤23) (ap : a≤12) :
    256≤localNum b a ∧ ∀ j≤b, 256*(2*j+3)*b^j≤3*localNum b a*(b+a)^j := by
  have all := checked_prices
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range] at all
  have h := all (b-1) (by omega) a (by omega)
  rw [show b-1+1=b by omega] at h
  exact ⟨h.1,fun j hj => h.2 j (by omega)⟩

def price (b p : ℕ) : ℚ := (localNum b p.log2:ℚ)/256

def price_ge (b p : ℕ) (bp : 0<b) (bc : b≤23) (ap : p.log2≤12) : 1≤price b p := by
  exact (le_div_iff₀ (by norm_num : (0:ℚ)<256)).mpr (by exact_mod_cast (price_bounds _ _ bp bc ap).1)

set_option maxHeartbeats 1000000 in
def price_local (b v a j : ℕ) (vp : 0<v) (vb : v≤b) (bc : b≤23) (ac : a≤12) (jc : j≤v) :
    2*(j:ℚ)+3 ≤ 3*((localNum b a:ℚ)/256)*(1+(a:ℚ)/v)^j := by
  have bp := vp.trans_le vb
  have num := (price_bounds b a bp bc ac).2 j (jc.trans vb)
  have rat : (256:ℚ)*(2*(j:ℚ)+3)*(b:ℚ)^j ≤ 3*(localNum b a:ℚ)*((b:ℚ)+a)^j := by exact_mod_cast num
  have bpos : (0:ℚ)<b := by exact_mod_cast bp
  have vpos : (0:ℚ)<v := by exact_mod_cast vp
  have priceBound : 2*(j:ℚ)+3≤3*((localNum b a:ℚ)/256)*(1+(a:ℚ)/b)^j := by
    rw [show (1:ℚ)+a/b=((b:ℚ)+a)/b by field_simp,div_pow]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos bpos j)).mpr
    linarith only [rat]
  have divle := div_le_div_of_nonneg_left (show 0≤(a:ℚ) by positivity) vpos (show (v:ℚ)≤b by exact_mod_cast vb)
  have fac : 0≤3*((localNum b a:ℚ)/256) := mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have base : (0:ℚ)≤1+(a:ℚ)/b := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) bpos.le)
  exact priceBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base (by linarith only [divle]) j) fac)

end DivisorCertificate
end

section
namespace DivisorCertificate
open Finset

def localPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private def local_prime_table : localPrimes=(List.range 2048).filter smallTest := by decide +kernel

def primesTo (s : ℕ) := localPrimes.filter (fun p => decide (p  ≤  s))
def revenue (b : ℕ) (ps : List ℕ) := (ps.map (fun p => localNum b p.log2)).prod

private def primes_to_set (s : ℕ) (small : s ≤ 2047) : (primesTo s).toFinset=Nat.primesLE s := by
  ext p
  simp only [primesTo,local_prime_table,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨lt,test⟩,le⟩
    exact ⟨le,(small_test_iff (by omega)).mp test⟩
  · rintro ⟨le,hp⟩
    exact ⟨⟨by omega,(small_test_iff (by omega)).mpr hp⟩,le⟩

private def price_product (b : ℕ) (ps : List ℕ) :
    (ps.map (price b)).prod=(revenue b ps:ℚ)/(256:ℚ)^ps.length := by
  induction ps with
  | nil => simp [revenue]
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih,price,revenue,Nat.cast_mul,pow_succ]
    ring

def priced_data (y b s E : ℕ) (bc : b ≤ 23) (yc : y.log2+1 ≤ b) (sc : s ≤ 2047) (ys : y.sqrt ≤ s)
    (money : 256*revenue b (primesTo s) ≤ E*256^(primesTo s).length) :
    (∀ p ∈ Nat.primesLE y.sqrt, 1 ≤ price b p ∧ ∀ j : ℕ, j ≤ Nat.log 2 y+1 →
      2*(j:ℚ)+3 ≤ 3*price b p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 y+1:ℚ))^j) ∧
    (∏ p ∈ Nat.primesLE y.sqrt,price b p)  ≤  (E:ℚ)/256 := by
  have bp : 0<b := by omega
  have ap (p : ℕ) (le : p ≤ s) : p.log2 ≤ 12 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (b:=2) (le.trans sc)).trans (by decide +kernel)
  have good (p : ℕ) (le : p ≤ s) := price_ge b p bp bc (ap p le)
  constructor
  · intro p h
    have le := (Nat.mem_primesLE.mp h).1.trans ys
    refine ⟨good p le,?_⟩
    intro j jc
    rw [←Nat.log2_eq_log_two] at jc
    have localBound := price_local b (y.log2+1) p.log2 j (by omega) yc bc (ap p le) jc
    simpa only [price,Nat.log2_eq_log_two,Nat.cast_add,Nat.cast_one] using localBound
  · have sub : Nat.primesLE y.sqrt⊆Nat.primesLE s := fun p h =>
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h).1.trans ys,(Nat.mem_primesLE.mp h).2⟩
    have grow := Finset.prod_le_prod_of_subset_of_one_le (f:=price b) sub
      (fun p h => (show 0 ≤ (1:ℚ) by norm_num).trans (good _ ((Nat.mem_primesLE.mp h).1.trans ys)))
      (fun p h _ => good p (Nat.mem_primesLE.mp h).1)
    apply grow.trans
    have nd : (primesTo s).Nodup := by
      rw [primesTo,local_prime_table]
      exact ((@List.nodup_range 2048).filter _).filter _
    rw [←primes_to_set s sc,List.prod_toFinset _ nd]
    rw [price_product,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show revenue b (primesTo s)*256 ≤ E*256^(primesTo s).length by simpa [Nat.mul_comm 256] using money)

end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs Finset

def Between (P : ℕ→Prop) (lo hi : ℕ) := ∀ t, lo  ≤  t → t < hi → P t
def between_join {P : ℕ→Prop} {lo mid hi : ℕ} (left : Between P lo mid) (right : Between P mid hi) :
    Between P lo hi := by
  intro t a b
  by_cases h : t < mid
  · exact left t a h
  · exact right t (by omega) b

def IndexRow (t : ℕ) : Prop :=
  let y := indexedPrime t
  ∃ (m : ℕ) (B : ℕ→ℚ), 0 < m ∧ oddBlock m*evenBlock m < initialProduct t^2 ∧
    (∀ p ∈ Nat.primesLE y.sqrt, 1  ≤  B p ∧ ∀ j : ℕ, j  ≤  Nat.log 2 y+1 →
      2*(j:ℚ)+3  ≤  3*B p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 y+1:ℚ))^j) ∧
    (16:ℚ)*(Nat.log 2 (oddBlock m)+1:ℚ)^2*(evenBlock m:ℚ)*
      (3^(t+1)*(∏ p∈Nat.primesLE y.sqrt,B p)+1)^2  ≤  (oddBlock m:ℚ)*16^m

def row_from_cost (t m b s E : ℕ) (positive : 0 < m) (contract : oddBlock m*evenBlock m < initialProduct t^2)
    (bc : b  ≤  23) (yc : (indexedPrime t).log2+1  ≤  b) (sc : s  ≤  2047) (ys : (indexedPrime t).sqrt  ≤  s)
    (fee : 256*revenue b (primesTo s)  ≤  E*256^(primesTo s).length)
    (cost : 16*((oddBlock m).log2+1)^2*evenBlock m*(3^(t+1)*E+256)^2  ≤  oddBlock m*16^m*256^2) :
    IndexRow t := by
  let y:=indexedPrime t
  let f:=∏ p∈Nat.primesLE y.sqrt,price b p
  obtain ⟨valid,cap⟩ := priced_data y b s E bc yc sc ys fee
  refine ⟨m,price b,positive,contract,valid,?_⟩
  have h0 : (0:ℚ)  ≤  f := Finset.prod_nonneg (fun p _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have bounded : (3:ℚ)^(t+1)*f+1  ≤  (3^(t+1)*(E:ℚ)+256)/256 := by
    have prod := mul_le_mul_of_nonneg_left cap (show 0 ≤ (3:ℚ)^(t+1) by positivity)
    change (3:ℚ)^(t+1)*f  ≤  3^(t+1)*((E:ℚ)/256) at prod
    linarith only [prod]
  have nonneg : (0:ℚ)  ≤  3^(t+1)*f+1 := add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) h0) zero_le_one
  have sq := pow_le_pow_left₀ nonneg bounded 2
  have weight : (0:ℚ)  ≤  16*(Nat.log 2 (oddBlock m)+1:ℚ)^2*(evenBlock m:ℚ) := by positivity
  apply (mul_le_mul_of_nonneg_left sq weight).trans
  rw [div_pow,←mul_div_assoc]
  apply (div_le_iff₀ (by norm_num : (0:ℚ) < 256^2)).mpr
  rw [Nat.log2_eq_log_two] at cost
  exact_mod_cast cost

def directCheck (t m E : ℕ) : Bool :=
  let y:=primeNum t
  let b:=y.log2+1
  let s:=y.sqrt
  let A:=side 0 m
  let C:=side 1 m
  decide (0 < m ∧ m  ≤  1056 ∧ b  ≤  23 ∧ s  ≤  2047 ∧
    256*revenue b (primesTo s)  ≤  E*256^(primesTo s).length ∧ A*C < primAt t^2 ∧
    16*(A.log2+1)^2*C*(3^(t+1)*E+256)^2  ≤  A*16^m*256^2)

def direct_row (t m E : ℕ) (tc : t  ≤  1030) (test : directCheck t m E=true) : IndexRow t := by
  simp only [directCheck,decide_eq_true_eq] at test
  obtain ⟨pos,mc,bc,sc,fee,contract,cost⟩ := test
  rw [odd_true m mc,even_true m mc,prim_true t (by omega)] at contract
  rw [odd_true m mc,even_true m mc] at cost
  have eq := early_index t (by omega)
  change indexedPrime t=primeNum t at eq
  apply row_from_cost t m ((primeNum t).log2+1) (primeNum t).sqrt E pos contract bc (by rw [eq]) sc (by rw [eq]) fee cost

end DivisorCertificate
end

section
namespace DivisorCertificate
open Real

/-- A finite-n dyadic consequence of the elementary Chebyshev lower bound. -/
def prime_ceiling (i N L : ℕ) (positive : 1<N) (bit : N+1≤2^L) (enough : (i+1)*L<N) :
    Nat.nth Nat.Prime i≤N := by
  have xp : 1<(N:ℝ) := by exact_mod_cast positive
  have l2 : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have pos := Real.log_pos xp
  have cap : (N:ℝ)+1 ≤ (2:ℝ)^L := by exact_mod_cast bit
  have a := Real.log_le_log (by linarith : 0<(N:ℝ)+1) cap
  have b := Real.log_le_log (by linarith : 0<(N:ℝ)) (show (N:ℝ)≤(2:ℝ)^L by linarith)
  rw [Real.log_pow] at a b
  have core := (div_le_iff₀ pos).mp (Chebyshev.pi_ge N)
  have z := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg N.primeCounting : (0:ℝ) ≤ N.primeCounting)
  have inequality : (N:ℝ)*log 2≤((N.primeCounting:ℝ)+1)*L*log 2 := by nlinarith only [a,core,z]
  have ints : N≤(N.primeCounting+1)*L := by exact_mod_cast (le_of_mul_le_mul_right inequality l2)
  have pi : i<N.primeCounting := by
    by_contra! neg
    exact enough.not_ge (ints.trans (Nat.mul_le_mul_right L (Nat.succ_le_succ neg)))
  exact Nat.le_of_lt_succ ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp pi)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def wheel_count (q : ℕ) : Nat.count (fun x => x.Coprime 2310) (2310*q)=480*q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Nat.count_add,ih,Nat.mul_succ]
    have shift : Nat.count (fun x : ℕ => (2310*q+x).Coprime 2310) 2310 =
        Nat.count (fun x : ℕ => x.Coprime 2310) 2310 := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext x
      simp only [Finset.mem_filter,Nat.add_comm (2310*q),Nat.coprime_add_mul_left_left]
    rw [shift]
    congr 1

private def beyond_wheel (p : ℕ) (big : 12≤p) (hp : p.Prime) : p.Coprime 2310 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro dvd
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dvd,(by decide : (2310:ℕ)≠0)⟩
  have seteq : (2310:ℕ).primeFactors={2,3,5,7,11} := by decide +kernel
  rw [seteq] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  omega

private def primes_wheel_bound (n : ℕ) :
    Nat.count Nat.Prime n ≤ Nat.count (fun x => x.Coprime 2310) n+5 := by
  have twelve : Nat.count Nat.Prime 12=5 := by decide +kernel
  rcases le_total n 12 with low | high
  · have h := Nat.count_monotone Nat.Prime low
    omega
  · induction n,high using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      rw [Nat.count_succ,Nat.count_succ]
      by_cases hp : n.Prime
      · simp only [if_pos hp,if_pos (beyond_wheel n hn hp)]
        omega
      · simp only [if_neg hp,add_zero]
        split <;> omega

def wheel_prime_floor (i q : ℕ) (room : 480 * q + 5 ≤ i) : 2310 * q ≤ Nat.nth Nat.Prime i := by
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  have bound := primes_wheel_bound (2310*q)
  rw [wheel_count q] at bound
  exact bound.trans room

end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs

def PrimeBounds (t : ℕ) := indexedPrime (2*t+9)^5 ≤ indexedPrime (t-1)^6 ∧ indexedPrime (2*t+9) < t^2

private def band {lo hi low high : ℕ} (left : low ≤ indexedPrime (lo-1)) (right : indexedPrime (2*hi+9) ≤ high)
    (power : high^5 ≤ low^6) (square : high < lo^2) : Between PrimeBounds lo hi := by
  intro t tl th
  have small := (index_prime_mono.monotone (show 2*t+9 ≤ 2*hi+9 by omega)).trans right
  have large := left.trans (index_prime_mono.monotone (show lo-1 ≤ t-1 by omega))
  exact ⟨(Nat.pow_le_pow_left small 5).trans (power.trans (Nat.pow_le_pow_left large 6)),
    small.trans_lt (square.trans_le (Nat.pow_le_pow_left tl 2))⟩

def prime_index_bounds : Between PrimeBounds 1024 65536 := by
  have b00 := band (lo:=1024) (hi:=1539) (low:=8161) (high:=49441) (by rw [show indexedPrime (1024-1)=primeNum (1024-1) from early_index _ (by decide)]; decide +kernel) (prime_ceiling _ 49441 16 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b01 := band (lo:=1539) (hi:=2517) (low:=12919) (high:=85783) (by rw [show indexedPrime (1539-1)=primeNum (1539-1) from early_index _ (by decide)]; decide +kernel) (prime_ceiling _ 85783 17 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b02 := band (lo:=2517) (hi:=4634) (low:=22511) (high:=167041) (by rw [show indexedPrime (2517-1)=primeNum (2517-1) from early_index _ (by decide)]; decide +kernel) (prime_ceiling _ 167041 18 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b03 := band (lo:=4634) (hi:=9974) (low:=44579) (high:=379241) (by rw [show indexedPrime (4634-1)=primeNum (4634-1) from early_index _ (by decide)]; decide +kernel) (prime_ceiling _ 379241 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b04 := band (lo:=9974) (hi:=10412) (low:=46200) (high:=395885) (wheel_prime_floor _ 20 (by decide)) (prime_ceiling _ 395885 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b05 := band (lo:=10412) (hi:=11040) (low:=48510) (high:=419749) (wheel_prime_floor _ 21 (by decide)) (prime_ceiling _ 419749 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b06 := band (lo:=11040) (hi:=11674) (low:=50820) (high:=443841) (wheel_prime_floor _ 22 (by decide)) (prime_ceiling _ 443841 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b07 := band (lo:=11674) (hi:=12959) (low:=55440) (high:=492671) (wheel_prime_floor _ 24 (by decide)) (prime_ceiling _ 492671 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b08 := band (lo:=12959) (hi:=13791) (low:=60060) (high:=524287) (wheel_prime_floor _ 26 (by decide)) (prime_ceiling _ 524287 19 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b09 := band (lo:=13791) (hi:=14814) (low:=64680) (high:=592801) (wheel_prime_floor _ 28 (by decide)) (prime_ceiling _ 592801 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b10 := band (lo:=14814) (hi:=16093) (low:=69300) (high:=643961) (wheel_prime_floor _ 30 (by decide)) (prime_ceiling _ 643961 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b11 := band (lo:=16093) (hi:=18044) (low:=76230) (high:=722001) (wheel_prime_floor _ 33 (by decide)) (prime_ceiling _ 722001 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b12 := band (lo:=18044) (hi:=20700) (low:=85470) (high:=828241) (wheel_prime_floor _ 37 (by decide)) (prime_ceiling _ 828241 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b13 := band (lo:=20700) (hi:=24793) (low:=99330) (high:=991961) (wheel_prime_floor _ 43 (by decide)) (prime_ceiling _ 991961 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b14 := band (lo:=24793) (hi:=28978) (low:=117810) (high:=1217329) (wheel_prime_floor _ 51 (by decide)) (prime_ceiling _ 1217329 21 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b15 := band (lo:=28978) (hi:=35220) (low:=138600) (high:=1479493) (wheel_prime_floor _ 60 (by decide)) (prime_ceiling _ 1479493 21 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b16 := band (lo:=35220) (hi:=44567) (low:=168630) (high:=1872067) (wheel_prime_floor _ 73 (by decide)) (prime_ceiling _ 1872067 21 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b17 := band (lo:=44567) (hi:=56153) (low:=212520) (high:=2470997) (wheel_prime_floor _ 92 (by decide)) (prime_ceiling _ 2470997 22 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  have b18 := band (lo:=56153) (hi:=65536) (low:=267960) (high:=2883849) (wheel_prime_floor _ 116 (by decide)) (prime_ceiling _ 2883849 22 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel)
  exact (between_join (between_join (between_join (between_join b00 b01) (between_join b02 b03)) (between_join (between_join b04 b05) (between_join b06 (between_join b07 b08)))) (between_join (between_join (between_join b09 b10) (between_join b11 (between_join b12 b13))) (between_join (between_join b14 b15) (between_join b16 (between_join b17 b18)))))

end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs

def Contracted (t : ℕ) := initialProduct (2*(5*t/6)) < initialProduct t^2

private def product_upper_DivFiniteContraction (n d M : ℕ) (h : ∀ i < d, indexedPrime (n+i) ≤ M) :
    initialProduct (n+d) ≤ initialProduct n*M^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+(d+1)=(n+d)+1 by omega,initial_succ,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul (ih (fun i j => h i (by omega))) (h d (by omega))

private def product_lower (n d L : ℕ) (h : ∀ i < d, L ≤ indexedPrime (n+i)) :
    initialProduct n*L^d ≤ initialProduct (n+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+(d+1)=(n+d)+1 by omega,initial_succ,pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul (ih (fun i j => h i (by omega))) (h d (by omega))

private def six_more (t : ℕ) (h : Contracted t) (bounds : PrimeBounds t) : Contracted (t+6) := by
  let m:=5*t/6
  let U:=indexedPrime (2*t+9)
  let L:=indexedPrime (t-1)
  change initialProduct (2*m) < initialProduct t^2 at h
  have mt : m ≤ t := by dsimp [m]; omega
  have ten : U^10 ≤ L^12 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left bounds.1 2
  have next := product_upper_DivFiniteContraction (2*m) 10 U (fun i hi => index_prime_mono.monotone (by omega))
  have base := product_lower t 6 L (fun i _ => index_prime_mono.monotone (by omega))
  have positive : 0 < U^10 := Nat.pow_pos (Nat.prime_nth_prime _).pos
  change initialProduct (2*(5*(t+6)/6)) < initialProduct (t+6)^2
  rw [show 2*(5*(t+6)/6)=2*m+10 by dsimp [m]; omega]
  calc
    _ ≤ initialProduct (2*m)*U^10 := next
    _ < initialProduct t^2*U^10 := Nat.mul_lt_mul_of_pos_right h positive
    _ ≤ initialProduct t^2*L^12 := Nat.mul_le_mul_left _ ten
    _ = (initialProduct t*L^6)^2 := by rw [mul_pow,←pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left base 2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private def contraction_seeds : (List.range' 1024 6).all (fun t =>
    decide (primAt (2*(5*t/6)) < primAt t^2))=true := by decide +kernel

def contraction_band : Between Contracted 1024 65536 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro low hi
    by_cases small : t < 1030
    · have inside : t∈List.range' 1024 6 := List.mem_range'.mpr ⟨t-1024,by omega,by omega⟩
      have seed := of_decide_eq_true (List.all_eq_true.mp contraction_seeds t inside)
      rwa [prim_true _ (by omega),prim_true _ (by omega)] at seed
    · have prior := ih (t-6) (by omega) (by omega) (by omega)
      have step := six_more (t-6) prior (prime_index_bounds _ (by omega) (by omega))
      simpa only [show t-6+6=t by omega] using step

set_option maxRecDepth 30000 in
def first_row (t : ℕ) (cross : 2^972 < initialProduct (t+1)) : 126 ≤ t := by
  have last : initialProduct 126 ≤ 2^972 := by
    rw [←prim_true _ (by decide)]
    decide +kernel
  by_contra! tooSmall
  have low := initial_mono.monotone (show t+1 ≤ 126 by omega)
  omega

end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs

def ExcessBudget (t : ℕ) := ∃ b s E : ℕ, b ≤ 23 ∧ (indexedPrime t).log2+1 ≤ b ∧
  s ≤ 2047 ∧ (indexedPrime t).sqrt ≤ s ∧
  256*revenue b (primesTo s) ≤ E*256^(primesTo s).length ∧
  16*t^3*(3*E+256) ≤ 256*2^(t/18)

private def poly_band {lo hi Y b s E : ℕ} (top : indexedPrime hi ≤ Y)
    (bc : b ≤ 23) (yb : Y.log2+1 ≤ b) (sc : s ≤ 2047) (ys : Y.sqrt ≤ s)
    (fee : 256*revenue b (primesTo s) ≤ E*256^(primesTo s).length)
    (power : 16*hi^3*(3*E+256) ≤ 256*2^(lo/18)) : Between ExcessBudget lo hi := by
  intro t hl ht
  have maxY := (index_prime_mono.monotone ht.le).trans top
  have le : (indexedPrime t).log2 ≤ Y.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) maxY
  refine ⟨b,s,E,bc,by omega,sc,(Nat.sqrt_le_sqrt maxY).trans ys,fee,?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left ht.le 3))).trans
    (power.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hl))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
def excess_budgets : Between ExcessBudget 1024 65536 := by
  have b0 := poly_band (lo:=1024) (hi:=2109) (Y:=18427) (b:=15) (s:=135) (E:=40952710) (by rw [show indexedPrime 2109=primeNum 2109 from early_index _ (by decide)]; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b1 := poly_band (lo:=2109) (hi:=52425) (Y:=1048561) (b:=20) (s:=1023) (E:=171854875416643471869) (prime_ceiling _ 1048561 20 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b2 := poly_band (lo:=52425) (hi:=65536) (Y:=1376320) (b:=21) (s:=1173) (E:=95775320143191665903381) (prime_ceiling _ 1376320 21 (by decide) (by decide +kernel) (by decide)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact between_join b0 (between_join b1 b2)
end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs Finset

private def block_ratio (m : ℕ) : evenBlock m ≤ oddBlock m*indexedPrime (2*m) := by
  induction m with
  | zero => simpa [evenBlock,oddBlock] using (Nat.prime_nth_prime 0).one_lt.le
  | succ m ih =>
    have last := index_prime_mono.monotone (show 2*m+1 ≤ 2*(m+1) by omega)
    simpa only [evenBlock,oddBlock,Finset.prod_range_succ] using Nat.mul_le_mul ih last

private def square_exp (t : ℕ) (ht : 5 ≤ t) : t^2 < 2^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    have sq : 3*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
    nlinarith only [sq,ih,ht]

private def bit_size (t m : ℕ) (large : 1024 ≤ t) (positive : 0 < m) (maxm : m ≤ t)
    (small : indexedPrime (2*t+9) < t^2) : (oddBlock m).log2+1 ≤ t^2 := by
  have product : oddBlock m ≤ (t^2)^m := calc
    _ ≤ ∏ _j∈range m,t^2 := Finset.prod_le_prod' (fun j h =>
      (index_prime_mono.monotone (show 2*j ≤ 2*t+9 by have := mem_range.mp h; omega)).trans small.le)
    _ = _ := by simp
  have strict := product.trans_lt (Nat.pow_lt_pow_left (square_exp t (by omega)) positive.ne')
  rw [←pow_mul] at strict
  have full := strict.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t maxm))
  have pos : 0 < oddBlock m := Finset.prod_pos (fun j _ => (Nat.prime_nth_prime (2*j)).pos)
  have bound := (Nat.log_lt_iff_lt_pow (by decide : 1<(2:ℕ)) pos.ne').mpr full
  rw [Nat.log2_eq_log_two,pow_two]
  omega

private def growth_margin (t E : ℕ)
    (room : 16*t^3*(3*E+256) ≤ 256*2^(t/18)) :
    4*t^3*(3^(t+1)*E+256) ≤ 256*4^(5*t/6) := by
  have adv := base_advantage t
  have pos : 1 ≤ 3^t := Nat.one_le_pow _ _ (by decide)
  have head : 3^(t+1)*E+256 ≤ (3*E+256)*3^t := by
    rw [pow_succ]
    nlinarith only [pos]
  have h₁ := Nat.mul_le_mul_left (16*t^3) head
  have h₂ := Nat.mul_le_mul_right (3^t) room
  have h₃ := Nat.mul_le_mul_left 256 adv
  rw [pow_succ 4 (5*t/6)] at h₃
  nlinarith only [h₁,h₂,h₃]

private def number_bound (t m A C E : ℕ) (bits : A.log2+1 ≤ t^2) (ratio : C ≤ A*t^2)
    (slack : 4*t^3*(3^(t+1)*E+256) ≤ 256*4^m) :
    16*(A.log2+1)^2*C*(3^(t+1)*E+256)^2 ≤ A*16^m*256^2 := by
  let V:=3^(t+1)*E+256
  change 16*(A.log2+1)^2*C*V^2 ≤ A*16^m*256^2
  change 4*t^3*V ≤ 256*4^m at slack
  calc
    _ ≤ 16*(t^2)^2*(A*t^2)*V^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left bits 2)) ratio)
    _ = A*(4*t^3*V)^2 := by ring
    _ ≤ A*(256*4^m)^2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left slack 2)
    _ = _ := by
      rw [mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul]
      ring

def late_rows : Between IndexRow 1024 65536 := by
  intro t lo hi
  let m:=5*t/6
  have pos : 0 < m := by dsimp [m]; omega
  have fits : m ≤ t := by dsimp [m]; omega
  have prime := prime_index_bounds t lo hi
  obtain ⟨b,s,E,bc,yc,sc,ys,fee,room⟩ := excess_budgets t lo hi
  have ratio := (block_ratio m).trans (Nat.mul_le_mul_left _ ((index_prime_mono.monotone
    (show 2*m ≤ 2*t+9 by omega)).trans prime.2.le))
  have cost := number_bound t m _ _ E (bit_size t m lo pos fits prime.2) ratio (growth_margin t E room)
  apply row_from_cost t m b s E pos _ bc yc sc ys fee cost
  rw [blocks_product]
  exact contraction_band t lo hi

end DivisorCertificate
end

section
namespace DivisorPairs
open Finset Real

private def dyadic_weight (p y : ℕ) (hp : 2 ≤ p) (hy : 1 < y) :
    1+(Nat.log 2 p:ℝ)/(Nat.log 2 y+1:ℝ) ≤ (p:ℝ)^(log 3/log y) := by
  let a := Nat.log 2 p
  let b := Nat.log 2 y+1
  have pr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have yr : (1:ℝ) < y := by exact_mod_cast hy
  have a0 := Nat.cast_nonneg a (α:=ℝ)
  have b0 : (0:ℝ) < b := by dsimp [b]; positivity
  have ly := Real.log_pos yr
  have l3 : (1:ℝ) ≤ log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
  have lp0 : 0 ≤ log (p:ℝ) := Real.log_nonneg (by linarith)
  have apow : (2:ℝ)^a ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 (show p ≠ 0 by omega)
  have bpow : (y:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) y).le
  have al := Real.log_le_log (by positivity : 0<(2:ℝ)^a) apow
  have bl := Real.log_le_log (by linarith : (0:ℝ)<y) bpow
  rw [Real.log_pow] at al bl
  have w1 := mul_le_mul_of_nonneg_left bl a0
  have w2 := mul_le_mul_of_nonneg_left al b0.le
  have w3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg b0.le lp0)
  have comp : (a:ℝ)/b ≤ log p*(log 3/log y) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ b0 ly).mpr
    nlinarith only [w1,w2,w3]
  have val := Real.add_one_le_exp (log p*(log 3/log y))
  rw [←Real.rpow_def_of_pos (by linarith : (0:ℝ)<p)] at val
  change 1+(a:ℝ)/(Nat.log 2 y+1:ℝ) ≤ _
  simpa only [b,Nat.cast_add,Nat.cast_one] using
    (show 1+(a:ℝ)/b ≤ (p:ℝ)^(log 3/log y) by linarith only [val,comp])

private def extend_gain (a b : ℕ) (ha : 1 ≤ a) (hb : 0 < b) (B : ℝ)
    (finite : ∀ j : ℕ, j ≤ b → 2*(j:ℝ)+3 ≤ 3*B*(1+(a:ℝ)/b)^j) (j : ℕ) :
    2*(j:ℝ)+3 ≤ 3*B*(1+(a:ℝ)/b)^j := by
  induction j with
  | zero => exact finite 0 (Nat.zero_le _)
  | succ j ih =>
    by_cases sm : j+1 ≤ b
    · exact finite _ sm
    have bj : (b:ℝ) ≤ j := by exact_mod_cast (show b ≤ j by omega)
    have be : (0:ℝ) < b := by exact_mod_cast hb
    have ae : (1:ℝ) ≤ a := by exact_mod_cast ha
    have g := mul_le_mul_of_nonneg_left ae (show 0 ≤ 2*(j:ℝ)+3 by positivity)
    have step : 2 ≤ (2*(j:ℝ)+3)*((a:ℝ)/b) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ be).mpr
      nlinarith only [bj,g]
    have mult := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+(a:ℝ)/b by positivity)
    rw [pow_succ]
    push_cast
    nlinarith only [mult,step]

def certified_envelope (k y : ℕ) (hk : k ≠ 0) (hy : 1 < y) (B : ℕ→ℚ)
    (finite : ∀ p ∈ Nat.primesLE y.sqrt, 1 ≤ B p ∧
      ∀ j : ℕ, j ≤ Nat.log 2 y+1 →
      2*(j:ℚ)+3 ≤ 3*B p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 y+1:ℚ))^j)
    (cap : k ≤ (∏ p∈(range y).filter Nat.Prime,p)*y) :
    ((k*k).divisors.card:ℚ) ≤ 3^(((range y).filter Nat.Prime).card+1)*
      (∏ p∈Nat.primesLE y.sqrt,B p) := by
  have cert (p : ℕ) (hp : p.Prime) (small : p*p≤y) := finite p (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr small,hp⟩)
  have E := euler_envelope k y hk hy (fun p => (B p:ℝ))
    (fun p hp hx => by exact_mod_cast (cert p hp hx).1)
    (fun p hp hx j => by
      have slope := dyadic_weight p y hp.two_le hy
      have r := extend_gain (Nat.log 2 p) (Nat.log 2 y+1) (Nat.log_pos (by decide) hp.two_le)
        (Nat.zero_lt_succ _) (B p)
        (fun e h => by
          have lift := (Rat.cast_le (K:=ℝ)).mpr ((cert p hp hx).2 e h)
          push_cast at lift ⊢
          exact lift) j
      have nonneg : (0:ℝ) ≤ 3*(B p:ℝ) := by
        have bb : (1:ℝ) ≤ B p := by exact_mod_cast (cert p hp hx).1
        linarith
      have mon := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity : 0 ≤ 1+(Nat.log 2 p:ℝ)/(Nat.log 2 y+1:ℝ)) slope j) nonneg
      exact (by simpa only [Nat.cast_add,Nat.cast_one] using r : 2*(j:ℝ)+3 ≤ _).trans mon) cap
  rw [under_sqrt y hy] at E
  exact_mod_cast E

end DivisorPairs
end

section
open OMA.S_oeis_a141406
namespace DivisorPairs

def centered_nonsquare (B : ℕ) (nonsq : ∀ d : ℕ, d*d ≠ B) :
    2*S1 B = ∑ d∈B.divisors, min d (B/d) := by
  let f (d : ℕ) := if d*d<B then d else 0
  have cut : S1 B=∑ d∈B.divisors,f d := by simp only [S1,Finset.sum_filter,f]
  have symm : (∑ d∈B.divisors,f (B/d))=∑ d∈B.divisors,f d := Nat.sum_div_divisors _ _
  calc 2*S1 B = (∑ d∈B.divisors,f d)+(∑ d∈B.divisors,f (B/d)) := by rw [cut,symm]; omega
       _ = ∑ d∈B.divisors, (f d+f (B/d)) := Finset.sum_add_distrib.symm
       _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        let e := B/d
        have eq : e*d=B := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
        have dp := Nat.pos_of_mem_divisors hd
        have ep : 0<e := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        change f d+f e = min d e
        rcases lt_trichotomy d e with lt|same|gt
        · have low : d*d<B := eq ▸ Nat.mul_lt_mul_of_pos_right lt dp
          have high : B≤e*e := eq ▸ Nat.mul_le_mul_left e lt.le
          simp only [f,if_pos low,if_neg high.not_gt,add_zero,min_eq_left lt.le]
        · exact False.elim (nonsq d (by simpa [←same] using eq))
        · have low : e*e<B := eq ▸ Nat.mul_lt_mul_of_pos_left gt ep
          have high : B≤d*d := eq ▸ Nat.mul_le_mul_right d gt.le
          simp only [f,if_pos low,if_neg high.not_gt,zero_add,min_eq_right gt.le]

def collision_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (inc : ∀ x∈s, f x∈t) :
    s.card^2 ≤ t.card * ((s ×ˢ s).filter (fun z => f z.1=f z.2)).card := by
  classical
  let pairs := (s ×ˢ s).filter (fun z => f z.1=f z.2)
  let fiber (b : β) := s.filter (fun x => f x=b)
  have count : s.card=∑ b∈t,(fiber b).card := Finset.card_eq_sum_card_fiberwise inc
  have mem {z : α×α} (hz : z∈pairs) : z.1∈s := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have counts : pairs.card=∑ b∈t,(fiber b).card^2 := by
    rw [Finset.card_eq_sum_card_fiberwise (t:=t) (f:=fun z : α×α => f z.1) (fun z h => inc z.1 (mem h))]
    apply Finset.sum_congr rfl
    intro b _
    have eq : pairs.filter (fun z => f z.1=b)=fiber b ×ˢ fiber b := by
      ext z
      simp only [pairs,fiber,Finset.mem_product,Finset.mem_filter]
      grind
    rw [eq,Finset.card_product,pow_two]
  change s.card^2 ≤ t.card*pairs.card
  rw [count,counts]
  exact sq_sum_le_card_mul_sum_sq

private def bin_bound {a b : ℕ} (hb : 0<b) (eq : Nat.log 2 a=Nat.log 2 b) : a≤2*b := by
  have ab := Nat.lt_pow_succ_log_self (by decide : 1<2) a
  rw [eq,pow_succ] at ab
  have bp := Nat.pow_log_le_self 2 hb.ne'
  omega

def paired_lower {α : Type*} [DecidableEq α] (s : Finset α) (a c : α → ℕ)
    (A C : ℕ) (ap : 0<A) (cp : 0<C) (cop : A.Coprime C) (nonsq : ∀ d : ℕ, d*d≠A*C)
    (adiv : ∀ i∈s,a i∣A) (cdiv : ∀ i∈s,c i∣C)
    (injA : Set.InjOn a ↑s) (injC : Set.InjOn c ↑s)
    (le : ∀ i∈s,a i ≤ c i) (slope : ∀ i∈s,c i*A ≤ a i*C) :
    A*s.card^2 ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  classical
  let hb := Nat.log 2 A+1
  let f (i : α) := Nat.log 2 (a i)
  let pairs := (s ×ˢ s).filter (fun z => f z.1=f z.2)
  let v (z : α × α) := a z.1*(C / c z.2)
  let w (d : ℕ) := min d (A*C/d)
  have coll : s.card^2 ≤ hb*pairs.card := by
    have := collision_count s (Finset.range hb) f (fun i h => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_dvd ap (adiv i h)))))
    simpa only [Finset.card_range] using this
  have parts {z : α×α} (h : z∈pairs) : z.1∈s ∧ z.2∈s := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have apos {i : α} (h : i∈s) := Nat.pos_of_dvd_of_pos (adiv i h) ap
  have cpos {i : α} (h : i∈s) := Nat.pos_of_dvd_of_pos (cdiv i h) cp
  have gcdA {z : α×α} (h : z∈pairs) : (v z).gcd A = a z.1 := by
    obtain ⟨hx,hy⟩ := parts h
    have g := (cop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd (cdiv _ hy))).gcd_mul_right_cancel (a z.1)
    exact g.trans (Nat.gcd_eq_left (adiv _ hx))
  have inj : Set.InjOn v ↑pairs := by
    intro z hz t ht same
    have ae := (gcdA hz).symm.trans ((congrArg (fun n => n.gcd A) same).trans (gcdA ht))
    have ze := injA (parts hz).1 (parts ht).1 ae
    change a z.1*(C / c z.2)=a t.1*(C / c t.2) at same
    rw [ae] at same
    have de := Nat.mul_left_cancel (apos (parts ht).1) same
    have ce := (Nat.div_div_self (cdiv _ (parts hz).2) cp.ne').symm.trans
      ((congrArg (fun n => C/n) de).trans (Nat.div_div_self (cdiv _ (parts ht).2) cp.ne'))
    exact Prod.ext ze (injC (parts hz).2 (parts ht).2 ce)
  have belongs : pairs.image v ⊆ (A*C).divisors := by
    rintro d hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy⟩ := parts hz
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (adiv _ hx) (Nat.div_dvd_of_dvd (cdiv _ hy)),(Nat.mul_pos ap cp).ne'⟩
  have lower {z : α×α} (hz : z∈pairs) : A≤2*w (v z) := by
    obtain ⟨hx,hy⟩ := parts hz
    have cell := (Finset.mem_filter.mp hz).2
    have xy := bin_bound (apos hy) cell
    have yx := bin_bound (apos hx) cell.symm
    let l := A/a z.1
    let r := C/c z.2
    have ll : a z.1*l=A := Nat.mul_div_cancel' (adiv _ hx)
    have rr : c z.2*r=C := Nat.mul_div_cancel' (cdiv _ hy)
    have mid : A ≤ a z.2*r := by
      apply Nat.le_of_mul_le_mul_left _ (cpos hy)
      calc c z.2*A ≤ a z.2*C := slope _ hy
           _ = c z.2*(a z.2*r) := by rw [←rr]; ring
    have vl : A≤2*v z := by
      calc A ≤ a z.2*r := mid
           _ ≤ (2*a z.1)*r := Nat.mul_le_mul_right _ yx
           _ = 2*v z := by dsimp [v,r]; ring
    have ma : A*C=(l*c z.2)*v z := by
      change A*C = (l*c z.2)*(a z.1*r)
      calc A*C = (a z.1*l)*(c z.2*r) := congrArg₂ (·*·) ll.symm rr.symm
           _ = _ := by ring
    have vp : 0 < v z := Nat.mul_pos (apos hx) (Nat.pos_of_mul_pos_left (rr ▸ cp))
    have comp : A*C/v z=l*c z.2 := by rw [ma,Nat.mul_div_cancel _ vp]
    have vr : A ≤ 2*(A*C/v z) := by
      rw [comp,←ll]
      have ac : a z.1≤2*c z.2 := xy.trans (Nat.mul_le_mul_left 2 (le _ hy))
      calc a z.1*l ≤ (2*c z.2)*l := Nat.mul_le_mul_right _ ac
           _ = _ := by ring
    dsimp only [w]
    rcases le_total (v z) (A*C/v z) with lt|lt
    · simpa only [min_eq_left lt] using vl
    · simpa only [min_eq_right lt] using vr
  have injection_sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) belongs (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj] at injection_sum
  have mass : A*pairs.card ≤ 2*(∑ d∈(A*C).divisors,w d) := calc
    A*pairs.card = ∑ _∈pairs, A := by simp [Nat.mul_comm]
    _ ≤ ∑ z∈pairs, 2*w (v z) := Finset.sum_le_sum (fun _ h => lower h)
    _ = 2*(∑ z∈pairs, w (v z)) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 2 injection_sum
  change A*pairs.card ≤ 2*(∑ d∈(A*C).divisors,min d (A*C/d)) at mass
  rw [←centered_nonsquare (A*C) nonsq] at mass
  change A*s.card^2 ≤ 4*hb*S1 (A*C)
  calc A*s.card^2 ≤ A*(hb*pairs.card) := Nat.mul_le_mul_left A coll
       _ = hb*(A*pairs.card) := by ring
       _ ≤ hb*(2*(2*S1 (A*C))) := Nat.mul_le_mul_left hb mass
       _ = _ := by ring
end DivisorPairs
end

section
open OMA.S_oeis_a141406
namespace DivisorPairs

def dominate_from_base (k B : ℕ) (hk : 0<k) (bp : 0<B) (sm : B<k*k)
    (norm : B*((k*k).divisors.card+1)^2 ≤ (S1 B)^2) :
    ∃ t : ℕ, 1≤t ∧ t<k*k ∧ S2 (k*k)≤S1 t := by
  let q := (((k*k-1)/B).sqrt)
  let T := (k*k).divisors.card+1
  have qpos : 0<q := Nat.sqrt_pos.mpr ((Nat.le_div_iff_mul_le bp).2 (by simpa using (show B≤k*k-1 by omega)))
  have lower : q*q*B ≤ k*k-1 := (Nat.le_div_iff_mul_le bp).1 (Nat.sqrt_le _)
  have jump : k*k-1 < ((q+1)*(q+1))*B := (Nat.div_lt_iff_lt_mul bp).1 (Nat.lt_succ_sqrt _)
  have cap : k*k ≤ (2*q)*(2*q)*B :=
    (show k*k ≤ ((q+1)*(q+1))*B by omega).trans (Nat.mul_le_mul_right B (Nat.mul_self_le_mul_self (by omega)))
  have norm' : B*(T*T) ≤ (S1 B)*(S1 B) := by simpa only [sq,T] using norm
  have sqbound : (k*T)*(k*T) ≤ (2*q*S1 B)*(2*q*S1 B) := by
    calc (k*T)*(k*T) = (k*k)*(T*T) := by ring
         _ ≤ ((2*q)*(2*q)*B)*(T*T) := Nat.mul_le_mul_right _ cap
         _ = ((2*q)*(2*q))*(B*(T*T)) := by ring
         _ ≤ ((2*q)*(2*q))*((S1 B)*(S1 B)) := Nat.mul_le_mul_left _ norm'
         _ = _ := by ring
  have upper := (DivBank.square_upper k hk).trans (Nat.mul_self_le_mul_self_iff.mp sqbound)
  have linear : S2 (k*k) ≤ q*S1 B := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using upper) (by decide : 0<2)
  exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qpos qpos) bp,by omega,linear.trans (DivBank.scale_lower q B qpos bp)⟩

def normal_from_pairs (A C h n t v : ℕ) (hh : 0<h)
    (mass : A*n ≤ 4*h*v) (count : 16*h^2*C*t^2 ≤ A*n^2) :
    (A*C)*t^2 ≤ v^2 := by
  have d := Nat.mul_le_mul_left A count
  have first := Nat.mul_self_le_mul_self mass
  have e : (16*h^2)*((A*C)*t^2) ≤ (16*h^2)*v^2 := calc
    _ = A*(16*h^2*C*t^2) := by ring
    _ ≤ A*(A*n^2) := d
    _ = (A*n)*(A*n) := by ring
    _ ≤ (4*h*v)*(4*h*v) := first
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left e (by positivity)
end DivisorPairs
end

section
open OMA.S_oeis_a141406
namespace DivisorPairs

private def subset_product_inj {s : Finset ℕ} {p : ℕ→ℕ} (hp : ∀ i, (p i).Prime)
    (pi : Function.Injective p) :
    Set.InjOn (fun u : Finset ℕ => ∏ i∈u, p i) ↑s.powerset := by
  have mem (i : ℕ) (t : Finset ℕ) : p i∣∏ j∈t,p j ↔ i∈t := by
    rw [(Nat.prime_iff.mp (hp i)).dvd_finsetProd_iff]
    constructor
    · rintro ⟨j,hj,d⟩
      exact pi ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).mp d) ▸ hj
    · intro hi
      exact ⟨i,hi,dvd_refl _⟩
  intro u _ v _ eq
  change (∏ i∈u,p i)=(∏ i∈v,p i) at eq
  ext i
  rw [←mem i u,←mem i v,eq]

private def prime_product_squarefree (s : Finset ℕ) (p : ℕ→ℕ) (hp : ∀ i, (p i).Prime)
    (pi : Function.Injective p) : Squarefree (∏ i∈s,p i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp i) (hp j)).mpr (fun eq => ne (pi eq)))
  · exact fun i _ => (Nat.prime_iff.mp (hp i)).squarefree

def prime_blocks (s : Finset ℕ) (nonempty : s.Nonempty) (p q : ℕ→ℕ)
    (pp : ∀ i, (p i).Prime) (qp : ∀ i, (q i).Prime)
    (pi : Function.Injective p) (qi : Function.Injective q)
    (disj : ∀ i∈s,∀ j∈s,p i≠q j) (order : ∀ i∈s,p i≤q i) :
    let A := ∏ i∈s,p i
    let C := ∏ i∈s,q i
    A*4^s.card ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  let a (u : Finset ℕ) := ∏ i∈u,p i
  let c (u : Finset ℕ) := ∏ i∈u,q i
  let A := a s
  let C := c s
  have ha : 0<A := Finset.prod_pos (fun i _ => (pp i).pos)
  have hc : 0<C := Finset.prod_pos (fun i _ => (qp i).pos)
  have cop : A.Coprime C := Nat.coprime_prod_left_iff.mpr (fun i hi =>
    Nat.coprime_prod_right_iff.mpr (fun j hj => (Nat.coprime_primes (pp i) (qp j)).mpr (disj i hi j hj)))
  have sq : Squarefree (A*C) := squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp cop,
    prime_product_squarefree s p pp pi,prime_product_squarefree s q qp qi⟩
  have nonsq (d : ℕ) : d*d≠A*C := by
    intro eq
    have one : d=1 := Nat.isUnit_iff.mp (sq d (dvd_of_eq eq))
    obtain ⟨i,hi⟩ := nonempty
    have dv : p i∣A*C := (Finset.dvd_prod_of_mem p hi).trans (dvd_mul_right A C)
    rw [←eq,one,one_mul] at dv
    exact (pp i).not_dvd_one dv
  have small {u : Finset ℕ} (hu : u⊆s) : a u≤c u := Finset.prod_le_prod' (fun i hi => order i (hu hi))
  have slope (u : Finset ℕ) (h : u∈s.powerset) : c u*A ≤ a u*C := by
    have sub := Finset.mem_powerset.mp h
    have ab : a (s\u)*a u=A := Finset.prod_sdiff sub
    have cb : c (s\u)*c u=C := Finset.prod_sdiff sub
    have bound := Nat.mul_le_mul_left (a u*c u) (small (show s\u⊆s from Finset.sdiff_subset))
    rw [←ab,←cb]
    nlinarith only [bound]
  have lower := paired_lower s.powerset a c A C ha hc cop nonsq
    (fun u h => Finset.prod_dvd_prod_of_subset u s p (Finset.mem_powerset.mp h))
    (fun u h => Finset.prod_dvd_prod_of_subset u s q (Finset.mem_powerset.mp h))
    (subset_product_inj pp pi) (subset_product_inj qp qi) (fun _ h => small (Finset.mem_powerset.mp h)) slope
  change A*4^s.card ≤ 4*(Nat.log 2 A+1)*S1 (A*C)
  have pow : (2^s.card : ℕ)^2 = 4^s.card := by
    rw [←pow_mul,show s.card*2=2*s.card by omega,pow_mul]
    rfl
  simpa only [Finset.card_powerset,pow] using lower

def alternating_prime_lower (m : ℕ) (hm : 0 < m) :
    let A := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i)
    let C := ∏ i∈Finset.range m, Nat.nth Nat.Prime (2*i+1)
    A*4^m ≤ 4*(Nat.log 2 A+1)*S1 (A*C) := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lower := prime_blocks (Finset.range m) ⟨0,Finset.mem_range.mpr hm⟩
    (fun i => p (2*i)) (fun i => p (2*i+1))
    (fun _ => Nat.prime_nth_prime _) (fun _ => Nat.prime_nth_prime _)
    (fun _ _ h => by have := mono.injective h; omega) (fun _ _ h => by have := mono.injective h; omega)
    (fun i _ j _ h => by have := mono.injective h; omega) (fun i _ => mono.monotone (by omega))
  simpa only [Finset.card_range] using lower
end DivisorPairs
end

section
namespace DivisorPairs
open Finset OMA.S_oeis_a141406

def prime_pair_witness (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (small : oddBlock m*evenBlock m < k*k)
    (weight : 16*(Nat.log 2 (oddBlock m)+1)^2*evenBlock m*((k*k).divisors.card+1)^2 ≤ oddBlock m*16^m) :
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t := by
  have ap : 0 < oddBlock m := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i)).pos)
  have cp : 0 < evenBlock m := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i+1)).pos)
  apply dominate_from_base k _ hk (Nat.mul_pos ap cp) small
  apply normal_from_pairs (oddBlock m) (evenBlock m) (Nat.log 2 (oddBlock m)+1) (4^m) _ _
    (Nat.zero_lt_succ _) (alternating_prime_lower m hm)
  have powers : (4^m : ℕ)^2=16^m := by
    rw [←pow_mul,show m*2=2*m by omega,pow_mul]
    rfl
  rwa [powers]

/-- The comparison in the unbounded primorial range requires no certificate. -/
def unbounded_record_witness (k : ℕ) (bound : initialProduct 65536 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t := by
  have hk := (initial_pos _).trans_le bound
  obtain ⟨t,lo,hi⟩ := indexed_cutoff k hk
  have ht : 65536 ≤ t := by
    by_contra! small
    exact (hi.trans_le (initial_mono.monotone small)).not_ge bound
  have row := tail_comparison k t ht lo hi
  exact prime_pair_witness k (5*t/6) hk (by omega) row.1 row.2

def finite_pair_witness (k t m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (lo : initialProduct t ≤ k) (hi : k < initialProduct (t+1))
    (base : oddBlock m*evenBlock m < initialProduct t^2) (B : ℕ→ℚ)
    (table : ∀ p ∈ Nat.primesLE (indexedPrime t).sqrt, 1 ≤ B p ∧
      ∀ j : ℕ, j ≤ Nat.log 2 (indexedPrime t)+1 →
        2*(j:ℚ)+3 ≤ 3*B p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 (indexedPrime t)+1:ℚ))^j)
    (comparison : (16:ℚ)*(Nat.log 2 (oddBlock m)+1:ℚ)^2*(evenBlock m:ℚ)*
      (3^(t+1)*(∏ p∈Nat.primesLE (indexedPrime t).sqrt,B p)+1)^2 ≤ (oddBlock m:ℚ)*16^m) :
    ∃ u : ℕ, 1 ≤ u ∧ u < k*k ∧ S2 (k*k) ≤ S1 u := by
  have card := certified_envelope k (indexedPrime t) hk.ne' (Nat.prime_nth_prime t).one_lt B table (by
    rw [primorial_as_product,←initial_succ]
    exact hi.le)
  rw [primorial_as_count] at card
  have scale := pow_le_pow_left₀ (show (0:ℚ) ≤ ((k*k).divisors.card:ℚ)+1 by positivity)
    (add_le_add_left card 1) 2
  have mass := mul_le_mul_of_nonneg_left scale
    (show 0 ≤ (16:ℚ)*(Nat.log 2 (oddBlock m)+1:ℚ)^2*(evenBlock m:ℚ) by positivity)
  apply prime_pair_witness k m hk hm (base.trans_le (by simpa only [pow_two] using Nat.mul_le_mul lo lo))
  exact_mod_cast (mass.trans comparison)

end DivisorPairs
end

section
open OMA.S_oeis_a141406
namespace DivisorPairs
-- The bounded-divisor enumeration and record comparison follow the merged
-- reduction oeis-a141406.R1.H2.R2.
private def strict_le_inclusive (n : ℕ) : S1 n ≤ S2 n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdiv, hlt⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdiv, hlt.le⟩
  · intros
    omega

private def sums_eq_of_not_square {n : ℕ} (h : ¬ ∃ k : ℕ, k * k = n) :
    S2 n = S1 n := by
  unfold S1 S2
  congr 1
  ext d
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => ⟨fun hle => lt_of_le_of_ne hle (fun heq => h ⟨d, heq⟩), LT.lt.le⟩)

private def bounded_sum_eq {n : ℕ} (hn : 0 < n) (hmax : n ≤ 3780)
    (cut : ℕ → Prop) [DecidablePred cut] (hcut : ∀ d, cut d → d * d ≤ n) :
    ((List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))).sum =
      ∑ d ∈ n.divisors.filter cut, d := by
  let ds := (List.range' 1 61).filter (fun d => decide (d ∣ n ∧ cut d))
  have hnodup : ds.Nodup := List.Nodup.filter _ List.nodup_range'
  let fs : Finset ℕ := ⟨(ds : Multiset ℕ), Multiset.coe_nodup.mpr hnodup⟩
  have hset : fs = n.divisors.filter cut := by
    ext d
    simp only [fs, ds, Finset.mem_mk, Multiset.mem_coe, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv, hc⟩
      exact ⟨⟨hdiv, hn.ne'⟩, hc⟩
    · rintro ⟨⟨hdiv, _⟩, hc⟩
      have hlt : d < 62 := by
        by_contra! h
        have hprod : 62 * 62 ≤ d * d := Nat.mul_le_mul h h
        exact (by decide : ¬ 62 * 62 ≤ (3780 : ℕ)) (hprod.trans ((hcut d hc).trans hmax))
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hn, hlt⟩, hdiv, hc⟩
  rw [← hset]
  change ds.sum = ((ds : Multiset ℕ).map id).sum
  simp


set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private def initial_records :
    (¬ P 3600 ∧ Q 3600) ∧
    (∀ n : ℕ, 3600 < n → n < 3780 → ¬ P n ∧ ¬ Q n) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ 3780 → S2 m ≤ S1 3780) ∧ P 3780 ∧ Q 3780 := by
  let strict (n : ℕ) := ((List.range' 1 61).filter (fun d => decide (d∣n ∧ d*d < n))).sum
  let incl (n : ℕ) := ((List.range' 1 61).filter (fun d => decide (d∣n ∧ d*d ≤ n))).sum
  have seq (n : ℕ) (hn : 0 < n) (hm : n ≤ 3780) : strict n=S1 n :=
    bounded_sum_eq hn hm _ (fun _ h => h.le)
  have ieq (n : ℕ) (hn : 0 < n) (hm : n ≤ 3780) : incl n=S2 n :=
    bounded_sum_eq hn hm _ (fun _ h => h)
  have s0 : S1 3360=479 := by rw [←seq 3360 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have s1 : S1 3600=427 := by rw [←seq 3600 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have i1 : S2 3600=487 := by rw [←ieq 3600 (by decide) (by decide)]; dsimp only [incl]; decide +kernel
  have s2 : S1 3780=504 := by rw [←seq 3780 (by decide) (by decide)]; dsimp only [strict]; decide +kernel
  have i2 : S2 3780=504 := by rw [←ieq 3780 (by decide) (by decide)]; dsimp only [incl]; decide +kernel
  let test (m : ℕ) := decide (incl m < 504 ∧ (3600 ≤ m ∨ incl m < 487) ∧
    (m ≤ 3600 ∨ (strict m ≤ 479 ∧ incl m ≤ 487)))
  have checks (b : ℕ) (small : b < 20) :
      ((List.range 189).all (fun j => test (189*b+j)))=true := by
    interval_cases b <;> (dsimp only [test,strict,incl]; decide +kernel)
  have flags (m : ℕ) (hm : 1 ≤ m) (lt : m < 3780) : S2 m < 504 ∧
      (3600 ≤ m ∨ S2 m < 487) ∧ (m ≤ 3600 ∨ (S1 m ≤ 479 ∧ S2 m ≤ 487)) := by
    have hb := checks (m/189) (by omega)
    have hc := List.all_eq_true.mp hb (m%189) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [show 189*(m/189)+m%189=m by omega] at hc
    have h := of_decide_eq_true hc
    simpa only [seq m hm lt.le,ieq m hm lt.le] using h
  constructor
  · constructor
    · intro h
      have less := h 3360 (by decide) (by decide)
      omega
    · intro m hm lt
      have v := (flags m hm (by omega)).2.1
      omega
  refine ⟨?_,?_,?_,?_⟩
  · intro n large lt
    have b := (flags n (by omega) lt).2.2
    constructor
    · intro h
      have past := h 3360 (by decide) (by omega)
      omega
    · intro h
      have past := h 3600 (by decide) large
      omega
  · intro m hm le
    by_cases eq : m=3780
    · simpa only [eq,s2,i2] using (show (504 : ℕ) ≤ 504 from le_rfl)
    · have b := (flags m hm (lt_of_le_of_ne le eq)).1
      omega
  · intro m hm lt
    exact (strict_le_inclusive m).trans_lt (by rw [s2]; exact (flags m hm lt).1)
  · intro m hm lt
    rw [i2]; exact (flags m hm lt).1

private def late_record_equivalence
    (dominate : ∀ k : ℕ, 3780 < k * k →
      ∃ t : ℕ, 1 ≤ t ∧ t < k * k ∧ S2 (k * k) ≤ S1 t)
    {n : ℕ} (hn : 3780 < n) : P n ↔ Q n := by
  constructor
  · intro hp m hm hmn
    have hcovered : ∃ t : ℕ, 1 ≤ t ∧ t < n ∧ S2 m ≤ S1 t := by
      by_cases hbase : m ≤ 3780
      · exact ⟨3780, by decide, hn, initial_records.2.2.1 m hm hbase⟩
      · by_cases hsq : ∃ k : ℕ, k * k = m
        · obtain ⟨k, rfl⟩ := hsq
          obtain ⟨t, ht, htm, hdom⟩ := dominate k (lt_of_not_ge hbase)
          exact ⟨t, ht, htm.trans hmn, hdom⟩
        · exact ⟨m, hm, hmn, (sums_eq_of_not_square hsq).le⟩
    obtain ⟨t, ht, htn, hdom⟩ := hcovered
    exact hdom.trans_lt ((hp t ht htn).trans_le (strict_le_inclusive n))
  · intro hq m hm hmn
    have hnotSquare : ¬ ∃ k : ℕ, k * k = n := by
      rintro ⟨k, rfl⟩
      obtain ⟨t, ht, htn, hdom⟩ := dominate k hn
      exact (hq t ht htn).not_ge (hdom.trans (strict_le_inclusive t))
    exact (strict_le_inclusive m).trans_lt ((hq m hm hmn).trans_le (sums_eq_of_not_square hnotSquare).le)


def records_from_roots (dom : ∀ k : ℕ, 62 ≤ k →
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t) :
    IsGreatest {n : ℕ | 1 ≤ n ∧ Xor (P n) (Q n)} 3600 := by
  constructor
  · exact ⟨by decide,Or.inr ⟨initial_records.1.2,initial_records.1.1⟩⟩
  · rintro n ⟨_,hx⟩
    by_contra! large
    by_cases edge : n < 3780
    · obtain ⟨hp,hq⟩ := initial_records.2.1 n large edge
      rcases hx with ⟨h,_⟩|⟨h,_⟩
      · exact hp h
      · exact hq h
    · have eq : P n ↔ Q n := by
        by_cases same : n=3780
        · subst n; exact ⟨fun _ => initial_records.2.2.2.2,fun _ => initial_records.2.2.2.1⟩
        · apply late_record_equivalence _ (by omega)
          intro k sq
          apply dom k
          by_contra! small
          have bound : k*k ≤ 61*61 := Nat.mul_self_le_mul_self (by omega)
          omega
      rcases hx with ⟨hp,hq⟩|⟨hq,hp⟩
      · exact hq (eq.mp hp)
      · exact hp (eq.mpr hq)
end DivisorPairs
end

section
namespace DivisorCertificate
open OMA.S_oeis_a141406 DivisorPairs

def full_record_proof
    (small : ∀ k : ℕ, 62 ≤ k → k ≤ 10000000 →
      ∃ B : ℕ, 1 ≤ B ∧ B < k*k ∧ S2 (k*k) ≤ S1 B)
    (early : Between IndexRow 126 1030) :
    IsGreatest {n : ℕ | 1 ≤ n ∧ Xor' (P n) (Q n)} 3600 := by
  apply records_from_roots
  intro k start
  have kp : 0 < k := by omega
  by_cases first : k ≤ 10000000
  · exact small k start first
  by_cases low : k < 2^88
  · exact profile_range_witness k (by omega) low
  by_cases mid : k < 2^972
  · obtain ⟨B,c,pos,fit,lb,ub⟩ := middle_range_witness k (by omega) mid
    let v:=B.sqrt+1
    let q:=k/v
    have vp : 0 < v := Nat.zero_lt_succ _
    have qp : 0 < q := (Nat.le_div_iff_mul_le vp).2 ((one_mul v).le.trans fit)
    have grid : q*v ≤ k := Nat.div_mul_le_self k v
    have cut : q*q*B < k*k := calc
      _ < q*q*(v*v) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt B) (Nat.mul_pos qp qp)
      _ = (q*v)*(q*v) := by ring
      _ ≤ _ := Nat.mul_self_le_mul_self grid
    exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qp qp) pos,cut,(ub.trans lb).trans (DivBank.scale_lower q B qp pos)⟩
  by_cases tail : initialProduct 65536 ≤ k
  · exact unbounded_record_witness k tail
  obtain ⟨t,lk,ku⟩ := indexed_cutoff k kp
  have bound : t < 65536 := by
    by_contra! bad
    exact tail ((initial_mono.monotone bad).trans lk)
  have firstT := first_row t ((le_of_not_gt mid).trans_lt ku)
  have row : IndexRow t := by
    by_cases base : t < 1030
    · exact early t firstT base
    · exact late_rows t (by omega) bound
  obtain ⟨m,B,mp,contract,localBound,cost⟩ := row
  exact finite_pair_witness k t m kp mp lk ku contract B localBound cost

end DivisorCertificate
end

section
namespace DivisorCertificate
open DivisorPairs Finset

def advanceRow (t : ℕ) := (0x7fbffefffbffefffbffefffbffefffbffefffbffdfff7ffdfff7ffbffefffbffdfff7ffbffefff7ffdfff7ffbffdfff7ffbffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffbffdffdffeffefff7ff7ff7ffbffbffbffbffdffbffbffbff7ff7ff7feffeffdffbff7feffdf : ℕ).testBit (t-126)
def nextM (t m : ℕ) := if advanceRow t then m+1 else m
def nextSide (a t m v : ℕ) := if advanceRow t then v*primeNum (2*m+a) else v

def runDirect (E L : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,_,_ => true
  | n+1,t,m,A,C,P => decide (0 < m ∧ A*C < P^2 ∧ A < 2^L ∧
      16*L^2*C*(3^(t+1)*E+256)^2  ≤  A*16^m*256^2) &&
      runDirect E L n (t+1) (nextM t m) (nextSide 0 t m A) (nextSide 1 t m C) (P*primeNum t)

def RowPrice (t E : ℕ) : Prop := ∃ b s : ℕ, b ≤ 23 ∧ (indexedPrime t).log2+1 ≤ b ∧
  s ≤ 2047 ∧ (indexedPrime t).sqrt ≤ s ∧ 256*revenue b (primesTo s) ≤ E*256^(primesTo s).length

def row_price_range (lo hi b s E : ℕ) (cap : hi-1 < 4675)
    (check : (let Y:=primeNum (hi-1); decide (b ≤ 23 ∧ Y.log2+1 ≤ b ∧ s ≤ 2047 ∧ Y.sqrt ≤ s ∧
      256*revenue b (primesTo s) ≤ E*256^(primesTo s).length))=true) : Between (fun t=>RowPrice t E) lo hi := by
  intro t _ high
  obtain ⟨bc,yb,sc,ys,fee⟩ := of_decide_eq_true check
  have top : indexedPrime t ≤ primeNum (hi-1) := (index_prime_mono.monotone (by omega : t ≤ hi-1)).trans_eq (early_index _ cap)
  have logle : (indexedPrime t).log2  ≤  (primeNum (hi-1)).log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) top
  exact ⟨b,s,bc,by omega,sc,(Nat.sqrt_le_sqrt top).trans ys,fee⟩

def next_blocks (t m A C : ℕ) (cap : 2*m+1 < 4675) (ao : A=oddBlock m) (ce : C=evenBlock m) :
    nextSide 0 t m A=oddBlock (nextM t m) ∧ nextSide 1 t m C=evenBlock (nextM t m) := by
  by_cases flag : advanceRow t=true
  · simp only [nextSide,nextM,flag,if_true,Nat.add_zero,ao,ce,oddBlock,evenBlock,prod_range_succ]
    rw [show indexedPrime (2*m)=primeNum (2*m) from early_index _ (by omega),
      show indexedPrime (2*m+1)=primeNum (2*m+1) from early_index _ cap]
    exact ⟨rfl,rfl⟩
  · simpa only [nextSide,nextM,if_neg flag] using And.intro ao ce

def run_direct_sound (E L n t m A C P : ℕ) (tc : t+n  ≤  2000) (mc : m+n  ≤  2000) (lp : L≠0)
    (ao : A=oddBlock m) (ce : C=evenBlock m) (pp : P=initialProduct t)
    (bud : Between (fun i=>RowPrice i E) t (t+n)) (checked : runDirect E L n t m A C P=true) :
    Between IndexRow t (t+n) := by
  induction n generalizing t m A C P with
  | zero => intro x hx he; omega
  | succ n ih =>
    simp only [runDirect,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨pos,contract,bits,cost⟩,tail⟩ := checked
    obtain ⟨b,s,bc,yb,sc,ys,fee⟩ := bud t le_rfl (by omega)
    have bl : A.log2+1  ≤  L := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow' lp bits
    have realCost := (Nat.mul_le_mul_right ((3^(t+1)*E+256)^2) (Nat.mul_le_mul_right C (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left bl 2)))).trans cost
    have r := row_from_cost t m b s E pos (by simpa only [ao,ce,pp] using contract) bc yb sc ys fee
      (by simpa only [ao,ce] using realCost)
    have blocks := next_blocks t m A C (by omega) ao ce
    have mp : nextM t m ≤ m+1 := by unfold nextM; split <;> omega
    have pn : P*primeNum t=initialProduct (t+1) := by
      rw [initial_succ,pp,show indexedPrime t=primeNum t from early_index _ (by omega)]
    have bounds : Between (fun i=>RowPrice i E) (t+1) (t+1+n) := fun u l h=>bud u (by omega) (by omega)
    intro x hx he
    by_cases same : x=t
    · simpa only [same] using r
    · exact ih (t+1) (nextM t m) _ _ _ (by omega) (by omega) blocks.1 blocks.2 pn bounds tail x (by omega) (by omega)

def direct_window (lo n m E L : ℕ) (tc : lo+n ≤ 2000) (mc : m+n ≤ 2000)
    (small : m ≤ 1056) (lp : L≠0) (bud : Between (fun i=>RowPrice i E) lo (lo+n))
    (test : runDirect E L n lo m (side 0 m) (side 1 m) (primAt lo)=true) : Between IndexRow lo (lo+n) :=
  run_direct_sound E L n lo m _ _ _ tc mc lp (odd_true m small) (even_true m small) (prim_true lo (by omega)) bud test

end DivisorCertificate
end

section
namespace DivisorCertificate
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun126 : Between IndexRow 126 133 := direct_window 126 7 111 22846 1016 (by decide) (by decide) (by decide) (by decide) (row_price_range 126 133 10 27 22846 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun133 : Between IndexRow 133 146 := direct_window 133 13 117 22846 1143 (by decide) (by decide) (by decide) (by decide) (row_price_range 133 146 10 28 22846 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun146 : Between IndexRow 146 162 := direct_window 146 16 129 27219 1305 (by decide) (by decide) (by decide) (by decide) (row_price_range 146 162 10 30 27219 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun162 : Between IndexRow 162 172 := direct_window 162 10 144 32429 1403 (by decide) (by decide) (by decide) (by decide) (row_price_range 162 172 10 31 32429 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun172 : Between IndexRow 172 219 := direct_window 172 47 153 62689 1884 (by decide) (by decide) (by decide) (by decide) (row_price_range 172 219 11 36 62689 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun219 : Between IndexRow 219 263 := direct_window 219 44 196 71995 2346 (by decide) (by decide) (by decide) (by decide) (row_price_range 219 263 11 40 71995 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun263 : Between IndexRow 263 283 := direct_window 263 20 236 82682 2558 (by decide) (by decide) (by decide) (by decide) (row_price_range 263 283 11 42 82682 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun283 : Between IndexRow 283 309 := direct_window 283 26 254 94954 2843 (by decide) (by decide) (by decide) (by decide) (row_price_range 283 309 11 45 94954 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun309 : Between IndexRow 309 329 := direct_window 309 20 278 186812 3072 (by decide) (by decide) (by decide) (by decide) (row_price_range 309 329 12 46 186812 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun329 : Between IndexRow 329 409 := direct_window 329 80 296 220379 3968 (by decide) (by decide) (by decide) (by decide) (row_price_range 329 409 12 52 220379 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun409 : Between IndexRow 409 487 := direct_window 409 78 370 259979 4875 (by decide) (by decide) (by decide) (by decide) (row_price_range 409 487 12 58 259979 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun487 : Between IndexRow 487 519 := direct_window 487 32 442 306693 5259 (by decide) (by decide) (by decide) (by decide) (row_price_range 487 519 12 60 306693 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun519 : Between IndexRow 519 564 := direct_window 519 45 471 361802 5789 (by decide) (by decide) (by decide) (by decide) (row_price_range 519 564 12 63 361802 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun564 : Between IndexRow 564 609 := direct_window 564 45 513 778820 6337 (by decide) (by decide) (by decide) (by decide) (row_price_range 564 609 13 66 778820 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun609 : Between IndexRow 609 675 := direct_window 609 66 555 888342 7143 (by decide) (by decide) (by decide) (by decide) (row_price_range 609 675 13 70 888342 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun675 : Between IndexRow 675 705 := direct_window 675 30 616 1013265 7502 (by decide) (by decide) (by decide) (by decide) (row_price_range 675 705 13 72 1013265 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun705 : Between IndexRow 705 811 := direct_window 705 106 643 1155755 8837 (by decide) (by decide) (by decide) (by decide) (row_price_range 705 811 13 78 1155755 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun811 : Between IndexRow 811 886 := direct_window 811 75 742 1318283 9780 (by decide) (by decide) (by decide) (by decide) (row_price_range 811 886 13 82 1318283 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun886 : Between IndexRow 886 1000 := direct_window 886 114 811 1503667 11248 (by decide) (by decide) (by decide) (by decide) (row_price_range 886 1000 13 88 1503667 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun1000 : Between IndexRow 1000 1028 := direct_window 1000 28 917 1715120 11611 (by decide) (by decide) (by decide) (by decide) (row_price_range 1000 1028 13 90 1715120 (by decide) (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 55000000 in
private def primeRun1028 : Between IndexRow 1028 1030 := direct_window 1028 2 943 4366971 11639 (by decide) (by decide) (by decide) (by decide) (row_price_range 1028 1030 14 90 4366971 (by decide) (by decide +kernel)) (by decide +kernel)
def early_rows : Between IndexRow 126 1030 := (between_join (between_join (between_join (between_join primeRun126 primeRun133) (between_join primeRun146 (between_join primeRun162 primeRun172))) (between_join (between_join primeRun219 primeRun263) (between_join primeRun283 (between_join primeRun309 primeRun329)))) (between_join (between_join (between_join primeRun409 primeRun487) (between_join primeRun519 (between_join primeRun564 primeRun609))) (between_join (between_join primeRun675 (between_join primeRun705 primeRun811)) (between_join primeRun886 (between_join primeRun1000 primeRun1028)))))
end DivisorCertificate
end

section
theorem OMA.solution : type_of% @OMA.S_oeis_a141406.main := by
  exact DivisorCertificate.full_record_proof DivisorCertificate.small_range_witness DivisorCertificate.early_rows
end
