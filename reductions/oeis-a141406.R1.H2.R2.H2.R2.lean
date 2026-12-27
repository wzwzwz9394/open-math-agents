import OMAReductions.R_oeis_a141406_R1_H2_R2
import Mathlib

-- Credit @rongou. The unbounded range follows from paired primorials, an
-- Euler product for the divisor count, and elementary Chebyshev estimates.
-- The remaining hypotheses involve finite ranges and rational comparisons.

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

theorem square_upper (k : ℕ) (hk : 0<k) :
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

theorem scale_lower (q B : ℕ) (hq : 0<q) (hB : 0<B) : q*S1 B≤S1 (q*q*B) := by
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


theorem centered_nonsquare (B : ℕ) (nonsq : ∀ d : ℕ, d*d ≠ B) :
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

theorem collision_count {α β : Type*} [DecidableEq α] [DecidableEq β]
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

private theorem bin_bound {a b : ℕ} (hb : 0<b) (eq : Nat.log 2 a=Nat.log 2 b) : a≤2*b := by
  have ab := Nat.lt_pow_succ_log_self (by decide : 1<2) a
  rw [eq,pow_succ] at ab
  have bp := Nat.pow_log_le_self 2 hb.ne'
  omega

theorem paired_lower {α : Type*} [DecidableEq α] (s : Finset α) (a c : α → ℕ)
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
private theorem subset_product_inj {s : Finset ℕ} {p : ℕ→ℕ} (hp : ∀ i, (p i).Prime)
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

private theorem prime_product_squarefree (s : Finset ℕ) (p : ℕ→ℕ) (hp : ∀ i, (p i).Prime)
    (pi : Function.Injective p) : Squarefree (∏ i∈s,p i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp i) (hp j)).mpr (fun eq => ne (pi eq)))
  · exact fun i _ => (Nat.prime_iff.mp (hp i)).squarefree

theorem prime_blocks (s : Finset ℕ) (nonempty : s.Nonempty) (p q : ℕ→ℕ)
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

theorem alternating_prime_lower (m : ℕ) (hm : 0 < m) :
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
theorem dominate_from_base (k B : ℕ) (hk : 0<k) (bp : 0<B) (sm : B<k*k)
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
  have upper := (square_upper k hk).trans (Nat.mul_self_le_mul_self_iff.mp sqbound)
  have linear : S2 (k*k) ≤ q*S1 B := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using upper) (by decide : 0<2)
  exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qpos qpos) bp,by omega,linear.trans (scale_lower q B qpos bp)⟩

theorem normal_from_pairs (A C h n t v : ℕ) (hh : 0<h)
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Real
private theorem sqrt_ge_int {x a : ℝ} (ha : 0≤a) (hx : a^2 ≤ x) : a ≤ √x :=
  (Real.le_sqrt ha (by nlinarith [sq_nonneg a])).mpr hx

theorem counting_upper (n : ℕ) (large : 262144 ≤ n) :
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

theorem counting_lower (n : ℕ) (large : 65536 ≤ n) :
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Real

private theorem counting_nth (i : ℕ) : (Nat.nth Nat.Prime i).primeCounting=i+1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime i+1) = i+1
  simp [Nat.count_succ,Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

theorem nth_large (i : ℕ) (bound : 65535 ≤ i) : 262144 ≤ Nat.nth Nat.Prime i := by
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

theorem nth_power_bound (t : ℕ) (ht : 65536 ≤ t) : (Nat.nth Nat.Prime t)^3 ≤ t^4 := by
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset

private theorem first_gain (q : ℝ) (hq : 3≤q) (e : ℕ) :
    2*(e:ℝ)+1≤q^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (le_of_lt (show 0<q by linarith))
    have h2 := mul_le_mul_of_nonneg_left hq (show 0≤2*(e:ℝ)+1 by positivity)
    linarith [show (0:ℝ)≤e by positivity]

private theorem later_gain (q : ℝ) (hq : 5≤3*q) (e : ℕ) :
    2*(e:ℝ)+3≤3*q^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (show 0≤q by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1≤q by linarith) (show 0≤2*(e:ℝ) by positivity)
    nlinarith only [h1,h2,hq]

private theorem local_envelope (q B : ℝ) (small middle : Prop) [Decidable small]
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
        have t := mul_le_mul_of_nonneg_right (later_gain q (med m s) j) qn
        nlinarith only [t]
  · have s : ¬small := fun hs => m (same hs)
    simpa only [if_neg m,if_neg s,mul_one] using first_gain q (far m) e

private theorem product_inside {s t : Finset ℕ} (sub : s⊆t) (f : ℕ→ℝ) :
    (∏ p∈t, if p∈s then f p else 1) = ∏ p∈s,f p := by
  rw [←Finset.prod_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨And.right,fun hp => ⟨sub hp,hp⟩⟩

theorem square_divisor_count (k : ℕ) (hk : k≠0) :
    ((k*k).divisors.card:ℝ)=∏ p∈k.primeFactors,(2*(k.factorization p:ℝ)+1) := by
  rw [Nat.card_divisors (mul_ne_zero hk hk),Nat.primeFactors_mul hk hk,Finset.union_self]
  push_cast
  apply Finset.prod_congr rfl
  intro p _
  simp [Nat.factorization_mul hk hk,two_mul]

/-- Compare every prime-power contribution with a weight, allowing an
    additional factor only at the primes in the smaller finite set. -/
theorem multiplicative_envelope (k : ℕ) (hk : k≠0) (L S : Finset ℕ) (sl : S⊆L)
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset Real

theorem factor_weight (k : ℕ) (hk : k≠0) (z : ℝ) :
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

theorem unit_weight {y : ℕ} (hy : 1<y) :
    (y:ℝ)^(log 3/log y)=3 := by
  have yr : (1:ℝ)<y := by exact_mod_cast hy
  have ly := Real.log_pos yr
  rw [Real.rpow_def_of_pos (by linarith),show log (y:ℝ)*(log 3/log y)= log 3 by field_simp,Real.exp_log (by norm_num)]

/-- Euler product bound with a separate excess factor at each prime p below
    the square root of the next prime. -/
theorem euler_envelope (k y : ℕ) (hk : k≠0) (hy : 1<y) (B : ℕ→ℝ)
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Real Finset

private theorem bernoulli_excess (q C : ℝ) (qe : 1 ≤ q) (ce : 1 ≤ C)
    (slope : 2 ≤ 3*C*(q-1)) (j : ℕ) : 2*(j:ℝ)+3 ≤ 3*C*q^j := by
  have b := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) j
  rw [show 1+(q-1)=q by ring] at b
  have m := mul_le_mul_of_nonneg_left b (show 0 ≤ 3*C by linarith)
  have c := mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  nlinarith only [m,c,ce]

theorem uniform_local_excess (y s p : ℕ) (hy : 1 < y) (hs : 8 ≤ s) (hp : 2 ≤ p)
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

theorem under_sqrt (y : ℕ) (hy : 1 < y) :
    ((range y).filter Nat.Prime).filter (fun p => p*p ≤ y) = Nat.primesLE y.sqrt := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_,pr⟩,small⟩
    exact ⟨Nat.le_sqrt.mpr small,pr⟩
  · rintro ⟨small,pr⟩
    exact ⟨⟨small.trans_lt (Nat.sqrt_lt_self hy),pr⟩,Nat.le_sqrt.mp small⟩

theorem uniform_envelope (k y s : ℕ) (hk : k ≠ 0) (hy : 1 < y) (hs : 8 ≤ s)
    (bound : y^3 ≤ 2^(4*(s+1))) (cap : k ≤ (∏ p∈(range y).filter Nat.Prime,p)*y) :
    (k*k).divisors.card ≤ 3^(((range y).filter Nat.Prime).card+1)*s^y.sqrt.primeCounting := by
  have E := euler_envelope k y hk hy (fun _ => (s:ℝ))
    (fun _ _ _ => by exact_mod_cast (show 1 ≤ s by omega))
    (fun p hp _ => uniform_local_excess y s p hy hs hp.two_le bound) cap
  rw [under_sqrt y hy,Finset.prod_const,Nat.primesLE_card_eq_primeCounting] at E
  exact_mod_cast E

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset Real

private theorem dyadic_weight (p y : ℕ) (hp : 2 ≤ p) (hy : 1 < y) :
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

private theorem extend_gain (a b : ℕ) (ha : 1 ≤ a) (hb : 0 < b) (B : ℝ)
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

theorem certified_envelope (k y : ℕ) (hk : k ≠ 0) (hy : 1 < y) (B : ℕ→ℚ)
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

theorem count_third (x : ℕ) (hx : 165 ≤ x) : 3*x.primeCounting ≤ x := by
  have up := Nat.primeCounting_add_le (a:=30) (k:=30) (by decide) (by decide) (x-30)
  rw [show 30+(x-30)=x by omega,show (30:ℕ).primeCounting=10 by decide,
    show Nat.totient 30=8 by decide] at up
  omega

theorem dyadic_slack (s : ℕ) (hs : 16 ≤ s) : s^4 ≤ 2^s ∧ (2*s)^3 ≤ 2^s := by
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

theorem excess_power (t y s : ℕ) (hs : 16 ≤ s) (dy : 2^s ≤ t)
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Real Finset

private theorem logarithm_sqrt_bound (T : ℝ) (hT : 65536 ≤ T) :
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

theorem double_prime_square (t : ℕ) (ht : 65536 ≤ t) :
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

theorem factorial_cost (t : ℕ) : t^t ≤ 3^t*t.factorial := by
  have pos : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
  have bound := (div_le_iff₀ pos).mp (Real.pow_div_factorial_le_exp (t:ℝ) (Nat.cast_nonneg t) t)
  have le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have ex : exp (t:ℝ) = (exp 1)^t := by simpa using (Real.exp_nat_mul 1 t)
  rw [ex] at bound
  have mul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le le t) pos.le
  exact_mod_cast (bound.trans mul)

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset


theorem initial_succ (n : ℕ) : (∏ i∈Finset.range (n+1),Nat.nth Nat.Prime i)=(∏ i∈Finset.range n,Nat.nth Nat.Prime i)*(Nat.nth Nat.Prime) n :=
  Finset.prod_range_succ _ _
theorem initial_zero : (∏ i∈Finset.range 0,Nat.nth Nat.Prime i)=1 := by simp
theorem index_prime_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
theorem initial_pos (t : ℕ) : 0 < (∏ i∈Finset.range t,Nat.nth Nat.Prime i) :=
  Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
theorem initial_mono : StrictMono (fun n : ℕ => ∏ i∈Finset.range n,Nat.nth Nat.Prime i) := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [Finset.prod_range_succ]
  exact lt_mul_of_one_lt_right (initial_pos t) (Nat.prime_nth_prime t).one_lt

theorem indexed_cutoff (k : ℕ) (hk : 0 < k) :
    ∃ t, (∏ i∈Finset.range t,Nat.nth Nat.Prime i) ≤ k ∧ k < (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k=0
    · subst k
      exact ⟨0,by rw [initial_zero],by simpa only [initial_zero] using (initial_mono (by decide : 0<1))⟩
    obtain ⟨t,low,high⟩ := ih (by omega)
    by_cases ok : k+1 < (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i)
    · exact ⟨t,by omega,ok⟩
    · have eq : (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i)=k+1 := by omega
      exact ⟨t+1,eq.le,eq ▸ initial_mono (Nat.lt_succ_self (t+1))⟩

theorem primes_below_index (t : ℕ) :
    ((range ((Nat.nth Nat.Prime) t)).filter Nat.Prime) = (range t).image (Nat.nth Nat.Prime) := by
  ext p
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
  constructor
  · rintro ⟨lt,hp⟩
    have eq : (Nat.nth Nat.Prime) (Nat.count Nat.Prime p)=p := Nat.nth_count hp
    exact ⟨_,index_prime_mono.lt_iff_lt.mp (eq.symm ▸ lt),eq⟩
  · rintro ⟨i,ilt,rfl⟩
    exact ⟨index_prime_mono ilt,Nat.prime_nth_prime i⟩

theorem primorial_as_product (t : ℕ) :
    (∏ p∈(range ((Nat.nth Nat.Prime) t)).filter Nat.Prime,p)=(∏ i∈Finset.range t,Nat.nth Nat.Prime i) := by
  rw [primes_below_index,Finset.prod_image (fun _ _ _ _ eq => index_prime_mono.injective eq)]

theorem primorial_as_count (t : ℕ) :
    ((range ((Nat.nth Nat.Prime) t)).filter Nat.Prime).card=t := by
  rw [primes_below_index,Finset.card_image_of_injective _ index_prime_mono.injective,Finset.card_range]

private theorem factorial_le_primorial (t : ℕ) : t.factorial ≤ (∏ i∈Finset.range t,Nat.nth Nat.Prime i) := by
  have ip (i : ℕ) : i+1 ≤ (Nat.nth Nat.Prime) i := by
    induction i with
    | zero => exact (Nat.prime_nth_prime 0).one_lt.le
    | succ i ih => exact ih.trans_lt (index_prime_mono (Nat.lt_succ_self i))
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.factorial_succ,initial_succ,mul_comm (t+1)]
    exact Nat.mul_le_mul ih (ip t)

private theorem truncation_cost (t M F e : ℕ) (ht : 0 < t) (hM : 0 < M)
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

theorem primorial_contraction (t : ℕ) (ht : 65536 ≤ t) :
    (∏ i∈Finset.range (2*(5*t/6)),Nat.nth Nat.Prime i) < ((∏ i∈Finset.range t,Nat.nth Nat.Prime i))^2 := by
  let m := 5*t/6
  let e := 2*m-t
  let M := (Nat.nth Nat.Prime) (2*t)
  have te : 2*m=t+e := by dsimp [m,e]; omega
  have cost := (factorial_cost t).trans (Nat.mul_le_mul_left (3^t) (factorial_le_primorial t))
  have val := truncation_cost t M ((∏ i∈Finset.range t,Nat.nth Nat.Prime i)) e (by omega) (Nat.prime_nth_prime _).pos
    (double_prime_square t ht) cost (by dsimp [e,m]; omega)
  change (∏ i∈Finset.range (2*m),Nat.nth Nat.Prime i) < ((∏ i∈Finset.range t,Nat.nth Nat.Prime i))^2
  rw [te,Finset.prod_range_add]
  have up : (∏ i∈range e,(Nat.nth Nat.Prime) (t+i)) ≤ M^e := by
    calc
      _ ≤ ∏ _i∈range e,M := Finset.prod_le_prod' (fun i hi =>
        index_prime_mono.monotone (by have := Finset.mem_range.mp hi; dsimp [e,m] at this; omega))
      _ = _ := by simp
  change (∏ i∈Finset.range t,Nat.nth Nat.Prime i)*(∏ i∈range e,(Nat.nth Nat.Prime) (t+i)) < ((∏ i∈Finset.range t,Nat.nth Nat.Prime i))^2
  rw [pow_two]
  exact Nat.mul_lt_mul_of_pos_left (up.trans_lt val) (initial_pos t)

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

theorem base_advantage (t : ℕ) : 3^t*2^(t/18) ≤ 4^(5*t/6+1) := by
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

private theorem logarithmic_slack (s : ℕ) (hs : 16 ≤ s) : 72*(8+3*(s+1)) ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    omega

theorem numerical_tail (t s E T : ℕ) (hs : 16 ≤ s) (lo : 2^s ≤ t) (hi : t ≤ 2^(s+1))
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

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset


theorem blocks_product (m : ℕ) : (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))=(∏ i∈Finset.range (2*m),Nat.nth Nat.Prime i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,initial_succ,initial_succ,←ih]
    simp only [Finset.prod_range_succ]
    ring

private theorem blocks_ratio (m : ℕ) : (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) ≤ (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(Nat.nth Nat.Prime) (2*m) := by
  induction m with
  | zero => simpa using (Nat.prime_nth_prime 0).one_lt.le
  | succ m ih =>
    have last := index_prime_mono.monotone (show 2*m+1 ≤ 2*(m+1) by omega)
    simpa only [Finset.prod_range_succ] using Nat.mul_le_mul ih last

theorem index_sq_bound (t : ℕ) (ht : 65536 ≤ t) : (Nat.nth Nat.Prime) (2*t) ≤ t^2 := by
  have tpos : 0<t := by omega
  have big := double_prime_square t ht
  have p : t^3≤t^4 := Nat.pow_le_pow_right tpos (by decide)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  change (Nat.nth Nat.Prime) (2*t)^2 ≤ t^4
  omega

private theorem bit_bound (t s m : ℕ) (ht : 65536 ≤ t) (hs : 16 ≤ s) (mt : m ≤ t)
    (lo : 2^s ≤ t) (hi : t ≤ 2^(s+1)) : Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1 ≤ t^2 := by
  have mx := index_sq_bound t ht
  have bounded : (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)) ≤ (t^2)^m := by
    calc
      (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)) ≤ ∏ _i∈range m,t^2 := Finset.prod_le_prod' (fun i h =>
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

theorem tail_comparison (k t : ℕ) (ht : 65536 ≤ t) (lo : (∏ i∈Finset.range t,Nat.nth Nat.Prime i) ≤ k)
    (hi : k < (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i)) :
    let m := 5*t/6
    (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) < k*k ∧
      16*(Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1)^2*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))*((k*k).divisors.card+1)^2 ≤ (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*16^m := by
  let m := 5*t/6
  let s := Nat.log 2 t
  let y := (Nat.nth Nat.Prime) t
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
    change k ≤ (∏ p∈(range ((Nat.nth Nat.Prime) t)).filter Nat.Prime,p)*(Nat.nth Nat.Prime) t
    rw [primorial_as_product,←initial_succ]
    exact hi.le)
  change T ≤ 3^(((range ((Nat.nth Nat.Prime) t)).filter Nat.Prime).card+1)*E at val
  rw [primorial_as_count] at val
  have ee := excess_power t y s hs dy ybig ysize
  have adv := numerical_tail t s E T hs dy smax (Nat.pow_pos (by omega : 0 < s)) ee val
  have h := bit_bound t s m ht hs mt dy smax
  have pc := (index_prime_mono.monotone (show 2*m ≤ 2*t by omega)).trans (index_sq_bound t ht)
  have c := (blocks_ratio m).trans (Nat.mul_le_mul_left ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))) pc)
  change (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) < k*k ∧ 16*(Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1)^2*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))*(T+1)^2 ≤ (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*16^m
  constructor
  · rw [blocks_product]
    exact (primorial_contraction t ht).trans_le (by simpa only [pow_two] using Nat.mul_le_mul lo lo)
  · calc
      _ ≤ 16*(t^2)^2*((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*t^2)*(T+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h 2)) c)
      _ = (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(4*t^3*(T+1))^2 := by ring
      _ ≤ (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(4^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left adv 2)
      _ = (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*16^m := by rw [←pow_mul,show m*2=2*m by omega,pow_mul]; rfl

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open Finset OMA.S_oeis_a141406

theorem prime_pair_witness (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (small : (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) < k*k)
    (weight : 16*(Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1)^2*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))*((k*k).divisors.card+1)^2 ≤ (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*16^m) :
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t := by
  have ap : 0 < (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)) := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i)).pos)
  have cp : 0 < (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime (2*i+1)).pos)
  apply dominate_from_base k _ hk (Nat.mul_pos ap cp) small
  apply normal_from_pairs ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))) ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))) (Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1) (4^m) _ _
    (Nat.zero_lt_succ _) (alternating_prime_lower m hm)
  have powers : (4^m : ℕ)^2=16^m := by
    rw [←pow_mul,show m*2=2*m by omega,pow_mul]
    rfl
  rwa [powers]

/-- The comparison in the unbounded primorial range requires no certificate. -/
theorem unbounded_record_witness (k : ℕ) (bound : (∏ i∈Finset.range 65536,Nat.nth Nat.Prime i) ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ t < k*k ∧ S2 (k*k) ≤ S1 t := by
  have hk := (initial_pos _).trans_le bound
  obtain ⟨t,lo,hi⟩ := indexed_cutoff k hk
  have ht : 65536 ≤ t := by
    by_contra! small
    exact (hi.trans_le (initial_mono.monotone small)).not_ge bound
  have row := tail_comparison k t ht lo hi
  exact prime_pair_witness k (5*t/6) hk (by omega) row.1 row.2

theorem finite_pair_witness (k t m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (lo : (∏ i∈Finset.range t,Nat.nth Nat.Prime i) ≤ k) (hi : k < (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i))
    (base : (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))*(∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)) < (∏ i∈Finset.range t,Nat.nth Nat.Prime i)^2) (B : ℕ→ℚ)
    (table : ∀ p ∈ Nat.primesLE ((Nat.nth Nat.Prime) t).sqrt, 1 ≤ B p ∧
      ∀ j : ℕ, j ≤ Nat.log 2 ((Nat.nth Nat.Prime) t)+1 →
        2*(j:ℚ)+3 ≤ 3*B p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 ((Nat.nth Nat.Prime) t)+1:ℚ))^j)
    (comparison : (16:ℚ)*(Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1:ℚ)^2*((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)):ℚ)*
      (3^(t+1)*(∏ p∈Nat.primesLE ((Nat.nth Nat.Prime) t).sqrt,B p)+1)^2 ≤ ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)):ℚ)*16^m) :
    ∃ u : ℕ, 1 ≤ u ∧ u < k*k ∧ S2 (k*k) ≤ S1 u := by
  have card := certified_envelope k ((Nat.nth Nat.Prime) t) hk.ne' (Nat.prime_nth_prime t).one_lt B table (by
    rw [primorial_as_product,←initial_succ]
    exact hi.le)
  rw [primorial_as_count] at card
  have scale := pow_le_pow_left₀ (show (0:ℚ) ≤ ((k*k).divisors.card:ℚ)+1 by positivity)
    (add_le_add_left card 1) 2
  have mass := mul_le_mul_of_nonneg_left scale
    (show 0 ≤ (16:ℚ)*(Nat.log 2 ((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i)))+1:ℚ)^2*((∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1)):ℚ) by positivity)
  apply prime_pair_witness k m hk hm (base.trans_le (by simpa only [pow_two] using Nat.mul_le_mul lo lo))
  exact_mod_cast (mass.trans comparison)

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R2
open OMA.S_oeis_a141406

open OMA.S_oeis_a141406 Finset

/-- Finite comparison of exponent profiles and explicit earlier integers. -/
def H1 : Prop := ∀ k : ℕ, 10000000 < k → k < 2^88 →
    ∃ B : ℕ, 0 < B ∧ B < k*k ∧ S2 (k*k) ≤ S1 B

/-- Finite comparison of the scaled divisor sums in the middle windows. -/
def H2 : Prop := ∀ k : ℕ, 2^88 ≤ k → k < 2^972 →
    ∃ B c : ℕ, 0 < B ∧ B.sqrt+1 ≤ k ∧
      c*k ≤ (k/(B.sqrt+1))*S1 B ∧ S2 (k*k) ≤ c*k

/-- For each remaining prime index the excess factors are rational numbers.
    Every comparison in a row has bounded prime and exponent indices. -/
def H3 : Prop := ∀ t : ℕ, t < 65536 → 2^972 < (∏ i∈Finset.range (t+1),Nat.nth Nat.Prime i) →
    let y := (Nat.nth Nat.Prime) t
    ∃ (m : ℕ) (B : ℕ→ℚ), 0 < m ∧
      let A := (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i))
      let C := (∏ i∈Finset.range m,Nat.nth Nat.Prime (2*i+1))
      A*C < (∏ i∈Finset.range t,Nat.nth Nat.Prime i)^2 ∧
      (∀ p ∈ Nat.primesLE y.sqrt, 1 ≤ B p ∧ ∀ j : ℕ, j ≤ Nat.log 2 y+1 →
        2*(j:ℚ)+3 ≤ 3*B p*(1+(Nat.log 2 p:ℚ)/(Nat.log 2 y+1:ℚ))^j) ∧
      (16:ℚ)*(Nat.log 2 A+1:ℚ)^2*(C:ℚ)*
        (3^(t+1)*(∏ p∈Nat.primesLE y.sqrt,B p)+1)^2 ≤ (A:ℚ)*16^m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a141406_R1_H2_R2.H2 := by
  intro finite middle rows k hk _
  have kp : 0 < k := by omega
  by_cases low : k < 2^88
  · exact finite k hk low
  by_cases mid : k < 2^972
  · obtain ⟨B,c,pos,start,lower,upper⟩ := middle k (le_of_not_gt low) mid
    let v := B.sqrt+1
    let q := k/v
    have vp : 0 < v := Nat.zero_lt_succ _
    have qp : 0 < q := (Nat.le_div_iff_mul_le vp).2 ((one_mul v).le.trans start)
    have grid : q*v ≤ k := Nat.div_mul_le_self k v
    have cut : q*q*B < k*k := calc
      _ < q*q*(v*v) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt B) (Nat.mul_pos qp qp)
      _ = (q*v)*(q*v) := by ring
      _ ≤ _ := Nat.mul_self_le_mul_self grid
    exact ⟨q*q*B,Nat.mul_pos (Nat.mul_pos qp qp) pos,cut,(upper.trans lower).trans (scale_lower q B qp pos)⟩
  by_cases high : (∏ i∈Finset.range 65536,Nat.nth Nat.Prime i) ≤ k
  · exact unbounded_record_witness k high
  obtain ⟨t,lo,hi⟩ := indexed_cutoff k kp
  have short : t < 65536 := by
    by_contra! above
    exact high ((initial_mono.monotone above).trans lo)
  obtain ⟨m,B,mp,base,cert,comp⟩ := rows t short ((le_of_not_gt mid).trans_lt hi)
  exact finite_pair_witness k t m kp mp lo hi base B cert (by simpa only [Nat.cast_prod] using comp)

end OMA.R_oeis_a141406_R1_H2_R2_H2_R2
