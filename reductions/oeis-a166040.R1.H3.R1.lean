import OMAReductions.R_oeis_a166040_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
For a positive zero count z at N=2n+1, any squared prime divisor p² of N
forces z+1=pB with B≥2. B counts zero prefixes in one shorter period
of length N/p, including the prefix of length zero. This forces squarefree
moduli when z+1 is prime.

At the moduli N=3p² with p=3k+1 prime, the theorem below also gives
z+1=p(5k+3). The proof deletes the multiples of p from the period-three
character walk and counts a 3 by p block. When p=3k+2, it gives
z+1=p(4k+2). Its odd-modulus hypothesis excludes p=2.

H1 and H2 ask for the still missing prime and composite successors.
The converse theorem verifies that neither obligation assumes any extra
existence result beyond surjectivity onto the even values.
-/

namespace OMA.R_oeis_a166040_R1_H3_R1

open Finset OMA.S_oeis_a166040
@[simp] theorem pref_zero (d : ℕ) : (∑ t ∈ range 0, jacobiSym ((t+1:ℕ):ℤ) d) = 0 := by simp

theorem pref_succ (d n : ℕ) : (∑ t ∈ range (n+1), jacobiSym ((t+1:ℕ):ℤ) d) = (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) d) + jacobiSym ((n+1 : ℕ) : ℤ) d := by
  exact sum_range_succ _ _

theorem prefix_delete {d p : ℕ} (hd : d≠0) (hp : p.Prime) (n : ℕ) :
    (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) (d*p^2)) = (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) d) - jacobiSym (p : ℤ) d * (∑ t ∈ range (n/p), jacobiSym ((t+1:ℕ):ℤ) d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let : NeZero p := ⟨hp.ne_zero⟩
    rw [pref_succ, pref_succ d n, ih, jacobiSym.mul_right' _ hd (pow_ne_zero _ hp.ne_zero),
      jacobiSym.pow_right]
    by_cases h : p ∣ n+1
    · have hz : jacobiSym ((n+1:ℕ):ℤ) p = 0 := by
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        rw [Int.gcd_natCast_natCast]
        exact fun hh => hp.coprime_iff_not_dvd.mp (Nat.Coprime.symm hh) h
      have he : (n/p+1)*p=n+1 := by rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
      have he' := congrArg (fun v : ℕ => jacobiSym (v : ℤ) d) he
      simp only [Nat.cast_mul, jacobiSym.mul_left] at he'
      rw [hz,Nat.succ_div_of_dvd h,pref_succ]
      linear_combination he'
    · have h1 : jacobiSym ((n+1:ℕ):ℤ) p ^ 2 = 1 := by
        apply jacobiSym.sq_one
        rw [Int.gcd_natCast_natCast]
        exact (hp.coprime_iff_not_dvd.mpr h).symm
      rw [h1,Nat.succ_div_of_not_dvd h]
      ring

theorem sum_one_to {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i+1) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [h,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]


theorem character_three (u : ℕ) : jacobiSym (u:ℤ) 3 =
    if u%3 = 0 then 0 else if u%3=1 then 1 else -1 := by
  have h : jacobiSym (u:ℤ) 3 = jacobiSym ((u%3:ℕ):ℤ) 3 := by
    rw [jacobiSym.mod_left (u:ℤ),Int.natCast_mod]
  rw [h]
  have hu : u%3 = 0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases hu with h|h|h <;> rw [h]
  · simpa using jacobiSym.zero_left (b:=3) (by decide)
  · simp
  · have ht : jacobiSym ((2:ℕ):ℤ) 3 = jacobiSym (-(1:ℤ)) 3 :=
      jacobiSym.mod_left' (by decide)
    rw [ht,jacobiSym.neg _ (by decide : Odd 3),ZMod.χ₄_nat_three_mod_four (by decide : 3%4=3)]
    simp

theorem prefix_three (u : ℕ) : (∑ t ∈ range u, jacobiSym ((t+1:ℕ):ℤ) 3) = if u%3=1 then 1 else 0 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pref_succ,ih,character_three]
    have h : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases h with h|h|h <;> simp [h,Nat.add_mod]

theorem block_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n b : ℕ) :
    (∑ i ∈ range (n*b), f i) = ∑ j ∈ range n, ∑ i ∈ range b, f (j*b+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem ternary_sum (f : ℕ → ℕ) (n e : ℕ) :
    (∑ j ∈ range (3*n+e), f (j%3)) =
      n*(f 0+f 1+f 2) + ∑ j ∈ range e, f (j%3) := by
  rw [sum_range_add, Nat.mul_comm 3 n,block_sum]
  simp only [Nat.mul_add_mod_self_right]
  simp [sum_range_succ]

theorem count_bridge (n : ℕ) :
    a n + 1 =
    ∑ i ∈ range (2*n+1), (if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0) := by
  unfold a
  rw [card_filter,sum_one_to,sum_range_succ']
  simp only [sum_one_to,pref_zero,if_true]

theorem explicit_counts {p n : ℕ} (hp : p.Prime) (he : 2*n+1=3*p^2)
    (k : ℕ) (eps : ℕ) (eps12 : eps=1 ∨ eps=2) (pe : p=3*k+eps) :
    a n+1 = if eps=1 then p*(5*k+3) else p*(4*k+2) := by
  let s : ℤ := if eps=1 then 1 else -1
  let v (i : ℕ) : ℤ := if i=1 then 1 else 0
  let F (i j : ℕ) : ℕ := if v ((eps*i+j)%3) = s * v i then 1 else 0
  have pmod : p%3=eps := by rcases eps12 with h|h <;> omega
  have hs : jacobiSym (p:ℤ) 3=s := by
    rw [character_three,pmod]; rcases eps12 with h|h <;> simp [s,h]
  have hpos := hp.pos
  rw [count_bridge,he,show 3*p^2=(p*3)*p by ring,block_sum]
  have hrew (q : ℕ) : (∑ i ∈ range p, (if (∑ t ∈ range (q*p+i), jacobiSym ((t+1:ℕ):ℤ) ((p*3)*p))=0 then 1 else 0 : ℕ)) =
       k*(F (q%3) 0+F (q%3) 1+F (q%3) 2)+∑ i ∈ range eps, F (q%3) (i%3) := by
    have h : (∑ i ∈ range p, (if (∑ t ∈ range (q*p+i), jacobiSym ((t+1:ℕ):ℤ) ((p*3)*p))=0 then 1 else 0 : ℕ)) =
             ∑ i ∈ range p, F (q%3) (i%3) := by
      apply sum_congr rfl
      intro i hi
      rw [show p*3*p=3*p^2 by ring,prefix_delete (by decide : 3≠0) hp,prefix_three,prefix_three,hs,
        show (q*p+i)/p=q+i/p by rw [Nat.mul_comm q p, Nat.mul_add_div hpos]]
      have hiz : i/p=0 := Nat.div_eq_of_lt (mem_range.mp hi)
      simp only [hiz,Nat.add_zero,sub_eq_zero]
      have hmod : (q*p+i)%3=(eps*(q%3)+(i%3))%3 := by
        rw [Nat.add_mod,Nat.mul_mod,pmod,Nat.mul_comm (q%3)]
        exact Nat.mod_add_mod ..
      simp only [hmod,F,v]
    rw [h]
    exact pe ▸ ternary_sum (F (q%3)) k eps
  simp_rw [hrew]
  rw [block_sum]
  simp only [Nat.mul_add_mod_self_right]
  rcases eps12 with h|h <;> simp only [h,F,v,s,sum_range_succ,sum_range_zero] <;>
    norm_num <;> left <;> ring


theorem negative_exists {n : ℕ} (h : 0 < a n) : ∃ i : ℕ, jacobiSym (i:ℤ) (2*n+1) = -1 := by
  by_contra! hn
  have nonneg (i : ℕ) : 0 ≤ jacobiSym (i:ℤ) (2*n+1) := by
    rcases jacobiSym.trichotomy (i:ℤ) (2*n+1) with z|z|z <;> first | omega | exact (hn i z).elim
  have pos (u : ℕ) : 0 < (∑ t ∈ range (u+1), jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pref_succ]
      have hi := nonneg (u+1+1)
      omega
  unfold a at h
  obtain ⟨u,hu⟩ := card_pos.mp h
  obtain ⟨hu,h0⟩ := mem_filter.mp hu
  have hu1 := (mem_Icc.mp hu).1
  rw [sum_one_to] at h0
  change (∑ t ∈ range u, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 at h0
  exact (pos (u-1)).ne' (by simpa [Nat.sub_add_cancel hu1] using h0)

theorem character_subperiod {d p : ℕ} (hd : 0<d) (hp : 0<p) (x : ℕ) :
    jacobiSym ((x%(d*p):ℕ):ℤ) (d*p^2) = jacobiSym (x:ℤ) (d*p^2) := by
  have h (w : ℕ) (hw : w ∣ d*p) : jacobiSym ((x%(d*p):ℕ):ℤ) w = jacobiSym (x:ℤ) w := by
    apply jacobiSym.mod_left'
    rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_mod_of_dvd _ hw]
  simp only [jacobiSym.mul_right' _ hd.ne' (pow_ne_zero 2 hp.ne'),jacobiSym.pow_right,
    h d (dvd_mul_right d p), h p (dvd_mul_left p d)]

theorem period_sum {m P r : ℕ} (hP : 0<P) (hcop : P.Coprime r)
    (neg : jacobiSym (r:ℤ) m= -1)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) m=jacobiSym (x:ℤ) m) :
    (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) m)=0 := by
  let f (i : ℕ) := jacobiSym (i:ℤ) m
  let g (i : ℕ) := r*i%P
  have inj : Set.InjOn g (range P : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have image : (range P).image g=range P := by
    apply eq_of_subset_of_card_le
    · intro _ h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hP)
    · rw [card_image_of_injOn inj]
  have mult (i : ℕ) : f (g i) = -f i := by
    simp [g,f,per,jacobiSym.mul_left,neg]
  have hperm := sum_image (f:=f) inj
  rw [image] at hperm
  simp only [mult,sum_neg_distrib] at hperm
  have hzero : ∑ i ∈ range P, f i = 0 := by omega
  have x := sum_range_succ' f P
  have hP0 : f P=f 0 := by simpa [f] using (per P).symm
  rw [sum_range_succ,hzero,hP0,zero_add] at x
  change (∑ i ∈ range P, f (i+1))=0
  omega

theorem prefix_block {m P : ℕ} (hz : (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) m)=0)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) m=jacobiSym (x:ℤ) m) (q r : ℕ) :
    (∑ t ∈ range (q*P+r), jacobiSym ((t+1:ℕ):ℤ) m) = (∑ t ∈ range r, jacobiSym ((t+1:ℕ):ℤ) m) := by
  have one (s : ℕ) : (∑ t ∈ range (P+s), jacobiSym ((t+1:ℕ):ℤ) m)=(∑ t ∈ range s, jacobiSym ((t+1:ℕ):ℤ) m) := by
    rw [sum_range_add,show (∑ i ∈ range P, jacobiSym ((i+1:ℕ):ℤ) m)=0 from hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [← per (P+i+1),← per (i+1)]
    rw [show P+i+1=P+(i+1) by omega,Nat.add_mod_left]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,show q*P+P+r=P+(q*P+r) by omega,one,ih]

theorem count_blocks {n p P : ℕ} (hpP : p*P=2*n+1) (hz : (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) (2*n+1)=jacobiSym (x:ℤ) (2*n+1)) :
    a n+1=p*(∑ i ∈ range P, if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0) := by
  let F (i : ℕ) : ℕ := if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0
  calc
    a n+1 = ∑ i ∈ range (p*P), F i := by rw [hpP]; exact count_bridge n
    _ = ∑ q ∈ range p, ∑ i ∈ range P, F i := by
      rw [block_sum];simp only [F,prefix_block hz per]
    _ = _ := by simp [F]

/-- Each repeated prime contributes a nontrivial divisor of the positive zero count plus one. -/
theorem repeat_factor {n d p : ℕ} (h : 0<a n) (hp : p.Prime)
    (hm : 2*n+1=d*p^2) :
    let P := d*p
    let B := ∑ i ∈ range P, (if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0 : ℕ)
    (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 ∧ 2≤B ∧ a n+1=p*B := by
  have hd : 0<d := by
    by_contra! hd0
    rw [show d=0 by omega,zero_mul] at hm
    omega
  let P := d*p
  have hP : 1<P := by
    have := Nat.mul_le_mul_right p hd
    dsimp [P]
    have := hp.two_le
    omega
  have hpP : p*P=2*n+1 := by rw [hm]; dsimp [P]; ring
  obtain ⟨r,hr⟩ := negative_exists h
  have hcop : r.Coprime (2*n+1) := by
    by_contra hc
    have hj : jacobiSym (r:ℤ) (2*n+1)=0 := by
      apply jacobiSym.eq_zero_iff.mpr
      exact ⟨by omega, by rw [Int.gcd_natCast_natCast];exact hc⟩
    omega
  have per (x : ℕ) : jacobiSym ((x%P:ℕ):ℤ) (2*n+1) = jacobiSym (x:ℤ) (2*n+1) := by
    rw [hm]; exact character_subperiod hd hp.pos x
  have hDP : P ∣ 2*n+1 := hpP ▸ dvd_mul_left P p
  have hz := period_sum (by omega : 0<P) (hcop.of_dvd_right hDP).symm hr per
  let F (i : ℕ) : ℕ := if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0
  refine ⟨hz, ?_, count_blocks hpP hz per⟩
  · change 2 ≤ ∑ i ∈ range P, F i
    have hJ : jacobiSym (P:ℤ) (2*n+1)=0 := by
      have := per P
      have hM : 1<2*n+1 := lt_of_lt_of_le hP (Nat.le_of_dvd (by omega) hDP)
      simpa only [Nat.mod_self,Nat.cast_zero,jacobiSym.zero_left hM] using this.symm
    have hpref : (∑ t ∈ range (P-1), jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 := by
      have ht := pref_succ (2*n+1) (P-1)
      rw [Nat.sub_add_cancel (by omega : 1≤P),hz,hJ,add_zero] at ht
      exact ht.symm
    have F0 : F 0=1 := by simp [F]
    have FP : F (P-1)=1 := by simp only [F,hpref,if_true]
    have sub : ({0,P-1} : Finset ℕ) ⊆ range P := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      exact mem_range.mpr (by omega)
    have low := sum_le_sum_of_subset_of_nonneg (f:=F) sub (fun _ _ _ => Nat.zero_le _)
    simpa [sum_insert (show 0 ∉ ({P-1}:Finset ℕ) by simp; omega),F0,FP] using low

theorem squarefree_of_prime_successor {n : ℕ} (hp : (a n+1).Prime) :
    Squarefree (2*n+1) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pp hd
  obtain ⟨d,hd⟩ := hd
  have h : 2*n+1=d*p^2 := by rw [hd];ring
  let B := ∑ i ∈ range (d*p), (if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0 : ℕ)
  obtain ⟨_,hB,he⟩ := repeat_factor (n:=n) (by have := hp.two_le;omega) pp h
  change 2≤B at hB
  change a n+1=p*B at he
  have hdvd : p ∣ a n+1 := ⟨B,he⟩
  have eqp := (hp.eq_one_or_self_of_dvd p hdvd).resolve_left pp.ne_one
  have hin := Nat.mul_le_mul_left p hB
  have := pp.pos
  omega


/-- When the zero count plus one is prime, every witness has squarefree modulus. -/
def H1 : Prop := ∀ L : ℕ, L.Prime → Odd L → ∃ n, Squarefree (2*n+1) ∧ a n+1=L

/-- For the remaining odd composite successors, find either a squarefree witness
or a zero-count certificate on a shorter character period of length d*p. -/
def H2 : Prop := ∀ L : ℕ, 1<L → Odd L → ¬ L.Prime →
    (∀ p k : ℕ, p.Prime → p=3*k+1 → L≠p*(5*k+3)) →
    (∃ n, Squarefree (2*n+1) ∧ a n+1=L) ∨
    ∃ d p : ℕ, Odd d ∧ p.Prime ∧ Odd p ∧
      (∑ i ∈ range (d*p), jacobiSym ((i+1:ℕ):ℤ) (d*p^2))=0 ∧
      p*((range (d*p)).filter fun u => (∑ i ∈ range u,
        jacobiSym ((i+1:ℕ):ℤ) (d*p^2))=0).card=L

theorem realize_short_period {d p : ℕ} (od : Odd d) (hp : p.Prime) (op : Odd p)
    (hz : (∑ t ∈ range (d*p), jacobiSym ((t+1:ℕ):ℤ) (d*p^2))=0) :
    a (d*p^2/2)+1=p*((range (d*p)).filter (fun u => (∑ t ∈ range u, jacobiSym ((t+1:ℕ):ℤ) (d*p^2))=0)).card := by
  let n := d*p^2/2
  have oddM := Nat.odd_iff.mp (od.mul (op.pow (n:=2)))
  have hm : 2*n+1=d*p^2 := by dsimp [n];omega
  change a n+1=_
  have hP : p*(d*p)=2*n+1 := by rw [hm];ring
  rw [card_filter]
  have h := count_blocks (n:=n) hP (hm ▸ hz) (by
    intro x;rw [hm];exact character_subperiod od.pos hp.pos x)
  simpa only [hm] using h

theorem necessary_hypotheses (h : OMA.R_oeis_a166040_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro L pp od
    obtain ⟨m,hm⟩ := od
    obtain ⟨n,hn⟩ := h (2*m) (even_two_mul m)
    have eqn : a n+1=L := by omega
    have prime : (a n+1).Prime := eqn ▸ pp
    exact ⟨n,squarefree_of_prime_successor prime,eqn⟩
  · intro L hL od _ _
    obtain ⟨m,hm⟩ := od
    obtain ⟨n,hn⟩ := h (2*m) (even_two_mul m)
    have eqn : a n+1=L := by omega
    by_cases sq : Squarefree (2*n+1)
    · exact Or.inl ⟨n,sq,eqn⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at sq
      push Not at sq
      obtain ⟨p,pp,d,hd⟩ := sq
      have e : 2*n+1=d*p^2 := by rw [hd];ring
      have oddM : Odd (d*p^2) := ⟨n,by omega⟩
      have od' := oddM.of_dvd_nat (dvd_mul_right d (p^2))
      have op := oddM.of_dvd_nat ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_left _ _))
      have nz : 0<a n := by omega
      obtain ⟨hz,_,hw⟩ := repeat_factor nz pp e
      refine Or.inr ⟨d,p,od',pp,op,?_,?_⟩
      · change (∑ t ∈ range (d*p), jacobiSym ((t+1:ℕ):ℤ) (d*p^2))=0;rw [← e];exact hz
      · rw [card_filter,← e,← eqn];exact hw.symm

theorem main : H1 → H2 → OMA.R_oeis_a166040_R1.H3 := by
  intro h1 h2 m hm
  by_cases mz : m=0
  · exact ⟨0,by simp [a,mz]⟩
  have oddL : Odd (m+1) := by obtain ⟨t,ht⟩ := hm;exact ⟨t,by omega⟩
  by_cases pp : (m+1).Prime
  · obtain ⟨n,_,h⟩ := h1 _ pp oddL
    exact ⟨n,by omega⟩
  by_cases family : ∃ p k : ℕ, p.Prime ∧ p=3*k+1 ∧ m+1=p*(5*k+3)
  · obtain ⟨p,k,pr,pk,e⟩ := family
    have op := pr.odd_of_ne_two (by omega)
    have hodd := Nat.odd_iff.mp ((by decide : Odd 3).mul (op.pow (n:=2)))
    let n := 3*p^2/2
    have hn : 2*n+1=3*p^2 := by dsimp [n];omega
    have hx := explicit_counts pr hn k 1 (Or.inl rfl) pk
    simp at hx
    refine ⟨n,?_⟩
    omega
  · have no (p k : ℕ) (pr : p.Prime) (e : p=3*k+1) (eqv : m+1=p*(5*k+3)) := family ⟨p,k,pr,e,eqv⟩
    rcases h2 (m+1) (by omega) oddL pp no with ⟨n,_,h⟩ | ⟨d,p,od,hp,op,hz,hw⟩
    · exact ⟨n,by omega⟩
    · refine ⟨d*p^2/2,?_⟩
      have h := realize_short_period od hp op hz
      have eq := h.trans hw
      omega

end OMA.R_oeis_a166040_R1_H3_R1
