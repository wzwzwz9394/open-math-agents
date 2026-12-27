import OMAReductions.R_oeis_a087201_R2

-- Reduction oeis-a087201.R2.H1.R2 of step oeis-a087201.R2.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A087201

/-!
# Symmetric prime-power weights at primorials

Write P for the product of the first n primes and q for the next
prime. H1 is a lower bound for the total von Mangoldt mass on both
sides of P, and H2 bounds the imbalance. All four end points at
distances 1 and q² are excluded.

The main issue in passing to primes is contamination by proper powers.
For n ≥ 7 the spacing of e-th powers allows at most one per exponent
in the backward window. Their combined contribution is at most
log P times log(2q). Chebyshev's upper bound on log P then yields
more than q/12 primes in the window, enough for the second offset.
-/
namespace OMA.R_oeis_a087201_R2_H1_R2

open OMA.S_oeis_a087201 Finset Real
open ArithmeticFunction hiding log id

lemma nth5 : Nat.nth Nat.Prime 5 = 13 := by
  rw [show 5 = Nat.count Nat.Prime 13 by decide +kernel]
  exact Nat.nth_count (by decide)

lemma nth6 : Nat.nth Nat.Prime 6 = 17 := by
  rw [show 6 = Nat.count Nat.Prime 17 by decide +kernel]
  exact Nat.nth_count (by decide)

lemma nth7 : Nat.nth Nat.Prime 7 = 19 := by
  rw [show 7 = Nat.count Nat.Prime 19 by decide +kernel]
  exact Nat.nth_count (by decide)

lemma prim_succ (n : ℕ) : OMA.S_oeis_a087201.primorial (n+1) = OMA.S_oeis_a087201.primorial n * Nat.nth Nat.Prime n := by
  exact prod_range_succ _ _

lemma prim_three : OMA.S_oeis_a087201.primorial 3 = 30 := by
  norm_num [OMA.S_oeis_a087201.primorial,prod_range_succ]

lemma prim_four : OMA.S_oeis_a087201.primorial 4 = 210 := by
  rw [prim_succ 3,prim_three,Nat.nth_prime_three_eq_seven]

lemma prim_five : OMA.S_oeis_a087201.primorial 5 = 2310 := by
  rw [prim_succ 4,prim_four,Nat.nth_prime_four_eq_eleven]

lemma prim_six : OMA.S_oeis_a087201.primorial 6 = 30030 := by
  rw [prim_succ 5,prim_five,nth5]

lemma next_ge (n : ℕ) (hn : 7 ≤ n) : 19 ≤ Nat.nth Nat.Prime n := by
  rw [← nth7]
  exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hn

lemma enough_room (n : ℕ) (hn : 7 ≤ n) :
    Nat.nth Nat.Prime n ^ 4 + Nat.nth Nat.Prime n ^ 2 ≤ OMA.S_oeis_a087201.primorial n := by
  induction n, hn using Nat.le_induction with
  | base => rw [prim_succ 6,prim_six,nth6,nth7]; decide
  | succ n hn ih =>
    let q := Nat.nth Nat.Prime n
    have hq : 19 ≤ q := next_ge n hn
    obtain ⟨r,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
    have bd : Nat.nth Nat.Prime (n+1) ≤ 2*q := by
      apply le_trans _ hi
      exact le_of_not_gt (fun h => lo.not_ge (Nat.le_nth_of_lt_nth_succ h pr))
    rw [prim_succ]
    calc
      _ ≤ (2*q)^4+(2*q)^2 := Nat.add_le_add (Nat.pow_le_pow_left bd 4) (Nat.pow_le_pow_left bd 2)
      _ ≤ (q^4+q^2)*16 := by nlinarith only [Nat.zero_le (q^2)]
      _ ≤ _ := Nat.mul_le_mul ih (by omega : 16 ≤ q)

lemma log_prim (n : ℕ) :
    log (OMA.S_oeis_a087201.primorial n : ℝ) ≤ log 4 * (Nat.nth Nat.Prime n : ℝ) := by
  let q := Nat.nth Nat.Prime n
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x (x := (q:ℝ)) (by positivity))
  rw [Chebyshev.theta,Nat.floor_natCast,OMA.S_oeis_a087201.primorial,Nat.cast_prod,Real.log_prod]
  · have inj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
    rw [← sum_image (f:=fun r : ℕ => log (r:ℝ)) (g:=Nat.nth Nat.Prime) inj.injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.prime_nth_prime i).pos,
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (mem_range.mp hi)).le⟩,
        Nat.prime_nth_prime i⟩
    · intro p hp _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  · intro i _
    exact_mod_cast (Nat.prime_nth_prime i).ne_zero

lemma two_witnesses (n x y : ℕ) (hx : 1 < x) (hxy : x < y) (hy : y < OMA.S_oeis_a087201.primorial n)
    (px : (OMA.S_oeis_a087201.primorial n-x).Prime) (py : (OMA.S_oeis_a087201.primorial n-y).Prime)
    (small : y < Nat.nth Nat.Prime n ^ 2) : a n < Nat.nth Nat.Prime n ^ 2 := by
  have hf : firstM n ≤ x := Nat.sInf_le (s:={m : ℕ | 1 < m ∧ m < OMA.S_oeis_a087201.primorial n ∧
    (OMA.S_oeis_a087201.primorial n-m).Prime}) ⟨hx,lt_trans hxy hy,px⟩
  have hs : a n ≤ y := Nat.sInf_le (s:={m : ℕ | firstM n < m ∧ m < OMA.S_oeis_a087201.primorial n ∧
    (OMA.S_oeis_a087201.primorial n-m).Prime}) ⟨lt_of_le_of_lt hf hxy,hy,py⟩
  exact hs.trans_lt small

lemma early (n : ℕ) (hn : 3 ≤ n) (hi : n ≤ 6) : a n < Nat.nth Nat.Prime n ^ 2 := by
  interval_cases n
  · apply two_witnesses 3 7 11 <;> norm_num [prim_three]
  · apply two_witnesses 4 11 13 <;> norm_num [prim_four]
  · apply two_witnesses 5 13 17 <;> norm_num [prim_five,nth5]
  · apply two_witnesses 6 17 19 <;> norm_num [prim_six,nth6]


/-- A proper power in the window has its next power of the same
exponent more than q² units away. -/
lemma spacing {P q x y e : ℕ} (room : q^4+q^2 ≤ P)
    (he : 2 ≤ e) (hx : 1 ≤ x) (lt : x < y) (near : P-q^2 < x^e) :
    P < y^e := by
  have sq : (q^2)^2 < (x^(e-1))^2 := by
    rw [← pow_mul,← pow_mul]
    exact lt_of_lt_of_le (show q^(2*2) < x^e by norm_num; omega)
      (Nat.pow_le_pow_right hx (by omega))
  have big : q^2 < x^(e-1) := by
    by_contra! h
    exact sq.not_ge (Nat.pow_le_pow_left h 2)
  have lower : x^e+x^(e-1) ≤ y^e := by
    calc
      _ = (x+1)*x^(e-1) := by rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ y*y^(e-1) := Nat.mul_le_mul lt (Nat.pow_le_pow_left lt.le _)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  omega

lemma one_per_exponent {P q e : ℕ} (room : q^4+q^2 ≤ P) (he : 2 ≤ e) :
    Set.Subsingleton {m : ℕ | m ∈ Ioo (P-q^2) (P-1) ∧ ∃ p : ℕ, p.Prime ∧ p^e=m} := by
  rintro m ⟨hm,p,hp,rfl⟩ n ⟨hn,r,hr,rfl⟩
  rw [mem_Ioo] at hm hn
  rcases lt_trichotomy p r with lt | eq | gt
  · have := spacing room he hp.one_le lt hm.1
    omega
  · rw [eq]
  · have := spacing room he hr.one_le gt hn.1
    omega

lemma exp_bound {P q p e : ℕ} (hp : p.Prime) (hb : p^e ≤ P)
    (logP : log (P:ℝ) ≤ log 4 * (q:ℝ)) :
    e ≤ 2*q ∧ (e:ℝ)*log (p:ℝ) ≤ log (P:ℝ) := by
  have h : log ((p:ℝ)^e) ≤ log (P:ℝ) := by
    apply Real.log_le_log (by have := hp.pos; positivity)
    exact_mod_cast hb
  rw [Real.log_pow] at h
  refine ⟨?_,h⟩
  have le : log 2 ≤ log (p:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at logP
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have e2 : (e:ℝ) ≤ 2*(q:ℝ) := by
    apply le_of_mul_le_mul_right _ two
    push_cast at logP
    linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) e)]
  exact_mod_cast e2

lemma log_budget {q : ℕ} (hq : 19 ≤ q) :
    (∑ e ∈ Icc 2 (2*q), ((e:ℝ)⁻¹)) ≤ (q:ℝ)/4 := by
  have high := harmonic_le_one_add_log (2*q)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at high
  simp only [Rat.cast_inv, Rat.cast_natCast] at high
  have split : Icc 1 (2*q) = insert 1 (Icc 2 (2*q)) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [split,sum_insert (by simp)] at high
  push_cast at high
  have q19 : 19 ≤ (q:ℝ) := by exact_mod_cast hq
  have pos : 0 < (q:ℝ) := by linarith
  have bound := Real.log_le_sub_one_of_pos (show 0 < 2*(q:ℝ)/2^5 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at bound
  norm_num at bound high
  linarith [Real.log_two_lt_d9]


/-- A local bound for the difference between prime-power and prime
weights. No estimate for the distribution of primes in short
intervals is used here. -/
theorem mass_bound (P q : ℕ) (hq : 19 ≤ q) (room : q^4+q^2 ≤ P)
    (logP : log (P:ℝ) ≤ log 4 * (q:ℝ)) :
    (∑ m ∈ Ioo (P-q^2) (P-1), vonMangoldt m) ≤
      (((Ioo (P-q^2) (P-1)).filter Nat.Prime).card + (q:ℝ)/4) * log (P:ℝ) := by
  classical
  let S := Ioo (P-q^2) (P-1)
  let T := Icc 2 (2*q)
  let A (m e : ℕ) := ∃ p : ℕ, p.Prime ∧ p^e=m
  let cost (m e : ℕ) := if A m e then (e:ℝ)⁻¹ * log (P:ℝ) else 0
  have hp : 1 ≤ P := by have := Nat.pow_le_pow_left hq 2; omega
  have pos : 0 ≤ log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have nn (m e : ℕ) : 0 ≤ cost m e := by unfold cost; split <;> positivity
  have point (m : ℕ) (hm : m ∈ S) :
      vonMangoldt m ≤ (if m.Prime then log (P:ℝ) else 0) + ∑ e ∈ T, cost m e := by
    have up : m ≤ P := by have := (mem_Ioo.mp hm).2; omega
    by_cases pr : m.Prime
    · rw [if_pos pr, vonMangoldt_apply_prime pr]
      have : 0 < m := pr.pos
      exact le_add_of_le_of_nonneg (Real.log_le_log (by positivity) (by exact_mod_cast up))
        (sum_nonneg fun e _ => nn m e)
    rw [if_neg pr,zero_add]
    by_cases pp : IsPrimePow m
    · obtain ⟨p,e,prime,ep,pe⟩ := (isPrimePow_nat_iff m).mp pp
      have ee : 2 ≤ e := by
        by_contra! h
        rw [show e=1 by omega,pow_one] at pe
        exact pr (pe ▸ prime)
      have b := exp_bound prime (pe.le.trans up) logP
      apply le_trans _ (single_le_sum (f:=cost m) (fun j _ => nn m j)
        (show e ∈ T from mem_Icc.mpr ⟨ee,b.1⟩))
      unfold cost
      rw [if_pos (show A m e from ⟨p,prime,pe⟩),← pe,vonMangoldt_apply_pow ep.ne',
        vonMangoldt_apply_prime prime]
      exact (le_inv_mul_iff₀ (by positivity : 0 < (e:ℝ))).mpr b.2
    rw [vonMangoldt_eq_zero_iff.mpr pp]
    exact sum_nonneg fun e _ => nn m e
  have column (e : ℕ) (he : e ∈ T) :
      (∑ m ∈ S, cost m e) ≤ (e:ℝ)⁻¹ * log (P:ℝ) := by
    have one : (S.filter fun m => A m e).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      exact one_per_exponent room (mem_Icc.mp he).1 (mem_filter.mp hx) (mem_filter.mp hy)
    unfold cost
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast one)
  change (∑ m ∈ S, vonMangoldt m) ≤ (((S.filter Nat.Prime).card : ℝ) + (q:ℝ)/4) * _
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm,add_mul]
  refine add_le_add le_rfl ((sum_le_sum column).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (log_budget hq) pos

theorem many_primes (P q : ℕ) (hq : 19 ≤ q) (room : q^4+q^2 ≤ P)
    (logP : log (P:ℝ) ≤ log 4 * (q:ℝ))
    (lower : (q:ℝ)^2 ≤ 2*(∑ m ∈ Ioo (P-q^2) (P-1), vonMangoldt m)) :
    q < 12 * ((Ioo (P-q^2) (P-1)).filter Nat.Prime).card := by
  let c := ((Ioo (P-q^2) (P-1)).filter Nat.Prime).card
  have up := mass_bound P q hq room logP
  change _ ≤ ((c:ℝ)+(q:ℝ)/4) * _ at up
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have l4 : log 4 < 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have strict := logP.trans_lt (mul_lt_mul_of_pos_right l4 qp)
  have aux := up.trans_lt (mul_lt_mul_of_pos_left strict
    (show 0 < (c:ℝ)+(q:ℝ)/4 by positivity))
  have claim : (q:ℝ) < 12*(c:ℝ) := by
    apply lt_of_mul_lt_mul_right _ qp.le
    linarith only [lower,aux]
  exact_mod_cast claim


/-- Two primes in the backward open interval give ordered offsets
even if there are intervening candidates in the defining infima. -/
lemma of_window (n : ℕ)
    (hh : 1 < ((Ioo (OMA.S_oeis_a087201.primorial n - Nat.nth Nat.Prime n ^ 2)
      (OMA.S_oeis_a087201.primorial n - 1)).filter Nat.Prime).card) :
    a n < Nat.nth Nat.Prime n ^ 2 := by
  let P := OMA.S_oeis_a087201.primorial n
  let q := Nat.nth Nat.Prime n
  let S := (Ioo (P-q^2) (P-1)).filter Nat.Prime
  have ordered (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) :
      a n < q^2 := by
    obtain ⟨ix,px⟩ := mem_filter.mp hx
    obtain ⟨iy,py⟩ := mem_filter.mp hy
    rw [mem_Ioo] at ix iy
    have := px.pos
    have hP : P = OMA.S_oeis_a087201.primorial n := rfl
    refine two_witnesses n (P-y) (P-x) (by omega) (by omega) (by omega) ?_ ?_ (by change P-x < q^2; omega)
    · rw [← hP,Nat.sub_sub_self (by omega)]
      exact py
    · rw [← hP,Nat.sub_sub_self (by omega)]
      exact px
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card_iff_nontrivial.mp hh
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ordered x y hx hy lt
  · exact ordered y x hy hx gt

/-- Total mass over equal length windows on the two sides. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let P := OMA.S_oeis_a087201.primorial n
    let q := Nat.nth Nat.Prime n
    3*(q:ℝ)^2 ≤ 2*((∑ m ∈ Ioo (P-q^2) (P-1), vonMangoldt m) +
      (∑ m ∈ Ioo (P+1) (P+q^2), vonMangoldt m))

/-- Only a bias towards the upper window needs to be controlled. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    let P := OMA.S_oeis_a087201.primorial n
    let q := Nat.nth Nat.Prime n
    2*((∑ m ∈ Ioo (P+1) (P+q^2), vonMangoldt m) -
      (∑ m ∈ Ioo (P-q^2) (P-1), vonMangoldt m)) ≤ (q:ℝ)^2

theorem main : H1 → H2 → OMA.R_oeis_a087201_R2.H1 := by
  intro mass bias n hn
  rcases le_or_gt n 6 with small | large
  · exact early n hn small
  have hq := next_ge n large
  have total := mass n large
  have skew := bias n large
  dsimp only at total skew
  have many := many_primes _ _ hq (enough_room n large) (log_prim n)
    (by linarith only [total,skew])
  exact of_window n (by omega)

end OMA.R_oeis_a087201_R2_H1_R2
