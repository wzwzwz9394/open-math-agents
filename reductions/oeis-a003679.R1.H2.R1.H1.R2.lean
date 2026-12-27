import OMAReductions.R_oeis_a003679_R1_H2_R1
import Mathlib

/-!
# A divisor sum test for the squarefree pentagonal tail

For n divisible by three the gaps can be oriented freely. This leads
to a pentagonal shift and a larger admissible interval. Otherwise use
triangular shifts in one residue class and pair complementary divisors.
The tests concern sums of the character modulo three and do not require
searching over the gap variables.
-/

namespace OMA.R_oeis_a003679_R1_H2_R1_H1_R2

open Finset ArithmeticFunction

/-- At n = 3m the shift is u(3u−1)/2 and the residual norm may be as large as u². -/
def H1 : Prop :=
  ∀ m : ℕ, 1000000 < 3*m → Squarefree (8*(3*m)+1) →
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    let P := fun u : ℕ => u*(3*u-1)/2
    let I := (range (m.sqrt+1)).filter (fun u => P u ≤ m ∧ m-P u ≤ u^2)
    0 < ∑ u ∈ I, ∑ d ∈ (m-P u).divisors, χ d

/-- Otherwise count divisors only up to the square root, weighting
each pair twice but counting the diagonal once. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Squarefree (8*n+1) → ¬ 3 ∣ n →
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    let B := fun t : ℕ => t*(t-1)/2
    let I := (range ((2*n).sqrt+2)).filter
      (fun t => t%3 = n%3 ∧ B t ≤ n ∧ 4*(n-B t) ≤ t^2)
    0 < ∑ t ∈ I, ∑ d ∈ (n-B t).divisors.filter (fun d => d*d ≤ n-B t),
      if d*d = n-B t then χ d else 2*χ d

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381781
-- Credit: @kumagi
-- The norm and gap lemmas are reused from my diagonal-slice argument.
lemma four_of_even (a b : ℤ) (h : 2 ∣ a^2+a*b+b^2) : 4 ∣ a^2+a*b+b^2 := by
  have red : (a : ZMod 2)^2 + a*b + b^2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using h :
      ((2:ℕ) : ℤ) ∣ a^2+a*b+b^2)
    push_cast at this
    exact this
  have chk : ∀ x y : ZMod 2, x^2+x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha,hb⟩ := chk _ _ red
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb
  refine ⟨x^2+x*y+y^2, ?_⟩
  rw [hx,hy]
  norm_num
  ring

/-- A collision on a square grid produces a positive multiple of p
strictly below 3p. Parity rules out 2p. -/
lemma grid {p : ℕ} (odd : p%2 = 1) (r : ZMod p) (root : r^2+r+1 = 0) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  let k := p.sqrt
  by_cases hsq : k*k = p
  · refine ⟨k,0,?_⟩
    simp [sq,← Nat.cast_mul,hsq]
  have small : (k:ℤ)^2 < (p:ℤ) := by
    rw [sq,← Nat.cast_mul]
    exact Int.ofNat_lt.mpr (lt_of_le_of_ne (Nat.sqrt_le p) hsq)
  let : NeZero p := ⟨by omega⟩
  let f : Fin (k+1) × Fin (k+1) → ZMod p := fun v => v.1.val - r*v.2.val
  have gap : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨⟨i,j⟩,⟨u,v⟩,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f gap
  let a : ℤ := (i.val:ℤ) - u.val
  let b : ℤ := (j.val:ℤ) - v.val
  have rel : (a:ZMod p) = r*b := by
    unfold a b
    push_cast
    dsimp only [f] at h
    linear_combination h
  have dvd : (p:ℤ) ∣ a^2+a*b+b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [rel]
    linear_combination (b:ZMod p)^2*root
  have ap : a^2 ≤ (k:ℤ)^2 := by
    have ar : -(k:ℤ) ≤ a ∧ a ≤ k := by unfold a; omega
    nlinarith [ar.1,ar.2]
  have bp : b^2 ≤ (k:ℤ)^2 := by
    have br : -(k:ℤ) ≤ b ∧ b ≤ k := by unfold b; omega
    nlinarith [br.1,br.2]
  have pos : 0 < a^2+a*b+b^2 := by
    by_contra! bad
    have az : a = 0 := by nlinarith [sq_nonneg (a+b),sq_nonneg b]
    have bz : b = 0 := by nlinarith
    exact ne (Prod.ext (Fin.ext (by change i.val = u.val; unfold a at az; omega)) (Fin.ext (by change j.val = v.val; unfold b at bz; omega)))
  have top : a^2+a*b+b^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (a-b)]
  obtain ⟨m,hm⟩ := dvd
  rw [hm] at pos top
  have mpos : 0 < m := by by_contra! hh; nlinarith
  have mlt : m < 3 := by by_contra! hh; nlinarith
  refine ⟨a,b,?_⟩
  rcases (by omega : m = 1 ∨ m = 2) with e|e
  · simpa [e] using hm
  · rw [e] at hm
    have := four_of_even a b (by omega)
    omega

lemma prime_norm {p : ℕ} (hp : p.Prime) (ok : p%3 ≠ 2) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (p:ℤ) := by
  by_cases he : p = 3
  · subst p; exact ⟨1,1,by norm_num⟩
  have odd : p%2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have nd : ¬3 ∣ p := fun h =>
    (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have nu : (u : ZMod p) ≠ 1 := by
    intro h
    have : u = 1 := Units.ext h
    simp [this] at hu
  have cube : (u : ZMod p)^3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    simpa using congrArg (fun x : (ZMod p)ˣ => x.val) this
  apply grid odd (u:ZMod p)
  apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1) = 0 by
    linear_combination cube)).resolve_left
  exact sub_ne_zero.mpr nu

lemma norm_mul (m n : ℕ)
    (hm : ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)) (hn : ∃ a b : ℤ, a^2+a*b+b^2 = (n:ℤ)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = ((m*n:ℕ):ℤ) := by
  obtain ⟨a,b,hab⟩ := hm
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨a*c-b*d,a*d+b*c+b*d,?_⟩
  rw [Nat.cast_mul,← hab,← hcd]
  ring

theorem norm_of_parity (D : ℕ)
    (h : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p)) :
    ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ) := by
  by_cases hd : D = 0
  · exact ⟨0,0,by simp [hd]⟩
  let P (m : ℕ) := ∃ a b : ℤ, a^2+a*b+b^2 = (m:ℤ)
  have unit : P 1 := ⟨1,0,by norm_num⟩
  change P D
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hd]
  refine Finset.prod_induction _ P norm_mul unit ?_
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  by_cases e : p%3 = 2
  · obtain ⟨j,hj⟩ := h p pp e
    rw [hj,pow_add]
    exact ⟨(p^j:ℕ),0,by simp [sq]⟩
  · have aux (k : ℕ) : P (p^k) := by
      induction k with
      | zero => simpa using unit
      | succ k ih =>
        rw [pow_succ]
        exact norm_mul _ _ ih (prime_norm pp e)
    exact aux _

lemma inert_zero {p : ℕ} [Fact p.Prime] (he : p%3 = 2)
    (a b : ZMod p) (h : a^2+a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  let r := a/b
  have root : r^2+r+1 = 0 := by
    unfold r
    field_simp
    linear_combination h
  have r3 : r^3 = 1 := by linear_combination (r-1)*root
  have rn : r ≠ 0 := fun hh => by simp [hh] at r3
  have e := ZMod.pow_card_sub_one_eq_one rn
  rw [show p-1 = 3*(p/3)+1 by omega, pow_succ,pow_mul,r3,one_pow,one_mul] at e
  rw [e] at root
  have d : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    norm_num at root ⊢
    exact root
  have := (Nat.dvd_prime Nat.prime_three).mp d
  have := hp.two_le
  omega

lemma parity_of_norm (D : ℕ) (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p) := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro p hp he
    by_cases hd : D = 0
    · simp [hd]
    by_cases dv : p ∣ D
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a,b,h⟩ := norm
      have red : (a:ZMod p)^2 + a*b + b^2 = 0 := by
        have co := congrArg (fun k : ℤ => (k:ZMod p)) h
        push_cast at co
        exact co.trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
      obtain ⟨ha,hb⟩ := inert_zero he _ _ red
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
      let m := (u^2+u*v+v^2).toNat
      have nn : 0 ≤ u^2+u*v+v^2 := by nlinarith [sq_nonneg (u+v)]
      have mnorm : u^2+u*v+v^2 = (m:ℤ) := (Int.toNat_of_nonneg nn).symm
      have dm : D = p^2*m := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [← h,hu,hv,← mnorm]
        ring
      have mn : m ≠ 0 := by intro e; simp [e] at dm; contradiction
      have smaller : m < D := by
        rw [dm]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero mn) (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨t,ht⟩ := ih m smaller ⟨u,v,mnorm⟩ p hp he
      rw [dm,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) mn, Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,hp.factorization_self,ht]
      exact ⟨1+t,by simp; omega⟩
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]

lemma gaps (a b : ℤ) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u^2+u*v+v^2 = a^2+a*b+b^2 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · exact ⟨a,b,ha,hb,rfl⟩
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-b,hc,by omega,by ring⟩
      · exact ⟨-(a+b),a,by omega,ha,by ring⟩
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ a+b
      · exact ⟨a+b,-a,hc,by omega,by ring⟩
      · exact ⟨-(a+b),b,by omega,hb,by ring⟩
    · exact ⟨-a,-b,by omega,by omega,by ring⟩

lemma chi_mul (x y : ℕ) :
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    χ (x*y) = χ x * χ y := by
  intro χ
  unfold χ
  rw [Nat.mul_mod]
  have hx : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  have hy : y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 := by omega
  rcases hx with h|h|h <;> rcases hy with k|k|k <;> rw [h,k] <;> decide

lemma character_support (D : ℕ) :
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    (∑ d ∈ D.divisors, χ d) ≠ 0 →
      ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a^2+a*b+b^2 = (D:ℤ) := by
  intro χ nonzero
  have hd : D ≠ 0 := by intro e; simp [e] at nonzero
  let f : ArithmeticFunction ℤ := ⟨χ,by rfl⟩
  have fm : f.IsMultiplicative := ⟨by rfl,fun {_ _} _ => chi_mul _ _⟩
  let g : ArithmeticFunction ℤ := (zeta : ArithmeticFunction ℤ) * f
  have gm : g.IsMultiplicative := isMultiplicative_zeta.natCast.mul fm
  have gn : g D ≠ 0 := by
    unfold g
    rw [coe_zeta_mul_apply]
    exact nonzero
  have par : ∀ p : ℕ, p.Prime → p%3 = 2 → Even (D.factorization p) := by
    intro p hp h2
    by_cases dv : p ∣ D
    · by_contra bad
      apply gn
      rw [gm.multiplicative_factorization g hd]
      unfold Finsupp.prod
      apply Finset.prod_eq_zero (show p ∈ D.factorization.support from
        Nat.mem_primeFactors.mpr ⟨hp,dv,hd⟩)
      change g (p ^ D.factorization p) = 0
      unfold g
      rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      have hχ : f p = -1 := by change χ p = -1; simp [χ,h2]
      have pw (i : ℕ) : f (p^i) = (-1)^i := by
        induction i with
        | zero => simp [fm.map_one]
        | succ i ih =>
          rw [pow_succ, pow_succ, show f (p^i*p) = f (p^i)*f p from chi_mul _ _, ih,hχ]
      simp_rw [pw]
      have even : Even (D.factorization p+1) := by simp [Nat.even_iff] at bad ⊢; omega
      have he := geom_sum_mul (-1:ℤ) (D.factorization p+1)
      rw [even.neg_one_pow] at he
      linarith
    · simp [Nat.factorization_eq_zero_of_not_dvd dv]
  obtain ⟨a,b,h⟩ := norm_of_parity D par
  obtain ⟨u,v,hu,hv,hg⟩ := gaps a b
  exact ⟨u,v,hu,hv,hg.trans h⟩

/-- Conversely every positive norm contributes a strictly positive
weight. In particular there is no cancellation between represented shifts. -/
theorem positive_weight (D : ℕ) (hd : D ≠ 0)
    (norm : ∃ a b : ℤ, a^2+a*b+b^2 = (D:ℤ)) :
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    0 < ∑ d ∈ D.divisors, χ d := by
  intro χ
  let f : ArithmeticFunction ℤ := ⟨χ,by rfl⟩
  have fm : f.IsMultiplicative := ⟨by rfl,fun {_ _} _ => chi_mul _ _⟩
  let g : ArithmeticFunction ℤ := (zeta : ArithmeticFunction ℤ) * f
  have gm : g.IsMultiplicative := isMultiplicative_zeta.natCast.mul fm
  suffices 0 < g D by
    unfold g at this
    rw [coe_zeta_mul_apply] at this
    exact this
  rw [gm.multiplicative_factorization g hd]
  unfold Finsupp.prod
  apply Finset.prod_pos
  intro p mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := D) mem
  change 0 < g (p ^ D.factorization p)
  unfold g
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  have pw (i : ℕ) : f (p^i) = (f p)^i := by
    induction i with
    | zero => simp [fm.map_one]
    | succ i ih =>
      rw [pow_succ, pow_succ, show f (p^i*p) = f (p^i)*f p from chi_mul _ _, ih]
  simp_rw [pw]
  by_cases h2 : p%3 = 2
  · have hχ : f p = -1 := by change χ p = -1; simp [χ,h2]
    have even := parity_of_norm D norm p hp h2
    have he := geom_sum_mul (-1:ℤ) (D.factorization p+1)
    rw [pow_succ, even.neg_one_pow] at he
    rw [hχ]
    linarith
  · have hχ : 0 ≤ f p := by
      change 0 ≤ χ p
      simp [χ,h2]
      split <;> norm_num
    exact Finset.sum_pos' (fun _ _ => pow_nonneg hχ _)
      ⟨0,by simp,by simp⟩

/-- For D ≡ 1 mod 3 the character is constant on each pair d,D/d. -/
lemma fold_divisors (D : ℕ) (hD : D%3 = 1) :
    let χ := fun d : ℕ => if d%3 = 1 then (1:ℤ) else if d%3 = 2 then -1 else 0
    (∑ d ∈ D.divisors.filter (fun d => d*d ≤ D), if d*d = D then χ d else 2*χ d) =
      ∑ d ∈ D.divisors, χ d := by
  intro χ
  let w : ℕ → ℤ := fun d =>
    if d*d ≤ D then (if d*d = D then χ d else 2*χ d) else 0
  have hd : D ≠ 0 := by omega
  have flip (d : ℕ) (h : d ∈ D.divisors) : D/d ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp h).1,hd⟩
  have inv (d : ℕ) (h : d ∈ D.divisors) : D/(D/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp h).1 hd
  have same : ∑ d ∈ D.divisors, w (D/d) = ∑ d ∈ D.divisors, w d := by
    refine Finset.sum_bij (fun d _ => D/d) flip ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb e
      exact (inv a ha).symm.trans ((congrArg (fun x => D/x) e).trans (inv b hb))
    · intro a ha
      exact ⟨_,flip a ha,inv a ha⟩
  have pair (d : ℕ) (mem : d ∈ D.divisors) : w d + w (D/d) = 2*χ d := by
    let e := D/d
    have eq : e*d = D := Nat.div_mul_cancel (Nat.mem_divisors.mp mem).1
    have ch : χ e = χ d := by
      have prod : χ e * χ d = 1 := by
        rw [← show χ (e*d) = χ e * χ d from chi_mul _ _, eq]
        simp [χ,hD]
      unfold χ at prod ⊢
      split_ifs at prod ⊢ <;> norm_num at *
    have dp : 0 < d := Nat.pos_of_mem_divisors mem
    have ep : 0 < e := Nat.pos_of_mem_divisors (flip d mem)
    change w d + w e = _
    unfold w
    rw [ch]
    rcases lt_trichotomy d e with h|h|h
    · have d1 : d*d < D := by nlinarith
      have e1 : D < e*e := by nlinarith
      simp [d1.le,d1.ne,not_le.mpr e1]
    · have d1 : d*d = D := by rw [← eq, h]
      have e1 : e*e = D := by rw [← eq, h]
      simp [d1,e1,two_mul]
    · have d1 : D < d*d := by nlinarith
      have e1 : e*e < D := by nlinarith
      simp [e1.le,e1.ne,not_le.mpr d1]
  have sums := Finset.sum_congr (s₁ := D.divisors) rfl pair
  rw [Finset.sum_add_distrib, same, ← Finset.mul_sum] at sums
  rw [Finset.sum_filter]
  change ∑ d ∈ D.divisors, w d = _
  linarith

lemma twice_shift (t : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 3) :
    2*((t*(c*t-1)/2:ℕ):ℤ) = (t:ℤ)*(c*t-1) := by
  by_cases ht : t = 0
  · simp [ht]
  have h : 2 ∣ t*(c*t-1) := by
    rcases Nat.even_or_odd t with ⟨k,hk⟩|⟨k,hk⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by rcases hc with rfl|rfl <;> omega) _
  have eq := congrArg (fun a : ℕ => (a:ℤ)) (Nat.mul_div_cancel' h)
  have pos : 1 ≤ c*t := by rcases hc with rfl|rfl <;> omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.ofNat_sub pos, Nat.cast_one] using eq

/-- Multiplying the norm by three and putting the larger coefficient
first makes the cone constraint simply a ≤ u. -/
lemma triple_shift {m u : ℕ} (le : u*(3*u-1)/2 ≤ m)
    (sz : m-u*(3*u-1)/2 ≤ u^2) {a b : ℤ} (hb : 0 ≤ b) (ba : b ≤ a)
    (eq : a^2+a*b+b^2 = ((m-u*(3*u-1)/2 : ℕ):ℤ)) :
    ∃ t x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x+2*y ≤ t ∧ 3 ∣ t-x-2*y ∧
      2*((3*m:ℕ):ℤ) = t*(t-1) + 2*(x^2+x*y+y^2) := by
  have sz' : a^2+a*b+b^2 ≤ (u:ℤ)^2 := by rw [eq]; exact_mod_cast sz
  have au : a ≤ u := by nlinarith
  refine ⟨3*u,a+2*b,a-b,by omega, by omega,by omega,⟨(u:ℤ)-a, by ring⟩,?_⟩
  rw [Int.ofNat_sub le] at eq
  push_cast
  have t := twice_shift u 3 (Or.inr rfl)
  simp only [Nat.cast_ofNat] at t
  linarith only [eq,t]

lemma ordinary_shift {n t : ℕ} (nt : t%3 = n%3) (le : t*(t-1)/2 ≤ n)
    (sz : 4*(n-t*(t-1)/2) ≤ t^2) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : a^2+a*b+b^2 = ((n-t*(t-1)/2:ℕ):ℤ)) :
    ∃ t x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x+2*y ≤ t ∧ 3 ∣ t-x-2*y ∧
      2*(n:ℤ) = t*(t-1) + 2*(x^2+x*y+y^2) := by
  have sz' : 4*(a^2+a*b+b^2) ≤ (t:ℤ)^2 := by rw [eq]; exact_mod_cast sz
  have ab : a+2*b ≤ t := by nlinarith [sq_nonneg a]
  have ba : b+2*a ≤ t := by nlinarith [sq_nonneg b]
  rw [Int.ofNat_sub le] at eq
  have shift := twice_shift t 1 (Or.inl rfl)
  simp only [Nat.cast_one,one_mul] at shift
  have form : 2*(n:ℤ) = (t:ℤ)*(t-1) + 2*(a^2+a*b+b^2) := by linarith only [shift,eq]
  have div : 3 ∣ ((t:ℤ)-a-2*b)*(t-b-2*a) := by
    obtain ⟨k,hk⟩ : (3:ℤ) ∣ 2*(n:ℤ)+t := by omega
    refine ⟨k-t*(a+b)+a*b,?_⟩
    linear_combination hk - form
  rcases Int.prime_three.dvd_mul.mp div with h|h
  · exact ⟨t,a,b,ha,hb,ab,h,form⟩
  · exact ⟨t,b,a,hb,ha,ba,h,by linear_combination form⟩

lemma residue {n t : ℕ} (nd : ¬3 ∣ n) (nt : t%3 = n%3) (le : t*(t-1)/2 ≤ n) :
    (n-t*(t-1)/2)%3 = 1 := by
  have pos : 1 ≤ t := by omega
  have e : (2*(t*(t-1)/2))%3 = (t%3*((t-1)%3))%3 := by
    rw [← Nat.mul_mod]
    exact congrArg (fun x : ℕ => x%3) (by
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd t with ⟨k,h⟩|⟨k,h⟩
      · exact dvd_mul_of_dvd_left (by omega) _
      · exact dvd_mul_of_dvd_right (by omega) _)
  rcases (by omega : (t%3 = 1 ∧ (t-1)%3 = 0) ∨ (t%3 = 2 ∧ (t-1)%3 = 1)) with h|h <;>
    rw [h.1,h.2] at e <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a003679_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn sf
  by_cases h : 3 ∣ n
  · obtain ⟨m,rfl⟩ := h
    obtain ⟨u,mem,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁ m hn sf).ne'
    obtain ⟨_,le,sz⟩ := Finset.mem_filter.mp mem
    obtain ⟨a,b,ha,hb,eq⟩ := character_support (m-u*(3*u-1)/2) hu
    rcases le_total b a with hba|hab
    · exact triple_shift le sz hb hba eq
    · exact triple_shift le sz ha hab (by linear_combination eq)
  · obtain ⟨t,mem,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₂ n hn sf h).ne'
    obtain ⟨_,nt,le,sz⟩ := Finset.mem_filter.mp mem
    have full := (fold_divisors _ (residue h nt le)).symm.trans_ne ht
    obtain ⟨a,b,ha,hb,eq⟩ := character_support _ full
    exact ordinary_shift nt le sz ha hb eq

end OMA.R_oeis_a003679_R1_H2_R1_H1_R2
