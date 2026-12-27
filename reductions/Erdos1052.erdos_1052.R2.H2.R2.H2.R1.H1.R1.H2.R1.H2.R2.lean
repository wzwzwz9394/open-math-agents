import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-
For distinct odd primes f and r dividing a we prove that 2^v_f(a) < 4c.
The proof splits factors of the seed by removing the largest prime at
each step. With a = D f^j r, the quotients

  ((2^(D f^i))^r + 1) / (2^(D f^i) + 1)

form a divisibility chain. Each successive ratio strictly exceeds its
corresponding power of two. After splitting, each such ratio therefore
costs an extra factor of two in the multiplicative weight n times the
odd part of n.

Consequently the smooth quotient a/d ranges over a finite set unless
a has only one odd prime factor. In that case d and a have a common
power of two and their odd parts are powers of the given prime ell.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R2
open Finset

/-- Split off the factor X by peeling the odd primes in descending order.
The primes assigned to Y still satisfy their own exact balance. -/
private theorem peel (S : Finset ℕ) (prime : ∀ s ∈ S, s.Prime ∧ 3 ≤ s)
    (X Y n : ℕ) (eq : X * Y * (∏ s ∈ S, (1+s)) = n * ∏ s ∈ S, s) :
    ∃ m l : ℕ, ∃ T ⊆ S, m*l = n ∧ X ≤ m ∧ Y * (∏ s ∈ T, (1+s)) = l * ∏ s ∈ T, s := by
  induction S using Finset.induction_on_max generalizing X Y with
  | empty => exact ⟨X,Y,∅,Subset.rfl,by simpa using eq,le_rfl,by simp⟩
  | insert p S top ih =>
    have np : p ∉ S := fun h => (top p h).false
    have hp := prime p (mem_insert_self p S)
    have sub : S ⊆ insert p S := subset_insert _ _
    have ps : ∀ s ∈ S, s.Prime ∧ 3 ≤ s := fun s h => prime s (sub h)
    rw [prod_insert np, prod_insert np] at eq
    have div : p ∣ X*Y * ((1+p)* ∏ s ∈ S, (1+s)) := by
      rw [eq]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    have notD : ¬ p ∣ ((1+p)* ∏ s ∈ S, (1+s)) := by
      intro d
      rcases hp.1.dvd_mul.mp d with h | h
      · have := (Nat.dvd_add_left (dvd_refl p)).mp h
        exact hp.1.not_dvd_one this
      obtain ⟨s,hs,ds⟩ := (Prime.dvd_finsetProd_iff hp.1.prime _).mp h
      have so := (ps s hs).1.eq_two_or_odd
      have po := hp.1.eq_two_or_odd
      have := top s hs
      have := Nat.le_of_dvd (by omega : 0 < 1+s) ds
      have := (ps s hs).2
      omega
    rcases hp.1.dvd_mul.mp ((hp.1.dvd_mul.mp div).resolve_right notD) with hx | hy
    · obtain ⟨x,rfl⟩ := hx
      have e : x*(1+p)*Y*(∏ s ∈ S, (1+s)) = n * ∏ s ∈ S,s := by
        apply Nat.eq_of_mul_eq_mul_left hp.1.pos
        convert eq using 1 <;> ac_rfl
      obtain ⟨m,l,T,hT,ml,hm,ht⟩ := ih ps _ _ e
      exact ⟨m,l,T,hT.trans sub,ml,by nlinarith,ht⟩
    · obtain ⟨y,rfl⟩ := hy
      have e : X*(y*(1+p))*(∏ s ∈ S, (1+s)) = n * ∏ s ∈ S,s := by
        apply Nat.eq_of_mul_eq_mul_left hp.1.pos
        convert eq using 1 <;> ac_rfl
      obtain ⟨m,l,T,hT,ml,hm,ht⟩ := ih ps _ _ e
      refine ⟨m,l,insert p T,insert_subset_insert p hT,ml,hm,?_⟩
      have nt : p ∉ T := fun h => np (hT h)
      rw [prod_insert nt, prod_insert nt]
      convert congrArg (p * ·) ht using 1 <;> ac_rfl

/-- A factor above a dyadic cut costs at least one bit, charging its
odd part as well. This cost is multiplicative. -/
private theorem charge {m k : ℕ} (h : 2^k < m) :
    2 * 2^k ≤ m * (m / 2 ^ m.factorization 2) := by
  have mp : 0 < m := (Nat.two_pow_pos _).trans h
  have pos := Nat.ordCompl_pos 2 mp.ne'
  by_cases e : m / 2 ^ m.factorization 2 = 1
  · have eq := Nat.ordProj_mul_ordCompl_eq_self m 2
    rw [e,mul_one] at eq
    have step : k < m.factorization 2 := by
      by_contra! no
      exact h.not_ge (eq.ge.trans (Nat.pow_le_pow_right (by decide) no))
    rw [e,mul_one,mul_comm,←pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) step).trans eq.le
  · rw [mul_comm 2]
    exact Nat.mul_le_mul h.le (by omega)

/-- The two odd exponents share just the first factor. -/
private theorem plus_gcd {f r : ℕ} (fo : Odd f) (ro : Odd r) (co : f.Coprime r)
    (X : ℕ) : Nat.gcd (X^f+1) (X^r+1) = X+1 := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd ?_ ?_)
  · let g := Nat.gcd (X^f+1) (X^r+1)
    have aux (i : ℕ) (hi : Odd i) (hi' : g ∣ X^i+1) :
        orderOf (-(X : ZMod g)) ∣ i := by
      have e := (ZMod.natCast_eq_zero_iff _ _).mpr hi'
      push_cast at e
      apply orderOf_dvd_of_pow_eq_one
      rw [hi.neg_pow]
      linear_combination -e
    have d := Nat.dvd_gcd (aux _ fo (Nat.gcd_dvd_left ..)) (aux _ ro (Nat.gcd_dvd_right ..))
    rw [co.gcd_eq_one] at d
    have e := orderOf_dvd_iff_pow_eq_one.mp d
    rw [pow_one] at e
    apply (ZMod.natCast_eq_zero_iff (X+1) g).mp
    push_cast
    linear_combination -e
  · simpa using fo.nat_add_dvd_pow_add_pow X 1
  · simpa using ro.nat_add_dvd_pow_add_pow X 1

/-- Consecutive quotients along a second, coprime, odd direction divide
one another. -/
private theorem rectangle {f r X B C : ℕ} (fo : Odd f) (ro : Odd r) (co : f.Coprime r)
    (b : X^r+1 = (X+1)*B) (c : (X^f)^r+1 = (X^f+1)*C) : B ∣ C := by
  have h : X+1 ∣ X^f+1 := by simpa using fo.nat_add_dvd_pow_add_pow X 1
  obtain ⟨D,hd⟩ := h
  have g := plus_gcd fo ro co X
  rw [hd,b,Nat.gcd_mul_left] at g
  have cop : D.Coprime B := Nat.eq_of_mul_eq_mul_left (by omega : 0 < X+1) (by simpa using g)
  have div : X^r+1 ∣ (X^f)^r+1 := by
    rw [←pow_mul,mul_comm f r,pow_mul]
    simpa using fo.nat_add_dvd_pow_add_pow (X^r) 1
  rw [b,c,hd,mul_assoc] at div
  exact cop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by omega : 0 < X+1)).mp div)

/-- Normalised quotients increase strictly as the base grows. -/
private theorem gap {X Y V P B C : ℕ} (x : 2 ≤ X) (y : 2*X ≤ Y) (v : 4 ≤ V)
    (b : X*V+1 = (X+1)*B) (c : Y*(V*P)+1 = (Y+1)*C) : B*P < C := by
  have h : B*(Y+1) < Y*V := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < X+1)).mp
    rw [←mul_assoc,←b]
    nlinarith only [Nat.mul_le_mul_right V y, Nat.mul_le_mul_left Y v,
      show 2 ≤ Y by omega]
  apply (Nat.mul_lt_mul_left (by omega : 0 < Y+1)).mp
  rw [←c]
  nlinarith only [Nat.mul_le_mul_right P h.le]


private theorem quotient_step {f r D B C : ℕ}
    (f2 : 2 ≤ f) (r3 : 3 ≤ r) (fo : Odd f) (ro : Odd r) (co : f.Coprime r)
    (dp : 0 < D)
    (b : (2^D)^r+1 = (2^D+1)*B)
    (c : (2^(D*f))^r+1 = (2^(D*f)+1)*C) :
    ∃ R : ℕ, C = B * R ∧ 2^(D*f*(r-1)-D*(r-1)) < R := by
  have c' := c
  rw [pow_mul] at c'
  obtain ⟨R,hR⟩ := rectangle fo ro co b c'
  refine ⟨R,hR,?_⟩
  have dx : D+1 ≤ D*f := by nlinarith
  have grow : 2*2^D ≤ 2^(D*f) := by
    rw [mul_comm,←pow_succ]; exact Nat.pow_le_pow_right (by decide) dx
  have v : 4 ≤ 2^(D*(r-1)) := by
    change 2^2 ≤ (2:ℕ)^_
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [show 2 ≤ r-1 by omega])
  have h₁ : 2^D * 2^(D*(r-1)) + 1 = (2^D+1)*B := by
    rw [←pow_add,show D+D*(r-1) = D*r by rw [add_comm,←Nat.mul_succ,show (r-1).succ = r by omega]]
    rwa [←pow_mul] at b
  have h₂ : 2^(D*f) * (2^(D*(r-1)) * 2^(D*f*(r-1)-D*(r-1))) + 1 = (2^(D*f)+1)*C := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.mul_le_mul_right (r-1) (show D ≤ D*f by omega)),
        ←pow_add,show D*f+D*f*(r-1) = D*f*r by rw [add_comm,←Nat.mul_succ,show (r-1).succ = r by omega]]
    rwa [←pow_mul] at c
  have g := gap (Nat.le_pow dp) grow v h₁ h₂
  rw [hR] at g
  exact Nat.lt_of_mul_lt_mul_left g

/-- For an odd f and a coprime odd r both larger than one,
each layer of f gives a separate strict cut. -/
private theorem layers {f r D : ℕ}
    (f2 : 2 ≤ f) (r3 : 3 ≤ r) (fo : Odd f) (ro : Odd r) (co : f.Coprime r)
    (dp : 0 < D)
    (j B W n : ℕ) (S : Finset ℕ)
    (prime : ∀ s ∈ S, s.Prime ∧ 3 ≤ s)
    (b : (2^(D*f^j))^r+1 = (2^(D*f^j)+1)*B)
    (bal : B*W*(∏ s ∈ S, (1+s)) = n * ∏ s ∈ S, s) :
    2^j * 2^(D*f^j*(r-1)) * W ≤ 2*(n * (n / 2^n.factorization 2)) := by
  induction j generalizing B n S with
  | zero =>
    simp only [pow_zero,mul_one,one_mul] at *
    have base : 2^(D*(r-1)) ≤ 2*B := by
      have e : 2^D*2^(D*(r-1)) + 1 = (2^D+1)*B := by
        rw [←pow_add,show D+D*(r-1) = D*r by rw [add_comm,←Nat.mul_succ,show (r-1).succ = r by omega]]
        rwa [←pow_mul] at b
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos D)
      nlinarith [Nat.mul_le_mul_right B (Nat.two_pow_pos D)]
    have lo : B*W ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ (Finset.prod_pos (s:=S) (f:=fun s => s) (fun s hs => (prime s hs).1.pos))
      rw [←bal]
      exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun s _ => Nat.le_add_left s 1))
    have more : n ≤ n*(n/2^n.factorization 2) := by
      by_cases hn : n = 0
      · simp [hn]
      exact Nat.le_mul_of_pos_right n (Nat.ordCompl_pos 2 hn)
    exact (Nat.mul_le_mul_right W base).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (lo.trans more))
  | succ j ih =>
    obtain ⟨A,a⟩ : 2^(D*f^j)+1 ∣ (2^(D*f^j))^r+1 := by
      simpa using ro.nat_add_dvd_pow_add_pow (2^(D*f^j)) 1
    rw [pow_succ f,←mul_assoc] at b ⊢
    obtain ⟨R,br,big⟩ := quotient_step f2 r3 fo ro co (Nat.mul_pos dp (pow_pos (by omega) j)) a b
    rw [br, mul_comm A R,mul_assoc R A W] at bal
    obtain ⟨m,l,T,hT,ml,hm,ht⟩ := peel S prime _ _ _ bal
    have lo := ih A l T (fun s h => prime s (hT h)) a ht
    have hi := charge (big.trans_le hm)
    have ex : D*f^j*(r-1) ≤ D*f^j*f*(r-1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    rw [←ml,Nat.ordCompl_mul]
    convert Nat.mul_le_mul hi lo using 1
    · rw [pow_succ 2 j]
      conv_lhs => rw [←Nat.sub_add_cancel ex, pow_add]
      ring
    · ring


/-- Removing the factor at two leaves a product at least c. -/
private theorem residual {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    ∃ U : ℕ, c ≤ U ∧
      (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*U := by
  have hb : (2:ℕ)^a*c ≠ 0 := mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'
  have nd : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
  have mem : 2 ∈ (2^a*c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _,hb⟩
  have fac : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd nd, Nat.add_zero]
  let T := (2^a*c).primeFactors.erase 2
  refine ⟨∏ p ∈ T, (1+p^(2^a*c).factorization p),?_,?_⟩
  · have e := Nat.prod_primeFactors_pow_factorization hb
    rw [← Finset.mul_prod_erase _ _ mem,fac] at e
    have e' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) e
    exact e'.le.trans (Finset.prod_le_prod' (fun i _ => Nat.le_add_left _ 1))
  · rw [← Finset.mul_prod_erase _ _ mem,fac,add_comm 1]
    
/-- If a second odd prime divides a then the exponent of the first
one is uniformly bounded in terms of the fixed core alone. -/
theorem mixed_bound {a c f r j : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (prime : ∀ s ∈ S, s.Prime ∧ 3 ≤ s)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*(∏ s ∈ S, s))
    (f2 : 2 ≤ f) (r3 : 3 ≤ r) (fo : Odd f) (ro : Odd r) (co : f.Coprime r)
    (fd : f^j ∣ a) (rd : r ∣ a) : 2^j < 4*c := by
  obtain ⟨D,eq⟩ := (co.pow_left j).mul_dvd_of_dvd_of_dvd fd rd
  rw [mul_comm _ D,←mul_assoc] at eq
  have dp : 0 < D := Nat.pos_of_ne_zero (by intro z; simp [z] at eq;omega)
  obtain ⟨U,cu,hU⟩ := residual ha hc
  let L := D*f^j
  obtain ⟨B,b⟩ : 2^L+1 ∣ (2^L)^r+1 := by
    simpa using ro.nat_add_dvd_pow_add_pow (2^L) 1
  have iden : 2^a+1 = (2^L+1)*B := by rw [eq,pow_mul 2 (D*f^j)]; exact b
  let W := (2^L+1)*U
  have seed : B*W*(∏ s ∈ S, (1+s)) = 2*(2^a*c)*(∏ s ∈ S,s) := by
    rw [hU,iden] at bal
    unfold W
    convert bal using 1
    ac_rfl
  have bound := layers f2 r3 fo ro co dp j B W _ S prime b seed
  have oddpart : (2*(2^a*c))/(2^(2*(2^a*c)).factorization 2) = c := by
    have nd : ¬ 2 ∣ c := by obtain ⟨z,hz⟩ := hc; omega
    rw [show 2*(2^a*c) = 2^(a+1)*c by rw [pow_succ];ac_rfl,
      Nat.factorization_mul (Nat.two_pow_pos _).ne' hc.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd nd, Nat.add_zero,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  rw [oddpart] at bound
  have wlt : 2^L*c < W := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hc.pos).trans_le (Nat.mul_le_mul_left _ cu)
  have split : 2^(D*f^j*(r-1))*2^L = 2^a := by
    rw [←pow_add,eq]
    unfold L
    rw [←Nat.mul_succ,show (r-1).succ = r by omega]
  apply (Nat.mul_lt_mul_right (by have := hc.pos; positivity : 0 < 2^a*c)).mp
  calc
    _ = 2^j * 2^(D*f^j*(r-1)) * (2^L*c) := by rw [←split];ring
    _ < 2^j * 2^(D*f^j*(r-1)) * W := Nat.mul_lt_mul_of_pos_left wlt (by positivity)
    _ ≤ 2*(2*(2^a*c)*c) := bound
    _ = _ := by ring

private theorem smooth_cut {a h M c : ℕ} (ha : 0 < a) (ho : Odd h) (hd : h ∣ a)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ M)
    (cap : ∀ p : ℕ, p.Prime → Odd p → p ∣ a → 2^a.factorization p < 4*c) :
    h ≤ ((M+1)^(4*c))^(M+1) := by
  have sub : h.primeFactors ⊆ range (M+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le
      (smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have term (p : ℕ) (hp : p ∈ h.primeFactors) : p^h.factorization p ≤ (M+1)^(4*c) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have ub := cap p pp (ho.of_dvd_nat pd) (pd.trans hd)
    have v : h.factorization p ≤ a.factorization p :=
      ((Nat.factorization_le_iff_dvd ho.pos.ne' ha.ne').mpr hd) p
    have low : a.factorization p < 2^a.factorization p := Nat.lt_two_pow_self
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (smooth p pp pd)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have prod : (∏ p ∈ h.primeFactors, p^h.factorization p) ≤
      ∏ _ ∈ h.primeFactors, (M+1)^(4*c) := Finset.prod_le_prod' term
  rw [←Nat.prod_primeFactors_pow_factorization ho.pos.ne',Finset.prod_const] at prod
  have size : h.primeFactors.card ≤ M+1 := by simpa using Finset.card_le_card sub
  exact prod.trans (Nat.pow_le_pow_right (by positivity) size)

private theorem binary_part {d f : ℕ} (dp : 0 < d)
    (one : ∀ p : ℕ, p.Prime → Odd p → p ∣ d → p = f) :
    ∃ s w : ℕ, d = 2^s * f^w := by
  obtain ⟨s,b,nb,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd dp.ne' 2 (by decide)
  have bp : b ≠ 0 := by intro h; rw [h] at nb; exact nb (dvd_zero _)
  have be : b = f^b.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd bp
    intro p pp pd
    have ne : p ≠ 2 := by intro he; subst p; exact nb pd
    exact one p pp (Nat.odd_iff.mpr (pp.eq_two_or_odd.resolve_left ne))
      (by rw [e]; exact dvd_mul_of_dvd_right pd _)
  exact ⟨s,b.primeFactorsList.length,by rw [←be,e]⟩

private theorem collect_bounds (P : ℕ → ℕ → Prop) (N : ℕ) (h : ∀ i, ∃ b, P i b) :
    ∃ B, ∀ i ≤ N, ∃ b ≤ B, P i b := by
  choose b hb using h
  exact ⟨(range (N+1)).sup b, fun i hi =>
    ⟨b i, Finset.le_sup (f:=b) (mem_range.mpr (by omega)), hb i⟩⟩


/-- A fixed odd order quotient, with a uniform multiplicity bound on
every odd prime of the exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ h : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, Odd h →
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    (∀ t : ℕ, t.Prime → Odd t → t ∣ a → 2^a.factorization t < 4*c) →
    ∀ q ∈ S, q ∣ 2^a+1 →
    let d := orderOf (2 : ZMod q)/2
    a = d*h →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
    ∀ ell j z : ℕ, ell.Prime → 2 ≤ j → max c 2 ≤ ell^j → ell^j ∣ h →
      z ∈ S → z ≠ q → z ∣ 2^a+1 → ¬z ∣ 1+q → orderOf (-(2^d : ZMod z)) = ell^j →
      min (min p r) z ≤ B

/-- A single fixed odd prime. The exponent and the half-order now lie
on the same prime-power sequence, with a common power of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ ell : ℕ, ∃ B : ℕ, ∀ s v w : ℕ, ell.Prime → Odd ell →
    let a := 2^s * ell^v
    let d := 2^s * ell^w
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    4*c ≤ 2^v → ∀ S : Finset ℕ,
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S, t) →
    ∀ q ∈ S, q ∣ 2^a+1 → orderOf (2 : ZMod q)/2 = d →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
    ∀ j z : ℕ, 2 ≤ j → max c 2 ≤ ell^j → w+j ≤ v →
      z ∈ S → z ≠ q → z ∣ 2^a+1 → ¬z ∣ 1+q → orderOf (-(2^d : ZMod z)) = ell^j →
      min (min p r) z ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro fixed single c hc powerful M
  obtain ⟨B₁,h₁⟩ := collect_bounds _ (((M+1)^(4*c))^(M+1)) (fixed c hc powerful)
  obtain ⟨B₂,h₂⟩ := collect_bounds _ M (single c hc powerful)
  refine ⟨max B₁ B₂,?_⟩
  intro a S b u ha card sub prime bal q qs seed smooth p r pp rp ps rs ne fork
    d ell j z ep em deep size fac zs neq hit avoid ord
  have ap : 0 < a := by omega
  have ps' : ∀ t ∈ S, t.Prime ∧ 3 ≤ t :=
    fun t ht => ⟨(prime t ht).1, (Finset.mem_Icc.mp (sub ht)).1⟩
  have qne : q ≠ 2 := by have := (ps' q qs).2; omega
  obtain ⟨dp,da,ho,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.half_order ap (prime q qs).1 qne seed
  have hd : a/d ∣ a := Nat.div_dvd_of_dvd da
  have split : a = d*(a/d) := (Nat.mul_div_cancel' da).symm
  by_cases cap : ∀ t : ℕ, t.Prime → Odd t → t ∣ a → 2^a.factorization t < 4*c
  · have cut := smooth_cut ap ho hd smooth cap
    obtain ⟨B,le,good⟩ := h₁ _ cut
    exact (good a S ho ha card sub prime bal cap q qs seed split p r pp rp ps rs ne fork
      ell j z ep deep size fac zs neq hit avoid ord).trans (le.trans (le_max_left ..))
  push Not at cap
  obtain ⟨f,fp,fo,fd,large⟩ := cap
  have only : ∀ t : ℕ, t.Prime → Odd t → t ∣ a → t = f := by
    intro t tp to' td
    by_contra diff
    have t3 : 3 ≤ t := by have := tp.two_le; have := Nat.odd_iff.mp to'; omega
    have pw : f^a.factorization f ∣ a := (fp.pow_dvd_iff_le_factorization ap.ne').mpr le_rfl
    exact large.not_gt (mixed_bound ap hc ps' bal fp.two_le t3 fo to'
      ((Nat.coprime_primes fp tp).mpr (Ne.symm diff)) pw td)
  have ed : ell ∣ a/d := (dvd_pow_self _ (by omega : j ≠ 0)).trans fac
  have eo : Odd ell := ho.of_dvd_nat ed
  have same : ell = f := only ell ep eo (ed.trans hd)
  subst f
  obtain ⟨s,w,de⟩ := binary_part dp (fun t tp to' td => only t tp to' (td.trans da))
  let k := (a/d).primeFactorsList.length
  have he : a/d = ell^k := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd ho.pos.ne'
    intro t tp td
    exact only t tp (ho.of_dvd_nat td) (td.trans hd)
  have jk : j ≤ k := (Nat.pow_le_pow_iff_right ep.one_lt).mp
    (Nat.le_of_dvd (pow_pos ep.pos k) (he ▸ fac : ell^j ∣ ell^k))
  have ae : a = 2^s * ell^(w+k) := by
    calc
      _ = d*(a/d) := split
      _ = (2^s*ell^w)*ell^k := congrArg₂ (· * ·) de he
      _ = _ := by rw [pow_add,mul_assoc]
  have val : a.factorization ell = w+k := by
    have nd : ¬ell ∣ 2^s := by
      intro div
      have le := Nat.le_of_dvd (by decide : 0 < 2) (ep.dvd_of_dvd_pow div)
      have := ep.two_le
      have := Nat.odd_iff.mp eo
      omega
    rw [ae,Nat.factorization_mul (Nat.two_pow_pos s).ne' (pow_ne_zero _ ep.ne_zero),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.factorization_pow_self ep,zero_add]
  rw [val] at large
  obtain ⟨B,le,good⟩ := h₂ _ em
  have bound := good s (w+k) w ep eo large S
  rw [←ae,←de] at bound
  exact (bound ha card sub prime bal q qs seed rfl p r pp rp ps rs ne fork j z deep size
    (Nat.add_le_add_left jk w) zs neq hit avoid ord).trans (le.trans (le_max_right ..))
end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R2
