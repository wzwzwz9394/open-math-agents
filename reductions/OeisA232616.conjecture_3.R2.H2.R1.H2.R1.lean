import OMAReductions.R_OeisA232616_conjecture_3_R2_H2_R1

/-!
# Exceptional abc triples in the imprimitive odd-prime branch of Sun's equation

Source: https://oeis.org/A232616, conjecture (ii), plus sign.
The parent reduction writes x = d a, y = d b and n = d^p t with d > 1.
The common divisor of M = d^(n-p) a^n and t need not have been removed.

* H1 is proved in separation. The only exceptional growth parameters
  d=2, a=t=1, p=3 would require a cube equal to 33.
* The common divisor g satisfies g^p ∣ M by a prime support and size bound.
  Taking gcd with b^p shows that g itself is a p-th power c^p. This gives
  the primitive triple A + T = B^p after division by g. Its radical squared
  is strictly less than its height. Moreover D = d c obeys D^p T = n and
  D^p A = x^n. The latter equation bounds n by twice the binary log of A.
* H2 tests only those exceptional triples, by asking for a failed divisibility
  of a prime exponent at each of the finitely many candidate scales D.
  In the converse direction D need not divide x. A common prime suffices
  to recover a nontrivial gcd and reapply the original normalization.

The equivalence is unconditional. H2 remains open. The separate finiteCriterion
gives bounds conditional on a supplied abc constant at exponent 3/2. It uses
no external abc theorem and makes no claim that the resulting ranges are small.
-/

namespace OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H2_R1
open UniqueFactorizationMonoid

def H1 : Prop := ∀ (d a b t p : ℕ), 1 < d → 0 < a → 0 < t → 3 ≤ p →
    d^(d^p*t-p)*a^(d^p*t)+t = b^p → (d*a*t)^2 < b^(p-2)

def H2 : Prop := ∀ A T B p : ℕ, 0 < A → 0 < T → A.Coprime T →
    p.Prime → 2 < p → A+T = B^p → radical (A*T*B)^2 < B^p →
    ∀ D : ℕ, 1 < D → let n := D^p*T
    n.Coprime p → n ≤ 2*Nat.log 2 A →
      ∃ q ∈ (D^p*A).primeFactors, ¬ n ∣ (D^p*A).factorization q

lemma exponential {d p : ℕ} (hd : 1 < d) (hp : 3 ≤ p) : 2*p+2 ≤ d^p := by
  induction p, hp using Nat.le_induction with
  | base => exact Nat.pow_le_pow_left hd 3
  | succ p hp ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul ih hd
    omega

lemma growth {d a t p : ℕ} (hd : 1 < d) (ha : 0 < a) (ht : 0 < t)
    (hp : 3 ≤ p) (exc : ¬(d = 2 ∧ a = 1 ∧ t = 1 ∧ p = 3)) :
    (d*a*t)^6 ≤ d^(d^p*t-p)*a^(d^p*t) := by
  have e := exponential hd hp
  have s := Nat.mul_le_mul_right t e
  by_cases big : 6*t ≤ d^p*t-p
  · have small : t ≤ d^(t-1) := by have := Nat.lt_pow_self (n := t-1) hd; omega
    have h : d*t ≤ d^t := by
      calc
        _ ≤ d * d^(t-1) := Nat.mul_le_mul_left _ small
        _ = d^t := by rw [← pow_succ',Nat.sub_add_cancel ht]
    rw [mul_right_comm d a t, mul_pow]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_right ha (by omega))
    apply (Nat.pow_le_pow_left h 6).trans
    rw [← pow_mul, mul_comm t]
    exact Nat.pow_le_pow_right (by omega) big
  have t1 : t = 1 := by
    by_contra ne
    have h : 6*t+p ≤ (2*p+2)*t := by nlinarith [show 2 ≤ t by omega]
    omega
  subst t
  simp only [mul_one] at big
  have p3 : p = 3 := by omega
  subst p
  have d2 : d = 2 := by
    by_contra ne
    have := Nat.pow_le_pow_left (show 3 ≤ d by omega) 3
    omega
  subst d
  have a2 : 2 ≤ a := by omega
  norm_num [mul_pow]
  have le := Nat.pow_le_pow_left a2 2
  rw [show 8 = 6+2 by decide,pow_add]
  calc
    _ = 32 * (a^6*2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem separation : H1 := by
  intro d a b t p hd ha ht hp eq
  have pos : 0 < b := by
    by_contra! z
    rw [show b = 0 by omega,zero_pow (by omega)] at eq
    omega
  have exc : ¬(d = 2 ∧ a = 1 ∧ t = 1 ∧ p = 3) := by
    rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num at eq
    rcases le_or_gt b 3 with l | l
    · have := Nat.pow_le_pow_left l 3
      omega
    · have := Nat.pow_le_pow_left (show 4 ≤ b by omega) 3
      omega
  by_contra! le
  have ub := Nat.pow_le_pow_left le 3
  rw [← pow_mul,← pow_mul] at ub
  have L := Nat.pow_le_pow_right pos (show p ≤ (p-2)*3 by omega)
  have G := growth hd ha ht hp exc
  norm_num at ub
  omega

lemma supported {d a i j m : ℕ} (hd : 0 < d) (ha : 0 < a)
    (h : m ∣ d^i*a^j) : radical m ∣ d*a := by
  have f := radical_dvd_radical h (by positivity)
  exact f.trans (radical_mul_dvd.trans (Nat.mul_dvd_mul
    (radical_pow_dvd.trans radical_dvd_self) (radical_pow_dvd.trans radical_dvd_self)))

lemma amplify {d a i j m p : ℕ} (hd : 0 < d) (ha : 0 < a) (hm : 0 < m)
    (h : m ∣ d^i*a^j) (l : m*p ≤ i) (r : m*p ≤ j) : m^p ∣ d^i*a^j := by
  have dvd := (Nat.dvd_radical_pow_self hm.ne').trans (pow_dvd_pow_of_dvd
    (supported hd ha h) m)
  have high := pow_dvd_pow_of_dvd dvd p
  rw [← pow_mul,mul_pow] at high
  exact high.trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ l) (Nat.pow_dvd_pow _ r))

lemma gcd_powers {a b : ℕ} (ha : 0 < a) (p : ℕ) :
    (a^p).gcd (b^p) = (a.gcd b)^p := by
  have pos := Nat.gcd_pos_of_pos_left b ha
  have cp := (Nat.coprime_div_gcd_div_gcd pos).pow p p
  unfold Nat.Coprime at cp
  have h := Nat.gcd_mul_left ((a.gcd b)^p) ((a / a.gcd b)^p) ((b / a.gcd b)^p)
  rw [cp, mul_one,← mul_pow,← mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)] at h
  exact h

lemma strip {M t b p : ℕ} (hM : 0 < M) (hp : 0 < p) (eq : M+t = b^p)
    (dvd : (M.gcd t)^p ∣ M) :
    ∃ c A T B : ℕ, 0 < c ∧ M = c^p*A ∧ t = c^p*T ∧ b = c*B ∧ A.Coprime T := by
  let g := M.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hM
  have ge : M.gcd (b^p) = g := by rw [← eq, add_comm, Nat.gcd_add_self_right]
  have key : (g.gcd b)^p = g := by
    rw [← gcd_powers hg]
    apply Nat.dvd_antisymm
    · apply dvd_trans _ (dvd_of_eq ge)
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans dvd) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (dvd_pow_self _ hp.ne') (by rw [← ge]; exact Nat.gcd_dvd_right _ _)
  refine ⟨g.gcd b,M/g,t/g,b/(g.gcd b),Nat.gcd_pos_of_pos_left _ hg,?_,?_,?_,
    Nat.coprime_div_gcd_div_gcd hg⟩
  · rw [key]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left M t)).symm
  · rw [key]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right M t)).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right g b)).symm

lemma quality {d a i j A T B b t c p : ℕ} (hd : 0 < d) (ha : 0 < a)
    (ht : 0 < T) (hb : 0 < B) (hc : 0 < c) (hp : 3 ≤ p)
    (div : A ∣ d^i*a^j) (et : t = c^p*T) (eb : b = c*B)
    (sep : (d*a*t)^2 < b^(p-2)) : radical (A*T*B)^2 < B^p := by
  have small : radical (A*T*B) ≤ d*a*T*B := by
    apply Nat.le_of_dvd (by positivity)
    exact radical_mul_dvd.trans (Nat.mul_dvd_mul
      (radical_mul_dvd.trans (Nat.mul_dvd_mul (supported hd ha div) radical_dvd_self))
      radical_dvd_self)
  have h : (d*a*T)^2 < B^(p-2) := by
    rw [et, eb, mul_pow c B, show d*a*(c^p*T) = c^p*(d*a*T) by ring,
      mul_pow, ← pow_mul] at sep
    by_contra! l
    exact sep.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right hc (by omega)) l)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left small 2)
  rw [mul_pow]
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < B^2)).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel (by omega)])

lemma half_exp (k : ℕ) (hk : 4 ≤ k) : 2*k+1 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma height {x n A m : ℕ} (hx : 1 < x) (hn : 8 ≤ n) (hm : m ≤ n)
    (eq : m*A = x^n) : n ≤ 2*Nat.log 2 A := by
  have sm : m ≤ 2^(n/2) := by have := half_exp (n/2) (by omega); omega
  have l : 2^(n/2) * 2^(n-n/2) ≤ 2^(n/2) * A := by
    rw [← pow_add, Nat.add_sub_of_le (show n/2 ≤ n by omega)]
    exact (Nat.pow_le_pow_left hx n).trans (eq.symm.le.trans (Nat.mul_le_mul_right A sm))
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_of_mul_le_mul_left l (by positivity))
  omega

theorem compress {d a b t p : ℕ} (sep : H1)
    (hd : 1 < d) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hp : 3 ≤ p)
    (eq : d^(d^p*t-p)*a^(d^p*t)+t = b^p) :
    ∃ A T B D : ℕ, 0 < A ∧ 0 < T ∧ A.Coprime T ∧ A+T = B^p ∧
      radical (A*T*B)^2 < B^p ∧ 1 < D ∧ d^p*t = D^p*T ∧
      d^p*t ≤ 2*Nat.log 2 A ∧ D^p*A = (d*a)^(d^p*t) := by
  let n := d^p*t
  let M := d^(n-p)*a^n
  have pd : 0 < d := by omega
  have pm : 0 < M := by unfold M; positivity
  have e := exponential hd hp
  have st := Nat.mul_le_mul_right t e
  have big : t*p+p ≤ n := by unfold n; nlinarith
  have large : 8 ≤ n := by unfold n; nlinarith
  have m : M.gcd t ≤ t := Nat.le_of_dvd ht (Nat.gcd_dvd_right _ _)
  have gap := Nat.mul_le_mul_right p m
  have dvd : (M.gcd t)^p ∣ M := amplify pd ha (Nat.gcd_pos_of_pos_left t pm)
    (Nat.gcd_dvd_left M t : M.gcd t ∣ d^(n-p)*a^n) (by omega) (by omega)
  obtain ⟨c,A,T,B,hc,hM,et,eb,cop⟩ := strip pm (by omega : 0 < p) eq dvd
  have pA : 0 < A := Nat.pos_of_mul_pos_left (hM ▸ pm : 0 < c^p*A)
  have pT : 0 < T := Nat.pos_of_mul_pos_left (et ▸ ht : 0 < c^p*T)
  have pB : 0 < B := Nat.pos_of_mul_pos_left (eb ▸ hb : 0 < c*B)
  have sum : A+T = B^p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < c^p)
    rw [mul_add,← hM,← et,← mul_pow,← eb]
    exact eq
  have idn : n = (d*c)^p*T := by unfold n; rw [et,mul_pow,mul_assoc]
  have key : (d*c)^p*A = (d*a)^n := by
    rw [mul_pow,mul_assoc,← hM]
    unfold M
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show p ≤ n by omega),mul_pow]
  have top : (d*c)^p ≤ n := by rw [idn]; exact Nat.le_mul_of_pos_right _ pT
  have scale : 1 < d*c := hd.trans_le (Nat.le_mul_of_pos_right d hc)
  refine ⟨A,T,B,d*c,pA,pT,cop,sum,?_,scale,idn,
    height (hd.trans_le (Nat.le_mul_of_pos_right _ ha)) large top key,key⟩
  exact quality pd ha pT pB hc hp (show A ∣ d^(n-p)*a^n from
    ⟨c^p,hM.trans (mul_comm _ _)⟩) et eb (sep d a b t p hd ha ht hp eq)

lemma detects {x n : ℕ} (hx : 0 < x)
    (fac : ∀ q ∈ x.primeFactors, n ∣ x.factorization q) : ∃ y : ℕ, y^n = x := by
  refine ⟨∏ q ∈ x.primeFactors, q^(x.factorization q / n),?_⟩
  rw [← Finset.prod_pow]
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul,Nat.div_mul_cancel (fac q hq)]

theorem sufficient : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2 := by
  intro sep test d a b t p prime hp hd ha hb ht _ n cop eq
  obtain ⟨A,T,B,D,pA,pT,pr,sum,rare,hD,idn,lim,key⟩ :=
    compress sep hd ha hb ht hp eq
  unfold n at cop
  rw [idn] at cop lim key
  obtain ⟨q,_,bad⟩ := test A T B p pA pT pr prime hp sum rare D hD cop lim
  rw [key,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at bad
  exact bad (dvd_mul_right _ _)

lemma restore (sol : OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2)
    {x y n p : ℕ} (hx : 0 < x) (hy : 0 < y) (hn : 0 < n)
    (prime : p.Prime) (hp : 2 < p) (pn : p ≤ n) (cop : n.Coprime p)
    (shared : 1 < x.gcd y) (eq : x^n+n = y^p) : False := by
  let d := x.gcd y
  have pd : 0 < d := by unfold d; omega
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have dy : d ∣ y := Nat.gcd_dvd_right _ _
  have dn : d^p ∣ n := by
    have h : d^p ∣ x^n+n := eq.symm ▸ pow_dvd_pow_of_dvd dy p
    exact (Nat.dvd_add_right (pow_dvd_pow_of_dvd_of_le dx pn)).mp h
  obtain ⟨t,et⟩ := dn
  have pt : 0 < t := Nat.pos_of_mul_pos_left (et ▸ hn : 0 < d^p*t)
  let a := x/d
  let b := y/d
  have ea : d*a = x := Nat.mul_div_cancel' dx
  have eb : d*b = y := Nat.mul_div_cancel' dy
  have pa : 0 < a := Nat.pos_of_mul_pos_left (ea.symm ▸ hx : 0 < d*a)
  have pb : 0 < b := Nat.pos_of_mul_pos_left (eb.symm ▸ hy : 0 < d*b)
  have step := sol d a b t p prime hp shared pa pb pt (Nat.coprime_div_gcd_div_gcd pd)
  change (d^p*t).Coprime p → d^(d^p*t-p)*a^(d^p*t)+t ≠ b^p at step
  rw [← et] at step
  apply step cop
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d^p)
  rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le pn,← mul_pow,← mul_pow,ea,eb,← et]
  exact eq

theorem necessary : OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2 → H2 := by
  intro sol A T B p pA pT _ prime hp sum _ D hD n cop _
  by_contra! no
  have pd : 0 < D := by omega
  have pos : 0 < D^p*A := by positivity
  obtain ⟨x,eq⟩ := detects pos no
  have px : 0 < x := by
    by_contra! z
    have nz : n ≠ 0 := by unfold n; positivity
    rw [show x = 0 by omega,zero_pow nz] at eq
    omega
  have pb : 0 < B := by
    by_contra! z
    rw [show B = 0 by omega,zero_pow prime.ne_zero] at sum
    omega
  have pn : p ≤ n := by
    have e := exponential hD hp
    exact (show p ≤ D^p by omega).trans (Nat.le_mul_of_pos_right _ pT)
  have both : 1 < x.gcd (D*B) := by
    have q := Nat.minFac_prime (show D ≠ 1 by omega)
    have qx : D.minFac ∣ x := q.dvd_of_dvd_pow (by
      rw [eq]
      exact dvd_mul_of_dvd_left ((Nat.minFac_dvd D).trans (dvd_pow_self D prime.ne_zero)) _)
    exact q.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ px)
      (Nat.dvd_gcd qx (dvd_mul_of_dvd_left (Nat.minFac_dvd D) B)))
  apply restore sol px (by positivity) (by omega) prime hp pn cop both
  rw [eq]
  change D^p*A + D^p*T = (D*B)^p
  rw [← mul_add,sum,mul_pow]

theorem equivalence : OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2 ↔ H2 :=
  ⟨necessary,sufficient separation⟩

/-- An exceptional height is strictly below K² if C² ≤ K R³. -/
lemma cutoff {R C K : ℕ} (hr : 0 < R) (rare : R^2 < C)
    (abc : C^2 ≤ K*R^3) : C < K^2 := by
  have low : R^3 * R < C^2 := by
    calc
      _ = (R^2)^2 := by ring
      _ < C^2 := Nat.pow_lt_pow_left rare (by decide)
  have rk : R < K := by
    rw [mul_comm] at low
    exact Nat.lt_of_mul_lt_mul_right (low.trans_le abc)
  by_contra! high
  have bad : K*R^3 < K*K^3 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left rk (by decide)) (by omega)
  rw [show K*K^3 = (K^2)^2 by ring] at bad
  exact bad.not_ge ((Nat.pow_le_pow_left high 2).trans abc)

/-- No abc estimate is assumed in equivalence. Given an integer constant at
exponent 3/2 (squared), the whole remaining test has explicit finite ranges. -/
theorem finiteCriterion (K : ℕ)
    (abc : ∀ A T C : ℕ, 0 < A → 0 < T → A.Coprime T → A+T = C →
      C^2 ≤ K * radical (A*T*C)^3) :
    OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2 ↔
    ∀ A ∈ Finset.range (K^2), ∀ T ∈ Finset.range (K^2),
    ∀ B ∈ Finset.range (K^2), ∀ p ∈ Finset.range (K^2),
    0 < A → 0 < T → A.Coprime T → p.Prime → 2 < p → A+T = B^p →
    radical (A*T*B)^2 < B^p →
    ∀ D ∈ Finset.Icc 2 (2*Nat.log 2 A), let n := D^p*T
    n.Coprime p → n ≤ 2*Nat.log 2 A →
      ∃ q ∈ (D^p*A).primeFactors, ¬ n ∣ (D^p*A).factorization q := by
  rw [equivalence]
  constructor
  · intro test A _ T _ B _ p _ pA pT cop pr hp sum rare D hd
    exact test A T B p pA pT cop pr hp sum rare D (Finset.mem_Icc.mp hd).1
  intro check A T B p pA pT cop pr hp sum rare D hD n cp heightBound
  have hB : 1 < B := by
    by_contra! le
    have ub := Nat.pow_le_pow_left le p
    rw [one_pow] at ub
    omega
  have posB : 0 < B := by omega
  have estimate := abc A T (B^p) pA pT cop sum
  have rd : radical (A*T*B^p) ∣ radical (A*T*B) := by
    have mul : A*T*B^p ∣ (A*T*B)^p := by
      rw [mul_pow]
      exact Nat.mul_dvd_mul (dvd_pow_self _ pr.ne_zero) (dvd_refl _)
    exact (radical_dvd_radical mul (by positivity)).trans
      (dvd_of_eq (radical_pow (A*T*B) pr.ne_zero))
  have cut := cutoff (Nat.radical_pos _) rare
    (estimate.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left
      (Nat.le_of_dvd (Nat.radical_pos _) rd) 3)))
  have bp := Nat.le_self_pow pr.ne_zero B
  have pp : p < B^p := Nat.lt_pow_self hB
  have db : D ≤ n := (Nat.le_self_pow pr.ne_zero D).trans (Nat.le_mul_of_pos_right _ pT)
  exact check A (Finset.mem_range.mpr (by omega)) T (Finset.mem_range.mpr (by omega))
    B (Finset.mem_range.mpr (by omega)) p (Finset.mem_range.mpr (by omega))
    pA pT cop pr hp sum rare D (Finset.mem_Icc.mpr ⟨hD,db.trans heightBound⟩) cp heightBound

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R2_H2_R1.H2 := sufficient


end OMA.R_OeisA232616_conjecture_3_R2_H2_R1_H2_R1
