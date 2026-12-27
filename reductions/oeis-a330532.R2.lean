import OMAStatements.S_oeis_a330532

/-
# OEIS A330532: eliminating the index conjecture and prime odd neighbours

Source: https://oeis.org/A330532, conjectures of Jaroslav Krizek.
Statement by Sudharsan Rajendiran. The two projections were separated
by @Ciphore in R1. Here the second projection implies the first.

Write a triangular number as x*y where y is the odd one of the two
consecutive factors and x is half the other. If y is prime, it must
divide a single prime-power divisor sum inside sigma(x). The size of
that sum forces y+1 = 2*x and x a power of two. Thus both remaining
obligations concern composite y, with the two exceptions on one side.
-/

namespace OMA.R_oeis_a330532_R2
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/281600
-- Credit: @para1lel, head 8d462701e0b65ed9daeeae11a095a2028fc37e28 (Apache-2.0).
-- Reuse setup92, prime_tail92 and special108 from reductions/oeis-a330532.R1.H2.R1.lean.
private lemma setup92 {n K : ℕ} (hn : 0<n) (hev : Even n) (he : sigma 1 n=K*n) :
    ∃ a m : ℕ, n=2^a*m ∧ 1 ≤ a ∧ Odd m ∧ (2^(a+1)-1)*sigma 1 m=K*2^a*m := by
  let a := n.factorization 2
  obtain ⟨m,hm⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl a)
  have ha : 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
    (by rw [pow_one];exact even_iff_two_dvd.mp hev)
  have ho : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    have hd : 2^(a+1) ∣ n := by
      rw [pow_succ];exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
    exact Nat.not_succ_le_self _ ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp hd)
  have hg : sigma 1 (2^a) + 1 = 2^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  refine ⟨a,m,hm,ha,Nat.coprime_two_left.mp ho,?_⟩
  rw [hm,isMultiplicative_sigma.map_mul_of_coprime (ho.pow_left _),← mul_assoc K] at he
  rw [← hg,Nat.add_sub_cancel];exact he

-- The proper-divisor argument follows Aaron Anderson's Euclid–Euler proof
-- in Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean.
private lemma prime_tail92 {a v : ℕ} (ha : 1 ≤ a) (hv : 0 < v)
    (he : (2 ^ (a + 1) - 1) * sigma 1 v = 2 ^ (a + 1) * v) :
    v.Prime ∧ 2 ^ (a + 1) = v + 1 := by
  let m := 2 ^ (a + 1) - 1
  let t := ∑ d ∈ v.properDivisors, d
  have hpow : 2 ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ^ (a + 1) = m + 1 := by unfold m; omega
  have hm1 : 1 < m := by omega
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  change m * (t + v) = 2 ^ (a + 1) * v at he
  rw [hm, mul_add, add_mul, one_mul, add_comm (m * v) v] at he
  have hmt : m * t = v := Nat.add_right_cancel he
  have ht : t ∣ v := Dvd.intro_left m hmt
  have ht1 : t = 1 := by
    refine (Nat.sum_properDivisors_dvd ht).resolve_right ?_
    intro htv
    change t = v at htv
    rw [htv] at hmt
    have hlt := Nat.mul_lt_mul_of_pos_right hm1 hv
    rw [one_mul, hmt] at hlt
    exact (lt_irrefl v) hlt
  rw [ht1, mul_one] at hmt
  exact ⟨Nat.sum_properDivisors_eq_one_iff_prime.mp ht1, by rw [hm, hmt]⟩

private lemma special108 {n : ℕ} (h : n = 120 ∨ n = 523776) :
    (∃ j : ℕ, n = j * (j + 1) / 2) ∧ sigma 1 n = 3 * n := by
  rcases h with rfl | rfl
  · refine ⟨⟨15, rfl⟩, ?_⟩
    rw [show (120 : ℕ) = 2 ^ 3 * 3 ^ 1 * 5 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_two, sigma_apply_prime_pow Nat.prime_three,
      sigma_apply_prime_pow (by decide : Nat.Prime 5)]
    · norm_num [sum_range_succ]
    all_goals decide
  · refine ⟨⟨1023, rfl⟩, ?_⟩
    rw [show (523776 : ℕ) = 2 ^ 9 * 3 ^ 1 * 11 ^ 1 * 31 ^ 1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_two, sigma_apply_prime_pow Nat.prime_three,
      sigma_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_apply_prime_pow (by decide : Nat.Prime 31)]
    · norm_num [sum_range_succ]
    all_goals decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b89ff5965cc8af668365113a0f31ac9943cbb76/reductions/oeis-a330532.R1.H1.R1.lean
-- Credit: @para1lel, reused totient109.
private lemma totient109 {a h K : ℕ} (ha : 1 ≤ a) (hh : h + 1 = 2 ^ (a + 1))
    (hk : K = 2 ∨ K = 3) (he : sigma 1 h = 2 ^ a * K) :
    sigma 1 (Nat.totient (sigma 1 h)) = h := by
  have hφ : Nat.totient (2 ^ a * K) = 2 ^ a := by
    rcases hk with rfl | rfl
    · rw [← pow_succ, Nat.totient_prime_pow_succ Nat.prime_two]
      exact Nat.mul_one _
    · have hc : Nat.Coprime (2 ^ a) 3 := (show Nat.Coprime 2 3 by decide).pow_left a
      rw [Nat.totient_mul hc, Nat.totient_prime_pow Nat.prime_two ha,
        Nat.totient_prime Nat.prime_three, show (2 : ℕ) - 1 = 1 by rfl, mul_one,
        show (3 : ℕ) - 1 = 2 by rfl, ← pow_succ, Nat.sub_add_cancel ha]
  rw [he, hφ, sigma_one_apply_prime_pow Nat.prime_two]
  have hg := geom_sum_mul_add (1 : ℕ) (a + 1)
  rw [mul_one, show (1 : ℕ) + 1 = 2 by rfl, ← hh] at hg
  exact Nat.add_right_cancel hg

private lemma at_prime {q : ℕ} (hq : q.Prime) : sigma 1 q = q + 1 := by
  have he := sigma_one_apply_prime_pow (i := 1) hq
  simpa [sum_range_succ, add_comm] using he

/-- The odd neighbour, if prime, is forced to be Mersenne. -/
private lemma prime_neighbour {x y : ℕ} (hx : 0 < x) (hy : y.Prime)
    (hsize : 2*x ≤ y+1) (hd : x*y ∣ sigma 1 x * sigma 1 y) :
    Even (x*y) ∧ sigma 1 x * sigma 1 y = 2*(x*y) := by
  have hdiv := (dvd_mul_left y x).trans hd
  rw [at_prime hy] at hdiv
  have hxy : y ∣ sigma 1 x := (hy.dvd_mul.mp hdiv).resolve_right (by
    intro h
    have hy1 : y ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl y)
    exact hy.ne_one (Nat.dvd_one.mp hy1))
  have prod : sigma 1 x = ∏ p ∈ x.primeFactors, sigma 1 (p^x.factorization p) :=
    isMultiplicative_sigma.multiplicative_factorization (sigma 1) hx.ne'
  rw [prod] at hxy
  obtain ⟨p,hm,hp⟩ := (hy.prime.dvd_finsetProd_iff (fun p => sigma 1 (p^x.factorization p))).mp hxy
  have pr := Nat.prime_of_mem_primeFactors hm
  let e := x.factorization p
  let z := p^e
  let s := sigma 1 z
  have he : 0 < e := pr.factorization_pos_of_dvd hx.ne' (Nat.dvd_of_mem_primeFactors hm)
  have hz : z ≤ x := Nat.le_of_dvd hx ((pr.pow_dvd_iff_le_factorization hx.ne').mpr (le_refl e))
  have hl : p ≤ z := Nat.le_self_pow he.ne' p
  have hs : y ≤ s := Nat.le_of_dvd (sigma_pos_iff.mpr (pow_pos pr.pos e)) hp
  have hgeom : s * (p-1) + 1 = p*z := by
    change sigma 1 (p^e) * (p-1) + 1 = p * p^e
    rw [sigma_one_apply_prime_pow pr, ← pow_succ']
    simpa only [Nat.sub_add_cancel pr.one_le] using geom_sum_mul_add (p-1) (e+1)
  have p2 : p = 2 := by
    by_contra hn
    have h3 : 3 ≤ p := by have := pr.two_le; omega
    have hle : 2*z ≤ s+1 := by omega
    have aux := Nat.mul_le_mul_right (p-1) hle
    have hgt := Nat.mul_lt_mul_of_pos_left (show 1 < z by omega)
      (show 0 < p-2 by omega)
    have h1 : p-1+1 = p := by omega
    have h2 : p-2+1 = p-1 := by omega
    nlinarith only [aux, hgeom, hgt, congrArg (fun t : ℕ => z*t) h1,
      congrArg (fun t : ℕ => z*t) h2, h2]
  rw [p2, show (2 : ℕ)-1=1 by rfl, mul_one] at hgeom
  have zx : z = x := by omega
  have sy : s = y := by omega
  have ev : Even x := by
    have eq : x = 2^e := by rw [← zx]; exact congrArg (fun t : ℕ => t^e) p2
    rw [eq]
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 he.ne')
  have sx : sigma 1 x = y := by rw [← zx]; exact sy
  rw [sx, at_prime hy, show y+1=2*x by omega]
  exact ⟨ev.mul_right y, by ring⟩

private lemma unique_index {h j : ℕ} (e : h*(h+1)/2 = j*(j+1)/2) : h = j := by
  have he := congrArg (fun t : ℕ => t*2) e
  change h*(h+1)/2*2 = j*(j+1)/2*2 at he
  rw [Nat.div_mul_cancel (Nat.even_mul_succ_self h).two_dvd,
      Nat.div_mul_cancel (Nat.even_mul_succ_self j).two_dvd] at he
  rcases lt_trichotomy h j with hl | r | hl
  · nlinarith [Nat.mul_le_mul hl.le hl.le]
  · exact r
  · nlinarith [Nat.mul_le_mul hl.le hl.le]

private lemma perfect_index {n : ℕ} (hn : 0 < n) (hev : Even n)
    (he : sigma 1 n = 2*n) :
    ∃ h : ℕ, n = h*(h+1)/2 ∧ sigma 1 (Nat.totient (sigma 1 h)) = h := by
  obtain ⟨a,m,rfl,ha,ho,hm⟩ := setup92 hn hev he
  rw [← pow_succ'] at hm
  obtain ⟨pr,ht⟩ := prime_tail92 ha ho.pos hm
  refine ⟨m, ?_, totient109 (K := 2) ha ht.symm (Or.inl rfl) ?_⟩
  · rw [← ht, pow_succ', show m*(2*2^a)=2*(2^a*m) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [at_prime pr, ← ht, pow_succ]

private lemma examples {n : ℕ} (h : n = 120 ∨ n = 523776) :
    ∃ j : ℕ, n = j*(j+1)/2 ∧ sigma 1 (Nat.totient (sigma 1 j)) = j := by
  rcases h with rfl | rfl
  · refine ⟨15, rfl, totient109 (h := 15) (a := 3) (K := 3) (by decide) (by decide) (Or.inr rfl) ?_⟩
    rw [show (15 : ℕ) = 3^1 * 5^1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_three, sigma_apply_prime_pow (by decide : Nat.Prime 5)]
    · norm_num [sum_range_succ]
    · decide
  · refine ⟨1023, rfl, totient109 (h := 1023) (a := 9) (K := 3) (by decide) (by decide) (Or.inr rfl) ?_⟩
    rw [show (1023 : ℕ) = 3^1 * 11^1 * 31^1 by decide,
      isMultiplicative_sigma.map_mul_of_coprime,
      isMultiplicative_sigma.map_mul_of_coprime,
      sigma_apply_prime_pow Nat.prime_three, sigma_apply_prime_pow (by decide : Nat.Prime 11),
      sigma_apply_prime_pow (by decide : Nat.Prime 31)]
    · norm_num [sum_range_succ]
    all_goals decide

/-- Even index, composite upper neighbour. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → y = 2*x+1 → ¬ y.Prime →
    ¬ x*y ∣ sigma 1 x * sigma 1 y

/-- Odd index, composite lower neighbour. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 < x → y+1 = 2*x → ¬ y.Prime →
    x*y ∣ sigma 1 x * sigma 1 y → x*y = 120 ∨ x*y = 523776

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330532.main := by
  intro h₁ h₂
  have classify (n : ℕ) (hn : 2 ≤ n)
      (ht : ∃ h : ℕ, n = h*(h+1)/2) (hd : n ∣ sigma 1 n) :
      (Even n ∧ sigma 1 n = 2*n) ∨ n = 120 ∨ n = 523776 := by
    obtain ⟨h,rfl⟩ := ht
    obtain ⟨x,y,eq,side⟩ : ∃ x y : ℕ, h*(h+1)/2 = x*y ∧
        (y = 2*x+1 ∨ y+1 = 2*x) := by
      rcases Nat.even_or_odd h with ev | od
      · obtain ⟨x,hx⟩ := even_iff_two_dvd.mp ev
        refine ⟨x,h+1,?_,Or.inl (by omega)⟩
        rw [hx, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      · obtain ⟨x,hx⟩ := od
        refine ⟨x+1,h,?_,Or.inr (by omega)⟩
        rw [show h*(h+1) = 2*((x+1)*h) by rw [hx]; ring,
            Nat.mul_div_cancel_left _ (by decide)]
    rw [eq] at hn hd ⊢
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro z; rw [z, zero_mul] at hn; omega)
    have cop : x.Coprime y := by
      have dx := Nat.gcd_dvd_left x y
      have dy := Nat.gcd_dvd_right x y
      have dx' := dx.trans (dvd_mul_left x 2)
      apply Nat.dvd_one.mp
      rcases side with h | h
      · have d := Nat.dvd_sub dy dx'
        rwa [show y - 2*x = 1 by omega] at d
      · have d := Nat.dvd_sub dx' dy
        rwa [show 2*x - y = 1 by omega] at d
    rw [isMultiplicative_sigma.map_mul_of_coprime cop] at hd ⊢
    by_cases pr : y.Prime
    · exact Or.inl (prime_neighbour hx pr (by omega) hd)
    rcases side with h | h
    · exact (h₁ x y hx h pr hd).elim
    · have hx' : 1 < x := by
        by_contra! l
        have hy : y = 1 := by omega
        rw [hy, mul_one] at hn
        omega
      exact Or.inr (h₂ x y hx' h pr hd)
  have hs (n : ℕ) : OMA.S_oeis_a330532.sigma n = sigma 1 n :=
    (sigma_one_apply n).symm
  constructor
  · intro h hh hm
    rw [hs, hs]
    by_cases one : h = 1
    · simp [one]
    have large : 2 ≤ h*(h+1)/2 := by
      have hl : 2 ≤ h := by omega
      have := Nat.mul_le_mul hl (show 3 ≤ h+1 by omega)
      omega
    have dv := hm.2
    rw [hs] at dv
    obtain ⟨j,hj,fixj⟩ : ∃ j : ℕ, h*(h+1)/2 = j*(j+1)/2 ∧
        sigma 1 (Nat.totient (sigma 1 j)) = j := by
      rcases classify _ large ⟨h,rfl⟩ dv with he | ex
      · exact perfect_index (by omega) he.1 he.2
      · exact examples ex
    exact (unique_index hj).symm ▸ fixj
  · intro n hn
    unfold OMA.S_oeis_a330532.Multiperfect
    rw [hs]
    have hp : 0 < n := by omega
    constructor
    · rintro ⟨ht,_,hd⟩
      exact classify n hn ht hd
    · rintro (he | ex)
      · obtain ⟨j,hj,_⟩ := perfect_index hp he.1 he.2
        exact ⟨⟨j,hj⟩,hp,by rw [he.2]; exact dvd_mul_left _ _⟩
      · obtain ⟨ht,he⟩ := special108 ex
        exact ⟨ht,hp,by rw [he]; exact dvd_mul_left _ _⟩

end OMA.R_oeis_a330532_R2
