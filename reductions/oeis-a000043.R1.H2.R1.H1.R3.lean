import OMAReductions.R_oeis_a000043_R1_H2_R1
import Mathlib

-- Reduction oeis-a000043.R1.H2.R1.H1.R3 of step oeis-a000043.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H1_R3

open Finset Polynomial

/- Write M = 2^k - 1 and E = M - 1. The k² part gives k ∣ E.
This lets us remove the powers of two from the base. For each prime q ∣ M
the local exponent is g q = gcd (q - 1) E, even at higher powers of q.
The cases below separate a purely divisorial condition, first-power
nonresidues, and the obstruction to lifting a first-power solution.

The finite checks use only kernel computation. The bound 43 on cofactors
applies to arbitrarily large k. The prime-power bound on the common
exponent D and the hexagon estimate apply for any number of factors. -/

/-- The squarefree Korselt case involves only divisibility and primality.
All factors must be 7 mod 8. A middle prime forces at least fifteen factors,
and an odd half-index gives a small factor of the corresponding Mersenne number. -/
def H1 : Prop :=
  ∀ k : ℕ, 1279 ≤ k → Odd k → k ∣ 2^k-2 → (¬ ∃ a : ℕ, k-1=2^a) →
    let M := 2^k-1
    let S := M.primeFactors
    ¬ M.Prime → Squarefree M → (k-1).Coprime M →
    (∀ q ∈ S, q%8=7) →
    (∀ j : ℕ, k=2*j+1 → Odd j → ∃ p : ℕ, p.Prime ∧ p ∣ 2^j-1 ∧ p%8=7 ∧ p^3 < M) →
    (∀ p : ℕ, p.Prime → k=2*p+1 →
      15 ≤ S.card ∧ ∃ u v : ℕ, S.card/2 = u+v ∧ 1 < 3^u*7^v ∧
        (p ∣ 3^u*7^v+1 ∨ p ∣ 3^u*7^v-1)) →
    ∃ q ∈ S, ¬ q-1 ∣ M-1

/-- A prime index and a squarefree number failing the Korselt criterion. Find a local nonresidue.
The divisor in the exponent is intrinsic to q and its complement. -/
def H2 : Prop :=
  ∀ k b : ℕ, 1279 ≤ k → k.Prime → 1 < b → Odd b → (∃ s : ℕ, k-1=2^s*b) →
    let M := 2^k-1
    let S := M.primeFactors
    let g := fun q : ℕ => (q-1).gcd (M-1)
    let D := S.lcm g
    ¬ M.Prime → Squarefree M → (∃ q ∈ S, ¬ q-1 ∣ M-1) →
    k ∣ D → (2*k)^(S.card-1)*D < M →
    (∀ p e : ℕ, p.Prime → p^e ∣ D → (p^e)^3 < M) →
    (∀ q ∈ S, ∀ n L : ℕ, 2^(2*n) < q → b ≤ 2^L → 6*n^2 ≤ L*g q) →
    (S.card ≤ 5 → ∃ q ∈ S, 6*k < g q) →
    (S.card ≤ 5 → ∀ p : ℕ, p.Prime → k=2*p+1 →
      ∃ q ∈ S, 2*k^2 ≤ g q ∧ k*(g q)^2 < 8*M) →
    ∃ q ∈ S, ¬ q-1 ∣ M-1 ∧ ¬ (b^(g q) ≡ 1 [MOD q])

/-- For composite indices outside the squarefree Korselt case, the prime-power
divisors of the index have a short period and no nontrivial cofactor below 43. -/
def H3 : Prop :=
  ∀ k b : ℕ, 1279 ≤ k → ¬ k.Prime → k ∣ 2^k-2 →
    1 < b → Odd b → (∃ s : ℕ, k-1=2^s*b) →
    let M := 2^k-1
    let S := M.primeFactors
    let g := fun q : ℕ => (q-1).gcd (M-1)
    let D := S.lcm g
    Squarefree M → (∃ q ∈ S, ¬ q-1 ∣ M-1) →
    (∀ p a t : ℕ, p.Prime → p ≠ 2 → 0 < a → k=t*p^a →
      p^a ∣ 2^((p-1).gcd (t-1))-1 ∧ (t=1 ∨ 43 ≤ t)) →
    k.divisors.card ≤ S.card+1 → (Even k → 7 ≤ S.card) →
    k ∣ D → 2^(S.card-1)*D < M →
    (∀ p e : ℕ, p.Prime → p^e ∣ D → (p^e)^3 < M) →
    (∀ q ∈ S, ∀ n L : ℕ, 2^(2*n) < q → b ≤ 2^L → 6*n^2 ≤ L*g q) →
    ∃ q ∈ S, ¬ q-1 ∣ M-1 ∧ ¬ (b^(g q) ≡ 1 [MOD q])

/-- Repeated factors. All first powers pass the local test.
Show that at least one lift fails, with exponent only q-1. -/
def H4 : Prop :=
  ∀ k b : ℕ, 1279 ≤ k → k ∣ 2^k-2 →
    1 < b → Odd b → (∃ s : ℕ, k-1=2^s*b) →
    let M := 2^k-1
    let S := M.primeFactors
    let g := fun q : ℕ => (q-1).gcd (M-1)
    let D := S.lcm g
    ¬ Squarefree M → k ∣ D → 4096*D < M →
    (∀ p e : ℕ, p.Prime → p^e ∣ D → (p^e)^3 < M) →
    (∀ q ∈ S, b^(g q) ≡ 1 [MOD q]) →
    (∀ q e : ℕ, q.Prime → 2 ≤ e → q^e ∣ M →
       4096 ≤ q ∧ 2^(q-1) ≡ 1 [MOD q^e] ∧
       ∀ n L : ℕ, 2^(2*n) < q^e → b ≤ 2^L → 6*n^2 ≤ L*g q) →
    ∃ q e : ℕ, q.Prime ∧ 2 ≤ e ∧ q^e ∣ M ∧ ¬ (b^(q-1) ≡ 1 [MOD q^e])

lemma odd_inj {b : ℕ} (hb : 1 < b) (ho : Odd b)
    {x y : ℕ × ℕ} (h : 2^x.1*b^x.2 = 2^y.1*b^y.2) : x = y := by
  have value (i j : ℕ) : (2^i*b^j).factorization 2 = i := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show Odd (b^j) from ho.pow).not_two_dvd_nat,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self]
    simp
  have e : x.1 = y.1 := by rw [← value x.1 x.2, h, value]
  rw [e] at h
  exact Prod.ext e (Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_left (by positivity) h))

-- Euler at q^e loses its q-part because q is coprime to M - 1.
lemma prime_power_constraint {M q e a : ℕ} (hM : 1 < M) (hq : q.Prime)
    (he : 0 < e) (hd : q^e ∣ M) (ha : 0 < a)
    (h : a^(M-1) ≡ 1 [MOD M]) :
    a^((q-1).gcd (M-1)) ≡ 1 [MOD q^e] := by
  have hcop : a.Coprime M := by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpm
    have u := dvd_pow hpa (show M-1 ≠ 0 by omega)
    have v := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp h.symm
    have := Nat.dvd_sub u (hpm.trans v)
    rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ ha)] at this
  have tot := Nat.ModEq.pow_totient (hcop.of_dvd_right hd)
  have h1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp tot.symm
  have h2 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp (h.of_dvd hd).symm
  have both := Nat.dvd_gcd h1 h2
  have cop : q.Coprime (M-1) :=
    (((Nat.coprime_self_sub_right (by omega : 1 ≤ M)).mpr (Nat.coprime_one_right M) : M.Coprime (M-1))).of_dvd_left
      ((dvd_pow_self q he.ne').trans hd)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.totient_prime_pow hq he,
    (cop.pow_left _).gcd_mul_left_cancel] at both
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mpr both).symm

-- The binomial expansion modulo k² stops after the linear term.
lemma exponent_filter {k n : ℕ} (hk : 1 < k) (he : Even n)
    (h : (k-1)^n ≡ 1 [MOD k^2]) : k ∣ n := by
  let x : ZMod (k^2) := k
  have sq : x^2 = 0 := by unfold x; rw [← Nat.cast_pow, ZMod.natCast_self]
  have lin (u : ℕ) : (x-1)^(u+u) = 1 - ((u+u : ℕ) : ZMod (k^2))*x := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [show u+1+(u+1)=u+u+2 by omega,pow_add,ih]
      push_cast
      linear_combination (1+4*(u:ZMod (k^2))-2*(u:ZMod (k^2))*x)*sq
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at e
  have hzero : ((n*k : ℕ) : ZMod (k^2)) = 0 := by
    obtain ⟨u,rfl⟩ := he
    rw [Nat.cast_mul]
    change (x-1)^(u+u) = 1 at e
    rw [lin] at e
    exact sub_eq_self.mp e
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  rw [pow_two] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < k) hdiv

lemma strip_two {M k b v : ℕ} (hM : M = 2^k-1)
    (hd : k ∣ M-1) (hb : k-1 = 2^v*b) (h : (k-1)^(M-1) ≡ 1 [MOD M]) :
    2^(M-1) ≡ 1 [MOD M] ∧ b^(M-1) ≡ 1 [MOD M] := by
  have a2 : 2^(M-1) ≡ 1 [MOD M] := by
    have h2 : 2^k ≡ 1 [MOD M] := by
      apply ((Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mpr ?_).symm
      rw [hM]
    obtain ⟨j,hj⟩ := hd
    rw [hj,pow_mul]
    simpa only [one_pow] using h2.pow j
  refine ⟨a2,?_⟩
  rw [hb,mul_pow,← pow_mul,mul_comm v,pow_mul] at h
  have step := (a2.pow v).mul_right (b^(M-1))
  rw [one_pow,one_mul] at step
  exact step.symm.trans h

lemma exact_fermat {a : ℕ} (ha : 0 < a)
    (hd : 2^a+1 ∣ 2^(2^a+1)-2) : ∃ m : ℕ, a = 2^m := by
  have hx : 1 ≤ 2^(2^a) := Nat.one_le_pow _ _ (by decide)
  have hy : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
  have ho : Odd (2^a+1) := Nat.odd_iff.mpr (by
    have := dvd_pow_self 2 ha.ne'
    omega)
  rw [pow_succ, show 2^(2^a)*2-2=2*(2^(2^a)-1) by omega] at hd
  have h1 := (Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd
  have h2 : 2^a+1 ∣ 2^(2*a)-1 := by
    rw [mul_comm 2 a, pow_mul, show (2^a)^2-1 = (2^a+1)*(2^a-1) by
      simpa using Nat.sq_sub_sq (2^a) 1]
    exact dvd_mul_right _ _
  let g := (2*a).gcd (2^a)
  have hg : 2^a+1 ∣ 2^g-1 := by
    simpa only [Nat.pow_sub_one_gcd_pow_sub_one] using Nat.dvd_gcd h2 h1
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hlt : a < g := by
    have hle := Nat.le_of_dvd (show 0 < 2^g-1 by have := Nat.le_self_pow pos.ne' 2; omega) hg
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have eq : g = 2*a := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < 2*a) (show g ∣ 2*a from Nat.gcd_dvd_left _ _)
    have := Nat.le_of_dvd (by omega : 0 < 2*a-g)
      (Nat.dvd_sub (show g ∣ 2*a from Nat.gcd_dvd_left _ _) (dvd_refl _))
    omega
  have dg : a ∣ 2^a := (show a ∣ g by rw [eq]; exact dvd_mul_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dg
  exact ⟨m,e⟩

lemma gcd_complement {q e r M : ℕ} (hq : q.Prime) (hr : 1 < r) (hm : M = q^e*r) :
    (q-1).gcd (M-1) = (q-1).gcd (r-1) := by
  have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
  rw [pow_one] at d
  obtain ⟨t,ht⟩ := d
  have hp := hq.pos
  have eq : M-1 = r-1+(r*t)*(q-1) := by
    rw [mul_assoc r t, mul_comm t,← ht,Nat.mul_sub_left_distrib,mul_one,hm,mul_comm r (q^e)]
    have := Nat.le_mul_of_pos_left r (show 0 < q^e by positivity)
    omega
  rw [eq,Nat.gcd_add_mul_right_right]

lemma necessary {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hF : ¬ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1) (h2 : k ≠ 2) :
    k ∣ 2^k-2 ∧ ∃ b : ℕ, 1 < b ∧ Odd b ∧ (∃ s : ℕ, k-1 = 2^s*b) ∧
      b^(2^k-2) ≡ 1 [MOD 2^k-1] := by
  have := dvd_pow_self 2 (show k ≠ 0 by omega)
  have even : Even (2^k-2) := even_iff_two_dvd.mpr (by omega)
  have kd := exponent_filter hk even (h.of_dvd (dvd_mul_left _ _))
  obtain ⟨s,b,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show k-1 ≠ 0 by omega)
  have hb : 1 < b := by
    by_contra! hn
    have := Nat.odd_iff.mp odd
    have b1 : b = 1 := by omega
    rw [b1,mul_one] at eq
    have e : k = 2^s+1 := by omega
    have hs : 0 < s := by
      by_contra! ho
      rw [Nat.eq_zero_of_le_zero ho] at e
      exact h2 e
    rw [e] at kd
    obtain ⟨m,hm⟩ := exact_fermat hs kd
    exact hF ⟨m,by rw [e,hm]⟩
  obtain ⟨_,ab⟩ := strip_two (M := 2^k-1) rfl kd eq (h.of_dvd (dvd_mul_right _ _))
  exact ⟨kd,b,hb,odd,⟨s,eq⟩,ab⟩

lemma orbit {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) :
    let N := (2^k-1)*k^2
    (fun r : ℕ => (r*r)%N)^[k] (k-1) = ((k-1)^2)%N := by
  intro N
  let f := fun r : ℕ => (r*r)%N
  have e (i : ℕ) : f^[i] (k-1) ≡ (k-1)^(2^i) [MOD N] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ,pow_mul,pow_two]
      exact (Nat.mod_mod _ _).trans (ih.mul ih)
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
  have z := h.mul_right ((k-1)^2)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2^k),one_mul] at z
  have red : f^[k] (k-1) % N = f^[k] (k-1) := by
    have step : f^[k] (k-1) = f (f^[k-1] (k-1)) := by
      rw [← Function.iterate_succ_apply' f (k-1) (k-1),show (k-1).succ=k by omega]
    rw [step]
    exact Nat.mod_mod _ _
  exact red.symm.trans ((e k).trans z)

lemma two_residues {k q : ℕ} (hk : Odd k) (hq : q.Prime) (hd : q ∣ 2^k-1) :
    q%8 = 1 ∨ q%8 = 7 := by
  have gt := Nat.one_le_pow k 2 (by decide)
  have hk0 : k ≠ 0 := by have := Nat.odd_iff.mp hk; omega
  have hq2 : q ≠ 2 := by rintro rfl; have := dvd_pow_self 2 hk0; omega
  let _ : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub gt,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at h
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  obtain ⟨s,rfl⟩ := hk
  refine ⟨2^(s+1), ?_⟩
  rw [← pow_two,← pow_mul,show (s+1)*2 = 2*s+1+1 by omega,pow_succ,h,one_mul]

lemma quarter_divides {k q : ℕ} (hk : 1 < k) (hq : q%8 = 1) :
    4*((q-1).gcd (2^k-2)) ∣ q-1 := by
  let g := (q-1).gcd (2^k-2)
  have h2 : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k from hk)
  have h8 : 8 ∣ q-1 := by omega
  have h4 : ¬4 ∣ g := by
    intro e
    have d : 4 ∣ 2^k-2 := e.trans (Nat.gcd_dvd_right _ _)
    have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
    omega
  obtain ⟨w,hw⟩ := (show g ∣ q-1 from Nat.gcd_dvd_left _ _)
  have hw4 : 4 ∣ w := by
    rw [hw] at h8
    have z := Nat.mod_eq_zero_of_dvd h8
    rw [Nat.mul_mod] at z
    have hg : g%8 ≠ 0 ∧ g%8 ≠ 4 := by omega
    have hb := Nat.mod_lt g (by decide : 0 < 8)
    interval_cases g%8 <;> omega
  obtain ⟨t,ht⟩ := hw4
  refine ⟨t,?_⟩
  change q-1 = 4*g*t
  rw [hw,ht]
  ring

-- Every new factor shares a multiple of C with all previous factors.
lemma common_exponent {M C : ℕ} (hM : 1 < M) (hc : 0 < C)
    (hcom : ∀ q ∈ M.primeFactors, C ∣ q-1) :
    ∃ d : ℕ, 0 < d ∧ d ∣ M-1 ∧
      C^(M.primeFactors.card-1)*d < ∏ q ∈ M.primeFactors, q ∧
      (∀ q ∈ M.primeFactors, (q-1).gcd (M-1) ∣ d) ∧
      ∀ x : ℕ, 0 < x → x^(M-1) ≡ 1 [MOD M] → x^d ≡ 1 [MOD M] := by
  let S := M.primeFactors
  let f (q : ℕ) := (q-1)/C
  let D := C * ∏ q ∈ S, f q
  let d := D.gcd (M-1)
  have hpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have ps : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,hpm,by omega⟩
  have one : 0 < S.card := card_pos.mpr ⟨p,ps⟩
  have val (q) (h : q ∈ S) : C*f q = q-1 := Nat.mul_div_cancel' (hcom q h)
  have gt (q) (h : q ∈ S) : 0 < q-1 := by
    have := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  have fpos (q) (h : q ∈ S) : 0 < f q := by
    have := gt q h
    rw [← val q h] at this
    exact Nat.pos_of_mul_pos_left this
  have hd : 0 < D := Nat.mul_pos hc (prod_pos fpos)
  have eq : C^(S.card-1)*D = ∏ q ∈ S, (q-1) := by
    unfold D
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel one,← prod_const,← prod_mul_distrib]
    exact prod_congr rfl val
  have low : C^(S.card-1)*d < ∏ q ∈ S, q := by
    calc
      _ ≤ C^(S.card-1)*D := Nat.mul_le_mul_left _ (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _))
      _ = _ := eq
      _ < _ := prod_lt_prod gt (fun q _ => Nat.sub_le q _) ⟨p,ps,by have := hp.two_le; omega⟩
  have div (q) (hq : q ∈ S) : (q-1).gcd (M-1) ∣ d := by
    have dq : q-1 ∣ D := by
      rw [← val q hq]
      exact mul_dvd_mul_left _ (dvd_prod_of_mem f hq)
    exact Nat.gcd_dvd_gcd_of_dvd_left _ dq
  refine ⟨d,hpos,Nat.gcd_dvd_right _ _,low,div,?_⟩
  intro x hx pow
  apply ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr ?_).symm
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e hq he
  by_cases ez : e = 0
  · simp [ez]
  have mem : q ∈ S :=
    Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self _ ez).trans he,by omega⟩
  have u := prime_power_constraint hM hq (Nat.pos_of_ne_zero ez) he hx pow
  have v := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp u.symm
  exact v.trans (Nat.pow_sub_one_dvd_pow_sub_one x (div q mem))

lemma mersenne_period {k d : ℕ} (hk : 1 < k) (hd : 0 < d)
    (a : 2^d ≡ 1 [MOD 2^k-1]) : k ∣ d := by
  have dv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp a.symm
  have common := Nat.dvd_gcd (dvd_refl (2^k-1)) dv
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at common
  have hg := Nat.gcd_pos_of_pos_right k hd
  have gt : 2 ≤ 2^(k.gcd d) := Nat.le_self_pow hg.ne' 2
  have le := Nat.le_of_dvd (show 0 < 2^(k.gcd d)-1 by omega) common
  have he : k.gcd d = k := by
    have := Nat.le_of_dvd (by omega : 0 < k) (Nat.gcd_dvd_left k d)
    by_contra ne
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show k.gcd d < k by omega)
    omega
  exact he ▸ Nat.gcd_dvd_right k d

lemma common_modulus {k q : ℕ} (hk : 2 < k) (hq : q.Prime) (hd : q ∣ 2^k-1) :
    (if k.Prime then 2*k else 2) ∣ q-1 := by
  have ht := Nat.one_le_pow k 2 (by decide)
  have h2 := dvd_pow_self 2 (show k ≠ 0 by omega)
  have ne : q ≠ 2 := by rintro rfl; omega
  have odd := hq.odd_of_ne_two ne
  have two : 2 ∣ q-1 := by have := Nat.odd_iff.mp odd; omega
  split_ifs with hp
  · apply (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd two
    have e := Nat.ModEq.pow_card_sub_one_eq_one hq (Nat.coprime_two_left.mpr odd)
    have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp e.symm
    have both := Nat.dvd_gcd hd div
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
    by_contra h
    rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one] at both
    exact hq.not_dvd_one both
  exact two

lemma compression {k b : ℕ} (hk : 2 < k) (hb : 1 < b)
    (a2 : 2^(2^k-2) ≡ 1 [MOD 2^k-1]) (ab : b^(2^k-2) ≡ 1 [MOD 2^k-1]) :
    let M := 2^k-1
    let C := if k.Prime then 2*k else 2
    ∃ d : ℕ, 0 < d ∧ k ∣ d ∧ d ∣ M-1 ∧
      C^(M.primeFactors.card-1)*d < ∏ q ∈ M.primeFactors, q ∧
      (∀ q ∈ M.primeFactors, (q-1).gcd (M-1) ∣ d) ∧ b^d ≡ 1 [MOD M] := by
  intro M C
  have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
  have cm (q) (hq : q ∈ M.primeFactors) : C ∣ q-1 :=
    common_modulus hk (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨d,hd,div,lo,all,pow⟩ := common_exponent (by unfold M; omega : 1 < M)
    (by unfold C; split <;> omega : 0 < C) cm
  exact ⟨d,hd,mersenne_period (by omega) hd (pow 2 (by decide) a2),div,lo,all,pow b (by omega) ab⟩

lemma no_early_squares : ∀ i j : Fin 64,
    let q := 64 * i.val + j.val
    1 < q → 2^(q-1) ≡ 1 [MOD q^2] → q = 1093 ∨ q = 3511 := by decide +kernel

lemma exponent_exclusions {k : ℕ} (hk : 1 < k) (hd : k ∣ 2^k-2) :
    ¬ 4 ∣ k ∧ ¬ 9 ∣ k := by
  have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
  constructor
  · intro h
    have := h.trans hd
    have h4 : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k from hk)
    omega
  · intro h
    have eq : 2^k ≡ 2 [MOD 9] :=
      ((Nat.modEq_iff_dvd' (by omega : 2 ≤ 2^k)).mpr (h.trans hd)).symm
    have two := eq.pow 2
    rw [← pow_mul] at two
    obtain ⟨d,hd⟩ := h
    have one := (by decide : 2^18 ≡ 1 [MOD 9]).pow d
    rw [← pow_mul,show 18*d=k*2 by omega,one_pow] at one
    exact (by decide : ¬ (1 ≡ 2^2 [MOD 9])) (one.symm.trans two)

lemma trim_divisor {p g s : ℕ} (hp : p.Prime) (hs : p ∣ s) (hd : g ∣ p*s)
    (hg : ¬ p*p ∣ g) : g ∣ s := by
  by_cases h : p ∣ g
  · obtain ⟨a,rfl⟩ := h
    have np : ¬ p ∣ a := fun e => hg (mul_dvd_mul_left p e)
    have d := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    obtain ⟨t,rfl⟩ := hs
    exact mul_dvd_mul_left _ ((hp.coprime_iff_not_dvd.mpr np).symm.dvd_of_dvd_mul_left d)
  exact (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd

lemma square_cutoff {q k : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2) (hq : q.Prime)
    (h : q^2 ∣ 2^k-1) (hw : 2^(q-1) ≡ 1 [MOD q^2]) : 4096 ≤ q := by
  by_contra! small
  have t := no_early_squares ⟨q/64,by omega⟩ ⟨q%64,by omega⟩
  change 1 < 64*(q/64)+q%64 → _ at t
  simp only [Nat.div_add_mod] at t
  have div : q ∣ 2^k-1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans h
  have flt := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    (hw.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))).symm
  have common := Nat.dvd_gcd div flt
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at common
  have help (p s : ℕ) (hp : p.Prime) (hs : p ∣ s) (eq : q-1=p*s)
      (no : ¬ p*p ∣ k) : q ∣ 2^s-1 := by
    have gd := trim_divisor hp hs (show k.gcd (q-1) ∣ p*s by
      rw [← eq]; exact Nat.gcd_dvd_right _ _) (fun d => no (d.trans (Nat.gcd_dvd_left _ _)))
    exact common.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 gd)
  obtain ⟨no4,no9⟩ := exponent_exclusions hk kd
  rcases t hq.one_lt hw with rfl|rfl
  · exact (by decide +kernel : ¬1093 ∣ 2^546-1) (help 2 546 Nat.prime_two (by decide) rfl no4)
  exact (by decide +kernel : ¬3511 ∣ 2^1170-1) (help 3 1170 Nat.prime_three (by decide) rfl no9)

lemma repeated_saving {M q : ℕ} (h : M ≠ 0) (hq : q.Prime) (h2 : q^2 ∣ M) :
    q * (∏ p ∈ M.primeFactors, p) ≤ M := by
  have qm : q ∈ M.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2,h⟩
  rw [← mul_prod_erase _ (fun p => p) qm,← mul_assoc,← pow_two]
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h)
  have cp : (q^2).Coprime (∏ p ∈ M.primeFactors.erase q, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes hq (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))).mpr
      (ne_of_mem_erase hp).symm
  exact cp.mul_dvd_of_dvd_of_dvd h2 ((prod_dvd_prod_of_subset _ _ (fun i => i)
    (erase_subset q M.primeFactors)).trans (Nat.prod_primeFactors_dvd M))

-- Compare the two expressions for X² when X is congruent to 1 or -1 modulo h.
lemma cube_slope {X h a c w : ℕ}
    (hx : Even X) (ha : 0 < a) (hc : 0 < c) (hp : 3 ≤ a*c)
    (eq : X^2 = 1 + h*(a+c) + 2*h^2*(a*c))
    (hw : X = h*w+1 ∨ X+1 = h*w) : h ≤ 4*(a*c) := by
  by_contra! hh
  have h2 : 2 ≤ h := by omega
  have sp : a+c ≤ a*c+1 := by nlinarith
  have hle : X < h*(a+c) := by
    have r : h*(a+c)+1 < h^2*(a^2+c^2) := by
      have i : a+c ≤ a^2+c^2 := by nlinarith
      have l : h+2 ≤ h^2 := by nlinarith
      have j := Nat.mul_le_mul l i
      nlinarith
    by_contra! h'
    have t := Nat.pow_le_pow_left h' 2
    nlinarith
  have wl : w ≤ a+c := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
    omega
  have bound : a+c+2*w < h := by omega
  rcases hw with e|e
  · have d : a+c+h*(2*(a*c))=2*w+h*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < h)
      rw [e] at eq
      nlinarith
    have y : a+c=2*w := by
      apply Nat.ModEq.eq_of_lt_of_lt _ (by omega : a+c < h) (by omega)
      change (a+c)%h=2*w%h
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % h) d
    rw [y] at eq
    have even2 : 2 ∣ X^2 := dvd_pow (even_iff_two_dvd.mp hx) (by decide)
    rw [show h*(2*w)=2*(h*w) by ring,show 2*h^2*(a*c)=2*(h^2*(a*c)) by ring] at eq
    omega
  · have d : a+c+2*w+h*(2*(a*c))=h*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < h)
      have s := congrArg (fun z : ℕ => z^2) e
      nlinarith
    have y : (a+c+2*w)%h = 0 := by
      simpa only [Nat.add_mul_mod_self_left,Nat.mul_mod_right] using congrArg (· % h) d
    rw [Nat.mod_eq_of_lt bound] at y
    omega

lemma cube_factored {X h a c : ℕ}
    (hx : Even X) (ha : 0 < a) (hc : 0 < c) (hp : 3 ≤ a*c)
    (eq : 2*X^2=(1+2*h*a)*(1+2*h*c)+1)
    (hw : h ∣ X-1 ∨ h ∣ X+1) (xp : 0 < X) :
    h^3 < (1+2*h*a)*(1+2*h*c) := by
  have s : X^2=1+h*(a+c)+2*h^2*(a*c) := by nlinarith
  have low : h ≤ 4*(a*c) := by
    rcases hw with ⟨w,e⟩|⟨w,e⟩
    · exact cube_slope (w := w) hx ha hc hp s (.inl (by omega))
    · exact cube_slope (w := w) hx ha hc hp s (.inr e)
  nlinarith [Nat.mul_le_mul_left (h^2) low]

lemma cube_local {j k q r h : ℕ} (hj : 0 < j) (hk : k=2*j+1)
    (hq : q.Prime) (hr : 1 < r) (hm : 2^k-1=q*r)
    (ho : Odd h) (hd : h ∣ (q-1).gcd (r-1)) (hw : h ∣ 2^j-1 ∨ h ∣ 2^j+1) :
    h^3 < 2^k-1 := by
  have kp : 3 ≤ k := by omega
  have h8 : 8 ∣ 2^k := pow_dvd_pow 2 kp
  have h8' : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) kp
  have qd : q ∣ 2^k-1 := ⟨r,hm⟩
  have qr8 : q%8=1 ∧ r%8=7 ∨ q%8=7 ∧ r%8=1 := by
    have u : (q*r)%8=7 := by omega
    rw [Nat.mul_mod] at u
    rcases two_residues ⟨j,hk⟩ hq qd with e|e <;> rw [e] at u <;> omega
  have cp := Nat.coprime_two_left.mpr ho
  obtain ⟨a,ha⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2 ∣ q-1 by omega)
    (hd.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨c,hc⟩ := cp.mul_dvd_of_dvd_of_dvd (show 2 ∣ r-1 by omega)
    (hd.trans (Nat.gcd_dvd_right _ _))
  have ql := hq.one_lt
  have ap : 0 < a := Nat.pos_of_mul_pos_left (by omega : 0 < 2*h*a)
  have cp' : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < 2*h*c)
  have mult : 3 ≤ a*c := by
    rw [mul_assoc] at ha hc
    rcases qr8 with u|u
    · have x : 4 ∣ a := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ h*a by omega)
      exact le_trans (by omega : 3 ≤ a) (Nat.le_mul_of_pos_right a cp')
    · have x : 4 ∣ c := (cp.pow_left 2).dvd_of_dvd_mul_left (show 4 ∣ h*c by omega)
      exact le_trans (by omega : 3 ≤ c) (Nat.le_mul_of_pos_left c ap)
  have eq : 2*(2^j)^2=2^k := by rw [← pow_mul,mul_comm j, hk,pow_succ',mul_comm]
  have ht : 2^k-1=(1+2*h*a)*(1+2*h*c) := by
    rw [hm,show 1+2*h*a=q by omega,show 1+2*h*c=r by omega]
  rw [ht]
  exact cube_factored (even_iff_two_dvd.mpr (dvd_pow_self 2 hj.ne')) ap cp' mult
    (by omega) hw (by positivity)

lemma sign_of_prime_power {p e X : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (xp : 1 ≤ X) (hd : p^e ∣ 2*(X^2-1)) : p^e ∣ X-1 ∨ p^e ∣ X+1 := by
  have cp := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have d := (cp.pow_left e).dvd_of_dvd_mul_left hd
  rw [show X^2-1=(X+1)*(X-1) by simpa using Nat.sq_sub_sq X 1] at d
  by_cases h : p ∣ X-1
  · have no : ¬p ∣ X+1 := by
      intro y
      have u := Nat.dvd_sub y h
      rw [show X+1-(X-1) = 2 by omega] at u
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp u).resolve_left hp.ne_one)
    exact .inl (((hp.coprime_iff_not_dvd.mpr no).pow_left e).dvd_of_dvd_mul_left d)
  exact .inr (((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right d)

lemma cube_prime_power {k q r p e : ℕ} (hk : 2 < k) (odd : Odd k) (hq : q.Prime)
    (hr : 1 < r) (hm : 2^k-1=q*r) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p^e ∣ (q-1).gcd (2^k-2)) : (p^e)^3 < 2^k-1 := by
  obtain ⟨j,hj⟩ := odd
  have xp : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have eq : 2^k=2*(2^j)^2 := by rw [hj,← pow_mul,mul_comm j,pow_succ']
  have sign := sign_of_prime_power hp hp2 xp
    (show p^e ∣ 2*((2^j)^2-1) by
      rw [Nat.mul_sub, mul_one,← eq]
      exact hd.trans (Nat.gcd_dvd_right _ _))
  have adj := gcd_complement (q:=q) (r:=r) (e:=1) hq hr (by rwa [pow_one] : 2^k-1=q^1*r)
  rw [show 2^k-1-1=2^k-2 by omega] at adj
  rw [adj] at hd
  exact cube_local (by omega : 0 < j) hj hq hr hm (hp.odd_of_ne_two hp2).pow hd sign

lemma prime_power_in_lcm {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    {S : Finset ℕ} {f : ℕ → ℕ} (hd : p^e ∣ S.lcm f) :
    ∃ q ∈ S, p^e ∣ f q := by
  induction S using Finset.induction_on with
  | empty =>
    rw [lcm_empty] at hd
    exact False.elim (hp.not_dvd_one ((dvd_pow_self _ he.ne').trans hd))
  | @insert a s _ ih =>
    rw [lcm_insert] at hd
    change p^e ∣ Nat.lcm (f a) (s.lcm f) at hd
    have u : p^e ∣ f a ∨ p^e ∣ s.lcm f := by
      by_cases x : f a = 0
      · simp [x]
      by_cases y : s.lcm f = 0
      · simp [y]
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x y),Nat.factorization_lcm x y,
        Finsupp.sup_apply] at hd
      rw [hp.pow_dvd_iff_le_factorization x,hp.pow_dvd_iff_le_factorization y]
      exact le_max_iff.mp hd
    rcases u with u|u
    · exact ⟨a,mem_insert_self a s,u⟩
    obtain ⟨q,hq,e⟩ := ih u
    exact ⟨q,mem_insert_of_mem hq,e⟩

lemma near_divisor {m g : ℕ} (hm : 0 < m) (hd : g ∣ m) (hh : m < 2*g) : m = g := by
  have lo := Nat.le_of_dvd hm hd
  by_contra hn
  have := Nat.le_of_dvd (by omega : 0 < m-g) (Nat.dvd_sub hd (dvd_refl g))
  omega

-- For even k, work separately with the two factors of X² - 1.
lemma square_modulus_bound {x q g : ℕ} (hx : 4 ≤ x) (hq : q.Prime)
    (hd : q ∣ x^2-1) (hg : g ∣ q-1) (he : g ∣ x^2-2) :
    g^3 < x^2-1 := by
  have hq1 := hq.one_lt
  have gl := Nat.le_of_dvd (by omega : 0 < q-1) hg
  have xx : 16 ≤ x^2 := by nlinarith
  by_cases g2 : g ≤ 2
  · have := Nat.pow_le_pow_left g2 3
    norm_num at this; omega
  have qm : q ≡ 1 [MOD g] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hg).symm
  have em : x^2 ≡ 2 [MOD g] := ((Nat.modEq_iff_dvd' (by omega : 2 ≤ x^2)).mpr he).symm
  have small (s : ℕ) (hs : s < x) : s^2 < x^2-1 := by
    have : s^2+1 < x^2 := by nlinarith
    omega
  rw [show x^2-1=(x+1)*(x-1) by simpa using Nat.sq_sub_sq x 1] at hd
  rcases hq.dvd_mul.mp hd with d|d
  · obtain ⟨r,hr⟩ := d
    have rp := Nat.pos_of_mul_pos_left (by omega : 0 < q*r)
    have u := qm.mul_right r
    rw [← hr,one_mul] at u
    have xm : x ≡ r-1 [MOD g] := by
      apply Nat.ModEq.add_right_cancel' 1
      rwa [Nat.sub_add_cancel rp]
    have gm := (xm.pow 2).symm.trans em
    have gt : 3 ≤ r := by
      by_contra! v
      have t : (r-1)^2 ≤ 1 := Nat.pow_le_pow_left (by omega : r-1 ≤ 1) 2
      have := gm.eq_of_lt_of_lt (by omega) (by omega)
      omega
    have rs : 4 ≤ (r-1)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ r-1) 2
    have gr : g ≤ (r-1)^2-2 :=
      Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega : 2 ≤ (r-1)^2)).mp gm.symm)
    have less : g < r^2 := by
      have := Nat.pow_le_pow_left (by omega : r-1 ≤ r) 2
      omega
    have le : g*r < x := by
      have b := Nat.mul_le_mul_right r (show g+1 ≤ q by omega)
      rw [add_mul, one_mul] at b
      omega
    have bound := Nat.mul_le_mul_left (g^2) less.le
    rw [← pow_succ,← mul_pow] at bound
    exact bound.trans_lt (small _ le)
  · obtain ⟨r,hr⟩ := d
    have rp := Nat.pos_of_mul_pos_left (by omega : 0 < q*r)
    have u := (qm.mul_right r).add (Nat.ModEq.refl 1)
    rw [← hr,Nat.sub_add_cancel (by omega : 1 ≤ x),one_mul] at u
    have gm := (u.pow 2).symm.trans em
    have ge : g ∣ (r+1)^2-2 :=
      (Nat.modEq_iff_dvd' (by nlinarith : 2 ≤ (r+1)^2)).mp gm.symm
    have aux : (r+1)^2-2+2=(r+1)^2 := Nat.sub_add_cancel (by nlinarith)
    have ep : 0 < (r+1)^2-2 := by nlinarith
    have low := Nat.le_of_dvd ep ge
    have hi : (r+1)^2-2 ≤ 2*r^2 := by nlinarith
    have big : g ≤ r^2 ∨ 2*g ≤ q-1 := by
      by_contra! sm
      have qg := near_divisor (by omega : 0 < q-1) hg sm.2
      have eq := near_divisor ep ge (by omega)
      have qr : q = r*(r+2) := by nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]
      have div : r ∣ q := ⟨_,qr⟩
      rcases (Nat.dvd_prime hq).mp div with e|e <;> nlinarith
    have bound : g^3 ≤ (q*r)^2 := by
      rcases big with lo|lo
      · have v := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : g ≤ q) 2) lo
        rwa [← pow_succ,← mul_pow] at v
      have v := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2*g ≤ q) 2) (low.trans hi)
      nlinarith
    exact bound.trans_lt (small _ (by omega))

lemma even_cube {k q : ℕ} (hk : 3 < k) (he : Even k) (hq : q.Prime) (hm : q ∣ 2^k-1) :
    ((q-1).gcd (2^k-2))^3 < 2^k-1 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp he
  have hx : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j)
  rw [show 2^k=(2^j)^2 by rw [←pow_mul,hj,mul_comm]] at hm ⊢
  exact square_modulus_bound hx hq hm (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

-- Use cyclotomic factors to realize divisors of k as distinct orders.
lemma realize_divisor {k d : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2)
    (hd : d ∈ k.divisors.erase 1) :
    ∃ q ∈ (2^k-1).primeFactors, d = orderOf (2 : ZMod q) := by
  obtain ⟨ne,dm⟩ := mem_erase.mp hd
  have dk := (Nat.mem_divisors.mp dm).1
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dk (by omega)
  have val : 1 < (eval (2 : ℤ) (cyclotomic d ℤ)).natAbs :=
    sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < d) (by decide : (2:ℕ) ≠ 1)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd val.ne'
  have dvd : (q : ℤ) ∣ eval 2 (cyclotomic d ℤ) := Int.natCast_dvd.mpr dq
  have dv : (cyclotomic d ℤ) ∣ X^k - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < k) ℤ]
    exact dvd_prod_of_mem (fun i => cyclotomic i ℤ) dm
  have hx : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have qm : q ∣ 2^k-1 := by
    have e := dvd.trans (eval_dvd (x := 2) dv)
    rw [eval_sub, eval_pow, eval_X, eval_one] at e
    apply Int.natCast_dvd_natCast.mp
    rwa [Nat.cast_sub (by omega : 1 ≤ 2^k),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have qd : ¬ q ∣ d := by
    intro bad
    have e := Nat.dvd_sub qm (bad.trans (dk.trans kd))
    rw [show 2^k-1-(2^k-2)=1 by omega] at e
    exact hq.not_dvd_one e
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero (d : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff _ _).mp qd⟩
  have r : (cyclotomic d (ZMod q)).IsRoot 2 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
    have s := eval_map_apply (p := cyclotomic d ℤ) (Int.castRingHom (ZMod q)) 2
    rw [map_cyclotomic] at s
    simpa only [Polynomial.IsRoot,Int.coe_castRingHom,Int.cast_ofNat] using
      s.trans (show (Int.castRingHom (ZMod q)) (eval 2 (cyclotomic d ℤ)) = 0 from z)
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,qm,by omega⟩,
    (isRoot_cyclotomic_iff.mp r).eq_orderOf⟩

lemma count_exponent_divisors {k : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2) :
    2^k.primeFactors.card ≤ k.divisors.card ∧
    k.divisors.card ≤ (2^k-1).primeFactors.card + 1 := by
  constructor
  · rw [Nat.card_divisors (by omega : k ≠ 0),← prod_const]
    apply prod_le_prod'
    intro q hq
    have pos := ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization
      (by omega : k ≠ 0)).mp (Nat.dvd_of_mem_primeFactors hq)
    omega
  choose! f mem eq using fun d hd => realize_divisor hk kd (d := d) hd
  have le : (k.divisors.erase 1).card ≤ (2^k-1).primeFactors.card := by
    apply card_le_card_of_injOn f (fun d hd => mem d hd)
    intro a ha b hb he
    exact (eq a ha).trans ((congrArg (fun q => orderOf (2 : ZMod q)) he).trans (eq b hb).symm)
  rw [← card_erase_add_one (Nat.one_mem_divisors.mpr (by omega : k ≠ 0))]
  omega

lemma even_divisor_count {k : ℕ} (hk : 2 < k) (kd : k ∣ 2^k-2)
    (he : Even k) : 7 ≤ (2^k-1).primeFactors.card := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp he
  have jp : 1 < j := by omega
  have odd : Odd j := Nat.odd_iff.mpr (by
    have := pow_dvd_pow 2 (by omega : 2 ≤ k)
    have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    norm_num at this
    have h4 : ¬4 ∣ k := fun h => by have := h.trans kd; omega
    omega)
  obtain ⟨p,hp,pj⟩ := Nat.exists_prime_and_dvd jp.ne'
  have op := odd.of_dvd_nat pj
  have cp := Nat.coprime_two_left.mpr op
  have pk : p ∣ k := by rw [hj]; exact dvd_mul_of_dvd_right pj 2
  have other : ∃ q : ℕ, q.Prime ∧ q ∣ j ∧ q ≠ p := by
    by_contra! hn
    have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (by omega : j ≠ 0) (fun {q} => hn q)
    have dj : p-1 ∣ j-1 := by
      have := Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd j.primeFactorsList.length)
      rwa [pow_one,← pure] at this
    obtain ⟨s,hs⟩ := dj
    have u := (Nat.ModEq.pow_card_sub_one_eq_one hp cp).pow (2*s)
    rw [← pow_mul,show (p-1)*(2*s)=k-2 by rw [mul_left_comm,←hs]; omega,one_pow] at u
    have v := u.mul_right (2^2)
    rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ k),one_mul] at v
    have t : 2 ≤ 2^k := Nat.le_self_pow (by omega : k ≠ 0) 2
    have w : 2 ≡ 2^k [MOD p] := (Nat.modEq_iff_dvd' t).mpr (pk.trans kd)
    have bad := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 2^2)).mp (w.trans v)
    exact op.not_two_dvd_nat (by
      have eq := ((Nat.dvd_prime Nat.prime_two).mp bad).resolve_left hp.ne_one
      exact eq ▸ dvd_refl p)
  obtain ⟨q,hq,qj,ne⟩ := other
  have qk : q ∣ k := by rw [hj]; exact dvd_mul_of_dvd_right qj 2
  have hp2 := (Nat.odd_iff.mp op)
  have hq2 := Nat.odd_iff.mp (odd.of_dvd_nat qj)
  have hx : 3 ≤ k.primeFactors.card := by
    have sub : ({2,p,q} : Finset ℕ) ⊆ k.primeFactors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,⟨j,hj⟩,by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp,pk,by omega⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq,qk,by omega⟩
    have card : ({2,p,q} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp; omega),card_insert_of_notMem (by simp; omega),card_singleton]
    exact card ▸ card_le_card sub
  obtain ⟨lb,ub⟩ := count_exponent_divisors (by omega) kd
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  norm_num at this
  omega

-- Each prime power in the lcm occurs in a single local exponent.
lemma cube_exponent {k : ℕ} (hk : 3 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hn : ¬ (2^k-1).Prime) :
    let M := 2^k-1
    let D := M.primeFactors.lcm fun q => (q-1).gcd (M-1)
    let C := if k.Prime then 2*k else 2
    0 < D ∧ k ∣ D ∧ D ∣ M-1 ∧
    C^(M.primeFactors.card-1)*D < ∏ q ∈ M.primeFactors, q ∧
    (∀ p e : ℕ, p.Prime → p^e ∣ D → (p^e)^3 < M) ∧
    (k-1)^D ≡ 1 [MOD M] := by
  intro M D C
  have ht : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hm : 8 < M := by unfold M; omega
  have ev : Even (M-1) := by
    have := dvd_pow_self 2 (by omega : k ≠ 0)
    rw [even_iff_two_dvd]; unfold M; omega
  have hd : k ∣ M-1 := exponent_filter (by omega) ev (h.of_dvd (dvd_mul_left _ _))
  have km : (k-1)^(M-1) ≡ 1 [MOD M] := h.of_dvd (dvd_mul_right _ _)
  have a2 := (strip_two (M := M) (v := 0) (b := k-1) rfl hd (by simp) km).1
  obtain ⟨d,dpos,_,dv,lo,all,_⟩ := compression (by omega : 2 < k) (by omega : 1 < k-1) a2 km
  have DD : D ∣ d := Finset.lcm_dvd all
  have dp := Nat.pos_of_dvd_of_pos DD dpos
  have pow (x : ℕ) (hx : 0 < x) (px : x^(M-1) ≡ 1 [MOD M]) : x^D ≡ 1 [MOD M] := by
    apply ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr ?_).symm
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro q e hq he
    by_cases ez : e=0
    · simp [ez]
    have u := prime_power_constraint (by omega : 1 < M) hq (Nat.pos_of_ne_zero ez) he hx px
    have v := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp u.symm
    have mem : q ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self _ ez).trans he,by omega⟩
    have gD : (q-1).gcd (M-1) ∣ D := Finset.dvd_lcm mem
    exact v.trans (Nat.pow_sub_one_dvd_pow_sub_one x gD)
  refine ⟨dp,mersenne_period (by omega) dp (pow 2 (by decide) a2),DD.trans dv,
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd dpos DD)).trans_lt lo,?_,pow _ (by omega) km⟩
  intro p e hp he
  by_cases ez : e=0
  · simp [ez]; omega
  by_cases pe : p=2
  · subst p
    have four := pow_dvd_pow 2 (show 2 ≤ k by omega)
    have ex : ¬ 4 ∣ M-1 := by unfold M; norm_num at four; omega
    have e1 : e = 1 := by
      by_contra ne
      exact ex ((pow_dvd_pow 2 (show 2 ≤ e by omega)).trans (he.trans (DD.trans dv)))
    rw [e1,pow_one]
    exact hm
  obtain ⟨q,hq,hg⟩ := prime_power_in_lcm hp (Nat.pos_of_ne_zero ez) he
  have pq := Nat.prime_of_mem_primeFactors hq
  obtain ⟨r,hr⟩ := Nat.dvd_of_mem_primeFactors hq
  have r1 : 1 < r := by
    by_contra! le
    rcases (show r=0 ∨ r=1 by omega) with z|z
    · rw [z,mul_zero] at hr; omega
    rw [z,mul_one] at hr
    apply hn
    change M.Prime
    rwa [hr]
  rcases Nat.even_or_odd k with he|ho
  · have g0 := Nat.gcd_pos_of_pos_left (2^k-2) (by have := pq.one_lt; omega : 0 < q-1)
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd g0 hg) 3).trans_lt
      (even_cube hk he pq (Nat.dvd_of_mem_primeFactors hq))
  exact cube_prime_power (by omega : 2 < k) ho pq r1 hr hp pe hg

set_option maxRecDepth 8192 in
lemma finite_interval : ∀ u : Fin 1279,
    let k := u.val
    let N := (2^k-1)*k^2
    1 < k → k ∣ 2^k-2 → (fun r : ℕ => (r*r)%N)^[k] (k-1) = ((k-1)^2)%N →
    k ∈ ([2,3,5,7,13,17,19,31,61,89,107,127,257,521,607] : List ℕ) := by decide +kernel

set_option maxRecDepth 8192 in
lemma ordowski_interval {k : ℕ} (hk : 1 < k) (hN : k < 1279)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) :
    (2^k-1).Prime ∨ ∃ m : ℕ, k = 2^(2^m)+1 := by
  have := dvd_pow_self 2 (show k ≠ 0 by omega)
  have div := exponent_filter hk (show Even (2^k-2) from even_iff_two_dvd.mpr (by omega)) (h.of_dvd (dvd_mul_left _ _))
  have pass := finite_interval ⟨k,hN⟩ hk div (orbit hk h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pass
  rcases pass with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (by decide)
  · exact .inl (lucas_lehmer_sufficiency 3 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 5 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 7 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 13 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 17 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 19 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 31 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 61 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 89 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 107 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 127 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inr ⟨3,by decide⟩
  · exact .inl (lucas_lehmer_sufficiency 521 (by decide) (by unfold LucasLehmerTest; decide +kernel))
  · exact .inl (lucas_lehmer_sufficiency 607 (by decide) (by unfold LucasLehmerTest; decide +kernel))

lemma rectangle_cut (n : ℕ) :
    ∃ H : Finset (ℕ × ℕ), H.card = 3*n^2 ∧
      ∀ x ∈ H, x.1 < 2*n ∧ x.2 < 2*n ∧ n ≤ x.1+x.2 ∧ x.1+x.2 < 3*n := by
  let row (j : ℕ) := (Ico (n-j) (min (2*n) (3*n-j))).image (fun i => (i,j))
  have sep : (↑(range (n+n)) : Set ℕ).PairwiseDisjoint row := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,eq⟩ := mem_image.mp h2
    exact ne (congrArg Prod.snd eq).symm
  have rc (j : ℕ) : (row j).card = min (2*n) (3*n-j)-(n-j) := by
    unfold row
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Nat.card_Ico]
  refine ⟨(range (n+n)).biUnion row,?_,?_⟩
  · rw [card_biUnion sep,sum_range_add,←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range n, 3*n := by
        apply sum_congr rfl
        intro j hj
        rw [rc,rc]
        have := mem_range.mp hj
        omega
      _ = 3*n^2 := by simp; ring
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hj
  obtain ⟨u,v⟩ := mem_Ico.mp hi
  dsimp
  omega

lemma cut_rows {L n : ℕ} (hl : 0 < L) :
    ∃ T : Finset (ℕ × ℕ), 3*n^2 ≤ L*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x.1 - y.1 + L*(x.2-y.2) < 2*n := by
  obtain ⟨H,cn,bound⟩ := rectangle_cut n
  let f (x : ℕ × ℕ) := x.2 % L
  have total : (∑ j ∈ range L, (H.filter (fun x => f x=j)).card) = 3*n^2 := by
    rw [sum_card_fiberwise_eq_card_filter H (range L) f,
        filter_true_of_mem (by intro x _; exact mem_range.mpr (Nat.mod_lt _ hl)),cn]
  have ex : ∃ j ∈ range L, 3*n^2 ≤ L*(H.filter (fun x => f x=j)).card := by
    by_contra! h
    have lt := Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hl.ne') h
    rw [← Finset.mul_sum,total,sum_const,card_range,smul_eq_mul] at lt
    exact lt_irrefl _ lt
  obtain ⟨j,_,hj⟩ := ex
  let compress (x : ℕ × ℕ) := (x.1,x.2 / L)
  have quot (x) (m : x ∈ H.filter (fun x => f x=j)) : L*(x.2/L)+j=x.2 := by
    have z : x.2%L=j := (mem_filter.mp m).2
    rw [← z,Nat.div_add_mod]
  refine ⟨(H.filter (fun x => f x=j)).image compress,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact hj
    intro x hx y hy e
    have a := quot x hx
    have b := quot y hy
    simp only [compress,Prod.mk.injEq] at e
    rw [e.2] at a
    exact Prod.ext e.1 (a.symm.trans b)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have a := quot u hu
  have b := quot v hv
  have c := bound u (mem_filter.mp hu).1
  have d := bound v (mem_filter.mp hv).1
  dsimp [compress]
  rw [Nat.mul_sub_left_distrib]
  omega

-- Count signed monomials on a hexagon. After cancelling common powers,
-- both representatives in any collision are small enough for integer equality.
lemma hex_count {q g b : ℕ} [NeZero q] [IsCyclic (ZMod q)ˣ] (hg : 0 < g) (he : Even g)
    (hb : 1 < b) (ho : Odd b) (a2 : (2 : ZMod q)^g = 1) (ab : (b : ZMod q)^g = 1)
    (T : Finset (ℕ × ℕ)) (small : ∀ x ∈ T, ∀ y ∈ T, 2*(2^(x.1-y.1)*b^(x.2-y.2)) < q) :
    2*T.card ≤ g := by
  let m (x : ℕ × ℕ) := 2^x.1*b^x.2
  let A := T.image (fun x => (m x : ZMod q))
  have unit (x : ℕ × ℕ) : IsUnit (m x : ZMod q) := by
    apply IsUnit.of_mul_eq_one ((m x : ZMod q)^(g-1))
    rw [←pow_succ',Nat.sub_add_cancel hg]
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    rw [← pow_mul,← pow_mul,
      mul_comm x.1 g,mul_comm x.2 g,pow_mul,pow_mul,a2,ab,one_pow,one_pow,one_mul]
  have cancel (x y) (hx : x ∈ T) (hy : y ∈ T) : ∃ c u v : ℕ,
      IsUnit (c : ZMod q) ∧ m x = c*u ∧ m y = c*v ∧ 2*u < q ∧ 2*v < q ∧ 0 < u := by
    let z := (min x.1 y.1,min x.2 y.2)
    let u := (x.1-y.1,x.2-y.2)
    let v := (y.1-x.1,y.2-x.2)
    refine ⟨m z,m u,m v,unit z,?_,?_,small x hx y hy,small y hy x hx,?_⟩
    · dsimp [m,z,u]
      rw [mul_mul_mul_comm,←pow_add,←pow_add,show min x.1 y.1+(x.1-y.1)=x.1 by omega,
        show min x.2 y.2+(x.2-y.2)=x.2 by omega]
    · dsimp [m,z,v]
      rw [mul_mul_mul_comm,←pow_add,←pow_add,show min x.1 y.1+(y.1-x.1)=y.1 by omega,
        show min x.2 y.2+(y.2-x.2)=y.2 by omega]
    · unfold m; positivity
  have inh (x y) (hx : x ∈ T) (hy : y ∈ T) (e : (m x : ZMod q) = (m y : ZMod q)) : x = y := by
    obtain ⟨c,u,v,cu,ex,ey,sx,sy,_⟩ := cancel x y hx hy
    rw [ex,ey,Nat.cast_mul,Nat.cast_mul] at e
    have h := (ZMod.natCast_eq_natCast_iff u v q).mp (cu.mul_left_cancel e)
    have eq := h.eq_of_lt_of_lt (by omega) (by omega)
    exact odd_inj hb ho (x := x) (y := y) (by change m x=m y; rw [ex,ey,eq])
  have ca : A.card = T.card := card_image_of_injOn (fun x hx y hy e => inh x y hx hy e)
  have dis : Disjoint A (A.image Neg.neg) := by
    apply Finset.disjoint_left.mpr
    intro v hv hneg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨_,hu,e⟩ := mem_image.mp hneg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨c,u,v,cu,ex,ey,sx,sy,pos⟩ := cancel x y hx hy
    have hz : q ∣ u + v := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      apply cu.mul_left_cancel
      rw [Nat.cast_add,mul_add,← Nat.cast_mul,← Nat.cast_mul,← ex,← ey,← e,neg_add_cancel,mul_zero]
    have := Nat.le_of_dvd (show 0 < u+v by omega) hz
    omega
  have pow (v) (hv : v ∈ A) : v^g = 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    simp only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    rw [← pow_mul,← pow_mul,
      mul_comm x.1 g,mul_comm x.2 g,pow_mul,pow_mul,a2,ab,one_pow,one_pow,one_mul]
  let roots := univ.filter (fun u : (ZMod q)ˣ => u^g = 1)
  have sub : A ∪ A.image Neg.neg ⊆ roots.image Units.val := by
    intro v hv
    have e : v^g = 1 := by
      rcases mem_union.mp hv with h|h
      · exact pow _ h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      rw [he.neg_pow,pow _ hw]
    have eq : v^(g-1)*v = 1 := by rw [← pow_succ,Nat.sub_add_cancel hg,e]
    let u : (ZMod q)ˣ := ⟨v,v^(g-1),by rw [mul_comm]; exact eq,eq⟩
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    apply Units.ext
    simpa [u] using e
  have := (card_le_card sub).trans (card_image_le.trans (IsCyclic.card_pow_eq_one_le hg))
  rw [card_union_of_disjoint dis, card_image_of_injective _ neg_injective, ca] at this
  omega

lemma local_hex {q e M b : ℕ} (hx : 1 < M) (he : Even (M-1)) (hq : q.Prime)
    (hp : 0 < e) (hd : q^e ∣ M)
    (hb : 1 < b) (ho : Odd b)
    (a2 : 2^(M-1) ≡ 1 [MOD M]) (ab : b^(M-1) ≡ 1 [MOD M])
    {n L : ℕ} (hn : 2^(2*n) < q^e) (hL : b ≤ 2^L) :
    6*n^2 ≤ L*((q-1).gcd (M-1)) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := even_iff_two_dvd.mp he
    have := (dvd_pow_self 2 hp.ne').trans hd
    omega
  have hpos : 0 < (q-1).gcd (M-1) := Nat.gcd_pos_of_pos_right _ (by omega)
  have even : Even ((q-1).gcd (M-1)) := by
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    exact even_iff_two_dvd.mpr (Nat.dvd_gcd (by omega) (even_iff_two_dvd.mp he))
  let _ : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let _ : IsCyclic (ZMod (q^e))ˣ := ZMod.isCyclic_units_of_prime_pow q hq hq2 e
  have root (n : ℕ) (hn : 0 < n) (a : n^(M-1) ≡ 1 [MOD M]) :
      (n : ZMod (q^e))^((q-1).gcd (M-1)) = 1 := by
    have power := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (prime_power_constraint hx hq hp hd hn a)
    rwa [Nat.cast_pow,Nat.cast_one] at power
  have lp : 0 < L := by by_contra! t; rw [Nat.eq_zero_of_le_zero t,pow_zero] at hL; omega
  obtain ⟨T,lb,sh⟩ := cut_rows (n := n) lp
  have small (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      2*(2^(x.1-y.1)*b^(x.2-y.2)) < q^e := by
    calc
      _ ≤ 2*(2^(x.1-y.1)*(2^L)^(x.2-y.2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
      _ = 2^(x.1-y.1+L*(x.2-y.2)+1) := by rw [pow_succ',pow_add,pow_mul]
      _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (sh x hx y hy)
      _ < q^e := hn
  have upper := hex_count (q := q^e) hpos even hb ho (by simpa using root 2 (by decide) a2)
    (root b (by omega) ab) T small
  nlinarith [Nat.mul_le_mul_left L upper]

lemma pow_100 {m : ℕ} (hm : 12 ≤ m) : 100*(m+1)+20 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

lemma prime_index_products {p z : ℕ} (hp : p.Prime)
    (hz : z ∣ 4^p-1) (hn : ¬3 ∣ z) : 2*p ∣ z-1 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    have h4 : 4 ≤ 4^p := Nat.le_self_pow hp.ne_zero 4
    have zp := Nat.pos_of_dvd_of_pos hz (by omega)
    by_cases o : z=1
    · simp [o]
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd o
    have qz := d.trans hz
    have q3 : q ≠ 3 := by rintro rfl; contradiction
    have q2 : q ≠ 2 := by
      have h := (show 2 ∣ 4 from by decide).trans (dvd_pow_self _ hp.ne_zero)
      rintro rfl; omega
    have cq : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr (hq.odd_of_ne_two q2)).pow_left 2
    have flt := Nat.ModEq.pow_card_sub_one_eq_one hq cq
    have dv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 4))).mp flt.symm
    have both := Nat.dvd_gcd qz dv
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
    have coeff : p ∣ q-1 := by
      by_contra h
      rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one] at both
      exact q3 (((Nat.dvd_prime Nat.prime_three).mp both).resolve_left hq.ne_one)
    have dp : 2*p ∣ q-1 := by
      by_cases ty : p=2
      · subst p
        have small : q ∣ 15 := qz
        have div : q ∣ 3 ∨ q ∣ 5 := hq.dvd_mul.mp small
        rcases div with e|e
        · exact (q3 (((Nat.dvd_prime Nat.prime_three).mp e).resolve_left hq.ne_one)).elim
        have := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp e).resolve_left hq.ne_one
        omega
      exact (Nat.coprime_two_left.mpr (hp.odd_of_ne_two ty)).mul_dvd_of_dvd_of_dvd
        (by have := Nat.odd_iff.mp (hq.odd_of_ne_two q2); omega) coeff
    obtain ⟨u,rfl⟩ := d
    have less : u < q*u := by nlinarith [hq.one_lt]
    have du := dvd_mul_left u q
    have su := ih u less (du.trans hz) (fun e => hn (e.trans du))
    have pos := Nat.pos_of_mul_pos_left zp
    have eq : q*u-1=(q-1)*u+(u-1) := by
      rw [Nat.sub_mul,one_mul]; omega
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_left dp _) su

lemma prime_index_residue {p z : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (hz : z ∣ 4^p-1) : z ≡ 1 [MOD 2*p] ∨ z ≡ 3 [MOD 2*p] := by
  have h4 : 4 ≤ 4^p := Nat.le_self_pow hp.ne_zero 4
  have zp := Nat.pos_of_dvd_of_pos hz (by omega)
  by_cases d : 3 ∣ z
  · have no9 : ¬9 ∣ 4^p-1 := by
      intro y
      have t : 9 ∣ 4^3-1 := by decide
      have b := Nat.dvd_gcd y t
      rw [Nat.pow_sub_one_gcd_pow_sub_one,
        ((Nat.coprime_primes hp Nat.prime_three).mpr hne).gcd_eq_one] at b
      norm_num at b
    obtain ⟨s,rfl⟩ := d
    have hs : ¬3 ∣ s := fun h => no9 ((mul_dvd_mul_left 3 h).trans hz)
    have e := prime_index_products hp ((dvd_mul_left s 3).trans hz) hs
    have u : 1 ≡ s [MOD 2*p] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ s)).mpr e
    exact .inr (by simpa using u.symm.mul_left 3)
  exact .inl (((Nat.modEq_iff_dvd' zp).mpr (prime_index_products hp hz d)).symm)

lemma middle_gap {a c d p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ha : 0 < a) (hc : 0 < c)
    (eq : 4^p-1 = d*(a+c+2*d*(a*c))) :
    2*p+1 ≤ 8*(a*c) := by
  have hd := prime_index_residue hp hp3 (show d ∣ 4^p-1 from ⟨_,eq⟩)
  have hl := prime_index_residue hp hp3
    (show a+c+2*d*(a*c) ∣ 4^p-1 by rw [eq]; exact dvd_mul_left _ _)
  obtain ⟨x,hx,dx⟩ : ∃ x : ℕ, (x=1 ∨ x=3) ∧ d ≡ x [MOD 2*p] := by
    rcases hd with m|m
    · exact ⟨1,.inl rfl,m⟩
    · exact ⟨3,.inr rfl,m⟩
  obtain ⟨y,hy,ly⟩ : ∃ y : ℕ, (y=1 ∨ y=3) ∧ a+c+2*d*(a*c) ≡ y [MOD 2*p] := by
    rcases hl with m|m
    · exact ⟨1,.inl rfl,m⟩
    · exact ⟨3,.inr rfl,m⟩
  have sm : a+c+2*x*(a*c) ≡ y [MOD 2*p] :=
    ((((dx.symm.mul_left 2).mul_right (a*c)).add_left (a+c))).trans ly
  have high : 4 ≤ a+c+2*x*(a*c) := by rcases hx with e|e <;> rw [e] <;> nlinarith
  have bottom : 2*p+1 ≤ a+c+2*x*(a*c) := by
    have pl := hp.two_le
    have div := (Nat.modEq_iff_dvd' (by omega : y ≤ a+c+2*x*(a*c))).mp sm.symm
    have := Nat.le_of_dvd (by omega : 0 < a+c+2*x*(a*c)-y) div
    omega
  rcases hx with e|e <;> rw [e] at bottom <;> nlinarith

lemma middle_bound {p q r d : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hq : 1 < q) (hr : 1 < r) (hm : 2^(2*p+1)-1=q*r)
    (qd : 2*d ∣ q-1) (rd : 2*d ∣ r-1) :
    (2*p+1)*(2*d)^2 < 8*(2^(2*p+1)-1) := by
  obtain ⟨a,ha⟩ := qd
  obtain ⟨c,hc⟩ := rd
  have ap := Nat.pos_of_mul_pos_left (by omega : 0 < 2*d*a)
  have cp := Nat.pos_of_mul_pos_left (by omega : 0 < 2*d*c)
  have xy : 2^(2*p+1)=4^p*2 := by rw [pow_succ,pow_mul]; rfl
  have hv : 1 ≤ 4^p := Nat.one_le_pow _ _ (by decide)
  have eq : 4^p-1 = d*(a+c+2*d*(a*c)) := by
    have h : 4^p*2=(2*d*a+1)*(2*d*c+1)+1 := by
      rw [show 2*d*a+1=q by omega,show 2*d*c+1=r by omega]; omega
    nlinarith [Nat.sub_add_cancel hv]
  have lo := middle_gap hp hp3 ap cp eq
  rw [hm,show q=2*d*a+1 by omega,show r=2*d*c+1 by omega]
  nlinarith [Nat.mul_le_mul_right ((2*d)^2) lo]

lemma middle_lower {p w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hw : w ∣ 4^p-1) (hg : 3 < w) : 2*p+1 ≤ w := by
  rcases prime_index_residue hp hp3 hw with e|e
  · have := Nat.le_of_dvd (by omega : 0 < w-1)
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ w)).mp e.symm)
    omega
  have := Nat.le_of_dvd (by omega : 0 < w-3)
    ((Nat.modEq_iff_dvd' (by omega : 3 ≤ w)).mp e.symm)
  omega

lemma middle_forces_prime {k p : ℕ} (hp : p.Prime) (hk : 9 < k) (idx : k=2*p+1)
    (kd : k ∣ 2^k-2) : k.Prime := by
  have p3 : p ≠ 3 := by omega
  have odd : Odd k := ⟨p,idx⟩
  have eq : 2^k-2 = 2*(4^p-1) := by
    have := Nat.one_le_pow p 4 (by decide)
    rw [idx,pow_succ,pow_mul]
    norm_num
    omega
  rw [eq] at kd
  have div := (Nat.coprime_two_left.mpr odd).symm.dvd_of_dvd_mul_left kd
  have low (t : ℕ) (dt : t ∣ k) (lt : t < k) : t ≤ 3 := by
    by_contra! gt
    have := middle_lower hp p3 (dt.trans div) gt
    omega
  rw [Nat.prime_def_lt]
  refine ⟨by omega,?_⟩
  intro a ha da
  have pos := Nat.pos_of_dvd_of_pos da (by omega : 0 < k)
  by_contra e
  have al := low a da ha
  obtain ⟨b,rfl⟩ := da
  have a2 : 2 ≤ a := by omega
  have bp : 0 < b := Nat.pos_of_mul_pos_left (by omega : 0 < a*b)
  have bl := low b (dvd_mul_left b a) (by nlinarith)
  nlinarith

-- With at most five prime factors, one full prime power is large enough
-- to force a large local exponent by the hexagon estimate.
lemma large_witness {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hn : ¬ ((2^k-1).Prime ∨ ∃ m : ℕ, k = 2^(2^m)+1))
    (hf : (2^k-1).primeFactors.card ≤ 5) :
    ∃ q ∈ (2^k-1).primeFactors, 6*k < (q-1).gcd (2^k-2) := by
  have e : ¬k < 1279 := fun lt => hn (ordowski_interval hk lt h)
  let L := (k-20)/100
  let n := (k-1)/10
  have hl : 12 ≤ L := by unfold L; omega
  have hL : k-1 ≤ 2^L := by
    have := pow_100 hl
    unfold L at *
    omega
  have size : 2*n*(2^k-1).primeFactors.card < k :=
    (Nat.mul_le_mul_left (2*n) hf).trans_lt (by unfold n; omega)
  let M := 2^k-1
  have ht : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
  have hm : 1 < M := by unfold M; omega
  have ev : Even (M-1) := by
    have := dvd_pow_self 2 (by omega : k ≠ 0)
    rw [even_iff_two_dvd]; unfold M; omega
  obtain ⟨kd,b,hb,ho,⟨s,eq⟩,ab⟩ := necessary (by omega) h (fun x => hn (.inr x)) (by omega)
  have a2 := (strip_two (M := M) rfl kd eq (h.of_dvd (dvd_mul_right _ _))).1
  have bl : b ≤ 2^L := (Nat.le_mul_of_pos_left b
    (show 0 < 2^s by positivity)).trans (eq ▸ hL)
  have factor := Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)
  have large : ∃ q ∈ M.primeFactors, 2^(2*n) < q^M.factorization q := by
    by_contra! all
    have bad : M ≤ ∏ _ ∈ M.primeFactors, 2^(2*n) :=
      calc
        M = ∏ q ∈ M.primeFactors, q^M.factorization q := factor
        _ ≤ _ := prod_le_prod' all
    rw [prod_const,← pow_mul] at bad
    have le : 2^(2*n*M.primeFactors.card+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) size
    rw [pow_succ] at le
    change 2^k-1 ≤ 2^(2*n*M.primeFactors.card) at bad
    omega
  obtain ⟨q,m,sz⟩ := large
  have pq := Nat.prime_of_mem_primeFactors m
  have dq := Nat.dvd_of_mem_primeFactors m
  have ep : 0 < M.factorization q := (pq.dvd_iff_one_le_factorization (by omega)).mp dq
  have df : q^M.factorization q ∣ M := by
    exact (dvd_prod_of_mem (fun q => q^M.factorization q) m).trans (dvd_of_eq factor.symm)
  refine ⟨q,m,?_⟩
  by_contra! le
  have hi := local_hex hm ev pq ep df hb ho a2 ab sz bl
  change (q-1).gcd (M-1) ≤ 6*k at le
  have upper := hi.trans (Nat.mul_le_mul_left L le)
  have low : k ≤ 10*n+10 := by unfold n; omega
  have ll : 100*L+20 ≤ k := by unfold L; omega
  have cmp := Nat.pow_le_pow_left (show k-10 ≤ 10*n by omega) 2
  have aux : (k-10)^2+20*k = k^2+100 := by
    have t : k-10+10=k := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) t,Nat.mul_sub_left_distrib 20 k 10]
  nlinarith [Nat.mul_le_mul_right k ll]

lemma middle_restriction {k p : ℕ} (hk : 9 < k)
    (hp : p.Prime) (idx : k=2*p+1)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hn : ¬ ((2^k-1).Prime ∨ ∃ m : ℕ, k = 2^(2^m)+1))
    (hf : (2^k-1).primeFactors.card ≤ 5) :
    k.Prime ∧ ∃ q ∈ (2^k-1).primeFactors,
      let g := (q-1).gcd (2^k-2)
      2*k^2 ≤ g ∧ k*g^2 < 8*(2^k-1) := by
  have k1 : 1 < k := by omega
  have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) k1
  have ev : Even (2^k-2) :=
    even_iff_two_dvd.mpr (by have := dvd_pow_self 2 (by omega : k ≠ 0); omega)
  have kd := exponent_filter k1 ev (h.of_dvd (dvd_mul_left _ _))
  have prime := middle_forces_prime hp hk idx kd
  have ne : p ≠ 3 := by omega
  obtain ⟨q,m,hi⟩ := large_witness k1 h hn hf
  have pq := Nat.prime_of_mem_primeFactors m
  have dq := Nat.dvd_of_mem_primeFactors m
  have qd : 2*k ∣ q-1 := by
    simpa only [if_pos prime] using common_modulus (by omega : 2 < k) pq dq
  have dm : 2*k ∣ 2^k-2 := (Nat.coprime_two_left.mpr
    (prime.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp ev) kd
  obtain ⟨w,hw⟩ := Nat.dvd_gcd qd dm
  rw [hw] at hi
  have wg : 3 < w := by by_contra! lo; nlinarith
  have eq : 2^k-2=2*(4^p-1) := by
    have := Nat.one_le_pow p 4 (by decide)
    rw [idx,pow_succ,pow_mul]
    norm_num; omega
  have wdiv : w ∣ 4^p-1 := by
    have div := Nat.gcd_dvd_right (q-1) (2^k-2)
    rw [hw,mul_assoc,eq] at div
    exact (dvd_mul_left w k).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) div)
  have kw := middle_lower hp ne wdiv wg
  obtain ⟨r,hr⟩ := dq
  have rp : 1 < r := by
    by_contra! lo
    have hv : r=1 := by
      have := Nat.pos_of_mul_pos_left (show 0 < q*r by omega)
      omega
    rw [hv,mul_one] at hr
    exact hn (.inl (by rwa [hr]))
  have gg := gcd_complement (q:=q) (r:=r) (e:=1) pq rp (by rwa [pow_one] : 2^k-1=q^1*r)
  rw [show 2^k-1-1=2^k-2 by omega] at gg
  have dl : 2*(k*w) ∣ q-1 := by
    rw [← mul_assoc,← hw]; exact Nat.gcd_dvd_left _ _
  have dr : 2*(k*w) ∣ r-1 := by
    rw [← mul_assoc,← hw,gg]; exact Nat.gcd_dvd_right _ _
  have up := middle_bound hp ne pq.one_lt rp (by rwa [← idx] : 2^(2*p+1)-1=q*r) dl dr
  rw [← idx,← mul_assoc 2 k w] at up
  refine ⟨prime,q,m,?_⟩
  dsimp only
  rw [hw]
  exact ⟨by nlinarith,up⟩

-- For k = t p^a, the relevant period modulo p^a divides gcd (p - 1) (t - 1).
lemma prime_part_filter {k t p a : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2)
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (hf : k=t*p^a) :
    p^a ∣ 2^((p-1).gcd (t-1))-1 := by
  have cop := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right a
  have hd : p^a ∣ k := by rw [hf]; exact dvd_mul_left _ _
  have h1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp
    (Nat.ModEq.pow_totient cop).symm
  have h2 : p^a ∣ 2^(k-1)-1 := by
    have h := hd.trans kd
    rw [show 2^k-2=2*(2^(k-1)-1) by
      rw [Nat.mul_sub_left_distrib,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k),mul_one]] at h
    exact cop.symm.dvd_of_dvd_mul_left h
  have both := Nat.dvd_gcd h1 h2
  have cp : p.Coprime (k-1) :=
    (((Nat.coprime_self_sub_right (by omega : 1 ≤ k)).mpr (Nat.coprime_one_right k) : k.Coprime (k-1))).of_dvd_left
      ((dvd_pow_self p ha.ne').trans hd)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.totient_prime_pow hp ha,
    (cp.pow_left _).gcd_mul_left_cancel] at both
  apply both.trans
  apply Nat.pow_sub_one_dvd_pow_sub_one
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  have gt := Nat.pos_of_mul_pos_right (show 0 < t*p^a by omega)
  have pm : 1 ≡ p [MOD p-1] := (Nat.modEq_iff_dvd' hp.pos).mpr (dvd_refl (p-1))
  have tm := (pm.pow a).mul_left t
  rw [one_pow,mul_one,←hf] at tm
  exact Nat.modEq_zero_iff_dvd.mp (((tm.sub_right gt (by omega : 1 ≤ k)).of_dvd
    (Nat.gcd_dvd_left _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)))

lemma part_sign {k t p a : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2)
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (hf : k=(2*t+1)*p^a) :
    p^a ∣ 2^t-1 ∨ p^a ∣ 2^t+1 := by
  have h := (prime_part_filter hk kd hp hp2 ha hf).trans
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_right _ _))
  rw [Nat.add_sub_cancel,mul_comm,pow_mul] at h
  apply sign_of_prime_power hp hp2 (Nat.one_le_pow _ _ (by decide))
  exact dvd_mul_of_dvd_right h _

-- For even k, k - 1 is coprime to 6. Every odd u below 23 divides 2^720 - 1.
lemma even_cofactor {k u : ℕ} (hk : 1 < k) (kd : k ∣ 2^k-2)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (dt : 2*u ∣ k) (lo : 1 < u) : 23 ≤ u := by
  have du := (dvd_mul_left u 2).trans dt
  have ek := (dvd_mul_right 2 u).trans dt
  have straight : ¬4 ∣ k := (exponent_exclusions hk kd).1
  have cu : Nat.Coprime u 2 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    by_contra r
    have y := Nat.mul_dvd_mul_left 2 (show 2 ∣ u by omega)
    exact straight (y.trans dt))))
  have mu : u ∣ 2^(k-1)-1 := by
    have h' := du.trans kd
    rw [show 2^k-2=2*(2^(k-1)-1) by
      rw [Nat.mul_sub_left_distrib,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k),mul_one]] at h'
    exact cu.dvd_of_dvd_mul_left h'
  have th : 3 ∣ 2^k-1 := Nat.pow_sub_one_dvd_pow_sub_one 2 ek
  have co3 : ¬ 3 ∣ k-1 := by
    intro d
    have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have v := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0 < k-1))).mp
      (h.of_dvd (th.trans (dvd_mul_right _ _))).symm
    have w := dvd_pow d (by omega : 2^k-2 ≠ 0)
    have := Nat.one_le_pow (2^k-2) (k-1) (by omega)
    omega
  have c6 : Nat.Coprime 6 (k-1) := Nat.Coprime.mul_left
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    (Nat.prime_three.coprime_iff_not_dvd.mpr co3)
  by_contra! z
  have fixed : ∀ j : Fin 23, j.val%2=1 → j.val ∣ 2^720-1 := by decide +kernel
  have both := Nat.dvd_gcd mu (fixed ⟨u,z⟩ (Nat.odd_iff.mp (Nat.coprime_two_right.mp cu)))
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at both
  have small : (k-1).gcd 720 ∣ 5 :=
    ((c6.pow_left 4).of_dvd_right (Nat.gcd_dvd_left (k-1) 720)).symm.dvd_of_dvd_mul_left
      ((Nat.gcd_dvd_right _ _).trans (by decide : 720 ∣ 6^4*5))
  have cut := both.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 small)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp cut with e|e <;> omega

-- Repeated squaring with an explicit depth bound for the finite divisor table.
lemma quick_pow :
    let f := fun a m d n : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%m)
      (fun _ prev u => if u=0 then 1%m else
          let v := prev (u/2)
          (v*v*a^(u%2))%m) d n
    ∀ (a m d n : ℕ), n<2^d → f a m d n = a^n % m := by
  intro f a m d n h
  induction d generalizing n with
  | zero => simp only [pow_zero] at h; rw [show n=0 by omega,pow_zero]; rfl
  | succ d ih =>
    by_cases en : n=0
    · rw [en,pow_zero]; rfl
    have evo : f a m (d+1) n = (f a m d (n/2) * f a m d (n/2) * a^(n%2))%m := by
      change (if n=0 then _ else _) = _
      rw [if_neg en]
    rw [evo]
    rw [pow_succ] at h
    have u : f a m d (n/2) ≡ a^(n/2) [MOD m] := by
      rw [ih (n/2) (by omega)]
      exact Nat.mod_mod _ _
    have r := (u.mul u).mul_right (a^(n%2))
    rw [←pow_add,←pow_add,show n/2+n/2+n%2=n by omega] at r
    exact r

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8192 in
lemma cofactor_table :
    let f := fun a m d n : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%m)
      (fun _ prev u => if u=0 then 1%m else
          let v := prev (u/2)
          (v*v*a^(u%2))%m) d n
    ∀ (u : Fin 20) (v : Fin (2^((u.val+2)/2)+1)),
    let t := u.val+1
    let w := v.val
    let pass := fun s : ℕ =>
      let k := (2*t+1)*s
      1 < s → f 2 k 28 k = 2 → k ∈ ([341,561,645,1387,1905,2047,2701,3277,4033,4369,4681,8481,10261,13981,15709,158369,1529185,2162721,2528921] : List ℕ)
    let check := fun y : ℕ => w ∣ y → pass w ∧ pass (y/w)
    check (2^t-1) ∧ check (2^t+1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma odd_cofactor_list {k s t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 20) (hs : 1 < s)
    (h : k=(2*t+1)*s) (hd : k ∣ 2^k-2) (hy : s ∣ 2^t-1 ∨ s ∣ 2^t+1) :
    k ∈ ([341,561,645,1387,1905,2047,2701,3277,4033,4369,4681,8481,10261,13981,15709,158369,1529185,2162721,2528921] : List ℕ) := by
  let f := fun a m d n : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%m)
      (fun _ prev u => if u=0 then 1%m else
          let v := prev (u/2)
          (v*v*a^(u%2))%m) d n
  have z : 2 ≤ 2^t := Nat.le_self_pow (by omega) _
  have upper : 2^t ≤ 1048576 := Nat.pow_le_pow_right (by decide : 0 < 2) ht'
  have small : s ≤ 2^t+1 := by
    rcases hy with x|x <;> have := Nat.le_of_dvd (by omega) x <;> omega
  have k2 : 2 < k := by nlinarith
  have ku : k < 2^28 := by nlinarith [Nat.mul_le_mul_left s ht']
  have slow := (Nat.modEq_iff_dvd' (Nat.le_self_pow (by omega : k ≠ 0) 2)).mpr hd
  have nn : 2^k % k = 2%k := slow.symm
  have fast : f 2 k 28 k=2 := (quick_pow 2 k 28 k ku).trans (nn.trans (Nat.mod_eq_of_lt k2))
  have w (v : ℕ) (hv : v ≤ 2^((t+1)/2)) := cofactor_table ⟨t-1,by omega⟩ ⟨v,by dsimp; rw [show t-1+2=t+1 by omega]; omega⟩
  have good (y : ℕ) (sy : s ∣ y) (yl : 0 < y) (yu : y ≤ 2^t+1)
      (spec : ∀ v : ℕ, v ≤ 2^((t+1)/2) → v ∣ y →
        ∀ r : ℕ, r=v ∨ r=y/v → 1 < r → f 2 ((2*t+1)*r) 28 ((2*t+1)*r)=2 →
        (2*t+1)*r ∈ ([341,561,645,1387,1905,2047,2701,3277,4033,4369,4681,8481,10261,13981,15709,158369,1529185,2162721,2528921] : List ℕ)) : k ∈ ([341,561,645,1387,1905,2047,2701,3277,4033,4369,4681,8481,10261,13981,15709,158369,1529185,2162721,2528921] : List ℕ) := by
    obtain ⟨r,hr⟩ := sy
    have rp : 0 < r := Nat.pos_of_mul_pos_left (by omega : 0 < s*r)
    have bd : 2^t ≤ (2^((t+1)/2))^2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [h] at fast ⊢
    by_cases le : s ≤ 2^((t+1)/2)
    · exact spec s le ⟨r,hr⟩ s (.inl rfl) hs fast
    have rl : r ≤ 2^((t+1)/2) := by
      by_contra! no
      nlinarith [Nat.mul_le_mul (show 2^((t+1)/2)+1 ≤ s by omega) no,
        Nat.one_le_pow ((t+1)/2) 2 (by decide)]
    exact spec r rl ⟨s,by rw [hr,mul_comm]⟩ s (.inr (by rw [hr,Nat.mul_div_cancel _ rp])) hs fast
  rcases hy with x|x
  · apply good (2^t-1) x (by omega) (by omega)
    intro v hv vd r hr
    have u := w v hv
    dsimp only [Fin.val_mk] at u
    rw [Nat.sub_add_cancel ht] at u
    rcases hr with rfl|rfl
    · exact (u.1 vd).1
    · exact (u.1 vd).2
  · apply good (2^t+1) x (by omega) (by omega)
    intro v hv vd r hr
    have u := w v hv
    dsimp only [Fin.val_mk] at u
    rw [Nat.sub_add_cancel ht] at u
    rcases hr with rfl|rfl
    · exact (u.2 vd).1
    · exact (u.2 vd).2

lemma smaller_orbit {k N : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) :
    N ∣ 2^k-1 →
    (fun r : ℕ => (r*r)%N)^[k] (k-1) = ((k-1)^2)%N := by
  intro d
  let f := fun r : ℕ => (r*r)%N
  have e (i : ℕ) : f^[i] (k-1) ≡ (k-1)^(2^i) [MOD N] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ,pow_mul,pow_two]
      exact (Nat.mod_mod _ _).trans (ih.mul ih)
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
  have z := (h.of_dvd (d.trans (dvd_mul_right _ _))).mul_right ((k-1)^2)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2^k),one_mul] at z
  have red : f^[k] (k-1) % N = f^[k] (k-1) := by
    have step : f^[k] (k-1) = f (f^[k-1] (k-1)) := by
      rw [← Function.iterate_succ_apply' f (k-1) (k-1),show (k-1).succ=k by omega]
    rw [step]
    exact Nat.mod_mod _ _
  exact red.symm.trans ((e k).trans z)

lemma disproval_small {k d a : ℕ} (hk : 1 < k) (hd : k=d*a)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hc : let N := 2^d-1
      ((fun r : ℕ => (r*r)%N)^[d])^[a] (k-1) ≠ ((k-1)^2)%N) : False := by
  apply hc
  have u := smaller_orbit hk h (Nat.pow_sub_one_dvd_pow_sub_one 2 (show d ∣ k from ⟨a,hd⟩))
  rw [hd,Function.iterate_mul] at u
  rw [hd]
  exact u

lemma disproval_large {k q : ℕ}
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hc : q ∣ 2^k-1 ∧ (k-1)^(q-1) ≡ 1 [MOD q] ∧
      ¬ (k-1)^((2^k-2)%(q-1)) ≡ 1 [MOD q]) : False := by
  obtain ⟨hd,per,fail⟩ := hc
  have p := (per.pow ((2^k-2)/(q-1))).mul_right ((k-1)^((2^k-2)%(q-1)))
  rw [← pow_mul,← pow_add,Nat.div_add_mod,one_pow,one_mul] at p
  exact fail (p.symm.trans (h.of_dvd (hd.trans (dvd_mul_right _ _))))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
lemma eliminate_list {k : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (hl : k ∈ ([341,561,645,1387,1905,2047,2701,3277,4033,4369,4681,8481,10261,13981,15709,158369,1529185,2162721,2528921] : List ℕ)) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact disproval_small (d:=31) (a:=11) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=33) (a:=17) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=15) (a:=43) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=73) (a:=19) hk rfl h (by decide +kernel)
  · exact disproval_large (q:=2287) h (by decide +kernel)
  · exact disproval_small (d:=23) (a:=89) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=37) (a:=73) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=29) (a:=113) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=37) (a:=109) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=257) (a:=17) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=151) (a:=31) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=33) (a:=257) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=331) (a:=31) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=41) (a:=341) hk rfl h (by decide +kernel)
  · exact disproval_small (d:=23) (a:=683) hk rfl h (by decide +kernel)
  · exact disproval_large (q:=233) h (by decide +kernel)
  · exact disproval_large (q:=122921) h (by decide +kernel)
  · exact disproval_large (q:=89) h (by decide +kernel)
  · exact disproval_large (q:=13367) h (by decide +kernel)

-- For odd t at most 41, test divisors in complementary pairs.
-- For even t, the small odd part has already been excluded.
lemma cofactor_bound {k t p a : ℕ} (hk : 1 < k)
    (h : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2])
    (kd : k ∣ 2^k-2) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (ht : 1 < t)
    (hf : k=t*p^a) : 43 ≤ t := by
  have s := Nat.one_lt_pow ha.ne' hp.one_lt
  rcases Nat.even_or_odd t with ev|⟨m,hm⟩
  · obtain ⟨u,hu⟩ := even_iff_two_dvd.mp ev
    by_cases u1 : 1 < u
    · have := even_cofactor hk kd h (show 2*u ∣ k by rw [hf,hu]; exact dvd_mul_right _ _) u1
      omega
    have v := prime_part_filter hk kd hp hp2 ha hf
    rw [show t=2 by omega,show 2-1=1 by decide,Nat.gcd_one_right,pow_one] at v
    have := Nat.le_of_dvd (by decide : 0 < 2-1) v
    omega
  by_contra! small
  rw [hm] at hf
  have z := part_sign hk kd hp hp2 ha hf
  exact eliminate_list hk h (odd_cofactor_list (by omega) (by omega) s hf kd z)

lemma neg_twentyfour {z : ℕ} (h : z%24=7 ∨ z%24=23) (n : ℕ) :
    z^n ≡ z^(n%2) [MOD 24] := by
  have square : z^2 ≡ 1 [MOD 24] := by
    change z^2%24 = 1%24
    rw [pow_two,Nat.mul_mod]; rcases h with x|x <;> rw [x]
  have calc1 := (square.pow (n/2)).mul_right (z^(n%2))
  rwa [←pow_mul,←pow_add,Nat.div_add_mod,one_pow,one_mul] at calc1

lemma odd_mersenne_24 {k : ℕ} (hk : 2 < k) (ho : Odd k) :
    (2^k-1)%24=7 := by
  have x3 : 2^k ≡ 2 [MOD 3] := by
    obtain ⟨i,hi⟩ := ho
    have a := ((by decide : 2^2 ≡ 1 [MOD 3]).pow i).mul_right 2
    rwa [← pow_mul,← pow_succ,← hi,one_pow,one_mul] at a
  have v : 2^k%3=2 := x3
  have h8 : 8 ∣ 2^k := pow_dvd_pow 2 hk
  have h8' : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  omega

-- Simultaneously count the two residue classes modulo 24 and modulo p.
lemma account_residues {S : Finset ℕ} {p : ℕ}
    (h : ∀ q ∈ S, q%24=23 ∧ q ≡ 3 [MOD p] ∨ q%24=7 ∧ q ≡ 7 [MOD p]) :
    ∃ a b : ℕ, S.card=a+b ∧ (∏ q ∈ S, q) ≡ 23^a*7^b [MOD 24] ∧
      (∏ q ∈ S, q) ≡ 3^a*7^b [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp [Nat.ModEq],by simp [Nat.ModEq]⟩
  | @insert q T ne ih =>
    obtain ⟨a,b,c,u,v⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    rw [prod_insert ne,card_insert_of_notMem ne]
    rcases h q (mem_insert_self q T) with ⟨i,j⟩|⟨i,j⟩
    · refine ⟨a+1,b,by omega,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact (show q ≡ 23 [MOD 24] from i).mul u
      · rw [pow_succ',mul_assoc]
        exact j.mul v
    refine ⟨a,b+1,by omega,?_,?_⟩
    · rw [pow_succ',mul_left_comm (23^a)]
      exact (show q ≡ 7 [MOD 24] from i).mul u
    · rw [pow_succ',mul_left_comm (3^a)]
      exact j.mul v

lemma universal_residue {p k q : ℕ} (hp : p.Prime) (hp7 : 7 < p) (idx : k=2*p+1)
    (hq : q.Prime) (hd : q ∣ 2^k-1) (hv : q-1 ∣ 2^k-2) :
    q%24=23 ∧ q ≡ 3 [MOD p] ∨ q%24=7 ∧ q ≡ 7 [MOD p] := by
  have k2 : 2 < k := by omega
  have qm := two_residues (show Odd k from ⟨p,idx⟩) hq hd
  have ne : ¬ 3 ∣ q := by
    intro t
    have := t.trans hd
    have := odd_mersenne_24 k2 ⟨p,idx⟩
    omega
  have h8 : 8 ∣ 2^k := pow_dvd_pow 2 k2
  have h8' : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) k2
  have q7 : q%8=7 := by
    by_contra n
    have := (show 8 ∣ q-1 by omega).trans hv
    omega
  obtain ⟨d,e⟩ := (show 2 ∣ q-1 by omega)
  have eq : 2^k-2=2*(4^p-1) := by
    have := Nat.one_le_pow p 4 (by decide)
    rw [idx,pow_succ,pow_mul]; norm_num; omega
  rw [eq,e] at hv
  have de := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hv
  have qp := hq.one_lt
  by_cases z : 3 ∣ d
  · right
    have r : d ≡ 3 [MOD p] := by
      obtain ⟨x,ex⟩ := z
      rw [ex] at de
      have no : ¬3 ∣ x := by
        intro t
        have a := Nat.dvd_gcd ((mul_dvd_mul_left 3 t).trans de)
          (by decide : 9 ∣ 4^3-1)
        rw [Nat.pow_sub_one_gcd_pow_sub_one,((Nat.coprime_primes hp Nat.prime_three).mpr
          (by omega)).gcd_eq_one] at a
        norm_num at a
      have ve := prime_index_products hp ((dvd_mul_left x 3).trans de) no
      have u : 1 ≡ x [MOD 2*p] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr ve
      rw [ex]
      simpa using (u.symm.of_dvd (dvd_mul_left p 2)).mul_left 3
    refine ⟨by omega,?_⟩
    rw [show q=2*d+1 by omega]
    exact (r.mul_left 2).add_right 1
  left
  have ve := prime_index_products hp de z
  have r : 1 ≡ d [MOD 2*p] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mpr ve
  have n : ¬ 3 ∣ q-1 := by
    rw [e]
    exact fun h => z ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h)
  have q3 : q%3 = 2 := by omega
  have q24 : q ≡ 23 [MOD 8*3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 3)).mp ⟨q7,q3⟩
  refine ⟨q24,?_⟩
  rw [show q=2*d+1 by omega]
  exact ((r.symm.of_dvd (dvd_mul_left p 2)).mul_left 2).add_right 1

lemma modulus_seven {k p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (idx : k=2*p+1) :
    2^k-1 ≡ 7 [MOD p] := by
  have cp := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left 2
  have f := (Nat.ModEq.pow_card_sub_one_eq_one hp cp).mul_right (2^2)
  rw [←pow_succ,Nat.sub_add_cancel hp.pos,one_mul] at f
  have high : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have temp : 2^k ≡ 8 [MOD p] := by
    rw [idx,pow_succ,pow_mul]
    exact f.mul_right 2
  exact (Nat.ModEq.sub_right high (by decide : 1 ≤ 8) temp)

lemma parity_residues {a b : ℕ} (h : 23^a*7^b ≡ 7 [MOD 24]) : a%2=0 ∧ b%2=1 := by
  have u := neg_twentyfour (z := 23) (by decide) a
  have v := neg_twentyfour (z := 7) (by decide) b
  have t := (u.mul v).symm.trans h
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  have table : ∀ i j : Fin 2, 23^i.val*7^j.val ≡ 7 [MOD 24] → i.val=0 ∧ j.val=1 :=
    by decide
  exact table ⟨a%2,ha⟩ ⟨b%2,hb⟩ t

lemma universal_shape {k p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (idx : k=2*p+1)
    (hs : Squarefree (2^k-1)) (hc : ∀ q ∈ (2^k-1).primeFactors, q-1 ∣ 2^k-2)
    (hn : ¬ (2^k-1).Prime) :
    let s := (2^k-1).primeFactors.card
    Odd s ∧ p ≤ 7^(s/2)+1 ∧ ∃ u v : ℕ, s/2=u+v ∧ 1 < 3^u*7^v ∧
      (p ∣ 3^u*7^v+1 ∨ p ∣ 3^u*7^v-1) := by
  intro s
  have k2 : 2 < k := by omega
  obtain ⟨a,b,ab,m24,mp⟩ := account_residues (p:=p) (S:=(2^k-1).primeFactors)
    (fun q m => universal_residue hp hp7 idx (Nat.prime_of_mem_primeFactors m)
      (Nat.dvd_of_mem_primeFactors m) (hc q m))
  rw [Nat.prod_primeFactors_of_squarefree hs] at m24 mp
  have z := parity_residues (m24.symm.trans
    (show 2^k-1 ≡ 7 [MOD 24] from odd_mersenne_24 k2 ⟨p,idx⟩))
  change s=a+b at ab
  refine ⟨Nat.odd_iff.mpr (by omega),?_⟩
  have one : s ≠ 1 := by
    intro y
    obtain ⟨q,hq⟩ := card_eq_one.mp y
    have mq : q ∈ (2^k-1).primeFactors := by rw [hq]; simp
    have e := Nat.prod_primeFactors_of_squarefree hs
    rw [hq,prod_singleton] at e
    exact hn (e ▸ Nat.prime_of_mem_primeFactors mq)
  let t := 3^(a/2)*7^(b/2)
  have pos : 1 < t := by
    have low := Nat.pow_lt_pow_right (by decide : 1 < 3) (show 0 < a/2+b/2 by omega)
    rw [pow_zero,pow_add] at low
    exact low.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 7) _))
  have upper : t ≤ 7^(s/2) := by
    rw [show s/2=a/2+b/2 by omega,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 7) _)
  have eq : 3^a*7^b=7*t^2 := by
    unfold t
    rw [mul_pow,←pow_mul,←pow_mul,show a/2*2=a by omega,show b/2*2=b-1 by omega,
      mul_left_comm 7,←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have res := mp.symm.trans (modulus_seven hp hp7 idx)
  rw [eq] at res
  have cop : p.Coprime 7 := (Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)
  have t2 : t^2 ≡ 1 [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (by rwa [mul_one])
  have dv := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ t^2)).mp t2.symm
  rw [show t^2-1=(t+1)*(t-1) by simpa using Nat.sq_sub_sq t 1] at dv
  refine ⟨?_,a/2,b/2,by omega,pos,hp.dvd_mul.mp dv⟩
  rcases hp.dvd_mul.mp dv with left|right
  · have := Nat.le_of_dvd (by omega : 0 < t+1) left
    omega
  have := Nat.le_of_dvd (by omega : 0 < t-1) right
  omega

set_option maxRecDepth 4096 in
lemma mid_table : ∀ i j : Fin 7, i.val+j.val ≤ 6 → ∀ c : Fin 2, ∀ w : Fin 185,
    let z := 3^i.val*7^j.val+2*c.val-1
    let p := z/w.val
    z = p*w.val → 639 ≤ p → p.Coprime (Nat.factorial 19) → ¬(2*p+1).Coprime (Nat.factorial 19) := by decide +kernel

lemma universal_fifteen {k p : ℕ} (hp : p.Prime) (hk : k.Prime) (idx : k=2*p+1)
    (hl : 1279 ≤ k) (hs : Squarefree (2^k-1))
    (hc : ∀ q ∈ (2^k-1).primeFactors, q-1 ∣ 2^k-2) (hn : ¬ (2^k-1).Prime) :
    15 ≤ (2^k-1).primeFactors.card := by
  by_contra! lo
  obtain ⟨odd,_,u,v,e,tpos,d⟩ := universal_shape hp (by omega) idx hs hc hn
  have := Nat.odd_iff.mp odd
  have uv : u+v ≤ 6 := by omega
  let t := 3^u * 7^v
  have bound : t ≤ 117649 := by
    calc
      _ ≤ 7^(u+v) := by
        rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 7) _)
      _ ≤ 7^6 := Nat.pow_le_pow_right (by decide) uv
      _ = _ := by decide
  obtain ⟨c,cl,dc⟩ : ∃ c : ℕ, c < 2 ∧ p ∣ t+2*c-1 := by
    rcases d with z|z
    · exact ⟨1,by decide,by rw [show t+2*1-1=t+1 by omega]; exact z⟩
    exact ⟨0,by decide,by simpa [t]⟩
  obtain ⟨w,hw⟩ := dc
  have wp : 0 < w := Nat.pos_of_mul_pos_left (by change 1 < t at tpos; omega : 0 < p*w)
  have wlt : w < 185 := by
    have := Nat.mul_le_mul_right w (show 639 ≤ p by omega)
    omega
  have tab := mid_table ⟨u,by omega⟩ ⟨v,by omega⟩ uv ⟨c,cl⟩ ⟨w,wlt⟩
  change t+2*c-1=(t+2*c-1)/w*w → 639 ≤ (t+2*c-1)/w →
    Nat.Coprime ((t+2*c-1)/w) (Nat.factorial 19) →
    ¬ (2*((t+2*c-1)/w)+1).Coprime (Nat.factorial 19) at tab
  rw [hw,Nat.mul_div_cancel _ wp,←idx] at tab
  have cop {r : ℕ} (pr : r.Prime) (hr : 19 < r) : r.Coprime (Nat.factorial 19) := by
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    exact hr.not_ge (pr.dvd_factorial.mp d)
  exact tab rfl (by omega) (cop hp (by omega)) (cop hk (by omega))

lemma all_units24 {z : ℕ} (hz : 0 < z)
    (h : ∀ p : ℕ, p.Prime → p ∣ z → p%24=23 ∨ p%24=1) : z%24=1 ∨ z%24=23 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases o : z=1
    · simp [o]
    obtain ⟨p,hp,pz⟩ := Nat.exists_prime_and_dvd o
    have v := h p hp pz
    obtain ⟨u,rfl⟩ := pz
    have up := Nat.pos_of_mul_pos_left hz
    have lt : u < p*u := by nlinarith [hp.one_lt]
    have r := ih u lt up (fun q hq qu => h q hq (dvd_mul_of_dvd_right qu p))
    rw [Nat.mul_mod]
    rcases v with y|y <;> rcases r with x|x <;> rw [x,y] <;> decide

lemma even_bad_factor {k j : ℕ} (hk : 2 < k) (hj : k=2*j) (kd : k ∣ 2^k-2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^j-1 ∧ q ∣ 2^k-1 ∧ (q%24=7 ∨ q%24=17) ∧ ¬ q-1 ∣ 2^k-2 := by
  have odd : Odd j := Nat.odd_iff.mpr (by
    have hd := pow_dvd_pow 2 (by omega : 2 ≤ k)
    have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    norm_num at hd
    have h4 : ¬4 ∣ k := fun h => by have := h.trans kd; omega
    omega)
  have j3 : 3 ≤ j := by have := Nat.odd_iff.mp odd; omega
  have h8 : 8 ∣ 2^j := pow_dvd_pow 2 j3
  have h8' : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) j3
  have h3 : 2^j ≡ 2 [MOD 3] := by
    obtain ⟨i,hi⟩ := odd
    have a := ((by decide : 2^2 ≡ 1 [MOD 3]).pow i).mul_right 2
    rwa [← pow_mul,← pow_succ,← hi,one_pow,one_mul] at a
  have x3 : 2^j %3=2 := h3
  have y3 : 2^k %3=1 := by
    rw [hj,mul_comm,pow_mul,pow_two,Nat.mul_mod,x3]
  have bad : ∃ q : ℕ, q.Prime ∧ q ∣ 2^j-1 ∧ ¬(q%24 = 23 ∨ q%24 = 1) := by
    by_contra! no
    have := all_units24 (by omega : 0 < 2^j-1) no
    omega
  obtain ⟨q,hq,d,e⟩ := bad
  have div := d.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (show j ∣ k from ⟨2,by omega⟩))
  have ne : ¬ 3 ∣ q := fun t => by have := t.trans d; omega
  have prop : q%24=7 ∨ q%24=17 := by have := two_residues odd hq d; omega
  refine ⟨q,hq,d,div,prop,?_⟩
  intro n
  have ht : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hd : 8 ∣ 2^k := pow_dvd_pow 2 hk
  rcases prop with a|a
  · have := (show 3 ∣ q-1 by omega).trans n
    omega
  have := (show 8 ∣ q-1 by omega).trans n
  omega

lemma units_pair {z m a : ℕ} (ma : 1 < m) (aa : a*a % m = 1) (hz : 0 < z)
    (h : ∀ p : ℕ, p.Prime → p ∣ z → p%m=1 ∨ p%m=a) : z%m=1 ∨ z%m=a := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases o : z=1
    · exact .inl (by rw [o,Nat.mod_eq_of_lt ma])
    obtain ⟨p,hp,pz⟩ := Nat.exists_prime_and_dvd o
    have v := h p hp pz
    obtain ⟨u,rfl⟩ := pz
    have up := Nat.pos_of_mul_pos_left hz
    have lt : u < p*u := by nlinarith [hp.one_lt]
    have r := ih u lt up (fun q hq qu => h q hq (dvd_mul_of_dvd_right qu p))
    rcases v with y|y <;> rcases r with x|x
    · left; rw [Nat.mul_mod,x,y,one_mul,Nat.mod_eq_of_lt ma]
    · right; rw [Nat.mul_mod,x,y,one_mul,←x,Nat.mod_mod]
    · right; rw [Nat.mul_mod,x,y,mul_one,←y,Nat.mod_mod]
    · left; rw [Nat.mul_mod,x,y,aa]

lemma neg_two_residues {j p : ℕ} (hj : Odd j) (hp : p.Prime) (hd : p ∣ 2^j+1) :
    p%8 = 1 ∨ p%8 = 3 := by
  have hj0 : j ≠ 0 := by have := Nat.odd_iff.mp hj; omega
  have hp2 : p ≠ 2 := by rintro rfl; have := dvd_pow_self 2 hj0; omega
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
  have hx : (-2:ZMod p)^j=1 := by rw [hj.neg_pow]; linear_combination -h
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  obtain ⟨s,rfl⟩ := hj
  refine ⟨(-2)^(s+1), ?_⟩
  rw [← pow_two,← pow_mul,show (s+1)*2 = 2*s+1+1 by omega,pow_succ,hx,one_mul]

-- Residues 1 and 7 alone are closed under multiplication modulo 16.
lemma obstruct_prime {k : ℕ} (hk : 4 ≤ k) (ok : Odd k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^k-1 ∧ (q%16=9 ∨ q%16=15) := by
  have h16 : 16 ∣ 2^k := pow_dvd_pow 2 hk
  have h16' : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  by_contra! no
  have r := units_pair (show 1 < 16 by decide) (show 7*7%16=1 by decide)
    (by omega : 0 < 2^k-1) (fun p hp hd => by
      have := two_residues ok hp hd
      have := no p hp hd
      omega)
  omega

lemma obstruction_mod16 {k : ℕ} (hk : 4 ≤ k) (ok : Odd k) (hm : ¬(2^k-1).Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^k-1 ∧
    ((4*((q-1).gcd (2^k-2)) ∣ q-1 ∧ q%16=9) ∨
    (5*((q-1).gcd (2^k-2)) ≤ q-1 ∧ q%16=15) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ (q-1).gcd (2^k-2) ∧ (p%8=5 ∨ p%8=7) ∧ p^3 < 2^k-1)) := by
  obtain ⟨q,hq,hd,hu⟩ := obstruct_prime hk ok
  refine ⟨q,hq,hd,?_⟩
  rcases hu with a|a
  · exact .inl ⟨quarter_divides (by omega) (by omega),a⟩
  right
  let g := (q-1).gcd (2^k-2)
  have ql := hq.one_lt
  have gq : g ∣ q-1 := Nat.gcd_dvd_left _ _
  have gp := Nat.pos_of_dvd_of_pos gq (by omega)
  have g2 : 2 ∣ g := Nat.dvd_gcd (by omega) (by
    have := dvd_pow_self 2 (by omega : k ≠ 0)
    omega)
  obtain ⟨h,hh⟩ := g2
  have hp : 0 < h := by omega
  obtain ⟨w,hw⟩ := gq
  rw [hh,mul_assoc] at hw
  have hw1 : (h*w)%8=7 := by omega
  by_cases wc : 5 ≤ w
  · left
    refine ⟨?_,a⟩
    change 5*g ≤ q-1
    rw [hh,hw,mul_comm 5,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wc)
  right
  have bad : ∃ p : ℕ, p.Prime ∧ p ∣ h ∧ ¬(p%8=1 ∨ p%8=3) := by
    by_contra! no
    have hu := units_pair (show 1 < 8 by decide) (show 3*3%8=1 by decide)
      hp (by simpa using no)
    rw [Nat.mul_mod,Nat.mod_eq_of_lt (show w < 8 by omega)] at hw1
    rcases hu with y|y <;> rw [y] at hw1 <;> omega
  obtain ⟨p,pp,ph,bad⟩ := bad
  have pg : p ∣ g := by rw [hh]; exact dvd_mul_of_dvd_right ph _
  have pe : ¬ 2 ∣ p := fun t => by have := (t.trans ph).trans (dvd_mul_right h w); omega
  have p2 : p ≠ 2 := by omega
  obtain ⟨r,hr⟩ := hd
  have rp : 0 < r := Nat.pos_of_mul_pos_left (by
    have l : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega : 0 < q*r)
  have rl : 1 < r := by
    by_contra! n
    rw [hr,show r=1 by omega,mul_one] at hm
    exact hm hq
  refine ⟨p,pp,pg,by omega,?_⟩
  simpa using cube_prime_power (by omega : 2 < k) ok hq rl hr pp p2
    (show p^1 ∣ (q-1).gcd (2^k-2) by rwa [pow_one])

lemma odd_middle {j k : ℕ} (hj : 3 ≤ j) (oj : Odd j) (hk : k=2*j+1)
    (hm : ¬(2^k-1).Prime) :
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^k-1 ∧ 4*((q-1).gcd (2^k-2)) ≤ q-1) ∨
    (∃ p : ℕ, p.Prime ∧ p ∣ 2^j-1 ∧ p%8=7 ∧ p^3 < 2^k-1) := by
  obtain ⟨q,hq,hd,h⟩ := obstruction_mod16 (by omega : 4 ≤ k) ⟨j,hk⟩ hm
  rcases h with ⟨r,_⟩|⟨r,_⟩|⟨p,pp,pg,p8,pc⟩
  · exact .inl ⟨q,hq,hd,Nat.le_of_dvd (by have := hq.one_lt; omega) r⟩
  · exact .inl ⟨q,hq,hd,by omega⟩
  have pe := pg.trans (Nat.gcd_dvd_right _ _)
  have km : 2^k=2*(2^j)^2 := by rw [hk,← pow_mul,mul_comm j,pow_succ']
  rw [km] at pe
  have hpow : p^1 ∣ 2*((2^j)^2 - 1) := by
    rw [pow_one,Nat.mul_sub,mul_one]
    exact pe
  have hp2 : p ≠ 2 := by omega
  have sp := sign_of_prime_power pp hp2 (Nat.one_le_pow j 2 (by decide)) hpow
  rw [pow_one] at sp
  rcases sp with a|a
  · exact .inr ⟨p,pp,a,by have := two_residues oj pp a; omega,pc⟩
  have := neg_two_residues oj pp a
  omega

-- Collect the consequences of the divisibility criterion before using H1.
lemma universal_exclusion (hu : H1) {k : ℕ} (large : 1279 ≤ k)
    (kd : k ∣ 2^k-2) (np : ¬ (2^k-1).Prime) (sq : Squarefree (2^k-1))
    (ne : ¬ ∃ a : ℕ, k-1=2^a) (cop : (k-1).Coprime (2^k-1)) :
    ∃ q ∈ (2^k-1).primeFactors, ¬ q-1 ∣ 2^k-2 := by
  by_contra! h
  have mt : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
  have ok : Odd k := by
    rcases Nat.even_or_odd k with e|o
    · obtain ⟨j,hj⟩ := even_iff_two_dvd.mp e
      obtain ⟨q,hq,_,hd,_,f⟩ := even_bad_factor (by omega) hj kd
      exact False.elim (f (h q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)))
    exact o
  have tight (q : ℕ) (hq : q.Prime) (hd : q ∣ 2^k-1)
      (hh : 4*((q-1).gcd (2^k-2)) ≤ q-1) : False := by
    have u := h q (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
    rw [Nat.gcd_eq_left u] at hh
    have := hq.one_lt
    omega
  have cls (q : ℕ) (m : q ∈ (2^k-1).primeFactors) : q%8=7 := by
    have hq := Nat.prime_of_mem_primeFactors m
    have hd := Nat.dvd_of_mem_primeFactors m
    rcases two_residues ok hq hd with h8|h8
    · exact False.elim (tight q hq hd (Nat.le_of_dvd (by have := hq.one_lt; omega)
        (quarter_divides (by omega) h8)))
    exact h8
  apply (show ¬ ∃ q ∈ (2^k-1).primeFactors, ¬ q-1 ∣ 2^k-2 by
    rintro ⟨q,m,v⟩; exact v (h q m))
  refine hu k large ok kd ne np sq cop cls ?_ ?_
  · intro j hj oj
    rcases odd_middle (by omega) oj hj np with ⟨q,hq,d,e⟩|r
    · exact False.elim (tight q hq d e)
    exact r
  · intro p hp idx
    have kp := middle_forces_prime hp (by omega) idx kd
    exact ⟨universal_fifteen hp kp idx large sq h np,
      (universal_shape hp (by omega) idx sq h np).2.2⟩

lemma lift_left {k x q e : ℕ} (hk : 1 < k) (hx : 0 < x)
    (h : x^(2^k-2) ≡ 1 [MOD 2^k-1]) (hq : q.Prime) (he : 0 < e)
    (hd : q^e ∣ 2^k-1) : x^(q-1) ≡ 1 [MOD q^e] := by
  have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have c := prime_power_constraint (by omega : 1 < 2^k-1) hq he hd hx h
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_left (q-1) (2^k-1-1)
  have p := c.pow t
  rwa [←pow_mul,←ht,one_pow] at p

lemma common_coprime {x n m : ℕ} (h : x^n ≡ 1 [MOD m]) (hn : n ≠ 0)
    (hx : 0 < x) : x.Coprime m := by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpm
  have u := dvd_pow hpa hn
  have v := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp h.symm
  have := Nat.dvd_sub u (hpm.trans v)
  rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at this

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000043_R1_H2_R1.H1 := by
  intro hu hp hc hl k hk h
  by_contra contra
  have large : 1279 ≤ k := le_of_not_gt (fun sm => contra (ordowski_interval hk sm h))
  have np : ¬(2^k-1).Prime := fun v => contra (.inl v)
  have nf : ¬∃ m : ℕ, k=2^(2^m)+1 := fun v => contra (.inr v)
  obtain ⟨kd,b,hb,odd,sb,ab⟩ := necessary hk h nf (by omega)
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have ht : 1 < 2^k-1 := by omega
  have ev : Even (2^k-1-1) := by
    have := dvd_pow_self 2 (by omega : k ≠ 0)
    rw [even_iff_two_dvd]
    omega
  have a2 := (strip_two (M:=2^k-1) rfl kd sb.choose_spec (h.of_dvd (dvd_mul_right _ _))).1
  let M := 2^k-1
  let S := M.primeFactors
  let g := fun q : ℕ => (q-1).gcd (M-1)
  let D := S.lcm g
  have root (q : ℕ) (m : q ∈ S) : b^(g q) ≡ 1 [MOD q] := by
    have hd := Nat.dvd_of_mem_primeFactors m
    have v := prime_power_constraint ht (Nat.prime_of_mem_primeFactors m) (by decide : 0 < 1)
      (show q^1 ∣ M by rwa [pow_one]) (by omega : 0 < b) ab
    rwa [pow_one] at v
  have count (q : ℕ) (m : q ∈ S) (n L : ℕ) (hn : 2^(2*n) < q) (hL : b ≤ 2^L) :
      6*n^2 ≤ L*g q := by
    have hd := Nat.dvd_of_mem_primeFactors m
    exact local_hex ht ev (Nat.prime_of_mem_primeFactors m) (by decide : 0 < 1)
      (show q^1 ∣ M by rwa [pow_one]) hb odd a2 ab (by rwa [pow_one]) hL
  obtain ⟨_,period,_,size,cube,_⟩ := cube_exponent (by omega : 3 < k) h np
  by_cases sq : Squarefree M
  · have no : ¬ ∃ a : ℕ, k-1=2^a := by
      rintro ⟨a,ea⟩
      have ap : 0 < a := by
        by_contra! le
        rw [show a=0 by omega,pow_zero] at ea
        omega
      have eq : k=2^a+1 := by omega
      rw [eq] at kd
      obtain ⟨v,hv⟩ := exact_fermat ap kd
      exact nf ⟨v,by rw [eq,hv]⟩
    have cop := common_coprime (h.of_dvd (dvd_mul_right _ _)) (by omega) (by omega)
    have bad := universal_exclusion hu large kd np sq no cop
    rw [Nat.prod_primeFactors_of_squarefree sq] at size
    by_cases pk : k.Prime
    · rw [if_pos pk] at size
      have gap (small : S.card ≤ 5) (p : ℕ) (pp : p.Prime) (ix : k=2*p+1) :
          ∃ q ∈ S, 2*k^2 ≤ g q ∧ k*(g q)^2 < 8*M :=
        (middle_restriction (by omega) pp ix h contra small).2
      obtain ⟨q,m,_,f⟩ := hp k b large pk hb odd sb np sq bad period size cube count
        (large_witness hk h contra) gap
      exact f (root q m)
    rw [if_neg pk] at size
    have idx (p a t : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (ap : 0 < a) (eq : k=t*p^a) :
        p^a ∣ 2^((p-1).gcd (t-1))-1 ∧ (t=1 ∨ 43 ≤ t) := by
      have tn : t ≠ 0 := by rintro rfl; simp at eq; omega
      exact ⟨prime_part_filter hk kd pp p2 ap eq,
        or_iff_not_imp_left.mpr (fun ne => cofactor_bound hk h kd pp p2 ap (by omega) eq)⟩
    obtain ⟨q,m,_,f⟩ := hc k b large pk kd hb odd sb sq bad idx
      (count_exponent_divisors hk kd).2 (even_divisor_count (by omega) kd) period size cube count
    exact f (root q m)
  · have at_square (q : ℕ) (pq : q.Prime) (d : q^2 ∣ M) : 4096 ≤ q :=
      square_cutoff hk kd pq d (lift_left hk (by decide) a2 pq (by decide) d)
    have tighter : 4096*D < M := by
      have y := mt Nat.squarefree_iff_prime_squarefree.mpr sq
      push Not at y
      obtain ⟨q,pq,d⟩ := y
      rw [← pow_two] at d
      have less : D < ∏ p ∈ S, p :=
        (Nat.le_mul_of_pos_left D (pow_pos
          (show 0 < (if k.Prime then 2*k else 2) by split <;> omega) (S.card-1))).trans_lt size
      exact (Nat.mul_le_mul_right D (at_square q pq d)).trans_lt
        ((Nat.mul_lt_mul_of_pos_left less pq.pos).trans_le (repeated_saving (by unfold M; omega) pq d))
    have lifts (q e : ℕ) (pq : q.Prime) (le : 2 ≤ e) (d : q^e ∣ M) :
        4096 ≤ q ∧ 2^(q-1) ≡ 1 [MOD q^e] ∧
        ∀ n L : ℕ, 2^(2*n) < q^e → b ≤ 2^L → 6*n^2 ≤ L*g q :=
      ⟨at_square q pq ((pow_dvd_pow q le).trans d),
       lift_left hk (by decide) a2 pq (by omega) d,
       fun _ _ lt bl => local_hex ht ev pq (by omega) d hb odd a2 ab lt bl⟩
    obtain ⟨q,e,pq,le,d,fail⟩ := hl k b large kd hb odd sb sq period tighter cube root lifts
    exact fail (lift_left hk (by omega) ab pq (by omega) d)

end OMA.R_oeis_a000043_R1_H2_R1_H1_R3
