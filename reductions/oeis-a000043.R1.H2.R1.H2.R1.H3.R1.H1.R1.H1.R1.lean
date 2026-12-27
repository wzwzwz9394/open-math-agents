import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1 (double_fermat extend_sign orbit)
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1 (signed_index hex_witness)

-- The signed cover from PR #383251 gives a global period. We minimize it,
-- then return to each prime power using the lifting lemma from PR #383062.
-- The new interval check continues the orbit test of PR #383062.

-- Unit period. No signed shifts or repeated prime are parameters.
-- The order condition forces even the full prime powers to be small.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5003 ≤ p → (¬∃ a : ℕ, p-1=2^a) →
    let M := 2^p-1
    (p-1)^(2*p) ≡ 1 [MOD M] → 17 < M.primeFactors.card →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M → (t^f)^17 < M) →
    Squarefree M

-- Nontrivial period. All quantities in the tests are determined by p and q.
-- The divisors A and B come from opposite sides of the half exponent.
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → 5003 ≤ p → q.Prime → 139912 ≤ q →
    (q%8=1 ∨ q%8=7) →
    let M := 2^p-1
    let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
    let b := (q-1)/(2*p)
    let X := 2^((p-1)/2)
    let A := (q-1).gcd (X-1)
    let B := (q-1).gcd (X+1)
    let P := fun m : ℕ => m < M.primeFactors.card ∧
      ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M → (t^f)^m < M
    3 ≤ E → Odd E → E ∣ b → E ∣ 2^((p-1).gcd b.totient)-1 →
    (p-1)^(q-1) ≡ 1 [MOD M] → (p-1)^(2^p-2) ≡ 1 [MOD M] →
    A.Coprime B → p*E ∣ A*B → A^4 < 2*M → B^4 < 3*M →
    (∃ d c : ℕ, 0 < d ∧ 0 < c ∧ Odd c ∧ q=1+2*(A*B)*d ∧ M=q^2*(1+2*(A*B)*c)) →
    (E ≤ 3 → P 10) → (E ≤ 5 → P 8) → (E ≤ 8 → P 6) →
    (E ≤ 13 → P 5) → (E ≤ 17 → P 4) → (E ≤ 34 → P 3) →
    (E ≤ 103 → P 2) → (E ≤ 207 → P 1) → False

set_option maxRecDepth 16384 in
lemma prime_4423 : (2^4423-1 : ℕ).Prime := by
  exact lucas_lehmer_sufficiency 4423 (by decide) (by unfold LucasLehmerTest; decide +kernel)

set_option maxRecDepth 8192 in
lemma screen_0 : ∀ t : Fin 64,
    let k := 4423+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    k=4423 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_1 : ∀ t : Fin 60,
    let k := 4551+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_2 : ∀ t : Fin 56,
    let k := 4671+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_3 : ∀ t : Fin 52,
    let k := 4783+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma screen_4 : ∀ t : Fin 58,
    let k := 4887+2*t.val
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] (k-1)) = ((k-1)^2)%N →
    False := by
  decide +kernel

-- Only 4423 survives the orbit tests in this interval. Lucas-Lehmer
-- rules out a repeated factor at that exponent.
lemma next_bound {p q : ℕ} (pl : 4423 ≤ p) (po : Odd p)
    (hq : q.Prime) (qd : q^2 ∣ 2^p-1)
    (pd : p ∣ 2^p-2) (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    5003 ≤ p := by
  by_contra! sm
  have test := orbit (by omega) hj
  have n := Nat.odd_iff.mp po
  have np : ¬ (2^p-1).Prime := by
    intro h
    have eq := ((Nat.dvd_prime h).mp ((dvd_pow_self q (by decide : 2 ≠ 0)).trans qd)).resolve_left hq.ne_one
    have v := Nat.le_of_dvd h.pos qd
    nlinarith [hq.two_le]
  by_cases h0 : p < 4551
  · have z := screen_0 ⟨(p-4423)/2,by omega⟩
    simp only [show 4423+2*((p-4423)/2)=p by omega] at z
    have h := z pd test
    apply np
    rw [h]
    exact prime_4423
  by_cases h1 : p < 4671
  · have z := screen_1 ⟨(p-4551)/2,by omega⟩
    simp only [show 4551+2*((p-4551)/2)=p by omega] at z
    exact z pd test
  by_cases h2 : p < 4783
  · have z := screen_2 ⟨(p-4671)/2,by omega⟩
    simp only [show 4671+2*((p-4671)/2)=p by omega] at z
    exact z pd test
  by_cases h3 : p < 4887
  · have z := screen_3 ⟨(p-4783)/2,by omega⟩
    simp only [show 4783+2*((p-4783)/2)=p by omega] at z
    exact z pd test
  by_cases h4 : p < 5003
  · have z := screen_4 ⟨(p-4887)/2,by omega⟩
    simp only [show 4887+2*((p-4887)/2)=p by omega] at z
    exact z pd test
  omega

lemma lift_to_index {p a u D : ℕ}
    (pe : p-1=2^a*u)
    (hu : u^(2*p*D) ≡ 1 [MOD 2^p-1]) :
    (p-1)^(2*p*D) ≡ 1 [MOD 2^p-1] := by
  have two : 2^p ≡ 1 [MOD 2^p-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)).symm
  have z : (2^a)^(2*p*D) ≡ 1 [MOD 2^p-1] := by
    rw [←pow_mul,show a*(2*p*D)=p*(a*2*D) by ring,pow_mul]
    simpa only [one_pow] using two.pow (a*2*D)
  rw [pe,mul_pow]
  simpa only [mul_one] using z.mul hu

-- The least exponent E divides the given D. Since E is odd, the order
-- of two modulo E divides both p-1 and the totient of b.
lemma natural_period {p b D : ℕ} (pp : 1 < p) (dp : 0 < D)
    (db : D ∣ b) (dm : 2*p*D ∣ 2^p-2)
    (h : (p-1)^(2*p*D) ≡ 1 [MOD 2^p-1]) :
    let E := orderOf (((p-1:ℕ):ZMod (2^p-1))^(2*p))
    let k := (p-1).gcd b.totient
    0 < E ∧ E ∣ D ∧ E ∣ b ∧ Odd E ∧ 2*p*E ∣ 2^p-2 ∧
      E ∣ 2^k-1 ∧ (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] ∧
      (∀ n : ℕ, (p-1)^(2*p*n) ≡ 1 [MOD 2^p-1] ↔ E ∣ n) := by
  intro E k
  have eq (n : ℕ) : (p-1)^(2*p*n) ≡ 1 [MOD 2^p-1] ↔ E ∣ n := by
    unfold E
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
      orderOf_dvd_iff_pow_eq_one,pow_mul]
  have ed := (eq D).mp h
  have ep := Nat.pos_of_dvd_of_pos ed dp
  have eb := ed.trans db
  have em := (Nat.mul_dvd_mul_left (2*p) ed).trans dm
  have t := em
  rw [mul_assoc,show 2^p-2=2*(2^(p-1)-1) by
    rw [Nat.mul_sub,←pow_succ',Nat.sub_add_cancel pp.le,mul_one]] at t
  have eu := (dvd_mul_left E p).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) t)
  have eo : Odd E := by
    have ev : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have hi := Nat.one_le_pow (p-1) 2 (by decide)
    exact Nat.odd_iff.mpr (by
      by_contra! n
      have z := (show 2 ∣ E by omega).trans eu
      omega)
  have fer := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr eo)
  have phi := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp fer.symm
  have ef := phi.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.totient_dvd_of_dvd eb))
  have ek := Nat.dvd_gcd eu ef
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at ek
  refine ⟨ep,ed,eb,eo,em,ek,?_,eq⟩
  obtain ⟨n,hn⟩ := dm
  rw [hn,pow_mul]
  simpa only [one_pow] using h.pow n

-- Removing a power of two does not change the period after raising
-- the base to an exponent divisible by p.
lemma strip_two {p a u E : ℕ} (pe : p-1=2^a*u)
    (hu : (p-1)^(2*p*E) ≡ 1 [MOD 2^p-1]) :
    u^(2*p*E) ≡ 1 [MOD 2^p-1] := by
  have t : 2^p ≡ 1 [MOD 2^p-1] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)).symm
  have z : (2^a)^(2*p*E) ≡ 1 [MOD 2^p-1] := by
    rw [←pow_mul,show a*(2*p*E)=p*(a*2*E) by ring,pow_mul]
    simpa only [one_pow] using t.pow (a*2*E)
  rw [pe,mul_pow] at hu
  exact (by simpa only [one_mul] using (z.mul_right (u^(2*p*E))).symm.trans hu)

-- Find a small integer divisible by the entire prime power. Using
-- each full multiplicity only once also bounds the number of primes.
lemma period_cap {p u E w B s : ℕ} (hp : p.Prime) (po : Odd p)
    (ep : 0 < E) (up : 1 < u) (uo : Odd u)
    (hu : u^(2*p*E) ≡ 1 [MOD 2^p-1]) (ed : 2*p*E ∣ 2^p-2)
    (bw : u^E ≤ 2^w) (sw : w*s ≤ B)
    (sz : p + w*s*(s+1) < (4*s+2)*B + 2*s+1) :
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 → t^f < 2^(2*B+1)) ∧
    p ≤ (2*B+1)*(2^p-1).primeFactors.card := by
  have all : u^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    obtain ⟨m,hm⟩ := ed
    rw [hm,pow_mul]
    simpa only [one_pow] using hu.pow m
  have sm (t f : ℕ) (ht : t.Prime) (fp : 0 < f) (d : t^f ∣ 2^p-1) :
      t^f < 2^(2*B+1) := by
    have u1 := hu.of_dvd ((dvd_pow_self t fp.ne').trans d)
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at u1
    obtain ⟨i,_,hi⟩ := extend_sign hp po ht fp d all (orderOf_dvd_iff_pow_eq_one.mpr u1)
    have sign : ∃ z : ℤ, z^2=1 ∧ ((u^E:ℕ):ZMod (t^f))=z*2^i := by
      rcases hi with h|h
      · exact ⟨1,by decide,by simpa using h⟩
      exact ⟨-1,by decide,by simpa using h⟩
    obtain ⟨z,z2,iz⟩ := sign
    obtain ⟨k,kp,kl,kd⟩ := hex_witness hp.pos (Nat.one_lt_pow ep.ne' up) uo.pow bw sw sz i z z2
    exact (Nat.le_of_dvd kp (kd _ d iz)).trans_lt kl
  refine ⟨sm,?_⟩
  let M := 2^p-1
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have nz : M ≠ 0 := by unfold M; omega
  have le : M ≤ 2^((2*B+1)*M.primeFactors.card) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    rw [pow_mul, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro t ht
    have prime := Nat.prime_of_mem_primeFactors ht
    have fp := (prime.dvd_iff_one_le_factorization nz).mp (Nat.dvd_of_mem_primeFactors ht)
    have fac := (prime.pow_dvd_iff_le_factorization nz).mpr (le_refl _)
    exact (sm t _ prime fp fac).le
  change p ≤ (2*B+1)*M.primeFactors.card
  by_contra! bad
  have a := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (2*B+1)*M.primeFactors.card ≤ p-1 by omega))
  have x : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hp.pos]
  unfold M at a
  omega

lemma compact_cap {p u E w B s m : ℕ} (hp : p.Prime) (po : Odd p)
    (ep : 0 < E) (up : 1 < u) (uo : Odd u)
    (hu : u^(2*p*E) ≡ 1 [MOD 2^p-1]) (ed : 2*p*E ∣ 2^p-2)
    (bw : u^E ≤ 2^w) (sw : w*s ≤ B)
    (sz : p + w*s*(s+1) < (4*s+2)*B + 2*s+1) (bm : (2*B+1)*m < p) :
    m < (2^p-1).primeFactors.card ∧
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 → (t^f)^m < 2^p-1) := by
  obtain ⟨low,high⟩ := period_cap hp po ep up uo hu ed bw sw sz
  constructor
  · by_contra! sm
    exact bm.not_ge (high.trans (Nat.mul_le_mul_left (2*B+1) sm))
  intro t f ht fp d
  have a := Nat.pow_le_pow_left (low t f ht fp d).le m
  rw [←pow_mul 2 (2*B+1) m] at a
  have r := a.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (2*B+1)*m ≤ p-1 by omega))
  have large : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have x : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hp.pos]
  omega

lemma binary_width {p : ℕ} (pl : 5003 ≤ p) : (p-1)/2 ≤ 2^(p/416) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 5419
    · have g : 2^12 ≤ 2^(p/416) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have b := ih (p-416) (by omega) (by omega)
    rw [show p/416=(p-416)/416+1 by omega,pow_succ]
    omega

-- Bounding the cube directly avoids three separate rounding losses.
lemma cube_width {p : ℕ} (pl : 5003 ≤ p) : ((p-1)/2)^3 ≤ 2^(p/144) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases small : p < 5147
    · by_cases a : p < 5040
      · exact (Nat.pow_le_pow_left (show (p-1)/2 ≤ 2519 by omega) 3).trans
          ((by decide : (2519:ℕ)^3 ≤ 2^34).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      exact (Nat.pow_le_pow_left (show (p-1)/2 ≤ 2573 by omega) 3).trans
        ((by decide : (2573:ℕ)^3 ≤ 2^35).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have prev := ih (p-144) (by omega) (by omega)
    have step := Nat.pow_le_pow_left
      (show 4*((p-1)/2) ≤ 5*((p-144-1)/2) by omega) 3
    rw [mul_pow,mul_pow] at step
    rw [show p/144=(p-144)/144+1 by omega,pow_succ 2 ((p-144)/144)]
    omega

-- P m requires more than m different primes. It also requires every
-- prime power to have m-th power strictly below the whole number.
lemma density_profile {p u E : ℕ} (hp : p.Prime) (po : Odd p) (pl : 5003 ≤ p)
    (ep : 0 < E) (up : 1 < u) (uo : Odd u) (us : u ≤ (p-1)/2)
    (hu : u^(2*p*E) ≡ 1 [MOD 2^p-1]) (ed : 2*p*E ∣ 2^p-2) :
    let P := fun m : ℕ => m < (2^p-1).primeFactors.card ∧
      ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 → (t^f)^m < 2^p-1
    (E ≤ 1 → P 17) ∧
    (E ≤ 3 → P 10) ∧
    (E ≤ 5 → P 8) ∧
    (E ≤ 8 → P 6) ∧
    (E ≤ 13 → P 5) ∧
    (E ≤ 17 → P 4) ∧
    (E ≤ 34 → P 3) ∧
    (E ≤ 103 → P 2) ∧
    (E ≤ 207 → P 1) := by
  intro P
  have bw (n : ℕ) (le : E ≤ n) : u^E ≤ 2^(p/416*n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (us.trans (binary_width pl)) E).trans
      (Nat.pow_le_pow_right (by positivity) le)
  have bw3 (le : E ≤ 3) : u^E ≤ 2^(p/144) :=
    (Nat.pow_le_pow_right (by omega : 0 < u) le).trans ((Nat.pow_le_pow_left us 3).trans (cube_width pl))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact compact_cap (s:=11) (B:=(p-18)/34) hp po ep up uo hu ed (bw 1 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=6) (B:=(p-11)/20) hp po ep up uo hu ed (bw3 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=5) (B:=(p-9)/16) hp po ep up uo hu ed (bw 5 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=4) (B:=(p-7)/12) hp po ep up uo hu ed (bw 8 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=3) (B:=(p-6)/10) hp po ep up uo hu ed (bw 13 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=2) (B:=(p-5)/8) hp po ep up uo hu ed (bw 17 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=2) (B:=(p-4)/6) hp po ep up uo hu ed (bw 34 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=1) (B:=(p-3)/4) hp po ep up uo hu ed (bw 103 h)
      (by omega) (by omega) (by omega)
  · exact compact_cap (s:=1) (B:=(p-2)/2) hp po ep up uo hu ed (bw 207 h)
      (by omega) (by omega) (by omega)

-- Compare coefficients modulo the square of H. If X=1+H*w,
-- the odd digit 2*a+c cannot equal the even digit 2*w.
lemma first_digit {X H a c w : ℕ} (hp : 0 < H) (ap : 0 < a) (oc : Odd c)
    (eq : 2*X^2=(1+2*H*a)^2*(1+2*H*c)+1) :
    (X=H*w+1 → H ≤ 2*a+c ∨ H ≤ 2*w) ∧
    (X+1=H*w → H ≤ 2*a+c+2*w) := by
  let T := 2*(a^2+2*a*c+2*H*a^2*c)
  have sub : X^2=1+H*(2*a+c)+H^2*T := by unfold T; nlinarith
  constructor
  · intro pw
    have r : 2*a+c+H*T=2*w+H*w^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [pw] at sub
      nlinarith
    by_contra! bad
    have dig : (2*a+c)%H=2*w%H := by
      simpa only [Nat.add_mul_mod_self_left] using congrArg (· % H) r
    rw [Nat.mod_eq_of_lt bad.1,Nat.mod_eq_of_lt bad.2] at dig
    have := Nat.odd_iff.mp oc
    omega
  intro pw
  have r : 2*a+c+2*w+H*T=H*w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    have z := congrArg (fun x : ℕ => x^2) pw
    nlinarith
  have dig : (2*a+c+2*w)%H=0 := by
    simpa only [Nat.add_mul_mod_self_left,Nat.mul_mod_right] using congrArg (· % H) r
  exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero dig)

lemma lower_term {H a c M : ℕ} (fact : M=(1+2*H*a)^2*(1+2*H*c)) :
    8*H^3*(a^2*c)<M := by
  rw [fact, show 8*H^3*(a^2*c)=(2*H*a)^2*(2*H*c) by ring]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2*H*a ≤ 1+2*H*a by omega) 2)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by omega : 2*H*c < 1+2*H*c) (by positivity))

lemma main_term {H a c M : ℕ} (ap : 0 < a) (cp : 0 < c)
    (fact : M=(1+2*H*a)^2*(1+2*H*c)) (h : 2*M ≤ H^4) :
    16*(2*a+c)<3*H ∧ 16 < H := by
  have lower := lower_term fact
  have high : 16*(a^2*c)<H := by
    suffices H^3 * (16*(a^2*c)) < H^3 * H by exact Nat.lt_of_mul_lt_mul_left this
    nlinarith
  have ac := Nat.le_mul_of_pos_right (a^2) cp
  have ca := Nat.le_mul_of_pos_left c (pow_pos ap 2)
  constructor <;> nlinarith

-- The repeated factor produces a cubic lower bound in H. Under the
-- contrary quartic bound, both digits are too small to wrap around.
lemma signed_quartic {H X a c M : ℕ}
    (hp : 0 < H) (ap : 0 < a) (cp : 0 < c) (oc : Odd c)
    (fact : M=(1+2*H*a)^2*(1+2*H*c)) (x : 2*X^2=M+1) (xp : 0 < X) :
    (H ∣ X-1 → H^4 < 2*M) ∧ (H ∣ X+1 → H^4 < 3*M) := by
  have z (w : ℕ) := first_digit (w:=w) hp ap oc (x.trans (congrArg (· + 1) fact))
  constructor
  · rintro ⟨w,hw⟩
    by_contra! big
    obtain ⟨small,hl⟩ := main_term ap cp fact big
    have y := (z (w:=w)).1 (by omega)
    have u : H ≤ 2*w := by omega
    have v : H^2+2 ≤ 2*X := by nlinarith only [Nat.mul_le_mul_left H u,show X=H*w+1 by omega]
    nlinarith [Nat.pow_le_pow_left v 2]
  rintro ⟨w,hw⟩
  by_contra! big
  have lo := lower_term fact
  have hi : 24*(a^2*c)<H := by
    suffices H^3 * (24*(a^2*c)) < H^3 * H by exact Nat.lt_of_mul_lt_mul_left this
    nlinarith
  have ac := Nat.le_mul_of_pos_right (a^2) cp
  have ca := Nat.le_mul_of_pos_left c (pow_pos ap 2)
  have small : 8*(2*a+c)<H := by nlinarith
  have hl : 24 < H := by nlinarith
  have bound := (z (w:=w)).2 hw
  have v : 7*H^2 ≤ 16*(X+1) := by
    rw [hw]
    nlinarith [Nat.mul_le_mul_left H (show 7*H ≤ 16*w by omega)]
  have h2 : 625 ≤ H^2 := by nlinarith
  have h4 := Nat.mul_le_mul_left (H^2) h2
  have xx : X ≤ H^2 := by
    by_contra! a
    nlinarith [Nat.pow_le_pow_left a.le 2]
  nlinarith [Nat.pow_le_pow_left v 2]

-- The square contributes 1 modulo 4. The remaining factor must be
-- 3 modulo 4, so its offset after division by 2*H is odd.
lemma quotient_form {q M R H : ℕ} (qp : 1 < q) (rp : 1 < R)
    (qm : q%8=1 ∨ q%8=7) (mm : M%4=3) (fact : M=q^2*R)
    (hq : 2*H ∣ q-1) (hm : 2*H ∣ M-1) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ Odd c ∧ q=1+2*H*a ∧ R=1+2*H*c := by
  have mp : 1 < M := by omega
  have z : (q^2)%4=1 := by
    rw [sq,Nat.mul_mod]
    rcases qm with v|v
    · rw [show q%4=1 by omega]
    rw [show q%4=3 by omega]
  have mr : R%4=3 := by
    rw [fact,Nat.mul_mod,z,one_mul,Nat.mod_mod] at mm
    exact mm
  have x := ((Nat.modEq_iff_dvd' qp.le).mpr hq).pow 2
  have y := x.mul_right R
  rw [one_pow,one_mul,←fact] at y
  have rd := (Nat.modEq_iff_dvd' rp.le).mp (((Nat.modEq_iff_dvd' mp.le).mpr hm).trans y.symm)
  obtain ⟨a,ha⟩ := hq
  obtain ⟨c,hc⟩ := rd
  have ap := Nat.pos_of_mul_pos_left (by omega : 0 < 2*H*a)
  have cp := Nat.pos_of_mul_pos_left (by omega : 0 < 2*H*c)
  refine ⟨a,c,ap,cp,?_,by omega,by omega⟩
  rw [mul_assoc] at hc
  by_contra no
  rw [Nat.odd_iff] at no
  have dvd := (show 2 ∣ c by omega).mul_left H
  omega

-- The adjacent odd integers X-1 and X+1 are coprime. Apply the two
-- quartic estimates separately and retain their product in both
-- the repeated prime and its cofactor.
lemma joined {p q E R M : ℕ}
    (pp : 3 ≤ p) (po : Odd p) (qp : 1 < q) (qm : q%8=1 ∨ q%8=7)
    (rp : 1 < R) (mp : M=2^p-1) (fact : M=q^2*R)
    (eq : 2*p*E ∣ q-1) (em : 2*p*E ∣ M-1) :
    let X := 2^((p-1)/2)
    let A := (q-1).gcd (X-1)
    let B := (q-1).gcd (X+1)
    A.Coprime B ∧ p*E ∣ A*B ∧ A^4 < 2*M ∧ B^4 < 3*M ∧
      (∃ d c : ℕ, 0 < d ∧ 0 < c ∧ Odd c ∧ q=1+2*(A*B)*d ∧ M=q^2*(1+2*(A*B)*c)) := by
  intro X A B
  have xp : 0 < X := by unfold X; positivity
  have ev : 2 ∣ X := dvd_pow_self _ (by omega : (p-1)/2 ≠ 0)
  have xe : 2*X^2=M+1 := by
    have n : 2*((p-1)/2)+1=p := by have := Nat.odd_iff.mp po;omega
    unfold X
    rw [←pow_mul,mul_comm ((p-1)/2),←pow_succ',n,mp,Nat.sub_add_cancel
      (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have mm : M%4=3 := by
    have v : 4 ∣ 2^p := pow_dvd_pow 2 (by omega : 2 ≤ p)
    have n := Nat.one_le_pow p 2 (by decide)
    omega
  have cop : (X-1).Coprime (X+1) := by
    apply Nat.coprime_of_dvd'
    intro k hk km kp
    have two := Nat.dvd_sub kp km
    rw [show X+1-(X-1)=2 by omega] at two
    have a := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).mp two
    subst k
    omega
  have odd : Odd ((X-1)*(X+1)) :=
    (Nat.odd_iff.mpr (by omega : (X-1)%2=1)).mul (Nat.odd_iff.mpr (by omega))
  have rep : M-1=2*((X-1)*(X+1)) := by
    rw [mul_comm (X-1),←Nat.sq_sub_sq,one_pow,Nat.mul_sub,mul_one]
    omega
  have div : p*E ∣ (X-1)*(X+1) := by
    rw [mul_assoc,rep] at em
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) em
  have pe : p*E ∣ A*B := by
    unfold A B
    rw [←cop.gcd_mul]
    exact Nat.dvd_gcd ((dvd_mul_left _ 2).trans (by rwa [←mul_assoc])) div
  have combine : (q-1).gcd ((X-1)*(X+1))=A*B := cop.gcd_mul _
  have hq : 2*(A*B) ∣ q-1 := by
    rw [←combine]
    exact ((Nat.coprime_two_left.mpr odd).of_dvd_right (Nat.gcd_dvd_right (q-1) _)).mul_dvd_of_dvd_of_dvd
      (by omega) (Nat.gcd_dvd_left _ _)
  have hm : 2*(A*B) ∣ M-1 := by
    rw [rep,←combine]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have bound (H : ℕ) (h : H ∣ A*B) (pos : 0 < H) :
      (H ∣ X-1 → H^4 < 2*M) ∧ (H ∣ X+1 → H^4 < 3*M) := by
    obtain ⟨a,c,ap,cp,oc,aq,rc⟩ := quotient_form qp rp qm mm fact
      ((Nat.mul_dvd_mul_left 2 h).trans hq) ((Nat.mul_dvd_mul_left 2 h).trans hm)
    exact signed_quartic pos ap cp oc (by rwa [←aq,←rc]) xe xp
  have q0 : 0 < q-1 := by omega
  have x := (bound A (dvd_mul_right _ _) (Nat.gcd_pos_of_pos_left _ q0)).1 (Nat.gcd_dvd_right _ _)
  have y := (bound B (dvd_mul_left _ _) (Nat.gcd_pos_of_pos_left _ q0)).2 (Nat.gcd_dvd_right _ _)
  obtain ⟨d,c,dp,cp,oc,qd,rc⟩ := quotient_form qp rp qm mm fact hq hm
  exact ⟨cop.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),pe,x,y,d,c,dp,cp,oc,qd,
    by rwa [←rc]⟩

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro one many p q a u b D hp pl hq ql ap uo ul pe _bp qe qm dp db M qd dm sz I sig cov
    _real _count _n1 _n3 _n15 _n90 _width _small
  have po := hp.odd_of_ne_two (by omega)
  have up : 1 < u := by omega
  have us : u ≤ (p-1)/2 := by
    have le : 2*u ≤ 2^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ap)
    omega
  have hu := signed_index (dvd_refl (2^p-1)) (by omega : 0 < u) I cov sig
  have step := lift_to_index pe hu
  have index : 2*p*D ∣ 2^p-2 := by
    unfold M at dm
    rwa [show 2^p-1-1=2^p-2 by omega] at dm
  let E := orderOf (((p-1:ℕ):ZMod M)^(2*p))
  obtain ⟨ep,_ed,eb,eo,em,ek,global,iffE⟩ := natural_period hp.one_lt dp db index step
  have pd := (dvd_mul_left p 2).trans (double_fermat hp po)
  have large := next_bound pl po hq qd pd global
  have base := (iffE E).mpr (dvd_refl _)
  have uu := strip_two pe base
  obtain ⟨n1,n3,n5,n8,n13,n17,n34,n103,n207⟩ := density_profile hp po large ep up uo us uu em
  by_cases h : E=1
  · have simple : (p-1)^(2*p) ≡ 1 [MOD M] := by rw [h,mul_one] at base; exact base
    have np : ¬∃ j : ℕ, p-1=2^j := by
      rintro ⟨j,hj⟩
      have du : u ∣ 2^j := by rw [←hj,pe]; exact dvd_mul_left _ _
      exact up.ne (((Nat.coprime_two_right.mpr uo).pow_right j).eq_one_of_dvd du).symm
    obtain ⟨a1,a2⟩ := n1 h.le
    exact (Nat.squarefree_iff_prime_squarefree.mp (one p hp large np simple a1 a2)) q hq
      (by rwa [←sq])
  have big : 3 ≤ E := by
    change 0 < E at ep
    change Odd E at eo
    have := Nat.odd_iff.mp eo
    omega
  have eq : q-1=2*p*b := by rw [qe,Nat.add_sub_cancel];ring
  have e1 : (p-1)^(q-1) ≡ 1 [MOD M] := by rw [eq];exact (iffE b).mpr eb
  have qb : (q-1)/(2*p)=b := by
    rw [eq,Nat.mul_div_cancel_left _ (by omega : 0 < 2*p)]
  have eqq : 2*p*E ∣ q-1 := by rw [eq];exact Nat.mul_dvd_mul_left _ eb
  have emm : 2*p*E ∣ M-1 := by unfold M;rw [show 2^p-1-1=2^p-2 by omega];exact em
  obtain ⟨R,fr⟩ := qd
  have rp : 1 < R := by
    rw [fr] at sz
    have low := Nat.le_of_mul_le_mul_left sz (pow_pos hq.pos 2)
    have pos : 0 < 2*p*D := by positivity
    omega
  obtain ⟨ab,mul,lower,upper,shape⟩ := joined (by omega : 3 ≤ p) po hq.one_lt qm rp
    (show M=2^p-1 from rfl) fr eqq emm
  have final := many p q hp large hq ql qm big eo
  rw [qb] at final
  exact final eb ek e1 global ab mul lower upper shape n3 n5 n8 n13 n17 n34 n103 n207

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
