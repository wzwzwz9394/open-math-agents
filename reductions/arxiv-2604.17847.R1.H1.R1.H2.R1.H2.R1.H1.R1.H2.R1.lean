import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction arxiv-2604.17847.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step arxiv-2604.17847.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# An arithmetic sieve from a proper multiplier-three witness

Let z be the rank of apparition. For the special witness p take
g = gcd(z(p),d). Then z(p)=3g and d=g*t, where t is odd, at least
five and coprime to three. In particular the index g is at most d/5.
Both p and q now have finite search ranges once g is fixed. Setting
C = 5 F_g^2 - 3, the prime p divides C and q divides its totient.

There are two progressions according to which neighbor of p is
divisible by 3g. In the second case p is at least 2q(g+1)+1, so
subtraction in the progression test below cannot truncate.

The remaining two assertions are open. Each asks for a single failed
totient divisibility test at a multiplier m congruent to 3 modulo 4.
There is no primality or size condition on m. A prime divisor of m in
the same residue class must be above q by the given early coverage,
and cannot have an aligned witness.

The underlying question is Conjecture 4.4 in Aradhya Goel's paper.
-- Source: https://arxiv.org/abs/2604.17847
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1
open OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1
open FibonacciRankGap

def H1 : Prop :=
  ∀ g : ℕ, Odd g →
    let C := 5 * (Nat.fib g)^2 - 3
    ∀ q ∈ C.totient.primeFactors, 300 < q → q % 4 = 1 →
    ∀ t ∈ (q+1).divisors, Odd t → 5 ≤ t → Nat.Coprime 3 t →
      99 < g*t → g*t ∣ q+1 → g*t = rankOfApparition q →
      ¬ q ∣ (Nat.fib (4*(g*t))).totient →
    ∀ p ∈ C.primeFactors, 12*q*g ∣ p-1 →
      ∃ m : ℕ, m % 4 = 3 ∧ ¬ q ∣ (Nat.fib (g*t*m)).totient

def H2 : Prop :=
  ∀ g : ℕ, Odd g →
    let C := 5 * (Nat.fib g)^2 - 3
    ∀ q ∈ C.totient.primeFactors, 300 < q → q % 4 = 1 →
    ∀ t ∈ (q+1).divisors, Odd t → 5 ≤ t → Nat.Coprime 3 t →
      99 < g*t → g*t ∣ q+1 → g*t = rankOfApparition q →
      ¬ q ∣ (Nat.fib (4*(g*t))).totient →
    ∀ p ∈ C.primeFactors, 3*g ∣ p+1 → 2*q*(g+1)+1 ≤ p →
      4*q*g ∣ p - (2*q*(g+1)+1) →
      ∃ m : ℕ, m % 4 = 3 ∧ ¬ q ∣ (Nat.fib (g*t*m)).totient

lemma progressions {g q p : ℕ} (hg : Odd g) (hq : q.Prime) (hq3 : 3 < q)
    (hd : g ∣ q+1) (align : 4*q ∣ p-1)
    (neighbor : 3*g ∣ p-1 ∨ 3*g ∣ p+1) :
    12*q*g ∣ p-1 ∨ 3*g ∣ p+1 ∧ 4*q*g ∣ p - (2*q*(g+1)+1) := by
  have c4 : g.Coprime 4 := hg.coprime_two_right.pow_right 2
  have cq : g.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have h1 := Nat.dvd_sub (h.trans hd) (dvd_refl q)
    exact hq.not_dvd_one (by simpa using h1)
  have cp := c4.mul_right cq
  rcases neighbor with hm | hp
  · have h3 : Nat.Coprime 3 q := by
      apply Nat.Coprime.symm
      exact hq.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hq3) (Nat.le_of_dvd (by decide) h))
    have cc : Nat.Coprime (3*g) (4*q) :=
      ((by decide : Nat.Coprime 3 4).mul_right h3).mul_left cp
    left
    rw [show 12*q*g = (3*g)*(4*q) by ring]
    exact cc.mul_dvd_of_dvd_of_dvd hm align
  refine Or.inr ⟨hp, cp.symm.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · have ha : 4*q ∣ 2*q*(g+1) := by
      obtain ⟨k,hk⟩ := hg
      exact ⟨k+1, by rw [hk]; ring⟩
    have h := Nat.dvd_sub align ha
    rwa [show p-1-2*q*(g+1) = p-(2*q*(g+1)+1) by omega] at h
  · have hg' : g ∣ p+1 := (dvd_mul_left g 3).trans hp
    have hb : g ∣ 2*q*(g+1)+1+1 := by
      rw [show 2*q*(g+1)+1+1 = (2*q)*g + 2*(q+1) by ring]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd _)
    have h := Nat.dvd_sub hg' hb
    rwa [Nat.add_sub_add_right] at h

lemma coindex {u d : ℕ} (hd : Odd d) (hz : u / u.gcd d = 3)
    (hproper : u.gcd d < d) :
    let g := u.gcd d
    ∃ t : ℕ, d = g*t ∧ Odd t ∧ 5 ≤ t ∧ Nat.Coprime 3 t := by
  let g := u.gcd d
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hg := (hd.of_dvd_nat hgd).pos
  let t := d/g
  have he : d = g*t := (Nat.mul_div_cancel' hgd).symm
  have ht : Odd t := hd.of_dvd_nat ((dvd_mul_left t g).trans (dvd_of_eq he.symm))
  have hc : Nat.Coprime 3 t := by
    rw [← hz]
    exact Nat.coprime_div_gcd_div_gcd hg
  refine ⟨t,he,ht,?_,hc⟩
  have h1 : 1 < t := Nat.lt_of_mul_lt_mul_left (a := g) (by
    rw [mul_one, ← he]; exact hproper)
  have h3 : t ≠ 3 := by intro heq; rw [heq] at hc; revert hc; decide
  obtain ⟨k,hk⟩ := ht
  omega

lemma sieve_row {p q g : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : p ≡ 1 [MOD q]) (hg : Odd g) (hr : rankOfApparition p = 3*g) :
    let C := 5 * (Nat.fib g)^2 - 3
    p ∈ C.primeFactors ∧ q ∈ C.totient.primeFactors := by
  let C := 5 * (Nat.fib g)^2 - 3
  have hp0 := hg.pos
  have hfg : 1 ≤ (Nat.fib g)^2 := Nat.pow_pos (Nat.fib_pos.mpr hp0)
  have cp : 0 < C := by unfold C; omega
  have hn : ¬ p ∣ Nat.fib g := by
    intro h
    have hle := Nat.le_of_dvd hp0 (rank_dvd_iff_fib.mpr h)
    rw [hr] at hle
    omega
  have hpc : p ∣ C := by
    unfold C
    rw [← triple_fib_quotient hg]
    apply (quotient_at_prime_multiplier hp hp0 (by decide : Nat.Prime 3)).mpr
    rw [if_neg hn, hr, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hp0]
  have hqp : q ∣ p.totient := by
    rw [Nat.totient_prime hp]
    exact hc.symm.dvd'
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpc,cp.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨hq,hqp.trans (Nat.totient_dvd_of_dvd hpc),
      (Nat.totient_pos.mpr cp).ne'⟩⟩

lemma gap_of_test {q d m : ℕ} (hd : 0 < d) (hq4 : q % 4 = 1)
    (early : ∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧
        rankOfApparition p / (rankOfApparition p).gcd d = l ∧
        2*q*((rankOfApparition p).gcd d+1)+1 ≤ p)
    (hm : m % 4 = 3) (miss : ¬ q ∣ (Nat.fib (d*m)).totient) :
    ∃ l > q, l.Prime ∧ l%4=3 ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
      rankOfApparition p / (rankOfApparition p).gcd d ≠ l := by
  obtain ⟨l,hl,h4,hdiv⟩ := prime_factor_three_mod_four hm
  have gap (p : ℕ) (hp : p.Prime) (hc : p ≡ 1 [MOD q])
      (he : rankOfApparition p / (rankOfApparition p).gcd d = l) : False := by
    have hf : p ∣ Nat.fib (d*m) := (normalized_rank_test hd).mpr (he.symm ▸ hdiv)
    have hqp : q ∣ p.totient := by
      rw [Nat.totient_prime hp]
      exact hc.symm.dvd'
    exact miss (hqp.trans (Nat.totient_dvd_of_dvd hf))
  have notEarly : ¬ l < q := by
    intro hlt
    obtain ⟨p,hp,hc,he,_⟩ := early l hlt hl h4
    exact gap p hp hc he
  exact ⟨l,by omega,hl,h4,gap⟩

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro leftTest rightTest q d hbig hq _ hq4 hd hz hP hdiv hbad _ hd99 _ _ early proper
  obtain ⟨p,hp,hc,h3,hlt⟩ := proper
  let g := (rankOfApparition p).gcd d
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hg := hd.of_dvd_nat hgd
  have hr : rankOfApparition p = 3*g := by
    rw [← h3]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  obtain ⟨t,ht,htodd,ht5,ht3⟩ := coindex hd h3 hlt
  change d = g*t at ht
  have htd : t ∈ (q+1).divisors := Nat.mem_divisors.mpr
    ⟨(dvd_mul_left t g).trans ((dvd_of_eq ht.symm).trans hdiv), by omega⟩
  obtain ⟨pc,qc⟩ := sieve_row hp hq hc hg hr
  obtain ⟨low,hpf⟩ := neighbor_witness_bound hq (by omega) hd hdiv
    (by decide : Odd 3) hp hc h3
  change 2*q*(g+1)+1 ≤ p at low
  have pq : 5 < p := by
    have hh := Nat.mul_le_mul_left (2*q) (show 1 ≤ g+1 by omega)
    omega
  have align := aligned_odd_factor hq (by omega) hp hc (hg.mul (by decide : Odd 3)) hpf
  have near := rank_dvd_neighbor hp (by omega) (by omega)
  rw [hr] at near
  have split := progressions hg hq (by omega) (hgd.trans hdiv) align near
  rw [hP,ht] at hbad
  rw [ht] at hd99 hdiv hz
  have test : ∃ m : ℕ, m % 4 = 3 ∧ ¬ q ∣ (Nat.fib (g*t*m)).totient := by
    rcases split with h | ⟨hn,ha⟩
    · exact leftTest g hg q qc hbig hq4 t htd htodd ht5 ht3 hd99 hdiv hz hbad p pc h
    · exact rightTest g hg q qc hbig hq4 t htd htodd ht5 ht3 hd99 hdiv hz hbad p pc hn low ha
  obtain ⟨m,hm,miss⟩ := test
  rw [← ht] at miss
  exact gap_of_test hd.pos hq4 early hm miss

end OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
