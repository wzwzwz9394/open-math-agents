import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction #3 of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2: gate-package case split of the rigid core

Credit: @El-Mallakh.

REFINEMENT of reduction #2 (PR #377000, 3-adic case split). Same Case A / Case B
partition of the m-world wall (12*phi(m) = 5*m+1, m odd squarefree, 3,5 not
dividing m, omega(m) >= 96, m = 19 mod 96 - the equation forces m % 3 = 1, so
m % 9 ∈ {1, 4, 7}), but each hypothesis now ALSO carries the two load-bearing
shaping gates as explicit hypotheses, so a child agent's entire job is the
final Diophantine step with zero re-derivation:

  * no prime factor of m is 1 mod 5 (l5_no_factor_one_mod5 - derives the
    merged module's admissibility constraint from the equation);
  * pairwise L1 independence: distinct prime factors p, q of m satisfy
    ¬ p ∣ q - 1 (l1_pair_kill_m via the m-world Giuga congruence).

The remaining gates stay derivable inside each child, each a documented
one-lemma block in the leaf proof file: m % 3 = 1 / m % 12 = 7 (mod-3 key,
copied here as mod3_eq_r3), phi(m) % 5 = 3, m % 2^98 = C98 (the full 2-adic
gate g2_full_m_mod_2pow98 - heaviest, optional for the kill itself), the
Giuga system corollary, and the core_split_m descent identities.

HONEST STATUS: like #377000 this re-presents the wall, it does not dissolve
it - the local gate system is pairwise CRT-compatible and the census (482k+
structured corners) found zero equation survivors with closest approach
>= 2^747; the remaining content is the global product identity
phi(m)/m = 5/12 + 1/(12m) at omega >= 96 (wiki failure report
de20e8060b871ddd23353ed3). Value over #377000: the two non-trivial shaping
gates are handed to the child (kernel-proven copies below), removing the
largest re-derivation friction; whichever case closes first routes the
leaf's wire. Case A remains the suggested first target (factors in
{2, 8, 14} mod 15, omega even - derivable inside from the case condition).

The wire H1 -> H2 -> parent H2 below is kernel-proven; the two hypotheses
are the new open steps.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3

-- ===================== kernel-proven copies (credit lines above each) =====================


-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (phi_eq_prod_pred, @El-Mallakh, kernel-proven; squarefree Euler-product pattern, t315 lesson 4).


/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred_r3 (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (mworld_giuga_mod, @El-Mallakh, kernel-proven).


-- ===================== m-world gate: Giuga residue form (the rigidity core) =====================

/-- m-world Giuga rigidity, residue form: under 12*phi(m) = 5*m+1 (m squarefree,
    m != 0), every prime factor p of m satisfies
        12 * prod_{r in primeFactors.erase p} (r - 1) ≡ -1 (mod p),
    i.e. the product is ≡ p-1 mod p. (Equivalently 12*phi(m/p) ≡ -1 mod p,
    since phi(m/p) = prod over the erase; census gate l2_fails in
    y2struct_t146.py checks exactly this.) Per the draft lesson the congruence
    is AUTOMATIC given the equation; the rigidity it feeds is l1_pair_kill_m. -/
lemma mworld_giuga_mod_r3 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p : ℕ) (hp : p ∈ m.primeFactors) :
    (12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1)) % p = p - 1 := by
  have hprod : ∏ p' ∈ m.primeFactors, (p' - 1)
      = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    (Finset.mul_prod_erase m.primeFactors (fun p' => p' - 1) hp).symm
  have hphi : m.totient = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    rw [phi_eq_prod_pred_r3 m hm0 hsq, hprod]
  rw [hphi] at heq
  set P := ∏ p' ∈ m.primeFactors.erase p, (p' - 1) with hPdef
  have hle2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hdist : 12 * ((p - 1) * P) = 12 * p * P - 12 * P := by
    calc 12 * ((p - 1) * P) = (12 * (p - 1)) * P := by ring
      _ = (12 * p - 12) * P := by rw [show 12 * (p - 1) = 12 * p - 12 by omega]
      _ = 12 * p * P - 12 * P := by rw [Nat.sub_mul]
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have h5m : p ∣ 5 * m := by
    obtain ⟨k, hk⟩ := hpm
    use 5 * k
    rw [hk]
    ring
  have e2 : 12 * p * P = 5 * m + 1 + 12 * P := by omega
  have h6 : p ∣ 5 * m + 1 + 12 * P := by
    rw [← e2]
    exact ⟨12 * P, by ring⟩
  have h7 : p ∣ 1 + 12 * P := by
    obtain ⟨a, ha⟩ := h6
    obtain ⟨b, hb⟩ := h5m
    use a - b
    have e : p * a = p * b + (1 + 12 * P) := by omega
    have hle : p * b ≤ p * a := by omega
    have hab : b ≤ a :=
      Nat.le_of_mul_le_mul_left hle (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp))
    have e2 : p * (a - b) + p * b = p * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab]
    omega
  obtain ⟨t, ht⟩ := h7
  have ht1 : 1 ≤ t := by
    by_contra hcon
    have ht0 : t = 0 := by omega
    rw [ht0] at ht
    omega
  have hdist2 : p * (t - 1) = p * t - p := by
    have e : (t - 1) * p = t * p - 1 * p := Nat.sub_mul t 1 p
    rw [Nat.one_mul] at e
    have e3 : p * (t - 1) = (t - 1) * p := Nat.mul_comm p (t - 1)
    have e4 : p * t = t * p := Nat.mul_comm p t
    rw [e3, e, e4]
  have hkey : 12 * P = p * (t - 1) + (p - 1) := by
    have e3 : p * (t - 1) + p = p * t := by
      have e5 : t - 1 + 1 = t := by omega
      calc p * (t - 1) + p = p * (t - 1) + p * 1 := by rw [Nat.mul_one]
        _ = p * (t - 1 + 1) := by rw [← Nat.mul_add]
        _ = p * t := by rw [e5]
    omega
  have hz : (p * (t - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨t - 1, by ring⟩
  have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  rw [hkey]
  calc (p * (t - 1) + (p - 1)) % p
      = ((p * (t - 1)) % p + (p - 1) % p) % p := by rw [Nat.add_mod]
    _ = (0 + (p - 1) % p) % p := by rw [hz]
    _ = (p - 1) % p := by rw [Nat.zero_add, Nat.mod_mod]
    _ = p - 1 := hmod

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l1_pair_kill_m, @El-Mallakh, kernel-proven t148; also OMA.A254576Cap98.pairwise_no_dvd_pred).


/-- L1 (pair-divisibility kill, m-world): distinct q,q' ∣ m with q ∣ q'-1
    contradict (*). Mechanism identical to the merged n-world
    `pairwise_no_dvd_pred`, constants adapted to 12*phi(m) = 5*m+1:
    q ∣ q'-1 ∣ prod-erase => q ∣ 12*prod-erase, but the Giuga residue form
    forces 12*prod-erase ≡ q-1 ≢ 0 (mod q) since q ≥ 2. Corollary (census
    gate): NO prime factor of m divides phi(m); supports must be
    pair-divisibility-free. -/
theorem l1_pair_kill_m_r3 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p q : ℕ)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hne : p ≠ q)
    (hdvd : p ∣ q - 1) : False := by
  have hq' : q ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := Nat.dvd_trans hdvd h1
  have h3 : p ∣ 12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    obtain ⟨k, hk⟩ := h2
    use 12 * k
    rw [hk]
    ring
  have h4 := mworld_giuga_mod_r3 m hm0 hsq heq p hp
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have h5 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l5_mod5_m, @El-Mallakh, kernel-proven).


-- ===================== residue corollaries (hypothesis-free unless noted) =====================

/-- L5 (mod-5 profile): under (*), phi(m) ≡ 3 (mod 5)  (12 ≡ 2, 2*3 = 6 ≡ 1). -/
theorem l5_mod5_m_r3 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m.totient % 5 = 3 := by
  have h2 : (12 * (m.totient % 5)) % 5 = 1 := by
    have e1 : 12 * m.totient = 5 * (12 * (m.totient / 5)) + 12 * (m.totient % 5) := by
      have e2 : m.totient = 5 * (m.totient / 5) + m.totient % 5 := by omega
      omega
    have h1 : (12 * m.totient) % 5 = 1 := by
      rw [heq]
      omega
    rw [e1] at h1
    have hz : (5 * (12 * (m.totient / 5))) % 5 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨12 * (m.totient / 5), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 5) (h : (12 * r) % 5 = 1) : r = 3 := by omega
  exact key (m.totient % 5) (Nat.mod_lt _ (by decide)) h2

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l5_no_factor_one_mod5, @El-Mallakh, kernel-proven).


/-- L5 corollary: no prime factor of m is 1 mod 5 under (*) - this DERIVES the
    module docstring's admissibility constraint "not 1 mod 5" from the equation. -/
theorem l5_no_factor_one_mod5_r3 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (q : ℕ) (hq : q ∈ m.primeFactors)
    (hq1 : q % 5 = 1) : False := by
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq
  have h5 : 5 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h6 : 5 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h5 h1
  rw [← phi_eq_prod_pred_r3 m hm0 hsq] at h6
  have h7 := l5_mod5_m_r3 m heq
  rw [Nat.dvd_iff_mod_eq_zero] at h6
  omega

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (bridge_m_world, @El-Mallakh, kernel-proven t148).


/-- m-world bridge, copied verbatim from the leaf file (kernel-proven t148).
    -- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (bridge_m_world, @El-Mallakh). -/
lemma bridge_m_world_r3 (p m : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
    (h3 : ¬ 3 ∣ p - 2) (h96 : p % 96 = 1) (h5 : 5 ∣ p - 2)
    (h97 : 97 ≤ (p - 2).primeFactors.card)
    (heq : p - 1 = Nat.totient (p - 2) * 3)
    (hm : m = (p - 2) / 5) :
    m % 2 = 1 ∧ Squarefree m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m ∧ 96 ≤ m.primeFactors.card ∧
    12 * m.totient = 5 * m + 1 := by
  have h1p : 1 < p := hp.one_lt
  have hpd := Nat.mod_add_div p 96
  have hp97 : 97 ≤ p := by omega
  have h5m : p - 2 = 5 * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' h5).symm
  have hsq5m : Squarefree (5 * m) := by rw [← h5m]; exact hsq
  have hcop5 : Nat.Coprime 5 m := Nat.coprime_of_squarefree_mul hsq5m
  have hsqm : Squarefree m := (Nat.squarefree_mul_iff.mp hsq5m).2.2
  have h3n : ¬ 3 ∣ m := by
    intro hd
    have e : 3 ∣ 5 * m := by
      have e1 : 3 ∣ m * 5 := Nat.dvd_trans hd (Nat.dvd_mul_right m 5)
      rw [Nat.mul_comm] at e1
      exact e1
    rw [← h5m] at e
    exact h3 e
  have h5n : ¬ 5 ∣ m := by
    intro hd
    have hg : 5 ∣ Nat.gcd 5 m := Nat.dvd_gcd (Nat.dvd_refl 5) hd
    rw [Nat.coprime_iff_gcd_eq_one] at hcop5
    rw [hcop5] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  have hm1 : m % 2 = 1 := by
    have hodd : (p - 2) % 2 = 1 := by omega
    have e : (5 * m) % 2 = 1 := by rw [← h5m]; exact hodd
    rw [Nat.mul_mod, show (5 : ℕ) % 2 = 1 by decide, Nat.one_mul, Nat.mod_mod] at e
    exact e
  have hcard : 96 ≤ m.primeFactors.card := by
    have hsub : (p - 2).primeFactors ⊆ m.primeFactors ∪ ({5} : Finset ℕ) := by
      intro q hq
      have hq2 : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ p - 2 := Nat.dvd_of_mem_primeFactors hq
      rw [h5m] at hqd
      have hor := hq2.dvd_mul.mp hqd
      rcases hor with h5q | hmq
      · have hor2 := (by decide : Nat.Prime 5).eq_one_or_self_of_dvd q h5q
        rcases hor2 with h1 | h5
        · exfalso
          rw [h1] at hq2
          exact Nat.not_prime_one hq2
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr h5))
      · have hm0' : m ≠ 0 := by rw [hm]; omega
        exact Finset.mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨hq2, hmq, hm0'⟩))
    have hle : (p - 2).primeFactors.card ≤ m.primeFactors.card + 1 := by
      calc (p - 2).primeFactors.card
          ≤ (m.primeFactors ∪ ({5} : Finset ℕ)).card := Finset.card_le_card hsub
        _ ≤ m.primeFactors.card + ({5} : Finset ℕ).card := Finset.card_union_le _ _
        _ = m.primeFactors.card + 1 := by rw [Finset.card_singleton]
    omega
  have hphi : Nat.totient (p - 2) = 4 * m.totient := by
    rw [h5m, Nat.totient_mul hcop5, Nat.totient_prime (by decide : Nat.Prime 5)]
  have hgoal : 12 * m.totient = 5 * m + 1 := by
    have e1 : p - 1 = 12 * m.totient := by
      rw [heq, hphi]
      ring
    have e2 : 5 * m + 1 = p - 1 := by
      rw [← h5m]
      omega
    omega
  exact ⟨hm1, hsqm, h3n, h5n, hcard, hgoal⟩

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (g1_residue_m, @El-Mallakh, kernel-proven t148).


/-- G1 residue gate, same proof as the leaf file's g1_residue_m (kernel-proven
    t148): p % 96 = 1 and p = 5*m + 2 force m = 19 mod 96. -/
lemma g1_residue_r3 (p m : ℕ) (h96 : p % 96 = 1) (heq5 : p = 5 * m + 2) :
    m % 96 = 19 := by
  have h1 : (5 * m + 2) % 96 = 1 := by
    rw [← heq5]
    exact h96
  have key (r : ℕ) (hr : r < 96) (h : (5 * r + 2) % 96 = 1) : r = 19 := by omega
  have e1 : 5 * m + 2 = 96 * (5 * (m / 96)) + (5 * (m % 96) + 2) := by
    have e2 : m = 96 * (m / 96) + m % 96 := by omega
    omega
  rw [e1] at h1
  have hz : (96 * (5 * (m / 96))) % 96 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 96), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
  exact key (m % 96) (Nat.mod_lt _ (by decide)) h1

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R2.lean (mod3_eq_r2, @El-Mallakh, PR #377000, kernel-proven t79; l6_m_mod_12 pattern).


/-- The mod-3 residue key, ISOLATED (T3A): m % 3 = 1 is forced by the equation
    (l6_m_mod_12 pattern, modulus 3). Standalone on purpose: omega inside the
    wire's fat ambient context (Prime structure, Squarefree, totient atoms)
    hits isDefEq/whnf heartbeat timeouts - t220/t222 lesson, applies to wires.
    -/
lemma mod3_eq_r3 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 3 = 1 := by
  have h2 : (5 * (m % 3) + 1) % 3 = 0 := by
    have e1 : 5 * m + 1 = 3 * (5 * (m / 3)) + (5 * (m % 3) + 1) := by
      have e2 : m = 3 * (m / 3) + m % 3 := by omega
      omega
    have h1 : (5 * m + 1) % 3 = 0 := by
      rw [← heq]
      omega
    rw [e1] at h1
    have hz : (3 * (5 * (m / 3))) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨5 * (m / 3), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 3) (h : (5 * r + 1) % 3 = 0) : r = 1 := by omega
  exact key (m % 3) (Nat.mod_lt _ (by decide)) h2

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R2.lean (mod9_split_r2, @El-Mallakh, PR #377000, kernel-proven t79).


/-- Case split, ISOLATED (T3A): m % 3 = 1 forces m % 9 ∈ {1, 4, 7}. -/
lemma mod9_split_r3 (m : ℕ) (h : m % 3 = 1) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := by omega



/-- H1: CASE A kill with the shaping gate package. m = 1 or 4 mod 9
    (v_3(5*m+1) = 1: no prime factor of m is 1 mod 3, factors in
    {2, 8, 14} mod 15, omega(m) even - all derivable inside) admits no
    solution of 12*phi(m) = 5*m+1 under the rigid-core hypotheses plus
    no-factor-1-mod-5 and pairwise L1 independence. -/
def H1 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    m % 9 = 1 ∨ m % 9 = 4 → False

/-- H2: CASE B kill with the shaping gate package. m = 7 mod 9
    (v_3(5*m+1) >= 2: at least one prime factor of m is 1 mod 3 -
    derivable inside) admits no solution under the same package. -/
def H2 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    m % 9 = 7 → False

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 p hp hsq h3 hcard h96 h5 h97 heq => by
    set m := (p - 2) / 5 with hmdef
    obtain ⟨hodd, hsqm, h3m, h5n, hbig, heqm⟩ :=
      bridge_m_world_r3 p m hp hsq h3 h96 h5 h97 heq hmdef
    have hp2 : 2 ≤ p := hp.one_lt
    have hp5m2 : p = 5 * m + 2 := by
      have h5m : p - 2 = 5 * m := by
        rw [hmdef]
        exact (Nat.mul_div_cancel' h5).symm
      omega
    have hg1 : m % 96 = 19 := g1_residue_r3 p m h96 hp5m2
    have hm0 : m ≠ 0 := by
      intro hz
      rw [hz] at heqm
      omega
    -- the two shaping gates, supplied by the kernel-proven copies above:
    have g8 : ∀ q ∈ m.primeFactors, q % 5 ≠ 1 := by
      intro q hq hq1
      exact l5_no_factor_one_mod5_r3 m hm0 hsqm heqm q hq hq1
    have g9 : ∀ p' ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p' ≠ q → ¬ p' ∣ q - 1 := by
      intro p' hp' q hq hne hdvd
      exact l1_pair_kill_m_r3 m hm0 hsqm heqm p' q hp' hq hne hdvd
    -- case split (both steps ISOLATED - T3A; fat-context omega in wires hits
    -- heartbeat timeouts, t79 lesson):
    have hm3 : m % 3 = 1 := mod3_eq_r3 m heqm
    have h9 : m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := mod9_split_r3 m hm3
    rcases h9 with h | h | h
    · exact h1 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 (Or.inl h)
    · exact h1 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 (Or.inr h)
    · exact h2 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 h

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R3
