import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction #2 of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2: 3-adic case split of the rigid core

Credit: @El-Mallakh.

Splits the leaf's remaining open core (rigid_kill_m, the m-world equation
12*phi(m) = 5*m+1 with m odd squarefree, 3,5 not dividing m, omega(m) >= 96,
m = 19 mod 96) by the only 3-adic invariant the equation controls:
m % 3 = 1 is forced (reduce 12*phi(m) = 5*m+1 mod 3), hence m % 9 ∈ {1, 4, 7},
and v_3(5*m+1) = 1 exactly when m % 9 ∈ {1, 4} (CASE A), v_3(5*m+1) >= 2 when
m % 9 = 7 (CASE B).

H1 (Case A kill): v_3(12*phi(m)) = 1 + sum_q v_3(q-1) = 1 forces NO prime
factor of m to be 1 mod 3 - every factor is 2 mod 3; combined with the
equation's derived no-factor-1-mod-5 gate (l5_no_factor_one_mod5, kernel-
proven in the leaf file) the factors live in {2, 8, 14} mod 15, and omega(m)
is EVEN (m = prod q = 2^omega mod 3 = 1).

H2 (Case B kill): m = 7 mod 9 forces v_3(5*m+1) >= 2, so at least one prime
factor of m is 1 mod 3.

Each hypothesis carries rigid_kill_m's full hypothesis set plus its case
condition; the wire below is kernel-proven via bridge_m_world (copied
verbatim from the leaf file, kernel-proven t148) + the g1 residue gate
(m = 19 mod 96, same pattern) + the mod-3 residue key (l6_m_mod_12 pattern)
+ omega case split.

Status context (stall map t185-t191/t201/t277; wiki failure report
de20e8060b871ddd23353ed3): census 482k+ structured corners, zero equation
survivors, closest approach >= 2^747; every local residue gate is pairwise
CRT-compatible, so the wall is the GLOBAL product identity
phi(m)/m = 5/12 + 1/(12m) at omega >= 96. This reduction PARALLELIZES the
wall into two independent residue cases; it does not dissolve it. Case A is
the more constrained side (factors in {2, 8, 14} mod 15, omega even) and is
the suggested first target. The large-factor gate (sibling reduction #336918
H1) is deliberately NOT a hypothesis here: the wire cannot use an unproven
sibling; a gated-core agent may add it later.

The wire H1 -> H2 -> parent H2 below is kernel-proven; the two hypotheses
are the new open steps.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R2

/-- m-world bridge, copied verbatim from the leaf file (kernel-proven t148).
    -- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (bridge_m_world, @El-Mallakh). -/
lemma bridge_m_world_r2 (p m : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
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

/-- G1 residue gate, same proof as the leaf file's g1_residue_m (kernel-proven
    t148): p % 96 = 1 and p = 5*m + 2 force m = 19 mod 96. -/
lemma g1_residue_r2 (p m : ℕ) (h96 : p % 96 = 1) (heq5 : p = 5 * m + 2) :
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

/-- The mod-3 residue key, ISOLATED (T3A): m % 3 = 1 is forced by the equation
    (l6_m_mod_12 pattern, modulus 3). Standalone on purpose: omega inside the
    wire's fat ambient context (Prime structure, Squarefree, totient atoms)
    hits isDefEq/whnf heartbeat timeouts - t220/t222 lesson, applies to wires.
    -/
lemma mod3_eq_r2 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 3 = 1 := by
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

/-- Case split, ISOLATED (T3A): m % 3 = 1 forces m % 9 ∈ {1, 4, 7}. -/
lemma mod9_split_r2 (m : ℕ) (h : m % 3 = 1) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := by omega

/-- H1: CASE A kill. m = 1 or 4 mod 9 (v_3(5*m+1) = 1, so no prime factor of
    m is 1 mod 3 and omega(m) is even - derivable inside) admits no solution
    of 12*phi(m) = 5*m+1 under the rigid-core hypotheses. -/
def H1 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    m % 9 = 1 ∨ m % 9 = 4 → False

/-- H2: CASE B kill. m = 7 mod 9 (v_3(5*m+1) >= 2, so some prime factor of m
    is 1 mod 3) admits no solution under the rigid-core hypotheses. -/
def H2 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    m % 9 = 7 → False

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 p hp hsq h3 hcard h96 h5 h97 heq => by
    set m := (p - 2) / 5 with hmdef
    obtain ⟨hodd, hsqm, h3m, h5n, hbig, heqm⟩ :=
      bridge_m_world_r2 p m hp hsq h3 h96 h5 h97 heq hmdef
    have hp2 : 2 ≤ p := hp.one_lt
    have hp5m2 : p = 5 * m + 2 := by
      have h5m : p - 2 = 5 * m := by
        rw [hmdef]
        exact (Nat.mul_div_cancel' h5).symm
      omega
    have hg1 : m % 96 = 19 := g1_residue_r2 p m h96 hp5m2
    -- both residue steps are ISOLATED standalone lemmas (T3A; fat-context
    -- omega in this wire hits heartbeat timeouts - r1 error class):
    have hm3 : m % 3 = 1 := mod3_eq_r2 m heqm
    have h9 : m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := mod9_split_r2 m hm3
    rcases h9 with h | h | h
    · exact h1 m heqm hsqm hodd h3m h5n hbig hg1 (Or.inl h)
    · exact h1 m heqm hsqm hodd h3m h5n hbig hg1 (Or.inr h)
    · exact h2 m heqm hsqm hodd h3m h5n hbig hg1 h

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R2
