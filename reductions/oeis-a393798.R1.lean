import OMAStatements.S_oeis_a393798

-- Reduction oeis-a393798.R1 of A393798: a(n) is the least prime p such that a(n)-a(n-1) is a 3-smooth number, starting with a(1) = 2.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A393798: the greedy 3-smooth chain, split by the residue class of its terms

`eligibleSuccessor q p` says that `p` is prime and `p = q + 2^i 3^j`.  The target asks for an
infinite greedy chain `a` with `a 0 = 2` and `a (n+1)` the least eligible successor of `a n`.

This reduction proves the whole greedy construction unconditionally from two arithmetic
statements.  Every prime is either `3`, `≡ 1 (mod 3)` or `≡ 2 (mod 3)`.  The exceptional case
`3` is settled here (`5 = 3 + 2`), and the initial term `2` has `3 = 2 + 1`; the two residue
classes of the odd primes met by the chain are isolated as `H1` and `H2`.

Proved in this file with no hypotheses: the recursive step is the least eligible successor
whenever one exists, the chain is strictly increasing, all its terms are prime, and no term
after the first step is `3`, so every later term lies in one of the two residue classes.
Hence `H1` and `H2` continue the chain forever, which gives `main`.

The hypotheses are genuine Erdős–Dickson type statements: a prime at 3-smooth distance from
every prime of one nonzero residue class modulo `3`.  The reduction removes the recursion, the
minimality argument and the residue-`0` case; the two sieve-type statements remain.
-/

namespace OMA.R_oeis_a393798_R1

open OMA.S_oeis_a393798

/-- Every prime `q ≡ 1 (mod 3)` has a prime at a 3-smooth distance. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 = 1 → ∃ i j : ℕ, (q + 2 ^ i * 3 ^ j).Prime

/-- Every prime `q ≡ 2 (mod 3)` has a prime at a 3-smooth distance. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 3 = 2 → ∃ i j : ℕ, (q + 2 ^ i * 3 ^ j).Prime

/-- Given a total `step` that returns a least eligible successor whenever one exists, every
term of the recursively defined chain has an eligible successor. -/
lemma chain_exists (step : ℕ → ℕ) (a : ℕ → ℕ)
    (ha0 : a 0 = 2) (ha : ∀ n : ℕ, a (n + 1) = step (a n))
    (hstep : ∀ q, (∃ p, eligibleSuccessor q p) →
      IsLeast {p : ℕ | eligibleSuccessor q p} (step q))
    (h1 : H1) (h2 : H2) : ∀ n : ℕ, ∃ p, eligibleSuccessor (a n) p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ha1 : a 1 = 3 := by
      have hex : ∃ p, eligibleSuccessor 2 p := ⟨3, ⟨by norm_num, 0, 0, by norm_num⟩⟩
      have hs := hstep 2 hex
      have hmem : (3 : ℕ) ∈ {p : ℕ | eligibleSuccessor 2 p} :=
        ⟨by norm_num, 0, 0, by norm_num⟩
      have hle : step 2 ≤ 3 := hs.2 hmem
      have hge : 3 ≤ step 2 := by
        obtain ⟨-, hexists⟩ := hs.1
        obtain ⟨i, j, heq⟩ := hexists
        have hpos : 0 < 2 ^ i * 3 ^ j := by positivity
        omega
      have hstep2 : step 2 = 3 := le_antisymm hle hge
      rw [show a 1 = step (a 0) from ha 0, ha0, hstep2]
    rcases n with _ | _ | k
    · change ∃ p, eligibleSuccessor (a 0) p
      refine ⟨3, ?_⟩
      rw [ha0]
      exact ⟨by norm_num, 0, 0, by norm_num⟩
    · change ∃ p, eligibleSuccessor (a 1) p
      refine ⟨5, ?_⟩
      rw [ha1]
      exact ⟨by norm_num, 1, 0, by norm_num⟩
    · change ∃ p, eligibleSuccessor (a (k + 2)) p
      have ih1 : ∃ p, eligibleSuccessor (a (k + 1)) p := ih (k + 1) (by omega)
      have hsucc : a (k + 2) = step (a (k + 1)) := ha (k + 1)
      have hprime : (a (k + 2)).Prime := by
        rw [hsucc]
        exact (hstep (a (k + 1)) ih1).1.1
      have hmono : ∀ m < k + 2, a m + 1 ≤ a (m + 1) := by
        intro m hm
        have hs := hstep (a m) (ih m hm)
        have heq : a (m + 1) = step (a m) := ha m
        rw [heq]
        obtain ⟨-, hexists⟩ := hs.1
        obtain ⟨i, j, hsum⟩ := hexists
        have hpos : 0 < 2 ^ i * 3 ^ j := by positivity
        omega
      have hbound : ∀ t, t ≤ k + 1 → 3 + t ≤ a (1 + t) := by
        intro t
        induction t with
        | zero =>
          intro _
          show 3 ≤ a 1
          exact le_of_eq ha1.symm
        | succ t iht =>
          intro ht
          have hinc : a (1 + t) + 1 ≤ a ((1 + t) + 1) := hmono (1 + t) (by omega)
          have ihb : 3 + t ≤ a (1 + t) := iht (by omega)
          have hidx : 1 + (t + 1) = (1 + t) + 1 := by omega
          rw [hidx]
          omega
      have hge4 : 4 ≤ a (k + 2) := by
        have h := hbound (k + 1) (by omega)
        rw [show 1 + (k + 1) = k + 2 by omega] at h
        omega
      have hne3 : a (k + 2) ≠ 3 := by omega
      have hmod0 : a (k + 2) % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ a (k + 2) := Nat.dvd_of_mod_eq_zero h0
        have h3 : a (k + 2) = 3 :=
          (hprime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).1 hdvd
        omega
      have hmodlt : a (k + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
      have hcases : a (k + 2) % 3 = 1 ∨ a (k + 2) % 3 = 2 := by omega
      rcases hcases with hc | hc
      · obtain ⟨i, j, hp⟩ := h1 (a (k + 2)) hprime hc
        exact ⟨a (k + 2) + 2 ^ i * 3 ^ j, hp, i, j, rfl⟩
      · obtain ⟨i, j, hp⟩ := h2 (a (k + 2)) hprime hc
        exact ⟨a (k + 2) + 2 ^ i * 3 ^ j, hp, i, j, rfl⟩

/-- The greedy chain can be continued forever from the two residue-class hypotheses. -/
lemma chain_infinite (h1 : H1) (h2 : H2) :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧
      ∀ n : ℕ, IsLeast {p : ℕ | eligibleSuccessor (a n) p} (a (n + 1)) := by
  classical
  let step : ℕ → ℕ := fun q =>
    if h : ∃ p, eligibleSuccessor q p then Nat.find h else 0
  let a : ℕ → ℕ := fun n => Nat.rec 2 (fun _ q => step q) n
  have ha0 : a 0 = 2 := rfl
  have ha : ∀ n : ℕ, a (n + 1) = step (a n) := fun _ => rfl
  have hstep : ∀ q, (∃ p, eligibleSuccessor q p) →
      IsLeast {p : ℕ | eligibleSuccessor q p} (step q) := by
    intro q h
    change IsLeast {p : ℕ | eligibleSuccessor q p}
      (if h : ∃ p, eligibleSuccessor q p then Nat.find h else 0)
    rw [dif_pos h]
    exact ⟨Nat.find_spec h, fun p hp => Nat.find_min' h hp⟩
  refine ⟨a, ha0, fun n => ?_⟩
  exact hstep (a n) (chain_exists step a ha0 ha hstep h1 h2 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393798.main := by
  intro h1 h2
  exact chain_infinite h1 h2

end OMA.R_oeis_a393798_R1
