import Mathlib

/-!
# Polynomial-time recognition of McKelvey uncovered assignments

Source: problem `mckelvey-uncovered-assignment-membership-complexity` of Left to Solve.

Is there a constant `c ≥ 1` and a deterministic algorithm that, given `n ≥ 1`, a preference profile
`P` and an assignment `μ`, decides whether `μ` lies in the McKelvey uncovered set `UC(P)` in time at
most `(n + 1) ^ c`? (The alternative is that the membership problem is coNP-hard.)

Encoding. There are `n` agents and `n` houses. A profile gives every agent a strict linear order on
the houses, written as a permutation whose inverse reads off the rank of a house (smaller is
better). An assignment is a bijection from agents to houses, that is a permutation. For two
assignments, `support α β` is the set of agents that get different houses and prefer the house `α`
gives them; `α` is weakly majority-preferred to `β` when that set is at least as large as the
opposite one, and strictly majority-preferred when it is larger. `λ` McKelvey-covers `μ` when `λ`
is strictly majority-preferred to `μ`, everything `μ` beats `λ` beats, and everything that beats
`λ` beats `μ`; `UC(P)` is the set of assignments that nothing McKelvey-covers.

The instance is a bit string: `code j` writes `j` in binary prefixed by its length in unary, giving
a prefix-free code, and the instance lists `n`, every agent's preference list and the assignment.
The algorithm is a deterministic multi-stack Turing machine (`Turing.TM2ComputableAux Bool Bool`
gives the machine with its two alphabet identifications, as in Mathlib's `Turing.TM2Computable`)
whose step count is bounded per instance by `Turing.TM2OutputsInTime`, which is what makes the
bound `(n + 1) ^ c` in the number of agents expressible. `main` asserts the positive answer; a
proof of its negation says no such algorithm exists. -/

namespace OMA.S_mckelvey_uncovered_assignment_membership_complexity

/-- `j` in binary, prefixed by its length in unary; a prefix-free code of length `O(log j)`. -/
def code (j : ℕ) : List Bool := List.replicate (Nat.bits j).length true ++ false :: Nat.bits j

/-- The agents that get different houses under `α` and `β` and prefer the one `α` gives them. -/
def support {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (α β : Equiv.Perm (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun x => α x ≠ β x ∧ (ord x).symm (α x) < (ord x).symm (β x)

/-- `α` is strictly majority-preferred to `β`. -/
def Beats {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (α β : Equiv.Perm (Fin n)) : Prop :=
  (support ord β α).card < (support ord α β).card

/-- `α` is weakly majority-preferred to `β`. -/
def WeaklyBeats {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (α β : Equiv.Perm (Fin n)) : Prop :=
  (support ord β α).card ≤ (support ord α β).card

/-- `l` McKelvey-covers `μ`. -/
def Covers {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (l μ : Equiv.Perm (Fin n)) : Prop :=
  Beats ord l μ ∧ (∀ η, Beats ord μ η → Beats ord l η) ∧ ∀ η, Beats ord η l → Beats ord η μ

/-- `μ` is in the McKelvey uncovered set of the profile. -/
def Uncovered {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ l : Equiv.Perm (Fin n), ¬ Covers ord l μ

/-- The instance: the number of agents, every preference list, then the assignment. -/
def instCode {n : ℕ} (ord : Fin n → Equiv.Perm (Fin n)) (μ : Equiv.Perm (Fin n)) : List Bool :=
  code n ++ (List.ofFn fun x : Fin n => (List.ofFn fun i : Fin n => code (ord x i).val).flatten
    ).flatten ++ (List.ofFn fun x : Fin n => code (μ x).val).flatten

/-- Membership in the McKelvey uncovered set is decidable in time polynomial in the number of
agents. -/
theorem main :
    ∃ (TM : Turing.TM2ComputableAux Bool Bool) (c : ℕ), 1 ≤ c ∧
      ∀ (n : ℕ) (ord : Fin n → Equiv.Perm (Fin n)) (μ : Equiv.Perm (Fin n)), 1 ≤ n →
        ∃ b : Bool, (b = true ↔ Uncovered ord μ) ∧
          Nonempty (Turing.TM2OutputsInTime TM.tm
            (List.map TM.inputAlphabet.invFun (instCode ord μ))
            (some (List.map TM.outputAlphabet.invFun (Computability.encodeBool b)))
            ((n + 1) ^ c)) := by
  sorry

end OMA.S_mckelvey_uncovered_assignment_membership_complexity
