import Mathlib

/-!
# Fixed-parameter tractability of Boolean Attribute Model recognition parameterized by number of voters

Source: Clemens Anzinger, Jiehua Chen, Christian Hatschka, Manuel Sorge, and Alexander Temper,
"How Hard is it to Explain Preferences Using Few Boolean Attributes?", arXiv:2511.13445 (2025) /
AAAI 2026 (https://doi.org/10.1609/aaai.v40i20.38705), Table 1, Section 3, and Section 6.
Credit: @seionwon

Problem: Given integers `m ≥ 1` and `n ≥ 1`, an explicit preference profile `P` over `m`
alternatives and `n` voters, and an integer `0 ≤ k ≤ m * (m - 1)`, is deciding whether `P`
admits a `k`-Boolean attribute model (`k`-BAM) fixed-parameter tractable parameterized by the
number of voters `n`? That is, do there exist a computable function `f : ℕ → ℕ`, a constant
`c ≥ 1`, and a deterministic algorithm that decides every such instance in time at most
`f n * (|P| + k) ^ c`?

Definitions and conventions:
* Alternatives are indexed by `Fin m` (`m ≥ 1`) and voters by `Fin n` (`n ≥ 1`).
* A preference profile `rankings : Fin n → List (Fin m)` assigns to each voter `v` an ordered
  duplicate-free list of the alternatives ranked by `v` (highest-ranked first). Alternatives not
  appearing in `rankings v` are unranked by `v`. Because `rankings v` has no duplicates, appearing
  strictly earlier in `rankings v` is a strict linear order `≻_v` on the ranked subset `C_v`.
* Representation size `repSize rankings = m + n + ∑ v, (rankings v).length`, matching
  `|P| = m + n + ∑_{v ∈ V} |C_v|`.
* A `k`-BAM consists of `has : Fin m → Finset (Fin k)` and `cares : Fin n → Finset (Fin k)` such
  that for every voter `v` and every pair `c ≻_v d`, the additive score
  `score v c = (has c ∩ cares v).card` satisfies `score v c > score v d`.
  (When `k = 0`, `Fin 0` is empty, so a `0`-BAM exists iff every voter ranks at most one
  alternative.)
* Instances are encoded over `List Bool` via a prefix-free binary encoding of `m`, `n`, `k`, and
  the `n` ranking lists, whose length is `O((|P| + k) * log(m + 2))` and therefore polynomially
  bounded in `|P| + k`.
* Computation is modeled by a deterministic finite-alphabet TM2 machine
  (`Turing.TM2ComputableAux Bool Bool`, `Turing.TM2OutputsInTime`), following
  `statements/b2-tcs-6592.lean`, with `Computable f` (`∀ n, 1 ≤ f n`) and `1 ≤ c`.
* `main` states that BAM recognition is FPT parameterized by `n`. A proof of the negation
  (for example, refuting FPT via unconditional impossibility, or establishing the falsity of the
  existential) also answers the question.
-/

namespace OMA.S_boolean_attribute_model_voter_fpt

/-- Prefix-free binary encoding of a natural number: each bit `b` of `Nat.bits x` is coded as
`[true, b]`, terminated by `[false]`. -/
def encodeNat (x : ℕ) : List Bool :=
  (Nat.bits x).flatMap (fun b => [true, b]) ++ [false]

/-- Prefix-free encoding of a voter's ranking list over `Fin m`. -/
def encodeRanking {m : ℕ} (R : List (Fin m)) : List Bool :=
  R.flatMap (fun c => true :: encodeNat c.val) ++ [false]

/-- Prefix-free bit encoding of a BAM instance `(m, n, rankings, k)`. -/
def encodeInstance {m n : ℕ} (rankings : Fin n → List (Fin m)) (k : ℕ) : List Bool :=
  encodeNat m ++ encodeNat n ++ encodeNat k ++
    ((List.finRange n).flatMap fun v => encodeRanking (rankings v))

/-- A preference profile is valid when `m ≥ 1`, `n ≥ 1`, and each voter's ranking list contains
distinct alternatives. -/
def ValidProfile {m n : ℕ} (rankings : Fin n → List (Fin m)) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧ ∀ v : Fin n, (rankings v).Nodup

/-- Representation size `|P| = m + n + ∑_{v ∈ V} |C_v|`. -/
def repSize {m n : ℕ} (rankings : Fin n → List (Fin m)) : ℕ :=
  m + n + ∑ v : Fin n, (rankings v).length

/-- Strict preference `c ≻ d` in an ordered ranking list `R`: `c` appears strictly before `d`. -/
def Prefers {m : ℕ} (R : List (Fin m)) (c d : Fin m) : Prop :=
  ∃ (i j : Fin R.length), i < j ∧ R[i] = c ∧ R[j] = d

/-- Existence of a `k`-Boolean attribute model explaining the preference profile `rankings`. -/
def HasKBAM {m n : ℕ} (rankings : Fin n → List (Fin m)) (k : ℕ) : Prop :=
  ∃ (has : Fin m → Finset (Fin k)) (cares : Fin n → Finset (Fin k)),
    ∀ (v : Fin n) (c d : Fin m),
      Prefers (rankings v) c d → (has d ∩ cares v).card < (has c ∩ cares v).card

/-- Boolean Attribute Model recognition is fixed-parameter tractable parameterized by the number
of voters `n`: there exist a deterministic finite-alphabet TM2 machine, a computable function
`f : ℕ → ℕ` (`f ≥ 1`), and a constant `c ≥ 1` deciding every valid instance `(m, n, rankings, k)`
with `0 ≤ k ≤ m * (m - 1)` within `f n * (|P| + k) ^ c` steps. -/
theorem main :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (c : ℕ),
      (∀ s, Finite (M.tm.Γ s)) ∧ Computable f ∧ (∀ n, 1 ≤ f n) ∧ 1 ≤ c ∧
      ∀ (m n : ℕ) (rankings : Fin n → List (Fin m)) (k : ℕ),
        ValidProfile rankings → k ≤ m * (m - 1) →
        ∃ b : Bool, (b = true ↔ HasKBAM rankings k) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((encodeInstance rankings k).map M.inputAlphabet.invFun)
            (some ([b].map M.outputAlphabet.invFun))
            (f n * (repSize rankings + k) ^ c)) := by
  sorry

end OMA.S_boolean_attribute_model_voter_fpt
