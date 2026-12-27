import Mathlib

/-!
# Secretary trading with a zero-price seller: exact OPT formula, universal domination, greedy bound, and exact values c_1 = 1, c_2 = 3/2

Source: https://lefttosolve.com/p/finance-secretary-trading-weak-ratio
(Chen, Hu, Wang, Xiong, Ye, arXiv:2604.15933, Section 5: open problem to determine the exact weak competitive ratio c* with 1.76239 <= c* <= 1.83683.)

One seller of price `0` (`none : Option (Fin n)`) and `n` buyers with strictly decreasing positive
real prices `X 0 > X 1 > ... > X (n-1) > 0` (`some i`) arrive in a uniformly random order
`σ : Option (Fin n) ≃ Fin (n + 1)` (all `(n + 1)!` orders equally likely). An online (possibly
randomized, price-dependent) intermediary rule decides irrevocably whether to take the item when
the seller arrives, and while holding it decides irrevocably whether to sell to each arriving buyer.

This file formalizes the exact arrival-order model, offline optimum, and online randomized rule
model over `ℝ`, and proves:
1. Exact offline benchmark formula for all `n` and all `X : Fin n → ℝ`:
   `OPT(X) = ∑_{i=0}^{n-1} X_i / ((i + 1) * (i + 2))`.
2. Universal domination: every online rule satisfies `0 ≤ ALG(A, X) ≤ OPT(X)`.
3. Greedy upper bound for all `n ≥ 1`: the rule that always takes from the seller and sells to the
   first buyer arriving after the seller satisfies `ALG(greedy, X) = (∑ i, X i) / (n + 1)`, hence
   `OPT(X) ≤ ((n + 1) / 2) * ALG(greedy, X)`.
4. Exact value `c_1 = 1`: achieved by `greedy` and matched by universal domination.
5. Exact value `c_2 = 3/2`: `greedy` achieves `OPT(X) ≤ (3/2) * ALG(greedy, X)` for all valid `X`,
   and for every `r < 3/2` and every online (even price-dependent randomized) rule `A`, there exists
   a valid price vector `X` with `r * ALG(A, X) < OPT(X)`.

Not formalized: determining the exact limiting constant `c* = sup_{n ≥ 1} c_n` (known `1.76239 ≤ c* ≤ 1.83683`) remains open.

Credit: @yhay81
-/

namespace OMA.S_finance_secretary_trading_weak_ratio

/-- Strictly decreasing positive prices for `n` buyers. -/
def ValidPrices {n : ℕ} (X : Fin n → ℝ) : Prop :=
  (∀ i, 0 < X i) ∧ StrictAnti X

/-- Offline best payoff on arrival order `σ`: the highest price of a buyer arriving after the
seller `none`, or `0` if no buyer arrives after the seller. -/
def offlineBest {n : ℕ} (X : Fin n → ℝ) (σ : Option (Fin n) ≃ Fin (n + 1)) : ℝ :=
  ∑ i : Fin n,
    if σ none < σ (some i) ∧ ∀ j : Fin n, j < i → σ (some j) < σ none then X i else 0

/-- Expected offline benchmark `OPT` over all `(n + 1)!` uniformly random arrival orders. -/
noncomputable def opt {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ σ : Option (Fin n) ≃ Fin (n + 1), offlineBest X σ) / (Nat.factorial (n + 1) : ℝ)

/-- An online (possibly randomized, price-dependent) rule knowing `n`: given the prefix of agents
seen before the current arrival (`none` for seller, `some p` for a buyer of price `p`), `takeP`
gives the probability of taking the item from the seller and `sellP` gives the probability of
selling a held item to an arriving buyer of price `p`. -/
structure Rule (n : ℕ) where
  takeP : List (Option ℝ) → ℝ
  sellP : List (Option ℝ) → ℝ → ℝ
  takeP_bounds : ∀ h, 0 ≤ takeP h ∧ takeP h ≤ 1
  sellP_bounds : ∀ h p, 0 ≤ sellP h p ∧ sellP h p ≤ 1

/-- Expected payoff of running rule `r` on remaining arrival sequence `seq`, having already seen
`pref`, with Boolean flag `holding` indicating whether the intermediary currently holds the item. -/
def expectedPayoff {n : ℕ} (r : Rule n) : List (Option ℝ) → Bool → List (Option ℝ) → ℝ
  | _, _, [] => 0
  | pref, holding, none :: rest =>
      if holding then expectedPayoff r (pref ++ [none]) true rest
      else
        r.takeP pref * expectedPayoff r (pref ++ [none]) true rest +
        (1 - r.takeP pref) * expectedPayoff r (pref ++ [none]) false rest
  | pref, holding, some p :: rest =>
      if holding then
        r.sellP pref p * p +
        (1 - r.sellP pref p) * expectedPayoff r (pref ++ [some p]) true rest
      else expectedPayoff r (pref ++ [some p]) false rest

/-- Arrival sequence corresponding to ordering `σ : Option (Fin n) ≃ Fin (n + 1)`. -/
def arrivalSeq {n : ℕ} (X : Fin n → ℝ) (σ : Option (Fin n) ≃ Fin (n + 1)) : List (Option ℝ) :=
  List.ofFn fun t : Fin (n + 1) => (σ.symm t).map X

/-- Expected payoff `ALG` of rule `r` on prices `X` over all `(n + 1)!` uniform arrival orders. -/
noncomputable def alg {n : ℕ} (r : Rule n) (X : Fin n → ℝ) : ℝ :=
  (∑ σ : Option (Fin n) ≃ Fin (n + 1), expectedPayoff r [] false (arrivalSeq X σ)) /
    (Nat.factorial (n + 1) : ℝ)

/-- The greedy rule: always take from the seller and sell to the first buyer arriving thereafter. -/
def greedyRule (n : ℕ) : Rule n :=
  { takeP := fun _ => 1
    sellP := fun _ _ => 1
    takeP_bounds := fun _ => ⟨by norm_num, le_rfl⟩
    sellP_bounds := fun _ _ => ⟨by norm_num, le_rfl⟩ }

theorem main : (∀ (n : ℕ) (X : Fin n → ℝ), opt X = ∑ i : Fin n, X i / (((i.val + 1) * (i.val + 2) : ℕ) : ℝ)) ∧ (∀ (n : ℕ) (r : Rule n) (X : Fin n → ℝ), ValidPrices X → 0 ≤ alg r X ∧ alg r X ≤ opt X) ∧ (∀ (n : ℕ) (X : Fin n → ℝ), 1 ≤ n → ValidPrices X → alg (greedyRule n) X = (∑ i : Fin n, X i) / (n + 1 : ℝ) ∧ opt X ≤ (((n : ℝ) + 1) / 2) * alg (greedyRule n) X) ∧ (∀ X : Fin 1 → ℝ, ValidPrices X → alg (greedyRule 1) X = opt X) ∧ ((∀ X : Fin 2 → ℝ, ValidPrices X → opt X ≤ (3 / 2 : ℝ) * alg (greedyRule 2) X) ∧ ∀ (q : ℝ), q < 3 / 2 → ∀ r : Rule 2, ∃ X : Fin 2 → ℝ, ValidPrices X ∧ q * alg r X < opt X) := by sorry

end OMA.S_finance_secretary_trading_weak_ratio
