import FormalConjectures.OEIS.«167918»

-- Reduction OeisA167918.conjecture1.R3
-- Credit: @JasonZhu314
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA167918.conjecture1.R2.lean (via LTS Wiki)

/-!
# Doubling the midpoint of a prime gap

Allow both half-gaps to vary, as suggested in note #3022375. For X = 2^t
the four endpoints m ± u and 2m ± v give about X H² / t⁴ candidates
heuristically, with m in [X, 2X) and u,v in [1,H]. A fifth prime strictly
inside one of the intervals costs a factor of order H/t by an upper-bound
sieve. H1 asks only that the endpoint count exceed every fixed multiple
of the latter scale on arbitrarily late intervals. It singles out no gap
pattern and imposes no condition on interior primes.

The index and minimum lemmas below are from the R2 reduction.
-/

namespace OMA.R_OeisA167918_conjecture1_R3

open OeisA167918

/-- An averaged lower bound for four prime endpoints. -/
def H1 : Prop :=
  ∀ C B : ℕ, ∃ t ≥ B, ∃ H ∈ Finset.Icc 1 t,
    let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
      ((Finset.Icc 1 H).product (Finset.Icc 1 H))
    let good := box.filter fun w : ℕ × ℕ × ℕ ↦
      (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
      (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
    C * 2 ^ t * H ^ 3 < t ^ 5 * good.card

/-- An upper bound on triples spoiled by at least one interior prime. -/
def H2 : Prop :=
  ∃ C B : ℕ, ∀ t ≥ B, ∀ H ∈ Finset.Icc 1 t,
    let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
      ((Finset.Icc 1 H).product (Finset.Icc 1 H))
    let good := box.filter fun w : ℕ × ℕ × ℕ ↦
      (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
      (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
    let bad := good.filter fun w ↦
      (∃ d ∈ Finset.Ioo (w.1 - w.2.1) (w.1 + w.2.1), Nat.Prime d) ∨
      (∃ d ∈ Finset.Ioo (2 * w.1 - w.2.2) (2 * w.1 + w.2.2), Nat.Prime d)
    t ^ 5 * bad.card ≤ C * 2 ^ t * H ^ 3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA167918.conjecture1.R2.lean#L39-L64 (via LTS Wiki)
lemma prime_nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_index_mono : Monotone P :=
  fun _ _ hij ↦ prime_nth_strict.monotone (Nat.sub_le_sub_right hij 1)

lemma prime_index_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : P i < P j :=
  prime_nth_strict (show i - 1 < j - 1 by omega)

lemma adjacent_indices {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ d, p < d → d < q → ¬d.Prime) :
    ∃ i, 0 < i ∧ P i = p ∧ P (i + 1) = q := by
  let s := Nat.count Nat.Prime p
  let t := Nat.count Nat.Prime q
  have hs : Nat.nth Nat.Prime s = p := Nat.nth_count hp
  have ht : Nat.nth Nat.Prime t = q := Nat.nth_count hq
  have hst : s < t := prime_nth_strict.lt_iff_lt.mp (by rwa [hs, ht])
  have hleft : p < Nat.nth Nat.Prime (s + 1) := by
    rw [← hs]
    exact prime_nth_strict (Nat.lt_succ_self s)
  have hright : Nat.nth Nat.Prime (s + 1) ≤ q := by
    rw [← ht]
    exact prime_nth_strict.monotone hst
  have heq := hright.eq_or_lt.resolve_right (fun h ↦ hgap _ hleft h
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s + 1)))
  exact ⟨s + 1, by omega, by simpa [P] using hs, by simpa [P] using heq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA167918.conjecture1.R2.lean#L89-L109 (via LTS Wiki)
lemma sum_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : S i < S j :=
  add_lt_add (prime_index_strict hi hij) (prime_index_strict (by omega) (by omega))

lemma double_at_minimum {n k : ℕ} (hn : 0 < n) (hnk : n < k) (hk : S k = 2 * S n) :
    S (a n) = 2 * S n := by
  let indices := {i : ℕ | n < i ∧ S n ∣ S i}
  have hkmem : k ∈ indices := ⟨hnk, ⟨2, by simpa [mul_comm] using hk⟩⟩
  have ha : a n = sInf indices := by simp [a, hn.ne', indices]
  have hale : a n ≤ k := ha ▸ Nat.sInf_le hkmem
  have hamem : a n ∈ indices := ha ▸ Nat.sInf_mem ⟨k, hkmem⟩
  have hlt : S n < S (a n) := sum_strict hn hamem.1
  have hupper : S (a n) ≤ 2 * S n := by
    rw [← hk]
    exact (add_le_add (prime_index_mono hale) (prime_index_mono (by omega)))
  obtain ⟨r, hr⟩ := hamem.2
  have htwo : 2 ≤ r := by
    by_contra! h
    interval_cases r <;> simp_all
  exact le_antisymm hupper (by
    rw [hr, mul_comm 2]
    exact Nat.mul_le_mul_left _ htwo)

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture1 := by
  intro lower upper M
  obtain ⟨C, B, hC⟩ := upper
  obtain ⟨t, ht, H, hH, hlarge⟩ := lower C (B + P (M + 1) + 1)
  let box := (Finset.Ico (2 ^ t) (2 ^ (t + 1))).product
    ((Finset.Icc 1 H).product (Finset.Icc 1 H))
  let good := box.filter fun w : ℕ × ℕ × ℕ ↦
    (w.1 - w.2.1).Prime ∧ (w.1 + w.2.1).Prime ∧
    (2 * w.1 - w.2.2).Prime ∧ (2 * w.1 + w.2.2).Prime
  let bad := good.filter fun w ↦
    (∃ d ∈ Finset.Ioo (w.1 - w.2.1) (w.1 + w.2.1), Nat.Prime d) ∨
    (∃ d ∈ Finset.Ioo (2 * w.1 - w.2.2) (2 * w.1 + w.2.2), Nat.Prime d)
  have hsmall : t ^ 5 * bad.card ≤ C * 2 ^ t * H ^ 3 := hC t (by omega) H hH
  have hsub : ¬good ⊆ bad := by
    intro h
    exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left (t ^ 5) (Finset.card_le_card h))
      hsmall)) hlarge
  obtain ⟨⟨m, u, v⟩, hw, hnot⟩ := Finset.not_subset.mp hsub
  obtain ⟨hbox, p₁, p₂, q₁, q₂⟩ := Finset.mem_filter.mp hw
  obtain ⟨hmBox, huv⟩ := Finset.mem_product.mp hbox
  obtain ⟨huBox, hvBox⟩ := Finset.mem_product.mp huv
  have hmLow : 2 ^ t ≤ m := (Finset.mem_Ico.mp hmBox).1
  have hu : 1 ≤ u ∧ u ≤ H := Finset.mem_Icc.mp huBox
  have hv : 1 ≤ v ∧ v ≤ H := Finset.mem_Icc.mp hvBox
  change Nat.Prime (m - u) at p₁
  change Nat.Prime (m + u) at p₂
  change Nat.Prime (2 * m - v) at q₁
  change Nat.Prime (2 * m + v) at q₂
  have hHt := (Finset.mem_Icc.mp hH).2
  have hpow : ∀ j : ℕ, 2 * j ≤ 2 ^ j := by
    intro j
    cases j with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      have := j.lt_two_pow_self
      omega
  have hm := hpow t
  have leftGap : ∀ d, m - u < d → d < m + u → ¬Nat.Prime d :=
    fun d hl hr hp ↦ hnot (Finset.mem_filter.mpr ⟨hw,
      Or.inl ⟨d, Finset.mem_Ioo.mpr ⟨hl, hr⟩, hp⟩⟩)
  have rightGap : ∀ d, 2 * m - v < d → d < 2 * m + v → ¬Nat.Prime d :=
    fun d hl hr hp ↦ hnot (Finset.mem_filter.mpr ⟨hw,
      Or.inr ⟨d, Finset.mem_Ioo.mpr ⟨hl, hr⟩, hp⟩⟩)
  obtain ⟨n, hn, hn₁, hn₂⟩ := adjacent_indices p₁ p₂ (by omega) leftGap
  obtain ⟨k, _, hk₁, hk₂⟩ := adjacent_indices q₁ q₂ (by omega) rightGap
  have hindex : P (M + 1) ≤ P n := by rw [hn₁]; omega
  have hmindex : M ≤ n := by
    by_contra! h
    exact (not_lt_of_ge hindex) (prime_index_strict hn (by omega))
  have hnk : n < k := by
    by_contra! h
    have hmono := prime_index_mono h
    rw [hn₁, hk₁] at hmono
    omega
  have hdouble : S k = 2 * S n := by
    unfold S
    rw [hn₁, hn₂, hk₁, hk₂]
    omega
  exact ⟨n, hmindex, hn, double_at_minimum hn hnk hdouble⟩

end OMA.R_OeisA167918_conjecture1_R3
