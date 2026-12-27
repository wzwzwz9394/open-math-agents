import OMAReductions.R_Erdos218_erdos_218_variants_ge_R1

/-!
Separate the discontinuity at zero from the distribution of gap differences.
At resolution k we discard a strip of width log b / k on either side of
the diagonal. Only after taking b large do we need arbitrarily fine resolution.
-/

namespace OMA.R_Erdos218_erdos_218_variants_ge_R1_H1_R1

open Filter Finset

-- Open distributional input. At each fixed positive separation the two
-- tails should balance. No particular limiting law for either tail is needed.
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    let w := ⌊Real.log b / k⌋₊
    |(((range b).filter (fun n => primeGap n + w < primeGap (n + 1))).card : ℝ) -
      ((range b).filter (fun n => primeGap (n + 1) + w < primeGap n)).card| < ε * b

-- Upper-bound sieve input, independent of orientation. First discard gaps
-- above A log b by telescoping. For the remaining prime triples with offsets
-- d, d+e, the strip |d-e| ≤ log b / k has O(A (log b)^2 / k) pairs for
-- fixed A,k and large b. A sieve bound averaged over these pairs suffices.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ b : ℕ in atTop,
    let w := ⌊Real.log b / k⌋₊
    (((range b).filter (fun n => ¬ (primeGap n + w < primeGap (n + 1) ∨
      primeGap (n + 1) + w < primeGap n))).card : ℝ) < ε * b

lemma bound (b : ℕ) (P Q R : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (hp : ∀ n : ℕ, P n → R n) (hq : ∀ n : ℕ, Q n → ¬ R n)
    (ε : ℝ) (hb : (0 : ℝ) < b)
    (hs : (((range b).filter (fun n => ¬ (P n ∨ Q n))).card : ℝ) < ε * b)
    (ha : |(((range b).filter P).card : ℝ) - ((range b).filter Q).card| < ε * b) :
    |(((range b).filter R).card : ℝ) / b - 1 / 2| < ε := by
  have disj (S : ℕ → Prop) [DecidablePred S] (h : ∀ n : ℕ, S n → R n) :
      Disjoint ((range b).filter S) ((range b).filter Q) := by
    apply disjoint_left.mpr
    intro n hn hm
    exact hq n (mem_filter.mp hm).2 (h n (mem_filter.mp hn).2)
  have ht : ((range b).filter P).card + ((range b).filter Q).card +
      ((range b).filter (fun n => ¬ (P n ∨ Q n))).card = b := by
    rw [← card_union_of_disjoint (disj P hp), ← filter_or,
      card_filter_add_card_filter_not, card_range]
  have hl : ((range b).filter P).card ≤ ((range b).filter R).card := by
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, hp n (mem_filter.mp hn).2⟩
  have hu : ((range b).filter R).card + ((range b).filter Q).card ≤ b := by
    rw [← card_union_of_disjoint (disj R (fun _ h => h)), ← filter_or]
    exact (card_filter_le _ _).trans_eq (card_range b)
  rw [abs_lt] at ha ⊢
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hb, sub_lt_iff_lt_add, div_lt_iff₀ hb]
  have ht' := congrArg (Nat.cast : ℕ → ℝ) ht
  have hu' := (Nat.cast_le (α := ℝ)).mpr hu
  push_cast at ht' hu'
  constructor <;> linarith [(Nat.cast_le (α := ℝ)).mpr hl]

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_ge_R1.H1 := by
  intro hsym hstrip
  unfold OMA.R_Erdos218_erdos_218_variants_ge_R1.H1 Set.HasDensity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk, hs⟩ := hstrip ε hε
  filter_upwards [hs, hsym k hk ε hε, eventually_gt_atTop 0] with b hsmall hbal hb
  have hden : ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ) = b := by
    simp
  rw [Real.dist_eq, Set.partialDensity, hden,
    OMA.R_Erdos218_erdos_218_variants_ge_R1.ncard_eq_card_filter
      (fun n => primeGap n ≤ primeGap (n + 1)) b]
  let w := ⌊Real.log b / k⌋₊
  exact bound b (fun n => primeGap n + w < primeGap (n + 1))
    (fun n => primeGap (n + 1) + w < primeGap n)
    (fun n => primeGap n ≤ primeGap (n + 1))
    (by intro n h; dsimp at *; omega) (by intro n h; dsimp at *; omega)
    ε (by exact_mod_cast hb) hsmall hbal

end OMA.R_Erdos218_erdos_218_variants_ge_R1_H1_R1
