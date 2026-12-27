import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1


private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def smoothSlice (x a b α : ℝ) : Finset ℕ :=
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter
    (fun n => (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁)

private noncomputable def moduli (x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ) (rough : Bool) : Finset Quad :=
  let I := smoothSlice x
  let Im0 := I m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))


private def siegelBound (x : ℝ) (B A' N N' : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
  |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
  ((1 : ℝ) / (Nat.totient d : ℝ)) *
  (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
  (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A'

private noncomputable def baseline (n q : ℕ) : ℝ :=
  if n.Coprime q then 1 / (q.totient : ℝ) else 0

private def largeFactor (u : Quad) : ℕ := u.2.2.2

private noncomputable def row (box : Finset Quad) (J : Finset ℕ)
    (β : ℕ → ℝ) (F : ℕ → Quad → ℝ) (a : ℕ) : ℝ :=
  ∑ u ∈ box, ∑ b ∈ J, β b * F (a * b) u

private noncomputable def hit (n : ℕ) (u : Quad) : ℝ :=
  if n ≡ 1 [MOD modulus u] then 1 else 0

private noncomputable def mean (n : ℕ) (u : Quad) : ℝ :=
  baseline n (modulus u)

private noncomputable def groupedMoment (f : ℝ → ℝ → ℝ)
    (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * ((G.card : ℝ) *
    ∑ a ∈ K, ∑ m ∈ G,
      let fibre := box.filter (fun u => largeFactor u = m)
      f (row fibre J β hit a) (row fibre J β mean a))

private noncomputable def hitCount (box : Finset Quad) (n m : ℕ) : ℕ :=
  (box.filter fun u => n ≡ 1 [MOD modulus u] ∧ largeFactor u = m).card

private noncomputable def repeatedHits (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * (G.card : ℝ) * ∑ a ∈ K, ∑ b ∈ J,
    β b ^ 2 * ∑ m ∈ G, (hitCount box (a * b) m : ℝ) ^ 2

private def MomentBound (F : Finset Quad → Finset ℕ → Finset ℕ → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, ∀ᶠ x : ℝ in atTop,
      let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
      ∀ (M M' N N' : ℕ) (β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) →
        ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ b ∈ Ioc N N', |β b| ≤ 1) → siegelBound x B A' N N' β →
        F box (Ioc M M') (Ioc N N') β ≤ (x / log x ^ A) ^ 2

private theorem siegel_mono {x : ℝ} {B B' A A' N N' : ℕ} {β : ℕ → ℝ}
    (hx : 1 ≤ log x) (hB : B ≤ B') (hA : A ≤ A')
    (hsw : siegelBound x B' A' N N' β) : siegelBound x B A N N' β := by
  intro d r k hd hdB hr hk hkx
  apply (hsw d r k hd (hdB.trans (pow_le_pow_right₀ hx hB)) hr hk hkx).trans
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) (pow_le_pow_right₀ hx hA)
private noncomputable def gapLimit (A : ℕ) (x : ℝ) (N' : ℕ) : ℕ :=
  ⌊(N' : ℝ) / (x ^ (293 / 625 : ℝ) * log x ^ (65535 + 2 * A + 8))⌋₊

private def closePair (L m b c : ℕ) : Prop :=
  b ≠ c ∧ b ≡ c [MOD m] ∧ Nat.dist b c ≤ m * L

private def farPair (L m b c : ℕ) : Prop :=
  b ≠ c ∧ b ≡ c [MOD m] ∧ m * L < Nat.dist b c

private noncomputable def weightedHit (box : Finset Quad) (β : ℕ → ℝ) (a m b : ℕ) : ℝ :=
  β b * (hitCount box (a * b) m : ℝ)

private noncomputable def pairMoment (P : ℕ → ℕ → ℕ → Prop)
    (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * ((G.card : ℝ) *
    ∑ a ∈ K, ∑ m ∈ G, ∑ b ∈ J, ∑ c ∈ J,
      if P m b c then weightedHit box β a m b * weightedHit box β a m c else 0)

private def Bound (F : ℝ → ℕ → Finset Quad → Finset ℕ → Finset ℕ → (ℕ → ℝ) → ℝ)
    (A : ℕ) : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool), ∃ B A' : ℕ, ∀ᶠ x : ℝ in atTop,
      let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
      ∀ (M M' N N' : ℕ) (β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) →
        ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ b ∈ Ioc N N', |β b| ≤ 1) → siegelBound x B A' N N' β →
        F x N' box (Ioc M M') (Ioc N N') β ≤ (x / log x ^ A) ^ 2

private theorem hit_row (box : Finset Quad) (J : Finset ℕ) (β : ℕ → ℝ) (a m : ℕ) :
    row (box.filter (fun u => largeFactor u = m)) J β hit a =
      ∑ b ∈ J, weightedHit box β a m b := by
  unfold row
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [weightedHit, hitCount, card_eq_sum_ones, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_one]
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : largeFactor u = m <;> by_cases hh : a * b ≡ 1 [MOD modulus u] <;>
    simp [hit, hm, hh]

private theorem hit_modEq {box : Finset Quad} {β : ℕ → ℝ} {a m b : ℕ}
    (h : weightedHit box β a m b ≠ 0) : a * b ≡ 1 [MOD m] := by
  have hc : 0 < hitCount box (a * b) m := by
    by_contra! he
    have hz : hitCount box (a * b) m = 0 := by omega
    exact h (by simp [weightedHit, hz])
  obtain ⟨u, hu⟩ := card_pos.mp hc
  have hu' := (mem_filter.mp hu).2
  have hd : m ∣ modulus u := by
    rw [← hu'.2]
    exact dvd_mul_left _ _
  exact hu'.1.of_dvd hd

private theorem hit_pair_zero (box : Finset Quad) (β : ℕ → ℝ) (a m b c : ℕ)
    (h : ¬ b ≡ c [MOD m]) :
    weightedHit box β a m b * weightedHit box β a m c = 0 := by
  by_contra hp
  have hb := hit_modEq (fun hb => hp (mul_eq_zero.mpr (Or.inl hb)))
  have hc := hit_modEq (fun hc => hp (mul_eq_zero.mpr (Or.inr hc)))
  exact h ((hb.trans hc.symm).cancel_left_of_coprime (Nat.coprime_of_mul_modEq_one b hb).symm)

private theorem pair_split (L : ℕ) (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) :
    groupedMoment (fun h p => h * (h - p)) box K J β - repeatedHits box K J β =
      pairMoment (closePair L) box K J β +
        (pairMoment (farPair L) box K J β -
          groupedMoment (fun h p => h * p) box K J β) := by
  let G := box.image largeFactor
  let f := weightedHit box β
  have hpair (a m : ℕ) :
      (∑ b ∈ J, f a m b) ^ 2 =
        (∑ b ∈ J, (f a m b) ^ 2) +
        (∑ b ∈ J, ∑ c ∈ J, if closePair L m b c then f a m b * f a m c else 0) +
        (∑ b ∈ J, ∑ c ∈ J, if farPair L m b c then f a m b * f a m c else 0) := by
    rw [pow_two, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hd : (∑ c ∈ J, if c = b then f a m b * f a m c else 0) = f a m b ^ 2 := by
      simp [hb, pow_two]
    rw [mul_sum, ← hd, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases he : c = b
    · subst c
      simp [closePair, farPair]
    · have hne : b ≠ c := Ne.symm he
      by_cases hs : b ≡ c [MOD m]
      · by_cases hp : Nat.dist b c ≤ m * L
        · simp [closePair, farPair, he, hne, hs, hp, not_lt_of_ge hp]
        · simp [closePair, farPair, he, hne, hs, hp, lt_of_not_ge hp]
      · have hz := hit_pair_zero box β a m b c hs
        simp [closePair, farPair, he, hs, f, hz]
  have hrep : repeatedHits box K J β =
      (K.card : ℝ) * ((G.card : ℝ) * ∑ a ∈ K, ∑ m ∈ G, ∑ b ∈ J, (f a m b) ^ 2) := by
    unfold repeatedHits
    rw [mul_assoc]
    congr 2
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp only [weightedHit, f, G, mul_pow, mul_sum]
  rw [hrep]
  simp only [groupedMoment, pairMoment, ← mul_sub, ← mul_add,
    ← sum_sub_distrib, ← sum_add_distrib, G]
  congr 2
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => ?_
  rw [hit_row]
  change (∑ b ∈ J, f a m b) * _ - _ = _
  nlinarith only [hpair a m]

-- Each residue class contributes at most twice the gap limit in close neighbors.
def H1 : Prop :=
  ∀ A : ℕ, Bound (fun x N' => pairMoment (closePair (gapLimit A x N'))) A

-- The far-pair moment retains the mixed hit-mean term for cancellation.
def H2 : Prop := ∀ A : ℕ, Bound (fun x N' box K J β =>
  pairMoment (farPair (gapLimit A x N')) box K J β -
    groupedMoment (fun h p => h * p) box K J β) A

section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hn hf
  change MomentBound (fun box K J β =>
    groupedMoment (fun h p => h * (h - p)) box K J β - repeatedHits box K J β)
  intro r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
    ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough A
  obtain ⟨B₁, D₁, hv₁⟩ :=
    hn (A + 1) r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
      ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough
  obtain ⟨B₂, D₂, hv₂⟩ :=
    hf (A + 1) r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
      ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough
  refine ⟨max B₁ B₂, max D₁ D₂, ?_⟩
  filter_upwards [hv₁, hv₂, tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1 : ℝ)] with x h₁ h₂ hl hx
  dsimp only
  intro M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hlo hhi hβ hsw
  have hlog : 1 ≤ log x := by linarith
  have hpos : 0 < log x := by linarith
  have hprodlo : x / log x ^ (A + 1 + 20) < ((M' * N' : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hpos _)
      (pow_le_pow_right₀ hlog (by omega))).trans_lt hlo
  have hh₁ := h₁ M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hhi hβ
    (siegel_mono hlog (le_max_left B₁ B₂) (le_max_left D₁ D₂) hsw)
  have hh₂ := h₂ M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hhi hβ
    (siegel_mono hlog (le_max_right B₁ B₂) (le_max_right D₁ D₂) hsw)
  let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
  change groupedMoment (fun h p => h * (h - p)) box (Ioc M M') (Ioc N N') β -
    repeatedHits box (Ioc M M') (Ioc N N') β ≤ _
  rw [pair_split (gapLimit (A + 1) x N')]
  have hscale : 2 * (x / log x ^ (A + 1)) ^ 2 ≤ (x / log x ^ A) ^ 2 := by
    have hdiv : x / log x ^ (A + 1) = (x / log x ^ A) / log x := by
      rw [pow_succ, div_div]
    rw [hdiv, div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hl, sq_nonneg (log x - 2)] :
      (2 : ℝ) ≤ log x ^ 2) (sq_nonneg (x / log x ^ A)) |>.trans_eq (mul_comm _ _)
  linarith only [hh₁, hh₂, hscale]

end

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
