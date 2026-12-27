import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Reindex the far-pair moment by the two moduli and the two points of the second interval.
The Chinese remainder theorem gives one residue class for the first interval.
The reduction separates its interval count error from the comparison of the uniform count
with the mixed hit and mean term.

The nonzero frequency estimate is related to Lichtman, arXiv 2211.09641, Lemmas 8.1 and 8.2.
For the main term comparison, see Maynard, arXiv 2006.06572, Lemmas 14.2 and 14.3.
-/

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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

private theorem siegel_mono {x : ℝ} {B B' A A' N N' : ℕ} {β : ℕ → ℝ}
    (hx : 1 ≤ log x) (hB : B ≤ B') (hA : A ≤ A')
    (hsw : siegelBound x B' A' N N' β) : siegelBound x B A N N' β := by
  intro d r k hd hdB hr hk hkx
  apply (hsw d r k hd (hdB.trans (pow_le_pow_right₀ hx hB)) hr hk hkx).trans
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) _) (pow_le_pow_right₀ hx hA)
private noncomputable def gapLimit (A : ℕ) (x : ℝ) (N' : ℕ) : ℕ :=
  ⌊(N' : ℝ) / (x ^ (293 / 625 : ℝ) * log x ^ (65535 + 2 * A + 8))⌋₊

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

private def inverseResidue (b q : ℕ) : ℕ := ((b : ZMod q)⁻¹).val

private theorem inverse_modEq {b q : ℕ} (hb : b.Coprime q) :
    inverseResidue b q * b ≡ 1 [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul, Nat.cast_one, inverseResidue] using ZMod.val_inv_mul hb

private theorem inverse_iff {a b q : ℕ} (hb : b.Coprime q) :
    a * b ≡ 1 [MOD q] ↔ a ≡ inverseResidue b q [MOD q] := by
  constructor
  · intro h
    exact (h.trans (inverse_modEq hb).symm).cancel_right_of_coprime hb.symm
  · intro h
    exact (h.mul_right b).trans (inverse_modEq hb)

private def compatible (q r b c : ℕ) : Prop :=
  b.Coprime q ∧ c.Coprime r ∧ b ≡ c [MOD q.gcd r]

private theorem inverse_compatible {q r b c : ℕ} (h : compatible q r b c) :
    inverseResidue b q ≡ inverseResidue c r [MOD q.gcd r] := by
  obtain ⟨hb, hc, hbc⟩ := h
  have h₁ := (inverse_modEq hb).of_dvd (Nat.gcd_dvd_left q r)
  have h₂ := (inverse_modEq hc).of_dvd (Nat.gcd_dvd_right q r)
  have hh := (hbc.mul_left (inverseResidue c r)).trans h₂
  exact (h₁.trans hh.symm).cancel_right_of_coprime
    (hb.coprime_dvd_right (Nat.gcd_dvd_left q r)).symm

private noncomputable def pairCount (K : Finset ℕ) (q r b c : ℕ) : ℕ :=
  if h : compatible q r b c then
    (K.filter fun a => a ≡ (Nat.chineseRemainder' (inverse_compatible h) : ℕ)
      [MOD q.lcm r]).card
  else 0

private theorem pairCount_eq (K : Finset ℕ) (q r b c : ℕ) :
    pairCount K q r b c =
      (K.filter fun a => a * b ≡ 1 [MOD q] ∧ a * c ≡ 1 [MOD r]).card := by
  classical
  unfold pairCount
  split_ifs with h
  · congr 1
    ext a
    simp only [mem_filter, and_congr_right_iff]
    intro ha
    rw [inverse_iff h.1, inverse_iff h.2.1]
    let z := Nat.chineseRemainder' (inverse_compatible h)
    change a ≡ (z : ℕ) [MOD q.lcm r] ↔
      a ≡ inverseResidue b q [MOD q] ∧ a ≡ inverseResidue c r [MOD r]
    exact ⟨fun ha => ⟨(ha.of_dvd (Nat.dvd_lcm_left q r)).trans z.prop.1,
      (ha.of_dvd (Nat.dvd_lcm_right q r)).trans z.prop.2⟩,
      fun ha => Nat.mod_lcm (ha.1.trans z.prop.1.symm) (ha.2.trans z.prop.2.symm)⟩
  · symm
    rw [card_eq_zero, filter_eq_empty_iff]
    intro a ha hp
    have hb : b.Coprime q := Nat.coprime_of_mul_modEq_one a (mul_comm a b ▸ hp.1)
    have hc : c.Coprime r := Nat.coprime_of_mul_modEq_one a (mul_comm a c ▸ hp.2)
    have h₁ := hp.1.of_dvd (Nat.gcd_dvd_left q r)
    have h₂ := hp.2.of_dvd (Nat.gcd_dvd_right q r)
    have hg := Nat.coprime_of_mul_modEq_one b h₁
    exact h ⟨hb, hc, (h₁.trans h₂.symm).cancel_left_of_coprime hg.symm⟩

theorem pairCount_floor (M M' q r b c : ℕ) (h : compatible q r b c)
    (hl : 0 < q.lcm r) :
    let z : ℕ := Nat.chineseRemainder' (inverse_compatible h)
    (pairCount (Ioc M M') q r b c : ℤ) =
      max (⌊((M' : ℚ) - (z : ℚ)) / (q.lcm r : ℚ)⌋ -
        ⌊((M : ℚ) - (z : ℚ)) / (q.lcm r : ℚ)⌋) 0 := by
  dsimp only
  rw [pairCount, dif_pos h, ← card_map (Nat.castEmbedding : ℕ ↪ ℤ), Nat.Ioc_filter_modEq_cast]
  simpa only [Int.cast_natCast, Int.cast_sub] using
    Int.Ioc_filter_modEq_card (M : ℤ) (M' : ℤ) (show (0 : ℤ) < (q.lcm r : ℤ) by exact_mod_cast hl)
      ((Nat.chineseRemainder' (inverse_compatible h) : ℕ) : ℤ)

private noncomputable def uniformCount (K : Finset ℕ) (q r b c : ℕ) : ℝ :=
  if compatible q r b c then (K.card : ℝ) / (q.lcm r : ℝ) else 0

theorem pairCount_error_lt_one (M M' q r b c : ℕ) (hM : M ≤ M')
    (hl : 0 < q.lcm r) :
    |(pairCount (Ioc M M') q r b c : ℝ) - uniformCount (Ioc M M') q r b c| < 1 := by
  classical
  by_cases hc : compatible q r b c
  · let z : ℕ := Nat.chineseRemainder' (inverse_compatible hc)
    let x : ℚ := ((M : ℚ) - (z : ℚ)) / (q.lcm r : ℚ)
    let y : ℚ := ((M' : ℚ) - (z : ℚ)) / (q.lcm r : ℚ)
    have hxy : x ≤ y := div_le_div_of_nonneg_right
      (sub_le_sub_right (by exact_mod_cast hM) _) (by positivity)
    have hfloor := Int.floor_mono hxy
    have hcount := pairCount_floor M M' q r b c hc hl
    change (pairCount (Ioc M M') q r b c : ℤ) = max (⌊y⌋ - ⌊x⌋) 0 at hcount
    rw [max_eq_left (sub_nonneg.mpr hfloor)] at hcount
    have hcast : (pairCount (Ioc M M') q r b c : ℚ) = (⌊y⌋ : ℚ) - (⌊x⌋ : ℚ) := by
      exact_mod_cast hcount
    have hyx : y - x = ((Ioc M M').card : ℚ) / (q.lcm r : ℚ) := by
      rw [Nat.card_Ioc, Nat.cast_sub hM]
      dsimp only [x, y]
      ring
    have hq : |(pairCount (Ioc M M') q r b c : ℚ) -
        ((Ioc M M').card : ℚ) / (q.lcm r : ℚ)| < 1 := by
      rw [hcast, ← hyx, abs_lt]
      constructor <;> linarith only [Int.floor_le x, Int.floor_le y,
        Int.lt_floor_add_one x, Int.lt_floor_add_one y]
    rw [uniformCount, if_pos hc]
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).2 hq
  · simp [pairCount, uniformCount, hc]

private theorem residue_error_fourier (K : Finset ℕ) (l z : ℕ) [NeZero l] :
    ((K.filter (fun a => a ≡ z [MOD l])).card : ℂ) - (K.card : ℂ) / (l : ℂ) =
      (∑ t ∈ (univ : Finset (ZMod l)).erase 0, ∑ a ∈ K,
        ZMod.stdAddChar (t * ((a : ZMod l) - (z : ZMod l)))) / (l : ℂ) := by
  classical
  let F (t : ZMod l) := ∑ a ∈ K, ZMod.stdAddChar (t * ((a : ZMod l) - (z : ZMod l)))
  have hF : (∑ t, F t) = (l : ℂ) * ((K.filter (fun a => a ≡ z [MOD l])).card : ℂ) := by
    unfold F
    rw [sum_comm, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ≡ z [MOD l]
    · have hz := (ZMod.natCast_eq_natCast_iff a z l).mpr h
      simp [h, hz, ZMod.card, nsmul_eq_mul]
    · have hn : (a : ZMod l) - (z : ZMod l) ≠ 0 := by
        exact fun hz => h ((ZMod.natCast_eq_natCast_iff a z l).mp (sub_eq_zero.mp hz))
      have hsum := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar l hn)
      simpa only [AddChar.mulShift_apply, mul_comm (a := (a : ZMod l) - (z : ZMod l)),
        if_neg h, mul_zero] using hsum
  have hzero : F 0 = (K.card : ℂ) := by
    simp [F, nsmul_eq_mul]
  have hsplit := (univ : Finset (ZMod l)).sum_erase_add F (mem_univ 0)
  rw [hzero, hF] at hsplit
  have hn : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  change _ = (∑ t ∈ (univ : Finset (ZMod l)).erase 0, F t) / (l : ℂ)
  apply (eq_div_iff hn).2
  rw [sub_mul, div_mul_cancel₀ _ hn, mul_comm (_ : ℂ) (l : ℂ)]
  exact (eq_sub_of_add_eq hsplit).symm

theorem pairCount_error_fourier (K : Finset ℕ) (q r b c : ℕ)
    [NeZero (q.lcm r)] (h : compatible q r b c) :
    let z : ℕ := Nat.chineseRemainder' (inverse_compatible h)
    (pairCount K q r b c : ℂ) - ((uniformCount K q r b c : ℝ) : ℂ) =
      (∑ t ∈ (univ : Finset (ZMod (q.lcm r))).erase 0, ∑ a ∈ K,
        ZMod.stdAddChar (t * ((a : ZMod (q.lcm r)) - (z : ZMod (q.lcm r))))) /
          (q.lcm r : ℂ) := by
  dsimp only
  rw [pairCount, dif_pos h, uniformCount, if_pos h]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
    residue_error_fourier K (q.lcm r) (Nat.chineseRemainder' (inverse_compatible h))

private noncomputable def unitWeight (q : ℕ) (β : ℕ → ℝ) (b : ℕ) : ℝ :=
  if b.Coprime q then β b else 0

theorem uniformCount_sum_residues (K J : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ)
    (hg : 0 < q.gcd r) :
    (∑ b ∈ J, ∑ c ∈ J, β b * β c * uniformCount K q r b c) =
      ((K.card : ℝ) / (q.lcm r : ℝ)) *
        ∑ i ∈ range (q.gcd r),
          (∑ b ∈ J.filter (fun b => b % q.gcd r = i), unitWeight q β b) *
          (∑ c ∈ J.filter (fun c => c % q.gcd r = i), unitWeight r β c) := by
  classical
  let g := q.gcd r
  let W (b : ℕ) := unitWeight q β b *
      ∑ c ∈ J.filter (fun c => c % g = b % g), unitWeight r β c
  calc
    _ = ((K.card : ℝ) / (q.lcm r : ℝ)) * ∑ b ∈ J, W b := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [W]
      rw [mul_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun c _ => ?_
      have hu : b ≡ c [MOD q.gcd r] ↔ b % g = c % g := Iff.rfl
      simp only [uniformCount, compatible, hu]
      simp only [show (c % g = b % g) ↔ (b % g = c % g) from eq_comm]
      by_cases hm : b % g = c % g
      · rw [if_pos hm]
        by_cases hb : b.Coprime q
        · by_cases hc : c.Coprime r
          · simp only [if_pos (And.intro hb (And.intro hc hm)), unitWeight, if_pos hb, if_pos hc]
            ring
          · simp only [if_neg (fun (h : b.Coprime q ∧ c.Coprime r ∧ b % g = c % g) => hc h.2.1), unitWeight, if_neg hc, mul_zero]
        · simp only [if_neg (fun (h : b.Coprime q ∧ c.Coprime r ∧ b % g = c % g) => hb h.1), unitWeight, if_neg hb, zero_mul, mul_zero]
      · simp only [if_neg hm, if_neg (fun (h : b.Coprime q ∧ c.Coprime r ∧ b % g = c % g) => hm h.2.2), mul_zero]
    _ = _ := by
      congr 1
      rw [← sum_fiberwise_of_maps_to (g := fun b => b % g)
        (t := range g) (fun b _ => mem_range.2 (Nat.mod_lt b hg)) W]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun b hb => ?_
      unfold W
      rw [(mem_filter.mp hb).2]

private noncomputable def switched (count : ℕ → ℕ → ℕ → ℕ → ℝ)
    (L : ℕ) (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) : ℝ :=
  let G := box.image largeFactor
  (K.card : ℝ) * ((G.card : ℝ) * ∑ m ∈ G, ∑ b ∈ J, ∑ c ∈ J,
    if farPair L m b c then
      ∑ u ∈ box.filter (fun u => largeFactor u = m),
        ∑ v ∈ box.filter (fun v => largeFactor v = m),
          β b * β c * count (modulus u) (modulus v) b c
    else 0)

private noncomputable def exactFar (L : ℕ) (box : Finset Quad) (K J : Finset ℕ)
    (β : ℕ → ℝ) : ℝ :=
  switched (fun q r b c => (pairCount K q r b c : ℝ)) L box K J β

private noncomputable def uniformFar (L : ℕ) (box : Finset Quad) (K J : Finset ℕ)
    (β : ℕ → ℝ) : ℝ :=
  switched (uniformCount K) L box K J β

private theorem weightedHit_eq (box : Finset Quad) (β : ℕ → ℝ) (a m b : ℕ) :
    weightedHit box β a m b = ∑ u ∈ box.filter (fun u => largeFactor u = m),
      if a * b ≡ 1 [MOD modulus u] then β b else 0 := by
  classical
  rw [weightedHit, hitCount, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : largeFactor u = m <;> by_cases hu : a * b ≡ 1 [MOD modulus u] <;>
    simp [h, hu]

private theorem exactFar_eq (L : ℕ) (box : Finset Quad) (K J : Finset ℕ) (β : ℕ → ℝ) :
    pairMoment (farPair L) box K J β = exactFar L box K J β := by
  classical
  simp only [pairMoment, exactFar, switched]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : farPair L m b c
  · simp only [h, if_true, weightedHit_eq]
    simp_rw [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [pairCount_eq, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases hb : a * b ≡ 1 [MOD modulus u] <;>
      by_cases hc : a * c ≡ 1 [MOD modulus v] <;> simp [hb, hc]
  · simp [h]

-- Error from replacing each CRT residue count by interval length divided by the modulus.
def H1 : Prop := ∀ A : ℕ, Bound (fun x N' box K J β =>
  exactFar (gapLimit A x N') box K J β - uniformFar (gapLimit A x N') box K J β) (A + 1)

-- Compare the resulting uniform counts with the mixed hit and mean term.
def H2 : Prop := ∀ A : ℕ, Bound (fun x N' box K J β =>
  uniformFar (gapLimit A x N') box K J β -
    groupedMoment (fun h p => h * p) box K J β) (A + 1)

section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hn hf A r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
    ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough
  obtain ⟨B₁, D₁, hv₁⟩ :=
    hn A r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
      ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough
  obtain ⟨B₂, D₂, hv₂⟩ :=
    hf A r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂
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
  change pairMoment (farPair (gapLimit A x N')) box (Ioc M M') (Ioc N N') β -
    groupedMoment (fun h p => h * p) box (Ioc M M') (Ioc N N') β ≤ _
  rw [exactFar_eq]
  have hscale : 2 * (x / log x ^ (A + 1)) ^ 2 ≤ (x / log x ^ A) ^ 2 := by
    have hdiv : x / log x ^ (A + 1) = (x / log x ^ A) / log x := by
      rw [pow_succ, div_div]
    rw [hdiv, div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hl, sq_nonneg (log x - 2)] :
      (2 : ℝ) ≤ log x ^ 2) (sq_nonneg (x / log x ^ A)) |>.trans_eq (mul_comm _ _)
  linarith only [hh₁, hh₂, hscale]

end

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
