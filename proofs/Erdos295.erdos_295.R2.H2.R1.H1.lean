import OMAReductions.R_Erdos295_erdos_295_R2_H2_R1
import Mathlib

/-!
# Linear height for short Egyptian fraction sums

The original question is https://www.erdosproblems.com/295.
The centered comparison also appears in §1 of
https://itsdavis.com/solved-conjectures/results/erdos-295-unit-fraction-length/short-intervals/.
For comparison, Rolandjg's proof of R1.H1 following @mrmario2202 (note #575385)
uses the weaker shift by one. Here we use Mathlib's rational lower bound for
log(1+x) and induction on an arbitrary finite set. Erasing any single denominator
then certifies a linear upper bound for that denominator.
-/

open Finset Filter Erdos295

namespace ShortDen295

-- Credit: @eitanteperman (#343) and @jacklarmer for the Egyptian-fraction argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Erdos295.exists_k.lean#L3-L66 (via LTS Wiki)
-- SPDX-License-Identifier: Apache-2.0
-- The two helpers below adapt the accepted proof, restating its conclusion
-- explicitly so no upstream existence theorem is needed.
private lemma egypt (a : ℕ) : ∀ b K, 0 < K → a * K < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b K hK hab
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨∅, by simp⟩
    have := Nat.div_add_mod (b + a - 1) a
    have := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
    set d := (b + a - 1) / a
    have hKd : K < d := by by_contra! h; have := Nat.mul_le_mul_left a h; omega
    obtain ⟨S, hS, hs⟩ := ih (a * d - b) (by omega) (b * d) d (by omega)
      (Nat.mul_lt_mul_of_pos_right (by have := Nat.le_mul_of_pos_right a hK; omega) (by omega))
    refine ⟨insert d S, fun s h => (mem_insert.1 h).elim (· ▸ hKd) (hKd.trans <| hS s ·), ?_⟩
    rw [sum_insert fun h => lt_irrefl d (hS d h), hs, Nat.cast_sub (by omega)]
    have : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    push_cast; field_simp; ring

private lemma admissibleLength (N : ℕ) :
    {m : ℕ | ∃ a : Fin m → ℕ, (∀ i, N ≤ a i) ∧ StrictMono a ∧
      ∑ i, (1 / a i : ℝ) = 1}.Nonempty := by
  set M := max N 2
  let f : ℕ → ℚ := fun i => 1 / i
  let p (m : ℕ) := ∑ i ∈ Ico M (M + m), f i
  have hex : ∃ k, p k < 1 ∧ 1 ≤ p (k + 1) := by
    obtain ⟨m, hR⟩ := (Filter.tendsto_atTop.1
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => by positivity).1
        fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff M).1 h)) 1).exists
    have hm : 1 ≤ p m := (Rat.cast_le (K := ℝ)).1 <| by
      simpa [p, f, sum_Ico_eq_sum_range, add_comm] using hR
    clear hR
    induction m with
    | zero => norm_num [p] at hm
    | succ m ih => by_cases h : 1 ≤ p m; exact ih h; exact ⟨m, lt_of_not_ge h, hm⟩
  obtain ⟨k, hk, hk1⟩ := hex
  set r := 1 - p k; set a := r.num.toNat
  have ha : 0 < r.num := Rat.num_pos.2 (sub_pos.2 hk)
  have hr : (a : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le, Rat.num_div_den]
  have hle : a * (M + k) ≤ r.den := by
    have := sum_Ico_succ_top (by omega : M ≤ M + k) f
    have h1 : (a : ℚ) / r.den ≤ f (M + k) := by
      rw [hr]; dsimp [p, r] at *; rw [← add_assoc] at hk1; linarith
    rw [div_le_div_iff₀ (by exact_mod_cast r.den_pos) (by positivity), one_mul] at h1
    exact_mod_cast h1
  obtain ⟨S, hS, hsum⟩ := egypt a r.den (M + k - 1) (by omega)
    (by have := r.den_pos; rw [Nat.mul_sub_one]; omega)
  let e := (Ico M (M + k) ∪ S).orderIsoOfFin rfl
  refine ⟨_, fun i => e i, fun i => (mem_union.1 (e i).2).elim
    (fun h => (le_max_left N 2).trans (mem_Ico.1 h).1) (fun h => by have := hS _ h; dsimp; omega),
    e.strictMono, ?_⟩
  have hq : ∑ s ∈ Ico M (M + k) ∪ S, f s = 1 := by
    rw [sum_union (disjoint_left.2 fun s hs hs' => by
      have := (mem_Ico.1 hs).2; have := hS s hs'; omega), hsum, hr]; dsimp [p, r]; ring
  have hreal : ∑ s ∈ Ico M (M + k) ∪ S, (1 / s : ℝ) = 1 := by
    simpa [f] using congrArg (Rat.cast : ℚ → ℝ) hq
  exact (Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl).trans ((sum_coe_sort _ _).trans hreal)

/-- The minimum length is attained. Turning its strictly increasing list of
denominators into a finset preserves both the number of terms and their sum. -/
theorem minSet (N : ℕ) : ∃ S : Finset ℕ, S.card = k N ∧ (∀ y ∈ S, N ≤ y) ∧
    (∑ y ∈ S, 1 / (y : ℝ)) = 1 := by
  obtain ⟨a, ha, hmono, hsum⟩ : ∃ a : Fin (k N) → ℕ, (∀ i, N ≤ a i) ∧
      StrictMono a ∧ ∑ i, (1 / a i : ℝ) = 1 := Nat.sInf_mem (admissibleLength N)
  refine ⟨univ.image a, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hmono.injective, card_univ, Fintype.card_fin]
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ha i
  · rw [sum_image hmono.injective.injOn]
    exact hsum

/-- The logarithm increment over the unit interval centered at x covers 1/x. -/
private lemma centered (x : ℝ) (hx : 1 ≤ x) :
    1 / x ≤ Real.log (x + 1/2) - Real.log (x - 1/2) := by
  have hm : 0 < x - 1/2 := by linarith
  have hp : 0 < x + 1/2 := by linarith
  have hz : 0 < x := by linarith
  let z := 1 / (x - 1/2)
  have hz' : 0 < z := by unfold z; positivity
  have hprod : z * (x - 1/2) = 1 := div_mul_cancel₀ _ hm.ne'
  calc
    _ = 2*z/(z+2) := by
      rw [div_eq_div_iff hz.ne' (by positivity : z+2 ≠ 0)]
      linarith only [hprod]
    _ ≤ Real.log (1+z) := Real.le_log_one_add_of_nonneg hz'.le
    _ = _ := by
      rw [← Real.log_div hp.ne' hm.ne']
      congr 1
      rw [eq_div_iff hm.ne']
      linarith only [hprod]

private lemma centeredSum (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hmin : ∀ y ∈ S, N ≤ y) :
    (∑ y ∈ S, 1 / (y : ℝ)) ≤
      Real.log ((N : ℝ) + S.card - 1/2) - Real.log (N - 1/2 : ℝ) := by
  induction S using Finset.strongInductionOn generalizing N with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    let y := S.min' h
    have hy : y ∈ S := S.min'_mem h
    have h' (x) (hx : x ∈ S.erase y) : N+1 ≤ x := by
      obtain ⟨hxy, hxS⟩ := mem_erase.mp hx
      have h_yx : y ≤ x := S.min'_le x hxS
      have h_Ny := hmin y hy
      omega
    have tail := ih _ (erase_ssubset hy) (N+1) (by omega) h'
    have hc : ((S.erase y).card : ℝ) + 1 = S.card := by
      exact_mod_cast Finset.card_erase_add_one hy
    rw [Nat.cast_add, Nat.cast_one, show (N : ℝ)+1+(S.erase y).card-1/2 =
      (N : ℝ)+S.card-1/2 by linarith, show (N : ℝ)+1-1/2=N+1/2 by ring] at tail
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hfirst := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < N)
      (show (N : ℝ) ≤ y by exact_mod_cast hmin y hy)
    rw [← Finset.sum_erase_add _ _ hy]
    linarith only [tail, hfirst, centered N hNr]

/-- A short block of k−1 terms leaves a gap of at least 1/(48N). -/
private lemma logGap (n j : ℝ) (hn : 1 ≤ n) (hj : 0 ≤ j)
    (hlen : j+1 ≤ (Real.exp 1-1)*n+1/16) :
    Real.log (n+j-1/2) - Real.log (n-1/2) ≤ 1 - 1/(48*n) := by
  have he : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < n-1/2 := by linarith
  have hnp : 0 < n := by linarith
  have hp : 0 < n+j-1/2 := by linarith
  let u := Real.exp 1*(n-1/2)
  have hu : 0 < u := by unfold u; positivity
  have hdist : 1/16 ≤ u - (n+j-1/2) := by dsimp [u]; linarith
  have hub : u ≤ 3*n := by
    dsimp only [u]
    nlinarith [Real.exp_pos 1]
  have hgap : 1/(48*n) ≤ (u - (n+j-1/2))/u := by
    rw [div_le_div_iff₀ (by positivity) hu]
    nlinarith [mul_le_mul_of_nonneg_left hdist hnp.le]
  have ht := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne', show Real.log u = 1 + Real.log (n-1/2) by
    dsimp only [u]; rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]] at ht
  rw [sub_div, div_self hu.ne'] at hgap
  linarith only [ht,hgap]

theorem linearHeight {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ)
    (hmin : ∀ x ∈ S, N ≤ x) (hsum : (∑ x ∈ S, 1/(x : ℝ)) = 1)
    (hlen : (S.card : ℝ) ≤ (Real.exp 1-1)*N+1/16) :
    ∀ y ∈ S, y ≤ 48*N := by
  intro y hy
  have hsub := centeredSum (S.erase y) N hN (fun x hx => hmin x (mem_of_mem_erase hx))
  have hc : ((S.erase y).card : ℝ) + 1 = S.card := by
    exact_mod_cast Finset.card_erase_add_one hy
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hgap := logGap N (S.erase y).card hNr (by positivity) (hc.le.trans hlen)
  rw [← Finset.sum_erase_add _ _ hy] at hsum
  have hy' : (1 : ℝ) ≤ y := hNr.trans (by exact_mod_cast hmin y hy)
  have hrec : 1/(48*(N : ℝ)) ≤ 1/(y : ℝ) := by linarith only [hsub,hgap,hsum]
  rw [div_le_div_iff₀ (by positivity) (by linarith : (0 : ℝ) < y), one_mul, one_mul] at hrec
  exact_mod_cast hrec

end ShortDen295

-- Step Erdos295.erdos_295.R2.H2.R1.H1: hypothesis H1 of reduction Erdos295.erdos_295.R2.H2.R1
-- Credit: @mattdax
theorem OMA.solution : OMA.R_Erdos295_erdos_295_R2_H2_R1.H1 := by
  intro C hC
  refine ⟨0, ?_⟩
  intro δ hδ
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < δ/144 by positivity))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hcast.eventually (eventually_ge_atTop A)]
    with N hN hNA
  intro hshort
  obtain ⟨S, heq, hmin, hsum⟩ := ShortDen295.minSet N
  have hlen : (S.card : ℝ) ≤ (Real.exp 1-1)*N + 1/16 := by
    rw [heq]
    linarith
  have hupper := ShortDen295.linearHeight hN S hmin hsum hlen
  refine ⟨48*N, S, by omega, fun y hy => ⟨hmin y hy, hupper y hy⟩, hsum, by simp [heq], ?_⟩
  change A ≤ (N : ℝ) at hNA
  have ha := hA (144*(N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 144*(N : ℝ))] at ha
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (3 : ℝ)*48=144 by norm_num]
  linarith only [(le_abs_self _).trans ha]
