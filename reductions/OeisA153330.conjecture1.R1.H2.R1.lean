import OMAReductions.R_OeisA153330_conjecture1_R1

/-!
# Propagating termination through adjacent dyadic intervals

Count pairs in consecutive intervals whose forward orbits are disjoint, allowing
different iteration times. A terminating start in the first interval and a
nonterminating start in the second always contribute such a pair. Thus once a
fixed fraction of one interval terminates, a small pair count forces almost the
whole next interval to terminate. This renews the same lower bound for the next
step. The initial positive fraction is needed only on an unbounded subsequence.
-/

namespace OMA.R_OeisA153330_conjecture1_R1_H2_R1

open Finset Filter OeisA153330
open scoped Classical

private def hits (x : ℕ) : Prop := ∃ i : ℕ, collatzStep^[i] x = 1

private def block (k : ℕ) : Finset ℕ := Ioc (2^k) (2^(k+1))

private noncomputable def good (k : ℕ) := ((block k).filter hits).card

private noncomputable def bad (k : ℕ) := ((block k).filter fun x => ¬ hits x).card

private noncomputable def total (n : ℕ) := ((Icc 1 n).filter fun x => ¬ hits x).card

private lemma forward {x : ℕ} (h : hits x) : hits (collatzStep x) := by
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero =>
    change x = 1 at hi
    subst x
    exact ⟨2, by decide⟩
  | succ i => exact ⟨i, by rwa [Function.iterate_succ_apply] at hi⟩

private lemma transfer {x y i j : ℕ} (hx : hits x)
    (h : collatzStep^[i] x = collatzStep^[j] y) : hits y := by
  have step : ∀ t : ℕ, hits (collatzStep^[t] x) := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih => rw [Function.iterate_succ_apply']; exact forward ih
  have hi := step i
  rw [h] at hi
  obtain ⟨u, hu⟩ := hi
  exact ⟨u + j, by rwa [Function.iterate_add_apply]⟩

private lemma partition (k : ℕ) : good k + bad k = 2^k := by
  unfold good bad
  rw [card_filter_add_card_filter_not, block, Nat.card_Ioc, pow_succ]
  omega

/-- Disjoint forward orbits have vanishing frequency across adjacent dyadic intervals. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    A * ((Ioc (2^k) (2^(k+1)) ×ˢ Ioc (2^(k+1)) (2^(k+2)) : Finset (ℕ × ℕ)).filter
      fun p => ¬ ∃ i j : ℕ, collatzStep^[i] p.1 = collatzStep^[j] p.2).card ≤ (2^k)^2

/-- The inverse orbit of one occupies a fixed positive fraction of arbitrarily late intervals. -/
def H2 : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧ ∀ K : ℕ, ∃ k ≥ K,
    2^k ≤ D * ((Ioc (2^k) (2^(k+1)) : Finset ℕ).filter
      fun x => ∃ i : ℕ, collatzStep^[i] x = 1).card

lemma mixed (h : H1) (A : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, A * (good k * bad (k+1)) ≤ (2^k)^2 := by
  obtain ⟨K, hK⟩ := h A
  refine ⟨K, fun k hk => le_trans (Nat.mul_le_mul_left A ?_) (hK k hk)⟩
  unfold good bad
  rw [← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  obtain ⟨hs, ht⟩ := mem_filter.mp hx
  obtain ⟨hu, hv⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hs, hu⟩, ?_⟩
  rintro ⟨i, j, heq⟩
  exact hv (transfer ht heq)

/-- A positive proportion at one scale is enough to start the induction. -/
private lemma tail_bound (h : H1) (seed : H2) (L : ℕ) (hL : 2 ≤ L) :
    ∃ K : ℕ, ∀ k ≥ K, L * bad k ≤ 2^k := by
  obtain ⟨D, hD, freq⟩ := seed
  obtain ⟨N, hn⟩ := mixed h (D * L)
  obtain ⟨s, hs, start⟩ := freq N
  have step (k : ℕ) (hk : N ≤ k) (hg : 2^k ≤ D * good k) :
      L * bad (k+1) ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
    calc
      2^k * (L * bad (k+1)) ≤ D * good k * (L * bad (k+1)) := Nat.mul_le_mul_right _ hg
      _ = D * L * (good k * bad (k+1)) := by ring
      _ ≤ (2^k)^2 := hn k hk
      _ = 2^k * 2^k := sq _
  have sustain : ∀ k ≥ s, 2^k ≤ D * good k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact start
    | succ k hk ih =>
      have hb := step k (hs.trans hk) ih
      have hp := partition (k+1)
      rw [pow_succ] at hp ⊢
      have h₁ := Nat.mul_le_mul_right (bad (k+1)) hL
      have h₂ := Nat.mul_le_mul_right (good (k+1)) hD
      omega
  refine ⟨s+1, ?_⟩
  rintro (_ | k) hk
  · omega
  · have hb := step k (by omega) (sustain k (by omega))
    rw [pow_succ]
    omega

private lemma total_step (k : ℕ) :
    total (2^(k+1)) ≤ total (2^k) + bad k := by
  unfold total bad block
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx, hn⟩ := mem_filter.mp hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  by_cases h : x ≤ 2^k
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, h⟩, hn⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, hn⟩)

/-- Absorb the finite initial contribution, then round up to the next power of two. -/
private lemma prefix_bound (h : H1) (seed : H2) (L : ℕ) (hL : 2 ≤ L) :
    ∀ᶠ n : ℕ in atTop, L * total n ≤ 3 * n := by
  obtain ⟨K, hk⟩ := tail_bound h seed L hL
  let C := L * total (2^K)
  have bound : ∀ k ≥ K, L * total (2^k) ≤ C + 2^k := by
    intro k hK
    induction k, hK using Nat.le_induction with
    | base => exact Nat.le_add_right _ _
    | succ k hK ih =>
      calc
        L * total (2^(k+1)) ≤ L * (total (2^k) + bad k) := Nat.mul_le_mul_left _ (total_step k)
        _ = L * total (2^k) + L * bad k := Nat.mul_add _ _ _
        _ ≤ C + 2^k + 2^k := Nat.add_le_add ih (hk k hK)
        _ = C + 2^(k+1) := by rw [pow_succ]; omega
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (2^K)] with n hc hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hupper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmono : total n ≤ total (2^(Nat.log 2 n + 1)) :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hupper.le))
  refine (Nat.mul_le_mul_left L hmono).trans ((bound _ (by omega)).trans ?_)
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hn0.ne'
  omega

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture1_R1.H2 := by
  intro h seed
  have count (n : ℕ) :
      Set.ncard {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ ¬ ∃ k : ℕ, collatzStep^[k] i = 1} = total n := by
    have eq : {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ ¬ ∃ k : ℕ, collatzStep^[k] i = 1} =
        ↑((Icc 1 n).filter fun i => ¬ hits i) := by
      ext i
      simp [hits, and_assoc]
    rw [eq, Set.ncard_coe_finset]
    rfl
  unfold OMA.R_OeisA153330_conjecture1_R1.H2
  simp only [count]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (max (3 / ε) 2)
  have hlarge : 2 ≤ L := by
    exact_mod_cast (le_max_right (3 / ε) 2).trans hL.le
  filter_upwards [prefix_bound h seed L hlarge, eventually_ge_atTop 1] with n hn hpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ hL'.le
  have hthree := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_left _ _) hL)
  calc
    (L : ℝ) * total n ≤ 3 * (n : ℝ) := by exact_mod_cast hn
    _ < L * ε * n := mul_lt_mul_of_pos_right hthree hn'
    _ = L * (ε * n) := mul_assoc _ _ _

end OMA.R_OeisA153330_conjecture1_R1_H2_R1
