import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R3
import Mathlib

-- Reduction Andrica.andrica_conjecture.ferreira_large_n.R3.H1.R1 of step Andrica.andrica_conjecture.ferreira_large_n.R3.H1
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/174488

/-!
# Empty windows from averaged correlations on disjoint subintervals

Take L = floor(m/3). D measures the squared shortfall of the log prime
weight in a length-L interval, relative to L. We need a second moment
on a slightly enlarged block and an upper bound on the sum of signed
covariances at shifts L through 2L-1. Both estimates remain hypotheses.

Only the first factor needs centering since its centered sum is zero.
An empty length-m interval gives a product of one for *every* shift,
while the contribution of the means is bounded by the square of the
total deficit divided by the block size.
-/

namespace OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3_H1_R1

open Filter Finset

/-- A one-sided second moment for log-weighted primes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
  let L := m/3
  let D := fun y : ℕ => (max 0 (1 - (∑ p ∈ (Ioc y (y+L)).filter Nat.Prime,
    Real.log p) / (L:ℝ)))^2
  (∑ y ∈ Icc (m^2) (5*m^2), D y) ≤ ε * m * Real.sqrt m

/-- An upper bound averaged over shifts of non-overlapping windows. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
  let L := m/3
  let D := fun y : ℕ => (max 0 (1 - (∑ p ∈ (Ioc y (y+L)).filter Nat.Prime,
    Real.log p) / (L:ℝ)))^2
  let B := Icc (m^2) (4*m^2)
  let μ := (∑ x ∈ B, D x) / (B.card:ℝ)
  (∑ s ∈ Ico L (2*L), ∑ x ∈ B, (D x - μ) * D (x+s)) ≤ ε * m * L

lemma shifts (m : ℕ) : (Ico (m/3) (2*(m/3))).card = m/3 := by
  rw [Nat.card_Ico]
  omega

lemma shifted_sum (m s : ℕ) (hs : s ≤ m) (D : ℕ → ℝ) (hd : ∀ x, 0 ≤ D x) :
    (∑ x ∈ Icc (m^2) (4*m^2), D (x+s)) ≤ ∑ y ∈ Icc (m^2) (5*m^2), D y := by
  let B := Icc (m^2) (4*m^2)
  have hi : Set.InjOn (fun x : ℕ => x+s) B := fun _ _ _ _ h => Nat.add_right_cancel h
  have hsub : B.image (fun x => x+s) ⊆ Icc (m^2) (5*m^2) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_Icc.mp hx
    have hm : m ≤ m^2 := Nat.le_self_pow (by decide) _
    exact mem_Icc.mpr (by omega)
  have hb := sum_le_sum_of_subset_of_nonneg hsub (f := D) (fun y _ _ => hd y)
  rw [sum_image hi] at hb
  exact hb

lemma block_size (m : ℕ) :
    (m:ℝ)^2 ≤ ((Icc (m^2) (4*m^2)).card:ℝ) := by
  rw [Nat.card_Icc]
  exact_mod_cast (by omega : m^2 ≤ 4*m^2 + 1 - m^2)

lemma means_bound (m : ℕ) (hm : 0 < m) (D : ℕ → ℝ) (hd : ∀ y, 0 ≤ D y)
    (ε : ℝ) (hε : 0 < ε)
    (hsmall : (∑ y ∈ Icc (m^2) (5*m^2), D y) ≤ ε * m * Real.sqrt m)
    (s : ℕ) (hs : s ≤ m) :
    let B := Icc (m^2) (4*m^2)
    let μ := (∑ x ∈ B, D x) / (B.card:ℝ)
    μ * (∑ x ∈ B, D (x+s)) ≤ ε^2 * m := by
  intro B μ
  have h₀ : (∑ x ∈ B, D x) ≤ ε * m * Real.sqrt m :=
    (shifted_sum m 0 (Nat.zero_le _) D hd).trans hsmall
  have h₁ := (shifted_sum m s hs D hd).trans hsmall
  have hcard : (m:ℝ)^2 ≤ (B.card:ℝ) := block_size m
  have hc : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity) hcard
  unfold μ
  rw [div_mul_eq_mul_div,div_le_iff₀ hc]
  calc
    _ ≤ (ε * m * Real.sqrt m) * (ε * m * Real.sqrt m) :=
      mul_le_mul h₀ h₁ (sum_nonneg fun x _ => hd _) (by positivity)
    _ = ε^2 * m * (m:ℝ)^2 := by
      rw [← sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

lemma products_bound (m : ℕ) (hm : 0 < m) (D : ℕ → ℝ) (hd : ∀ y, 0 ≤ D y)
    (ε : ℝ) (hε : 0 < ε)
    (hsmall : (∑ y ∈ Icc (m^2) (5*m^2), D y) ≤ ε * m * Real.sqrt m) :
    let L := m/3
    let B := Icc (m^2) (4*m^2)
    let μ := (∑ x ∈ B, D x) / (B.card:ℝ)
    (∑ s ∈ Ico L (2*L), ∑ x ∈ B, (D x - μ) * D (x+s)) ≤ ε * m * L →
    (∑ s ∈ Ico L (2*L), ∑ x ∈ B, D x * D (x+s)) ≤ (ε+ε^2) * m * L := by
  intro L B μ hc
  let S := Ico L (2*L)
  have hμ : (∑ s ∈ S, μ * (∑ x ∈ B, D (x+s))) ≤ (L:ℝ) * (ε^2 * m) := by
    have hsize : S.card = L := shifts m
    calc
      _ ≤ ∑ _s ∈ S, ε^2 * m := by
        refine sum_le_sum fun s hs => means_bound m hm D hd ε hε hsmall s ?_
        obtain ⟨_,h⟩ := mem_Ico.mp hs
        unfold L at h
        omega
      _ = _ := by rw [sum_const,hsize,nsmul_eq_mul]
  calc
    _ = (∑ s ∈ S, ∑ x ∈ B, (D x - μ) * D (x+s)) +
        ∑ s ∈ S, μ * (∑ x ∈ B, D (x+s)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ε * m * L + (L:ℝ) * (ε^2 * m) := add_le_add hc hμ
    _ = _ := by ring

lemma empty_products (m : ℕ) (D : ℕ → ℝ) (hd : ∀ y, 0 ≤ D y)
    (he : ∀ y : ℕ, (Ioc y (y+m/3)).filter Nat.Prime = ∅ → D y = 1) :
    let L := m/3
    let B := Icc (m^2) (4*m^2)
    let E := B.filter fun x => (Ioc x (x+m)).filter Nat.Prime = ∅
    (E.card:ℝ) * L ≤ ∑ s ∈ Ico L (2*L), ∑ x ∈ B, D x * D (x+s) := by
  intro L B E
  have hone {x : ℕ} (hx : x ∈ E) (s : ℕ) (hs : s ≤ 2*L) : D (x+s) = 1 := by
    apply he
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hp₁
    have hh : p ∈ (Ioc x (x+m)).filter Nat.Prime := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ?_,hp₂⟩
      unfold L at hs
      omega
    rw [(mem_filter.mp hx).2] at hh
    exact notMem_empty p hh
  calc
    _ = ∑ _s ∈ Ico L (2*L), ∑ _x ∈ E, (1:ℝ) := by
      have hsize : (Ico L (2*L)).card = L := shifts m
      simp [hsize,mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun s hs => ?_
      calc
        _ = ∑ x ∈ E, D x * D (x+s) := by
          refine sum_congr rfl fun x hx => ?_
          have h₀ : D x = 1 := hone hx 0 (Nat.zero_le _)
          rw [h₀,hone hx s (mem_Ico.mp hs).2.le,one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          mul_nonneg (hd x) (hd _)

lemma quantitative (h₁ : H1) (h₂ : H2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (((Icc (m^2) (4*m^2)).filter fun x =>
        (Ioc x (x+m)).filter Nat.Prime = ∅).card:ℝ) ≤ (ε+ε^2) * m := by
  filter_upwards [h₁ ε hε,h₂ ε hε,eventually_ge_atTop 3] with m hsm hcov hm
  let L := m/3
  let D := fun y : ℕ => (max 0 (1 - (∑ p ∈ (Ioc y (y+L)).filter Nat.Prime,
    Real.log p) / (L:ℝ)))^2
  have hd (x : ℕ) : 0 ≤ D x := sq_nonneg _
  have he (y : ℕ) (hy : (Ioc y (y+m/3)).filter Nat.Prime = ∅) : D y = 1 := by
    simp [D,L,hy]
  have hL : (0:ℝ) < L := by
    exact_mod_cast (show 0 < L by unfold L; omega)
  exact le_of_mul_le_mul_right ((empty_products m D hd he).trans
    (products_bound m (by omega) D hd ε hε hsm hcov)) hL

lemma sublinear (h₁ : H1) (h₂ : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      (((Icc (m^2) (4*m^2)).filter fun x =>
        (Ioc x (x+m)).filter Nat.Prime = ∅).card:ℝ) < δ * m := by
  let ε := min 1 (δ/3)
  have hε : 0 < ε := by unfold ε; positivity
  have hb : ε + ε^2 < δ := by
    have h₀ : ε ≤ 1 := min_le_left _ _
    have h₁' : ε ≤ δ/3 := min_le_right _ _
    nlinarith
  filter_upwards [quantitative h₁ h₂ hε,eventually_gt_atTop 0] with m he hm
  exact he.trans_lt (mul_lt_mul_of_pos_right hb (by positivity))

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.H1 := by
  intro h₁ h₂
  filter_upwards [sublinear h₁ h₂ (show (0:ℝ) < 1 by norm_num)] with m hm
  rw [one_mul] at hm
  exact_mod_cast hm

end OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3_H1_R1
