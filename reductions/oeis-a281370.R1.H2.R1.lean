import OMAReductions.R_oeis_a281370_R1
import Mathlib

/-!
# Prime visits on a backward walk
Credit: @Zihanbubu. Source: https://oeis.org/A281370 (N. J. A. Sloane).
The near doubling at primes and log drift heuristic are from
@perturbedmuffin, root note 3164630. Pass to squared logarithms.
Doubling at a large prime produces about 2 log(2) times its log,
so H3 charges a deficit only below the smaller coefficient 4/3.
The constants in H2 through H4 are conjectural. These tests require
neither a global inverse nor that any infinite walk exists.
-/

namespace OMA.R_oeis_a281370_R1_H2_R1
open Filter Finset OMA.S_oeis_a281370
open scoped Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (z k : ℕ), 0 < k → f^[k] z = z →
    ∃ b : ℕ → ℕ, b 0 = z ∧ (∀ i, f (b (i+1)) = b i) ∧
      ∃ᶠ n : ℕ in atTop, b n = z

def H2 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 25 → (∀ i, t (b (i+1)) = b i) →
    let L := fun i => Real.log ((b i : ℝ) + 1)
    ∀ᶠ n : ℕ in atTop,
      7/8 * (n:ℝ) ≤ ∑ i ∈ range n, if (b i).Prime then L i else 0

def H3 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 25 → (∀ i, t (b (i+1)) = b i) →
    let L := fun i => Real.log ((b i : ℝ) + 1)
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, if (b i).Prime then
        max (4/3 * L i - (L (i+1)^2 - L i^2)) 0 else 0) ≤ (n:ℝ)/12

def H4 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 25 → (∀ i, t (b (i+1)) = b i) →
    let L := fun i => Real.log ((b i : ℝ) + 1)
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, if (b i).Prime then 0 else L i^2 - L (i+1)^2) ≤ (n:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a281370_R1.H2 := by
  intro rev mass deficit other k hk eq
  obtain ⟨b,zero,walk,ret⟩ := rev t 25 k hk eq
  obtain ⟨n,back,pos,hm,hd,ho⟩ := (ret.and_eventually
    ((eventually_gt_atTop 0).and ((mass b zero walk).and
      ((deficit b zero walk).and (other b zero walk))))).exists
  let L := fun i => Real.log ((b i : ℝ) + 1)
  have closed : L n = L 0 := by simp only [L,back,zero]
  have key :
      4/3 * (∑ i ∈ range n, if (b i).Prime then L i else 0) ≤
        (∑ i ∈ range n, if (b i).Prime then
          max (4/3 * L i - (L (i+1)^2 - L i^2)) 0 else 0) +
        (∑ i ∈ range n, if (b i).Prime then 0 else L i^2 - L (i+1)^2) +
        (∑ i ∈ range n, (L (i+1)^2 - L i^2)) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases p : (b i).Prime
    · simp only [if_pos p]
      linarith [le_max_left (4/3 * L i - (L (i+1)^2 - L i^2)) 0]
    · simp only [if_neg p]
      linarith
  rw [sum_range_sub (fun i => L i^2),closed] at key
  dsimp only [L] at key
  have np : (0:ℝ) < n := by exact_mod_cast pos
  linarith

end OMA.R_oeis_a281370_R1_H2_R1
