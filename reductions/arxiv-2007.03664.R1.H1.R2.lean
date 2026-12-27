import OMAReductions.R_arxiv_2007_03664_R1

/-!
# Reduction arxiv-2007.03664.R1.H1.R2

Separate two arithmetic questions about the fifth-order mock theta series.
At even indices one seeks balance. At odd indices one seeks an exceptional
set of density zero. Both counts are normalized by the full interval length.
For motivation, expanding the finite products modulo two below degree 200000
gives 50188 odd coefficients at the 100000 even indices and 26803 at the
100000 odd indices. The latter count below degree 10000 is 1700 out of 5000.
These finite counts do not establish either limit. The proof uses the original
rational evenness predicate throughout and needs no reduction map from ℚ.

Credit: @TheBeems
-/

namespace OMA.R_arxiv_2007_03664_R1_H1_R2

open OMA.S_arxiv_2007_03664 Filter Classical

/-- Balance on even indices, measured against all indices. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, f0 n = 2 * m)).filter
      (fun n => n % 2 = 0)).card : ℝ) / ((N : ℝ) + 1)) atTop (nhds (1 / 4))

/-- Almost all odd indices give even coefficients. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, f0 n = 2 * m)).filter
      (fun n => ¬ n % 2 = 0)).card : ℝ) / ((N : ℝ) + 1)) atTop (nhds (1 / 2))

theorem main : H1 → H2 → OMA.R_arxiv_2007_03664_R1.H1 := by
  intro he ho
  classical
  unfold H1 at he
  unfold H2 at ho
  unfold OMA.R_arxiv_2007_03664_R1.H1 ParityType
  let S (N : ℕ) := (Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, f0 n = 2 * m)
  let E (N : ℕ) := (S N).filter (fun n => n % 2 = 0)
  let O (N : ℕ) := (S N).filter (fun n => ¬ n % 2 = 0)
  have hCard (N : ℕ) : (E N).card + (O N).card = (S N).card := by
    have hd : Disjoint (E N) (O N) := by
      rw [Finset.disjoint_left]
      intro n hn hm
      exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2
    have hu : E N ∪ O N = S N := by
      ext n
      by_cases h : n % 2 = 0 <;> simp [E, O, h] <;> omega
    exact (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hu)
  have hDensity : (fun N : ℕ => ((S N).card : ℝ) / ((N : ℝ) + 1)) =
      (fun N : ℕ => ((E N).card : ℝ) / ((N : ℝ) + 1) +
        ((O N).card : ℝ) / ((N : ℝ) + 1)) := by
    funext N
    have hc : ((E N).card : ℝ) + ((O N).card : ℝ) = ((S N).card : ℝ) := by
      exact_mod_cast hCard N
    rw [← add_div, hc]
  change Tendsto (fun N : ℕ => ((S N).card : ℝ) / ((N : ℝ) + 1))
    atTop (nhds (3 / 4))
  have hs : (1 / 4 : ℝ) + 1 / 2 = 3 / 4 := by norm_num
  rw [hDensity, ← hs]
  exact he.add ho

end OMA.R_arxiv_2007_03664_R1_H1_R2
