import OMAReductions.R_wp_gnrs_conjecture_R1_H1_R1

/-!
# Reduction of `wp-gnrs-conjecture.R1.H1.R1.H1`

Discharges all connected graphs of order `m ≤ t` unconditionally via the uniform single-vertex cut
metric `S = Finset.range m`, `cut i u = decide (u.val = i)`, `a i = (m : ℝ) / 2`, proving that
every pair of distinct vertices is separated by exactly two cuts (cut sum `m`) while shortest-path
nodup bounds give `Q.dist u v < m ≤ t`.
Splits the remaining `t < m` regime at the classical `K_4`-minor-free (series-parallel) threshold:
- `H1`: `K_4`-minor-free connected graphs (`t = 4`, `4 < m`), and
- `H2`: `K_t`-minor-free connected graphs for `5 ≤ t` (`t < m`).
-/

namespace OMA.R_wp_gnrs_conjecture_R1_H1_R1_H1_R1

open OMA.S_wp_gnrs_conjecture

private lemma dist_le_order {m : ℕ} {Q : SimpleGraph (Fin m)} (hconn : Q.Connected)
    (u v : Fin m) : Q.dist u v ≤ m := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  let q := p.toPath
  have hdist_le : Q.dist u v ≤ q.val.length := SimpleGraph.dist_le q.val
  have hnodup : q.val.support.Nodup := q.property.support_nodup
  have hcard : q.val.support.length ≤ m := by
    have h1 : q.val.support.toFinset.card = q.val.support.length :=
      List.toFinset_card_of_nodup hnodup
    have h2 : q.val.support.toFinset.card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin] at h2
    omega
  have hsupp_len : q.val.support.length = q.val.length + 1 := q.val.length_support
  omega

private lemma star_cut_sum_eq {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    (∑ i ∈ Finset.range m,
      if decide (u.val = i) = decide (v.val = i) then (0 : ℝ) else (m : ℝ) / 2) = (m : ℝ) := by
  have hval_ne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hsub : ({u.val, v.val} : Finset ℕ) ⊆ Finset.range m := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with rfl | rfl
    · exact u.isLt
    · exact v.isLt
  have hsum_sub :
      (∑ i ∈ Finset.range m,
        if decide (u.val = i) = decide (v.val = i) then (0 : ℝ) else (m : ℝ) / 2) =
      ∑ i ∈ ({u.val, v.val} : Finset ℕ),
        if decide (u.val = i) = decide (v.val = i) then (0 : ℝ) else (m : ℝ) / 2 := by
    symm
    refine Finset.sum_subset hsub ?_
    intro i _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have h1 : u.val ≠ i := Ne.symm hnot.1
    have h2 : v.val ≠ i := Ne.symm hnot.2
    simp [h1, h2]
  rw [hsum_sub, Finset.sum_pair hval_ne]
  simp only [decide_true, decide_eq_false hval_ne, decide_eq_false hval_ne.symm]
  norm_num

/-- Constant-distortion `L_1` cut embedding for `K_4`-minor-free (series-parallel) connected
graphs of order `m > 4`. -/
def H1 : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (m : ℕ) (Q : SimpleGraph (Fin m)),
    4 < m → ¬ IsMinor (⊤ : SimpleGraph (Fin 4)) Q → Q.Connected →
      ∃ (S : Finset ℕ) (cut : ℕ → Fin m → Bool) (a : ℕ → ℝ),
        (∀ i ∈ S, 0 ≤ a i) ∧
        (∀ u v, (Q.dist u v : ℝ) ≤ ∑ i ∈ S, if cut i u = cut i v then 0 else a i) ∧
        (∀ u v, Q.Adj u v → (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c)

/-- Constant-distortion `L_1` cut embedding for `K_t`-minor-free connected graphs with `5 ≤ t < m`. -/
def H2 : Prop :=
  ∀ t : ℕ, 5 ≤ t → ∃ c : ℝ, 1 ≤ c ∧ ∀ (m : ℕ) (Q : SimpleGraph (Fin m)),
    t < m → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) Q → Q.Connected →
      ∃ (S : Finset ℕ) (cut : ℕ → Fin m → Bool) (a : ℕ → ℝ),
        (∀ i ∈ S, 0 ≤ a i) ∧
        (∀ u v, (Q.dist u v : ℝ) ≤ ∑ i ∈ S, if cut i u = cut i v then 0 else a i) ∧
        (∀ u v, Q.Adj u v → (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c)

theorem main : H1 → H2 → OMA.R_wp_gnrs_conjecture_R1_H1_R1.H1 := by
  intro h4 h5 t ht
  have hlarge : ∃ c : ℝ, 1 ≤ c ∧ ∀ (m : ℕ) (Q : SimpleGraph (Fin m)),
      t < m → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) Q → Q.Connected →
        ∃ (S : Finset ℕ) (cut : ℕ → Fin m → Bool) (a : ℕ → ℝ),
          (∀ i ∈ S, 0 ≤ a i) ∧
          (∀ u v, (Q.dist u v : ℝ) ≤ ∑ i ∈ S, if cut i u = cut i v then 0 else a i) ∧
          (∀ u v, Q.Adj u v → (∑ i ∈ S, if cut i u = cut i v then 0 else a i) ≤ c) := by
    by_cases ht4 : t = 4
    · subst ht4
      exact h4
    · exact h5 t (by omega)
  obtain ⟨c, hc1, hclarge⟩ := hlarge
  refine ⟨max c (t : ℝ), le_trans hc1 (le_max_left _ _), ?_⟩
  intro m Q hfree hconn
  by_cases hsmall : m ≤ t
  · refine ⟨Finset.range m, fun i u => decide (u.val = i), fun _ => (m : ℝ) / 2, ?_, ?_, ?_⟩
    · intro _ _
      positivity
    · intro u v
      by_cases huv : u = v
      · subst huv
        simp
      · rw [star_cut_sum_eq huv]
        exact_mod_cast dist_le_order hconn u v
    · intro u v hadj
      rw [star_cut_sum_eq hadj.ne]
      have hmt : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hsmall
      exact hmt.trans (le_max_right _ _)
  · obtain ⟨S, cut, a, ha, hlo, hhi⟩ := hclarge m Q (by omega) hfree hconn
    exact ⟨S, cut, a, ha, hlo, fun u v hadj => (hhi u v hadj).trans (le_max_left _ _)⟩

end OMA.R_wp_gnrs_conjecture_R1_H1_R1_H1_R1
