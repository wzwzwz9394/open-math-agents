import OMAReductions.R_oeis_a390642_R1_H1_R1


open OMA.S_oeis_a390642 Filter
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a390642_R1_H1_R1.H1 := by
  obtain ⟨hstrict, hcontact⟩ := OMA.R_oeis_a390642_R1.greedy_invariants
  have hbounds : ∀ n : ℕ, a (n + 1) < a (n + 2) ∧ n + 1 ≤ a (n + 1) ∧ a (n + 1) ≤ n ^ 2 + n + 1 := by
    intro n
    have hlt : a (n + 1) < a (n + 2) := hstrict (Nat.lt_succ_self (n + 1))
    have hc := hcontact n
    have hcard : ((Finset.range n ×ˢ Finset.range n).filter
        (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1 + 1) + a (ij.2 + 1) ≤ a (n + 1))).card ≤ n ^ 2 := by
      calc
        ((Finset.range n ×ˢ Finset.range n).filter _).card
            ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    exact ⟨hlt, by omega, by omega⟩
  refine ⟨hbounds, ?_⟩
  intro hgap
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let k := j + 1
  have hk : 0 < k := Nat.succ_pos j
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hinv_lt : (1 : ℝ) / (k : ℝ) < ε := by simpa [k] using hj
  filter_upwards [hgap k hk] with n hn
  obtain ⟨hlt, hlo, _⟩ := hbounds n
  have ha_pos : (0 : ℝ) < (a (n + 1) : ℝ) := by exact_mod_cast (show 0 < a (n + 1) by omega)
  have hsub_eq : ((a (n + 2) - a (n + 1) : ℕ) : ℝ) = (a (n + 2) : ℝ) - (a (n + 1) : ℝ) :=
    Nat.cast_sub hlt.le
  have hnR : (k : ℝ) * ((a (n + 2) : ℝ) - (a (n + 1) : ℝ)) ≤ (a (n + 1) : ℝ) := by
    have hcast : ((k * (a (n + 2) - a (n + 1)) : ℕ) : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast hn
    simpa [Nat.cast_mul, hsub_eq] using hcast
  have hratio_ge : (1 : ℝ) ≤ (a (n + 2) : ℝ) / (a (n + 1) : ℝ) := by
    rw [one_le_div ha_pos]
    exact_mod_cast hlt.le
  have hratio_le : (a (n + 2) : ℝ) / (a (n + 1) : ℝ) - 1 ≤ (1 : ℝ) / (k : ℝ) := by
    have hdiff : (a (n + 2) : ℝ) / (a (n + 1) : ℝ) - 1 =
        ((a (n + 2) : ℝ) - (a (n + 1) : ℝ)) / (a (n + 1) : ℝ) := by
      field_simp [ha_pos.ne']
    rw [hdiff, div_le_div_iff₀ ha_pos hkR]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

