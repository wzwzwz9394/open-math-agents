import OMAStatements.S_fullerene_saturation_number_constant
import Mathlib

/-!
Reduction of `fullerene-saturation-number-constant` by proving from the
handshaking lemma and Euler's formula that every fullerene graph has an even
number of vertices `n ≥ 20` (and in fact at least `12` pentagonal faces), then
splitting into:
* `H1`: small fullerenes (`20 ≤ n ≤ 60`, up to `C₆₀`);
* `H2`: large isolated-pentagon-rule (IPR) fullerenes (`62 ≤ n`, no two
  pentagonal faces share an edge);
* `H3`: large non-IPR fullerenes (`62 ≤ n`, some two pentagonal faces share
  an edge).
-/

namespace OMA.R_fullerene_saturation_number_constant_R1

open OMA.S_fullerene_saturation_number_constant
open BigOperators

private lemma fullerene_even_and_ge_20 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n) (hF : IsFullerene G rot) : Even n ∧ 20 ≤ n := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v = 3 * n := by
    simp [hF.1, mul_comm]
  have h3n : 3 * n = 2 * G.edgeFinset.card := by omega
  have heven : Even n := by
    refine ⟨G.edgeFinset.card - n, ?_⟩
    omega
  have hdart_card : (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).card = 3 * n := by
    have hbij : (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).card =
        ∑ v : Fin n, G.degree v := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun d _ => d.2) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact (G.mem_neighborFinset v d.2).mpr (by rw [← hd.2]; exact hd.1)
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) hab
      · intro w hw
        exact ⟨(v, w), by simp [(G.mem_neighborFinset v w).mp hw], rfl⟩
    rw [hbij, hsum]
  have hsum_le : ∑ d ∈ (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2),
      (1 / (Function.minimalPeriod (faceMap rot) d : ℚ)) ≤ (3 * n : ℚ) / 5 := by
    calc _ ≤ ∑ _ ∈ (Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2), (1 / 5 : ℚ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hadj : G.Adj d.1 d.2 := (Finset.mem_filter.mp hd).2
          rcases hF.2.2.2.2.1 d.1 d.2 hadj with h5 | h6
          · rw [h5]; norm_num
          · rw [h6]; norm_num
      _ = ((Finset.univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2).card : ℚ) * (1 / 5) := by simp
      _ = (3 * n : ℚ) / 5 := by rw [hdart_card]; push_cast; ring
  have heuler := hF.2.2.2.2.2
  have hn20_q : (20 : ℚ) ≤ (n : ℚ) := by linarith
  exact ⟨heven, by exact_mod_cast hn20_q⟩

/-- Small fullerenes (`20 ≤ n ≤ 60`, up to buckminsterfullerene `C₆₀`). -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot → Even n → 20 ≤ n → n ≤ 60 →
      ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C

/-- Large isolated-pentagon-rule (IPR) fullerenes (`62 ≤ n`): no edge separates two pentagons. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot → Even n → 62 ≤ n →
    (∀ u v : Fin n, G.Adj u v →
      ¬ (Function.minimalPeriod (faceMap rot) (u, v) = 5 ∧
        Function.minimalPeriod (faceMap rot) (v, u) = 5)) →
      ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C

/-- Large non-IPR fullerenes (`62 ≤ n`): some edge separates two adjacent pentagons. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot → Even n → 62 ≤ n →
    (∃ u v : Fin n, G.Adj u v ∧
      Function.minimalPeriod (faceMap rot) (u, v) = 5 ∧
      Function.minimalPeriod (faceMap rot) (v, u) = 5) →
      ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧ (M.card : ℝ) ≤ n / 3 + C

theorem main : H1 → H2 → H3 → type_of% @OMA.S_fullerene_saturation_number_constant.main := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  let C := max C1 (max C2 C3)
  have hC1 : C1 ≤ C := le_max_left _ _
  have hC2 : C2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : C3 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, fun n G _ rot hF => ?_⟩
  obtain ⟨heven, h20⟩ := fullerene_even_and_ge_20 G rot hF
  by_cases h60 : n ≤ 60
  · obtain ⟨M, hM, hcard⟩ := h1 n G rot hF heven h20 h60
    exact ⟨M, hM, by linarith⟩
  · have h62 : 62 ≤ n := by rcases heven with ⟨k, hk⟩; omega
    by_cases hnonipr : ∃ u v : Fin n, G.Adj u v ∧
        Function.minimalPeriod (faceMap rot) (u, v) = 5 ∧
        Function.minimalPeriod (faceMap rot) (v, u) = 5
    · obtain ⟨M, hM, hcard⟩ := h3 n G rot hF heven h62 hnonipr
      exact ⟨M, hM, by linarith⟩
    · push Not at hnonipr
      have hipr : ∀ u v : Fin n, G.Adj u v →
          ¬ (Function.minimalPeriod (faceMap rot) (u, v) = 5 ∧
            Function.minimalPeriod (faceMap rot) (v, u) = 5) :=
        fun u v hadj ⟨h5u, h5v⟩ => hnonipr u v hadj h5u h5v
      obtain ⟨M, hM, hcard⟩ := h2 n G rot hF heven h62 hipr
      exact ⟨M, hM, by linarith⟩

end OMA.R_fullerene_saturation_number_constant_R1
