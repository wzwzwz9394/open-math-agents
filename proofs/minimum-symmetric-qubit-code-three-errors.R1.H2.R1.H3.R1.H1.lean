import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

namespace MinimumSymmetricQubitCodeThreeErrorsR1H2R1H3R1H1

open OMA.S_minimum_symmetric_qubit_code_three_errors

private def wt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

private def canon {n : ℕ} (k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

private lemma wt_le {n : ℕ} (x : Fin n → Bool) : wt x ≤ n := by
  simpa [wt] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => x i = true))

private lemma card_lt_filter {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have h : (Finset.univ : Finset (Fin k)).card =
      (Finset.univ.filter (fun i : Fin n => i.val < k)).card := by
    refine Finset.card_bij (fun j _ => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ hEq
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)
    · intro a ha
      exact ⟨⟨a.val, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simpa using h.symm

private lemma exists_perm_comp_eq_canon {n : ℕ} (x : Fin n → Bool) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = canon (wt x) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = true)
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < wt x)
  have hcardTS : T.card = S.card := by
    simpa [T, S, wt] using card_lt_filter (n := n) (wt_le x)
  have hcard1 : Fintype.card {i : Fin n // i ∈ T} = Fintype.card {i : Fin n // i ∈ S} := by
    simpa [Fintype.card_coe] using hcardTS
  have hsumT : Fintype.card {i : Fin n // i ∈ T} + Fintype.card {i : Fin n // i ∉ T} = n := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (· ∈ T))
  have hsumS : Fintype.card {i : Fin n // i ∈ S} + Fintype.card {i : Fin n // i ∉ S} = n := by
    simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (· ∈ S))
  have hcard2 : Fintype.card {i : Fin n // i ∉ T} = Fintype.card {i : Fin n // i ∉ S} := by
    omega
  let e1 : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Fintype.equivOfCardEq hcard1
  let e2 : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ S} := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, ?_⟩
  funext i
  by_cases hi : i ∈ T
  · have hσ : σ i = (e1 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    have hmemS : σ i ∈ S := hσ ▸ (e1 ⟨i, hi⟩).2
    have hx : x (σ i) = true := (Finset.mem_filter.mp hmemS).2
    have hlt : i.val < wt x := (Finset.mem_filter.mp hi).2
    simp [Function.comp, canon, hx, hlt]
  · have hσ : σ i = (e2 ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    have hnotmemS : σ i ∉ S := hσ ▸ (e2 ⟨i, hi⟩).2
    have hxne : x (σ i) ≠ true := fun h => hnotmemS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hxf : x (σ i) = false := by
      cases h : x (σ i)
      · rfl
      · exact (hxne h).elim
    have hnotlt : ¬ i.val < wt x := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [Function.comp, canon, hxf, hnotlt]

private lemma card_wt_eq {n k : ℕ} :
    (Finset.univ.filter (fun x : Fin n → Bool => wt x = k)).card = n.choose k := by
  have hbij :
      (Finset.univ.filter (fun x : Fin n → Bool => wt x = k)).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij
      (fun (x : Fin n → Bool) _ => Finset.univ.filter (fun i : Fin n => x i = true)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ hEq
      funext i
      have hiff : x₁ i = true ↔ x₂ i = true := by
        have hmem := Finset.ext_iff.mp hEq i
        simpa using hmem
      cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
    · intro S hS
      obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      let x : Fin n → Bool := fun i => decide (i ∈ S)
      have hfilt : Finset.univ.filter (fun i : Fin n => x i = true) = S := by
        ext i
        simp [x]
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfilt⟩
      simpa [wt, hfilt] using hScard
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem general_proof (n : ℕ) :
    Admissible n →
      ∃ U : Fin 2 → ℕ → ℂ,
        (∀ a b : Fin 2,
          (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (star (U a k) * U b k)) =
            if a = b then 1 else 0) ∧
        (∀ P : Fin n → Pauli, pauliWeight P ≤ 6 →
          ∃ lam : ℂ, ∀ a b : Fin 2,
            innerProd
              (fun x => U a (Finset.univ.filter (fun i : Fin n => x i = true)).card)
              (applyPauli P (fun x => U b (Finset.univ.filter (fun i : Fin n => x i = true)).card)) =
                if a = b then lam else 0) := by
  rintro ⟨c, horth, hsym, hkl⟩
  let U : Fin 2 → ℕ → ℂ := fun a k => c a (canon k)
  have hc_eq : ∀ a : Fin 2, c a = fun x : Fin n → Bool => U a (wt x) := by
    intro a
    funext x
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_canon x
    calc
      c a x = c a (x ∘ σ) := (hsym a σ x).symm
      _ = c a (canon (wt x)) := congrArg (c a) hσ
      _ = U a (wt x) := rfl
  refine ⟨U, ?_, ?_⟩
  · intro a b
    have h0 : (∑ x : Fin n → Bool, star (U a (wt x)) * U b (wt x)) = if a = b then 1 else 0 := by
      have h := horth a b
      rw [innerProd, hc_eq a, hc_eq b] at h
      exact h
    have hfib :
        (∑ k ∈ Finset.range (n + 1),
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => wt x = k),
              star (U a (wt x)) * U b (wt x)) =
          ∑ x : Fin n → Bool, star (U a (wt x)) * U b (wt x) := by
      refine Finset.sum_fiberwise_of_maps_to (fun x _ => ?_) _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le x))
    rw [← h0, ← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner :
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => wt x = k),
            star (U a (wt x)) * U b (wt x)) =
          ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => wt x = k),
            star (U a k) * U b k := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hinner, Finset.sum_const, nsmul_eq_mul, card_wt_eq]
  · intro P hP
    obtain ⟨lam, hlam⟩ := hkl P hP
    refine ⟨lam, fun a b => ?_⟩
    have h := hlam a b
    rw [hc_eq a, hc_eq b] at h
    exact h

theorem main_proof : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1.H1 :=
  general_proof 34

end MinimumSymmetricQubitCodeThreeErrorsR1H2R1H3R1H1

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1.H1 :=
  MinimumSymmetricQubitCodeThreeErrorsR1H2R1H3R1H1.main_proof
