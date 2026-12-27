import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Related proof of the 35-qubit forward implication: #381335 by @jmillertasirio.
open OMA.S_minimum_symmetric_qubit_code_three_errors Finset

private def ones {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => x i = true

private lemma same_weight {n : ℕ} {f : (Fin n → Bool) → ℂ} (hf : IsSymmetric f)
    {x y : Fin n → Bool} (h : (ones x).card = (ones y).card) : f x = f y := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h
  have e : x = y ∘ σ := by
    funext i
    have hm : σ i ∈ ones y ↔ i ∈ ones x := by rw [← hσ]; simp
    simp only [ones, mem_filter, mem_univ, true_and] at hm
    exact Bool.eq_iff_iff.mpr hm.symm
  rw [e, hf]

private lemma by_weight (n : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ range (n+1), (n.choose k : ℂ) * f k) =
      ∑ x : Fin n → Bool, f (ones x).card := by
  have h := sum_powerset_apply_card f (x := (univ : Finset (Fin n)))
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← h]
  symm
  apply sum_bij' (fun x _ => ones x) (fun s _ i => decide (i ∈ s))
  · simp
  · simp
  · intro x _
    funext i
    simp [ones]
  · intro s _
    ext i
    simp [ones]
  · intros
    rfl

private theorem weight_iff (n : ℕ) :
    OMA.S_minimum_symmetric_qubit_code_three_errors.Admissible n ↔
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
  constructor
  · rintro ⟨c, ortho, symm, errors⟩
    let w := fun x : Fin n → Bool => (ones x).card
    let U := fun a k => c a (Function.invFun w k)
    have hc (a) : (fun x => U a (w x)) = c a := by
      funext x
      exact same_weight (symm a) (Function.invFun_eq (show ∃ y, w y = w x from ⟨x, rfl⟩))
    refine ⟨U, ?_, ?_⟩
    · intro a b
      refine (by_weight n (fun k => star (U a k) * U b k)).trans ?_
      change innerProd (fun x => U a (w x)) (fun x => U b (w x)) = _
      rw [hc, hc, ortho]
    · intro P hP
      obtain ⟨z, hz⟩ := errors P hP
      refine ⟨z, fun a b => ?_⟩
      change innerProd (fun x => U a (w x)) (applyPauli P (fun x => U b (w x))) = _
      rw [hc, hc, hz]
  · rintro ⟨U, ortho, errors⟩
    let w := fun x : Fin n → Bool => (ones x).card
    refine ⟨fun a x => U a (w x), ?_, ?_, errors⟩
    · intro a b
      exact (by_weight n (fun k => star (U a k) * U b k)).symm.trans (ortho a b)
    · intro a σ x
      have eq : (ones (x ∘ σ)).map σ.toEmbedding = ones x := by
        ext i
        obtain ⟨j, rfl⟩ := σ.surjective i
        simp [ones]
      have hw : w (x ∘ σ) = w x := (card_map _).symm.trans (congrArg card eq)
      exact congrArg (U a) hw

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1.H1 := (weight_iff 36).mp
