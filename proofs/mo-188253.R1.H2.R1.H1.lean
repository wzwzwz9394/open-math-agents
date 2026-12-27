import OMAReductions.R_mo_188253_R1_H2_R1


open OMA.S_mo_188253 Polynomial

private lemma length_flatMap_ge_two_mul {α : Type*} (g : ℕ → List α)
    (hg : ∀ i, 2 ≤ (g i).length) : ∀ l : List ℕ, 2 * l.length ≤ (l.flatMap g).length
  | [] => by simp
  | i :: tl => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hg i
    have h2 := length_flatMap_ge_two_mul g hg tl
    omega

theorem OMA.solution : OMA.R_mo_188253_R1_H2_R1.H1 := by
  intro f
  have hlen : 2 * (f.natDegree + 1) ≤ (word f).length := by
    unfold word
    have h := length_flatMap_ge_two_mul
      (fun i =>
        let a := f.coeff i
        [(if a < 0 then (1 : Fin 4) else 0)] ++
          ((Nat.digits 2 a.natAbs).map fun (d : ℕ) => ⟨d % 4, Nat.mod_lt _ (by decide)⟩) ++ [2])
      (fun i => by simp) (List.range (f.natDegree + 1))
    rwa [List.length_range] at h
  refine ⟨hlen, fun C k => ?_⟩
  have hbase : (word f).length + f.natDegree + 1 ≤ 2 * ((word f).length + 1) := by omega
  have hpow : ((word f).length + f.natDegree + 1) ^ k ≤ (2 * ((word f).length + 1)) ^ k :=
    Nat.pow_le_pow_left hbase k
  rw [Nat.mul_pow] at hpow
  calc
    C * ((word f).length + f.natDegree + 1) ^ k ≤ C * (2 ^ k * ((word f).length + 1) ^ k) :=
      Nat.mul_le_mul_left C hpow
    _ = (C * 2 ^ k) * ((word f).length + 1) ^ k := (Nat.mul_assoc _ _ _).symm
