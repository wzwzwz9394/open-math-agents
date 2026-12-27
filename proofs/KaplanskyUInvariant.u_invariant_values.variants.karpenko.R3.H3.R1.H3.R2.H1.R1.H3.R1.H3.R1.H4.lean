import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1

-- Credit: @bigdegenenergy
open scoped BigOperators
open MvPolynomial

private def value {S : Type*} [CommRing S] {d : ℕ} (a x : Fin d → S) : S :=
  ∑ j, a j * x j ^ 2

private def pairing {S : Type*} [CommRing S] {d : ℕ} (a x y : Fin d → S) : S :=
  ∑ j, a j * x j * y j

private def HasPair {S : Type*} [CommRing S] {d : ℕ} (a : Fin d → S) (p : S) : Prop :=
  ∃ u v, value a u = p * value a v ∧ pairing a u v = 0 ∧ value a v ≠ 0

private theorem map_value {S T : Type*} [CommRing S] [CommRing T] {d : ℕ}
    (f : S →+* T) (a x : Fin d → S) :
    value (f ∘ a) (f ∘ x) = f (value a x) := by
  simp [value, Function.comp_def]

private theorem map_pairing {S T : Type*} [CommRing S] [CommRing T] {d : ℕ}
    (f : S →+* T) (a x y : Fin d → S) :
    pairing (f ∘ a) (f ∘ x) (f ∘ y) = f (pairing a x y) := by
  simp [pairing, Function.comp_def]

private theorem value_pair_to_isotropy {S : Type*} [CommRing S] {d : ℕ}
    (a : Fin d → S) (δ : S) (h : HasPair a (-δ)) :
    ∃ x : Fin d → QuadraticAlgebra S δ 0, x ≠ 0 ∧
      value (algebraMap S _ ∘ a) x = 0 := by
  obtain ⟨u, v, hs, ho, hv⟩ := h
  let x : Fin d → QuadraticAlgebra S δ 0 := fun j => ⟨u j, v j⟩
  refine ⟨x, ?_, ?_⟩
  · intro h0
    have hv0 : v = 0 := by
      funext j
      exact congrArg QuadraticAlgebra.im (congrFun h0 j)
    exact hv (by simp [hv0, value])
  · let D := QuadraticAlgebra S δ 0
    apply QuadraticAlgebra.ext
    · change QuadraticAlgebra.reₗ δ 0 (value (algebraMap S D ∘ a) x) = 0
      unfold value
      rw [map_sum]
      have hTerm (j : Fin d) :
          QuadraticAlgebra.reₗ δ 0 ((algebraMap S D ∘ a) j * x j ^ 2) =
            a j * u j ^ 2 + δ * (a j * v j ^ 2) := by
        change ((algebraMap S (QuadraticAlgebra S δ 0) (a j)) *
          (⟨u j, v j⟩ : QuadraticAlgebra S δ 0) ^ 2).re =
            a j * u j ^ 2 + δ * (a j * v j ^ 2)
        rw [pow_two]
        change a j * (u j * u j + δ * v j * v j) +
          δ * 0 * (u j * v j + v j * u j + 0 * v j * v j) =
            a j * u j ^ 2 + δ * (a j * v j ^ 2)
        ring
      simp only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
      change value a u + δ * value a v = 0
      rw [hs, neg_mul, neg_add_cancel]
    · change QuadraticAlgebra.imₗ δ 0 (value (algebraMap S D ∘ a) x) = 0
      unfold value
      rw [map_sum]
      have hTerm (j : Fin d) :
          QuadraticAlgebra.imₗ δ 0 ((algebraMap S D ∘ a) j * x j ^ 2) =
            2 * (a j * u j * v j) := by
        change ((algebraMap S (QuadraticAlgebra S δ 0) (a j)) *
          (⟨u j, v j⟩ : QuadraticAlgebra S δ 0) ^ 2).im =
            2 * (a j * u j * v j)
        rw [pow_two]
        change a j * (u j * v j + v j * u j + 0 * v j * v j) +
          0 * (u j * u j + δ * v j * v j) +
          0 * 0 * (u j * v j + v j * u j + 0 * v j * v j) = 2 * (a j * u j * v j)
        ring
      simp only [hTerm, ← Finset.mul_sum]
      change 2 * pairing a u v = 0
      rw [ho, mul_zero]

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1.H4 := by
  intro K _ a b h hAn
  let R := MvPolynomial (Fin 8) K
  let E := FractionRing R
  let pivot : Fin 10 := Fin.castSucc (Fin.last 8)
  let δ : E := -(algebraMap K E (b pivot))⁻¹ *
    (algebraMap K E (b (Fin.last 9)) + ∑ k : Fin 8,
      algebraMap K E (b k.castSucc.castSucc) * (algebraMap R E (X k)) ^ 2)
  let p : R := C ((b pivot)⁻¹ * b (Fin.last 9)) + ∑ k : Fin 8,
    C ((b pivot)⁻¹ * b k.castSucc.castSucc) * X k ^ 2
  change HasPair (C ∘ a) p at h
  have hp : algebraMap R E p = -δ := by
    change algebraMap R E p =
      -(-(algebraMap K E (b pivot))⁻¹ *
        (algebraMap K E (b (Fin.last 9)) + ∑ k : Fin 8,
          algebraMap K E (b k.castSucc.castSucc) * (algebraMap R E (X k)) ^ 2))
    rw [neg_mul, neg_neg, mul_add, Finset.mul_sum]
    simp only [p, map_add, map_sum, map_mul, map_pow]
    have hC (c : K) : algebraMap R E (C c) = algebraMap K E c := rfl
    simp only [hC, map_inv₀, mul_assoc]
  obtain ⟨u, v, hs, ho, hv⟩ := h
  let f : R →+* E := algebraMap R E
  have hf : Function.Injective f := IsFractionRing.injective R E
  have hpair : HasPair (algebraMap K E ∘ a) (-δ) := by
    change HasPair (f ∘ (C ∘ a)) (-δ)
    refine ⟨f ∘ u, f ∘ v, ?_, ?_, ?_⟩
    · rw [map_value, map_value, hs, map_mul, hp]
    · rw [map_pairing, ho, map_zero]
    · rw [map_value]
      exact fun h0 => hv (hf (h0.trans (map_zero f).symm))
  obtain ⟨x, hx, hval⟩ := value_pair_to_isotropy (algebraMap K E ∘ a) δ hpair
  exact hx (hAn x hval)
