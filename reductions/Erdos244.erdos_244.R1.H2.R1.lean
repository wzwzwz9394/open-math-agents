import OMAReductions.R_Erdos244_erdos_244_R1

namespace OMA.R_Erdos244_erdos_244_R1_H2_R1

open Finset
open scoped Classical

private lemma countInside (S T : Finset ℕ) (h : T ⊆ S) :
    (∑ x ∈ S, if x ∈ T then (1 : ℕ) else 0) = T.card := by
  have e : S.filter (fun x => x ∈ T) = T := by
    ext x
    simp only [mem_filter, and_iff_right_of_imp (fun hx => h hx)]
  rw [sum_boole, e]
  simp

private lemma overlap (S I : Finset ℕ) (F : ℕ → Finset ℕ)
    (h : ∀ i ∈ I, F i ⊆ S) :
    (∑ i ∈ I, (F i).card) ^ 2 ≤
      S.card * ∑ i ∈ I, ∑ j ∈ I, (F i ∩ F j).card := by
  let w := fun (x i : ℕ) => if x ∈ F i then (1 : ℕ) else 0
  have first : (∑ x ∈ S, ∑ i ∈ I, w x i) = ∑ i ∈ I, (F i).card := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => countInside S _ (h i hi)
  have second : (∑ x ∈ S, (∑ i ∈ I, w x i) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, (F i ∩ F j).card := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← countInside S (F i ∩ F j) (fun _ hx => h i hi (mem_inter.mp hx).1)]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ F i <;> simp [w, hx]
  rw [← first, ← second]
  exact sq_sum_le_card_mul_sum_sq

/-- First moment. The logarithmic number of shifts compensates for prime sparsity. -/
def H1 : Prop :=
  ∀ C : ℝ, 1 < C → ∃ A M : ℕ, ∀ N : ℕ, M ≤ N →
    N ≤ A * (((range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)).card * ((range (N / 2)).filter Nat.Prime).card)

/-- Total pair correlations, including the diagonal and repeated floors. -/
def H2 : Prop :=
  ∀ C : ℝ, 1 < C → ∃ B M : ℕ, ∀ N : ℕ, M ≤ N →
    let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
    let layer := fun k : ℕ => ((range (N / 2)).filter Nat.Prime).image (fun p => p + ⌊C ^ k⌋₊)
    (∑ i ∈ I, ∑ j ∈ I,
      (layer i ∩ layer j).card) ≤ B * N

theorem main : H1 → H2 → OMA.R_Erdos244_erdos_244_R1.H2 := by
  intro h₁ h₂ C hC
  obtain ⟨A, M, ha⟩ := h₁ C hC
  obtain ⟨B, L, hb⟩ := h₂ C hC
  refine ⟨A ^ 2 * B + 1, max (max M L) 1, by omega, ?_⟩
  intro N hn
  let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
  let layer := fun k : ℕ => ((range (N / 2)).filter Nat.Prime).image (fun p => p + ⌊C ^ k⌋₊)
  let S := (range N).filter (fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ p + ⌊C ^ k⌋₊ = m)
  have sub : ∀ i ∈ I, layer i ⊆ S := by
    intro i hi x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    have hsmall := (mem_filter.mp hi).2
    have := mem_range.mp hp'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), p, i, hprime, rfl⟩
  have size : ∀ i : ℕ, (layer i).card = ((range (N / 2)).filter Nat.Prime).card :=
    fun _ => card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  have bound := (overlap S _ _ sub).trans (Nat.mul_le_mul_left _ (hb N (by omega)))
  simp only [size, sum_const, smul_eq_mul] at bound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
  change N * N ≤ (A ^ 2 * B + 1) * S.card * N
  calc
    _ = N ^ 2 := (sq N).symm
    _ ≤ _ := Nat.pow_le_pow_left (ha N (by omega)) 2
    _ = _ := mul_pow _ _ 2
    _ ≤ _ := Nat.mul_le_mul_left (A ^ 2) bound
    _ = A ^ 2 * B * S.card * N := by ring
    _ ≤ _ := by gcongr <;> omega

end OMA.R_Erdos244_erdos_244_R1_H2_R1
