import OMAReductions.R_Erdos1004_erdos_1004_R1

namespace OMA.R_Erdos1004_erdos_1004_R1_H2_R2

open Filter Finset
open scoped Classical

/-- A finite union bound for translating a set of exceptional endpoints back
to all starts that can see them in the next L positions. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (L : ℕ),
    ((Icc 1 L).biUnion fun i => S.image fun x => x - i).card ≤ L * S.card

theorem translate_bound : H1 := by
  intro S L
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ Icc 1 L, S.card := sum_le_sum fun _ _ => card_image_le
    _ = L * S.card := by simp [Nat.card_Icc]

/-- Uniform single-shift estimate. The two powers of the length pay for
the possible shifts and the possible positions of the left endpoint. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ k : ℕ in atTop,
    ∀ h : ℕ, 1 ≤ h → h < k ^ d →
      (k ^ d) ^ 2 * ((Icc 1 (2 ^ k + k ^ d)).filter fun x => Nat.totient x = Nat.totient (x + h)).card ≤ 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos1004_erdos_1004_R1.H2 := by
  intro bound estimates d hd
  filter_upwards [estimates d hd] with k hk
  let L := k ^ d
  let X := 2 ^ k
  let hits := fun h : ℕ => (Icc 1 (X + L)).filter fun x => Nat.totient x = Nat.totient (x + h)
  let S := (Ico 1 L).biUnion hits
  let B := (Icc 1 L).biUnion fun i => S.image fun x => x - i
  have small : B.card ≤ X := by
    calc
      B.card ≤ L * S.card := bound S L
      _ ≤ L * ∑ h ∈ Ico 1 L, (hits h).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ L * ∑ _h ∈ Ico 1 L, X / L ^ 2 := by
        apply Nat.mul_le_mul_left
        apply sum_le_sum
        intro h hh
        obtain ⟨h1, hL⟩ := mem_Ico.mp hh
        exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < L) 2)).mpr
          (by rw [Nat.mul_comm]; exact hk h h1 hL)
      _ ≤ L ^ 2 * (X / L ^ 2) := by
        rw [sum_const, smul_eq_mul, Nat.card_Ico, pow_two L, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ X := Nat.mul_div_le _ _
  have outside : ¬ range (X + 1) ⊆ B := by
    intro sub
    have hc := card_le_card sub
    rw [card_range] at hc
    omega
  obtain ⟨n, hn, hnB⟩ := Finset.not_subset.mp outside
  refine ⟨n, Nat.le_of_lt_succ (mem_range.mp hn), ?_⟩
  have avoid : ∀ a b : ℕ, n + 1 ≤ a → a < b → b ≤ n + L →
      Nat.totient a ≠ Nat.totient b := by
    intro a b ha hab hb he
    have nx : n ≤ X := Nat.le_of_lt_succ (mem_range.mp hn)
    apply hnB
    refine mem_biUnion.mpr ⟨a - n, mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_image.mpr ⟨a, ?_, by omega⟩⟩
    refine mem_biUnion.mpr ⟨b - a, mem_Ico.mpr ⟨by omega, by omega⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    rwa [Nat.add_sub_of_le hab.le]
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (avoid a b ha.1 h hb.2 he).elim
  · exact h
  · exact (avoid b a hb.1 h ha.2 he.symm).elim

end OMA.R_Erdos1004_erdos_1004_R1_H2_R2
