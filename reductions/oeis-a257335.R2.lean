import OMAStatements.S_oeis_a257335

/-!
# Reduction oeis-a257335.R2

A missing label v > 1 excludes every multiple of v. Indeed every proper
divisor above one of a newly assigned label would itself have been eligible
if still unused. The initial labels 2 through 5 also respect this property.

Use a quantitative bound at scale d: for all sufficiently large M, the
first d*M labels fit below or at (d+1)*M. The two tasks are a coarse
factor-two bound for a greedy construction and a uniform improvement
from scale d to d+1. At scale v the v*M labels and the M forbidden
multiples would together need v*M+M slots, one more than available.
These growth bounds are sufficient conditions. Coverage alone need not
imply such a rate for a general enumeration.
Credit: @TheBeems
-/

namespace OMA.R_oeis_a257335_R2

open OMA.S_oeis_a257335

private theorem missing {a : ℕ → ℕ} (hs : ∀ i < 4, a i = i + 2)
    (hg : ∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    {v : ℕ} (hv : 1 < v) (hm : ∀ i, a i ≠ v) (i : ℕ) : ¬ v ∣ a i := by
  intro h
  by_cases hi : i < 4
  · have hle := Nat.le_of_dvd (by rw [hs i hi]; omega : 0 < a i) h
    rw [hs i hi] at hle
    exact hm (v - 2) (by rw [hs (v - 2) (by omega)]; omega)
  have hl := hg i (by omega)
  have he : Eligible a i v := by
    refine ⟨hv, fun j _ => hm j, ?_⟩
    intro j hj adj
    by_contra bad
    obtain ⟨q, hq, hqv, hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hqv.trans h, hqj⟩ (hl.1.2.2 j hj adj)
  exact hm i (le_antisymm (hl.2 he) (Nat.le_of_dvd (by
    have : 1 < a i := hl.1.1
    omega) h))

private theorem counting {a : ℕ → ℕ} {v M : ℕ} (ha : Function.Injective a)
    (hLabels : ∀ i, 1 < a i) (hv : 1 < v) (hAvoid : ∀ i, ¬ v ∣ a i)
    (hM : 0 < M) (hBound : ∀ i < v * M, a i ≤ v * M + M) : False := by
  let A := (Finset.range (v * M)).image a
  let B := (Finset.Icc 1 M).image (fun j : ℕ => v * j)
  have hv0 : 0 < v := by omega
  have hMul : Function.Injective (fun j : ℕ => v * j) := by
    intro i j h
    change v * i = v * j at h
    exact Nat.eq_of_mul_eq_mul_left hv0 h
  have hA : A.card = v * M := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ ha, Finset.card_range]
  have hB : B.card = M := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ hMul, Nat.card_Icc] <;> omega
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hxB
    exact hAvoid i ⟨j, hjx.symm⟩
  have hs : A ∪ B ⊆ Finset.Icc 2 (v * M + M) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨hLabels i, hBound i (Finset.mem_range.mp hi)⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
      have hlo : v ≤ v * j := by simpa using Nat.mul_le_mul_left v hj1
      have hhi : v * j ≤ v * M := Nat.mul_le_mul_left v hjM
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, hA, hB, Nat.card_Icc] at hc
  omega

/-- Construct a greedy labeling with an eventual factor-two envelope. -/
def H1 : Prop := ∃ a : ℕ → ℕ, (∀ i < 4, a i = i + 2) ∧
    (∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
    ∃ K : ℕ, ∀ M ≥ K, ∀ i < M, a i ≤ M + M

/-- Improve the envelope from ratio 1+1/d to ratio 1+1/(d+1). -/
def H2 : Prop := ∀ a : ℕ → ℕ, (∀ i < 4, a i = i + 2) →
    (∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ d : ℕ, 0 < d →
    (∃ K : ℕ, ∀ M ≥ K, ∀ i < d * M, a i ≤ d * M + M) →
    ∃ L : ℕ, ∀ M ≥ L, ∀ i < (d + 1) * M, a i ≤ (d + 1) * M + M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257335.main := by
  rintro ⟨a, hs, hg, hb⟩ hstep
  refine ⟨a, hs 0 (by decide), hs 1 (by decide), hs 2 (by decide),
    hs 3 (by decide), hg, ?_⟩
  have hgt (i : ℕ) : 1 < a i := by
    by_cases h : i < 4
    · rw [hs i h]
      omega
    · exact (hg i (by omega)).1.1
  have sep {i j : ℕ} (h : i < j) : a i ≠ a j := by
    by_cases hj : j < 4
    · rw [hs i (by omega), hs j hj]
      omega
    · exact (hg j (by omega)).1.2.1 i h
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (sep h hij).elim
    · exact h
    · exact (sep h hij.symm).elim
  have bound (d : ℕ) (hd : 0 < d) :
      ∃ K : ℕ, ∀ M ≥ K, ∀ i < d * M, a i ≤ d * M + M := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases h : d = 0
      · subst d
        simpa using hb
      · exact hstep a hs hg d (by omega) (ih (by omega))
  intro v hv
  by_contra! hm
  obtain ⟨K, hK⟩ := bound v (by omega)
  exact counting hinj hgt hv (missing hs hg hv hm) (show 0 < K + 1 by omega)
    (hK (K + 1) (by omega))

end OMA.R_oeis_a257335_R2
