import FormalConjectures.GreensOpenProblems.«60»

/-!
# Unconditional `|A + A| ≥ |A| + 1` Small-Set Discharge and Parity Split for Green's Problem 60 (`R3`)

Unconditionally proves that every finite set `A : Finset ℕ` with `2 ≤ A.card` satisfies
`A.card + 1 ≤ (A + A).card` (the image `{a_min + x | x ∈ A}` has size `A.card`, and `a_max + a_max`
lies strictly above every element of that image).

Consequently, for any threshold `K ≥ 2`, taking `c' = min c (Real.log (1 + 1 / K) / Real.log K) > 0`
automatically satisfies `(A.card : ℝ) ^ (1 + c') ≤ (A + A).card` for all `2 ≤ A.card ≤ K`. This
discharges all bounded cardinalities and splits `K < A.card` into even (`H1`) and odd (`H2`)
cardinalities.
-/

namespace OMA.R_Green60_green_60_R3

open scoped Pointwise

private lemma card_add_one_le_sumset {A : Finset ℕ} (h2 : 2 ≤ A.card) :
    A.card + 1 ≤ (A + A).card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let m := A.min' hne
  let M := A.max' hne
  have hm : m ∈ A := Finset.min'_mem A hne
  have hM : M ∈ A := Finset.max'_mem A hne
  have hm_lt_M : m < M := by
    have hle : m ≤ M := Finset.min'_le A M hM
    have hne_mM : m ≠ M := by
      intro heq
      have hsub : A ⊆ {m} := by
        intro x hx
        have h1 : m ≤ x := Finset.min'_le A x hx
        have h2' : x ≤ M := Finset.le_max' A x hx
        rw [Finset.mem_singleton]
        omega
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    omega
  let img := A.image (fun x => m + x)
  have hsub : insert (M + M) img ⊆ A + A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_image, img] at hy
    rcases hy with rfl | ⟨x, hx, rfl⟩
    · exact Finset.add_mem_add hM hM
    · exact Finset.add_mem_add hm hx
  have hnotmem : M + M ∉ img := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxEq⟩
    have hxM : x ≤ M := Finset.le_max' A x hx
    omega
  have hcard_img : img.card = A.card :=
    Finset.card_image_of_injective A (fun x y h => by omega)
  have hcard_ins : (insert (M + M) img).card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, hcard_img]
  rw [← hcard_ins]
  exact Finset.card_le_card hsub

/-- Large even-cardinality square sets in Green's Open Problem 60. -/
def H1 : Prop :=
  ∃ (c : ℝ) (K : ℕ), 0 < c ∧ 2 ≤ K ∧
    ∀ A : Finset ℕ, (∀ a ∈ A, IsSquare a) → K < A.card → Even A.card →
      ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c)

/-- Large odd-cardinality square sets in Green's Open Problem 60. -/
def H2 : Prop :=
  ∃ (c : ℝ) (K : ℕ), 0 < c ∧ 2 ≤ K ∧
    ∀ A : Finset ℕ, (∀ a ∈ A, IsSquare a) → K < A.card → Odd A.card →
      ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c)

theorem main : H1 → H2 → type_of% @Green60.green_60 := by
  rintro ⟨c1, K1, hc1, hK1, h1⟩ ⟨c2, K2, hc2, hK2, h2⟩
  let K : ℕ := max K1 K2
  have hK : 2 ≤ K := le_trans hK1 (le_max_left _ _)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
  have hlog1 : 0 < Real.log (1 + 1 / (K : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  let c0 : ℝ := Real.log (1 + 1 / (K : ℝ)) / Real.log (K : ℝ)
  have hc0 : 0 < c0 := div_pos hlog1 hlogK
  let c : ℝ := min (min c1 c2) c0
  have hc : 0 < c := lt_min (lt_min hc1 hc2) hc0
  refine ⟨c, hc, fun A hsq hA2 => ?_⟩
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by linarith
  by_cases hbig : K < A.card
  · have hbig1 : K1 < A.card := lt_of_le_of_lt (le_max_left _ _) hbig
    have hbig2 : K2 < A.card := lt_of_le_of_lt (le_max_right _ _) hbig
    rcases Nat.even_or_odd A.card with hev | hodd
    · have hcle : c ≤ c1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hpow : (A.card : ℝ) ^ (1 + c) ≤ (A.card : ℝ) ^ (1 + c1) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      exact le_trans hpow (h1 A hsq hbig1 hev)
    · have hcle : c ≤ c2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hpow : (A.card : ℝ) ^ (1 + c) ≤ (A.card : ℝ) ^ (1 + c2) :=
        Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      exact le_trans hpow (h2 A hsq hbig2 hodd)
  · have hleK : A.card ≤ K := Nat.le_of_not_lt hbig
    have hleKR : (A.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hleK
    have hcle0 : c ≤ c0 := min_le_right _ _
    have hKc0 : (K : ℝ) ^ c0 = 1 + 1 / (K : ℝ) := by
      rw [Real.rpow_def_of_pos hKpos]
      have hmul : Real.log (K : ℝ) * c0 = Real.log (1 + 1 / (K : ℝ)) := by
        dsimp [c0]
        exact mul_div_cancel₀ _ hlogK.ne'
      rw [hmul, Real.exp_log (by positivity)]
    have hAc : (A.card : ℝ) ^ c ≤ 1 + 1 / (K : ℝ) := by
      calc
        (A.card : ℝ) ^ c ≤ (K : ℝ) ^ c := Real.rpow_le_rpow hApos.le hleKR hc.le
        _ ≤ (K : ℝ) ^ c0 := Real.rpow_le_rpow_of_exponent_le (by linarith) hcle0
        _ = 1 + 1 / (K : ℝ) := hKc0
    have hsumset : (A.card : ℝ) + 1 ≤ ((A + A).card : ℝ) := by
      exact_mod_cast card_add_one_le_sumset hA2
    have hprod : (A.card : ℝ) * (1 + 1 / (K : ℝ)) ≤ (A.card : ℝ) + 1 := by
      have hdiv : (A.card : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr hleKR
      have hmul : (A.card : ℝ) * (1 + 1 / (K : ℝ)) = (A.card : ℝ) + (A.card : ℝ) / (K : ℝ) := by
        ring
      linarith
    calc
      (A.card : ℝ) ^ (1 + c) = (A.card : ℝ) ^ (1 : ℝ) * (A.card : ℝ) ^ c :=
        Real.rpow_add hApos 1 c
      _ = (A.card : ℝ) * (A.card : ℝ) ^ c := by rw [Real.rpow_one]
      _ ≤ (A.card : ℝ) * (1 + 1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hAc hApos.le
      _ ≤ (A.card : ℝ) + 1 := hprod
      _ ≤ ((A + A).card : ℝ) := hsumset

end OMA.R_Green60_green_60_R3
