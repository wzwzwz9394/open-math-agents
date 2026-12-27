import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R4

-- Step Hadamard.HadamardConjecture.R1.H3.R1.H3.R4.H1
-- Credit: @benfavre

open Finset Matrix
open scoped BigOperators Classical

section CharHelpers

private noncomputable def qchar (E : Type*) [Field E] [Fintype E] (x : E) : ℝ :=
  (quadraticChar E x : ℝ)

private lemma qchar_zero (E : Type*) [Field E] [Fintype E] : qchar E 0 = 0 := by
  simp [qchar]

private lemma qchar_one (E : Type*) [Field E] [Fintype E] : qchar E 1 = 1 := by
  simp [qchar]

private lemma qchar_mul {E : Type*} [Field E] [Fintype E] (a b : E) :
    qchar E (a * b) = qchar E a * qchar E b := by
  simp [qchar, map_mul]

private lemma qchar_pm {E : Type*} [Field E] [Fintype E] {a : E} (ha : a ≠ 0) :
    qchar E a = 1 ∨ qchar E a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [qchar, h]

private lemma qchar_sq {E : Type*} [Field E] [Fintype E] {a : E} (ha : a ≠ 0) :
    qchar E a * qchar E a = 1 := by
  rcases qchar_pm ha with h | h <;> simp [h]

private lemma qchar_eq_one_iff {E : Type*} [Field E] [Fintype E] {a : E} (ha : a ≠ 0) :
    qchar E a = 1 ↔ IsSquare a := by
  rw [← quadraticChar_one_iff_isSquare ha]
  simp only [qchar]
  exact_mod_cast Iff.rfl

private lemma qchar_sum_zero {E : Type*} [Field E] [Fintype E] (hE : ringChar E ≠ 2) :
    ∑ x : E, qchar E x = 0 := by
  simp only [qchar, ← Int.cast_sum]
  rw [quadraticChar_sum_zero hE]
  simp

private lemma card_subtype_ne_add_one {E : Type*} [Fintype E] [DecidableEq E] (a : E) :
    Fintype.card {x : E // x ≠ a} + 1 = Fintype.card E := by
  have h1 : Fintype.card {x : E // x ≠ a} = (univ.erase a).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [ne_comm]
  rw [h1, card_erase_of_mem (mem_univ a), card_univ]
  have _ : Nonempty E := ⟨a⟩
  have hpos : 0 < Fintype.card E := Fintype.card_pos
  omega

private lemma qchar_neg_one_of_mod4_eq_three {E : Type*} [Field E] [Fintype E]
    (_hE : ringChar E ≠ 2) (h4 : Fintype.card E % 4 = 3) :
    qchar E (-1) = -1 := by
  have hnsq : ¬ IsSquare (-1 : E) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  have h := (quadraticChar_neg_one_iff_not_isSquare (F := E) (a := -1)).mpr hnsq
  simp [qchar, h]

private lemma qchar_neg_one_of_mod4_eq_one {E : Type*} [Field E] [Fintype E]
    (h4 : Fintype.card E % 4 = 1) :
    qchar E (-1) = 1 := by
  have hsq : IsSquare (-1 : E) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  have hne : (-1 : E) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact (qchar_eq_one_iff hne).mpr hsq

private lemma qchar_neg_of_mod4_eq_three {E : Type*} [Field E] [Fintype E]
    (hE : ringChar E ≠ 2) (h4 : Fintype.card E % 4 = 3) (x : E) :
    qchar E (-x) = -qchar E x := by
  rw [← neg_one_mul, qchar_mul, qchar_neg_one_of_mod4_eq_three hE h4]
  ring

private lemma qchar_neg_of_mod4_eq_one {E : Type*} [Field E] [Fintype E]
    (h4 : Fintype.card E % 4 = 1) (x : E) :
    qchar E (-x) = qchar E x := by
  rw [← neg_one_mul, qchar_mul, qchar_neg_one_of_mod4_eq_one h4]
  ring

private lemma sum_qchar_sub_right {E : Type*} [Field E] [Fintype E] (hE : ringChar E ≠ 2)
    (a : E) : ∑ x : E, qchar E (x - a) = 0 := by
  have h := Fintype.sum_equiv (Equiv.subRight a) (fun x : E => qchar E (x - a)) (fun u => qchar E u)
    (fun _ => rfl)
  rw [h, qchar_sum_zero hE]

private lemma sum_qchar_sub_left {E : Type*} [Field E] [Fintype E] (hE : ringChar E ≠ 2)
    (a : E) : ∑ x : E, qchar E (a - x) = 0 := by
  have h := Fintype.sum_equiv (Equiv.subLeft a) (fun x : E => qchar E (a - x)) (fun u => qchar E u)
    (fun _ => rfl)
  rw [h, qchar_sum_zero hE]

private lemma sum_qchar_mul_shift {E : Type*} [Field E] [Fintype E]
    (hE : ringChar E ≠ 2) (a b : E) :
    ∑ x : E, qchar E (x - a) * qchar E (x - b) =
      if a = b then (Fintype.card E : ℝ) - 1 else -1 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hpt : ∀ x : E, qchar E (x - a) * qchar E (x - a) = if x = a then 0 else 1 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [qchar_zero]
      · rw [if_neg hxa, qchar_sq (sub_ne_zero.mpr hxa)]
    simp_rw [hpt]
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (univ.filter (fun x : E => x ≠ a)).card + 1 = Fintype.card E := by
      have he : univ.filter (fun x : E => x ≠ a) = univ.erase a := by ext x; simp [ne_comm]
      rw [he, card_erase_of_mem (mem_univ a), card_univ]
      have hpos : 0 < Fintype.card E := Fintype.card_pos
      omega
    have hcast : ((univ.filter (fun x : E => x ≠ a)).card : ℝ) + 1 = (Fintype.card E : ℝ) := by
      exact_mod_cast hcard
    linarith
  · rw [if_neg hab]
    have h1 := Fintype.sum_equiv (Equiv.subRight a)
      (fun x : E => qchar E (x - a) * qchar E (x - b))
      (fun u : E => qchar E u * qchar E (u + (a - b)))
      (fun x => by
        change qchar E (x - a) * qchar E (x - b) = qchar E (x - a) * qchar E (x - a + (a - b))
        congr 2
        ring)
    rw [h1]
    set d : E := a - b
    have hd : d ≠ 0 := sub_ne_zero.mpr hab
    rw [← add_sum_erase _ _ (mem_univ (0 : E)), qchar_zero, zero_mul, zero_add]
    have hterm : ∀ u ∈ univ.erase (0 : E),
        qchar E u * qchar E (u + d) = qchar E (1 + d * u⁻¹) := by
      intro u hu
      have hu0 : u ≠ 0 := (mem_erase.mp hu).1
      have hmul : u * (u + d) = (u * u) * (1 + d * u⁻¹) := by field_simp [hu0]
      rw [← qchar_mul, hmul, qchar_mul, qchar_mul, qchar_sq hu0, one_mul]
    rw [sum_congr rfl hterm]
    have hbij :
        ∑ u ∈ univ.erase (0 : E), qchar E (1 + d * u⁻¹) =
          ∑ w ∈ univ.erase (1 : E), qchar E w := by
      refine sum_nbij (fun u => 1 + d * u⁻¹) ?_ ?_ ?_ ?_
      · intro u hu
        have hu0 : u ≠ 0 := (mem_erase.mp hu).1
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        intro heq
        have hdz : d * u⁻¹ = 0 := by linear_combination heq
        exact (mul_ne_zero hd (inv_ne_zero hu0)) hdz
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : d * u₁⁻¹ = d * u₂⁻¹ := by linear_combination heq
        have h2 : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hd h1
        exact inv_injective h2
      · intro w hw
        simp only [mem_coe, mem_erase, mem_univ, and_true] at hw
        have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
        refine ⟨d * (w - 1)⁻¹, ?_, ?_⟩
        · simp only [mem_coe, mem_erase, mem_univ, and_true]
          exact mul_ne_zero hd (inv_ne_zero hw1)
        · dsimp only
          field_simp [hd, hw1]
          ring
      · intro _ _; rfl
    rw [hbij]
    have htot := qchar_sum_zero hE
    rw [← add_sum_erase _ _ (mem_univ (1 : E)), qchar_one] at htot
    linarith

private noncomputable def sigma (K : Type*) [Field K] [Fintype K] [DecidableEq K] (u : K) : ℝ :=
  qchar K u - if u = 0 then 1 else 0

private lemma sigma_pm {K : Type*} [Field K] [Fintype K] [DecidableEq K] (u : K) :
    sigma K u = 1 ∨ sigma K u = -1 := by
  by_cases hu : u = 0
  · subst hu; right; simp [sigma, qchar_zero]
  · simp only [sigma, if_neg hu, sub_zero]
    exact qchar_pm hu

private lemma sum_sigma_sub_right {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (a : K) :
    ∑ u : K, sigma K (u - a) = -1 := by
  simp only [sigma, sum_sub_distrib, sum_qchar_sub_right hK a]
  have h1 : (∑ u : K, if u - a = 0 then (1 : ℝ) else 0) = 1 := by
    have : ∀ u : K, (if u - a = 0 then (1 : ℝ) else 0) = if u = a then 1 else 0 := by
      intro u; simp [sub_eq_zero]
    simp_rw [this]
    simp
  rw [h1]
  ring

private lemma sum_sigma_sub_left {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (a : K) :
    ∑ u : K, sigma K (a - u) = -1 := by
  simp only [sigma, sum_sub_distrib, sum_qchar_sub_left hK a]
  have h1 : (∑ u : K, if a - u = 0 then (1 : ℝ) else 0) = 1 := by
    have : ∀ u : K, (if a - u = 0 then (1 : ℝ) else 0) = if u = a then 1 else 0 := by
      intro u; simp [sub_eq_zero, eq_comm]
    simp_rw [this]
    simp
  rw [h1]
  ring

private lemma sum_sigma_mul_same {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3) (a b : K) :
    ∑ u : K, sigma K (u - a) * sigma K (u - b) =
      if a = b then (Fintype.card K : ℝ) else -1 := by
  have hexp : ∀ u : K,
      sigma K (u - a) * sigma K (u - b) =
        qchar K (u - a) * qchar K (u - b) -
        (if u = b then qchar K (u - a) else 0) -
        (if u = a then qchar K (u - b) else 0) +
        (if u = a ∧ u = b then 1 else 0) := by
    intro u
    simp only [sigma]
    by_cases hua : u = a <;> by_cases hub : u = b <;>
      simp [hua, hub, sub_eq_zero, qchar_zero]
    · by_cases hab : a = b <;> simp [hab] <;> ring
    · by_cases hab : a = b <;> simp [hab] <;> ring
    · by_cases hba : b = a <;> simp [hba] <;> ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
  rw [sum_qchar_mul_shift hK a b]
  have h1 : (∑ u : K, if u = b then qchar K (u - a) else 0) = qchar K (b - a) := by simp
  have h2 : (∑ u : K, if u = a then qchar K (u - b) else 0) = qchar K (a - b) := by simp
  have h3 : (∑ u : K, if u = a ∧ u = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      refine sum_eq_zero (fun u _ => ?_)
      rw [if_neg]; rintro ⟨rfl, h⟩; exact hab h
  rw [h1, h2, h3]
  have hneg : qchar K (b - a) = -qchar K (a - b) := by
    rw [show b - a = -(a - b) by ring, qchar_neg_of_mod4_eq_three hK h4]
  rw [hneg]
  by_cases hab : a = b <;> simp [hab]

private lemma sum_sigma_mul_same_left {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3) (a b : K) :
    ∑ u : K, sigma K (a - u) * sigma K (b - u) =
      if a = b then (Fintype.card K : ℝ) else -1 := by
  have heq : ∑ u : K, sigma K (a - u) * sigma K (b - u) =
      ∑ v : K, sigma K (v - (-a)) * sigma K (v - (-b)) := by
    refine Fintype.sum_equiv (Equiv.neg K) _ _ (fun u => ?_)
    change sigma K (a - u) * sigma K (b - u) = sigma K (-u - -a) * sigma K (-u - -b)
    have h1 : a - u = -u - -a := by ring
    have h2 : b - u = -u - -b := by ring
    rw [h1, h2]
  rw [heq, sum_sigma_mul_same hK h4 (-a) (-b)]
  simp

private lemma sum_sigma_mul_opp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3) (a b : K) :
    ∑ u : K, sigma K (u - a) * sigma K (b - u) =
      if a = b then 2 - (Fintype.card K : ℝ) else 1 + 2 * qchar K (a - b) := by
  have hexp : ∀ u : K,
      sigma K (u - a) * sigma K (b - u) =
        -(qchar K (u - a) * qchar K (u - b)) -
        (if u = b then qchar K (u - a) else 0) +
        (if u = a then qchar K (u - b) else 0) +
        (if u = a ∧ u = b then 1 else 0) := by
    intro u
    simp only [sigma]
    have hq : qchar K (b - u) = -qchar K (u - b) := by
      rw [show b - u = -(u - b) by ring, qchar_neg_of_mod4_eq_three hK h4]
    rw [hq]
    by_cases hua : u = a
    · subst hua
      by_cases hub : u = b
      · subst hub; simp [qchar_zero]
      · have hne : b - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hub)
        simp [hub, hne, qchar_zero]
    · by_cases hub : u = b
      · subst hub; simp [hua, sub_eq_zero, qchar_zero]
      · have hne1 : u - a ≠ 0 := sub_ne_zero.mpr hua
        have hne2 : b - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hub)
        simp [hua, hub, hne1, hne2]
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  rw [sum_qchar_mul_shift hK a b]
  have h1 : (∑ u : K, if u = b then qchar K (u - a) else 0) = qchar K (b - a) := by simp
  have h2 : (∑ u : K, if u = a then qchar K (u - b) else 0) = qchar K (a - b) := by simp
  have h3 : (∑ u : K, if u = a ∧ u = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      refine sum_eq_zero (fun u _ => ?_)
      rw [if_neg]; rintro ⟨rfl, h⟩; exact hab h
  rw [h1, h2, h3]
  have hneg : qchar K (b - a) = -qchar K (a - b) := by
    rw [show b - a = -(a - b) by ring, qchar_neg_of_mod4_eq_three hK h4]
  rw [hneg]
  by_cases hab : a = b
  · subst hab; simp [qchar_zero]; ring
  · simp only [if_neg hab]; ring

end CharHelpers

section MathonBlocks

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

private noncomputable def matS0 : Matrix (K × K) (K × K) ℝ :=
  fun x y => qchar K (y.1 - x.1) * qchar K (y.2 - x.2) +
    (if x.2 = y.2 then 1 else 0) - (if x.1 = y.1 then 1 else 0)

private noncomputable def matSc (c : K) : Matrix (K × K) (K × K) ℝ :=
  fun x y => sigma K (y.2 - x.2 - c * (x.1 + y.1))

private noncomputable def matSinf : Matrix (K × K) (K × K) ℝ :=
  fun x y => sigma K (x.1 - y.2)

private abbrev MathonIdx := {r : K // r ≠ 0} ⊕ Bool

private def mathonInv : MathonIdx K → MathonIdx K
  | Sum.inl ⟨r, hr⟩ => Sum.inl ⟨-r, neg_ne_zero.mpr hr⟩
  | Sum.inr b => Sum.inr (!b)

private noncomputable def matM : MathonIdx K → Matrix (K × K) (K × K) ℝ
  | Sum.inl ⟨r, _⟩ =>
      if IsSquare r then matSc K r else (matSc K (-r))ᵀ
  | Sum.inr false => matSinf K
  | Sum.inr true => (matSinf K)ᵀ

variable {K}

private lemma mathonInv_involutive (i : MathonIdx K) : mathonInv K (mathonInv K i) = i := by
  rcases i with ⟨r, hr⟩ | b
  · simp [mathonInv]
  · cases b <;> rfl

private lemma isSquare_neg_iff_not (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {r : K} (hr : r ≠ 0) : IsSquare (-r) ↔ ¬ IsSquare r := by
  have hne : -r ≠ 0 := neg_ne_zero.mpr hr
  rw [← qchar_eq_one_iff hne, ← qchar_eq_one_iff hr, qchar_neg_of_mod4_eq_three hK h4]
  rcases qchar_pm hr with h | h <;> simp [h] <;> norm_num

private lemma matS0_transpose (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3) :
    (matS0 K)ᵀ = matS0 K := by
  ext x y
  simp only [transpose_apply, matS0]
  have h1 : qchar K (x.1 - y.1) = -qchar K (y.1 - x.1) := by
    rw [show x.1 - y.1 = -(y.1 - x.1) by ring, qchar_neg_of_mod4_eq_three hK h4]
  have h2 : qchar K (x.2 - y.2) = -qchar K (y.2 - x.2) := by
    rw [show x.2 - y.2 = -(y.2 - x.2) by ring, qchar_neg_of_mod4_eq_three hK h4]
  rw [h1, h2]
  by_cases e1 : x.1 = y.1 <;> by_cases e2 : x.2 = y.2 <;> simp [e1, e2, eq_comm]

private lemma matS0_diag (x : K × K) : matS0 K x x = 0 := by
  simp [matS0, qchar_zero]

private lemma matS0_pm {x y : K × K} (hxy : x ≠ y) :
    matS0 K x y = 1 ∨ matS0 K x y = -1 := by
  simp only [matS0]
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h => hxy (Prod.ext h1 h)
    rw [h1, sub_self, qchar_zero, zero_mul, if_neg h2, if_pos rfl]
    right; ring
  · by_cases h2 : x.2 = y.2
    · rw [h2, sub_self, qchar_zero, mul_zero, if_pos rfl, if_neg h1]
      left; ring
    · rw [if_neg h2, if_neg h1, add_zero, sub_zero]
      rcases qchar_pm (sub_ne_zero.mpr (Ne.symm h1)) with a | a <;>
        rcases qchar_pm (sub_ne_zero.mpr (Ne.symm h2)) with b | b <;>
        simp [a, b]

private lemma matM_transpose (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (i : MathonIdx K) : (matM K i)ᵀ = matM K (mathonInv K i) := by
  rcases i with ⟨r, hr⟩ | b
  · simp only [matM, mathonInv]
    by_cases hsq : IsSquare r
    · have hnsq : ¬ IsSquare (-r) := mt (isSquare_neg_iff_not hK h4 hr).mp (not_not.mpr hsq)
      simp [hsq, hnsq]
    · have hsqn : IsSquare (-r) := (isSquare_neg_iff_not hK h4 hr).mpr hsq
      simp [hsq, hsqn]
  · cases b <;> simp [matM, mathonInv]

private lemma matM_pm (i : MathonIdx K) (x y : K × K) :
    matM K i x y = 1 ∨ matM K i x y = -1 := by
  rcases i with ⟨r, _⟩ | b
  · simp only [matM]
    split_ifs
    · exact sigma_pm _
    · exact sigma_pm _
  · cases b <;> exact sigma_pm _

private lemma matS0_rowSum (hK : ringChar K ≠ 2) (x : K × K) :
    ∑ y : K × K, matS0 K x y = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [matS0, sum_sub_distrib, sum_add_distrib]
  have h1 : (∑ a : K, ∑ b : K, qchar K (a - x.1) * qchar K (b - x.2)) = 0 := by
    simp_rw [← mul_sum, sum_qchar_sub_right hK x.2, mul_zero, sum_const_zero]
  have h2 : (∑ a : K, ∑ b : K, if x.2 = b then (1 : ℝ) else 0) = (Fintype.card K : ℝ) := by
    simp [eq_comm]
  have h3 : (∑ a : K, ∑ b : K, if x.1 = a then (1 : ℝ) else 0) = (Fintype.card K : ℝ) := by
    simp [eq_comm]
  rw [h1, h2, h3]
  ring

private lemma matSc_rowSum (hK : ringChar K ≠ 2) (c : K) (x : K × K) :
    ∑ y : K × K, matSc K c x y = -(Fintype.card K : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : K, ∑ b : K, matSc K c x (a, b) = -1 := by
    intro a
    have : ∀ b : K, matSc K c x (a, b) = sigma K (b - (x.2 + c * (x.1 + a))) := by
      intro b; simp only [matSc]; congr 1; ring
    simp_rw [this]
    exact sum_sigma_sub_right hK _
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma matScT_rowSum (hK : ringChar K ≠ 2) (c : K) (x : K × K) :
    ∑ y : K × K, (matSc K c)ᵀ x y = -(Fintype.card K : ℝ) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : K, ∑ b : K, (matSc K c)ᵀ x (a, b) = -1 := by
    intro a
    have : ∀ b : K, (matSc K c)ᵀ x (a, b) = sigma K ((x.2 - c * (a + x.1)) - b) := by
      intro b; simp only [transpose_apply, matSc]; congr 1; ring
    simp_rw [this]
    exact sum_sigma_sub_left hK _
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma matSinf_rowSum (hK : ringChar K ≠ 2) (x : K × K) :
    ∑ y : K × K, matSinf K x y = -(Fintype.card K : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [matSinf, sum_sigma_sub_left hK x.1, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma matSinfT_rowSum (hK : ringChar K ≠ 2) (x : K × K) :
    ∑ y : K × K, (matSinf K)ᵀ x y = -(Fintype.card K : ℝ) := by
  rw [Fintype.sum_prod_type_right]
  simp_rw [transpose_apply, matSinf, sum_sigma_sub_right hK x.2, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma matM_rowSum (hK : ringChar K ≠ 2) (i : MathonIdx K) (x : K × K) :
    ∑ y : K × K, matM K i x y = -(Fintype.card K : ℝ) := by
  rcases i with ⟨r, _⟩ | b
  · simp only [matM]
    split_ifs
    · exact matSc_rowSum hK r x
    · exact matScT_rowSum hK (-r) x
  · cases b
    · exact matSinf_rowSum hK x
    · exact matSinfT_rowSum hK x

private lemma matS0_mul_self (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (x y : K × K) :
    (matS0 K * matS0 K) x y = if x = y then (Fintype.card K : ℝ) ^ 2 - 1 else -1 := by
  rw [mul_apply, Fintype.sum_prod_type]
  have hpt : ∀ a b : K,
      matS0 K x (a, b) * matS0 K (a, b) y =
        (qchar K (a - x.1) * qchar K (a - y.1)) * (qchar K (b - x.2) * qchar K (b - y.2)) +
        qchar K (a - x.1) * (if b = y.2 then qchar K (b - x.2) else 0) -
        (if a = y.1 then qchar K (a - x.1) else 0) * qchar K (b - x.2) +
        (if x.2 = b then 1 else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) -
        (if x.1 = a then 1 else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) +
        (if x.2 = b ∧ b = y.2 then (1 : ℝ) else 0) -
        (if x.2 = b ∧ a = y.1 then (1 : ℝ) else 0) -
        (if x.1 = a ∧ b = y.2 then (1 : ℝ) else 0) +
        (if x.1 = a ∧ a = y.1 then (1 : ℝ) else 0) := by
    intro a b
    simp only [matS0]
    have h1 : qchar K (y.1 - a) = -qchar K (a - y.1) := by
      rw [show y.1 - a = -(a - y.1) by ring, qchar_neg_of_mod4_eq_three hK h4]
    have h2 : qchar K (y.2 - b) = -qchar K (b - y.2) := by
      rw [show y.2 - b = -(b - y.2) by ring, qchar_neg_of_mod4_eq_three hK h4]
    rw [h1, h2]
    by_cases e1 : x.1 = a <;> by_cases e2 : x.2 = b <;>
      by_cases f1 : a = y.1 <;> by_cases f2 : b = y.2 <;>
      simp [e1, e2, f1, f2, qchar_zero] <;> ring
  simp_rw [hpt]
  simp only [sum_add_distrib, sum_sub_distrib]
  have t1 : (∑ a : K, ∑ b : K, (qchar K (a - x.1) * qchar K (a - y.1)) *
      (qchar K (b - x.2) * qchar K (b - y.2))) =
      (if x.1 = y.1 then (Fintype.card K : ℝ) - 1 else -1) *
        (if x.2 = y.2 then (Fintype.card K : ℝ) - 1 else -1) := by
    simp_rw [← mul_sum, sum_qchar_mul_shift hK x.2 y.2]
    rw [← sum_mul, sum_qchar_mul_shift hK x.1 y.1]
    convert rfl
  have t2 : (∑ a : K, ∑ b : K, qchar K (a - x.1) * (if b = y.2 then qchar K (b - x.2) else 0)) = 0 := by
    simp_rw [← mul_sum, ← sum_mul, sum_qchar_sub_right hK x.1, zero_mul]
  have t3 : (∑ a : K, ∑ b : K, (if a = y.1 then qchar K (a - x.1) else 0) * qchar K (b - x.2)) = 0 := by
    simp_rw [← mul_sum, sum_qchar_sub_right hK x.2, mul_zero, sum_const_zero]
  have t4 : (∑ a : K, ∑ b : K, (if x.2 = b then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b))) = 0 := by
    rw [sum_comm]
    have hin : ∀ b : K, ∑ a : K, (if x.2 = b then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) = 0 := by
      intro b
      have : ∀ a : K, (if x.2 = b then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) =
          qchar K (y.1 - a) * ((if x.2 = b then (1 : ℝ) else 0) * qchar K (y.2 - b)) := fun a => by ring
      simp_rw [this, ← sum_mul, sum_qchar_sub_left hK y.1, zero_mul]
    simp_rw [hin, sum_const_zero]
  have t5 : (∑ a : K, ∑ b : K, (if x.1 = a then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b))) = 0 := by
    have hin : ∀ a : K, ∑ b : K, (if x.1 = a then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) = 0 := by
      intro a
      have : ∀ b : K, (if x.1 = a then (1 : ℝ) else 0) * (qchar K (y.1 - a) * qchar K (y.2 - b)) =
          ((if x.1 = a then (1 : ℝ) else 0) * qchar K (y.1 - a)) * qchar K (y.2 - b) := fun b => by ring
      simp_rw [this, ← mul_sum, sum_qchar_sub_left hK y.2, mul_zero]
    simp_rw [hin, sum_const_zero]
  have t6 : (∑ a : K, ∑ b : K, if x.2 = b ∧ b = y.2 then (1 : ℝ) else 0) =
      if x.2 = y.2 then (Fintype.card K : ℝ) else 0 := by
    by_cases h : x.2 = y.2
    · rw [if_pos h]
      have hconst : ∀ a : K, (∑ b : K, if x.2 = b ∧ b = y.2 then (1 : ℝ) else 0) = 1 := by
        intro a
        have h1 : ∀ b : K, (if x.2 = b ∧ b = y.2 then (1 : ℝ) else 0) = if b = x.2 then 1 else 0 := by
          intro b
          by_cases hb : b = x.2
          · rw [if_pos hb, if_pos ⟨hb.symm, hb.trans h⟩]
          · have hne : x.2 ≠ b := Ne.symm hb
            rw [if_neg hb, if_neg (fun hp => hne hp.1)]
        rw [sum_congr rfl (fun b _ => h1 b), sum_ite_eq', if_pos (mem_univ x.2)]
      rw [sum_congr rfl (fun a _ => hconst a), sum_const, card_univ, nsmul_eq_mul, mul_one]
    · rw [if_neg h]
      refine sum_eq_zero (fun a _ => sum_eq_zero (fun b _ => ?_))
      rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2)
  have t7 : (∑ a : K, ∑ b : K, if x.2 = b ∧ a = y.1 then (1 : ℝ) else 0) = 1 := by
    have houter : ∀ a : K, (∑ b : K, if x.2 = b ∧ a = y.1 then (1 : ℝ) else 0) = if a = y.1 then 1 else 0 := by
      intro a
      by_cases ha : a = y.1
      · rw [if_pos ha]
        have h1 : ∀ b : K, (if x.2 = b ∧ a = y.1 then (1 : ℝ) else 0) = if b = x.2 then 1 else 0 := by
          intro b; by_cases hb : b = x.2
          · rw [if_pos hb, if_pos ⟨hb.symm, ha⟩]
          · rw [if_neg hb, if_neg (fun hp => hb hp.1.symm)]
        rw [sum_congr rfl (fun b _ => h1 b), sum_ite_eq', if_pos (mem_univ x.2)]
      · rw [if_neg ha]
        exact sum_eq_zero (fun b _ => if_neg (fun hp => ha hp.2))
    rw [sum_congr rfl (fun a _ => houter a), sum_ite_eq', if_pos (mem_univ y.1)]
  have t8 : (∑ a : K, ∑ b : K, if x.1 = a ∧ b = y.2 then (1 : ℝ) else 0) = 1 := by
    have houter : ∀ a : K, (∑ b : K, if x.1 = a ∧ b = y.2 then (1 : ℝ) else 0) = if a = x.1 then 1 else 0 := by
      intro a
      by_cases ha : a = x.1
      · rw [if_pos ha]
        have h1 : ∀ b : K, (if x.1 = a ∧ b = y.2 then (1 : ℝ) else 0) = if b = y.2 then 1 else 0 := by
          intro b; by_cases hb : b = y.2
          · rw [if_pos hb, if_pos ⟨ha.symm, hb⟩]
          · rw [if_neg hb, if_neg (fun hp => hb hp.2)]
        rw [sum_congr rfl (fun b _ => h1 b), sum_ite_eq', if_pos (mem_univ y.2)]
      · rw [if_neg ha]
        exact sum_eq_zero (fun b _ => if_neg (fun hp => ha hp.1.symm))
    rw [sum_congr rfl (fun a _ => houter a), sum_ite_eq', if_pos (mem_univ x.1)]
  have t9 : (∑ a : K, ∑ b : K, if x.1 = a ∧ a = y.1 then (1 : ℝ) else 0) =
      if x.1 = y.1 then (Fintype.card K : ℝ) else 0 := by
    by_cases h : x.1 = y.1
    · rw [if_pos h]
      have h1 : ∀ a : K, (∑ b : K, if x.1 = a ∧ a = y.1 then (1 : ℝ) else 0) =
          if a = x.1 then (Fintype.card K : ℝ) else 0 := by
        intro a
        by_cases ha : a = x.1
        · rw [if_pos ha]
          have h2 : ∀ b : K, (if x.1 = a ∧ a = y.1 then (1 : ℝ) else 0) = 1 := fun _ =>
            if_pos ⟨ha.symm, ha.trans h⟩
          rw [sum_congr rfl (fun b _ => h2 b), sum_const, card_univ, nsmul_eq_mul, mul_one]
        · rw [if_neg ha]
          exact sum_eq_zero (fun _ _ => if_neg (fun hp => ha hp.1.symm))
      rw [sum_congr rfl (fun a _ => h1 a), sum_ite_eq', if_pos (mem_univ x.1)]
    · rw [if_neg h]
      refine sum_eq_zero (fun a _ => sum_eq_zero (fun b _ => ?_))
      rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2)
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have hxy : x = y := Prod.ext h1 h2
    simp [h1, h2, hxy]; ring
  · have hxy : x ≠ y := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, hxy]; ring
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hxy]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hxy]

private lemma affine_sum_eq {K : Type*} [Field K] [Fintype K] {a : K} (ha : a ≠ 0) (b : K)
    (f : K → ℝ) : ∑ z : K, f (a * z + b) = ∑ u : K, f u := by
  refine Fintype.sum_equiv
    ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)) (fun z => f (a * z + b)) f (fun _ => rfl)

private lemma matSc_mul_matSc (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {c d : K} (_hc : c ≠ 0) (hd : d ≠ 0) (hcs : IsSquare c) (hds : IsSquare d)
    (x y : K × K) : (matSc K c * matSc K d) x y = 1 := by
  have hcd : c + d ≠ 0 := by
    intro h0
    have hnd : -d = c := by linear_combination -h0
    have hnsq : ¬ IsSquare (-d) := by
      rw [isSquare_neg_iff_not hK h4 hd]
      exact not_not.mpr hds
    exact hnsq (hnd ▸ hcs)
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K,
      ∑ z2 : K, matSc K c x (z1, z2) * matSc K d (z1, z2) y =
        if (c + d) * z1 + (x.2 - y.2 + c * x.1 + d * y.1) = 0 then
          2 - (Fintype.card K : ℝ)
        else 1 + 2 * qchar K ((c + d) * z1 + (x.2 - y.2 + c * x.1 + d * y.1)) := by
    intro z1
    have hrw : ∀ z2 : K,
        matSc K c x (z1, z2) * matSc K d (z1, z2) y =
          sigma K (z2 - (x.2 + c * (x.1 + z1))) * sigma K ((y.2 - d * (z1 + y.1)) - z2) := by
      intro z2
      simp only [matSc]
      have e1 : z2 - x.2 - c * (x.1 + z1) = z2 - (x.2 + c * (x.1 + z1)) := by ring
      have e2 : y.2 - z2 - d * (z1 + y.1) = (y.2 - d * (z1 + y.1)) - z2 := by ring
      rw [e1, e2]
    simp_rw [hrw]
    rw [sum_sigma_mul_opp hK h4]
    have hsub : (x.2 + c * (x.1 + z1)) - (y.2 - d * (z1 + y.1)) =
        (c + d) * z1 + (x.2 - y.2 + c * x.1 + d * y.1) := by ring
    have hiff : x.2 + c * (x.1 + z1) = y.2 - d * (z1 + y.1) ↔
        (c + d) * z1 + (x.2 - y.2 + c * x.1 + d * y.1) = 0 := by
      rw [← sub_eq_zero, hsub]
    rw [hsub]
    simp only [hiff]
  simp_rw [hinner]
  rw [affine_sum_eq hcd (x.2 - y.2 + c * x.1 + d * y.1)
    (fun u => if u = 0 then 2 - (Fintype.card K : ℝ) else 1 + 2 * qchar K u)]
  have hsplit : ∀ u : K,
      (if u = 0 then 2 - (Fintype.card K : ℝ) else 1 + 2 * qchar K u) =
        1 + 2 * qchar K u + if u = 0 then 1 - (Fintype.card K : ℝ) else 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [qchar_zero]; ring
    · simp [hu]
  simp_rw [hsplit, sum_add_distrib, ← mul_sum, qchar_sum_zero hK]
  simp

private lemma matSc_mul_matScT_of_ne (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {c d : K} (hcd : c ≠ d) (x y : K × K) :
    (matSc K c * (matSc K d)ᵀ) x y = 1 := by
  have hne : c - d ≠ 0 := sub_ne_zero.mpr hcd
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K,
      ∑ z2 : K, matSc K c x (z1, z2) * (matSc K d)ᵀ (z1, z2) y =
        if (c - d) * z1 + (x.2 - y.2 + c * x.1 - d * y.1) = 0 then
          (Fintype.card K : ℝ)
        else -1 := by
    intro z1
    have hrw : ∀ z2 : K,
        matSc K c x (z1, z2) * (matSc K d)ᵀ (z1, z2) y =
          sigma K (z2 - (x.2 + c * (x.1 + z1))) * sigma K (z2 - (y.2 + d * (y.1 + z1))) := by
      intro z2
      simp only [matSc, transpose_apply]
      have e1 : z2 - x.2 - c * (x.1 + z1) = z2 - (x.2 + c * (x.1 + z1)) := by ring
      have e2 : z2 - y.2 - d * (y.1 + z1) = z2 - (y.2 + d * (y.1 + z1)) := by ring
      rw [e1, e2]
    simp_rw [hrw]
    rw [sum_sigma_mul_same hK h4]
    have hiff : x.2 + c * (x.1 + z1) = y.2 + d * (y.1 + z1) ↔
        (c - d) * z1 + (x.2 - y.2 + c * x.1 - d * y.1) = 0 := by
      constructor <;> intro h <;> linear_combination h
    simp only [hiff]
  simp_rw [hinner]
  rw [affine_sum_eq hne (x.2 - y.2 + c * x.1 - d * y.1)
    (fun u => if u = 0 then (Fintype.card K : ℝ) else -1)]
  have hsplit : ∀ u : K,
      (if u = 0 then (Fintype.card K : ℝ) else -1) =
        -1 + if u = 0 then (Fintype.card K : ℝ) + 1 else 0 := by
    intro u; by_cases hu : u = 0 <;> simp [hu]
  simp_rw [hsplit, sum_add_distrib]
  simp

private lemma matScT_mul_matSc_of_ne (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {c d : K} (hcd : c ≠ d) (x y : K × K) :
    ((matSc K c)ᵀ * matSc K d) x y = 1 := by
  have hne : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K,
      ∑ z2 : K, (matSc K c)ᵀ x (z1, z2) * matSc K d (z1, z2) y =
        if (d - c) * z1 + (x.2 - y.2 - c * x.1 + d * y.1) = 0 then
          (Fintype.card K : ℝ)
        else -1 := by
    intro z1
    have hrw : ∀ z2 : K,
        (matSc K c)ᵀ x (z1, z2) * matSc K d (z1, z2) y =
          sigma K ((x.2 - c * (z1 + x.1)) - z2) * sigma K ((y.2 - d * (z1 + y.1)) - z2) := by
      intro z2
      simp only [matSc, transpose_apply]
      have e1 : x.2 - z2 - c * (z1 + x.1) = (x.2 - c * (z1 + x.1)) - z2 := by ring
      have e2 : y.2 - z2 - d * (z1 + y.1) = (y.2 - d * (z1 + y.1)) - z2 := by ring
      rw [e1, e2]
    simp_rw [hrw]
    rw [sum_sigma_mul_same_left hK h4]
    have hiff : x.2 - c * (z1 + x.1) = y.2 - d * (z1 + y.1) ↔
        (d - c) * z1 + (x.2 - y.2 - c * x.1 + d * y.1) = 0 := by
      constructor <;> intro h <;> linear_combination h
    simp only [hiff]
  simp_rw [hinner]
  rw [affine_sum_eq hne (x.2 - y.2 - c * x.1 + d * y.1)
    (fun u => if u = 0 then (Fintype.card K : ℝ) else -1)]
  have hsplit : ∀ u : K,
      (if u = 0 then (Fintype.card K : ℝ) else -1) =
        -1 + if u = 0 then (Fintype.card K : ℝ) + 1 else 0 := by
    intro u; by_cases hu : u = 0 <;> simp [hu]
  simp_rw [hsplit, sum_add_distrib]
  simp

private lemma matSc_mul_matSinf (hK : ringChar K ≠ 2) (c : K) (x y : K × K) :
    (matSc K c * matSinf K) x y = 1 := by
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K, ∑ z2 : K, matSc K c x (z1, z2) * matSinf K (z1, z2) y =
      -sigma K (z1 - y.2) := by
    intro z1
    simp only [matSinf, ← sum_mul]
    have h1 : ∀ z2 : K, matSc K c x (z1, z2) = sigma K (z2 - (x.2 + c * (x.1 + z1))) := by
      intro z2; simp only [matSc]; congr 1; ring
    simp_rw [h1, sum_sigma_sub_right hK]
    ring
  simp_rw [hinner, sum_neg_distrib, sum_sigma_sub_right hK]
  ring

private lemma matScT_mul_matSinf (hK : ringChar K ≠ 2) (c : K) (x y : K × K) :
    ((matSc K c)ᵀ * matSinf K) x y = 1 := by
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K, ∑ z2 : K, (matSc K c)ᵀ x (z1, z2) * matSinf K (z1, z2) y =
      -sigma K (z1 - y.2) := by
    intro z1
    simp only [matSinf, ← sum_mul]
    have h1 : ∀ z2 : K, (matSc K c)ᵀ x (z1, z2) = sigma K ((x.2 - c * (z1 + x.1)) - z2) := by
      intro z2; simp only [transpose_apply, matSc]; congr 1; ring
    simp_rw [h1, sum_sigma_sub_left hK]
    ring
  simp_rw [hinner, sum_neg_distrib, sum_sigma_sub_right hK]
  ring

private lemma matSinf_mul_matSinf (hK : ringChar K ≠ 2) (x y : K × K) :
    (matSinf K * matSinf K) x y = 1 := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [matSinf, ← sum_mul, sum_sigma_sub_left hK x.1]
  rw [← mul_sum, sum_sigma_sub_right hK y.2]
  ring

private lemma matSc_mul_matSinfT' (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (x y : K × K) :
    (matSc K c * (matSinf K)ᵀ) x y = 1 := by
  rw [mul_apply, Fintype.sum_prod_type_right]
  have hinner : ∀ z2 : K, ∑ z1 : K, matSc K c x (z1, z2) * (matSinf K)ᵀ (z1, z2) y =
      -sigma K (y.1 - z2) := by
    intro z2
    simp only [transpose_apply, matSinf, ← sum_mul]
    have h1 : ∀ z1 : K, matSc K c x (z1, z2) = sigma K ((-c) * z1 + (z2 - x.2 - c * x.1)) := by
      intro z1; simp only [matSc]; congr 1; ring
    simp_rw [h1]
    rw [affine_sum_eq (neg_ne_zero.mpr hc) (z2 - x.2 - c * x.1) (fun u => sigma K u)]
    have hsum : ∑ u : K, sigma K u = -1 := by
      simpa using sum_sigma_sub_right hK 0
    rw [hsum]
    ring
  simp_rw [hinner, sum_neg_distrib, sum_sigma_sub_left hK y.1]
  ring

private lemma matScT_mul_matSinfT (hK : ringChar K ≠ 2) {c : K} (hc : c ≠ 0) (x y : K × K) :
    ((matSc K c)ᵀ * (matSinf K)ᵀ) x y = 1 := by
  rw [mul_apply, Fintype.sum_prod_type_right]
  have hinner : ∀ z2 : K, ∑ z1 : K, (matSc K c)ᵀ x (z1, z2) * (matSinf K)ᵀ (z1, z2) y =
      -sigma K (y.1 - z2) := by
    intro z2
    have h1 : ∀ z1 : K, (matSc K c)ᵀ x (z1, z2) * (matSinf K)ᵀ (z1, z2) y =
        sigma K ((-c) * z1 + (x.2 - z2 - c * x.1)) * sigma K (y.1 - z2) := by
      intro z1
      simp only [transpose_apply, matSc, matSinf]
      congr 1; congr 1; ring
    simp_rw [h1, ← sum_mul]
    rw [affine_sum_eq (neg_ne_zero.mpr hc) (x.2 - z2 - c * x.1) (fun u => sigma K u)]
    have hsum : ∑ u : K, sigma K u = -1 := by
      simpa using sum_sigma_sub_right hK 0
    rw [hsum]
    ring
  simp_rw [hinner, sum_neg_distrib, sum_sigma_sub_left hK y.1]
  ring

private lemma matM_mul_matM_of_ne_inv (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {i j : MathonIdx K} (hij : j ≠ mathonInv K i) (x y : K × K) :
    (matM K i * matM K j) x y = 1 := by
  have htr_mul : ∀ (A B : Matrix (K × K) (K × K) ℝ), (A * B) x y = (Bᵀ * Aᵀ) y x := by
    intro A B; rw [← transpose_mul, transpose_apply]
  rcases i with ⟨r, hr⟩ | bi <;> rcases j with ⟨s, hs⟩ | bj
  · simp only [matM]
    by_cases hrs : IsSquare r <;> by_cases hss : IsSquare s
    · simp only [if_pos hrs, if_pos hss]
      exact matSc_mul_matSc hK h4 hr hs hrs hss x y
    · simp only [if_pos hrs, if_neg hss]
      have hne : r ≠ -s := by
        intro h; apply hij; simp only [mathonInv]; congr 1; ext; dsimp only; linear_combination h
      exact matSc_mul_matScT_of_ne hK h4 hne x y
    · simp only [if_neg hrs, if_pos hss]
      have hne : -r ≠ s := by
        intro h; apply hij; simp only [mathonInv]; congr 1; ext; exact h.symm
      exact matScT_mul_matSc_of_ne hK h4 hne x y
    · simp only [if_neg hrs, if_neg hss]
      rw [htr_mul, transpose_transpose, transpose_transpose]
      exact matSc_mul_matSc hK h4 (neg_ne_zero.mpr hs) (neg_ne_zero.mpr hr)
        ((isSquare_neg_iff_not hK h4 hs).mpr hss) ((isSquare_neg_iff_not hK h4 hr).mpr hrs) y x
  · cases bj
    · simp only [matM]
      split_ifs
      · exact matSc_mul_matSinf hK r x y
      · exact matScT_mul_matSinf hK (-r) x y
    · simp only [matM]
      split_ifs
      · exact matSc_mul_matSinfT' hK hr x y
      · exact matScT_mul_matSinfT hK (neg_ne_zero.mpr hr) x y
  · cases bi
    · simp only [matM]
      split_ifs with hss
      · rw [htr_mul]
        exact matScT_mul_matSinfT hK hs y x
      · rw [htr_mul, transpose_transpose]
        exact matSc_mul_matSinfT' hK (neg_ne_zero.mpr hs) y x
    · simp only [matM]
      split_ifs with hss
      · rw [htr_mul, transpose_transpose]
        exact matScT_mul_matSinf hK s y x
      · rw [htr_mul, transpose_transpose, transpose_transpose]
        exact matSc_mul_matSinf hK (-s) y x
  · cases bi <;> cases bj
    · exact matSinf_mul_matSinf hK x y
    · exact absurd rfl hij
    · exact absurd rfl hij
    · simp only [matM]
      rw [htr_mul, transpose_transpose]
      exact matSinf_mul_matSinf hK y x

private lemma matS0_mul_matSinf_add (hK : ringChar K ≠ 2) (x y : K × K) :
    (matS0 K * matSinf K) x y + (matSinf K * matS0 K) x y = 0 := by
  have h1 : (matS0 K * matSinf K) x y = -1 - (Fintype.card K : ℝ) * sigma K (x.1 - y.2) := by
    rw [mul_apply, Fintype.sum_prod_type]
    simp only [matS0, matSinf, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    have a1 : (∑ z1 : K, ∑ z2 : K, qchar K (z1 - x.1) * qchar K (z2 - x.2) * sigma K (z1 - y.2)) = 0 := by
      have hin : ∀ z1 : K, ∑ z2 : K, qchar K (z1 - x.1) * qchar K (z2 - x.2) * sigma K (z1 - y.2) = 0 := by
        intro z1
        have : ∀ z2 : K, qchar K (z1 - x.1) * qchar K (z2 - x.2) * sigma K (z1 - y.2) =
            (qchar K (z1 - x.1) * sigma K (z1 - y.2)) * qchar K (z2 - x.2) := fun z2 => by ring
        simp_rw [this, ← mul_sum, sum_qchar_sub_right hK x.2, mul_zero]
      simp_rw [hin, sum_const_zero]
    have a2 : (∑ z1 : K, ∑ z2 : K, (if x.2 = z2 then (1 : ℝ) else 0) * sigma K (z1 - y.2)) = -1 := by
      have hin : ∀ z1 : K, ∑ z2 : K, (if x.2 = z2 then (1 : ℝ) else 0) * sigma K (z1 - y.2) =
          sigma K (z1 - y.2) := by
        intro z1; simp [eq_comm]
      simp_rw [hin]
      exact sum_sigma_sub_right hK y.2
    have a3 : (∑ z1 : K, ∑ z2 : K, (if x.1 = z1 then (1 : ℝ) else 0) * sigma K (z1 - y.2)) =
        (Fintype.card K : ℝ) * sigma K (x.1 - y.2) := by
      have hin : ∀ z1 : K, ∑ z2 : K, (if x.1 = z1 then (1 : ℝ) else 0) * sigma K (z1 - y.2) =
          if z1 = x.1 then (Fintype.card K : ℝ) * sigma K (x.1 - y.2) else 0 := by
        intro z1; by_cases hz : z1 = x.1 <;> simp [hz, eq_comm]
      simp_rw [hin]; simp
    rw [a1, a2, a3]; ring
  have h2 : (matSinf K * matS0 K) x y = (Fintype.card K : ℝ) * sigma K (x.1 - y.2) + 1 := by
    rw [mul_apply, Fintype.sum_prod_type_right]
    simp only [matS0, matSinf, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    have b1 : (∑ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (qchar K (y.1 - z1) * qchar K (y.2 - z2))) = 0 := by
      have hin : ∀ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (qchar K (y.1 - z1) * qchar K (y.2 - z2)) = 0 := by
        intro z2
        have : ∀ z1 : K, sigma K (x.1 - z2) * (qchar K (y.1 - z1) * qchar K (y.2 - z2)) =
            (sigma K (x.1 - z2) * qchar K (y.2 - z2)) * qchar K (y.1 - z1) := fun z1 => by ring
        simp_rw [this, ← mul_sum, sum_qchar_sub_left hK y.1, mul_zero]
      simp_rw [hin, sum_const_zero]
    have b2 : (∑ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (if z2 = y.2 then (1 : ℝ) else 0)) =
        (Fintype.card K : ℝ) * sigma K (x.1 - y.2) := by
      have hin : ∀ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (if z2 = y.2 then (1 : ℝ) else 0) =
          if z2 = y.2 then (Fintype.card K : ℝ) * sigma K (x.1 - y.2) else 0 := by
        intro z2; by_cases hz : z2 = y.2 <;> simp [hz]
      simp_rw [hin]; simp
    have b3 : (∑ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (if z1 = y.1 then (1 : ℝ) else 0)) = -1 := by
      have hin : ∀ z2 : K, ∑ z1 : K, sigma K (x.1 - z2) * (if z1 = y.1 then (1 : ℝ) else 0) =
          sigma K (x.1 - z2) := by intro z2; simp
      simp_rw [hin]
      exact sum_sigma_sub_left hK x.1
    rw [b1, b2, b3]; ring
  rw [h1, h2]; ring

private lemma sum_qchar_mul_sigma_left (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (a b : K) :
    ∑ u : K, qchar K (u - a) * sigma K (b - u) =
      (if a = b then 1 - (Fintype.card K : ℝ) else 1) - qchar K (b - a) := by
  have hpt : ∀ u : K,
      qchar K (u - a) * sigma K (b - u) =
        -(qchar K (u - a) * qchar K (u - b)) - (if u = b then qchar K (u - a) else 0) := by
    intro u
    simp only [sigma]
    have hq : qchar K (b - u) = -qchar K (u - b) := by
      rw [show b - u = -(u - b) by ring, qchar_neg_of_mod4_eq_three hK h4]
    rw [hq]
    by_cases hub : u = b
    · subst hub; simp [qchar_zero]
    · have hne : b - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hub)
      simp [hub, hne]
  simp_rw [hpt, sum_sub_distrib, sum_neg_distrib]
  rw [sum_qchar_mul_shift hK a b]
  simp
  by_cases hab : a = b <;> simp [hab]

private lemma sum_sigma_mul_qchar_right (hK : ringChar K ≠ 2) (_h4 : Fintype.card K % 4 = 3)
    (a b : K) :
    ∑ u : K, sigma K (u - a) * qchar K (u - b) =
      (if a = b then (Fintype.card K : ℝ) - 1 else -1) - qchar K (a - b) := by
  have hpt : ∀ u : K,
      sigma K (u - a) * qchar K (u - b) =
        qchar K (u - a) * qchar K (u - b) - (if u = a then qchar K (u - b) else 0) := by
    intro u
    simp only [sigma]
    by_cases hua : u = a
    · subst hua; simp [qchar_zero]
    · have hne : u - a ≠ 0 := sub_ne_zero.mpr hua
      simp [hua, hne]
  simp_rw [hpt, sum_sub_distrib]
  rw [sum_qchar_mul_shift hK a b]
  simp

private lemma matS0_mul_matSc_add (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    {c : K} (hc : c ≠ 0) (hcs : IsSquare c) (x y : K × K) :
    (matS0 K * matSc K c) x y + (matSc K c * matS0 K) x y = 0 := by
  have hqc : qchar K c = 1 := (qchar_eq_one_iff hc).mpr hcs
  have hqcinv : qchar K c⁻¹ = 1 := by
    have h1 := qchar_mul c c⁻¹
    rw [mul_inv_cancel₀ hc, qchar_one, hqc, one_mul] at h1
    exact h1.symm
  set u0 : K := y.2 - x.2 - c * (x.1 + y.1)
  have h1 : (matS0 K * matSc K c) x y =
      -(Fintype.card K : ℝ) * qchar K u0 + (if u0 = 0 then (Fintype.card K : ℝ) - 1 else -1) := by
    rw [mul_apply, Fintype.sum_prod_type]
    simp only [matS0, matSc, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    have a2 : (∑ z1 : K, ∑ z2 : K, (if x.2 = z2 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1))) = -1 := by
      have hin : ∀ z1 : K, ∑ z2 : K, (if x.2 = z2 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
          sigma K ((-c) * z1 + (y.2 - x.2 - c * y.1)) := by
        intro z1
        have : ∀ z2 : K, (if x.2 = z2 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
            if z2 = x.2 then sigma K (y.2 - z2 - c * (z1 + y.1)) else 0 := by
          intro z2; by_cases h : z2 = x.2 <;> simp [h, eq_comm]
        simp_rw [this]; simp; congr 1; ring
      simp_rw [hin]
      rw [affine_sum_eq (neg_ne_zero.mpr hc) _ (fun u => sigma K u)]
      simpa using sum_sigma_sub_right hK 0
    have a3 : (∑ z1 : K, ∑ z2 : K, (if x.1 = z1 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1))) = -1 := by
      have hin : ∀ z1 : K, ∑ z2 : K, (if x.1 = z1 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
          if z1 = x.1 then -1 else 0 := by
        intro z1
        by_cases hz : z1 = x.1
        · rw [if_pos hz]
          have h1 : ∀ z2 : K, (if x.1 = z1 then (1 : ℝ) else 0) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
              sigma K ((y.2 - c * (z1 + y.1)) - z2) := by
            intro z2; rw [if_pos hz.symm, one_mul]; congr 1; ring
          simp_rw [h1]
          exact sum_sigma_sub_left hK _
        · have hne : x.1 ≠ z1 := Ne.symm hz
          simp [hz, hne]
      simp_rw [hin]; simp
    have a1 : (∑ z1 : K, ∑ z2 : K, qchar K (z1 - x.1) * qchar K (z2 - x.2) *
        sigma K (y.2 - z2 - c * (z1 + y.1))) =
        -(Fintype.card K : ℝ) * qchar K u0 + (if u0 = 0 then (Fintype.card K : ℝ) - 1 else -1) := by
      set w : K := c⁻¹ * (y.2 - x.2) - y.1
      have hin : ∀ z1 : K,
          ∑ z2 : K, qchar K (z1 - x.1) * qchar K (z2 - x.2) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
            (if z1 = w then -(Fintype.card K : ℝ) * qchar K (z1 - x.1) else 0) +
            qchar K (z1 - x.1) + qchar K (z1 - x.1) * qchar K (z1 - w) := by
        intro z1
        have hrw : ∀ z2 : K,
            qchar K (z1 - x.1) * qchar K (z2 - x.2) * sigma K (y.2 - z2 - c * (z1 + y.1)) =
              qchar K (z1 - x.1) * (qchar K (z2 - x.2) * sigma K ((y.2 - c * (z1 + y.1)) - z2)) := by
          intro z2
          have e1 : y.2 - z2 - c * (z1 + y.1) = (y.2 - c * (z1 + y.1)) - z2 := by ring
          rw [e1]; ring
        simp_rw [hrw, ← mul_sum, sum_qchar_mul_sigma_left hK h4]
        have heq_iff : x.2 = y.2 - c * (z1 + y.1) ↔ z1 = w := by
          constructor
          · intro h
            have h' : c * z1 = y.2 - x.2 - c * y.1 := by linear_combination h
            calc z1 = c⁻¹ * (c * z1) := by field_simp [hc]
              _ = c⁻¹ * (y.2 - x.2 - c * y.1) := by rw [h']
              _ = w := by dsimp [w]; field_simp [hc]
          · intro h
            rw [h]; dsimp [w]; field_simp [hc]; ring
        have hqdiff : qchar K (y.2 - c * (z1 + y.1) - x.2) = -qchar K (z1 - w) := by
          have hd : y.2 - c * (z1 + y.1) - x.2 = -(c * (z1 - w)) := by
            dsimp [w]; field_simp [hc]; ring
          rw [hd, qchar_neg_of_mod4_eq_three hK h4, qchar_mul, hqc, one_mul]
        rw [hqdiff]
        by_cases hz : z1 = w
        · rw [if_pos (heq_iff.mpr hz), if_pos hz]; ring
        · rw [if_neg (mt heq_iff.mp hz), if_neg hz]; ring
      simp_rw [hin, sum_add_distrib]
      rw [sum_qchar_sub_right hK x.1, sum_qchar_mul_shift hK x.1 w]
      have hite : (∑ z1 : K, if z1 = w then -(Fintype.card K : ℝ) * qchar K (z1 - x.1) else 0) =
          -(Fintype.card K : ℝ) * qchar K (w - x.1) := by simp
      rw [hite]
      have hwu : w - x.1 = c⁻¹ * u0 := by
        dsimp [w, u0]; field_simp [hc]; ring
      have hqw : qchar K (w - x.1) = qchar K u0 := by
        rw [hwu, qchar_mul, hqcinv, one_mul]
      have hxw : (x.1 = w) ↔ (u0 = 0) := by
        rw [← sub_eq_zero, show x.1 - w = -(w - x.1) by ring, neg_eq_zero, hwu]
        simp [hc]
      rw [hqw]
      by_cases hu0 : u0 = 0
      · rw [if_pos (hxw.mpr hu0), if_pos hu0]; ring
      · rw [if_neg (mt hxw.mp hu0), if_neg hu0]; ring
    rw [a1, a2, a3]; ring
  have h2 : (matSc K c * matS0 K) x y =
      (Fintype.card K : ℝ) * qchar K u0 - (if u0 = 0 then (Fintype.card K : ℝ) - 1 else -1) := by
    rw [mul_apply, Fintype.sum_prod_type]
    have hsplit2 : ∀ z1 z2 : K,
        matSc K c x (z1, z2) * matS0 K (z1, z2) y =
          sigma K (z2 - x.2 - c * (x.1 + z1)) * (qchar K (y.1 - z1) * qchar K (y.2 - z2)) +
          sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z2 = y.2 then (1 : ℝ) else 0) -
          sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z1 = y.1 then (1 : ℝ) else 0) := by
      intro z1 z2; simp only [matS0, matSc]; ring
    simp_rw [hsplit2]
    simp only [sum_add_distrib, sum_sub_distrib]
    have b2 : (∑ z1 : K, ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z2 = y.2 then (1 : ℝ) else 0)) = -1 := by
      have hin : ∀ z1 : K, ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z2 = y.2 then (1 : ℝ) else 0) =
          sigma K ((-c) * z1 + (y.2 - x.2 - c * x.1)) := by
        intro z1; simp; congr 1; ring
      simp_rw [hin]
      rw [affine_sum_eq (neg_ne_zero.mpr hc) _ (fun u => sigma K u)]
      simpa using sum_sigma_sub_right hK 0
    have b3 : (∑ z1 : K, ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z1 = y.1 then (1 : ℝ) else 0)) = -1 := by
      have hin : ∀ z1 : K, ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) * (if z1 = y.1 then (1 : ℝ) else 0) =
          if z1 = y.1 then -1 else 0 := by
        intro z1
        by_cases hz : z1 = y.1
        · rw [if_pos hz]
          simp only [if_pos hz, mul_one]
          have : ∀ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) = sigma K (z2 - (x.2 + c * (x.1 + z1))) := by
            intro z2; congr 1; ring
          simp_rw [this]
          exact sum_sigma_sub_right hK _
        · simp [hz]
      simp_rw [hin]; simp
    have b1 : (∑ z1 : K, ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) *
        (qchar K (y.1 - z1) * qchar K (y.2 - z2))) =
        (Fintype.card K : ℝ) * qchar K u0 - (if u0 = 0 then (Fintype.card K : ℝ) - 1 else -1) := by
      set w : K := c⁻¹ * (y.2 - x.2) - x.1
      have hin : ∀ z1 : K,
          ∑ z2 : K, sigma K (z2 - x.2 - c * (x.1 + z1)) * (qchar K (y.1 - z1) * qchar K (y.2 - z2)) =
            (if z1 = w then (Fintype.card K : ℝ) * qchar K (z1 - y.1) else 0) -
            qchar K (z1 - y.1) - qchar K (z1 - y.1) * qchar K (z1 - w) := by
        intro z1
        have hsign : ∀ z2 : K,
            qchar K (y.1 - z1) * qchar K (y.2 - z2) = qchar K (z1 - y.1) * qchar K (z2 - y.2) := by
          intro z2
          rw [show y.1 - z1 = -(z1 - y.1) by ring, show y.2 - z2 = -(z2 - y.2) by ring,
            qchar_neg_of_mod4_eq_three hK h4, qchar_neg_of_mod4_eq_three hK h4]
          ring
        have hrw : ∀ z2 : K,
            sigma K (z2 - x.2 - c * (x.1 + z1)) * (qchar K (y.1 - z1) * qchar K (y.2 - z2)) =
              qchar K (z1 - y.1) * (sigma K (z2 - (x.2 + c * (x.1 + z1))) * qchar K (z2 - y.2)) := by
          intro z2
          rw [hsign z2]
          have e1 : z2 - x.2 - c * (x.1 + z1) = z2 - (x.2 + c * (x.1 + z1)) := by ring
          rw [e1]; ring
        simp_rw [hrw, ← mul_sum, sum_sigma_mul_qchar_right hK h4]
        have heq_iff : x.2 + c * (x.1 + z1) = y.2 ↔ z1 = w := by
          constructor
          · intro h
            have h' : c * z1 = y.2 - x.2 - c * x.1 := by linear_combination h
            calc z1 = c⁻¹ * (c * z1) := by field_simp [hc]
              _ = c⁻¹ * (y.2 - x.2 - c * x.1) := by rw [h']
              _ = w := by dsimp [w]; field_simp [hc]
          · intro h
            rw [h]; dsimp [w]; field_simp [hc]; ring
        have hqdiff : qchar K (x.2 + c * (x.1 + z1) - y.2) = qchar K (z1 - w) := by
          have hd : x.2 + c * (x.1 + z1) - y.2 = c * (z1 - w) := by
            dsimp [w]; field_simp [hc]; ring
          rw [hd, qchar_mul, hqc, one_mul]
        rw [hqdiff]
        by_cases hz : z1 = w
        · rw [if_pos (heq_iff.mpr hz), if_pos hz]; ring
        · rw [if_neg (mt heq_iff.mp hz), if_neg hz]; ring
      simp_rw [hin, sum_sub_distrib]
      rw [sum_qchar_sub_right hK y.1, sum_qchar_mul_shift hK y.1 w]
      have hite : (∑ z1 : K, if z1 = w then (Fintype.card K : ℝ) * qchar K (z1 - y.1) else 0) =
          (Fintype.card K : ℝ) * qchar K (w - y.1) := by simp
      rw [hite]
      have hwu : w - y.1 = c⁻¹ * u0 := by
        dsimp [w, u0]; field_simp [hc]; ring
      have hqw : qchar K (w - y.1) = qchar K u0 := by
        rw [hwu, qchar_mul, hqcinv, one_mul]
      have hyw : (y.1 = w) ↔ (u0 = 0) := by
        rw [← sub_eq_zero, show y.1 - w = -(w - y.1) by ring, neg_eq_zero, hwu]
        simp [hc]
      rw [hqw]
      by_cases hu0 : u0 = 0
      · rw [if_pos (hyw.mpr hu0), if_pos hu0]; ring
      · rw [if_neg (mt hyw.mp hu0), if_neg hu0]; ring
    rw [b1, b2, b3]; ring
  rw [h1, h2]; ring

private lemma matS0_anticomm (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (i : MathonIdx K) (x y : K × K) :
    (matS0 K * matM K i) x y + (matM K i * matS0 K) x y = 0 := by
  have htr_mul : ∀ (A B : Matrix (K × K) (K × K) ℝ), (A * B) x y = (Bᵀ * Aᵀ) y x := by
    intro A B; rw [← transpose_mul, transpose_apply]
  rcases i with ⟨r, hr⟩ | b
  · simp only [matM]
    by_cases hsq : IsSquare r
    · simp only [if_pos hsq]
      exact matS0_mul_matSc_add hK h4 hr hsq x y
    · simp only [if_neg hsq]
      rw [htr_mul (matS0 K) (matSc K (-r))ᵀ, htr_mul (matSc K (-r))ᵀ (matS0 K),
        transpose_transpose, matS0_transpose hK h4, add_comm]
      exact matS0_mul_matSc_add hK h4 (neg_ne_zero.mpr hr)
        ((isSquare_neg_iff_not hK h4 hr).mpr hsq) y x
  · cases b
    · exact matS0_mul_matSinf_add hK x y
    · simp only [matM]
      rw [htr_mul (matS0 K) (matSinf K)ᵀ, htr_mul (matSinf K)ᵀ (matS0 K),
        transpose_transpose, matS0_transpose hK h4, add_comm]
      exact matS0_mul_matSinf_add hK y x

private lemma matSc_mul_matScT_self (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (c : K) (x y : K × K) :
    (matSc K c * (matSc K c)ᵀ) x y =
      if x.2 - y.2 = c * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ) := by
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K,
      ∑ z2 : K, matSc K c x (z1, z2) * (matSc K c)ᵀ (z1, z2) y =
        if x.2 - y.2 = c * (y.1 - x.1) then (Fintype.card K : ℝ) else -1 := by
    intro z1
    have hrw : ∀ z2 : K,
        matSc K c x (z1, z2) * (matSc K c)ᵀ (z1, z2) y =
          sigma K (z2 - (x.2 + c * (x.1 + z1))) * sigma K (z2 - (y.2 + c * (y.1 + z1))) := by
      intro z2; simp only [matSc, transpose_apply]; congr 1 <;> congr 1 <;> ring
    simp_rw [hrw, sum_sigma_mul_same hK h4]
    have hiff : x.2 + c * (x.1 + z1) = y.2 + c * (y.1 + z1) ↔ x.2 - y.2 = c * (y.1 - x.1) := by
      constructor <;> intro h <;> linear_combination h
    by_cases hc' : x.2 - y.2 = c * (y.1 - x.1)
    · rw [if_pos (hiff.mpr hc'), if_pos hc']
    · rw [if_neg (mt hiff.mp hc'), if_neg hc']
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> ring

private lemma matScT_mul_matSc_self (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (c : K) (x y : K × K) :
    ((matSc K c)ᵀ * matSc K c) x y =
      if x.2 - y.2 = (-c) * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ) := by
  rw [mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ z1 : K,
      ∑ z2 : K, (matSc K c)ᵀ x (z1, z2) * matSc K c (z1, z2) y =
        if x.2 - y.2 = (-c) * (y.1 - x.1) then (Fintype.card K : ℝ) else -1 := by
    intro z1
    have hrw : ∀ z2 : K,
        (matSc K c)ᵀ x (z1, z2) * matSc K c (z1, z2) y =
          sigma K ((x.2 - c * (z1 + x.1)) - z2) * sigma K ((y.2 - c * (z1 + y.1)) - z2) := by
      intro z2; simp only [matSc, transpose_apply]; congr 1 <;> congr 1 <;> ring
    simp_rw [hrw, sum_sigma_mul_same_left hK h4]
    have hiff : x.2 - c * (z1 + x.1) = y.2 - c * (z1 + y.1) ↔ x.2 - y.2 = (-c) * (y.1 - x.1) := by
      constructor <;> intro h <;> linear_combination h
    by_cases hc' : x.2 - y.2 = (-c) * (y.1 - x.1)
    · rw [if_pos (hiff.mpr hc'), if_pos hc']
    · rw [if_neg (mt hiff.mp hc'), if_neg hc']
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> ring

private lemma matSinf_mul_matSinfT_self (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (x y : K × K) :
    (matSinf K * (matSinf K)ᵀ) x y =
      if x.1 = y.1 then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ) := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [matSinf, transpose_apply, sum_sigma_mul_same_left hK h4 x.1 y.1,
    sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> ring

private lemma matSinfT_mul_matSinf_self (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (x y : K × K) :
    ((matSinf K)ᵀ * matSinf K) x y =
      if x.2 = y.2 then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ) := by
  rw [mul_apply, Fintype.sum_prod_type_right]
  simp only [matSinf, transpose_apply, sum_sigma_mul_same hK h4 x.2 y.2,
    sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> ring

private lemma sum_matM_mul_transpose (hK : ringChar K ≠ 2) (h4 : Fintype.card K % 4 = 3)
    (x y : K × K) :
    ∑ i : MathonIdx K, (matM K i * (matM K i)ᵀ) x y =
      if x = y then (Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) + 1) else 0 := by
  rw [Fintype.sum_sum_type]
  have hbool : (∑ b : Bool, (matM K (Sum.inr b) * (matM K (Sum.inr b))ᵀ) x y) =
      (if x.1 = y.1 then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) +
      (if x.2 = y.2 then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) := by
    rw [Fintype.sum_bool]
    simp only [matM, transpose_transpose, matSinf_mul_matSinfT_self hK h4,
      matSinfT_mul_matSinf_self hK h4, add_comm]
  have hnz : ∀ r : {r : K // r ≠ 0},
      (matM K (Sum.inl r) * (matM K (Sum.inl r))ᵀ) x y =
        if x.2 - y.2 = r.1 * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ) := by
    rintro ⟨r, hr⟩
    simp only [matM]
    by_cases hsq : IsSquare r
    · rw [if_pos hsq, matSc_mul_matScT_self hK h4]
    · rw [if_neg hsq, transpose_transpose, matScT_mul_matSc_self hK h4, neg_neg]
  simp_rw [hnz]
  rw [hbool]
  have hcard_nz : (Fintype.card {r : K // r ≠ 0} : ℝ) = (Fintype.card K : ℝ) - 1 := by
    have h1 : Fintype.card {r : K // r ≠ 0} + 1 = Fintype.card K := card_subtype_ne_add_one (0 : K)
    have h2 : (Fintype.card {r : K // r ≠ 0} : ℝ) + 1 = (Fintype.card K : ℝ) := by
      exact_mod_cast h1
    linarith
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have hxy : x = y := Prod.ext h1 h2
    rw [if_pos hxy, if_pos h1, if_pos h2]
    have hall : ∀ r : {r : K // r ≠ 0},
        (if x.2 - y.2 = r.1 * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) =
          (Fintype.card K : ℝ) ^ 2 := by
      intro r; rw [h1, h2, sub_self, sub_self, mul_zero, if_pos rfl]
    simp_rw [hall, sum_const, card_univ, nsmul_eq_mul, hcard_nz]
    ring
  · have hxy : x ≠ y := fun h => h2 (congrArg Prod.snd h)
    rw [if_neg hxy, if_pos h1, if_neg h2]
    have hnone : ∀ r : {r : K // r ≠ 0},
        (if x.2 - y.2 = r.1 * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) =
          -(Fintype.card K : ℝ) := by
      intro r
      rw [h1, sub_self, mul_zero, if_neg (sub_ne_zero.mpr h2)]
    simp_rw [hnone, sum_const, card_univ, nsmul_eq_mul, hcard_nz]
    ring
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg hxy, if_neg h1, if_pos h2]
    have hnone : ∀ r : {r : K // r ≠ 0},
        (if x.2 - y.2 = r.1 * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) =
          -(Fintype.card K : ℝ) := by
      intro r
      rw [h2, sub_self, if_neg (Ne.symm (mul_ne_zero r.2 (sub_ne_zero.mpr (Ne.symm h1))))]
    simp_rw [hnone, sum_const, card_univ, nsmul_eq_mul, hcard_nz]
    ring
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg hxy, if_neg h1, if_neg h2]
    set r0 : K := (x.2 - y.2) * (y.1 - x.1)⁻¹
    have hr0 : r0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h2) (inv_ne_zero (sub_ne_zero.mpr (Ne.symm h1)))
    have hsplit : ∀ r : {r : K // r ≠ 0},
        (if x.2 - y.2 = r.1 * (y.1 - x.1) then (Fintype.card K : ℝ) ^ 2 else -(Fintype.card K : ℝ)) =
          -(Fintype.card K : ℝ) +
            if r = ⟨r0, hr0⟩ then (Fintype.card K : ℝ) ^ 2 + (Fintype.card K : ℝ) else 0 := by
      intro r
      have hiff : x.2 - y.2 = r.1 * (y.1 - x.1) ↔ r = ⟨r0, hr0⟩ := by
        constructor
        · intro h
          ext
          dsimp [r0]
          have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          rw [h, mul_inv_cancel_right₀ hne]
        · intro h
          rw [h]; dsimp [r0]
          have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
          rw [inv_mul_cancel_right₀ hne]
      by_cases hr : r = ⟨r0, hr0⟩
      · rw [if_pos (hiff.mpr hr), if_pos hr]; ring
      · rw [if_neg (mt hiff.mp hr), if_neg hr]; ring
    simp_rw [hsplit, sum_add_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, hcard_nz]
    ring

end MathonBlocks

section EquivariantBijection

private lemma exists_equivariant_bij {K F : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [DecidableEq F]
    (hK : ringChar K ≠ 2) (hK4 : Fintype.card K % 4 = 3)
    (hF : ringChar F ≠ 2) (hcard : Fintype.card F = Fintype.card K + 2) :
    ∃ φ : {d : F // d ≠ 0} ≃ MathonIdx K,
      ∀ d : {d : F // d ≠ 0}, φ ⟨-d.1, neg_ne_zero.mpr d.2⟩ = mathonInv K (φ d) := by
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let Fpos := {d : F // d ≠ 0 ∧ eF d < eF (-d)}
  let Ipos := {r : K // r ≠ 0 ∧ IsSquare r} ⊕ Unit
  have hneg_ne : ∀ d : F, d ≠ 0 → -d ≠ d := by
    intro d hd heq
    have h2d : (2 : F) * d = 0 := by linear_combination -heq
    have h2 : (2 : F) ≠ 0 := by
      intro h0
      have hdvd : ringChar F ∣ 2 := by
        rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]
        exact_mod_cast h0
      have hchar_prime : (ringChar F).Prime ∨ ringChar F = 0 := CharP.char_is_prime_or_zero F (ringChar F)
      rcases hchar_prime with hp | h0'
      · have hle := Nat.le_of_dvd (by norm_num) hdvd
        have hge := hp.two_le
        exact hF (by omega)
      · rw [h0'] at hdvd; norm_num at hdvd
    exact (mul_ne_zero h2 hd) h2d
  let splitF : Fpos ⊕ Fpos ≃ {d : F // d ≠ 0} :=
    { toFun := fun x => match x with
        | Sum.inl ⟨d, hd, _⟩ => ⟨d, hd⟩
        | Sum.inr ⟨d, hd, _⟩ => ⟨-d, neg_ne_zero.mpr hd⟩
      invFun := fun ⟨d, hd⟩ =>
        if hlt : eF d < eF (-d) then Sum.inl ⟨d, hd, hlt⟩
        else Sum.inr ⟨-d, neg_ne_zero.mpr hd, by
          have hne : eF (-d) ≠ eF d := fun h => hneg_ne d hd (eF.injective h)
          rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.mp hlt) hne⟩
      left_inv := by
        rintro (⟨d, hd, hlt⟩ | ⟨d, hd, hlt⟩)
        · simp [hlt]
        · have hnot : ¬ (eF (-d) < eF d) := not_lt.mpr (le_of_lt hlt)
          simp only [neg_neg, dif_neg hnot]
      right_inv := by
        rintro ⟨d, hd⟩
        by_cases hlt : eF d < eF (-d) <;> simp [hlt] }
  let splitI : Ipos ⊕ Ipos ≃ MathonIdx K :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl ⟨r, hr, _⟩) => Sum.inl ⟨r, hr⟩
        | Sum.inl (Sum.inr ()) => Sum.inr false
        | Sum.inr (Sum.inl ⟨r, hr, _⟩) => Sum.inl ⟨-r, neg_ne_zero.mpr hr⟩
        | Sum.inr (Sum.inr ()) => Sum.inr true
      invFun := fun y => match y with
        | Sum.inl ⟨r, hr⟩ =>
            if hsq : IsSquare r then Sum.inl (Sum.inl ⟨r, hr, hsq⟩)
            else Sum.inr (Sum.inl ⟨-r, neg_ne_zero.mpr hr,
              (isSquare_neg_iff_not hK hK4 hr).mpr hsq⟩)
        | Sum.inr false => Sum.inl (Sum.inr ())
        | Sum.inr true => Sum.inr (Sum.inr ())
      left_inv := by
        rintro ((⟨r, hr, hsq⟩ | ⟨⟩) | (⟨r, hr, hsq⟩ | ⟨⟩))
        · simp [hsq]
        · rfl
        · have hnsq : ¬ IsSquare (-r) := mt (isSquare_neg_iff_not hK hK4 hr).mp (not_not.mpr hsq)
          simp [hnsq]
        · rfl
      right_inv := by
        rintro (⟨r, hr⟩ | b)
        · by_cases hsq : IsSquare r <;> simp [hsq]
        · cases b <;> rfl }
  have hcardF : 2 * Fintype.card Fpos = Fintype.card {d : F // d ≠ 0} := by
    have := Fintype.card_congr splitF
    rw [Fintype.card_sum] at this
    omega
  have hcardI : 2 * Fintype.card Ipos = Fintype.card (MathonIdx K) := by
    have := Fintype.card_congr splitI
    rw [Fintype.card_sum] at this
    omega
  have hcardEq : Fintype.card {d : F // d ≠ 0} = Fintype.card (MathonIdx K) := by
    have h1 := card_subtype_ne_add_one (0 : F)
    have h2 := card_subtype_ne_add_one (0 : K)
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hposEq : Fintype.card Fpos = Fintype.card Ipos := by omega
  let ePos : Fpos ≃ Ipos := Fintype.equivOfCardEq hposEq
  let φ : {d : F // d ≠ 0} ≃ MathonIdx K :=
    splitF.symm.trans ((Equiv.sumCongr ePos ePos).trans splitI)
  refine ⟨φ, ?_⟩
  intro ⟨d, hd⟩
  have hswapF : ∀ z : Fpos ⊕ Fpos,
      splitF.symm ⟨-(splitF z).1, neg_ne_zero.mpr (splitF z).2⟩ = z.swap := by
    rintro (⟨a, ha, hlt⟩ | ⟨a, ha, hlt⟩)
    · apply splitF.injective
      rw [splitF.apply_symm_apply]
      rfl
    · apply splitF.injective
      rw [splitF.apply_symm_apply]
      ext
      simp [splitF]
  have hswapI : ∀ w : Ipos ⊕ Ipos,
      splitI w.swap = mathonInv K (splitI w) := by
    rintro ((⟨r, hr, hsq⟩ | ⟨⟩) | (⟨r, hr, hsq⟩ | ⟨⟩)) <;> simp [splitI, mathonInv]
  set z := splitF.symm ⟨d, hd⟩
  have hz : splitF z = ⟨d, hd⟩ := splitF.apply_symm_apply ⟨d, hd⟩
  have hneg_eq : (⟨-d, neg_ne_zero.mpr hd⟩ : {x : F // x ≠ 0}) =
      ⟨-(splitF z).1, neg_ne_zero.mpr (splitF z).2⟩ := by
    ext; exact congrArg (fun p : {x : F // x ≠ 0} => -p.1) hz.symm
  dsimp only [φ, Equiv.trans_apply]
  rw [hneg_eq, hswapF z]
  have hcong : Equiv.sumCongr ePos ePos z.swap = (Equiv.sumCongr ePos ePos z).swap := by
    cases z <;> rfl
  rw [hcong, hswapI]

end EquivariantBijection

section Assembly

private noncomputable def mathonC {K F : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [DecidableEq F]
    (φ : {d : F // d ≠ 0} ≃ MathonIdx K) :
    Matrix (Option (F × (K × K))) (Option (F × (K × K))) ℝ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some (a, x), some (b, y) =>
      if h : a = b then matS0 K x y
      else qchar F (b - a) * matM K (φ ⟨b - a, sub_ne_zero.mpr (Ne.symm h)⟩) x y

private lemma mathonC_properties {K F : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [DecidableEq F]
    (hK : ringChar K ≠ 2) (hK4 : Fintype.card K % 4 = 3)
    (hF : ringChar F ≠ 2) (hcard : Fintype.card F = Fintype.card K + 2)
    (φ : {d : F // d ≠ 0} ≃ MathonIdx K)
    (hφ : ∀ d : {d : F // d ≠ 0}, φ ⟨-d.1, neg_ne_zero.mpr d.2⟩ = mathonInv K (φ d)) :
    (mathonC φ)ᵀ = mathonC φ ∧
    (∀ u, mathonC φ u u = 0) ∧
    (∀ u v, u ≠ v → mathonC φ u v = 1 ∨ mathonC φ u v = -1) ∧
    (mathonC φ)ᵀ * mathonC φ =
      ((Fintype.card K ^ 2 * (Fintype.card K + 2) : ℕ) : ℝ) • (1 : Matrix _ _ ℝ) := by
  have hF4 : Fintype.card F % 4 = 1 := by omega
  have hsym : (mathonC φ)ᵀ = mathonC φ := by
    ext u v
    rcases u with _ | ⟨a, x⟩ <;> rcases v with _ | ⟨b, y⟩
    · rfl
    · rfl
    · rfl
    · simp only [transpose_apply, mathonC]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceDIte]
        have := congrFun (congrFun (matS0_transpose hK hK4) x) y
        simpa [transpose_apply] using this
      · have hba : b ≠ a := Ne.symm hab
        rw [dif_neg hba, dif_neg hab]
        have hnegq : qchar F (a - b) = qchar F (b - a) := by
          rw [show a - b = -(b - a) by ring, qchar_neg_of_mod4_eq_one hF4]
        have hsub : (⟨a - b, sub_ne_zero.mpr (Ne.symm hba)⟩ : {d : F // d ≠ 0}) =
            ⟨-(b - a), neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab))⟩ := by
          ext; ring
        rw [hnegq, hsub, hφ ⟨b - a, sub_ne_zero.mpr (Ne.symm hab)⟩, ← matM_transpose hK hK4]
        rfl
  refine ⟨hsym, ?_, ?_, ?_⟩
  · rintro (_ | ⟨a, x⟩)
    · rfl
    · simp [mathonC, matS0_diag]
  · intro u v huv
    rcases u with _ | ⟨a, x⟩ <;> rcases v with _ | ⟨b, y⟩
    · exact absurd rfl huv
    · left; rfl
    · left; rfl
    · simp only [mathonC]
      by_cases hab : a = b
      · subst hab
        rw [dif_pos rfl]
        have hxy : x ≠ y := fun h => huv (by rw [h])
        exact matS0_pm hxy
      · rw [dif_neg hab]
        rcases qchar_pm (sub_ne_zero.mpr (Ne.symm hab)) with h1 | h1 <;>
          rcases matM_pm (φ ⟨b - a, sub_ne_zero.mpr (Ne.symm hab)⟩) x y with h2 | h2 <;>
          simp [h1, h2]
  · rw [hsym]
    ext u v
    rw [mul_apply, Matrix.smul_apply, one_apply, smul_eq_mul, Fintype.sum_option]
    rcases u with _ | ⟨a, x⟩ <;> rcases v with _ | ⟨b, y⟩
    · simp only [mathonC, mul_zero, zero_add, mul_one, sum_const, card_univ, nsmul_eq_mul,
        if_true, Fintype.card_prod, hcard]
      push_cast
      ring
    · have hne : (none : Option (F × (K × K))) ≠ some (b, y) := by simp
      have hzero : mathonC φ none none * mathonC φ none (some (b, y)) = 0 := by
        simp [mathonC]
      have hone : ∀ p : F × (K × K), mathonC φ none (some p) = 1 := fun _ => rfl
      rw [hzero, zero_add, if_neg hne, mul_zero]
      simp_rw [hone, one_mul]
      rw [Fintype.sum_prod_type]
      have hin : ∀ c : F,
          (∑ z : K × K, mathonC φ (some (c, z)) (some (b, y))) =
          if c = b then 0 else -(Fintype.card K : ℝ) * qchar F (b - c) := by
        intro c
        dsimp only [mathonC]
        by_cases hcb : c = b
        · subst hcb
          simp only [↓reduceDIte]
          have : ∀ z : K × K, matS0 K z y = matS0 K y z := by
            intro z
            have := congrFun (congrFun (matS0_transpose hK hK4) y) z
            simpa [transpose_apply] using this
          simp_rw [this]
          exact matS0_rowSum hK y
        · simp only [dif_neg hcb, if_neg hcb, ← mul_sum]
          have htr : ∀ z : K × K,
              matM K (φ ⟨b - c, sub_ne_zero.mpr (Ne.symm hcb)⟩) z y =
                matM K (mathonInv K (φ ⟨b - c, sub_ne_zero.mpr (Ne.symm hcb)⟩)) y z := by
            intro z
            have := congrFun (congrFun (matM_transpose hK hK4 (φ ⟨b - c, sub_ne_zero.mpr (Ne.symm hcb)⟩)) y) z
            simpa [transpose_apply] using this
          simp_rw [htr, matM_rowSum hK]
          ring
      simp_rw [hin]
      have hsub : ∀ c : F,
          (if c = b then (0 : ℝ) else -(Fintype.card K : ℝ) * qchar F (b - c)) =
            -(Fintype.card K : ℝ) * qchar F (b - c) := by
        intro c; by_cases hcb : c = b <;> simp [hcb, qchar_zero]
      simp_rw [hsub, ← mul_sum, sum_qchar_sub_left hF b, mul_zero]
    · simp only [Option.some_ne_none, if_false, mul_zero]
      rw [Fintype.sum_prod_type]
      have hin : ∀ c : F,
          (∑ z : K × K, mathonC φ (some (a, x)) (some (c, z)) * 1) =
            -(Fintype.card K : ℝ) * qchar F (c - a) := by
        intro c
        simp_rw [mul_one]
        dsimp only [mathonC]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceDIte, sub_self, qchar_zero, mul_zero]
          exact matS0_rowSum hK x
        · simp only [dif_neg hac, ← mul_sum, matM_rowSum hK]
          ring
      have hzero : mathonC φ (some (a, x)) none * mathonC φ none none = 0 := by
        simp [mathonC]
      have hone : ∀ p : F × (K × K), mathonC φ (some p) none = 1 := fun _ => rfl
      simp_rw [hzero, zero_add, hone, hin, ← mul_sum, sum_qchar_sub_right hF a, mul_zero]
    · have hnone_prod : mathonC φ (some (a, x)) none * mathonC φ none (some (b, y)) = 1 := by
        simp [mathonC]
      rw [hnone_prod, Fintype.sum_prod_type]
      by_cases hab : a = b
      · subst hab
        rw [← add_sum_erase _ _ (mem_univ a)]
        have hdiag : (∑ z : K × K,
            mathonC φ (some (a, x)) (some (a, z)) * mathonC φ (some (a, z)) (some (a, y))) =
            if x = y then (Fintype.card K : ℝ) ^ 2 - 1 else -1 := by
          dsimp only [mathonC]
          simp only [↓reduceDIte]
          exact matS0_mul_self hK hK4 x y
        let termM : F → ℝ := fun c =>
          if hc : c ≠ a then
            (matM K (φ ⟨c - a, sub_ne_zero.mpr hc⟩) *
              (matM K (φ ⟨c - a, sub_ne_zero.mpr hc⟩))ᵀ) x y
          else 0
        have hoff : ∀ c ∈ univ.erase a,
            (∑ z : K × K,
              mathonC φ (some (a, x)) (some (c, z)) * mathonC φ (some (c, z)) (some (a, y))) =
            termM c := by
          intro c hc
          have hca : c ≠ a := (mem_erase.mp hc).1
          have hac : a ≠ c := Ne.symm hca
          dsimp only [mathonC, termM]
          simp only [dif_neg hac, dif_neg hca, dif_pos hca]
          have hq : qchar F (c - a) * qchar F (a - c) = 1 := by
            rw [show a - c = -(c - a) by ring, qchar_neg_of_mod4_eq_one hF4,
              qchar_sq (sub_ne_zero.mpr hca)]
          have hsub : (⟨a - c, sub_ne_zero.mpr (Ne.symm hca)⟩ : {d : F // d ≠ 0}) =
              ⟨-(c - a), neg_ne_zero.mpr (sub_ne_zero.mpr hca)⟩ := by ext; ring
          rw [hsub, hφ ⟨c - a, sub_ne_zero.mpr hca⟩, ← matM_transpose hK hK4, mul_apply]
          have hmul : ∀ z : K × K,
              qchar F (c - a) * matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩) x z *
                (qchar F (a - c) * (matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩))ᵀ z y) =
              matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩) x z *
                (matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩))ᵀ z y := by
            intro z
            calc _ = (qchar F (c - a) * qchar F (a - c)) *
                  (matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩) x z *
                    (matM K (φ ⟨c - a, sub_ne_zero.mpr hca⟩))ᵀ z y) := by ring
              _ = _ := by rw [hq, one_mul]
          exact sum_congr rfl (fun z _ => hmul z)
        rw [hdiag, sum_congr rfl hoff]
        have hbij : ∑ c ∈ univ.erase a, termM c =
            ∑ i : MathonIdx K, (matM K i * (matM K i)ᵀ) x y := by
          have h1 : ∑ c ∈ univ.erase a, termM c =
              ∑ d : {d : F // d ≠ 0}, (matM K (φ d) * (matM K (φ d))ᵀ) x y := by
            refine sum_nbij' (fun c => if hc : c ≠ a then ⟨c - a, sub_ne_zero.mpr hc⟩ else ⟨1, one_ne_zero⟩)
              (fun d => d.1 + a) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro d _
              exact mem_erase.mpr ⟨by intro h; exact d.2 (by linear_combination h), mem_univ _⟩
            · intro c hc
              have hca : c ≠ a := (mem_erase.mp hc).1
              simp [hca]
            · intro d _
              have hda : d.1 + a ≠ a := by intro h; exact d.2 (by linear_combination h)
              simp [hda]
            · intro c hc
              have hca : c ≠ a := (mem_erase.mp hc).1
              simp [termM, hca]
          rw [h1]
          exact Fintype.sum_equiv φ _ _ (fun _ => rfl)
        rw [hbij, sum_matM_mul_transpose hK hK4 x y]
        by_cases hxy : x = y
        · subst hxy; simp; ring
        · have hne : some (a, x) ≠ some (a, y) := fun h => hxy (by injection h with h'; exact congrArg Prod.snd h')
          simp [hxy, hne]
      · have hne_uv : some (a, x) ≠ some (b, y) := fun h => hab (by injection h with h'; exact congrArg Prod.fst h')
        rw [if_neg hne_uv, mul_zero]
        have hba : b ≠ a := Ne.symm hab
        have hmem_b : b ∈ univ.erase a := mem_erase.mpr ⟨hba, mem_univ b⟩
        rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hmem_b]
        have hterm_ab :
            (∑ z : K × K,
              mathonC φ (some (a, x)) (some (a, z)) * mathonC φ (some (a, z)) (some (b, y))) +
            (∑ z : K × K,
              mathonC φ (some (a, x)) (some (b, z)) * mathonC φ (some (b, z)) (some (b, y))) = 0 := by
          dsimp only [mathonC]
          simp only [↓reduceDIte, dif_neg hab]
          set i0 := φ ⟨b - a, sub_ne_zero.mpr hba⟩
          have s1 : (∑ z : K × K, matS0 K x z * (qchar F (b - a) * matM K i0 z y)) =
              qchar F (b - a) * (matS0 K * matM K i0) x y := by
            rw [mul_apply, mul_sum]
            refine sum_congr rfl (fun z _ => by ring)
          have s2 : (∑ z : K × K, qchar F (b - a) * matM K i0 x z * matS0 K z y) =
              qchar F (b - a) * (matM K i0 * matS0 K) x y := by
            rw [mul_apply, mul_sum]
            refine sum_congr rfl (fun z _ => by ring)
          rw [s1, s2, ← mul_add, matS0_anticomm hK hK4 i0 x y, mul_zero]
        have hrest : ∀ c ∈ (univ.erase a).erase b,
            (∑ z : K × K,
              mathonC φ (some (a, x)) (some (c, z)) * mathonC φ (some (c, z)) (some (b, y))) =
            qchar F (c - a) * qchar F (c - b) := by
          intro c hc
          have hcb : c ≠ b := (mem_erase.mp hc).1
          have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
          have hac : a ≠ c := Ne.symm hca
          dsimp only [mathonC]
          simp only [dif_neg hac, dif_neg hcb]
          set d1 : {d : F // d ≠ 0} := ⟨c - a, sub_ne_zero.mpr hca⟩
          set d2 : {d : F // d ≠ 0} := ⟨b - c, sub_ne_zero.mpr (Ne.symm hcb)⟩
          have hne_inv : φ d2 ≠ mathonInv K (φ d1) := by
            intro heq
            rw [← hφ d1] at heq
            have hdd := φ.injective heq
            have hval : b - c = -(c - a) := congrArg Subtype.val hdd
            exact hab (by linear_combination -hval)
          have hmul : (∑ z : K × K, qchar F (c - a) * matM K (φ d1) x z * (qchar F (b - c) * matM K (φ d2) z y)) =
              qchar F (c - a) * qchar F (b - c) * (matM K (φ d1) * matM K (φ d2)) x y := by
            rw [mul_apply, mul_sum]
            refine sum_congr rfl (fun z _ => by ring)
          rw [hmul, matM_mul_matM_of_ne_inv hK hK4 hne_inv x y, mul_one,
            show b - c = -(c - b) by ring, qchar_neg_of_mod4_eq_one hF4]
        have hsum_rest :
            (∑ c ∈ (univ.erase a).erase b, qchar F (c - a) * qchar F (c - b)) = -1 := by
          have htot := sum_qchar_mul_shift hF a b
          rw [if_neg hab, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ hmem_b] at htot
          simp only [sub_self, qchar_zero, zero_mul, mul_zero, zero_add] at htot
          exact htot
        rw [sum_congr rfl hrest, hsum_rest]
        linarith

private lemma exists_galois_field {q : ℕ} (hq : IsPrimePow q) (hodd : q % 2 = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K),
      Fintype.card K = q ∧ ringChar K ≠ 2 := by
  obtain ⟨r, k, hr, hk, hrk⟩ := hq
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have _ : Fact r.Prime := ⟨hrp⟩
  let _ : Fintype (GaloisField r k) := Fintype.ofFinite (GaloisField r k)
  refine ⟨GaloisField r k, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card r k (Nat.ne_of_gt hk), hrk]
  · have hchar : ringChar (GaloisField r k) = r := by
      have _ : CharP (GaloisField r k) r := inferInstance
      exact CharP.ringChar_of_prime_eq_zero hrp (CharP.cast_eq_zero (GaloisField r k) r)
    rw [hchar]
    intro hr2
    rw [hr2] at hrk
    have hdvd : 2 ∣ q := by
      rw [← hrk]
      exact dvd_pow_self 2 (Nat.ne_of_gt hk)
    omega

end Assembly

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R4.H1 := by
  intro q hq_pp hq4 hp_pp
  obtain ⟨K, _, _, _, hKcard, hKchar⟩ := exists_galois_field hq_pp (by omega)
  obtain ⟨F, _, _, _, hFcard, hFchar⟩ := exists_galois_field hp_pp (by omega)
  have hK4 : Fintype.card K % 4 = 3 := by omega
  have hcard : Fintype.card F = Fintype.card K + 2 := by omega
  obtain ⟨φ, hφ⟩ := exists_equivariant_bij hKchar hK4 hFchar hcard
  obtain ⟨hsym, hdiag, hpm, hmul⟩ := mathonC_properties hKchar hK4 hFchar hcard φ hφ
  have htot_card : Fintype.card (Option (F × (K × K))) = q ^ 2 * (q + 2) + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, hKcard, hFcard]
    ring
  let e : Option (F × (K × K)) ≃ Fin (q ^ 2 * (q + 2) + 1) :=
    Fintype.equivOfCardEq (by rw [htot_card, Fintype.card_fin])
  refine ⟨(mathonC φ).reindex e e, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, reindex_apply, submatrix_apply]
    have := congrFun (congrFun hsym (e.symm i)) (e.symm j)
    simpa [transpose_apply] using this
  · intro i
    simp only [reindex_apply, submatrix_apply]
    exact hdiag (e.symm i)
  · intro i j hij
    simp only [reindex_apply, submatrix_apply]
    exact hpm (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  · have htr : ((mathonC φ).reindex e e)ᵀ = (mathonC φ)ᵀ.reindex e e := by
      ext i j; simp [transpose_apply, reindex_apply, submatrix_apply]
    have hrm : (mathonC φ)ᵀ.reindex e e * (mathonC φ).reindex e e =
        ((mathonC φ)ᵀ * mathonC φ).reindex e e := by
      ext i j
      simp only [mul_apply, reindex_apply, submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [htr, hrm, hmul, hKcard]
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply, one_apply, smul_eq_mul,
      Equiv.symm_apply_eq]
    by_cases hij : i = j <;> simp [hij]
