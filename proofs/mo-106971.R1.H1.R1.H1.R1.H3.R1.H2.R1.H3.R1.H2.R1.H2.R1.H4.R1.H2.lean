import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

open CategoryTheory Simplicial
open scoped BigOperators
noncomputable section

private theorem face_swap {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (h : i.val ≤ j.val) :
    i.succAbove ∘ j.succAbove =
      j.succ.succAbove ∘ (i.castLT (by omega) : Fin (n + 2)).succAbove := by
  have eq := SimplexCategory.δ_comp_δ'' (i := i) (j := j) (show i ≤ j.castSucc from h)
  funext k
  exact congrArg (fun f => f.toOrderHom k) eq.symm

private theorem alternatingTwice {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : (Fin (n + 1) → Fin (n + 3)) → M) (s : ℕ)
    (h : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)), ∀ (hi : i.val ≤ j.val),
      f (i.succAbove ∘ j.succAbove) = f (j.succ.succAbove ∘
        (i.castLT (by omega) : Fin (n + 2)).succAbove)) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      (-1 : ℤ) ^ (s + i.val) • ((-1 : ℤ) ^ (s + j.val) •
        f (i.succAbove ∘ j.succAbove)) = 0 := by
  classical
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := Finset.univ.filter (fun ij : P => (ij.2 : ℕ) ≤ (ij.1 : ℕ))
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨j, i⟩ hij ⟨j', i'⟩ hij' eq
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd eq,
      by simpa [φ, Fin.castSucc_castLT] using congrArg Fin.castSucc (congrArg Prod.fst eq)⟩
  · rintro ⟨j', i'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(i'.pred ?_, Fin.castSucc j'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hij
    have hij' : i.val ≤ j.val := (Finset.mem_filter.mp hij).2
    dsimp [φ]
    rw [h i j hij']
    simp only [smul_smul, ← neg_smul]
    congr 1
    rw [show s + (j.val + 1) = (s + j.val) + 1 by omega, pow_succ]
    ring

private abbrev Cube (p q r : ℕ) :=
  { a : Fin (p + 1) → Fin (q + 1) → Fin (r + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def box {P Q R : Type} (a : P → Q → R → ℤ)
    (i₀ i₁ : P) (j₀ j₁ : Q) (k₀ k₁ : R) : ℤ :=
  a i₁ j₁ k₁ - a i₀ j₁ k₁ - a i₁ j₀ k₁ - a i₁ j₁ k₀ +
    a i₀ j₀ k₁ + a i₀ j₁ k₀ + a i₁ j₀ k₀ - a i₀ j₀ k₀

private def pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) : Cube p' q' r' :=
  ⟨fun i j k => box a.val (f 0) (f i) (g 0) (g j) (h 0) (h k),
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring⟩

private abbrev Cell := Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, Cube p q r

private def cellDegree (x : Cell) : ℕ := x.1 + x.2.1 + x.2.2.1

private def firstFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨0, _, _, _⟩ => 0
  | ⟨p + 1, q, r, a⟩ =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, r, pull a i.succAbove id id⟩ ((-1) ^ i.val)

private def secondFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, 0, _, _⟩ => 0
  | ⟨p, q + 1, r, a⟩ =>
      ∑ i : Fin (q + 2), Finsupp.single ⟨p, q, r, pull a id i.succAbove id⟩ ((-1) ^ (p + i.val))

private def thirdFaces (x : Cell) : Cell →₀ ℤ := match x with
  | ⟨_, _, 0, _⟩ => 0
  | ⟨p, q, r + 1, a⟩ =>
      ∑ i : Fin (r + 2), Finsupp.single ⟨p, q, r, pull a id id i.succAbove⟩ ((-1) ^ (p + q + i.val))

private def totalDiff : (Cell →₀ ℤ) →ₗ[ℤ] (Cell →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => firstFaces x + secondFaces x + thirdFaces x

private def totalDeg (k : ℕ) : Submodule ℤ (Cell →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { x | cellDegree x = k }



private abbrev Chains := Cell →₀ ℤ

private theorem pull_pull {p q r p' q' r' p'' q'' r'' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1))
    (f' : Fin (p'' + 1) → Fin (p' + 1)) (g' : Fin (q'' + 1) → Fin (q' + 1))
    (h' : Fin (r'' + 1) → Fin (r' + 1)) :
    pull (pull a f g h) f' g' h' = pull a (f ∘ f') (g ∘ g') (h ∘ h') := by
  apply Subtype.ext
  funext i j k
  simp only [pull, box, Function.comp_apply]
  ring

private abbrev d₁ : Chains →ₗ[ℤ] Chains := Finsupp.linearCombination ℤ firstFaces
private abbrev d₂ : Chains →ₗ[ℤ] Chains := Finsupp.linearCombination ℤ secondFaces
private abbrev d₃ : Chains →ₗ[ℤ] Chains := Finsupp.linearCombination ℤ thirdFaces

private theorem d₁_single (x : Cell) (c : ℤ) :
    d₁ (Finsupp.single x c) = c • firstFaces x := by simp
private theorem d₂_single (x : Cell) (c : ℤ) :
    d₂ (Finsupp.single x c) = c • secondFaces x := by simp
private theorem d₃_single (x : Cell) (c : ℤ) :
    d₃ (Finsupp.single x c) = c • thirdFaces x := by simp

private theorem cancelMixed {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M]
    (f : I → J → M) (a : I → ℕ) (b : J → ℕ) :
    (∑ i, (-1 : ℤ) ^ a i • ∑ j, (-1 : ℤ) ^ b j • f i j) +
      (∑ j, (-1 : ℤ) ^ (b j + 1) • ∑ i, (-1 : ℤ) ^ a i • f i j) = 0 := by
  rw [← eq_neg_iff_add_eq_zero]
  simp only [pow_succ, mul_neg, mul_one, neg_smul, ← Finset.sum_neg_distrib, neg_neg]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem square₁ (x : Cell) : d₁ (firstFaces x) = 0 := by
  rcases x with ⟨_ | _ | p, q, r, a⟩
  · simp [firstFaces]
  · simp [firstFaces]
  · simp only [firstFaces, map_sum, d₁_single, pull_pull, Function.comp_id]
    simpa only [Finset.smul_sum, Nat.zero_add, Finsupp.smul_single, smul_eq_mul, mul_one] using
      alternatingTwice (fun f => Finsupp.single (⟨p, q, r, pull a f id id⟩ : Cell) (1 : ℤ)) 0
        (fun i j h => by rw [face_swap (i := i) (j := j) h])

private theorem square₂ (x : Cell) : d₂ (secondFaces x) = 0 := by
  rcases x with ⟨p, _ | _ | q, r, a⟩
  · simp [secondFaces]
  · simp [secondFaces]
  · simp only [secondFaces, map_sum, d₂_single, pull_pull, Function.comp_id]
    simpa only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, mul_one] using
      alternatingTwice (fun f => Finsupp.single (⟨p, q, r, pull a id f id⟩ : Cell) (1 : ℤ)) p
        (fun i j h => by rw [face_swap (i := i) (j := j) h])

private theorem square₃ (x : Cell) : d₃ (thirdFaces x) = 0 := by
  rcases x with ⟨p, q, _ | _ | r, a⟩
  · simp [thirdFaces]
  · simp [thirdFaces]
  · simp only [thirdFaces, map_sum, d₃_single, pull_pull, Function.comp_id]
    simpa only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, mul_one] using
      alternatingTwice (fun f => Finsupp.single (⟨p, q, r, pull a id id f⟩ : Cell) (1 : ℤ)) (p + q)
        (fun i j h => by rw [face_swap (i := i) (j := j) h])

private theorem mixed₁₂ (x : Cell) : d₂ (firstFaces x) + d₁ (secondFaces x) = 0 := by
  rcases x with ⟨_ | p, _ | q, r, a⟩
  all_goals simp only [firstFaces, secondFaces, map_zero, map_sum, d₁_single, d₂_single,
    smul_zero, Finset.sum_const_zero, add_zero, pull_pull, Function.comp_id, Function.id_comp]
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Nat.add_right_comm p] using
    cancelMixed (fun (i : Fin (p + 2)) (j : Fin (q + 2)) =>
      Finsupp.single (⟨p, q, r, pull a i.succAbove j.succAbove id⟩ : Cell) (1 : ℤ))
      Fin.val (fun j => p + j.val)

private theorem mixed₁₃ (x : Cell) : d₃ (firstFaces x) + d₁ (thirdFaces x) = 0 := by
  rcases x with ⟨_ | p, q, _ | r, a⟩
  all_goals simp only [firstFaces, thirdFaces, map_zero, map_sum, d₁_single, d₃_single,
    smul_zero, Finset.sum_const_zero, add_zero, pull_pull, Function.comp_id, Function.id_comp]
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Nat.succ_add,
    Nat.add_right_comm (p + q)] using
    cancelMixed (fun (i : Fin (p + 2)) (j : Fin (r + 2)) =>
      Finsupp.single (⟨p, q, r, pull a i.succAbove id j.succAbove⟩ : Cell) (1 : ℤ))
      Fin.val (fun j => p + q + j.val)

private theorem mixed₂₃ (x : Cell) : d₃ (secondFaces x) + d₂ (thirdFaces x) = 0 := by
  rcases x with ⟨p, _ | q, _ | r, a⟩
  all_goals simp only [secondFaces, thirdFaces, map_zero, map_sum, d₂_single, d₃_single,
    smul_zero, Finset.sum_const_zero, add_zero, pull_pull, Function.comp_id, Function.id_comp]
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Nat.add_succ, Nat.succ_add, Nat.add_zero] using
    cancelMixed (fun (i : Fin (q + 2)) (j : Fin (r + 2)) =>
      Finsupp.single (⟨p, q, r, pull a id i.succAbove j.succAbove⟩ : Cell) (1 : ℤ))
      (fun i => p + i.val) (fun j => p + q + j.val)

private theorem differential_components : totalDiff = d₁ + d₂ + d₃ := by
  ext x
  simp [totalDiff, LinearMap.add_apply]

private theorem square_zero (x : Chains) : totalDiff (totalDiff x) = 0 := by
  have onCell (c : Cell) : totalDiff (totalDiff (Finsupp.single c 1)) = 0 := by
    have hc : totalDiff (Finsupp.single c 1) = firstFaces c + secondFaces c + thirdFaces c := by
      simp [totalDiff]
    rw [hc, differential_components]
    simp only [LinearMap.add_apply, map_add, square₁, square₂, square₃]
    calc
      _ = (d₂ (firstFaces c) + d₁ (secondFaces c)) +
          (d₃ (firstFaces c) + d₁ (thirdFaces c)) +
          (d₃ (secondFaces c) + d₂ (thirdFaces c)) := by abel
      _ = 0 := by rw [mixed₁₂, mixed₁₃, mixed₂₃, add_zero, add_zero]
  have h : totalDiff.comp totalDiff = 0 := by
    apply Finsupp.lhom_ext
    intro c z
    change totalDiff (totalDiff (Finsupp.single c z)) = 0
    rw [← Finsupp.smul_single_one c z, map_smul, map_smul, onCell, smul_zero]
  exact DFunLike.congr_fun h x


private def degenerate (x : Cell) : Prop :=
  (∃ i : Fin x.1, ∀ j k, x.2.2.2.val i.castSucc j k = x.2.2.2.val i.succ j k) ∨
  (∃ j : Fin x.2.1, ∀ i k, x.2.2.2.val i j.castSucc k = x.2.2.2.val i j.succ k) ∨
  (∃ k : Fin x.2.2.1, ∀ i j, x.2.2.2.val i j k.castSucc = x.2.2.2.val i j k.succ)

private def degenerateChains (k : ℕ) : Submodule ℤ Chains :=
  Finsupp.supported ℤ ℤ {x | cellDegree x = k ∧ degenerate x}


private def repeatAt (x : Cell) (a j : ℕ) : Prop :=
  match a with
  | 0 => ∃ i : Fin x.1, i.val = j ∧
      ∀ v w, x.2.2.2.val i.castSucc v w = x.2.2.2.val i.succ v w
  | 1 => ∃ i : Fin x.2.1, i.val = j ∧
      ∀ u w, x.2.2.2.val u i.castSucc w = x.2.2.2.val u i.succ w
  | 2 => ∃ i : Fin x.2.2.1, i.val = j ∧
      ∀ u v, x.2.2.2.val u v i.castSucc = x.2.2.2.val u v i.succ
  | _ => False

private theorem repeat_iff (x : Cell) :
    degenerate x ↔ ∃ a j : ℕ, a < 3 ∧ repeatAt x a j := by
  constructor
  · intro h
    rcases h with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩
    · exact ⟨0, i, by decide, i, rfl, h⟩
    · exact ⟨1, i, by decide, i, rfl, h⟩
    · exact ⟨2, i, by decide, i, rfl, h⟩
  · rintro ⟨a, j, ha, h⟩
    rcases a with _ | _ | _ | a
    · obtain ⟨i, _, h⟩ := h
      exact Or.inl ⟨i, h⟩
    · obtain ⟨i, _, h⟩ := h
      exact Or.inr (Or.inl ⟨i, h⟩)
    · obtain ⟨i, _, h⟩ := h
      exact Or.inr (Or.inr ⟨i, h⟩)
    · omega

private theorem repeat_lt_degree {x : Cell} {a j : ℕ} (h : repeatAt x a j) :
    j < cellDegree x := by
  unfold cellDegree
  rcases a with _ | _ | _ | a
  · obtain ⟨i, rfl, _⟩ := h
    have hi : i.val < x.1 := i.isLt
    omega
  · obtain ⟨i, rfl, _⟩ := h
    have hi : i.val < x.2.1 := i.isLt
    omega
  · obtain ⟨i, rfl, _⟩ := h
    have hi : i.val < x.2.2.1 := i.isLt
    omega
  · exact False.elim h

-- Order repeated slices by position, then by direction.
private def filtration (k m : ℕ) : Submodule ℤ Chains :=
  Finsupp.supported ℤ ℤ {x | cellDegree x = k ∧
    ∃ a j : ℕ, a < 3 ∧ 3 * j + a < m ∧ repeatAt x a j}

private theorem filtration_zero (k : ℕ) : filtration k 0 = ⊥ := by
  let s : Set Cell := fun x => cellDegree x = k ∧
    ∃ a j : ℕ, a < 3 ∧ 3 * j + a < 0 ∧ repeatAt x a j
  have hs : s = ∅ := by
    ext c
    change (cellDegree c = k ∧
      (∃ a j : ℕ, a < 3 ∧ 3 * j + a < 0 ∧ repeatAt c a j)) ↔ False
    simp
  change Finsupp.supported ℤ ℤ s = ⊥
  rw [hs, Finsupp.supported_empty]

private theorem mem_full_filtration {x : Chains} {k : ℕ} (hx : x ∈ degenerateChains k) :
    x ∈ filtration k (3 * k) := by
  intro c hc
  obtain ⟨hdegree, hdegenerate⟩ := hx hc
  obtain ⟨a, j, ha, hr⟩ := (repeat_iff c).mp hdegenerate
  have hj := repeat_lt_degree hr
  exact ⟨hdegree, a, j, ha, by omega, hr⟩

private theorem support_map {s : Set Cell} {t : Submodule ℤ Chains}
    (f : Chains →ₗ[ℤ] Chains)
    (h : ∀ x ∈ s, f (Finsupp.single x 1) ∈ t) :
    ∀ x ∈ Finsupp.supported ℤ ℤ s, f x ∈ t := by
  rw [Finsupp.supported_eq_span_single]
  have hle : Submodule.span ℤ ((fun c : Cell => Finsupp.single c (1 : ℤ)) '' s) ≤ t.comap f :=
    Submodule.span_le.mpr (by rintro _ ⟨c, hc, rfl⟩; exact h c hc)
  exact fun x hx => hle hx

-- Duplicate the selected slice with the sign for the total differential.
private def insertCell (a j : ℕ) (x : Cell) : Chains :=
  match x with
  | ⟨p,q,r,c⟩ =>
    match a with
    | 0 => if h : j ≤ p then
        Finsupp.single ⟨p + 1,q,r,pull c (Fin.predAbove ⟨j, by omega⟩) id id⟩ ((-1) ^ j)
      else 0
    | 1 => if h : j ≤ q then
        Finsupp.single ⟨p,q + 1,r,pull c id (Fin.predAbove ⟨j, by omega⟩) id⟩ ((-1) ^ (p + j))
      else 0
    | 2 => if h : j ≤ r then
        Finsupp.single ⟨p,q,r + 1,pull c id id (Fin.predAbove ⟨j, by omega⟩)⟩ ((-1) ^ (p + q + j))
      else 0
    | _ => 0

private abbrev insertLinear (a j : ℕ) : Chains →ₗ[ℤ] Chains :=
  Finsupp.linearCombination ℤ (insertCell a j)

private theorem predAbove_repeat {n : ℕ} (i : Fin (n + 1)) :
    i.predAbove i.castSucc = i.predAbove i.succ := by simp

private theorem insert_mem (k a j : ℕ) :
    ∀ x ∈ totalDeg k, insertLinear a j x ∈ degenerateChains (k + 1) := by
  apply support_map
  rintro ⟨p,q,r,c⟩ hx
  change p + q + r = k at hx
  rw [Finsupp.linearCombination_single, one_smul]
  rcases a with _ | _ | _ | a
  · by_cases h : j ≤ p
    · simp only [insertCell, dif_pos h]
      apply Finsupp.single_mem_supported
      refine ⟨by change p + 1 + q + r = k + 1; omega, Or.inl ⟨⟨j, Nat.lt_succ_of_le h⟩, ?_⟩⟩
      intro v w
      simp only [pull, predAbove_repeat]
    · simpa [insertCell, h] using (degenerateChains (k + 1)).zero_mem
  · by_cases h : j ≤ q
    · simp only [insertCell, dif_pos h]
      apply Finsupp.single_mem_supported
      refine ⟨by change p + (q + 1) + r = k + 1; omega, Or.inr (Or.inl ⟨⟨j, Nat.lt_succ_of_le h⟩, ?_⟩)⟩
      intro u w
      simp only [pull, predAbove_repeat]
    · simpa [insertCell, h] using (degenerateChains (k + 1)).zero_mem
  · by_cases h : j ≤ r
    · simp only [insertCell, dif_pos h]
      apply Finsupp.single_mem_supported
      refine ⟨by change p + q + (r + 1) = k + 1; omega, Or.inr (Or.inr ⟨⟨j, Nat.lt_succ_of_le h⟩, ?_⟩)⟩
      intro u v
      simp only [pull, predAbove_repeat]
    · simpa [insertCell, h] using (degenerateChains (k + 1)).zero_mem
  · simpa [insertCell] using (degenerateChains (k + 1)).zero_mem

-- On cycles, subtract the boundary of the inserted chain.
private def corrected (a j : ℕ) : Chains →ₗ[ℤ] Chains :=
  LinearMap.id - (totalDiff.comp (insertLinear a j) + (insertLinear a j).comp totalDiff)

private def Lowers (a : ℕ) : Prop := ∀ k j : ℕ, ∀ x : Cell,
  cellDegree x = k →
  (∃ b i : ℕ, b < 3 ∧ 3 * i + b ≤ 3 * j + a ∧ repeatAt x b i) →
  corrected a j (Finsupp.single x 1) ∈ filtration k (3 * j + a)

private theorem degenerate_exact (h0 : Lowers 0) (h1 : Lowers 1) (h2 : Lowers 2)
    (k : ℕ) (x : Chains) (hx : x ∈ degenerateChains k) (hcycle : totalDiff x = 0) :
    ∃ y ∈ degenerateChains (k + 1), totalDiff y = x := by
  suffices h : ∀ m x, x ∈ filtration k m → totalDiff x = 0 →
      ∃ y ∈ degenerateChains (k + 1), totalDiff y = x by
    exact h _ x (mem_full_filtration hx) hcycle
  intro m
  induction m with
  | zero =>
    intro x hx _
    rw [filtration_zero, Submodule.mem_bot] at hx
    exact ⟨0, Submodule.zero_mem _, by simpa using hx.symm⟩
  | succ m ih =>
    intro x hx hcycle
    let a := m % 3
    let j := m / 3
    have ha : a < 3 := Nat.mod_lt _ (by decide)
    have hj : 3 * j + a = m := by dsimp [a, j]; omega
    have lower : Lowers a := by
      have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases hcases with h | h | h
      · rw [h]; exact h0
      · rw [h]; exact h1
      · rw [h]; exact h2
    have moved : corrected a j x ∈ filtration k m := by
      apply support_map (s := {c | cellDegree c = k ∧
        ∃ b i : ℕ, b < 3 ∧ 3 * i + b < m + 1 ∧ repeatAt c b i}) (corrected a j) _ x hx
      rintro c ⟨hd, b, i, hb, hi, hr⟩
      rw [← hj]
      exact lower k j c hd ⟨b, i, hb, by omega, hr⟩
    have xdegree : x ∈ totalDeg k := fun c hc => (hx hc).1
    let y := insertLinear a j x
    have hy : y ∈ degenerateChains (k + 1) := insert_mem k a j x xdegree
    have step : corrected a j x = x - totalDiff y := by simp [corrected, hcycle, y]
    rw [step] at moved
    have cycle : totalDiff (x - totalDiff y) = 0 := by rw [map_sub, hcycle, square_zero, sub_zero]
    obtain ⟨z, hz, he⟩ := ih _ moved cycle
    exact ⟨z + y, Submodule.add_mem _ hz hy, by rw [map_add, he, sub_add_cancel]⟩

private theorem insert_single (a j : ℕ) (x : Cell) (c : ℤ) :
    insertLinear a j (Finsupp.single x c) = c • insertCell a j x := by simp


private theorem mixed_insert_01 (j : ℕ) (x : Cell) :
    d₂ (insertCell 0 j x) + insertLinear 0 j (secondFaces x) = 0 := by
  rcases x with ⟨p, _ | q, r, c⟩
  · by_cases h : j ≤ p <;>
      simp [insertCell, secondFaces, h, d₂_single]
  · by_cases h : j ≤ p
    · simp only [insertCell, secondFaces, dif_pos h, d₂_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, secondFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private theorem mixed_insert_02 (j : ℕ) (x : Cell) :
    d₃ (insertCell 0 j x) + insertLinear 0 j (thirdFaces x) = 0 := by
  rcases x with ⟨p, q, _ | r, c⟩
  · by_cases h : j ≤ p <;>
      simp [insertCell, thirdFaces, h, d₃_single]
  · by_cases h : j ≤ p
    · simp only [insertCell, thirdFaces, dif_pos h, d₃_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, thirdFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private theorem mixed_insert_10 (j : ℕ) (x : Cell) :
    d₁ (insertCell 1 j x) + insertLinear 1 j (firstFaces x) = 0 := by
  rcases x with ⟨_ | p, q, r, c⟩
  · by_cases h : j ≤ q <;>
      simp [insertCell, firstFaces, h, d₁_single]
  · by_cases h : j ≤ q
    · simp only [insertCell, firstFaces, dif_pos h, d₁_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, firstFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private theorem mixed_insert_12 (j : ℕ) (x : Cell) :
    d₃ (insertCell 1 j x) + insertLinear 1 j (thirdFaces x) = 0 := by
  rcases x with ⟨p, q, _ | r, c⟩
  · by_cases h : j ≤ q <;>
      simp [insertCell, thirdFaces, h, d₃_single]
  · by_cases h : j ≤ q
    · simp only [insertCell, thirdFaces, dif_pos h, d₃_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, thirdFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private theorem mixed_insert_20 (j : ℕ) (x : Cell) :
    d₁ (insertCell 2 j x) + insertLinear 2 j (firstFaces x) = 0 := by
  rcases x with ⟨_ | p, q, r, c⟩
  · by_cases h : j ≤ r <;>
      simp [insertCell, firstFaces, h, d₁_single]
  · by_cases h : j ≤ r
    · simp only [insertCell, firstFaces, dif_pos h, d₁_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, firstFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private theorem mixed_insert_21 (j : ℕ) (x : Cell) :
    d₂ (insertCell 2 j x) + insertLinear 2 j (secondFaces x) = 0 := by
  rcases x with ⟨p, _ | q, r, c⟩
  · by_cases h : j ≤ r <;>
      simp [insertCell, secondFaces, h, d₂_single]
  · by_cases h : j ≤ r
    · simp only [insertCell, secondFaces, dif_pos h, d₂_single, map_sum, insert_single,
        Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, pull_pull,
        Function.comp_id, Function.id_comp]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finsupp.single_add]
      exact Finsupp.single_eq_zero.mpr (by
        simp only [Nat.succ_eq_add_one, pow_add, pow_one]
        ring)
    · simp only [insertCell, dif_neg h, secondFaces, map_zero, map_sum, insert_single,
        smul_zero, Finset.sum_const_zero, add_zero]

private def ownDiff (a : ℕ) : Chains →ₗ[ℤ] Chains :=
  match a with
  | 0 => d₁
  | 1 => d₂
  | 2 => d₃
  | _ => 0

private def correctedOwn (a j : ℕ) : Chains →ₗ[ℤ] Chains :=
  LinearMap.id - ((ownDiff a).comp (insertLinear a j) + (insertLinear a j).comp (ownDiff a))

-- The signs cancel the terms from the other two directions.
private theorem correct_eq_own {a : ℕ} (ha : a < 3) (j : ℕ) (x : Cell) :
    corrected a j (Finsupp.single x 1) = correctedOwn a j (Finsupp.single x 1) := by
  simp only [corrected, correctedOwn, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.add_apply, insert_single, one_smul]
  have he₁ : d₁ (Finsupp.single x 1) = firstFaces x := by simp
  have he₂ : d₂ (Finsupp.single x 1) = secondFaces x := by simp
  have he₃ : d₃ (Finsupp.single x 1) = thirdFaces x := by simp
  rw [differential_components]
  simp only [LinearMap.add_apply, he₁, he₂, he₃, map_add]
  rcases a with _ | _ | _ | a
  · simp only [ownDiff, he₁]
    apply congrArg (Finsupp.single x 1 - ·)
    calc
      _ = (d₁ (insertCell 0 j x) + insertLinear 0 j (firstFaces x)) +
          (d₂ (insertCell 0 j x) + insertLinear 0 j (secondFaces x)) +
          (d₃ (insertCell 0 j x) + insertLinear 0 j (thirdFaces x)) := by abel
      _ = _ := by rw [mixed_insert_01, mixed_insert_02, add_zero, add_zero]
  · simp only [ownDiff, he₂]
    apply congrArg (Finsupp.single x 1 - ·)
    calc
      _ = (d₂ (insertCell 1 j x) + insertLinear 1 j (secondFaces x)) +
          (d₁ (insertCell 1 j x) + insertLinear 1 j (firstFaces x)) +
          (d₃ (insertCell 1 j x) + insertLinear 1 j (thirdFaces x)) := by abel
      _ = _ := by rw [mixed_insert_10, mixed_insert_12, add_zero, add_zero]
  · simp only [ownDiff, he₃]
    apply congrArg (Finsupp.single x 1 - ·)
    calc
      _ = (d₃ (insertCell 2 j x) + insertLinear 2 j (thirdFaces x)) +
          (d₁ (insertCell 2 j x) + insertLinear 2 j (firstFaces x)) +
          (d₂ (insertCell 2 j x) + insertLinear 2 j (secondFaces x)) := by abel
      _ = _ := by rw [mixed_insert_20, mixed_insert_21, add_zero, add_zero]
  · omega

private theorem value_skip {n : ℕ} (i : Fin (n + 1)) (x : Fin n) :
    (i.succAbove x).val = if x.val < i.val then x.val else x.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

private theorem value_repeat {n : ℕ} (i : Fin n) (x : Fin (n + 1)) :
    (i.predAbove x).val = if x.val ≤ i.val then x.val else x.val - 1 := by
  by_cases h : i.castSucc < x
  · have h' : ¬ x.val ≤ i.val := Nat.not_le_of_lt h
    rw [Fin.predAbove_of_castSucc_lt _ _ h, if_neg h']
    rfl
  · have h' : x.val ≤ i.val := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc _ _ (le_of_not_gt h), if_pos h']
    rfl

-- Pair the two faces at the inserted slice and pair all later faces.
private theorem cancel_adjacent {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : Fin (n + 2) → M) (j : Fin (n + 1))
    (hzero : ∀ i : Fin (n + 1), i < j → F i.castSucc = 0)
    (hpair : F j.castSucc + F j.succ = 0)
    (G : Fin (n + 1) → M)
    (hrest : ∀ i : Fin (n + 1), j < i → F i.succ + G i = 0) :
    (∑ i, F i) + ∑ i, G i = ∑ i, if i ≤ j then G i else 0 := by
  classical
  rw [Fin.sum_univ_succAbove F j.castSucc]
  have hj : F j.castSucc = ∑ i : Fin (n + 1), if i = j then F j.castSucc else 0 := by simp
  rw [hj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Fin.succAbove_castSucc_of_lt _ _ hij, hzero i hij]
    simp [hij.ne, hij.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ le_rfl]
    simp [hpair]
  · rw [Fin.succAbove_castSucc_of_le _ _ hji.le]
    simp [hji.ne', not_le.mpr hji, hrest i hji]

private theorem repeat_skip_early {n : ℕ} {j : Fin (n + 1)} (hj : 0 < j.val)
    {i : Fin (n + 2)} (hi : i.val < j.val) :
    let t : Fin n := ⟨j.val - 1, by omega⟩
    j.predAbove (i.succAbove t.castSucc) = j.predAbove (i.succAbove t.succ) := by
  dsimp
  apply Fin.ext
  simp only [value_repeat, value_skip, Fin.val_castSucc, Fin.val_succ, Fin.val_mk]
  split_ifs <;> omega

private theorem repeat_skip_center {n : ℕ} (j : Fin (n + 1)) :
    j.predAbove ∘ j.succ.succAbove = id := by
  funext t
  apply Fin.ext
  simp only [Function.comp_apply, id_eq, value_repeat, value_skip, Fin.val_succ]
  split_ifs <;> omega

private theorem repeat_skip_late {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2))
    (hi : j.val < i.val) :
    j.castSucc.predAbove ∘ i.succ.succAbove = i.succAbove ∘ j.predAbove := by
  funext t
  apply Fin.ext
  simp only [Function.comp_apply, value_repeat, value_skip, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private theorem repeat_repeat_skip_pair {n : ℕ} (l j : Fin (n + 1)) :
    l.predAbove ∘ l.castSucc.succAbove ∘ j.predAbove =
      l.predAbove ∘ l.succ.succAbove ∘ j.predAbove := by
  funext t
  simp only [Function.comp_apply, Fin.predAbove_succAbove]
  exact congrFun (repeat_skip_center l).symm (j.predAbove t)

private theorem repeat_repeat_skip_before {n : ℕ} (l j : Fin (n + 1))
    (hl : 0 < l.val) (hlj : l ≤ j) (i : Fin (n + 2)) (hi : i.val < l.val) :
    let t : Fin (n + 1) := ⟨l.val - 1, by omega⟩
    (l.predAbove ∘ i.succAbove ∘ j.predAbove) t.castSucc =
      (l.predAbove ∘ i.succAbove ∘ j.predAbove) t.succ := by
  have hlj' : l.val ≤ j.val := hlj
  dsimp [Function.comp_apply]
  apply Fin.ext
  simp only [value_repeat, value_skip, Fin.val_castSucc, Fin.val_succ, Fin.val_mk]
  split_ifs <;> omega

private theorem repeat_repeat_skip_after {n : ℕ} (l j : Fin (n + 1))
    (hlj : l < j) (i : Fin (n + 2)) (hi : l.val + 1 < i.val) :
    (l.predAbove ∘ i.succAbove ∘ j.predAbove) l.castSucc =
      (l.predAbove ∘ i.succAbove ∘ j.predAbove) l.succ := by
  have hlj' : l.val < j.val := hlj
  apply Fin.ext
  simp only [Function.comp_apply, value_repeat, value_skip, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private theorem skip_repeat_value {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 2)) :
    (i.castSucc.succAbove (i.predAbove x)).val = if x.val = i.val then x.val + 1 else x.val := by
  simp only [value_repeat, value_skip, Fin.val_castSucc]
  split_ifs <;> omega


private def Upper {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : (Fin (n + 1) → Fin (n + 1)) → M) (j : Fin (n + 1)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (j.val + i.val) • F (j.predAbove ∘ i.succAbove)

private def Lower {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : (Fin (n + 2) → Fin (n + 2)) → M) (j : Fin (n + 1)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (j.val + i.val) •
    F (i.succAbove ∘ j.predAbove)

private def VanishesBelow {n m : ℕ} {M : Type*} [Zero M]
    (F : (Fin (n + 1) → Fin m) → M) (j : ℕ) : Prop :=
  ∀ u, (∃ i : Fin n, i.val < j ∧ u i.castSucc = u i.succ) → F u = 0

private theorem upper_early_zero {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 1) → Fin (n + 1)) → M) (j : Fin (n + 1))
    (hz : VanishesBelow F j.val) (i : Fin (n + 2)) (hi : i.val < j.val) :
    (-1 : ℤ) ^ (j.val + i.val) • F (j.predAbove ∘ i.succAbove) = 0 := by
  have hj : 0 < j.val := by omega
  rw [hz _ ⟨⟨j.val - 1, by omega⟩, by change j.val - 1 < j.val; omega, repeat_skip_early hj hi⟩, smul_zero]

private theorem upper_pivot {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 1) → Fin (n + 1)) → M) (j : Fin (n + 1)) :
    (-1 : ℤ) ^ (j.val + j.castSucc.val) • F (j.predAbove ∘ j.castSucc.succAbove) +
      (-1 : ℤ) ^ (j.val + j.succ.val) • F (j.predAbove ∘ j.succ.succAbove) = 0 := by
  have h : j.predAbove ∘ j.castSucc.succAbove = id := funext (Fin.predAbove_succAbove j)
  rw [h, repeat_skip_center]
  simp only [Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc, pow_succ,
    mul_neg, mul_one, neg_smul, add_neg_cancel]

private theorem upper_terminal {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 1) → Fin (n + 1)) → M) (hz : VanishesBelow F n) :
    Upper F (Fin.last n) = 0 := by
  apply Eq.trans (a := Upper F (Fin.last n)) (b := Upper F (Fin.last n) + ∑ _ : Fin (n+1), (0 : M))
  · simp
  · unfold Upper
    rw [cancel_adjacent _ _ (fun i hi => upper_early_zero F _ hz _ hi)
      (upper_pivot F _) (fun _ => 0) (fun i hi => False.elim ((not_lt_of_ge (Fin.le_last i)) hi))]
    simp

private theorem upper_lower {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 2) → Fin (n + 2)) → M) (j : Fin (n + 1))
    (hz : VanishesBelow F j.val) :
    Upper F j.castSucc + Lower F j =
      ∑ i : Fin (n + 2), if i.val ≤ j.val then
        (-1 : ℤ) ^ (j.val + i.val) • F (i.succAbove ∘ j.predAbove) else 0 := by
  unfold Upper Lower
  refine cancel_adjacent
    (fun i : Fin (n + 3) => (-1 : ℤ) ^ (j.val + i.val) • F (j.castSucc.predAbove ∘ i.succAbove))
    j.castSucc (fun i hi => upper_early_zero F j.castSucc hz i.castSucc hi) (upper_pivot F j.castSucc)
    (fun i => (-1 : ℤ) ^ (j.val + i.val) • F (i.succAbove ∘ j.predAbove)) ?_
  intro i hi
  rw [repeat_skip_late _ _ hi]
  simp only [Fin.val_castSucc, Fin.val_succ, ← Nat.add_assoc, pow_succ,
    mul_neg, mul_one, neg_smul, neg_add_cancel]

private theorem partial_lower_same {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 2) → Fin (n + 1)) → M) (j : Fin (n + 1))
    (hz : VanishesBelow F j.val) :
    (∑ i : Fin (n + 2), if i.val ≤ j.val then
        (-1 : ℤ) ^ (j.val + i.val) • F (j.predAbove ∘ i.succAbove ∘ j.predAbove) else 0) =
      F j.predAbove := by
  classical
  rw [Finset.sum_eq_single j.castSucc]
  · have hp : j.predAbove ∘ j.castSucc.succAbove ∘ j.predAbove = j.predAbove := by
      funext i
      exact Fin.predAbove_succAbove j (j.predAbove i)
    simp [hp, ← two_mul, pow_mul]
  · intro i _ hi
    split_ifs with h
    · have hlt : i.val < j.val := by
        refine lt_of_le_of_ne h ?_
        intro hval
        exact hi (Fin.ext hval)
      obtain hj : 0 < j.val := by omega
      let t : Fin (n + 1) := ⟨j.val - 1, by omega⟩
      have ht : t < j := by change j.val - 1 < j.val; omega
      rw [hz _ ⟨t, ht, repeat_repeat_skip_before j j hj le_rfl i hlt⟩, smul_zero]
    · rfl
  · simp

private theorem partial_lower_before {M : Type*} [AddCommGroup M] {n : ℕ}
    (F : (Fin (n + 2) → Fin (n + 1)) → M) (l j : Fin (n + 1))
    (hlj : l < j) (hz : VanishesBelow F j.val) :
    (∑ i : Fin (n + 2), if i.val ≤ j.val then
        (-1 : ℤ) ^ (j.val + i.val) • F (l.predAbove ∘ i.succAbove ∘ j.predAbove) else 0) = 0 := by
  classical
  let term (i : Fin (n + 2)) : M := if i.val ≤ j.val then
    (-1 : ℤ) ^ (j.val + i.val) • F (l.predAbove ∘ i.succAbove ∘ j.predAbove) else 0
  change (∑ i, term i) = 0
  have hpair : l.castSucc ≠ l.succ := by
    intro h
    have h := congrArg Fin.val h
    simp at h
  have hs : (∑ i, term i) = ∑ i ∈ ({l.castSucc, l.succ} : Finset (Fin (n + 2))), term i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    unfold term
    by_cases hh : i.val ≤ j.val
    · rw [if_pos hh]
      have hz' : F (l.predAbove ∘ i.succAbove ∘ j.predAbove) = 0 := by
        apply hz
        have hleft : i.val ≠ l.val := fun h => hi.1 (Fin.ext h)
        have hright : i.val ≠ l.val + 1 := fun h => hi.2 (Fin.ext h)
        have hlj' : l.val < j.val := hlj
        by_cases hlt : i.val < l.val
        · have hl0 : 0 < l.val := by omega
          exact ⟨⟨l.val - 1, by omega⟩, by simpa using (show l.val - 1 < j.val by omega),
            repeat_repeat_skip_before l j hl0 hlj.le i hlt⟩
        · exact ⟨l, hlj, repeat_repeat_skip_after l j hlj i (by omega)⟩
      rw [hz', smul_zero]
    · rw [if_neg hh]
  rw [hs, Finset.sum_pair hpair]
  have hval : l.val < j.val := hlj
  simp only [term, Fin.val_castSucc, Fin.val_succ, if_pos (by omega : l.val ≤ j.val),
    if_pos (by omega : l.val + 1 ≤ j.val)]
  rw [repeat_repeat_skip_pair]
  simp only [← Nat.add_assoc, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]


private def LowerPart {M : Type*} [AddCommGroup M]
    (n : ℕ) (F : (Fin (n + 1) → Fin (n + 1)) → M) (j : ℕ) : M := by
  cases n with
  | zero => exact 0
  | succ n => exact if h : j < n + 1 then Lower F ⟨j,h⟩ else 0

private def RowStep {M : Type*} [AddCommGroup M]
    (n : ℕ) (F : (Fin (n + 1) → Fin (n + 1)) → M) (j : ℕ) : M :=
  F id - ((if h : j ≤ n then Upper F ⟨j,by omega⟩ else 0) + LowerPart n F j)

private theorem row_zero {M : Type*} [AddCommGroup M] {n j : ℕ}
    (F : (Fin (n + 1) → Fin (n + 1)) → M) (h : ∀ f, F f = 0) :
    RowStep n F j = 0 := by
  cases n <;> simp [RowStep, LowerPart, Upper, Lower, h]

-- The correction vanishes in the quotient by the earlier repeats.
private theorem row_repeat {M : Type*} [AddCommGroup M] {n j : ℕ}
    (F : (Fin (n + 2) → Fin (n + 1)) → M) (l : Fin (n + 1))
    (hl : l.val ≤ j) (hz : VanishesBelow F j) :
    RowStep (n + 1) (fun f => F (l.predAbove ∘ f)) j = 0 := by
  let G (f : Fin (n + 2) → Fin (n + 2)) := F (l.predAbove ∘ f)
  have hzG : VanishesBelow G j := by
    rintro u ⟨i, hi, he⟩
    exact hz _ ⟨i, hi, congrArg l.predAbove he⟩
  have hG : G id = F l.predAbove := rfl
  change RowStep _ G j = _
  by_cases hj : j < n + 1
  · let t : Fin (n + 1) := ⟨j, hj⟩
    have hbound : j ≤ n + 1 := by omega
    simp only [RowStep, LowerPart, dif_pos hbound, dif_pos hj, hG]
    change F l.predAbove - (Upper G t.castSucc + Lower G t) = 0
    rw [sub_eq_zero, upper_lower G t hzG]
    by_cases hlt : l < t
    · have hlzero : F l.predAbove = 0 := hz _ ⟨l, hlt, by simp⟩
      rw [hlzero]
      symm
      exact partial_lower_before F l t hlt hz
    · have hlt' : l = t := by
        apply Fin.ext
        change l.val = j
        have hn : ¬ l.val < j := hlt
        omega
      subst l
      exact (partial_lower_same F t hz).symm
  · have hlt : l.val < j := by omega
    have hlzero : F l.predAbove = 0 := hz _ ⟨l, hlt, by simp⟩
    simp only [RowStep, LowerPart, hG, hlzero, dif_neg hj]
    by_cases hbound : j ≤ n + 1
    · have he : j = n + 1 := by omega
      subst j
      rw [dif_pos (Nat.le_refl _)]
      change 0 - (Upper G (Fin.last (n+1)) + 0) = 0
      rw [upper_terminal G hzG, add_zero, sub_zero]
    · simp [hbound]


private theorem pull_id {p q r : ℕ} (c : Cube p q r) : pull c id id id = c := by
  apply Subtype.ext
  funext u v w
  simp [pull, box, c.property.1, c.property.2.1, c.property.2.2]

private theorem restored_repeat {n : ℕ} {M : Type*} (l : Fin (n + 1))
    (g : Fin (n + 2) → M) (h : g l.castSucc = g l.succ) (i : Fin (n + 2)) :
    g (l.castSucc.succAbove (l.predAbove i)) = g i := by
  by_cases hi : i.val = l.val
  · have he : i = l.castSucc := Fin.ext hi
    rw [he, show l.castSucc.succAbove (l.predAbove l.castSucc) = l.succ by
      apply Fin.ext; simp [skip_repeat_value]]
    exact h.symm
  · rw [show l.castSucc.succAbove (l.predAbove i) = i by
      apply Fin.ext; simp [skip_repeat_value, hi]]

private theorem sign_offset (s i j : ℕ) :
    (-1 : ℤ) ^ (s + i) * (-1 : ℤ) ^ (s + j) = (-1 : ℤ) ^ (i + j) := by
  rw [← pow_add, show s+i+(s+j) = 2*s+(i+j) by omega, pow_add, pow_mul]
  simp

private theorem sign_single (x : Cell) (s : ℕ) :
    Finsupp.single x ((-1 : ℤ) ^ s) =
      (-1 : ℤ) ^ s • Finsupp.single x 1 :=
  (Finsupp.smul_single_one x _).symm

private theorem single_zero_of_repeat (k m : ℕ) (x : Cell) (hd : cellDegree x = k)
    {b i : ℕ} (hb : b < 3) (hi : 3 * i + b < m) (h : repeatAt x b i) :
    (filtration k m).mkQ (Finsupp.single x 1) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (filtration k m)).mpr
  apply Finsupp.single_mem_supported
  exact ⟨hd,b,i,hb,hi,h⟩


private theorem row_model_0 {p q r : ℕ} (k m j : ℕ) (c : Cube p q r) :
    (filtration k m).mkQ (correctedOwn 0 j (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1)) =
      RowStep p (fun f => (filtration k m).mkQ
        (Finsupp.single (⟨p,q,r,pull c f id id⟩ : Cell) 1)) j := by
  simp only [correctedOwn, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, insert_single, one_smul, ownDiff, d₁_single,
    map_sub, map_add, RowStep, pull_id]
  apply congrArg ((filtration k m).mkQ (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1) - ·)
  apply congrArg₂ (· + ·)
  · by_cases h : j ≤ p
    · simp only [insertCell, dif_pos h, d₁_single, firstFaces, Finset.smul_sum,
        pull_pull, Function.comp_id, map_sum,
        sign_single, map_smul, smul_smul, one_mul, sign_offset, Nat.zero_add, Upper]
      try simp only [← pow_add]
    · simp [insertCell,h]
  · cases p with
    | zero => simp [firstFaces, LowerPart]
    | succ p =>
      by_cases h : j < p + 1
      · have h' : j ≤ p := by omega
        simp only [firstFaces, LowerPart, dif_pos h, map_sum, insert_single, insertCell,
          dif_pos h', pull_pull, Function.id_comp, sign_single, map_smul, smul_smul,
          one_mul, sign_offset, Nat.zero_add, Lower]
        try simp only [← pow_add, Nat.add_comm j]
      · have h' : ¬ j ≤ p := by omega
        simp [firstFaces, LowerPart, h, h', insert_single, insertCell]

private theorem factor_0 {q r n : ℕ} (c : Cube (n+1) q r) (l : Fin (n+1))
    (hrepeat : ∀ v w,
      c.val l.castSucc v w =
      c.val l.succ v w) :
    pull (pull c l.castSucc.succAbove id id) l.predAbove id id = c := by
  rw [pull_pull]
  simp only [Function.comp_id]
  apply Subtype.ext
  funext u v w
  have h (i) (v w) :
      c.val (l.castSucc.succAbove (l.predAbove i)) v w =
        c.val i v w :=
    restored_repeat l (fun t => c.val t v w) (hrepeat _ _) i
  simp only [pull, box, Function.comp_apply, id_eq, h, c.property.1, c.property.2.1,
    c.property.2.2, zero_add, add_zero, sub_zero]

private theorem row_repeat_mem_0 {q r n : ℕ} (c : Cube n q r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    (i : Fin m) (h : f i.castSucc = f i.succ) :
    repeatAt (⟨m,q,r,pull c f id id⟩ : Cell) 0 i.val := by
  refine ⟨i,rfl,?_⟩
  intro v w
  simp only [pull,h]


private theorem row_other_01 {q r n : ℕ} (c : Cube n q r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨n,q,r,c⟩ : Cell) 1 i) :
    repeatAt (⟨m,q,r,pull c f id id⟩ : Cell) 1 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro u w
  simp only [pull, box, id_eq, he]


private theorem row_other_02 {q r n : ℕ} (c : Cube n q r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨n,q,r,c⟩ : Cell) 2 i) :
    repeatAt (⟨m,q,r,pull c f id id⟩ : Cell) 2 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro u v
  simp only [pull, box, id_eq, he]


private theorem lowers_0 : Lowers 0 := by
  rintro k j ⟨p,q,r,c⟩ hd ⟨b,i,hb,hi,hr⟩
  rw [correct_eq_own (by decide : 0 < 3)]
  apply (Submodule.Quotient.mk_eq_zero (filtration k (3*j+0))).mp
  change (filtration k (3*j+0)).mkQ _ = 0
  rw [row_model_0]
  rcases b with _ | _ | _ | b
  · obtain ⟨l, rfl, he⟩ := hr
    cases p with
    | zero => exact Fin.elim0 l
    | succ n =>
      let F (f : Fin (n+2) → Fin (n+1)) :=
        (filtration k (3*j+0)).mkQ (Finsupp.single
          (⟨(n+1),q,r,pull (pull c l.castSucc.succAbove id id) f id id⟩ : Cell) 1)
      have vanish : VanishesBelow F j := by
        rintro f ⟨t,ht,hf⟩
        exact single_zero_of_repeat _ _ _ hd (by decide : 0 < 3) (by omega)
          (row_repeat_mem_0 _ f t hf)
      have same (f : Fin (n+2) → Fin (n+2)) :
          pull c f id id =
            pull (pull c l.castSucc.succAbove id id) (l.predAbove ∘ f) id id := by
        conv_lhs => rw [← factor_0 c l he]
        simp only [pull_pull, Function.comp_id, Function.id_comp, Function.comp_assoc]
      simp_rw [same]
      exact row_repeat F l (by omega) vanish
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 1 < 3) (by omega) (row_other_01 c f hr)
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 2 < 3) (by omega) (row_other_02 c f hr)
  · omega

private theorem row_model_1 {p q r : ℕ} (k m j : ℕ) (c : Cube p q r) :
    (filtration k m).mkQ (correctedOwn 1 j (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1)) =
      RowStep q (fun f => (filtration k m).mkQ
        (Finsupp.single (⟨p,q,r,pull c id f id⟩ : Cell) 1)) j := by
  simp only [correctedOwn, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, insert_single, one_smul, ownDiff, d₂_single,
    map_sub, map_add, RowStep, pull_id]
  apply congrArg ((filtration k m).mkQ (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1) - ·)
  apply congrArg₂ (· + ·)
  · by_cases h : j ≤ q
    · simp only [insertCell, dif_pos h, d₂_single, secondFaces, Finset.smul_sum,
        pull_pull, Function.comp_id, map_sum,
        sign_single, map_smul, smul_smul, one_mul, sign_offset, Nat.zero_add, Upper]
      try simp only [← pow_add]
    · simp [insertCell,h]
  · cases q with
    | zero => simp [secondFaces, LowerPart]
    | succ q =>
      by_cases h : j < q + 1
      · have h' : j ≤ q := by omega
        simp only [secondFaces, LowerPart, dif_pos h, map_sum, insert_single, insertCell,
          dif_pos h', pull_pull, Function.id_comp, sign_single, map_smul, smul_smul,
          one_mul, sign_offset, Nat.zero_add, Lower]
        try simp only [← pow_add, Nat.add_comm j]
      · have h' : ¬ j ≤ q := by omega
        simp [secondFaces, LowerPart, h, h', insert_single, insertCell]

private theorem factor_1 {p r n : ℕ} (c : Cube p (n+1) r) (l : Fin (n+1))
    (hrepeat : ∀ u w,
      c.val u l.castSucc w =
      c.val u l.succ w) :
    pull (pull c id l.castSucc.succAbove id) id l.predAbove id = c := by
  rw [pull_pull]
  simp only [Function.comp_id]
  apply Subtype.ext
  funext u v w
  have h (i) (u w) :
      c.val u (l.castSucc.succAbove (l.predAbove i)) w =
        c.val u i w :=
    restored_repeat l (fun t => c.val u t w) (hrepeat _ _) i
  simp only [pull, box, Function.comp_apply, id_eq, h, c.property.1, c.property.2.1,
    c.property.2.2, zero_add, add_zero, sub_zero]

private theorem row_repeat_mem_1 {p r n : ℕ} (c : Cube p n r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    (i : Fin m) (h : f i.castSucc = f i.succ) :
    repeatAt (⟨p,m,r,pull c id f id⟩ : Cell) 1 i.val := by
  refine ⟨i,rfl,?_⟩
  intro u w
  simp only [pull,h]


private theorem row_other_10 {p r n : ℕ} (c : Cube p n r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨p,n,r,c⟩ : Cell) 0 i) :
    repeatAt (⟨p,m,r,pull c id f id⟩ : Cell) 0 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro v w
  simp only [pull, box, id_eq, he]


private theorem row_other_12 {p r n : ℕ} (c : Cube p n r) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨p,n,r,c⟩ : Cell) 2 i) :
    repeatAt (⟨p,m,r,pull c id f id⟩ : Cell) 2 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro u v
  simp only [pull, box, id_eq, he]


private theorem lowers_1 : Lowers 1 := by
  rintro k j ⟨p,q,r,c⟩ hd ⟨b,i,hb,hi,hr⟩
  rw [correct_eq_own (by decide : 1 < 3)]
  apply (Submodule.Quotient.mk_eq_zero (filtration k (3*j+1))).mp
  change (filtration k (3*j+1)).mkQ _ = 0
  rw [row_model_1]
  rcases b with _ | _ | _ | b
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 0 < 3) (by omega) (row_other_10 c f hr)
  · obtain ⟨l, rfl, he⟩ := hr
    cases q with
    | zero => exact Fin.elim0 l
    | succ n =>
      let F (f : Fin (n+2) → Fin (n+1)) :=
        (filtration k (3*j+1)).mkQ (Finsupp.single
          (⟨p,(n+1),r,pull (pull c id l.castSucc.succAbove id) id f id⟩ : Cell) 1)
      have vanish : VanishesBelow F j := by
        rintro f ⟨t,ht,hf⟩
        exact single_zero_of_repeat _ _ _ hd (by decide : 1 < 3) (by omega)
          (row_repeat_mem_1 _ f t hf)
      have same (f : Fin (n+2) → Fin (n+2)) :
          pull c id f id =
            pull (pull c id l.castSucc.succAbove id) id (l.predAbove ∘ f) id := by
        conv_lhs => rw [← factor_1 c l he]
        simp only [pull_pull, Function.comp_id, Function.id_comp, Function.comp_assoc]
      simp_rw [same]
      exact row_repeat F l (by omega) vanish
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 2 < 3) (by omega) (row_other_12 c f hr)
  · omega

private theorem row_model_2 {p q r : ℕ} (k m j : ℕ) (c : Cube p q r) :
    (filtration k m).mkQ (correctedOwn 2 j (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1)) =
      RowStep r (fun f => (filtration k m).mkQ
        (Finsupp.single (⟨p,q,r,pull c id id f⟩ : Cell) 1)) j := by
  simp only [correctedOwn, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, insert_single, one_smul, ownDiff, d₃_single,
    map_sub, map_add, RowStep, pull_id]
  apply congrArg ((filtration k m).mkQ (Finsupp.single (⟨p,q,r,c⟩ : Cell) 1) - ·)
  apply congrArg₂ (· + ·)
  · by_cases h : j ≤ r
    · simp only [insertCell, dif_pos h, d₃_single, thirdFaces, Finset.smul_sum,
        pull_pull, Function.comp_id, map_sum,
        sign_single, map_smul, smul_smul, one_mul, sign_offset, Nat.zero_add, Upper]
      try simp only [← pow_add]
    · simp [insertCell,h]
  · cases r with
    | zero => simp [thirdFaces, LowerPart]
    | succ r =>
      by_cases h : j < r + 1
      · have h' : j ≤ r := by omega
        simp only [thirdFaces, LowerPart, dif_pos h, map_sum, insert_single, insertCell,
          dif_pos h', pull_pull, Function.id_comp, sign_single, map_smul, smul_smul,
          one_mul, sign_offset, Nat.zero_add, Lower]
        try simp only [← pow_add, Nat.add_comm j]
      · have h' : ¬ j ≤ r := by omega
        simp [thirdFaces, LowerPart, h, h', insert_single, insertCell]

private theorem factor_2 {p q n : ℕ} (c : Cube p q (n+1)) (l : Fin (n+1))
    (hrepeat : ∀ u v,
      c.val u v l.castSucc =
      c.val u v l.succ) :
    pull (pull c id id l.castSucc.succAbove) id id l.predAbove = c := by
  rw [pull_pull]
  simp only [Function.comp_id]
  apply Subtype.ext
  funext u v w
  have h (i) (u v) :
      c.val u v (l.castSucc.succAbove (l.predAbove i)) =
        c.val u v i :=
    restored_repeat l (fun t => c.val u v t) (hrepeat _ _) i
  simp only [pull, box, Function.comp_apply, id_eq, h, c.property.1, c.property.2.1,
    c.property.2.2, zero_add, add_zero, sub_zero]

private theorem row_repeat_mem_2 {p q n : ℕ} (c : Cube p q n) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    (i : Fin m) (h : f i.castSucc = f i.succ) :
    repeatAt (⟨p,q,m,pull c id id f⟩ : Cell) 2 i.val := by
  refine ⟨i,rfl,?_⟩
  intro u v
  simp only [pull,h]


private theorem row_other_20 {p q n : ℕ} (c : Cube p q n) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨p,q,n,c⟩ : Cell) 0 i) :
    repeatAt (⟨p,q,m,pull c id id f⟩ : Cell) 0 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro v w
  simp only [pull, box, id_eq, he]


private theorem row_other_21 {p q n : ℕ} (c : Cube p q n) {m : ℕ} (f : Fin (m+1) → Fin (n+1))
    {i : ℕ} (h : repeatAt (⟨p,q,n,c⟩ : Cell) 1 i) :
    repeatAt (⟨p,q,m,pull c id id f⟩ : Cell) 1 i := by
  obtain ⟨l,hl,he⟩ := h
  dsimp only at he
  refine ⟨l,hl,?_⟩
  intro u w
  simp only [pull, box, id_eq, he]


private theorem lowers_2 : Lowers 2 := by
  rintro k j ⟨p,q,r,c⟩ hd ⟨b,i,hb,hi,hr⟩
  rw [correct_eq_own (by decide : 2 < 3)]
  apply (Submodule.Quotient.mk_eq_zero (filtration k (3*j+2))).mp
  change (filtration k (3*j+2)).mkQ _ = 0
  rw [row_model_2]
  rcases b with _ | _ | _ | b
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 0 < 3) (by omega) (row_other_20 c f hr)
  · apply row_zero
    intro f
    exact single_zero_of_repeat _ _ _ hd (by decide : 1 < 3) (by omega) (row_other_21 c f hr)
  · obtain ⟨l, rfl, he⟩ := hr
    cases r with
    | zero => exact Fin.elim0 l
    | succ n =>
      let F (f : Fin (n+2) → Fin (n+1)) :=
        (filtration k (3*j+2)).mkQ (Finsupp.single
          (⟨p,q,(n+1),pull (pull c id id l.castSucc.succAbove) id id f⟩ : Cell) 1)
      have vanish : VanishesBelow F j := by
        rintro f ⟨t,ht,hf⟩
        exact single_zero_of_repeat _ _ _ hd (by decide : 2 < 3) (by omega)
          (row_repeat_mem_2 _ f t hf)
      have same (f : Fin (n+2) → Fin (n+2)) :
          pull c id id f =
            pull (pull c id id l.castSucc.succAbove) id id (l.predAbove ∘ f) := by
        conv_lhs => rw [← factor_2 c l he]
        simp only [pull_pull, Function.comp_id, Function.id_comp, Function.comp_assoc]
      simp_rw [same]
      exact row_repeat F l (by omega) vanish
  · omega

theorem result (k : ℕ) (x : Chains) (hx : x ∈ degenerateChains k) (hcycle : totalDiff x = 0) :
    ∃ y ∈ degenerateChains (k + 1), totalDiff y = x :=
  degenerate_exact lowers_0 lowers_1 lowers_2 k x hx hcycle

end
end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro k _ x hx hcycle
  exact OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2.result k x hx hcycle
