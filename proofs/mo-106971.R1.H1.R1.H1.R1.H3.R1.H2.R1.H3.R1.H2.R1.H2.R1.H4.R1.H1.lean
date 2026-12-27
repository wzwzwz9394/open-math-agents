import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1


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

end

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1.square_zero
