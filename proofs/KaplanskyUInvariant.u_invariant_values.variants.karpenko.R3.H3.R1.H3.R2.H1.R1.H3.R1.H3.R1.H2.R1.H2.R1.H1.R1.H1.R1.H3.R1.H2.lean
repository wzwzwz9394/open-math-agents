import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Signed permutations of functions on seven Boolean coordinates realize the negative Pfister tail.
CliffordAlgebra.equivEven turns this into an action of the even Clifford algebra of the Pfister form.
-/

namespace OMA.PfisterCliffordSpinor
open scoped BigOperators

abbrev State := Fin 7 → Bool

def flip (s x : State) : State := fun j => Bool.xor (s j) (x j)

-- The flip contributes one factor of d on one of the two states.
-- The phase contributes a sign on the true state.
def localWeight {K : Type} [Field K] (d : K) (x z s : Bool) : K :=
  (if s && z then -1 else 1) * (if s && x then d else 1)

def sign {K : Type} [Field K] (b : Bool) : K := if b then -1 else 1

def coeff {K : Type} [Field K] (d : Fin 7 → K) (x z s : State) : K :=
  ∏ j, localWeight (d j) (x j) (z j) (s j)

def op {K : Type} [Field K] (d : Fin 7 → K) (x z : State) : Module.End K (State → K) where
  toFun v s := coeff d x z s * v (flip s x)
  map_add' v w := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp [mul_left_comm]

private theorem flip_twice (s x : State) : flip (flip s x) x = s := by
  funext j
  unfold flip
  cases s j <;> cases x j <;> rfl

private theorem flip_comm (s x y : State) : flip (flip s x) y = flip (flip s y) x := by
  funext j
  unfold flip
  cases s j <;> cases x j <;> cases y j <;> rfl

private theorem local_square {K : Type} [Field K] (d : K) (x z s : Bool) :
    localWeight d x z s * localWeight d x z (Bool.xor s x) =
      sign (x && z) * (if x then d else 1) := by
  cases x <;> cases z <;> cases s <;> simp [localWeight, sign]

private theorem local_comm {K : Type} [Field K] (d : K) (x z y w s : Bool) :
    localWeight d x z s * localWeight d y w (Bool.xor s x) =
      sign (Bool.xor (x && w) (y && z)) *
        (localWeight d y w s * localWeight d x z (Bool.xor s y)) := by
  cases x <;> cases z <;> cases y <;> cases w <;> cases s <;>
    simp [localWeight, sign]

private theorem op_square {K : Type} [Field K] (d : Fin 7 → K) (x z : State) :
    op d x z * op d x z =
      ((∏ j, (sign (x j && z j) : K)) * ∏ j, if x j then d j else 1) • 1 := by
  apply LinearMap.ext
  intro v
  funext s
  change coeff d x z s * (coeff d x z (flip s x) * v (flip (flip s x) x)) =
    ((∏ j, (sign (x j && z j) : K)) * ∏ j, if x j then d j else 1) * v s
  rw [flip_twice, ← mul_assoc]
  congr 1
  simp only [coeff, ← Finset.prod_mul_distrib, flip, local_square]

private theorem op_comm {K : Type} [Field K] (d : Fin 7 → K) (x z y w : State) :
    op d x z * op d y w =
      (∏ j, (sign (Bool.xor (x j && w j) (y j && z j)) : K)) •
        (op d y w * op d x z) := by
  apply LinearMap.ext
  intro v
  funext s
  change coeff d x z s * (coeff d y w (flip s x) * v (flip (flip s x) y)) =
    (∏ j, (sign (Bool.xor (x j && w j) (y j && z j)) : K)) *
      (coeff d y w s * (coeff d x z (flip s y) * v (flip (flip s y) x)))
  rw [flip_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [coeff, ← Finset.prod_mul_distrib, flip]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [mul_assoc] using local_comm (d j) (x j) (z j) (y j) (w j) (s j)


def parity : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => Bool.xor (f 0) (parity (fun i => f i.succ))

theorem sign_xor {K : Type} [Field K] (b c : Bool) :
    (sign (Bool.xor b c) : K) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign]

theorem prod_sign {K : Type} [Field K] {n : ℕ} (f : Fin n → Bool) :
    (∏ j, (sign (f j) : K)) = sign (parity f) := by
  induction n with
  | zero => simp [parity, sign]
  | succ n ih => rw [Fin.prod_univ_succ, ih, parity, sign_xor]

def xm (i : Fin 15) : ℕ :=
  (![65, 34, 99, 20, 85, 54, 119, 120, 121, 122, 123, 124, 125, 126, 127] :
    Fin 15 → ℕ) i

def zm (i : Fin 15) : ℕ :=
  (![112, 48, 80, 16, 64, 96, 40, 10, 75, 105, 60, 125, 30, 95, 32] :
    Fin 15 → ℕ) i

def xframe (i : Fin 15) : State := fun j => (xm i).testBit j.val
def zframe (i : Fin 15) : State := fun j => (zm i).testBit j.val

theorem square_sign : ∀ i : Fin 15, parity (fun j => xframe i j && zframe i j) = true := by
  decide +kernel

private def AntiRow (i : Fin 15) : Prop :=
  ∀ k : Fin 15, i ≠ k →
    parity (fun j => Bool.xor (xframe i j && zframe k j) (xframe k j && zframe i j)) = true

private theorem anti_rows_zero :
    ∀ i : Fin 4, AntiRow ⟨i.val, by omega⟩ := by
  simp only [AntiRow]
  decide +kernel

private theorem anti_rows_four :
    ∀ i : Fin 4, AntiRow ⟨i.val + 4, by omega⟩ := by
  simp only [AntiRow]
  decide +kernel

private theorem anti_rows_eight :
    ∀ i : Fin 4, AntiRow ⟨i.val + 8, by omega⟩ := by
  simp only [AntiRow]
  decide +kernel

private theorem anti_rows_twelve :
    ∀ i : Fin 3, AntiRow ⟨i.val + 12, by omega⟩ := by
  simp only [AntiRow]
  decide +kernel

private theorem anti_row (i : Fin 15) : AntiRow i := by
  by_cases h₁ : i.val < 4
  · exact anti_rows_zero ⟨i.val, h₁⟩
  by_cases h₂ : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have h : (⟨j.val + 4, by omega⟩ : Fin 15) = i := Fin.ext (by dsimp [j]; omega)
    simpa only [h] using anti_rows_four j
  by_cases h₃ : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have h : (⟨j.val + 8, by omega⟩ : Fin 15) = i := Fin.ext (by dsimp [j]; omega)
    simpa only [h] using anti_rows_eight j
  let j : Fin 3 := ⟨i.val - 12, by omega⟩
  have h : (⟨j.val + 12, by omega⟩ : Fin 15) = i := Fin.ext (by dsimp [j]; omega)
  simpa only [h] using anti_rows_twelve j

theorem anti_sign (i k : Fin 15) (h : i ≠ k) :
    parity (fun j => Bool.xor (xframe i j && zframe k j) (xframe k j && zframe i j)) = true :=
  anti_row i k h

theorem xframe_low : ∀ (i : Fin 15) (j : Fin 4),
    xframe i (Fin.castAdd 3 j) = i.succ.val.testBit j.val := by
  decide +kernel

def weight {K : Type} [Field K] (u : Fin 4 → K) (i : Fin 16) : K :=
  ∏ j : Fin 4, if i.val.testBit j.val then u j else 1

def extended {K : Type} [Field K] (u : Fin 4 → K) (j : Fin 7) : K :=
  if h : j.val < 4 then u ⟨j.val, h⟩ else 1

def generator {K : Type} [Field K] (u : Fin 4 → K) (i : Fin 15) :
    Module.End K (State → K) :=
  op (extended u) (xframe i) (zframe i)

theorem generator_square {K : Type} [Field K] (u : Fin 4 → K) (i : Fin 15) :
    generator u i * generator u i = (-weight u i.succ) • 1 := by
  rw [generator, op_square, prod_sign, square_sign, show (sign true : K) = -1 from rfl, neg_one_mul]
  have hprod : (∏ j, if xframe i j then extended u j else 1) = weight u i.succ := by
    rw [Fin.prod_trunc (a := 4) (b := 3)]
    · apply Finset.prod_congr rfl
      intro j _
      rw [xframe_low]
      simp [extended]
    · intro j
      simp [extended]
  rw [hprod]

theorem generator_anti {K : Type} [Field K] (u : Fin 4 → K) {i k : Fin 15} (h : i ≠ k) :
    generator u i * generator u k = -(generator u k * generator u i) := by
  rw [generator, generator, op_comm, prod_sign, anti_sign i k h, show (sign true : K) = -1 from rfl]
  exact neg_one_smul K (op (extended u) (xframe k) (zframe k) *
    op (extended u) (xframe i) (zframe i))

private theorem square_sum {K ι A : Type} [Field K] [DecidableEq ι] [Ring A] [Algebra K A]
    (g : ι → A) (b : ι → K) (sq : ∀ i, g i * g i = b i • 1)
    (anti : ∀ ⦃i j⦄, i ≠ j → g i * g j = -(g j * g i)) (v : ι → K) (s : Finset ι) :
    (∑ i ∈ s, v i • g i) * (∑ i ∈ s, v i • g i) =
      (∑ i ∈ s, b i * (v i * v i)) • 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    let gi := v i • g i
    let gs := ∑ j ∈ s, v j • g j
    have hii : gi * gi = (b i * (v i * v i)) • 1 := by
      simp only [gi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sq, smul_smul]
      congr 1
      ring
    have cross : gi * gs + gs * gi = 0 := by
      simp only [gs, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [gi, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, anti hij,
        smul_neg, mul_comm (v i) (v j), neg_add_cancel]
    change (gi + gs) * (gi + gs) = _
    rw [add_mul, mul_add, mul_add]
    calc
      gi * gi + gi * gs + (gs * gi + gs * gs) =
          gi * gi + gs * gs + (gi * gs + gs * gi) := by abel
      _ = _ := by rw [cross, add_zero, hii, show gs * gs = _ from ih, add_smul]

abbrev Tail {K : Type} [Field K] (u : Fin 4 → K) :=
  QuadraticMap.weightedSumSquares K (fun i : Fin 15 => -weight u i.succ)

def tailToEnd {K : Type} [Field K] (u : Fin 4 → K) :
    CliffordAlgebra (Tail u) →ₐ[K] Module.End K (State → K) := by
  let f : (Fin 15 → K) →ₗ[K] Module.End K (State → K) :=
    ∑ i : Fin 15, (LinearMap.proj i : (Fin 15 → K) →ₗ[K] K).smulRight (generator u i)
  apply CliffordAlgebra.lift _ ⟨f, ?_⟩
  intro v
  have hf : f v = ∑ i, v i • generator u i := by simp [f]
  rw [hf, square_sum (generator u) (fun i => -weight u i.succ) (generator_square u)
    (fun _ _ h => generator_anti u h)]
  simp [Tail, QuadraticMap.weightedSumSquares_apply, Algebra.algebraMap_eq_smul_one, smul_eq_mul]

end OMA.PfisterCliffordSpinor
namespace OMA.PfisterModuleClosure

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open scoped BigOperators

private abbrev Even {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (q : QuadraticForm K M) :=
  CliffordAlgebra.even q

private def Pfister {K : Type} [Field K] (u : Fin 4 → K) :
    QuadraticForm K (Fin 16 → K) :=
  QuadraticMap.weightedSumSquares K (fun s => ∏ j : Fin 4, if s.val.testBit j.val then u j else 1)

private abbrev EndSpace (K : Type) [Field K] (n : ℕ) := Module.End K (Fin n → K)


theorem pfister_representation : H2 := by
  intro K _ _ u _
  let T : (Fin 16 → K) →ₗ[K] ((Fin 15 → K) × K) :=
    { toFun := fun v => (Fin.tail v, v 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hweight0 : OMA.PfisterCliffordSpinor.weight u 0 = 1 := by
    simp [OMA.PfisterCliffordSpinor.weight]
  have h (v : Fin 16 → K) :
      CliffordAlgebra.EquivEven.Q' (OMA.PfisterCliffordSpinor.Tail u) (T v) = (-1 : K) * Pfister u v := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    change OMA.PfisterCliffordSpinor.Tail u (Fin.tail v) - v 0 * v 0 = _
    simp only [OMA.PfisterCliffordSpinor.Tail, Pfister, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    change (∑ i : Fin 15, -OMA.PfisterCliffordSpinor.weight u i.succ * ((Fin.tail v) i * (Fin.tail v) i)) -
      v 0 * v 0 = (-1 : K) * ∑ i : Fin 16, OMA.PfisterCliffordSpinor.weight u i * (v i * v i)
    rw [Fin.sum_univ_succ (fun i : Fin 16 => OMA.PfisterCliffordSpinor.weight u i * (v i * v i)), hweight0]
    simp only [Fin.tail, one_mul, neg_mul, Finset.sum_neg_distrib]
    ring
  obtain ⟨sim⟩ := evenSimilarity T (-1 : K) (by norm_num) h
  let rep := (OMA.PfisterCliffordSpinor.tailToEnd u).comp
      ((CliffordAlgebra.equivEven (OMA.PfisterCliffordSpinor.Tail u)).symm.toAlgHom.comp sim)
  let idx : OMA.PfisterCliffordSpinor.State ≃ Fin 128 := Fintype.equivOfCardEq (by simp [OMA.PfisterCliffordSpinor.State])
  let lin : (OMA.PfisterCliffordSpinor.State → K) ≃ₗ[K] (Fin 128 → K) :=
    LinearEquiv.piCongrLeft' K (fun _ : OMA.PfisterCliffordSpinor.State => K) idx
  exact ⟨(lin.conjAlgEquiv K).toAlgHom.comp rep⟩

end OMA.PfisterModuleClosure

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.PfisterModuleClosure.pfister_representation
