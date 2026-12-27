import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

noncomputable section

namespace GridModel

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

private abbrev Grid := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
private abbrev valid := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid
private abbrev degree := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree
private abbrev sign := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
private abbrev innerShuffle := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
private abbrev differential := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential
private abbrev innerStep := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep
private abbrev middleStep := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep
private abbrev outerStep := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep
private abbrev step := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step
private abbrev width := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width

end GridModel

namespace CubeModel

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

private abbrev Cell := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
private abbrev Chains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
private abbrev firstFaces := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces
private abbrev secondFaces := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces
private abbrev thirdFaces := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces
private abbrev totalDiff := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
private abbrev degenerateChains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
private abbrev Cube := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube

private abbrev pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) :=
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull a f g h

end CubeModel

open GridModel CubeModel

open private OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

private def outerEndpoints : Cell → CubeModel.Chains
  | ⟨0, _, _, _⟩ => 0
  | ⟨p + 1, q, r, a⟩ =>
    Finsupp.single ⟨p, q, r, pull a Fin.succ id id⟩ 1 +
    Finsupp.single ⟨p, q, r, pull a Fin.castSucc id id⟩ (sign (p + 1))

private def middleEndpoints : Cell → CubeModel.Chains
  | ⟨_, 0, _, _⟩ => 0
  | ⟨p, q + 1, r, a⟩ =>
    Finsupp.single ⟨p, q, r, pull a id Fin.succ id⟩ (sign p) +
    Finsupp.single ⟨p, q, r, pull a id Fin.castSucc id⟩ (sign (p + q + 1))

private def endpoints : CubeModel.Chains →ₗ[ℤ] CubeModel.Chains :=
  Finsupp.linearCombination ℤ fun x => outerEndpoints x + middleEndpoints x

private def outerFaces : CubeModel.Chains →ₗ[ℤ] CubeModel.Chains :=
  Finsupp.linearCombination ℤ fun x => firstFaces x - outerEndpoints x

private def middleFaces : CubeModel.Chains →ₗ[ℤ] CubeModel.Chains :=
  Finsupp.linearCombination ℤ fun x => secondFaces x - middleEndpoints x

private def innerFaces : CubeModel.Chains →ₗ[ℤ] CubeModel.Chains :=
  Finsupp.linearCombination ℤ thirdFaces

private def gridChain (terms : List (Grid × ℤ)) : Grid →₀ ℤ :=
  (terms.map fun (next, c) => Finsupp.single next c).sum

private def gridOuter : (Grid →₀ ℤ) →ₗ[ℤ] (Grid →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun grid => gridChain (outerStep grid)

private def gridMiddle : (Grid →₀ ℤ) →ₗ[ℤ] (Grid →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun grid => gridChain (middleStep grid)

private def gridInner : (Grid →₀ ℤ) →ₗ[ℤ] (Grid →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun grid =>
    gridChain ((innerStep grid).map fun (next, c) => (next, sign (grid.length + width grid) * c))

private theorem splitCube (x : CubeModel.Chains) :
    totalDiff x = endpoints x + outerFaces x + middleFaces x + innerFaces x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single cell c =>
    simp only [totalDiff, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff,
      endpoints, outerFaces, middleFaces, innerFaces, Finsupp.linearCombination_single,
      smul_add, smul_sub]
    abel

private theorem splitGrid (x : Grid →₀ ℤ) :
    differential x = gridOuter x + gridMiddle x + gridInner x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | single grid c =>
    simp only [differential, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential,
      gridOuter, gridMiddle, gridInner, Finsupp.linearCombination_single, gridChain,
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step, List.map_append, List.sum_append, smul_add]
    abel

/-- Deleting either end in the first two directions discards a nonempty slice.
An event in the discarded slice becomes a repeated slice in the third direction. -/
def H1 : Prop := ∀ grid : Grid, valid grid → 4 ≤ degree grid →
  endpoints (innerShuffle (Finsupp.single grid 1)) ∈ degenerateChains (degree grid - 1)

/-- Internal first faces merge neighboring rows. -/
def H2 : Prop := ∀ grid : Grid, valid grid → 4 ≤ degree grid →
  outerFaces (innerShuffle (Finsupp.single grid 1)) =
    innerShuffle (gridOuter (Finsupp.single grid 1))

/-- Internal second faces merge neighboring columns. -/
def H3 : Prop := ∀ grid : Grid, valid grid → 4 ≤ degree grid →
  middleFaces (innerShuffle (Finsupp.single grid 1)) =
    innerShuffle (gridMiddle (Finsupp.single grid 1))

/-- The third faces are the signed product shuffle identity for the group nerves. -/
def H4 : Prop := ∀ grid : Grid, valid grid → 4 ≤ degree grid →
  innerFaces (innerShuffle (Finsupp.single grid 1)) -
    innerShuffle (gridInner (Finsupp.single grid 1)) ∈ degenerateChains (degree grid - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro ends outer middle inner grid hv hd
  change totalDiff (innerShuffle (Finsupp.single grid 1)) -
    innerShuffle (differential (Finsupp.single grid 1)) ∈ degenerateChains (degree grid - 1)
  have hOuter := outer grid hv hd
  have hMiddle := middle grid hv hd
  rw [splitCube, splitGrid, map_add, map_add, hOuter, hMiddle]
  have h := (degenerateChains (degree grid - 1)).add_mem (ends grid hv hd) (inner grid hv hd)
  convert h using 1
  abel

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
