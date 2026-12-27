import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Rank certificates for block 1 of the degree-32 rank-nine models. -/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

private abbrev Space (α : Type) := α → ZMod 2

private abbrev act {α : Type} (g : Equiv.Perm α) (v : Space α) : Space α :=
  fun x => v (g⁻¹ x)

private def difference (g : Equiv.Perm (Fin 32)) : Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32) where
  toFun v := act g v - v
  map_add' x y := by
    funext i
    change (x (g⁻¹ i) + y (g⁻¹ i)) - (x i + y i) = _
    change _ = (x (g⁻¹ i) - x i) + (y (g⁻¹ i) - y i)
    ring
  map_smul' c v := by
    funext i
    change c * v (g⁻¹ i) - c * v i = c * (v (g⁻¹ i) - v i)
    ring

private def augmentation (G : Subgroup (Equiv.Perm (Fin 32))) :
    Submodule (ZMod 2) (Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32)) :=
  Submodule.span (ZMod 2) (difference '' (G : Set (Equiv.Perm (Fin 32))))

private abbrev Blocks := Fin 2 → Fin 2 → (Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32))

private def blockMap (D : Blocks) : (Fin 2 → Space (Fin 32)) →ₗ[ZMod 2] (Fin 2 → Space (Fin 32)) :=
  LinearMap.pi (fun i => ∑ j, (D i j).comp (LinearMap.proj j))

private def RankWitness (G : Subgroup (Equiv.Perm (Fin 32))) : Prop :=
  ∃ D : Blocks, (∀ i j, D i j ∈ augmentation G) ∧
    49 ≤ Module.finrank (ZMod 2) (LinearMap.range (blockMap D))

private def cycle (xs : List (Fin 32)) : Equiv.Perm (Fin 32) := xs.formPerm

-- TransitiveGroup 32 748183
private def gens748183 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 12, 1, 13] * cycle [2, 14, 3, 15] * cycle [4, 27, 7, 24] * cycle [5, 26, 6, 25] * cycle [8, 20, 11, 23] * cycle [9, 21, 10, 22] * cycle [16, 30, 17, 31] * cycle [18, 28, 19, 29],
   cycle [0, 5, 1, 4] * cycle [2, 7, 3, 6] * cycle [8, 30, 11, 29] * cycle [9, 31, 10, 28] * cycle [12, 24, 13, 25] * cycle [14, 26, 15, 27] * cycle [16, 22, 19, 21] * cycle [17, 23, 18, 20],
   cycle [0, 18, 3, 17] * cycle [1, 19, 2, 16] * cycle [4, 21, 5, 20] * cycle [6, 23, 7, 22] * cycle [8, 26, 11, 25] * cycle [9, 27, 10, 24] * cycle [12, 30, 13, 31] * cycle [14, 28, 15, 29],
   cycle [0, 5, 1, 4] * cycle [2, 7, 3, 6] * cycle [8, 29, 9, 28] * cycle [10, 31, 11, 30] * cycle [12, 25, 13, 24] * cycle [14, 27, 15, 26] * cycle [16, 20, 17, 21] * cycle [18, 22, 19, 23],
   cycle [0, 12, 3, 15] * cycle [1, 13, 2, 14] * cycle [4, 27, 5, 26] * cycle [6, 25, 7, 24] * cycle [8, 21, 9, 20] * cycle [10, 23, 11, 22] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 30, 2, 28] * cycle [1, 31, 3, 29] * cycle [4, 11] * cycle [5, 10] * cycle [6, 9] * cycle [7, 8] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18] * cycle [15, 19] * cycle [20, 25, 22, 27] * cycle [21, 24, 23, 26],
   cycle [0, 31, 2, 29] * cycle [1, 30, 3, 28] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 16, 14, 18] * cycle [13, 17, 15, 19] * cycle [20, 24] * cycle [21, 25] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 14] * cycle [1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27] * cycle [7, 26] * cycle [8, 21] * cycle [9, 20] * cycle [10, 23] * cycle [11, 22] * cycle [16, 30] * cycle [17, 31] * cycle [18, 28] * cycle [19, 29],
   cycle [0, 14, 2, 12] * cycle [1, 15, 3, 13] * cycle [4, 26] * cycle [5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 10, 21] * cycle [9, 22, 11, 20] * cycle [16, 29] * cycle [17, 28] * cycle [18, 31] * cycle [19, 30]]


-- TransitiveGroup 32 875550
private def gens875550 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20, 3, 23] * cycle [1, 21, 2, 22] * cycle [4, 16, 6, 18] * cycle [5, 17, 7, 19] * cycle [8, 14, 10, 12] * cycle [9, 15, 11, 13] * cycle [24, 29, 27, 30] * cycle [25, 28, 26, 31],
   cycle [0, 19, 27, 10, 1, 18, 26, 11] * cycle [2, 16, 25, 9, 3, 17, 24, 8] * cycle [4, 22, 13, 28, 5, 23, 12, 29] * cycle [6, 21, 15, 31, 7, 20, 14, 30],
   cycle [0, 17, 26, 9, 1, 16, 27, 8] * cycle [2, 18, 24, 10, 3, 19, 25, 11] * cycle [4, 23, 13, 29, 5, 22, 12, 28] * cycle [6, 20, 15, 30, 7, 21, 14, 31],
   cycle [0, 7, 25, 12, 1, 6, 24, 13] * cycle [2, 4, 27, 15, 3, 5, 26, 14] * cycle [8, 30, 19, 22, 9, 31, 18, 23] * cycle [10, 29, 17, 21, 11, 28, 16, 20],
   cycle [0, 30, 26, 21, 1, 31, 27, 20] * cycle [2, 28, 24, 23, 3, 29, 25, 22] * cycle [4, 17, 12, 8, 5, 16, 13, 9] * cycle [6, 19, 14, 10, 7, 18, 15, 11],
   cycle [0, 10, 24, 17, 1, 11, 25, 16] * cycle [2, 9, 26, 18, 3, 8, 27, 19] * cycle [4, 28, 15, 21, 5, 29, 14, 20] * cycle [6, 31, 13, 22, 7, 30, 12, 23],
   cycle [0, 21, 2, 22] * cycle [1, 20, 3, 23] * cycle [4, 10, 7, 8] * cycle [5, 11, 6, 9] * cycle [12, 18, 15, 16] * cycle [13, 19, 14, 17] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 25] * cycle [3, 24] * cycle [4, 13] * cycle [5, 12] * cycle [6, 15] * cycle [7, 14] * cycle [8, 10] * cycle [9, 11] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 4, 27, 13, 1, 5, 26, 12] * cycle [2, 7, 25, 14, 3, 6, 24, 15] * cycle [8, 29, 17, 23, 9, 28, 16, 22] * cycle [10, 30, 19, 20, 11, 31, 18, 21]]


-- TransitiveGroup 32 968305
private def gens968305 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 6, 9, 29] * cycle [1, 7, 8, 28] * cycle [2, 31, 11, 4] * cycle [3, 30, 10, 5] * cycle [12, 26, 21, 17] * cycle [13, 27, 20, 16] * cycle [14, 19, 23, 24] * cycle [15, 18, 22, 25],
   cycle [0, 3, 9, 10] * cycle [1, 2, 8, 11] * cycle [4, 28, 30, 6] * cycle [5, 29, 31, 7] * cycle [12, 14, 20, 22] * cycle [13, 15, 21, 23] * cycle [16, 19, 27, 24] * cycle [17, 18, 26, 25],
   cycle [0, 8, 1, 9] * cycle [6, 28, 7, 29] * cycle [10, 11] * cycle [12, 13] * cycle [14, 23, 15, 22] * cycle [18, 24, 19, 25] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 7, 1, 6] * cycle [2, 4] * cycle [3, 5] * cycle [8, 28, 9, 29] * cycle [10, 31] * cycle [11, 30] * cycle [12, 26, 13, 27] * cycle [14, 24] * cycle [15, 25] * cycle [16, 20, 17, 21] * cycle [18, 23] * cycle [19, 22],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 9] * cycle [3, 8] * cycle [4, 29] * cycle [5, 28] * cycle [6, 31] * cycle [7, 30] * cycle [12, 14] * cycle [13, 15] * cycle [16, 18] * cycle [17, 19] * cycle [20, 22] * cycle [21, 23] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 29] * cycle [3, 28] * cycle [4, 8] * cycle [5, 9] * cycle [6, 10] * cycle [7, 11] * cycle [12, 24] * cycle [13, 25] * cycle [14, 26] * cycle [15, 27] * cycle [16, 23] * cycle [17, 22] * cycle [18, 21] * cycle [19, 20],
   cycle [0, 2, 8, 11] * cycle [1, 3, 9, 10] * cycle [4, 7, 31, 29] * cycle [5, 6, 30, 28] * cycle [12, 15, 21, 23] * cycle [13, 14, 20, 22] * cycle [16, 25, 27, 19] * cycle [17, 24, 26, 18],
   cycle [0, 20, 8, 12] * cycle [1, 21, 9, 13] * cycle [2, 22, 10, 14] * cycle [3, 23, 11, 15] * cycle [4, 24, 30, 18] * cycle [5, 25, 31, 19] * cycle [6, 26, 28, 16] * cycle [7, 27, 29, 17],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 7] * cycle [5, 6] * cycle [8, 10] * cycle [9, 11] * cycle [12, 23, 13, 22] * cycle [14, 21, 15, 20] * cycle [16, 24, 17, 25] * cycle [18, 26, 19, 27] * cycle [28, 30] * cycle [29, 31]]


-- TransitiveGroup 32 968307
private def gens968307 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21, 8, 12, 1, 20, 9, 13] * cycle [2, 22, 11, 14, 3, 23, 10, 15] * cycle [4, 25, 31, 19, 5, 24, 30, 18] * cycle [6, 26, 29, 16, 7, 27, 28, 17],
   cycle [0, 31, 1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 25, 21, 24] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 6, 10, 28, 3, 7, 11, 29] * cycle [12, 18, 20, 25, 13, 19, 21, 24] * cycle [14, 17, 22, 27, 15, 16, 23, 26],
   cycle [0, 16] * cycle [1, 17] * cycle [2, 18] * cycle [3, 19] * cycle [4, 15] * cycle [5, 14] * cycle [6, 13] * cycle [7, 12] * cycle [8, 27] * cycle [9, 26] * cycle [10, 24] * cycle [11, 25] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25] * cycle [20, 21],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 28, 11, 6, 3, 29, 10, 7] * cycle [12, 19, 21, 25, 13, 18, 20, 24] * cycle [14, 26, 22, 17, 15, 27, 23, 16],
   cycle [0, 11, 9, 2, 1, 10, 8, 3] * cycle [4, 29, 31, 7, 5, 28, 30, 6] * cycle [12, 15, 20, 22, 13, 14, 21, 23] * cycle [16, 24, 26, 19, 17, 25, 27, 18],
   cycle [0, 25, 9, 19, 1, 24, 8, 18] * cycle [2, 26, 11, 17, 3, 27, 10, 16] * cycle [4, 20, 31, 12, 5, 21, 30, 13] * cycle [6, 22, 28, 14, 7, 23, 29, 15],
   cycle [0, 14, 8, 23, 1, 15, 9, 22] * cycle [2, 13, 11, 21, 3, 12, 10, 20] * cycle [4, 16, 30, 26, 5, 17, 31, 27] * cycle [6, 18, 28, 24, 7, 19, 29, 25]]


-- TransitiveGroup 32 1067594
private def gens1067594 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25, 1, 24] * cycle [2, 26, 3, 27] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 31, 9, 30] * cycle [10, 28, 11, 29] * cycle [16, 21, 17, 20] * cycle [18, 22, 19, 23],
   cycle [0, 28, 26, 22] * cycle [1, 29, 27, 23] * cycle [2, 19, 24, 11] * cycle [3, 18, 25, 10] * cycle [4, 8, 13, 17] * cycle [5, 9, 12, 16] * cycle [6, 20, 15, 31] * cycle [7, 21, 14, 30],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 19, 3, 18] * cycle [4, 16] * cycle [5, 17] * cycle [6, 20, 7, 21] * cycle [8, 13] * cycle [9, 12] * cycle [10, 25, 11, 24] * cycle [14, 31, 15, 30] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 1] * cycle [6, 7] * cycle [14, 15] * cycle [26, 27],
   cycle [0, 10, 26, 18] * cycle [1, 11, 27, 19] * cycle [2, 29, 24, 23] * cycle [3, 28, 25, 22] * cycle [4, 30, 13, 21] * cycle [5, 31, 12, 20] * cycle [6, 9, 15, 16] * cycle [7, 8, 14, 17],
   cycle [0, 3, 26, 25] * cycle [1, 2, 27, 24] * cycle [4, 7, 12, 15] * cycle [5, 6, 13, 14] * cycle [8, 31, 16, 21] * cycle [9, 30, 17, 20] * cycle [10, 22, 18, 28] * cycle [11, 23, 19, 29],
   cycle [0, 5, 26, 13] * cycle [1, 4, 27, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 23, 17, 28] * cycle [9, 22, 16, 29] * cycle [10, 31, 19, 20] * cycle [11, 30, 18, 21],
   cycle [0, 9, 1, 8] * cycle [2, 20] * cycle [3, 21] * cycle [4, 28] * cycle [5, 29] * cycle [6, 19, 7, 18] * cycle [10, 14, 11, 15] * cycle [12, 22] * cycle [13, 23] * cycle [16, 26, 17, 27] * cycle [24, 30] * cycle [25, 31],
   cycle [0, 6, 1, 7] * cycle [2, 13] * cycle [3, 12] * cycle [4, 24] * cycle [5, 25] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [14, 26, 15, 27] * cycle [20, 23] * cycle [21, 22] * cycle [28, 30] * cycle [29, 31]]


-- TransitiveGroup 32 1067597
private def gens1067597 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21, 1, 20] * cycle [2, 8] * cycle [3, 9] * cycle [4, 18] * cycle [5, 19] * cycle [6, 28, 7, 29] * cycle [10, 12] * cycle [11, 13] * cycle [14, 22, 15, 23] * cycle [16, 25] * cycle [17, 24] * cycle [26, 30, 27, 31],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [8, 16] * cycle [9, 17] * cycle [10, 18] * cycle [11, 19] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 16, 27, 9, 1, 17, 26, 8] * cycle [2, 21, 25, 31, 3, 20, 24, 30] * cycle [4, 23, 13, 28, 5, 22, 12, 29] * cycle [6, 19, 14, 10, 7, 18, 15, 11],
   cycle [0, 6, 27, 15, 1, 7, 26, 14] * cycle [2, 4, 24, 13, 3, 5, 25, 12] * cycle [8, 11, 17, 19, 9, 10, 16, 18] * cycle [20, 22, 30, 28, 21, 23, 31, 29],
   cycle [0, 14, 26, 6, 1, 15, 27, 7] * cycle [2, 5, 25, 12, 3, 4, 24, 13] * cycle [8, 11, 16, 19, 9, 10, 17, 18] * cycle [20, 29, 31, 22, 21, 28, 30, 23],
   cycle [0, 23, 27, 28, 1, 22, 26, 29] * cycle [2, 18, 25, 11, 3, 19, 24, 10] * cycle [4, 8, 13, 16, 5, 9, 12, 17] * cycle [6, 30, 14, 21, 7, 31, 15, 20],
   cycle [0, 27, 1, 26] * cycle [2, 25, 3, 24] * cycle [4, 12, 5, 13] * cycle [6, 15, 7, 14] * cycle [8, 17, 9, 16] * cycle [10, 19, 11, 18] * cycle [20, 30, 21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 13] * cycle [3, 12] * cycle [4, 25] * cycle [5, 24] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [14, 27] * cycle [15, 26] * cycle [20, 23] * cycle [21, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 12, 26, 5, 1, 13, 27, 4] * cycle [2, 7, 24, 14, 3, 6, 25, 15] * cycle [8, 22, 16, 29, 9, 23, 17, 28] * cycle [10, 21, 18, 31, 11, 20, 19, 30]]


-- TransitiveGroup 32 1118724
private def gens1118724 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20] * cycle [1, 21] * cycle [2, 23, 3, 22] * cycle [4, 18, 5, 19] * cycle [6, 16] * cycle [7, 17] * cycle [8, 14] * cycle [9, 15] * cycle [10, 13, 11, 12] * cycle [24, 28, 25, 29] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16] * cycle [20, 27] * cycle [21, 26] * cycle [22, 24] * cycle [23, 25],
   cycle [0, 3, 1, 2] * cycle [4, 7, 5, 6] * cycle [8, 10, 9, 11] * cycle [12, 14, 13, 15] * cycle [16, 18, 17, 19] * cycle [20, 22, 21, 23] * cycle [24, 26, 25, 27] * cycle [28, 30, 29, 31],
   cycle [0, 12] * cycle [1, 13] * cycle [2, 14] * cycle [3, 15] * cycle [4, 26, 5, 27] * cycle [6, 24, 7, 25] * cycle [8, 23] * cycle [9, 22] * cycle [10, 21] * cycle [11, 20] * cycle [16, 29, 17, 28] * cycle [18, 31, 19, 30],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5, 3, 4] * cycle [8, 30, 9, 31] * cycle [10, 28] * cycle [11, 29] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27, 15, 26] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23, 19, 22],
   cycle [0, 14, 1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 24, 5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 20] * cycle [9, 21] * cycle [10, 23, 11, 22] * cycle [16, 30, 17, 31] * cycle [18, 29] * cycle [19, 28],
   cycle [0, 18, 1, 19] * cycle [2, 17, 3, 16] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 24, 9, 25] * cycle [10, 27, 11, 26] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 28, 1, 29] * cycle [2, 31, 3, 30] * cycle [4, 8, 5, 9] * cycle [6, 10, 7, 11] * cycle [12, 17] * cycle [13, 16] * cycle [14, 19] * cycle [15, 18] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 9, 3, 8] * cycle [4, 31] * cycle [5, 30] * cycle [6, 29, 7, 28] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23, 15, 22] * cycle [16, 24, 17, 25] * cycle [18, 26] * cycle [19, 27]]


-- TransitiveGroup 32 1698756
private def gens1698756 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 24, 30, 16, 1, 25, 31, 17] * cycle [2, 20, 8, 27, 3, 21, 9, 26] * cycle [4, 14, 18, 29, 5, 15, 19, 28] * cycle [6, 10, 23, 13, 7, 11, 22, 12],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 17] * cycle [3, 16] * cycle [4, 11] * cycle [5, 10] * cycle [6, 28] * cycle [7, 29] * cycle [8, 25] * cycle [9, 24] * cycle [12, 19] * cycle [13, 18] * cycle [14, 22] * cycle [15, 23] * cycle [26, 30] * cycle [27, 31],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 9, 3, 8] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [14, 22, 15, 23] * cycle [16, 25, 17, 24] * cycle [18, 19] * cycle [20, 30] * cycle [21, 31],
   cycle [0, 2, 27, 24, 1, 3, 26, 25] * cycle [4, 7, 12, 14, 5, 6, 13, 15] * cycle [8, 21, 17, 30, 9, 20, 16, 31] * cycle [10, 28, 18, 23, 11, 29, 19, 22],
   cycle [0, 6, 26, 14, 1, 7, 27, 15] * cycle [2, 19, 25, 10, 3, 18, 24, 11] * cycle [4, 17, 12, 8, 5, 16, 13, 9] * cycle [20, 28, 30, 22, 21, 29, 31, 23],
   cycle [0, 5, 27, 12, 1, 4, 26, 13] * cycle [2, 29, 25, 23, 3, 28, 24, 22] * cycle [6, 9, 14, 17, 7, 8, 15, 16] * cycle [10, 30, 19, 20, 11, 31, 18, 21],
   cycle [0, 27, 1, 26] * cycle [2, 17] * cycle [3, 16] * cycle [4, 5] * cycle [6, 22] * cycle [7, 23] * cycle [8, 24] * cycle [9, 25] * cycle [10, 11] * cycle [12, 13] * cycle [14, 28] * cycle [15, 29] * cycle [18, 19] * cycle [20, 31, 21, 30],
   cycle [0, 15, 26, 7, 1, 14, 27, 6] * cycle [2, 18, 24, 11, 3, 19, 25, 10] * cycle [4, 16, 13, 9, 5, 17, 12, 8] * cycle [20, 22, 31, 29, 21, 23, 30, 28],
   cycle [2, 25] * cycle [3, 24] * cycle [6, 14] * cycle [7, 15] * cycle [8, 17] * cycle [9, 16] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [22, 29] * cycle [23, 28] * cycle [26, 27]]


-- TransitiveGroup 32 1997510
private def gens1997510 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 1, 22] * cycle [2, 21, 3, 20] * cycle [4, 19, 5, 18] * cycle [6, 17, 7, 16] * cycle [8, 15] * cycle [9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29] * cycle [27, 28],
   cycle [0, 23, 9, 15] * cycle [1, 22, 8, 14] * cycle [2, 20, 10, 13] * cycle [3, 21, 11, 12] * cycle [4, 17, 31, 26] * cycle [5, 16, 30, 27] * cycle [6, 19, 29, 24] * cycle [7, 18, 28, 25],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 5, 3, 4] * cycle [8, 29, 9, 28] * cycle [10, 31] * cycle [11, 30] * cycle [12, 19, 13, 18] * cycle [14, 17] * cycle [15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26, 23, 27],
   cycle [0, 18, 3, 17, 1, 19, 2, 16] * cycle [4, 21, 7, 23, 5, 20, 6, 22] * cycle [8, 25, 10, 26, 9, 24, 11, 27] * cycle [12, 28, 15, 30, 13, 29, 14, 31],
   cycle [0, 24, 9, 18] * cycle [1, 25, 8, 19] * cycle [2, 27, 10, 17] * cycle [3, 26, 11, 16] * cycle [4, 23, 30, 15] * cycle [5, 22, 31, 14] * cycle [6, 20, 28, 13] * cycle [7, 21, 29, 12],
   cycle [0, 8] * cycle [1, 9] * cycle [2, 11] * cycle [3, 10] * cycle [4, 30] * cycle [5, 31] * cycle [6, 28] * cycle [7, 29] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 9] * cycle [3, 8] * cycle [4, 5] * cycle [6, 7] * cycle [12, 14, 13, 15] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25] * cycle [20, 22, 21, 23] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 5, 1, 4] * cycle [2, 6] * cycle [3, 7] * cycle [8, 31, 9, 30] * cycle [10, 29] * cycle [11, 28] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17, 15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27, 23, 26],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 9] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [26, 27]]


-- TransitiveGroup 32 1997517
private def gens1997517 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8] * cycle [7, 9] * cycle [12, 19, 13, 18] * cycle [14, 16, 15, 17] * cycle [20, 24, 21, 25] * cycle [22, 27, 23, 26],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30] * cycle [7, 31] * cycle [12, 15, 13, 14] * cycle [16, 18] * cycle [17, 19] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 13, 10, 22, 1, 12, 11, 23] * cycle [2, 14, 8, 21, 3, 15, 9, 20] * cycle [4, 25, 29, 17, 5, 24, 28, 16] * cycle [6, 26, 31, 18, 7, 27, 30, 19],
   cycle [0, 6, 9, 29, 1, 7, 8, 28] * cycle [2, 4, 10, 30, 3, 5, 11, 31] * cycle [12, 25, 20, 18, 13, 24, 21, 19] * cycle [14, 27, 23, 17, 15, 26, 22, 16],
   cycle [0, 16, 2, 19] * cycle [1, 17, 3, 18] * cycle [4, 21, 7, 23] * cycle [5, 20, 6, 22] * cycle [8, 27, 11, 25] * cycle [9, 26, 10, 24] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 10] * cycle [1, 11] * cycle [2, 8] * cycle [3, 9] * cycle [4, 28, 5, 29] * cycle [6, 31, 7, 30] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [26, 27],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 20] * cycle [3, 21] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27] * cycle [7, 26] * cycle [8, 14, 9, 15] * cycle [10, 12, 11, 13] * cycle [16, 29, 17, 28] * cycle [18, 31, 19, 30],
   cycle [0, 20, 10, 14] * cycle [1, 21, 11, 15] * cycle [2, 23, 8, 13] * cycle [3, 22, 9, 12] * cycle [4, 19, 28, 26] * cycle [5, 18, 29, 27] * cycle [6, 16, 30, 25] * cycle [7, 17, 31, 24],
   cycle [0, 30, 8, 5] * cycle [1, 31, 9, 4] * cycle [2, 29, 10, 6] * cycle [3, 28, 11, 7] * cycle [12, 18, 20, 24] * cycle [13, 19, 21, 25] * cycle [14, 16, 22, 26] * cycle [15, 17, 23, 27]]


-- TransitiveGroup 32 2028181
private def gens2028181 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 13, 11, 23, 1, 12, 10, 22] * cycle [2, 15, 8, 20, 3, 14, 9, 21] * cycle [4, 24, 29, 16, 5, 25, 28, 17] * cycle [6, 27, 30, 18, 7, 26, 31, 19],
   cycle [0, 30, 11, 7, 1, 31, 10, 6] * cycle [2, 29, 9, 4, 3, 28, 8, 5] * cycle [12, 19, 22, 27, 13, 18, 23, 26] * cycle [14, 17, 20, 25, 15, 16, 21, 24],
   cycle [0, 4, 2, 7, 1, 5, 3, 6] * cycle [8, 31, 10, 28, 9, 30, 11, 29] * cycle [12, 25, 15, 27, 13, 24, 14, 26] * cycle [16, 20, 19, 23, 17, 21, 18, 22],
   cycle [0, 16, 1, 17] * cycle [2, 18, 3, 19] * cycle [4, 21, 5, 20] * cycle [6, 23, 7, 22] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 31, 13, 30] * cycle [14, 29, 15, 28],
   cycle [0, 29] * cycle [1, 28] * cycle [2, 31, 3, 30] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27, 15, 26] * cycle [16, 23] * cycle [17, 22] * cycle [18, 21, 19, 20],
   cycle [0, 28, 8, 7, 1, 29, 9, 6] * cycle [2, 30, 10, 5, 3, 31, 11, 4] * cycle [12, 17, 20, 27, 13, 16, 21, 26] * cycle [14, 18, 22, 24, 15, 19, 23, 25],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 31, 5, 30] * cycle [6, 29, 7, 28] * cycle [12, 23, 13, 22] * cycle [14, 20, 15, 21] * cycle [16, 27] * cycle [17, 26] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 3, 1, 2] * cycle [4, 30, 5, 31] * cycle [6, 29, 7, 28] * cycle [8, 11, 9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 26] * cycle [19, 27],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 29, 9, 28] * cycle [10, 31, 11, 30] * cycle [12, 16, 13, 17] * cycle [14, 18, 15, 19] * cycle [20, 27] * cycle [21, 26] * cycle [22, 25] * cycle [23, 24]]


-- TransitiveGroup 32 2028188
private def gens2028188 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29, 11, 4] * cycle [1, 28, 10, 5] * cycle [2, 31, 8, 7] * cycle [3, 30, 9, 6] * cycle [12, 17, 22, 25] * cycle [13, 16, 23, 24] * cycle [14, 18, 21, 27] * cycle [15, 19, 20, 26],
   cycle [0, 20, 2, 23] * cycle [1, 21, 3, 22] * cycle [4, 25, 6, 27] * cycle [5, 24, 7, 26] * cycle [8, 12, 10, 15] * cycle [9, 13, 11, 14] * cycle [16, 31, 18, 29] * cycle [17, 30, 19, 28],
   cycle [0, 22, 8, 14, 1, 23, 9, 15] * cycle [2, 20, 11, 13, 3, 21, 10, 12] * cycle [4, 17, 30, 26, 5, 16, 31, 27] * cycle [6, 19, 29, 25, 7, 18, 28, 24],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [14, 15] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26] * cycle [22, 23] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 31, 10, 7, 1, 30, 11, 6] * cycle [2, 29, 9, 4, 3, 28, 8, 5] * cycle [12, 25, 22, 16, 13, 24, 23, 17] * cycle [14, 27, 21, 19, 15, 26, 20, 18],
   cycle [0, 10, 1, 11] * cycle [2, 8, 3, 9] * cycle [4, 5] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 18, 17, 19] * cycle [24, 26, 25, 27] * cycle [30, 31],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [14, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26] * cycle [20, 21],
   cycle [0, 26, 9, 16, 1, 27, 8, 17] * cycle [2, 24, 10, 19, 3, 25, 11, 18] * cycle [4, 14, 30, 23, 5, 15, 31, 22] * cycle [6, 12, 29, 20, 7, 13, 28, 21],
   cycle [0, 29, 3, 31, 1, 28, 2, 30] * cycle [4, 9, 7, 10, 5, 8, 6, 11] * cycle [12, 27, 15, 24, 13, 26, 14, 25] * cycle [16, 23, 19, 21, 17, 22, 18, 20]]


-- TransitiveGroup 32 2051517
private def gens2051517 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 27, 12, 1, 5, 26, 13] * cycle [2, 6, 25, 14, 3, 7, 24, 15] * cycle [8, 20, 16, 31, 9, 21, 17, 30] * cycle [10, 22, 18, 29, 11, 23, 19, 28],
   cycle [0, 19, 25, 9] * cycle [1, 18, 24, 8] * cycle [2, 17, 27, 11] * cycle [3, 16, 26, 10] * cycle [4, 29, 15, 21] * cycle [5, 28, 14, 20] * cycle [6, 31, 13, 23] * cycle [7, 30, 12, 22],
   cycle [0, 8] * cycle [1, 9] * cycle [2, 11, 3, 10] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [12, 21, 13, 20] * cycle [14, 22] * cycle [15, 23] * cycle [16, 27] * cycle [17, 26] * cycle [18, 25, 19, 24],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [20, 21] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 9, 25, 18, 1, 8, 24, 19] * cycle [2, 10, 26, 16, 3, 11, 27, 17] * cycle [4, 28, 15, 20, 5, 29, 14, 21] * cycle [6, 31, 12, 22, 7, 30, 13, 23],
   cycle [0, 14, 27, 7] * cycle [1, 15, 26, 6] * cycle [2, 13, 24, 5] * cycle [3, 12, 25, 4] * cycle [8, 29, 17, 23] * cycle [9, 28, 16, 22] * cycle [10, 31, 18, 20] * cycle [11, 30, 19, 21],
   cycle [0, 13, 24, 6, 1, 12, 25, 7] * cycle [2, 14, 26, 5, 3, 15, 27, 4] * cycle [8, 23, 18, 31, 9, 22, 19, 30] * cycle [10, 21, 16, 29, 11, 20, 17, 28],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 26, 7, 24] * cycle [5, 27, 6, 25] * cycle [8, 28, 11, 31] * cycle [9, 29, 10, 30] * cycle [16, 22, 19, 21] * cycle [17, 23, 18, 20],
   cycle [0, 18, 3, 16] * cycle [1, 19, 2, 17] * cycle [4, 29, 7, 31] * cycle [5, 28, 6, 30] * cycle [8, 27, 10, 24] * cycle [9, 26, 11, 25] * cycle [12, 23, 15, 21] * cycle [13, 22, 14, 20]]


-- TransitiveGroup 32 2231382
private def gens2231382 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 24] * cycle [1, 25] * cycle [2, 27, 3, 26] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [8, 16, 9, 17] * cycle [10, 18] * cycle [11, 19] * cycle [12, 23] * cycle [13, 22] * cycle [14, 21, 15, 20],
   cycle [0, 12, 1, 13] * cycle [2, 15, 3, 14] * cycle [4, 8] * cycle [5, 9] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 9] * cycle [5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28, 17, 29] * cycle [18, 31, 19, 30] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 17] * cycle [3, 16] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 29, 3, 28] * cycle [4, 26, 5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 20, 9, 21] * cycle [10, 23] * cycle [11, 22] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18, 15, 19],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 9] * cycle [5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30] * cycle [20, 26] * cycle [21, 27] * cycle [22, 25] * cycle [23, 24],
   cycle [0, 16, 1, 17] * cycle [2, 18, 3, 19] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 30, 13, 31] * cycle [14, 29, 15, 28],
   cycle [4, 5] * cycle [12, 13] * cycle [20, 21] * cycle [24, 25] * cycle [26, 27] * cycle [28, 29],
   cycle [0, 19, 2, 17] * cycle [1, 18, 3, 16] * cycle [4, 20, 6, 22] * cycle [5, 21, 7, 23] * cycle [8, 25, 10, 27] * cycle [9, 24, 11, 26] * cycle [12, 30, 14, 28] * cycle [13, 31, 15, 29]]


-- TransitiveGroup 32 2231385
private def gens2231385 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 15, 9, 14] * cycle [10, 12, 11, 13] * cycle [16, 22] * cycle [17, 23] * cycle [18, 20] * cycle [19, 21] * cycle [24, 30, 25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 11, 3, 8] * cycle [1, 10, 2, 9] * cycle [4, 14, 7, 12] * cycle [5, 15, 6, 13] * cycle [16, 24, 18, 26] * cycle [17, 25, 19, 27] * cycle [20, 28, 22, 31] * cycle [21, 29, 23, 30],
   cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 11, 9, 10] * cycle [12, 14] * cycle [13, 15] * cycle [16, 17] * cycle [24, 26, 25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [8, 17, 9, 16] * cycle [10, 18, 11, 19] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20],
   cycle [0, 30, 1, 31] * cycle [2, 28, 3, 29] * cycle [4, 26] * cycle [5, 27] * cycle [6, 25] * cycle [7, 24] * cycle [8, 20, 9, 21] * cycle [10, 22, 11, 23] * cycle [12, 16] * cycle [13, 17] * cycle [14, 19] * cycle [15, 18],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 20] * cycle [3, 21] * cycle [4, 16, 5, 17] * cycle [6, 18, 7, 19] * cycle [8, 30, 9, 31] * cycle [10, 29, 11, 28] * cycle [12, 24, 13, 25] * cycle [14, 26, 15, 27],
   cycle [0, 28, 1, 29] * cycle [2, 31, 3, 30] * cycle [4, 26, 5, 27] * cycle [6, 24, 7, 25] * cycle [8, 22] * cycle [9, 23] * cycle [10, 21] * cycle [11, 20] * cycle [12, 17] * cycle [13, 16] * cycle [14, 19] * cycle [15, 18],
   cycle [0, 22, 1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 18, 5, 19] * cycle [6, 17] * cycle [7, 16] * cycle [8, 31, 9, 30] * cycle [10, 29] * cycle [11, 28] * cycle [12, 26, 13, 27] * cycle [14, 24] * cycle [15, 25],
   cycle [0, 9, 2, 11, 1, 8, 3, 10] * cycle [4, 12, 7, 15, 5, 13, 6, 14] * cycle [16, 24, 19, 27, 17, 25, 18, 26] * cycle [20, 29, 22, 31, 21, 28, 23, 30]]


-- TransitiveGroup 32 2256149
private def gens2256149 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 17] * cycle [1, 16] * cycle [2, 21] * cycle [3, 20] * cycle [4, 6, 5, 7] * cycle [8, 15, 9, 14] * cycle [10, 25, 11, 24] * cycle [12, 26] * cycle [13, 27] * cycle [18, 23, 19, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 6] * cycle [1, 7] * cycle [2, 3] * cycle [8, 9] * cycle [10, 31, 11, 30] * cycle [12, 13] * cycle [14, 26] * cycle [15, 27] * cycle [18, 21, 19, 20] * cycle [24, 25],
   cycle [0, 12, 1, 13] * cycle [2, 30] * cycle [3, 31] * cycle [4, 27] * cycle [5, 26] * cycle [6, 9] * cycle [7, 8] * cycle [10, 22, 11, 23] * cycle [14, 16, 15, 17] * cycle [18, 29, 19, 28] * cycle [20, 25] * cycle [21, 24],
   cycle [0, 28, 1, 29] * cycle [2, 14, 3, 15] * cycle [4, 30, 5, 31] * cycle [6, 24, 7, 25] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [12, 20, 13, 21] * cycle [22, 27, 23, 26],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22] * cycle [7, 23] * cycle [8, 31] * cycle [9, 30] * cycle [10, 13] * cycle [11, 12] * cycle [14, 25, 15, 24] * cycle [16, 18] * cycle [17, 19] * cycle [26, 29, 27, 28],
   cycle [0, 31, 7, 11] * cycle [1, 30, 6, 10] * cycle [2, 9, 22, 12] * cycle [3, 8, 23, 13] * cycle [4, 28, 17, 24] * cycle [5, 29, 16, 25] * cycle [14, 20, 26, 19] * cycle [15, 21, 27, 18],
   cycle [0, 1] * cycle [18, 19] * cycle [20, 21] * cycle [22, 23] * cycle [24, 25] * cycle [26, 27],
   cycle [0, 8, 1, 9] * cycle [2, 31] * cycle [3, 30] * cycle [4, 27, 5, 26] * cycle [6, 13, 7, 12] * cycle [10, 22] * cycle [11, 23] * cycle [14, 17, 15, 16] * cycle [18, 24, 19, 25] * cycle [20, 29, 21, 28],
   cycle [0, 16, 1, 17] * cycle [2, 19, 3, 18] * cycle [4, 7] * cycle [5, 6] * cycle [8, 26, 9, 27] * cycle [10, 24] * cycle [11, 25] * cycle [12, 15] * cycle [13, 14] * cycle [20, 22] * cycle [21, 23] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2370806
private def gens2370806 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 3, 20] * cycle [1, 22, 2, 21] * cycle [4, 17, 15, 10, 5, 16, 14, 11] * cycle [6, 19, 13, 8, 7, 18, 12, 9] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 9, 1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30, 7, 31] * cycle [12, 22] * cycle [13, 23] * cycle [14, 20, 15, 21] * cycle [16, 26, 17, 27] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 13, 26, 5] * cycle [1, 12, 27, 4] * cycle [2, 14, 25, 7] * cycle [3, 15, 24, 6] * cycle [8, 28, 17, 22] * cycle [9, 29, 16, 23] * cycle [10, 30, 18, 21] * cycle [11, 31, 19, 20],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [16, 17] * cycle [18, 19] * cycle [20, 28, 21, 29] * cycle [22, 30, 23, 31] * cycle [24, 27] * cycle [25, 26],
   cycle [0, 2, 1, 3] * cycle [4, 6] * cycle [5, 7] * cycle [8, 16, 9, 17] * cycle [10, 19, 11, 18] * cycle [12, 15] * cycle [13, 14] * cycle [24, 27, 25, 26],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 18, 13, 11, 5, 19, 12, 10] * cycle [6, 16, 15, 9, 7, 17, 14, 8] * cycle [24, 30, 25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 23, 27, 28, 1, 22, 26, 29] * cycle [2, 21, 24, 31, 3, 20, 25, 30] * cycle [4, 8, 5, 9] * cycle [6, 11] * cycle [7, 10] * cycle [12, 16] * cycle [13, 17] * cycle [14, 19, 15, 18],
   cycle [0, 10, 27, 19] * cycle [1, 11, 26, 18] * cycle [2, 8, 24, 16] * cycle [3, 9, 25, 17] * cycle [4, 30, 13, 20] * cycle [5, 31, 12, 21] * cycle [6, 29, 14, 22] * cycle [7, 28, 15, 23],
   cycle [0, 4] * cycle [1, 5] * cycle [2, 6, 3, 7] * cycle [8, 30, 16, 20] * cycle [9, 31, 17, 21] * cycle [10, 29, 19, 22] * cycle [11, 28, 18, 23] * cycle [12, 27] * cycle [13, 26] * cycle [14, 24, 15, 25]]


-- TransitiveGroup 32 2597064
private def gens2597064 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 31, 3, 30] * cycle [4, 25, 7, 27, 5, 24, 6, 26] * cycle [8, 22, 11, 21, 9, 23, 10, 20] * cycle [12, 19] * cycle [13, 18] * cycle [14, 16, 15, 17],
   cycle [0, 23, 1, 22] * cycle [2, 20] * cycle [3, 21] * cycle [4, 16, 5, 17] * cycle [6, 18] * cycle [7, 19] * cycle [8, 13, 9, 12] * cycle [10, 15] * cycle [11, 14] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30, 27, 31],
   cycle [0, 14, 17, 30] * cycle [1, 15, 16, 31] * cycle [2, 12, 19, 28] * cycle [3, 13, 18, 29] * cycle [4, 26, 21, 8, 5, 27, 20, 9] * cycle [6, 24, 23, 10, 7, 25, 22, 11],
   cycle [0, 25, 1, 24] * cycle [2, 27, 3, 26] * cycle [4, 15, 6, 12] * cycle [5, 14, 7, 13] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [20, 30, 23, 28] * cycle [21, 31, 22, 29],
   cycle [0, 30, 16, 13, 1, 31, 17, 12] * cycle [2, 29, 19, 15, 3, 28, 18, 14] * cycle [4, 27, 20, 11] * cycle [5, 26, 21, 10] * cycle [6, 25, 23, 8] * cycle [7, 24, 22, 9],
   cycle [0, 15, 18, 31, 1, 14, 19, 30] * cycle [2, 13, 16, 29, 3, 12, 17, 28] * cycle [4, 26, 23, 8, 5, 27, 22, 9] * cycle [6, 24, 21, 10, 7, 25, 20, 11],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 19] * cycle [3, 18] * cycle [4, 6] * cycle [5, 7] * cycle [8, 11, 9, 10] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31] * cycle [20, 22] * cycle [21, 23] * cycle [24, 27, 25, 26],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 14, 11, 13] * cycle [9, 15, 10, 12] * cycle [16, 20, 19, 23] * cycle [17, 21, 18, 22] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 10, 17, 25] * cycle [1, 11, 16, 24] * cycle [2, 9, 18, 27] * cycle [3, 8, 19, 26] * cycle [4, 28, 20, 12] * cycle [5, 29, 21, 13] * cycle [6, 30, 23, 15] * cycle [7, 31, 22, 14]]


-- TransitiveGroup 32 2690202
private def gens2690202 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 14, 1, 15] * cycle [2, 12, 3, 13] * cycle [4, 27, 7, 24] * cycle [5, 26, 6, 25] * cycle [8, 21] * cycle [9, 20] * cycle [10, 23] * cycle [11, 22] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 20, 3, 21] * cycle [4, 17, 6, 19, 5, 16, 7, 18] * cycle [8, 15, 11, 12, 9, 14, 10, 13] * cycle [24, 30] * cycle [25, 31] * cycle [26, 29, 27, 28],
   cycle [0, 22, 1, 23] * cycle [2, 21, 3, 20] * cycle [4, 18, 6, 16] * cycle [5, 19, 7, 17] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30],
   cycle [0, 8, 1, 9] * cycle [2, 11] * cycle [3, 10] * cycle [4, 28, 6, 30, 5, 29, 7, 31] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23, 15, 22] * cycle [16, 27, 19, 24, 17, 26, 18, 25],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 16, 6, 18] * cycle [5, 17, 7, 19] * cycle [8, 14, 11, 13] * cycle [9, 15, 10, 12] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 15, 3, 12, 1, 14, 2, 13] * cycle [4, 24, 7, 27, 5, 25, 6, 26] * cycle [8, 20, 10, 22, 9, 21, 11, 23] * cycle [16, 30, 18, 29, 17, 31, 19, 28],
   cycle [0, 26, 1, 27] * cycle [2, 25, 3, 24] * cycle [4, 15, 7, 13] * cycle [5, 14, 6, 12] * cycle [8, 18] * cycle [9, 19] * cycle [10, 16] * cycle [11, 17] * cycle [20, 30, 22, 28] * cycle [21, 31, 23, 29],
   cycle [0, 9, 2, 11] * cycle [1, 8, 3, 10] * cycle [4, 30, 6, 29] * cycle [5, 31, 7, 28] * cycle [12, 21, 13, 20] * cycle [14, 23, 15, 22] * cycle [16, 26] * cycle [17, 27] * cycle [18, 25] * cycle [19, 24],
   cycle [0, 19, 1, 18] * cycle [2, 17] * cycle [3, 16] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23, 7, 22] * cycle [8, 24, 11, 26, 9, 25, 10, 27] * cycle [12, 31, 15, 29, 13, 30, 14, 28]]


-- TransitiveGroup 32 2780045
private def gens2780045 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 16, 3, 19, 1, 17, 2, 18] * cycle [4, 20, 5, 21] * cycle [6, 23, 7, 22] * cycle [8, 25] * cycle [9, 24] * cycle [10, 27, 11, 26] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 17, 3, 18] * cycle [1, 16, 2, 19] * cycle [4, 23, 7, 21] * cycle [5, 22, 6, 20] * cycle [8, 26, 11, 25, 9, 27, 10, 24] * cycle [12, 30, 14, 29, 13, 31, 15, 28],
   cycle [0, 21, 3, 23, 1, 20, 2, 22] * cycle [4, 17, 6, 18] * cycle [5, 16, 7, 19] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [24, 28, 26, 30, 25, 29, 27, 31],
   cycle [0, 17, 3, 18, 1, 16, 2, 19] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20, 7, 21] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26] * cycle [11, 27] * cycle [12, 29, 15, 31] * cycle [13, 28, 14, 30],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 30] * cycle [5, 31] * cycle [6, 29] * cycle [7, 28] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26],
   cycle [0, 16, 1, 17] * cycle [2, 18] * cycle [3, 19] * cycle [4, 20, 6, 23, 5, 21, 7, 22] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 30, 14, 29] * cycle [13, 31, 15, 28],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 15, 6, 12, 5, 14, 7, 13] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [20, 31, 21, 30] * cycle [22, 29, 23, 28],
   cycle [0, 30, 3, 29, 1, 31, 2, 28] * cycle [4, 10, 7, 9, 5, 11, 6, 8] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 25] * cycle [21, 24] * cycle [22, 27, 23, 26],
   cycle [0, 15, 2, 13, 1, 14, 3, 12] * cycle [4, 25, 5, 24] * cycle [6, 26] * cycle [7, 27] * cycle [8, 22, 9, 23] * cycle [10, 21] * cycle [11, 20] * cycle [16, 31, 19, 29, 17, 30, 18, 28]]


private def partOne : List (List (Equiv.Perm (Fin 32))) :=
  [gens748183,
   gens875550,
   gens968305,
   gens968307,
   gens1067594,
   gens1067597,
   gens1118724,
   gens1698756,
   gens1997510,
   gens1997517,
   gens2028181,
   gens2028188,
   gens2051517,
   gens2231382,
   gens2231385,
   gens2256149,
   gens2370806,
   gens2597064,
   gens2690202,
   gens2780045]

private def model (L : List (Equiv.Perm (Fin 32))) : Subgroup (Equiv.Perm (Fin 32)) :=
  Subgroup.closure {a | a ∈ L}

private def evalVector (n : ℕ) : Fin 2 → Space (Fin 32) :=
  fun i x => if n.testBit (i.val * 32 + x.val) then 1 else 0

private def readEntry (v : Fin 2 → Space (Fin 32)) (n : Fin 64) : ZMod 2 :=
  v ⟨n.val / 32, by omega⟩ ⟨n.val % 32, Nat.mod_lt _ (by decide +kernel)⟩

private theorem rank_of_pivots (D : Blocks) (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i j, readEntry (blockMap D (evalVector (ins i))) (outs j) =
      if i = j then 1 else 0) :
    49 ≤ Module.finrank (ZMod 2) (LinearMap.range (blockMap D)) := by
  let C : LinearMap.range (blockMap D) →ₗ[ZMod 2] (Fin 49 → ZMod 2) :=
    { toFun (v : (blockMap D).range) j := readEntry v.1 (outs j),
      map_add' _ _ := rfl,
      map_smul' _ _ := rfl }
  let v (i : Fin 49) : LinearMap.range (blockMap D) :=
    ⟨blockMap D (evalVector (ins i)), ⟨evalVector (ins i), rfl⟩⟩
  have he : C ∘ v = (Pi.basisFun (ZMod 2) (Fin 49) : Fin 49 → Fin 49 → ZMod 2) := by
    funext i j
    change readEntry (blockMap D (evalVector (ins i))) (outs j) = Pi.basisFun (ZMod 2) _ i j
    rw [h, Pi.basisFun_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  have hC : LinearIndependent (ZMod 2) (C ∘ v) := by
    rw [he]
    exact (Pi.basisFun (ZMod 2) (Fin 49)).linearIndependent
  simpa only [Fintype.card_fin] using (LinearIndependent.of_comp C hC).fintype_card_le_finrank

private theorem difference_mem_model (L : List (Equiv.Perm (Fin 32)))
    (a : Equiv.Perm (Fin 32)) (ha : a ∈ L) : difference a ∈ augmentation (model L) :=
  Submodule.subset_span ⟨a, Subgroup.subset_closure ha, rfl⟩

private def word (L : List (Equiv.Perm (Fin 32))) (w : List ℕ) :
    Equiv.Perm (Fin 32) := (w.map (fun i => L[i]?.getD 1)).prod

private theorem word_mem (L : List (Equiv.Perm (Fin 32))) (w : List ℕ) :
    word L w ∈ model L := by
  apply (model L).list_prod_mem
  simp only [List.mem_map]
  rintro _ ⟨i, _, rfl⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_eq_getElem hi]
    exact Subgroup.subset_closure (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    exact (model L).one_mem

private def wordBlocks (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) : Blocks :=
  fun i j => ((w i j).map (fun a => difference (word L a))).sum

private theorem wordBlocks_mem (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (i j : Fin 2) :
    wordBlocks L w i j ∈ augmentation (model L) := by
  apply (augmentation (model L)).list_sum_mem
  simp only [List.mem_map]
  rintro _ ⟨a, _, rfl⟩
  exact Submodule.subset_span ⟨word L a, word_mem L a, rfl⟩

private theorem witness_of_pivots (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i j, readEntry (blockMap (wordBlocks L w) (evalVector (ins i))) (outs j) =
      if i = j then 1 else 0) : RankWitness (model L) :=
  ⟨wordBlocks L w, wordBlocks_mem L w, rank_of_pivots _ ins outs h⟩
private def cyclicBlocks (a : Equiv.Perm (Fin 32)) : Blocks :=
  fun i j => if i = j then difference a else 0

private theorem cyclic_witness (L : List (Equiv.Perm (Fin 32)))
    (w : List ℕ) (reps : Fin 7 → Fin 32)
    (owner : Fin 32 → Fin 7) (steps : Fin 32 → ℕ)
    (cover : ∀ x : Fin 32, ((word L w) ^ steps x) (reps (owner x)) = x) :
    RankWitness (model L) := by
  let a := word L w
  let B := blockMap (cyclicBlocks a)
  refine ⟨cyclicBlocks a, ?_, ?_⟩
  · intro i j
    unfold cyclicBlocks
    split
    · exact Submodule.subset_span ⟨a, word_mem L w, rfl⟩
    · exact (augmentation (model L)).zero_mem
  have hstep (x : B.ker) (i : Fin 2) (y : Fin 32) :
      x.1 i (a y) = x.1 i y := by
    have he := congrFun (congrFun (LinearMap.mem_ker.mp x.2) i) (a y)
    have hB (u : Fin 2 → Space (Fin 32)) : B u i = difference a (u i) := by
      fin_cases i <;> simp [B, blockMap, cyclicBlocks, LinearMap.pi_apply,
        LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hB] at he
    change x.1 i (a.symm (a y)) - x.1 i (a y) = 0 at he
    rw [a.symm_apply_apply, sub_eq_zero] at he
    exact he.symm
  have hpow (x : B.ker) (i : Fin 2) (n : ℕ) (y : Fin 32) :
      x.1 i ((a ^ n) y) = x.1 i y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  let E : B.ker →ₗ[ZMod 2] (Fin 2 → Fin 7 → ZMod 2) :=
    { toFun (x : B.ker) i j := x.1 i (reps j),
      map_add' _ _ := rfl,
      map_smul' _ _ := rfl }
  have hE : Function.Injective E := by
    intro x y he
    apply Subtype.ext
    funext i j
    have hc := cover j
    change ((a ^ steps j) (reps (owner j))) = j at hc
    calc
      x.1 i j = x.1 i (reps (owner j)) := (congrArg (fun z => x.1 i z) hc.symm).trans (hpow x i _ _)
      _ = y.1 i (reps (owner j)) := congrFun (congrFun he i) (owner j)
      _ = y.1 i j := ((congrArg (fun z => y.1 i z) hc.symm).trans (hpow y i _ _)).symm
  have hK := LinearMap.finrank_le_finrank_of_injective hE
  rw [Module.finrank_pi_fintype] at hK
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hK
  have hr := B.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at hr
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hr
  change 49 ≤ Module.finrank (ZMod 2) B.range
  omega
private abbrev Tables := Fin 2 → Fin 2 → Fin 32 → List (Fin 32)

private def evaluateTable (T : Tables) (n : ℕ) (y : Fin 64) : ZMod 2 :=
  let i : Fin 2 := ⟨y.val / 32, by omega⟩
  let x : Fin 32 := ⟨y.val % 32, Nat.mod_lt _ (by decide +kernel)⟩
  let v := evalVector n
  ((T i 0 x).map (fun z => v 0 z - v 0 x)).sum +
    ((T i 1 x).map (fun z => v 1 z - v 1 x)).sum

private lemma readEntry_eq_table (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (T : Tables)
    (ht : ∀ i j x, ((w i j).map (fun a => (word L a)⁻¹ x)) = T i j x)
    (n : ℕ) (y : Fin 64) :
    readEntry (blockMap (wordBlocks L w) (evalVector n)) y = evaluateTable T n y := by
  let i : Fin 2 := ⟨y.val / 32, by omega⟩
  let x : Fin 32 := ⟨y.val % 32, Nat.mod_lt _ (by decide +kernel)⟩
  let v := evalVector n
  have cell (j : Fin 2) :
      wordBlocks L w i j (v j) x = ((T i j x).map (fun z => v j z - v j x)).sum := by
    let E : (Space (Fin 32) →ₗ[ZMod 2] Space (Fin 32)) →+ ZMod 2 :=
      { toFun := fun f => f (v j) x,
        map_zero' := rfl,
        map_add' := by intros; rfl }
    change E ((w i j).map (fun a => difference (word L a))).sum = _
    rw [map_list_sum, ← ht i j x, List.map_map, List.map_map] <;> rfl
  change blockMap (wordBlocks L w) v i x = _
  simp only [blockMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Fin.sum_univ_two, Pi.add_apply, cell, evaluateTable] <;> rfl

private theorem witness_of_tables (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (T : Tables)
    (ht : ∀ i j x, ((w i j).map (fun a => (word L a)⁻¹ x)) = T i j x)
    (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i j, evaluateTable T (ins i) (outs j) = if i = j then 1 else 0) :
    RankWitness (model L) := by
  apply witness_of_pivots L w ins outs
  intro i j
  simpa only [readEntry_eq_table L w T ht] using h i j

private def rowsOK (T : Tables) (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (i : Fin 49) : Bool :=
  (List.ofFn fun j : Fin 49 =>
    evaluateTable T (ins i) (outs j) == (if i = j then 1 else 0)).all id

private theorem witness_of_rows (L : List (Equiv.Perm (Fin 32)))
    (w : Fin 2 → Fin 2 → List (List ℕ)) (T : Tables)
    (ht : ∀ i j x, ((w i j).map (fun a => (word L a)⁻¹ x)) = T i j x)
    (ins : Fin 49 → ℕ) (outs : Fin 49 → Fin 64)
    (h : ∀ i, rowsOK T ins outs i = true) : RankWitness (model L) := by
  apply witness_of_tables L w T ht ins outs
  intro i j
  let f : Fin 49 → Bool := fun j =>
    evaluateTable T (ins i) (outs j) == (if i = j then 1 else 0)
  have hb := List.all_eq_true.mp (h i) (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  exact beq_iff_eq.mp hb
private theorem c875550 : RankWitness (model gens875550) :=
  cyclic_witness gens875550 [1]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3]
    ![0, 4, 0, 4, 0, 4, 0, 4, 7, 3, 3, 7, 6, 2, 6, 2, 1, 5, 5, 1, 5, 1, 1, 5, 6, 2, 6, 2, 3, 7, 7, 3]
    (by decide +kernel)

private theorem c968307 : RankWitness (model gens968307) :=
  cyclic_witness gens968307 [0]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 0, 0, 1, 1, 3, 3, 2, 2, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 2, 6, 6, 2, 3, 7, 3, 7, 3, 7, 7, 3, 5, 1, 1, 5, 5, 1, 1, 5, 6, 2, 6, 2]
    (by decide +kernel)

private theorem c1067597 : RankWitness (model gens1067597) :=
  cyclic_witness gens1067597 [2]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 3, 3, 2, 2, 3, 3, 0, 0, 3, 3, 1, 1, 2, 2, 1, 1, 0, 0, 2, 2, 1, 1]
    ![0, 4, 0, 4, 0, 4, 0, 4, 7, 3, 3, 7, 6, 2, 2, 6, 1, 5, 5, 1, 5, 1, 5, 1, 6, 2, 6, 2, 3, 7, 7, 3]
    (by decide +kernel)

private theorem c1698756 : RankWitness (model gens1698756) :=
  cyclic_witness gens1698756 [0]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 3, 3, 3, 3, 2, 2, 0, 0, 2, 2, 1, 1, 3, 3, 0, 0, 1, 1, 2, 2, 0, 0]
    ![0, 4, 0, 4, 0, 4, 0, 4, 2, 6, 1, 5, 7, 3, 1, 5, 3, 7, 2, 6, 1, 5, 6, 2, 1, 5, 7, 3, 7, 3, 2, 6]
    (by decide +kernel)

private theorem c1997510 : RankWitness (model gens1997510) :=
  cyclic_witness gens1997510 [3]
    ![0, 4, 8, 12, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 6, 2, 0, 4, 2, 6, 0, 4, 6, 2, 7, 3, 1, 5, 5, 1, 7, 3, 5, 1, 3, 7, 1, 5, 3, 7]
    (by decide +kernel)

private theorem c1997517 : RankWitness (model gens1997517) :=
  cyclic_witness gens1997517 [2]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3]
    ![0, 4, 0, 4, 0, 4, 0, 4, 2, 6, 2, 6, 5, 1, 1, 5, 7, 3, 3, 7, 7, 3, 3, 7, 5, 1, 1, 5, 6, 2, 6, 2]
    (by decide +kernel)

private theorem c2028181 : RankWitness (model gens2028181) :=
  cyclic_witness gens2028181 [0]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3]
    ![0, 4, 0, 4, 0, 4, 0, 4, 2, 6, 6, 2, 5, 1, 5, 1, 3, 7, 3, 7, 3, 7, 7, 3, 1, 5, 5, 1, 6, 2, 2, 6]
    (by decide +kernel)

private theorem c2028188 : RankWitness (model gens2028188) :=
  cyclic_witness gens2028188 [2]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 2, 6, 6, 2, 7, 3, 3, 7, 5, 1, 5, 1, 1, 5, 1, 5, 7, 3, 3, 7, 6, 2, 2, 6]
    (by decide +kernel)

private theorem c2051517 : RankWitness (model gens2051517) :=
  cyclic_witness gens2051517 [0]
    ![0, 2, 8, 10, 0, 0, 0]
    ![0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2]
    ![0, 4, 0, 4, 1, 5, 1, 5, 0, 4, 0, 4, 3, 7, 3, 7, 2, 6, 2, 6, 1, 5, 1, 5, 6, 2, 6, 2, 7, 3, 7, 3]
    (by decide +kernel)

private theorem c2231382 : RankWitness (model gens2231382) :=
  cyclic_witness gens2231382 [1, 8, 7, 1, 1]
    ![0, 4, 8, 12, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0]
    ![0, 4, 6, 2, 0, 4, 2, 6, 0, 4, 6, 2, 0, 4, 6, 2, 3, 7, 5, 1, 1, 5, 7, 3, 1, 5, 7, 3, 7, 3, 5, 1]
    (by decide +kernel)

private theorem c2231385 : RankWitness (model gens2231385) :=
  cyclic_witness gens2231385 [8]
    ![0, 4, 16, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3]
    ![0, 4, 2, 6, 0, 4, 6, 2, 5, 1, 7, 3, 1, 5, 7, 3, 0, 4, 6, 2, 0, 4, 2, 6, 1, 5, 7, 3, 5, 1, 7, 3]
    (by decide +kernel)

private theorem c2256149 : RankWitness (model gens2256149) :=
  cyclic_witness gens2256149 [1, 4]
    ![0, 4, 8, 14, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 1, 1, 1, 0, 0, 3, 3, 3, 3, 3, 3, 2, 2]
    ![0, 4, 5, 1, 0, 4, 6, 2, 0, 4, 5, 1, 6, 2, 0, 4, 2, 6, 1, 5, 7, 3, 7, 3, 1, 5, 2, 6, 7, 3, 7, 3]
    (by decide +kernel)

private theorem c2370806 : RankWitness (model gens2370806) :=
  cyclic_witness gens2370806 [0]
    ![0, 1, 4, 6, 24, 25, 0]
    ![0, 1, 1, 0, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 3, 3, 0, 1, 1, 0, 4, 5, 4, 5, 5, 4, 5, 4]
    ![0, 0, 2, 2, 0, 4, 0, 4, 3, 7, 3, 7, 6, 2, 6, 2, 5, 1, 5, 1, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1]
    (by decide +kernel)

private theorem c2597064 : RankWitness (model gens2597064) :=
  cyclic_witness gens2597064 [2]
    ![0, 1, 2, 3, 4, 6, 0]
    ![0, 1, 2, 3, 4, 4, 5, 5, 4, 4, 5, 5, 2, 3, 0, 1, 1, 0, 3, 2, 4, 4, 5, 5, 5, 5, 4, 4, 2, 3, 0, 1]
    ![0, 0, 0, 0, 0, 4, 0, 4, 3, 7, 3, 7, 1, 1, 1, 1, 2, 2, 2, 2, 6, 2, 6, 2, 1, 5, 1, 5, 3, 3, 3, 3]
    (by decide +kernel)

private theorem c2690202 : RankWitness (model gens2690202) :=
  cyclic_witness gens2690202 [5]
    ![0, 4, 8, 16, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 6, 2, 0, 4, 2, 6, 3, 7, 5, 1, 0, 4, 2, 6, 1, 5, 3, 7, 1, 5, 7, 3, 7, 3, 1, 5]
    (by decide +kernel)

private theorem c2780045 : RankWitness (model gens2780045) :=
  cyclic_witness gens2780045 [1]
    ![0, 1, 4, 5, 8, 12, 0]
    ![0, 1, 1, 0, 2, 3, 3, 2, 4, 4, 4, 4, 5, 5, 5, 5, 1, 0, 0, 1, 3, 2, 3, 2, 4, 4, 4, 4, 5, 5, 5, 5]
    ![0, 0, 2, 2, 0, 0, 2, 2, 0, 4, 6, 2, 0, 4, 2, 6, 1, 1, 3, 3, 3, 3, 1, 1, 7, 3, 1, 5, 7, 3, 1, 5]
    (by decide +kernel)
private def c748183Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[7, 1, 8, 1, 3]], [[6], [5], [2, 5, 2]]], ![[[7], [8, 0, 7, 8, 7, 2, 7], [0, 2, 2, 2, 8]], [[6, 7]]]]
private def c748183Table : Tables :=
  fun i j x => ((![![[![4, 5, 6, 7, 2, 3, 0, 1, 28, 29, 30, 31, 24, 25, 26, 27, 22, 23, 20, 21, 16, 17, 18, 19, 12, 13, 14, 15, 8, 9, 10, 11]], [![29, 28, 31, 30, 9, 8, 11, 10, 5, 4, 7, 6, 18, 19, 16, 17, 12, 13, 14, 15, 24, 25, 26, 27, 20, 21, 22, 23, 3, 2, 1, 0], ![28, 29, 30, 31, 11, 10, 9, 8, 7, 6, 5, 4, 16, 17, 18, 19, 12, 13, 14, 15, 27, 26, 25, 24, 21, 20, 23, 22, 2, 3, 0, 1], ![30, 31, 28, 29, 9, 8, 11, 10, 5, 4, 7, 6, 16, 17, 18, 19, 12, 13, 14, 15, 27, 26, 25, 24, 21, 20, 23, 22, 0, 1, 2, 3]]], ![[![14, 15, 12, 13, 25, 24, 27, 26, 21, 20, 23, 22, 2, 3, 0, 1, 30, 31, 28, 29, 9, 8, 11, 10, 5, 4, 7, 6, 18, 19, 16, 17], ![19, 18, 17, 16, 20, 21, 22, 23, 26, 27, 24, 25, 28, 29, 30, 31, 2, 3, 0, 1, 5, 4, 7, 6, 9, 8, 11, 10, 15, 14, 13, 12], ![18, 19, 16, 17, 20, 21, 22, 23, 25, 24, 27, 26, 31, 30, 29, 28, 2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 11, 10, 15, 14, 13, 12]], [![19, 18, 17, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 2, 3, 0, 1, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c748183TableSpec : ∀ i j x,
    ((c748183Words i j).map (fun a => (word gens748183 a)⁻¹ x)) = c748183Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c748183Ins : Fin 49 → ℕ :=
  ![1158151190258200444, 1164165123764351872, 1240727554380231600, 1226108366075465750, 1235236559395371578, 1230085746090588752, 13546194260999949, 1159644129238666382, 10117718982226818, 1167561502202277950, 1108320703173546, 5982499237413817, 5599061431495797, 4100, 1158151190258192244, 1235236559395387963, 87211591956679122, 1168669822903345812, 10117718981177730, 86682486025688907, 1234375714351244450, 728349253657343, 10891823122817321, 5655214363516995, 87089412744563912, 1238880757020507191, 1168671884470875072, 86676713623221122, 14621318608544646, 87087213738089676, 15031818673093876, 10891823122817325, 1154754648738697015, 1, 1163446498383761789, 1225337853570852212, 81474117468051447, 10524993508479357, 1167543910110552212, 4503599627374596, 1226108297355989014, 4510609030774848, 1238880482142600247, 14619119585289094, 1230611896983355394, 1238881031898414263, 4510334152867840, 4856599330833337, 6335656864063008]
private def c748183Outs : Fin 49 → Fin 64 :=
  ![5, 7, 10, 11, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]
private theorem c748183Row0 : rowsOK c748183Table c748183Ins c748183Outs 0 = true := by decide +kernel
private theorem c748183Row1 : rowsOK c748183Table c748183Ins c748183Outs 1 = true := by decide +kernel
private theorem c748183Row2 : rowsOK c748183Table c748183Ins c748183Outs 2 = true := by decide +kernel
private theorem c748183Row3 : rowsOK c748183Table c748183Ins c748183Outs 3 = true := by decide +kernel
private theorem c748183Row4 : rowsOK c748183Table c748183Ins c748183Outs 4 = true := by decide +kernel
private theorem c748183Row5 : rowsOK c748183Table c748183Ins c748183Outs 5 = true := by decide +kernel
private theorem c748183Row6 : rowsOK c748183Table c748183Ins c748183Outs 6 = true := by decide +kernel
private theorem c748183Row7 : rowsOK c748183Table c748183Ins c748183Outs 7 = true := by decide +kernel
private theorem c748183Row8 : rowsOK c748183Table c748183Ins c748183Outs 8 = true := by decide +kernel
private theorem c748183Row9 : rowsOK c748183Table c748183Ins c748183Outs 9 = true := by decide +kernel
private theorem c748183Row10 : rowsOK c748183Table c748183Ins c748183Outs 10 = true := by decide +kernel
private theorem c748183Row11 : rowsOK c748183Table c748183Ins c748183Outs 11 = true := by decide +kernel
private theorem c748183Row12 : rowsOK c748183Table c748183Ins c748183Outs 12 = true := by decide +kernel
private theorem c748183Row13 : rowsOK c748183Table c748183Ins c748183Outs 13 = true := by decide +kernel
private theorem c748183Row14 : rowsOK c748183Table c748183Ins c748183Outs 14 = true := by decide +kernel
private theorem c748183Row15 : rowsOK c748183Table c748183Ins c748183Outs 15 = true := by decide +kernel
private theorem c748183Row16 : rowsOK c748183Table c748183Ins c748183Outs 16 = true := by decide +kernel
private theorem c748183Row17 : rowsOK c748183Table c748183Ins c748183Outs 17 = true := by decide +kernel
private theorem c748183Row18 : rowsOK c748183Table c748183Ins c748183Outs 18 = true := by decide +kernel
private theorem c748183Row19 : rowsOK c748183Table c748183Ins c748183Outs 19 = true := by decide +kernel
private theorem c748183Row20 : rowsOK c748183Table c748183Ins c748183Outs 20 = true := by decide +kernel
private theorem c748183Row21 : rowsOK c748183Table c748183Ins c748183Outs 21 = true := by decide +kernel
private theorem c748183Row22 : rowsOK c748183Table c748183Ins c748183Outs 22 = true := by decide +kernel
private theorem c748183Row23 : rowsOK c748183Table c748183Ins c748183Outs 23 = true := by decide +kernel
private theorem c748183Row24 : rowsOK c748183Table c748183Ins c748183Outs 24 = true := by decide +kernel
private theorem c748183Row25 : rowsOK c748183Table c748183Ins c748183Outs 25 = true := by decide +kernel
private theorem c748183Row26 : rowsOK c748183Table c748183Ins c748183Outs 26 = true := by decide +kernel
private theorem c748183Row27 : rowsOK c748183Table c748183Ins c748183Outs 27 = true := by decide +kernel
private theorem c748183Row28 : rowsOK c748183Table c748183Ins c748183Outs 28 = true := by decide +kernel
private theorem c748183Row29 : rowsOK c748183Table c748183Ins c748183Outs 29 = true := by decide +kernel
private theorem c748183Row30 : rowsOK c748183Table c748183Ins c748183Outs 30 = true := by decide +kernel
private theorem c748183Row31 : rowsOK c748183Table c748183Ins c748183Outs 31 = true := by decide +kernel
private theorem c748183Row32 : rowsOK c748183Table c748183Ins c748183Outs 32 = true := by decide +kernel
private theorem c748183Row33 : rowsOK c748183Table c748183Ins c748183Outs 33 = true := by decide +kernel
private theorem c748183Row34 : rowsOK c748183Table c748183Ins c748183Outs 34 = true := by decide +kernel
private theorem c748183Row35 : rowsOK c748183Table c748183Ins c748183Outs 35 = true := by decide +kernel
private theorem c748183Row36 : rowsOK c748183Table c748183Ins c748183Outs 36 = true := by decide +kernel
private theorem c748183Row37 : rowsOK c748183Table c748183Ins c748183Outs 37 = true := by decide +kernel
private theorem c748183Row38 : rowsOK c748183Table c748183Ins c748183Outs 38 = true := by decide +kernel
private theorem c748183Row39 : rowsOK c748183Table c748183Ins c748183Outs 39 = true := by decide +kernel
private theorem c748183Row40 : rowsOK c748183Table c748183Ins c748183Outs 40 = true := by decide +kernel
private theorem c748183Row41 : rowsOK c748183Table c748183Ins c748183Outs 41 = true := by decide +kernel
private theorem c748183Row42 : rowsOK c748183Table c748183Ins c748183Outs 42 = true := by decide +kernel
private theorem c748183Row43 : rowsOK c748183Table c748183Ins c748183Outs 43 = true := by decide +kernel
private theorem c748183Row44 : rowsOK c748183Table c748183Ins c748183Outs 44 = true := by decide +kernel
private theorem c748183Row45 : rowsOK c748183Table c748183Ins c748183Outs 45 = true := by decide +kernel
private theorem c748183Row46 : rowsOK c748183Table c748183Ins c748183Outs 46 = true := by decide +kernel
private theorem c748183Row47 : rowsOK c748183Table c748183Ins c748183Outs 47 = true := by decide +kernel
private theorem c748183Row48 : rowsOK c748183Table c748183Ins c748183Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c748183 : RankWitness (model gens748183) := by
  apply witness_of_rows gens748183 c748183Words c748183Table c748183TableSpec c748183Ins c748183Outs
  intro i
  fin_cases i
  · exact c748183Row0
  · exact c748183Row1
  · exact c748183Row2
  · exact c748183Row3
  · exact c748183Row4
  · exact c748183Row5
  · exact c748183Row6
  · exact c748183Row7
  · exact c748183Row8
  · exact c748183Row9
  · exact c748183Row10
  · exact c748183Row11
  · exact c748183Row12
  · exact c748183Row13
  · exact c748183Row14
  · exact c748183Row15
  · exact c748183Row16
  · exact c748183Row17
  · exact c748183Row18
  · exact c748183Row19
  · exact c748183Row20
  · exact c748183Row21
  · exact c748183Row22
  · exact c748183Row23
  · exact c748183Row24
  · exact c748183Row25
  · exact c748183Row26
  · exact c748183Row27
  · exact c748183Row28
  · exact c748183Row29
  · exact c748183Row30
  · exact c748183Row31
  · exact c748183Row32
  · exact c748183Row33
  · exact c748183Row34
  · exact c748183Row35
  · exact c748183Row36
  · exact c748183Row37
  · exact c748183Row38
  · exact c748183Row39
  · exact c748183Row40
  · exact c748183Row41
  · exact c748183Row42
  · exact c748183Row43
  · exact c748183Row44
  · exact c748183Row45
  · exact c748183Row46
  · exact c748183Row47
  · exact c748183Row48

private def c968305Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[], [[0, 7, 5, 6], [3, 1, 5]]], ![[[0, 4, 2, 3, 2]], [[2]]]]
private def c968305Table : Tables :=
  fun i j x => ((![![[], [![12, 13, 15, 14, 19, 18, 17, 16, 20, 21, 23, 22, 0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 30, 31, 29, 28, 27, 26, 25, 24], ![1, 0, 10, 11, 30, 31, 7, 6, 9, 8, 2, 3, 20, 21, 15, 14, 27, 26, 18, 19, 12, 13, 23, 22, 24, 25, 17, 16, 29, 28, 4, 5]]], ![[![2, 3, 9, 8, 6, 7, 30, 31, 11, 10, 0, 1, 22, 23, 12, 13, 19, 18, 26, 27, 15, 14, 21, 20, 17, 16, 24, 25, 5, 4, 29, 28]], [![9, 8, 2, 3, 4, 5, 29, 28, 0, 1, 11, 10, 13, 12, 22, 23, 16, 17, 25, 24, 20, 21, 15, 14, 18, 19, 27, 26, 6, 7, 31, 30]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c968305TableSpec : ∀ i j x,
    ((c968305Words i j).map (fun a => (word gens968305 a)⁻¹ x)) = c968305Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c968305Ins : Fin 49 → ℕ :=
  ![56075093017356, 178138065695236, 107786500354564, 4503599627370496, 4503612512273164, 178120885826052, 107752140616196, 824633721072, 1125899907235840, 2251799814275072, 54975581389316, 2199023256068, 4508001968849163, 4512400015360267, 1515743711709888592, 1586675337121497168, 562949953421312, 281474976710656, 2017894932672413776, 1153202979583557792, 1125968626712576, 2251937253228544, 4503603922338056, 4, 4503603922338048, 549755814032, 64, 549755813904, 4503603922337792, 516, 1, 4503603922338058, 37383395344900, 4096, 37383395353092, 1441434180419518544, 1441434180419780688, 524288, 37383395385860, 20480, 2117632, 37383396434436, 1441434180419387472, 65536, 1441434180402610256, 33619968, 549755814064, 16, 536870928]
private def c968305Outs : Fin 49 → Fin 64 :=
  ![9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private theorem c968305Row0 : rowsOK c968305Table c968305Ins c968305Outs 0 = true := by decide +kernel
private theorem c968305Row1 : rowsOK c968305Table c968305Ins c968305Outs 1 = true := by decide +kernel
private theorem c968305Row2 : rowsOK c968305Table c968305Ins c968305Outs 2 = true := by decide +kernel
private theorem c968305Row3 : rowsOK c968305Table c968305Ins c968305Outs 3 = true := by decide +kernel
private theorem c968305Row4 : rowsOK c968305Table c968305Ins c968305Outs 4 = true := by decide +kernel
private theorem c968305Row5 : rowsOK c968305Table c968305Ins c968305Outs 5 = true := by decide +kernel
private theorem c968305Row6 : rowsOK c968305Table c968305Ins c968305Outs 6 = true := by decide +kernel
private theorem c968305Row7 : rowsOK c968305Table c968305Ins c968305Outs 7 = true := by decide +kernel
private theorem c968305Row8 : rowsOK c968305Table c968305Ins c968305Outs 8 = true := by decide +kernel
private theorem c968305Row9 : rowsOK c968305Table c968305Ins c968305Outs 9 = true := by decide +kernel
private theorem c968305Row10 : rowsOK c968305Table c968305Ins c968305Outs 10 = true := by decide +kernel
private theorem c968305Row11 : rowsOK c968305Table c968305Ins c968305Outs 11 = true := by decide +kernel
private theorem c968305Row12 : rowsOK c968305Table c968305Ins c968305Outs 12 = true := by decide +kernel
private theorem c968305Row13 : rowsOK c968305Table c968305Ins c968305Outs 13 = true := by decide +kernel
private theorem c968305Row14 : rowsOK c968305Table c968305Ins c968305Outs 14 = true := by decide +kernel
private theorem c968305Row15 : rowsOK c968305Table c968305Ins c968305Outs 15 = true := by decide +kernel
private theorem c968305Row16 : rowsOK c968305Table c968305Ins c968305Outs 16 = true := by decide +kernel
private theorem c968305Row17 : rowsOK c968305Table c968305Ins c968305Outs 17 = true := by decide +kernel
private theorem c968305Row18 : rowsOK c968305Table c968305Ins c968305Outs 18 = true := by decide +kernel
private theorem c968305Row19 : rowsOK c968305Table c968305Ins c968305Outs 19 = true := by decide +kernel
private theorem c968305Row20 : rowsOK c968305Table c968305Ins c968305Outs 20 = true := by decide +kernel
private theorem c968305Row21 : rowsOK c968305Table c968305Ins c968305Outs 21 = true := by decide +kernel
private theorem c968305Row22 : rowsOK c968305Table c968305Ins c968305Outs 22 = true := by decide +kernel
private theorem c968305Row23 : rowsOK c968305Table c968305Ins c968305Outs 23 = true := by decide +kernel
private theorem c968305Row24 : rowsOK c968305Table c968305Ins c968305Outs 24 = true := by decide +kernel
private theorem c968305Row25 : rowsOK c968305Table c968305Ins c968305Outs 25 = true := by decide +kernel
private theorem c968305Row26 : rowsOK c968305Table c968305Ins c968305Outs 26 = true := by decide +kernel
private theorem c968305Row27 : rowsOK c968305Table c968305Ins c968305Outs 27 = true := by decide +kernel
private theorem c968305Row28 : rowsOK c968305Table c968305Ins c968305Outs 28 = true := by decide +kernel
private theorem c968305Row29 : rowsOK c968305Table c968305Ins c968305Outs 29 = true := by decide +kernel
private theorem c968305Row30 : rowsOK c968305Table c968305Ins c968305Outs 30 = true := by decide +kernel
private theorem c968305Row31 : rowsOK c968305Table c968305Ins c968305Outs 31 = true := by decide +kernel
private theorem c968305Row32 : rowsOK c968305Table c968305Ins c968305Outs 32 = true := by decide +kernel
private theorem c968305Row33 : rowsOK c968305Table c968305Ins c968305Outs 33 = true := by decide +kernel
private theorem c968305Row34 : rowsOK c968305Table c968305Ins c968305Outs 34 = true := by decide +kernel
private theorem c968305Row35 : rowsOK c968305Table c968305Ins c968305Outs 35 = true := by decide +kernel
private theorem c968305Row36 : rowsOK c968305Table c968305Ins c968305Outs 36 = true := by decide +kernel
private theorem c968305Row37 : rowsOK c968305Table c968305Ins c968305Outs 37 = true := by decide +kernel
private theorem c968305Row38 : rowsOK c968305Table c968305Ins c968305Outs 38 = true := by decide +kernel
private theorem c968305Row39 : rowsOK c968305Table c968305Ins c968305Outs 39 = true := by decide +kernel
private theorem c968305Row40 : rowsOK c968305Table c968305Ins c968305Outs 40 = true := by decide +kernel
private theorem c968305Row41 : rowsOK c968305Table c968305Ins c968305Outs 41 = true := by decide +kernel
private theorem c968305Row42 : rowsOK c968305Table c968305Ins c968305Outs 42 = true := by decide +kernel
private theorem c968305Row43 : rowsOK c968305Table c968305Ins c968305Outs 43 = true := by decide +kernel
private theorem c968305Row44 : rowsOK c968305Table c968305Ins c968305Outs 44 = true := by decide +kernel
private theorem c968305Row45 : rowsOK c968305Table c968305Ins c968305Outs 45 = true := by decide +kernel
private theorem c968305Row46 : rowsOK c968305Table c968305Ins c968305Outs 46 = true := by decide +kernel
private theorem c968305Row47 : rowsOK c968305Table c968305Ins c968305Outs 47 = true := by decide +kernel
private theorem c968305Row48 : rowsOK c968305Table c968305Ins c968305Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c968305 : RankWitness (model gens968305) := by
  apply witness_of_rows gens968305 c968305Words c968305Table c968305TableSpec c968305Ins c968305Outs
  intro i
  fin_cases i
  · exact c968305Row0
  · exact c968305Row1
  · exact c968305Row2
  · exact c968305Row3
  · exact c968305Row4
  · exact c968305Row5
  · exact c968305Row6
  · exact c968305Row7
  · exact c968305Row8
  · exact c968305Row9
  · exact c968305Row10
  · exact c968305Row11
  · exact c968305Row12
  · exact c968305Row13
  · exact c968305Row14
  · exact c968305Row15
  · exact c968305Row16
  · exact c968305Row17
  · exact c968305Row18
  · exact c968305Row19
  · exact c968305Row20
  · exact c968305Row21
  · exact c968305Row22
  · exact c968305Row23
  · exact c968305Row24
  · exact c968305Row25
  · exact c968305Row26
  · exact c968305Row27
  · exact c968305Row28
  · exact c968305Row29
  · exact c968305Row30
  · exact c968305Row31
  · exact c968305Row32
  · exact c968305Row33
  · exact c968305Row34
  · exact c968305Row35
  · exact c968305Row36
  · exact c968305Row37
  · exact c968305Row38
  · exact c968305Row39
  · exact c968305Row40
  · exact c968305Row41
  · exact c968305Row42
  · exact c968305Row43
  · exact c968305Row44
  · exact c968305Row45
  · exact c968305Row46
  · exact c968305Row47
  · exact c968305Row48

private def c1067594Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[2]], [[6]]], ![[[1]], []]]
private def c1067594Table : Tables :=
  fun i j x => ((![![[![23, 22, 18, 19, 16, 17, 21, 20, 13, 12, 24, 25, 9, 8, 30, 31, 4, 5, 3, 2, 6, 7, 1, 0, 11, 10, 28, 29, 26, 27, 15, 14]], [![13, 12, 14, 15, 1, 0, 2, 3, 28, 29, 20, 21, 27, 26, 24, 25, 22, 23, 30, 31, 19, 18, 9, 8, 6, 7, 5, 4, 17, 16, 11, 10]]], ![[![22, 23, 11, 10, 17, 16, 31, 30, 4, 5, 25, 24, 9, 8, 21, 20, 12, 13, 3, 2, 6, 7, 26, 27, 19, 18, 28, 29, 0, 1, 14, 15]], []]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1067594TableSpec : ∀ i j x,
    ((c1067594Words i j).map (fun a => (word gens1067594 a)⁻¹ x)) = c1067594Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1067594Ins : Fin 49 → ℕ :=
  ![8589934592, 4294967296, 17179869184, 34359738368, 3298874621953, 17303556, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 18015498360848385, 18015511245820449, 10133099178887172, 6755399441055744, 4503599627370496, 9007199272044548, 1099851366401, 1099511627776, 292057776128, 584115552256, 141733920768, 77309411328, 18578461199241761, 18296973337559041, 4450661974144, 4398046511104, 18015506950782993, 18015506950853121, 584115553280, 292075077636, 18034198308786176, 18050691322872081, 51541704832, 51540656192, 18015506950848513, 18015506950791441, 10133099178887180, 6755399441055748, 4503616807239744, 9007233631783044, 1099847172097, 1099520016384, 524292, 262152, 18577494563164704, 18295951277948929, 1099511627777, 1099851366403, 74818332409984]
private def c1067594Outs : Fin 49 → Fin 64 :=
  ![4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private theorem c1067594Row0 : rowsOK c1067594Table c1067594Ins c1067594Outs 0 = true := by decide +kernel
private theorem c1067594Row1 : rowsOK c1067594Table c1067594Ins c1067594Outs 1 = true := by decide +kernel
private theorem c1067594Row2 : rowsOK c1067594Table c1067594Ins c1067594Outs 2 = true := by decide +kernel
private theorem c1067594Row3 : rowsOK c1067594Table c1067594Ins c1067594Outs 3 = true := by decide +kernel
private theorem c1067594Row4 : rowsOK c1067594Table c1067594Ins c1067594Outs 4 = true := by decide +kernel
private theorem c1067594Row5 : rowsOK c1067594Table c1067594Ins c1067594Outs 5 = true := by decide +kernel
private theorem c1067594Row6 : rowsOK c1067594Table c1067594Ins c1067594Outs 6 = true := by decide +kernel
private theorem c1067594Row7 : rowsOK c1067594Table c1067594Ins c1067594Outs 7 = true := by decide +kernel
private theorem c1067594Row8 : rowsOK c1067594Table c1067594Ins c1067594Outs 8 = true := by decide +kernel
private theorem c1067594Row9 : rowsOK c1067594Table c1067594Ins c1067594Outs 9 = true := by decide +kernel
private theorem c1067594Row10 : rowsOK c1067594Table c1067594Ins c1067594Outs 10 = true := by decide +kernel
private theorem c1067594Row11 : rowsOK c1067594Table c1067594Ins c1067594Outs 11 = true := by decide +kernel
private theorem c1067594Row12 : rowsOK c1067594Table c1067594Ins c1067594Outs 12 = true := by decide +kernel
private theorem c1067594Row13 : rowsOK c1067594Table c1067594Ins c1067594Outs 13 = true := by decide +kernel
private theorem c1067594Row14 : rowsOK c1067594Table c1067594Ins c1067594Outs 14 = true := by decide +kernel
private theorem c1067594Row15 : rowsOK c1067594Table c1067594Ins c1067594Outs 15 = true := by decide +kernel
private theorem c1067594Row16 : rowsOK c1067594Table c1067594Ins c1067594Outs 16 = true := by decide +kernel
private theorem c1067594Row17 : rowsOK c1067594Table c1067594Ins c1067594Outs 17 = true := by decide +kernel
private theorem c1067594Row18 : rowsOK c1067594Table c1067594Ins c1067594Outs 18 = true := by decide +kernel
private theorem c1067594Row19 : rowsOK c1067594Table c1067594Ins c1067594Outs 19 = true := by decide +kernel
private theorem c1067594Row20 : rowsOK c1067594Table c1067594Ins c1067594Outs 20 = true := by decide +kernel
private theorem c1067594Row21 : rowsOK c1067594Table c1067594Ins c1067594Outs 21 = true := by decide +kernel
private theorem c1067594Row22 : rowsOK c1067594Table c1067594Ins c1067594Outs 22 = true := by decide +kernel
private theorem c1067594Row23 : rowsOK c1067594Table c1067594Ins c1067594Outs 23 = true := by decide +kernel
private theorem c1067594Row24 : rowsOK c1067594Table c1067594Ins c1067594Outs 24 = true := by decide +kernel
private theorem c1067594Row25 : rowsOK c1067594Table c1067594Ins c1067594Outs 25 = true := by decide +kernel
private theorem c1067594Row26 : rowsOK c1067594Table c1067594Ins c1067594Outs 26 = true := by decide +kernel
private theorem c1067594Row27 : rowsOK c1067594Table c1067594Ins c1067594Outs 27 = true := by decide +kernel
private theorem c1067594Row28 : rowsOK c1067594Table c1067594Ins c1067594Outs 28 = true := by decide +kernel
private theorem c1067594Row29 : rowsOK c1067594Table c1067594Ins c1067594Outs 29 = true := by decide +kernel
private theorem c1067594Row30 : rowsOK c1067594Table c1067594Ins c1067594Outs 30 = true := by decide +kernel
private theorem c1067594Row31 : rowsOK c1067594Table c1067594Ins c1067594Outs 31 = true := by decide +kernel
private theorem c1067594Row32 : rowsOK c1067594Table c1067594Ins c1067594Outs 32 = true := by decide +kernel
private theorem c1067594Row33 : rowsOK c1067594Table c1067594Ins c1067594Outs 33 = true := by decide +kernel
private theorem c1067594Row34 : rowsOK c1067594Table c1067594Ins c1067594Outs 34 = true := by decide +kernel
private theorem c1067594Row35 : rowsOK c1067594Table c1067594Ins c1067594Outs 35 = true := by decide +kernel
private theorem c1067594Row36 : rowsOK c1067594Table c1067594Ins c1067594Outs 36 = true := by decide +kernel
private theorem c1067594Row37 : rowsOK c1067594Table c1067594Ins c1067594Outs 37 = true := by decide +kernel
private theorem c1067594Row38 : rowsOK c1067594Table c1067594Ins c1067594Outs 38 = true := by decide +kernel
private theorem c1067594Row39 : rowsOK c1067594Table c1067594Ins c1067594Outs 39 = true := by decide +kernel
private theorem c1067594Row40 : rowsOK c1067594Table c1067594Ins c1067594Outs 40 = true := by decide +kernel
private theorem c1067594Row41 : rowsOK c1067594Table c1067594Ins c1067594Outs 41 = true := by decide +kernel
private theorem c1067594Row42 : rowsOK c1067594Table c1067594Ins c1067594Outs 42 = true := by decide +kernel
private theorem c1067594Row43 : rowsOK c1067594Table c1067594Ins c1067594Outs 43 = true := by decide +kernel
private theorem c1067594Row44 : rowsOK c1067594Table c1067594Ins c1067594Outs 44 = true := by decide +kernel
private theorem c1067594Row45 : rowsOK c1067594Table c1067594Ins c1067594Outs 45 = true := by decide +kernel
private theorem c1067594Row46 : rowsOK c1067594Table c1067594Ins c1067594Outs 46 = true := by decide +kernel
private theorem c1067594Row47 : rowsOK c1067594Table c1067594Ins c1067594Outs 47 = true := by decide +kernel
private theorem c1067594Row48 : rowsOK c1067594Table c1067594Ins c1067594Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1067594 : RankWitness (model gens1067594) := by
  apply witness_of_rows gens1067594 c1067594Words c1067594Table c1067594TableSpec c1067594Ins c1067594Outs
  intro i
  fin_cases i
  · exact c1067594Row0
  · exact c1067594Row1
  · exact c1067594Row2
  · exact c1067594Row3
  · exact c1067594Row4
  · exact c1067594Row5
  · exact c1067594Row6
  · exact c1067594Row7
  · exact c1067594Row8
  · exact c1067594Row9
  · exact c1067594Row10
  · exact c1067594Row11
  · exact c1067594Row12
  · exact c1067594Row13
  · exact c1067594Row14
  · exact c1067594Row15
  · exact c1067594Row16
  · exact c1067594Row17
  · exact c1067594Row18
  · exact c1067594Row19
  · exact c1067594Row20
  · exact c1067594Row21
  · exact c1067594Row22
  · exact c1067594Row23
  · exact c1067594Row24
  · exact c1067594Row25
  · exact c1067594Row26
  · exact c1067594Row27
  · exact c1067594Row28
  · exact c1067594Row29
  · exact c1067594Row30
  · exact c1067594Row31
  · exact c1067594Row32
  · exact c1067594Row33
  · exact c1067594Row34
  · exact c1067594Row35
  · exact c1067594Row36
  · exact c1067594Row37
  · exact c1067594Row38
  · exact c1067594Row39
  · exact c1067594Row40
  · exact c1067594Row41
  · exact c1067594Row42
  · exact c1067594Row43
  · exact c1067594Row44
  · exact c1067594Row45
  · exact c1067594Row46
  · exact c1067594Row47
  · exact c1067594Row48

private def c1118724Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[4]], [[3]]], ![[[8], [5, 0, 0]], [[8]]]]
private def c1118724Table : Tables :=
  fun i j x => ((![![[![7, 6, 4, 5, 3, 2, 1, 0, 31, 30, 28, 29, 24, 25, 26, 27, 21, 20, 22, 23, 17, 16, 19, 18, 12, 13, 15, 14, 10, 11, 8, 9]], [![12, 13, 14, 15, 27, 26, 25, 24, 23, 22, 21, 20, 0, 1, 2, 3, 28, 29, 30, 31, 11, 10, 9, 8, 6, 7, 4, 5, 17, 16, 19, 18]]], ![[![10, 11, 8, 9, 31, 30, 28, 29, 3, 2, 0, 1, 21, 20, 22, 23, 25, 24, 26, 27, 13, 12, 15, 14, 16, 17, 18, 19, 7, 6, 5, 4], ![15, 14, 13, 12, 24, 25, 27, 26, 20, 21, 23, 22, 3, 2, 0, 1, 31, 30, 28, 29, 8, 9, 10, 11, 5, 4, 7, 6, 18, 19, 16, 17]], [![10, 11, 8, 9, 31, 30, 28, 29, 3, 2, 0, 1, 21, 20, 22, 23, 25, 24, 26, 27, 13, 12, 15, 14, 16, 17, 18, 19, 7, 6, 5, 4]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1118724TableSpec : ∀ i j x,
    ((c1118724Words i j).map (fun a => (word gens1118724 a)⁻¹ x)) = c1118724Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1118724Ins : Fin 49 → ℕ :=
  ![288266127526600836, 72184184982229420, 1322184279761563, 288516940765415552, 379533990303945509, 72188587323773324, 330021025835028, 73395301397885859, 19194762965721689, 330021025703940, 4402341478400, 307389422101758621, 72183102651650488, 379551616849724205, 360415110956863788, 91413045687120674, 378783444871108922, 288410185029133319, 378783444871090490, 72469924895078572, 379551616849727789, 379787865850493856, 307391603945144989, 307660036229168001, 379533990639458085, 72184202163278264, 17179869184, 4294967296, 379537301719798692, 72184202163278256, 72184202162098600, 1322179984794266, 91272308198798114, 379551615826321965, 379551616866501421, 288410185297568775, 1642318421002783, 72469924895078828, 72166609977233840, 288410185029132295, 1392548728971930, 73379778334466715, 91413114406597426, 19161210880788105, 91286863846892521, 18191969978590354, 379551891727631149, 1338824069673751, 91413114406597410]
private def c1118724Outs : Fin 49 → Fin 64 :=
  ![1, 5, 7, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private theorem c1118724Row0 : rowsOK c1118724Table c1118724Ins c1118724Outs 0 = true := by decide +kernel
private theorem c1118724Row1 : rowsOK c1118724Table c1118724Ins c1118724Outs 1 = true := by decide +kernel
private theorem c1118724Row2 : rowsOK c1118724Table c1118724Ins c1118724Outs 2 = true := by decide +kernel
private theorem c1118724Row3 : rowsOK c1118724Table c1118724Ins c1118724Outs 3 = true := by decide +kernel
private theorem c1118724Row4 : rowsOK c1118724Table c1118724Ins c1118724Outs 4 = true := by decide +kernel
private theorem c1118724Row5 : rowsOK c1118724Table c1118724Ins c1118724Outs 5 = true := by decide +kernel
private theorem c1118724Row6 : rowsOK c1118724Table c1118724Ins c1118724Outs 6 = true := by decide +kernel
private theorem c1118724Row7 : rowsOK c1118724Table c1118724Ins c1118724Outs 7 = true := by decide +kernel
private theorem c1118724Row8 : rowsOK c1118724Table c1118724Ins c1118724Outs 8 = true := by decide +kernel
private theorem c1118724Row9 : rowsOK c1118724Table c1118724Ins c1118724Outs 9 = true := by decide +kernel
private theorem c1118724Row10 : rowsOK c1118724Table c1118724Ins c1118724Outs 10 = true := by decide +kernel
private theorem c1118724Row11 : rowsOK c1118724Table c1118724Ins c1118724Outs 11 = true := by decide +kernel
private theorem c1118724Row12 : rowsOK c1118724Table c1118724Ins c1118724Outs 12 = true := by decide +kernel
private theorem c1118724Row13 : rowsOK c1118724Table c1118724Ins c1118724Outs 13 = true := by decide +kernel
private theorem c1118724Row14 : rowsOK c1118724Table c1118724Ins c1118724Outs 14 = true := by decide +kernel
private theorem c1118724Row15 : rowsOK c1118724Table c1118724Ins c1118724Outs 15 = true := by decide +kernel
private theorem c1118724Row16 : rowsOK c1118724Table c1118724Ins c1118724Outs 16 = true := by decide +kernel
private theorem c1118724Row17 : rowsOK c1118724Table c1118724Ins c1118724Outs 17 = true := by decide +kernel
private theorem c1118724Row18 : rowsOK c1118724Table c1118724Ins c1118724Outs 18 = true := by decide +kernel
private theorem c1118724Row19 : rowsOK c1118724Table c1118724Ins c1118724Outs 19 = true := by decide +kernel
private theorem c1118724Row20 : rowsOK c1118724Table c1118724Ins c1118724Outs 20 = true := by decide +kernel
private theorem c1118724Row21 : rowsOK c1118724Table c1118724Ins c1118724Outs 21 = true := by decide +kernel
private theorem c1118724Row22 : rowsOK c1118724Table c1118724Ins c1118724Outs 22 = true := by decide +kernel
private theorem c1118724Row23 : rowsOK c1118724Table c1118724Ins c1118724Outs 23 = true := by decide +kernel
private theorem c1118724Row24 : rowsOK c1118724Table c1118724Ins c1118724Outs 24 = true := by decide +kernel
private theorem c1118724Row25 : rowsOK c1118724Table c1118724Ins c1118724Outs 25 = true := by decide +kernel
private theorem c1118724Row26 : rowsOK c1118724Table c1118724Ins c1118724Outs 26 = true := by decide +kernel
private theorem c1118724Row27 : rowsOK c1118724Table c1118724Ins c1118724Outs 27 = true := by decide +kernel
private theorem c1118724Row28 : rowsOK c1118724Table c1118724Ins c1118724Outs 28 = true := by decide +kernel
private theorem c1118724Row29 : rowsOK c1118724Table c1118724Ins c1118724Outs 29 = true := by decide +kernel
private theorem c1118724Row30 : rowsOK c1118724Table c1118724Ins c1118724Outs 30 = true := by decide +kernel
private theorem c1118724Row31 : rowsOK c1118724Table c1118724Ins c1118724Outs 31 = true := by decide +kernel
private theorem c1118724Row32 : rowsOK c1118724Table c1118724Ins c1118724Outs 32 = true := by decide +kernel
private theorem c1118724Row33 : rowsOK c1118724Table c1118724Ins c1118724Outs 33 = true := by decide +kernel
private theorem c1118724Row34 : rowsOK c1118724Table c1118724Ins c1118724Outs 34 = true := by decide +kernel
private theorem c1118724Row35 : rowsOK c1118724Table c1118724Ins c1118724Outs 35 = true := by decide +kernel
private theorem c1118724Row36 : rowsOK c1118724Table c1118724Ins c1118724Outs 36 = true := by decide +kernel
private theorem c1118724Row37 : rowsOK c1118724Table c1118724Ins c1118724Outs 37 = true := by decide +kernel
private theorem c1118724Row38 : rowsOK c1118724Table c1118724Ins c1118724Outs 38 = true := by decide +kernel
private theorem c1118724Row39 : rowsOK c1118724Table c1118724Ins c1118724Outs 39 = true := by decide +kernel
private theorem c1118724Row40 : rowsOK c1118724Table c1118724Ins c1118724Outs 40 = true := by decide +kernel
private theorem c1118724Row41 : rowsOK c1118724Table c1118724Ins c1118724Outs 41 = true := by decide +kernel
private theorem c1118724Row42 : rowsOK c1118724Table c1118724Ins c1118724Outs 42 = true := by decide +kernel
private theorem c1118724Row43 : rowsOK c1118724Table c1118724Ins c1118724Outs 43 = true := by decide +kernel
private theorem c1118724Row44 : rowsOK c1118724Table c1118724Ins c1118724Outs 44 = true := by decide +kernel
private theorem c1118724Row45 : rowsOK c1118724Table c1118724Ins c1118724Outs 45 = true := by decide +kernel
private theorem c1118724Row46 : rowsOK c1118724Table c1118724Ins c1118724Outs 46 = true := by decide +kernel
private theorem c1118724Row47 : rowsOK c1118724Table c1118724Ins c1118724Outs 47 = true := by decide +kernel
private theorem c1118724Row48 : rowsOK c1118724Table c1118724Ins c1118724Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1118724 : RankWitness (model gens1118724) := by
  apply witness_of_rows gens1118724 c1118724Words c1118724Table c1118724TableSpec c1118724Ins c1118724Outs
  intro i
  fin_cases i
  · exact c1118724Row0
  · exact c1118724Row1
  · exact c1118724Row2
  · exact c1118724Row3
  · exact c1118724Row4
  · exact c1118724Row5
  · exact c1118724Row6
  · exact c1118724Row7
  · exact c1118724Row8
  · exact c1118724Row9
  · exact c1118724Row10
  · exact c1118724Row11
  · exact c1118724Row12
  · exact c1118724Row13
  · exact c1118724Row14
  · exact c1118724Row15
  · exact c1118724Row16
  · exact c1118724Row17
  · exact c1118724Row18
  · exact c1118724Row19
  · exact c1118724Row20
  · exact c1118724Row21
  · exact c1118724Row22
  · exact c1118724Row23
  · exact c1118724Row24
  · exact c1118724Row25
  · exact c1118724Row26
  · exact c1118724Row27
  · exact c1118724Row28
  · exact c1118724Row29
  · exact c1118724Row30
  · exact c1118724Row31
  · exact c1118724Row32
  · exact c1118724Row33
  · exact c1118724Row34
  · exact c1118724Row35
  · exact c1118724Row36
  · exact c1118724Row37
  · exact c1118724Row38
  · exact c1118724Row39
  · exact c1118724Row40
  · exact c1118724Row41
  · exact c1118724Row42
  · exact c1118724Row43
  · exact c1118724Row44
  · exact c1118724Row45
  · exact c1118724Row46
  · exact c1118724Row47
  · exact c1118724Row48

set_option maxHeartbeats 2000000 in
theorem block_witnesses : H1 := by
  change ∀ L ∈ partOne, RankWitness (model L)
  simp only [partOne, List.forall_mem_cons]
  exact ⟨c748183, c875550, c968305, c968307, c1067594, c1067597, c1118724, c1698756, c1997510, c1997517, c2028181, c2028188, c2051517, c2231382, c2231385, c2256149, c2370806, c2597064, c2690202, c2780045, by simp⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.block_witnesses
