import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Rank certificates for block 2 of the degree-32 rank-nine models. -/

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

-- TransitiveGroup 32 875546
private def gens875546 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 8, 26, 17] * cycle [1, 9, 27, 16] * cycle [2, 11, 24, 18] * cycle [3, 10, 25, 19] * cycle [4, 21, 13, 31] * cycle [5, 20, 12, 30] * cycle [6, 22, 15, 28] * cycle [7, 23, 14, 29],
   cycle [0, 6, 2, 4] * cycle [1, 7, 3, 5] * cycle [8, 23, 11, 20] * cycle [9, 22, 10, 21] * cycle [12, 26, 14, 24] * cycle [13, 27, 15, 25] * cycle [16, 29, 19, 30] * cycle [17, 28, 18, 31],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 27] * cycle [5, 26] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 9, 22] * cycle [10, 20, 11, 21] * cycle [16, 29, 17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 31, 2, 28] * cycle [1, 30, 3, 29] * cycle [4, 17, 7, 19] * cycle [5, 16, 6, 18] * cycle [8, 15, 10, 12] * cycle [9, 14, 11, 13] * cycle [20, 24, 23, 26] * cycle [21, 25, 22, 27],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 6, 5, 7] * cycle [8, 16] * cycle [9, 17] * cycle [10, 19] * cycle [11, 18] * cycle [12, 14, 13, 15] * cycle [20, 22, 21, 23] * cycle [28, 31, 29, 30],
   cycle [0, 21, 26, 30] * cycle [1, 20, 27, 31] * cycle [2, 22, 24, 29] * cycle [3, 23, 25, 28] * cycle [4, 10, 13, 18] * cycle [5, 11, 12, 19] * cycle [6, 9, 15, 17] * cycle [7, 8, 14, 16],
   cycle [0, 20, 25, 29] * cycle [1, 21, 24, 28] * cycle [2, 23, 27, 30] * cycle [3, 22, 26, 31] * cycle [4, 10, 15, 17] * cycle [5, 11, 14, 16] * cycle [6, 9, 13, 18] * cycle [7, 8, 12, 19],
   cycle [0, 19, 2, 16] * cycle [1, 18, 3, 17] * cycle [4, 20, 6, 23] * cycle [5, 21, 7, 22] * cycle [8, 26, 11, 24] * cycle [9, 27, 10, 25] * cycle [12, 30, 14, 29] * cycle [13, 31, 15, 28],
   cycle [0, 18, 3, 17] * cycle [1, 19, 2, 16] * cycle [4, 28, 6, 30] * cycle [5, 29, 7, 31] * cycle [8, 26, 11, 25] * cycle [9, 27, 10, 24] * cycle [12, 23, 14, 21] * cycle [13, 22, 15, 20]]


-- TransitiveGroup 32 955206
private def gens955206 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 16] * cycle [1, 17] * cycle [2, 19] * cycle [3, 18] * cycle [4, 21, 5, 20] * cycle [6, 22, 7, 23] * cycle [8, 30, 9, 31] * cycle [10, 29, 11, 28] * cycle [12, 26] * cycle [13, 27] * cycle [14, 25] * cycle [15, 24],
   cycle [0, 28, 2, 30, 1, 29, 3, 31] * cycle [4, 24, 7, 26, 5, 25, 6, 27] * cycle [8, 18, 11, 17, 9, 19, 10, 16] * cycle [12, 22, 15, 20, 13, 23, 14, 21],
   cycle [4, 7, 5, 6] * cycle [8, 9] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [16, 18, 17, 19] * cycle [24, 25] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 29, 2, 31, 1, 28, 3, 30] * cycle [4, 26, 7, 25, 5, 27, 6, 24] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [12, 20, 14, 22, 13, 21, 15, 23],
   cycle [0, 17, 3, 19, 1, 16, 2, 18] * cycle [4, 23, 7, 20, 5, 22, 6, 21] * cycle [8, 30, 10, 29, 9, 31, 11, 28] * cycle [12, 25, 15, 26, 13, 24, 14, 27],
   cycle [0, 29, 1, 28] * cycle [2, 31, 3, 30] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 16, 9, 17] * cycle [10, 19, 11, 18] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 12, 3, 15, 1, 13, 2, 14] * cycle [4, 10, 7, 9, 5, 11, 6, 8] * cycle [16, 26, 18, 24, 17, 27, 19, 25] * cycle [20, 28, 22, 30, 21, 29, 23, 31],
   cycle [0, 23, 2, 20, 1, 22, 3, 21] * cycle [4, 18, 6, 17, 5, 19, 7, 16] * cycle [8, 24, 11, 27, 9, 25, 10, 26] * cycle [12, 28, 14, 30, 13, 29, 15, 31],
   cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [16, 21, 17, 20] * cycle [18, 22, 19, 23] * cycle [24, 31, 25, 30] * cycle [26, 28, 27, 29]]


-- TransitiveGroup 32 968309
private def gens968309 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 8, 31] * cycle [1, 5, 9, 30] * cycle [2, 7, 11, 29] * cycle [3, 6, 10, 28] * cycle [12, 19, 20, 24] * cycle [13, 18, 21, 25] * cycle [14, 16, 23, 26] * cycle [15, 17, 22, 27],
   cycle [0, 19, 9, 24] * cycle [1, 18, 8, 25] * cycle [2, 16, 10, 26] * cycle [3, 17, 11, 27] * cycle [4, 20, 31, 13] * cycle [5, 21, 30, 12] * cycle [6, 22, 28, 14] * cycle [7, 23, 29, 15],
   cycle [0, 28, 8, 7] * cycle [1, 29, 9, 6] * cycle [2, 5, 10, 30] * cycle [3, 4, 11, 31] * cycle [12, 27, 20, 16] * cycle [13, 26, 21, 17] * cycle [14, 19, 22, 24] * cycle [15, 18, 23, 25],
   cycle [0, 4, 8, 31] * cycle [1, 5, 9, 30] * cycle [2, 7, 10, 28] * cycle [3, 6, 11, 29] * cycle [12, 19, 21, 25] * cycle [13, 18, 20, 24] * cycle [14, 17, 23, 27] * cycle [15, 16, 22, 26],
   cycle [0, 16] * cycle [1, 17] * cycle [2, 25] * cycle [3, 24] * cycle [4, 15] * cycle [5, 14] * cycle [6, 21] * cycle [7, 20] * cycle [8, 26] * cycle [9, 27] * cycle [10, 19] * cycle [11, 18] * cycle [12, 29] * cycle [13, 28] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 1] * cycle [6, 7] * cycle [8, 9] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [24, 25] * cycle [28, 29],
   cycle [0, 14, 9, 22] * cycle [1, 15, 8, 23] * cycle [2, 12, 10, 21] * cycle [3, 13, 11, 20] * cycle [4, 26, 30, 17] * cycle [5, 27, 31, 16] * cycle [6, 25, 29, 19] * cycle [7, 24, 28, 18],
   cycle [0, 21, 1, 20] * cycle [2, 23, 3, 22] * cycle [4, 19, 5, 18] * cycle [6, 17, 7, 16] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 30, 25, 31] * cycle [26, 28, 27, 29],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 23, 3, 22] * cycle [4, 24] * cycle [5, 25] * cycle [6, 26, 7, 27] * cycle [8, 12] * cycle [9, 13] * cycle [10, 15, 11, 14] * cycle [16, 29, 17, 28] * cycle [18, 30] * cycle [19, 31]]


-- TransitiveGroup 32 968311
private def gens968311 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10, 9, 2, 1, 11, 8, 3] * cycle [4, 7, 30, 28, 5, 6, 31, 29] * cycle [12, 14, 20, 22, 13, 15, 21, 23] * cycle [16, 18, 26, 25, 17, 19, 27, 24],
   cycle [0, 6, 8, 28, 1, 7, 9, 29] * cycle [2, 30, 11, 5, 3, 31, 10, 4] * cycle [12, 27, 20, 16, 13, 26, 21, 17] * cycle [14, 18, 23, 24, 15, 19, 22, 25],
   cycle [0, 19, 8, 25, 1, 18, 9, 24] * cycle [2, 26, 10, 16, 3, 27, 11, 17] * cycle [4, 21, 30, 12, 5, 20, 31, 13] * cycle [6, 14, 29, 22, 7, 15, 28, 23],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 12] * cycle [3, 13] * cycle [4, 16, 5, 17] * cycle [6, 24, 7, 25] * cycle [8, 14] * cycle [9, 15] * cycle [10, 21] * cycle [11, 20] * cycle [18, 28, 19, 29] * cycle [26, 31, 27, 30],
   cycle [0, 27, 8, 17, 1, 26, 9, 16] * cycle [2, 25, 11, 19, 3, 24, 10, 18] * cycle [4, 23, 30, 14, 5, 22, 31, 15] * cycle [6, 20, 28, 12, 7, 21, 29, 13],
   cycle [0, 11, 9, 2, 1, 10, 8, 3] * cycle [4, 7, 31, 28, 5, 6, 30, 29] * cycle [12, 22, 21, 15, 13, 23, 20, 14] * cycle [16, 25, 27, 19, 17, 24, 26, 18],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26, 3, 27] * cycle [4, 12, 5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17, 11, 16] * cycle [20, 30, 21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 17, 9, 26, 1, 16, 8, 27] * cycle [2, 19, 10, 24, 3, 18, 11, 25] * cycle [4, 14, 30, 23, 5, 15, 31, 22] * cycle [6, 12, 28, 20, 7, 13, 29, 21],
   cycle [0, 18, 9, 24, 1, 19, 8, 25] * cycle [2, 26, 10, 17, 3, 27, 11, 16] * cycle [4, 12, 30, 21, 5, 13, 31, 20] * cycle [6, 23, 28, 14, 7, 22, 29, 15]]


-- TransitiveGroup 32 1070784
private def gens1070784 : List (Equiv.Perm (Fin 32)) :=
  [cycle [2, 3] * cycle [8, 9] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [22, 23] * cycle [26, 27] * cycle [30, 31],
   cycle [0, 4, 27, 13] * cycle [1, 5, 26, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 23, 16, 29] * cycle [9, 22, 17, 28] * cycle [10, 31, 19, 20] * cycle [11, 30, 18, 21],
   cycle [0, 18, 1, 19] * cycle [2, 28, 3, 29] * cycle [4, 21, 5, 20] * cycle [6, 9, 7, 8] * cycle [10, 27, 11, 26] * cycle [12, 31, 13, 30] * cycle [14, 17, 15, 16] * cycle [22, 25, 23, 24],
   cycle [0, 9, 26, 17] * cycle [1, 8, 27, 16] * cycle [2, 30, 25, 21] * cycle [3, 31, 24, 20] * cycle [4, 29, 12, 23] * cycle [5, 28, 13, 22] * cycle [6, 10, 15, 19] * cycle [7, 11, 14, 18],
   cycle [0, 11, 1, 10] * cycle [2, 28, 3, 29] * cycle [4, 30, 5, 31] * cycle [6, 9, 7, 8] * cycle [12, 20, 13, 21] * cycle [14, 17, 15, 16] * cycle [18, 26, 19, 27] * cycle [22, 25, 23, 24],
   cycle [0, 19, 27, 10] * cycle [1, 18, 26, 11] * cycle [2, 23, 24, 29] * cycle [3, 22, 25, 28] * cycle [4, 31, 12, 21] * cycle [5, 30, 13, 20] * cycle [6, 8, 15, 17] * cycle [7, 9, 14, 16],
   cycle [0, 21, 26, 31] * cycle [1, 20, 27, 30] * cycle [2, 17, 25, 8] * cycle [3, 16, 24, 9] * cycle [4, 19, 12, 11] * cycle [5, 18, 13, 10] * cycle [6, 22, 15, 29] * cycle [7, 23, 14, 28],
   cycle [0, 31, 26, 20] * cycle [1, 30, 27, 21] * cycle [2, 8, 25, 16] * cycle [3, 9, 24, 17] * cycle [4, 19, 12, 10] * cycle [5, 18, 13, 11] * cycle [6, 23, 15, 29] * cycle [7, 22, 14, 28],
   cycle [0, 1] * cycle [2, 25, 3, 24] * cycle [6, 15, 7, 14] * cycle [8, 17, 9, 16] * cycle [12, 13] * cycle [18, 19] * cycle [20, 21] * cycle [22, 29, 23, 28]]


-- TransitiveGroup 32 1070785
private def gens1070785 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 4, 27, 12, 1, 5, 26, 13] * cycle [2, 14, 24, 6, 3, 15, 25, 7] * cycle [8, 28, 17, 23, 9, 29, 16, 22] * cycle [10, 31, 19, 20, 11, 30, 18, 21],
   cycle [0, 10, 26, 19, 1, 11, 27, 18] * cycle [2, 23, 25, 29, 3, 22, 24, 28] * cycle [4, 20, 12, 31, 5, 21, 13, 30] * cycle [6, 9, 15, 17, 7, 8, 14, 16],
   cycle [0, 9, 27, 17, 1, 8, 26, 16] * cycle [2, 31, 24, 21, 3, 30, 25, 20] * cycle [4, 29, 12, 23, 5, 28, 13, 22] * cycle [6, 10, 15, 18, 7, 11, 14, 19],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 24] * cycle [3, 25] * cycle [8, 17] * cycle [9, 16] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [20, 30] * cycle [21, 31] * cycle [22, 23],
   cycle [0, 17, 26, 8, 1, 16, 27, 9] * cycle [2, 20, 24, 30, 3, 21, 25, 31] * cycle [4, 22, 13, 29, 5, 23, 12, 28] * cycle [6, 19, 15, 11, 7, 18, 14, 10],
   cycle [0, 30, 27, 21, 1, 31, 26, 20] * cycle [2, 17, 25, 8, 3, 16, 24, 9] * cycle [4, 11, 13, 19, 5, 10, 12, 18] * cycle [6, 22, 15, 28, 7, 23, 14, 29],
   cycle [0, 16, 27, 9, 1, 17, 26, 8] * cycle [2, 20, 24, 31, 3, 21, 25, 30] * cycle [4, 28, 13, 23, 5, 29, 12, 22] * cycle [6, 11, 14, 18, 7, 10, 15, 19],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 31] * cycle [9, 30] * cycle [10, 29, 11, 28] * cycle [12, 15] * cycle [13, 14] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23, 19, 22] * cycle [24, 27, 25, 26],
   cycle [0, 3, 27, 25, 1, 2, 26, 24] * cycle [4, 14, 13, 7, 5, 15, 12, 6] * cycle [8, 21, 17, 31, 9, 20, 16, 30] * cycle [10, 23, 18, 28, 11, 22, 19, 29]]


-- TransitiveGroup 32 1118725
private def gens1118725 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 18, 5, 19] * cycle [6, 16, 7, 17] * cycle [8, 15, 9, 14] * cycle [10, 13, 11, 12] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30] * cycle [27, 31],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 7, 5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 14] * cycle [13, 15] * cycle [16, 19, 17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [24, 27, 25, 26] * cycle [28, 31, 29, 30],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 18] * cycle [3, 19] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 28, 13, 29] * cycle [14, 31, 15, 30],
   cycle [0, 29, 1, 28] * cycle [2, 31, 3, 30] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 17, 13, 16] * cycle [14, 18, 15, 19] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 24] * cycle [1, 25] * cycle [2, 26, 3, 27] * cycle [4, 15, 5, 14] * cycle [6, 13] * cycle [7, 12] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16, 11, 17] * cycle [20, 29, 21, 28] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 10, 9, 11] * cycle [12, 15, 13, 14] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 17] * cycle [1, 16] * cycle [2, 18, 3, 19] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20, 7, 21] * cycle [8, 27] * cycle [9, 26] * cycle [10, 24, 11, 25] * cycle [12, 29] * cycle [13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 30, 1, 31] * cycle [2, 29] * cycle [3, 28] * cycle [4, 10, 5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [12, 19, 13, 18] * cycle [14, 16] * cycle [15, 17] * cycle [20, 27, 21, 26] * cycle [22, 25] * cycle [23, 24],
   cycle [0, 4, 1, 5] * cycle [2, 7, 3, 6] * cycle [8, 29, 9, 28] * cycle [10, 30, 11, 31] * cycle [12, 27, 13, 26] * cycle [14, 24, 15, 25] * cycle [16, 22, 17, 23] * cycle [18, 21, 19, 20]]


-- TransitiveGroup 32 1813841
private def gens1813841 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 27] * cycle [1, 26] * cycle [2, 24] * cycle [3, 25] * cycle [4, 13] * cycle [5, 12] * cycle [6, 14] * cycle [7, 15] * cycle [8, 17] * cycle [9, 16] * cycle [10, 19] * cycle [11, 18] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14, 3, 15] * cycle [4, 27, 5, 26] * cycle [6, 25] * cycle [7, 24] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 23, 1, 22] * cycle [2, 21] * cycle [3, 20] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 16, 13, 17] * cycle [14, 19] * cycle [15, 18] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 11, 27, 18, 1, 10, 26, 19] * cycle [2, 9, 25, 16, 3, 8, 24, 17] * cycle [4, 21, 12, 30, 5, 20, 13, 31] * cycle [6, 23, 14, 28, 7, 22, 15, 29],
   cycle [0, 1] * cycle [4, 13, 5, 12] * cycle [6, 14, 7, 15] * cycle [20, 31, 21, 30] * cycle [22, 29, 23, 28] * cycle [26, 27],
   cycle [0, 13, 27, 5, 1, 12, 26, 4] * cycle [2, 14, 24, 7, 3, 15, 25, 6] * cycle [8, 28, 16, 23, 9, 29, 17, 22] * cycle [10, 30, 19, 20, 11, 31, 18, 21],
   cycle [0, 9, 1, 8] * cycle [2, 10, 3, 11] * cycle [4, 23, 5, 22] * cycle [6, 20, 7, 21] * cycle [12, 29, 13, 28] * cycle [14, 30, 15, 31] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25],
   cycle [0, 15, 1, 14] * cycle [2, 13] * cycle [3, 12] * cycle [4, 25] * cycle [5, 24] * cycle [6, 26, 7, 27] * cycle [8, 31] * cycle [9, 30] * cycle [10, 29, 11, 28] * cycle [16, 20] * cycle [17, 21] * cycle [18, 22, 19, 23],
   cycle [0, 3, 1, 2] * cycle [4, 7] * cycle [5, 6] * cycle [8, 19] * cycle [9, 18] * cycle [10, 17] * cycle [11, 16] * cycle [12, 14] * cycle [13, 15] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30] * cycle [24, 26, 25, 27]]


-- TransitiveGroup 32 1997511
private def gens1997511 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 22, 1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 5, 16] * cycle [6, 19] * cycle [7, 18] * cycle [8, 15, 9, 14] * cycle [10, 12] * cycle [11, 13] * cycle [24, 28] * cycle [25, 29] * cycle [26, 31, 27, 30],
   cycle [0, 7, 11, 30] * cycle [1, 6, 10, 31] * cycle [2, 4, 9, 28] * cycle [3, 5, 8, 29] * cycle [12, 16, 22, 24] * cycle [13, 17, 23, 25] * cycle [14, 19, 20, 26] * cycle [15, 18, 21, 27],
   cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 5] * cycle [12, 23, 13, 22] * cycle [14, 21, 15, 20] * cycle [28, 29],
   cycle [0, 18, 1, 19] * cycle [2, 17, 3, 16] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22] * cycle [7, 23] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 31, 13, 30] * cycle [14, 28, 15, 29],
   cycle [0, 31, 10, 6] * cycle [1, 30, 11, 7] * cycle [2, 29, 9, 4] * cycle [3, 28, 8, 5] * cycle [12, 26, 23, 19] * cycle [13, 27, 22, 18] * cycle [14, 25, 20, 16] * cycle [15, 24, 21, 17],
   cycle [0, 18, 11, 26, 1, 19, 10, 27] * cycle [2, 17, 9, 24, 3, 16, 8, 25] * cycle [4, 15, 28, 20, 5, 14, 29, 21] * cycle [6, 13, 31, 22, 7, 12, 30, 23],
   cycle [0, 16, 10, 25, 1, 17, 11, 24] * cycle [2, 19, 8, 27, 3, 18, 9, 26] * cycle [4, 15, 29, 21, 5, 14, 28, 20] * cycle [6, 12, 30, 22, 7, 13, 31, 23],
   cycle [8, 9] * cycle [10, 11] * cycle [12, 22, 13, 23] * cycle [14, 20, 15, 21] * cycle [16, 25, 17, 24] * cycle [18, 26, 19, 27] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 18, 10, 27] * cycle [1, 19, 11, 26] * cycle [2, 17, 9, 24] * cycle [3, 16, 8, 25] * cycle [4, 12, 28, 23] * cycle [5, 13, 29, 22] * cycle [6, 15, 30, 21] * cycle [7, 14, 31, 20]]


-- TransitiveGroup 32 1997520
private def gens1997520 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 6, 1, 7] * cycle [2, 4, 3, 5] * cycle [8, 29] * cycle [9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27] * cycle [15, 26] * cycle [16, 22, 17, 23] * cycle [18, 20, 19, 21],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 10] * cycle [9, 11] * cycle [12, 22, 13, 23] * cycle [14, 20, 15, 21] * cycle [16, 25] * cycle [17, 24] * cycle [18, 27] * cycle [19, 26] * cycle [28, 30, 29, 31],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 11] * cycle [9, 10] * cycle [12, 20] * cycle [13, 21] * cycle [14, 23] * cycle [15, 22] * cycle [16, 19] * cycle [17, 18] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 9, 1, 8] * cycle [2, 10, 3, 11] * cycle [4, 6] * cycle [5, 7] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22] * cycle [15, 23] * cycle [16, 19, 17, 18] * cycle [24, 27, 25, 26] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8] * cycle [3, 9] * cycle [4, 28] * cycle [5, 29] * cycle [6, 31] * cycle [7, 30] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 24, 17, 25] * cycle [18, 27, 19, 26],
   cycle [0, 15, 1, 14] * cycle [2, 12] * cycle [3, 13] * cycle [4, 25] * cycle [5, 24] * cycle [6, 27, 7, 26] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 29, 17, 28] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 13, 10, 23, 1, 12, 11, 22] * cycle [2, 15, 9, 20, 3, 14, 8, 21] * cycle [4, 16, 28, 25, 5, 17, 29, 24] * cycle [6, 18, 30, 27, 7, 19, 31, 26],
   cycle [0, 15] * cycle [1, 14] * cycle [2, 12, 3, 13] * cycle [4, 27, 5, 26] * cycle [6, 24] * cycle [7, 25] * cycle [8, 23, 9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 30] * cycle [17, 31] * cycle [18, 28, 19, 29],
   cycle [0, 17, 1, 16] * cycle [2, 19, 3, 18] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20] * cycle [7, 21] * cycle [8, 27, 9, 26] * cycle [10, 24, 11, 25] * cycle [12, 28] * cycle [13, 29] * cycle [14, 31] * cycle [15, 30]]


-- TransitiveGroup 32 2028182
private def gens2028182 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 20, 2, 22] * cycle [1, 21, 3, 23] * cycle [4, 17, 6, 19] * cycle [5, 16, 7, 18] * cycle [8, 13, 10, 14] * cycle [9, 12, 11, 15] * cycle [24, 30, 26, 29] * cycle [25, 31, 27, 28],
   cycle [0, 24, 3, 27, 1, 25, 2, 26] * cycle [4, 14, 7, 13, 5, 15, 6, 12] * cycle [8, 19, 11, 16, 9, 18, 10, 17] * cycle [20, 30, 23, 28, 21, 31, 22, 29],
   cycle [0, 29, 11, 5] * cycle [1, 28, 10, 4] * cycle [2, 31, 9, 6] * cycle [3, 30, 8, 7] * cycle [12, 27, 22, 19] * cycle [13, 26, 23, 18] * cycle [14, 24, 21, 16] * cycle [15, 25, 20, 17],
   cycle [0, 28, 3, 31, 1, 29, 2, 30] * cycle [4, 9, 7, 10, 5, 8, 6, 11] * cycle [12, 18, 14, 16, 13, 19, 15, 17] * cycle [20, 24, 23, 26, 21, 25, 22, 27],
   cycle [0, 23, 9, 15, 1, 22, 8, 14] * cycle [2, 20, 11, 13, 3, 21, 10, 12] * cycle [4, 19, 30, 24, 5, 18, 31, 25] * cycle [6, 17, 29, 26, 7, 16, 28, 27],
   cycle [0, 22, 3, 20] * cycle [1, 23, 2, 21] * cycle [4, 16, 6, 19] * cycle [5, 17, 7, 18] * cycle [8, 15, 10, 13] * cycle [9, 14, 11, 12] * cycle [24, 30, 26, 28] * cycle [25, 31, 27, 29],
   cycle [0, 5, 8, 30, 1, 4, 9, 31] * cycle [2, 7, 11, 28, 3, 6, 10, 29] * cycle [12, 16, 21, 26, 13, 17, 20, 27] * cycle [14, 19, 23, 24, 15, 18, 22, 25],
   cycle [0, 26, 11, 19] * cycle [1, 27, 10, 18] * cycle [2, 24, 8, 16] * cycle [3, 25, 9, 17] * cycle [4, 21, 28, 15] * cycle [5, 20, 29, 14] * cycle [6, 23, 30, 13] * cycle [7, 22, 31, 12],
   cycle [0, 24, 1, 25] * cycle [2, 27] * cycle [3, 26] * cycle [4, 20, 5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16, 11, 17] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28, 15, 29]]


-- TransitiveGroup 32 2049192
private def gens2049192 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25, 1, 24] * cycle [2, 26, 3, 27] * cycle [4, 14] * cycle [5, 15] * cycle [6, 13] * cycle [7, 12] * cycle [8, 18] * cycle [9, 19] * cycle [10, 16] * cycle [11, 17] * cycle [20, 29, 21, 28] * cycle [22, 31, 23, 30],
   cycle [0, 27, 1, 26] * cycle [2, 24, 3, 25] * cycle [4, 6] * cycle [5, 7] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 14] * cycle [13, 15] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 30, 24, 22, 1, 31, 25, 23] * cycle [2, 28, 26, 20, 3, 29, 27, 21] * cycle [4, 18, 15, 8, 5, 19, 14, 9] * cycle [6, 17, 13, 11, 7, 16, 12, 10],
   cycle [0, 17, 27, 8, 1, 16, 26, 9] * cycle [2, 18, 24, 10, 3, 19, 25, 11] * cycle [4, 21, 13, 30, 5, 20, 12, 31] * cycle [6, 22, 14, 28, 7, 23, 15, 29],
   cycle [0, 24, 1, 25] * cycle [2, 27, 3, 26] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 11, 9, 10] * cycle [16, 18, 17, 19] * cycle [20, 22, 21, 23] * cycle [28, 30, 29, 31],
   cycle [0, 15, 3, 12] * cycle [1, 14, 2, 13] * cycle [4, 27, 6, 25] * cycle [5, 26, 7, 24] * cycle [8, 29, 11, 30] * cycle [9, 28, 10, 31] * cycle [16, 23, 18, 21] * cycle [17, 22, 19, 20],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 10, 3, 11] * cycle [4, 20] * cycle [5, 21] * cycle [6, 22, 7, 23] * cycle [12, 31, 13, 30] * cycle [14, 29] * cycle [15, 28] * cycle [16, 27, 17, 26] * cycle [18, 25] * cycle [19, 24],
   cycle [4, 13, 5, 12] * cycle [6, 15, 7, 14] * cycle [16, 17] * cycle [18, 19] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 21, 3, 23] * cycle [1, 20, 2, 22] * cycle [4, 11, 6, 8] * cycle [5, 10, 7, 9] * cycle [12, 18, 15, 16] * cycle [13, 19, 14, 17] * cycle [24, 28, 26, 31] * cycle [25, 29, 27, 30]]


-- TransitiveGroup 32 2124938
private def gens2124938 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9, 1, 8] * cycle [2, 31] * cycle [3, 30] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [10, 23] * cycle [11, 22] * cycle [16, 26, 17, 27] * cycle [18, 29] * cycle [19, 28] * cycle [20, 25] * cycle [21, 24],
   cycle [0, 27, 1, 26] * cycle [2, 9, 24, 16] * cycle [3, 8, 25, 17] * cycle [4, 13, 5, 12] * cycle [6, 29, 14, 22] * cycle [7, 28, 15, 23] * cycle [18, 19] * cycle [20, 21],
   cycle [0, 28, 20, 6, 1, 29, 21, 7] * cycle [2, 5, 16, 11, 3, 4, 17, 10] * cycle [8, 19, 25, 12, 9, 18, 24, 13] * cycle [14, 27, 23, 31, 15, 26, 22, 30],
   cycle [0, 27, 1, 26] * cycle [2, 25, 3, 24] * cycle [4, 5] * cycle [6, 14, 7, 15] * cycle [8, 9] * cycle [10, 18, 11, 19] * cycle [20, 21] * cycle [22, 23],
   cycle [0, 21, 27, 30] * cycle [1, 20, 26, 31] * cycle [2, 3] * cycle [4, 5] * cycle [6, 29, 14, 23] * cycle [7, 28, 15, 22] * cycle [8, 17] * cycle [9, 16] * cycle [10, 18] * cycle [11, 19] * cycle [12, 13] * cycle [24, 25],
   cycle [0, 6, 26, 14] * cycle [1, 7, 27, 15] * cycle [2, 19, 25, 10] * cycle [3, 18, 24, 11] * cycle [4, 17, 13, 8] * cycle [5, 16, 12, 9] * cycle [20, 28, 30, 22] * cycle [21, 29, 31, 23],
   cycle [0, 19, 26, 11] * cycle [1, 18, 27, 10] * cycle [2, 14, 3, 15] * cycle [4, 20, 13, 31] * cycle [5, 21, 12, 30] * cycle [6, 25, 7, 24] * cycle [8, 28] * cycle [9, 29] * cycle [16, 22] * cycle [17, 23],
   cycle [0, 26, 1, 27] * cycle [2, 25, 3, 24] * cycle [4, 5] * cycle [6, 15, 7, 14] * cycle [8, 9] * cycle [10, 19, 11, 18] * cycle [20, 21] * cycle [28, 29],
   cycle [0, 10, 26, 18] * cycle [1, 11, 27, 19] * cycle [2, 29, 25, 22] * cycle [3, 28, 24, 23] * cycle [4, 30, 12, 20] * cycle [5, 31, 13, 21] * cycle [6, 9, 15, 16] * cycle [7, 8, 14, 17]]


-- TransitiveGroup 32 2231383
private def gens2231383 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 17, 1, 16] * cycle [2, 19] * cycle [3, 18] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23, 7, 22] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26, 11, 27] * cycle [12, 29] * cycle [13, 28] * cycle [14, 30, 15, 31],
   cycle [0, 8, 3, 10, 1, 9, 2, 11] * cycle [4, 12, 7, 14, 5, 13, 6, 15] * cycle [16, 26, 18, 24, 17, 27, 19, 25] * cycle [20, 31, 22, 29, 21, 30, 23, 28],
   cycle [0, 7, 1, 6] * cycle [2, 4] * cycle [3, 5] * cycle [8, 13] * cycle [9, 12] * cycle [10, 14, 11, 15] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21, 19, 20] * cycle [24, 28, 25, 29] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 5, 2, 7] * cycle [1, 4, 3, 6] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 31, 27, 28] * cycle [25, 30, 26, 29],
   cycle [0, 4, 1, 5] * cycle [2, 6, 3, 7] * cycle [8, 12] * cycle [9, 13] * cycle [10, 15] * cycle [11, 14] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21] * cycle [19, 20] * cycle [24, 30] * cycle [25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 5, 2, 6, 1, 4, 3, 7] * cycle [8, 14, 10, 13, 9, 15, 11, 12] * cycle [16, 21, 19, 23, 17, 20, 18, 22] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 27, 2, 24] * cycle [1, 26, 3, 25] * cycle [4, 30, 7, 28] * cycle [5, 31, 6, 29] * cycle [8, 16, 11, 19] * cycle [9, 17, 10, 18] * cycle [12, 20, 14, 22] * cycle [13, 21, 15, 23],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 18, 6, 17] * cycle [5, 19, 7, 16] * cycle [8, 31, 11, 28] * cycle [9, 30, 10, 29] * cycle [12, 25, 15, 27] * cycle [13, 24, 14, 26],
   cycle [0, 27, 3, 25, 1, 26, 2, 24] * cycle [4, 30, 6, 28, 5, 31, 7, 29] * cycle [8, 19, 10, 17, 9, 18, 11, 16] * cycle [12, 22, 15, 20, 13, 23, 14, 21]]


-- TransitiveGroup 32 2231402
private def gens2231402 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 19] * cycle [1, 18] * cycle [2, 16] * cycle [3, 17] * cycle [4, 22] * cycle [5, 23] * cycle [6, 20] * cycle [7, 21] * cycle [8, 27, 9, 26] * cycle [10, 24, 11, 25] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 31] * cycle [5, 30] * cycle [6, 29] * cycle [7, 28] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 20, 13, 21] * cycle [14, 23, 15, 22],
   cycle [0, 6, 2, 5] * cycle [1, 7, 3, 4] * cycle [8, 15, 10, 12] * cycle [9, 14, 11, 13] * cycle [16, 23, 19, 21] * cycle [17, 22, 18, 20] * cycle [24, 30, 26, 29] * cycle [25, 31, 27, 28],
   cycle [0, 20, 3, 22] * cycle [1, 21, 2, 23] * cycle [4, 19, 7, 17] * cycle [5, 18, 6, 16] * cycle [8, 28, 10, 31] * cycle [9, 29, 11, 30] * cycle [12, 27, 15, 25] * cycle [13, 26, 14, 24],
   cycle [0, 4, 1, 5] * cycle [2, 7] * cycle [3, 6] * cycle [8, 14, 9, 15] * cycle [10, 12] * cycle [11, 13] * cycle [16, 23, 17, 22] * cycle [18, 20] * cycle [19, 21] * cycle [24, 29, 25, 28] * cycle [26, 31] * cycle [27, 30],
   cycle [0, 5, 1, 4] * cycle [2, 6] * cycle [3, 7] * cycle [8, 12, 9, 13] * cycle [10, 15] * cycle [11, 14] * cycle [16, 23, 17, 22] * cycle [18, 21] * cycle [19, 20] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 11, 3, 10] * cycle [4, 15] * cycle [5, 14] * cycle [6, 12, 7, 13] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26, 19, 27] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29, 23, 28],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14] * cycle [3, 15] * cycle [4, 9, 5, 8] * cycle [6, 10, 7, 11] * cycle [16, 28, 17, 29] * cycle [18, 30, 19, 31] * cycle [20, 25, 21, 24] * cycle [22, 27, 23, 26],
   cycle [0, 15, 1, 14] * cycle [2, 13] * cycle [3, 12] * cycle [4, 10, 5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [16, 29] * cycle [17, 28] * cycle [18, 31, 19, 30] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27, 23, 26]]


-- TransitiveGroup 32 2259351
private def gens2259351 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 3, 29, 1, 31, 2, 28] * cycle [4, 10, 7, 8, 5, 11, 6, 9] * cycle [12, 16, 14, 19, 13, 17, 15, 18] * cycle [20, 26, 23, 24, 21, 27, 22, 25],
   cycle [0, 17, 2, 18] * cycle [1, 16, 3, 19] * cycle [4, 21, 7, 22] * cycle [5, 20, 6, 23] * cycle [8, 27, 11, 25] * cycle [9, 26, 10, 24] * cycle [12, 28, 15, 31] * cycle [13, 29, 14, 30],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 28, 3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8, 7, 9] * cycle [12, 19] * cycle [13, 18] * cycle [14, 16, 15, 17] * cycle [20, 27] * cycle [21, 26] * cycle [22, 25, 23, 24],
   cycle [0, 9, 3, 11] * cycle [1, 8, 2, 10] * cycle [4, 28, 7, 31] * cycle [5, 29, 6, 30] * cycle [12, 21, 14, 22] * cycle [13, 20, 15, 23] * cycle [16, 27, 18, 25] * cycle [17, 26, 19, 24],
   cycle [2, 3] * cycle [4, 5] * cycle [8, 11] * cycle [9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 18, 17, 19] * cycle [20, 23, 21, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 13, 3, 15, 1, 12, 2, 14] * cycle [4, 24, 6, 26, 5, 25, 7, 27] * cycle [8, 23, 11, 20, 9, 22, 10, 21] * cycle [16, 29, 18, 31, 17, 28, 19, 30],
   cycle [0, 18, 1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 23, 5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 24, 9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 28] * cycle [13, 29] * cycle [14, 31, 15, 30],
   cycle [0, 31, 2, 28] * cycle [1, 30, 3, 29] * cycle [4, 10, 7, 9] * cycle [5, 11, 6, 8] * cycle [12, 18, 14, 17] * cycle [13, 19, 15, 16] * cycle [20, 24, 22, 26] * cycle [21, 25, 23, 27],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 10] * cycle [9, 11] * cycle [12, 15, 13, 14] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23, 21, 22] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31, 29, 30]]


-- TransitiveGroup 32 2370807
private def gens2370807 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9, 26, 17, 1, 8, 27, 16] * cycle [2, 11, 24, 18, 3, 10, 25, 19] * cycle [4, 30] * cycle [5, 31] * cycle [6, 28, 7, 29] * cycle [12, 20] * cycle [13, 21] * cycle [14, 22, 15, 23],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 9] * cycle [3, 8] * cycle [4, 31, 12, 20, 5, 30, 13, 21] * cycle [6, 28, 15, 22, 7, 29, 14, 23] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26] * cycle [19, 27],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 28] * cycle [5, 29] * cycle [6, 31] * cycle [7, 30] * cycle [8, 24, 9, 25] * cycle [10, 27, 11, 26] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20],
   cycle [0, 3, 1, 2] * cycle [10, 11] * cycle [12, 13] * cycle [14, 15] * cycle [16, 17] * cycle [20, 28, 21, 29] * cycle [22, 31, 23, 30] * cycle [24, 27, 25, 26],
   cycle [0, 9, 3, 11, 1, 8, 2, 10] * cycle [4, 28, 15, 20] * cycle [5, 29, 14, 21] * cycle [6, 30, 13, 22] * cycle [7, 31, 12, 23] * cycle [16, 25, 18, 26, 17, 24, 19, 27],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 28, 16, 22] * cycle [9, 29, 17, 23] * cycle [10, 30, 18, 21] * cycle [11, 31, 19, 20],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 7, 5, 6] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [18, 19] * cycle [20, 28] * cycle [21, 29] * cycle [22, 31] * cycle [23, 30],
   cycle [0, 26] * cycle [1, 27] * cycle [2, 24] * cycle [3, 25] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 19, 9, 18] * cycle [10, 17, 11, 16] * cycle [20, 21] * cycle [28, 29],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 13, 5, 12] * cycle [6, 14, 7, 15] * cycle [10, 11] * cycle [18, 19] * cycle [20, 22, 21, 23] * cycle [24, 26] * cycle [25, 27] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2597067
private def gens2597067 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 1] * cycle [4, 22, 5, 23] * cycle [6, 21, 7, 20] * cycle [8, 11] * cycle [9, 10] * cycle [12, 30] * cycle [13, 31] * cycle [14, 29] * cycle [15, 28] * cycle [16, 17] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 12, 1, 13] * cycle [2, 14, 3, 15] * cycle [4, 10, 7, 8, 5, 11, 6, 9] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30] * cycle [19, 31] * cycle [20, 24, 22, 26, 21, 25, 23, 27],
   cycle [0, 4, 16, 21, 1, 5, 17, 20] * cycle [2, 6, 19, 23, 3, 7, 18, 22] * cycle [8, 31, 25, 13] * cycle [9, 30, 24, 12] * cycle [10, 29, 27, 14] * cycle [11, 28, 26, 15],
   cycle [0, 23, 19, 6] * cycle [1, 22, 18, 7] * cycle [2, 20, 16, 4] * cycle [3, 21, 17, 5] * cycle [8, 14, 26, 29, 9, 15, 27, 28] * cycle [10, 12, 24, 31, 11, 13, 25, 30],
   cycle [0, 26, 18, 9, 1, 27, 19, 8] * cycle [2, 24, 17, 11, 3, 25, 16, 10] * cycle [4, 15, 23, 30, 5, 14, 22, 31] * cycle [6, 12, 21, 28, 7, 13, 20, 29],
   cycle [0, 1] * cycle [4, 20, 6, 23, 5, 21, 7, 22] * cycle [8, 11, 9, 10] * cycle [12, 29, 15, 30, 13, 28, 14, 31] * cycle [16, 18] * cycle [17, 19] * cycle [24, 25] * cycle [26, 27],
   cycle [0, 17, 3, 18, 1, 16, 2, 19] * cycle [4, 20, 6, 22, 5, 21, 7, 23] * cycle [8, 10] * cycle [9, 11] * cycle [12, 13] * cycle [14, 15] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 20, 19, 7] * cycle [1, 21, 18, 6] * cycle [2, 23, 17, 5] * cycle [3, 22, 16, 4] * cycle [8, 15, 26, 30, 9, 14, 27, 31] * cycle [10, 13, 25, 28, 11, 12, 24, 29],
   cycle [0, 29] * cycle [1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 27, 5, 26] * cycle [6, 24, 7, 25] * cycle [8, 23] * cycle [9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [12, 19, 13, 18] * cycle [14, 17, 15, 16]]


-- TransitiveGroup 32 2690203
private def gens2690203 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 2, 20] * cycle [1, 22, 3, 21] * cycle [4, 18, 5, 19] * cycle [6, 16] * cycle [7, 17] * cycle [8, 13, 9, 12] * cycle [10, 15] * cycle [11, 14] * cycle [24, 31, 26, 28] * cycle [25, 30, 27, 29],
   cycle [0, 16, 3, 19, 1, 17, 2, 18] * cycle [4, 22, 6, 20, 5, 23, 7, 21] * cycle [8, 24, 10, 27, 9, 25, 11, 26] * cycle [12, 30, 15, 28, 13, 31, 14, 29],
   cycle [0, 19, 2, 17] * cycle [1, 18, 3, 16] * cycle [4, 23, 6, 21] * cycle [5, 22, 7, 20] * cycle [8, 25, 11, 26] * cycle [9, 24, 10, 27] * cycle [12, 28, 15, 30] * cycle [13, 29, 14, 31],
   cycle [0, 13, 3, 14, 1, 12, 2, 15] * cycle [4, 25, 5, 24] * cycle [6, 27, 7, 26] * cycle [8, 20, 10, 23, 9, 21, 11, 22] * cycle [16, 29, 17, 28] * cycle [18, 30, 19, 31],
   cycle [0, 11] * cycle [1, 10] * cycle [2, 8, 3, 9] * cycle [4, 31, 5, 30] * cycle [6, 28] * cycle [7, 29] * cycle [12, 20, 15, 22] * cycle [13, 21, 14, 23] * cycle [16, 24, 18, 26] * cycle [17, 25, 19, 27],
   cycle [0, 23] * cycle [1, 22] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 7, 18, 5, 16, 6, 19] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [24, 28, 27, 30, 25, 29, 26, 31],
   cycle [0, 23, 3, 21, 1, 22, 2, 20] * cycle [4, 17, 6, 19, 5, 16, 7, 18] * cycle [8, 15, 10, 12, 9, 14, 11, 13] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 13, 5, 12] * cycle [6, 15, 7, 14] * cycle [8, 18, 9, 19] * cycle [10, 16, 11, 17] * cycle [20, 30, 21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 11, 2, 9] * cycle [1, 10, 3, 8] * cycle [4, 31, 7, 28] * cycle [5, 30, 6, 29] * cycle [12, 22, 15, 20] * cycle [13, 23, 14, 21] * cycle [16, 26, 19, 25] * cycle [17, 27, 18, 24]]



private def partTwo : List (List (Equiv.Perm (Fin 32))) :=
  [gens875546,
   gens955206,
   gens968309,
   gens968311,
   gens1070784,
   gens1070785,
   gens1118725,
   gens1813841,
   gens1997511,
   gens1997520,
   gens2028182,
   gens2049192,
   gens2124938,
   gens2231383,
   gens2231402,
   gens2259351,
   gens2370807,
   gens2597067,
   gens2690203]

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
private theorem c955206 : RankWitness (model gens955206) :=
  cyclic_witness gens955206 [1]
    ![0, 4, 8, 12, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1, 0, 0, 0, 0]
    ![0, 4, 2, 6, 0, 4, 6, 2, 0, 4, 6, 2, 0, 4, 6, 2, 7, 3, 1, 5, 3, 7, 1, 5, 1, 5, 3, 7, 1, 5, 3, 7]
    (by decide +kernel)

private theorem c968311 : RankWitness (model gens968311) :=
  cyclic_witness gens968311 [0]
    ![0, 4, 12, 16, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1]
    ![0, 4, 3, 7, 0, 4, 5, 1, 6, 2, 1, 5, 0, 4, 1, 5, 0, 4, 1, 5, 2, 6, 3, 7, 7, 3, 2, 6, 3, 7, 2, 6]
    (by decide +kernel)

private theorem c1070785 : RankWitness (model gens1070785) :=
  cyclic_witness gens1070785 [0]
    ![0, 2, 8, 10, 0, 0, 0]
    ![0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3]
    ![0, 4, 0, 4, 1, 5, 3, 7, 0, 4, 0, 4, 3, 7, 1, 5, 6, 2, 6, 2, 3, 7, 7, 3, 2, 6, 6, 2, 1, 5, 5, 1]
    (by decide +kernel)

private theorem c1813841 : RankWitness (model gens1813841) :=
  cyclic_witness gens1813841 [3]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 5, 1, 5, 1, 2, 6, 2, 6, 3, 7, 3, 7, 5, 1, 5, 1, 6, 2, 6, 2, 3, 7, 3, 7]
    (by decide +kernel)

private theorem c1997511 : RankWitness (model gens1997511) :=
  cyclic_witness gens1997511 [5]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 6, 2, 5, 1, 5, 1, 5, 1, 1, 5, 3, 7, 3, 7, 3, 7, 3, 7, 2, 6, 6, 2]
    (by decide +kernel)

private theorem c1997520 : RankWitness (model gens1997520) :=
  cyclic_witness gens1997520 [6]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 2, 6, 5, 1, 5, 1, 1, 5, 1, 5, 3, 7, 7, 3, 7, 3, 7, 3, 2, 6, 2, 6]
    (by decide +kernel)

private theorem c2028182 : RankWitness (model gens2028182) :=
  cyclic_witness gens2028182 [1]
    ![0, 4, 8, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 6, 2, 0, 4, 6, 2, 7, 3, 1, 5, 3, 7, 5, 1, 0, 4, 6, 2, 1, 5, 7, 3, 3, 7, 1, 5]
    (by decide +kernel)

private theorem c2049192 : RankWitness (model gens2049192) :=
  cyclic_witness gens2049192 [2]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 2, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]
    ![0, 4, 0, 4, 0, 4, 0, 4, 3, 7, 7, 3, 6, 2, 6, 2, 5, 1, 1, 5, 3, 7, 3, 7, 2, 6, 2, 6, 1, 5, 1, 5]
    (by decide +kernel)

private theorem c2124938 : RankWitness (model gens2124938) :=
  cyclic_witness gens2124938 [2]
    ![0, 2, 8, 14, 0, 0, 0]
    ![0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1, 2, 2, 3, 3, 1, 1, 2, 2, 0, 0, 3, 3, 2, 2, 3, 3, 0, 0, 3, 3]
    ![0, 4, 0, 4, 5, 1, 3, 7, 0, 4, 7, 3, 3, 7, 0, 4, 2, 6, 5, 1, 2, 6, 6, 2, 6, 2, 5, 1, 1, 5, 7, 3]
    (by decide +kernel)

private theorem c2231383 : RankWitness (model gens2231383) :=
  cyclic_witness gens2231383 [1]
    ![0, 4, 16, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 6, 2, 1, 5, 3, 7, 1, 5, 3, 7, 0, 4, 2, 6, 0, 4, 2, 6, 3, 7, 1, 5, 7, 3, 5, 1]
    (by decide +kernel)

private theorem c2231402 : RankWitness (model gens2231402) :=
  cyclic_witness gens2231402 [5, 2, 7]
    ![0, 4, 16, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]
    ![0, 4, 2, 6, 0, 4, 2, 6, 7, 3, 5, 1, 5, 1, 3, 7, 0, 4, 2, 6, 0, 4, 2, 6, 1, 5, 3, 7, 7, 3, 1, 5]
    (by decide +kernel)

private theorem c2259351 : RankWitness (model gens2259351) :=
  cyclic_witness gens2259351 [0]
    ![0, 4, 12, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0]
    ![0, 4, 6, 2, 0, 4, 6, 2, 3, 7, 1, 5, 0, 4, 2, 6, 1, 5, 7, 3, 0, 4, 6, 2, 3, 7, 1, 5, 7, 3, 1, 5]
    (by decide +kernel)

private theorem c2370807 : RankWitness (model gens2370807) :=
  cyclic_witness gens2370807 [4]
    ![0, 4, 5, 6, 7, 16, 0]
    ![0, 0, 0, 0, 1, 2, 3, 4, 0, 0, 0, 0, 4, 3, 2, 1, 5, 5, 5, 5, 1, 2, 3, 4, 5, 5, 5, 5, 1, 2, 3, 4]
    ![0, 4, 6, 2, 0, 0, 0, 0, 5, 1, 7, 3, 2, 2, 2, 2, 0, 4, 2, 6, 3, 3, 3, 3, 5, 1, 3, 7, 1, 1, 1, 1]
    (by decide +kernel)

private theorem c2597067 : RankWitness (model gens2597067) :=
  cyclic_witness gens2597067 [2]
    ![0, 2, 8, 9, 10, 11, 0]
    ![0, 0, 1, 1, 0, 0, 1, 1, 2, 3, 4, 5, 3, 2, 4, 5, 0, 0, 1, 1, 0, 0, 1, 1, 3, 2, 5, 4, 5, 4, 3, 2]
    ![0, 4, 0, 4, 1, 5, 1, 5, 0, 0, 0, 0, 3, 3, 3, 3, 2, 6, 6, 2, 7, 3, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1]
    (by decide +kernel)

private theorem c2690203 : RankWitness (model gens2690203) :=
  cyclic_witness gens2690203 [1]
    ![0, 4, 8, 12, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 2, 6, 0, 4, 2, 6, 0, 4, 6, 2, 1, 5, 7, 3, 3, 7, 1, 5, 1, 5, 7, 3, 3, 7, 1, 5]
    (by decide +kernel)

private def c875546Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[8, 8, 1, 8, 8, 2, 3], [2], [8, 0]], []], ![[], [[8, 8, 1, 8, 8, 2], [7, 5, 6, 7, 1, 6, 2], [7, 1, 7, 0, 0]]]]
private def c875546Table : Tables :=
  fun i j x => ((![![[![23, 22, 21, 20, 8, 9, 10, 11, 14, 15, 12, 13, 17, 16, 19, 18, 7, 6, 5, 4, 27, 26, 25, 24, 30, 31, 28, 29, 2, 3, 0, 1], ![13, 12, 14, 15, 27, 26, 24, 25, 22, 23, 21, 20, 1, 0, 2, 3, 28, 29, 31, 30, 10, 11, 9, 8, 6, 7, 5, 4, 17, 16, 18, 19], ![26, 27, 25, 24, 12, 13, 15, 14, 10, 11, 9, 8, 4, 5, 7, 6, 18, 19, 17, 16, 22, 23, 21, 20, 3, 2, 0, 1, 31, 30, 28, 29]], []], ![[], [![26, 27, 25, 24, 15, 14, 12, 13, 11, 10, 8, 9, 7, 6, 4, 5, 19, 18, 16, 17, 21, 20, 22, 23, 3, 2, 0, 1, 28, 29, 31, 30], ![22, 23, 20, 21, 10, 11, 8, 9, 6, 7, 4, 5, 19, 18, 17, 16, 15, 14, 13, 12, 3, 2, 1, 0, 31, 30, 29, 28, 26, 27, 24, 25], ![5, 4, 7, 6, 2, 3, 0, 1, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 28, 29, 10, 11, 8, 9, 15, 14, 13, 12, 16, 17, 18, 19]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c875546TableSpec : ∀ i j x,
    ((c875546Words i j).map (fun a => (word gens875546 a)⁻¹ x)) = c875546Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c875546Ins : Fin 49 → ℕ :=
  ![8390912, 4195840, 1049856, 2099712, 1053952, 2107904, 8407296, 4228608, 4490785, 8931602, 14604983, 15590779, 9439232, 6292480, 5243136, 10486272, 13160274, 12898209, 16707735, 16642155, 4490917, 8931674, 14604950, 15590761, 86815913415802880, 63063588922720256, 58559989295349760, 18014398509481984, 36028797018963968, 136341765421531136, 63063863800627200, 18014467228958720, 36028934457917440, 4653305007439872, 9082051944775680, 49577258469294080, 31544447435014144, 40541192739356672, 27025995810734080, 45050289924866048, 100311319135125504, 40541227099095040, 27026012990603264, 100311314840158208, 113825425142054912, 9475904740786176, 5160583594770432, 32767735725293568, 111740854175006720]
private def c875546Outs : Fin 49 → Fin 64 :=
  ![8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private theorem c875546Row0 : rowsOK c875546Table c875546Ins c875546Outs 0 = true := by decide +kernel
private theorem c875546Row1 : rowsOK c875546Table c875546Ins c875546Outs 1 = true := by decide +kernel
private theorem c875546Row2 : rowsOK c875546Table c875546Ins c875546Outs 2 = true := by decide +kernel
private theorem c875546Row3 : rowsOK c875546Table c875546Ins c875546Outs 3 = true := by decide +kernel
private theorem c875546Row4 : rowsOK c875546Table c875546Ins c875546Outs 4 = true := by decide +kernel
private theorem c875546Row5 : rowsOK c875546Table c875546Ins c875546Outs 5 = true := by decide +kernel
private theorem c875546Row6 : rowsOK c875546Table c875546Ins c875546Outs 6 = true := by decide +kernel
private theorem c875546Row7 : rowsOK c875546Table c875546Ins c875546Outs 7 = true := by decide +kernel
private theorem c875546Row8 : rowsOK c875546Table c875546Ins c875546Outs 8 = true := by decide +kernel
private theorem c875546Row9 : rowsOK c875546Table c875546Ins c875546Outs 9 = true := by decide +kernel
private theorem c875546Row10 : rowsOK c875546Table c875546Ins c875546Outs 10 = true := by decide +kernel
private theorem c875546Row11 : rowsOK c875546Table c875546Ins c875546Outs 11 = true := by decide +kernel
private theorem c875546Row12 : rowsOK c875546Table c875546Ins c875546Outs 12 = true := by decide +kernel
private theorem c875546Row13 : rowsOK c875546Table c875546Ins c875546Outs 13 = true := by decide +kernel
private theorem c875546Row14 : rowsOK c875546Table c875546Ins c875546Outs 14 = true := by decide +kernel
private theorem c875546Row15 : rowsOK c875546Table c875546Ins c875546Outs 15 = true := by decide +kernel
private theorem c875546Row16 : rowsOK c875546Table c875546Ins c875546Outs 16 = true := by decide +kernel
private theorem c875546Row17 : rowsOK c875546Table c875546Ins c875546Outs 17 = true := by decide +kernel
private theorem c875546Row18 : rowsOK c875546Table c875546Ins c875546Outs 18 = true := by decide +kernel
private theorem c875546Row19 : rowsOK c875546Table c875546Ins c875546Outs 19 = true := by decide +kernel
private theorem c875546Row20 : rowsOK c875546Table c875546Ins c875546Outs 20 = true := by decide +kernel
private theorem c875546Row21 : rowsOK c875546Table c875546Ins c875546Outs 21 = true := by decide +kernel
private theorem c875546Row22 : rowsOK c875546Table c875546Ins c875546Outs 22 = true := by decide +kernel
private theorem c875546Row23 : rowsOK c875546Table c875546Ins c875546Outs 23 = true := by decide +kernel
private theorem c875546Row24 : rowsOK c875546Table c875546Ins c875546Outs 24 = true := by decide +kernel
private theorem c875546Row25 : rowsOK c875546Table c875546Ins c875546Outs 25 = true := by decide +kernel
private theorem c875546Row26 : rowsOK c875546Table c875546Ins c875546Outs 26 = true := by decide +kernel
private theorem c875546Row27 : rowsOK c875546Table c875546Ins c875546Outs 27 = true := by decide +kernel
private theorem c875546Row28 : rowsOK c875546Table c875546Ins c875546Outs 28 = true := by decide +kernel
private theorem c875546Row29 : rowsOK c875546Table c875546Ins c875546Outs 29 = true := by decide +kernel
private theorem c875546Row30 : rowsOK c875546Table c875546Ins c875546Outs 30 = true := by decide +kernel
private theorem c875546Row31 : rowsOK c875546Table c875546Ins c875546Outs 31 = true := by decide +kernel
private theorem c875546Row32 : rowsOK c875546Table c875546Ins c875546Outs 32 = true := by decide +kernel
private theorem c875546Row33 : rowsOK c875546Table c875546Ins c875546Outs 33 = true := by decide +kernel
private theorem c875546Row34 : rowsOK c875546Table c875546Ins c875546Outs 34 = true := by decide +kernel
private theorem c875546Row35 : rowsOK c875546Table c875546Ins c875546Outs 35 = true := by decide +kernel
private theorem c875546Row36 : rowsOK c875546Table c875546Ins c875546Outs 36 = true := by decide +kernel
private theorem c875546Row37 : rowsOK c875546Table c875546Ins c875546Outs 37 = true := by decide +kernel
private theorem c875546Row38 : rowsOK c875546Table c875546Ins c875546Outs 38 = true := by decide +kernel
private theorem c875546Row39 : rowsOK c875546Table c875546Ins c875546Outs 39 = true := by decide +kernel
private theorem c875546Row40 : rowsOK c875546Table c875546Ins c875546Outs 40 = true := by decide +kernel
private theorem c875546Row41 : rowsOK c875546Table c875546Ins c875546Outs 41 = true := by decide +kernel
private theorem c875546Row42 : rowsOK c875546Table c875546Ins c875546Outs 42 = true := by decide +kernel
private theorem c875546Row43 : rowsOK c875546Table c875546Ins c875546Outs 43 = true := by decide +kernel
private theorem c875546Row44 : rowsOK c875546Table c875546Ins c875546Outs 44 = true := by decide +kernel
private theorem c875546Row45 : rowsOK c875546Table c875546Ins c875546Outs 45 = true := by decide +kernel
private theorem c875546Row46 : rowsOK c875546Table c875546Ins c875546Outs 46 = true := by decide +kernel
private theorem c875546Row47 : rowsOK c875546Table c875546Ins c875546Outs 47 = true := by decide +kernel
private theorem c875546Row48 : rowsOK c875546Table c875546Ins c875546Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c875546 : RankWitness (model gens875546) := by
  apply witness_of_rows gens875546 c875546Words c875546Table c875546TableSpec c875546Ins c875546Outs
  intro i
  fin_cases i
  · exact c875546Row0
  · exact c875546Row1
  · exact c875546Row2
  · exact c875546Row3
  · exact c875546Row4
  · exact c875546Row5
  · exact c875546Row6
  · exact c875546Row7
  · exact c875546Row8
  · exact c875546Row9
  · exact c875546Row10
  · exact c875546Row11
  · exact c875546Row12
  · exact c875546Row13
  · exact c875546Row14
  · exact c875546Row15
  · exact c875546Row16
  · exact c875546Row17
  · exact c875546Row18
  · exact c875546Row19
  · exact c875546Row20
  · exact c875546Row21
  · exact c875546Row22
  · exact c875546Row23
  · exact c875546Row24
  · exact c875546Row25
  · exact c875546Row26
  · exact c875546Row27
  · exact c875546Row28
  · exact c875546Row29
  · exact c875546Row30
  · exact c875546Row31
  · exact c875546Row32
  · exact c875546Row33
  · exact c875546Row34
  · exact c875546Row35
  · exact c875546Row36
  · exact c875546Row37
  · exact c875546Row38
  · exact c875546Row39
  · exact c875546Row40
  · exact c875546Row41
  · exact c875546Row42
  · exact c875546Row43
  · exact c875546Row44
  · exact c875546Row45
  · exact c875546Row46
  · exact c875546Row47
  · exact c875546Row48

private def c968309Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[3]], []], ![[[1]], [[0, 4]]]]
private def c968309Table : Tables :=
  fun i j x => ((![![[![31, 30, 28, 29, 0, 1, 3, 2, 4, 5, 7, 6, 25, 24, 27, 26, 15, 14, 13, 12, 18, 19, 16, 17, 20, 21, 22, 23, 10, 11, 9, 8]], []], ![[![24, 25, 26, 27, 13, 12, 14, 15, 18, 19, 16, 17, 30, 31, 28, 29, 2, 3, 1, 0, 4, 5, 6, 7, 9, 8, 10, 11, 22, 23, 21, 20]], [![22, 23, 12, 13, 16, 17, 24, 25, 15, 14, 21, 20, 3, 2, 8, 9, 5, 4, 28, 29, 10, 11, 1, 0, 7, 6, 30, 31, 19, 18, 27, 26]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c968309TableSpec : ∀ i j x,
    ((c968309Words i j).map (fun a => (word gens968309 a)⁻¹ x)) = c968309Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c968309Ins : Fin 49 → ℕ :=
  ![72130451017930405, 299170241970188, 76924459153987221, 72429882142983240, 72130711561224192, 17712445136904, 281715494883336, 72413033756668583, 19932943782021, 285873023287312, 76634379908202512, 299724309528716, 72430165644379144, 2610245234885781, 5702966068302387, 2623542386524301, 73482944952098403, 76922809886512277, 72132085950742784, 72580992173188, 17626545782784, 17695265259528, 299307680923656, 72357318330679436, 299174536937612, 372841816031372, 301373560225932, 22093311770648, 4521294892630040, 17592186044416, 17179869184, 371742304403596, 299174536970380, 299170241970184, 17626545782792, 72057870025757219, 1, 17695265259544, 4530090985652248, 72572402238596, 4294967296, 299724292751500, 72357593208586380, 2610245167776917, 5720592748302899, 2251799813685249, 73183769932599843, 76940400998814869, 72132104258630195]
private def c968309Outs : Fin 49 → Fin 64 :=
  ![5, 7, 9, 11, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private theorem c968309Row0 : rowsOK c968309Table c968309Ins c968309Outs 0 = true := by decide +kernel
private theorem c968309Row1 : rowsOK c968309Table c968309Ins c968309Outs 1 = true := by decide +kernel
private theorem c968309Row2 : rowsOK c968309Table c968309Ins c968309Outs 2 = true := by decide +kernel
private theorem c968309Row3 : rowsOK c968309Table c968309Ins c968309Outs 3 = true := by decide +kernel
private theorem c968309Row4 : rowsOK c968309Table c968309Ins c968309Outs 4 = true := by decide +kernel
private theorem c968309Row5 : rowsOK c968309Table c968309Ins c968309Outs 5 = true := by decide +kernel
private theorem c968309Row6 : rowsOK c968309Table c968309Ins c968309Outs 6 = true := by decide +kernel
private theorem c968309Row7 : rowsOK c968309Table c968309Ins c968309Outs 7 = true := by decide +kernel
private theorem c968309Row8 : rowsOK c968309Table c968309Ins c968309Outs 8 = true := by decide +kernel
private theorem c968309Row9 : rowsOK c968309Table c968309Ins c968309Outs 9 = true := by decide +kernel
private theorem c968309Row10 : rowsOK c968309Table c968309Ins c968309Outs 10 = true := by decide +kernel
private theorem c968309Row11 : rowsOK c968309Table c968309Ins c968309Outs 11 = true := by decide +kernel
private theorem c968309Row12 : rowsOK c968309Table c968309Ins c968309Outs 12 = true := by decide +kernel
private theorem c968309Row13 : rowsOK c968309Table c968309Ins c968309Outs 13 = true := by decide +kernel
private theorem c968309Row14 : rowsOK c968309Table c968309Ins c968309Outs 14 = true := by decide +kernel
private theorem c968309Row15 : rowsOK c968309Table c968309Ins c968309Outs 15 = true := by decide +kernel
private theorem c968309Row16 : rowsOK c968309Table c968309Ins c968309Outs 16 = true := by decide +kernel
private theorem c968309Row17 : rowsOK c968309Table c968309Ins c968309Outs 17 = true := by decide +kernel
private theorem c968309Row18 : rowsOK c968309Table c968309Ins c968309Outs 18 = true := by decide +kernel
private theorem c968309Row19 : rowsOK c968309Table c968309Ins c968309Outs 19 = true := by decide +kernel
private theorem c968309Row20 : rowsOK c968309Table c968309Ins c968309Outs 20 = true := by decide +kernel
private theorem c968309Row21 : rowsOK c968309Table c968309Ins c968309Outs 21 = true := by decide +kernel
private theorem c968309Row22 : rowsOK c968309Table c968309Ins c968309Outs 22 = true := by decide +kernel
private theorem c968309Row23 : rowsOK c968309Table c968309Ins c968309Outs 23 = true := by decide +kernel
private theorem c968309Row24 : rowsOK c968309Table c968309Ins c968309Outs 24 = true := by decide +kernel
private theorem c968309Row25 : rowsOK c968309Table c968309Ins c968309Outs 25 = true := by decide +kernel
private theorem c968309Row26 : rowsOK c968309Table c968309Ins c968309Outs 26 = true := by decide +kernel
private theorem c968309Row27 : rowsOK c968309Table c968309Ins c968309Outs 27 = true := by decide +kernel
private theorem c968309Row28 : rowsOK c968309Table c968309Ins c968309Outs 28 = true := by decide +kernel
private theorem c968309Row29 : rowsOK c968309Table c968309Ins c968309Outs 29 = true := by decide +kernel
private theorem c968309Row30 : rowsOK c968309Table c968309Ins c968309Outs 30 = true := by decide +kernel
private theorem c968309Row31 : rowsOK c968309Table c968309Ins c968309Outs 31 = true := by decide +kernel
private theorem c968309Row32 : rowsOK c968309Table c968309Ins c968309Outs 32 = true := by decide +kernel
private theorem c968309Row33 : rowsOK c968309Table c968309Ins c968309Outs 33 = true := by decide +kernel
private theorem c968309Row34 : rowsOK c968309Table c968309Ins c968309Outs 34 = true := by decide +kernel
private theorem c968309Row35 : rowsOK c968309Table c968309Ins c968309Outs 35 = true := by decide +kernel
private theorem c968309Row36 : rowsOK c968309Table c968309Ins c968309Outs 36 = true := by decide +kernel
private theorem c968309Row37 : rowsOK c968309Table c968309Ins c968309Outs 37 = true := by decide +kernel
private theorem c968309Row38 : rowsOK c968309Table c968309Ins c968309Outs 38 = true := by decide +kernel
private theorem c968309Row39 : rowsOK c968309Table c968309Ins c968309Outs 39 = true := by decide +kernel
private theorem c968309Row40 : rowsOK c968309Table c968309Ins c968309Outs 40 = true := by decide +kernel
private theorem c968309Row41 : rowsOK c968309Table c968309Ins c968309Outs 41 = true := by decide +kernel
private theorem c968309Row42 : rowsOK c968309Table c968309Ins c968309Outs 42 = true := by decide +kernel
private theorem c968309Row43 : rowsOK c968309Table c968309Ins c968309Outs 43 = true := by decide +kernel
private theorem c968309Row44 : rowsOK c968309Table c968309Ins c968309Outs 44 = true := by decide +kernel
private theorem c968309Row45 : rowsOK c968309Table c968309Ins c968309Outs 45 = true := by decide +kernel
private theorem c968309Row46 : rowsOK c968309Table c968309Ins c968309Outs 46 = true := by decide +kernel
private theorem c968309Row47 : rowsOK c968309Table c968309Ins c968309Outs 47 = true := by decide +kernel
private theorem c968309Row48 : rowsOK c968309Table c968309Ins c968309Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c968309 : RankWitness (model gens968309) := by
  apply witness_of_rows gens968309 c968309Words c968309Table c968309TableSpec c968309Ins c968309Outs
  intro i
  fin_cases i
  · exact c968309Row0
  · exact c968309Row1
  · exact c968309Row2
  · exact c968309Row3
  · exact c968309Row4
  · exact c968309Row5
  · exact c968309Row6
  · exact c968309Row7
  · exact c968309Row8
  · exact c968309Row9
  · exact c968309Row10
  · exact c968309Row11
  · exact c968309Row12
  · exact c968309Row13
  · exact c968309Row14
  · exact c968309Row15
  · exact c968309Row16
  · exact c968309Row17
  · exact c968309Row18
  · exact c968309Row19
  · exact c968309Row20
  · exact c968309Row21
  · exact c968309Row22
  · exact c968309Row23
  · exact c968309Row24
  · exact c968309Row25
  · exact c968309Row26
  · exact c968309Row27
  · exact c968309Row28
  · exact c968309Row29
  · exact c968309Row30
  · exact c968309Row31
  · exact c968309Row32
  · exact c968309Row33
  · exact c968309Row34
  · exact c968309Row35
  · exact c968309Row36
  · exact c968309Row37
  · exact c968309Row38
  · exact c968309Row39
  · exact c968309Row40
  · exact c968309Row41
  · exact c968309Row42
  · exact c968309Row43
  · exact c968309Row44
  · exact c968309Row45
  · exact c968309Row46
  · exact c968309Row47
  · exact c968309Row48

private def c1070784Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[], [[4, 8, 3, 7], [7, 8, 8]]], ![[[1, 5, 2, 5, 7, 2, 7]], [[4]]]]
private def c1070784Table : Tables :=
  fun i j x => ((![![[], [![29, 28, 18, 19, 17, 16, 30, 31, 12, 13, 24, 25, 9, 8, 20, 21, 4, 5, 2, 3, 14, 15, 26, 27, 10, 11, 23, 22, 0, 1, 6, 7], ![20, 21, 17, 16, 10, 11, 28, 29, 3, 2, 12, 13, 19, 18, 23, 22, 24, 25, 5, 4, 26, 27, 6, 7, 8, 9, 31, 30, 15, 14, 1, 0]]], ![[![5, 4, 6, 7, 27, 26, 25, 24, 23, 22, 31, 30, 1, 0, 3, 2, 29, 28, 21, 20, 11, 10, 16, 17, 14, 15, 13, 12, 8, 9, 19, 18]], [![10, 11, 29, 28, 31, 30, 8, 9, 7, 6, 1, 0, 21, 20, 16, 17, 15, 14, 27, 26, 12, 13, 24, 25, 23, 22, 18, 19, 2, 3, 4, 5]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1070784TableSpec : ∀ i j x,
    ((c1070784Words i j).map (fun a => (word gens1070784 a)⁻¹ x)) = c1070784Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1070784Ins : Fin 49 → ℕ :=
  ![3459608938763453196, 289198229857313862, 310062283294858, 288605593098461187, 302656252181292102, 299170247803418, 288600250161505635, 562967141810436, 281509340709384, 292733975780139008, 5489316105160841, 289167443531735111, 26388279068674, 1188950301634216200, 1472747730375976270, 1153906667033854216, 1152991873359544584, 1446500180207804748, 1158410270956194057, 4521191813414915, 1153484454568788228, 4521191813414931, 32, 64, 1153484454568788356, 562949961940996, 1153765929549758732, 289163045485224007, 4503599627372545, 4521191813414913, 1, 1153484454568788236, 4, 1153765929545498892, 562949953421316, 289163045487322183, 4503599628419073, 4503599627370497, 289163045485225031, 1153765929545564428, 562949953552388, 1153484454568804620, 32772, 8193, 4521191813419009, 562949961941252, 1153765929549759244, 4503599628943361, 289163045487584327]
private def c1070784Outs : Fin 49 → Fin 64 :=
  ![7, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private theorem c1070784Row0 : rowsOK c1070784Table c1070784Ins c1070784Outs 0 = true := by decide +kernel
private theorem c1070784Row1 : rowsOK c1070784Table c1070784Ins c1070784Outs 1 = true := by decide +kernel
private theorem c1070784Row2 : rowsOK c1070784Table c1070784Ins c1070784Outs 2 = true := by decide +kernel
private theorem c1070784Row3 : rowsOK c1070784Table c1070784Ins c1070784Outs 3 = true := by decide +kernel
private theorem c1070784Row4 : rowsOK c1070784Table c1070784Ins c1070784Outs 4 = true := by decide +kernel
private theorem c1070784Row5 : rowsOK c1070784Table c1070784Ins c1070784Outs 5 = true := by decide +kernel
private theorem c1070784Row6 : rowsOK c1070784Table c1070784Ins c1070784Outs 6 = true := by decide +kernel
private theorem c1070784Row7 : rowsOK c1070784Table c1070784Ins c1070784Outs 7 = true := by decide +kernel
private theorem c1070784Row8 : rowsOK c1070784Table c1070784Ins c1070784Outs 8 = true := by decide +kernel
private theorem c1070784Row9 : rowsOK c1070784Table c1070784Ins c1070784Outs 9 = true := by decide +kernel
private theorem c1070784Row10 : rowsOK c1070784Table c1070784Ins c1070784Outs 10 = true := by decide +kernel
private theorem c1070784Row11 : rowsOK c1070784Table c1070784Ins c1070784Outs 11 = true := by decide +kernel
private theorem c1070784Row12 : rowsOK c1070784Table c1070784Ins c1070784Outs 12 = true := by decide +kernel
private theorem c1070784Row13 : rowsOK c1070784Table c1070784Ins c1070784Outs 13 = true := by decide +kernel
private theorem c1070784Row14 : rowsOK c1070784Table c1070784Ins c1070784Outs 14 = true := by decide +kernel
private theorem c1070784Row15 : rowsOK c1070784Table c1070784Ins c1070784Outs 15 = true := by decide +kernel
private theorem c1070784Row16 : rowsOK c1070784Table c1070784Ins c1070784Outs 16 = true := by decide +kernel
private theorem c1070784Row17 : rowsOK c1070784Table c1070784Ins c1070784Outs 17 = true := by decide +kernel
private theorem c1070784Row18 : rowsOK c1070784Table c1070784Ins c1070784Outs 18 = true := by decide +kernel
private theorem c1070784Row19 : rowsOK c1070784Table c1070784Ins c1070784Outs 19 = true := by decide +kernel
private theorem c1070784Row20 : rowsOK c1070784Table c1070784Ins c1070784Outs 20 = true := by decide +kernel
private theorem c1070784Row21 : rowsOK c1070784Table c1070784Ins c1070784Outs 21 = true := by decide +kernel
private theorem c1070784Row22 : rowsOK c1070784Table c1070784Ins c1070784Outs 22 = true := by decide +kernel
private theorem c1070784Row23 : rowsOK c1070784Table c1070784Ins c1070784Outs 23 = true := by decide +kernel
private theorem c1070784Row24 : rowsOK c1070784Table c1070784Ins c1070784Outs 24 = true := by decide +kernel
private theorem c1070784Row25 : rowsOK c1070784Table c1070784Ins c1070784Outs 25 = true := by decide +kernel
private theorem c1070784Row26 : rowsOK c1070784Table c1070784Ins c1070784Outs 26 = true := by decide +kernel
private theorem c1070784Row27 : rowsOK c1070784Table c1070784Ins c1070784Outs 27 = true := by decide +kernel
private theorem c1070784Row28 : rowsOK c1070784Table c1070784Ins c1070784Outs 28 = true := by decide +kernel
private theorem c1070784Row29 : rowsOK c1070784Table c1070784Ins c1070784Outs 29 = true := by decide +kernel
private theorem c1070784Row30 : rowsOK c1070784Table c1070784Ins c1070784Outs 30 = true := by decide +kernel
private theorem c1070784Row31 : rowsOK c1070784Table c1070784Ins c1070784Outs 31 = true := by decide +kernel
private theorem c1070784Row32 : rowsOK c1070784Table c1070784Ins c1070784Outs 32 = true := by decide +kernel
private theorem c1070784Row33 : rowsOK c1070784Table c1070784Ins c1070784Outs 33 = true := by decide +kernel
private theorem c1070784Row34 : rowsOK c1070784Table c1070784Ins c1070784Outs 34 = true := by decide +kernel
private theorem c1070784Row35 : rowsOK c1070784Table c1070784Ins c1070784Outs 35 = true := by decide +kernel
private theorem c1070784Row36 : rowsOK c1070784Table c1070784Ins c1070784Outs 36 = true := by decide +kernel
private theorem c1070784Row37 : rowsOK c1070784Table c1070784Ins c1070784Outs 37 = true := by decide +kernel
private theorem c1070784Row38 : rowsOK c1070784Table c1070784Ins c1070784Outs 38 = true := by decide +kernel
private theorem c1070784Row39 : rowsOK c1070784Table c1070784Ins c1070784Outs 39 = true := by decide +kernel
private theorem c1070784Row40 : rowsOK c1070784Table c1070784Ins c1070784Outs 40 = true := by decide +kernel
private theorem c1070784Row41 : rowsOK c1070784Table c1070784Ins c1070784Outs 41 = true := by decide +kernel
private theorem c1070784Row42 : rowsOK c1070784Table c1070784Ins c1070784Outs 42 = true := by decide +kernel
private theorem c1070784Row43 : rowsOK c1070784Table c1070784Ins c1070784Outs 43 = true := by decide +kernel
private theorem c1070784Row44 : rowsOK c1070784Table c1070784Ins c1070784Outs 44 = true := by decide +kernel
private theorem c1070784Row45 : rowsOK c1070784Table c1070784Ins c1070784Outs 45 = true := by decide +kernel
private theorem c1070784Row46 : rowsOK c1070784Table c1070784Ins c1070784Outs 46 = true := by decide +kernel
private theorem c1070784Row47 : rowsOK c1070784Table c1070784Ins c1070784Outs 47 = true := by decide +kernel
private theorem c1070784Row48 : rowsOK c1070784Table c1070784Ins c1070784Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1070784 : RankWitness (model gens1070784) := by
  apply witness_of_rows gens1070784 c1070784Words c1070784Table c1070784TableSpec c1070784Ins c1070784Outs
  intro i
  fin_cases i
  · exact c1070784Row0
  · exact c1070784Row1
  · exact c1070784Row2
  · exact c1070784Row3
  · exact c1070784Row4
  · exact c1070784Row5
  · exact c1070784Row6
  · exact c1070784Row7
  · exact c1070784Row8
  · exact c1070784Row9
  · exact c1070784Row10
  · exact c1070784Row11
  · exact c1070784Row12
  · exact c1070784Row13
  · exact c1070784Row14
  · exact c1070784Row15
  · exact c1070784Row16
  · exact c1070784Row17
  · exact c1070784Row18
  · exact c1070784Row19
  · exact c1070784Row20
  · exact c1070784Row21
  · exact c1070784Row22
  · exact c1070784Row23
  · exact c1070784Row24
  · exact c1070784Row25
  · exact c1070784Row26
  · exact c1070784Row27
  · exact c1070784Row28
  · exact c1070784Row29
  · exact c1070784Row30
  · exact c1070784Row31
  · exact c1070784Row32
  · exact c1070784Row33
  · exact c1070784Row34
  · exact c1070784Row35
  · exact c1070784Row36
  · exact c1070784Row37
  · exact c1070784Row38
  · exact c1070784Row39
  · exact c1070784Row40
  · exact c1070784Row41
  · exact c1070784Row42
  · exact c1070784Row43
  · exact c1070784Row44
  · exact c1070784Row45
  · exact c1070784Row46
  · exact c1070784Row47
  · exact c1070784Row48

private def c1118725Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[3]], [[1]]], ![[[7]], [[4], [], [], []]]]
private def c1118725Table : Tables :=
  fun i j x => ((![![[![28, 29, 30, 31, 9, 8, 11, 10, 5, 4, 7, 6, 16, 17, 19, 18, 13, 12, 14, 15, 25, 24, 26, 27, 21, 20, 22, 23, 1, 0, 3, 2]], [![3, 2, 1, 0, 6, 7, 5, 4, 11, 10, 9, 8, 14, 15, 12, 13, 18, 19, 17, 16, 23, 22, 21, 20, 26, 27, 25, 24, 30, 31, 29, 28]]], ![[![31, 30, 29, 28, 11, 10, 9, 8, 7, 6, 4, 5, 18, 19, 16, 17, 14, 15, 13, 12, 26, 27, 25, 24, 23, 22, 21, 20, 3, 2, 0, 1]], [![24, 25, 27, 26, 14, 15, 13, 12, 19, 18, 17, 16, 7, 6, 5, 4, 10, 11, 9, 8, 28, 29, 31, 30, 0, 1, 2, 3, 21, 20, 23, 22], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1118725TableSpec : ∀ i j x,
    ((c1118725Words i j).map (fun a => (word gens1118725 a)⁻¹ x)) = c1118725Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1118725Ins : Fin 49 → ℕ :=
  ![5120592837264539657, 405994668791536, 1463862293615328, 1146240872038784, 1198605113312656, 1146240872039360, 1148852212098560, 1216747055170576, 1183761706280448, 92908732613008, 317071665889312, 1132634415629696, 281612415729696, 4715268870568411147, 4976477640636497929, 4643211280833839115, 4688247230191108105, 288230410617356288, 72057598332895232, 4985484805293473801, 103582856721203202, 4985484805561909249, 5071053185303445519, 4917930841525452802, 5120592785828741129, 1517051168608992, 52776558485504, 353218110879728, 1146240872039296, 1146240872038800, 1146240872039472, 1251931427447824, 274877906944, 1146378310992912, 1463931013092064, 1203003159823744, 8727373755584, 1196406090057616, 1498359471256624, 432345624358158336, 459367179473649666, 4773815619025895426, 4715268874880155659, 4294967296, 238690812320284683, 5120592820084670473, 5120592820188479497, 153122413140246528, 5071053185303445515]
private def c1118725Outs : Fin 49 → Fin 64 :=
  ![1, 5, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]
private theorem c1118725Row0 : rowsOK c1118725Table c1118725Ins c1118725Outs 0 = true := by decide +kernel
private theorem c1118725Row1 : rowsOK c1118725Table c1118725Ins c1118725Outs 1 = true := by decide +kernel
private theorem c1118725Row2 : rowsOK c1118725Table c1118725Ins c1118725Outs 2 = true := by decide +kernel
private theorem c1118725Row3 : rowsOK c1118725Table c1118725Ins c1118725Outs 3 = true := by decide +kernel
private theorem c1118725Row4 : rowsOK c1118725Table c1118725Ins c1118725Outs 4 = true := by decide +kernel
private theorem c1118725Row5 : rowsOK c1118725Table c1118725Ins c1118725Outs 5 = true := by decide +kernel
private theorem c1118725Row6 : rowsOK c1118725Table c1118725Ins c1118725Outs 6 = true := by decide +kernel
private theorem c1118725Row7 : rowsOK c1118725Table c1118725Ins c1118725Outs 7 = true := by decide +kernel
private theorem c1118725Row8 : rowsOK c1118725Table c1118725Ins c1118725Outs 8 = true := by decide +kernel
private theorem c1118725Row9 : rowsOK c1118725Table c1118725Ins c1118725Outs 9 = true := by decide +kernel
private theorem c1118725Row10 : rowsOK c1118725Table c1118725Ins c1118725Outs 10 = true := by decide +kernel
private theorem c1118725Row11 : rowsOK c1118725Table c1118725Ins c1118725Outs 11 = true := by decide +kernel
private theorem c1118725Row12 : rowsOK c1118725Table c1118725Ins c1118725Outs 12 = true := by decide +kernel
private theorem c1118725Row13 : rowsOK c1118725Table c1118725Ins c1118725Outs 13 = true := by decide +kernel
private theorem c1118725Row14 : rowsOK c1118725Table c1118725Ins c1118725Outs 14 = true := by decide +kernel
private theorem c1118725Row15 : rowsOK c1118725Table c1118725Ins c1118725Outs 15 = true := by decide +kernel
private theorem c1118725Row16 : rowsOK c1118725Table c1118725Ins c1118725Outs 16 = true := by decide +kernel
private theorem c1118725Row17 : rowsOK c1118725Table c1118725Ins c1118725Outs 17 = true := by decide +kernel
private theorem c1118725Row18 : rowsOK c1118725Table c1118725Ins c1118725Outs 18 = true := by decide +kernel
private theorem c1118725Row19 : rowsOK c1118725Table c1118725Ins c1118725Outs 19 = true := by decide +kernel
private theorem c1118725Row20 : rowsOK c1118725Table c1118725Ins c1118725Outs 20 = true := by decide +kernel
private theorem c1118725Row21 : rowsOK c1118725Table c1118725Ins c1118725Outs 21 = true := by decide +kernel
private theorem c1118725Row22 : rowsOK c1118725Table c1118725Ins c1118725Outs 22 = true := by decide +kernel
private theorem c1118725Row23 : rowsOK c1118725Table c1118725Ins c1118725Outs 23 = true := by decide +kernel
private theorem c1118725Row24 : rowsOK c1118725Table c1118725Ins c1118725Outs 24 = true := by decide +kernel
private theorem c1118725Row25 : rowsOK c1118725Table c1118725Ins c1118725Outs 25 = true := by decide +kernel
private theorem c1118725Row26 : rowsOK c1118725Table c1118725Ins c1118725Outs 26 = true := by decide +kernel
private theorem c1118725Row27 : rowsOK c1118725Table c1118725Ins c1118725Outs 27 = true := by decide +kernel
private theorem c1118725Row28 : rowsOK c1118725Table c1118725Ins c1118725Outs 28 = true := by decide +kernel
private theorem c1118725Row29 : rowsOK c1118725Table c1118725Ins c1118725Outs 29 = true := by decide +kernel
private theorem c1118725Row30 : rowsOK c1118725Table c1118725Ins c1118725Outs 30 = true := by decide +kernel
private theorem c1118725Row31 : rowsOK c1118725Table c1118725Ins c1118725Outs 31 = true := by decide +kernel
private theorem c1118725Row32 : rowsOK c1118725Table c1118725Ins c1118725Outs 32 = true := by decide +kernel
private theorem c1118725Row33 : rowsOK c1118725Table c1118725Ins c1118725Outs 33 = true := by decide +kernel
private theorem c1118725Row34 : rowsOK c1118725Table c1118725Ins c1118725Outs 34 = true := by decide +kernel
private theorem c1118725Row35 : rowsOK c1118725Table c1118725Ins c1118725Outs 35 = true := by decide +kernel
private theorem c1118725Row36 : rowsOK c1118725Table c1118725Ins c1118725Outs 36 = true := by decide +kernel
private theorem c1118725Row37 : rowsOK c1118725Table c1118725Ins c1118725Outs 37 = true := by decide +kernel
private theorem c1118725Row38 : rowsOK c1118725Table c1118725Ins c1118725Outs 38 = true := by decide +kernel
private theorem c1118725Row39 : rowsOK c1118725Table c1118725Ins c1118725Outs 39 = true := by decide +kernel
private theorem c1118725Row40 : rowsOK c1118725Table c1118725Ins c1118725Outs 40 = true := by decide +kernel
private theorem c1118725Row41 : rowsOK c1118725Table c1118725Ins c1118725Outs 41 = true := by decide +kernel
private theorem c1118725Row42 : rowsOK c1118725Table c1118725Ins c1118725Outs 42 = true := by decide +kernel
private theorem c1118725Row43 : rowsOK c1118725Table c1118725Ins c1118725Outs 43 = true := by decide +kernel
private theorem c1118725Row44 : rowsOK c1118725Table c1118725Ins c1118725Outs 44 = true := by decide +kernel
private theorem c1118725Row45 : rowsOK c1118725Table c1118725Ins c1118725Outs 45 = true := by decide +kernel
private theorem c1118725Row46 : rowsOK c1118725Table c1118725Ins c1118725Outs 46 = true := by decide +kernel
private theorem c1118725Row47 : rowsOK c1118725Table c1118725Ins c1118725Outs 47 = true := by decide +kernel
private theorem c1118725Row48 : rowsOK c1118725Table c1118725Ins c1118725Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1118725 : RankWitness (model gens1118725) := by
  apply witness_of_rows gens1118725 c1118725Words c1118725Table c1118725TableSpec c1118725Ins c1118725Outs
  intro i
  fin_cases i
  · exact c1118725Row0
  · exact c1118725Row1
  · exact c1118725Row2
  · exact c1118725Row3
  · exact c1118725Row4
  · exact c1118725Row5
  · exact c1118725Row6
  · exact c1118725Row7
  · exact c1118725Row8
  · exact c1118725Row9
  · exact c1118725Row10
  · exact c1118725Row11
  · exact c1118725Row12
  · exact c1118725Row13
  · exact c1118725Row14
  · exact c1118725Row15
  · exact c1118725Row16
  · exact c1118725Row17
  · exact c1118725Row18
  · exact c1118725Row19
  · exact c1118725Row20
  · exact c1118725Row21
  · exact c1118725Row22
  · exact c1118725Row23
  · exact c1118725Row24
  · exact c1118725Row25
  · exact c1118725Row26
  · exact c1118725Row27
  · exact c1118725Row28
  · exact c1118725Row29
  · exact c1118725Row30
  · exact c1118725Row31
  · exact c1118725Row32
  · exact c1118725Row33
  · exact c1118725Row34
  · exact c1118725Row35
  · exact c1118725Row36
  · exact c1118725Row37
  · exact c1118725Row38
  · exact c1118725Row39
  · exact c1118725Row40
  · exact c1118725Row41
  · exact c1118725Row42
  · exact c1118725Row43
  · exact c1118725Row44
  · exact c1118725Row45
  · exact c1118725Row46
  · exact c1118725Row47
  · exact c1118725Row48

set_option maxHeartbeats 2000000 in
theorem block_witnesses : H2 := by
  change ∀ L ∈ partTwo, RankWitness (model L)
  simp only [partTwo, List.forall_mem_cons]
  exact ⟨c875546, c955206, c968309, c968311, c1070784, c1070785, c1118725, c1813841, c1997511, c1997520, c2028182, c2049192, c2124938, c2231383, c2231402, c2259351, c2370807, c2597067, c2690203, by simp⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.block_witnesses
