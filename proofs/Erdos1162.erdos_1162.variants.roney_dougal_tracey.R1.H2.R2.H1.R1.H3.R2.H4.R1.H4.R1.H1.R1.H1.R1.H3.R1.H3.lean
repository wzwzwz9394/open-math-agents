import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Rank certificates for block 3 of the degree-32 rank-nine models. -/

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

-- TransitiveGroup 32 955207
private def gens955207 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 3, 1, 2] * cycle [4, 5] * cycle [10, 11] * cycle [12, 15, 13, 14] * cycle [16, 19, 17, 18] * cycle [22, 23] * cycle [24, 27, 25, 26] * cycle [28, 29],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 13, 10, 15] * cycle [9, 12, 11, 14] * cycle [16, 20, 19, 23] * cycle [17, 21, 18, 22] * cycle [24, 28, 26, 30] * cycle [25, 29, 27, 31],
   cycle [0, 11, 1, 10] * cycle [2, 8, 3, 9] * cycle [4, 14, 5, 15] * cycle [6, 13, 7, 12] * cycle [16, 31, 17, 30] * cycle [18, 28, 19, 29] * cycle [20, 27, 21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 24, 1, 25] * cycle [2, 27, 3, 26] * cycle [4, 29] * cycle [5, 28] * cycle [6, 30] * cycle [7, 31] * cycle [8, 23, 9, 22] * cycle [10, 20, 11, 21] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16],
   cycle [0, 31] * cycle [1, 30] * cycle [2, 28] * cycle [3, 29] * cycle [4, 24, 5, 25] * cycle [6, 27, 7, 26] * cycle [8, 18, 9, 19] * cycle [10, 17, 11, 16] * cycle [12, 21] * cycle [13, 20] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 7, 2, 4] * cycle [1, 6, 3, 5] * cycle [8, 15, 11, 13] * cycle [9, 14, 10, 12] * cycle [16, 20, 19, 22] * cycle [17, 21, 18, 23] * cycle [24, 30, 27, 28] * cycle [25, 31, 26, 29],
   cycle [0, 21, 3, 22] * cycle [1, 20, 2, 23] * cycle [4, 18, 6, 16] * cycle [5, 19, 7, 17] * cycle [8, 27, 10, 25] * cycle [9, 26, 11, 24] * cycle [12, 29, 15, 30] * cycle [13, 28, 14, 31],
   cycle [0, 13, 1, 12] * cycle [2, 15, 3, 14] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [16, 26, 17, 27] * cycle [18, 24, 19, 25] * cycle [20, 30] * cycle [21, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 15] * cycle [13, 14] * cycle [16, 17] * cycle [18, 19]]


-- TransitiveGroup 32 955209
private def gens955209 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 30] * cycle [5, 31] * cycle [6, 29] * cycle [7, 28] * cycle [8, 22, 9, 23] * cycle [10, 20, 11, 21] * cycle [12, 16, 13, 17] * cycle [14, 18, 15, 19],
   cycle [0, 12, 1, 13] * cycle [2, 15, 3, 14] * cycle [4, 9, 5, 8] * cycle [6, 11, 7, 10] * cycle [16, 25, 17, 24] * cycle [18, 27, 19, 26] * cycle [20, 28, 21, 29] * cycle [22, 31, 23, 30],
   cycle [0, 7, 2, 4, 1, 6, 3, 5] * cycle [8, 12, 11, 14, 9, 13, 10, 15] * cycle [16, 22, 18, 21, 17, 23, 19, 20] * cycle [24, 31, 27, 28, 25, 30, 26, 29],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 28, 5, 29] * cycle [6, 31, 7, 30] * cycle [8, 21, 9, 20] * cycle [10, 23, 11, 22] * cycle [12, 16, 13, 17] * cycle [14, 19, 15, 18],
   cycle [0, 5, 2, 7, 1, 4, 3, 6] * cycle [8, 13, 10, 14, 9, 12, 11, 15] * cycle [16, 23, 18, 20, 17, 22, 19, 21] * cycle [24, 29, 26, 30, 25, 28, 27, 31],
   cycle [0, 27, 2, 24, 1, 26, 3, 25] * cycle [4, 31, 7, 28, 5, 30, 6, 29] * cycle [8, 21, 11, 22, 9, 20, 10, 23] * cycle [12, 17, 15, 19, 13, 16, 14, 18],
   cycle [0, 30] * cycle [1, 31] * cycle [2, 28] * cycle [3, 29] * cycle [4, 24, 5, 25] * cycle [6, 26, 7, 27] * cycle [8, 16, 9, 17] * cycle [10, 18, 11, 19] * cycle [12, 23] * cycle [13, 22] * cycle [14, 21] * cycle [15, 20],
   cycle [0, 30, 2, 29, 1, 31, 3, 28] * cycle [4, 26, 7, 25, 5, 27, 6, 24] * cycle [8, 17, 10, 18, 9, 16, 11, 19] * cycle [12, 20, 14, 22, 13, 21, 15, 23],
   cycle [0, 3] * cycle [1, 2] * cycle [6, 7] * cycle [8, 9] * cycle [12, 15] * cycle [13, 14] * cycle [16, 18] * cycle [17, 19] * cycle [20, 21] * cycle [24, 27] * cycle [25, 26] * cycle [30, 31]]


-- TransitiveGroup 32 968313
private def gens968313 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 23, 9, 14, 1, 22, 8, 15] * cycle [2, 12, 10, 21, 3, 13, 11, 20] * cycle [4, 16, 31, 27, 5, 17, 30, 26] * cycle [6, 25, 29, 19, 7, 24, 28, 18],
   cycle [0, 23, 1, 22] * cycle [2, 12, 3, 13] * cycle [4, 27] * cycle [5, 26] * cycle [6, 19] * cycle [7, 18] * cycle [8, 14, 9, 15] * cycle [10, 20, 11, 21] * cycle [16, 31] * cycle [17, 30] * cycle [24, 28] * cycle [25, 29],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 16, 3, 17] * cycle [4, 21, 5, 20] * cycle [6, 14] * cycle [7, 15] * cycle [8, 19] * cycle [9, 18] * cycle [10, 26, 11, 27] * cycle [12, 30, 13, 31] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 29, 1, 28] * cycle [2, 30] * cycle [3, 31] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 27, 13, 26] * cycle [14, 25] * cycle [15, 24] * cycle [16, 20, 17, 21] * cycle [18, 22] * cycle [19, 23],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 29, 5, 28] * cycle [6, 31, 7, 30] * cycle [8, 11] * cycle [9, 10] * cycle [12, 14, 13, 15] * cycle [16, 24] * cycle [17, 25] * cycle [18, 27] * cycle [19, 26] * cycle [20, 23, 21, 22],
   cycle [0, 2, 9, 10, 1, 3, 8, 11] * cycle [4, 6, 31, 29, 5, 7, 30, 28] * cycle [12, 23, 20, 15, 13, 22, 21, 14] * cycle [16, 18, 26, 24, 17, 19, 27, 25],
   cycle [0, 25, 9, 18, 1, 24, 8, 19] * cycle [2, 16, 10, 26, 3, 17, 11, 27] * cycle [4, 12, 30, 21, 5, 13, 31, 20] * cycle [6, 23, 28, 14, 7, 22, 29, 15],
   cycle [0, 24] * cycle [1, 25] * cycle [2, 16, 3, 17] * cycle [4, 13] * cycle [5, 12] * cycle [6, 23, 7, 22] * cycle [8, 19] * cycle [9, 18] * cycle [10, 27, 11, 26] * cycle [14, 28, 15, 29] * cycle [20, 31] * cycle [21, 30],
   cycle [0, 15, 9, 22, 1, 14, 8, 23] * cycle [2, 13, 11, 20, 3, 12, 10, 21] * cycle [4, 26, 31, 17, 5, 27, 30, 16] * cycle [6, 25, 28, 19, 7, 24, 29, 18]]


-- TransitiveGroup 32 968315
private def gens968315 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10] * cycle [1, 11] * cycle [2, 8] * cycle [3, 9] * cycle [4, 7] * cycle [5, 6] * cycle [12, 22] * cycle [13, 23] * cycle [14, 20] * cycle [15, 21] * cycle [16, 18] * cycle [17, 19] * cycle [24, 26] * cycle [25, 27] * cycle [28, 31] * cycle [29, 30],
   cycle [2, 10, 3, 11] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [12, 20, 13, 21] * cycle [18, 25, 19, 24] * cycle [22, 23] * cycle [26, 27],
   cycle [0, 20, 1, 21] * cycle [2, 22, 3, 23] * cycle [4, 24] * cycle [5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 13, 9, 12] * cycle [10, 15, 11, 14] * cycle [16, 28] * cycle [17, 29] * cycle [18, 31] * cycle [19, 30],
   cycle [2, 11, 3, 10] * cycle [4, 5] * cycle [6, 28, 7, 29] * cycle [8, 9] * cycle [12, 13] * cycle [14, 22, 15, 23] * cycle [16, 27, 17, 26] * cycle [24, 25],
   cycle [0, 11, 1, 10] * cycle [2, 8, 3, 9] * cycle [4, 29, 5, 28] * cycle [6, 30, 7, 31] * cycle [12, 22, 13, 23] * cycle [14, 21, 15, 20] * cycle [16, 25, 17, 24] * cycle [18, 26, 19, 27],
   cycle [0, 9] * cycle [1, 8] * cycle [4, 30] * cycle [5, 31] * cycle [12, 13] * cycle [14, 22] * cycle [15, 23] * cycle [16, 26] * cycle [17, 27] * cycle [20, 21],
   cycle [0, 28, 8, 7] * cycle [1, 29, 9, 6] * cycle [2, 4, 10, 31] * cycle [3, 5, 11, 30] * cycle [12, 17, 21, 27] * cycle [13, 16, 20, 26] * cycle [14, 24, 23, 18] * cycle [15, 25, 22, 19],
   cycle [0, 29, 1, 28] * cycle [2, 31] * cycle [3, 30] * cycle [4, 11] * cycle [5, 10] * cycle [6, 8, 7, 9] * cycle [12, 17] * cycle [13, 16] * cycle [14, 18, 15, 19] * cycle [20, 27] * cycle [21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 28, 9, 7] * cycle [1, 29, 8, 6] * cycle [2, 30, 10, 4] * cycle [3, 31, 11, 5] * cycle [12, 27, 21, 16] * cycle [13, 26, 20, 17] * cycle [14, 25, 22, 19] * cycle [15, 24, 23, 18]]


-- TransitiveGroup 32 1118646
private def gens1118646 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 19, 1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20] * cycle [7, 21] * cycle [8, 25] * cycle [9, 24] * cycle [10, 27] * cycle [11, 26] * cycle [12, 28, 13, 29] * cycle [14, 30, 15, 31],
   cycle [0, 28] * cycle [1, 29] * cycle [2, 31] * cycle [3, 30] * cycle [4, 10, 5, 11] * cycle [6, 9, 7, 8] * cycle [12, 19, 13, 18] * cycle [14, 16, 15, 17] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26] * cycle [23, 27],
   cycle [0, 26, 1, 27] * cycle [2, 25] * cycle [3, 24] * cycle [4, 12] * cycle [5, 13] * cycle [6, 15, 7, 14] * cycle [8, 16] * cycle [9, 17] * cycle [10, 18, 11, 19] * cycle [20, 30, 21, 31] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 4, 1, 5] * cycle [2, 6] * cycle [3, 7] * cycle [8, 30] * cycle [9, 31] * cycle [10, 28, 11, 29] * cycle [12, 27] * cycle [13, 26] * cycle [14, 24, 15, 25] * cycle [16, 21, 17, 20] * cycle [18, 23] * cycle [19, 22],
   cycle [0, 17, 1, 16] * cycle [2, 18, 3, 19] * cycle [4, 21, 5, 20] * cycle [6, 22, 7, 23] * cycle [8, 26, 9, 27] * cycle [10, 24, 11, 25] * cycle [12, 31, 13, 30] * cycle [14, 29, 15, 28],
   cycle [0, 17, 1, 16] * cycle [2, 18, 3, 19] * cycle [4, 21] * cycle [5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 26, 9, 27] * cycle [10, 25, 11, 24] * cycle [12, 31] * cycle [13, 30] * cycle [14, 29] * cycle [15, 28],
   cycle [0, 14] * cycle [1, 15] * cycle [2, 12] * cycle [3, 13] * cycle [4, 24, 5, 25] * cycle [6, 27, 7, 26] * cycle [8, 23, 9, 22] * cycle [10, 21, 11, 20] * cycle [16, 29] * cycle [17, 28] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 9] * cycle [1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 27, 17, 26] * cycle [18, 25, 19, 24],
   cycle [0, 31, 1, 30] * cycle [2, 29] * cycle [3, 28] * cycle [4, 9, 5, 8] * cycle [6, 10] * cycle [7, 11] * cycle [12, 16] * cycle [13, 17] * cycle [14, 18, 15, 19] * cycle [20, 26] * cycle [21, 27] * cycle [22, 24, 23, 25]]


-- TransitiveGroup 32 1698755
private def gens1698755 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 1, 31] * cycle [2, 24] * cycle [3, 25] * cycle [4, 10, 5, 11] * cycle [8, 17] * cycle [9, 16] * cycle [12, 18, 13, 19] * cycle [20, 27, 21, 26] * cycle [22, 23] * cycle [28, 29],
   cycle [0, 4, 31, 19] * cycle [1, 5, 30, 18] * cycle [2, 28, 9, 15] * cycle [3, 29, 8, 14] * cycle [6, 25, 23, 16] * cycle [7, 24, 22, 17] * cycle [10, 27, 13, 20] * cycle [11, 26, 12, 21],
   cycle [0, 27] * cycle [1, 26] * cycle [2, 8, 3, 9] * cycle [4, 19] * cycle [5, 18] * cycle [6, 15] * cycle [7, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 25, 17, 24] * cycle [20, 31] * cycle [21, 30] * cycle [22, 28] * cycle [23, 29],
   cycle [0, 6, 20, 28] * cycle [1, 7, 21, 29] * cycle [2, 4, 17, 10] * cycle [3, 5, 16, 11] * cycle [8, 19, 25, 13] * cycle [9, 18, 24, 12] * cycle [14, 30, 22, 26] * cycle [15, 31, 23, 27],
   cycle [0, 3, 21, 17] * cycle [1, 2, 20, 16] * cycle [4, 14, 10, 22] * cycle [5, 15, 11, 23] * cycle [6, 18, 28, 12] * cycle [7, 19, 29, 13] * cycle [8, 27, 24, 30] * cycle [9, 26, 25, 31],
   cycle [0, 18, 26, 11] * cycle [1, 19, 27, 10] * cycle [2, 15, 24, 6] * cycle [3, 14, 25, 7] * cycle [4, 21, 13, 31] * cycle [5, 20, 12, 30] * cycle [8, 28, 16, 23] * cycle [9, 29, 17, 22],
   cycle [0, 11, 31, 13, 1, 10, 30, 12] * cycle [2, 14, 9, 29, 3, 15, 8, 28] * cycle [4, 27, 19, 20, 5, 26, 18, 21] * cycle [6, 16, 23, 24, 7, 17, 22, 25],
   cycle [0, 7, 21, 29] * cycle [1, 6, 20, 28] * cycle [2, 18, 16, 13] * cycle [3, 19, 17, 12] * cycle [4, 24, 11, 8] * cycle [5, 25, 10, 9] * cycle [14, 31, 22, 26] * cycle [15, 30, 23, 27],
   cycle [0, 17, 21, 3] * cycle [1, 16, 20, 2] * cycle [4, 23, 10, 14] * cycle [5, 22, 11, 15] * cycle [6, 12, 29, 18] * cycle [7, 13, 28, 19] * cycle [8, 30, 24, 27] * cycle [9, 31, 25, 26]]


-- TransitiveGroup 32 1866950
private def gens1866950 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 13, 11, 14] * cycle [9, 12, 10, 15] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29] * cycle [27, 28],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 10] * cycle [9, 11] * cycle [12, 13] * cycle [14, 15] * cycle [20, 22] * cycle [21, 23] * cycle [24, 26] * cycle [25, 27] * cycle [28, 29] * cycle [30, 31],
   cycle [0, 18, 2, 16] * cycle [1, 19, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 30, 11, 29] * cycle [9, 31, 10, 28] * cycle [12, 25, 13, 24] * cycle [14, 27, 15, 26],
   cycle [0, 22, 1, 23] * cycle [2, 20, 3, 21] * cycle [4, 18, 5, 19] * cycle [6, 16, 7, 17] * cycle [8, 26] * cycle [9, 27] * cycle [10, 24] * cycle [11, 25] * cycle [12, 31] * cycle [13, 30] * cycle [14, 29] * cycle [15, 28],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 18, 7, 17] * cycle [5, 19, 6, 16] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 28, 15, 31] * cycle [13, 29, 14, 30],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6] * cycle [5, 7] * cycle [16, 19] * cycle [17, 18] * cycle [20, 23] * cycle [21, 22],
   cycle [0, 26, 2, 24] * cycle [1, 27, 3, 25] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 20, 9, 21] * cycle [10, 22, 11, 23] * cycle [12, 18, 14, 16] * cycle [13, 19, 15, 17],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5] * cycle [3, 4] * cycle [8, 12, 9, 13] * cycle [10, 14, 11, 15] * cycle [16, 22, 17, 23] * cycle [18, 20, 19, 21] * cycle [24, 30] * cycle [25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 4] * cycle [1, 5] * cycle [2, 6] * cycle [3, 7] * cycle [8, 15] * cycle [9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 20, 17, 21] * cycle [18, 22, 19, 23] * cycle [24, 28, 25, 29] * cycle [26, 30, 27, 31]]


-- TransitiveGroup 32 1997509
private def gens1997509 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 9] * cycle [1, 8] * cycle [2, 11] * cycle [3, 10] * cycle [4, 6, 5, 7] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 18] * cycle [17, 19] * cycle [24, 26] * cycle [25, 27] * cycle [28, 30, 29, 31],
   cycle [0, 20, 1, 21] * cycle [2, 22] * cycle [3, 23] * cycle [4, 26, 5, 27] * cycle [6, 24] * cycle [7, 25] * cycle [8, 13] * cycle [9, 12] * cycle [10, 15, 11, 14] * cycle [16, 30] * cycle [17, 31] * cycle [18, 29, 19, 28],
   cycle [0, 19] * cycle [1, 18] * cycle [2, 16, 3, 17] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14, 7, 15] * cycle [8, 25] * cycle [9, 24] * cycle [10, 26, 11, 27] * cycle [20, 30] * cycle [21, 31] * cycle [22, 29, 23, 28],
   cycle [0, 23, 9, 14] * cycle [1, 22, 8, 15] * cycle [2, 20, 10, 12] * cycle [3, 21, 11, 13] * cycle [4, 16, 30, 26] * cycle [5, 17, 31, 27] * cycle [6, 19, 29, 24] * cycle [7, 18, 28, 25],
   cycle [0, 2, 1, 3] * cycle [6, 7] * cycle [8, 10, 9, 11] * cycle [12, 21] * cycle [13, 20] * cycle [14, 22] * cycle [15, 23] * cycle [16, 24, 17, 25] * cycle [18, 27, 19, 26] * cycle [28, 29],
   cycle [0, 20, 3, 22, 1, 21, 2, 23] * cycle [4, 17, 7, 18, 5, 16, 6, 19] * cycle [8, 12, 10, 15, 9, 13, 11, 14] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 26, 3, 25] * cycle [1, 27, 2, 24] * cycle [4, 21, 7, 23] * cycle [5, 20, 6, 22] * cycle [8, 16, 11, 19] * cycle [9, 17, 10, 18] * cycle [12, 29, 14, 30] * cycle [13, 28, 15, 31],
   cycle [0, 7, 11, 30] * cycle [1, 6, 10, 31] * cycle [2, 4, 8, 28] * cycle [3, 5, 9, 29] * cycle [12, 19, 23, 27] * cycle [13, 18, 22, 26] * cycle [14, 16, 20, 25] * cycle [15, 17, 21, 24],
   cycle [0, 25, 8, 19] * cycle [1, 24, 9, 18] * cycle [2, 26, 10, 16] * cycle [3, 27, 11, 17] * cycle [4, 13, 31, 21] * cycle [5, 12, 30, 20] * cycle [6, 14, 29, 22] * cycle [7, 15, 28, 23]]


-- TransitiveGroup 32 1997512
private def gens1997512 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 28, 9, 6] * cycle [1, 29, 8, 7] * cycle [2, 31, 10, 4] * cycle [3, 30, 11, 5] * cycle [12, 24, 20, 19] * cycle [13, 25, 21, 18] * cycle [14, 26, 23, 16] * cycle [15, 27, 22, 17],
   cycle [0, 16, 9, 27, 1, 17, 8, 26] * cycle [2, 19, 11, 24, 3, 18, 10, 25] * cycle [4, 21, 31, 12, 5, 20, 30, 13] * cycle [6, 22, 29, 15, 7, 23, 28, 14],
   cycle [0, 28, 3, 31] * cycle [1, 29, 2, 30] * cycle [4, 8, 6, 10] * cycle [5, 9, 7, 11] * cycle [12, 19, 14, 16] * cycle [13, 18, 15, 17] * cycle [20, 24, 23, 26] * cycle [21, 25, 22, 27],
   cycle [0, 31, 1, 30] * cycle [2, 29, 3, 28] * cycle [4, 8, 5, 9] * cycle [6, 10, 7, 11] * cycle [12, 27, 13, 26] * cycle [14, 25, 15, 24] * cycle [16, 21, 17, 20] * cycle [18, 23, 19, 22],
   cycle [0, 23, 10, 13] * cycle [1, 22, 11, 12] * cycle [2, 20, 8, 14] * cycle [3, 21, 9, 15] * cycle [4, 24, 28, 16] * cycle [5, 25, 29, 17] * cycle [6, 27, 30, 19] * cycle [7, 26, 31, 18],
   cycle [0, 21, 2, 22, 1, 20, 3, 23] * cycle [4, 16, 7, 19, 5, 17, 6, 18] * cycle [8, 12, 11, 14, 9, 13, 10, 15] * cycle [24, 31, 27, 29, 25, 30, 26, 28],
   cycle [0, 26, 2, 24] * cycle [1, 27, 3, 25] * cycle [4, 15, 6, 13] * cycle [5, 14, 7, 12] * cycle [8, 17, 10, 19] * cycle [9, 16, 11, 18] * cycle [20, 30, 22, 28] * cycle [21, 31, 23, 29],
   cycle [0, 31, 10, 6, 1, 30, 11, 7] * cycle [2, 28, 9, 4, 3, 29, 8, 5] * cycle [12, 19, 23, 26, 13, 18, 22, 27] * cycle [14, 16, 20, 24, 15, 17, 21, 25],
   cycle [0, 12] * cycle [1, 13] * cycle [2, 15, 3, 14] * cycle [4, 17] * cycle [5, 16] * cycle [6, 18, 7, 19] * cycle [8, 21, 9, 20] * cycle [10, 22] * cycle [11, 23] * cycle [24, 29] * cycle [25, 28] * cycle [26, 31, 27, 30]]


-- TransitiveGroup 32 1997570
private def gens1997570 : List (Equiv.Perm (Fin 32)) :=
  [cycle [2, 3] * cycle [4, 29] * cycle [5, 28] * cycle [6, 30] * cycle [7, 31] * cycle [10, 11] * cycle [14, 15] * cycle [16, 25] * cycle [17, 24] * cycle [18, 26] * cycle [19, 27] * cycle [22, 23],
   cycle [0, 13] * cycle [1, 12] * cycle [2, 14, 3, 15] * cycle [4, 24, 5, 25] * cycle [6, 27] * cycle [7, 26] * cycle [8, 21, 9, 20] * cycle [10, 22] * cycle [11, 23] * cycle [16, 29, 17, 28] * cycle [18, 31] * cycle [19, 30],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21, 3, 20] * cycle [4, 18, 5, 19] * cycle [6, 17] * cycle [7, 16] * cycle [8, 14, 9, 15] * cycle [10, 13] * cycle [11, 12] * cycle [24, 31] * cycle [25, 30] * cycle [26, 29, 27, 28],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23, 3, 22] * cycle [4, 16] * cycle [5, 17] * cycle [6, 19, 7, 18] * cycle [8, 12, 9, 13] * cycle [10, 14] * cycle [11, 15] * cycle [24, 28] * cycle [25, 29] * cycle [26, 30, 27, 31],
   cycle [0, 30, 11, 7, 1, 31, 10, 6] * cycle [2, 29, 8, 4, 3, 28, 9, 5] * cycle [12, 25, 22, 16, 13, 24, 23, 17] * cycle [14, 26, 21, 19, 15, 27, 20, 18],
   cycle [0, 2] * cycle [1, 3] * cycle [4, 6, 5, 7] * cycle [8, 11] * cycle [9, 10] * cycle [14, 15] * cycle [22, 23] * cycle [24, 25] * cycle [26, 27] * cycle [28, 30, 29, 31],
   cycle [0, 13, 9, 21, 1, 12, 8, 20] * cycle [2, 14, 11, 22, 3, 15, 10, 23] * cycle [4, 16, 31, 27, 5, 17, 30, 26] * cycle [6, 19, 28, 25, 7, 18, 29, 24],
   cycle [0, 15, 1, 14] * cycle [2, 12, 3, 13] * cycle [4, 25, 5, 24] * cycle [6, 27, 7, 26] * cycle [8, 23] * cycle [9, 22] * cycle [10, 20] * cycle [11, 21] * cycle [16, 28] * cycle [17, 29] * cycle [18, 30] * cycle [19, 31],
   cycle [0, 7, 1, 6] * cycle [2, 5, 3, 4] * cycle [8, 28, 9, 29] * cycle [10, 31, 11, 30] * cycle [12, 26] * cycle [13, 27] * cycle [14, 25] * cycle [15, 24] * cycle [16, 21] * cycle [17, 20] * cycle [18, 23] * cycle [19, 22]]


-- TransitiveGroup 32 2028187
private def gens2028187 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 10, 1, 11] * cycle [2, 9, 3, 8] * cycle [4, 28] * cycle [5, 29] * cycle [6, 30] * cycle [7, 31] * cycle [12, 21] * cycle [13, 20] * cycle [14, 23] * cycle [15, 22] * cycle [16, 27, 17, 26] * cycle [18, 24, 19, 25],
   cycle [0, 20, 8, 12] * cycle [1, 21, 9, 13] * cycle [2, 23, 10, 14] * cycle [3, 22, 11, 15] * cycle [4, 17, 31, 26] * cycle [5, 16, 30, 27] * cycle [6, 18, 28, 25] * cycle [7, 19, 29, 24],
   cycle [0, 2, 1, 3] * cycle [4, 30, 5, 31] * cycle [6, 28, 7, 29] * cycle [8, 11, 9, 10] * cycle [12, 21, 13, 20] * cycle [14, 22, 15, 23] * cycle [16, 19] * cycle [17, 18] * cycle [24, 26] * cycle [25, 27],
   cycle [0, 22, 2, 21] * cycle [1, 23, 3, 20] * cycle [4, 17, 6, 18] * cycle [5, 16, 7, 19] * cycle [8, 15, 11, 12] * cycle [9, 14, 10, 13] * cycle [24, 31, 26, 29] * cycle [25, 30, 27, 28],
   cycle [0, 15, 9, 23, 1, 14, 8, 22] * cycle [2, 12, 10, 20, 3, 13, 11, 21] * cycle [4, 18, 30, 25, 5, 19, 31, 24] * cycle [6, 17, 28, 27, 7, 16, 29, 26],
   cycle [0, 26, 3, 25] * cycle [1, 27, 2, 24] * cycle [4, 22, 7, 20] * cycle [5, 23, 6, 21] * cycle [8, 17, 10, 19] * cycle [9, 16, 11, 18] * cycle [12, 31, 14, 28] * cycle [13, 30, 15, 29],
   cycle [0, 18, 2, 16, 1, 19, 3, 17] * cycle [4, 20, 6, 22, 5, 21, 7, 23] * cycle [8, 24, 11, 27, 9, 25, 10, 26] * cycle [12, 28, 14, 31, 13, 29, 15, 30],
   cycle [0, 22, 11, 12] * cycle [1, 23, 10, 13] * cycle [2, 20, 8, 14] * cycle [3, 21, 9, 15] * cycle [4, 26, 28, 19] * cycle [5, 27, 29, 18] * cycle [6, 25, 30, 17] * cycle [7, 24, 31, 16],
   cycle [0, 23, 11, 13, 1, 22, 10, 12] * cycle [2, 20, 8, 14, 3, 21, 9, 15] * cycle [4, 27, 28, 19, 5, 26, 29, 18] * cycle [6, 24, 30, 17, 7, 25, 31, 16]]


-- TransitiveGroup 32 2050300
private def gens2050300 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 12, 1, 13] * cycle [2, 15] * cycle [3, 14] * cycle [4, 27] * cycle [5, 26] * cycle [6, 25, 7, 24] * cycle [8, 29, 9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [16, 22] * cycle [17, 23] * cycle [18, 21, 19, 20],
   cycle [0, 12, 2, 14, 1, 13, 3, 15] * cycle [4, 25, 6, 26, 5, 24, 7, 27] * cycle [8, 20, 10, 23, 9, 21, 11, 22] * cycle [16, 31, 18, 28, 17, 30, 19, 29],
   cycle [0, 19, 27, 10, 1, 18, 26, 11] * cycle [2, 17, 25, 8, 3, 16, 24, 9] * cycle [4, 31, 13, 20, 5, 30, 12, 21] * cycle [6, 28, 15, 23, 7, 29, 14, 22],
   cycle [0, 8, 25, 19] * cycle [1, 9, 24, 18] * cycle [2, 10, 26, 16] * cycle [3, 11, 27, 17] * cycle [4, 21, 15, 28] * cycle [5, 20, 14, 29] * cycle [6, 23, 12, 31] * cycle [7, 22, 13, 30],
   cycle [0, 24, 1, 25] * cycle [2, 26, 3, 27] * cycle [4, 13] * cycle [5, 12] * cycle [6, 14] * cycle [7, 15] * cycle [20, 23, 21, 22] * cycle [28, 31, 29, 30],
   cycle [0, 11, 26, 18, 1, 10, 27, 19] * cycle [2, 9, 24, 16, 3, 8, 25, 17] * cycle [4, 20, 12, 30, 5, 21, 13, 31] * cycle [6, 22, 14, 28, 7, 23, 15, 29],
   cycle [0, 5, 26, 13] * cycle [1, 4, 27, 12] * cycle [2, 6, 24, 14] * cycle [3, 7, 25, 15] * cycle [8, 28, 17, 22] * cycle [9, 29, 16, 23] * cycle [10, 30, 19, 20] * cycle [11, 31, 18, 21],
   cycle [0, 20, 26, 30] * cycle [1, 21, 27, 31] * cycle [2, 23, 24, 29] * cycle [3, 22, 25, 28] * cycle [4, 8, 12, 17] * cycle [5, 9, 13, 16] * cycle [6, 11, 14, 18] * cycle [7, 10, 15, 19],
   cycle [0, 19, 26, 10, 1, 18, 27, 11] * cycle [2, 16, 24, 9, 3, 17, 25, 8] * cycle [4, 20, 12, 30, 5, 21, 13, 31] * cycle [6, 23, 14, 29, 7, 22, 15, 28]]


-- TransitiveGroup 32 2124939
private def gens2124939 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 3, 1, 2] * cycle [4, 23] * cycle [5, 22] * cycle [6, 19] * cycle [7, 18] * cycle [8, 31, 9, 30] * cycle [10, 15] * cycle [11, 14] * cycle [12, 28] * cycle [13, 29] * cycle [16, 20, 17, 21] * cycle [24, 26, 25, 27],
   cycle [0, 12, 31, 18, 1, 13, 30, 19] * cycle [2, 15, 16, 28, 3, 14, 17, 29] * cycle [4, 20, 11, 27, 5, 21, 10, 26] * cycle [6, 8, 22, 24, 7, 9, 23, 25],
   cycle [0, 20, 1, 21] * cycle [2, 9] * cycle [3, 8] * cycle [4, 12] * cycle [5, 13] * cycle [6, 14] * cycle [7, 15] * cycle [10, 19] * cycle [11, 18] * cycle [16, 24] * cycle [17, 25] * cycle [22, 28] * cycle [23, 29] * cycle [26, 31, 27, 30],
   cycle [0, 22, 26, 28, 1, 23, 27, 29] * cycle [2, 4] * cycle [3, 5] * cycle [6, 21, 14, 30, 7, 20, 15, 31] * cycle [8, 19] * cycle [9, 18] * cycle [10, 16] * cycle [11, 17] * cycle [12, 25] * cycle [13, 24],
   cycle [0, 13, 1, 12] * cycle [2, 7, 24, 15, 3, 6, 25, 14] * cycle [4, 27, 5, 26] * cycle [8, 28, 17, 23, 9, 29, 16, 22] * cycle [10, 20, 11, 21] * cycle [18, 31, 19, 30],
   cycle [0, 4, 1, 5] * cycle [2, 22, 3, 23] * cycle [6, 17] * cycle [7, 16] * cycle [8, 15] * cycle [9, 14] * cycle [10, 31] * cycle [11, 30] * cycle [12, 26, 13, 27] * cycle [18, 20] * cycle [19, 21] * cycle [24, 28, 25, 29],
   cycle [2, 8] * cycle [3, 9] * cycle [4, 18, 5, 19] * cycle [6, 14] * cycle [7, 15] * cycle [10, 12, 11, 13] * cycle [16, 25] * cycle [17, 24] * cycle [20, 21] * cycle [22, 29] * cycle [23, 28] * cycle [26, 27],
   cycle [0, 8, 30, 2] * cycle [1, 9, 31, 3] * cycle [4, 23, 18, 7] * cycle [5, 22, 19, 6] * cycle [10, 15, 12, 28] * cycle [11, 14, 13, 29] * cycle [16, 21, 24, 26] * cycle [17, 20, 25, 27],
   cycle [0, 14, 31, 22, 1, 15, 30, 23] * cycle [2, 5, 17, 18, 3, 4, 16, 19] * cycle [6, 21, 28, 26, 7, 20, 29, 27] * cycle [8, 10, 25, 12, 9, 11, 24, 13]]


-- TransitiveGroup 32 2231384
private def gens2231384 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 29] * cycle [1, 28] * cycle [2, 30] * cycle [3, 31] * cycle [4, 25] * cycle [5, 24] * cycle [6, 26] * cycle [7, 27] * cycle [8, 22, 9, 23] * cycle [10, 20, 11, 21] * cycle [12, 18, 13, 19] * cycle [14, 16, 15, 17],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 16, 5, 17] * cycle [6, 18, 7, 19] * cycle [8, 29] * cycle [9, 28] * cycle [10, 30] * cycle [11, 31] * cycle [12, 27] * cycle [13, 26] * cycle [14, 25] * cycle [15, 24],
   cycle [0, 24, 1, 25] * cycle [2, 27] * cycle [3, 26] * cycle [4, 30, 5, 31] * cycle [6, 28] * cycle [7, 29] * cycle [8, 19, 9, 18] * cycle [10, 16] * cycle [11, 17] * cycle [12, 20, 13, 21] * cycle [14, 22] * cycle [15, 23],
   cycle [0, 14, 2, 13, 1, 15, 3, 12] * cycle [4, 10, 6, 9, 5, 11, 7, 8] * cycle [16, 31, 18, 28, 17, 30, 19, 29] * cycle [20, 27, 22, 24, 21, 26, 23, 25],
   cycle [0, 21, 2, 22, 1, 20, 3, 23] * cycle [4, 18, 6, 16, 5, 19, 7, 17] * cycle [8, 29, 10, 30, 9, 28, 11, 31] * cycle [12, 26, 15, 25, 13, 27, 14, 24],
   cycle [0, 7] * cycle [1, 6] * cycle [2, 5, 3, 4] * cycle [8, 15, 9, 14] * cycle [10, 13] * cycle [11, 12] * cycle [16, 22, 17, 23] * cycle [18, 20] * cycle [19, 21] * cycle [24, 30, 25, 31] * cycle [26, 28] * cycle [27, 29],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7] * cycle [5, 6] * cycle [8, 11] * cycle [9, 10] * cycle [12, 13] * cycle [14, 15] * cycle [16, 18, 17, 19] * cycle [20, 21] * cycle [26, 27] * cycle [28, 31, 29, 30],
   cycle [0, 10, 2, 9] * cycle [1, 11, 3, 8] * cycle [4, 15, 6, 12] * cycle [5, 14, 7, 13] * cycle [16, 26, 19, 24] * cycle [17, 27, 18, 25] * cycle [20, 30, 23, 28] * cycle [21, 31, 22, 29],
   cycle [0, 15, 1, 14] * cycle [2, 12] * cycle [3, 13] * cycle [4, 8, 5, 9] * cycle [6, 11] * cycle [7, 10] * cycle [16, 28, 17, 29] * cycle [18, 30] * cycle [19, 31] * cycle [20, 26, 21, 27] * cycle [22, 24] * cycle [23, 25]]


-- TransitiveGroup 32 2256146
private def gens2256146 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 27, 7, 15, 1, 26, 6, 14] * cycle [2, 25, 23, 29, 3, 24, 22, 28] * cycle [4, 13, 16, 9, 5, 12, 17, 8] * cycle [10, 20, 31, 18, 11, 21, 30, 19],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [14, 15] * cycle [20, 21] * cycle [22, 23] * cycle [28, 29],
   cycle [0, 24, 7, 28] * cycle [1, 25, 6, 29] * cycle [2, 14, 23, 26] * cycle [3, 15, 22, 27] * cycle [4, 30, 17, 11] * cycle [5, 31, 16, 10] * cycle [8, 18, 12, 20] * cycle [9, 19, 13, 21],
   cycle [0, 20] * cycle [1, 21] * cycle [2, 16, 3, 17] * cycle [4, 22, 5, 23] * cycle [6, 18] * cycle [7, 19] * cycle [8, 29, 9, 28] * cycle [10, 26] * cycle [11, 27] * cycle [12, 25, 13, 24] * cycle [14, 31] * cycle [15, 30],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [6, 7] * cycle [8, 12] * cycle [9, 13] * cycle [10, 30] * cycle [11, 31] * cycle [14, 26, 15, 27] * cycle [20, 21] * cycle [22, 23] * cycle [24, 29, 25, 28],
   cycle [0, 26, 6, 14] * cycle [1, 27, 7, 15] * cycle [2, 25, 23, 28] * cycle [3, 24, 22, 29] * cycle [4, 9, 16, 12] * cycle [5, 8, 17, 13] * cycle [10, 18, 30, 21] * cycle [11, 19, 31, 20],
   cycle [0, 23, 7, 3, 1, 22, 6, 2] * cycle [4, 18, 17, 20, 5, 19, 16, 21] * cycle [8, 31, 12, 10, 9, 30, 13, 11] * cycle [14, 24, 26, 29, 15, 25, 27, 28],
   cycle [0, 17, 1, 16] * cycle [2, 21] * cycle [3, 20] * cycle [4, 7] * cycle [5, 6] * cycle [8, 14, 9, 15] * cycle [10, 24, 11, 25] * cycle [12, 26] * cycle [13, 27] * cycle [18, 23, 19, 22] * cycle [28, 31] * cycle [29, 30],
   cycle [0, 19, 6, 21] * cycle [1, 18, 7, 20] * cycle [2, 5, 23, 17] * cycle [3, 4, 22, 16] * cycle [8, 24, 12, 28] * cycle [9, 25, 13, 29] * cycle [10, 15, 31, 27] * cycle [11, 14, 30, 26]]


-- TransitiveGroup 32 2259769
private def gens2259769 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 5, 3, 7] * cycle [1, 4, 2, 6] * cycle [8, 29, 11, 31] * cycle [9, 28, 10, 30] * cycle [12, 25, 14, 26] * cycle [13, 24, 15, 27] * cycle [16, 22, 18, 21] * cycle [17, 23, 19, 20],
   cycle [0, 15, 3, 13] * cycle [1, 14, 2, 12] * cycle [4, 26, 6, 24] * cycle [5, 27, 7, 25] * cycle [8, 21, 11, 22] * cycle [9, 20, 10, 23] * cycle [16, 30, 18, 29] * cycle [17, 31, 19, 28],
   cycle [0, 3, 1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [10, 11] * cycle [16, 19, 17, 18] * cycle [20, 23] * cycle [21, 22] * cycle [26, 27],
   cycle [0, 27, 3, 24, 1, 26, 2, 25] * cycle [4, 12, 6, 15, 5, 13, 7, 14] * cycle [8, 18, 11, 16, 9, 19, 10, 17] * cycle [20, 30, 22, 29, 21, 31, 23, 28],
   cycle [0, 25] * cycle [1, 24] * cycle [2, 26] * cycle [3, 27] * cycle [4, 15, 5, 14] * cycle [6, 12, 7, 13] * cycle [8, 17, 9, 16] * cycle [10, 19, 11, 18] * cycle [20, 31] * cycle [21, 30] * cycle [22, 29] * cycle [23, 28],
   cycle [0, 31, 1, 30] * cycle [2, 29, 3, 28] * cycle [4, 9] * cycle [5, 8] * cycle [6, 11] * cycle [7, 10] * cycle [12, 18] * cycle [13, 19] * cycle [14, 17] * cycle [15, 16] * cycle [20, 24] * cycle [21, 25] * cycle [22, 27] * cycle [23, 26],
   cycle [0, 31, 2, 29] * cycle [1, 30, 3, 28] * cycle [4, 8, 7, 10] * cycle [5, 9, 6, 11] * cycle [12, 17, 15, 19] * cycle [13, 16, 14, 18] * cycle [20, 25, 22, 27] * cycle [21, 24, 23, 26],
   cycle [0, 6, 3, 5] * cycle [1, 7, 2, 4] * cycle [8, 30, 11, 28] * cycle [9, 31, 10, 29] * cycle [12, 25, 15, 27] * cycle [13, 24, 14, 26] * cycle [16, 23, 18, 21] * cycle [17, 22, 19, 20],
   cycle [0, 11, 2, 8, 1, 10, 3, 9] * cycle [4, 31, 7, 29, 5, 30, 6, 28] * cycle [12, 23, 15, 21, 13, 22, 14, 20] * cycle [16, 24, 19, 27, 17, 25, 18, 26]]


-- TransitiveGroup 32 2373430
private def gens2373430 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 22, 17, 4, 1, 23, 16, 5] * cycle [2, 21, 19, 7, 3, 20, 18, 6] * cycle [8, 12, 27, 30] * cycle [9, 13, 26, 31] * cycle [10, 15, 25, 29] * cycle [11, 14, 24, 28],
   cycle [0, 29, 2, 30, 1, 28, 3, 31] * cycle [4, 25, 6, 27, 5, 24, 7, 26] * cycle [8, 23, 10, 20, 9, 22, 11, 21] * cycle [12, 16, 15, 19, 13, 17, 14, 18],
   cycle [0, 19, 1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20] * cycle [7, 21] * cycle [8, 24] * cycle [9, 25] * cycle [10, 26] * cycle [11, 27] * cycle [12, 30] * cycle [13, 31] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 1] * cycle [4, 23] * cycle [5, 22] * cycle [6, 21] * cycle [7, 20] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [14, 15] * cycle [18, 19] * cycle [28, 29],
   cycle [0, 13, 1, 12] * cycle [2, 14, 3, 15] * cycle [4, 10, 5, 11] * cycle [6, 8, 7, 9] * cycle [16, 31] * cycle [17, 30] * cycle [18, 28] * cycle [19, 29] * cycle [20, 26, 21, 27] * cycle [22, 24, 23, 25],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 20] * cycle [5, 21] * cycle [6, 23] * cycle [7, 22] * cycle [8, 27] * cycle [9, 26] * cycle [10, 25] * cycle [11, 24] * cycle [12, 31] * cycle [13, 30] * cycle [14, 28] * cycle [15, 29],
   cycle [0, 31, 17, 12, 1, 30, 16, 13] * cycle [2, 29, 18, 15, 3, 28, 19, 14] * cycle [4, 10, 22, 24] * cycle [5, 11, 23, 25] * cycle [6, 9, 21, 26] * cycle [7, 8, 20, 27],
   cycle [0, 10, 3, 9, 1, 11, 2, 8] * cycle [4, 12, 7, 15, 5, 13, 6, 14] * cycle [16, 25, 19, 26, 17, 24, 18, 27] * cycle [20, 28, 22, 30, 21, 29, 23, 31],
   cycle [0, 18] * cycle [1, 19] * cycle [2, 16] * cycle [3, 17] * cycle [4, 7, 5, 6] * cycle [8, 25, 9, 24] * cycle [10, 27, 11, 26] * cycle [12, 14, 13, 15] * cycle [20, 22, 21, 23] * cycle [28, 30, 29, 31]]


-- TransitiveGroup 32 2643354
private def gens2643354 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30] * cycle [1, 31] * cycle [2, 28] * cycle [3, 29] * cycle [4, 10] * cycle [5, 11] * cycle [6, 8, 7, 9] * cycle [12, 18, 13, 19] * cycle [14, 17, 15, 16] * cycle [20, 25] * cycle [21, 24] * cycle [22, 26, 23, 27],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 7, 5, 6] * cycle [10, 11] * cycle [12, 14, 13, 15] * cycle [20, 23, 21, 22] * cycle [24, 25] * cycle [28, 31, 29, 30],
   cycle [0, 19] * cycle [1, 18] * cycle [2, 16, 3, 17] * cycle [4, 23] * cycle [5, 22] * cycle [6, 20, 7, 21] * cycle [8, 26] * cycle [9, 27] * cycle [10, 25, 11, 24] * cycle [12, 28, 13, 29] * cycle [14, 31] * cycle [15, 30],
   cycle [0, 21] * cycle [1, 20] * cycle [2, 23] * cycle [3, 22] * cycle [4, 17] * cycle [5, 16] * cycle [6, 19] * cycle [7, 18] * cycle [8, 30] * cycle [9, 31] * cycle [10, 29] * cycle [11, 28] * cycle [12, 24] * cycle [13, 25] * cycle [14, 27] * cycle [15, 26],
   cycle [0, 1] * cycle [2, 3] * cycle [4, 5] * cycle [8, 26] * cycle [9, 27] * cycle [10, 24, 11, 25] * cycle [12, 29] * cycle [13, 28] * cycle [14, 31, 15, 30] * cycle [16, 17],
   cycle [0, 11, 18, 27] * cycle [1, 10, 19, 26] * cycle [2, 8, 17, 24] * cycle [3, 9, 16, 25] * cycle [4, 12, 23, 31, 5, 13, 22, 30] * cycle [6, 14, 20, 29, 7, 15, 21, 28],
   cycle [0, 22, 2, 20, 1, 23, 3, 21] * cycle [4, 16, 6, 19, 5, 17, 7, 18] * cycle [8, 15, 11, 13, 9, 14, 10, 12] * cycle [24, 28, 26, 31, 25, 29, 27, 30],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 25, 6, 27, 5, 24, 7, 26] * cycle [8, 20, 11, 23, 9, 21, 10, 22] * cycle [16, 30, 19, 29] * cycle [17, 31, 18, 28],
   cycle [0, 2, 1, 3] * cycle [4, 21, 5, 20] * cycle [6, 23] * cycle [7, 22] * cycle [8, 11] * cycle [9, 10] * cycle [12, 28] * cycle [13, 29] * cycle [14, 30, 15, 31] * cycle [16, 19] * cycle [17, 18] * cycle [24, 27, 25, 26]]


-- TransitiveGroup 32 2710103
private def gens2710103 : List (Equiv.Perm (Fin 32)) :=
  [cycle [0, 30, 2, 28, 1, 31, 3, 29] * cycle [4, 24, 6, 27, 5, 25, 7, 26] * cycle [8, 20, 10, 22] * cycle [9, 21, 11, 23] * cycle [12, 16, 15, 19] * cycle [13, 17, 14, 18],
   cycle [0, 22] * cycle [1, 23] * cycle [2, 21] * cycle [3, 20] * cycle [4, 17, 5, 16] * cycle [6, 18] * cycle [7, 19] * cycle [8, 29, 9, 28] * cycle [10, 31] * cycle [11, 30] * cycle [12, 24] * cycle [13, 25] * cycle [14, 26] * cycle [15, 27],
   cycle [0, 7, 3, 5] * cycle [1, 6, 2, 4] * cycle [8, 12, 10, 14] * cycle [9, 13, 11, 15] * cycle [16, 21, 19, 22] * cycle [17, 20, 18, 23] * cycle [24, 29, 27, 31] * cycle [25, 28, 26, 30],
   cycle [0, 12, 1, 13] * cycle [2, 14] * cycle [3, 15] * cycle [4, 10] * cycle [5, 11] * cycle [6, 9] * cycle [7, 8] * cycle [16, 30] * cycle [17, 31] * cycle [18, 29, 19, 28] * cycle [20, 27, 21, 26] * cycle [22, 24, 23, 25],
   cycle [0, 14, 2, 13] * cycle [1, 15, 3, 12] * cycle [4, 11, 6, 8] * cycle [5, 10, 7, 9] * cycle [16, 30, 18, 29] * cycle [17, 31, 19, 28] * cycle [20, 25, 22, 26] * cycle [21, 24, 23, 27],
   cycle [0, 3] * cycle [1, 2] * cycle [4, 6] * cycle [5, 7] * cycle [8, 11, 9, 10] * cycle [12, 15, 13, 14] * cycle [16, 18, 17, 19] * cycle [20, 23] * cycle [21, 22] * cycle [24, 27, 25, 26] * cycle [28, 30] * cycle [29, 31],
   cycle [0, 8, 2, 10, 1, 9, 3, 11] * cycle [4, 13, 6, 15, 5, 12, 7, 14] * cycle [16, 27, 19, 25, 17, 26, 18, 24] * cycle [20, 29, 22, 31, 21, 28, 23, 30],
   cycle [0, 10, 3, 9, 1, 11, 2, 8] * cycle [4, 14, 6, 13, 5, 15, 7, 12] * cycle [16, 24, 18, 26, 17, 25, 19, 27] * cycle [20, 31, 22, 28, 21, 30, 23, 29],
   cycle [0, 6, 1, 7] * cycle [2, 4] * cycle [3, 5] * cycle [8, 12] * cycle [9, 13] * cycle [10, 14, 11, 15] * cycle [16, 20, 17, 21] * cycle [18, 23] * cycle [19, 22] * cycle [24, 29] * cycle [25, 28] * cycle [26, 31, 27, 30]]



private def partThree : List (List (Equiv.Perm (Fin 32))) :=
  [gens955207,
   gens955209,
   gens968313,
   gens968315,
   gens1118646,
   gens1698755,
   gens1866950,
   gens1997509,
   gens1997512,
   gens1997570,
   gens2028187,
   gens2050300,
   gens2124939,
   gens2231384,
   gens2256146,
   gens2259769,
   gens2373430,
   gens2643354,
   gens2710103]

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
private theorem c955209 : RankWitness (model gens955209) :=
  cyclic_witness gens955209 [2]
    ![0, 8, 16, 24, 0, 0, 0]
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3]
    ![0, 4, 2, 6, 3, 7, 5, 1, 0, 4, 6, 2, 1, 5, 3, 7, 0, 4, 2, 6, 7, 3, 1, 5, 0, 4, 6, 2, 3, 7, 5, 1]
    (by decide +kernel)

private theorem c968313 : RankWitness (model gens968313) :=
  cyclic_witness gens968313 [0]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 2, 6, 1, 5, 3, 7, 1, 5, 7, 3, 7, 3, 5, 1, 5, 1, 7, 3, 6, 2, 6, 2]
    (by decide +kernel)

private theorem c1698755 : RankWitness (model gens1698755) :=
  cyclic_witness gens1698755 [6]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 0, 0, 1, 1, 3, 3, 2, 2, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 5, 1, 7, 3, 1, 5, 1, 5, 6, 2, 3, 7, 6, 2, 3, 7, 5, 1, 7, 3, 6, 2]
    (by decide +kernel)

private theorem c1997509 : RankWitness (model gens1997509) :=
  cyclic_witness gens1997509 [5]
    ![0, 4, 8, 24, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 6, 2, 0, 4, 2, 6, 1, 5, 7, 3, 5, 1, 3, 7, 1, 5, 3, 7, 0, 4, 6, 2, 7, 3, 5, 1]
    (by decide +kernel)

private theorem c1997512 : RankWitness (model gens1997512) :=
  cyclic_witness gens1997512 [1]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3, 1, 1, 0, 0, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 6, 2, 3, 7, 7, 3, 1, 5, 5, 1, 5, 1, 1, 5, 3, 7, 7, 3, 6, 2, 6, 2]
    (by decide +kernel)

private theorem c1997570 : RankWitness (model gens1997570) :=
  cyclic_witness gens1997570 [4]
    ![0, 2, 12, 14, 0, 0, 0]
    ![0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 1, 1, 0, 0]
    ![0, 4, 0, 4, 3, 7, 7, 3, 2, 6, 6, 2, 0, 4, 0, 4, 3, 7, 7, 3, 6, 2, 2, 6, 5, 1, 1, 5, 5, 1, 1, 5]
    (by decide +kernel)

private theorem c2028187 : RankWitness (model gens2028187) :=
  cyclic_witness gens2028187 [4]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 1, 1, 0, 0, 3, 3, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3, 3, 3, 2, 2]
    ![0, 4, 0, 4, 0, 4, 0, 4, 6, 2, 2, 6, 1, 5, 5, 1, 5, 1, 1, 5, 3, 7, 7, 3, 7, 3, 7, 3, 2, 6, 2, 6]
    (by decide +kernel)

private theorem c2050300 : RankWitness (model gens2050300) :=
  cyclic_witness gens2050300 [1]
    ![0, 4, 8, 16, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3]
    ![0, 4, 2, 6, 0, 4, 2, 6, 0, 4, 2, 6, 1, 5, 3, 7, 0, 4, 2, 6, 1, 5, 7, 3, 5, 1, 3, 7, 3, 7, 5, 1]
    (by decide +kernel)

private theorem c2124939 : RankWitness (model gens2124939) :=
  cyclic_witness gens2124939 [1]
    ![0, 2, 4, 6, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 2, 2, 0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0]
    ![0, 4, 0, 4, 0, 4, 0, 4, 1, 5, 6, 2, 1, 5, 5, 1, 2, 6, 3, 7, 1, 5, 2, 6, 3, 7, 7, 3, 3, 7, 6, 2]
    (by decide +kernel)

private theorem c2231384 : RankWitness (model gens2231384) :=
  cyclic_witness gens2231384 [3]
    ![0, 4, 16, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]
    ![0, 4, 2, 6, 0, 4, 2, 6, 7, 3, 1, 5, 7, 3, 1, 5, 0, 4, 2, 6, 0, 4, 2, 6, 3, 7, 5, 1, 3, 7, 5, 1]
    (by decide +kernel)

private theorem c2256146 : RankWitness (model gens2256146) :=
  cyclic_witness gens2256146 [0]
    ![0, 2, 4, 10, 0, 0, 0]
    ![0, 0, 1, 1, 2, 2, 0, 0, 2, 2, 3, 3, 2, 2, 0, 0, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1, 0, 0, 1, 1, 3, 3]
    ![0, 4, 0, 4, 0, 4, 6, 2, 7, 3, 0, 4, 5, 1, 7, 3, 2, 6, 3, 7, 1, 5, 6, 2, 5, 1, 5, 1, 7, 3, 6, 2]
    (by decide +kernel)

private theorem c2259769 : RankWitness (model gens2259769) :=
  cyclic_witness gens2259769 [3]
    ![0, 4, 8, 20, 0, 0, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 0, 3, 3, 3, 3]
    ![0, 4, 6, 2, 0, 4, 2, 6, 0, 4, 6, 2, 1, 5, 7, 3, 3, 7, 1, 5, 0, 4, 2, 6, 3, 7, 5, 1, 7, 3, 1, 5]
    (by decide +kernel)

private theorem c2373430 : RankWitness (model gens2373430) :=
  cyclic_witness gens2373430 [0]
    ![0, 2, 8, 9, 10, 11, 0]
    ![0, 0, 1, 1, 0, 0, 1, 1, 2, 3, 4, 5, 2, 3, 5, 4, 0, 0, 1, 1, 1, 1, 0, 0, 5, 4, 3, 2, 5, 4, 2, 3]
    ![0, 4, 0, 4, 3, 7, 7, 3, 0, 0, 0, 0, 1, 1, 1, 1, 6, 2, 6, 2, 5, 1, 1, 5, 2, 2, 2, 2, 3, 3, 3, 3]
    (by decide +kernel)

private theorem c2643354 : RankWitness (model gens2643354) :=
  cyclic_witness gens2643354 [5]
    ![0, 1, 2, 3, 4, 6, 0]
    ![0, 1, 2, 3, 4, 4, 5, 5, 2, 3, 1, 0, 4, 4, 5, 5, 3, 2, 0, 1, 5, 5, 4, 4, 2, 3, 1, 0, 5, 5, 4, 4]
    ![0, 0, 0, 0, 0, 4, 0, 4, 1, 1, 1, 1, 1, 5, 1, 5, 2, 2, 2, 2, 2, 6, 6, 2, 3, 3, 3, 3, 7, 3, 7, 3]
    (by decide +kernel)

private theorem c2710103 : RankWitness (model gens2710103) :=
  cyclic_witness gens2710103 [0]
    ![0, 4, 8, 9, 12, 13, 0]
    ![0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 2, 3, 4, 5, 5, 4, 4, 5, 5, 4, 2, 3, 2, 3, 1, 1, 1, 1, 0, 0, 0, 0]
    ![0, 4, 2, 6, 0, 4, 2, 6, 0, 0, 2, 2, 0, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 3, 1, 5, 7, 3, 3, 7, 1, 5]
    (by decide +kernel)

private def c955207Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[4]], [[2]]], ![[[5]], []]]
private def c955207Table : Tables :=
  fun i j x => ((![![[![31, 30, 28, 29, 25, 24, 26, 27, 19, 18, 16, 17, 21, 20, 22, 23, 11, 10, 8, 9, 13, 12, 14, 15, 4, 5, 7, 6, 2, 3, 1, 0]], [![10, 11, 9, 8, 15, 14, 12, 13, 2, 3, 1, 0, 7, 6, 4, 5, 30, 31, 29, 28, 26, 27, 25, 24, 22, 23, 21, 20, 18, 19, 17, 16]]], ![[![4, 5, 7, 6, 2, 3, 1, 0, 13, 12, 14, 15, 10, 11, 9, 8, 22, 23, 21, 20, 16, 17, 19, 18, 28, 29, 31, 30, 27, 26, 24, 25]], []]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c955207TableSpec : ∀ i j x,
    ((c955207Words i j).map (fun a => (word gens955207 a)⁻¹ x)) = c955207Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c955207Ins : Fin 49 → ℕ :=
  ![4406636445696, 1116691496960, 70437463654400, 18141941858304, 17179869184, 1151051235328, 4398046511104, 4294967296, 17592186044416, 274877906944, 68719476736, 70574902607872, 78273027388778752, 90146901077895424, 78256294202048256, 90142863802804480, 70871255394560, 72128465293322496, 21416082826395754, 73553982118734229, 4503599627370496, 1125899906842624, 92398700891580672, 77710077435357440, 281474976710656, 73254365200165140, 73202071171541314, 72128465293322512, 21486382851096650, 77705670798911746, 281474976710657, 5806801633792, 279172884480, 78273886388088576, 274877915136, 90148052129131264, 17179869440, 1413052323328, 4672925532160, 4398046576640, 78273023093942528, 90142795087522048, 296361088512, 21697556913914005, 5647641878724608, 1125900175278080, 92399818119948544, 72058027846445312, 21416082859950186]
private def c955207Outs : Fin 49 → Fin 64 :=
  ![1, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63]
private theorem c955207Row0 : rowsOK c955207Table c955207Ins c955207Outs 0 = true := by decide +kernel
private theorem c955207Row1 : rowsOK c955207Table c955207Ins c955207Outs 1 = true := by decide +kernel
private theorem c955207Row2 : rowsOK c955207Table c955207Ins c955207Outs 2 = true := by decide +kernel
private theorem c955207Row3 : rowsOK c955207Table c955207Ins c955207Outs 3 = true := by decide +kernel
private theorem c955207Row4 : rowsOK c955207Table c955207Ins c955207Outs 4 = true := by decide +kernel
private theorem c955207Row5 : rowsOK c955207Table c955207Ins c955207Outs 5 = true := by decide +kernel
private theorem c955207Row6 : rowsOK c955207Table c955207Ins c955207Outs 6 = true := by decide +kernel
private theorem c955207Row7 : rowsOK c955207Table c955207Ins c955207Outs 7 = true := by decide +kernel
private theorem c955207Row8 : rowsOK c955207Table c955207Ins c955207Outs 8 = true := by decide +kernel
private theorem c955207Row9 : rowsOK c955207Table c955207Ins c955207Outs 9 = true := by decide +kernel
private theorem c955207Row10 : rowsOK c955207Table c955207Ins c955207Outs 10 = true := by decide +kernel
private theorem c955207Row11 : rowsOK c955207Table c955207Ins c955207Outs 11 = true := by decide +kernel
private theorem c955207Row12 : rowsOK c955207Table c955207Ins c955207Outs 12 = true := by decide +kernel
private theorem c955207Row13 : rowsOK c955207Table c955207Ins c955207Outs 13 = true := by decide +kernel
private theorem c955207Row14 : rowsOK c955207Table c955207Ins c955207Outs 14 = true := by decide +kernel
private theorem c955207Row15 : rowsOK c955207Table c955207Ins c955207Outs 15 = true := by decide +kernel
private theorem c955207Row16 : rowsOK c955207Table c955207Ins c955207Outs 16 = true := by decide +kernel
private theorem c955207Row17 : rowsOK c955207Table c955207Ins c955207Outs 17 = true := by decide +kernel
private theorem c955207Row18 : rowsOK c955207Table c955207Ins c955207Outs 18 = true := by decide +kernel
private theorem c955207Row19 : rowsOK c955207Table c955207Ins c955207Outs 19 = true := by decide +kernel
private theorem c955207Row20 : rowsOK c955207Table c955207Ins c955207Outs 20 = true := by decide +kernel
private theorem c955207Row21 : rowsOK c955207Table c955207Ins c955207Outs 21 = true := by decide +kernel
private theorem c955207Row22 : rowsOK c955207Table c955207Ins c955207Outs 22 = true := by decide +kernel
private theorem c955207Row23 : rowsOK c955207Table c955207Ins c955207Outs 23 = true := by decide +kernel
private theorem c955207Row24 : rowsOK c955207Table c955207Ins c955207Outs 24 = true := by decide +kernel
private theorem c955207Row25 : rowsOK c955207Table c955207Ins c955207Outs 25 = true := by decide +kernel
private theorem c955207Row26 : rowsOK c955207Table c955207Ins c955207Outs 26 = true := by decide +kernel
private theorem c955207Row27 : rowsOK c955207Table c955207Ins c955207Outs 27 = true := by decide +kernel
private theorem c955207Row28 : rowsOK c955207Table c955207Ins c955207Outs 28 = true := by decide +kernel
private theorem c955207Row29 : rowsOK c955207Table c955207Ins c955207Outs 29 = true := by decide +kernel
private theorem c955207Row30 : rowsOK c955207Table c955207Ins c955207Outs 30 = true := by decide +kernel
private theorem c955207Row31 : rowsOK c955207Table c955207Ins c955207Outs 31 = true := by decide +kernel
private theorem c955207Row32 : rowsOK c955207Table c955207Ins c955207Outs 32 = true := by decide +kernel
private theorem c955207Row33 : rowsOK c955207Table c955207Ins c955207Outs 33 = true := by decide +kernel
private theorem c955207Row34 : rowsOK c955207Table c955207Ins c955207Outs 34 = true := by decide +kernel
private theorem c955207Row35 : rowsOK c955207Table c955207Ins c955207Outs 35 = true := by decide +kernel
private theorem c955207Row36 : rowsOK c955207Table c955207Ins c955207Outs 36 = true := by decide +kernel
private theorem c955207Row37 : rowsOK c955207Table c955207Ins c955207Outs 37 = true := by decide +kernel
private theorem c955207Row38 : rowsOK c955207Table c955207Ins c955207Outs 38 = true := by decide +kernel
private theorem c955207Row39 : rowsOK c955207Table c955207Ins c955207Outs 39 = true := by decide +kernel
private theorem c955207Row40 : rowsOK c955207Table c955207Ins c955207Outs 40 = true := by decide +kernel
private theorem c955207Row41 : rowsOK c955207Table c955207Ins c955207Outs 41 = true := by decide +kernel
private theorem c955207Row42 : rowsOK c955207Table c955207Ins c955207Outs 42 = true := by decide +kernel
private theorem c955207Row43 : rowsOK c955207Table c955207Ins c955207Outs 43 = true := by decide +kernel
private theorem c955207Row44 : rowsOK c955207Table c955207Ins c955207Outs 44 = true := by decide +kernel
private theorem c955207Row45 : rowsOK c955207Table c955207Ins c955207Outs 45 = true := by decide +kernel
private theorem c955207Row46 : rowsOK c955207Table c955207Ins c955207Outs 46 = true := by decide +kernel
private theorem c955207Row47 : rowsOK c955207Table c955207Ins c955207Outs 47 = true := by decide +kernel
private theorem c955207Row48 : rowsOK c955207Table c955207Ins c955207Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c955207 : RankWitness (model gens955207) := by
  apply witness_of_rows gens955207 c955207Words c955207Table c955207TableSpec c955207Ins c955207Outs
  intro i
  fin_cases i
  · exact c955207Row0
  · exact c955207Row1
  · exact c955207Row2
  · exact c955207Row3
  · exact c955207Row4
  · exact c955207Row5
  · exact c955207Row6
  · exact c955207Row7
  · exact c955207Row8
  · exact c955207Row9
  · exact c955207Row10
  · exact c955207Row11
  · exact c955207Row12
  · exact c955207Row13
  · exact c955207Row14
  · exact c955207Row15
  · exact c955207Row16
  · exact c955207Row17
  · exact c955207Row18
  · exact c955207Row19
  · exact c955207Row20
  · exact c955207Row21
  · exact c955207Row22
  · exact c955207Row23
  · exact c955207Row24
  · exact c955207Row25
  · exact c955207Row26
  · exact c955207Row27
  · exact c955207Row28
  · exact c955207Row29
  · exact c955207Row30
  · exact c955207Row31
  · exact c955207Row32
  · exact c955207Row33
  · exact c955207Row34
  · exact c955207Row35
  · exact c955207Row36
  · exact c955207Row37
  · exact c955207Row38
  · exact c955207Row39
  · exact c955207Row40
  · exact c955207Row41
  · exact c955207Row42
  · exact c955207Row43
  · exact c955207Row44
  · exact c955207Row45
  · exact c955207Row46
  · exact c955207Row47
  · exact c955207Row48

private def c968315Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[], [[7, 7, 1, 6, 0, 2, 8, 0], [8, 3, 1, 2, 7, 6]]], ![[[1, 7, 5, 3, 3], [0]], [[8]]]]
private def c968315Table : Tables :=
  fun i j x => ((![![[], [![20, 21, 22, 23, 19, 18, 17, 16, 13, 12, 15, 14, 8, 9, 11, 10, 6, 7, 5, 4, 1, 0, 2, 3, 30, 31, 29, 28, 26, 27, 24, 25], ![16, 17, 25, 24, 22, 23, 12, 13, 26, 27, 19, 18, 29, 28, 4, 5, 9, 8, 3, 2, 7, 6, 30, 31, 11, 10, 1, 0, 20, 21, 14, 15]]], ![[![29, 28, 30, 31, 11, 10, 9, 8, 6, 7, 5, 4, 17, 16, 19, 18, 12, 13, 15, 14, 26, 27, 24, 25, 22, 23, 21, 20, 0, 1, 2, 3], ![10, 11, 8, 9, 7, 6, 5, 4, 2, 3, 0, 1, 22, 23, 20, 21, 18, 19, 16, 17, 14, 15, 12, 13, 26, 27, 24, 25, 31, 30, 29, 28]], [![7, 6, 4, 5, 10, 11, 8, 9, 29, 28, 30, 31, 16, 17, 19, 18, 21, 20, 23, 22, 26, 27, 25, 24, 15, 14, 13, 12, 0, 1, 2, 3]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c968315TableSpec : ∀ i j x,
    ((c968315Words i j).map (fun a => (word gens968315 a)⁻¹ x)) = c968315Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c968315Ins : Fin 49 → ℕ :=
  ![91268261212008448, 127860008184320000, 18295873486327808, 897201492197376, 129865517394563072, 72444622146379776, 1152922883291352256, 1152921921218678400, 2267742732672, 4123168607424, 1152925717969766404, 1152925803869112520, 1152932229140187344, 8246337209568, 2207613192338, 1152925352897545313, 132117317208788992, 27338257115615232, 55556123539419136, 111991856369631232, 1152925632070419520, 1152923433047166400, 1152921783779723904, 1152925632070421568, 1024, 1152921783779723392, 1152923433047166144, 1088, 1152925632070421696, 1152921783779723424, 1152923433047166160, 316659351158784, 127613717581008896, 18014398509879296, 18014398509617152, 127613717581533184, 316659351224320, 131072, 147456, 316659351257088, 18014398509613056, 127613717581541376, 4194304, 316659359547392, 18014398511976448, 127613717582057472, 1152921783779723425, 1152923433047166162, 1092]
private def c968315Outs : Fin 49 → Fin 64 :=
  ![5, 6, 7, 9, 10, 11, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private theorem c968315Row0 : rowsOK c968315Table c968315Ins c968315Outs 0 = true := by decide +kernel
private theorem c968315Row1 : rowsOK c968315Table c968315Ins c968315Outs 1 = true := by decide +kernel
private theorem c968315Row2 : rowsOK c968315Table c968315Ins c968315Outs 2 = true := by decide +kernel
private theorem c968315Row3 : rowsOK c968315Table c968315Ins c968315Outs 3 = true := by decide +kernel
private theorem c968315Row4 : rowsOK c968315Table c968315Ins c968315Outs 4 = true := by decide +kernel
private theorem c968315Row5 : rowsOK c968315Table c968315Ins c968315Outs 5 = true := by decide +kernel
private theorem c968315Row6 : rowsOK c968315Table c968315Ins c968315Outs 6 = true := by decide +kernel
private theorem c968315Row7 : rowsOK c968315Table c968315Ins c968315Outs 7 = true := by decide +kernel
private theorem c968315Row8 : rowsOK c968315Table c968315Ins c968315Outs 8 = true := by decide +kernel
private theorem c968315Row9 : rowsOK c968315Table c968315Ins c968315Outs 9 = true := by decide +kernel
private theorem c968315Row10 : rowsOK c968315Table c968315Ins c968315Outs 10 = true := by decide +kernel
private theorem c968315Row11 : rowsOK c968315Table c968315Ins c968315Outs 11 = true := by decide +kernel
private theorem c968315Row12 : rowsOK c968315Table c968315Ins c968315Outs 12 = true := by decide +kernel
private theorem c968315Row13 : rowsOK c968315Table c968315Ins c968315Outs 13 = true := by decide +kernel
private theorem c968315Row14 : rowsOK c968315Table c968315Ins c968315Outs 14 = true := by decide +kernel
private theorem c968315Row15 : rowsOK c968315Table c968315Ins c968315Outs 15 = true := by decide +kernel
private theorem c968315Row16 : rowsOK c968315Table c968315Ins c968315Outs 16 = true := by decide +kernel
private theorem c968315Row17 : rowsOK c968315Table c968315Ins c968315Outs 17 = true := by decide +kernel
private theorem c968315Row18 : rowsOK c968315Table c968315Ins c968315Outs 18 = true := by decide +kernel
private theorem c968315Row19 : rowsOK c968315Table c968315Ins c968315Outs 19 = true := by decide +kernel
private theorem c968315Row20 : rowsOK c968315Table c968315Ins c968315Outs 20 = true := by decide +kernel
private theorem c968315Row21 : rowsOK c968315Table c968315Ins c968315Outs 21 = true := by decide +kernel
private theorem c968315Row22 : rowsOK c968315Table c968315Ins c968315Outs 22 = true := by decide +kernel
private theorem c968315Row23 : rowsOK c968315Table c968315Ins c968315Outs 23 = true := by decide +kernel
private theorem c968315Row24 : rowsOK c968315Table c968315Ins c968315Outs 24 = true := by decide +kernel
private theorem c968315Row25 : rowsOK c968315Table c968315Ins c968315Outs 25 = true := by decide +kernel
private theorem c968315Row26 : rowsOK c968315Table c968315Ins c968315Outs 26 = true := by decide +kernel
private theorem c968315Row27 : rowsOK c968315Table c968315Ins c968315Outs 27 = true := by decide +kernel
private theorem c968315Row28 : rowsOK c968315Table c968315Ins c968315Outs 28 = true := by decide +kernel
private theorem c968315Row29 : rowsOK c968315Table c968315Ins c968315Outs 29 = true := by decide +kernel
private theorem c968315Row30 : rowsOK c968315Table c968315Ins c968315Outs 30 = true := by decide +kernel
private theorem c968315Row31 : rowsOK c968315Table c968315Ins c968315Outs 31 = true := by decide +kernel
private theorem c968315Row32 : rowsOK c968315Table c968315Ins c968315Outs 32 = true := by decide +kernel
private theorem c968315Row33 : rowsOK c968315Table c968315Ins c968315Outs 33 = true := by decide +kernel
private theorem c968315Row34 : rowsOK c968315Table c968315Ins c968315Outs 34 = true := by decide +kernel
private theorem c968315Row35 : rowsOK c968315Table c968315Ins c968315Outs 35 = true := by decide +kernel
private theorem c968315Row36 : rowsOK c968315Table c968315Ins c968315Outs 36 = true := by decide +kernel
private theorem c968315Row37 : rowsOK c968315Table c968315Ins c968315Outs 37 = true := by decide +kernel
private theorem c968315Row38 : rowsOK c968315Table c968315Ins c968315Outs 38 = true := by decide +kernel
private theorem c968315Row39 : rowsOK c968315Table c968315Ins c968315Outs 39 = true := by decide +kernel
private theorem c968315Row40 : rowsOK c968315Table c968315Ins c968315Outs 40 = true := by decide +kernel
private theorem c968315Row41 : rowsOK c968315Table c968315Ins c968315Outs 41 = true := by decide +kernel
private theorem c968315Row42 : rowsOK c968315Table c968315Ins c968315Outs 42 = true := by decide +kernel
private theorem c968315Row43 : rowsOK c968315Table c968315Ins c968315Outs 43 = true := by decide +kernel
private theorem c968315Row44 : rowsOK c968315Table c968315Ins c968315Outs 44 = true := by decide +kernel
private theorem c968315Row45 : rowsOK c968315Table c968315Ins c968315Outs 45 = true := by decide +kernel
private theorem c968315Row46 : rowsOK c968315Table c968315Ins c968315Outs 46 = true := by decide +kernel
private theorem c968315Row47 : rowsOK c968315Table c968315Ins c968315Outs 47 = true := by decide +kernel
private theorem c968315Row48 : rowsOK c968315Table c968315Ins c968315Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c968315 : RankWitness (model gens968315) := by
  apply witness_of_rows gens968315 c968315Words c968315Table c968315TableSpec c968315Ins c968315Outs
  intro i
  fin_cases i
  · exact c968315Row0
  · exact c968315Row1
  · exact c968315Row2
  · exact c968315Row3
  · exact c968315Row4
  · exact c968315Row5
  · exact c968315Row6
  · exact c968315Row7
  · exact c968315Row8
  · exact c968315Row9
  · exact c968315Row10
  · exact c968315Row11
  · exact c968315Row12
  · exact c968315Row13
  · exact c968315Row14
  · exact c968315Row15
  · exact c968315Row16
  · exact c968315Row17
  · exact c968315Row18
  · exact c968315Row19
  · exact c968315Row20
  · exact c968315Row21
  · exact c968315Row22
  · exact c968315Row23
  · exact c968315Row24
  · exact c968315Row25
  · exact c968315Row26
  · exact c968315Row27
  · exact c968315Row28
  · exact c968315Row29
  · exact c968315Row30
  · exact c968315Row31
  · exact c968315Row32
  · exact c968315Row33
  · exact c968315Row34
  · exact c968315Row35
  · exact c968315Row36
  · exact c968315Row37
  · exact c968315Row38
  · exact c968315Row39
  · exact c968315Row40
  · exact c968315Row41
  · exact c968315Row42
  · exact c968315Row43
  · exact c968315Row44
  · exact c968315Row45
  · exact c968315Row46
  · exact c968315Row47
  · exact c968315Row48

private def c1118646Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[1]], [[6]]], ![[[0]], [[2, 0]]]]
private def c1118646Table : Tables :=
  fun i j x => ((![![[![28, 29, 31, 30, 11, 10, 8, 9, 7, 6, 4, 5, 18, 19, 17, 16, 14, 15, 13, 12, 25, 24, 26, 27, 21, 20, 22, 23, 0, 1, 3, 2]], [![14, 15, 12, 13, 25, 24, 26, 27, 22, 23, 20, 21, 2, 3, 0, 1, 29, 28, 30, 31, 11, 10, 9, 8, 4, 5, 7, 6, 17, 16, 18, 19]]], ![[![18, 19, 17, 16, 23, 22, 20, 21, 25, 24, 27, 26, 29, 28, 31, 30, 2, 3, 1, 0, 6, 7, 5, 4, 9, 8, 11, 10, 12, 13, 14, 15]], [![10, 11, 8, 9, 29, 28, 31, 30, 2, 3, 0, 1, 23, 22, 21, 20, 25, 24, 27, 26, 15, 14, 13, 12, 16, 17, 18, 19, 4, 5, 6, 7]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1118646TableSpec : ∀ i j x,
    ((c1118646Words i j).map (fun a => (word gens1118646 a)⁻¹ x)) = c1118646Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1118646Ins : Fin 49 → ℕ :=
  ![366394898294321242, 71305248, 5764619249642414176, 18875008, 4653141798682624, 6125064801132001416, 5842767996443001386, 1153171970200748240, 4613238279832174802, 6052895706566922384, 5764641312891515120, 5838123659327275562, 4402341478400, 5770564453976345170, 1116691496960, 5764623651985989856, 5838123659313643754, 5766192804401349202, 1116699885584, 347699081458419, 5837104849070696984, 6053011575130337440, 5766262624463504094, 360775587523803786, 1229671861802106912, 1320815554204353, 4611870883484540960, 17179869184, 4685300276132022514, 4294967296, 6058491549673371808, 17592186044432, 5764944524426973715, 1153170578622939328, 5842627258939965674, 5766262624463504090, 4613238279832305874, 6052895706567184528, 347699081458418, 18875072, 1153100209878761664, 5692465125006017, 16, 1226541974187878418, 17179869440, 6054137475037442208, 4366273568, 5764623720705466592, 5837122440989088267]
private def c1118646Outs : Fin 49 → Fin 64 :=
  ![3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61]
private theorem c1118646Row0 : rowsOK c1118646Table c1118646Ins c1118646Outs 0 = true := by decide +kernel
private theorem c1118646Row1 : rowsOK c1118646Table c1118646Ins c1118646Outs 1 = true := by decide +kernel
private theorem c1118646Row2 : rowsOK c1118646Table c1118646Ins c1118646Outs 2 = true := by decide +kernel
private theorem c1118646Row3 : rowsOK c1118646Table c1118646Ins c1118646Outs 3 = true := by decide +kernel
private theorem c1118646Row4 : rowsOK c1118646Table c1118646Ins c1118646Outs 4 = true := by decide +kernel
private theorem c1118646Row5 : rowsOK c1118646Table c1118646Ins c1118646Outs 5 = true := by decide +kernel
private theorem c1118646Row6 : rowsOK c1118646Table c1118646Ins c1118646Outs 6 = true := by decide +kernel
private theorem c1118646Row7 : rowsOK c1118646Table c1118646Ins c1118646Outs 7 = true := by decide +kernel
private theorem c1118646Row8 : rowsOK c1118646Table c1118646Ins c1118646Outs 8 = true := by decide +kernel
private theorem c1118646Row9 : rowsOK c1118646Table c1118646Ins c1118646Outs 9 = true := by decide +kernel
private theorem c1118646Row10 : rowsOK c1118646Table c1118646Ins c1118646Outs 10 = true := by decide +kernel
private theorem c1118646Row11 : rowsOK c1118646Table c1118646Ins c1118646Outs 11 = true := by decide +kernel
private theorem c1118646Row12 : rowsOK c1118646Table c1118646Ins c1118646Outs 12 = true := by decide +kernel
private theorem c1118646Row13 : rowsOK c1118646Table c1118646Ins c1118646Outs 13 = true := by decide +kernel
private theorem c1118646Row14 : rowsOK c1118646Table c1118646Ins c1118646Outs 14 = true := by decide +kernel
private theorem c1118646Row15 : rowsOK c1118646Table c1118646Ins c1118646Outs 15 = true := by decide +kernel
private theorem c1118646Row16 : rowsOK c1118646Table c1118646Ins c1118646Outs 16 = true := by decide +kernel
private theorem c1118646Row17 : rowsOK c1118646Table c1118646Ins c1118646Outs 17 = true := by decide +kernel
private theorem c1118646Row18 : rowsOK c1118646Table c1118646Ins c1118646Outs 18 = true := by decide +kernel
private theorem c1118646Row19 : rowsOK c1118646Table c1118646Ins c1118646Outs 19 = true := by decide +kernel
private theorem c1118646Row20 : rowsOK c1118646Table c1118646Ins c1118646Outs 20 = true := by decide +kernel
private theorem c1118646Row21 : rowsOK c1118646Table c1118646Ins c1118646Outs 21 = true := by decide +kernel
private theorem c1118646Row22 : rowsOK c1118646Table c1118646Ins c1118646Outs 22 = true := by decide +kernel
private theorem c1118646Row23 : rowsOK c1118646Table c1118646Ins c1118646Outs 23 = true := by decide +kernel
private theorem c1118646Row24 : rowsOK c1118646Table c1118646Ins c1118646Outs 24 = true := by decide +kernel
private theorem c1118646Row25 : rowsOK c1118646Table c1118646Ins c1118646Outs 25 = true := by decide +kernel
private theorem c1118646Row26 : rowsOK c1118646Table c1118646Ins c1118646Outs 26 = true := by decide +kernel
private theorem c1118646Row27 : rowsOK c1118646Table c1118646Ins c1118646Outs 27 = true := by decide +kernel
private theorem c1118646Row28 : rowsOK c1118646Table c1118646Ins c1118646Outs 28 = true := by decide +kernel
private theorem c1118646Row29 : rowsOK c1118646Table c1118646Ins c1118646Outs 29 = true := by decide +kernel
private theorem c1118646Row30 : rowsOK c1118646Table c1118646Ins c1118646Outs 30 = true := by decide +kernel
private theorem c1118646Row31 : rowsOK c1118646Table c1118646Ins c1118646Outs 31 = true := by decide +kernel
private theorem c1118646Row32 : rowsOK c1118646Table c1118646Ins c1118646Outs 32 = true := by decide +kernel
private theorem c1118646Row33 : rowsOK c1118646Table c1118646Ins c1118646Outs 33 = true := by decide +kernel
private theorem c1118646Row34 : rowsOK c1118646Table c1118646Ins c1118646Outs 34 = true := by decide +kernel
private theorem c1118646Row35 : rowsOK c1118646Table c1118646Ins c1118646Outs 35 = true := by decide +kernel
private theorem c1118646Row36 : rowsOK c1118646Table c1118646Ins c1118646Outs 36 = true := by decide +kernel
private theorem c1118646Row37 : rowsOK c1118646Table c1118646Ins c1118646Outs 37 = true := by decide +kernel
private theorem c1118646Row38 : rowsOK c1118646Table c1118646Ins c1118646Outs 38 = true := by decide +kernel
private theorem c1118646Row39 : rowsOK c1118646Table c1118646Ins c1118646Outs 39 = true := by decide +kernel
private theorem c1118646Row40 : rowsOK c1118646Table c1118646Ins c1118646Outs 40 = true := by decide +kernel
private theorem c1118646Row41 : rowsOK c1118646Table c1118646Ins c1118646Outs 41 = true := by decide +kernel
private theorem c1118646Row42 : rowsOK c1118646Table c1118646Ins c1118646Outs 42 = true := by decide +kernel
private theorem c1118646Row43 : rowsOK c1118646Table c1118646Ins c1118646Outs 43 = true := by decide +kernel
private theorem c1118646Row44 : rowsOK c1118646Table c1118646Ins c1118646Outs 44 = true := by decide +kernel
private theorem c1118646Row45 : rowsOK c1118646Table c1118646Ins c1118646Outs 45 = true := by decide +kernel
private theorem c1118646Row46 : rowsOK c1118646Table c1118646Ins c1118646Outs 46 = true := by decide +kernel
private theorem c1118646Row47 : rowsOK c1118646Table c1118646Ins c1118646Outs 47 = true := by decide +kernel
private theorem c1118646Row48 : rowsOK c1118646Table c1118646Ins c1118646Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1118646 : RankWitness (model gens1118646) := by
  apply witness_of_rows gens1118646 c1118646Words c1118646Table c1118646TableSpec c1118646Ins c1118646Outs
  intro i
  fin_cases i
  · exact c1118646Row0
  · exact c1118646Row1
  · exact c1118646Row2
  · exact c1118646Row3
  · exact c1118646Row4
  · exact c1118646Row5
  · exact c1118646Row6
  · exact c1118646Row7
  · exact c1118646Row8
  · exact c1118646Row9
  · exact c1118646Row10
  · exact c1118646Row11
  · exact c1118646Row12
  · exact c1118646Row13
  · exact c1118646Row14
  · exact c1118646Row15
  · exact c1118646Row16
  · exact c1118646Row17
  · exact c1118646Row18
  · exact c1118646Row19
  · exact c1118646Row20
  · exact c1118646Row21
  · exact c1118646Row22
  · exact c1118646Row23
  · exact c1118646Row24
  · exact c1118646Row25
  · exact c1118646Row26
  · exact c1118646Row27
  · exact c1118646Row28
  · exact c1118646Row29
  · exact c1118646Row30
  · exact c1118646Row31
  · exact c1118646Row32
  · exact c1118646Row33
  · exact c1118646Row34
  · exact c1118646Row35
  · exact c1118646Row36
  · exact c1118646Row37
  · exact c1118646Row38
  · exact c1118646Row39
  · exact c1118646Row40
  · exact c1118646Row41
  · exact c1118646Row42
  · exact c1118646Row43
  · exact c1118646Row44
  · exact c1118646Row45
  · exact c1118646Row46
  · exact c1118646Row47
  · exact c1118646Row48

private def c1866950Words : Fin 2 → Fin 2 → List (List ℕ) :=
  ![![[[4], [6, 4, 4], [3]], [[3]]], ![[[6]], [[0]]]]
private def c1866950Table : Tables :=
  fun i j x => ((![![[![21, 20, 23, 22, 17, 16, 19, 18, 27, 26, 25, 24, 31, 30, 29, 28, 6, 7, 4, 5, 1, 0, 3, 2, 11, 10, 9, 8, 12, 13, 14, 15], ![24, 25, 26, 27, 28, 29, 30, 31, 21, 20, 23, 22, 19, 18, 17, 16, 13, 12, 15, 14, 8, 9, 10, 11, 2, 3, 0, 1, 5, 4, 7, 6], ![23, 22, 21, 20, 19, 18, 17, 16, 26, 27, 24, 25, 31, 30, 29, 28, 6, 7, 4, 5, 2, 3, 0, 1, 10, 11, 8, 9, 15, 14, 13, 12]], [![23, 22, 21, 20, 19, 18, 17, 16, 26, 27, 24, 25, 31, 30, 29, 28, 6, 7, 4, 5, 2, 3, 0, 1, 10, 11, 8, 9, 15, 14, 13, 12]]], ![[![24, 25, 26, 27, 31, 30, 29, 28, 21, 20, 23, 22, 16, 17, 18, 19, 14, 15, 12, 13, 8, 9, 10, 11, 2, 3, 0, 1, 6, 7, 4, 5]], [![7, 6, 5, 4, 3, 2, 1, 0, 14, 15, 12, 13, 9, 8, 11, 10, 22, 23, 20, 21, 17, 16, 19, 18, 31, 30, 29, 28, 27, 26, 25, 24]]]] : Fin 2 → Fin 2 → List (Fin 32 → Fin 32)) i j).map (fun v => v x)
private theorem c1866950TableSpec : ∀ i j x,
    ((c1866950Words i j).map (fun a => (word gens1866950 a)⁻¹ x)) = c1866950Table i j x := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
private def c1866950Ins : Fin 49 → ℕ :=
  ![3146496, 66085453980, 17524915947097, 1225121413781246522, 1225135642425509798, 5791411215699200, 76705530339562020, 73217596792756964, 73217717051841252, 76705633415631140, 5792005582130588, 283467841536, 1226255778481167014, 5462151875888729, 1157723338986148994, 73779567493503972, 72057894685638692, 78623019298344420, 6153233533832028, 720335547877056, 78281857475660600, 73201714928295097, 5070455654453969, 72762224024781045, 17275824621149, 78281582597753656, 5792009877097884, 1231471843663351142, 1158430169533354050, 73309955772648932, 1157721139960796802, 1157722239474521218, 78552650554166756, 78565844686359268, 76987054220808632, 1154502036200511874, 1226968244034932070, 5348282258055168, 1158285189427811458, 76705633417728292, 76824217546736929, 1158430435824475970, 1226253236785126655, 73593419600464696, 1230924898146371643, 77719723566156346, 77849320715619768, 368986332301020, 6143947569286401]
private def c1866950Outs : Fin 49 → Fin 64 :=
  ![3, 7, 11, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private theorem c1866950Row0 : rowsOK c1866950Table c1866950Ins c1866950Outs 0 = true := by decide +kernel
private theorem c1866950Row1 : rowsOK c1866950Table c1866950Ins c1866950Outs 1 = true := by decide +kernel
private theorem c1866950Row2 : rowsOK c1866950Table c1866950Ins c1866950Outs 2 = true := by decide +kernel
private theorem c1866950Row3 : rowsOK c1866950Table c1866950Ins c1866950Outs 3 = true := by decide +kernel
private theorem c1866950Row4 : rowsOK c1866950Table c1866950Ins c1866950Outs 4 = true := by decide +kernel
private theorem c1866950Row5 : rowsOK c1866950Table c1866950Ins c1866950Outs 5 = true := by decide +kernel
private theorem c1866950Row6 : rowsOK c1866950Table c1866950Ins c1866950Outs 6 = true := by decide +kernel
private theorem c1866950Row7 : rowsOK c1866950Table c1866950Ins c1866950Outs 7 = true := by decide +kernel
private theorem c1866950Row8 : rowsOK c1866950Table c1866950Ins c1866950Outs 8 = true := by decide +kernel
private theorem c1866950Row9 : rowsOK c1866950Table c1866950Ins c1866950Outs 9 = true := by decide +kernel
private theorem c1866950Row10 : rowsOK c1866950Table c1866950Ins c1866950Outs 10 = true := by decide +kernel
private theorem c1866950Row11 : rowsOK c1866950Table c1866950Ins c1866950Outs 11 = true := by decide +kernel
private theorem c1866950Row12 : rowsOK c1866950Table c1866950Ins c1866950Outs 12 = true := by decide +kernel
private theorem c1866950Row13 : rowsOK c1866950Table c1866950Ins c1866950Outs 13 = true := by decide +kernel
private theorem c1866950Row14 : rowsOK c1866950Table c1866950Ins c1866950Outs 14 = true := by decide +kernel
private theorem c1866950Row15 : rowsOK c1866950Table c1866950Ins c1866950Outs 15 = true := by decide +kernel
private theorem c1866950Row16 : rowsOK c1866950Table c1866950Ins c1866950Outs 16 = true := by decide +kernel
private theorem c1866950Row17 : rowsOK c1866950Table c1866950Ins c1866950Outs 17 = true := by decide +kernel
private theorem c1866950Row18 : rowsOK c1866950Table c1866950Ins c1866950Outs 18 = true := by decide +kernel
private theorem c1866950Row19 : rowsOK c1866950Table c1866950Ins c1866950Outs 19 = true := by decide +kernel
private theorem c1866950Row20 : rowsOK c1866950Table c1866950Ins c1866950Outs 20 = true := by decide +kernel
private theorem c1866950Row21 : rowsOK c1866950Table c1866950Ins c1866950Outs 21 = true := by decide +kernel
private theorem c1866950Row22 : rowsOK c1866950Table c1866950Ins c1866950Outs 22 = true := by decide +kernel
private theorem c1866950Row23 : rowsOK c1866950Table c1866950Ins c1866950Outs 23 = true := by decide +kernel
private theorem c1866950Row24 : rowsOK c1866950Table c1866950Ins c1866950Outs 24 = true := by decide +kernel
private theorem c1866950Row25 : rowsOK c1866950Table c1866950Ins c1866950Outs 25 = true := by decide +kernel
private theorem c1866950Row26 : rowsOK c1866950Table c1866950Ins c1866950Outs 26 = true := by decide +kernel
private theorem c1866950Row27 : rowsOK c1866950Table c1866950Ins c1866950Outs 27 = true := by decide +kernel
private theorem c1866950Row28 : rowsOK c1866950Table c1866950Ins c1866950Outs 28 = true := by decide +kernel
private theorem c1866950Row29 : rowsOK c1866950Table c1866950Ins c1866950Outs 29 = true := by decide +kernel
private theorem c1866950Row30 : rowsOK c1866950Table c1866950Ins c1866950Outs 30 = true := by decide +kernel
private theorem c1866950Row31 : rowsOK c1866950Table c1866950Ins c1866950Outs 31 = true := by decide +kernel
private theorem c1866950Row32 : rowsOK c1866950Table c1866950Ins c1866950Outs 32 = true := by decide +kernel
private theorem c1866950Row33 : rowsOK c1866950Table c1866950Ins c1866950Outs 33 = true := by decide +kernel
private theorem c1866950Row34 : rowsOK c1866950Table c1866950Ins c1866950Outs 34 = true := by decide +kernel
private theorem c1866950Row35 : rowsOK c1866950Table c1866950Ins c1866950Outs 35 = true := by decide +kernel
private theorem c1866950Row36 : rowsOK c1866950Table c1866950Ins c1866950Outs 36 = true := by decide +kernel
private theorem c1866950Row37 : rowsOK c1866950Table c1866950Ins c1866950Outs 37 = true := by decide +kernel
private theorem c1866950Row38 : rowsOK c1866950Table c1866950Ins c1866950Outs 38 = true := by decide +kernel
private theorem c1866950Row39 : rowsOK c1866950Table c1866950Ins c1866950Outs 39 = true := by decide +kernel
private theorem c1866950Row40 : rowsOK c1866950Table c1866950Ins c1866950Outs 40 = true := by decide +kernel
private theorem c1866950Row41 : rowsOK c1866950Table c1866950Ins c1866950Outs 41 = true := by decide +kernel
private theorem c1866950Row42 : rowsOK c1866950Table c1866950Ins c1866950Outs 42 = true := by decide +kernel
private theorem c1866950Row43 : rowsOK c1866950Table c1866950Ins c1866950Outs 43 = true := by decide +kernel
private theorem c1866950Row44 : rowsOK c1866950Table c1866950Ins c1866950Outs 44 = true := by decide +kernel
private theorem c1866950Row45 : rowsOK c1866950Table c1866950Ins c1866950Outs 45 = true := by decide +kernel
private theorem c1866950Row46 : rowsOK c1866950Table c1866950Ins c1866950Outs 46 = true := by decide +kernel
private theorem c1866950Row47 : rowsOK c1866950Table c1866950Ins c1866950Outs 47 = true := by decide +kernel
private theorem c1866950Row48 : rowsOK c1866950Table c1866950Ins c1866950Outs 48 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem c1866950 : RankWitness (model gens1866950) := by
  apply witness_of_rows gens1866950 c1866950Words c1866950Table c1866950TableSpec c1866950Ins c1866950Outs
  intro i
  fin_cases i
  · exact c1866950Row0
  · exact c1866950Row1
  · exact c1866950Row2
  · exact c1866950Row3
  · exact c1866950Row4
  · exact c1866950Row5
  · exact c1866950Row6
  · exact c1866950Row7
  · exact c1866950Row8
  · exact c1866950Row9
  · exact c1866950Row10
  · exact c1866950Row11
  · exact c1866950Row12
  · exact c1866950Row13
  · exact c1866950Row14
  · exact c1866950Row15
  · exact c1866950Row16
  · exact c1866950Row17
  · exact c1866950Row18
  · exact c1866950Row19
  · exact c1866950Row20
  · exact c1866950Row21
  · exact c1866950Row22
  · exact c1866950Row23
  · exact c1866950Row24
  · exact c1866950Row25
  · exact c1866950Row26
  · exact c1866950Row27
  · exact c1866950Row28
  · exact c1866950Row29
  · exact c1866950Row30
  · exact c1866950Row31
  · exact c1866950Row32
  · exact c1866950Row33
  · exact c1866950Row34
  · exact c1866950Row35
  · exact c1866950Row36
  · exact c1866950Row37
  · exact c1866950Row38
  · exact c1866950Row39
  · exact c1866950Row40
  · exact c1866950Row41
  · exact c1866950Row42
  · exact c1866950Row43
  · exact c1866950Row44
  · exact c1866950Row45
  · exact c1866950Row46
  · exact c1866950Row47
  · exact c1866950Row48


set_option maxHeartbeats 2000000 in
theorem block_witnesses : H3 := by
  change ∀ L ∈ partThree, RankWitness (model L)
  simp only [partThree, List.forall_mem_cons]
  exact ⟨c955207, c955209, c968313, c968315, c1118646, c1698755, c1866950, c1997509, c1997512, c1997570, c2028187, c2050300, c2124939, c2231384, c2256146, c2259769, c2373430, c2643354, c2710103, by simp⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 :=
  OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.block_witnesses
