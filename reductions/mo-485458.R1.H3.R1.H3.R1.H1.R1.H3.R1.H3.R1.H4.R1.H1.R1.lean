import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter
open scoped BigOperators Classical Matrix Topology

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1


private def Spectral {n : ℕ} (G : SimpleGraph (Fin n)) (p L : ℝ) : Prop :=
  ∀ z : Fin n → ℝ,
    (∑ i, (∑ j, ((if G.Adj i j then (1 : ℝ) else 0) - p) * z j) ^ 2) ≤
      L * ∑ j, z j ^ 2

private noncomputable def neighbors {n} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (S.filter (G.Adj i)).card

private theorem row_sum {n} (G : SimpleGraph (Fin n)) (p : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j : Fin n, ((if G.Adj i j then (1 : ℝ) else 0) - p) *
      (if j ∈ S then 1 else 0)) = (neighbors G S i : ℝ) - p * S.card := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, neighbors, mul_comm (S.card : ℝ)]

private theorem squares {n} {G : SimpleGraph (Fin n)} {p L : ℝ} (h : Spectral G p L)
    (S : Finset (Fin n)) :
    (∑ i, ((neighbors G S i : ℝ) - p * S.card) ^ 2) ≤ L * S.card := by
  have h' := h (fun j => if j ∈ S then 1 else 0)
  simpa only [row_sum, ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] using h'

private theorem neighbors_partition {n} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    neighbors G S i + neighbors G Sᶜ i = G.degree i := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := G.neighborFinset i) (fun j => j ∈ S)
  have hLeft : (G.neighborFinset i).filter (fun j => j ∈ S) = S.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  have hRight : (G.neighborFinset i).filter (fun j => j ∉ S) = Sᶜ.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  rw [hLeft, hRight, G.card_neighborFinset_eq_degree] at h
  exact h

private theorem expand {n d : ℕ} {G : SimpleGraph (Fin n)} {p D : ℝ}
    (hp : 0 ≤ p) (hD : D = (n : ℝ) * p) (hpos : 0 < D)
    (hd : (d : ℝ) ≤ D / 4)
    (hdeg : ∀ i, D / 2 ≤ (G.degree i : ℝ))
    (hspec : Spectral G p (D ^ 2 / 256))
    (S : Finset (Fin n)) (hS : n ≤ 2 * S.card) (hne : S ≠ Finset.univ) :
    ∃ i ∉ S, d < neighbors G S i := by
  classical
  by_contra! hbad
  let T := Sᶜ
  have hhalf : (n : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
  have hps : D / 2 ≤ p * S.card := by
    rw [hD]
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hp]
  have hcardS : (S.card : ℝ) ≤ n := by
    exact_mod_cast (show S.card ≤ n by simpa using S.card_le_univ)
  have hfirst : (T.card : ℝ) * (D / 4) ^ 2 ≤ D ^ 2 / 256 * S.card := by
    calc
      _ = ∑ _i ∈ T, (D / 4) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, ((neighbors G S i : ℝ) - p * S.card) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ∉ S := Finset.mem_compl.mp hi
        have hbound : (neighbors G S i : ℝ) ≤ d := by exact_mod_cast hbad i hi'
        have hneg : (neighbors G S i : ℝ) - p * S.card ≤ -(D / 4) := by linarith
        nlinarith only [mul_nonneg (show 0 ≤ -(D / 4) - ((neighbors G S i : ℝ) - p * S.card) by linarith)
          (show 0 ≤ D / 4 - ((neighbors G S i : ℝ) - p * S.card) by linarith)]
      _ ≤ ∑ i, ((neighbors G S i : ℝ) - p * S.card) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := squares hspec S
  have hsmall : 16 * (T.card : ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    nlinarith only [hfirst]
  have hpt : p * T.card ≤ D / 16 := by
    rw [hD]
    nlinarith only [mul_le_mul_of_nonneg_left (hsmall.trans hcardS) hp]
  have hsecond : (T.card : ℝ) * (D / 8) ^ 2 ≤ D ^ 2 / 256 * T.card := by
    calc
      _ = ∑ _i ∈ T, (D / 8) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, ((neighbors G T i : ℝ) - p * T.card) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ∉ S := Finset.mem_compl.mp hi
        have hbound : (neighbors G S i : ℝ) ≤ d := by exact_mod_cast hbad i hi'
        have hsplit : (neighbors G S i : ℝ) + neighbors G T i = G.degree i := by
          exact_mod_cast neighbors_partition G S i
        have hge : D / 8 ≤ (neighbors G T i : ℝ) - p * T.card := by
          linarith [hdeg i]
        gcongr
      _ ≤ ∑ i, ((neighbors G T i : ℝ) - p * T.card) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := squares hspec T
  have hzero : (T.card : ℝ) ≤ 0 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    nlinarith only [hsecond]
  have hTc : T.card = 0 := by
    have hz : T.card ≤ 0 := by exact_mod_cast hzero
    omega
  exact hne (by simpa [T] using Finset.card_eq_zero.mp hTc)

private theorem eventual_degree (κ B : ℝ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → B < (n : ℝ) * p := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (eventually_gt_atTop B))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    B < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le

private theorem threshold {D : ℝ} (hD : 65536 < D) :
    D ^ (3 / 2 : ℝ) ≤ D ^ 2 / 256 := by
  have hpos : 0 < D := by linarith
  have hs : 256 ≤ Real.sqrt D := by
    nlinarith only [Real.sq_sqrt hpos.le, Real.sqrt_nonneg D, hD]
  have hp : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hpos.le _
  have hid : D ^ (3 / 2 : ℝ) * Real.sqrt D = D ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num,
      Real.rpow_two]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
  simpa only [hid] using mul_le_mul_of_nonneg_left hs hp


private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev P (d : ℕ) := Fin d × Fin d

private def Agrees {n d D : ℕ} (x : Fin n → E d) (y : Fin n → E D) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, dist (x i) (x j) = dist (y i) (y j)

private def Generic {n d} (x : Fin n → E d) : Prop :=
  AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2)

private def restrictRows {n r} (V : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)) :
    Matrix S (Fin r) ℝ :=
  fun i j => V i.1 j

private def AffineValues {n d : ℕ} (x : Fin n → E d) (S : Finset (Fin n)) (z : S → ℝ) : Prop :=
  ∃ b : ℝ, ∃ c : Fin d → ℝ, ∀ i, z i = b + ∑ k, c k * x i.1 k

private def Matching {n d} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : P d ⊕ P d ↪ S) : Prop :=
  ∀ i, G.Adj (e (Sum.inl i)).1 (e (Sum.inr i)).1

private def zeroOffEdges {n} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (B : Matrix S S ℝ) : Prop :=
  ∀ i j : S, i ≠ j → ¬ G.Adj i.1 j.1 → B i j = 0

/- Radial isotropic position for the homogeneous coordinates of a generic placement.
Set r = d + 1. Every r-row submatrix X_I of the homogeneous coordinate matrix
is invertible. For n > r, minimize the product of the row norms of X T over
det T = 1. Choose I to contain the r rows with smallest transformed norms.
Their norm product is bounded below by |det X_I| by Hadamard's inequality.
Also ‖T‖_F ≤ ‖X_I⁻¹‖_F ‖X_I T‖_F. All n-r remaining norms are therefore
bounded below by c ‖T‖_F for a constant c positive uniformly over I.
This gives a compact nonempty sublevel set. At a minimum, vary T by a shear
in two columns or scale two columns by exp t and exp (-t). The derivatives
of the log product give zero off-diagonal covariance and equal diagonal
covariance of the normalized rows. Multiply the normalized rows by
sqrt (r/n). If n = r, use X⁻¹ directly as the change of basis. Restricting
rows preserves the column-space description below. -/
def H1 : Prop :=
  ∀ (n d : ℕ), d + 1 ≤ n → ∀ (x : Fin n → E d), Generic x →
    ∃ (U : Matrix (Fin n) (Fin (d + 1)) ℝ) (s : Fin n → ℝ),
      Uᵀ * U = 1 ∧ (∀ i, (∑ j, U i j ^ 2) ≤ (d + 1 : ℕ) / (n : ℝ)) ∧
      ∀ (S : Finset (Fin n)) (z : S → ℝ),
        (∃ a : Fin (d + 1) → ℝ, (fun i : S => s i.1 * z i) = restrictRows U S *ᵥ a) ↔
        AffineValues x S z

/- Construct a factored positive semidefinite stress on a large induced subgraph.

Write λ = D^(3/4), τ = D^(-1/16), r = d + 1. Apply the squared spectral
bound to each of the r² vectors i ↦ U_i,a U_i,b. The sum over vertices
of squared Frobenius deviations of the local covariance
Σ_{j∼i} U_j U_jᵀ / p from 1 is at most r² n / sqrt D. Thus the initial
set B₀ of deviations larger than τ has size at most r² n D^(-3/8).

Remove B₀, then repeatedly remove any vertex with more than τD
neighbors in the removed set B. If its size first reaches 2|B₀|,
its directed internal edge count is at least τD |B| / 2. The
spectral bound gives an upper bound p |B|² + λ |B|, which is smaller
for large D. If B₀ is empty no removal starts. On the surviving
set S, at least half the vertices remain and the minimum internal
degree is at least D/2 - τD. This gives a matching with d² edges
by selecting edges and deleting their endpoints. Renormalize the
restricted columns with their positive definite Gram matrix. The
result W is orthonormal, has row norms bounded by C_r / sqrt n,
and all local covariance deviations are at most C_r τ.

On S write R for entrywise multiplication by adjacency divided by p,
F for its multiplier matrix minus the all-ones matrix, P = WWᵀ,
and T for the symmetric matrices WXᵀ + XWᵀ. The centered spectral
bound gives ‖F‖ ≤ λ/p. Choose the representation of Z in T with
WᵀX symmetric. In ⟨Z,(R-1)Z⟩ the two square terms are bounded by
2 C_r τ ‖X‖_F² by local covariance. The mixed terms are bounded by
2 ‖F‖ (max_i ‖W_i‖²) ‖X‖_F² using Cauchy–Schwarz on the coordinate
products W_i,a X_i,b. Since ‖Z‖_F² ≥ 2 ‖X‖_F², the self-adjoint
map P_T(1-R) on T contracts by α = O_r(τ).

Start Z₀ = P and use Z_{j+1} = P_T(1-R)Z_j. Then
Y = Σ_j R Z_j is symmetric and P_T Y = P. To bound its orthogonal
part, first bound any fixed finite number of terms. The canonical
X is ZW - W(WᵀZW)/2. In the recursion max_i ‖X_i‖ increases by
at most a constant depending on r, using max_i Σ_j |F_ij| ≤ 3n.
For such a term, ‖F ⊙ Z‖ ≤ 2 ‖F‖ max_i ‖W_i‖ max_i ‖X_i‖,
so each orthogonal term is O_r(D^(-1/4)) with j fixed. The rest
from j ≥ m has operator norm at most sqrt r α^m / (p(1-α))
by Frobenius contraction. Fix m > 16/κ. Since D ≥ n^κ,
the tail tends to zero uniformly as well. Hence ‖P_T⊥ Y‖ < 1.
The matrix 1-Y is positive semidefinite with kernel col W and
vanishes off the diagonal away from edges. Its square root gives
A. The renormalization of U on S does not change its column space. -/
def H2 : Prop :=
  ∀ (d : ℕ) (κ : ℝ), 0 < κ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    let D := (n : ℝ) * (p : ℝ)
    ∀ G : SimpleGraph (Fin n),
      (∀ i, D / 2 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 2 * D) →
      Spectral G p (D ^ (3 / 2 : ℝ)) →
      ∀ U : Matrix (Fin n) (Fin (d + 1)) ℝ,
        Uᵀ * U = 1 → (∀ i, (∑ j, U i j ^ 2) ≤ (d + 1 : ℕ) / (n : ℝ)) →
        ∃ (S : Finset (Fin n)) (e : P d ⊕ P d ↪ S) (A : Matrix S S ℝ),
          n ≤ 2 * S.card ∧ Matching G S e ∧ zeroOffEdges G (Aᵀ * A) ∧
          ∀ z : S → ℝ, A *ᵥ z = 0 ↔ ∃ a : Fin (d + 1) → ℝ, z = restrictRows U S *ᵥ a

-- A full stress kernel and a matching determine all distances in the induced subgraph.
def H3 : Prop :=
  ∀ (n d D : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n → E d), Generic x →
    ∀ (y : Fin n → E D) (e : P d ⊕ P d ↪ S), Matching G S e →
      (∀ i j, G.Adj i j → dist (x i) (x j) = dist (y i) (y j)) →
      ∀ A : Matrix S S ℝ, zeroOffEdges G (Aᵀ * A) →
        (∀ z : S → ℝ, A *ᵥ z = 0 ↔ AffineValues x S z) → Agrees x y S

-- Distances to a generic affine basis determine the new distances.
def H4 : Prop :=
  ∀ (n d D : ℕ) (x : Fin n → E d), Generic x →
    ∀ (y : Fin n → E D) (e : Fin (d + 1) ↪ Fin n) (u v : Fin n),
      (∀ i j, dist (x (e i)) (x (e j)) = dist (y (e i)) (y (e j))) →
      (∀ i, dist (x (e i)) (x u) = dist (y (e i)) (y u)) →
      (∀ i, dist (x (e i)) (x v) = dist (y (e i)) (y v)) →
      dist (x u) (x v) = dist (y u) (y v)

section

private theorem extend_agreement {n d D' : ℕ} (h4 : H4) {p D : ℝ}
    {G : SimpleGraph (Fin n)} (hp : 0 ≤ p) (hD : D = (n : ℝ) * p)
    (hpos : 0 < D) (hd : (d : ℝ) ≤ D / 4) (hdeg : ∀ i, D / 2 ≤ (G.degree i : ℝ))
    (hspec : Spectral G p (D ^ 2 / 256))
    (x : Fin n → E d) (hx : Generic x) (y : Fin n → E D')
    (hEdges : ∀ i j, G.Adj i j → dist (x i) (x j) = dist (y i) (y j))
    (S : Finset (Fin n)) (hS : n ≤ 2 * S.card) (hAgree : Agrees x y S) :
    ∀ i j, dist (x i) (x j) = dist (y i) (y j) := by
  classical
  let good := (Finset.univ : Finset (Finset (Fin n))).filter (Agrees x y)
  have hSgood : S ∈ good := by simp [good, hAgree]
  obtain ⟨T, hT, hMax⟩ := Finset.exists_max_image good Finset.card ⟨S, hSgood⟩
  have hTgood : Agrees x y T := (Finset.mem_filter.mp hT).2
  by_cases hTu : T = Finset.univ
  · subst T
    exact fun i j => hTgood i (Finset.mem_univ _) j (Finset.mem_univ _)
  have hTc : n ≤ 2 * T.card := hS.trans (Nat.mul_le_mul_left _ (hMax S hSgood))
  obtain ⟨u, hu, hneigh⟩ := expand hp hD hpos hd hdeg hspec T hTc hTu
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ (T.filter (G.Adj u)).card from hneigh)
  let a : Fin (d + 1) ↪ Fin n :=
    (B.equivFinOfCardEq hBc).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have ha (j) : a j ∈ T ∧ G.Adj u (a j) :=
    Finset.mem_filter.mp (hB ((B.equivFinOfCardEq hBc).symm j).2)
  have hNew (v) (hv : v ∈ T) : dist (x u) (x v) = dist (y u) (y v) :=
    h4 n d D' x hx y a u v
      (fun i j => hTgood _ (ha i).1 _ (ha j).1)
      (fun i => hEdges _ _ (ha i).2.symm)
      (fun i => hTgood _ (ha i).1 _ hv)
  have hBig : insert u T ∈ good := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun i hi j hj => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiT
    · rcases Finset.mem_insert.mp hj with rfl | hjT
      · simp
      · exact hNew j hjT
    · rcases Finset.mem_insert.mp hj with rfl | hjT
      · rw [dist_comm (x i), dist_comm (y i)]
        exact hNew i hiT
      · exact hTgood i hiT j hjT
  have hSmall := hMax (insert u T) hBig
  rw [Finset.card_insert_of_notMem hu] at hSmall
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 d _ κ hκ
  obtain ⟨N₁, hN₁⟩ := h2 d κ hκ
  obtain ⟨N₂, hN₂⟩ := eventual_degree κ (max 65536 (4 * (d : ℝ))) hκ
  refine ⟨max (d + 1) (max N₁ N₂), ?_⟩
  intro n hn p hp
  dsimp only
  intro G hDeg hSpec x hx D' _ y hy
  have hn₀ : d + 1 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨V, s, hV, hNorm, hScale⟩ := h1 n d hn₀ x hx
  obtain ⟨S, e, B, hS, hMatch, hSupp, hB⟩ := hN₁ n hn₁ p hp G hDeg hSpec V hV hNorm
  let L : Matrix S S ℝ := Matrix.diagonal (fun i : S => s i.1)
  let A := B * L
  have hmul : Aᵀ * A = L * (Bᵀ * B) * L := by
    simp [A, L, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSuppA : zeroOffEdges G (Aᵀ * A) := by
    intro i j hne he
    simp [hmul, L, Matrix.diagonal_mul, Matrix.mul_diagonal, hSupp i j hne he]
  have hKer : ∀ z : S → ℝ, A *ᵥ z = 0 ↔ AffineValues x S z := by
    intro z
    have hL : L *ᵥ z = fun i : S => s i.1 * z i := by ext i; simp [L, Matrix.mulVec_diagonal]
    rw [show A *ᵥ z = B *ᵥ (L *ᵥ z) from (Matrix.mulVec_mulVec z B L).symm, hL, hB]
    exact hScale S z
  have hAgree := h3 n d D' G S x hx y e hMatch hy A hSuppA hKer
  let D : ℝ := (n : ℝ) * p
  have hLarge : max 65536 (4 * (d : ℝ)) < D := hN₂ n hn₂ p hp
  have h65536 : (65536 : ℝ) < D := (le_max_left _ _).trans_lt hLarge
  have hd : (d : ℝ) ≤ D / 4 := by linarith [(le_max_right _ _).trans_lt hLarge]
  have hSpec' : Spectral G p (D ^ 2 / 256) := by
    intro z
    exact (hSpec z).trans (mul_le_mul_of_nonneg_right (threshold h65536)
      (Finset.sum_nonneg fun i _ => sq_nonneg (z i)))
  exact extend_agreement h4 p.2.1 rfl (by linarith) hd (fun i => (hDeg i).1)
    hSpec' x hx y hy S hS hAgree

end

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
