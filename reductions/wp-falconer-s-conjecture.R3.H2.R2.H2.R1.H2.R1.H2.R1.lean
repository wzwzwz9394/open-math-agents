import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Graphs.GraphAmplitudeScale
section
namespace OAI
namespace PlanarFalconer
public noncomputable def graphNonedgeDerivativeScale (N : ℕ) (sig u : ℝ) : ℝ :=
  (2:ℝ)^u * ((2:ℝ)^N)^(4*sig)
theorem graphNonedgeDerivativeScale_one_le (N : ℕ) {sig u : ℝ}
    (hsig : 0 ≤ sig) (hu : 0 ≤ u) : 1 ≤ graphNonedgeDerivativeScale N sig u := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (by norm_num) hu
  · exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
theorem source_symbol_le_nonedge_scale (N L : ℕ) {sig u : ℝ}
    (hsig : 0 ≤ sig) (hu : 0 ≤ u) (hL : (L:ℝ) ≤ u+2*sig*(N:ℝ)) :
    sourceSymbolScale N sig L ≤ graphNonedgeDerivativeScale N sig u := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  unfold sourceSymbolScale graphNonedgeDerivativeScale
  rw [mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · simp only [mul_one,dyadic_power_real,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [hu, mul_nonneg hsig hN]
  · rw [← Real.rpow_natCast (2:ℝ) L]
    simp only [dyadic_power_real,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hsig hN]
theorem graph_bin_le_nonedge_scale (N : ℕ) {sig t u c₀ : ℝ}
    (hsig : 0 ≤ sig) (hu : 0 ≤ u) (_hc : 0 < c₀)
    (ht : t ≤ u+2*sig*(N:ℝ)) :
    max 1 (graphAngularScale N sig t c₀)⁻¹ ≤
      max 1 c₀⁻¹ * graphNonedgeDerivativeScale N sig u := by
  have hE := graphNonedgeDerivativeScale_one_le N hsig hu
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hunc : (graphUncappedAngularScale N sig t)⁻¹ ≤ graphNonedgeDerivativeScale N sig u := by
    simp only [graphUncappedAngularScale,graphNonedgeDerivativeScale,dyadic_power_real,
      ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_neg_one,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hsig hN]
  have hM : 1 ≤ max 1 c₀⁻¹ := le_max_left _ _
  have hEM : graphNonedgeDerivativeScale N sig u ≤ max 1 c₀⁻¹ * graphNonedgeDerivativeScale N sig u :=
    le_mul_of_one_le_left (zero_le_one.trans hE) hM
  apply max_le (hE.trans hEM)
  unfold graphAngularScale
  by_cases hcap : c₀ ≤ graphUncappedAngularScale N sig t
  · rw [min_eq_left hcap]
    exact (le_max_right 1 c₀⁻¹).trans (le_mul_of_one_le_right (zero_le_one.trans hM) hE)
  · rw [min_eq_right (le_of_not_ge hcap)]
    exact hunc.trans hEM
theorem graph_total_amplitude_scale (N L : ℕ) {sig t u c₀ : ℝ}
    (hsig : 0 ≤ sig) (hu : 0 ≤ u) (hc : 0 < c₀)
    (ht : t ≤ u+2*sig*(N:ℝ)) (hL : (L:ℝ) ≤ u+2*sig*(N:ℝ)) :
    1+4*max 1 (graphAngularScale N sig t c₀)⁻¹+sourceSymbolScale N sig L ≤
      (2+4*max 1 c₀⁻¹)*graphNonedgeDerivativeScale N sig u := by
  have hE := graphNonedgeDerivativeScale_one_le N hsig hu
  have hB := graph_bin_le_nonedge_scale N hsig hu hc ht
  have hD := source_symbol_le_nonedge_scale N L hsig hu hL
  nlinarith
theorem graph_nonedge_scale_gain (N : ℕ) (sig v p : ℝ) :
    graphNonedgeDerivativeScale N sig (v-p) /
      ((2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig))) = ((2:ℝ)^N)^(-26*sig) := by
  simp only [graphNonedgeDerivativeScale,dyadic_power_real,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeIndexCount
section
namespace OAI
namespace PlanarFalconer
public noncomputable def graphBinCountConstant (c₀ : ℝ) : ℝ := 4*Real.pi*max 1 c₀⁻¹
theorem graphBinCountConstant_nonneg (c₀ : ℝ) : 0 ≤ graphBinCountConstant c₀ := by
  dsimp [graphBinCountConstant]
  positivity
theorem graph_source_bin_count_le (N : ℕ) {sig t c₀ : ℝ} (hsig : 0 ≤ sig)
    (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) (ht : t ≤ (N:ℝ)) :
    (angularBinCount (graphAngularScale N sig t c₀) : ℝ) ≤ graphBinCountConstant c₀*(2:ℝ)^N := by
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hM : 1 ≤ max 1 c₀⁻¹ := le_max_left _ _
  have hunc : (graphUncappedAngularScale N sig t)⁻¹ ≤ (2:ℝ)^N := by
    rw [graphUncappedAngularScale,dyadic_power_real,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_neg_one,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [← Real.rpow_natCast (2:ℝ) N]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_nonneg hsig (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  have hi : (graphAngularScale N sig t c₀)⁻¹ ≤ max 1 c₀⁻¹*(2:ℝ)^N := by
    unfold graphAngularScale
    by_cases hh : c₀ ≤ graphUncappedAngularScale N sig t
    · rw [min_eq_left hh]
      exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hM) hR)
    · rw [min_eq_right (le_of_not_ge hh)]
      exact hunc.trans (le_mul_of_one_le_left (zero_le_one.trans hR) hM)
  have hb := (angularBinCount_bounds (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap)).2
  have he := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hb
  calc
    _ ≤ (2 / graphAngularScale N sig t c₀) * (2*Real.pi) := he
    _ = 4*Real.pi*(graphAngularScale N sig t c₀)⁻¹ := by ring
    _ ≤ 4*Real.pi*(max 1 c₀⁻¹*(2:ℝ)^N) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp [graphBinCountConstant]; ring
public abbrev GraphCellQuadIndex := (CellPath × CellPath) × (CellPath × CellPath)
public abbrev GraphNonedgeIndex := GraphCellQuadIndex × ((ℕ × ℕ) × Bool)
public def graphCellQuadIndices (p : ℕ) : Finset GraphCellQuadIndex :=
  ((dyadicPaths p).product (dyadicPaths p)).product ((dyadicPaths p).product (dyadicPaths p))
public def graphNonedgeIndices (p n : ℕ) : Finset GraphNonedgeIndex :=
  (graphCellQuadIndices p).product (((Finset.range n).product (Finset.range n)).product Finset.univ)
theorem graph_cell_quad_count_le (N p : ℕ) (hp : p ≤ N) :
    ((graphCellQuadIndices p).card : ℝ) ≤ ((2:ℝ)^N)^8 := by
  have hc : ((dyadicPaths p).card : ℝ) ≤ (4:ℝ)^N := by
    exact_mod_cast (dyadicPaths_card_le p).trans (pow_le_pow_right₀ (by norm_num) hp)
  have he : (4:ℝ)^N = ((2:ℝ)^N)^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_mul,Nat.mul_comm 2 N]
  rw [he] at hc
  simp only [graphCellQuadIndices,Finset.product_eq_sprod,Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ (((2:ℝ)^N)^2*((2:ℝ)^N)^2)*(((2:ℝ)^N)^2*((2:ℝ)^N)^2) := by
      gcongr
    _ = _ := by ring
theorem graph_nonedge_index_count_le (N p n : ℕ) (hp : p ≤ N) {C : ℝ}
    (hC : 0 ≤ C) (hn : (n:ℝ) ≤ C*(2:ℝ)^N) :
    ((graphNonedgeIndices p n).card : ℝ) ≤ 2*C^2*((2:ℝ)^N)^10 := by
  have hq := graph_cell_quad_count_le N p hp
  simp only [graphNonedgeIndices,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_bool,
    Finset.card_range,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ ((2:ℝ)^N)^8*((C*(2:ℝ)^N)*(C*(2:ℝ)^N)*2) := by
      gcongr
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphActualQuadCells
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def graphQuadPath (q : GraphCellQuadIndex) (l : Fin 4) : CellPath :=
  ![q.1.1,q.1.2,q.2.1,q.2.2] l
public noncomputable def graphQuadCells (Q : Fin 4 → DyadicSquare) (q : GraphCellQuadIndex) (l : Fin 4) : DyadicSquare :=
  (Q l).descendant (graphQuadPath q l)
theorem graphQuadPath_length {p : ℕ} {q : GraphCellQuadIndex} (hq : q ∈ graphCellQuadIndices p) (l : Fin 4) :
    (graphQuadPath q l).length = p := by
  simp only [graphCellQuadIndices,Finset.product_eq_sprod,Finset.mem_product,mem_dyadicPaths] at hq
  fin_cases l
  · exact hq.1.1
  · exact hq.1.2
  · exact hq.2.1
  · exact hq.2.2
theorem graphQuadCells_pos (Q : Fin 4 → DyadicSquare) (hQ : ∀ l, 0 < (Q l).side)
    (q : GraphCellQuadIndex) (l : Fin 4) : 0 < (graphQuadCells Q q l).side := by
  rw [graphQuadCells,DyadicSquare.descendant_side]
  exact div_pos (hQ l) (by positivity)
theorem graphQuadCells_side_le (Q : Fin 4 → DyadicSquare) (hQ : ∀ l, (Q l).side ≤ 1)
    {p : ℕ} {q : GraphCellQuadIndex} (hq : q ∈ graphCellQuadIndices p) (l : Fin 4) :
    (graphQuadCells Q q l).side ≤ (2:ℝ)^(-(p:ℝ)) := by
  rw [graphQuadCells,DyadicSquare.descendant_side,graphQuadPath_length hq l,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  simpa only [one_div] using div_le_div_of_nonneg_right (hQ l) (by positivity : (0:ℝ) ≤ 2^p)
theorem graphQuadCells_profile_mass_le
    (Q : Fin 4 → DyadicSquare) (ρ : Fin 4 → Measure Plane) (N B : ℕ)
    (δ lam : ℝ) (mass : Fin 4 → ℝ → ℝ)
    (hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l))
    {p : ℕ} (hp : p ≤ N) {q : GraphCellQuadIndex} (hq : q ∈ graphCellQuadIndices p) (l : Fin 4) :
    (ρ l (graphQuadCells Q q l).carrier).toReal / ((2:ℝ)^N)^(-mass l p) ≤ ((2:ℝ)^N)^(3*lam) :=
  (hd l).normalized_cell_mass_le hp (graphQuadPath_length hq l)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgePerturbation
section
namespace OAI
namespace PlanarFalconer
open Set
theorem graphA_norm_bound (z : ℝ) (v : Plane) :
    ‖graphA z v‖ ≤ (1+|z|)/2*‖v‖ := by
  calc
    _ = (1/2:ℝ)*‖v-z • quarterTurn v‖ := by simp [graphA,norm_smul]
    _ ≤ (1/2:ℝ)*(‖v‖+‖z • quarterTurn v‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,graph_quarterTurn_norm]; ring
theorem graphB_norm_bound (z : ℝ) (v : Plane) :
    ‖graphB z v‖ ≤ (1+|z|)/2*‖v‖ := by
  simpa only [graphA,graphB,neg_smul,sub_neg_eq_add,abs_neg] using graphA_norm_bound (-z) v
theorem graphA_perturbation_identity (z z₀ : ℝ) (v v₀ : Plane) :
    graphA z v-graphA z₀ v₀ = graphA z (v-v₀) + ((z₀-z)/2) • quarterTurn v₀ := by
  ext i
  fin_cases i <;> simp [graphA,quarterTurn] <;> ring
theorem graphB_perturbation_identity (z z₀ : ℝ) (v v₀ : Plane) :
    graphB z v-graphB z₀ v₀ = graphB z (v-v₀) + ((z-z₀)/2) • quarterTurn v₀ := by
  ext i
  fin_cases i <;> simp [graphB,quarterTurn] <;> ring
theorem graphA_perturbation_bound (z z₀ : ℝ) (v v₀ : Plane) :
    ‖graphA z v-graphA z₀ v₀‖ ≤
      (1+|z|)/2*‖v-v₀‖+|z-z₀|/2*‖v₀‖ := by
  rw [graphA_perturbation_identity]
  apply (norm_add_le _ _).trans
  apply add_le_add (graphA_norm_bound _ _) (le_of_eq _)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<2),graph_quarterTurn_norm]
theorem graphB_perturbation_bound (z z₀ : ℝ) (v v₀ : Plane) :
    ‖graphB z v-graphB z₀ v₀‖ ≤
      (1+|z|)/2*‖v-v₀‖+|z-z₀|/2*‖v₀‖ := by
  rw [graphB_perturbation_identity]
  apply (norm_add_le _ _).trans
  apply add_le_add (graphB_norm_bound _ _) (le_of_eq _)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),graph_quarterTurn_norm]
theorem graph_vector_perturbation (s z z₀ : ℝ) (v w v₀ w₀ : Plane) (hs : |s| = 1)
    {δ θ ℓ : ℝ} (_hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (_hℓ : 0 ≤ ℓ)
    (hz : |z| ≤ 4) (hmove : |z-z₀| ≤ θ)
    (hv : ‖v-v₀‖ ≤ 4*δ) (hw : ‖w-w₀‖ ≤ 4*δ)
    (hv₀ : ‖v₀‖ ≤ ℓ) (hw₀ : ‖w₀‖ ≤ ℓ) :
    ‖(graphA z v+s • graphB z w)-(graphA z₀ v₀+s • graphB z₀ w₀)‖ ≤ 20*δ+θ*ℓ := by
  have he : (graphA z v+s • graphB z w)-(graphA z₀ v₀+s • graphB z₀ w₀) =
      (graphA z v-graphA z₀ v₀)+s • (graphB z w-graphB z₀ w₀) := by rw [smul_sub]; abel
  rw [he]
  have htri := norm_add_le (graphA z v-graphA z₀ v₀) (s • (graphB z w-graphB z₀ w₀))
  rw [norm_smul,Real.norm_eq_abs,hs,one_mul] at htri
  apply htri.trans
  have hA := graphA_perturbation_bound z z₀ v v₀
  have hB := graphB_perturbation_bound z z₀ w w₀
  have hcoeff : (1+|z|)/2 ≤ 5/2 := by linarith
  have h1 := mul_le_mul hcoeff hv (norm_nonneg _) (by norm_num : (0:ℝ)≤5/2)
  have h2 := mul_le_mul hcoeff hw (norm_nonneg _) (by norm_num : (0:ℝ)≤5/2)
  have h3 := mul_le_mul (div_le_div_of_nonneg_right hmove (by norm_num : (0:ℝ)≤2)) hv₀
    (norm_nonneg _) (by positivity : 0 ≤ θ/2)
  have h4 := mul_le_mul (div_le_div_of_nonneg_right hmove (by norm_num : (0:ℝ)≤2)) hw₀
    (norm_nonneg _) (by positivity : 0 ≤ θ/2)
  nlinarith
theorem graphDerivative_norm_bound (s : ℝ) (v w : Plane) (hs : |s| = 1) :
    ‖graphDerivative s v w‖ ≤ (‖v‖+‖w‖)/2 := by
  calc
    _ = (1/2:ℝ)*‖-quarterTurn v+s • quarterTurn w‖ := by rw [graphDerivative,norm_smul]; norm_num
    _ ≤ (1/2:ℝ)*(‖-quarterTurn v‖+‖s • quarterTurn w‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by rw [norm_neg,norm_smul,Real.norm_eq_abs,hs,one_mul,graph_quarterTurn_norm,graph_quarterTurn_norm]; ring
theorem graphDerivative_sub (s : ℝ) (v w v₀ w₀ : Plane) :
    graphDerivative s v w-graphDerivative s v₀ w₀ = graphDerivative s (v-v₀) (w-w₀) := by
  ext i
  fin_cases i <;> simp [graphDerivative,quarterTurn] <;> ring
theorem graph_scalar_perturbation (s : ℝ) (v w v₀ w₀ e e₀ : Plane) (hs : |s| = 1)
    {δ θ ℓ : ℝ} (_hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (_hℓ : 0 ≤ ℓ)
    (he : ‖e‖ = 1) (hmove : ‖e-e₀‖ ≤ θ)
    (hv : ‖v-v₀‖ ≤ 4*δ) (hw : ‖w-w₀‖ ≤ 4*δ)
    (hv₀ : ‖v₀‖ ≤ ℓ) (hw₀ : ‖w₀‖ ≤ ℓ) :
    |inner ℝ e (graphDerivative s v w)-inner ℝ e₀ (graphDerivative s v₀ w₀)| ≤ 4*δ+θ*ℓ := by
  have hid : inner ℝ e (graphDerivative s v w)-inner ℝ e₀ (graphDerivative s v₀ w₀) =
      inner ℝ e (graphDerivative s v w-graphDerivative s v₀ w₀) +
        inner ℝ (e-e₀) (graphDerivative s v₀ w₀) := by rw [inner_sub_right,inner_sub_left]; ring
  have hder : ‖graphDerivative s v w-graphDerivative s v₀ w₀‖ ≤ 4*δ := by
    rw [graphDerivative_sub]
    exact (graphDerivative_norm_bound s _ _ hs).trans (by linarith)
  have hder₀ : ‖graphDerivative s v₀ w₀‖ ≤ ℓ :=
    (graphDerivative_norm_bound s v₀ w₀ hs).trans (by linarith)
  rw [hid]
  calc
    _ ≤ |inner ℝ e (graphDerivative s v w-graphDerivative s v₀ w₀)| +
        |inner ℝ (e-e₀) (graphDerivative s v₀ w₀)| := abs_add_le _ _
    _ ≤ ‖e‖*‖graphDerivative s v w-graphDerivative s v₀ w₀‖ +
        ‖e-e₀‖*‖graphDerivative s v₀ w₀‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ 4*δ+θ*ℓ := by
      rw [he,one_mul]
      exact add_le_add hder (mul_le_mul hmove hder₀ (norm_nonneg _) hθ)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeGradient
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_four_endpoint_errors (P : Fin 4 → DyadicSquare) (x : Fin 4 → Plane)
    {δ : ℝ} (hP : ∀ a, 0 < (P a).side) (hδ : ∀ a, (P a).side ≤ δ)
    (hx : ∀ a, x a ∈ (P a).carrier) (a b : Fin 4) :
    ‖(x a-x b)-((P a).center-(P b).center)‖ ≤ 4*δ := by
  have ha := (P a).dist_le (hP a).le (hx a) ((P a).center_mem (hP a))
  have hb := (P b).dist_le (hP b).le (hx b) ((P b).center_mem (hP b))
  have he := dist_sub_sub_le (x a) (x b) (P a).center (P b).center
  rw [dist_eq_norm] at he
  exact he.trans (by linarith [hδ a,hδ b])
theorem graph_vector_nonedge_lower (R s z z₀ : ℝ) (v w v₀ w₀ : Plane)
    {S ε : ℝ} (hR : 0 ≤ R)
    (herr : ‖(graphA z v+s • graphB z w)-(graphA z₀ v₀+s • graphB z₀ w₀)‖ ≤ ε)
    (hsmall : ε ≤ S/2) (hfail : S < ‖graphA z₀ v₀+s • graphB z₀ w₀‖) :
    R*S/2 ≤ ‖R • innerSL ℝ (graphA z v+s • graphB z w)‖ := by
  have htri := norm_le_norm_add_norm_sub (graphA z v+s • graphB z w) (graphA z₀ v₀+s • graphB z₀ w₀)
  have hlo : S/2 ≤ ‖graphA z v+s • graphB z w‖ := by linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,innerSL_apply_norm]
  nlinarith
theorem graph_scalar_nonedge_lower (R s : ℝ) (v w v₀ w₀ e e₀ : Plane)
    {S ε r : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hr : 1/8 ≤ r)
    (herr : |inner ℝ e (graphDerivative s v w)-inner ℝ e₀ (graphDerivative s v₀ w₀)| ≤ ε)
    (hsmall : ε ≤ S/2) (hfail : S < |inner ℝ e₀ (graphDerivative s v₀ w₀)|) :
    R*S/16 ≤ |R*inner ℝ (r • e) (graphDerivative s v w)| := by
  have htri := abs_sub_abs_le_abs_sub (inner ℝ e₀ (graphDerivative s v₀ w₀))
    (inner ℝ e (graphDerivative s v w))
  rw [abs_sub_comm] at htri
  have hlo : S/2 ≤ |inner ℝ e (graphDerivative s v w)| := by linarith
  have hprod := mul_le_mul hr hlo (by positivity : (0:ℝ)≤S/2) (by linarith : 0 ≤ r)
  rw [real_inner_smul_left,abs_mul,abs_mul,abs_of_nonneg hR,abs_of_nonneg (by linarith : 0 ≤ r)]
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphParentDiameter
section
namespace OAI
namespace PlanarFalconer
open Set
theorem dyadic_two_parent_diameter (X Y : DyadicSquare) {a : ℝ}
    (hX : 0 < X.side) (hY : 0 < Y.side)
    (hXa : X.side ≤ (2:ℝ)^(-a)) (hYa : Y.side ≤ (2:ℝ)^(-a))
    (hsep : dist X.center Y.center ≤ 2000*(2:ℝ)^(-a))
    {x y : Plane} (hx : x ∈ X.carrier ∪ Y.carrier) (hy : y ∈ X.carrier ∪ Y.carrier) :
    dist x y ≤ 2004*(2:ℝ)^(-a) := by
  have cross {x y : Plane} (hx : x ∈ X.carrier) (hy : y ∈ Y.carrier) :
      dist x y ≤ 2004*(2:ℝ)^(-a) := by
    have h₁ := X.dist_le hX.le hx (X.center_mem hX)
    have h₂ := Y.dist_le hY.le (Y.center_mem hY) hy
    have ht := dist_triangle4 x X.center Y.center y
    linarith
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have ht := X.dist_le hX.le hx hy
    have hp : 0 < (2:ℝ)^(-a) := by positivity
    linarith
  · exact cross hx hy
  · rw [dist_comm]; exact cross hy hx
  · have ht := Y.dist_le hY.le hx hy
    have hp : 0 < (2:ℝ)^(-a) := by positivity
    linarith
theorem dyadic_four_center_differences (X Y : DyadicSquare) (P : Fin 4 → DyadicSquare) {a : ℝ}
    (hX : 0 < X.side) (hY : 0 < Y.side)
    (hXa : X.side ≤ (2:ℝ)^(-a)) (hYa : Y.side ≤ (2:ℝ)^(-a))
    (hsep : dist X.center Y.center ≤ 2000*(2:ℝ)^(-a))
    (hP : ∀ i, 0 < (P i).side) (hparent : ∀ i, (P i).carrier ⊆ X.carrier ∪ Y.carrier)
    (i j : Fin 4) : ‖(P i).center-(P j).center‖ ≤ 2004*(2:ℝ)^(-a) := by
  simpa only [dist_eq_norm] using dyadic_two_parent_diameter X Y hX hY hXa hYa hsep
    (hparent i ((P i).center_mem (hP i))) (hparent j ((P j).center_mem (hP j)))
public def graphSlotParent (distance : Bool) (X Y : DyadicSquare) (l : Fin 4) : DyadicSquare :=
  if distance then (if l = 0 ∨ l = 3 then X else Y) else (if l.val < 2 then X else Y)
theorem graph_source_parent_center_bounds (distance : Bool) (X Y : DyadicSquare)
    (P : Fin 4 → DyadicSquare) {a : ℝ}
    (hX : 0 < X.side) (hY : 0 < Y.side)
    (hXa : X.side ≤ (2:ℝ)^(-a)) (hYa : Y.side ≤ (2:ℝ)^(-a))
    (hsep : distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a))
    (hP : ∀ l, 0 < (P l).side)
    (hparent : ∀ l, (P l).carrier ⊆ (graphSlotParent distance X Y l).carrier) :
    ‖(P 0).center-(P 1).center‖ ≤ 2004*(2:ℝ)^(-a) ∧
    ‖(P 2).center-(P 3).center‖ ≤ 2004*(2:ℝ)^(-a) := by
  have hm (l : Fin 4) := hparent l ((P l).center_mem (hP l))
  cases distance
  · have h₀ := hm 0
    have h₁ := hm 1
    have h₂ := hm 2
    have h₃ := hm 3
    norm_num [graphSlotParent] at h₀ h₁ h₂ h₃
    have hx := X.dist_le hX.le h₀ h₁
    have hy := Y.dist_le hY.le h₂ h₃
    rw [dist_eq_norm] at hx hy
    have hp : 0 < (2:ℝ)^(-a) := by positivity
    constructor <;> linarith
  · have hu : ∀ l, (P l).carrier ⊆ X.carrier ∪ Y.carrier := by
      intro l x hx
      have hh := hparent l hx
      by_cases hl : l = 0 ∨ l = 3
      · exact Or.inl (by simpa [graphSlotParent,hl] using hh)
      · exact Or.inr (by simpa [graphSlotParent,hl] using hh)
    exact ⟨dyadic_four_center_differences X Y P hX hY hXa hYa (hsep rfl) hP hu 0 1,
      dyadic_four_center_differences X Y P hX hY hXa hYa (hsep rfl) hP hu 2 3⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductGraphIndices
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceProductRelativeIndices (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) : Finset GraphNonedgeIndex :=
  (((occupiedAnchorPaths X ρ n) ×ˢ (occupiedAnchorPaths X ρ n)) ×ˢ
    ((occupiedAnchorPaths Y ν n) ×ˢ (occupiedAnchorPaths Y ν n))) ×ˢ
      (((Finset.range m) ×ˢ (Finset.range m)) ×ˢ Finset.univ)
public def sourceProductGraphIndex (A B : CellPath) (e : GraphNonedgeIndex) : GraphNonedgeIndex :=
  (((A++e.1.1.1,A++e.1.1.2),(B++e.1.2.1,B++e.1.2.2)),e.2)
theorem sourceProductGraphIndex_injective (A B : CellPath) :
    Function.Injective (sourceProductGraphIndex A B) := by
  rintro ⟨⟨⟨P,P'⟩,⟨Q,Q'⟩⟩,s⟩ ⟨⟨⟨V,V'⟩,⟨W,W'⟩⟩,t⟩ he
  simpa only [sourceProductGraphIndex,Prod.mk.injEq,List.append_cancel_left_eq] using he
public noncomputable def sourceProductGraphIndices (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) (A B : CellPath) : Finset GraphNonedgeIndex := by
  classical
  exact (sourceProductRelativeIndices X Y ρ ν n m).image (sourceProductGraphIndex A B)
theorem sourceProductGraphIndices_subset {X Y : DyadicSquare} {ρ ν : Measure Plane}
    {a n m : ℕ} {A B : CellPath} (hA : A.length = a) (hB : B.length = a) :
    sourceProductGraphIndices X Y ρ ν n m A B ⊆ graphNonedgeIndices (a+n) m := by
  classical
  intro e he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  simp only [sourceProductRelativeIndices,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true] at hq
  have h0 := (Finset.mem_filter.mp hq.1.1.1).1
  have h1 := (Finset.mem_filter.mp hq.1.1.2).1
  have h2 := (Finset.mem_filter.mp hq.1.2.1).1
  have h3 := (Finset.mem_filter.mp hq.1.2.2).1
  simp only [mem_dyadicPaths] at h0 h1 h2 h3
  simp [graphNonedgeIndices,graphCellQuadIndices,sourceProductGraphIndex,mem_dyadicPaths,
    List.length_append,hA,hB,h0,h1,h2,h3,hq.2.1,hq.2.2]
theorem sourceProductGraphIndex_cells (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (e : GraphNonedgeIndex) (l : Fin 4) :
    graphQuadCells ![Q₁,Q₁,Q₂,Q₂] (sourceProductGraphIndex A B e).1 l =
      graphQuadCells ![Q₁.descendant A,Q₁.descendant A,Q₂.descendant B,Q₂.descendant B] e.1 l := by
  fin_cases l <;> simp [graphQuadCells,graphQuadPath,sourceProductGraphIndex,DyadicSquare.descendant_append]
theorem sourceProductGraphIndices_parent (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side) (A B : CellPath)
    (ρ ν : Measure Plane) (n m : ℕ) {e : GraphNonedgeIndex}
    (he : e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
    (l : Fin 4) :
    (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier ⊆
      (graphSlotParent false (Q₁.descendant A) (Q₂.descendant B) l).carrier := by
  classical
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he
  rw [sourceProductGraphIndex_cells]
  fin_cases l <;> simp only [graphSlotParent,Bool.false_eq_true,↓reduceIte,graphQuadCells,graphQuadPath] <;>
    apply DyadicSquare.descendant_subset <;>
    first | exact Q₁.descendant_side_pos hQ₁ A | exact Q₂.descendant_side_pos hQ₂ B
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductTransformPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem graphProductWeight_total {m : ℕ} (hm : 0 < m) (p : UnitCircle × UnitCircle) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ s : Bool, graphProductWeight s m j k p) = 1 := by
  simp only [Fintype.sum_bool,graphProductWeight_partition]
  simp only [graphBinWeight,← Complex.ofReal_sum,← Finset.mul_sum,
    circleAngularBin_partition hm,mul_one,Complex.ofReal_one]
theorem sourceGraphFourTransform_measurable
    (ρ : Fin 4 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ l, Measurable (fun p : Plane × UnitCircle => b l p.1 p.2)) (hW : Measurable W) :
    Measurable (fun p : ℝ × (UnitCircle × UnitCircle) => sourceGraphFourTransform ρ X M b W p.1 p.2.1 p.2.2) := by
  have hm := graphFourKernel_measurable b W hb hW
  have hi := hm.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi (fun l => (ρ l).restrict (X l)))
  simp_rw [sourceGraphFourTransform_endpoint_integral]
  exact (measurable_const (a := ((M 0*M 1)*(M 2*M 3))⁻¹)).smul hi.measurable
theorem sourceGraphFourTransform_bound
    (ρ : Fin 4 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ) (hM : ∀ l, 0 < M l)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (B : Fin 4 → ℝ) (hB : ∀ l, 0 ≤ B l) (hb : ∀ l x dir, ‖b l x dir‖ ≤ B l)
    (hW : ∀ p, ‖W p‖ ≤ 1) (r : ℝ) (u w : UnitCircle) :
    ‖sourceGraphFourTransform ρ X M b W r u w‖ ≤
      ((B 0*(ρ 0 (X 0)).toReal/M 0)*(B 1*(ρ 1 (X 1)).toReal/M 1))*
      ((B 2*(ρ 2 (X 2)).toReal/M 2)*(B 3*(ρ 3 (X 3)).toReal/M 3)) := by
  have ht := fun l dir => sourceAngularTransform_norm_le (ρ l) (X l) (M l) (hM l) (b l)
    (B l) (fun x _ => hb l x) r dir
  have hp (l : Fin 4) : 0 ≤ B l*(ρ l (X l)).toReal/M l :=
    div_nonneg (mul_nonneg (hB l) ENNReal.toReal_nonneg) (hM l).le
  simp only [sourceGraphFourTransform,norm_mul,Complex.norm_conj]
  calc
    _ ≤ 1*((B 0*(ρ 0 (X 0)).toReal/M 0)*(B 1*(ρ 1 (X 1)).toReal/M 1))*
        ((B 2*(ρ 2 (X 2)).toReal/M 2)*(B 3*(ρ 3 (X 3)).toReal/M 3)) := by
      exact mul_le_mul
        (mul_le_mul (hW (u,w)) (mul_le_mul (ht 0 u) (ht 1 u) (norm_nonneg _) (hp 0))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
        (mul_le_mul (ht 2 w) (ht 3 w) (norm_nonneg _) (hp 2))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg zero_le_one (mul_nonneg (hp 0) (hp 1)))
    _ = _ := by ring
theorem sourceGraphFourTransform_product_partition
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ) (hm : 0 < m)
    (M₁ M₂ : ℝ) (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hb₁ : Measurable (fun p : Plane × UnitCircle => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : Plane × UnitCircle => b₂ p.1 p.2))
    (C₁ C₂ : ℝ) (hC₁ : ∀ x dir, ‖b₁ x dir‖ ≤ C₁) (hC₂ : ∀ x dir, ‖b₂ x dir‖ ≤ C₂)
    (r : ℝ) (u w : UnitCircle) :
    sourceGraphFourTransform ![ρ,ρ,ν,ν] ![X.carrier,X.carrier,Y.carrier,Y.carrier]
      ![M₁,M₁,M₂,M₂] ![b₁,b₁,b₂,b₂] (fun _ => 1) r u w =
    ∑ e ∈ sourceProductRelativeIndices X Y ρ ν n m,
      sourceGraphFourTransform ![ρ,ρ,ν,ν]
        (fun l => (graphQuadCells ![X,X,Y,Y] e.1 l).carrier)
        ![M₁,M₁,M₂,M₂] ![b₁,b₁,b₂,b₂] (graphProductWeight e.2.2 m e.2.1.1 e.2.1.2) r u w := by
  classical
  simp only [sourceProductRelativeIndices,Finset.sum_product]
  simp only [sourceGraphFourTransform,graphQuadCells,graphQuadPath,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,one_mul]
  simp only [← Finset.sum_mul,graphProductWeight_total hm,one_mul]
  rw [sourceAngularTransform_split X hX ρ n M₁ M₁ hM₁ b₁ hb₁ C₁ hC₁,
    sourceAngularTransform_split Y hY ν n M₂ M₂ hM₂ b₂ hb₂ C₂ hC₂]
  simp only [div_self hM₁,div_self hM₂,one_smul]
  simp only [← Finset.mul_sum,← Finset.sum_mul,← map_sum]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphFourMassBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_four_spatial_ae_carrier (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (hX : ∀ i, MeasurableSet (X i)) :
    ∀ᵐ x ∂Measure.pi (fun i => (ρ i).restrict (X i)), ∀ i, x i ∈ X i := by
  apply Filter.eventually_all.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem (hX i))
theorem normalized_four_integral_norm_le (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (hX : ∀ i, MeasurableSet (X i))
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 < M i) (F : (Fin 4 → Plane) → ℂ) {ε : ℝ}
    (hb : ∀ x, (∀ i, x i ∈ X i) → ‖F x‖ ≤ ε) :
    ‖((M 0*M 1)*(M 2*M 3))⁻¹ • (∫ x, F x ∂Measure.pi (fun i => (ρ i).restrict (X i)))‖ ≤
      ε * ∏ i : Fin 4, (ρ i (X i)).toReal / M i := by
  let μ := Measure.pi (fun i => (ρ i).restrict (X i))
  have he : ∀ᵐ x ∂μ, ‖F x‖ ≤ ε := (graph_four_spatial_ae_carrier ρ X hX).mono (fun x hx => hb x hx)
  have hi := norm_integral_le_of_norm_le_const he
  have hm : μ.real univ = ∏ i : Fin 4, (ρ i (X i)).toReal := by
    simp only [μ,Measure.real,Measure.pi_univ,Measure.restrict_apply_univ,ENNReal.toReal_prod]
  rw [hm] at hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos (mul_pos (hM 0) (hM 1)) (mul_pos (hM 2) (hM 3))))]
  apply (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (mul_nonneg (mul_pos (hM 0) (hM 1)).le (mul_pos (hM 2) (hM 3)).le))).trans_eq
  simp only [Fin.prod_univ_four,div_eq_mul_inv,mul_inv_rev]
  ring
theorem normalized_four_integral_power_le (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (hX : ∀ i, MeasurableSet (X i))
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 < M i) (F : (Fin 4 → Plane) → ℂ)
    {R lam U : ℝ} (hR : 0 < R)
    (hb : ∀ x, (∀ i, x i ∈ X i) → ‖F x‖ ≤ R^(-U))
    (hm : ∀ i, (ρ i (X i)).toReal / M i ≤ R^(3*lam)) :
    ‖((M 0*M 1)*(M 2*M 3))⁻¹ • (∫ x, F x ∂Measure.pi (fun i => (ρ i).restrict (X i)))‖ ≤
      R^(-U+12*lam) := by
  apply (normalized_four_integral_norm_le ρ X hX M hM F hb).trans
  have hprod : (∏ i : Fin 4, (ρ i (X i)).toReal / M i) ≤ ∏ _i : Fin 4, R^(3*lam) :=
    Finset.prod_le_prod (fun i _ => div_nonneg ENNReal.toReal_nonneg (hM i).le) (fun i _ => hm i)
  calc
    _ ≤ R^(-U)*(∏ _i : Fin 4, R^(3*lam)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = R^(-U+12*lam) := by
      simp only [Fin.prod_univ_four,← Real.rpow_add hR]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphTransformChart
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceGraphFourTransform_chart
    (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : UnitCircle × UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hbcont : ∀ i x, Continuous (b i x)) (hW : Continuous W)
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (hw : ∀ p, ‖W p‖ ≤ 1) {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) {R : ℝ} (hR : 0 < R) (axis : ℝ)
    (hchart : ∀ φ z, W (sourceUnitDirection (φ+Real.arctan z),
      sourceUnitDirection (φ-Real.arctan z+axis)) ≠ 0 → |z| ≤ 4) :
    R⁻¹ • (∫ r : ℝ, ∫ u, ∫ v, Ψ (r/R) • sourceGraphFourTransform ρ X M b W r u v
      ∂sourceArcLength ∂sourceArcLength) =
      ((M 0*M 1)*(M 2*M 3))⁻¹ •
        (∫ p : ℝ × Plane, ∫ x, graphTransport (graphFourKernel b W x) Ψ R axis p
          ∂Measure.pi (fun i => (ρ i).restrict (X i))) := by
  let μ := Measure.pi (fun i => (ρ i).restrict (X i))
  let c := ((M 0*M 1)*(M 2*M 3))⁻¹
  have he (r : ℝ) (u v : UnitCircle) :
      Ψ (r/R) • sourceGraphFourTransform ρ X M b W r u v =
        c • (∫ x, graphOriginalKernel b W Ψ R (r,(u,v)) x ∂μ) := by
    rw [sourceGraphFourTransform_endpoint_integral]
    change Ψ (r/R) • (c • (∫ x, graphFourKernel b W x r u v ∂μ)) = _
    rw [smul_comm]
    apply congrArg (fun value : ℂ => c • value)
    exact (integral_smul _ _).symm
  simp_rw [he, integral_smul]
  rw [smul_comm (R⁻¹) c]
  apply congrArg (fun value : ℂ => c • value)
  rw [graphOriginalKernel_spatial_swap μ b W hb hW.measurable B hB hbound hw
    hΨ.measurable hsupp hC hc hR]
  exact graphFourKernel_spatial_chart μ b W hb hbcont hW B hB hbound hw hΨ hsupp hC hc hR axis hchart
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphInheritedTransformChart
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem continuous_supported_bump_bound {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |Ψ t| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (1/4:ℝ) 4)).exists_bound_of_continuousOn
    hΨ.continuousOn
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t
  by_cases hz : Ψ t = 0
  · simp only [hz, abs_zero]; exact le_max_left _ _
  · exact (hC t (Ioo_subset_Icc_self (hsupp t hz))).trans (le_max_right _ _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GraphActualFrequencySupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphSourceWeight_sqrt_bound (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    (φ z : ℝ)
    (h : graphSourceWeight distance plus axis n j k
      (sourceUnitDirection (φ+Real.arctan z),
        sourceUnitDirection (φ-Real.arctan z+graphSourceChartAxis distance plus)) ≠ 0) :
    Real.sqrt (1+z^2) ≤ 4 := by
  apply (graph_parameter_bound φ z _).1
  cases distance
  · cases plus
    · have hs : (sourceUnitDirection (φ+Real.arctan z),
          sourceUnitDirection (φ-Real.arctan z+Real.pi)) ∈ tsupport circleGraphSignMinus := by
        apply subset_closure
        intro hz
        exact h (by simp [graphSourceWeight, graphSourceChartAxis, graphProductWeight, hz])
      have hh := circleGraphSignMinus_tsupport hs
      change 1 ≤ ‖sourceDirection (φ+Real.arctan z)-sourceDirection (φ-Real.arctan z+Real.pi)‖ at hh
      rw [sourceDirection_add_pi, sub_neg_eq_add] at hh
      linarith
    · have hs : (sourceUnitDirection (φ+Real.arctan z),
          sourceUnitDirection (φ-Real.arctan z)) ∈ tsupport circleGraphSignPlus := by
        apply subset_closure
        intro hz
        exact h (by simp [graphSourceWeight, graphSourceChartAxis, graphProductWeight, hz])
      have hh := circleGraphSignPlus_tsupport hs
      change 1 ≤ ‖sourceDirection (φ+Real.arctan z)+sourceDirection (φ-Real.arctan z)‖ at hh
      linarith
  · have he : graphRotatedDistanceWeight axis n j k
        (sourceUnitDirection (φ+Real.arctan z), sourceUnitDirection (φ-Real.arctan z)) ≠ 0 := by
      simpa only [graphSourceWeight, graphSourceChartAxis, ↓reduceIte, add_zero] using h
    rw [graphRotatedDistanceWeight_eq] at he
    have hu : sourceConeCircle axis (sourceUnitDirection (φ+Real.arctan z)) ≠ 0 := by
      intro hz; exact he (by simp [hz])
    have hv : sourceConeCircle axis (sourceUnitDirection (φ-Real.arctan z)) ≠ 0 := by
      intro hz; exact he (by simp [hz])
    have hh := sourceConeCircle_plus_nondegenerate axis _ _ (subset_closure hu) (subset_closure hv)
    exact (by norm_num : (1/2:ℝ) ≤ 6/5).trans hh
theorem graphActualTransport_frequency_support
    (b : Fin 4 → Plane → UnitCircle → ℂ) (x : Fin 4 → Plane)
    (distance plus : Bool) (axis : ℝ) (n j k : ℕ)
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    (R : ℝ) (p : ℝ × Plane)
    (hp : graphTransport (graphFourKernel b (graphSourceWeight distance plus axis n j k) x)
      Ψ R (graphSourceChartAxis distance plus) p ≠ 0) :
    1/8 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 8 ∧ |p.1| ≤ 4 := by
  have hb : Ψ (‖p.2‖*Real.sqrt (1+p.1^2)/2) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hf : graphFourKernel b (graphSourceWeight distance plus axis n j k) x
      (R*(‖p.2‖*Real.sqrt (1+p.1^2)/2))
      (sourceUnitDirection (graphPlaneAngle p.2+Real.arctan p.1))
      (sourceUnitDirection (graphPlaneAngle p.2-Real.arctan p.1+graphSourceChartAxis distance plus)) ≠ 0 := by
    intro hz; exact hp (by simp [graphTransport, hz])
  have hw := graphFourKernel_weight_ne_zero b _ x _ _ _ hf
  have hs := graphSourceWeight_sqrt_bound distance plus axis n j k _ _ hw
  have hz := graphSourceWeight_parameter distance plus axis n j k _ _ hw
  have hr := hsupp _ hb
  have hlow : 1 ≤ Real.sqrt (1+p.1^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg p.1]
  refine ⟨?_,?_,hz⟩
  · nlinarith [hr.1, mul_le_mul_of_nonneg_left hs (norm_nonneg p.2)]
  · nlinarith [hr.2, mul_le_mul_of_nonneg_left hlow (norm_nonneg p.2)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphAmplitudeSupport
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
public def graphAmplitudeCompact : Set (Plane × ℝ) :=
  (closedBall 0 8 ×ˢ Icc (-4) 4) ∩ {p | 1/8 ≤ ‖p.1‖}
theorem graphAmplitudeCompact_isCompact : IsCompact graphAmplitudeCompact :=
  ((isCompact_closedBall (0:Plane) 8).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_fst.norm)
theorem graphAmplitudePullback_norm_transport (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (Ψ : ℝ → ℝ) (R : ℝ) (p : Plane × ℝ) :
    ‖graphAmplitudePullback b x distance plus axis δ j k Ψ p‖ =
      ‖graphTransport (graphFourKernel b (graphSourceWeight distance plus axis (angularBinCount δ) j k) x)
        Ψ R (graphSourceChartAxis distance plus) (p.2,p.1)‖ := by
  simp only [graphAmplitudePullback,graphShellJacobian,graphTransport,graphFourKernel,
    norm_smul,norm_mul,sourcePlaneWave_norm,one_mul,mul_one,Complex.norm_real]
  ring
theorem graphAmplitudePullback_tsupport (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    tsupport (graphAmplitudePullback b x distance plus axis δ j k Ψ) ⊆ graphAmplitudeCompact := by
  apply closure_minimal _ graphAmplitudeCompact_isCompact.isClosed
  intro p hp
  have hn : graphTransport
      (graphFourKernel b (graphSourceWeight distance plus axis (angularBinCount δ) j k) x)
      Ψ 1 (graphSourceChartAxis distance plus) (p.2,p.1) ≠ 0 := by
    intro he
    apply hp
    apply norm_eq_zero.mp
    rw [graphAmplitudePullback_norm_transport b x distance plus axis δ j k Ψ 1 p,he,norm_zero]
  have hb := graphActualTransport_frequency_support b x distance plus axis (angularBinCount δ) j k hsupp 1 (p.2,p.1) hn
  refine ⟨⟨?_,abs_le.mp hb.2.2⟩,hb.1⟩
  simpa only [mem_closedBall,dist_zero_right] using hb.2.1
theorem GraphDerivativeBound.global_smooth {n : ℕ} {f : (Plane × ℝ) → ℂ} {C D : ℝ}
    (hf : GraphDerivativeBound n f C D) (hs : tsupport f ⊆ graphAmplitudeCompact) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.1 ≠ 0
  · exact (hf.smooth p hp).contDiffAt (graphSmoothDomain_isOpen.mem_nhds hp)
  · have hn : p ∉ tsupport f := by
      intro hmem
      have hlo : (1:ℝ)/8 ≤ ‖p.1‖ := (hs hmem).2
      rw [not_ne_iff.mp hp,norm_zero] at hlo
      norm_num at hlo
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
theorem GraphDerivativeBound.global_bound {n : ℕ} {f : (Plane × ℝ) → ℂ} {C D : ℝ}
    (hf : GraphDerivativeBound n f C D) (hs : tsupport f ⊆ graphAmplitudeCompact)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (j : ℕ) (hj : j ≤ n) (p : Plane × ℝ) :
    ‖iteratedFDeriv ℝ j f p‖ ≤ C*D^j := by
  by_cases hp : p ∈ graphAmplitudeCompact
  · apply hf.bound j hj p.1 p.2 _ (abs_le.mpr hp.1.2) hp.2
    simpa only [mem_closedBall,dist_zero_right] using hp.1.1
  · have hz : iteratedFDeriv ℝ j f p = 0 := by
      apply Function.notMem_support.mp
      intro hmem
      exact hp (hs (support_iteratedFDeriv_subset j hmem))
    rw [hz,norm_zero]
    exact mul_nonneg hC (pow_nonneg hD j)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphCompleteWeightSupport
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ComplexConjugate
public def graphSourceSign (distance plus : Bool) : ℝ :=
  if distance then 1 else if plus then 1 else -1
theorem graphSourceSign_cases (distance plus : Bool) :
    graphSourceSign distance plus = 1 ∨ graphSourceSign distance plus = -1 := by
  cases distance <;> cases plus <;> norm_num [graphSourceSign]
public noncomputable def graphSourceBinDirection (distance : Bool) (axis : ℝ)
    (u : UnitCircle) : UnitCircle := if distance then sourceCircleRotate (-axis) u else u
theorem graphSourceBinDirection_continuous (distance : Bool) (axis : ℝ) :
    Continuous (graphSourceBinDirection distance axis) := by
  cases distance
  · exact continuous_id
  · exact (sourceCircleRotate_isometry (-axis)).continuous
theorem graphSourceBinDirection_dist (distance : Bool) (axis : ℝ) (u v : UnitCircle) :
    dist (graphSourceBinDirection distance axis u) (graphSourceBinDirection distance axis v) = dist u v := by
  cases distance
  · rfl
  · exact sourceCircleRotate_dist (-axis) u v
theorem graphSourceWeight_support_bins (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    tsupport (graphSourceWeight distance plus axis n j k) ⊆
      {p | graphSourceBinDirection distance axis p.1 ∈ tsupport (circleAngularBin n j) ∧
        graphSourceBinDirection distance axis p.2 ∈ tsupport (circleAngularBin n k)} := by
  apply closure_minimal
  · intro p hp
    constructor
    · apply subset_closure
      intro hz
      apply hp
      cases distance <;> simp_all [graphSourceWeight, graphSourceBinDirection,
        graphRotatedDistanceWeight, graphDistanceWeight, graphProductWeight, graphBinWeight]
    · apply subset_closure
      intro hz
      apply hp
      cases distance <;> simp_all [graphSourceWeight, graphSourceBinDirection,
        graphRotatedDistanceWeight, graphDistanceWeight, graphProductWeight, graphBinWeight]
  · exact (isClosed_closure.preimage ((graphSourceBinDirection_continuous distance axis).comp continuous_fst)).inter
      (isClosed_closure.preimage ((graphSourceBinDirection_continuous distance axis).comp continuous_snd))
theorem graphSourceWeight_support_nondegenerate (distance plus : Bool) (axis : ℝ) (n j k : ℕ) :
    tsupport (graphSourceWeight distance plus axis n j k) ⊆
      {p | 1/2 ≤ ‖(p.1:Plane)+graphSourceSign distance plus • (p.2:Plane)‖} := by
  apply closure_minimal
  · intro p hp
    cases distance
    · have hs : p ∈ tsupport (circleGraphSignWeight (graphSourceSign false plus)) := by
        apply subset_closure
        intro hz
        apply hp
        cases plus <;> simp_all [graphSourceWeight, graphSourceSign, circleGraphSignWeight, graphProductWeight]
        norm_num at hz
        exact hp.2 hz
      exact circleGraphSignWeight_nondegenerate _ (graphSourceSign_cases false plus) hs
    · have he : graphRotatedDistanceWeight axis n j k p ≠ 0 := hp
      rw [graphRotatedDistanceWeight_eq] at he
      have hu : sourceConeCircle axis p.1 ≠ 0 := by intro hz; exact he (by simp [hz])
      have hv : sourceConeCircle axis p.2 ≠ 0 := by intro hz; exact he (by simp [hz])
      have hb := sourceConeCircle_plus_nondegenerate axis p.1 p.2 (subset_closure hu) (subset_closure hv)
      change 1/2 ≤ ‖(p.1:Plane)+(1:ℝ) • (p.2:Plane)‖
      simpa only [one_smul] using (by norm_num : (1/2:ℝ) ≤ 6/5).trans hb
  · exact isClosed_le continuous_const (by fun_prop)
theorem graphSourceWeight_complete_representative {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ)
    (hS : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty) :
    ∃ q ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
      ∀ p ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
      |graphChartZ (p.1:Plane) (graphSourceSign distance plus • (p.2:Plane))-
        graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))|+
      dist (graphChartAxis (p.1:Plane) (graphSourceSign distance plus • (p.2:Plane)))
        (graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))) ≤ 112*δ := by
  have hb := graphSourceWeight_support_bins distance plus axis (angularBinCount δ) j k
  have hv := graph_complete_support_representative _ (4*δ) (graphSourceSign_cases distance plus) _ hS
    (graphSourceWeight_support_nondegenerate distance plus axis (angularBinCount δ) j k) ?_
  · convert hv using 1
    ring_nf
  · intro p hp q hq
    have h₁ := circleAngularBin_scale_diameter hδ hcap j (hb hp).1 (hb hq).1
    have h₂ := circleAngularBin_scale_diameter hδ hcap k (hb hp).2 (hb hq).2
    rw [graphSourceBinDirection_dist] at h₁ h₂
    exact ⟨h₁,h₂⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphAmplitudeRepresentative
section
namespace OAI
namespace PlanarFalconer
open Set
theorem graph_directions_chartZ (φ z : ℝ) :
    graphChartZ (sourceDirection (φ+Real.arctan z)) (sourceDirection (φ-Real.arctan z)) = z := by
  let u := sourceDirection (φ+Real.arctan z)
  let v := sourceDirection (φ-Real.arctan z)
  have hn : 0 < ‖u+v‖ := by rw [graph_directions_sum_norm]; positivity
  have hd := graph_chart_difference u v (norm_sourceDirection _) (norm_sourceDirection _) (norm_pos_iff.mp hn)
  have he : u-v = z • quarterTurn (u+v) := by
    dsimp [u,v]
    rw [graph_directions_sum, quarterTurn_smul, sourceDirection_add_arctan, sourceDirection_sub_arctan]
    module
  have hq : quarterTurn (u+v) ≠ 0 := by rw [← norm_ne_zero_iff,graph_quarterTurn_norm]; exact hn.ne'
  exact (smul_left_injective ℝ hq) (hd.symm.trans he)
theorem graph_directions_chartAxis (φ z : ℝ) :
    graphChartAxis (sourceDirection (φ+Real.arctan z)) (sourceDirection (φ-Real.arctan z)) = sourceDirection φ := by
  rw [graphChartAxis, graph_directions_sum_norm, graph_directions_sum, smul_smul,
    inv_mul_cancel₀ (by positivity : (2:ℝ)/Real.sqrt (1+z^2) ≠ 0), one_smul]
public noncomputable def graphSourceEndpoints (distance plus : Bool) (p : Plane × ℝ) : UnitCircle × UnitCircle :=
  (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
    sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus))
theorem graphSourceEndpoints_signed (distance plus : Bool) (p : Plane × ℝ) :
    graphSourceSign distance plus • ((graphSourceEndpoints distance plus p).2:Plane) =
      sourceDirection (graphPlaneAngle p.1-Real.arctan p.2) := by
  cases distance <;> cases plus <;>
    simp [graphSourceEndpoints,graphSourceSign,graphSourceChartAxis,sourceUnitDirection,sourceDirection_add_pi]
theorem graphSourceEndpoints_coordinates (distance plus : Bool) {p : Plane × ℝ} (hp : p.1 ≠ 0) :
    graphChartZ ((graphSourceEndpoints distance plus p).1:Plane)
        (graphSourceSign distance plus • ((graphSourceEndpoints distance plus p).2:Plane)) = p.2 ∧
    graphChartAxis ((graphSourceEndpoints distance plus p).1:Plane)
        (graphSourceSign distance plus • ((graphSourceEndpoints distance plus p).2:Plane)) = graphNormalizedAxis p.1 := by
  rw [graphSourceEndpoints_signed]
  change graphChartZ (sourceDirection _) _ = _ ∧ graphChartAxis (sourceDirection _) _ = _
  rw [graph_directions_chartZ, graph_directions_chartAxis,graphNormalizedAxis_eq_all hp]
  exact ⟨rfl,rfl⟩
theorem graphAmplitudePullback_weight_nonzero (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (Ψ : ℝ → ℝ) {p : Plane × ℝ}
    (hp : graphAmplitudePullback b x distance plus axis δ j k Ψ p ≠ 0) :
    graphSourceWeight distance plus axis (angularBinCount δ) j k (graphSourceEndpoints distance plus p) ≠ 0 := by
  intro hz
  apply hp
  change graphSourceWeight distance plus axis (angularBinCount δ) j k
    (sourceUnitDirection (graphPlaneAngle p.1+Real.arctan p.2),
      sourceUnitDirection (graphPlaneAngle p.1-Real.arctan p.2+graphSourceChartAxis distance plus)) = 0 at hz
  simp [graphAmplitudePullback,graphFourAmplitude,hz]
public def GraphSourceRepresentative (distance plus : Bool) (axis δ : ℝ) (j k : ℕ)
    (q : UnitCircle × UnitCircle) : Prop :=
  q ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k) ∧
    ∀ w ∈ tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k),
    |graphChartZ (w.1:Plane) (graphSourceSign distance plus • (w.2:Plane))-
      graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))|+
    dist (graphChartAxis (w.1:Plane) (graphSourceSign distance plus • (w.2:Plane)))
      (graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))) ≤ 112*δ
theorem graphSourceRepresentative_exists {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ)
    (hS : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty) :
    ∃ q, GraphSourceRepresentative distance plus axis δ j k q :=
  graphSourceWeight_complete_representative hδ hcap distance plus axis j k hS
theorem GraphSourceRepresentative.amplitude_coordinates
    {distance plus : Bool} {axis δ : ℝ} {j k : ℕ} {q : UnitCircle × UnitCircle}
    (hq : GraphSourceRepresentative distance plus axis δ j k q)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (x : Fin 4 → Plane)
    {Ψ : ℝ → ℝ} (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {p : Plane × ℝ} (hp : graphAmplitudePullback b x distance plus axis δ j k Ψ p ≠ 0) :
    |p.2-graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))|+
      dist (graphNormalizedAxis p.1) (graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))) ≤ 112*δ := by
  have hs := graphAmplitudePullback_tsupport b x distance plus axis δ j k hsupp (subset_closure hp)
  have hlo : (1:ℝ)/8 ≤ ‖p.1‖ := hs.2
  have hn : p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw := hq.2 _ (subset_closure (graphAmplitudePullback_weight_nonzero b x distance plus axis δ j k Ψ hp))
  rw [(graphSourceEndpoints_coordinates distance plus hn).1,
    (graphSourceEndpoints_coordinates distance plus hn).2] at hw
  exact hw
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeErrorScale
section
namespace OAI
namespace PlanarFalconer
theorem graph_representative_error_small {sig C : ℝ} (hsig : 0 < sig) (_hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p θ ℓ : ℝ, 0 ≤ θ → 0 ≤ ℓ →
      θ ≤ graphUncappedAngularScale N sig (p-a) → ℓ ≤ C*(2:ℝ)^(-a) →
      20*(2:ℝ)^(-p)+θ*ℓ ≤ ((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig))/2 := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by positivity : 0 < 20*sig) (2*(20+C))
  refine ⟨N₀,?_⟩
  intro N hN a p θ ℓ _hθ hℓ hθbound hℓbound
  let R : ℝ := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by positivity
  have h10 : 1 ≤ R^(10*sig) := Real.one_le_rpow hR (by positivity)
  have hpow : R^(30*sig) = R^(20*sig)*R^(10*sig) := by
    rw [← Real.rpow_add hRpos]
    congr 1
    ring
  have he : graphUncappedAngularScale N sig (p-a)*(C*(2:ℝ)^(-a)) = C*(2:ℝ)^(-p)*R^(10*sig) := by
    dsimp [graphUncappedAngularScale,R]
    calc
      _ = C*((2:ℝ)^(-(p-a))*(2:ℝ)^(-a))*((2:ℝ)^N)^(10*sig) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 3
        ring
  have hprod := mul_le_mul hθbound hℓbound hℓ (graphUncappedAngularScale_pos N sig (p-a)).le
  rw [he] at hprod
  have hconst : 2*(20+C) ≤ R^(20*sig) := hN₀ N hN
  have hgain := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (2:ℝ)^(-p)*R^(10*sig))
  have hone := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ (2:ℝ)^(-p))
  change _ ≤ ((2:ℝ)^(-p)*R^(30*sig))/2
  rw [hpow]
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphActualNonedgeGeometry
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def graphNonedgeThreshold (N : ℕ) (sig p : ℝ) : ℝ :=
  (2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)
public noncomputable def graphRepresentativeZ (distance plus : Bool) (q : UnitCircle × UnitCircle) : ℝ :=
  graphChartZ (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))
public noncomputable def graphRepresentativeAxis (distance plus : Bool) (q : UnitCircle × UnitCircle) : Plane :=
  graphChartAxis (q.1:Plane) (graphSourceSign distance plus • (q.2:Plane))
theorem uniform_graph_actual_nonedge_geometry {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p c₀ : ℝ, 0 < c₀ →
    ∀ P : Fin 4 → DyadicSquare, (∀ i, 0 < (P i).side) →
    (∀ i, (P i).side ≤ (2:ℝ)^(-p)) →
    ‖(P 0).center-(P 1).center‖ ≤ 2004*(2:ℝ)^(-a) →
    ‖(P 2).center-(P 3).center‖ ≤ 2004*(2:ℝ)^(-a) →
    ∀ (distance plus : Bool) (axis : ℝ) (j k : ℕ) (q : UnitCircle × UnitCircle),
    GraphSourceRepresentative distance plus axis (graphAngularScale N sig (p-a) c₀) j k q →
    ∀ (b : Fin 4 → Plane → UnitCircle → ℂ) (x : Fin 4 → Plane),
    (∀ i, x i ∈ (P i).carrier) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) →
    ∀ η : Plane, ∀ z : ℝ,
    graphAmplitudePullback b x distance plus axis (graphAngularScale N sig (p-a) c₀) j k Ψ (η,z) ≠ 0 →
    let s := graphSourceSign distance plus
    let z₀ := graphRepresentativeZ distance plus q
    let e₀ := graphRepresentativeAxis distance plus q
    let v₀ := (P 0).center-(P 1).center
    let w₀ := (P 2).center-(P 3).center
    ‖(graphA z (x 0-x 1)+s • graphB z (x 2-x 3))-(graphA z₀ v₀+s • graphB z₀ w₀)‖ ≤
      graphNonedgeThreshold N sig p/2 ∧
    |inner ℝ (graphNormalizedAxis η) (graphDerivative s (x 0-x 1) (x 2-x 3))-
      inner ℝ e₀ (graphDerivative s v₀ w₀)| ≤ graphNonedgeThreshold N sig p/2 := by
  obtain ⟨N₀,hN₀⟩ := graph_representative_error_small (C := 112*2004) hsig (by norm_num)
  refine ⟨N₀,?_⟩
  intro N hN a p c₀ hc P hP hPp hc₀ hc₁ distance plus axis j k q hq b x hx Ψ hsupp η z hf
  dsimp only
  let δ := graphAngularScale N sig (p-a) c₀
  let ℓ := 2004*(2:ℝ)^(-a)
  have hδ : 0 ≤ δ := (graphAngularScale_pos N sig (p-a) hc).le
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  have hsmall : 20*(2:ℝ)^(-p)+(112*δ)*ℓ ≤ graphNonedgeThreshold N sig p/2 := by
    have he := hN₀ N hN a p δ (112*ℓ) hδ (by positivity) (min_le_right _ _)
      (by dsimp [ℓ]; ring_nf; exact le_rfl)
    dsimp only [graphNonedgeThreshold]
    convert he using 1
    ring
  have hmove := hq.amplitude_coordinates b x hsupp hf
  have hzmove : |z-graphRepresentativeZ distance plus q| ≤ 112*δ :=
    (le_add_of_nonneg_right (dist_nonneg)).trans hmove
  have hemove : ‖graphNormalizedAxis η-graphRepresentativeAxis distance plus q‖ ≤ 112*δ := by
    rw [← dist_eq_norm]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hmove
  have hs : |graphSourceSign distance plus| = 1 := by
    rcases graphSourceSign_cases distance plus with he | he <;> rw [he] <;> norm_num
  have hv := dyadic_four_endpoint_errors P x hP hPp hx 0 1
  have hw := dyadic_four_endpoint_errors P x hP hPp hx 2 3
  have hsupport := graphAmplitudePullback_tsupport b x distance plus axis δ j k hsupp (subset_closure hf)
  have hz : |z| ≤ 4 := abs_le.mpr hsupport.1.2
  have hlo : (1:ℝ)/8 ≤ ‖η‖ := hsupport.2
  have hη : η ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : ‖graphNormalizedAxis η‖ = 1 := by
    rw [graphNormalizedAxis_eq_all hη,norm_sourceDirection]
  constructor
  · exact (graph_vector_perturbation _ z _ _ _ _ _ hs (by positivity) (by positivity) hℓ
      hz hzmove hv hw hc₀ hc₁).trans hsmall
  · apply (graph_scalar_perturbation _ _ _ _ _ _ _ hs (by positivity) (by positivity) hℓ
      he hemove hv hw hc₀ hc₁).trans
    exact (by nlinarith [show (0:ℝ) ≤ (2:ℝ)^(-p) by positivity] :
      4*(2:ℝ)^(-p)+(112*δ)*ℓ ≤ 20*(2:ℝ)^(-p)+(112*δ)*ℓ).trans hsmall
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeAmplitude
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem GraphDerivativeBound.rescale {n : ℕ} {f : (Plane × ℝ) → ℂ} {C D q E : ℝ}
    (hf : GraphDerivativeBound n f C D) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hE : 0 ≤ E) (hle : D ≤ q*E) :
    GraphDerivativeBound n f (C*q^n) E := by
  refine ⟨hf.smooth,?_⟩
  intro j hj η z hhi hz hlo
  calc
    _ ≤ C*D^j := hf.bound j hj η z hhi hz hlo
    _ ≤ C*(q*E)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hle _) hC
    _ = (C*q^j)*E^j := by rw [mul_pow]; ring
    _ ≤ (C*q^n)*E^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hj) hC) (pow_nonneg hE _)
theorem uniform_actual_graph_amplitude_E {sig : ℝ} (hsig : 0 < sig) (K n : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ a, DecidableEq (ι a)],
    ∀ (S : ∀ a, Finset (ι a)) (d : ∀ a, ι a → PolicyDescriptor) (k : ∀ a, ι a → ℕ),
    (∀ a, (S a).card ≤ (N+1)^3+1) → (∀ a, (∑ t ∈ S a, k a t) ≤ K) →
    ∀ L : ℕ, (∀ a t, t ∈ S a → descriptorLength (d a t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ a, 0 < (Q a).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ a, ‖h a (x a)‖ ≤ 1) → ∀ t u : ℝ, 0 ≤ u →
    t ≤ u+2*sig*(N:ℝ) → (L:ℝ) ≤ u+2*sig*(N:ℝ) →
    ∀ (distance plus : Bool) (axis : ℝ) (j₁ j₂ : ℕ),
    let b := fun a => inheritedCircleSymbol (S a) (d a) (k a) (Q a) (ρ a) (mass a)
      N lam sig J i (h a)
    GraphDerivativeBound n (graphAmplitudePullback b x distance plus axis (graphAngularScale N sig t c₀) j₁ j₂ Ψ)
      A (graphNonedgeDerivativeScale N sig u) := by
  obtain ⟨A,hA,N₀,hb⟩ := uniform_actual_graph_amplitude hsig K n hΨ
  let q := 2+4*max 1 c₀⁻¹
  have hq : 1 ≤ q := by dsimp [q]; linarith [le_max_left (1:ℝ) c₀⁻¹]
  refine ⟨A*q^n,mul_nonneg hA (pow_nonneg (zero_le_one.trans hq) _),N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx t u hu ht hLu distance plus axis j₁ j₂
  have he := hb N hN S d k hcard hK L hL Q hQ ρ mass lam J i h x hx
    (graphAngularScale N sig t c₀) (graphAngularScale_pos N sig t hc)
    ((min_le_left _ _).trans hcap) distance plus axis j₁ j₂
  exact he.rescale hA (by have := sourceSymbolScale_pos N sig L; positivity) hq
    (zero_le_one.trans (graphNonedgeDerivativeScale_one_le N hsig.le hu))
    (graph_total_amplitude_scale N L hsig.le hu hc ht hLu)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSliceDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
theorem graph_z_slice_derivative_le {f : (Plane × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (η : Plane) (z : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun t => f (η,t)) z‖ ≤ ‖iteratedFDeriv ℝ n f (η,z)‖ := by
  let g : (Plane × ℝ) → ℂ := fun p => f (p+(η,0))
  let L : ℝ →L[ℝ] (Plane × ℝ) := ContinuousLinearMap.inr ℝ Plane ℝ
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have he : (fun t => f (η,t)) = g ∘ L := by funext t; simp [g,L]
  rw [he,← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    L.iteratedFDeriv_comp_right hg z (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hn : ‖L‖ = 1 := ContinuousLinearMap.norm_inr ℝ Plane ℝ
  simp only [hn,Finset.prod_const_one,mul_one]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_right]
  simp [L]
theorem graph_z_slice_tsupport {f : (Plane × ℝ) → ℂ}
    (hs : tsupport f ⊆ graphAmplitudeCompact) (η : Plane) :
    tsupport (fun t => f (η,t)) ⊆ Icc (-4:ℝ) 4 := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  exact (hs (subset_closure hz)).1.2
theorem GraphDerivativeBound.z_slice {n : ℕ} {f : (Plane × ℝ) → ℂ} {C D : ℝ}
    (hf : GraphDerivativeBound n f C D) (hs : tsupport f ⊆ graphAmplitudeCompact)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (η : Plane) :
    ContDiff ℝ ∞ (fun z => f (η,z)) ∧
      tsupport (fun z => f (η,z)) ⊆ Icc (-4:ℝ) 4 ∧
      ∀ j ≤ n, ∀ z, ‖iteratedDeriv j (fun t => f (η,t)) z‖ ≤ C*D^j := by
  have hg := hf.global_smooth hs
  refine ⟨hg.comp (contDiff_const.prodMk contDiff_id),graph_z_slice_tsupport hs η,?_⟩
  intro j hj z
  exact (graph_z_slice_derivative_le hg η z j).trans (hf.global_bound hs hC hD j hj (η,z))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphZNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem compact_affine_phase_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Icc (-4:ℝ) 4) {C D τ : ℝ} (hτ : τ ≠ 0) (b : ℝ) (n : ℕ)
    (hb : ∀ z, ‖iteratedDeriv n f z‖ ≤ C*D^n) :
    ‖∫ z : ℝ, Complex.exp (Complex.I*((b+τ*z):ℂ))*f z‖ ≤ 8*C*D^n/|τ|^n := by
  let ξ := -τ/(2*Real.pi)
  have hξ : ξ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hτ) (by positivity)
  have he := compact_linear_phase_bound hf hs (by norm_num) hξ n hb
  have hphase (z : ℝ) : Complex.exp (Complex.I*((b+τ*z):ℂ))*f z =
      Complex.exp (Complex.I*(b:ℂ)) *
        (Complex.exp (-(2:ℂ)*(Real.pi:ℂ)*Complex.I*(z:ℂ)*(ξ:ℂ))*f z) := by
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    dsimp [ξ]
    push_cast
    field_simp
  simp_rw [hphase]
  rw [integral_const_mul,norm_mul]
  have hnorm : ‖Complex.exp (Complex.I*(b:ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I b
  rw [hnorm,one_mul]
  apply he.trans_eq
  have hd : (2*Real.pi)^n*‖ξ‖^n = |τ|^n := by
    rw [← mul_pow]
    congr 1
    dsimp [ξ]
    rw [abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    field_simp
  rw [hd]
  ring
theorem graph_z_nonstationary_bound {f : (Plane × ℝ) → ℂ} {C D : ℝ} (n : ℕ)
    (hf : GraphDerivativeBound n f C D) (hs : tsupport f ⊆ graphAmplitudeCompact)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (R s : ℝ) (v w η : Plane)
    (hτ : R*inner ℝ η (graphDerivative s v w) ≠ 0) :
    ‖∫ z : ℝ, Complex.exp (Complex.I*((R*inner ℝ η (graphA z v+s • graphB z w)):ℂ))*f (η,z)‖ ≤
      8*C*D^n/|R*inner ℝ η (graphDerivative s v w)|^n := by
  obtain ⟨hsm,hsupp,hder⟩ := hf.z_slice hs hC hD η
  have he := compact_affine_phase_bound hsm hsupp hτ
    (R*inner ℝ η ((1/2:ℝ) • (v+s • w))) n (hder n le_rfl)
  have hphase (z : ℝ) : R*inner ℝ η (graphA z v+s • graphB z w) =
      R*inner ℝ η ((1/2:ℝ) • (v+s • w)) + (R*inner ℝ η (graphDerivative s v w))*z := by
    simp only [graph_phase_affine,inner_add_right,real_inner_smul_right]
    ring
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_add,hphase] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphZNonedgeScale
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_z_nonedge_scale_bound {f : (Plane × ℝ) → ℂ} {C : ℝ} (n N : ℕ)
    (sig v p s : ℝ) (x y η : Plane)
    (hf : GraphDerivativeBound n f C (graphNonedgeDerivativeScale N sig (v-p)))
    (hs : tsupport f ⊆ graphAmplitudeCompact) (hC : 0 ≤ C)
    (hτ : ((2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)))/16 ≤
      |(2:ℝ)^v*inner ℝ η (graphDerivative s x y)|) :
    ‖∫ z : ℝ, Complex.exp (Complex.I*Complex.ofReal ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)‖ ≤
      8*C*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
  let τ := (2:ℝ)^v*inner ℝ η (graphDerivative s x y)
  let G := (2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig))
  let E := graphNonedgeDerivativeScale N sig (v-p)
  have hG : 0 < G := by dsimp [G]; positivity
  have hE : 0 < E := by dsimp [E,graphNonedgeDerivativeScale]; positivity
  have hτpos : 0 < |τ| := (by positivity : 0 < G/16).trans_le hτ
  have hτne : τ ≠ 0 := abs_pos.mp hτpos
  have he := graph_z_nonstationary_bound n hf hs hC hE.le ((2:ℝ)^v) s x y η hτne
  have hratio : E/|τ| ≤ 16*((2:ℝ)^N)^(-26*sig) := by
    calc
      _ ≤ E/(G/16) := div_le_div_of_nonneg_left hE.le (by positivity) hτ
      _ = 16*(E/G) := by field_simp
      _ = _ := by rw [graph_nonedge_scale_gain]
  calc
    _ ≤ 8*C*E^n/|τ|^n := by simpa only [Complex.ofReal_mul] using he
    _ = 8*C*(E/|τ|)^n := by rw [div_pow]; ring
    _ ≤ 8*C*(16*((2:ℝ)^N)^(-26*sig))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    _ = 8*C*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (2:ℝ)^N)]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphZIntegratedNonedge
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_phase_amplitude_continuous {f : (Plane × ℝ) → ℂ}
    (hf : Continuous f) (R s : ℝ) (x y : Plane) :
    Continuous (fun q : Plane × ℝ =>
      Complex.exp (Complex.I*Complex.ofReal (R*inner ℝ q.1
        (graphA q.2 x+s • graphB q.2 y)))*f q) := by
  apply Continuous.mul _ hf
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  apply continuous_const.mul
  apply continuous_fst.inner
  unfold graphA graphB
  fun_prop
theorem graph_z_integrated_nonedge_bound {f : (Plane × ℝ) → ℂ} {C : ℝ}
    (n N : ℕ) (sig v p s : ℝ) (x y : Plane)
    (hf : GraphDerivativeBound n f C (graphNonedgeDerivativeScale N sig (v-p)))
    (hs : tsupport f ⊆ graphAmplitudeCompact) (hC : 0 ≤ C)
    (hτ : ∀ η : Plane, (∃ z, f (η,z) ≠ 0) →
      ((2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)))/16 ≤
        |(2:ℝ)^v*inner ℝ η (graphDerivative s x y)|) :
    ‖∫ z : ℝ, ∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
      ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)‖ ≤
      (8*C*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ))) *
        volume.real (Metric.closedBall (0:Plane) 8) := by
  let F : Plane → ℝ → ℂ := fun η z => Complex.exp (Complex.I*Complex.ofReal
    ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)
  have hc : Continuous F.uncurry :=
    graph_phase_amplitude_continuous (hf.global_smooth hs).continuous _ _ _ _
  have hcompact : HasCompactSupport f :=
    graphAmplitudeCompact_isCompact.of_isClosed_subset isClosed_closure hs
  have hFc : HasCompactSupport F.uncurry := hcompact.mul_left
  have hswap := integral_integral_swap_of_hasCompactSupport hc hFc
    (μ := (volume : Measure Plane)) (ν := (volume : Measure ℝ))
  change ‖∫ z, ∫ η, F η z‖ ≤ _
  rw [← hswap]
  have hzero (η : Plane) (hη : η ∉ Metric.closedBall (0:Plane) 8) :
      (∫ z, F η z) = 0 := by
    have hz (z : ℝ) : f (η,z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      exact hη (hs hm).1.1
    simp [F,hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hb (η : Plane) : ‖∫ z, F η z‖ ≤
      8*C*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
    by_cases hn : ∃ z, f (η,z) ≠ 0
    · exact graph_z_nonedge_scale_bound n N sig v p s x y η hf hs hC (hτ η hn)
    · have hz (z : ℝ) : f (η,z) = 0 := by simpa using not_exists.mp hn z
      simp only [F,hz,mul_zero,integral_zero,norm_zero]
      positivity
  have : Fact (volume (Metric.closedBall (0:Plane) 8) < ⊤) :=
    ⟨(isCompact_closedBall (0:Plane) 8).measure_lt_top⟩
  have he := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Metric.closedBall (0:Plane) 8))
    (Filter.Eventually.of_forall hb)
  simpa only [Measure.real,Measure.restrict_apply_univ] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphEtaNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff FourierTransform
theorem plane_compact_linear_phase_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0:Plane) 8) (n : ℕ) {C D : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*D^n) (q : Plane) (hq : q ≠ 0) :
    ‖∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal (inner ℝ η q))*f η‖ ≤
      (C*D^n*volume.real (Metric.closedBall (0:Plane) 8))/‖q‖^n := by
  let ξ := (-(2*Real.pi)⁻¹) • q
  have hξ : ξ ≠ 0 := smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by positivity))) hq
  have he := plane_compact_fourier_bound hf hs n hb ξ hξ
  have hphase : 𝓕 f ξ = ∫ η : Plane,
      Complex.exp (Complex.I*Complex.ofReal (inner ℝ η q))*f η := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with η
    simp only [ξ,real_inner_smul_right,smul_eq_mul]
    congr 2
    push_cast
    field_simp
  rw [hphase] at he
  have hd : (2*Real.pi)^n*‖ξ‖^n = ‖q‖^n := by
    rw [← mul_pow]
    congr 1
    simp [ξ,norm_smul,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    field_simp
  simpa only [hd] using he
theorem graph_eta_slice_derivative_le {f : (Plane × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (η : Plane) (z : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun e => f (e,z)) η‖ ≤ ‖iteratedFDeriv ℝ n f (η,z)‖ := by
  let g : (Plane × ℝ) → ℂ := fun p => f (p+(0,z))
  let L : Plane →L[ℝ] (Plane × ℝ) := ContinuousLinearMap.inl ℝ Plane ℝ
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have he : (fun e => f (e,z)) = g ∘ L := by funext e; simp [g,L]
  rw [he,L.iteratedFDeriv_comp_right hg η (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤))]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hn : ‖L‖ = 1 := ContinuousLinearMap.norm_inl ℝ Plane ℝ
  simp only [hn,Finset.prod_const_one,mul_one]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_right]
  simp [L]
theorem graph_eta_nonstationary_bound {f : (Plane × ℝ) → ℂ} {C D : ℝ} (n : ℕ)
    (hf : GraphDerivativeBound n f C D) (hs : tsupport f ⊆ graphAmplitudeCompact)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (R s z : ℝ) (x y : Plane)
    (hq : R • (graphA z x+s • graphB z y) ≠ 0) :
    ‖∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
      (R*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)‖ ≤
      (C*D^n*volume.real (Metric.closedBall (0:Plane) 8))/
        ‖R • (graphA z x+s • graphB z y)‖^n := by
  have hg := hf.global_smooth hs
  have hs' : tsupport (fun η => f (η,z)) ⊆ Metric.closedBall (0:Plane) 8 := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro η hη
    exact (hs (subset_closure hη)).1.1
  have he := plane_compact_linear_phase_bound
    (hg.comp (contDiff_id.prodMk contDiff_const)) hs' n
    (fun η => (graph_eta_slice_derivative_le hg η z n).trans
      (hf.global_bound hs hC hD n le_rfl (η,z)))
    (R • (graphA z x+s • graphB z y)) hq
  simpa only [real_inner_smul_right, Function.comp_apply, id_eq] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphEtaIntegratedNonedge
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graph_eta_nonedge_scale_bound {f : (Plane × ℝ) → ℂ} {C : ℝ} (n N : ℕ)
    (sig v p s z : ℝ) (x y : Plane)
    (hf : GraphDerivativeBound n f C (graphNonedgeDerivativeScale N sig (v-p)))
    (hs : tsupport f ⊆ graphAmplitudeCompact) (hC : 0 ≤ C)
    (hq : ((2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)))/2 ≤
      ‖((2:ℝ)^v) • (graphA z x+s • graphB z y)‖) :
    ‖∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
      ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)‖ ≤
      C*volume.real (Metric.closedBall (0:Plane) 8)*2^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
  let q := ((2:ℝ)^v) • (graphA z x+s • graphB z y)
  let G := (2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig))
  let E := graphNonedgeDerivativeScale N sig (v-p)
  have hG : 0 < G := by dsimp [G]; positivity
  have hE : 0 < E := by dsimp [E,graphNonedgeDerivativeScale]; positivity
  have hqpos : 0 < ‖q‖ := (by positivity : 0 < G/2).trans_le hq
  have hqne : q ≠ 0 := norm_pos_iff.mp hqpos
  have he := graph_eta_nonstationary_bound n hf hs hC hE.le ((2:ℝ)^v) s z x y hqne
  have hratio : E/‖q‖ ≤ 2*((2:ℝ)^N)^(-26*sig) := by
    calc
      _ ≤ E/(G/2) := div_le_div_of_nonneg_left hE.le (by positivity) hq
      _ = 2*(E/G) := by field_simp
      _ = _ := by rw [graph_nonedge_scale_gain]
  calc
    _ ≤ (C*E^n*volume.real (Metric.closedBall (0:Plane) 8))/‖q‖^n := he
    _ = (C*volume.real (Metric.closedBall (0:Plane) 8))*(E/‖q‖)^n := by
      rw [div_pow]; ring
    _ ≤ (C*volume.real (Metric.closedBall (0:Plane) 8))*(2*((2:ℝ)^N)^(-26*sig))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    _ = C*volume.real (Metric.closedBall (0:Plane) 8)*2^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (2:ℝ)^N)]
      ring
theorem graph_eta_integrated_nonedge_bound {f : (Plane × ℝ) → ℂ} {C : ℝ}
    (n N : ℕ) (sig v p s : ℝ) (x y : Plane)
    (hf : GraphDerivativeBound n f C (graphNonedgeDerivativeScale N sig (v-p)))
    (hs : tsupport f ⊆ graphAmplitudeCompact) (hC : 0 ≤ C)
    (hq : ∀ z : ℝ, (∃ η, f (η,z) ≠ 0) →
      ((2:ℝ)^v*((2:ℝ)^(-p)*((2:ℝ)^N)^(30*sig)))/2 ≤
        ‖((2:ℝ)^v) • (graphA z x+s • graphB z y)‖) :
    ‖∫ z : ℝ, ∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
      ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)‖ ≤
      8*C*volume.real (Metric.closedBall (0:Plane) 8)*2^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
  let F : ℝ → ℂ := fun z => ∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
    ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)
  have hzero (z : ℝ) (hz : z ∉ Icc (-4:ℝ) 4) : F z = 0 := by
    have he (η : Plane) : f (η,z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      exact hz (hs hm).1.2
    simp [F,he]
  have hb (z : ℝ) : ‖F z‖ ≤
      C*volume.real (Metric.closedBall (0:Plane) 8)*2^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
    by_cases hn : ∃ η, f (η,z) ≠ 0
    · exact graph_eta_nonedge_scale_bound n N sig v p s z x y hf hs hC (hq z hn)
    · have hz (η : Plane) : f (η,z) = 0 := by simpa using not_exists.mp hn η
      simp only [F,hz,mul_zero,integral_zero,norm_zero]
      positivity
  change ‖∫ z, F z‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have he := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (s := Icc (-4:ℝ) 4) (by simp) (Filter.Eventually.of_forall hb)
  apply he.trans_eq
  simp [Measure.real,Real.volume_Icc]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeIntegralErrors
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphPointIntegral (f : Plane × ℝ → ℂ) (v s : ℝ) (x y : Plane) : ℂ :=
  ∫ z : ℝ, ∫ η : Plane, Complex.exp (Complex.I*Complex.ofReal
    ((2:ℝ)^v*inner ℝ η (graphA z x+s • graphB z y)))*f (η,z)
public def GraphNonedge (N : ℕ) (sig p s z₀ : ℝ) (e₀ v₀ w₀ : Plane) : Prop :=
  graphNonedgeThreshold N sig p < ‖graphA z₀ v₀+s • graphB z₀ w₀‖ ∨
    graphNonedgeThreshold N sig p < |inner ℝ e₀ (graphDerivative s v₀ w₀)|
theorem graphPointIntegral_nonedge_of_errors {f : Plane × ℝ → ℂ} {C : ℝ}
    (n N : ℕ) (sig v p s z₀ : ℝ) (x y v₀ w₀ e₀ : Plane)
    (hf : GraphDerivativeBound n f C (graphNonedgeDerivativeScale N sig (v-p)))
    (hs : tsupport f ⊆ graphAmplitudeCompact) (hC : 0 ≤ C)
    (herr : ∀ η z, f (η,z) ≠ 0 →
      ‖(graphA z x+s • graphB z y)-(graphA z₀ v₀+s • graphB z₀ w₀)‖ ≤ graphNonedgeThreshold N sig p/2 ∧
      |inner ℝ (graphNormalizedAxis η) (graphDerivative s x y)-
        inner ℝ e₀ (graphDerivative s v₀ w₀)| ≤ graphNonedgeThreshold N sig p/2)
    (hfail : GraphNonedge N sig p s z₀ e₀ v₀ w₀) :
    ‖graphPointIntegral f v s x y‖ ≤
      8*C*volume.real (Metric.closedBall (0:Plane) 8)*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
  rcases hfail with hvec | hscalar
  · have hg : ∀ z : ℝ, (∃ η, f (η,z) ≠ 0) →
        ((2:ℝ)^v*graphNonedgeThreshold N sig p)/2 ≤ ‖((2:ℝ)^v) • (graphA z x+s • graphB z y)‖ := by
      intro z hz
      obtain ⟨η,hη⟩ := hz
      have he := graph_vector_nonedge_lower ((2:ℝ)^v) s z z₀ x y v₀ w₀ (by positivity)
        (herr η z hη).1 le_rfl hvec
      simpa only [norm_smul,innerSL_apply_norm] using he
    have hi := graph_eta_integrated_nonedge_bound n N sig v p s x y hf hs hC hg
    apply hi.trans
    have hp : (2:ℝ)^n ≤ 16^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
  · have hg : ∀ η : Plane, (∃ z, f (η,z) ≠ 0) →
        ((2:ℝ)^v*graphNonedgeThreshold N sig p)/16 ≤ |(2:ℝ)^v*inner ℝ η (graphDerivative s x y)| := by
      intro η hη
      obtain ⟨z,hz⟩ := hη
      have hlo : (1:ℝ)/8 ≤ ‖η‖ := (hs (subset_closure hz)).2
      have hn : η ≠ 0 := norm_pos_iff.mp (by linarith)
      have he := graph_scalar_nonedge_lower ((2:ℝ)^v) s x y v₀ w₀ (graphNormalizedAxis η) e₀
        (by positivity) (by dsimp [graphNonedgeThreshold]; positivity) hlo (herr η z hz).2 le_rfl hscalar
      have hid : ‖η‖ • graphNormalizedAxis η = η := by
        rw [graphNormalizedAxis,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]
      rwa [hid] at he
    have hi := graph_z_integrated_nonedge_bound n N sig v p s x y hf hs hC hg
    exact hi.trans_eq (by ring)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphPointIntegralChart
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphTransport_eq_point_phase (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ)
    {η : Plane} (hη : η ∈ graphPlaneSlit) (z : ℝ) :
    graphTransport (graphFourKernel b (graphSourceWeight distance plus axis (angularBinCount δ) j k) x)
      Ψ ((2:ℝ)^v) (graphSourceChartAxis distance plus) (z,η) =
      Complex.exp (Complex.I*Complex.ofReal ((2:ℝ)^v*inner ℝ η
        (graphA z (x 0-x 1)+graphSourceSign distance plus • graphB z (x 2-x 3)))) *
        graphAmplitudePullback b x distance plus axis δ j k Ψ (η,z) := by
  cases distance <;> cases plus <;>
    simp only [graphTransport,graphAmplitudePullback,graphShellJacobian,
      graphSourceChartAxis,graphSourceSign,Bool.false_eq_true,↓reduceIte,add_zero,one_smul,
      neg_one_smul,← sub_eq_add_neg] <;>
    first | rw [graphFourKernel_phase_plus b _ x hη] | rw [graphFourKernel_phase_minus b _ x hη]
  all_goals simp only [Complex.real_smul,Complex.ofReal_mul]; ring_nf
theorem graphTransport_integral_eq_pointIntegral (b : Fin 4 → Plane → UnitCircle → ℂ)
    (x : Fin 4 → Plane) (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ)
    (hi : Integrable (graphTransport
      (graphFourKernel b (graphSourceWeight distance plus axis (angularBinCount δ) j k) x)
      Ψ ((2:ℝ)^v) (graphSourceChartAxis distance plus))) :
    (∫ p : ℝ × Plane, graphTransport
      (graphFourKernel b (graphSourceWeight distance plus axis (angularBinCount δ) j k) x)
      Ψ ((2:ℝ)^v) (graphSourceChartAxis distance plus) p) =
    graphPointIntegral (graphAmplitudePullback b x distance plus axis δ j k Ψ)
      v (graphSourceSign distance plus) (x 0-x 1) (x 2-x 3) := by
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards [graphPlaneSlit_ae_eq_univ] with η hη
  exact graphTransport_eq_point_phase b x distance plus axis δ v j k Ψ (hη.mpr (mem_univ η)) z
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphFourTransformPointIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceGraphFourTransform_pointIntegral
    (ρ : Fin 4 → Measure Plane) [∀ i, IsFiniteMeasure (ρ i)]
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ)
    (hb : ∀ i, Measurable (fun p : Plane × UnitCircle => b i p.1 p.2))
    (hbcont : ∀ i x, Continuous (b i x))
    (B : Fin 4 → ℝ) (hB : ∀ i, 0 ≤ B i) (hbound : ∀ i x ω, ‖b i x ω‖ ≤ B i)
    (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
      sourceGraphFourTransform ρ X M b (graphSourceWeight distance plus axis (angularBinCount δ) j k) r u w
        ∂sourceArcLength ∂sourceArcLength) =
    ((M 0*M 1)*(M 2*M 3))⁻¹ •
      (∫ x, graphPointIntegral (graphAmplitudePullback b x distance plus axis δ j k Ψ)
        v (graphSourceSign distance plus) (x 0-x 1) (x 2-x 3)
        ∂Measure.pi (fun i => (ρ i).restrict (X i))) := by
  let W := graphSourceWeight distance plus axis (angularBinCount δ) j k
  let μ := Measure.pi (fun i => (ρ i).restrict (X i))
  have hW := graphSourceWeight_continuous distance plus axis (angularBinCount δ) j k
  have hw := graphSourceWeight_norm_le distance plus axis (angularBinCount δ) j k
  have hchart := graphSourceWeight_parameter distance plus axis (angularBinCount δ) j k
  obtain ⟨C,hC,hc⟩ := continuous_supported_bump_bound hΨ hsupp
  rw [sourceGraphFourTransform_chart ρ X M b W hb hbcont hW B hB hbound hw hΨ hsupp hC hc
    (by positivity : (0:ℝ) < (2:ℝ)^v) (graphSourceChartAxis distance plus) hchart]
  congr 1
  have hi := graphFourKernel_spatial_integrable μ b W hb hW.measurable B hB hbound hw
    hΨ.measurable hsupp hC hc ((2:ℝ)^v) (graphSourceChartAxis distance plus) hchart
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  exact graphTransport_integral_eq_pointIntegral b x distance plus axis δ v j k Ψ
    (graphFourKernel_transport_integrable b W hbcont hW B hB hbound hw hΨ hsupp hC hc
      ((2:ℝ)^v) (graphSourceChartAxis distance plus) hchart x)
theorem actual_inherited_fourTransform_pointIntegral
    {ι : Fin 4 → Type*} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (Q : Fin 4 → DyadicSquare) (hQ : ∀ l, 0 < (Q l).side)
    (ρ : Fin 4 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (mass : Fin 4 → ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Fin 4 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhbound : ∀ l x, ‖h l x‖ ≤ 1)
    (K : ℕ) (hK : ∀ l, ∑ t ∈ S l, k l t ≤ K)
    (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (distance plus : Bool) (axis δ v : ℝ) (j₁ j₂ : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
      sourceGraphFourTransform ρ X M b (graphSourceWeight distance plus axis (angularBinCount δ) j₁ j₂) r u w
        ∂sourceArcLength ∂sourceArcLength) =
    ((M 0*M 1)*(M 2*M 3))⁻¹ •
      (∫ x, graphPointIntegral (graphAmplitudePullback b x distance plus axis δ j₁ j₂ Ψ)
        v (graphSourceSign distance plus) (x 0-x 1) (x 2-x 3)
        ∂Measure.pi (fun l => (ρ l).restrict (X l))) := by
  dsimp only
  let B : Fin 4 → ℝ := fun _ => symbolDerivativeConstant K^K
  apply sourceGraphFourTransform_pointIntegral ρ X M _ _ _ B _ _ distance plus axis δ v j₁ j₂ hΨ hsupp
  · intro l
    exact measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l)
      N lam sig J i (h l) (hh l)
  · intro l x
    exact inheritedCircleSymbol_continuous (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l)
      N lam sig J i (h l) x
  · intro l
    exact pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  · intro l x ω
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l)
      N lam sig J i (h l) K (hK l) x (hhbound l x) ω
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphInheritedNonedge
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_graph_nonedge_bound {sig : ℝ} (hsig : 0 < sig) (K n : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ l, ‖h l (x l)‖ ≤ 1) →
    ∀ a p v : ℝ, 0 ≤ v-p → p-a ≤ v-p+2*sig*(N:ℝ) → (L:ℝ) ≤ v-p+2*sig*(N:ℝ) →
    ∀ (distance plus : Bool) (X Y : DyadicSquare), 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    (distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a)) →
    ∀ P : Fin 4 → DyadicSquare, (∀ l, 0 < (P l).side) →
    (∀ l, (P l).side ≤ (2:ℝ)^(-p)) →
    (∀ l, (P l).carrier ⊆ (graphSlotParent distance X Y l).carrier) → (∀ l, x l ∈ (P l).carrier) →
    ∀ (axis : ℝ) (j₁ j₂ : ℕ) (q : UnitCircle × UnitCircle),
    GraphSourceRepresentative distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ q →
    GraphNonedge N sig p (graphSourceSign distance plus) (graphRepresentativeZ distance plus q)
      (graphRepresentativeAxis distance plus q) ((P 0).center-(P 1).center) ((P 2).center-(P 3).center) →
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l)
      N lam sig J i (h l)
    ‖graphPointIntegral
      (graphAmplitudePullback b x distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ Ψ)
      v (graphSourceSign distance plus) (x 0-x 1) (x 2-x 3)‖ ≤
      8*A*volume.real (Metric.closedBall (0:Plane) 8)*16^n*((2:ℝ)^N)^(-26*sig*(n:ℝ)) := by
  obtain ⟨A,hA,N₁,hamp⟩ := uniform_actual_graph_amplitude_E hsig K n hΨ hc hcap
  obtain ⟨N₂,hgeom⟩ := uniform_graph_actual_nonedge_geometry hsig
  refine ⟨A,hA,max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx a p v hu ht hLu
    distance plus X Y hX hY hXa hYa hsep P hP hPp hparent hxp axis j₁ j₂ q hq hfail
  let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l)
    N lam sig J i (h l)
  have hf := hamp N ((le_max_left _ _).trans hN) S d k hcard hK L hL Q hQ ρ mass lam J i h x hx
    (p-a) (v-p) hu ht hLu distance plus axis j₁ j₂
  have hs := graphAmplitudePullback_tsupport b x distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ hsupp
  have hcent := graph_source_parent_center_bounds distance X Y P hX hY hXa hYa hsep hP hparent
  have hg := hgeom N ((le_max_right _ _).trans hN) a p c₀ hc
    P hP hPp hcent.1 hcent.2 distance plus axis j₁ j₂ q hq b x hxp Ψ hsupp
  exact graphPointIntegral_nonedge_of_errors n N sig v p _ _ _ _ _ _ _ hf hs hA hg hfail
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphInheritedNonedgePower
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_graph_nonedge_power {sig : ℝ} (hsig : 0 < sig) (K : ℕ) (T : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ) (x : Fin 4 → Plane),
    (∀ l, ‖h l (x l)‖ ≤ 1) →
    ∀ a p v : ℝ, 0 ≤ v-p → p-a ≤ v-p+2*sig*(N:ℝ) → (L:ℝ) ≤ v-p+2*sig*(N:ℝ) →
    ∀ (distance plus : Bool) (X Y : DyadicSquare), 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    (distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a)) →
    ∀ P : Fin 4 → DyadicSquare, (∀ l, 0 < (P l).side) →
    (∀ l, (P l).side ≤ (2:ℝ)^(-p)) →
    (∀ l, (P l).carrier ⊆ (graphSlotParent distance X Y l).carrier) → (∀ l, x l ∈ (P l).carrier) →
    ∀ (axis : ℝ) (j₁ j₂ : ℕ) (q : UnitCircle × UnitCircle),
    GraphSourceRepresentative distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ q →
    GraphNonedge N sig p (graphSourceSign distance plus) (graphRepresentativeZ distance plus q)
      (graphRepresentativeAxis distance plus q) ((P 0).center-(P 1).center) ((P 2).center-(P 3).center) →
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l)
      N lam sig J i (h l)
    ‖graphPointIntegral
      (graphAmplitudePullback b x distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ Ψ)
      v (graphSourceSign distance plus) (x 0-x 1) (x 2-x 3)‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+1)/(26*sig))
  have hn' : T+1 < 26*sig*(n:ℝ) := by
    simpa only [mul_comm (n:ℝ) (26*sig)] using
      (div_lt_iff₀ (by positivity : (0:ℝ) < 26*sig)).mp hn
  have hgap : 0 < 26*sig*(n:ℝ)-T := by linarith
  obtain ⟨A,hA,N₁,hbound⟩ := uniform_actual_graph_nonedge_bound hsig K n hΨ hsupp hc hcap
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hgap
    (8*A*volume.real (Metric.closedBall (0:Plane) 8)*16^n)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass lam J i h x hx a p v hu ht hLu
    distance plus X Y hX hY hXa hYa hsep P hP hPp hparent hxp axis j₁ j₂ q hq hfail
  have hi := hbound N ((le_max_left _ _).trans hN) S d k hcard hK L hL Q hQ ρ mass lam J i h x hx
    a p v hu ht hLu distance plus X Y hX hY hXa hYa hsep P hP hPp hparent hxp axis j₁ j₂ q hq hfail
  apply hi.trans
  calc
    _ ≤ ((2:ℝ)^N)^(26*sig*(n:ℝ)-T)*((2:ℝ)^N)^(-26*sig*(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (hconst N ((le_max_right _ _).trans hN)) (by positivity)
    _ = ((2:ℝ)^N)^(-T) := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphOriginalNonedgePower
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def graphOriginalTerm (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane)
    (M : Fin 4 → ℝ) (b : Fin 4 → Plane → UnitCircle → ℂ)
    (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
    sourceGraphFourTransform ρ X M b (graphSourceWeight distance plus axis (angularBinCount δ) j k) r u w
      ∂sourceArcLength ∂sourceArcLength)
theorem uniform_actual_original_nonedge_power {sig : ℝ} (hsig : 0 < sig) (K : ℕ) (lam T : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 4 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    ∀ (mass : Fin 4 → ℝ → ℝ) (J i : ℕ) (h : Fin 4 → Plane → ℂ),
    (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ a p v : ℝ, 0 ≤ v-p → p-a ≤ v-p+2*sig*(N:ℝ) → (L:ℝ) ≤ v-p+2*sig*(N:ℝ) →
    ∀ (distance plus : Bool) (X Y : DyadicSquare), 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    (distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a)) →
    ∀ P : Fin 4 → DyadicSquare, (∀ l, 0 < (P l).side) →
    (∀ l, (P l).side ≤ (2:ℝ)^(-p)) →
    (∀ l, (P l).carrier ⊆ (graphSlotParent distance X Y l).carrier) →
    ∀ M : Fin 4 → ℝ, (∀ l, 0 < M l) →
    (∀ l, (ρ l (P l).carrier).toReal / M l ≤ ((2:ℝ)^N)^(3*lam)) →
    ∀ (axis : ℝ) (j₁ j₂ : ℕ) (q : UnitCircle × UnitCircle),
    GraphSourceRepresentative distance plus axis (graphAngularScale N sig (p-a) c₀) j₁ j₂ q →
    GraphNonedge N sig p (graphSourceSign distance plus) (graphRepresentativeZ distance plus q)
      (graphRepresentativeAxis distance plus q) ((P 0).center-(P 1).center) ((P 2).center-(P 3).center) →
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l)
      N lam sig J i (h l)
    ‖graphOriginalTerm ρ (fun l => (P l).carrier) M b distance plus axis
      (graphAngularScale N sig (p-a) c₀) v j₁ j₂ Ψ‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,hbound⟩ := uniform_actual_graph_nonedge_power hsig K (T+12*lam) hΨ hsupp hc hcap
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ instρ mass J i h hh hhbound a p v hu ht hLu
    distance plus X Y hX hY hXa hYa hsep P hP hPp hparent M hM hmass axis j₁ j₂ q hq hfail
  let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  change ‖graphOriginalTerm ρ (fun l => (P l).carrier) M b distance plus axis
    (graphAngularScale N sig (p-a) c₀) v j₁ j₂ Ψ‖ ≤ _
  rw [graphOriginalTerm,actual_inherited_fourTransform_pointIntegral S d k Q hQ ρ mass N lam sig J i
    h hh hhbound K hK (fun l => (P l).carrier) M distance plus axis
    (graphAngularScale N sig (p-a) c₀) v j₁ j₂ hΨ.continuous hsupp]
  have hp : ∀ x : Fin 4 → Plane, (∀ l, x l ∈ (P l).carrier) →
      ‖graphPointIntegral (graphAmplitudePullback b x distance plus axis
        (graphAngularScale N sig (p-a) c₀) j₁ j₂ Ψ) v (graphSourceSign distance plus)
        (x 0-x 1) (x 2-x 3)‖ ≤ ((2:ℝ)^N)^(-(T+12*lam)) := by
    intro x hx
    exact hbound N hN S d k hcard hK L hL Q hQ ρ mass lam J i h x (fun l => hhbound l (x l))
      a p v hu ht hLu distance plus X Y hX hY hXa hYa hsep P hP hPp hparent hx axis j₁ j₂ q hq hfail
  have he := normalized_four_integral_power_le ρ (fun l => (P l).carrier)
    (fun l => (P l).measurable) M hM _ (by positivity : (0:ℝ) < (2:ℝ)^N) hp hmass
  convert he using 1
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiniteProductIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem bounded_circle_pair_integral_measurable
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) (hF : Measurable F) :
    Measurable (fun r => ∫ u, ∫ w, F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength) := by
  have h : Measurable (fun p : (ℝ × UnitCircle) × UnitCircle => F (p.1.1,(p.1.2,p.2))) :=
    hF.comp (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.measurable.stronglyMeasurable.integral_prod_right'.measurable
theorem bounded_circle_pair_integral_norm
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) {C : ℝ}
    (hb : ∀ p, ‖F p‖ ≤ C) (r : ℝ) :
    ‖∫ u, ∫ w, F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength‖ ≤
      (C*sourceArcLength.real univ)*sourceArcLength.real univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards with u
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun w => hb (r,(u,w))))
theorem bounded_original_integral_sum {ι : Type*} (S : Finset ι)
    (F : ι → ℝ × (UnitCircle × UnitCircle) → ℂ)
    (hF : ∀ i ∈ S, Measurable (F i)) (C : ι → ℝ)
    (hC : ∀ i ∈ S, 0 ≤ C i) (hb : ∀ i ∈ S, ∀ p, ‖F i p‖ ≤ C i)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W) {R : ℝ} (hR : 0 < R) :
    (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/R) • (∑ i ∈ S, F i (r,(u,w)))
      ∂sourceArcLength ∂sourceArcLength) =
    ∑ i ∈ S, ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/R) • F i (r,(u,w))
      ∂sourceArcLength ∂sourceArcLength := by
  have hi (i : ι) (hi : i ∈ S) (r : ℝ) (u : UnitCircle) :
      Integrable (fun w => F i (r,(u,w))) sourceArcLength :=
    Integrable.of_bound ((hF i hi).comp (by fun_prop)).aestronglyMeasurable (C i)
      (Filter.Eventually.of_forall (fun w => hb i hi (r,(u,w))))
  have hj (i : ι) (hi : i ∈ S) (r : ℝ) :
      Integrable (fun u => ∫ w, F i (r,(u,w)) ∂sourceArcLength) sourceArcLength := by
    have hm : Measurable (fun p : UnitCircle × UnitCircle => F i (r,p)) :=
      (hF i hi).comp (by fun_prop)
    apply Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (C i*sourceArcLength.real univ)
    filter_upwards with u
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun w => hb i hi (r,(u,w))))
  have hk (i : ι) (hi : i ∈ S) :
      Integrable (fun r => Ψ (r/R) • (∫ u, ∫ w, F i (r,(u,w)) ∂sourceArcLength ∂sourceArcLength)) :=
    bounded_shell_integrable hΨ hs hW hw hR _
      (bounded_circle_pair_integral_measurable (F i) (hF i hi)).aestronglyMeasurable
      (mul_nonneg (mul_nonneg (hC i hi) measureReal_nonneg) measureReal_nonneg)
      (bounded_circle_pair_integral_norm (F i) (hb i hi))
  simp_rw [integral_smul]
  have he (r : ℝ) :
      (∫ u, ∫ w, ∑ i ∈ S, F i (r,(u,w)) ∂sourceArcLength ∂sourceArcLength) =
      ∑ i ∈ S, ∫ u, ∫ w, F i (r,(u,w)) ∂sourceArcLength ∂sourceArcLength := by
    simp_rw [integral_finsetSum S (fun i hi' => hi i hi' r _)]
    exact integral_finsetSum S (fun i hi' => hj i hi' r)
  simp_rw [he,Finset.smul_sum]
  exact integral_finsetSum S hk
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductGraphEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceGraphFourTransform_original_sum {ι : Type*} (S : Finset ι)
    (ρ : Fin 4 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (X : ι → Fin 4 → Set Plane) (M : Fin 4 → ℝ) (hM : ∀ l, 0 < M l)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (W : ι → UnitCircle × UnitCircle → ℂ)
    (hb : ∀ l, Measurable (fun p : Plane × UnitCircle => b l p.1 p.2))
    (hW : ∀ i, Measurable (W i)) (hw : ∀ i p, ‖W i p‖ ≤ 1)
    (B : Fin 4 → ℝ) (hB : ∀ l, 0 ≤ B l) (hbound : ∀ l x dir, ‖b l x dir‖ ≤ B l)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) (v : ℝ) :
    (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
      (∑ i ∈ S, sourceGraphFourTransform ρ (X i) M b (W i) r u w)
      ∂sourceArcLength ∂sourceArcLength) =
    ∑ i ∈ S, ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
      sourceGraphFourTransform ρ (X i) M b (W i) r u w ∂sourceArcLength ∂sourceArcLength := by
  apply bounded_original_integral_sum S _
    (fun i _ => sourceGraphFourTransform_measurable ρ (X i) M b (W i) hb (hW i))
    (fun i => ((B 0*(ρ 0 (X i 0)).toReal/M 0)*(B 1*(ρ 1 (X i 1)).toReal/M 1))*
      ((B 2*(ρ 2 (X i 2)).toReal/M 2)*(B 3*(ρ 3 (X i 3)).toReal/M 3)))
    (fun i _ => by
      have h0 := hB 0; have h1 := hB 1; have h2 := hB 2; have h3 := hB 3
      have hm0 := hM 0; have hm1 := hM 1; have hm2 := hM 2; have hm3 := hM 3
      positivity)
    (fun i _ p => sourceGraphFourTransform_bound ρ (X i) M hM b (W i) B hB hbound (hw i) p.1 p.2.1 p.2.2)
    hΨ hs hC hc (by positivity)
theorem sourceAngularH_relative_graph_sum (a v : ℝ)
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {Ma₁ Ma₂ Mp₁ Mp₂ : ℝ} (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hb₁ : Measurable (fun p : Plane × UnitCircle => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : Plane × UnitCircle => b₂ p.1 p.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbound₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hbound₂ : ∀ x dir, ‖b₂ x dir‖ ≤ B₂)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) :
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform ρ X.carrier Ma₁ b₁ z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform ν Y.carrier Ma₂ b₂ z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) =
      ((2:ℝ)^(2*(v-a))) • (((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) •
        ∑ e ∈ sourceProductRelativeIndices X Y ρ ν n (angularBinCount θ),
          graphOriginalTerm ![ρ,ρ,ν,ν] (fun l => (graphQuadCells ![X,X,Y,Y] e.1 l).carrier)
            ![Mp₁,Mp₁,Mp₂,Mp₂] ![b₁,b₁,b₂,b₂] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ) := by
  classical
  let : ∀ l : Fin 4, IsFiniteMeasure (![ρ,ρ,ν,ν] l) := by
    intro l; fin_cases l <;> dsimp <;> infer_instance
  have hM : ∀ l : Fin 4, 0 < (![Mp₁,Mp₁,Mp₂,Mp₂] l) := by
    intro l; fin_cases l <;> first | exact hMp₁ | exact hMp₂
  have hb : ∀ l : Fin 4, Measurable (fun p : Plane × UnitCircle => (![b₁,b₁,b₂,b₂] l) p.1 p.2) := by
    intro l; fin_cases l <;> first | exact hb₁ | exact hb₂
  have hB : ∀ l : Fin 4, 0 ≤ (![B₁,B₁,B₂,B₂] l) := by
    intro l; fin_cases l <;> first | exact hB₁ | exact hB₂
  have hbound : ∀ (l : Fin 4) x dir, ‖(![b₁,b₁,b₂,b₂] l) x dir‖ ≤ (![B₁,B₁,B₂,B₂] l) := by
    intro l; fin_cases l <;> first | exact hbound₁ | exact hbound₂
  obtain ⟨hfin,he⟩ := sourceAngularH_original_four_transform a v hΨ hpos hs hC
    (fun t => (le_abs_self _).trans (hc t)) ρ ν X.carrier Y.carrier hMa₁ hMa₂ b₁ b₂ hb₁ hb₂
    hB₁ hB₂ hbound₁ hbound₂
  refine ⟨hfin,?_⟩
  rw [he]
  have hp (r : ℝ) (u w : UnitCircle) :
      sourceGraphFourTransform ![ρ,ρ,ν,ν] ![X.carrier,X.carrier,Y.carrier,Y.carrier]
        ![Ma₁,Ma₁,Ma₂,Ma₂] ![b₁,b₁,b₂,b₂] (fun _ => 1) r u w =
      ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) •
        ∑ e ∈ sourceProductRelativeIndices X Y ρ ν n (angularBinCount θ),
          sourceGraphFourTransform ![ρ,ρ,ν,ν] (fun l => (graphQuadCells ![X,X,Y,Y] e.1 l).carrier)
            ![Mp₁,Mp₁,Mp₂,Mp₂] ![b₁,b₁,b₂,b₂]
            (graphProductWeight e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2) r u w := by
    rw [sourceGraphFourTransform_profile_normalization _ _ ![Mp₁,Mp₁,Mp₂,Mp₂] _ (fun l => ne_of_gt (hM l))]
    rw [sourceGraphFourTransform_product_partition X Y hX hY ρ ν n (angularBinCount θ)
      (angularBinCount_pos hθ) Mp₁ Mp₂ hMp₁.ne' hMp₂.ne' b₁ b₂ hb₁ hb₂ B₁ B₂ hbound₁ hbound₂]
    congr 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons]
    ring
  simp_rw [hp,smul_comm (Ψ _) ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2),integral_smul]
  have hsum := sourceGraphFourTransform_original_sum
    (sourceProductRelativeIndices X Y ρ ν n (angularBinCount θ)) ![ρ,ρ,ν,ν]
    (fun e l => (graphQuadCells ![X,X,Y,Y] e.1 l).carrier) ![Mp₁,Mp₁,Mp₂,Mp₂] hM
    ![b₁,b₁,b₂,b₂]
    (fun e => graphProductWeight e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2) hb
    (fun e => (graphProductWeight_continuous e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2).measurable)
    (fun e => graphProductWeight_norm_le e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2)
    ![B₁,B₁,B₂,B₂] hB hbound hΨ hs hC hc v
  simp only [integral_smul] at hsum
  rw [hsum]
  simp only [graphOriginalTerm,graphSourceWeight,Bool.false_eq_true,↓reduceIte,integral_smul,← Finset.smul_sum]
  rw [smul_comm (((2:ℝ)^v)⁻¹)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.EligibleProductGraphSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public def graphProductSlotBin (j k : ℕ) (l : Fin 4) : ℕ := ![j,j,k,k] l
public def GraphProductEligible (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m j k : ℕ) : Prop :=
  ∀ l, AngularLabelEligible (ρ l) (X l) (b l) m (graphProductSlotBin j k l)
theorem angular_label_eligible_of_transform_ne_zero {ρ : Measure Plane} {X : Set Plane}
    {b : Plane → UnitCircle → ℂ} {m j : ℕ} {u : UnitCircle} {M r : ℝ}
    (hu : circleAngularBin m j u ≠ 0) (ht : sourceAngularTransform ρ X M b r u ≠ 0) :
    AngularLabelEligible ρ X b m j := by
  by_contra h
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) ht (ineligible_transform_zero h M r u)
theorem sourceGraphFourTransform_product_eligible_of_ne_zero
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (plus : Bool) (m j k : ℕ) (r : ℝ) (u w : UnitCircle)
    (hn : sourceGraphFourTransform ρ X M b (graphProductWeight plus m j k) r u w ≠ 0) :
    GraphProductEligible ρ X b m j k := by
  have h := hn
  simp only [sourceGraphFourTransform,mul_ne_zero_iff,map_ne_zero] at h
  obtain ⟨⟨hW,h0,h1⟩,h2,h3⟩ := h
  have hu : circleAngularBin m j u ≠ 0 := by
    intro hz
    exact hW (by simp [graphProductWeight,graphBinWeight,hz])
  have hw : circleAngularBin m k w ≠ 0 := by
    intro hz
    exact hW (by simp [graphProductWeight,graphBinWeight,hz])
  intro l
  fin_cases l
  · exact angular_label_eligible_of_transform_ne_zero hu h0
  · exact angular_label_eligible_of_transform_ne_zero hu h1
  · exact angular_label_eligible_of_transform_ne_zero hw h2
  · exact angular_label_eligible_of_transform_ne_zero hw h3
theorem graphOriginalProductTerm_zero_of_ineligible
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (plus : Bool) (axis θ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ)
    (hn : ¬GraphProductEligible ρ X b (angularBinCount θ) j k) :
    graphOriginalTerm ρ X M b false plus axis θ v j k Ψ = 0 := by
  have hz (r : ℝ) (u w : UnitCircle) :
      sourceGraphFourTransform ρ X M b (graphProductWeight plus (angularBinCount θ) j k) r u w = 0 := by
    by_contra h
    exact hn (sourceGraphFourTransform_product_eligible_of_ne_zero ρ X M b plus _ j k r u w h)
  simp only [graphOriginalTerm,graphSourceWeight,Bool.false_eq_true,↓reduceIte,hz,smul_zero,integral_zero]
public def GraphProductIndexEligible (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m : ℕ) (e : GraphNonedgeIndex) : Prop :=
  GraphProductEligible ρ (fun l => (graphQuadCells Q e.1 l).carrier) b m e.2.1.1 e.2.1.2
public noncomputable def graphProductEligibleIndices (I : Finset GraphNonedgeIndex)
    (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (m : ℕ) : Finset GraphNonedgeIndex := by
  classical
  exact I.filter (GraphProductIndexEligible ρ Q b m)
theorem graphOriginalProductSum_eligible (I : Finset GraphNonedgeIndex)
    (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (axis θ v : ℝ) (Ψ : ℝ → ℝ) :
    (∑ e ∈ I, graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M b
      false e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ) =
    ∑ e ∈ graphProductEligibleIndices I ρ Q b (angularBinCount θ),
      graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M b
        false e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ := by
  classical
  unfold graphProductEligibleIndices
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hnot
  apply graphOriginalProductTerm_zero_of_ineligible
  intro h
  exact hnot (Finset.mem_filter.mpr ⟨he,h⟩)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNonedgeFiniteSum
section
namespace OAI
namespace PlanarFalconer
theorem graph_nonedge_sum_power (N p n : ℕ) (hp : p ≤ N) {C T outer : ℝ}
    (hC : 0 ≤ C) (hn : (n:ℝ) ≤ C*(2:ℝ)^N) (hconst : 2*C^2 ≤ (2:ℝ)^N)
    (I : Finset GraphNonedgeIndex) (hI : I ⊆ graphNonedgeIndices p n)
    (F : GraphNonedgeIndex → ℂ) (c : GraphNonedgeIndex → ℝ)
    (hc : ∀ i ∈ I, |c i| ≤ 1) (houter : |outer| ≤ ((2:ℝ)^N)^2)
    (hb : ∀ i ∈ I, ‖F i‖ ≤ ((2:ℝ)^N)^(-(T+13))) :
    ‖outer • (∑ i ∈ I, c i • F i)‖ ≤ ((2:ℝ)^N)^(-T) := by
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hsub : (I.card : ℝ) ≤ ((graphNonedgeIndices p n).card : ℝ) := by exact_mod_cast Finset.card_le_card hI
  have hcard : (I.card : ℝ) ≤ 2*C^2*R^10 :=
    hsub.trans (graph_nonedge_index_count_le N p n hp hC hn)
  have hsum : ‖∑ i ∈ I, c i • F i‖ ≤ (I.card:ℝ)*R^(-(T+13)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ I, R^(-(T+13)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (hc i hi) (hb i hi) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = _ := by simp
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ R^2*((2*C^2*R^10)*R^(-(T+13))) :=
      mul_le_mul houter (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
        (norm_nonneg _) (by positivity)
    _ = (2*C^2)*R^(-T-1) := by
      have he : R^12*R^(-(T+13)) = R^(-T-1) := by
        rw [← Real.rpow_natCast R 12,← Real.rpow_add hR]
        congr 1
        norm_num
        ring
      calc
        _ = (2*C^2)*(R^12*R^(-(T+13))) := by ring
        _ = _ := by rw [he]
    _ ≤ R*R^(-T-1) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = R^(-T) := by
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      congr 1
      ring
theorem uniform_graph_nonedge_sum_power {sig c₀ : ℝ} (hsig : 0 ≤ sig)
    (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (p : ℕ), p ≤ N → ∀ t : ℝ, t ≤ (N:ℝ) →
    ∀ (T outer : ℝ) (I : Finset GraphNonedgeIndex),
    I ⊆ graphNonedgeIndices p (angularBinCount (graphAngularScale N sig t c₀)) →
    ∀ (F : GraphNonedgeIndex → ℂ) (c : GraphNonedgeIndex → ℝ),
    (∀ i ∈ I, |c i| ≤ 1) → |outer| ≤ ((2:ℝ)^N)^2 →
    (∀ i ∈ I, ‖F i‖ ≤ ((2:ℝ)^N)^(-(T+13))) →
    ‖outer • (∑ i ∈ I, c i • F i)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (2*(graphBinCountConstant c₀)^2)
  refine ⟨N₀,?_⟩
  intro N hN p hp t ht T outer I hI F c hcoeff houter hb
  exact graph_nonedge_sum_power N p _ hp (graphBinCountConstant_nonneg c₀)
    (graph_source_bin_count_le N hsig hc hcap ht) (by simpa using hN₀ N hN) I hI F c hcoeff houter hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphProfileCoefficient
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
public noncomputable def graphProfileCoefficient (N : ℕ) (mass : Fin 4 → ℝ → ℝ) (a p : ℝ) : ℝ :=
  ∏ l : Fin 4, ((2:ℝ)^N)^(-mass l p) / ((2:ℝ)^N)^(-mass l a)
theorem graphProfileCoefficient_bounds
    (Q : Fin 4 → DyadicSquare) (ρ : Fin 4 → Measure Plane) (N B : ℕ)
    (δ lam : ℝ) (mass : Fin 4 → ℝ → ℝ)
    (hd : ∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l))
    {a p : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ N) :
    0 ≤ graphProfileCoefficient N mass a p ∧ graphProfileCoefficient N mass a p ≤ 1 := by
  have hn (l : Fin 4) : 0 ≤ ((2:ℝ)^N)^(-mass l p) / ((2:ℝ)^N)^(-mass l a) := by positivity
  constructor
  · exact Finset.prod_nonneg (fun l _ => hn l)
  · apply Finset.prod_le_one (fun l _ => hn l)
    intro l _
    apply (div_le_one (by positivity : 0 < ((2:ℝ)^N)^(-mass l a))).mpr
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hs := (hd l).slope a p ha hap hp
    linarith [hs.1]
theorem graph_original_outer_le (N : ℕ) {a v : ℝ} (hv : v-a ≤ (N:ℝ)) :
    |(2:ℝ)^(2*(v-a))| ≤ ((2:ℝ)^N)^2 := by
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-a))),← pow_mul,
    ← Real.rpow_natCast (2:ℝ) (N*2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphActualNonedgeSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem graphOriginalTerm_zero_of_empty_weight_support
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (M : Fin 4 → ℝ)
    (b : Fin 4 → Plane → UnitCircle → ℂ) (distance plus : Bool) (axis δ v : ℝ)
    (j k : ℕ) (Ψ : ℝ → ℝ)
    (hS : ¬(tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty) :
    graphOriginalTerm ρ X M b distance plus axis δ v j k Ψ = 0 := by
  have hw (u w : UnitCircle) : graphSourceWeight distance plus axis (angularBinCount δ) j k (u,w) = 0 := by
    by_contra hn
    exact hS ⟨(u,w),subset_closure hn⟩
  simp [graphOriginalTerm,sourceGraphFourTransform,hw]
theorem uniform_regularized_original_nonedge_sum {sig : ℝ} (hsig : 0 < sig)
    (K : ℕ) (lam T : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ l, 0 < (Q l).side) → (∀ l, (Q l).side ≤ 1) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (J i : ℕ) (h : Fin 4 → Plane → ℂ), (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a : ℝ) (p : ℕ) (v : ℝ), 0 ≤ a → a ≤ p → p ≤ N →
    0 ≤ v-p → (p:ℝ)-a ≤ v-p+2*sig*(N:ℝ) → (L:ℝ) ≤ v-p+2*sig*(N:ℝ) → v-a ≤ N →
    ∀ (distance : Bool) (X Y : DyadicSquare), 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    (distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a)) →
    ∀ (axis : ℝ) (q : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) (I : Finset GraphNonedgeIndex),
    I ⊆ graphNonedgeIndices p (angularBinCount (graphAngularScale N sig ((p:ℝ)-a) c₀)) →
    (∀ e ∈ I, ∀ l, (graphQuadCells Q e.1 l).carrier ⊆ (graphSlotParent distance X Y l).carrier) →
    (∀ e ∈ I,
      (GraphSourceRepresentative distance e.2.2 axis (graphAngularScale N sig ((p:ℝ)-a) c₀)
          e.2.1.1 e.2.1.2 (q e.2) ∧
        GraphNonedge N sig p (graphSourceSign distance e.2.2) (graphRepresentativeZ distance e.2.2 (q e.2))
          (graphRepresentativeAxis distance e.2.2 (q e.2))
          ((graphQuadCells Q e.1 0).center-(graphQuadCells Q e.1 1).center)
          ((graphQuadCells Q e.1 2).center-(graphQuadCells Q e.1 3).center)) ∨
      ¬(tsupport (graphSourceWeight distance e.2.2 axis
        (angularBinCount (graphAngularScale N sig ((p:ℝ)-a) c₀)) e.2.1.1 e.2.1.2)).Nonempty) →
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l p)
    ‖((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N mass a p •
      (∑ e ∈ I, graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M b distance e.2.2 axis
        (graphAngularScale N sig ((p:ℝ)-a) c₀) v e.2.1.1 e.2.1.2 Ψ))‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₁,hterm⟩ := uniform_actual_original_nonedge_power hsig K lam (T+13) hΨ hsupp hc hcap
  obtain ⟨N₂,hsum⟩ := uniform_graph_nonedge_sum_power hsig.le hc hcap
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ hQside ρ mass B δ hd J i h hh hhbound
    a p v ha hap hp hu ht hLu hv distance X Y hX hY hXa hYa hsep axis q I hI hparent hlabel
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let M := fun l => ((2:ℝ)^N)^(-mass l p)
  let F := fun e : GraphNonedgeIndex => graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier)
    M b distance e.2.2 axis (graphAngularScale N sig ((p:ℝ)-a) c₀) v e.2.1.1 e.2.1.2 Ψ
  have hcoeff := graphProfileCoefficient_bounds Q ρ N B δ lam mass hd ha hap (Nat.cast_le.mpr hp)
  have hpoint : ∀ e ∈ I, ‖F e‖ ≤ ((2:ℝ)^N)^(-(T+13)) := by
    intro e he
    have hquad : e.1 ∈ graphCellQuadIndices p := by
      have hh := hI he
      simp only [graphNonedgeIndices,Finset.product_eq_sprod,Finset.mem_product] at hh
      exact hh.1
    rcases hlabel e he with ⟨hq,hfail⟩ | hempty
    · exact hterm N ((le_max_left _ _).trans hN) S d k hcard hK L hL Q hQ ρ mass J i h hh hhbound
        a p v hu ht hLu distance e.2.2 X Y hX hY hXa hYa hsep (graphQuadCells Q e.1)
        (graphQuadCells_pos Q hQ e.1) (graphQuadCells_side_le Q hQside hquad) (hparent e he) M
        (fun _ => by dsimp [M]; positivity) (graphQuadCells_profile_mass_le Q ρ N B δ lam mass hd hp hquad)
        axis e.2.1.1 e.2.1.2 (q e.2) hq hfail
    · have hz := graphOriginalTerm_zero_of_empty_weight_support ρ (fun l => (graphQuadCells Q e.1 l).carrier)
        M b distance e.2.2 axis (graphAngularScale N sig ((p:ℝ)-a) c₀) v e.2.1.1 e.2.1.2 Ψ hempty
      change ‖F e‖ ≤ _
      rw [show F e = 0 from hz,norm_zero]
      positivity
  have he := hsum N ((le_max_right _ _).trans hN) p hp ((p:ℝ)-a)
    (by have hp' : (p:ℝ) ≤ N := Nat.cast_le.mpr hp; linarith) T ((2:ℝ)^(2*(v-a))) I hI F
    (fun _ => graphProfileCoefficient N mass a p)
    (fun _ _ => by rw [abs_of_nonneg hcoeff.1]; exact hcoeff.2) (graph_original_outer_le N hv) hpoint
  simpa only [← Finset.smul_sum] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphRetainedEdges
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def graphChosenRepresentative {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ) : UnitCircle × UnitCircle := by
  classical
  exact if hs : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty then
    Classical.choose (graphSourceRepresentative_exists hδ hcap distance plus axis j k hs)
  else (sourceUnitDirection 0,sourceUnitDirection 0)
theorem graphChosenRepresentative_spec {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (distance plus : Bool) (axis : ℝ) (j k : ℕ) :
    GraphSourceRepresentative distance plus axis δ j k (graphChosenRepresentative hδ hcap distance plus axis j k) ∨
      ¬(tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty := by
  classical
  by_cases hs : (tsupport (graphSourceWeight distance plus axis (angularBinCount δ) j k)).Nonempty
  · left
    simpa only [graphChosenRepresentative,dif_pos hs] using
      Classical.choose_spec (graphSourceRepresentative_exists hδ hcap distance plus axis j k hs)
  · exact Or.inr hs
public def GraphRetainedEdge (N : ℕ) (sig p : ℝ) (distance plus : Bool)
    (P : Fin 4 → DyadicSquare) (q : UnitCircle × UnitCircle) : Prop :=
  ‖graphA (graphRepresentativeZ distance plus q) ((P 0).center-(P 1).center)+
    graphSourceSign distance plus • graphB (graphRepresentativeZ distance plus q) ((P 2).center-(P 3).center)‖ ≤
      graphNonedgeThreshold N sig p ∧
  (distance = false → |inner ℝ (graphRepresentativeAxis distance plus q)
    (graphDerivative (graphSourceSign distance plus) ((P 0).center-(P 1).center)
      ((P 2).center-(P 3).center))| ≤ graphNonedgeThreshold N sig p)
public noncomputable def graphRetainedIndices (I : Finset GraphNonedgeIndex) (N : ℕ) (sig p : ℝ)
    (distance : Bool) (Q : Fin 4 → DyadicSquare) (q : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => GraphRetainedEdge N sig p distance e.2.2 (graphQuadCells Q e.1) (q e.2))
theorem graph_nonedge_of_not_retained (N : ℕ) (sig p : ℝ) (distance plus : Bool)
    (P : Fin 4 → DyadicSquare) (q : UnitCircle × UnitCircle)
    (hf : ¬GraphRetainedEdge N sig p distance plus P q) :
    GraphNonedge N sig p (graphSourceSign distance plus) (graphRepresentativeZ distance plus q)
      (graphRepresentativeAxis distance plus q) ((P 0).center-(P 1).center) ((P 2).center-(P 3).center) := by
  classical
  unfold GraphRetainedEdge at hf
  rcases not_and_or.mp hf with hvec | hscalar
  · exact Or.inl (not_le.mp hvec)
  · have hs := not_forall.mp hscalar
    obtain ⟨_,hs⟩ := hs
    exact Or.inr (not_le.mp hs)
theorem graph_sum_minus_retained (I : Finset GraphNonedgeIndex) (keep : GraphNonedgeIndex → Prop)
    [DecidablePred keep] (F : GraphNonedgeIndex → ℂ) (outer coeff : ℝ) :
    outer • (coeff • (∑ e ∈ I, F e)) - outer • (coeff • (∑ e ∈ I.filter keep, F e)) =
      outer • (coeff • (∑ e ∈ I.filter (fun e => ¬keep e), F e)) := by
  have he := Finset.sum_filter_add_sum_filter_not I keep F
  rw [← he,smul_add,smul_add,add_sub_cancel_left]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProductRetainedStrip
section
namespace OAI
namespace PlanarFalconer
open Set
theorem planeDot_eq_inner (u v : Plane) : planeDot u v = inner ℝ u v := by
  simp [planeDot,EuclideanSpace.inner_eq_star_dotProduct,Fin.sum_univ_two,dotProduct]
  ring
theorem graphDirection_chart_endpoint (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : u+v ≠ 0) : graphDirection (graphChartZ u v) (graphChartAxis u v) = u := by
  have he := (graph_chart_endpoints u v hu hv hw).1
  have hr := graph_chart_radius_identity u v hu hv hw
  have hp : (u+v)+graphChartZ u v • quarterTurn (u+v) = (2:ℝ) • u := by
    calc
      _ = (2:ℝ) • graphB (graphChartZ u v) (u+v) := by dsimp only [graphB]; module
      _ = _ := congrArg (fun x : Plane => (2:ℝ) • x) he.symm
  calc
    _ = ((Real.sqrt (1+(graphChartZ u v)^2))⁻¹ * ‖u+v‖⁻¹) •
        ((u+v)+graphChartZ u v • quarterTurn (u+v)) := by
      simp only [graphDirection,graphChartAxis,quarterTurn_smul]
      module
    _ = _ := by
      rw [hp,smul_smul,← mul_inv, mul_comm (Real.sqrt _) ‖u+v‖,hr]
      norm_num
theorem graphChartAxis_norm {u v : Plane} (h : u+v ≠ 0) : ‖graphChartAxis u v‖ = 1 := by
  rw [graphChartAxis,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
theorem GraphSourceRepresentative.product_strip
    {plus : Bool} {axis θ : ℝ} {j k : ℕ} {q : UnitCircle × UnitCircle}
    (hq : GraphSourceRepresentative false plus axis θ j k q)
    (N : ℕ) (sig p : ℝ) (P : Fin 4 → DyadicSquare)
    (he : GraphRetainedEdge N sig p false plus P q) :
    |inner ℝ (quarterTurn (q.1:Plane)) ((P 0).center-(P 1).center)| ≤
      5*graphNonedgeThreshold N sig p := by
  have hn := graphSourceWeight_support_nondegenerate false plus axis (angularBinCount θ) j k hq.1
  change 1/2 ≤ ‖(q.1:Plane)+graphSourceSign false plus • (q.2:Plane)‖ at hn
  have hv := circle_sign_norm _ (graphSourceSign_cases false plus) q.2
  have hz := (graph_chart_nondegenerate_bound (q.1:Plane) _ q.1.property hv hn).1
  have hne : (q.1:Plane)+graphSourceSign false plus • (q.2:Plane) ≠ 0 :=
    norm_pos_iff.mp (by linarith)
  have hh := graph_product_strip (graphRepresentativeZ false plus q) (graphSourceSign false plus)
    (graphNonedgeThreshold N sig p) (graphRepresentativeAxis false plus q)
    ((P 0).center-(P 1).center) ((P 2).center-(P 3).center)
    (graphChartAxis_norm hne) (by unfold graphNonedgeThreshold; positivity) hz he.1
    (by rw [planeDot_eq_inner]; exact he.2 rfl)
  rw [graphRepresentativeZ,graphRepresentativeAxis,
    graphDirection_chart_endpoint _ _ q.1.property hv hne,planeDot_eq_inner] at hh
  exact hh
theorem graphRetainedProduct_reversal (N : ℕ) (sig p : ℝ) (plus : Bool)
    (P : Fin 4 → DyadicSquare) (q : UnitCircle × UnitCircle) :
    GraphRetainedEdge N sig p false plus ![P 1,P 0,P 3,P 2] q ↔
      GraphRetainedEdge N sig p false plus P q := by
  have hn (z s : ℝ) (u v : Plane) : graphA z (-u)+s • graphB z (-v) = -(graphA z u+s • graphB z v) := by
    ext l
    fin_cases l <;> simp [graphA,graphB,quarterTurn] <;> ring
  have hd (s : ℝ) (u v : Plane) : graphDerivative s (-u) (-v) = -graphDerivative s u v := by
    ext l
    fin_cases l <;> simp [graphDerivative,quarterTurn] <;> ring
  simp only [GraphRetainedEdge,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  rw [show (P 1).center-(P 0).center = -((P 0).center-(P 1).center) by abel,
    show (P 3).center-(P 2).center = -((P 2).center-(P 3).center) by abel]
  simp only [hn,hd,norm_neg,inner_neg_right,abs_neg]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphFiberPacking
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem graphB_norm_exact (z : ℝ) (v : Plane) :
    ‖graphB z v‖ = (Real.sqrt (1+z^2)/2)*‖v‖ := by
  have he : quarterTurn (v+z • quarterTurn v) = quarterTurn v+(-z) • v := by
    ext l
    fin_cases l <;> simp [quarterTurn]
    ring
  have hn : ‖v+z • quarterTurn v‖ = Real.sqrt (1+z^2)*‖v‖ := by
    rw [← graph_quarterTurn_norm (v+z • quarterTurn v),he,norm_quarterTurn_add,neg_sq]
  rw [graphB,norm_smul,hn,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring
theorem graphB_inverse_norm_le (z : ℝ) (v : Plane) : ‖v‖ ≤ 2*‖graphB z v‖ := by
  rw [graphB_norm_exact]
  have hs : 1 ≤ Real.sqrt (1+z^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg z]
  calc
    ‖v‖ = 1*‖v‖ := (one_mul _).symm
    _ ≤ Real.sqrt (1+z^2)*‖v‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg v)
    _ = 2*((Real.sqrt (1+z^2)/2)*‖v‖) := by ring
theorem graphA_inverse_norm_le (z : ℝ) (v : Plane) : ‖v‖ ≤ 2*‖graphA z v‖ := by
  simpa only [graphB,graphA,neg_smul,← sub_eq_add_neg] using graphB_inverse_norm_le (-z) v
theorem graphB_two_edges_close (z s S : ℝ) (v w w' : Plane) (hs : s = 1 ∨ s = -1)
    (h : ‖graphA z v+s • graphB z w‖ ≤ S)
    (h' : ‖graphA z v+s • graphB z w'‖ ≤ S) : dist w w' ≤ 4*S := by
  have he : (graphA z v+s • graphB z w)-(graphA z v+s • graphB z w') = s • graphB z (w-w') := by
    ext l
    fin_cases l <;> simp [graphB,quarterTurn] <;> ring
  have hn : ‖s • graphB z (w-w')‖ = ‖graphB z (w-w')‖ := by
    rcases hs with rfl | rfl <;> simp
  have hb := (norm_sub_le (graphA z v+s • graphB z w) (graphA z v+s • graphB z w')).trans (add_le_add h h')
  rw [he,hn] at hb
  have hl := graphB_inverse_norm_le z (w-w')
  rw [dist_eq_norm]
  linarith
theorem graphA_two_edges_close (z s S : ℝ) (v v' w : Plane)
    (h : ‖graphA z v+s • graphB z w‖ ≤ S)
    (h' : ‖graphA z v'+s • graphB z w‖ ≤ S) : dist v v' ≤ 4*S := by
  have he : (graphA z v+s • graphB z w)-(graphA z v'+s • graphB z w) = graphA z (v-v') := by
    ext l
    fin_cases l <;> simp [graphA,quarterTurn] <;> ring
  have hb := (norm_sub_le (graphA z v+s • graphB z w) (graphA z v'+s • graphB z w)).trans (add_le_add h h')
  rw [he] at hb
  have hl := graphA_inverse_norm_le z (v-v')
  rw [dist_eq_norm]
  linarith
theorem graph_unit_center_fiber_card (Q : DyadicSquare) (hQ : Q.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (S : Finset CellPath) (hS : S ⊆ dyadicPaths p)
    (x : Plane) (hb : ∀ c ∈ S, dist (Q.descendant c).center x ≤ 4*graphNonedgeThreshold N sig p) :
    (S.card : ℝ) ≤ 144*((2:ℝ)^N)^(60*sig) := by
  classical
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hpos : 0 < graphNonedgeThreshold N sig p := by unfold graphNonedgeThreshold; positivity
  have hsub : S ⊆ cellsMeeting Q p x (5*graphNonedgeThreshold N sig p) := by
    intro c hc
    apply Finset.mem_filter.mpr
    refine ⟨hS hc,(Q.descendant c).center,(Q.descendant c).center_mem (Q.descendant_side_pos hQpos c),?_⟩
    exact (hb c hc).trans_lt (by linarith)
  have hp := dyadic_scaled_ball_card_le Q hQpos p x
    (C₀ := 5*((2:ℝ)^N)^(30*sig)) (by positivity) (r := 5*graphNonedgeThreshold N sig p) (by
      rw [hQ,graphNonedgeThreshold,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
      exact le_of_eq (by ring))
  have hR : 1 ≤ ((2:ℝ)^N)^(30*sig) := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have he : (((2:ℝ)^N)^(30*sig))^2 = ((2:ℝ)^N)^(60*sig) := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity : (0:ℝ) ≤ (2:ℝ)^N)]
    congr 1
    ring
  have hsquare : 4*(5*((2:ℝ)^N)^(30*sig)+1)^2 ≤ 144*(((2:ℝ)^N)^(30*sig))^2 := by
    nlinarith [sq_nonneg (((2:ℝ)^N)^(30*sig)-1)]
  rw [he] at hsquare
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hp.trans hsquare)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.InheritedEligibleWitness
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_inheritedCircleSymbol_good {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset (ι)) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ),
    ∀ e ∈ S, ValidDescriptor N (d e) →
    ∀ A ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (d e)),
    ∀ x ∈ (Q.descendant A).carrier, ∀ dir,
    inheritedCircleSymbol S d k Q ρ m N lam sig J i h x dir ≠ 0 →
      dir ∈ descriptorGoodSet Q ρ m N lam sig J (i+1) A (d e) := by
  obtain ⟨N₀,hgood⟩ := uniform_inheritedMaskProduct_support hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i h e he hd A hA x hx dir hn
  have hz : inheritedMaskProduct S d k Q ρ m N lam sig J i (fun _ => x) (sourceAngle dir) ≠ 0 := by
    intro hzero
    exact hn (by simp only [inheritedCircleSymbol,hzero,Complex.ofReal_zero,mul_zero])
  have hsup := hgood N hN S d k Q hQ ρ m lam i (fun _ => x) 0 e he hd A hA hx
  simp only [iteratedDeriv_zero] at hsup
  have hh := hsup (subset_closure hz)
  simpa only [mem_preimage,sourceUnitDirection_sourceAngle] using hh
theorem uniform_inherited_eligible_good_witness {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ),
    ∀ e ∈ S, ValidDescriptor N (d e) →
    ∀ A ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (d e)), ∀ n j : ℕ,
    AngularLabelEligible ρ (Q.descendant A).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) n j →
    ∃ dir ∈ tsupport (circleAngularBin n j),
      dir ∈ descriptorGoodSet Q ρ m N lam sig J (i+1) A (d e) := by
  obtain ⟨N₀,hgood⟩ := uniform_inheritedCircleSymbol_good hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i h e he hd A hA n j hel
  exact eligible_label_good_direction (Q.descendant A).measurable hel _
    (hgood N hN S d k Q hQ ρ m lam i h e he hd A hA)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelCandidateCount
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem common_strip_relative_bound (z x y : Plane) (u w : UnitCircle)
    {b D d : ℝ} (_ : 0 ≤ D) (hd : 0 ≤ d)
    (hx : |inner ℝ (quarterTurn (u:Plane)) (z-x)| ≤ b)
    (hy : |inner ℝ (quarterTurn (u:Plane)) (z-y)| ≤ b)
    (hxy : dist x y ≤ D) (huw : dist u w ≤ d) :
    |planeDot (x-y) (quarterTurn (w:Plane))| ≤ 2*b+D*d := by
  have he : inner ℝ (quarterTurn (u:Plane)) (x-y) =
      inner ℝ (quarterTurn (u:Plane)) (z-y) - inner ℝ (quarterTurn (u:Plane)) (z-x) := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hbase : |inner ℝ (quarterTurn (u:Plane)) (x-y)| ≤ 2*b := by
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hy hx).trans_eq (by ring))
  have hnorm : ‖quarterTurn ((w:Plane)-(u:Plane))‖ ≤ d := by
    rw [graph_quarterTurn_norm,← dist_eq_norm,dist_comm]
    exact huw
  have herr : |inner ℝ (quarterTurn ((w:Plane)-(u:Plane))) (x-y)| ≤ D*d := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [← dist_eq_norm]
    exact (mul_le_mul hnorm hxy (dist_nonneg) hd).trans_eq (mul_comm _ _)
  have hw : quarterTurn (w:Plane) = quarterTurn (u:Plane)+quarterTurn ((w:Plane)-(u:Plane)) := by
    rw [quarterTurn_sub]
    abel
  rw [planeDot_eq_inner,real_inner_comm,hw,inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add hbase herr)
theorem parallel_candidates_le_good_test
    (Q : DyadicSquare) (hQ : 0 < Q.side) (hQs : Q.side ≤ 1) (ρ : Measure Plane)
    (g p : ℕ) (A : CellPath) (hA : A.length = g) (S : Finset CellPath)
    (hS : S ⊆ occupiedAnchorPaths Q ρ p)
    (hparent : ∀ c ∈ S, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier)
    (z : Plane) (u : UnitCircle) {θ b W threshold : ℝ} (hθ : 0 < θ) (hcap : θ ≤ 2*Real.pi)
    (j : ℕ) (hu : u ∈ tsupport (circleAngularBin (angularBinCount θ) j))
    (hstrip : ∀ c ∈ S, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ b)
    (hwidth : 2*b+(2/(2:ℝ)^g)*(4*θ) ≤ W) (hthreshold : 0 ≤ threshold)
    (hgood : ∀ c ∈ S, ∃ w ∈ tsupport (circleAngularBin (angularBinCount θ) j),
      w ∈ parallelGoodSet Q ρ g p c W threshold) :
    (S.card : ℝ) ≤ threshold := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hne
    obtain ⟨w,hw,hgoodw⟩ := hgood c₀ hc₀
    have hside : (Q.descendant A).side ≤ 1/(2:ℝ)^g := by
      rw [DyadicSquare.descendant_side,hA]
      exact div_le_div_of_nonneg_right hQs (by positivity)
    have hd (c : CellPath) (hc : c ∈ S) :
        dist (Q.descendant c).center (Q.descendant c₀).center ≤ 2/(2:ℝ)^g := by
      apply ((Q.descendant A).dist_le (Q.descendant_side_pos hQ A).le
        (hparent c hc ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c)))
        (hparent c₀ hc₀ ((Q.descendant c₀).center_mem (Q.descendant_side_pos hQ c₀)))).trans
      exact (mul_le_mul_of_nonneg_left hside (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    have hsub : S ⊆ (parallelTestCells Q ρ g p c₀).filter (fun c =>
        |planeDot ((Q.descendant c).center-(Q.descendant c₀).center) (quarterTurn (w:Plane))| ≤ W) := by
      intro c hc
      obtain ⟨hlen,hocc⟩ := Finset.mem_filter.mp (hS hc)
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨hlen,hocc,?_⟩
        exact (hd c hc).trans_lt (div_lt_div_of_pos_right (by norm_num : (2:ℝ) < 10) (by positivity))
      · exact (common_strip_relative_bound z (Q.descendant c).center (Q.descendant c₀).center u w
          (by positivity) (by positivity) (hstrip c hc) (hstrip c₀ hc₀) (hd c hc)
          (circleAngularBin_scale_diameter hθ hcap j hu hw)).trans hwidth
    have hcard : S.card ≤ parallelTestCount Q ρ g p c₀ W (w:Plane) := Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans hgoodw
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa only [Finset.card_empty,Nat.cast_zero] using hthreshold
theorem uniform_inherited_parallel_candidates {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ), ∀ e ∈ S, ∀ g p : ℕ,
    d e = .parallel g p → g ≤ p → p ≤ N →
    ∀ A : CellPath, A.length = g → ∀ C : Finset CellPath,
    C ⊆ occupiedAnchorPaths Q ρ p →
    (∀ c ∈ C, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier) →
    ∀ (z : Plane) (u : UnitCircle) (θ b : ℝ), 0 < θ → θ ≤ 2*Real.pi →
    ∀ j : ℕ, u ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    (∀ c ∈ C, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ b) →
    2*b+(2/(2:ℝ)^g)*(4*θ) ≤ sourceAngularWidth N sig J (i+1) p →
    (∀ c ∈ C, AngularLabelEligible ρ (Q.descendant c).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) (angularBinCount θ) j) →
    (C.card : ℝ) ≤ ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) g p+2000*(lam+sig)) := by
  obtain ⟨N₀,hgood⟩ := uniform_inherited_eligible_good_witness hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i h e he g p hd hgp hp A hA C hC hparent
    z u θ b hθ hcap j hu hstrip hwidth hel
  apply parallel_candidates_le_good_test Q (by rw [hQ]; norm_num) hQ.le ρ g p A hA C hC hparent
    z u hθ hcap j hu hstrip hwidth (by positivity)
  intro c hc
  have hh := hgood N hN S d k Q hQ ρ m lam i h e he (by simpa only [hd,ValidDescriptor] using And.intro hgp hp)
    c (by simpa only [hd,descriptorAnchor] using hC hc) (angularBinCount θ) j (hel c hc)
  simpa only [hd,descriptorGoodSet] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductCandidateWidth
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_product_candidate_width {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a g p J i : ℕ, a ≤ g → 0 < J → i < J →
    ∀ c₀ : ℝ, 0 < c₀ →
      2*(5*graphNonedgeThreshold N sig p)+(2/(2:ℝ)^g)*(4*graphAngularScale N sig ((p:ℝ)-a) c₀) ≤
        sourceAngularWidth N sig J (i+1) p := by
  obtain ⟨N₁,hsmall⟩ := graph_representative_error_small hsig (C := 8) (by norm_num)
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed (by positivity : 0 < 970*sig) 11
  refine ⟨max N₁ N₂,?_⟩
  intro N hN a g p J i hag hJ hi c₀ hc
  have hgscale : 8/(2:ℝ)^g ≤ 8*(2:ℝ)^(-(a:ℝ)) := by
    rw [div_eq_mul_inv,← Real.rpow_natCast (2:ℝ) g,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Nat.cast_le.mpr hag))
  have hs := hsmall N ((le_max_left _ _).trans hN) a p (graphAngularScale N sig ((p:ℝ)-a) c₀)
    (8/(2:ℝ)^g) (graphAngularScale_pos N sig _ hc).le (by positivity) (min_le_right _ _) hgscale
  change 20*(2:ℝ)^(-(p:ℝ))+_ ≤ graphNonedgeThreshold N sig p/2 at hs
  have hnorm : 11*graphNonedgeThreshold N sig p ≤ (1/(2:ℝ)^p)*((2:ℝ)^N)^(1000*sig) := by
    have hh := mul_le_mul_of_nonneg_right (hconst N ((le_max_right _ _).trans hN))
      (by positivity : 0 ≤ (2:ℝ)^(-(p:ℝ))*((2:ℝ)^N)^(30*sig))
    have he : ((2:ℝ)^N)^(970*sig)*((2:ℝ)^N)^(30*sig) = ((2:ℝ)^N)^(1000*sig) := by
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
    calc
      _ ≤ ((2:ℝ)^N)^(970*sig)*((2:ℝ)^(-(p:ℝ))*((2:ℝ)^N)^(30*sig)) := hh
      _ = (2:ℝ)^(-(p:ℝ))*((2:ℝ)^N)^(1000*sig) := by rw [mul_left_comm,he]
      _ = _ := by rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hiR : ((i+1:ℕ):ℝ)/(J:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hJ)).mpr (by exact_mod_cast hi)
  have hw : (1/(2:ℝ)^p)*((2:ℝ)^N)^(1000*sig) ≤ sourceAngularWidth N sig J (i+1) p := by
    unfold sourceAngularWidth
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  apply le_trans _ (hnorm.trans hw)
  have hspos : 0 ≤ graphNonedgeThreshold N sig p := by unfold graphNonedgeThreshold; positivity
  have hp : 0 ≤ (2:ℝ)^(-(p:ℝ)) := by positivity
  rw [show (2/(2:ℝ)^g)*(4*graphAngularScale N sig ((p:ℝ)-a) c₀) =
    graphAngularScale N sig ((p:ℝ)-a) c₀*(8/(2:ℝ)^g) by ring]
  nlinarith
theorem uniform_inherited_product_group_count {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ), i < J → ∀ h : Plane → ℂ, ∀ e ∈ S, ∀ a g p : ℕ,
    d e = .parallel g p → a ≤ g → g ≤ p → p ≤ N →
    ∀ A : CellPath, A.length = g → ∀ C : Finset CellPath,
    C ⊆ occupiedAnchorPaths Q ρ p →
    (∀ c ∈ C, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier) →
    ∀ (z : Plane) (u : UnitCircle) (c₀ : ℝ), 0 < c₀ → c₀ ≤ 2*Real.pi →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    ∀ j : ℕ, u ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    (∀ c ∈ C, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ 5*graphNonedgeThreshold N sig p) →
    (∀ c ∈ C, AngularLabelEligible ρ (Q.descendant c).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) (angularBinCount θ) j) →
    (C.card : ℝ) ≤ ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) g p+2000*(lam+sig)) := by
  obtain ⟨N₁,hcount⟩ := uniform_inherited_parallel_candidates hsig hJ
  obtain ⟨N₂,hwidth⟩ := uniform_product_candidate_width hsig
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i hi h e he a g p hd hag hgp hp A hA C hC hparent z u c₀ hc hcap
  dsimp only
  intro j hu hstrip hel
  exact hcount N ((le_max_left _ _).trans hN) S d k Q hQ ρ m lam i h e he g p hd hgp hp A hA C hC hparent
    z u _ (5*graphNonedgeThreshold N sig p) (graphAngularScale_pos N sig _ hc)
    ((min_le_left _ _).trans hcap) j hu hstrip
    (hwidth N ((le_max_right _ _).trans hN) a g p J i hag hJ hi c₀ hc) hel
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProductPrefixCount
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem candidate_prefix_card_le {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (A : CellPath) (C : Finset CellPath) (hC : C ⊆ dyadicPaths p)
    (hparent : ∀ c ∈ C, c.take a = A) :
    (C.image (List.take g)).card ≤ 4^(g-a) := by
  classical
  have hsub : C.image (List.take g) ⊆ (dyadicPaths (g-a)).image (fun c => A++c) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have hl := (mem_dyadicPaths _ _).mp (hC hc)
    refine Finset.mem_image.mpr ⟨(c.take g).drop a,?_,?_⟩
    · simp [mem_dyadicPaths,List.length_take,hl,hgp]
    · simpa only [List.take_take,Nat.min_eq_left hag,hparent c hc] using
        List.take_append_drop a (c.take g)
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (dyadicPaths_card_le (g-a)))
theorem candidate_card_le_prefix_groups {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (A : CellPath) (C : Finset CellPath) (hC : C ⊆ dyadicPaths p)
    (hparent : ∀ c ∈ C, c.take a = A) (b : ℝ) (hb : 0 ≤ b)
    (hgroup : ∀ G ∈ C.image (List.take g), ((prefixFiber C g G).card : ℝ) ≤ b) :
    (C.card : ℝ) ≤ (4:ℝ)^(g-a)*b := by
  classical
  have he : C.card = ∑ G ∈ C.image (List.take g), (prefixFiber C g G).card :=
    Finset.card_eq_sum_card_image (List.take g) C
  calc
    _ = ∑ G ∈ C.image (List.take g), ((prefixFiber C g G).card : ℝ) := by
      exact_mod_cast he
    _ ≤ ∑ _G ∈ C.image (List.take g), b := Finset.sum_le_sum hgroup
    _ = ((C.image (List.take g)).card : ℝ)*b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast candidate_prefix_card_le hag hgp A C hC hparent) hb
theorem height_mono_start (m : ℕ → ℝ) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p) :
    height m g p ≤ height m a p := by
  obtain ⟨t,hgt,htp,he⟩ := intervalMin_attained m hgp
  have hh := intervalMin_le m (hag.trans hgt) htp
  unfold height
  rw [he]
  linarith
theorem coarse_prefix_power {a g N : ℕ} (hag : a ≤ g) {sig : ℝ}
    (hgap : (g:ℝ)-a ≤ 2*sig*N) : (4:ℝ)^(g-a) ≤ ((2:ℝ)^N)^(4*sig) := by
  have he : (4:ℝ)^(g-a) = (2:ℝ)^(2*((g:ℝ)-a)) := by
    rw [← Nat.cast_sub hag,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    norm_cast
  rw [he,← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith
theorem uniform_inherited_product_candidate_count {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ), i < J → ∀ h : Plane → ℂ, ∀ e ∈ S, ∀ a g p : ℕ,
    d e = .parallel g p → a ≤ g → g ≤ p → p ≤ N → (g:ℝ)-a ≤ 2*sig*N →
    ∀ (A : CellPath) (C : Finset CellPath), C ⊆ occupiedAnchorPaths Q ρ p →
    (∀ c ∈ C, c.take a = A) →
    ∀ (z : Plane) (u : UnitCircle) (c₀ : ℝ), 0 < c₀ → c₀ ≤ 2*Real.pi →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    ∀ j : ℕ, u ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    (∀ c ∈ C, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ 5*graphNonedgeThreshold N sig p) →
    (∀ c ∈ C, AngularLabelEligible ρ (Q.descendant c).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) (angularBinCount θ) j) →
    (C.card : ℝ) ≤ ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)+4*sig) := by
  obtain ⟨N₀,hcount⟩ := uniform_inherited_product_group_count hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i hi h e he a g p hd hag hgp hp hgap A C hC hparent z u c₀ hc hcap
  dsimp only
  intro j hu hstrip hel
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hpaths : C ⊆ dyadicPaths p := fun c hc => (Finset.mem_filter.mp (hC hc)).1
  have hb := candidate_card_le_prefix_groups hag hgp A C hpaths hparent
    (((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) g p+2000*(lam+sig))) (by positivity) (by
      intro G hG
      have hlen : G.length = g := by
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hG
        have hl := (mem_dyadicPaths _ _).mp (hpaths hc)
        simp [List.length_take,hl,hgp]
      exact hcount N hN S d k Q hQ ρ m lam i hi h e he a g p hd hag hgp hp G hlen
        (prefixFiber C g G) (fun c hc => hC (Finset.mem_filter.mp hc).1)
        (by
          intro c hc
          obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
          rw [← he]
          exact Q.descendant_subset_take hQpos c g)
        z u c₀ hc hcap j hu
        (fun c hc => hstrip c (Finset.mem_filter.mp hc).1)
        (fun c hc => hel c (Finset.mem_filter.mp hc).1))
  have hh : ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) g p+2000*(lam+sig)) ≤
      ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      (add_le_add (height_mono_start _ hag hgp) le_rfl)
  calc
    _ ≤ _ := hb
    _ ≤ ((2:ℝ)^N)^(4*sig)*((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)) :=
      mul_le_mul (coarse_prefix_power hag hgap) hh (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]; congr 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductPairDegree
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def productPairCells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath) :
    Fin 4 → DyadicSquare :=
  ![Q₁.descendant row.1,Q₁.descendant col.1,Q₂.descendant row.2,Q₂.descendant col.2]
theorem product_pair_fiber_card (Q₁ Q₂ : DyadicSquare) (hQ₂ : Q₂.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.2 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p false plus (productPairCells Q₁ Q₂ row c) q)
    (P : CellPath) :
    ((C.filter (fun c => c.1 = P)).card : ℝ) ≤ 144*((2:ℝ)^N)^(60*sig) := by
  classical
  let F := C.filter (fun c => c.1 = P)
  by_cases hn : F.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hn
    have hproj : (F.image Prod.snd).card = F.card := by
      apply Finset.card_image_iff.mpr
      intro c hc b hb he
      exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hb).2.symm) he
    change (F.card : ℝ) ≤ _
    rw [← hproj]
    apply graph_unit_center_fiber_card Q₂ hQ₂ N p hsig (F.image Prod.snd)
      (by
        intro b hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        exact hlen c (Finset.mem_filter.mp hc).1)
      (Q₂.descendant c₀.2).center
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have h0 := (hedge c₀ (Finset.mem_filter.mp hc₀).1).1
    have h1 := (hedge c (Finset.mem_filter.mp hc).1).1
    have he : c.1 = c₀.1 := (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc₀).2.symm
    simp only [productPairCells,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at h0 h1
    rw [he] at h1
    have hh := graphB_two_edges_close _ _ _ _ _ _ (graphSourceSign_cases false plus) h1 h0
    simpa only [dist_sub_left] using hh
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (F.card : ℝ) ≤ _
    rw [hz,Finset.card_empty,Nat.cast_zero]
    positivity
theorem product_pair_card_of_projection (Q₁ Q₂ : DyadicSquare) (hQ₂ : Q₂.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.2 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p false plus (productPairCells Q₁ Q₂ row c) q)
    (b : ℝ) (hproj : ((C.image Prod.fst).card : ℝ) ≤ b) :
    (C.card : ℝ) ≤ b*(144*((2:ℝ)^N)^(60*sig)) := by
  classical
  have he := Finset.card_eq_sum_card_image Prod.fst C
  calc
    _ = ∑ P ∈ C.image Prod.fst, ((C.filter (fun c => c.1 = P)).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ _P ∈ C.image Prod.fst, 144*((2:ℝ)^N)^(60*sig) :=
      Finset.sum_le_sum (fun P _ => product_pair_fiber_card Q₁ Q₂ hQ₂ N p hsig plus q row C hlen hedge P)
    _ = ((C.image Prod.fst).card : ℝ)*(144*((2:ℝ)^N)^(60*sig)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hproj (by positivity)
theorem uniform_inherited_product_pair_degree {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q₁ Q₂ : DyadicSquare, Q₁.side = 1 → Q₂.side = 1 →
    ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ), i < J →
    ∀ h : Plane → ℂ, ∀ e ∈ S, ∀ a g p : ℕ,
    d e = .parallel g p → a ≤ g → g ≤ p → p ≤ N → (g:ℝ)-a ≤ 2*sig*N →
    ∀ (A : CellPath) (row : CellPath × CellPath) (C : Finset (CellPath × CellPath)),
    (∀ c ∈ C, c.1 ∈ occupiedAnchorPaths Q₁ ρ p) →
    (∀ c ∈ C, c.1.take a = A) → (∀ c ∈ C, c.2 ∈ dyadicPaths p) →
    ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 2*Real.pi →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    ∀ (j b : ℕ) (plus : Bool) (q : UnitCircle × UnitCircle),
    GraphSourceRepresentative false plus 0 θ j b q →
    (∀ c ∈ C, GraphRetainedEdge N sig p false plus (productPairCells Q₁ Q₂ row c) q) →
    (∀ c ∈ C, AngularLabelEligible ρ (Q₁.descendant c.1).carrier
      (inheritedCircleSymbol S d k Q₁ ρ m N lam sig J i h) (angularBinCount θ) j) →
    (C.card : ℝ) ≤ 144*((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)+64*sig) := by
  obtain ⟨N₀,hcount⟩ := uniform_inherited_product_candidate_count hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q₁ Q₂ hQ₁ hQ₂ ρ m lam i hi h e he a g p hd hag hgp hp hgap A row C hC hparent hlen c₀ hc hcap
  dsimp only
  intro j b plus q hq hedge hel
  have hu := (graphSourceWeight_support_bins false plus 0 _ j b hq.1).1
  have hb := hcount N hN S d k Q₁ hQ₁ ρ m lam i hi h e he a g p hd hag hgp hp hgap
    A (C.image Prod.fst)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hC v hv)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hparent v hv)
    (Q₁.descendant row.1).center q.1 c₀ hc hcap j hu
    (by
      intro c hc
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
      exact hq.product_strip N sig p (productPairCells Q₁ Q₂ row v) (hedge v hv))
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hel v hv)
  have hh := product_pair_card_of_projection Q₁ Q₂ hQ₂ N p hsig.le plus q row C hlen hedge _ hb
  refine hh.trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
  congr 2
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductMatrix
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def productMatrixIndex (row col : CellPath × CellPath) (j b : ℕ) (plus : Bool) : GraphNonedgeIndex :=
  (((row.1,col.1),(row.2,col.2)),((j,b),plus))
public noncomputable def productMatrixNeighbors (I : Finset GraphNonedgeIndex) (p j b : ℕ)
    (plus reverse : Bool) (row : CellPath × CellPath) : Finset (CellPath × CellPath) := by
  classical
  exact ((dyadicPaths p) ×ˢ (dyadicPaths p)).filter (fun col =>
    (if reverse then productMatrixIndex col row j b plus else productMatrixIndex row col j b plus) ∈ I)
theorem sourceProductGraphIndices_path_data
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (A B : CellPath) (a n m : ℕ)
    (hA : A.length = a) (hB : B.length = a)
    {e : GraphNonedgeIndex}
    (he : e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
    (l : Fin 4) :
    graphQuadPath e.1 l ∈ occupiedAnchorPaths (![Q₁,Q₁,Q₂,Q₂] l) (![ρ,ρ,ν,ν] l) (a+n) ∧
      (graphQuadPath e.1 l).take a = ![A,A,B,B] l := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  simp only [sourceProductRelativeIndices,Finset.mem_product] at hq
  have happ (Q : DyadicSquare) (μ : Measure Plane) (P c : CellPath)
      (hP : P.length = a) (hc : c ∈ occupiedAnchorPaths (Q.descendant P) μ n) :
      P++c ∈ occupiedAnchorPaths Q μ (a+n) ∧ (P++c).take a = P := by
    obtain ⟨hc,hpos⟩ := Finset.mem_filter.mp hc
    have hl := (mem_dyadicPaths _ _).mp hc
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨by simp [mem_dyadicPaths,hP,hl],by simpa only [DyadicSquare.descendant_append] using hpos⟩
    · simp [hP]
  fin_cases l
  · exact happ Q₁ ρ A q.1.1.1 hA hq.1.1.1
  · exact happ Q₁ ρ A q.1.1.2 hA hq.1.1.2
  · exact happ Q₂ ν B q.1.2.1 hB hq.1.2.1
  · exact happ Q₂ ν B q.1.2.2 hB hq.1.2.2
theorem productMatrix_cells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath)
    (j b : ℕ) (plus : Bool) :
    graphQuadCells ![Q₁,Q₁,Q₂,Q₂] (productMatrixIndex row col j b plus).1 =
      productPairCells Q₁ Q₂ row col := by
  funext l
  fin_cases l <;> rfl
theorem productPairCells_reverse (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath) :
    productPairCells Q₁ Q₂ col row =
      ![productPairCells Q₁ Q₂ row col 1,productPairCells Q₁ Q₂ row col 0,
        productPairCells Q₁ Q₂ row col 3,productPairCells Q₁ Q₂ row col 2] := rfl
theorem productMatrixNeighbors_data
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n m N : ℕ) (sig : ℝ) (hA : A.length = a) (hB : B.length = a)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
    (hret : ∀ e ∈ I, GraphRetainedEdge N sig (a+n) false e.2.2
      (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1) (rep e.2))
    (hel : ∀ e ∈ I, GraphProductIndexEligible ![ρ,ρ,ν,ν] ![Q₁,Q₁,Q₂,Q₂] ![β,β,γ,γ] m e)
    (j b : ℕ) (plus reverse : Bool) (row col : CellPath × CellPath)
    (hc : col ∈ productMatrixNeighbors I (a+n) j b plus reverse row) :
    col.1 ∈ occupiedAnchorPaths Q₁ ρ (a+n) ∧ col.1.take a = A ∧
    col.2 ∈ dyadicPaths (a+n) ∧
    GraphRetainedEdge N sig (a+n) false plus (productPairCells Q₁ Q₂ row col) (rep ((j,b),plus)) ∧
    AngularLabelEligible ρ (Q₁.descendant col.1).carrier β m j := by
  classical
  obtain ⟨hc,hi⟩ := Finset.mem_filter.mp hc
  have hlen := (Finset.mem_product.mp hc).2
  cases reverse
  · change productMatrixIndex row col j b plus ∈ I at hi
    have hp := sourceProductGraphIndices_path_data Q₁ Q₂ ρ ν A B a n m hA hB (hI hi) 1
    have hr := hret _ hi
    rw [productMatrix_cells] at hr
    exact ⟨hp.1,hp.2,hlen,hr,hel _ hi 1⟩
  · change productMatrixIndex col row j b plus ∈ I at hi
    have hp := sourceProductGraphIndices_path_data Q₁ Q₂ ρ ν A B a n m hA hB (hI hi) 0
    have hr := hret _ hi
    rw [productMatrix_cells,productPairCells_reverse] at hr
    have hr' := (graphRetainedProduct_reversal N sig (a+n) plus (productPairCells Q₁ Q₂ row col)
      (rep ((j,b),plus))).mp hr
    exact ⟨hp.1,hp.2,hlen,hr',hel _ hi 0⟩
public noncomputable def sourceRetainedProductIndices
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n m N : ℕ) (sig : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) : Finset GraphNonedgeIndex :=
  graphProductEligibleIndices
    (graphRetainedIndices
      (sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
      N sig (a+n) false ![Q₁,Q₁,Q₂,Q₂] rep)
    ![ρ,ρ,ν,ν] ![Q₁,Q₁,Q₂,Q₂] ![β,β,γ,γ] m
theorem sourceRetainedProductIndices_data
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n m N : ℕ) (sig : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle)
    {e : GraphNonedgeIndex}
    (he : e ∈ sourceRetainedProductIndices Q₁ Q₂ ρ ν β γ A B a n m N sig rep) :
    e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B ∧
    GraphRetainedEdge N sig (a+n) false e.2.2 (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1) (rep e.2) ∧
    GraphProductIndexEligible ![ρ,ρ,ν,ν] ![Q₁,Q₁,Q₂,Q₂] ![β,β,γ,γ] m e := by
  classical
  obtain ⟨he,hel⟩ := Finset.mem_filter.mp he
  obtain ⟨he,hr⟩ := Finset.mem_filter.mp he
  exact ⟨he,hr,hel⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualProductDegrees
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def activeProductMatrixNeighbors (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    Finset (CellPath × CellPath) := by
  classical
  exact if (tsupport (graphSourceWeight false plus 0 (angularBinCount θ) j b)).Nonempty
    then productMatrixNeighbors I p j b plus reverse row else ∅
public noncomputable def graphSupportedProductIndices (I : Finset GraphNonedgeIndex) (θ : ℝ) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => (tsupport (graphSourceWeight false e.2.2 0
    (angularBinCount θ) e.2.1.1 e.2.1.2)).Nonempty)
theorem graphOriginalProductSum_supported (I : Finset GraphNonedgeIndex)
    (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare) (M : Fin 4 → ℝ)
    (β : Fin 4 → Plane → UnitCircle → ℂ) (θ v : ℝ) (Ψ : ℝ → ℝ) :
    (∑ e ∈ I, graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M β
      false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ) =
    ∑ e ∈ graphSupportedProductIndices I θ,
      graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M β
        false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  apply graphOriginalTerm_zero_of_empty_weight_support
  intro hs
  exact hn (Finset.mem_filter.mpr ⟨he,hs⟩)
theorem activeProductMatrixNeighbors_eq_supported (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    activeProductMatrixNeighbors I p j b θ plus reverse row =
      productMatrixNeighbors (graphSupportedProductIndices I θ) p j b plus reverse row := by
  classical
  ext c
  cases reverse <;> by_cases hs : (tsupport (graphSourceWeight false plus 0 (angularBinCount θ) j b)).Nonempty <;>
    simp [activeProductMatrixNeighbors,productMatrixNeighbors,graphSupportedProductIndices,productMatrixIndex,hs]
theorem uniform_actual_product_degrees {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q₁ Q₂ : DyadicSquare, Q₁.side = 1 → Q₂.side = 1 →
    ∀ (ρ ν : Measure Plane) (mass : ℝ → ℝ) (lam : ℝ) (i : ℕ), i < J →
    ∀ (h : Plane → ℂ) (γ : Plane → UnitCircle → ℂ), ∀ e ∈ S, ∀ a g n : ℕ,
    d e = .parallel g (a+n) → a ≤ g → g ≤ a+n → a+n ≤ N → (g:ℝ)-a ≤ 2*sig*N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    ∀ c₀ : ℝ, ∀ hc : 0 < c₀, ∀ hcap : c₀ ≤ 2*Real.pi,
    let θ := graphAngularScale N sig (((a+n:ℕ):ℝ)-a) c₀
    let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig (((a+n:ℕ):ℝ)-a) hc) ((min_le_left _ _).trans hcap) false e.2 0 e.1.1 e.1.2
    let β := inheritedCircleSymbol S d k Q₁ ρ mass N lam sig J i h
    let I := sourceRetainedProductIndices Q₁ Q₂ ρ ν β γ A B a n (angularBinCount θ) N sig rep
    ∀ (j b : ℕ) (plus reverse : Bool) (row : CellPath × CellPath),
    ((activeProductMatrixNeighbors I (a+n) j b θ plus reverse row).card : ℝ) ≤
      144*((2:ℝ)^N)^(height (fun t : ℕ => mass t-(t:ℝ)/(N:ℝ)) a (a+n)+2000*(lam+sig)+64*sig) := by
  classical
  obtain ⟨N₀,hcount⟩ := uniform_inherited_product_pair_degree hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q₁ Q₂ hQ₁ hQ₂ ρ ν mass lam i hi h γ e he a g n hd hag hgp hp hgap A B hA hB c₀ hc hcap
  dsimp only
  let θ := graphAngularScale N sig (((a+n:ℕ):ℝ)-a) c₀
  let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
    (graphAngularScale_pos N sig (((a+n:ℕ):ℝ)-a) hc) ((min_le_left _ _).trans hcap) false e.2 0 e.1.1 e.1.2
  let β := inheritedCircleSymbol S d k Q₁ ρ mass N lam sig J i h
  let I := sourceRetainedProductIndices Q₁ Q₂ ρ ν β γ A B a n (angularBinCount θ) N sig rep
  intro j b plus reverse row
  change ((activeProductMatrixNeighbors I (a+n) j b θ plus reverse row).card : ℝ) ≤ _
  by_cases hs : (tsupport (graphSourceWeight false plus 0 (angularBinCount θ) j b)).Nonempty
  · rw [activeProductMatrixNeighbors,if_pos hs]
    have hq : GraphSourceRepresentative false plus 0 θ j b (rep ((j,b),plus)) := by
      rcases graphChosenRepresentative_spec (graphAngularScale_pos N sig (((a+n:ℕ):ℝ)-a) hc)
        ((min_le_left _ _).trans hcap) false plus 0 j b with hq | hn
      · exact hq
      · exact (hn hs).elim
    have hdata (col : CellPath × CellPath) (hc : col ∈ productMatrixNeighbors I (a+n) j b plus reverse row) :=
      productMatrixNeighbors_data Q₁ Q₂ ρ ν β γ A B a n (angularBinCount θ) N sig hA hB rep I
        (fun _ hi => (sourceRetainedProductIndices_data Q₁ Q₂ ρ ν β γ A B a n _ N sig rep hi).1)
        (fun _ hi => (sourceRetainedProductIndices_data Q₁ Q₂ ρ ν β γ A B a n _ N sig rep hi).2.1)
        (fun _ hi => (sourceRetainedProductIndices_data Q₁ Q₂ ρ ν β γ A B a n _ N sig rep hi).2.2)
        j b plus reverse row col hc
    exact hcount N hN S d k Q₁ Q₂ hQ₁ hQ₂ ρ mass lam i hi h e he a g (a+n) hd hag hgp hp hgap
      A row (productMatrixNeighbors I (a+n) j b plus reverse row)
      (fun c hc => (hdata c hc).1) (fun c hc => (hdata c hc).2.1)
      (fun c hc => (hdata c hc).2.2.1) c₀ hc hcap j b plus (rep ((j,b),plus)) hq
      (fun c hc => by simpa only [Nat.cast_add] using (hdata c hc).2.2.2.1) (fun c hc => (hdata c hc).2.2.2.2)
  · rw [activeProductMatrixNeighbors,if_neg hs,Finset.card_empty,Nat.cast_zero]
    positivity
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductMatrixSchur
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductOccupiedVertices
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
public noncomputable def sourceProductVertices (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) : Finset (CellPath × CellPath) :=
  ((occupiedAnchorPaths (Q₁.descendant A) ρ n).image (fun c => A++c)) ×ˢ
    ((occupiedAnchorPaths (Q₂.descendant B) ν n).image (fun c => B++c))
theorem sourceProductVertices_subset (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B.length = a) :
    sourceProductVertices Q₁ Q₂ ρ ν A B n ⊆ (dyadicPaths (a+n)) ×ˢ (dyadicPaths (a+n)) := by
  classical
  intro c hc
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hc
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp h1
  obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp h2
  have hlx := (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hx).1
  have hly := (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hy).1
  rw [Finset.mem_product,← hx',← hy']
  simp [mem_dyadicPaths,hA,hB,hlx,hly]
theorem sourceProductVertices_card (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) :
    (sourceProductVertices Q₁ Q₂ ρ ν A B n).card =
      (occupiedAnchorPaths (Q₁.descendant A) ρ n).card*
      (occupiedAnchorPaths (Q₂.descendant B) ν n).card := by
  rw [sourceProductVertices,Finset.card_product]
  congr 1 <;> apply Finset.card_image_of_injective <;>
    intro c d he <;> exact List.append_cancel_left he
theorem sourceProductGraphIndices_vertices (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n m : ℕ) {e : GraphNonedgeIndex}
    (he : e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B) :
    (e.1.1.1,e.1.2.1) ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n ∧
    (e.1.1.2,e.1.2.2) ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  simp only [sourceProductRelativeIndices,Finset.mem_product] at hq
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,hq.1.1.1,rfl⟩,
      Finset.mem_image.mpr ⟨_,hq.1.2.1,rfl⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,hq.1.1.2,rfl⟩,
      Finset.mem_image.mpr ⟨_,hq.1.2.2,rfl⟩⟩
theorem product_matrix_schur_on (I : Finset GraphNonedgeIndex) (p j b : ℕ) (θ : ℝ)
    (plus : Bool) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (u v : CellPath × CellPath → ℝ) (d : ℝ)
    (hdegree : ∀ (reverse : Bool) (row : CellPath × CellPath),
      ((activeProductMatrixNeighbors I p j b θ plus reverse row).card : ℝ) ≤ d) :
    let H := graphSupportedProductIndices I θ
    (∑ row ∈ C, ∑ col ∈ C, if productMatrixIndex row col j b plus ∈ H then u row*v col else 0) ≤
      d/2*((∑ row ∈ C, u row^2)+(∑ col ∈ C, v col^2)) := by
  classical
  dsimp only
  apply finset_bipartite_schur
  · intro row _
    apply le_trans _ (hdegree false row)
    rw [activeProductMatrixNeighbors_eq_supported]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro col hc
    obtain ⟨hc,hi⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hC hc,hi⟩
  · intro col _
    apply le_trans _ (hdegree true col)
    rw [activeProductMatrixNeighbors_eq_supported]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro row hr
    obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hC hr,hi⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductOccupiedCount
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem occupied_parent_profile_count (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (N B : ℕ) (δ lam : ℝ) (mass : ℝ → ℝ)
    (hd : RegularizedProfileData Q ρ N B δ lam mass) (A : CellPath) (a n : ℕ)
    (hA : A.length = a) (hp : a+n ≤ N) :
    ((occupiedAnchorPaths (Q.descendant A) ρ n).card : ℝ) ≤
      64*((2:ℝ)^N)^(mass (a+n)-mass a+6*lam) := by
  classical
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hPpos := Q.descendant_side_pos hQpos A
  let C := occupiedAnchorPaths (Q.descendant A) ρ n
  have hsub : C.image (fun c => A++c) ⊆ occupiedCenterCells Q ρ (a+n) (Q.descendant A).center (3/(2:ℝ)^a) := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hlen,hmass⟩ := Finset.mem_filter.mp hb
    have hl := (mem_dyadicPaths _ _).mp hlen
    apply Finset.mem_filter.mpr
    refine ⟨by simp [mem_dyadicPaths,hA,hl],?_,?_⟩
    · simpa only [DyadicSquare.descendant_append] using hmass
    · rw [mem_ball,DyadicSquare.descendant_append]
      have hdist := (Q.descendant A).dist_le hPpos.le
        ((Q.descendant A).descendant_subset hPpos b
          (((Q.descendant A).descendant b).center_mem ((Q.descendant A).descendant_side_pos hPpos b)))
        ((Q.descendant A).center_mem hPpos)
      have hside : (Q.descendant A).side = 1/(2:ℝ)^a := by
        rw [DyadicSquare.descendant_side,hA,hQ]
      rw [hside] at hdist
      apply hdist.trans_lt
      rw [mul_one_div]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hinj : Function.Injective (fun c : CellPath => A++c) := fun _ _ hh => List.append_cancel_left hh
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hh := hd.packing a (a+n) (Nat.le_add_right a n) hp (Q.descendant A).center 3 (by norm_num)
  simp only [hQ] at hh
  norm_num at hh
  exact (by exact_mod_cast hcard : (C.card:ℝ) ≤ _).trans hh
theorem sourceProductVertices_profile_count
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) (N B : ℕ) (δ lam : ℝ) (m₁ m₂ : ℝ → ℝ)
    (hd₁ : RegularizedProfileData Q₁ ρ N B δ lam m₁)
    (hd₂ : RegularizedProfileData Q₂ ν N B δ lam m₂)
    (A B' : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B'.length = a) (hp : a+n ≤ N) :
    ((sourceProductVertices Q₁ Q₂ ρ ν A B' n).card:ℝ) ≤
      4096*((2:ℝ)^N)^(m₁ (a+n)-m₁ a+(m₂ (a+n)-m₂ a)+12*lam) := by
  rw [sourceProductVertices_card,Nat.cast_mul]
  have h1 := occupied_parent_profile_count Q₁ hQ₁ ρ N B δ lam m₁ hd₁ A a n hA hp
  have h2 := occupied_parent_profile_count Q₂ hQ₂ ν N B δ lam m₂ hd₂ B' a n hB hp
  apply (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
  norm_num
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductMatrixIntegrand
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
open scoped Classical
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductMatrixReindex
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
theorem product_graph_sum_matrix {p m : ℕ} (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ graphNonedgeIndices p m) (j b : ℕ) (plus : Bool)
    {α : Type*} [AddCommMonoid α] (F : GraphNonedgeIndex → α) :
    (∑ e ∈ I.filter (fun e => e.2 = ((j,b),plus)), F e) =
    ∑ row ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
      ∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
        if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0 := by
  classical
  rw [← Finset.sum_product',← Finset.sum_filter]
  apply Finset.sum_bij (fun e _ => ((e.1.1.1,e.1.2.1),(e.1.1.2,e.1.2.2)))
  · intro e he
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
    have hq := (Finset.mem_product.mp (hI he)).1
    simp only [graphCellQuadIndices,Finset.product_eq_sprod,Finset.mem_product] at hq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1,hq.2.1⟩,
      Finset.mem_product.mpr ⟨hq.1.2,hq.2.2⟩⟩,?_⟩
    have hi : productMatrixIndex (e.1.1.1,e.1.2.1) (e.1.1.2,e.1.2.2) j b plus = e := by
      exact Prod.ext rfl hs.symm
    rw [hi]
    exact he
  · intro e he f hf heq
    have hs := (Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Prod.ext (Prod.ext heq.1.1 heq.2.1) (Prod.ext heq.1.2 heq.2.2)) hs
  · intro pair hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact ⟨productMatrixIndex pair.1 pair.2 j b plus,Finset.mem_filter.mpr ⟨hp',rfl⟩,rfl⟩
  · intro e he
    have hs := (Finset.mem_filter.mp he).2
    have hi : productMatrixIndex (e.1.1.1,e.1.2.1) (e.1.1.2,e.1.2.2) j b plus = e :=
      Prod.ext rfl hs.symm
    exact congrArg F hi.symm
theorem product_graph_sum_bins {p m : ℕ} (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ graphNonedgeIndices p m) {α : Type*} [AddCommMonoid α]
    (F : GraphNonedgeIndex → α) :
    (∑ e ∈ I, F e) =
      ∑ j ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ plus : Bool,
        ∑ row ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
          ∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
            if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0 := by
  classical
  have he : (∑ s ∈ ((Finset.range m) ×ˢ (Finset.range m)) ×ˢ (Finset.univ : Finset Bool),
      ∑ e ∈ I.filter (fun e => e.2 = s), F e) = ∑ e ∈ I, F e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    exact Finset.sum_eq_single_of_mem e.2 (Finset.mem_product.mp (hI he)).2
      (fun s _ hs => by simp [Ne.symm hs]) |>.trans (by simp)
  rw [← he]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro plus _
  simpa only [Finset.sum_product] using product_graph_sum_matrix I hI j b plus F
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductOccupiedIntegrand
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
open scoped Classical
theorem product_matrix_complex_bound_on (I : Finset GraphNonedgeIndex) (p j b : ℕ) (θ : ℝ)
    (plus : Bool) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p)) (U V : CellPath → ℂ) (W : ℂ) (d : ℝ)
    (hdegree : ∀ (reverse : Bool) (row : CellPath × CellPath),
      ((activeProductMatrixNeighbors I p j b θ plus reverse row).card : ℝ) ≤ d) :
    let H := graphSupportedProductIndices I θ
    ‖∑ row ∈ C, ∑ col ∈ C, if productMatrixIndex row col j b plus ∈ H
      then W*(U row.1*conj (U col.1))*(V row.2*conj (V col.2)) else 0‖ ≤
    ‖W‖*d*(∑ row ∈ C, ‖U row.1‖^2*‖V row.2‖^2) := by
  classical
  dsimp only
  let H := graphSupportedProductIndices I θ
  let f := fun row : CellPath × CellPath => ‖U row.1‖*‖V row.2‖
  have hh := product_matrix_schur_on I p j b θ plus C hC f f d hdegree
  dsimp only at hh
  have he : (∑ row ∈ C, ∑ col ∈ C,
      ‖if productMatrixIndex row col j b plus ∈ H
        then W*(U row.1*conj (U col.1))*(V row.2*conj (V col.2)) else 0‖) =
      ‖W‖*(∑ row ∈ C, ∑ col ∈ C, if productMatrixIndex row col j b plus ∈ H
        then f row*f col else 0) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro col _
    split_ifs <;> simp only [norm_mul,Complex.norm_conj,norm_zero,mul_zero,f]
    ring
  calc
    _ ≤ ∑ row ∈ C, ‖∑ col ∈ C, if productMatrixIndex row col j b plus ∈ H
        then W*(U row.1*conj (U col.1))*(V row.2*conj (V col.2)) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ row ∈ C, ∑ col ∈ C, ‖if productMatrixIndex row col j b plus ∈ H
        then W*(U row.1*conj (U col.1))*(V row.2*conj (V col.2)) else 0‖ :=
      Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ = _ := he
    _ ≤ ‖W‖*(d/2*((∑ row ∈ C, f row^2)+(∑ row ∈ C, f row^2))) :=
      mul_le_mul_of_nonneg_left hh (norm_nonneg _)
    _ = _ := by simp only [f,mul_pow]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductOccupiedSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem product_matrix_sum_restrict {p : ℕ} (I : Finset GraphNonedgeIndex)
    (C : Finset (CellPath × CellPath)) (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hvertices : ∀ e ∈ I, (e.1.1.1,e.1.2.1) ∈ C ∧ (e.1.1.2,e.1.2.2) ∈ C)
    (j b : ℕ) (plus : Bool) {α : Type*} [AddCommMonoid α] (F : GraphNonedgeIndex → α) :
    (∑ row ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
      ∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
        if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0) =
    ∑ row ∈ C, ∑ col ∈ C,
      if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0 := by
  classical
  have hcol (row : CellPath × CellPath) :
      (∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
        if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0) =
      ∑ col ∈ C, if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0 := by
    symm
    apply Finset.sum_subset hC
    intro col _ hn
    have hi : productMatrixIndex row col j b plus ∉ I := fun hi => hn (hvertices _ hi).2
    simp [hi]
  simp_rw [hcol]
  symm
  apply Finset.sum_subset hC
  intro row _ hn
  apply Finset.sum_eq_zero
  intro col _
  have hi : productMatrixIndex row col j b plus ∉ I := fun hi => hn (hvertices _ hi).1
  simp [hi]
theorem source_product_graph_sum_occupied (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (a n m : ℕ) (hA : A.length = a) (hB : B.length = a)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
    {α : Type*} [AddCommMonoid α] (F : GraphNonedgeIndex → α) :
    (∑ e ∈ I, F e) =
    ∑ j ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ plus : Bool,
      ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          if productMatrixIndex row col j b plus ∈ I then F (productMatrixIndex row col j b plus) else 0 := by
  rw [product_graph_sum_bins I (hI.trans (sourceProductGraphIndices_subset hA hB)) F]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro plus _
  exact product_matrix_sum_restrict I _ (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB)
    (fun e he => sourceProductGraphIndices_vertices Q₁ Q₂ ρ ν A B n m (hI he)) j b plus F
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProductWeightSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphProductWeight_nonneg (s : Bool) (m j k : ℕ) (p : UnitCircle × UnitCircle) :
    0 ≤ (graphProductWeight s m j k p).re := by
  have hb := mul_nonneg (circleAngularBin_bounds m j p.1).1 (circleAngularBin_bounds m k p.2).1
  have hs := graphSignPartition_bounds ((p.1:Plane),(p.2:Plane))
  cases s
  · exact mul_nonneg hb hs.2.2.1
  · exact mul_nonneg hb hs.1
theorem graphProductWeight_norm (s : Bool) (m j k : ℕ) (p : UnitCircle × UnitCircle) :
    ‖graphProductWeight s m j k p‖ = (graphProductWeight s m j k p).re := by
  have hp := graphProductWeight_nonneg s m j k p
  unfold graphProductWeight at hp ⊢
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] using abs_of_nonneg hp
theorem graphProductWeight_norm_total {m : ℕ} (hm : 0 < m) (p : UnitCircle × UnitCircle) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ s : Bool, ‖graphProductWeight s m j k p‖) = 1 := by
  have he := congrArg Complex.re (graphProductWeight_total hm p)
  simpa only [Complex.re_sum,Complex.one_re,graphProductWeight_norm] using he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductGraphPointwise
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem product_graph_pointwise_bound
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (A B : CellPath) (a n m : ℕ)
    (hA : A.length = a) (hB : B.length = a) (hm : 0 < m)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B)
    (θ d : ℝ)
    (hdegree : ∀ j k s reverse row,
      ((activeProductMatrixNeighbors I (a+n) j k θ s reverse row).card : ℝ) ≤ d)
    (U V : CellPath → ℂ) (u w : UnitCircle) :
    ‖∑ e ∈ graphSupportedProductIndices I θ,
      graphProductWeight e.2.2 m e.2.1.1 e.2.1.2 (u,w) *
        (U e.1.1.1*conj (U e.1.1.2))*(V e.1.2.1*conj (V e.1.2.2))‖ ≤
      d * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, ‖U row.1‖^2*‖V row.2‖^2 := by
  classical
  let C := sourceProductVertices Q₁ Q₂ ρ ν A B n
  let H := graphSupportedProductIndices I θ
  let F := fun e : GraphNonedgeIndex => graphProductWeight e.2.2 m e.2.1.1 e.2.1.2 (u,w) *
    (U e.1.1.1*conj (U e.1.1.2))*(V e.1.2.1*conj (V e.1.2.2))
  have hh : H ⊆ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n m A B :=
    (Finset.filter_subset _ _).trans hI
  change ‖∑ e ∈ H, F e‖ ≤ _
  rw [source_product_graph_sum_occupied Q₁ Q₂ ρ ν A B a n m hA hB H hh F]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ s : Bool,
        ‖∑ row ∈ C, ∑ col ∈ C, if productMatrixIndex row col j k s ∈ H
          then F (productMatrixIndex row col j k s) else 0‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      exact norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ∑ s : Bool,
        ‖graphProductWeight s m j k (u,w)‖*d*(∑ row ∈ C, ‖U row.1‖^2*‖V row.2‖^2) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro s _
      exact product_matrix_complex_bound_on I (a+n) j k θ s C
        (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB)
        U V (graphProductWeight s m j k (u,w)) d (hdegree j k s)
    _ = _ := by
      simp only [← Finset.sum_mul,graphProductWeight_norm_total hm,one_mul,C]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductSchurIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem product_moment_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hbU : ∀ x, ‖U x‖ ≤ C) (hbV : ∀ x, ‖V x‖ ≤ D) :
    Integrable (fun r => sourceRealAngularMoment U r * sourceRealAngularMoment V r) μ := by
  apply Integrable.of_bound
    ((sourceRealAngularMoment_measurable U hU).mul (sourceRealAngularMoment_measurable V hV)).aestronglyMeasurable
    ((C^2*sourceArcLength.real univ)*(D^2*sourceArcLength.real univ))
  filter_upwards with r
  change ‖sourceRealAngularMoment U r * sourceRealAngularMoment V r‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sourceRealAngularMoment_nonneg U r)
    (sourceRealAngularMoment_nonneg V r))]
  exact mul_le_mul (sourceRealAngularMoment_bound U hbU r) (sourceRealAngularMoment_bound V hbV r)
    (sourceRealAngularMoment_nonneg V r) (by positivity)
theorem circle_pair_schur_bound {ι : Type*} (S : Finset ι)
    (U V : ι → ℝ × UnitCircle → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (C D : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hbU : ∀ i ∈ S, ∀ x, ‖U i x‖ ≤ C i) (hbV : ∀ i ∈ S, ∀ x, ‖V i x‖ ≤ D i)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) {d : ℝ} (_hd : 0 ≤ d)
    (hb : ∀ r u w, ‖F (r,(u,w))‖ ≤ d * ∑ i ∈ S, ‖U i (r,u)‖^2*‖V i (r,w)‖^2)
    (r : ℝ) :
    ‖∫ u, ∫ w, F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength‖ ≤
      d * ∑ i ∈ S, sourceRealAngularMoment (U i) r * sourceRealAngularMoment (V i) r := by
  have hiU (i : ι) (hi : i ∈ S) := integrable_circle_norm_square (fun u => U i (r,u))
    ((hU i hi).comp (measurable_const.prodMk measurable_id)) (hC i hi) (fun u => hbU i hi (r,u))
  have hiV (i : ι) (hi : i ∈ S) := integrable_circle_norm_square (fun w => V i (r,w))
    ((hV i hi).comp (measurable_const.prodMk measurable_id)) (hD i hi) (fun w => hbV i hi (r,w))
  have inner (u : UnitCircle) :
      ‖∫ w, F (r,(u,w)) ∂sourceArcLength‖ ≤
        d * ∑ i ∈ S, ‖U i (r,u)‖^2 * sourceRealAngularMoment (V i) r := by
    have hi : Integrable (fun w => d * ∑ i ∈ S, ‖U i (r,u)‖^2*‖V i (r,w)‖^2) sourceArcLength :=
      (integrable_finsetSum S (fun i hi => (hiV i hi).const_mul _)).const_mul d
    have he := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall (hb r u))
    simpa only [integral_const_mul,integral_finsetSum S (fun i hi => (hiV i hi).const_mul _),
      sourceRealAngularMoment] using he
  have hi : Integrable (fun u => d * ∑ i ∈ S, ‖U i (r,u)‖^2*sourceRealAngularMoment (V i) r) sourceArcLength :=
    (integrable_finsetSum S (fun i hi => (hiU i hi).mul_const _)).const_mul d
  have he := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall inner)
  simpa only [integral_const_mul,integral_finsetSum S (fun i hi => (hiU i hi).mul_const _),
    integral_mul_const,sourceRealAngularMoment] using he
theorem original_product_schur_integral {ι : Type*} (S : Finset ι)
    (U V : ι → ℝ × UnitCircle → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (C D : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hbU : ∀ i ∈ S, ∀ x, ‖U i x‖ ≤ C i) (hbV : ∀ i ∈ S, ∀ x, ‖V i x‖ ≤ D i)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ r u w, ‖F (r,(u,w))‖ ≤ d * ∑ i ∈ S, ‖U i (r,u)‖^2*‖V i (r,w)‖^2)
    (p v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ‖((2:ℝ)^(2*(v-p))) • (((2:ℝ)^v)⁻¹ •
      ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) • F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength)‖ ≤
      d * ∑ i ∈ S, (sourceAngularH p v Ψ (U i) (V i)).toReal := by
  let := sourceAngularShellMeasure_finite v Ψ hW hw (fun t ht => by
    by_contra hn
    have := (hs t hn).2
    linarith)
  have hzero : ∀ t ≤ 0, Ψ t = 0 := by
    intro t ht
    by_contra hn
    have := (hs t hn).1
    linarith
  have hi (i : ι) (hi : i ∈ S) := product_moment_integrable (sourceAngularShellMeasure v Ψ)
    (U i) (V i) (hU i hi) (hV i hi) (hC i hi) (hD i hi) (hbU i hi) (hbV i hi)
  have hh := norm_integral_le_of_norm_le
    ((integrable_finsetSum S hi).const_mul d)
    (Filter.Eventually.of_forall (circle_pair_schur_bound S U V hU hV C D hC hD hbU hbV F hd hb))
  have he (i : ι) (hi : i ∈ S) := (sourceAngularH_finite_integral p v Ψ
    (U i) (V i) (hU i hi) (hV i hi) (hC i hi) (hD i hi) (hbU i hi) (hbV i hi)).2
  simp_rw [integral_smul]
  rw [← sourceAngularShellMeasure_integral v hΨ hpos hzero]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-p)))]
  calc
    _ ≤ (2:ℝ)^(2*(v-p)) * (∫ r, d * ∑ i ∈ S,
        sourceRealAngularMoment (U i) r * sourceRealAngularMoment (V i) r ∂sourceAngularShellMeasure v Ψ) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum S hi]
      simp_rw [Finset.sum_congr rfl he]
      rw [← Finset.mul_sum]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductGraphIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem original_product_graph_integral_bound
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a n : ℕ) (hA : A.length = a) (hB : B.length = a)
    {θ : ℝ} (hθ : 0 < θ) (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n (angularBinCount θ) A B)
    {d : ℝ} (hd : 0 ≤ d)
    (hdegree : ∀ j k s reverse row,
      ((activeProductMatrixNeighbors I (a+n) j k θ s reverse row).card : ℝ) ≤ d)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ B₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ B₂)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    let U := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform ρ (Q₁.descendant P).carrier M₁ β z.1 z.2
    let V := fun Q : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform ν (Q₂.descendant Q).carrier M₂ γ z.1 z.2
    ‖((2:ℝ)^(2*(v-(a+n)))) •
      ∑ e ∈ I, graphOriginalTerm ![ρ,ρ,ν,ν]
        (fun l => (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier)
        ![M₁,M₁,M₂,M₂] ![β,β,γ,γ] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ‖ ≤
      d * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        (sourceAngularH (a+n) v Ψ (U row.1) (V row.2)).toReal := by
  classical
  let : ∀ l : Fin 4, IsFiniteMeasure (![ρ,ρ,ν,ν] l) := by
    intro l; fin_cases l <;> dsimp <;> infer_instance
  have hM : ∀ l : Fin 4, 0 < (![M₁,M₁,M₂,M₂] l) := by
    intro l; fin_cases l <;> first | exact hM₁ | exact hM₂
  have hb : ∀ l : Fin 4, Measurable (fun z : Plane × UnitCircle => (![β,β,γ,γ] l) z.1 z.2) := by
    intro l; fin_cases l <;> first | exact hβ | exact hγ
  have hbound : ∀ (l : Fin 4) x u, ‖(![β,β,γ,γ] l) x u‖ ≤ (![B₁,B₁,B₂,B₂] l) := by
    intro l; fin_cases l <;> first | exact hbβ | exact hbγ
  have hB4 : ∀ l : Fin 4, 0 ≤ (![B₁,B₁,B₂,B₂] l) := by
    intro l; fin_cases l <;> first | exact hB₁ | exact hB₂
  let H := graphSupportedProductIndices I θ
  let F := fun z : ℝ × (UnitCircle × UnitCircle) => ∑ e ∈ H,
    sourceGraphFourTransform ![ρ,ρ,ν,ν]
      (fun l => (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier)
      ![M₁,M₁,M₂,M₂] ![β,β,γ,γ]
      (graphProductWeight e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2) z.1 z.2.1 z.2.2
  let U := fun P : CellPath => fun z : ℝ × UnitCircle =>
    sourceAngularTransform ρ (Q₁.descendant P).carrier M₁ β z.1 z.2
  let V := fun Q : CellPath => fun z : ℝ × UnitCircle =>
    sourceAngularTransform ν (Q₂.descendant Q).carrier M₂ γ z.1 z.2
  have hpoint (r : ℝ) (u w : UnitCircle) : ‖F (r,(u,w))‖ ≤
      d * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, ‖U row.1 (r,u)‖^2*‖V row.2 (r,w)‖^2 :=
    product_graph_pointwise_bound Q₁ Q₂ ρ ν A B a n (angularBinCount θ) hA hB
      (angularBinCount_pos hθ) I hI θ d hdegree (fun P => U P (r,u)) (fun Q => V Q (r,w)) u w
  have hmain := original_product_schur_integral (sourceProductVertices Q₁ Q₂ ρ ν A B n)
    (fun row => U row.1) (fun row => V row.2)
    (fun row _ => measurable_sourceAngularTransform ρ (Q₁.descendant row.1).carrier M₁ β hβ)
    (fun row _ => measurable_sourceAngularTransform ν (Q₂.descendant row.2).carrier M₂ γ hγ)
    (fun row => B₁*(ρ (Q₁.descendant row.1).carrier).toReal/M₁)
    (fun row => B₂*(ν (Q₂.descendant row.2).carrier).toReal/M₂)
    (fun row _ => by positivity) (fun row _ => by positivity)
    (fun row _ z => sourceAngularTransform_norm_le ρ _ M₁ hM₁ β B₁ (fun x _ => hbβ x) z.1 z.2)
    (fun row _ z => sourceAngularTransform_norm_le ν _ M₂ hM₂ γ B₂ (fun x _ => hbγ x) z.1 z.2)
    F hd hpoint (a+n) v hΨ hpos hs hW hw
  have hsum := sourceGraphFourTransform_original_sum H ![ρ,ρ,ν,ν]
    (fun e l => (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier)
    ![M₁,M₁,M₂,M₂] hM ![β,β,γ,γ]
    (fun e => graphProductWeight e.2.2 (angularBinCount θ) e.2.1.1 e.2.1.2) hb
    (fun e => (graphProductWeight_continuous _ _ _ _).measurable)
    (fun e => graphProductWeight_norm_le _ _ _ _)
    ![B₁,B₁,B₂,B₂] hB4 hbound hΨ hs hW
    (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t) v
  dsimp only [F] at hmain
  rw [hsum] at hmain
  dsimp only
  rw [graphOriginalProductSum_supported]
  simpa only [Finset.smul_sum,graphOriginalTerm,graphSourceWeight,
    Bool.false_eq_true,↓reduceIte,H,U,V] using hmain
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductEnergyTransfer
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem product_outer_norm (a p v c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    ‖((2:ℝ)^(2*(v-a))) • (c • z)‖ =
      ((2:ℝ)^(2*(p-a)))*c*‖((2:ℝ)^(2*(v-p))) • z‖ := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-a))),
    abs_of_pos (by positivity : 0 < (2:ℝ)^(2*(v-p)))]
  have he : (2:ℝ)^(2*(v-a)) = (2:ℝ)^(2*(p-a))*(2:ℝ)^(2*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [he]
  ring
theorem product_energy_transfer (a p v c x E ε : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (z : ℂ)
    (herror : ‖(x:ℂ) - ((2:ℝ)^(2*(v-a))) • (c • z)‖ ≤ ε)
    (hgraph : ‖((2:ℝ)^(2*(v-p))) • z‖ ≤ E) :
    x ≤ ((2:ℝ)^(2*(p-a)))*c*E+ε := by
  have hnorm := norm_add_le ((x:ℂ)-((2:ℝ)^(2*(v-a))) • (c • z))
    (((2:ℝ)^(2*(v-a))) • (c • z))
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
    product_outer_norm a p v c hc z] at hnorm
  have hh := mul_le_mul_of_nonneg_left hgraph
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(2*(p-a))) hc)
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductEnergyMaximum
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal NNReal
public noncomputable def finiteEnergyMaximum {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞) : ℝ :=
  ((S.sup (fun i => (E i).toNNReal) : ℝ≥0) : ℝ)
theorem finiteEnergyMaximum_nonneg {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞) :
    0 ≤ finiteEnergyMaximum S E := NNReal.coe_nonneg _
theorem le_finiteEnergyMaximum {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞) {i : ι} (hi : i ∈ S) :
    (E i).toReal ≤ finiteEnergyMaximum S E := by
  exact_mod_cast (Finset.le_sup (f := fun i => (E i).toNNReal) hi)
theorem sum_energy_le_maximum {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞) :
    (∑ i ∈ S, (E i).toReal) ≤ (S.card:ℝ)*finiteEnergyMaximum S E := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_le_sum (fun i hi => le_finiteEnergyMaximum S E hi)
theorem two_rpow_as_scale (N : ℕ) (hN : 0 < N) (t : ℝ) :
    (2:ℝ)^t = ((2:ℝ)^N)^(t/N) := by
  rw [← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
theorem product_profile_factor (N : ℕ) (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) (a p k : ℝ) (lam : ℝ) :
    (2:ℝ)^(2*(p-a))*graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p *
      (144*((2:ℝ)^N)^k) * (4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam)) =
    589824*((2:ℝ)^N)^(-(m₁ p-p/N-(m₁ a-a/N))-(m₂ p-p/N-(m₂ a-a/N))+k+12*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  rw [two_rpow_as_scale N hN]
  simp only [graphProfileCoefficient,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,← Real.rpow_sub hR]
  have he (x y z w t : ℝ) : x*(y*y*z*z)*(144*w)*(4096*t) = 589824*(x*y*y*z*z*w*t) := by ring
  rw [he]
  simp only [← Real.rpow_add hR]
  congr 2
  ring
theorem product_profile_sum_bound {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞)
    (N : ℕ) (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) (a p k lam : ℝ)
    (hcard : (S.card:ℝ) ≤ 4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam)) :
    (2:ℝ)^(2*(p-a))*graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p *
      (144*((2:ℝ)^N)^k) * (∑ i ∈ S, (E i).toReal) ≤
    589824*((2:ℝ)^N)^(-(m₁ p-p/N-(m₁ a-a/N))-(m₂ p-p/N-(m₂ a-a/N))+k+12*lam) *
      finiteEnergyMaximum S E := by
  have hs := (sum_energy_le_maximum S E).trans
    (mul_le_mul_of_nonneg_right hcard (finiteEnergyMaximum_nonneg S E))
  have hc : 0 ≤ graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  apply (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (2:ℝ)^(2*(p-a))*graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p * (144*((2:ℝ)^N)^k))).trans_eq
  rw [← mul_assoc,product_profile_factor N hN]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceProfileFactor
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem graphProfileCoefficient_distance_product (N : ℕ) (m₁ m₂ : ℝ → ℝ) (a p : ℝ) :
    graphProfileCoefficient N ![m₁,m₂,m₂,m₁] a p =
      graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p := by
  simp only [graphProfileCoefficient,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring
theorem distance_profile_sum_bound {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞)
    (N : ℕ) (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) (a p k lam : ℝ)
    (hcard : (S.card:ℝ) ≤ 4096*((2:ℝ)^N)^(m₁ p-m₁ a+(m₂ p-m₂ a)+12*lam)) :
    (2:ℝ)^(2*(p-a))*graphProfileCoefficient N ![m₁,m₂,m₂,m₁] a p *
      (144*((2:ℝ)^N)^k) * (∑ i ∈ S, (E i).toReal) ≤
    589824*((2:ℝ)^N)^(-(m₁ p-p/N-(m₁ a-a/N))-(m₂ p-p/N-(m₂ a-a/N))+k+12*lam) *
      finiteEnergyMaximum S E := by
  rw [graphProfileCoefficient_distance_product]
  exact product_profile_sum_bound S E N hN m₁ m₂ a p k lam hcard
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphOriginalGraphRemoval
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_regularized_original_graph_removal {sig : ℝ} (hsig : 0 < sig)
    (K : ℕ) (lam T : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {c₀ : ℝ} (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 4 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 4 → DyadicSquare, (∀ l, 0 < (Q l).side) → (∀ l, (Q l).side ≤ 1) →
    ∀ (ρ : Fin 4 → Measure Plane) (mass : Fin 4 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (J i : ℕ) (h : Fin 4 → Plane → ℂ), (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a : ℝ) (p : ℕ) (v : ℝ), 0 ≤ a → a ≤ p → p ≤ N →
    0 ≤ v-p → (p:ℝ)-a ≤ v-p+2*sig*(N:ℝ) → (L:ℝ) ≤ v-p+2*sig*(N:ℝ) → v-a ≤ N →
    ∀ (distance : Bool) (X Y : DyadicSquare), 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    (distance = true → dist X.center Y.center ≤ 2000*(2:ℝ)^(-a)) →
    ∀ (axis : ℝ) (I : Finset GraphNonedgeIndex),
    I ⊆ graphNonedgeIndices p (angularBinCount (graphAngularScale N sig ((p:ℝ)-a) c₀)) →
    (∀ e ∈ I, ∀ l, (graphQuadCells Q e.1 l).carrier ⊆ (graphSlotParent distance X Y l).carrier) →
    let q := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig ((p:ℝ)-a) hc) ((min_le_left _ _).trans hcap) distance e.2 axis e.1.1 e.1.2
    let b := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l p)
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M b
      distance e.2.2 axis (graphAngularScale N sig ((p:ℝ)-a) c₀) v e.2.1.1 e.2.1.2 Ψ
    ‖((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N mass a p • (∑ e ∈ I, F e)) -
      ((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N mass a p •
        (∑ e ∈ graphRetainedIndices I N sig p distance Q q, F e))‖ ≤ ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₀,hbound⟩ := uniform_regularized_original_nonedge_sum hsig K lam T hΨ hsupp hc hcap
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ hQside ρ mass B δ hd J i h hh hhbound
    a p v ha hap hp hu ht hLu hv distance X Y hX hY hXa hYa hsep axis I hI hparent
  let q := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
    (graphAngularScale_pos N sig ((p:ℝ)-a) hc) ((min_le_left _ _).trans hcap) distance e.2 axis e.1.1 e.1.2
  let keep := fun e : GraphNonedgeIndex => GraphRetainedEdge N sig p distance e.2.2 (graphQuadCells Q e.1) (q e.2)
  let bad := I.filter (fun e => ¬keep e)
  have hbad : bad ⊆ graphNonedgeIndices p (angularBinCount (graphAngularScale N sig ((p:ℝ)-a) c₀)) :=
    (Finset.filter_subset _ _).trans hI
  have hparents : ∀ e ∈ bad, ∀ l, (graphQuadCells Q e.1 l).carrier ⊆ (graphSlotParent distance X Y l).carrier :=
    fun e he => hparent e (Finset.mem_of_mem_filter e he)
  have hlabels : ∀ e ∈ bad,
      (GraphSourceRepresentative distance e.2.2 axis (graphAngularScale N sig ((p:ℝ)-a) c₀)
          e.2.1.1 e.2.1.2 (q e.2) ∧
        GraphNonedge N sig p (graphSourceSign distance e.2.2) (graphRepresentativeZ distance e.2.2 (q e.2))
          (graphRepresentativeAxis distance e.2.2 (q e.2))
          ((graphQuadCells Q e.1 0).center-(graphQuadCells Q e.1 1).center)
          ((graphQuadCells Q e.1 2).center-(graphQuadCells Q e.1 3).center)) ∨
      ¬(tsupport (graphSourceWeight distance e.2.2 axis
        (angularBinCount (graphAngularScale N sig ((p:ℝ)-a) c₀)) e.2.1.1 e.2.1.2)).Nonempty := by
    intro e he
    rcases graphChosenRepresentative_spec (graphAngularScale_pos N sig ((p:ℝ)-a) hc)
      ((min_le_left _ _).trans hcap) distance e.2.2 axis e.2.1.1 e.2.1.2 with hrep | hempty
    · exact Or.inl ⟨hrep,graph_nonedge_of_not_retained N sig p distance e.2.2 (graphQuadCells Q e.1)
        (q e.2) (Finset.mem_filter.mp he).2⟩
    · exact Or.inr hempty
  have he := hbound N hN S d k hcard hK L hL Q hQ hQside ρ mass B δ hd J i h hh hhbound
    a p v ha hap hp hu ht hLu hv distance X Y hX hY hXa hYa hsep axis q bad hbad hparents hlabels
  dsimp only
  rw [graphRetainedIndices,graph_sum_minus_retained]
  exact he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceKernelSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem measurable_sourceDistanceKernel (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (fun z : ℝ × (Plane × Plane) => sourceDistanceKernel ψ b₁ b₂ z.1 z.2.1 z.2.2) := by
  have hf : Measurable (fun z : (ℝ × (Plane × Plane)) × UnitCircle =>
      sourcePlaneWave z.1.1 z.2 (z.1.2.1-z.1.2.2) *
        (ψ z.2 * b₁ z.1.2.1 z.2 * conj (b₂ z.1.2.2 z.2))) := by
    apply Measurable.mul
    · unfold sourcePlaneWave
      fun_prop
    · exact (((hψ.comp measurable_snd).mul
        (h₁.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))).mul
        (Complex.continuous_conj.measurable.comp
          (h₂.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable
theorem sourceDistanceKernel_norm_le (ψ : UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) {P B₁ B₂ : ℝ}
    (hP : 0 ≤ P) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) (x y : Plane) :
    ‖sourceDistanceKernel ψ b₁ b₂ r x y‖ ≤ P*B₁*B₂*sourceArcLength.real univ :=
  norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun dir =>
    distance_integrand_norm_le ψ b₁ b₂ hP hB₁ hB₂ hp hb₁ hb₂ r dir x y))
theorem DyadicSquare.pair_integral_split_occupied
    (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    (F : Plane → Plane → ℂ) (hF : Measurable (fun z : Plane × Plane => F z.1 z.2))
    (C : ℝ) (hC : ∀ x y, ‖F x y‖ ≤ C) :
    (∫ x in P.carrier, ∫ y in Q.carrier, F x y ∂ν ∂ρ) =
      ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
        ∫ x in (P.descendant A).carrier, ∫ y in (Q.descendant B).carrier, F x y ∂ν ∂ρ := by
  have hi (X Y : Set Plane) : Integrable (fun z : Plane × Plane => F z.1 z.2)
      ((ρ.restrict X).prod (ν.restrict Y)) :=
    (integrable_const C).mono hF.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => (hC z.1 z.2).trans (le_abs_self C)))
  have hy (x : Plane) : IntegrableOn (F x) Q.carrier ν :=
    (integrable_const C).mono
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => (hC x y).trans (le_abs_self C)))
  rw [P.integral_split_occupied hP ρ n _ (hi _ _).integral_prod_left]
  apply Finset.sum_congr rfl
  intro A _
  simp_rw [Q.integral_split_occupied hQ ν m _ (hy _)]
  apply integral_finsetSum
  intro B _
  exact (hi _ _).integral_prod_left
theorem sourceDistanceF_split (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier Ma₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Q.carrier Ma₂ b₂ z.1 z.2) r =
      ((Mp₁/Ma₁)*(Mp₂/Ma₂)) •
        ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
          sourceDistanceF ψ
            (fun z => sourceAngularTransform ρ (P.descendant A).carrier Mp₁ b₁ z.1 z.2)
            (fun z => sourceAngularTransform ν (Q.descendant B).carrier Mp₂ b₂ z.1 z.2) r := by
  simp_rw [sourceDistanceF_endpoint_integral ρ ν _ _ _ _ ψ b₁ b₂ hψ h₁ h₂ hW hB₁ hB₂ hw hb₁ hb₂]
  rw [P.pair_integral_split_occupied Q hP hQ ρ ν n m _
    ((measurable_sourceDistanceKernel ψ b₁ b₂ hψ h₁ h₂).comp (measurable_const.prodMk measurable_id))
    (W*B₁*B₂*sourceArcLength.real univ)
    (sourceDistanceKernel_norm_le ψ b₁ b₂ hW hB₁ hB₂ hw hb₁ hb₂ r)]
  simp only [← Finset.smul_sum, smul_smul]
  congr 1
  field_simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceFormRemoval
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem integrable_distanceFormIntegrand (ψ U V : UnitCircle → ℂ)
    (hψ : Measurable ψ) (hU : Measurable U) (hV : Measurable V)
    {P B C : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hb : ∀ dir, ‖U dir‖ ≤ B)
    (hc : ∀ dir, ‖V dir‖ ≤ C) :
    Integrable (fun dir => ψ dir * U dir * conj (V dir)) sourceArcLength := by
  apply (integrable_const (P*B*C)).mono
  · exact ((hψ.mul hU).mul (Complex.continuous_conj.measurable.comp hV)).aestronglyMeasurable
  · filter_upwards with dir
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact (mul_le_mul (mul_le_mul (hp dir) (hb dir) (norm_nonneg _) hP)
      (hc dir) (norm_nonneg _) (mul_nonneg hP hB)).trans (le_abs_self _)
theorem sourceDistanceF_retained_add_discarded (ψ χ : UnitCircle → ℂ)
    (U V : ℝ × UnitCircle → ℂ) (r : ℝ)
    (hψ : Measurable ψ) (hχ : Measurable χ)
    (hU : Measurable (fun dir => U (r,dir))) (hV : Measurable (fun dir => V (r,dir)))
    {P B C : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hp : ∀ dir, ‖ψ dir‖ ≤ P) (hχb : ∀ dir, ‖χ dir‖ ≤ 1)
    (hb : ∀ dir, ‖U (r,dir)‖ ≤ B) (hc : ∀ dir, ‖V (r,dir)‖ ≤ C) :
    sourceDistanceF ψ U V r =
      sourceDistanceF (fun dir => ψ dir*(1-χ dir)) U V r +
        sourceDistanceF (fun dir => ψ dir*χ dir) U V r := by
  have hfull := integrable_distanceFormIntegrand ψ _ _ hψ hU hV hP hB hp hb hc
  have hdisc := integrable_distanceFormIntegrand (fun dir => ψ dir*χ dir) _ _
    (hψ.mul hχ) hU hV hP hB
    (fun dir => by
      rw [norm_mul]
      exact (mul_le_mul (hp dir) (hχb dir) (norm_nonneg _) hP).trans_eq (mul_one P)) hb hc
  have he : (fun dir => ψ dir*(1-χ dir)*U (r,dir)*conj (V (r,dir))) =
      fun dir => ψ dir*U (r,dir)*conj (V (r,dir)) -
        (ψ dir*χ dir)*U (r,dir)*conj (V (r,dir)) := by funext dir; ring
  unfold sourceDistanceF
  rw [he, integral_sub hfull hdisc, sub_add_cancel]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CellwiseDistanceForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceCellwiseDistanceF (P Q : DyadicSquare)
    (ρ ν : Measure Plane) (n m : ℕ) (M₁ M₂ : ℝ)
    (ψ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (r : ℝ) : ℂ :=
  ∑ A ∈ occupiedAnchorPaths P ρ n, ∑ B ∈ occupiedAnchorPaths Q ν m,
    sourceDistanceF (ψ A B)
      (fun z => sourceAngularTransform ρ (P.descendant A).carrier M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν (Q.descendant B).carrier M₂ b₂ z.1 z.2) r
theorem measurable_sourceCellwiseDistanceF (P Q : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n m : ℕ) (M₁ M₂ : ℝ) (ψ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : ∀ A B, Measurable (ψ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ ψ b₁ b₂) := by
  unfold sourceCellwiseDistanceF
  apply Finset.measurable_sum
  intro A _
  apply Finset.measurable_sum
  intro B _
  exact measurable_sourceDistanceF _ _ _ (hψ A B)
    (measurable_sourceAngularTransform ρ _ M₁ b₁ h₁)
    (measurable_sourceAngularTransform ν _ M₂ b₂ h₂)
theorem sourceCellwiseDistanceF_constant (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun _ _ => ψ) b₁ b₂ r =
      sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier M₁ b₁ z.1 z.2)
        (fun z => sourceAngularTransform ν Q.carrier M₂ b₂ z.1 z.2) r := by
  have hh := sourceDistanceF_split P Q hP hQ ρ ν n m M₁ M₂ M₁ M₂ hM₁.ne' hM₂.ne'
    ψ b₁ b₂ hψ h₁ h₂ hW hB₁ hB₂ hw hb₁ hb₂ r
  simpa only [sourceCellwiseDistanceF, div_self hM₁.ne', div_self hM₂.ne', one_mul, one_smul] using hh.symm
theorem sourceCellwiseDistanceF_kernel_bound (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : CellPath → CellPath → UnitCircle → ℂ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hψ : ∀ A B, Measurable (ψ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ ε : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ A B dir, ‖ψ A B dir‖ ≤ W) (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁)
    (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ)
    (he : ∀ A ∈ occupiedAnchorPaths P ρ n, ∀ B ∈ occupiedAnchorPaths Q ν m,
      ∀ x ∈ (P.descendant A).carrier, ∀ y ∈ (Q.descendant B).carrier,
      ‖sourceDistanceKernel (ψ A B) b₁ b₂ r x y‖ ≤ ε) :
    ‖sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ ψ b₁ b₂ r‖ ≤
      ε*((ρ P.carrier).toReal/M₁)*((ν Q.carrier).toReal/M₂) := by
  unfold sourceCellwiseDistanceF
  simp_rw [sourceDistanceF_endpoint_integral ρ ν _ _ _ _ _ b₁ b₂ (hψ _ _) h₁ h₂
    hW hB₁ hB₂ (hw _ _) hb₁ hb₂]
  exact occupied_pair_error_sum_le P Q hP hQ ρ ν n m hM₁ hM₂ _ he
theorem sourceCellwiseDistanceF_partition (P Q : DyadicSquare) (hP : 0 < P.side) (hQ : 0 < Q.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n m : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (ψ : UnitCircle → ℂ) (χ : CellPath → CellPath → UnitCircle → ℂ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (hψ : Measurable ψ) (hχ : ∀ A B, Measurable (χ A B))
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {W B₁ B₂ : ℝ} (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ dir, ‖ψ dir‖ ≤ W) (hc : ∀ A B dir, ‖χ A B dir‖ ≤ 1)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceDistanceF ψ (fun z => sourceAngularTransform ρ P.carrier M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Q.carrier M₂ b₂ z.1 z.2) r =
      sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun A B dir => ψ dir*(1-χ A B dir)) b₁ b₂ r +
      sourceCellwiseDistanceF P Q ρ ν n m M₁ M₂ (fun A B dir => ψ dir*χ A B dir) b₁ b₂ r := by
  rw [← sourceCellwiseDistanceF_constant P Q hP hQ ρ ν n m hM₁ hM₂ ψ b₁ b₂ hψ h₁ h₂
    hW hB₁ hB₂ hw hb₁ hb₂ r]
  unfold sourceCellwiseDistanceF
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B _
  exact sourceDistanceF_retained_add_discarded ψ (χ A B) _ _ r hψ (hχ A B)
    ((measurable_sourceAngularTransform ρ _ M₁ b₁ h₁).comp (measurable_const.prodMk measurable_id))
    ((measurable_sourceAngularTransform ν _ M₂ b₂ h₂).comp (measurable_const.prodMk measurable_id))
    hW (by positivity) hw (hc A B)
    (sourceAngularTransform_norm_le ρ _ M₁ hM₁ b₁ B₁ (fun x _ => hb₁ x) r)
    (sourceAngularTransform_norm_le ν _ M₂ hM₂ b₂ B₂ (fun y _ => hb₂ y) r)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedBinPartition
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open Set
open scoped ContDiff
theorem rotatedBinSelection_complement {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) (axis : ℝ) (dir : UnitCircle) :
    rotatedBinSelection n (Finset.range n \ S) axis dir =
      1-rotatedBinSelection n S axis dir := by
  simp only [rotatedBinSelection, Finset.sum_sdiff_eq_sub hS, circleAngularBin_partition hn,
    Complex.ofReal_sub, Complex.ofReal_one]
theorem inactive_rotated_complement (n : ℕ) (hn : 0 < n) (e : UnitCircle)
    (radius axis : ℝ) (dir : UnitCircle) :
    rotatedBinSelection n (Finset.range n \ inactiveAngularLabels n e radius) axis dir =
      1-rotatedBinSelection n (inactiveAngularLabels n e radius) axis dir :=
  rotatedBinSelection_complement hn _ (Finset.filter_subset _ _) axis dir
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentCellGeometry
section
namespace OAI
namespace PlanarFalconer
open Set
public noncomputable def sourceCenteredCellDirection (X Y P Q : DyadicSquare) : UnitCircle :=
  sourceCircleRotate (-sourceParentAxis X Y) (sourceRadialUnit Q.center P.center)
theorem uniform_parent_cell_geometry {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p : ℝ, ∀ X Y P Q : DyadicSquare,
    0 < X.side → 0 < Y.side → 0 < P.side → 0 < Q.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    P.side ≤ (2:ℝ)^(-p) → Q.side ≤ (2:ℝ)^(-p) →
    P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, ∃ φ : ℝ,
      |φ| ≤ 1/20 ∧
      dist (sourceUnitDirection φ) (sourceCenteredCellDirection X Y P Q) ≤
        graphUncappedAngularScale N sig (p-a) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis X Y) := by
  obtain ⟨N₀, hN₀⟩ := dyadic_direction_within_graph_scale (c := 96) (s := 1)
    hsig (by norm_num) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hN a p X Y P Q hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi x hx y hy
  obtain ⟨φ,hφ,he,hΔ⟩ := strong_separation_parent_angle X Y hX hY hXa hYa hlo (hPX hx) (hQY hy)
  have hd := dyadic_strong_separation_endpoints X Y hX hY hXa hYa hlo hhi (hPX hx) (hQY hy)
  have hcent := dyadic_strong_separation_endpoints X Y hX hY hXa hYa hlo hhi
    (hPX (P.center_mem hP)) (hQY (Q.center_mem hQ))
  have hc : P.center ≠ Q.center := dist_pos.mp
    ((by positivity : 0 < 96*(2:ℝ)^(-a)).trans_le hcent.1)
  have hmove := hN₀ N hN a p Q P hQ hP
    (by simpa only [one_mul] using hQp) (by simpa only [one_mul] using hPp)
    y hy x hx (by simpa only [dist_comm] using hd.1) hc
  refine ⟨φ,hφ,?_,hΔ⟩
  rw [he, sourceCenteredCellDirection, sourceCircleRotate_dist]
  exact hmove
theorem uniform_parent_cell_geometry_frequency {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p v : ℝ, ∀ X Y P Q : DyadicSquare,
    0 < X.side → 0 < Y.side → 0 < P.side → 0 < Q.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    P.side ≤ (2:ℝ)^(-p) → Q.side ≤ (2:ℝ)^(-p) →
    P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
    ∀ r : ℝ, Ψ (r/(2:ℝ)^v) ≠ 0 →
    ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, ∃ φ : ℝ,
      |φ| ≤ 1/20 ∧
      dist (sourceUnitDirection φ) (sourceCenteredCellDirection X Y P Q) ≤
        graphUncappedAngularScale N sig (p-a) ∧
      x-y = ‖x-y‖ • sourceDirection (φ+sourceParentAxis X Y) ∧
      24*(2:ℝ)^((p-a)+(v-p)) ≤ r*‖x-y‖ ∧
      r*‖x-y‖ ≤ 8016*(2:ℝ)^(v-a) := by
  obtain ⟨N₀,hN₀⟩ := uniform_parent_cell_geometry hsig
  refine ⟨N₀,?_⟩
  intro N hN a p v X Y P Q hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi Ψ hΨ r hr x hx y hy
  obtain ⟨φ,hφ,he,hΔ⟩ := hN₀ N hN a p X Y P Q hX hY hP hQ hXa hYa hPp hQp
    hPX hQY hlo hhi x hx y hy
  have hf := source_strong_separation_frequency X Y hX hY a v hXa hYa hlo hhi Ψ hΨ
    (hPX hx) (hQY hy) hr
  refine ⟨φ,hφ,he,hΔ,?_,hf.2.2.2⟩
  simpa only [show p-a+(v-p) = v-a by ring] using hf.2.2.1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentBinSelection
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentInactiveSelection (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) : UnitCircle → ℂ :=
  rotatedBinSelection (angularBinCount (graphUncappedAngularScale N sig t))
    (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceCenteredCellDirection X Y (X.descendant A) (Y.descendant B))
      (3*graphUncappedAngularScale N sig t)) (sourceParentAxis X Y)
theorem sourceParentInactiveSelection_measurable (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) :
    Measurable (sourceParentInactiveSelection N sig t X Y A B) :=
  measurable_rotatedBinSelection _ _ _
theorem sourceParentInactiveSelection_norm_le (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) (dir : UnitCircle) :
    ‖sourceParentInactiveSelection N sig t X Y A B dir‖ ≤ 1 :=
  rotatedBinSelection_norm_le _ _ _ _
theorem DyadicSquare.descendant_side_at_depth (X : DyadicSquare) {a : ℝ}
    (hX : X.side ≤ (2:ℝ)^(-a)) {A : CellPath} {n : ℕ} (hA : A.length = n) :
    (X.descendant A).side ≤ (2:ℝ)^(-(a+n)) := by
  rw [X.descendant_side, hA]
  calc
    _ ≤ (2:ℝ)^(-a)/(2:ℝ)^n := div_le_div_of_nonneg_right hX (by positivity)
    _ = _ := by
      rw [show -(a+(n:ℝ)) = -a-(n:ℝ) by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
        Real.rpow_natCast]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ParentRetainedEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentDistanceF (X Y : DyadicSquare) (ρ ν : Measure Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceDistanceF (sourceConeCircle (sourceParentAxis X Y))
    (fun z => sourceAngularTransform ρ X.carrier M₁ b₁ z.1 z.2)
    (fun z => sourceAngularTransform ν Y.carrier M₂ b₂ z.1 z.2)
public noncomputable def sourceParentDiscardedF (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) (n : ℕ)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂
    (fun A B dir => sourceConeCircle (sourceParentAxis X Y) dir *
      sourceParentInactiveSelection N sig t X Y A B dir) b₁ b₂
public noncomputable def sourceParentRetainedF (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) (n : ℕ)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ → ℂ :=
  sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂
    (fun A B dir => sourceConeCircle (sourceParentAxis X Y) dir *
      (1-sourceParentInactiveSelection N sig t X Y A B dir)) b₁ b₂
theorem sourceAngularShellMeasure_ae_nonzero (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) :
    ∀ᵐ r ∂sourceAngularShellMeasure v Ψ, Ψ (r/(2:ℝ)^v) ≠ 0 := by
  unfold sourceAngularShellMeasure
  apply (ae_withDensity_iff (by fun_prop)).mpr
  filter_upwards with r hr
  intro hz
  apply hr
  simp only [hz, zero_div, ENNReal.ofReal_zero]
theorem sourceParentF_partition (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂ r =
      sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r +
      sourceParentDiscardedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r :=
  sourceCellwiseDistanceF_partition X Y hX hY ρ ν n n hM₁ hM₂ _ _ b₁ b₂
    (measurable_sourceConeCircle _) (sourceParentInactiveSelection_measurable _ _ _ _ _)
    h₁ h₂ (by norm_num) hB₁ hB₂ (sourceConeCircle_norm_le _)
    (sourceParentInactiveSelection_norm_le _ _ _ _ _) hb₁ hb₂ r
theorem sourceParentRetainedF_measurable (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (n : ℕ) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂) :=
  measurable_sourceCellwiseDistanceF X Y ρ ν n n M₁ M₂ _ _ _
    (fun A B => (measurable_sourceConeCircle _).mul
      (measurable_const.sub (sourceParentInactiveSelection_measurable _ _ _ _ _ A B))) h₁ h₂
theorem sourceParentDistanceF_measurable (X Y : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) :
    Measurable (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) :=
  measurable_sourceDistanceF _ _ _ (measurable_sourceConeCircle _)
    (measurable_sourceAngularTransform ρ _ _ b₁ h₁)
    (measurable_sourceAngularTransform ν _ _ b₂ h₂)
theorem parent_retained_energy_error_le (N : ℕ) (sig t a v : ℝ)
    (X Y : DyadicSquare) (hX : 0 < X.side) (hY : 0 < Y.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) {W : ℝ} (hW : 0 ≤ W)
    (hΨW : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hfull : ∀ r, ‖sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂ r‖ ≤ C)
    (he : ∀ r, Ψ (r/(2:ℝ)^v) ≠ 0 →
      ‖sourceParentDiscardedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r‖ ≤ ε) :
    |sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) -
      sourceRadialSquareEnergy a v Ψ (sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂)| ≤
      (2:ℝ)^(2*(v-a)) * (2*C*ε+ε^2) * (4*W) := by
  rw [abs_sub_comm]
  apply sourceRadialSquareEnergy_error_le a v Ψ hW hΨW hs _ _
    (sourceParentRetainedF_measurable N sig t X Y ρ ν n M₁ M₂ b₁ b₂ h₁ h₂)
    (sourceParentDistanceF_measurable X Y ρ ν M₁ M₂ b₁ b₂ h₁ h₂) hC hε
    (Filter.Eventually.of_forall hfull)
  filter_upwards [sourceAngularShellMeasure_ae_nonzero v Ψ hΨ] with r hr
  rw [sourceParentF_partition N sig t X Y hX hY ρ ν n hM₁ hM₂ b₁ b₂ h₁ h₂ hB₁ hB₂ hb₁ hb₂,
    sub_add_cancel_left, norm_neg]
  exact he r hr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SelectedDistanceAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def distanceBinIntegrand (ρ ν : Measure Plane) (X Y : Set Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (axis : ℝ) (n j : ℕ)
    (z : ℝ × UnitCircle) : ℂ :=
  (sourceConeCircle axis z.2 * rotatedBinSelection n {j} axis z.2) *
    sourceAngularTransform ρ X M₁ b₁ z.1 z.2 *
      conj (sourceAngularTransform ν Y M₂ b₂ z.1 z.2)
theorem distanceBinIntegrand_measurable (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2)) (axis : ℝ) (n j : ℕ) :
    Measurable (distanceBinIntegrand ρ ν X Y M₁ M₂ b₁ b₂ axis n j) := by
  exact (((measurable_sourceConeCircle axis).comp measurable_snd |>.mul
    ((measurable_rotatedBinSelection n {j} axis).comp measurable_snd)).mul
    (measurable_sourceAngularTransform ρ X M₁ b₁ h₁)).mul
    (Complex.continuous_conj.measurable.comp (measurable_sourceAngularTransform ν Y M₂ b₂ h₂))
theorem distanceBinIntegrand_bound (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ) {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (axis : ℝ) (n j : ℕ) (z : ℝ × UnitCircle) :
    ‖distanceBinIntegrand ρ ν X Y M₁ M₂ b₁ b₂ axis n j z‖ ≤
      (B₁*(ρ X).toReal/M₁)*(B₂*(ν Y).toReal/M₂) := by
  have hw : ‖sourceConeCircle axis z.2 * rotatedBinSelection n {j} axis z.2‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (sourceConeCircle_norm_le axis z.2)
      (rotatedBinSelection_norm_le n {j} axis z.2) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [distanceBinIntegrand, norm_mul, norm_mul, Complex.norm_conj]
  exact (mul_le_mul (mul_le_mul hw (sourceAngularTransform_norm_le ρ X M₁ hM₁ b₁ B₁
    (fun x _ => hb₁ x) z.1 z.2) (norm_nonneg _) (by norm_num))
    (sourceAngularTransform_norm_le ν Y M₂ hM₂ b₂ B₂ (fun y _ => hb₂ y) z.1 z.2)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem sourceDistanceF_selected_bins (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X Y : Set Plane) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (axis : ℝ) (n : ℕ) (S : Finset ℕ) (r : ℝ) :
    sourceDistanceF (fun dir => sourceConeCircle axis dir * rotatedBinSelection n S axis dir)
      (fun z => sourceAngularTransform ρ X M₁ b₁ z.1 z.2)
      (fun z => sourceAngularTransform ν Y M₂ b₂ z.1 z.2) r =
      ∑ j ∈ S, ∫ u, distanceBinIntegrand ρ ν X Y M₁ M₂ b₁ b₂ axis n j (r,u) ∂sourceArcLength := by
  have he (u : UnitCircle) :
      sourceConeCircle axis u * rotatedBinSelection n S axis u * sourceAngularTransform ρ X M₁ b₁ r u *
        conj (sourceAngularTransform ν Y M₂ b₂ r u) =
      ∑ j ∈ S, distanceBinIntegrand ρ ν X Y M₁ M₂ b₁ b₂ axis n j (r,u) := by
    simp only [distanceBinIntegrand, rotatedBinSelection, Finset.sum_singleton, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul]
  simp only [sourceDistanceF, he]
  apply integral_finsetSum
  intro j _
  exact Integrable.of_bound
    ((distanceBinIntegrand_measurable ρ ν X Y M₁ M₂ b₁ b₂ h₁ h₂ axis n j).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Filter.Eventually.of_forall (fun u => distanceBinIntegrand_bound ρ ν X Y hM₁ hM₂ b₁ b₂
      hB₁ hB₂ hb₁ hb₂ axis n j (r,u)))
public noncomputable def sourceParentActiveLabels (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) : Finset ℕ :=
  Finset.range (angularBinCount (graphUncappedAngularScale N sig t)) \
    inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceCenteredCellDirection X Y (X.descendant A) (Y.descendant B))
      (3*graphUncappedAngularScale N sig t)
theorem sourceParentRetainedSelection_eq_bins (N : ℕ) (sig t : ℝ)
    (X Y : DyadicSquare) (A B : CellPath) (dir : UnitCircle) :
    1-sourceParentInactiveSelection N sig t X Y A B dir =
      rotatedBinSelection (angularBinCount (graphUncappedAngularScale N sig t))
        (sourceParentActiveLabels N sig t X Y A B) (sourceParentAxis X Y) dir := by
  exact (inactive_rotated_complement _ (angularBinCount_pos (by unfold graphUncappedAngularScale; positivity))
    _ _ _ _).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DistanceGraphCross
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem distanceBinIntegrand_cross (ρ ν : Measure Plane) (X Y X' Y' : Set Plane)
    (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (axis : ℝ) (n j k : ℕ)
    (r : ℝ) (u w : UnitCircle) :
    distanceBinIntegrand ρ ν X Y M₁ M₂ b₁ b₂ axis n j (r,u) *
      conj (distanceBinIntegrand ρ ν X' Y' M₁ M₂ b₁ b₂ axis n k (r,w)) =
    sourceGraphFourTransform ![ρ,ν,ν,ρ] ![X,Y,Y',X'] ![M₁,M₂,M₂,M₁] ![b₁,b₂,b₂,b₁]
      (graphSourceWeight true true axis n j k) r u w := by
  simp only [sourceGraphFourTransform,graphSourceWeight,↓reduceIte,graphRotatedDistanceWeight_eq,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,distanceBinIntegrand,map_mul,starRingEnd_self_apply]
  ring
theorem graphOriginalTerm_profile_normalization
    (ρ : Fin 4 → Measure Plane) (X : Fin 4 → Set Plane) (Mp Ma : Fin 4 → ℝ)
    (hM : ∀ i, Mp i ≠ 0) (b : Fin 4 → Plane → UnitCircle → ℂ)
    (distance plus : Bool) (axis δ v : ℝ) (j k : ℕ) (Ψ : ℝ → ℝ) :
    graphOriginalTerm ρ X Ma b distance plus axis δ v j k Ψ =
      ((Mp 0/Ma 0)*(Mp 1/Ma 1)*(Mp 2/Ma 2)*(Mp 3/Ma 3)) •
        graphOriginalTerm ρ X Mp b distance plus axis δ v j k Ψ := by
  unfold graphOriginalTerm
  simp_rw [sourceGraphFourTransform_profile_normalization ρ X Mp Ma hM b,
    smul_comm (Ψ _) ((Mp 0/Ma 0)*(Mp 1/Ma 1)*(Mp 2/Ma 2)*(Mp 3/Ma 3)), integral_smul]
  exact smul_comm _ _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentBinFamily
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public abbrev ParentDistanceBinLabel := Σ _ : CellPath × CellPath, ℕ
public noncomputable def sourceParentBinLabels (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n : ℕ) : Finset ParentDistanceBinLabel :=
  ((occupiedAnchorPaths X ρ n) ×ˢ (occupiedAnchorPaths Y ν n)).sigma
    (fun AB => sourceParentActiveLabels N sig t X Y AB.1 AB.2)
public noncomputable def sourceParentBinIntegrand (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (e : ParentDistanceBinLabel) : ℝ × UnitCircle → ℂ :=
  distanceBinIntegrand ρ ν (X.descendant e.1.1).carrier (Y.descendant e.1.2).carrier
    M₁ M₂ b₁ b₂ (sourceParentAxis X Y) (angularBinCount (graphUncappedAngularScale N sig t)) e.2
theorem sourceParentRetainedF_bin_sum (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂) (r : ℝ) :
    sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂ r =
      ∑ e ∈ sourceParentBinLabels N sig t X Y ρ ν n,
        ∫ u, sourceParentBinIntegrand N sig t X Y ρ ν M₁ M₂ b₁ b₂ e (r,u) ∂sourceArcLength := by
  simp only [sourceParentRetainedF,sourceCellwiseDistanceF,sourceParentRetainedSelection_eq_bins,
    sourceParentBinLabels,Finset.sum_sigma,Finset.sum_product,sourceParentBinIntegrand]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  exact sourceDistanceF_selected_bins ρ ν _ _ hM₁ hM₂ b₁ b₂ h₁ h₂ hB₁ hB₂ hb₁ hb₂ _ _ _ r
theorem sourceParentBinLabels_spec {N n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {e : ParentDistanceBinLabel}
    (he : e ∈ sourceParentBinLabels N sig t X Y ρ ν n) :
    e.1.1 ∈ occupiedAnchorPaths X ρ n ∧ e.1.2 ∈ occupiedAnchorPaths Y ν n ∧
      e.2 ∈ sourceParentActiveLabels N sig t X Y e.1.1 e.1.2 := by
  rcases Finset.mem_sigma.mp he with ⟨hpaths, hbin⟩
  exact ⟨(Finset.mem_product.mp hpaths).1, (Finset.mem_product.mp hpaths).2, hbin⟩
theorem sourceParentBinLabels_length {N n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {e : ParentDistanceBinLabel}
    (he : e ∈ sourceParentBinLabels N sig t X Y ρ ν n) :
    e.1.1.length = n ∧ e.1.2.length = n := by
  obtain ⟨hA,hB,_⟩ := sourceParentBinLabels_spec he
  exact ⟨(mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hA).1,
    (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hB).1⟩
theorem sourceParentBinLabels_bin_lt {N n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {e : ParentDistanceBinLabel}
    (he : e ∈ sourceParentBinLabels N sig t X Y ρ ν n) :
    e.2 < angularBinCount (graphUncappedAngularScale N sig t) :=
  Finset.mem_range.mp (Finset.mem_sdiff.mp (sourceParentBinLabels_spec he).2.2).1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ParentGraphEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceParentGraphTerm (N : ℕ) (sig t v : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel) : ℂ :=
  graphOriginalTerm ![ρ,ν,ν,ρ]
    ![(X.descendant e.1.1).carrier,(Y.descendant e.1.2).carrier,
      (Y.descendant f.1.2).carrier,(X.descendant f.1.1).carrier]
    ![M₁,M₂,M₂,M₁] ![b₁,b₂,b₂,b₁] true true (sourceParentAxis X Y)
    (graphUncappedAngularScale N sig t) v e.2 f.2 Ψ
theorem sourceParentRetainedEnergy_graph_sum (N : ℕ) (sig t a v : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W) :
    (sourceRadialSquareEnergy a v Ψ (sourceParentRetainedF N sig t X Y ρ ν n M₁ M₂ b₁ b₂) : ℂ) =
      ((2:ℝ)^(2*(v-a))) •
        ∑ e ∈ sourceParentBinLabels N sig t X Y ρ ν n,
        ∑ f ∈ sourceParentBinLabels N sig t X Y ρ ν n,
          sourceParentGraphTerm N sig t v X Y ρ ν M₁ M₂ b₁ b₂ Ψ e f := by
  let S := sourceParentBinLabels N sig t X Y ρ ν n
  let F := sourceParentBinIntegrand N sig t X Y ρ ν M₁ M₂ b₁ b₂
  let C := fun e : ParentDistanceBinLabel =>
    (B₁*(ρ (X.descendant e.1.1).carrier).toReal/M₁)*
      (B₂*(ν (Y.descendant e.1.2).carrier).toReal/M₂)
  have hFm : ∀ e ∈ S, Measurable (F e) := fun e _ =>
    distanceBinIntegrand_measurable ρ ν _ _ M₁ M₂ b₁ b₂ h₁ h₂ _ _ _
  have hCb : ∀ e ∈ S, ∀ p, ‖F e p‖ ≤ C e := fun e _ p =>
    distanceBinIntegrand_bound ρ ν _ _ hM₁ hM₂ b₁ b₂ hB₁ hB₂ hb₁ hb₂ _ _ _ p
  have hh := finite_angular_square_radial S F hFm C (fun e _ => by dsimp [C]; positivity)
    hCb hΨ hs hW hw (by positivity : 0 < (2:ℝ)^v)
  rw [sourceRadialSquareEnergy_complex a v hΨ hpos (fun t ht => by
    by_contra hn
    have := (hs t hn).1
    linarith)]
  simp_rw [sourceParentRetainedF_bin_sum N sig t X Y ρ ν n hM₁ hM₂ b₁ b₂ h₁ h₂ hB₁ hB₂ hb₁ hb₂]
  change ((2:ℝ)^(2*(v-a))) • (((2:ℝ)^v)⁻¹ •
    (∫ r : ℝ, Ψ (r/(2:ℝ)^v) • ((‖∑ e ∈ S, ∫ u, F e (r,u) ∂sourceArcLength‖^2 : ℝ) : ℂ))) = _
  rw [hh]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  simp only [F, sourceParentBinIntegrand, distanceBinIntegrand_cross, sourceParentGraphTerm, graphOriginalTerm]
theorem sourceParentGraphTerm_profile_ratios (N : ℕ) (sig t v : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hp₁ : Mp₁ ≠ 0) (hp₂ : Mp₂ ≠ 0)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel) :
    sourceParentGraphTerm N sig t v X Y ρ ν Ma₁ Ma₂ b₁ b₂ Ψ e f =
      ((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) • sourceParentGraphTerm N sig t v X Y ρ ν Mp₁ Mp₂ b₁ b₂ Ψ e f := by
  unfold sourceParentGraphTerm
  rw [graphOriginalTerm_profile_normalization _ _ ![Mp₁,Mp₂,Mp₂,Mp₁] ![Ma₁,Ma₂,Ma₂,Ma₁]
    (by intro index; fin_cases index <;> first | exact hp₁ | exact hp₂)]
  congr 1
  change (Mp₁/Ma₁)*(Mp₂/Ma₂)*(Mp₂/Ma₂)*(Mp₁/Ma₁) = (Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ParentGraphIndices
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def sourceParentGraphIndex (A B : CellPath) (ef : ParentDistanceBinLabel × ParentDistanceBinLabel) :
    GraphNonedgeIndex :=
  (((A++ef.1.1.1,B++ef.1.1.2),(B++ef.2.1.2,A++ef.2.1.1)),((ef.1.2,ef.2.2),true))
theorem sourceParentGraphIndex_injective (A B : CellPath) : Function.Injective (sourceParentGraphIndex A B) := by
  classical
  rintro ⟨⟨⟨P,Q⟩,j⟩,⟨⟨P',Q'⟩,k⟩⟩ ⟨⟨⟨S,T⟩,l⟩,⟨⟨S',T'⟩,m⟩⟩ h
  simp only [sourceParentGraphIndex,Prod.mk.injEq,List.append_cancel_left_eq] at h
  obtain ⟨⟨⟨hP,hQ⟩,⟨hQ',hP'⟩⟩,⟨⟨hj,hk⟩,_⟩⟩ := h
  subst S; subst T; subst S'; subst T'; subst l; subst m
  rfl
public noncomputable def sourceParentGraphIndices (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n : ℕ) (A B : CellPath) : Finset GraphNonedgeIndex := by
  classical
  exact ((sourceParentBinLabels N sig t X Y ρ ν n) ×ˢ
    (sourceParentBinLabels N sig t X Y ρ ν n)).image (sourceParentGraphIndex A B)
theorem sourceParentGraphIndex_mem {N a n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {A B : CellPath} (hA : A.length = a) (hB : B.length = a)
    {e f : ParentDistanceBinLabel} (he : e ∈ sourceParentBinLabels N sig t X Y ρ ν n)
    (hf : f ∈ sourceParentBinLabels N sig t X Y ρ ν n) :
    sourceParentGraphIndex A B (e,f) ∈ graphNonedgeIndices (a+n)
      (angularBinCount (graphUncappedAngularScale N sig t)) := by
  classical
  obtain ⟨heP,heQ⟩ := sourceParentBinLabels_length he
  obtain ⟨hfP,hfQ⟩ := sourceParentBinLabels_length hf
  have hej := sourceParentBinLabels_bin_lt he
  have hfj := sourceParentBinLabels_bin_lt hf
  simp [graphNonedgeIndices,graphCellQuadIndices,sourceParentGraphIndex,mem_dyadicPaths,
    List.length_append,hA,hB,heP,heQ,hfP,hfQ,hej,hfj]
theorem sourceParentGraphIndices_subset {N a n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {A B : CellPath} (hA : A.length = a) (hB : B.length = a) :
    sourceParentGraphIndices N sig t X Y ρ ν n A B ⊆ graphNonedgeIndices (a+n)
      (angularBinCount (graphUncappedAngularScale N sig t)) := by
  classical
  intro q hq
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp hq
  exact sourceParentGraphIndex_mem hA hB (Finset.mem_product.mp hef).1 (Finset.mem_product.mp hef).2
theorem sourceParentGraphIndex_cells (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (e f : ParentDistanceBinLabel) (l : Fin 4) :
    graphQuadCells ![Q₁,Q₂,Q₂,Q₁] (sourceParentGraphIndex A B (e,f)).1 l =
      ![((Q₁.descendant A).descendant e.1.1),((Q₂.descendant B).descendant e.1.2),
        ((Q₂.descendant B).descendant f.1.2),((Q₁.descendant A).descendant f.1.1)] l := by
  fin_cases l <;> simp [graphQuadCells,graphQuadPath,sourceParentGraphIndex,DyadicSquare.descendant_append]
theorem sourceParentGraphIndices_parent (Q₁ Q₂ : DyadicSquare) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (A B : CellPath) (N n : ℕ) (sig t : ℝ) (ρ ν : Measure Plane)
    {q : GraphNonedgeIndex}
    (hq : q ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    (l : Fin 4) :
    (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] q.1 l).carrier ⊆
      (graphSlotParent true (Q₁.descendant A) (Q₂.descendant B) l).carrier := by
  classical
  obtain ⟨⟨e,f⟩,_,rfl⟩ := Finset.mem_image.mp hq
  rw [sourceParentGraphIndex_cells]
  fin_cases l <;> simp only [graphSlotParent,↓reduceIte] <;>
    apply DyadicSquare.descendant_subset <;>
    first | exact Q₁.descendant_side_pos hQ₁ A | exact Q₂.descendant_side_pos hQ₂ B
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ParentAbsoluteGraphAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceParentGraphTerm_absolute (N : ℕ) (sig t v : ℝ) (Q₁ Q₂ : DyadicSquare)
    (A B : CellPath) (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel) :
    sourceParentGraphTerm N sig t v (Q₁.descendant A) (Q₂.descendant B) ρ ν M₁ M₂ b₁ b₂ Ψ e f =
      let q := sourceParentGraphIndex A B (e,f)
      graphOriginalTerm ![ρ,ν,ν,ρ]
        (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] q.1 l).carrier)
        ![M₁,M₂,M₂,M₁] ![b₁,b₂,b₂,b₁] true q.2.2
        (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B))
        (graphUncappedAngularScale N sig t) v q.2.1.1 q.2.1.2 Ψ := by
  dsimp only
  have hc : (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] (sourceParentGraphIndex A B (e,f)).1 l).carrier) =
      ![((Q₁.descendant A).descendant e.1.1).carrier,((Q₂.descendant B).descendant e.1.2).carrier,
        ((Q₂.descendant B).descendant f.1.2).carrier,((Q₁.descendant A).descendant f.1.1).carrier] := by
    funext l
    rw [sourceParentGraphIndex_cells]
    fin_cases l <;> rfl
  rw [hc]
  rfl
theorem sourceParentGraphSum_absolute (N n : ℕ) (sig t v : ℝ) (Q₁ Q₂ : DyadicSquare)
    (A B : CellPath) (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) :
    (∑ e ∈ sourceParentBinLabels N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n,
      ∑ f ∈ sourceParentBinLabels N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n,
        sourceParentGraphTerm N sig t v (Q₁.descendant A) (Q₂.descendant B) ρ ν M₁ M₂ b₁ b₂ Ψ e f) =
    ∑ q ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B,
      graphOriginalTerm ![ρ,ν,ν,ρ] (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] q.1 l).carrier)
        ![M₁,M₂,M₂,M₁] ![b₁,b₂,b₂,b₁] true q.2.2
        (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B))
        (graphUncappedAngularScale N sig t) v q.2.1.1 q.2.1.2 Ψ := by
  classical
  rw [sourceParentGraphIndices,Finset.sum_image]
  · rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    exact sourceParentGraphTerm_absolute N sig t v Q₁ Q₂ A B ρ ν M₁ M₂ b₁ b₂ Ψ e f
  · exact fun x _ y _ h => sourceParentGraphIndex_injective A B h
theorem sourceParentRetainedEnergy_absolute_graph_sum (N : ℕ) (sig t a v : ℝ)
    (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ)
    {Ma₁ Ma₂ Mp₁ Mp₂ : ℝ} (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : Mp₁ ≠ 0) (hMp₂ : Mp₂ ≠ 0) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, |Ψ t| ≤ W) :
    (sourceRadialSquareEnergy a v Ψ (sourceParentRetainedF N sig t (Q₁.descendant A) (Q₂.descendant B)
      ρ ν n Ma₁ Ma₂ b₁ b₂) : ℂ) =
      ((2:ℝ)^(2*(v-a))) • (((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) •
        ∑ q ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B,
          graphOriginalTerm ![ρ,ν,ν,ρ] (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] q.1 l).carrier)
            ![Mp₁,Mp₂,Mp₂,Mp₁] ![b₁,b₂,b₂,b₁] true q.2.2
            (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B))
            (graphUncappedAngularScale N sig t) v q.2.1.1 q.2.1.2 Ψ) := by
  rw [sourceParentRetainedEnergy_graph_sum N sig t a v _ _ ρ ν n hMa₁ hMa₂ b₁ b₂
    h₁ h₂ hB₁ hB₂ hb₁ hb₂ hΨ hpos hs hW hw]
  simp_rw [sourceParentGraphTerm_profile_ratios N sig t v _ _ ρ ν Ma₁ Ma₂ Mp₁ Mp₂ hMp₁ hMp₂,
    ← Finset.smul_sum]
  rw [sourceParentGraphSum_absolute]
theorem graphProfileCoefficient_distance (N : ℕ) (m₁ m₂ : ℝ → ℝ) (a p : ℝ) :
    graphProfileCoefficient N ![m₁,m₂,m₂,m₁] a p =
      ((((2:ℝ)^N)^(-m₁ p)/((2:ℝ)^N)^(-m₁ a))^2)*
      ((((2:ℝ)^N)^(-m₂ p)/((2:ℝ)^N)^(-m₂ a))^2) := by
  simp only [graphProfileCoefficient,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualDistanceGraphAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public def sourceDistanceSlot (l : Fin 4) : Fin 2 := ![0,1,1,0] l
theorem sourceDistanceSlot_comp {α : Type*} (f : Fin 2 → α) :
    (fun l => f (sourceDistanceSlot l)) = ![f 0,f 1,f 1,f 0] := by
  funext l
  fin_cases l <;> rfl
theorem uniform_actual_retained_distance_graph
    {sig κ c₀ : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ)
    (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) (K : ℕ) (lam T : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) → (∀ l, (Q l).side ≤ 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (J i : ℕ) (h : Fin 2 → Plane → ℂ), (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N → κ*N ≤ (n:ℝ) →
    0 ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let t : ℝ := (a+n:ℕ)-a
    let θ := graphAngularScale N sig t c₀
    let I := sourceParentGraphIndices N sig t X Y (ρ 0) (ρ 1) n A B
    let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) true e.2
      (sourceParentAxis X Y) e.1.1 e.1.2
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ![ρ 0,ρ 1,ρ 1,ρ 0]
      (fun l => (graphQuadCells ![Q 0,Q 1,Q 1,Q 0] e.1 l).carrier)
      ![M 0,M 1,M 1,M 0] ![β 0,β 1,β 1,β 0] true e.2.2 (sourceParentAxis X Y) θ v e.2.1.1 e.2.1.2 Ψ
    ‖(sourceRadialSquareEnergy a v Ψ (sourceParentRetainedF N sig t X Y (ρ 0) (ρ 1) n
        (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1)) : ℂ) -
      ((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N ![mass 0,mass 1,mass 1,mass 0] a (a+n) •
        (∑ e ∈ graphRetainedIndices I N sig (a+n) true ![Q 0,Q 1,Q 1,Q 0] rep, F e))‖ ≤ ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hrem⟩ := uniform_regularized_original_graph_removal hsig K lam T hΨ hs hc hcap
  obtain ⟨N₂,hcaps⟩ := graphAngularScale_cap_inactive hgap hc
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ hQs ρ mass B δ hd J i h hh hhb a n v
    hp hlow hu ht hLu hv A B' hA hB hsep
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let X := (Q 0).descendant A
  let Y := (Q 1).descendant B'
  let t : ℝ := (a+n:ℕ)-a
  have htval : t = n := by dsimp [t]; push_cast; ring
  have hθ := hcaps N ((le_max_right _ _).trans hN) t (by simpa only [htval] using hlow)
  have hX : 0 < X.side := (Q 0).descendant_side_pos (hQ 0) A
  have hY : 0 < Y.side := (Q 1).descendant_side_pos (hQ 1) B'
  have hXs : X.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [X]; rw [DyadicSquare.descendant_side,hA,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 0) (by positivity : (0:ℝ) ≤ 2^a)
  have hYs : Y.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [Y]; rw [DyadicSquare.descendant_side,hB,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 1) (by positivity : (0:ℝ) ≤ 2^a)
  let I := sourceParentGraphIndices N sig t X Y (ρ 0) (ρ 1) n A B'
  have hI : I ⊆ graphNonedgeIndices (a+n) (angularBinCount (graphAngularScale N sig t c₀)) := by
    rw [hθ]
    exact sourceParentGraphIndices_subset hA hB
  have hr := hrem N ((le_max_left _ _).trans hN)
    (fun l => S (sourceDistanceSlot l)) (fun l => d (sourceDistanceSlot l)) (fun l => k (sourceDistanceSlot l))
    (fun l => hcard _) (fun l => hK _) L (fun l => hL _)
    (fun l => Q (sourceDistanceSlot l)) (fun l => hQ _) (fun l => hQs _)
    (fun l => ρ (sourceDistanceSlot l)) (fun l => mass (sourceDistanceSlot l)) B δ (fun l => hd _)
    J i (fun l => h (sourceDistanceSlot l)) (fun l => hh _) (fun l => hhb _)
    a (a+n) v (Nat.cast_nonneg a) (by exact_mod_cast Nat.le_add_right a n) hp
    (by simpa only [Nat.cast_add] using hu) (by simpa only [Nat.cast_add,add_sub_cancel_left] using ht)
    (by simpa only [Nat.cast_add] using hLu) hv true X Y hX hY hXs hYs (fun _ => hsep)
    (sourceParentAxis X Y) I hI (by
      intro e he l
      rw [sourceDistanceSlot_comp]
      exact sourceParentGraphIndices_parent (Q 0) (Q 1) (hQ 0) (hQ 1) A B' N n sig t (ρ 0) (ρ 1) he l)
  dsimp only at hr ⊢
  simp only [sourceDistanceSlot_comp] at hr
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  have he := sourceParentRetainedEnergy_absolute_graph_sum N sig t a v (Q 0) (Q 1) A B'
    (ρ 0) (ρ 1) n (Ma₁ := ((2:ℝ)^N)^(-mass 0 a)) (Ma₂ := ((2:ℝ)^N)^(-mass 1 a))
    (Mp₁ := ((2:ℝ)^N)^(-mass 0 (a+n))) (Mp₂ := ((2:ℝ)^N)^(-mass 1 (a+n)))
    (by positivity) (by positivity) (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K) (hb 0) (hb 1) hΨ.continuous.measurable hpos hs hW hw
  rw [← graphProfileCoefficient_distance] at he
  rw [← hθ] at he
  rw [he]
  have hM4 := sourceDistanceSlot_comp (fun l => ((2:ℝ)^N)^(-mass l (a+n:ℕ)))
  have hβ4 := sourceDistanceSlot_comp β
  rw [hM4,hβ4] at hr
  simpa only [Nat.cast_add,X,Y,I,t,β] using hr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentHFBridge
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def sourceParentHF (a v : ℝ) (Ψ : ℝ → ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) : ℝ≥0∞ :=
  sourceDistanceHF a v Ψ (sourceConeCircle (sourceParentAxis X Y))
    (fun z => sourceAngularTransform ρ X.carrier M₁ b₁ z.1 z.2)
    (fun z => sourceAngularTransform ν Y.carrier M₂ b₂ z.1 z.2)
theorem sourceParentHF_finite_eq (a v : ℝ) (Ψ : ℝ → ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b₁ b₂ : Plane → UnitCircle → ℂ)
    (h₁ : Measurable (fun z : Plane × UnitCircle => b₁ z.1 z.2))
    (h₂ : Measurable (fun z : Plane × UnitCircle => b₂ z.1 z.2))
    {B₁ B₂ W : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hW : 0 ≤ W)
    (hb₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hb₂ : ∀ y dir, ‖b₂ y dir‖ ≤ B₂)
    (hΨW : ∀ t, Ψ t ≤ W) (hs : ∀ t, 4 < t → Ψ t = 0) :
    sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂ ≠ ⊤ ∧
      (sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂).toReal =
        sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂) := by
  let := sourceAngularShellMeasure_finite v Ψ hW hΨW hs
  have hh := sourceDistanceHF_eq_ofReal a v Ψ (sourceConeCircle (sourceParentAxis X Y)) _ _
    (sourceParentDistanceF_measurable X Y ρ ν M₁ M₂ b₁ b₂ h₁ h₂)
    (show 0 ≤ (1*B₁*B₂*sourceArcLength.real univ)*((ρ X.carrier).toReal/M₁)*((ν Y.carrier).toReal/M₂) by positivity)
    (Filter.Eventually.of_forall (sourceDistanceF_norm_le ρ ν X.carrier Y.carrier hM₁ hM₂
      _ b₁ b₂ (by norm_num) hB₁ hB₂ (sourceConeCircle_norm_le _) (fun x _ => hb₁ x) (fun y _ => hb₂ y)))
  change sourceParentHF a v Ψ X Y ρ ν M₁ M₂ b₁ b₂ =
    ENNReal.ofReal (sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ ν M₁ M₂ b₁ b₂)) at hh
  rw [hh]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ?_⟩
  unfold sourceRadialSquareEnergy
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (integral_nonneg (fun _ => sq_nonneg _))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualTransformSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem inheritedCircleSymbol_norm_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (B : ℝ)
    (hh : ∀ x, ‖h x‖ ≤ B) (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K)
    (x : Plane) (ω : UnitCircle) :
    ‖inheritedCircleSymbol S b k Q ρ m N lam sig J i h x ω‖ ≤
      B * symbolDerivativeConstant K^K := by
  unfold inheritedCircleSymbol
  rw [norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left
      (inheritedMaskProduct_zero_bound S b k Q hQ ρ m N lam sig J i (fun _ => x) K hK _)
      ((norm_nonneg (h x)).trans (hh x)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualStationaryExpansion
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem uniform_actual_symbol_derivatives_upto {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 →
    ∀ j ≤ n, ∀ θ : ℝ,
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) θ‖ ≤ C * sourceSymbolScale N sig L^j := by
  choose N₀ h₀ using fun j => uniform_actual_symbol_derivatives hsig K j
  let C : ℝ := ∑ j ∈ Finset.range (n+1), symbolDerivativeConstant (K+j)^(K+j)
  have hCj (j : ℕ) : 0 ≤ symbolDerivativeConstant (K+j)^(K+j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  refine ⟨C,Finset.sum_nonneg (fun j _ => hCj j),(Finset.range (n+1)).sup N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx j hj θ
  have hjmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hNj : N₀ j ≤ N := (Finset.le_sup hjmem).trans hN
  apply (h₀ j N hNj S b k hcard hK L hL Q hQ ρ m lam J i h x hx θ).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sourceSymbolScale_pos _ _ _).le _)
  exact Finset.single_le_sum (fun l _ => hCj l) hjmem
 theorem uniform_actual_localized_stationary_expansion {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 →
    ∀ Λ : ℝ, 0 < Λ →
    let f := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    (Real.pi/(Λ/2))^(1/2:ℝ) *
      (A*sourceSymbolScale N sig L^2*(sourceSymbolScale N sig L^2/Λ)^(n+1)) := by
  obtain ⟨C,hC,N₀,h₀⟩ := uniform_actual_symbol_derivatives_upto hsig K (2*(n+1)+2)
  obtain ⟨A,hA,hbound⟩ := localized_stationary_ratio_remainder n
  refine ⟨A*C,mul_nonneg hA hC,N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx Λ hΛ
  exact hbound (inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x)
    hΛ hC (sourceSymbolScale_one_le N hsig.le L)
    (h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i h x hx)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedScaleNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem rotated_cosine_integral (f : ℝ → ℂ) (Λ φ : ℝ) :
    (∫ x : ℝ, cosineOscillator Λ (x-φ)*f x) =
      ∫ x : ℝ, cosineOscillator Λ x * f (x+φ) := by
  have h := integral_add_right_eq_self (μ := volume) (fun x : ℝ => cosineOscillator Λ (x-φ)*f x) φ
  simpa only [add_sub_cancel_right] using h.symm
theorem angular_nonstationary_rotated_scale {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ η, 0 < η → η ≤ 1 → ∀ φ : ℝ, |φ| ≤ Real.pi →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
    (∀ x ∈ tsupport f, η ≤ |Real.sin (x-φ)|) →
    ∀ {C D Λ : ℝ}, 0 ≤ C → η⁻¹ ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ (x-φ)*f x‖ ≤ A*C*(D/(Λ*η))^n := by
  obtain ⟨A,hA,hbound⟩ := angular_nonstationary_scale_uniform
    (a := a-Real.pi) (b := b+Real.pi) (by have := Real.pi_pos; linarith) n
  refine ⟨A,hA,?_⟩
  intro η hη hη1 φ hφ f hf hs haway C D Λ hC hD hΛ hb
  let g : ℝ → ℂ := fun x => f (x+φ)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hgs : tsupport g ⊆ (fun x : ℝ => x+φ) ⁻¹' tsupport f :=
    tsupport_comp_subset_preimage f (continuous_id.add continuous_const)
  have hs' : tsupport g ⊆ Icc (a-Real.pi) (b+Real.pi) := by
    intro x hx
    have ht := hs (hgs hx)
    have hp := abs_le.mp hφ
    constructor <;> dsimp at ht <;> linarith [ht.1,ht.2,hp.1,hp.2]
  have ha' : ∀ x ∈ tsupport g, η ≤ |Real.sin x| := by
    intro x hx
    simpa only [add_sub_cancel_right] using haway (x+φ) (hgs hx)
  rw [rotated_cosine_integral]
  exact hbound η hη hη1 hg hs' ha' hC hD hΛ (fun k hk x _ => by
    dsimp [g]
    rw [iteratedDeriv_comp_add_const]
    exact hb k hk (x+φ))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.InactiveBinIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem inactive_bin_integral_bound {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {a b : ℝ} (hab : a ≤ b) (hsw : tsupport w ⊆ Icc a b)
    (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, 0 < δ → δ ≤ 1 → ∀ (e : UnitCircle) (φ : ℝ),
    |φ| ≤ Real.pi → dist (sourceUnitDirection φ) e ≤ δ →
    (∀ θ ∈ tsupport w, 0 ≤ Real.cos (θ-φ)) →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {C D Λ : ℝ}, 0 ≤ C → 0 ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ (x-φ) *
      (w x * selectedBinAmplitude δ (inactiveAngularLabels (angularBinCount δ) e (3*δ)) f x)‖ ≤
      A*C*(max D δ⁻¹/(Λ*δ))^n := by
  obtain ⟨B,hB,hbin⟩ := selectedBinAmplitude_derivatives n
  obtain ⟨W,hW,hweight⟩ := compact_multiplier_uniform_derivatives hw isCompact_Icc hsw n
  obtain ⟨A,hA,hnon⟩ := angular_nonstationary_rotated_scale hab n
  refine ⟨A*(W*B), by positivity, ?_⟩
  intro δ hδ hcap e φ hφ hmove hcone f hf C D Λ hC hD hΛ hb
  let S := inactiveAngularLabels (angularBinCount δ) e (3*δ)
  have hg := selectedBinAmplitude_contDiff δ S hf
  have hδπ : δ ≤ 2*Real.pi := hcap.trans (by have := Real.one_le_pi_div_two; linarith)
  have hbin' := hbin δ hδ hδπ S hf hC hD hb
  have hd : 1 ≤ max D δ⁻¹ := ((one_le_inv₀ hδ).mpr hcap).trans (le_max_right _ _)
  have hh := hweight hg (mul_nonneg hB hC) hd hbin'
  have hs : tsupport (fun y => w y * selectedBinAmplitude δ S f y) ⊆ Icc a b :=
    tsupport_mul_subset_left.trans hsw
  have hi := hnon δ hδ hcap φ hφ (hw.mul hg) hs
    (fun θ hθ => inactive_bin_sine_separation hδ e hmove hcone hθ)
    (mul_nonneg hW (mul_nonneg hB hC)) (le_max_right _ _) hΛ hh
  apply hi.trans_eq
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.InactiveBinDecay
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem inactive_bin_ratio_bound (N L : ℕ) {sig t u c Λ : ℝ}
    (hsig : 0 ≤ sig) (hc : 0 < c)
    (ht : t ≤ u+2*sig*(N : ℝ)) (hu : 10*sig*(N : ℝ) ≤ u)
    (hL : (L : ℝ) ≤ u+2*sig*(N : ℝ))
    (hΛ : c*(2 : ℝ)^(t+u) ≤ Λ) :
    max (sourceSymbolScale N sig L) (graphUncappedAngularScale N sig t)⁻¹ /
      (Λ*graphUncappedAngularScale N sig t) ≤ c⁻¹*((2 : ℝ)^N)^(-18*sig) := by
  obtain ⟨h1,h2⟩ := inactive_bin_scale_slack N L hsig hc ht hu hL hΛ
  have hδ := graphUncappedAngularScale_pos N sig t
  have hΛp : 0 < Λ := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hΛ
  rw [← max_div_div_right (mul_nonneg hΛp.le hδ.le)]
  apply max_le
  · exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))
      (inv_nonneg.mpr hc.le))
  · have hi := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) h1
    have he : (c*((2 : ℝ)^N)^(18*sig))⁻¹ = c⁻¹*((2 : ℝ)^N)^(-18*sig) := by
      rw [mul_inv_rev, show -18*sig = -(18*sig) by ring, Real.rpow_neg (by positivity)]
      ring
    rw [he] at hi
    simpa only [div_eq_mul_inv, mul_inv_rev, pow_two, mul_assoc] using hi
theorem inactive_bin_integral_power {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {a b : ℝ} (hab : a ≤ b) (hsw : tsupport w ⊆ Icc a b)
    {sig κ c T outer : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c) :
    ∃ n : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (t u Λ : ℝ),
    κ*(N : ℝ) ≤ t → t ≤ u+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ u →
    (L : ℝ) ≤ u+2*sig*(N : ℝ) → c*(2 : ℝ)^(t+u) ≤ Λ →
    ∀ (e : UnitCircle) (φ : ℝ), |φ| ≤ Real.pi →
    dist (sourceUnitDirection φ) e ≤ graphUncappedAngularScale N sig t →
    (∀ θ ∈ tsupport w, 0 ≤ Real.cos (θ-φ)) →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*(sourceSymbolScale N sig L)^k) →
    ((2 : ℝ)^N)^outer * ‖∫ x : ℝ, cosineOscillator Λ (x-φ) *
      (w x * selectedBinAmplitude (graphUncappedAngularScale N sig t)
        (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t)) e
          (3*graphUncappedAngularScale N sig t)) f x)‖ ≤ ((2 : ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+outer+1)/(18*sig))
  have hexp : outer+1+(-18*sig)*(n : ℝ) ≤ -T := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 18*sig)).mp hn
    nlinarith
  obtain ⟨A,hA,hbound⟩ := inactive_bin_integral_bound hw hab hsw n
  obtain ⟨Ncap,hcap⟩ := graphAngularScale_cap_inactive hgap (by norm_num : (0 : ℝ) < 1)
  refine ⟨n,?_⟩
  intro C hC
  obtain ⟨Nc,hconst⟩ := fixed_constant_absorbed (by norm_num : (0 : ℝ) < 1) (A*C*c⁻¹^n)
  refine ⟨max Ncap Nc,?_⟩
  intro N hN L t u Λ hlow ht hu hL hΛ e φ hφ hmove hcone f hf hb
  have hδ := graphUncappedAngularScale_pos N sig t
  have hδ1 : graphUncappedAngularScale N sig t ≤ 1 := by
    have he := hcap N ((le_max_left _ _).trans hN) t hlow
    have hm := min_le_left 1 (graphUncappedAngularScale N sig t)
    change min 1 (graphUncappedAngularScale N sig t) = graphUncappedAngularScale N sig t at he
    rwa [he] at hm
  have hΛp : 0 < Λ := (mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)).trans_le hΛ
  have hi := hbound _ hδ hδ1 e φ hφ hmove hcone hf hC (sourceSymbolScale_pos N sig L).le hΛp hb
  have hr := inactive_bin_ratio_bound N L hsig.le hc ht hu hL hΛ
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤
    max (sourceSymbolScale N sig L) (graphUncappedAngularScale N sig t)⁻¹ /
      (Λ*graphUncappedAngularScale N sig t)) hr n
  have hR : 1 ≤ (2 : ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2 : ℝ)^N := by positivity
  have hA' : A*C*c⁻¹^n ≤ (2 : ℝ)^N := by
    simpa only [Real.rpow_one] using hconst N ((le_max_right _ _).trans hN)
  calc
    _ ≤ ((2 : ℝ)^N)^outer * (A*C*(c⁻¹*((2 : ℝ)^N)^(-18*sig))^n) := by
      exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hA hC))) (by positivity)
    _ = (A*C*c⁻¹^n) * ((2 : ℝ)^N)^(outer+(-18*sig)*(n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hRp.le, Real.rpow_add hRp]
      ring
    _ ≤ (2 : ℝ)^N * ((2 : ℝ)^N)^(outer+(-18*sig)*(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hA' (by positivity)
    _ = ((2 : ℝ)^N)^(outer+1+(-18*sig)*(n : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2 : ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR hexp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedActualInactive
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_rotated_actual_inactive_bins {w : ℝ → ℂ}
    (hw : ContDiff ℝ ∞ w) {a b : ℝ} (hab : a ≤ b) (hsw : tsupport w ⊆ Icc a b)
    {sig κ c T outer : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c)
    (K₁ K₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (t u Λ : ℝ),
    κ*(N : ℝ) ≤ t → t ≤ u+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ u →
    (L : ℝ) ≤ u+2*sig*(N : ℝ) → c*(2 : ℝ)^(t+u) ≤ Λ →
    ∀ (e : UnitCircle) (φ axis : ℝ), |φ| ≤ Real.pi →
    dist (sourceUnitDirection φ) e ≤ graphUncappedAngularScale N sig t →
    (∀ θ ∈ tsupport w, 0 ≤ Real.cos (θ-φ)) →
    ∀ {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂],
    ∀ (S₁ : Finset ι₁) (b₁ : ι₁ → PolicyDescriptor) (k₁ : ι₁ → ℕ)
      (S₂ : Finset ι₂) (b₂ : ι₂ → PolicyDescriptor) (k₂ : ι₂ → ℕ),
    S₁.card ≤ (N+1)^3+1 → (∑ d ∈ S₁, k₁ d) ≤ K₁ →
    S₂.card ≤ (N+1)^3+1 → (∑ d ∈ S₂, k₂ d) ≤ K₂ →
    (∀ d ∈ S₁, descriptorLength (b₁ d) ≤ L) → (∀ d ∈ S₂, descriptorLength (b₂ d) ≤ L) →
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ (ρ₁ ρ₂ : Measure Plane) (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
      (J₁ i₁ J₂ i₂ : ℕ) (h₁ h₂ : Plane → ℂ) (x y : Plane), ‖h₁ x‖ ≤ 1 → ‖h₂ y‖ ≤ 1 →
    let f := fun θ =>
      inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ h₁ x (sourceUnitDirection (θ+axis)) *
      conj (inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ h₂ y (sourceUnitDirection (θ+axis)))
    ((2 : ℝ)^N)^outer * ‖∫ θ : ℝ, cosineOscillator Λ (θ-φ) *
      (w θ * selectedBinAmplitude (graphUncappedAngularScale N sig t)
        (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t)) e
          (3*graphUncappedAngularScale N sig t)) f θ)‖ ≤ ((2 : ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := inactive_bin_integral_power (T := T) (outer := outer) hw hab hsw hsig hgap hc
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := uniform_actual_symbol_derivatives_upto hsig K₁ n
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := uniform_actual_symbol_derivatives_upto hsig K₂ n
  obtain ⟨N₃,h₃⟩ := hn (C₁*C₂*2^n)
    (mul_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg zero_le_two n))
  refine ⟨max (max N₁ N₂) N₃,?_⟩
  intro N hN L t u Λ hlow ht hu hL hΛ e φ axis hφ hmove hcone ι₁ ι₂ inst₁ inst₂
    S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hx hy
  let f₁ := fun θ => inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ x (sourceUnitDirection (θ+axis))
  let f₂ := fun θ => inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ y (sourceUnitDirection (θ+axis))
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (inheritedCircleSymbol_contDiff S₁ b₁ k₁ Q₁ hQ₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ x).comp
      (contDiff_id.add contDiff_const)
  have hf₂ : ContDiff ℝ ∞ f₂ :=
    (inheritedCircleSymbol_contDiff S₂ b₂ k₂ Q₂ hQ₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ y).comp
      (contDiff_id.add contDiff_const)
  have hb₁ := h₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
    S₁ b₁ k₁ hc₁ hk₁ L hl₁ Q₁ hQ₁ ρ₁ m₁ lam₁ J₁ i₁ hsp₁ x hx
  have hb₂ := h₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
    S₂ b₂ k₂ hc₂ hk₂ L hl₂ Q₂ hQ₂ ρ₂ m₂ lam₂ J₂ i₂ hsp₂ y hy
  have hs₁ (k : ℕ) (hk : k ≤ n) (θ : ℝ) :
      ‖iteratedDeriv k f₁ θ‖ ≤ C₁*(sourceSymbolScale N sig L)^k := by
    dsimp only [f₁]
    rw [iteratedDeriv_comp_add_const k
      (fun θ => inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ x (sourceUnitDirection θ))]
    exact hb₁ k hk (θ+axis)
  have hs₂ (k : ℕ) (hk : k ≤ n) (θ : ℝ) :
      ‖iteratedDeriv k f₂ θ‖ ≤ C₂*(sourceSymbolScale N sig L)^k := by
    dsimp only [f₂]
    rw [iteratedDeriv_comp_add_const k
      (fun θ => inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ y (sourceUnitDirection θ))]
    exact hb₂ k hk (θ+axis)
  apply h₃ N ((le_max_right _ _).trans hN) L t u Λ hlow ht hu hL hΛ e φ hφ hmove hcone
    (hf₁.mul (Complex.conjCLE.contDiff.comp hf₂))
  intro j hj θ
  have hbconj : ∀ k ≤ j, ‖iteratedDeriv k (fun z => conj (f₂ z)) θ‖ ≤ C₂*(sourceSymbolScale N sig L)^k := by
    intro k hk
    rw [complex_iteratedDeriv_conj hf₂, Complex.norm_conj]
    exact hs₂ k (hk.trans hj) θ
  have hh := complex_mul_derivative_scale hf₁ (Complex.conjCLE.contDiff.comp hf₂)
    hC₁ hC₂ (sourceSymbolScale_pos N sig L).le (sourceSymbolScale_pos N sig L).le j θ
    (fun k hk => hs₁ k (hk.trans hj) θ) hbconj
  apply hh.trans
  calc
    _ = (C₁*C₂*2^j)*(sourceSymbolScale N sig L)^j := by rw [← two_mul, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hC₁ hC₂)) (pow_nonneg (sourceSymbolScale_pos N sig L).le j)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualInactiveCircle
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem uniform_actual_inactive_circle_kernel
    {sig κ c T outer : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c)
    (K₁ K₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (t u r : ℝ),
    κ*(N : ℝ) ≤ t → t ≤ u+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ u →
    (L : ℝ) ≤ u+2*sig*(N : ℝ) →
    ∀ (e : UnitCircle) (φ axis : ℝ), |φ| ≤ 1/20 →
    dist (sourceUnitDirection φ) e ≤ graphUncappedAngularScale N sig t →
    ∀ {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂],
    ∀ (S₁ : Finset ι₁) (b₁ : ι₁ → PolicyDescriptor) (k₁ : ι₁ → ℕ)
      (S₂ : Finset ι₂) (b₂ : ι₂ → PolicyDescriptor) (k₂ : ι₂ → ℕ),
    S₁.card ≤ (N+1)^3+1 → (∑ d ∈ S₁, k₁ d) ≤ K₁ →
    S₂.card ≤ (N+1)^3+1 → (∑ d ∈ S₂, k₂ d) ≤ K₂ →
    (∀ d ∈ S₁, descriptorLength (b₁ d) ≤ L) → (∀ d ∈ S₂, descriptorLength (b₂ d) ≤ L) →
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ (ρ₁ ρ₂ : Measure Plane) (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
      (J₁ i₁ J₂ i₂ : ℕ) (h₁ h₂ : Plane → ℂ) (x y : Plane),
    Measurable h₁ → Measurable h₂ → ‖h₁ x‖ ≤ 1 → ‖h₂ y‖ ≤ 1 →
    x-y = ‖x-y‖ • sourceDirection (φ+axis) → c*(2 : ℝ)^(t+u) ≤ r*‖x-y‖ →
    ((2 : ℝ)^N)^outer * ‖sourceDistanceKernel
      (fun dir => sourceConeCircle axis dir *
        rotatedBinSelection (angularBinCount (graphUncappedAngularScale N sig t))
          (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig t)) e
            (3*graphUncappedAngularScale N sig t)) axis dir)
      (inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ h₁)
      (inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ h₂) r x y‖ ≤ ((2 : ℝ)^N)^(-T) := by
  obtain ⟨N₀, hN₀⟩ := uniform_rotated_actual_inactive_bins (T := T) (outer := outer)
    graphConeCutoff_contDiff (by norm_num : (-1/5 : ℝ) ≤ 1/5)
    graphConeCutoff_support hsig hgap hc K₁ K₂
  refine ⟨N₀, ?_⟩
  intro N hN L t u r hlow ht hu hL e φ axis hφ hmove ι₁ ι₂ inst₁ inst₂
    S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hm₁ hm₂ hx hy hΔ hΛ
  rw [sourceDistanceKernel_rotated_bins axis r φ _ _ _ _ x y
    ((measurable_inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ hm₁).comp
      (measurable_const.prodMk measurable_id))
    ((measurable_inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ hm₂).comp
      (measurable_const.prodMk measurable_id)) hΔ]
  exact hN₀ N hN L t u (r*‖x-y‖) hlow ht hu hL hΛ e φ axis
    (hφ.trans (by have := Real.one_le_pi_div_two; linarith)) hmove
    (graphConeCutoff_forward hφ) S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂
    Q₁ Q₂ hQ₁ hQ₂ ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hx hy
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ParentInactiveKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_parent_inactive_kernel
    {sig κ T outer : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ)
    (K₁ K₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (a p v r : ℝ),
    κ*(N : ℝ) ≤ p-a → p-a ≤ v-p+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ v-p →
    (L : ℝ) ≤ v-p+2*sig*(N : ℝ) →
    ∀ X Y P Q : DyadicSquare,
    0 < X.side → 0 < Y.side → 0 < P.side → 0 < Q.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    P.side ≤ (2:ℝ)^(-p) → Q.side ≤ (2:ℝ)^(-p) →
    P.carrier ⊆ X.carrier → Q.carrier ⊆ Y.carrier →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
    Ψ (r/(2:ℝ)^v) ≠ 0 →
    ∀ {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂],
    ∀ (S₁ : Finset ι₁) (b₁ : ι₁ → PolicyDescriptor) (k₁ : ι₁ → ℕ)
      (S₂ : Finset ι₂) (b₂ : ι₂ → PolicyDescriptor) (k₂ : ι₂ → ℕ),
    S₁.card ≤ (N+1)^3+1 → (∑ d ∈ S₁, k₁ d) ≤ K₁ →
    S₂.card ≤ (N+1)^3+1 → (∑ d ∈ S₂, k₂ d) ≤ K₂ →
    (∀ d ∈ S₁, descriptorLength (b₁ d) ≤ L) → (∀ d ∈ S₂, descriptorLength (b₂ d) ≤ L) →
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ (ρ₁ ρ₂ : Measure Plane) (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
      (J₁ i₁ J₂ i₂ : ℕ) (h₁ h₂ : Plane → ℂ) (x y : Plane),
    Measurable h₁ → Measurable h₂ → ‖h₁ x‖ ≤ 1 → ‖h₂ y‖ ≤ 1 →
    x ∈ P.carrier → y ∈ Q.carrier →
    ((2 : ℝ)^N)^outer * ‖sourceDistanceKernel
      (fun dir => sourceConeCircle (sourceParentAxis X Y) dir *
        rotatedBinSelection (angularBinCount (graphUncappedAngularScale N sig (p-a)))
          (inactiveAngularLabels (angularBinCount (graphUncappedAngularScale N sig (p-a))) (sourceCenteredCellDirection X Y P Q)
            (3*graphUncappedAngularScale N sig (p-a))) (sourceParentAxis X Y) dir)
      (inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ h₁)
      (inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ h₂) r x y‖ ≤ ((2 : ℝ)^N)^(-T) := by
  obtain ⟨N₁,hN₁⟩ := uniform_actual_inactive_circle_kernel (c := 24) (T := T)
    (outer := outer) hsig hgap (by norm_num) K₁ K₂
  obtain ⟨N₂,hN₂⟩ := uniform_parent_cell_geometry_frequency hsig
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN L a p v r hlow ht hu hL X Y P Q hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi
    Ψ hΨ hr ι₁ ι₂ inst₁ inst₂ S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hm₁ hm₂ hx hy hxP hyQ
  obtain ⟨φ,hφ,hmove,hΔ,hΛ,_⟩ := hN₂ N ((le_max_right _ _).trans hN) a p v X Y P Q
    hX hY hP hQ hXa hYa hPp hQp hPX hQY hlo hhi Ψ hΨ r hr x hxP y hyQ
  exact hN₁ N ((le_max_left _ _).trans hN) L (p-a) (v-p) r hlow ht hu hL
    (sourceCenteredCellDirection X Y P Q) φ (sourceParentAxis X Y) hφ hmove
    S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hm₁ hm₂ hx hy hΔ hΛ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentDiscardedForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_parent_discarded_F
    {sig κ T : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ)
    (K₁ K₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L n : ℕ) (a p v r : ℝ), p = a+n →
    κ*(N : ℝ) ≤ p-a → p-a ≤ v-p+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ v-p →
    (L : ℝ) ≤ v-p+2*sig*(N : ℝ) →
    ∀ X Y : DyadicSquare, 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
    Ψ (r/(2:ℝ)^v) ≠ 0 →
    ∀ {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂],
    ∀ (S₁ : Finset ι₁) (b₁ : ι₁ → PolicyDescriptor) (k₁ : ι₁ → ℕ)
      (S₂ : Finset ι₂) (b₂ : ι₂ → PolicyDescriptor) (k₂ : ι₂ → ℕ),
    S₁.card ≤ (N+1)^3+1 → (∑ d ∈ S₁, k₁ d) ≤ K₁ →
    S₂.card ≤ (N+1)^3+1 → (∑ d ∈ S₂, k₂ d) ≤ K₂ →
    (∀ d ∈ S₁, descriptorLength (b₁ d) ≤ L) → (∀ d ∈ S₂, descriptorLength (b₂ d) ≤ L) →
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ (ρ₁ ρ₂ : Measure Plane) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂], ∀ (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ)
      (J₁ i₁ J₂ i₂ : ℕ) (h₁ h₂ : Plane → ℂ),
    Measurable h₁ → Measurable h₂ → (∀ x, ‖h₁ x‖ ≤ 1) → (∀ y, ‖h₂ y‖ ≤ 1) →
    ∀ M₁ M₂ : ℝ, 0 < M₁ → 0 < M₂ →
    ‖sourceCellwiseDistanceF X Y ρ₁ ρ₂ n n M₁ M₂
      (fun A B dir => sourceConeCircle (sourceParentAxis X Y) dir *
        sourceParentInactiveSelection N sig (p-a) X Y A B dir)
      (inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ h₁)
      (inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ h₂) r‖ ≤
      ((2:ℝ)^N)^(-T) * ((ρ₁ X.carrier).toReal/M₁) * ((ρ₂ Y.carrier).toReal/M₂) := by
  obtain ⟨N₀,hN₀⟩ := uniform_parent_inactive_kernel (T := T) (outer := 0) hsig hgap K₁ K₂
  refine ⟨N₀,?_⟩
  intro N hN L n a p v r hp hlow ht hu hL X Y hX hY hXa hYa hlo hhi Ψ hΨ hr
    ι₁ ι₂ inst₁ inst₂ S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ hρ₁ hρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ hm₁ hm₂ hb₁ hb₂ M₁ M₂ hM₁ hM₂
  have hmeas₁ := measurable_inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ hm₁
  have hmeas₂ := measurable_inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ hm₂
  have hnorm₁ : ∀ x dir, ‖inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ x dir‖ ≤
      symbolDerivativeConstant K₁^K₁ := by
    intro x dir
    simpa only [one_mul] using inheritedCircleSymbol_norm_bound S₁ b₁ k₁ Q₁ hQ₁ ρ₁ m₁ N
      lam₁ sig J₁ i₁ hsp₁ 1 hb₁ K₁ hk₁ x dir
  have hnorm₂ : ∀ x dir, ‖inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ x dir‖ ≤
      symbolDerivativeConstant K₂^K₂ := by
    intro x dir
    simpa only [one_mul] using inheritedCircleSymbol_norm_bound S₂ b₂ k₂ Q₂ hQ₂ ρ₂ m₂ N
      lam₂ sig J₂ i₂ hsp₂ 1 hb₂ K₂ hk₂ x dir
  apply sourceCellwiseDistanceF_kernel_bound X Y hX hY ρ₁ ρ₂ n n hM₁ hM₂ _ _ _
    (fun A B => (measurable_sourceConeCircle _).mul (sourceParentInactiveSelection_measurable _ _ _ _ _ A B))
    hmeas₁ hmeas₂ (by norm_num : (0:ℝ) ≤ 1)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
    (fun A B dir => by
      simp only [Pi.mul_apply, norm_mul]
      exact (mul_le_mul (sourceConeCircle_norm_le _ dir)
        (sourceParentInactiveSelection_norm_le _ _ _ _ _ A B dir) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    hnorm₁ hnorm₂ r
  intro A hA B hB x hx y hy
  have hlenA : A.length = n := (mem_dyadicPaths n A).mp (Finset.mem_filter.mp hA).1
  have hlenB : B.length = n := (mem_dyadicPaths n B).mp (Finset.mem_filter.mp hB).1
  have hh := hN₀ N hN L a p v r hlow ht hu hL X Y (X.descendant A) (Y.descendant B)
    hX hY (X.descendant_side_pos hX A) (Y.descendant_side_pos hY B) hXa hYa
    (by simpa only [hp] using X.descendant_side_at_depth hXa hlenA)
    (by simpa only [hp] using Y.descendant_side_at_depth hYa hlenB)
    (X.descendant_subset hX A) (Y.descendant_subset hY B) hlo hhi Ψ hΨ hr
    S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ x y hm₁ hm₂ (hb₁ x) (hb₂ y) hx hy
  simpa only [Real.rpow_zero, one_mul, sourceParentInactiveSelection, Pi.mul_def] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentInactiveRemoval
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_parent_inactive_removal
    {sig κ T lam₁ lam₂ W : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ)
    (hT : 0 ≤ T) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hW : 0 ≤ W)
    (K₁ K₂ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L n : ℕ) (a p v : ℝ), p = a+n → v-a ≤ N →
    κ*(N : ℝ) ≤ p-a → p-a ≤ v-p+2*sig*(N : ℝ) → 10*sig*(N : ℝ) ≤ v-p →
    (L : ℝ) ≤ v-p+2*sig*(N : ℝ) →
    ∀ X Y : DyadicSquare, 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-a) → Y.side ≤ (2:ℝ)^(-a) →
    100*(2:ℝ)^(-a) ≤ dist X.center Y.center →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-a) →
    ∀ Ψ : ℝ → ℝ, (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
    Measurable Ψ → (∀ t, Ψ t ≤ W) →
    ∀ {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂],
    ∀ (S₁ : Finset ι₁) (b₁ : ι₁ → PolicyDescriptor) (k₁ : ι₁ → ℕ)
      (S₂ : Finset ι₂) (b₂ : ι₂ → PolicyDescriptor) (k₂ : ι₂ → ℕ),
    S₁.card ≤ (N+1)^3+1 → (∑ d ∈ S₁, k₁ d) ≤ K₁ →
    S₂.card ≤ (N+1)^3+1 → (∑ d ∈ S₂, k₂ d) ≤ K₂ →
    (∀ d ∈ S₁, descriptorLength (b₁ d) ≤ L) → (∀ d ∈ S₂, descriptorLength (b₂ d) ≤ L) →
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ (ρ₁ ρ₂ : Measure Plane) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂], ∀ (m₁ m₂ : ℝ → ℝ)
      (J₁ i₁ J₂ i₂ : ℕ) (h₁ h₂ : Plane → ℂ),
    Measurable h₁ → Measurable h₂ → (∀ x, ‖h₁ x‖ ≤ 1) → (∀ y, ‖h₂ y‖ ≤ 1) →
    ∀ M₁ M₂ : ℝ, 0 < M₁ → 0 < M₂ →
    (ρ₁ X.carrier).toReal/M₁ ≤ ((2:ℝ)^N)^(3*lam₁) →
    (ρ₂ Y.carrier).toReal/M₂ ≤ ((2:ℝ)^N)^(3*lam₂) →
    let β₁ := inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ h₁
    let β₂ := inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ h₂
    |sourceRadialSquareEnergy a v Ψ (sourceParentDistanceF X Y ρ₁ ρ₂ M₁ M₂ β₁ β₂) -
      sourceRadialSquareEnergy a v Ψ
        (sourceParentRetainedF N sig (p-a) X Y ρ₁ ρ₂ n M₁ M₂ β₁ β₂)| ≤ ((2:ℝ)^N)^(-T) := by
  let l := 3*lam₁+3*lam₂
  let C := symbolDerivativeConstant K₁^K₁ * symbolDerivativeConstant K₂^K₂ * sourceArcLength.real univ
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)) ENNReal.toReal_nonneg
  obtain ⟨N₁,hN₁⟩ := uniform_parent_discarded_F (T := T+2*l+3) hsig hgap K₁ K₂
  obtain ⟨N₂,hN₂⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (4*W*(2*C+1))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN L n a p v hp hv hlow ht hu hL X Y hX hY hXa hYa hlo hhi Ψ hΨ hmΨ hΨW
    ι₁ ι₂ inst₁ inst₂ S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
    ρ₁ ρ₂ hρ₁ hρ₂ m₁ m₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ hm₁ hm₂ hb₁ hb₂ M₁ M₂ hM₁ hM₂ hmass₁ hmass₂
  dsimp only
  let β₁ := inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁
  let β₂ := inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂
  let R : ℝ := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hmeas₁ := measurable_inheritedCircleSymbol S₁ b₁ k₁ Q₁ ρ₁ m₁ N lam₁ sig J₁ i₁ hsp₁ hm₁
  have hmeas₂ := measurable_inheritedCircleSymbol S₂ b₂ k₂ Q₂ ρ₂ m₂ N lam₂ sig J₂ i₂ hsp₂ hm₂
  have hnorm₁ : ∀ x dir, ‖β₁ x dir‖ ≤ symbolDerivativeConstant K₁^K₁ := by
    intro x dir
    simpa only [one_mul] using inheritedCircleSymbol_norm_bound S₁ b₁ k₁ Q₁ hQ₁ ρ₁ m₁ N
      lam₁ sig J₁ i₁ hsp₁ 1 hb₁ K₁ hk₁ x dir
  have hnorm₂ : ∀ x dir, ‖β₂ x dir‖ ≤ symbolDerivativeConstant K₂^K₂ := by
    intro x dir
    simpa only [one_mul] using inheritedCircleSymbol_norm_bound S₂ b₂ k₂ Q₂ hQ₂ ρ₂ m₂ N
      lam₂ sig J₂ i₂ hsp₂ 1 hb₂ K₂ hk₂ x dir
  have hmass : ((ρ₁ X.carrier).toReal/M₁)*((ρ₂ Y.carrier).toReal/M₂) ≤ R^l := by
    calc
      _ ≤ R^(3*lam₁)*R^(3*lam₂) := mul_le_mul hmass₁ hmass₂ (by positivity) (by positivity)
      _ = R^l := (Real.rpow_add hRp _ _).symm
  have hfull (r : ℝ) : ‖sourceParentDistanceF X Y ρ₁ ρ₂ M₁ M₂ β₁ β₂ r‖ ≤ C*R^l := by
    have hh := sourceDistanceF_norm_le ρ₁ ρ₂ X.carrier Y.carrier hM₁ hM₂ _ β₁ β₂
      (by norm_num : (0:ℝ) ≤ 1)
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
      (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
      (sourceConeCircle_norm_le (sourceParentAxis X Y)) (fun x _ => hnorm₁ x) (fun y _ => hnorm₂ y) r
    apply hh.trans
    simpa only [one_mul, mul_assoc, C] using mul_le_mul_of_nonneg_left hmass hC
  have he (r : ℝ) (hr : Ψ (r/(2:ℝ)^v) ≠ 0) :
      ‖sourceParentDiscardedF N sig (p-a) X Y ρ₁ ρ₂ n M₁ M₂ β₁ β₂ r‖ ≤ R^(-(T+2*l+3))*R^l := by
    have hh := hN₁ N ((le_max_left _ _).trans hN) L n a p v r hp hlow ht hu hL X Y hX hY hXa hYa
      hlo hhi Ψ hΨ hr S₁ b₁ k₁ S₂ b₂ k₂ hc₁ hk₁ hc₂ hk₂ hl₁ hl₂ Q₁ Q₂ hQ₁ hQ₂
      ρ₁ ρ₂ m₁ m₂ lam₁ lam₂ J₁ i₁ J₂ i₂ hsp₁ hsp₂ hm₁ hm₂ hb₁ hb₂ M₁ M₂ hM₁ hM₂
    apply hh.trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hRp.le (-(T+2*l+3)))
  have herr := parent_retained_energy_error_le N sig (p-a) a v X Y hX hY ρ₁ ρ₂ n hM₁ hM₂
    β₁ β₂ hmeas₁ hmeas₂
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _) hnorm₁ hnorm₂
    Ψ hmΨ hW hΨW (fun t ht => by
      by_contra hn
      have hh := (hΨ t hn).2
      linarith)
    (mul_nonneg hC (Real.rpow_nonneg hRp.le l)) (by positivity) hfull he
  apply herr.trans
  apply parent_error_power_bound hR hC hW (by dsimp [l]; positivity) hT (by positivity)
  · calc
      (2:ℝ)^(2*(v-a)) ≤ (2:ℝ)^(2*(N:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = R^2 := by
        rw [mul_comm (2:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp only [Real.rpow_natCast, Real.rpow_ofNat, R]
  · simpa only [Real.rpow_one] using hN₂ N ((le_max_right _ _).trans hN)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualDistanceHFGraph
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem complex_two_power_errors {R T x y : ℝ} {z : ℂ} (hR : 2 ≤ R)
    (hxy : |x-y| ≤ R^(-(T+1))) (hyz : ‖(y:ℂ)-z‖ ≤ R^(-(T+1))) :
    ‖(x:ℂ)-z‖ ≤ R^(-T) := by
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have he : R^(-(T+1)) = R^(-T)/R := by
    rw [show -(T+1) = -T-1 by ring,Real.rpow_sub hRp,Real.rpow_one]
  have hc : ‖(x:ℂ)-(y:ℂ)‖ ≤ R^(-(T+1)) := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hxy
  apply (norm_sub_le_norm_sub_add_norm_sub (x:ℂ) (y:ℂ) z).trans
  apply (add_le_add hc hyz).trans
  rw [he]
  have hp : 0 ≤ R^(-T) := Real.rpow_nonneg hRp.le _
  rw [← two_mul, ← mul_div_assoc]
  apply (div_le_iff₀ hRp).mpr
  nlinarith
theorem uniform_actual_distance_HF_graph
    {sig κ c₀ : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ)
    (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) → (∀ l, (Q l).side ≤ 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (J i : ℕ) (h : Fin 2 → Plane → ℂ), (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N → κ*N ≤ (n:ℝ) →
    10*sig*N ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    100*(2:ℝ)^(-(a:ℝ)) ≤ dist ((Q 0).descendant A).center ((Q 1).descendant B).center →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let t : ℝ := (a+n:ℕ)-a
    let θ := graphAngularScale N sig t c₀
    let I := sourceParentGraphIndices N sig t X Y (ρ 0) (ρ 1) n A B
    let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) true e.2
      (sourceParentAxis X Y) e.1.1 e.1.2
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ![ρ 0,ρ 1,ρ 1,ρ 0]
      (fun l => (graphQuadCells ![Q 0,Q 1,Q 1,Q 0] e.1 l).carrier)
      ![M 0,M 1,M 1,M 0] ![β 0,β 1,β 1,β 0] true e.2.2 (sourceParentAxis X Y) θ v e.2.1.1 e.2.1.2 Ψ
    ‖((sourceParentHF a v Ψ X Y (ρ 0) (ρ 1)
        (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1)).toReal : ℂ) -
      ((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N ![mass 0,mass 1,mass 1,mass 0] a (a+n) •
        (∑ e ∈ graphRetainedIndices I N sig (a+n) true ![Q 0,Q 1,Q 1,Q 0] rep, F e))‖ ≤ ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  obtain ⟨N₁,hret⟩ := uniform_actual_retained_distance_graph hsig hgap hc hcap K lam (T+1) hΨ hpos hs
  obtain ⟨N₂,hin⟩ := uniform_parent_inactive_removal hsig hgap (by linarith : 0 ≤ T+1)
    hlam hlam hW K K
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ hQs ρ mass B δ hd J i h hh hhb a n v
    hp hlow hu ht hLu hv A B' hA hB hlo hsep
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hu0 : 0 ≤ v-(a+n) := (by positivity : (0:ℝ) ≤ 10*sig*N).trans hu
  have hr := hret N hN₁ S d k hcard hK L hL Q hQ hQs ρ mass B δ hd J i h hh hhb
    a n v hp hlow hu0 ht hLu hv A B' hA hB hsep
  let X := (Q 0).descendant A
  let Y := (Q 1).descendant B'
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  have hX : 0 < X.side := (Q 0).descendant_side_pos (hQ 0) A
  have hY : 0 < Y.side := (Q 1).descendant_side_pos (hQ 1) B'
  have hXs : X.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [X]; rw [DyadicSquare.descendant_side,hA,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 0) (by positivity : (0:ℝ) ≤ 2^a)
  have hYs : Y.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [Y]; rw [DyadicSquare.descendant_side,hB,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 1) (by positivity : (0:ℝ) ≤ 2^a)
  have hi := hin N hN₂ L n a (a+n) v rfl hv (by simpa using hlow) (by simpa using ht) hu hLu
    X Y hX hY hXs hYs hlo hsep Ψ hs hΨ.continuous.measurable
    (fun t => (le_abs_self _).trans (hw t))
    (S 0) (d 0) (k 0) (S 1) (d 1) (k 1) (hcard 0) (hK 0) (hcard 1) (hK 1) (hL 0) (hL 1)
    (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) (mass 0) (mass 1) J i J i (h 0) (h 1)
    (hh 0) (hh 1) (hhb 0) (hhb 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a))
    (by positivity) (by positivity)
    ((hd 0).normalized_cell_mass_le ((Nat.le_add_right a n).trans hp) hA)
    ((hd 1).normalized_cell_mass_le ((Nat.le_add_right a n).trans hp) hB)
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  have hBnd := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hf := sourceParentHF_finite_eq a v Ψ X Y (ρ 0) (ρ 1)
    (M₁ := ((2:ℝ)^N)^(-mass 0 a)) (M₂ := ((2:ℝ)^N)^(-mass 1 a))
    (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1) hBnd hBnd hW (hb 0) (hb 1)
    (fun t => (le_abs_self _).trans (hw t)) (fun t ht => by
      by_contra hn
      have := (hs t hn).2
      linarith)
  dsimp only at hr ⊢
  rw [hf.2]
  apply complex_two_power_errors (R := (2:ℝ)^N) (T := T) ?_ ?_ hr
  · calc
      (2:ℝ) = (2:ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((le_max_left _ _).trans hN)
  · simpa only [Nat.cast_add] using hi
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParentConeSource
section
namespace OAI
namespace PlanarFalconer
open Set
theorem sourceConeCircle_one_near_centered_angle (axis : ℝ) {φ θ : ℝ}
    (hφ : |φ| ≤ 1/20) (hθ : |θ-φ| ≤ 1/20) :
    sourceConeCircle axis (sourceUnitDirection (θ+axis)) = 1 := by
  have ht : |θ| ≤ 1/10 := by
    have hh := abs_add_le (θ-φ) φ
    rw [sub_add_cancel] at hh
    linarith
  have hperiod : θ ∈ Ioc (-Real.pi) Real.pi := by
    have hh := abs_le.mp ht
    exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  simp only [sourceConeCircle, sourceCircleRotate_comp, add_neg_cancel_right,
    sourceAngle_comp_on_period hperiod]
  exact graphConeCutoff_one ht
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceActivityStrip
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem radial_perpendicular_bound (x y : Plane) (u : UnitCircle) {D d : ℝ}
    (hD : dist x y ≤ D) (hd : dist (sourceRadialUnit y x) u ≤ d) :
    |inner ℝ (quarterTurn (u:Plane)) (x-y)| ≤ D*d := by
  have hdp : 0 ≤ d := dist_nonneg.trans hd
  have he : ‖x-y‖ • (sourceRadialUnit y x : Plane) = x-y := by
    by_cases h : x = y
    · simp [h]
    · simp only [sourceRadialUnit,sourceRadialVector,if_neg h,smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)),one_smul]
  have horth : inner ℝ (quarterTurn (sourceRadialUnit y x:Plane)) (x-y) = 0 := by
    calc
      _ = inner ℝ (quarterTurn (sourceRadialUnit y x:Plane))
          (‖x-y‖ • (sourceRadialUnit y x:Plane)) := congrArg _ he.symm
      _ = 0 := by
        rw [real_inner_smul_right]
        have hz : inner ℝ (quarterTurn (sourceRadialUnit y x:Plane)) (sourceRadialUnit y x:Plane) = 0 := by
          simp [quarterTurn,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
          ring
        rw [hz,mul_zero]
  have hn : ‖quarterTurn ((u:Plane)-(sourceRadialUnit y x:Plane))‖ ≤ d := by
    rw [graph_quarterTurn_norm,← dist_eq_norm,dist_comm]
    exact hd
  have hh := abs_real_inner_le_norm (quarterTurn ((u:Plane)-(sourceRadialUnit y x:Plane))) (x-y)
  rw [quarterTurn_sub,inner_sub_left,horth,sub_zero] at hh
  apply hh.trans
  rw [quarterTurn_sub] at hn
  exact (mul_le_mul hn (by simpa only [dist_eq_norm] using hD) (norm_nonneg _) hdp).trans_eq (mul_comm _ _)
theorem active_rotated_bin_direction_bound {θ : ℝ} (hθ : 0 < θ) (hcap : θ ≤ 2*Real.pi)
    (axis : ℝ) (j : ℕ) (e u : UnitCircle)
    (hu : sourceCircleRotate (-axis) u ∈ tsupport (circleAngularBin (angularBinCount θ) j))
    (ha : AngularBinActive (angularBinCount θ) j (sourceCircleRotate (-axis) e) (3*θ)) :
    dist e u ≤ 7*θ := by
  obtain ⟨w,hw,hew⟩ := ha
  have hh := circleAngularBin_scale_diameter hθ hcap j hw hu
  have ht := dist_triangle (sourceCircleRotate (-axis) e) w (sourceCircleRotate (-axis) u)
  rw [sourceCircleRotate_dist] at ht
  linarith
theorem sourceParentBinLabels_activity {N n : ℕ} {sig t : ℝ} {X Y : DyadicSquare}
    {ρ ν : Measure Plane} {e : ParentDistanceBinLabel}
    (he : e ∈ sourceParentBinLabels N sig t X Y ρ ν n) :
    AngularBinActive (angularBinCount (graphUncappedAngularScale N sig t)) e.2
      (sourceCenteredCellDirection X Y (X.descendant e.1.1) (Y.descendant e.1.2))
      (3*graphUncappedAngularScale N sig t) := by
  classical
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp (sourceParentBinLabels_spec he).2.2
  by_contra ha
  exact hn (Finset.mem_filter.mpr ⟨hj,ha⟩)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedGraphEligibility
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
public def RotatedAngularLabelEligible (ρ : Measure Plane) (X : Set Plane)
    (b : Plane → UnitCircle → ℂ) (n j : ℕ) (axis : ℝ) : Prop :=
  AngularLabelEligible ρ X (fun x u => b x (sourceCircleRotate axis u)) n j
theorem rotated_ineligible_transform_zero {ρ : Measure Plane} {X : Set Plane}
    {b : Plane → UnitCircle → ℂ} {n j : ℕ} {axis : ℝ}
    (h : ¬RotatedAngularLabelEligible ρ X b n j axis) (M r : ℝ) (dir : UnitCircle) :
    rotatedBinSelection n {j} axis dir * sourceAngularTransform ρ X M b r dir = 0 := by
  have hrot : sourceCircleRotate axis (sourceCircleRotate (-axis) dir) = dir := by
    simp only [sourceCircleRotate_add,neg_add_cancel,sourceCircleRotate_zero]
  by_cases hz : circleAngularBin n j (sourceCircleRotate (-axis) dir) = 0
  · simp [rotatedBinSelection,hz]
  · have he := ineligible_symbol_zero_ae h (subset_closure hz)
    simp only [hrot] at he
    have hi : (∫ x in X, Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (dir : Plane) x : ℂ))*b x dir ∂ρ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with x hx
      simp [hx]
    simp only [sourceAngularTransform,hi,smul_zero,mul_zero]
theorem rotated_eligible_label_witness {ρ : Measure Plane} {X : Set Plane}
    (hX : MeasurableSet X) {b : Plane → UnitCircle → ℂ} {n j : ℕ} {axis : ℝ}
    (h : RotatedAngularLabelEligible ρ X b n j axis) (G : Plane → UnitCircle → Prop)
    (hG : ∀ dir, ∀ᵐ x ∂ρ.restrict X, b x dir ≠ 0 → G x dir) :
    ∃ dir, sourceCircleRotate (-axis) dir ∈ tsupport (circleAngularBin n j) ∧
      ∃ x ∈ X, b x dir ≠ 0 ∧ G x dir := by
  obtain ⟨u,hu,x,hx,hb,hgood⟩ := eligible_label_witness hX h
    (fun x u => G x (sourceCircleRotate axis u)) (fun u => hG _)
  refine ⟨sourceCircleRotate axis u,?_,x,hx,hb,hgood⟩
  simpa only [sourceCircleRotate_add,add_neg_cancel,sourceCircleRotate_zero] using hu
public def SourceParentBinEligible (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (b₁ b₂ : Plane → UnitCircle → ℂ) (e : ParentDistanceBinLabel) : Prop :=
  RotatedAngularLabelEligible ρ (X.descendant e.1.1).carrier b₁
    (angularBinCount (graphUncappedAngularScale N sig t)) e.2 (sourceParentAxis X Y) ∧
  RotatedAngularLabelEligible ν (Y.descendant e.1.2).carrier b₂
    (angularBinCount (graphUncappedAngularScale N sig t)) e.2 (sourceParentAxis X Y)
public noncomputable def sourceParentEligibleBinLabels (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (n : ℕ) (b₁ b₂ : Plane → UnitCircle → ℂ) : Finset ParentDistanceBinLabel := by
  classical
  exact (sourceParentBinLabels N sig t X Y ρ ν n).filter (SourceParentBinEligible N sig t X Y ρ ν b₁ b₂)
theorem sourceParentBinIntegrand_zero_of_ineligible (N : ℕ) (sig t : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ) (e : ParentDistanceBinLabel)
    (he : ¬SourceParentBinEligible N sig t X Y ρ ν b₁ b₂ e) (z : ℝ × UnitCircle) :
    sourceParentBinIntegrand N sig t X Y ρ ν M₁ M₂ b₁ b₂ e z = 0 := by
  classical
  unfold SourceParentBinEligible at he
  push Not at he
  by_cases h₁ : RotatedAngularLabelEligible ρ (X.descendant e.1.1).carrier b₁
      (angularBinCount (graphUncappedAngularScale N sig t)) e.2 (sourceParentAxis X Y)
  · have hz := rotated_ineligible_transform_zero (he h₁) M₂ z.1 z.2
    rcases mul_eq_zero.mp hz with hb | hv
    · simp [sourceParentBinIntegrand,distanceBinIntegrand,hb]
    · simp [sourceParentBinIntegrand,distanceBinIntegrand,hv]
  · have hz := rotated_ineligible_transform_zero h₁ M₁ z.1 z.2
    rcases mul_eq_zero.mp hz with hb | hu
    · simp [sourceParentBinIntegrand,distanceBinIntegrand,hb]
    · simp [sourceParentBinIntegrand,distanceBinIntegrand,hu]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.EligibleDistanceGraphSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem sourceParentGraphTerm_zero_of_ineligible (N : ℕ) (sig t v : ℝ) (X Y : DyadicSquare)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel)
    (he : ¬SourceParentBinEligible N sig t X Y ρ ν b₁ b₂ e ∨
      ¬SourceParentBinEligible N sig t X Y ρ ν b₁ b₂ f) :
    sourceParentGraphTerm N sig t v X Y ρ ν M₁ M₂ b₁ b₂ Ψ e f = 0 := by
  simp only [sourceParentGraphTerm,graphOriginalTerm,← distanceBinIntegrand_cross]
  change ((2:ℝ)^v)⁻¹ • (∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) •
    (sourceParentBinIntegrand N sig t X Y ρ ν M₁ M₂ b₁ b₂ e (r,u) *
      conj (sourceParentBinIntegrand N sig t X Y ρ ν M₁ M₂ b₁ b₂ f (r,w)))
      ∂sourceArcLength ∂sourceArcLength) = 0
  rcases he with he | hf
  · simp only [sourceParentBinIntegrand_zero_of_ineligible N sig t X Y ρ ν M₁ M₂ b₁ b₂ e he,
      zero_mul,smul_zero,integral_zero]
  · simp only [sourceParentBinIntegrand_zero_of_ineligible N sig t X Y ρ ν M₁ M₂ b₁ b₂ f hf,
      map_zero,mul_zero,smul_zero,integral_zero]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceEligibleIndices
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def distanceSlotBin (j k : ℕ) (l : Fin 4) : ℕ := ![j,j,k,k] l
public def GraphDistanceIndexEligible (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (β γ : Plane → UnitCircle → ℂ) (m : ℕ) (axis : ℝ) (e : GraphNonedgeIndex) : Prop :=
  ∀ l : Fin 4, RotatedAngularLabelEligible (![ρ,ν,ν,ρ] l)
    (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier (![β,γ,γ,β] l)
    m (distanceSlotBin e.2.1.1 e.2.1.2 l) axis
public noncomputable def graphDistanceEligibleIndices (I : Finset GraphNonedgeIndex)
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (m : ℕ) (axis : ℝ) : Finset GraphNonedgeIndex := by
  classical
  exact I.filter (GraphDistanceIndexEligible Q₁ Q₂ ρ ν β γ m axis)
theorem sourceParentGraphIndex_eligible_iff (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (N : ℕ) (sig t : ℝ) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (e f : ParentDistanceBinLabel) :
    GraphDistanceIndexEligible Q₁ Q₂ ρ ν β γ (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)) (sourceParentGraphIndex A B (e,f)) ↔
    SourceParentBinEligible N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν β γ e ∧
    SourceParentBinEligible N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν β γ f := by
  simp [GraphDistanceIndexEligible,SourceParentBinEligible,Fin.forall_fin_succ,
    graphQuadCells,graphQuadPath,sourceParentGraphIndex,distanceSlotBin,DyadicSquare.descendant_append,and_comm,and_left_comm,and_assoc]
theorem sourceParentGraphIndex_original_term (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (N : ℕ) (sig t v : ℝ) (ρ ν : Measure Plane) (M₁ M₂ : ℝ)
    (β γ : Plane → UnitCircle → ℂ) (Ψ : ℝ → ℝ) (e f : ParentDistanceBinLabel) :
    graphOriginalTerm ![ρ,ν,ν,ρ]
      (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] (sourceParentGraphIndex A B (e,f)).1 l).carrier)
      ![M₁,M₂,M₂,M₁] ![β,γ,γ,β] true (sourceParentGraphIndex A B (e,f)).2.2
      (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)) (graphUncappedAngularScale N sig t) v
      (sourceParentGraphIndex A B (e,f)).2.1.1 (sourceParentGraphIndex A B (e,f)).2.1.2 Ψ =
    sourceParentGraphTerm N sig t v (Q₁.descendant A) (Q₂.descendant B) ρ ν M₁ M₂ β γ Ψ e f := by
  unfold sourceParentGraphTerm
  simp only [sourceParentGraphIndex_cells]
  congr 1
  funext l
  fin_cases l <;> rfl
theorem graphOriginalDistanceSum_eligible (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (N n : ℕ) (sig t θ v : ℝ) (hθ : θ = graphUncappedAngularScale N sig t)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (β γ : Plane → UnitCircle → ℂ) (Ψ : ℝ → ℝ)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B) :
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ![ρ,ν,ν,ρ]
      (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier) ![M₁,M₂,M₂,M₁] ![β,γ,γ,β]
      true e.2.2 (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)) θ v e.2.1.1 e.2.1.2 Ψ
    (∑ e ∈ I, F e) = ∑ e ∈ graphDistanceEligibleIndices I Q₁ Q₂ ρ ν β γ (angularBinCount θ)
      (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)), F e := by
  classical
  subst θ
  dsimp only
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  have hnot : ¬GraphDistanceIndexEligible Q₁ Q₂ ρ ν β γ (angularBinCount (graphUncappedAngularScale N sig t))
      (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)) e := by
    intro hh
    exact hn (Finset.mem_filter.mpr ⟨he,hh⟩)
  obtain ⟨⟨e,f⟩,_,rfl⟩ := Finset.mem_image.mp (hI he)
  rw [sourceParentGraphIndex_eligible_iff] at hnot
  rw [sourceParentGraphIndex_original_term]
  exact sourceParentGraphTerm_zero_of_ineligible N sig t v (Q₁.descendant A) (Q₂.descendant B)
    ρ ν M₁ M₂ β γ Ψ e f (not_and_or.mp hnot)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DistancePairDegree
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def distancePairCells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath) :
    Fin 4 → DyadicSquare :=
  ![Q₁.descendant row.1,Q₂.descendant col.1,Q₂.descendant row.2,Q₁.descendant col.2]
theorem distance_pair_fiber_card (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.2 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p true plus (distancePairCells Q₁ Q₂ row c) q)
    (P : CellPath) :
    ((C.filter (fun c => c.1 = P)).card : ℝ) ≤ 144*((2:ℝ)^N)^(60*sig) := by
  classical
  let F := C.filter (fun c => c.1 = P)
  by_cases hn : F.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hn
    have hproj : (F.image Prod.snd).card = F.card := by
      apply Finset.card_image_iff.mpr
      intro c hc b hb he
      exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hb).2.symm) he
    rw [← show F.card = (C.filter (fun c => c.1 = P)).card from rfl,← hproj]
    apply graph_unit_center_fiber_card Q₁ hQ₁ N p hsig (F.image Prod.snd)
      (by
        intro b hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        exact hlen c (Finset.mem_filter.mp hc).1)
      (Q₁.descendant c₀.2).center
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have h0 := (hedge c₀ (Finset.mem_filter.mp hc₀).1).1
    have h1 := (hedge c (Finset.mem_filter.mp hc).1).1
    have he : c.1 = c₀.1 := (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc₀).2.symm
    simp only [distancePairCells,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at h0 h1
    rw [he] at h1
    have hh := graphB_two_edges_close _ _ _ _ _ _ (graphSourceSign_cases true plus) h1 h0
    simpa only [dist_sub_left] using hh
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (F.card : ℝ) ≤ _
    rw [hz,Finset.card_empty,Nat.cast_zero]
    positivity
theorem distance_pair_card_of_projection (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.2 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p true plus (distancePairCells Q₁ Q₂ row c) q)
    (b : ℝ) (hproj : ((C.image Prod.fst).card : ℝ) ≤ b) :
    (C.card : ℝ) ≤ b*(144*((2:ℝ)^N)^(60*sig)) := by
  classical
  have he := Finset.card_eq_sum_card_image Prod.fst C
  calc
    _ = ∑ P ∈ C.image Prod.fst, ((C.filter (fun c => c.1 = P)).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ _P ∈ C.image Prod.fst, 144*((2:ℝ)^N)^(60*sig) :=
      Finset.sum_le_sum (fun P _ => distance_pair_fiber_card Q₁ Q₂ hQ₁ N p hsig plus q row C hlen hedge P)
    _ = ((C.image Prod.fst).card : ℝ)*(144*((2:ℝ)^N)^(60*sig)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hproj (by positivity)
theorem distance_pair_first_fiber_card (Q₁ Q₂ : DyadicSquare) (hQ₂ : Q₂.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.1 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p true plus (distancePairCells Q₁ Q₂ row c) q)
    (P : CellPath) :
    ((C.filter (fun c => c.2 = P)).card : ℝ) ≤ 144*((2:ℝ)^N)^(60*sig) := by
  classical
  let F := C.filter (fun c => c.2 = P)
  by_cases hn : F.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hn
    have hproj : (F.image Prod.fst).card = F.card := by
      apply Finset.card_image_iff.mpr
      intro c hc b hb he
      exact Prod.ext he ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hb).2.symm)
    rw [← show F.card = (C.filter (fun c => c.2 = P)).card from rfl,← hproj]
    apply graph_unit_center_fiber_card Q₂ hQ₂ N p hsig (F.image Prod.fst)
      (by
        intro b hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        exact hlen c (Finset.mem_filter.mp hc).1)
      (Q₂.descendant c₀.1).center
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    have h0 := (hedge c₀ (Finset.mem_filter.mp hc₀).1).1
    have h1 := (hedge c (Finset.mem_filter.mp hc).1).1
    have he : c.2 = c₀.2 := (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hc₀).2.symm
    simp only [distancePairCells,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] at h0 h1
    rw [he] at h1
    have hh := graphA_two_edges_close _ _ _ _ _ _ h1 h0
    simpa only [dist_sub_left] using hh
  · have hz : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (F.card : ℝ) ≤ _
    rw [hz,Finset.card_empty,Nat.cast_zero]
    positivity
theorem distance_pair_card_of_second_projection (Q₁ Q₂ : DyadicSquare) (hQ₂ : Q₂.side = 1)
    (N p : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (plus : Bool) (q : UnitCircle × UnitCircle)
    (row : CellPath × CellPath) (C : Finset (CellPath × CellPath))
    (hlen : ∀ c ∈ C, c.1 ∈ dyadicPaths p)
    (hedge : ∀ c ∈ C, GraphRetainedEdge N sig p true plus (distancePairCells Q₁ Q₂ row c) q)
    (b : ℝ) (hproj : ((C.image Prod.snd).card : ℝ) ≤ b) :
    (C.card : ℝ) ≤ b*(144*((2:ℝ)^N)^(60*sig)) := by
  classical
  have he := Finset.card_eq_sum_card_image Prod.snd C
  calc
    _ = ∑ P ∈ C.image Prod.snd, ((C.filter (fun c => c.2 = P)).card : ℝ) := by exact_mod_cast he
    _ ≤ ∑ _P ∈ C.image Prod.snd, 144*((2:ℝ)^N)^(60*sig) :=
      Finset.sum_le_sum (fun P _ => distance_pair_first_fiber_card Q₁ Q₂ hQ₂ N p hsig plus q row C hlen hedge P)
    _ = ((C.image Prod.snd).card : ℝ)*(144*((2:ℝ)^N)^(60*sig)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hproj (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceMatrixData
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public def distanceMatrixIndex (row col : CellPath × CellPath) (j b : ℕ) (plus : Bool) : GraphNonedgeIndex :=
  (((row.1,col.1),(row.2,col.2)),((j,b),plus))
public noncomputable def distanceMatrixNeighbors (I : Finset GraphNonedgeIndex) (p j b : ℕ)
    (plus reverse : Bool) (row : CellPath × CellPath) : Finset (CellPath × CellPath) := by
  classical
  exact ((dyadicPaths p) ×ˢ (dyadicPaths p)).filter (fun col =>
    (if reverse then distanceMatrixIndex col row j b plus else distanceMatrixIndex row col j b plus) ∈ I)
theorem sourceParentGraphIndices_occupied
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (A B : CellPath) (N a n : ℕ) (sig t : ℝ)
    (hA : A.length = a) (hB : B.length = a)
    {e : GraphNonedgeIndex}
    (he : e ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    (l : Fin 4) :
    graphQuadPath e.1 l ∈ occupiedAnchorPaths (![Q₁,Q₂,Q₂,Q₁] l) (![ρ,ν,ν,ρ] l) (a+n) := by
  classical
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨he,hf⟩ := Finset.mem_product.mp hef
  obtain ⟨heP,heQ,_⟩ := sourceParentBinLabels_spec he
  obtain ⟨hfP,hfQ,_⟩ := sourceParentBinLabels_spec hf
  have happ (Q : DyadicSquare) (μ : Measure Plane) (P c : CellPath)
      (hP : P.length = a) (hc : c ∈ occupiedAnchorPaths (Q.descendant P) μ n) :
      P++c ∈ occupiedAnchorPaths Q μ (a+n) := by
    obtain ⟨hc,hpos⟩ := Finset.mem_filter.mp hc
    have hl := (mem_dyadicPaths _ _).mp hc
    apply Finset.mem_filter.mpr
    exact ⟨by simp [mem_dyadicPaths,hP,hl],by simpa only [DyadicSquare.descendant_append] using hpos⟩
  fin_cases l
  · exact happ Q₁ ρ A e.1.1 hA heP
  · exact happ Q₂ ν B e.1.2 hB heQ
  · exact happ Q₂ ν B f.1.2 hB hfQ
  · exact happ Q₁ ρ A f.1.1 hA hfP
theorem sourceParentGraphIndices_activity
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (A B : CellPath) (N n : ℕ) (sig t : ℝ)
    {e : GraphNonedgeIndex}
    (he : e ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B) :
    let P := graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1
    let θ := graphUncappedAngularScale N sig t
    let X := Q₁.descendant A
    let Y := Q₂.descendant B
    AngularBinActive (angularBinCount θ) e.2.1.1 (sourceCenteredCellDirection X Y (P 0) (P 1)) (3*θ) ∧
    AngularBinActive (angularBinCount θ) e.2.1.2 (sourceCenteredCellDirection X Y (P 3) (P 2)) (3*θ) := by
  classical
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp he
  dsimp only
  simp only [sourceParentGraphIndex_cells]
  exact ⟨sourceParentBinLabels_activity (Finset.mem_product.mp hef).1,
    sourceParentBinLabels_activity (Finset.mem_product.mp hef).2⟩
theorem distanceMatrix_cells (Q₁ Q₂ : DyadicSquare) (row col : CellPath × CellPath)
    (j b : ℕ) (plus : Bool) :
    graphQuadCells ![Q₁,Q₂,Q₂,Q₁] (distanceMatrixIndex row col j b plus).1 =
      distancePairCells Q₁ Q₂ row col := by
  funext l
  fin_cases l <;> rfl
theorem graphRetainedDistance_reversal (N : ℕ) (sig p : ℝ) (plus : Bool)
    (P : Fin 4 → DyadicSquare) (q : UnitCircle × UnitCircle) :
    GraphRetainedEdge N sig p true plus ![P 1,P 0,P 3,P 2] q ↔
      GraphRetainedEdge N sig p true plus P q := by
  have he : ∀ (z s : ℝ) (v w : Plane), graphA z (-v)+s • graphB z (-w) = -(graphA z v+s • graphB z w) := by
    intro z s v w
    ext l
    fin_cases l <;> simp [graphA,graphB,quarterTurn] <;> ring
  simp only [GraphRetainedEdge,Bool.true_eq_false,false_implies, and_true,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  rw [show (P 1).center-(P 0).center = -((P 0).center-(P 1).center) by abel,
    show (P 3).center-(P 2).center = -((P 2).center-(P 3).center) by abel,he,norm_neg]
public noncomputable def sourceRetainedDistanceIndices
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n N : ℕ) (sig t θ : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) : Finset GraphNonedgeIndex :=
  graphDistanceEligibleIndices (graphRetainedIndices
    (sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    N sig (a+n) true ![Q₁,Q₂,Q₂,Q₁] rep)
    Q₁ Q₂ ρ ν β γ (angularBinCount θ) (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B))
theorem sourceRetainedDistanceIndices_data
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (β γ : Plane → UnitCircle → ℂ)
    (A B : CellPath) (a n N : ℕ) (sig t θ : ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) {e : GraphNonedgeIndex}
    (he : e ∈ sourceRetainedDistanceIndices Q₁ Q₂ ρ ν β γ A B a n N sig t θ rep) :
    e ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B ∧
    GraphRetainedEdge N sig (a+n) true e.2.2 (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1) (rep e.2) ∧
    GraphDistanceIndexEligible Q₁ Q₂ ρ ν β γ (angularBinCount θ)
      (sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)) e := by
  classical
  obtain ⟨he,hel⟩ := Finset.mem_filter.mp he
  obtain ⟨he,hr⟩ := Finset.mem_filter.mp he
  exact ⟨he,hr,hel⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.RotatedParallelCandidates
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem rotated_parallel_candidates_le_good_test
    (Q : DyadicSquare) (hQ : 0 < Q.side) (hQs : Q.side ≤ 1) (ρ : Measure Plane)
    (g p : ℕ) (A : CellPath) (hA : A.length = g) (S : Finset CellPath)
    (hS : S ⊆ occupiedAnchorPaths Q ρ p)
    (hparent : ∀ c ∈ S, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier)
    (z : Plane) (u : UnitCircle) {θ b W threshold : ℝ} (hθ : 0 < θ) (hcap : θ ≤ 2*Real.pi)
    (axis : ℝ) (j : ℕ) (hu : sourceCircleRotate (-axis) u ∈ tsupport (circleAngularBin (angularBinCount θ) j))
    (hstrip : ∀ c ∈ S, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ b)
    (hwidth : 2*b+(2/(2:ℝ)^g)*(4*θ) ≤ W) (hthreshold : 0 ≤ threshold)
    (hgood : ∀ c ∈ S, ∃ w, sourceCircleRotate (-axis) w ∈ tsupport (circleAngularBin (angularBinCount θ) j) ∧
      w ∈ parallelGoodSet Q ρ g p c W threshold) :
    (S.card : ℝ) ≤ threshold := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨c₀,hc₀⟩ := hne
    obtain ⟨w,hw,hgoodw⟩ := hgood c₀ hc₀
    have hside : (Q.descendant A).side ≤ 1/(2:ℝ)^g := by
      rw [DyadicSquare.descendant_side,hA]
      exact div_le_div_of_nonneg_right hQs (by positivity)
    have hd (c : CellPath) (hc : c ∈ S) :
        dist (Q.descendant c).center (Q.descendant c₀).center ≤ 2/(2:ℝ)^g := by
      apply ((Q.descendant A).dist_le (Q.descendant_side_pos hQ A).le
        (hparent c hc ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c)))
        (hparent c₀ hc₀ ((Q.descendant c₀).center_mem (Q.descendant_side_pos hQ c₀)))).trans
      exact (mul_le_mul_of_nonneg_left hside (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    have hsub : S ⊆ (parallelTestCells Q ρ g p c₀).filter (fun c =>
        |planeDot ((Q.descendant c).center-(Q.descendant c₀).center) (quarterTurn (w:Plane))| ≤ W) := by
      intro c hc
      obtain ⟨hlen,hocc⟩ := Finset.mem_filter.mp (hS hc)
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨hlen,hocc,?_⟩
        exact (hd c hc).trans_lt (div_lt_div_of_pos_right (by norm_num : (2:ℝ) < 10) (by positivity))
      · exact (common_strip_relative_bound z (Q.descendant c).center (Q.descendant c₀).center u w
          (by positivity) (by positivity) (hstrip c hc) (hstrip c₀ hc₀) (hd c hc)
          (by simpa only [sourceCircleRotate_dist] using
            circleAngularBin_scale_diameter hθ hcap j hu hw)).trans hwidth
    have hcard : S.card ≤ parallelTestCount Q ρ g p c₀ W (w:Plane) := Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard).trans hgoodw
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa only [Finset.card_empty,Nat.cast_zero] using hthreshold
theorem uniform_inherited_rotated_parallel_candidates {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ), ∀ e ∈ S, ∀ a p : ℕ,
    d e = .parallel a p → a ≤ p → p ≤ N →
    ∀ A : CellPath, A.length = a → ∀ C : Finset CellPath,
    C ⊆ occupiedAnchorPaths Q ρ p →
    (∀ c ∈ C, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier) →
    ∀ (z : Plane) (u : UnitCircle) (θ b axis : ℝ), 0 < θ → θ ≤ 2*Real.pi →
    ∀ j : ℕ, sourceCircleRotate (-axis) u ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    (∀ c ∈ C, |inner ℝ (quarterTurn (u:Plane)) (z-(Q.descendant c).center)| ≤ b) →
    2*b+(2/(2:ℝ)^a)*(4*θ) ≤ sourceAngularWidth N sig J (i+1) p →
    (∀ c ∈ C, RotatedAngularLabelEligible ρ (Q.descendant c).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) (angularBinCount θ) j axis) →
    (C.card : ℝ) ≤ ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)) := by
  obtain ⟨N₀,hgood⟩ := uniform_inheritedCircleSymbol_good hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i h e he a p hd hap hp A hA C hC hparent
    z u θ b axis hθ hcap j hu hstrip hwidth hel
  apply rotated_parallel_candidates_le_good_test Q (by rw [hQ]; norm_num) hQ.le ρ a p A hA C hC hparent
    z u hθ hcap axis j hu hstrip hwidth (by positivity)
  intro c hc
  obtain ⟨w,hw,x,hx,hn,_⟩ := rotated_eligible_label_witness (Q.descendant c).measurable
    (hel c hc) (fun _ _ => True) (fun _ => Filter.Eventually.of_forall (fun _ _ => True.intro))
  refine ⟨w,hw,?_⟩
  have hg := hgood N hN S d k Q hQ ρ m lam i h e he
    (by simpa only [hd,ValidDescriptor] using And.intro hap hp)
    c (by simpa only [hd,descriptorAnchor] using hC hc) x hx w hn
  simpa only [hd,descriptorGoodSet] using hg
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceCandidateWidth
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_distance_candidate_width {sig : ℝ} (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a p J i : ℕ, 0 < J → i < J →
    ∀ c₀ : ℝ, 0 < c₀ →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    2*(14028*(2:ℝ)^(-(a:ℝ))*θ)+(2/(2:ℝ)^a)*(4*θ) ≤
      sourceAngularWidth N sig J (i+1) p := by
  obtain ⟨N₁,hsmall⟩ := graph_representative_error_small hsig (C := 28064) (by norm_num)
  obtain ⟨N₂,hwidth⟩ := uniform_product_candidate_width hsig
  refine ⟨max N₁ N₂,?_⟩
  intro N hN a p J i hJ hi c₀ hc
  dsimp only
  let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
  have hθ : 0 ≤ θ := (graphAngularScale_pos N sig _ hc).le
  have hs := hsmall N ((le_max_left _ _).trans hN) a p θ
    (28064*(2:ℝ)^(-(a:ℝ))) hθ (by positivity) (min_le_right _ _) le_rfl
  have hw := hwidth N ((le_max_right _ _).trans hN) a a p J i le_rfl hJ hi c₀ hc
  have he : 2*(14028*(2:ℝ)^(-(a:ℝ))*θ)+(2/(2:ℝ)^a)*(4*θ) =
      θ*(28064*(2:ℝ)^(-(a:ℝ))) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    ring
  rw [he]
  have hp : 0 ≤ (2:ℝ)^(-(p:ℝ)) := by positivity
  have hS : 0 ≤ graphNonedgeThreshold N sig p := by unfold graphNonedgeThreshold; positivity
  have hv : 0 ≤ (2/(2:ℝ)^a)*(4*θ) := by positivity
  change 20*(2:ℝ)^(-(p:ℝ))+_ ≤ graphNonedgeThreshold N sig p/2 at hs
  change 2*(5*graphNonedgeThreshold N sig p)+(2/(2:ℝ)^a)*(4*θ) ≤ _ at hw
  linarith
theorem uniform_inherited_distance_candidates {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (d : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ), i < J → ∀ h : Plane → ℂ, ∀ e ∈ S, ∀ a p : ℕ,
    d e = .parallel a p → a ≤ p → p ≤ N →
    ∀ A : CellPath, A.length = a → ∀ C : Finset CellPath,
    C ⊆ occupiedAnchorPaths Q ρ p →
    (∀ c ∈ C, (Q.descendant c).carrier ⊆ (Q.descendant A).carrier) →
    ∀ X Y : DyadicSquare, 0 < X.side → 0 < Y.side →
    X.side ≤ (2:ℝ)^(-(a:ℝ)) → Y.side ≤ (2:ℝ)^(-(a:ℝ)) →
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    (Q.descendant A).carrier ⊆ X.carrier ∪ Y.carrier →
    ∀ z ∈ X.carrier ∪ Y.carrier, ∀ (u : UnitCircle) (axis c₀ : ℝ),
    0 < c₀ → c₀ ≤ 2*Real.pi →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    ∀ (j : ℕ) (flip : Bool),
    sourceCircleRotate (-axis) u ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    (∀ c ∈ C, AngularBinActive (angularBinCount θ) j
      (sourceCircleRotate (-axis) (if flip then sourceRadialUnit z (Q.descendant c).center
        else sourceRadialUnit (Q.descendant c).center z)) (3*θ)) →
    (∀ c ∈ C, RotatedAngularLabelEligible ρ (Q.descendant c).carrier
      (inheritedCircleSymbol S d k Q ρ m N lam sig J i h) (angularBinCount θ) j axis) →
    (C.card : ℝ) ≤ ((2:ℝ)^N)^(height (fun t : ℕ => m t-(t:ℝ)/(N:ℝ)) a p+2000*(lam+sig)) := by
  obtain ⟨N₁,hcount⟩ := uniform_inherited_rotated_parallel_candidates hsig hJ
  obtain ⟨N₂,hwidth⟩ := uniform_distance_candidate_width hsig
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i hi h e he a p hd hap hp A hA C hC hparent
    X Y hX hY hXa hYa hsep hAY z hz u axis c₀ hc hcap
  dsimp only
  intro j flip hu ha hel
  let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
  have hθ := graphAngularScale_pos N sig ((p:ℝ)-a) hc
  have hθcap := (min_le_left c₀ (graphUncappedAngularScale N sig ((p:ℝ)-a))).trans hcap
  apply hcount N ((le_max_left _ _).trans hN) S d k Q hQ ρ m lam i h e he a p hd hap hp A hA C hC hparent
    z u θ (14028*(2:ℝ)^(-(a:ℝ))*θ) axis hθ hθcap j hu ?_
    (hwidth N ((le_max_right _ _).trans hN) a p J i hJ hi c₀ hc) hel
  intro c hcC
  have hcY := hAY (hparent c hcC ((Q.descendant c).center_mem (Q.descendant_side_pos (by rw [hQ]; norm_num) c)))
  have hdist := dyadic_two_parent_diameter X Y hX hY hXa hYa hsep hz hcY
  have hdirection := active_rotated_bin_direction_bound hθ hθcap axis j _ u hu (ha c hcC)
  cases flip
  · exact (radial_perpendicular_bound z (Q.descendant c).center u hdist hdirection).trans_eq (by ring)
  · have hh := radial_perpendicular_bound (Q.descendant c).center z u
      (by simpa only [dist_comm] using hdist) hdirection
    rw [show (Q.descendant c).center-z = -(z-(Q.descendant c).center) by abel,
      inner_neg_right,abs_neg] at hh
    exact hh.trans_eq (by ring)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.UniformDistancePairDegree
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_inherited_distance_pair_degree {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ) (lam : ℝ) (i : ℕ), i < J →
    ∀ (h : Fin 2 → Plane → ℂ) (e : ∀ l, ι l), (∀ l, e l ∈ S l) →
    ∀ a p : ℕ, (∀ l, d l (e l) = .parallel a p) → a ≤ p → p ≤ N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    dist X.center Y.center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    ∀ (row : CellPath × CellPath) (C : Finset (CellPath × CellPath)),
    ((Q 0).descendant row.1).center ∈ X.carrier ∪ Y.carrier →
    ((Q 1).descendant row.2).center ∈ X.carrier ∪ Y.carrier →
    (∀ c ∈ C, c.1 ∈ occupiedAnchorPaths (Q 1) (ρ 1) p) →
    (∀ c ∈ C, c.2 ∈ occupiedAnchorPaths (Q 0) (ρ 0) p) →
    (∀ c ∈ C, ((Q 1).descendant c.1).carrier ⊆ Y.carrier) →
    (∀ c ∈ C, ((Q 0).descendant c.2).carrier ⊆ X.carrier) →
    ∀ axis c₀ : ℝ, 0 < c₀ → c₀ ≤ 2*Real.pi →
    let θ := graphAngularScale N sig ((p:ℝ)-a) c₀
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (m l) N lam sig J i (h l)
    ∀ (j b : ℕ) (flip plus : Bool) (q : UnitCircle × UnitCircle),
    sourceCircleRotate (-axis) q.1 ∈ tsupport (circleAngularBin (angularBinCount θ) j) →
    sourceCircleRotate (-axis) q.2 ∈ tsupport (circleAngularBin (angularBinCount θ) b) →
    (∀ c ∈ C, AngularBinActive (angularBinCount θ) j (sourceCircleRotate (-axis)
      (if flip then sourceRadialUnit ((Q 0).descendant row.1).center ((Q 1).descendant c.1).center
       else sourceRadialUnit ((Q 1).descendant c.1).center ((Q 0).descendant row.1).center)) (3*θ)) →
    (∀ c ∈ C, AngularBinActive (angularBinCount θ) b (sourceCircleRotate (-axis)
      (if !flip then sourceRadialUnit ((Q 1).descendant row.2).center ((Q 0).descendant c.2).center
       else sourceRadialUnit ((Q 0).descendant c.2).center ((Q 1).descendant row.2).center)) (3*θ)) →
    (∀ c ∈ C, RotatedAngularLabelEligible (ρ 1) ((Q 1).descendant c.1).carrier (β 1) (angularBinCount θ) j axis) →
    (∀ c ∈ C, RotatedAngularLabelEligible (ρ 0) ((Q 0).descendant c.2).carrier (β 0) (angularBinCount θ) b axis) →
    (∀ c ∈ C, GraphRetainedEdge N sig p true plus (distancePairCells (Q 0) (Q 1) row c) q) →
    (C.card : ℝ) ≤ 144*((2:ℝ)^N)^(min (height (fun t : ℕ => m 0 t-(t:ℝ)/(N:ℝ)) a p)
      (height (fun t : ℕ => m 1 t-(t:ℝ)/(N:ℝ)) a p)+2000*(lam+sig)+60*sig) := by
  classical
  obtain ⟨N₀,hcount⟩ := uniform_inherited_distance_candidates hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i hi h e he a p hd hap hp A B hA hB
  try dsimp only
  intro hsep row C hr₁ hr₂ ho₁ ho₂ hc₁ hc₂ axis c₀ hc hcap
  try dsimp only
  intro j b flip plus q hu hw ha₁ ha₂ hel₁ hel₂ hedge
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hside (l : Fin 2) (D : CellPath) (hD : D.length = a) :
      ((Q l).descendant D).side ≤ (2:ℝ)^(-(a:ℝ)) := by
    rw [DyadicSquare.descendant_side,hD,hQ l,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have h₁ := hcount N hN (S 1) (d 1) (k 1) (Q 1) (hQ 1) (ρ 1) (m 1) lam i hi (h 1) (e 1) (he 1)
    a p (hd 1) hap hp B hB (C.image Prod.fst)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact ho₁ v hv)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hc₁ v hv)
    ((Q 0).descendant A) ((Q 1).descendant B)
    ((Q 0).descendant_side_pos (hQp 0) A) ((Q 1).descendant_side_pos (hQp 1) B)
    (hside 0 A hA) (hside 1 B hB) hsep (fun _ hx => Or.inr hx)
    ((Q 0).descendant row.1).center hr₁ q.1 axis c₀ hc hcap j flip hu
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact ha₁ v hv)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hel₁ v hv)
  have h₂ := hcount N hN (S 0) (d 0) (k 0) (Q 0) (hQ 0) (ρ 0) (m 0) lam i hi (h 0) (e 0) (he 0)
    a p (hd 0) hap hp A hA (C.image Prod.snd)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact ho₂ v hv)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hc₂ v hv)
    ((Q 0).descendant A) ((Q 1).descendant B)
    ((Q 0).descendant_side_pos (hQp 0) A) ((Q 1).descendant_side_pos (hQp 1) B)
    (hside 0 A hA) (hside 1 B hB) hsep (fun _ hx => Or.inl hx)
    ((Q 1).descendant row.2).center hr₂ q.2 axis c₀ hc hcap b (!flip) hw
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact ha₂ v hv)
    (by intro c hc; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc; exact hel₂ v hv)
  let H₀ := height (fun t : ℕ => m 0 t-(t:ℝ)/(N:ℝ)) a p
  let H₁ := height (fun t : ℕ => m 1 t-(t:ℝ)/(N:ℝ)) a p
  have hn₁ := fun c hc => (Finset.mem_filter.mp (ho₁ c hc)).1
  have hn₂ := fun c hc => (Finset.mem_filter.mp (ho₂ c hc)).1
  rcases le_total H₀ H₁ with hmin | hmin
  · have hh := distance_pair_card_of_second_projection (Q 0) (Q 1) (hQ 1) N p hsig.le plus q row C hn₁ hedge _ h₂
    apply hh.trans_eq
    rw [min_eq_left hmin,mul_left_comm,← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
  · have hh := distance_pair_card_of_projection (Q 0) (Q 1) (hQ 0) N p hsig.le plus q row C hn₂ hedge _ h₁
    apply hh.trans_eq
    rw [min_eq_right hmin,mul_left_comm,← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualDistanceDegrees
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def activeDistanceMatrixNeighbors (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ axis : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    Finset (CellPath × CellPath) := by
  classical
  exact if (tsupport (graphSourceWeight true plus axis (angularBinCount θ) j b)).Nonempty
    then distanceMatrixNeighbors I p j b plus reverse row else ∅
theorem uniform_actual_distance_degrees {sig κ c₀ : ℝ} (hsig : 0 < sig)
    (hgap : 10*sig < κ) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ) (lam : ℝ) (i : ℕ), i < J →
    ∀ (h : Fin 2 → Plane → ℂ) (e : ∀ l, ι l), (∀ l, e l ∈ S l) →
    ∀ a n : ℕ, (∀ l, d l (e l) = .parallel a (a+n)) → a+n ≤ N → κ*N ≤ (n:ℝ) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let t : ℝ := (a+n:ℕ)-a
    let θ := graphAngularScale N sig t c₀
    let axis := sourceParentAxis ((Q 0).descendant A) ((Q 1).descendant B)
    let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) true e.2 axis e.1.1 e.1.2
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (m l) N lam sig J i (h l)
    let I := sourceRetainedDistanceIndices (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B a n N sig t θ rep
    ∀ (j b : ℕ) (plus reverse : Bool) (row : CellPath × CellPath),
    ((activeDistanceMatrixNeighbors I (a+n) j b θ axis plus reverse row).card : ℝ) ≤
      144*((2:ℝ)^N)^(min (height (fun t : ℕ => m 0 t-(t:ℝ)/(N:ℝ)) a (a+n))
      (height (fun t : ℕ => m 1 t-(t:ℝ)/(N:ℝ)) a (a+n))+2000*(lam+sig)+60*sig) := by
  classical
  obtain ⟨N₁,hcount⟩ := uniform_inherited_distance_pair_degree hsig hJ
  obtain ⟨N₂,hscale⟩ := graphAngularScale_cap_inactive hgap hc
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k Q hQ ρ m lam i hi h e he a n hd hp hlow A B hA hB hsep
  dsimp only
  let t : ℝ := (a+n:ℕ)-a
  let θ := graphAngularScale N sig t c₀
  let axis := sourceParentAxis ((Q 0).descendant A) ((Q 1).descendant B)
  let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
    (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) true e.2 axis e.1.1 e.1.2
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (m l) N lam sig J i (h l)
  let I := sourceRetainedDistanceIndices (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B a n N sig t θ rep
  intro j b plus reverse row
  change ((activeDistanceMatrixNeighbors I (a+n) j b θ axis plus reverse row).card : ℝ) ≤ _
  by_cases hs : (tsupport (graphSourceWeight true plus axis (angularBinCount θ) j b)).Nonempty
  · rw [activeDistanceMatrixNeighbors,if_pos hs]
    have hq : GraphSourceRepresentative true plus axis θ j b (rep ((j,b),plus)) := by
      rcases graphChosenRepresentative_spec (graphAngularScale_pos N sig t hc)
        ((min_le_left _ _).trans hcap) true plus axis j b with hq | hn
      · exact hq
      · exact (hn hs).elim
    have hbins := graphSourceWeight_support_bins true plus axis (angularBinCount θ) j b hq.1
    have hθ : θ = graphUncappedAngularScale N sig t := hscale N ((le_max_right _ _).trans hN) t
      (by simpa [t] using hlow)
    have hsc : graphAngularScale N sig (n:ℝ) c₀ = graphUncappedAngularScale N sig n := by
      simpa [θ,t] using hθ
    have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
    cases reverse
    · let C := distanceMatrixNeighbors I (a+n) j b plus false row
      have hdata (col : CellPath × CellPath) (hc : col ∈ C) :=
        sourceRetainedDistanceIndices_data (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B a n N sig t θ rep
          (show distanceMatrixIndex row col j b plus ∈ I from (Finset.mem_filter.mp hc).2)
      have hocc (col : CellPath × CellPath) (hc : col ∈ C) (l : Fin 4) :=
        sourceParentGraphIndices_occupied (Q 0) (Q 1) (ρ 0) (ρ 1) A B N a n sig t hA hB (hdata col hc).1 l
      have hpar (col : CellPath × CellPath) (hc : col ∈ C) (l : Fin 4) :=
        sourceParentGraphIndices_parent (Q 0) (Q 1) (hQp 0) (hQp 1) A B N n sig t (ρ 0) (ρ 1) (hdata col hc).1 l
      have hact (col : CellPath × CellPath) (hc : col ∈ C) :=
        sourceParentGraphIndices_activity (Q 0) (Q 1) (ρ 0) (ρ 1) A B N n sig t (hdata col hc).1
      by_cases hn : C.Nonempty
      · obtain ⟨col₀,hcol₀⟩ := hn
        have hh := hcount N ((le_max_left _ _).trans hN) S d k Q hQ ρ m lam i hi h e he
          a (a+n) hd (Nat.le_add_right a n) hp A B hA hB hsep row C
          (Or.inl (show ((Q 0).descendant row.1).center ∈ ((Q 0).descendant A).carrier from
            hpar col₀ hcol₀ 0 (((Q 0).descendant row.1).center_mem ((Q 0).descendant_side_pos (hQp 0) row.1))))
          (Or.inr (show ((Q 1).descendant row.2).center ∈ ((Q 1).descendant B).carrier from
            hpar col₀ hcol₀ 2 (((Q 1).descendant row.2).center_mem ((Q 1).descendant_side_pos (hQp 1) row.2))))
          (fun col hc => hocc col hc 1) (fun col hc => hocc col hc 3)
          (fun col hc => hpar col hc 1) (fun col hc => hpar col hc 3)
          axis c₀ hc hcap j b false plus (rep ((j,b),plus)) hbins.1 hbins.2
          (fun col hc => by simpa [hsc,sourceCenteredCellDirection,graphQuadCells,graphQuadPath,distanceMatrixIndex,θ,t,axis,Fin.rev] using (hact col hc).1)
          (fun col hc => by simpa [hsc,sourceCenteredCellDirection,graphQuadCells,graphQuadPath,distanceMatrixIndex,θ,t,axis,Fin.rev] using (hact col hc).2)
          (fun col hc => (hdata col hc).2.2 1) (fun col hc => (hdata col hc).2.2 3)
          (fun col hc => by
            have hr := (hdata col hc).2.1
            rw [distanceMatrix_cells] at hr
            simpa only [Nat.cast_add,distanceMatrixIndex] using hr)
        exact hh
      · change (C.card : ℝ) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
        positivity
    · let C := distanceMatrixNeighbors I (a+n) j b plus true row
      have hdata (col : CellPath × CellPath) (hc : col ∈ C) :=
        sourceRetainedDistanceIndices_data (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B a n N sig t θ rep
          (show distanceMatrixIndex col row j b plus ∈ I from (Finset.mem_filter.mp hc).2)
      have hocc (col : CellPath × CellPath) (hc : col ∈ C) (l : Fin 4) :=
        sourceParentGraphIndices_occupied (Q 0) (Q 1) (ρ 0) (ρ 1) A B N a n sig t hA hB (hdata col hc).1 l
      have hpar (col : CellPath × CellPath) (hc : col ∈ C) (l : Fin 4) :=
        sourceParentGraphIndices_parent (Q 0) (Q 1) (hQp 0) (hQp 1) A B N n sig t (ρ 0) (ρ 1) (hdata col hc).1 l
      have hact (col : CellPath × CellPath) (hc : col ∈ C) :=
        sourceParentGraphIndices_activity (Q 0) (Q 1) (ρ 0) (ρ 1) A B N n sig t (hdata col hc).1
      by_cases hn : C.Nonempty
      · obtain ⟨col₀,hcol₀⟩ := hn
        have hh := hcount N ((le_max_left _ _).trans hN)
          (fun l : Fin 2 => S l.rev) (fun l : Fin 2 => d l.rev) (fun l : Fin 2 => k l.rev)
          (fun l : Fin 2 => Q l.rev) (fun l => hQ l.rev)
          (fun l : Fin 2 => ρ l.rev) (fun l : Fin 2 => m l.rev) lam i hi
          (fun l : Fin 2 => h l.rev) (fun l : Fin 2 => e l.rev) (fun l => he l.rev)
          a (a+n) (fun l => hd l.rev) (Nat.le_add_right a n) hp B A hB hA
          (by simpa only [show (0:Fin 2).rev = 1 from rfl,show (1:Fin 2).rev = 0 from rfl,dist_comm] using hsep) row C
          (Or.inl (show ((Q 1).descendant row.1).center ∈ ((Q 1).descendant B).carrier from
            hpar col₀ hcol₀ 1 (((Q 1).descendant row.1).center_mem ((Q 1).descendant_side_pos (hQp 1) row.1))))
          (Or.inr (show ((Q 0).descendant row.2).center ∈ ((Q 0).descendant A).carrier from
            hpar col₀ hcol₀ 3 (((Q 0).descendant row.2).center_mem ((Q 0).descendant_side_pos (hQp 0) row.2))))
          (fun col hc => hocc col hc 0) (fun col hc => hocc col hc 2)
          (fun col hc => hpar col hc 0) (fun col hc => hpar col hc 2)
          axis c₀ hc hcap j b true plus (rep ((j,b),plus)) hbins.1 hbins.2
          (fun col hc => by simpa [hsc,sourceCenteredCellDirection,graphQuadCells,graphQuadPath,distanceMatrixIndex,θ,t,axis,Fin.rev] using (hact col hc).1)
          (fun col hc => by simpa [hsc,sourceCenteredCellDirection,graphQuadCells,graphQuadPath,distanceMatrixIndex,θ,t,axis,Fin.rev] using (hact col hc).2)
          (fun col hc => (hdata col hc).2.2 0) (fun col hc => (hdata col hc).2.2 2)
          (fun col hc => by
            have hr := (hdata col hc).2.1
            have heq : graphQuadCells ![Q 0,Q 1,Q 1,Q 0] (distanceMatrixIndex col row j b plus).1 =
                ![distancePairCells (Q 1) (Q 0) row col 1,distancePairCells (Q 1) (Q 0) row col 0,
                  distancePairCells (Q 1) (Q 0) row col 3,distancePairCells (Q 1) (Q 0) row col 2] := by
              funext l
              fin_cases l <;> rfl
            rw [heq] at hr
            simpa only [Nat.cast_add,distanceMatrixIndex,show (0:Fin 2).rev = 1 from rfl,show (1:Fin 2).rev = 0 from rfl] using
              (graphRetainedDistance_reversal N sig (a+n) plus _ _).mp hr)
        simpa only [show (0:Fin 2).rev = 1 from rfl,show (1:Fin 2).rev = 0 from rfl,min_comm] using hh
      · change (C.card : ℝ) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
        positivity
  · rw [activeDistanceMatrixNeighbors,if_neg hs,Finset.card_empty,Nat.cast_zero]
    positivity
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DistanceSupportedGraph
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def graphSupportedDistanceIndices (I : Finset GraphNonedgeIndex) (θ axis : ℝ) :
    Finset GraphNonedgeIndex := by
  classical
  exact I.filter (fun e => (tsupport (graphSourceWeight true e.2.2 axis
    (angularBinCount θ) e.2.1.1 e.2.1.2)).Nonempty)
theorem graphOriginalDistanceSum_supported (I : Finset GraphNonedgeIndex)
    (ρ : Fin 4 → Measure Plane) (Q : Fin 4 → DyadicSquare) (M : Fin 4 → ℝ)
    (β : Fin 4 → Plane → UnitCircle → ℂ) (θ axis v : ℝ) (Ψ : ℝ → ℝ) :
    (∑ e ∈ I, graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M β
      true e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ) =
    ∑ e ∈ graphSupportedDistanceIndices I θ axis,
      graphOriginalTerm ρ (fun l => (graphQuadCells Q e.1 l).carrier) M β
        true e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  apply graphOriginalTerm_zero_of_empty_weight_support
  intro hs
  exact hn (Finset.mem_filter.mpr ⟨he,hs⟩)
theorem activeDistanceMatrixNeighbors_eq_supported (I : Finset GraphNonedgeIndex)
    (p j b : ℕ) (θ axis : ℝ) (plus reverse : Bool) (row : CellPath × CellPath) :
    activeDistanceMatrixNeighbors I p j b θ axis plus reverse row =
      distanceMatrixNeighbors (graphSupportedDistanceIndices I θ axis) p j b plus reverse row := by
  classical
  ext col
  cases reverse <;> by_cases hs : (tsupport (graphSourceWeight true plus axis (angularBinCount θ) j b)).Nonempty <;>
    simp [activeDistanceMatrixNeighbors,distanceMatrixNeighbors,graphSupportedDistanceIndices,distanceMatrixIndex,hs]
theorem sourceRetainedDistance_original_sum (Q₁ Q₂ : DyadicSquare) (A B : CellPath)
    (N a n : ℕ) (sig t θ v : ℝ) (hθ : θ = graphUncappedAngularScale N sig t)
    (ρ ν : Measure Plane) (M₁ M₂ : ℝ) (β γ : Plane → UnitCircle → ℂ) (Ψ : ℝ → ℝ)
    (rep : (ℕ × ℕ) × Bool → UnitCircle × UnitCircle) :
    let axis := sourceParentAxis (Q₁.descendant A) (Q₂.descendant B)
    let I := graphRetainedIndices
      (sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
      N sig (a+n) true ![Q₁,Q₂,Q₂,Q₁] rep
    let H := graphSupportedDistanceIndices
      (sourceRetainedDistanceIndices Q₁ Q₂ ρ ν β γ A B a n N sig t θ rep) θ axis
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ![ρ,ν,ν,ρ]
      (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier) ![M₁,M₂,M₂,M₁] ![β,γ,γ,β]
      true e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ
    (∑ e ∈ I, F e) = ∑ e ∈ H, F e := by
  classical
  dsimp only
  let I := graphRetainedIndices
    (sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    N sig ((a:ℝ)+n) true ![Q₁,Q₂,Q₂,Q₁] rep
  have he := graphOriginalDistanceSum_eligible Q₁ Q₂ A B N n sig t θ v hθ ρ ν M₁ M₂ β γ Ψ I
    (Finset.filter_subset _ _)
  exact he.trans (graphOriginalDistanceSum_supported _ _ _ _ _ _ _ _ _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DistanceMatrixSchur
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
open scoped ComplexConjugate
theorem distance_matrix_schur_on (I : Finset GraphNonedgeIndex) (p j b : ℕ) (θ axis : ℝ)
    (plus : Bool) (A B : Finset (CellPath × CellPath))
    (hA : A ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hB : B ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (u v : CellPath × CellPath → ℝ) (d : ℝ)
    (hdegree : ∀ reverse row,
      ((activeDistanceMatrixNeighbors I p j b θ axis plus reverse row).card : ℝ) ≤ d) :
    let H := graphSupportedDistanceIndices I θ axis
    (∑ row ∈ A, ∑ col ∈ B, if distanceMatrixIndex row col j b plus ∈ H then u row*v col else 0) ≤
      d/2*((∑ row ∈ A, u row^2)+(∑ col ∈ B, v col^2)) := by
  classical
  dsimp only
  apply finset_bipartite_schur
  · intro row _
    apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hB))).trans
    simpa only [activeDistanceMatrixNeighbors_eq_supported,distanceMatrixNeighbors,Bool.false_eq_true,↓reduceIte]
      using hdegree false row
  · intro col _
    apply (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hA))).trans
    simpa only [activeDistanceMatrixNeighbors_eq_supported,distanceMatrixNeighbors,↓reduceIte]
      using hdegree true col
theorem distance_matrix_complex_bound_on (I : Finset GraphNonedgeIndex) (p j b : ℕ) (θ axis : ℝ)
    (plus : Bool) (A B : Finset (CellPath × CellPath))
    (hA : A ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hB : B ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (u v : CellPath × CellPath → ℂ) (weight : ℂ) (d : ℝ)
    (hdegree : ∀ reverse row,
      ((activeDistanceMatrixNeighbors I p j b θ axis plus reverse row).card : ℝ) ≤ d) :
    let H := graphSupportedDistanceIndices I θ axis
    ‖∑ row ∈ A, ∑ col ∈ B, if distanceMatrixIndex row col j b plus ∈ H
      then weight*(u row*conj (v col)) else 0‖ ≤
      ‖weight‖*(d/2*((∑ row ∈ A, ‖u row‖^2)+(∑ col ∈ B, ‖v col‖^2))) := by
  classical
  dsimp only
  have hh := distance_matrix_schur_on I p j b θ axis plus A B hA hB
    (fun row => ‖u row‖) (fun col => ‖v col‖) d hdegree
  calc
    _ ≤ ∑ row ∈ A, ∑ col ∈ B, ‖if distanceMatrixIndex row col j b plus ∈ graphSupportedDistanceIndices I θ axis
        then weight*(u row*conj (v col)) else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ = ‖weight‖*(∑ row ∈ A, ∑ col ∈ B,
        if distanceMatrixIndex row col j b plus ∈ graphSupportedDistanceIndices I θ axis
        then ‖u row‖*‖v col‖ else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro col _
      split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceOccupiedSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem sourceParentGraphIndices_vertices (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (N n : ℕ) (sig t : ℝ) {e : GraphNonedgeIndex}
    (he : e ∈ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B) :
    (e.1.1.1,e.1.2.1) ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n ∧
    (e.1.1.2,e.1.2.2) ∈ sourceProductVertices Q₂ Q₁ ν ρ B A n := by
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨heP,heQ,_⟩ := sourceParentBinLabels_spec (Finset.mem_product.mp hef).1
  obtain ⟨hfP,hfQ,_⟩ := sourceParentBinLabels_spec (Finset.mem_product.mp hef).2
  constructor
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,heP,rfl⟩,
      Finset.mem_image.mpr ⟨_,hfQ,rfl⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,heQ,rfl⟩,
      Finset.mem_image.mpr ⟨_,hfP,rfl⟩⟩
theorem sourceParentGraphIndices_sign (X Y : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (N n : ℕ) (sig t : ℝ) {e : GraphNonedgeIndex}
    (he : e ∈ sourceParentGraphIndices N sig t X Y ρ ν n A B) : e.2.2 = true := by
  obtain ⟨⟨e,f⟩,hef,rfl⟩ := Finset.mem_image.mp he
  rfl
theorem sourceProductVertices_swap_sum (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (n : ℕ) {α : Type*} [AddCommMonoid α]
    (F : CellPath → CellPath → α) :
    (∑ col ∈ sourceProductVertices Q₂ Q₁ ν ρ B A n, F col.1 col.2) =
      ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n, F row.2 row.1 := by
  simp only [sourceProductVertices,Finset.sum_product]
  exact Finset.sum_comm
theorem distance_matrix_sum_restrict {p : ℕ} (I : Finset GraphNonedgeIndex)
    (C D : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hD : D ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p))
    (hvertices : ∀ e ∈ I, (e.1.1.1,e.1.2.1) ∈ C ∧ (e.1.1.2,e.1.2.2) ∈ D)
    (j b : ℕ) (plus : Bool) {α : Type*} [AddCommMonoid α] (F : GraphNonedgeIndex → α) :
    (∑ row ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
      ∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
        if distanceMatrixIndex row col j b plus ∈ I then F (distanceMatrixIndex row col j b plus) else 0) =
    ∑ row ∈ C, ∑ col ∈ D,
      if distanceMatrixIndex row col j b plus ∈ I then F (distanceMatrixIndex row col j b plus) else 0 := by
  classical
  have hcol (row : CellPath × CellPath) :
      (∑ col ∈ (dyadicPaths p) ×ˢ (dyadicPaths p),
        if distanceMatrixIndex row col j b plus ∈ I then F (distanceMatrixIndex row col j b plus) else 0) =
      ∑ col ∈ D, if distanceMatrixIndex row col j b plus ∈ I then F (distanceMatrixIndex row col j b plus) else 0 := by
    symm
    apply Finset.sum_subset hD
    intro col _ hn
    have hi : distanceMatrixIndex row col j b plus ∉ I := fun hi => hn (hvertices _ hi).2
    simp [hi]
  simp_rw [hcol]
  symm
  apply Finset.sum_subset hC
  intro row _ hn
  apply Finset.sum_eq_zero
  intro col _
  have hi : distanceMatrixIndex row col j b plus ∉ I := fun hi => hn (hvertices _ hi).1
  simp [hi]
theorem source_distance_graph_sum_occupied (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (A B : CellPath) (N a n : ℕ) (sig t : ℝ) (hA : A.length = a) (hB : B.length = a)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    {α : Type*} [AddCommMonoid α] (F : GraphNonedgeIndex → α) :
    (∑ e ∈ I, F e) =
    ∑ j ∈ Finset.range (angularBinCount (graphUncappedAngularScale N sig t)),
      ∑ b ∈ Finset.range (angularBinCount (graphUncappedAngularScale N sig t)),
        ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          ∑ col ∈ sourceProductVertices Q₂ Q₁ ν ρ B A n,
            if distanceMatrixIndex row col j b true ∈ I then F (distanceMatrixIndex row col j b true) else 0 := by
  classical
  rw [product_graph_sum_bins I (hI.trans (sourceParentGraphIndices_subset hA hB)) F]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  have hz (row col : CellPath × CellPath) : productMatrixIndex row col j b false ∉ I := by
    intro he
    have hs := sourceParentGraphIndices_sign _ _ _ _ _ _ _ _ _ _ (hI he)
    exact Bool.noConfusion hs
  simp only [Fintype.sum_bool,hz,↓reduceIte,Finset.sum_const_zero,add_zero]
  exact distance_matrix_sum_restrict I _ _
    (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB)
    (sourceProductVertices_subset Q₂ Q₁ ν ρ B A a n hB hA)
    (fun e he => sourceParentGraphIndices_vertices Q₁ Q₂ ρ ν A B N n sig t (hI he)) j b true F
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DistanceWeightSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem graphDistanceWeight_norm_total {m : ℕ} (hm : 0 < m)
    (axis : ℝ) (p : UnitCircle × UnitCircle) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ‖graphDistanceWeight axis m j k p‖) =
      ‖sourceConeCircle axis p.1‖ * ‖sourceConeCircle axis p.2‖ := by
  simp only [graphDistanceWeight,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,
    graphBinWeight,abs_of_nonneg (circleAngularBin_bounds _ _ _).1,← Finset.sum_mul,← Finset.mul_sum,circleAngularBin_partition hm,one_mul,mul_one]
theorem graphRotatedDistanceWeight_norm_total_le {m : ℕ} (hm : 0 < m)
    (axis : ℝ) (p : UnitCircle × UnitCircle) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ‖graphRotatedDistanceWeight axis m j k p‖) ≤ 1 := by
  rw [show (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, ‖graphRotatedDistanceWeight axis m j k p‖) =
      ‖sourceConeCircle 0 (sourceCircleRotate (-axis) p.1)‖ *
      ‖sourceConeCircle 0 (sourceCircleRotate (-axis) p.2)‖ from graphDistanceWeight_norm_total hm 0 _]
  exact (mul_le_mul (sourceConeCircle_norm_le _ _) (sourceConeCircle_norm_le _ _)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DistanceGraphPointwise
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem distance_graph_pointwise_bound
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) (A B : CellPath) (N a n : ℕ)
    (sig t : ℝ) (hA : A.length = a) (hB : B.length = a)
    (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    {θ : ℝ} (hθ : 0 < θ) (hscale : θ = graphUncappedAngularScale N sig t)
    (axis d : ℝ) (hd : 0 ≤ d)
    (hdegree : ∀ j k s reverse row,
      ((activeDistanceMatrixNeighbors I (a+n) j k θ axis s reverse row).card : ℝ) ≤ d)
    (U V : CellPath → UnitCircle → ℂ) (u w : UnitCircle) :
    ‖∑ e ∈ graphSupportedDistanceIndices I θ axis,
      graphRotatedDistanceWeight axis (angularBinCount θ) e.2.1.1 e.2.1.2 (u,w) *
        (U e.1.1.1 u*conj (V e.1.1.2 u))*(V e.1.2.1 w*conj (U e.1.2.2 w))‖ ≤
      d/2 * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        (‖U row.1 u‖^2*‖V row.2 w‖^2 + ‖V row.2 u‖^2*‖U row.1 w‖^2) := by
  classical
  let C := sourceProductVertices Q₁ Q₂ ρ ν A B n
  let D := sourceProductVertices Q₂ Q₁ ν ρ B A n
  let H := graphSupportedDistanceIndices I θ axis
  let F := fun e : GraphNonedgeIndex => graphRotatedDistanceWeight axis (angularBinCount θ) e.2.1.1 e.2.1.2 (u,w) *
    (U e.1.1.1 u*conj (V e.1.1.2 u))*(V e.1.2.1 w*conj (U e.1.2.2 w))
  let S := d/2 * ((∑ row ∈ C, ‖U row.1 u‖^2*‖V row.2 w‖^2) +
    (∑ col ∈ D, ‖V col.1 u‖^2*‖U col.2 w‖^2))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hh : H ⊆ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B :=
    (Finset.filter_subset _ _).trans hI
  have hmatrix (j b : ℕ) :
      ‖∑ row ∈ C, ∑ col ∈ D, if distanceMatrixIndex row col j b true ∈ H
        then F (distanceMatrixIndex row col j b true) else 0‖ ≤
        ‖graphRotatedDistanceWeight axis (angularBinCount θ) j b (u,w)‖ * S := by
    have he := distance_matrix_complex_bound_on I (a+n) j b θ axis true C D
      (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB)
      (sourceProductVertices_subset Q₂ Q₁ ν ρ B A a n hB hA)
      (fun row => U row.1 u*V row.2 w) (fun col => V col.1 u*U col.2 w)
      (graphRotatedDistanceWeight axis (angularBinCount θ) j b (u,w)) d (hdegree j b true)
    have hf (row col : CellPath × CellPath) : F (distanceMatrixIndex row col j b true) =
        graphRotatedDistanceWeight axis (angularBinCount θ) j b (u,w) *
          ((U row.1 u*V row.2 w)*conj (V col.1 u*U col.2 w)) := by
      dsimp [F,distanceMatrixIndex]
      rw [map_mul]
      ring
    simpa only [hf,norm_mul,mul_pow,H,S] using he
  change ‖∑ e ∈ H, F e‖ ≤ _
  rw [source_distance_graph_sum_occupied Q₁ Q₂ ρ ν A B N a n sig t hA hB H hh F,← hscale]
  calc
    _ ≤ ∑ j ∈ Finset.range (angularBinCount θ), ∑ b ∈ Finset.range (angularBinCount θ),
        ‖∑ row ∈ C, ∑ col ∈ D, if distanceMatrixIndex row col j b true ∈ H
          then F (distanceMatrixIndex row col j b true) else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ j ∈ Finset.range (angularBinCount θ), ∑ b ∈ Finset.range (angularBinCount θ),
        ‖graphRotatedDistanceWeight axis (angularBinCount θ) j b (u,w)‖*S :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun b _ => hmatrix j b))
    _ ≤ S := by
      simp only [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right
        (graphRotatedDistanceWeight_norm_total_le (angularBinCount_pos hθ) axis (u,w)) hS).trans_eq (one_mul S)
    _ = _ := by
      dsimp [S,C,D]
      rw [sourceProductVertices_swap_sum Q₁ Q₂ ρ ν A B n
        (fun c p => ‖V c u‖^2*‖U p w‖^2),Finset.sum_add_distrib]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DistanceSchurIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem original_distance_schur_integral {ι : Type*} (S : Finset ι)
    (U V : ι → ℝ × UnitCircle → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (C D : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hbU : ∀ i ∈ S, ∀ x, ‖U i x‖ ≤ C i) (hbV : ∀ i ∈ S, ∀ x, ‖V i x‖ ≤ D i)
    (F : ℝ × (UnitCircle × UnitCircle) → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ r u w, ‖F (r,(u,w))‖ ≤ d/2 * (∑ i ∈ S, (‖U i (r,u)‖^2*‖V i (r,w)‖^2 + ‖V i (r,u)‖^2*‖U i (r,w)‖^2)))
    (p v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ‖((2:ℝ)^(2*(v-p))) • (((2:ℝ)^v)⁻¹ •
      ∫ r : ℝ, ∫ u, ∫ w, Ψ (r/(2:ℝ)^v) • F (r,(u,w)) ∂sourceArcLength ∂sourceArcLength)‖ ≤
      d * ∑ i ∈ S, (sourceAngularH p v Ψ (U i) (V i)).toReal := by
  classical
  let E := S ×ˢ (Finset.univ : Finset Bool)
  let U' := fun e : ι × Bool => if e.2 then U e.1 else V e.1
  let V' := fun e : ι × Bool => if e.2 then V e.1 else U e.1
  let C' := fun e : ι × Bool => if e.2 then C e.1 else D e.1
  let D' := fun e : ι × Bool => if e.2 then D e.1 else C e.1
  have hU' : ∀ e ∈ E, Measurable (U' e) := by
    intro ⟨i,b⟩ he
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hU i hi | exact hV i hi
  have hV' : ∀ e ∈ E, Measurable (V' e) := by
    intro ⟨i,b⟩ he
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hU i hi | exact hV i hi
  have hC' : ∀ e ∈ E, 0 ≤ C' e := by
    intro ⟨i,b⟩ he
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hC i hi | exact hD i hi
  have hD' : ∀ e ∈ E, 0 ≤ D' e := by
    intro ⟨i,b⟩ he
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hC i hi | exact hD i hi
  have hbU' : ∀ e ∈ E, ∀ x, ‖U' e x‖ ≤ C' e := by
    intro ⟨i,b⟩ he x
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hbU i hi x | exact hbV i hi x
  have hbV' : ∀ e ∈ E, ∀ x, ‖V' e x‖ ≤ D' e := by
    intro ⟨i,b⟩ he x
    have hi := (Finset.mem_product.mp he).1
    cases b <;> first | exact hbU i hi x | exact hbV i hi x
  have hb' : ∀ r u w, ‖F (r,(u,w))‖ ≤
      d/2 * ∑ e ∈ E, ‖U' e (r,u)‖^2*‖V' e (r,w)‖^2 := by
    intro r u w
    simpa [E,U',V',Finset.sum_product,Fintype.sum_bool,add_comm] using hb r u w
  have hh := original_product_schur_integral E U' V' hU' hV' C' D' hC' hD' hbU' hbV'
    F (div_nonneg hd (by norm_num)) hb' p v hΨ hpos hs hW hw
  have hsym (i : ι) : sourceAngularH p v Ψ (V i) (U i) = sourceAngularH p v Ψ (U i) (V i) := by
    unfold sourceAngularH
    simp_rw [mul_comm (sourceAngularMoment (V i) _) (sourceAngularMoment (U i) _)]
  simp [E,U',V',Finset.sum_product,hsym,← two_mul,← Finset.mul_sum] at hh
  have hcanc (x : ℝ) : d/2*(2*x) = d*x := by ring
  rw [hcanc] at hh
  simpa using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DistanceGraphIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem original_distance_graph_integral_bound
    (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (N a n : ℕ) (sig t : ℝ) (hA : A.length = a) (hB : B.length = a)
    {θ : ℝ} (hθ : 0 < θ) (hscale : θ = graphUncappedAngularScale N sig t) (axis : ℝ) (I : Finset GraphNonedgeIndex)
    (hI : I ⊆ sourceParentGraphIndices N sig t (Q₁.descendant A) (Q₂.descendant B) ρ ν n A B)
    {d : ℝ} (hd : 0 ≤ d)
    (hdegree : ∀ j k s reverse row,
      ((activeDistanceMatrixNeighbors I (a+n) j k θ axis s reverse row).card : ℝ) ≤ d)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ B₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ B₂)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    let U := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform ρ (Q₁.descendant P).carrier M₁ β z.1 z.2
    let V := fun Q : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform ν (Q₂.descendant Q).carrier M₂ γ z.1 z.2
    ‖((2:ℝ)^(2*(v-(a+n)))) •
      ∑ e ∈ I, graphOriginalTerm ![ρ,ν,ν,ρ]
        (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier)
        ![M₁,M₂,M₂,M₁] ![β,γ,γ,β] true e.2.2 axis θ v e.2.1.1 e.2.1.2 Ψ‖ ≤
      d * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        (sourceAngularH (a+n) v Ψ (U row.1) (V row.2)).toReal := by
  classical
  let : ∀ l : Fin 4, IsFiniteMeasure (![ρ,ν,ν,ρ] l) := by
    intro l; fin_cases l <;> dsimp <;> infer_instance
  have hM : ∀ l : Fin 4, 0 < (![M₁,M₂,M₂,M₁] l) := by
    intro l; fin_cases l <;> first | exact hM₁ | exact hM₂
  have hb : ∀ l : Fin 4, Measurable (fun z : Plane × UnitCircle => (![β,γ,γ,β] l) z.1 z.2) := by
    intro l; fin_cases l <;> first | exact hβ | exact hγ
  have hbound : ∀ (l : Fin 4) x u, ‖(![β,γ,γ,β] l) x u‖ ≤ (![B₁,B₂,B₂,B₁] l) := by
    intro l; fin_cases l <;> first | exact hbβ | exact hbγ
  have hB4 : ∀ l : Fin 4, 0 ≤ (![B₁,B₂,B₂,B₁] l) := by
    intro l; fin_cases l <;> first | exact hB₁ | exact hB₂
  let H := graphSupportedDistanceIndices I θ axis
  let F := fun z : ℝ × (UnitCircle × UnitCircle) => ∑ e ∈ H,
    sourceGraphFourTransform ![ρ,ν,ν,ρ]
      (fun l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier)
      ![M₁,M₂,M₂,M₁] ![β,γ,γ,β]
      (graphRotatedDistanceWeight axis (angularBinCount θ) e.2.1.1 e.2.1.2) z.1 z.2.1 z.2.2
  let U := fun P : CellPath => fun z : ℝ × UnitCircle =>
    sourceAngularTransform ρ (Q₁.descendant P).carrier M₁ β z.1 z.2
  let V := fun Q : CellPath => fun z : ℝ × UnitCircle =>
    sourceAngularTransform ν (Q₂.descendant Q).carrier M₂ γ z.1 z.2
  have hpoint (r : ℝ) (u w : UnitCircle) : ‖F (r,(u,w))‖ ≤
      d/2 * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        (‖U row.1 (r,u)‖^2*‖V row.2 (r,w)‖^2 + ‖V row.2 (r,u)‖^2*‖U row.1 (r,w)‖^2) :=
    distance_graph_pointwise_bound Q₁ Q₂ ρ ν A B N a n sig t hA hB
      I hI hθ hscale axis d hd hdegree (fun P u => U P (r,u)) (fun Q w => V Q (r,w)) u w
  have hmain := original_distance_schur_integral (sourceProductVertices Q₁ Q₂ ρ ν A B n)
    (fun row => U row.1) (fun row => V row.2)
    (fun row _ => measurable_sourceAngularTransform ρ (Q₁.descendant row.1).carrier M₁ β hβ)
    (fun row _ => measurable_sourceAngularTransform ν (Q₂.descendant row.2).carrier M₂ γ hγ)
    (fun row => B₁*(ρ (Q₁.descendant row.1).carrier).toReal/M₁)
    (fun row => B₂*(ν (Q₂.descendant row.2).carrier).toReal/M₂)
    (fun row _ => by positivity) (fun row _ => by positivity)
    (fun row _ z => sourceAngularTransform_norm_le ρ _ M₁ hM₁ β B₁ (fun x _ => hbβ x) z.1 z.2)
    (fun row _ z => sourceAngularTransform_norm_le ν _ M₂ hM₂ γ B₂ (fun x _ => hbγ x) z.1 z.2)
    F hd hpoint (a+n) v hΨ hpos hs hW hw
  have hsum := sourceGraphFourTransform_original_sum H ![ρ,ν,ν,ρ]
    (fun e l => (graphQuadCells ![Q₁,Q₂,Q₂,Q₁] e.1 l).carrier)
    ![M₁,M₂,M₂,M₁] hM ![β,γ,γ,β]
    (fun e => graphRotatedDistanceWeight axis (angularBinCount θ) e.2.1.1 e.2.1.2) hb
    (fun e => (graphRotatedDistanceWeight_continuous _ _ _ _).measurable)
    (fun e => graphRotatedDistanceWeight_norm_le _ _ _ _)
    ![B₁,B₂,B₂,B₁] hB4 hbound hΨ hs hW
    (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t) v
  dsimp only [F] at hmain
  rw [hsum] at hmain
  dsimp only
  rw [graphOriginalDistanceSum_supported]
  simpa only [Finset.smul_sum,graphOriginalTerm,graphSourceWeight,
    ↓reduceIte,H,U,V] using hmain
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualDistanceChildEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_distance_HF_child_sum
    {sig κ c₀ : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N → κ*N ≤ (n:ℝ) →
    10*sig*N ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e : ∀ l, ι l, (∀ l, e l ∈ S l) → (∀ l, d l (e l) = .parallel a (a+n)) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    100*(2:ℝ)^(-(a:ℝ)) ≤ dist ((Q 0).descendant A).center ((Q 1).descendant B).center →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1) ≠ ⊤ ∧
    (sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1)).toReal ≤
      (2:ℝ)^(2*((a:ℝ)+n-a)) * graphProfileCoefficient N ![mass 0,mass 1,mass 1,mass 0] a (a+n) *
      (144*((2:ℝ)^N)^(min (height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n))
        (height (fun t : ℕ => mass 1 t-(t:ℝ)/(N:ℝ)) a (a+n))+2000*(lam+sig)+60*sig)) *
      (∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n,
        (sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)).toReal) + ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hgraph⟩ := uniform_actual_distance_HF_graph hsig hgap hc hcap K lam T hlam hT hΨ hpos hs
  obtain ⟨N₂,hdegree⟩ := uniform_actual_distance_degrees hsig hgap hc hcap hJ
  obtain ⟨N₃,hscale⟩ := graphAngularScale_cap_inactive hgap hc
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hlow hu ht hLu hv
    e he hdesc A B' hA hB hlo hsep
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hQpos : ∀ l, 0 < (Q l).side := fun l => by rw [hQ l]; norm_num
  have hQle : ∀ l, (Q l).side ≤ 1 := fun l => (hQ l).le
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  have hg := hgraph N hN₁ S d k hcard hK L hL Q hQpos hQle
    ρ mass B δ hd J i h hh hhb a n v hp hlow hu ht hLu hv A B' hA hB hlo hsep
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let t : ℝ := (a+n:ℕ)-a
  let θ := graphAngularScale N sig t c₀
  let axis := sourceParentAxis ((Q 0).descendant A) ((Q 1).descendant B')
  let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
    (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) true e.2 axis e.1.1 e.1.2
  let I := sourceRetainedDistanceIndices (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B' a n N sig t θ rep
  have hsc : θ = graphUncappedAngularScale N sig t := hscale N hN₃ t (by simpa [t] using hlow)
  have hdeg := hdegree N hN₂ S d k Q hQ ρ mass lam i hi h e he a n hdesc hp hlow A B' hA hB hsep
  have hIsub : I ⊆ sourceParentGraphIndices N sig t ((Q 0).descendant A) ((Q 1).descendant B')
      (ρ 0) (ρ 1) n A B' :=
    fun _ hmem => (sourceRetainedDistanceIndices_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmem).1
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQpos l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  have hBnd := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hfin := (sourceParentHF_finite_eq a v Ψ ((Q 0).descendant A) ((Q 1).descendant B') (ρ 0) (ρ 1)
    (M₁ := ((2:ℝ)^N)^(-mass 0 a)) (M₂ := ((2:ℝ)^N)^(-mass 1 a))
    (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1) hBnd hBnd hW (hb 0) (hb 1)
    (fun t => (le_abs_self _).trans (hw t)) (fun t ht => by
      by_contra hn
      have := (hs t hn).2
      linarith)).1
  have hbound := original_distance_graph_integral_bound (Q 0) (Q 1) (ρ 0) (ρ 1) A B' N a n sig t hA hB
    (graphAngularScale_pos N sig t hc) hsc axis I hIsub (by positivity) hdeg
    (M₁ := ((2:ℝ)^N)^(-mass 0 (a+n))) (M₂ := ((2:ℝ)^N)^(-mass 1 (a+n)))
    (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1)
    hBnd hBnd (hb 0) (hb 1) v hΨ.continuous.measurable hpos hs hW
    (fun t => (le_abs_self _).trans (hw t))
  have heq := sourceRetainedDistance_original_sum (Q 0) (Q 1) A B' N a n sig t θ v hsc
    (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 (a+n))) (((2:ℝ)^N)^(-mass 1 (a+n))) (β 0) (β 1) Ψ rep
  dsimp only at hg hbound heq ⊢
  rw [graphOriginalDistanceSum_supported] at hbound
  rw [heq] at hg
  refine ⟨hfin,?_⟩
  have hcprof : 0 ≤ graphProfileCoefficient N ![mass 0,mass 1,mass 1,mass 0] a (a+n) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hresult := product_energy_transfer (a:ℝ) ((a:ℝ)+n) v _ _ _ _ hcprof
    ENNReal.toReal_nonneg _ hg hbound
  simpa only [Nat.cast_add,β,θ,t,axis,rep,I,sourceRetainedDistanceIndices,mul_assoc] using hresult
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProductAbsoluteGraphAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem sourceProductGraphSum_absolute (v θ : ℝ) (Q₁ Q₂ : DyadicSquare)
    (A B : CellPath) (ρ ν : Measure Plane) (n : ℕ) (M₁ M₂ : ℝ)
    (b₁ b₂ : Plane → UnitCircle → ℂ) (Ψ : ℝ → ℝ) :
    (∑ e ∈ sourceProductRelativeIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n (angularBinCount θ),
      graphOriginalTerm ![ρ,ρ,ν,ν]
        (fun l => (graphQuadCells ![Q₁.descendant A,Q₁.descendant A,Q₂.descendant B,Q₂.descendant B] e.1 l).carrier)
        ![M₁,M₁,M₂,M₂] ![b₁,b₁,b₂,b₂] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ) =
    ∑ e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n (angularBinCount θ) A B,
      graphOriginalTerm ![ρ,ρ,ν,ν] (fun l => (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier)
        ![M₁,M₁,M₂,M₂] ![b₁,b₁,b₂,b₂] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ := by
  classical
  rw [sourceProductGraphIndices,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e _
    simp only [sourceProductGraphIndex_cells]
    rfl
  · exact fun x _ y _ h => sourceProductGraphIndex_injective A B h
theorem sourceAngularH_absolute_graph_sum (a v : ℝ)
    (Q₁ Q₂ : DyadicSquare) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side) (A B : CellPath)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {Ma₁ Ma₂ Mp₁ Mp₂ : ℝ} (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂) (b₁ b₂ : Plane → UnitCircle → ℂ)
    (hb₁ : Measurable (fun p : Plane × UnitCircle => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : Plane × UnitCircle => b₂ p.1 p.2))
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hbound₁ : ∀ x dir, ‖b₁ x dir‖ ≤ B₁) (hbound₂ : ∀ x dir, ‖b₂ x dir‖ ≤ B₂)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ t, |Ψ t| ≤ C) :
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform ρ (Q₁.descendant A).carrier Ma₁ b₁ z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform ν (Q₂.descendant B).carrier Ma₂ b₂ z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ((sourceAngularH a v Ψ U V).toReal : ℂ) =
      ((2:ℝ)^(2*(v-a))) • (((Mp₁/Ma₁)^2*(Mp₂/Ma₂)^2) •
        ∑ e ∈ sourceProductGraphIndices (Q₁.descendant A) (Q₂.descendant B) ρ ν n (angularBinCount θ) A B,
          graphOriginalTerm ![ρ,ρ,ν,ν] (fun l => (graphQuadCells ![Q₁,Q₁,Q₂,Q₂] e.1 l).carrier)
            ![Mp₁,Mp₁,Mp₂,Mp₂] ![b₁,b₁,b₂,b₂] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ) := by
  have he := sourceAngularH_relative_graph_sum a v (Q₁.descendant A) (Q₂.descendant B)
    (Q₁.descendant_side_pos hQ₁ A) (Q₂.descendant_side_pos hQ₂ B) ρ ν n hθ
    hMa₁ hMa₂ hMp₁ hMp₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂ hbound₁ hbound₂ hΨ hpos hs hC hc
  dsimp only at he ⊢
  rw [sourceProductGraphSum_absolute] at he
  exact he
theorem graphProfileCoefficient_product (N : ℕ) (m₁ m₂ : ℝ → ℝ) (a p : ℝ) :
    graphProfileCoefficient N ![m₁,m₁,m₂,m₂] a p =
      ((((2:ℝ)^N)^(-m₁ p)/((2:ℝ)^N)^(-m₁ a))^2)*
      ((((2:ℝ)^N)^(-m₂ p)/((2:ℝ)^N)^(-m₂ a))^2) := by
  simp only [graphProfileCoefficient,Fin.prod_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualProductGraphAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public def sourceProductSlot (l : Fin 4) : Fin 2 := ![0,0,1,1] l
theorem sourceProductSlot_comp {α : Type*} (f : Fin 2 → α) :
    (fun l => f (sourceProductSlot l)) = ![f 0,f 0,f 1,f 1] := by
  funext l
  fin_cases l <;> rfl
theorem uniform_actual_product_H_graph
    {sig c₀ : ℝ} (hsig : 0 < sig) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) → (∀ l, (Q l).side ≤ 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (J i : ℕ) (h : Fin 2 → Plane → ℂ), (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N →
    0 ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let t : ℝ := (a+n:ℕ)-a
    let θ := graphAngularScale N sig t c₀
    let I := sourceProductGraphIndices X Y (ρ 0) (ρ 1) n (angularBinCount θ) A B
    let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
      (graphAngularScale_pos N sig t hc) ((min_le_left _ _).trans hcap) false e.2 0 e.1.1 e.1.2
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 0) X.carrier
      (((2:ℝ)^N)^(-mass 0 a)) (β 0) z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 1) Y.carrier
      (((2:ℝ)^N)^(-mass 1 a)) (β 1) z.1 z.2
    let F := fun e : GraphNonedgeIndex => graphOriginalTerm ![ρ 0,ρ 0,ρ 1,ρ 1]
      (fun l => (graphQuadCells ![Q 0,Q 0,Q 1,Q 1] e.1 l).carrier)
      ![M 0,M 0,M 1,M 1] ![β 0,β 0,β 1,β 1] false e.2.2 0 θ v e.2.1.1 e.2.1.2 Ψ
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    ‖((sourceAngularH a v Ψ U V).toReal : ℂ) -
      ((2:ℝ)^(2*(v-a))) • (graphProfileCoefficient N ![mass 0,mass 0,mass 1,mass 1] a (a+n) •
        (∑ e ∈ graphProductEligibleIndices
          (graphRetainedIndices I N sig (a+n) false ![Q 0,Q 0,Q 1,Q 1] rep)
          ![ρ 0,ρ 0,ρ 1,ρ 1] ![Q 0,Q 0,Q 1,Q 1] ![β 0,β 0,β 1,β 1] (angularBinCount θ), F e))‖ ≤ ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₀,hrem⟩ := uniform_regularized_original_graph_removal hsig K lam T hΨ hs hc hcap
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ hQs ρ mass B δ hd J i h hh hhb a n v
    hp hu ht hLu hv A B' hA hB
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let X := (Q 0).descendant A
  let Y := (Q 1).descendant B'
  let t : ℝ := (a+n:ℕ)-a
  let θ := graphAngularScale N sig t c₀
  have hX : 0 < X.side := (Q 0).descendant_side_pos (hQ 0) A
  have hY : 0 < Y.side := (Q 1).descendant_side_pos (hQ 1) B'
  have hXs : X.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [X]; rw [DyadicSquare.descendant_side,hA,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 0) (by positivity : (0:ℝ) ≤ 2^a)
  have hYs : Y.side ≤ (2:ℝ)^(-(a:ℝ)) := by
    dsimp [Y]; rw [DyadicSquare.descendant_side,hB,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simpa only [one_div] using div_le_div_of_nonneg_right (hQs 1) (by positivity : (0:ℝ) ≤ 2^a)
  let I := sourceProductGraphIndices X Y (ρ 0) (ρ 1) n (angularBinCount θ) A B'
  have hI : I ⊆ graphNonedgeIndices (a+n) (angularBinCount θ) := sourceProductGraphIndices_subset hA hB
  have hr := hrem N hN
    (fun l => S (sourceProductSlot l)) (fun l => d (sourceProductSlot l)) (fun l => k (sourceProductSlot l))
    (fun l => hcard _) (fun l => hK _) L (fun l => hL _)
    (fun l => Q (sourceProductSlot l)) (fun l => hQ _) (fun l => hQs _)
    (fun l => ρ (sourceProductSlot l)) (fun l => mass (sourceProductSlot l)) B δ (fun l => hd _)
    J i (fun l => h (sourceProductSlot l)) (fun l => hh _) (fun l => hhb _)
    a (a+n) v (Nat.cast_nonneg a) (by exact_mod_cast Nat.le_add_right a n) hp
    (by simpa only [Nat.cast_add] using hu) (by simpa only [Nat.cast_add,add_sub_cancel_left] using ht)
    (by simpa only [Nat.cast_add] using hLu) hv false X Y hX hY hXs hYs (by simp) 0 I hI (by
      intro e he l
      rw [sourceProductSlot_comp]
      exact sourceProductGraphIndices_parent (Q 0) (Q 1) (hQ 0) (hQ 1) A B' (ρ 0) (ρ 1) n (angularBinCount θ) he l)
  dsimp only at hr ⊢
  simp only [sourceProductSlot_comp] at hr
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  obtain ⟨hfin,he⟩ := sourceAngularH_absolute_graph_sum a v (Q 0) (Q 1) (hQ 0) (hQ 1) A B' (ρ 0) (ρ 1) n
    (graphAngularScale_pos N sig t hc)
    (Ma₁ := ((2:ℝ)^N)^(-mass 0 a)) (Ma₂ := ((2:ℝ)^N)^(-mass 1 a))
    (Mp₁ := ((2:ℝ)^N)^(-mass 0 (a+n))) (Mp₂ := ((2:ℝ)^N)^(-mass 1 (a+n)))
    (by positivity) (by positivity) (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K) (hb 0) (hb 1)
    hΨ.continuous.measurable hpos hs hW hw
  refine ⟨hfin,?_⟩
  rw [← graphProfileCoefficient_product] at he
  rw [he]
  have hM4 := sourceProductSlot_comp (fun l => ((2:ℝ)^N)^(-mass l (a+n:ℕ)))
  have hβ4 := sourceProductSlot_comp β
  rw [hM4,hβ4] at hr
  rw [← graphOriginalProductSum_eligible]
  simpa only [Nat.cast_add,X,Y,I,t,θ,β] using hr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualProductChildEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_product_H_child_sum
    {sig c₀ : ℝ} (hsig : 0 < sig) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N →
    0 ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e ∈ S 0, ∀ g : ℕ, d 0 e = .parallel g (a+n) →
    a ≤ g → g ≤ a+n → (g:ℝ)-a ≤ 2*sig*N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 0) X.carrier
      (((2:ℝ)^N)^(-mass 0 a)) (β 0) z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 1) Y.carrier
      (((2:ℝ)^N)^(-mass 1 a)) (β 1) z.1 z.2
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    (sourceAngularH a v Ψ U V).toReal ≤
      (2:ℝ)^(2*((a:ℝ)+n-a)) * graphProfileCoefficient N ![mass 0,mass 0,mass 1,mass 1] a (a+n) *
      (144*((2:ℝ)^N)^(height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n)+2000*(lam+sig)+64*sig)) *
      (∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n,
        (sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)).toReal) + ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hgraph⟩ := uniform_actual_product_H_graph hsig hc hcap K lam T hΨ hpos hs
  obtain ⟨N₂,hdegree⟩ := uniform_actual_product_degrees hsig hJ
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hu ht hLu hv
    e he g hdesc hag hgp hgap A B' hA hB
  have hQpos : ∀ l, 0 < (Q l).side := fun l => by rw [hQ l]; norm_num
  have hQle : ∀ l, (Q l).side ≤ 1 := fun l => (hQ l).le
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  have hg := hgraph N ((le_max_left _ _).trans hN) S d k hcard hK L hL Q hQpos hQle
    ρ mass B δ hd J i h hh hhb a n v hp hu ht hLu hv A B' hA hB
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let θ := graphAngularScale N sig (((a+n:ℕ):ℝ)-a) c₀
  let rep := fun e : (ℕ × ℕ) × Bool => graphChosenRepresentative
    (graphAngularScale_pos N sig (((a+n:ℕ):ℝ)-a) hc) ((min_le_left _ _).trans hcap) false e.2 0 e.1.1 e.1.2
  let I := sourceRetainedProductIndices (Q 0) (Q 1) (ρ 0) (ρ 1) (β 0) (β 1) A B' a n (angularBinCount θ) N sig rep
  have hdeg := hdegree N ((le_max_right _ _).trans hN) (S 0) (d 0) (k 0) (Q 0) (Q 1) (hQ 0) (hQ 1)
    (ρ 0) (ρ 1) (mass 0) lam i hi (h 0) (β 1) e he a g n hdesc hag hgp hp hgap A B' hA hB c₀ hc hcap
  have hIsub : I ⊆ sourceProductGraphIndices ((Q 0).descendant A) ((Q 1).descendant B')
      (ρ 0) (ρ 1) n (angularBinCount θ) A B' :=
    fun _ hmem => (sourceRetainedProductIndices_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmem).1
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQpos l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  have hbound := original_product_graph_integral_bound (Q 0) (Q 1) (ρ 0) (ρ 1) A B' a n hA hB
    (graphAngularScale_pos N sig (((a+n:ℕ):ℝ)-a) hc) I hIsub (by positivity) hdeg
    (M₁ := ((2:ℝ)^N)^(-mass 0 (a+n))) (M₂ := ((2:ℝ)^N)^(-mass 1 (a+n)))
    (by positivity) (by positivity) (β 0) (β 1) (hm 0) (hm 1)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K) (hb 0) (hb 1)
    v hΨ.continuous.measurable hpos hs hW (fun t => (le_abs_self _).trans (hw t))
  dsimp only at hg hbound ⊢
  simp only [Nat.cast_add,β,θ,rep,I,sourceRetainedProductIndices] at hg hbound ⊢
  refine ⟨hg.1,?_⟩
  have hcprof : 0 ≤ graphProfileCoefficient N ![mass 0,mass 0,mass 1,mass 1] a (a+n) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hresult := product_energy_transfer (a:ℝ) ((a:ℝ)+n) v _ _ _ _ hcprof
    ENNReal.toReal_nonneg _ hg.2 hbound
  simpa only [Nat.cast_add,β,θ,rep,I,sourceRetainedProductIndices,mul_assoc] using hresult
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualProductEstimate
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_product_estimate
    {sig c₀ : ℝ} (hsig : 0 < sig) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N →
    0 ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e ∈ S 0, ∀ g : ℕ, d 0 e = .parallel g (a+n) →
    a ≤ g → g ≤ a+n → (g:ℝ)-a ≤ 2*sig*N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 0) X.carrier
      (((2:ℝ)^N)^(-mass 0 a)) (β 0) z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 1) Y.carrier
      (((2:ℝ)^N)^(-mass 1 a)) (β 1) z.1 z.2
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    (sourceAngularH a v Ψ U V).toReal ≤
      ((2:ℝ)^N)^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))
        +height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n)+4000*(lam+sig)+η) *
      finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
        (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) + ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hchild⟩ := uniform_actual_product_H_child_sum hsig hc hcap K lam T hJ hΨ hpos hs
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hη (589824:ℝ)
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hu ht hLu hv
    e he g hdesc hag hgp hgap A B' hA hB
  have hNpos : 0 < N := (by omega : 0 < max 1 (max N₁ N₂)).trans_le hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hg := hchild N hN₁ S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hu ht hLu hv
    e he g hdesc hag hgp hgap A B' hA hB
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let E := fun row : CellPath × CellPath => sourceAngularH ((a:ℝ)+n) v Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier
      (((2:ℝ)^N)^(-mass 0 (a+n))) (β 0) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier
      (((2:ℝ)^N)^(-mass 1 (a+n))) (β 1) z.1 z.2)
  let C := sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B' n
  let k0 := height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n)
  have hcount := sourceProductVertices_profile_count (Q 0) (Q 1) (hQ 0) (hQ 1)
    (ρ 0) (ρ 1) N B δ lam (mass 0) (mass 1) (hd 0) (hd 1) A B' a n hA hB hp
  have hmax := product_profile_sum_bound C E N hNpos (mass 0) (mass 1) a ((a:ℝ)+n)
    (k0+2000*(lam+sig)+64*sig) lam hcount
  let x := -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
    -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))
  have hpower : 589824*((2:ℝ)^N)^(x+(k0+2000*(lam+sig)+64*sig)+12*lam) ≤
      ((2:ℝ)^N)^(x+k0+4000*(lam+sig)+η) := by
    calc
      _ ≤ ((2:ℝ)^N)^η*((2:ℝ)^N)^(x+(k0+2000*(lam+sig)+64*sig)+12*lam) :=
        mul_le_mul_of_nonneg_right (hconst N hN₂) (by positivity)
      _ = ((2:ℝ)^N)^(η+(x+(k0+2000*(lam+sig)+64*sig)+12*lam)) :=
        (Real.rpow_add (by positivity : (0:ℝ)<(2:ℝ)^N) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hmax' := hmax.trans (mul_le_mul_of_nonneg_right hpower (finiteEnergyMaximum_nonneg C E))
  dsimp only at hg ⊢
  refine ⟨hg.1,?_⟩
  apply hg.2.trans
  simpa only [C,E,β,k0,x] using add_le_add hmax' (le_refl (((2:ℝ)^N)^(-T)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualProductEquation13
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_product_equation13
    {sig c₀ : ℝ} (hsig : 0 < sig) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam mass) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N →
    0 ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e ∈ S 0, ∀ g : ℕ, d 0 e = .parallel g (a+n) →
    a ≤ g → g ≤ a+n → (g:ℝ)-a ≤ 2*sig*N →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) mass N lam sig J i (h l)
    let M := fun _ : Fin 2 => ((2:ℝ)^N)^(-mass (a+n))
    let U := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 0) X.carrier
      (((2:ℝ)^N)^(-mass a)) (β 0) z.1 z.2
    let V := fun z : ℝ × UnitCircle => sourceAngularTransform (ρ 1) Y.carrier
      (((2:ℝ)^N)^(-mass a)) (β 1) z.1 z.2
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
    (sourceAngularH a v Ψ U V).toReal ≤
      ((2:ℝ)^N)^(
        -2*(mass (a+n)-((a:ℝ)+n)/N-(mass a-(a:ℝ)/N))
        +height (fun t : ℕ => mass t-(t:ℝ)/(N:ℝ)) a (a+n)+4000*(lam+sig)+η) *
      finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
        (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) + ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,hmain⟩ := uniform_actual_product_estimate hsig hc hcap K lam T hlam hη hJ hΨ hpos hs
  refine ⟨N₀,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hu ht hLu hv
    e he g hdesc hag hgp hgap A B' hA hB
  have hh' := hmain N hN S d k hcard hK L hL Q hQ ρ (fun _ => mass) B δ hd
    i h hi hh hhb a n v hp hu ht hLu hv e he g hdesc hag hgp hgap A B' hA hB
  dsimp only at hh' ⊢
  have heq (x : ℝ) : -x-x = -2*x := by ring
  simpa only [heq] using hh'
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualProductEnergyFinite
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
theorem finiteEnergyMaximum_empty {ι : Type*} (E : ι → ℝ≥0∞) :
    finiteEnergyMaximum ∅ E = 0 := by simp [finiteEnergyMaximum]
theorem finiteEnergyMaximum_attained {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (E : ι → ℝ≥0∞) : ∃ i ∈ S, finiteEnergyMaximum S E = (E i).toReal := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup S hS (fun i => (E i).toNNReal)
  refine ⟨i,hi,?_⟩
  exact congrArg (fun x : ℝ≥0 => (x:ℝ)) he
theorem inherited_product_energy_finite
    {ι : Fin 2 → Type} (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor)
    (k : ∀ l, ι l → ℕ) (K : ℕ) (hK : ∀ l, (∑ t ∈ S l, k l t) ≤ K)
    (Q : Fin 2 → DyadicSquare) (hQ : ∀ l, 0 < (Q l).side)
    (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)]
    (mass : Fin 2 → ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (X Y : Set Plane) (p v : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    sourceAngularH p v Ψ
      (fun z => sourceAngularTransform (ρ 0) X M₁ (β 0) z.1 z.2)
      (fun z => sourceAngularTransform (ρ 1) Y M₂ (β 1) z.1 z.2) ≠ ⊤ := by
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l) (hh l)
  have hb : ∀ (l : Fin 2) (x : Plane) (dir : UnitCircle), ‖β l x dir‖ ≤ symbolDerivativeConstant K^K := by
    intro l x dir
    exact inheritedCircleSymbol_norm_le (S l) (d l) (k l) (Q l) (hQ l) (ρ l) (mass l) N lam sig J i (h l)
      K (hK l) x (hhb l x) dir
  obtain ⟨W,hW,hw⟩ := continuous_supported_bump_bound hΨ.continuous hs
  exact (sourceAngularH_original_four_transform p v hΨ.continuous.measurable hpos hs hW
    (fun t => (le_abs_self _).trans (hw t)) (ρ 0) (ρ 1) X Y hM₁ hM₂ (β 0) (β 1) (hm 0) (hm 1)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K)
    (pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K) (hb 0) (hb 1)).1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualDistanceEstimate
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_distance_equation12_fixed
    {sig κ c₀ : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N → κ*N ≤ (n:ℝ) →
    10*sig*N ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e : ∀ l, ι l, (∀ l, e l ∈ S l) → (∀ l, d l (e l) = .parallel a (a+n)) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    100*(2:ℝ)^(-(a:ℝ)) ≤ dist ((Q 0).descendant A).center ((Q 1).descendant B).center →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1) ≠ ⊤ ∧
    (sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1)).toReal ≤
      589824*((2:ℝ)^N)^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))
        +min (height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n))
          (height (fun t : ℕ => mass 1 t-(t:ℝ)/(N:ℝ)) a (a+n))+4000*(lam+sig)) *
      finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
        (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) + ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hchild⟩ := uniform_actual_distance_HF_child_sum hsig hgap hc hcap K lam T hlam hT hJ hΨ hpos hs
  refine ⟨max 1 N₁,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hlow hu ht hLu hv
    e he hdesc A B' hA hB hlo hsep
  have hNpos : 0 < N := (by omega : 0 < max 1 N₁).trans_le hN
  have hN₁ : N₁ ≤ N := (le_max_right _ _).trans hN
  have hg := hchild N hN₁ S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hlow hu ht hLu hv
    e he hdesc A B' hA hB hlo hsep
  let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
  let E := fun row : CellPath × CellPath => sourceAngularH ((a:ℝ)+n) v Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier
      (((2:ℝ)^N)^(-mass 0 (a+n))) (β 0) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier
      (((2:ℝ)^N)^(-mass 1 (a+n))) (β 1) z.1 z.2)
  let C := sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B' n
  let k0 := min (height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n))
    (height (fun t : ℕ => mass 1 t-(t:ℝ)/(N:ℝ)) a (a+n))
  have hcount := sourceProductVertices_profile_count (Q 0) (Q 1) (hQ 0) (hQ 1)
    (ρ 0) (ρ 1) N B δ lam (mass 0) (mass 1) (hd 0) (hd 1) A B' a n hA hB hp
  have hmax := distance_profile_sum_bound C E N hNpos (mass 0) (mass 1) a ((a:ℝ)+n)
    (k0+2000*(lam+sig)+60*sig) lam hcount
  let x := -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
    -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))
  have hpower : ((2:ℝ)^N)^(x+(k0+2000*(lam+sig)+60*sig)+12*lam) ≤
      ((2:ℝ)^N)^(x+k0+4000*(lam+sig)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hmax' := hmax.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpower (by norm_num : (0:ℝ) ≤ 589824)) (finiteEnergyMaximum_nonneg C E))
  dsimp only at hg ⊢
  refine ⟨hg.1,?_⟩
  apply hg.2.trans
  simpa only [C,E,β,k0,x] using add_le_add hmax' (le_refl (((2:ℝ)^N)^(-T)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualDistanceEquation12
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_distance_equation12
    {sig κ c₀ : ℝ} (hsig : 0 < sig) (hgap : 10*sig < κ) (hc : 0 < c₀) (hcap : c₀ ≤ 2*Real.pi)
    (K : ℕ) (lam T : ℝ) (hlam : 0 ≤ lam) (hT : 0 ≤ T) {η : ℝ} (hη : 0 < η) {J : ℕ} (hJ : 0 < J) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ t, 0 ≤ Ψ t) (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (d : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, (∑ t ∈ S l, k l t) ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (d l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
    ∀ (i : ℕ) (h : Fin 2 → Plane → ℂ), i < J → (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    ∀ (a n : ℕ) (v : ℝ), a+n ≤ N → κ*N ≤ (n:ℝ) →
    10*sig*N ≤ v-(a+n) → (n:ℝ) ≤ v-(a+n)+2*sig*N → (L:ℝ) ≤ v-(a+n)+2*sig*N → v-a ≤ N →
    ∀ e : ∀ l, ι l, (∀ l, e l ∈ S l) → (∀ l, d l (e l) = .parallel a (a+n)) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    100*(2:ℝ)^(-(a:ℝ)) ≤ dist ((Q 0).descendant A).center ((Q 1).descendant B).center →
    dist ((Q 0).descendant A).center ((Q 1).descendant B).center ≤ 2000*(2:ℝ)^(-(a:ℝ)) →
    let X := (Q 0).descendant A
    let Y := (Q 1).descendant B
    let β := fun l => inheritedCircleSymbol (S l) (d l) (k l) (Q l) (ρ l) (mass l) N lam sig J i (h l)
    let M := fun l => ((2:ℝ)^N)^(-mass l (a+n))
    let Uc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 0) ((Q 0).descendant P).carrier (M 0) (β 0) z.1 z.2
    let Vc := fun P : CellPath => fun z : ℝ × UnitCircle =>
      sourceAngularTransform (ρ 1) ((Q 1).descendant P).carrier (M 1) (β 1) z.1 z.2
    sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1) ≠ ⊤ ∧
    (sourceParentHF a v Ψ X Y (ρ 0) (ρ 1) (((2:ℝ)^N)^(-mass 0 a)) (((2:ℝ)^N)^(-mass 1 a)) (β 0) (β 1)).toReal ≤
      ((2:ℝ)^N)^(
        -(mass 0 (a+n)-((a:ℝ)+n)/N-(mass 0 a-(a:ℝ)/N))
        -(mass 1 (a+n)-((a:ℝ)+n)/N-(mass 1 a-(a:ℝ)/N))
        +min (height (fun t : ℕ => mass 0 t-(t:ℝ)/(N:ℝ)) a (a+n))
          (height (fun t : ℕ => mass 1 t-(t:ℝ)/(N:ℝ)) a (a+n))+4000*(lam+sig)+η) *
      finiteEnergyMaximum (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
        (fun row => sourceAngularH (a+n) v Ψ (Uc row.1) (Vc row.2)) + ((2:ℝ)^N)^(-T) := by
  classical
  obtain ⟨N₁,hfixed⟩ := uniform_actual_distance_equation12_fixed hsig hgap hc hcap K lam T hlam hT hJ hΨ hpos hs
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hη (589824:ℝ)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S d k hcard hK L hL Q hQ ρ mass B δ hd i h hi hh hhb a n v hp hlow hu ht hLu hv
    e he hdesc A B' hA hB hlo hsep
  have hg := hfixed N ((le_max_left _ _).trans hN) S d k hcard hK L hL Q hQ ρ mass B δ hd
    i h hi hh hhb a n v hp hlow hu ht hLu hv e he hdesc A B' hA hB hlo hsep
  have hcoef (x : ℝ) : 589824*((2:ℝ)^N)^x ≤ ((2:ℝ)^N)^(x+η) := by
    rw [Real.rpow_add (by positivity : (0:ℝ)<(2:ℝ)^N)]
    nlinarith [mul_le_mul_of_nonneg_right (hconst N ((le_max_right _ _).trans hN))
      (by positivity : (0:ℝ) ≤ ((2:ℝ)^N)^x)]
  dsimp only at hg ⊢
  refine ⟨hg.1,hg.2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (hcoef _) (finiteEnergyMaximum_nonneg _ _)) (le_refl _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ContinuousCoefficientShell
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
 theorem integrable_coeff_norm_power {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c F : α → ℂ) (hic : Integrable c μ) (hF : Measurable F)
    {C : ℝ} (_ : 0 ≤ C) (hb : ∀ x, ‖F x‖ ≤ C) (n : ℕ) :
    Integrable (fun x => ‖c x‖ * ‖F x‖^n) μ := by
  apply (hic.norm.mul_const (C^n)).mono'
    (hic.aestronglyMeasurable.norm.mul (hF.aestronglyMeasurable.norm.pow n))
  filter_upwards with x
  change ‖‖c x‖ * ‖F x‖^n‖ ≤ ‖c x‖ * C^n
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) n) (norm_nonneg _)
 theorem continuous_coefficient_shell_square (μ : Measure ℝ) [IsFiniteMeasure μ]
    (c : Plane → ℂ) (hc : Measurable c) (hic : Integrable c)
    (F : Plane × ℝ → ℂ) (hF : Measurable F)
    {C B : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C)
    (hB : ∀ ξ, (∫ r, ‖F (ξ,r)‖^2 ∂μ) ≤ B) :
    (∫ r, ‖∫ ξ, c ξ * F (ξ,r)‖^2 ∂μ) ≤ (∫ ξ, ‖c ξ‖)^2 * B := by
  let W := ∫ ξ, ‖c ξ‖
  have hW : 0 ≤ W := integral_nonneg (fun _ => norm_nonneg _)
  have hiJoint : Integrable (fun p : Plane × ℝ => ‖c p.1‖ * ‖F p‖^2)
      (volume.prod μ) := by
    apply ((hic.norm.comp_fst μ).mul_const (C^2)).mono'
      ((hic.aestronglyMeasurable.norm.comp_fst).mul (hF.aestronglyMeasurable.norm.pow 2))
    filter_upwards with p
    change ‖‖c p.1‖ * ‖F p‖^2‖ ≤ ‖c p.1‖ * C^2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb p) 2) (norm_nonneg _)
  have hPoint (r : ℝ) : ‖∫ ξ, c ξ * F (ξ,r)‖^2 ≤
      W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2) := by
    have hmF : Measurable (fun ξ => F (ξ,r)) := hF.comp (measurable_id.prodMk measurable_const)
    have hi₁ := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic hmF hC (fun ξ => hb (ξ,r)) 1
    have hi₂ := integrable_coeff_norm_power volume c (fun ξ => F (ξ,r)) hic hmF hC (fun ξ => hb (ξ,r)) 2
    exact norm_integral_coeff_square volume c (fun ξ => F (ξ,r)) hic
      (by simpa only [pow_one] using hi₁) hi₂
  have hm : Measurable (fun r => ∫ ξ, c ξ * F (ξ,r)) :=
    ((hc.comp measurable_fst).mul hF).stronglyMeasurable.integral_prod_left'.measurable
  have hiBound : Integrable (fun r => W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2)) μ :=
    hiJoint.integral_prod_right.const_mul W
  have hiMix : Integrable (fun r => ‖∫ ξ, c ξ * F (ξ,r)‖^2) μ :=
    hiBound.mono' (hm.norm.pow_const 2).aestronglyMeasurable (by
      filter_upwards with r
      change ‖‖∫ ξ, c ξ * F (ξ,r)‖^2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖∫ ξ, c ξ * F (ξ,r)‖))]
      exact hPoint r)
  calc
    _ ≤ ∫ r, W * (∫ ξ, ‖c ξ‖ * ‖F (ξ,r)‖^2) ∂μ :=
      integral_mono hiMix hiBound hPoint
    _ = W * (∫ ξ, ‖c ξ‖ * (∫ r, ‖F (ξ,r)‖^2 ∂μ)) := by
      rw [integral_const_mul, ← integral_integral_swap
        (f := fun ξ r => ‖c ξ‖ * ‖F (ξ,r)‖^2) hiJoint]
      simp_rw [integral_const_mul]
    _ ≤ W * (∫ ξ, ‖c ξ‖ * B) := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply integral_mono
      · simpa only [integral_const_mul] using hiJoint.integral_prod_left
      · exact hic.norm.mul_const B
      · intro ξ
        exact mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; dsimp [W]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FiniteWeightedShell
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem finite_weighted_shell_square {ι : Type*} (s : Finset ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hi : ∀ i ∈ s, Integrable (fun r => ‖F i r‖^2) μ)
    (hm : ∀ i ∈ s, AEStronglyMeasurable (F i) μ)
    (hB : ∀ i ∈ s, (∫ r, ‖F i r‖^2 ∂μ) ≤ (w i)^2*B) :
    (∫ r, ‖∑ i ∈ s, F i r‖^2 ∂μ) ≤ (∑ i ∈ s, w i)^2*B := by
  classical
  have hz (i : ι) (his : i ∈ s) (hwi : w i = 0) :
      ∀ᵐ r ∂μ, F i r = 0 := by
    have he : (∫ r, ‖F i r‖^2 ∂μ) = 0 :=
      le_antisymm (by simpa [hwi] using hB i his)
        (integral_nonneg (fun _ => sq_nonneg _))
    have hh := (integral_eq_zero_iff_of_nonneg (fun r => sq_nonneg (‖F i r‖)) (hi i his)).mp he
    filter_upwards [hh] with r hr
    simpa using hr
  have hae : ∀ᵐ r ∂μ, ∀ i ∈ s, w i = 0 → F i r = 0 := by
    exact (eventually_all_finset s).mpr (fun i his =>
      (ae_all_iff).mpr (fun hwi => hz i his hwi))
  let G : ℝ → ℝ := fun r => ∑ i ∈ s, ‖F i r‖^2 / w i
  let W : ℝ := ∑ i ∈ s, w i
  have hW : 0 ≤ W := Finset.sum_nonneg hw
  have hgi : Integrable G μ := integrable_finsetSum s
    (fun i his => (hi i his).div_const (w i))
  have hpoint : ∀ᵐ r ∂μ, ‖∑ i ∈ s, F i r‖^2 ≤ W*G r := by
    filter_upwards [hae] with r hr
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
      (fun i his => div_nonneg (sq_nonneg _) (hw i his))
    intro i his
    by_cases hwi : w i = 0
    · simp [hwi,hr i his hwi]
    · rw [mul_div_cancel₀ _ hwi]
  have hsi : Integrable (fun r => ‖∑ i ∈ s, F i r‖^2) μ := by
    have hsm : AEStronglyMeasurable (fun r => ∑ i ∈ s, F i r) μ := by
      convert Finset.aestronglyMeasurable_sum s hm using 1
      ext r
      simp
    apply (hgi.const_mul W).mono' (hsm.norm.pow 2)
    filter_upwards [hpoint] with r hr
    change ‖‖∑ i ∈ s, F i r‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hr
  have hBi (i : ι) (his : i ∈ s) :
      (∫ r, ‖F i r‖^2 ∂μ) / w i ≤ w i*B := by
    by_cases hwi : w i = 0
    · simp [hwi]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hw i his) (Ne.symm hwi))).mpr
      nlinarith [hB i his]
  calc
    _ ≤ ∫ r, W*G r ∂μ := integral_mono_ae hsi (hgi.const_mul W) hpoint
    _ = W * ∑ i ∈ s, (∫ r, ‖F i r‖^2 ∂μ) / w i := by
      rw [integral_const_mul,integral_finsetSum s (fun i his => (hi i his).div_const (w i))]
      simp only [integral_div]
    _ ≤ W * ∑ i ∈ s, w i*B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hBi) hW
    _ = _ := by rw [← Finset.sum_mul]; dsimp [W]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteSquareIntegrable
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
theorem finite_sum_square_integrable {ι : Type*} (s : Finset ι)
    (μ : Measure ℝ) (F : ι → ℝ → ℂ)
    (hm : ∀ i ∈ s, Measurable (F i))
    (hi : ∀ i ∈ s, Integrable (fun r => ‖F i r‖^2) μ) :
    Integrable (fun r => ‖∑ i ∈ s, F i r‖^2) μ := by
  have hsm : Measurable (fun r => ∑ i ∈ s, F i r) := by
    exact Finset.measurable_sum s hm
  have hb := (integrable_finsetSum s hi).const_mul (∑ _i ∈ s, (1:ℝ))
  apply hb.mono' (hsm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with r
  change ‖‖∑ i ∈ s, F i r‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s _) 2).trans
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun _ => (1:ℝ)) (g := fun i => ‖F i r‖^2) (r := fun i => ‖F i r‖)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualFullCircleStationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem inheritedCircleSymbol_periodic {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) :
    Function.Periodic (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) (2*Real.pi) := by
  have hp := (inheritedMaskProduct_periodic S b k Q ρ m N lam sig J i (fun _ => x)).nat_mul 2
  intro θ
  simp only [inheritedCircleSymbol_comp]
  rw [show inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) (θ+2*Real.pi) =
      inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) θ from by simpa using hp θ]
 theorem uniform_actual_full_circle_stationary {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) (K : ℕ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L ≤ N, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 →
    ∀ θ₀ Λ : ℝ, ((2:ℝ)^N)^(c*sig) ≤ Λ →
    sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    let f := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)
    ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) -
      fullCircleStationaryExpansion Λ (fun θ => f (θ+θ₀)) n‖ ≤
      Λ^(-1/2:ℝ)*((2:ℝ)^N)^(-T) := by
  obtain ⟨n,hn⟩ := full_circle_stationary_power (T := T) hc hsig
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_symbol_derivatives_upto hsig K (2*(n+1)+2)
  obtain ⟨N₂,h₂⟩ := hn C hC
  refine ⟨n,max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m lam J i h x hx θ₀ Λ hlower hratio
  let f : ℝ → ℂ := fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)
  have hf : ContDiff ℝ ∞ f := inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x
  have hp : Function.Periodic f (2*Real.pi) := inheritedCircleSymbol_periodic S b k Q ρ m N lam sig J i h x
  have hfs : ContDiff ℝ ∞ (fun θ => f (θ+θ₀)) := hf.comp (contDiff_id.add contDiff_const)
  have hps : Function.Periodic (fun θ => f (θ+θ₀)) (2*Real.pi) := by
    intro θ
    change f (θ+2*Real.pi+θ₀) = f (θ+θ₀)
    rw [show θ+2*Real.pi+θ₀ = (θ+θ₀)+2*Real.pi by ring,hp]
  have hb : ∀ j ≤ 2*(n+1)+2, ∀ θ, ‖iteratedDeriv j (fun θ => f (θ+θ₀)) θ‖ ≤
      C*sourceSymbolScale N sig L^j := by
    intro j hj θ
    rw [iteratedDeriv_comp_add_const]
    exact h₁ N ((le_max_left _ _).trans hN) S b k hcard hK L hL Q hQ ρ m lam J i h x hx j hj _
  change ‖(∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ (θ-θ₀)*f θ) - _‖ ≤ _
  rw [rotated_circle_integral Λ θ₀ hp]
  exact h₂ N ((le_max_right _ _).trans hN) hfs hps (sourceSymbolScale_one_le N hsig.le L)
    hlower (sourceSymbolScale_upper N hsig.le hLN) hratio hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFarStationaryScale
section
namespace OAI
namespace PlanarFalconer
 theorem sourceSymbolScale_dyadic (N : ℕ) (sig : ℝ) (L : ℕ) :
    sourceSymbolScale N sig L =
      max ((2:ℝ)^((N:ℝ)*sig)) ((2:ℝ)^((L:ℝ)-49*(N:ℝ)*sig)) := by
  unfold sourceSymbolScale
  rw [mul_max_of_nonneg _ _ (by positivity),mul_one]
  congr 1
  · exact (Real.rpow_natCast_mul (by norm_num) N sig).symm
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
 theorem sourceSymbolScale_far_square {sig L₀ : ℝ} (hsig : 0 ≤ sig)
    (N L : ℕ) (hL : (L:ℝ) ≤ L₀) (hL₀ : 10*sig*(N:ℝ) ≤ L₀) :
    sourceSymbolScale N sig L^2 ≤ (2:ℝ)^(2*L₀)*((2:ℝ)^N)^(-18*sig) := by
  have hn : 0 ≤ (N:ℝ)*sig := mul_nonneg (Nat.cast_nonneg _) hsig
  have hbase : sourceSymbolScale N sig L ≤ (2:ℝ)^(L₀-9*(N:ℝ)*sig) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith
  apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hbase 2).trans_eq
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring
 theorem actual_far_stationary_slack {sig L₀ Λ : ℝ} (hsig : 0 ≤ sig)
    (N L : ℕ) (hL : (L:ℝ) ≤ L₀) (hL₀ : 10*sig*(N:ℝ) ≤ L₀)
    (hΛ : (2:ℝ)^(2*L₀) ≤ Λ) :
    ((2:ℝ)^N)^(18*sig) ≤ Λ ∧
      sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-18*sig) := by
  have hΛpos : 0 < Λ := (by positivity : (0:ℝ) < (2:ℝ)^(2*L₀)).trans_le hΛ
  refine ⟨?_,(div_le_iff₀ hΛpos).mpr ?_⟩
  · apply le_trans _ hΛ
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_nonneg (Nat.cast_nonneg N) hsig]
  · exact (sourceSymbolScale_far_square hsig N L hL hL₀).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ((2:ℝ)^N)^(-18*sig)))
 theorem far_bump_frequency {v h L₀ d s : ℝ} (hv : v-h = 2*L₀)
    (hd : 4*(2:ℝ)^(-h) ≤ d) (hs : 1/4 ≤ s) :
    (2:ℝ)^(2*L₀) ≤ (2:ℝ)^v*s*d := by
  have hdpos : 0 < d := (by positivity : 0 < 4*(2:ℝ)^(-h)).trans_le hd
  calc
    _ = (2:ℝ)^v*(1/4)*(4*(2:ℝ)^(-h)) := by
      rw [← hv,sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hd
      (by positivity) (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceGoodSet
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem measurable_pairRadialUnit :
    Measurable (fun z : Plane × Plane => sourceRadialUnit z.2 z.1) := by
  apply Measurable.subtype_mk
  change Measurable (fun z : Plane × Plane => sourceRadialVector z.2 z.1)
  unfold sourceRadialVector
  exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    measurable_const (by (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit_joint; fun_prop))
public noncomputable def endpointDescriptorGood (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (d : PolicyDescriptor) : Set (Plane × UnitCircle) :=
  {z | ∀ P ∈ dyadicPaths (descriptorAnchor d),
    z.1 ∈ (Q.descendant P).carrier →
    z.2 ∈ descriptorGoodSet Q ρ m N lam sig J i P d}
theorem measurable_endpointDescriptorGood (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (d : PolicyDescriptor) :
    MeasurableSet (endpointDescriptorGood Q ρ m N lam sig J i d) := by
  simp only [endpointDescriptorGood, ofPred_forall]
  apply MeasurableSet.iInter
  intro P
  apply MeasurableSet.iInter
  intro _
  exact ((Q.descendant P).measurable.preimage measurable_fst).himp
    ((measurable_descriptorGoodSet Q ρ m N lam sig J i P d).preimage measurable_snd)
public noncomputable def positiveDistanceGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N q a t : ℕ) (lam sig : ℝ) (J i : ℕ) : Set (Plane × Plane) :=
  {z | ∀ d ∈ policyDescriptorList (fun n => m n-(n:ℝ)/(N:ℝ)) N q a t,
    (z.1, sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood Q ρ m N lam sig J i d ∧
    (z.2, sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood Q ρ m N lam sig J i d}
theorem measurable_positiveDistanceGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N q a t : ℕ) (lam sig : ℝ) (J i : ℕ) :
    MeasurableSet (positiveDistanceGoodSet Q ρ m N q a t lam sig J i) := by
  simp only [positiveDistanceGoodSet, ofPred_forall]
  apply Finset.measurableSet_biInter
  intro d _
  exact ((measurable_endpointDescriptorGood Q ρ m N lam sig J i d).preimage
    (measurable_fst.prodMk measurable_pairRadialUnit)).inter
    ((measurable_endpointDescriptorGood Q ρ m N lam sig J i d).preimage
    (measurable_snd.prodMk measurable_pairRadialUnit))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistancePushforward
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public structure PositiveDistanceData where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  a : ℕ
  t : ℕ
  lam : ℝ
  sig : ℝ
  J : ℕ
  i : ℕ
  X : CellPath
  Y : CellPath
namespace PositiveDistanceData
public noncomputable def good (d : PositiveDistanceData) : Set (Plane × Plane) :=
  positiveDistanceGoodSet d.Q d.ρ d.mass d.N d.q d.a d.t d.lam d.sig d.J d.i
theorem measurable_good (d : PositiveDistanceData) : MeasurableSet d.good :=
  measurable_positiveDistanceGoodSet _ _ _ _ _ _ _ _ _ _ _
public noncomputable def cellPair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  (d.ρ.restrict (d.Q.descendant d.X).carrier).prod
    (d.ρ.restrict (d.Q.descendant d.Y).carrier)
public noncomputable def pair (d : PositiveDistanceData) : Measure (Plane × Plane) :=
  d.cellPair.restrict d.good
public noncomputable def distance (d : PositiveDistanceData) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) d.pair
public instance cellPair_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.cellPair := by unfold cellPair; infer_instance
public instance pair_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.pair := by unfold pair; infer_instance
public instance distance_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    IsFiniteMeasure d.distance := by unfold distance; infer_instance
public noncomputable def width (d : PositiveDistanceData) : ℝ := (2:ℝ)^(-(d.t:ℝ))
public noncomputable def levelMass (d : PositiveDistanceData) : ℝ :=
  ((2:ℝ)^d.N)^(-d.mass d.a)
public noncomputable def normalization (d : PositiveDistanceData) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a) / d.levelMass^4)
public noncomputable def coincidence (d : PositiveDistanceData) : ℝ≥0∞ :=
  d.normalization * (d.pair.prod d.pair)
    {z | |dist z.1.1 z.1.2 - dist z.2.1 z.2.2| ≤ 100*d.width}
theorem distance_apply (d : PositiveDistanceData) {s : Set ℝ} (hs : MeasurableSet s) :
    d.distance s = d.cellPair {z | dist z.1 z.2 ∈ s ∧ z ∈ d.good} := by
  rw [distance,Measure.map_apply (continuous_fst.dist continuous_snd).measurable hs,
    pair,Measure.restrict_apply ((continuous_fst.dist continuous_snd).measurable hs)]
  rfl
theorem distance_prod (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] :
    d.distance.prod e.distance = Measure.map
      (fun z : (Plane × Plane) × (Plane × Plane) =>
        (dist z.1.1 z.1.2, dist z.2.1 z.2.2)) (d.pair.prod e.pair) :=
  Measure.map_prod_map _ _ (continuous_fst.dist continuous_snd).measurable
    (continuous_fst.dist continuous_snd).measurable
theorem distance_collision (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] (w : ℝ) :
    (d.distance.prod d.distance) {z : ℝ × ℝ | |z.1-z.2| ≤ w} =
      (d.pair.prod d.pair) {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ w} := by
  rw [distance_prod,Measure.map_apply (by fun_prop) (by measurability)]
  rfl
theorem coincidence_four_point (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    d.coincidence = d.normalization * (d.cellPair.prod d.cellPair)
      {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100*d.width ∧
        z.1 ∈ d.good ∧ z.2 ∈ d.good} := by
  rw [coincidence,pair,Measure.prod_restrict,Measure.restrict_apply (by measurability)]
  rfl
theorem lintegral_distance_prod (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂d.distance.prod e.distance) =
      ∫⁻ z, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2) ∂d.pair.prod e.pair := by
  rw [distance_prod,lintegral_map hF (by fun_prop)]
theorem lintegral_drop_extra_restriction (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F)
    (S : Set ((Plane × Plane) × (Plane × Plane))) :
    (∫⁻ z in S, F (dist z.1.1 z.1.2,dist z.2.1 z.2.2) ∂d.pair.prod e.pair) ≤
      ∫⁻ z, F z ∂d.distance.prod e.distance := by
  rw [lintegral_distance_prod d e F hF]
  exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceMasks
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem descriptorSpatialMask_eq_one_of_good (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) {x : Plane} {dir : UnitCircle}
    (hx : ∃ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b), x ∈ (Q.descendant P).carrier)
    (hg : (x,dir) ∈ endpointDescriptorGood Q ρ m N lam sig J i b) :
    descriptorSpatialMask Q ρ m N lam sig J i b x dir = 1 := by
  obtain ⟨P,hP,hx⟩ := hx
  unfold descriptorSpatialMask
  rw [spatialAnchorMask_eq Q hQ ρ _ _ _ _ hP hx]
  exact circleTestMask_eq_one _ _ _ (hg P (Finset.mem_filter.mp hP).1 hx)
namespace PositiveDistanceData
public noncomputable def minimalMask (d : PositiveDistanceData) (z : Plane × Plane) : ℝ :=
  descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.1 (sourceRadialUnit z.2 z.1) *
  descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.2 (sourceRadialUnit z.2 z.1)
theorem measurable_minimalMask (d : PositiveDistanceData) :
    Measurable d.minimalMask := by
  let descriptors := policyDescriptorList
    (fun level => d.mass level-(level:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  let mask : Plane × UnitCircle → ℝ := fun point =>
    descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i descriptors
      point.1 point.2
  have hmask : Measurable mask :=
    measurable_descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i descriptors
  change Measurable (fun point : Plane × Plane =>
    mask (point.1, sourceRadialUnit point.2 point.1) *
      mask (point.2, sourceRadialUnit point.2 point.1))
  exact (hmask.comp (measurable_fst.prodMk measurable_pairRadialUnit)).mul
    (hmask.comp (measurable_snd.prodMk measurable_pairRadialUnit))
theorem minimalMask_bounds (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) : 0 ≤ d.minimalMask z ∧ d.minimalMask z ≤ 1 := by
  have h₁ := descriptorListMask_bounds d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.1 (sourceRadialUnit z.2 z.1)
  have h₂ := descriptorListMask_bounds d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i
    (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
    z.2 (sourceRadialUnit z.2 z.1)
  exact ⟨mul_nonneg h₁.1 h₂.1,
    (mul_le_mul_of_nonneg_right h₁.2 h₂.1).trans (by simpa only [one_mul] using h₂.2)⟩
theorem ae_minimalMask_eq_one_on_good (d : PositiveDistanceData) [SFinite d.ρ]
    (hQ : 0 < d.Q.side) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ∀ᵐ z ∂d.cellPair, z ∈ d.good → d.minimalMask z = 1 := by
  have ha : ∀ᵐ x ∂d.ρ, ∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths d.Q d.ρ n,
      x ∈ (d.Q.descendant P).carrier :=
    ae_all_iff.mpr (fun n => ae_occupied_anchor d.Q d.ρ hcarry n)
  change ∀ᵐ z ∂(d.ρ.restrict (d.Q.descendant d.X).carrier).prod
    (d.ρ.restrict (d.Q.descendant d.Y).carrier), _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae ha),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae ha)] with z hz₁ hz₂ hg
  have hprod : ∀ x : Plane,
      (∀ n : ℕ, ∃ P ∈ occupiedAnchorPaths d.Q d.ρ n, x ∈ (d.Q.descendant P).carrier) →
      (∀ b ∈ policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t,
        (x,sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b) →
      descriptorListMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i
        (policyDescriptorList (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)
        x (sourceRadialUnit z.2 z.1) = 1 := by
    intro x hx hgood
    exact Finset.prod_eq_one (fun b hb => descriptorSpatialMask_eq_one_of_good
      d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i b (hx _) (hgood b hb))
  rw [minimalMask,hprod z.1 hz₁ (fun b hb => (hg b hb).1),
    hprod z.2 hz₂ (fun b hb => (hg b hb).2),one_mul]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceWeight
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def spatialWeight (d : PositiveDistanceData) (z : Plane × Plane) : ℝ :=
  (dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)))^(-(1/2:ℝ)) * d.minimalMask z
theorem measurable_spatialWeight (d : PositiveDistanceData) :
    Measurable d.spatialWeight := by
  unfold spatialWeight
  exact ((continuous_fst.dist continuous_snd).measurable.div_const _).pow_const _ |>.mul
    d.measurable_minimalMask
theorem spatialWeight_nonneg (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (z : Plane × Plane) : 0 ≤ d.spatialWeight z :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg dist_nonneg (by positivity)) _)
    (d.minimalMask_bounds hQ z).1
public def StronglySeparated (d : PositiveDistanceData) : Prop :=
  (d.Q.descendant d.X).side ≤ (2:ℝ)^(-(d.a:ℝ)) ∧
  (d.Q.descendant d.Y).side ≤ (2:ℝ)^(-(d.a:ℝ)) ∧
  100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ∧
  dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))
theorem stronglySeparated_of_unit (d : PositiveDistanceData) (hQ : d.Q.side = 1)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (hl : 100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center)
    (hu : dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))) :
    d.StronglySeparated := by
  refine ⟨?_,?_,hl,hu⟩
  · simp only [DyadicSquare.descendant_side,hQ,hX,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div,le_refl]
  · simp only [DyadicSquare.descendant_side,hQ,hY,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div,le_refl]
theorem separated_distance_ratio (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) :
    96 ≤ dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)) ∧
    dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ)) ≤ 2004 := by
  have h := dyadic_strong_separation_endpoints _ _
    (d.Q.descendant_side_pos hQ d.X) (d.Q.descendant_side_pos hQ d.Y)
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hx hy
  exact ⟨(le_div_iff₀ (by positivity)).mpr h.1,
    (div_le_iff₀ (by positivity)).mpr h.2⟩
theorem spatialWeight_le_one (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) : d.spatialWeight z ≤ 1 := by
  have hr := d.separated_distance_ratio hQ hs hx hy
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (by linarith :
    1 ≤ dist z.1 z.2 / (2:ℝ)^(-(d.a:ℝ))) (by norm_num : -(1/2:ℝ) ≤ 0)
  exact (mul_le_of_le_one_left (d.minimalMask_bounds hQ z).1 hpow).trans
    (d.minimalMask_bounds hQ z).2
theorem spatialWeight_lower (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {z : Plane × Plane}
    (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) (hm : d.minimalMask z = 1) :
    (2004:ℝ)^(-(1/2:ℝ)) ≤ d.spatialWeight z := by
  rw [spatialWeight,hm,mul_one]
  have hr := d.separated_distance_ratio hQ hs hx hy
  exact Real.rpow_le_rpow_of_nonpos (by linarith) hr.2 (by norm_num)
theorem ae_cellPair_mem (d : PositiveDistanceData) [SFinite d.ρ] :
    ∀ᵐ z ∂d.cellPair, z.1 ∈ (d.Q.descendant d.X).carrier ∧
      z.2 ∈ (d.Q.descendant d.Y).carrier := by
  exact (Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (d.Q.descendant d.X).measurable)).and
    (Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (d.Q.descendant d.Y).measurable))
theorem ae_spatialWeight_bounds (d : PositiveDistanceData) [SFinite d.ρ] (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    ∀ᵐ z ∂d.cellPair, (0 ≤ d.spatialWeight z ∧ d.spatialWeight z ≤ 1) ∧
      (z ∈ d.good → (2004:ℝ)^(-(1/2:ℝ)) ≤ d.spatialWeight z) := by
  filter_upwards [d.ae_cellPair_mem,d.ae_minimalMask_eq_one_on_good hQ hcarry] with z hz hm
  exact ⟨⟨d.spatialWeight_nonneg hQ z,d.spatialWeight_le_one hQ hs hz.1 hz.2⟩,
    fun hg => d.spatialWeight_lower hQ hs hz.1 hz.2 (hm hg)⟩
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.MinimalDescriptorLength
section
namespace OAI
namespace PlanarFalconer
theorem originDescriptor_length_le_anchor (A : ℕ → ℝ) {N q b u : ℕ}
    {d : PolicyDescriptor} (hd : d ∈ originDescriptors A N q b u) :
    descriptorLength d ≤ descriptorAnchor d := by
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.sub_le _ _
  · split_ifs at hd with h
    · obtain rfl := Finset.mem_singleton.mp hd
      dsimp [descriptorLength,descriptorAnchor]
      omega
    · simp at hd
theorem policyDescriptor_twice_length (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    a + 2*descriptorLength d ≤ t := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,ha,ht,hw⟩ := Finset.mem_filter.mp hz
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  have hl := originDescriptor_length A hq hu hw hd
  have hp := originDescriptor_length_le_anchor A hd
  omega
theorem policyDescriptor_length_le_half (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    descriptorLength d ≤ (t-a)/2 := by
  have := policyDescriptor_twice_length A hq hd
  omega
theorem policyDescriptor_real_length (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {d : PolicyDescriptor}
    (hd : d ∈ policyDescriptorList A N q a t) :
    2*(descriptorLength d:ℝ) ≤ (t:ℝ)-(a:ℝ) := by
  have h : (a:ℝ)+2*(descriptorLength d:ℝ) ≤ (t:ℝ) := by
    exact_mod_cast policyDescriptor_twice_length A hq hd
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellStationaryScale
section
namespace OAI
namespace PlanarFalconer
theorem high_shell_gap {sig : ℝ} {N q a t : ℕ} {v : ℝ}
    (hq : sig*(N:ℝ) ≤ (q:ℝ)) (hw : a+100*q < t)
    (hv : (t:ℝ)-sig*N ≤ v) : 99*sig*N ≤ v-a := by
  have hw' : (a:ℝ)+100*(q:ℝ) < (t:ℝ) := by exact_mod_cast hw
  linarith
theorem high_shell_stationary_slack {sig v Λ : ℝ} (hsig : 0 ≤ sig)
    (N L a t : ℕ) (hL : 2*(L:ℝ) ≤ (t:ℝ)-a)
    (hgap : 99*sig*N ≤ v-a) (hv : (t:ℝ)-sig*N ≤ v)
    (hΛ : (2:ℝ)^(v-a) ≤ Λ) :
    ((2:ℝ)^N)^(90*sig) ≤ Λ ∧
    sourceSymbolScale N sig L^2/Λ ≤ ((2:ℝ)^N)^(-90*sig) := by
  have hn : 0 ≤ (N:ℝ)*sig := mul_nonneg (Nat.cast_nonneg _) hsig
  have hΛpos : 0 < Λ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hΛ
  have hD : sourceSymbolScale N sig L ≤ (2:ℝ)^((v-a-90*(N:ℝ)*sig)/2) := by
    rw [sourceSymbolScale_dyadic]
    apply max_le <;> apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    · nlinarith
    · nlinarith
  have hD2 : sourceSymbolScale N sig L^2 ≤ (2:ℝ)^(v-a)*((2:ℝ)^N)^(-90*sig) := by
    apply (pow_le_pow_left₀ (sourceSymbolScale_pos N sig L).le hD 2).trans_eq
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    push_cast
    ring
  refine ⟨?_,(div_le_iff₀ hΛpos).mpr ?_⟩
  · apply le_trans _ hΛ
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    nlinarith
  · exact hD2.trans (by simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ ((2:ℝ)^N)^(-90*sig)))
theorem high_shell_frequency {a v r d : ℝ}
    (hr : (2:ℝ)^(v-1) ≤ r) (hd : 96*(2:ℝ)^(-a) ≤ d) :
    (2:ℝ)^(v-a) ≤ r*d := by
  have hprod := mul_le_mul hr hd (by positivity : 0 ≤ 96*(2:ℝ)^(-a))
    ((Real.rpow_pos_of_pos (by norm_num) _).trans_le hr).le
  have he : (2:ℝ)^(v-1)*(96*(2:ℝ)^(-a)) = 48*(2:ℝ)^(v-a) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
    rw [show v-a = v+(-a) by ring,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring
  rw [he] at hprod
  linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (v-a)]
namespace PositiveDistanceData
theorem actual_high_shell_stationary_slack (d : PositiveDistanceData)
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (hsig : 0 ≤ d.sig)
    (hq : d.sig*d.N ≤ (d.q:ℝ)) (hw : d.a+100*d.q < d.t)
    {v r : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (hr : (2:ℝ)^(v-1) ≤ r)
    {z : Plane × Plane} (hx : z.1 ∈ (d.Q.descendant d.X).carrier)
    (hy : z.2 ∈ (d.Q.descendant d.Y).carrier) :
    ((2:ℝ)^d.N)^(90*d.sig) ≤ r*dist z.1 z.2 ∧
    sourceSymbolScale d.N d.sig ((d.t-d.a)/2)^2/(r*dist z.1 z.2) ≤
      ((2:ℝ)^d.N)^(-90*d.sig) := by
  have hat : d.a ≤ d.t := by omega
  have hl : 2*(((d.t-d.a)/2:ℕ):ℝ) ≤ (d.t:ℝ)-d.a := by
    have hh : 2*((d.t-d.a)/2) ≤ d.t-d.a := by omega
    have := (show (2:ℝ)*(((d.t-d.a)/2:ℕ):ℝ) ≤ ((d.t-d.a:ℕ):ℝ) by exact_mod_cast hh)
    simpa [Nat.cast_sub hat] using this
  have hd := (le_div_iff₀ (by positivity)).mp (d.separated_distance_ratio hQ hs hx hy).1
  exact high_shell_stationary_slack hsig d.N _ d.a d.t hl
    (high_shell_gap hq hw hv) hv (high_shell_frequency hr hd)
end PositiveDistanceData
end PlanarFalconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_4 : Prop := ∀ (k : ℕ), 4 ≤ k + 4
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_4

def H2 : Prop := OAI.Falconer._falcMilestone_4 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1
