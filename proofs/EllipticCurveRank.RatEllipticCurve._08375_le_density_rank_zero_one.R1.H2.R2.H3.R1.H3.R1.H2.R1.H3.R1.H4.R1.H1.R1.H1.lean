import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-! The geometric stabilizer preserves the projective Pfaffian locus. -/

-- Credit: @bigdegenenergy

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Matrix Finset
open scoped BigOperators Classical

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev Point (E : RatEllipticCurve) := (E.toWeierstrass.baseChange K).Point
private abbrev G := GL F K × GL F K

local instance baseElliptic (E : RatEllipticCurve) : (E.toWeierstrass.baseChange K).IsElliptic := by
  change (E.toWeierstrass.map (algebraMap ℚ K)).IsElliptic
  infer_instance

private def entry (p q : F) (c : ℚ) : Matrix F F ℚ :=
  single p q c - single q p c

private def base (a b : ℤ) : F → Matrix F F ℚ :=
  ![entry 0 2 1 + entry 2 4 (-a) + entry 3 4 b, entry 0 3 1 + entry 1 2 1,
    entry 0 4 1 + entry 2 3 (-1), entry 1 3 1 + entry 2 4 (-1), entry 1 4 1]

private def model (E : RatEllipticCurve) (i : F) : Matrix F F K :=
  (base E.A E.B i).map (Rat.castHom K)

private def acts (g : G) (v : F → Matrix F F K) : F → Matrix F F K :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private noncomputable def embed (E : RatEllipticCurve) : Point E → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def transform (g : G) (z : F → K) : F → K := z ᵥ* g.1⁻¹.1

def wedge (u v : F → K) : Matrix F F K :=
  vecMulVec u v - vecMulVec v u

def contract (V : F → Matrix F F K) (z : F → K) : Matrix F F K :=
  ∑ i, z i • V i

lemma contract_model (E : RatEllipticCurve) (z : F → K) :
    contract (model E) z =
    !![0, 0, z 0, z 1, z 2;
       0, 0, z 1, z 3, z 4;
       -(z 0), -(z 1), 0, -(z 2), -(E.A : K) * z 0 - z 3;
       -(z 1), -(z 3), z 2, 0, (E.B : K) * z 0;
       -(z 2), -(z 4), (E.A : K) * z 0 + z 3, -(E.B : K) * z 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [contract, model, base, entry, Fin.sum_univ_succ, Matrix.single, Matrix.sum_apply,
      sub_eq_add_neg, mul_comm]

lemma on_curve (E : RatEllipticCurve) (x y : K) :
    (E.toWeierstrass.baseChange K).Equation x y ↔
    y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  simp [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
    RatEllipticCurve.toWeierstrass]

lemma embed_ne_zero (E : RatEllipticCurve) (P : Point E) : embed E P ≠ 0 := by
  intro hz
  cases P with
  | zero => simpa [embed] using congrFun hz 4
  | some x y h => simpa [embed] using congrFun hz 0

lemma contract_embed (E : RatEllipticCurve) (P : Point E) :
    ∃ u v, contract (model E) (embed E P) = wedge u v := by
  cases P with
  | zero =>
    refine ⟨![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], ?_⟩
    rw [contract_model]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wedge, embed]
  | some x y hn =>
    have he := (on_curve E x y).mp hn.1
    refine ⟨![1, x, 0, y, (E.A : K) + x ^ 2], ![0, 0, 1, x, y], ?_⟩
    rw [contract_model]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wedge, embed, show y * y = x ^ 3 + (E.A : K) * x + (E.B : K) by simpa [pow_two] using he] <;> ring

lemma wedge_conj (M : Matrix F F K) (u v : F → K) :
    M * wedge u v * Mᵀ = wedge (M *ᵥ u) (M *ᵥ v) := by
  simp only [wedge, mul_sub, sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

lemma pluecker (u v : F → K) (i j k l : F) :
    wedge u v i j * wedge u v k l - wedge u v i k * wedge u v j l +
      wedge u v i l * wedge u v j k = 0 := by
  simp only [wedge, Matrix.sub_apply, vecMulVec_apply]
  ring

lemma contract_acts (g : G) (V : F → Matrix F F K) (z : F → K) :
    contract (acts g V) z = g.2.1 * contract V (z ᵥ* g.1.1) * g.2.1ᵀ := by
  simp only [contract, acts, smul_sum, smul_smul, mul_sum, sum_mul, mul_smul_comm,
    smul_mul_assoc, vecMul, dotProduct, sum_smul]
  rw [Finset.sum_comm]

lemma transform_right (g : G) (z : F → K) :
    transform g z ᵥ* g.1.1 = z := by
  rw [transform, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]

lemma recover (E : RatEllipticCurve) (z : F → K) (hz : z ≠ 0)
    (u v : F → K) (hM : contract (model E) z = wedge u v) :
    ∃ P : Point E, ∃ c : K, c ≠ 0 ∧ z = c • embed E P := by
  have h1 := pluecker u v 0 1 2 3
  have h2 := pluecker u v 0 1 2 4
  have h3 := pluecker u v 0 2 3 4
  have h4 := pluecker u v 1 2 3 4
  rw [← hM, contract_model] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  by_cases h0 : z 0 = 0
  · rw [h0] at h1 h3 h4
    have hz1 : z 1 = 0 := by simpa using h1
    have hz2 : z 2 = 0 := by simpa [hz1] using h3
    have hz3 : z 3 = 0 := by simpa [hz1, hz2] using h4
    refine ⟨.zero, z 4, ?_, ?_⟩
    · intro hz4
      apply hz
      funext i
      fin_cases i <;> simp [h0, hz1, hz2, hz3, hz4]
    · funext i
      fin_cases i <;> simp [embed, h0, hz1, hz2, hz3]
  · let x := z 1 / z 0
    let y := z 2 / z 0
    have hx : x * z 0 = z 1 := div_mul_cancel₀ _ h0
    have hy : y * z 0 = z 2 := div_mul_cancel₀ _ h0
    have h1' : z 3 = x ^ 2 * z 0 := by
      apply mul_right_cancel₀ h0
      calc z 3 * z 0 = z 1 ^ 2 := by linear_combination -h1
        _ = (x ^ 2 * z 0) * z 0 := by rw [← hx]; ring
    have h2' : z 4 = x * y * z 0 := by
      apply mul_right_cancel₀ h0
      calc z 4 * z 0 = z 2 * z 1 := by linear_combination -h2
        _ = (x * y * z 0) * z 0 := by rw [← hx, ← hy]; ring
    have he : y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 h0)
      calc y ^ 2 * z 0 ^ 2 = z 2 ^ 2 := by rw [← hy]; ring
        _ = (E.B : K) * z 0 ^ 2 + (E.A : K) * z 1 * z 0 + z 1 * z 3 := by
          linear_combination -h3
        _ = (x ^ 3 + (E.A : K) * x + (E.B : K)) * z 0 ^ 2 := by
          rw [← hx, h1']
          ring
    have he' := (on_curve E x y).mpr he
    have hn := WeierstrassCurve.Affine.equation_iff_nonsingular.mp he'
    refine ⟨.some x y hn, z 0, h0, ?_⟩
    funext i
    fin_cases i <;> simp [embed, mul_comm (z 0), h1', h2', x, y, h0]

lemma preserves (E : RatEllipticCurve) (g : G)
    (hg : acts g (model E) = model E) (P : Point E) :
    ∃ Q : Point E, ∃ c : K, c ≠ 0 ∧ transform g (embed E P) = c • embed E Q := by
  let z := transform g (embed E P)
  have hz : z ≠ 0 := by
    intro he
    apply embed_ne_zero E P
    rw [← transform_right g (embed E P), show transform g (embed E P) = 0 from he,
      zero_vecMul]
  obtain ⟨u, v, huv⟩ := contract_embed E P
  refine recover E z hz (g.2.1 *ᵥ u) (g.2.1 *ᵥ v) ?_
  calc
    contract (model E) z = contract (acts g (model E)) z := congrArg (contract · z) hg.symm
    _ = _ := by rw [contract_acts, show z ᵥ* g.1.1 = embed E P from transform_right g _, huv, wedge_conj]

end
end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  exact OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1.preserves
