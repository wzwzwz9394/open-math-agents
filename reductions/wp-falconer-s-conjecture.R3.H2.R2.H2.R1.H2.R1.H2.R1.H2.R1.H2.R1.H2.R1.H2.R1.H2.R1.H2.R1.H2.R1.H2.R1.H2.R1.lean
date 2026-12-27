import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Estimates.NonstationaryScales
section
namespace OAI
namespace Falconer
theorem graph_nonstationary_ratio_bound {R c₀ σ a p v L : ℝ}
    (hR : 1 ≤ R) (hc₀ : 0 < c₀) (hσ : 0 ≤ σ)
    (hh : p-a ≤ v-p+2*σ) (hL : L ≤ v-p+2*σ) (hq : 10*σ ≤ v-p) :
    (1 + R^σ * max 1 (R^(L-50*σ)) +
        (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a) / R^(-p+30*σ)) /
      (R^v * R^(-p+30*σ)) ≤ (4+c₀⁻¹) * R^(-26*σ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let t := R^(v-p+4*σ)
  have ht : 1 ≤ t := Real.one_le_rpow hR (by linarith)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h₁ : R^σ ≤ t := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h₂ : R^σ * R^(L-50*σ) ≤ t := by
    rw [← Real.rpow_add hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsymbol : R^σ * max 1 (R^(L-50*σ)) ≤ t := by
    by_cases hx : 1 ≤ R^(L-50*σ)
    · simpa only [max_eq_right hx] using h₂
    · simpa only [max_eq_left (le_of_not_ge hx), mul_one] using h₁
  have hcInv : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀.le
  have hcap : (min c₀ (R^(a-p+10*σ)))⁻¹ ≤ c₀⁻¹ * t + t := by
    by_cases hc : c₀ ≤ R^(a-p+10*σ)
    · rw [min_eq_left hc]
      have hmul := mul_le_mul_of_nonneg_left ht hcInv
      linarith
    · rw [min_eq_right (le_of_not_ge hc), ← Real.rpow_neg hR0.le]
      have hpower : R^(-(a-p+10*σ)) ≤ t :=
        Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      have hmul := mul_nonneg hcInv ht0
      linarith
  have hspatial : R^(-a) / R^(-p+30*σ) ≤ t := by
    rw [← Real.rpow_sub hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hnum : 1 + R^σ * max 1 (R^(L-50*σ)) +
      (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a) / R^(-p+30*σ) ≤ (4+c₀⁻¹)*t := by
    nlinarith
  have hden : R^v * R^(-p+30*σ) = R^(v-p+30*σ) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  apply (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
  dsimp only [t]
  rw [hden, mul_div_assoc, ← Real.rpow_sub hR0]
  congr 2
  ring
theorem graph_radial_oscillation_size {R σ p v : ℝ} (hR : 1 ≤ R)
    (hq : 10*σ ≤ v-p) : R^(40*σ) ≤ R^v * R^(-p+30*σ) := by
  rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NonstationaryPower
section
namespace OAI
namespace Falconer
theorem positive_power_gain_order {γ : ℝ} (hγ : 0 < γ) (outer T : ℝ) :
    ∃ m : ℕ, ∀ {R K q : ℝ}, 1 ≤ R → 0 ≤ K → 0 ≤ q →
      q ≤ K*R^(-γ) → R^outer*q^m ≤ K^m*R^(-T) := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((T+outer)/γ)
  have horder : T+outer ≤ γ*(m : ℝ) := by
    have h := (div_le_iff₀ hγ).mp hm
    nlinarith
  refine ⟨m,?_⟩
  intro R K q hR hK hq hbound
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  calc
    R^outer*q^m ≤ R^outer*(K*R^(-γ))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hbound m) (by positivity)
    _ = K^m*R^(outer-γ*(m : ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast hR0.le,← mul_assoc,mul_comm (R^outer),mul_assoc,
        ← Real.rpow_add hR0]
      congr 2
      ring
    _ ≤ K^m*R^(-T) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (pow_nonneg hK m)
theorem positive_power_gain_order_ge {γ : ℝ} (hγ : 0 < γ) (outer T : ℝ)
    (minOrder : ℕ) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {R K q : ℝ}, 1 ≤ R → 0 ≤ K → 0 ≤ q →
      q ≤ K*R^(-γ) → R^outer*q^m ≤ K^m*R^(-T) := by
  obtain ⟨m,hm⟩ := positive_power_gain_order hγ outer T
  refine ⟨m+minOrder,by omega,?_⟩
  intro R K q hR hK hq hbound
  have hdecay : R^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hqK : q ≤ K := hbound.trans (mul_le_of_le_one_right hK hdecay)
  calc
    _ = (R^outer*q^m)*q^minOrder := by rw [pow_add]; ring
    _ ≤ (K^m*R^(-T))*K^minOrder :=
      mul_le_mul (hm hR hK hq hbound) (pow_le_pow_left₀ hq hqK _)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapScaleGeometry
section
namespace OAI
namespace Falconer
theorem graph_cap_replacement_scale {R σ C a p δ : ℝ}
    (hR : 1 ≤ R) (hσ : 0 ≤ σ) (hC : 0 ≤ C) (_hδ : 0 ≤ δ)
    (hcap : δ ≤ R^(a-p+10*σ)) :
    2*C*R^(-p)+8*δ*(C*R^(-a)) ≤ 10*C*R^(-p+10*σ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfirst : R^(-p) ≤ R^(-p+10*σ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsecond : δ*R^(-a) ≤ R^(-p+10*σ) := by
    apply (mul_le_mul_of_nonneg_right hcap (by positivity)).trans_eq
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h₁ := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2*C by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsecond (show 0 ≤ 8*C by positivity)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphScaleData
section
namespace OAI
namespace Falconer
public noncomputable def graphDerivativeScale (R σ a p L c₀ C : ℝ) : ℝ :=
  C * (1 + R^σ * max 1 (R^(L-50*σ)) +
    (min c₀ (R^(a-p+10*σ)))⁻¹ + R^(-a)/R^(-p+30*σ))
theorem graph_scale_data (d : ℕ) {R σ a p v L c₀ C frequency : ℝ}
    (hR : 1 ≤ R) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt d ≤ C)
    (hh : p-a ≤ v-p+2*σ) (hL : L ≤ v-p+2*σ) (hq : 10*σ ≤ v-p)
    (hfrequency : (2 : ℝ)^frequency = R^v)
    (hlarge : 40*Real.sqrt d ≤ R^(20*σ)) (hlargeπ : 4*Real.pi ≤ R^(20*σ)) :
    let δ := min c₀ (R^(a-p+10*σ))
    let τ := R^(-p+30*σ)
    let D := graphDerivativeScale R σ a p L c₀ C
    0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ ∧ 1 ≤ D ∧ δ⁻¹ ≤ D ∧
      Real.sqrt d*R^(-a) ≤ (τ/4)*D ∧
      2*Real.sqrt d*R^(-p)+8*δ*(Real.sqrt d*R^(-a)) ≤ τ/4 ∧
      4*Real.pi*R^(20*σ) ≤ (2 : ℝ)^frequency*τ ∧
      16*D/((2 : ℝ)^frequency*τ) ≤ (16*C*(4+c₀⁻¹))*R^(-(26*σ)) := by
  let δ := min c₀ (R^(a-p+10*σ))
  let τ := R^(-p+30*σ)
  let S := 1 + R^σ * max 1 (R^(L-50*σ)) + δ⁻¹ + R^(-a)/τ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hδ : 0 < δ := lt_min hc₀ (Real.rpow_pos_of_pos hR0 _)
  have hτ : 0 < τ := Real.rpow_pos_of_pos hR0 _
  have hδsmall : δ ≤ 1/2 := (min_le_left _ _).trans hcsmall
  have hs₁ : 0 ≤ R^σ * max 1 (R^(L-50*σ)) := by positivity
  have hs₂ : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have hs₃ : 0 ≤ R^(-a)/τ := by positivity
  have hSone : 1 ≤ S := by dsimp [S]; linarith
  have hSδ : δ⁻¹ ≤ S := by dsimp [S]; linarith
  have hSsp : R^(-a)/τ ≤ S := by dsimp [S]; linarith
  have hCS : S ≤ C*S := by nlinarith
  have hDone : 1 ≤ graphDerivativeScale R σ a p L c₀ C := hSone.trans hCS
  have hDδ : δ⁻¹ ≤ graphDerivativeScale R σ a p L c₀ C := hSδ.trans hCS
  have hsp : 4*Real.sqrt d*(R^(-a)/τ) ≤ graphDerivativeScale R σ a p L c₀ C := by
    calc
      _ ≤ C*(R^(-a)/τ) := mul_le_mul_of_nonneg_right hCdim (by positivity)
      _ ≤ C*S := mul_le_mul_of_nonneg_left hSsp (zero_le_one.trans hC)
  have hnorm : Real.sqrt d*R^(-a) ≤ (τ/4)*graphDerivativeScale R σ a p L c₀ C := by
    calc
      _ = (τ/4)*(4*Real.sqrt d*(R^(-a)/τ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsp (by positivity)
  have herr : 2*Real.sqrt d*R^(-p)+8*δ*(Real.sqrt d*R^(-a)) ≤ τ/4 := by
    have he := graph_cap_replacement_scale hR hσ.le (Real.sqrt_nonneg (d : ℝ)) hδ.le (min_le_right _ _)
    have hl := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ R^(-p+10*σ) by positivity)
    have hp : R^(20*σ)*R^(-p+10*σ) = τ := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    rw [hp] at hl
    nlinarith
  have hfreq : 4*Real.pi*R^(20*σ) ≤ (2 : ℝ)^frequency*τ := by
    rw [hfrequency]
    have hp : R^(20*σ)*R^(20*σ) = R^(40*σ) := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    calc
      _ ≤ R^(20*σ)*R^(20*σ) := mul_le_mul_of_nonneg_right hlargeπ (by positivity)
      _ = R^(40*σ) := hp
      _ ≤ _ := graph_radial_oscillation_size hR hq
  have hratio : 16*graphDerivativeScale R σ a p L c₀ C / ((2 : ℝ)^frequency*τ) ≤
      (16*C*(4+c₀⁻¹))*R^(-(26*σ)) := by
    rw [hfrequency]
    have hb := graph_nonstationary_ratio_bound hR hc₀ hσ.le hh hL hq
    calc
      _ = (16*C) * (S/(R^v*τ)) := by dsimp [graphDerivativeScale,S,δ,τ]; ring
      _ ≤ (16*C)*((4+c₀⁻¹)*R^(-(26*σ))) :=
        mul_le_mul_of_nonneg_left (by simpa only [S,δ,τ,neg_mul] using hb) (by positivity)
      _ = _ := by ring
  exact ⟨hδ,hδsmall,hτ,hDone,hDδ,hnorm,herr,hfreq,hratio⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphPolicyScales
section
namespace OAI
namespace Falconer
public noncomputable def policyGraphRadius (N a p : ℕ) (σ c₀ : ℝ) : ℝ :=
  min c₀ ((2:ℝ)^((a:ℝ)-p+10*σ*N))
public noncomputable def policyGraphWidth (N p : ℕ) (σ : ℝ) : ℝ :=
  (2:ℝ)^(-(p:ℝ)+30*σ*N)
public noncomputable def policyGraphScale (N a p L : ℕ) (σ c₀ C : ℝ) : ℝ :=
  graphDerivativeScale 2 (σ*N) a p L c₀ C
 theorem descriptor_graph_scale_identity (N L : ℕ) (σ : ℝ) :
    descriptorDerivativeScale N σ L =
      (2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*σ*N)) := by
  unfold descriptorDerivativeScale
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N σ,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (-50*σ),
    ← Real.rpow_natCast (2:ℝ) L,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2 <;> ring_nf
 theorem policy_graph_scale_data (d : ℕ) {N a p t L : ℕ} {σ c₀ C : ℝ}
    (hN : 0 < N) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt d ≤ C)
    (hh : (p:ℝ)-a ≤ (t:ℝ)-p+2*σ*N)
    (hL : (L:ℝ) ≤ (t:ℝ)-p+2*σ*N)
    (hq : 10*σ*N ≤ (t:ℝ)-p)
    (hlarge : 40*Real.sqrt d ≤ ((2:ℝ)^N)^(20*σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^N)^(20*σ)) :
    0 < policyGraphRadius N a p σ c₀ ∧ policyGraphRadius N a p σ c₀ ≤ 1/2 ∧
    0 < policyGraphWidth N p σ ∧ 1 ≤ policyGraphScale N a p L σ c₀ C ∧
    (policyGraphRadius N a p σ c₀)⁻¹ ≤ policyGraphScale N a p L σ c₀ C ∧
    Real.sqrt d*(2:ℝ)^(-(a:ℝ)) ≤
      (policyGraphWidth N p σ/4)*policyGraphScale N a p L σ c₀ C ∧
    2*Real.sqrt d*(2:ℝ)^(-(p:ℝ))+
      8*policyGraphRadius N a p σ c₀*(Real.sqrt d*(2:ℝ)^(-(a:ℝ))) ≤
        policyGraphWidth N p σ/4 ∧
    4*Real.pi*((2:ℝ)^N)^(20*σ) ≤ (2:ℝ)^t*policyGraphWidth N p σ ∧
    16*policyGraphScale N a p L σ c₀ C/((2:ℝ)^t*policyGraphWidth N p σ) ≤
      (16*C*(4+c₀⁻¹))*((2:ℝ)^N)^(-26*σ) := by
  have hpow (r : ℝ) : ((2:ℝ)^N)^r = (2:ℝ)^(r*N) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N r]
    congr 1
    ring
  have he := graph_scale_data d (R := 2) (σ := σ*N) (a := a) (p := p) (v := t)
    (L := L) (frequency := t) (by norm_num)
    (mul_pos hσ (Nat.cast_pos.mpr hN)) hc₀ hcsmall hC hCdim
    (by nlinarith) (by nlinarith) (by nlinarith) rfl
    (by simpa only [hpow,mul_assoc] using hlarge)
    (by simpa only [hpow,mul_assoc] using hlargeπ)
  simpa only [policyGraphRadius,policyGraphWidth,policyGraphScale,hpow,mul_assoc,
    Real.rpow_natCast,neg_mul] using he
 theorem policy_graph_symbol_scale {N a p L : ℕ} {σ c₀ C E : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hE : E ≤ descriptorDerivativeScale N σ L) :
    1+E ≤ policyGraphScale N a p L σ c₀ C := by
  have hE' : E ≤ (2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*(σ*N))) := by
    simpa only [descriptor_graph_scale_identity,mul_assoc] using hE
  have hi : 0 ≤ (min c₀ ((2:ℝ)^((a:ℝ)-p+10*(σ*N))))⁻¹ :=
    inv_nonneg.mpr (le_min hc₀.le (by positivity))
  have hr : 0 ≤ (2:ℝ)^(-(a:ℝ))/(2:ℝ)^(-(p:ℝ)+30*(σ*N)) := by positivity
  let S := 1+(2:ℝ)^(σ*N)*max 1 ((2:ℝ)^((L:ℝ)-50*(σ*N)))+
    (min c₀ ((2:ℝ)^((a:ℝ)-p+10*(σ*N))))⁻¹+
    (2:ℝ)^(-(a:ℝ))/(2:ℝ)^(-(p:ℝ)+30*(σ*N))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hfirst : 1+E ≤ S := by dsimp [S]; linarith
  exact hfirst.trans (le_mul_of_one_le_left hS hC)
 theorem policyGraphWidth_eq (N p : ℕ) (σ : ℝ) :
    policyGraphWidth N p σ = (1/(2:ℝ)^p)*((2:ℝ)^N)^(30*σ) := by
  unfold policyGraphWidth
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (30*σ)]
  congr 2
  ring
 theorem policyGraphRadius_le (N a p : ℕ) (σ c₀ : ℝ) :
    policyGraphRadius N a p σ c₀ ≤ ((2:ℝ)^a/(2:ℝ)^p)*((2:ℝ)^N)^(10*σ) := by
  apply (min_le_right _ _).trans_eq
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (10*σ)]
  congr 2
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorEnvelope
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDescriptorList remainingPolicyDescriptors)
variable {d : ℕ}
public def descriptorListGood (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ) (B : Finset PolicyDescriptor) :
    Set (Space d × Sphere d) :=
  {z | ∀ b ∈ B, z ∈ descriptorEndpointGood Q ρ m N σ J i b}
theorem descriptorListGood_antitone (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    {B C : Finset PolicyDescriptor} (hCB : C ⊆ B) :
    descriptorListGood Q ρ m N σ J i B ⊆ descriptorListGood Q ρ m N σ J i C :=
  fun _ hz b hb => hz b (hCB hb)
theorem descriptorListGood_parallel_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PolicyDescriptor) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (hB : PolicyDescriptor.parallel g p ∈ B)
    (X P : List (Fin d → Bool)) (hX : X.length = a) (hP : P.length = p-a)
    {x : Space d} (hx : x ∈ ((Q.descendant X).descendant P).carrier)
    (w : Sphere d)
    (hw : (x,w) ∈ descriptorListGood Q ρ (fun t => m (t/N)) N σ J i B) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w (angularTestWidth N σ J i p)
      ⌈((2:ℝ)^N)^(PlanarFalconer.height
        (fun j : ℕ => m ((j:ℝ)/N)-((d:ℝ)/2)*(j:ℝ)/N) g p+
          1000*((d:ℝ)+1)*σ)⌉₊ :=
  descriptorEndpointGood_graph_test Q hQ ρ (fun t => m (t/N)) N σ J i
    hag hgp X P hX hP hx w (hw _ hB)
theorem AngularAdmissible.descriptorList_subset {n k : ℕ} {D : ℝ}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2)))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    {B C : Finset PolicyDescriptor} (hCB : C ⊆ B)
    {b : Space (n+2) → Sphere (n+2) → ℂ}
    (hb : AngularAdmissible k D (descriptorListGood Q ρ m N σ J i B) b) :
    AngularAdmissible k D (descriptorListGood Q ρ m N σ J i C) b :=
  ⟨hb.1,fun x w hx => descriptorListGood_antitone Q ρ m N σ J i hCB (hb.2 x w hx)⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateBudget
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
 theorem exists_descriptorJetSymbol_admissible (n K L : ℕ) :
    ∃ B A : ℝ, 1 ≤ B ∧ 1 ≤ A ∧
      ∀ (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
        (N : ℕ) (σ : ℝ) (J i : ℕ) (F : Finset PolicyDescriptor)
        (S : PolicyDescriptor → Finset (Sphere (n+2))),
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ D E H : ℝ, 0 ≤ D → 1 ≤ E → 1 ≤ H →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) → (F.card:ℝ)*B*E ≤ H →
      ∀ f : DescriptorJetSymbol n K L F D,
        AngularAdmissible L (D+H)
          {z | ∀ b ∈ F, z ∈ descriptorEndpointGood Q ρ m N σ J (i+1) b}
          (f.value Q ρ m N σ J i S A) := by
  obtain ⟨B,C,hB,hC,hcontrol⟩ := descriptorJetProduct_chartControl n K L
  have hA : 1 ≤ C*B^K := by
    calc
      1 = (1:ℝ)*1 := by ring
      _ ≤ C*B^K := mul_le_mul hC (one_le_pow₀ hB) (by norm_num) (zero_le_one.trans hC)
  refine ⟨B,C*B^K,hB,hA,?_⟩
  intro Q ρ m N σ J i F S hsep D E H hD hE hH hscale hEH f
  apply f.value_admissible Q ρ m N σ J i S (zero_lt_one.trans_le hA) hD (zero_le_one.trans hH)
  exact hcontrol Q ρ m N σ J i F id S (fun b => (f.jet b).order)
    (fun b => (f.jet b).vectors) hsep f.order_le
    (fun b _ => (f.jet b).norm_vectors) E H hE hH hscale hEH
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.JetStateGraph
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
open scoped SchwartzMap
public structure JetStateGraphData (n k : ℕ) (α B : ℝ) where
  Q : DyadicCube (n+2)
  unit : Q.side = 1
  ρ : Measure (Space (n+2))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  a : ℕ
  p : ℕ
  g : ℕ
  ap : a ≤ p
  pN : p ≤ N
  ag : a ≤ g
  gp : g ≤ p
  σ : ℝ
  σ_nonneg : 0 ≤ σ
  gap : (g:ℝ)-a ≤ 2*σ*N
  X : List (Fin (n+2) → Bool)
  Y : List (Fin (n+2) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  v : ℝ
  τ : ℝ
  δ : ℝ
  capBound : ℝ
  Dq : ℝ
  Dmask : ℝ
  Dsymbol : ℝ
  Dgraph : ℝ
  τ_pos : 0 < τ
  δ_pos : 0 < δ
  δ_small : δ ≤ 1/2
  capBound_nonneg : 0 ≤ capBound
  Dq_nonneg : 0 ≤ Dq
  Dmask_one : 1 ≤ Dmask
  Dsymbol_one : 1 ≤ Dsymbol
  Dgraph_one : 1 ≤ Dgraph
  symbol_scale : Dq+Dsymbol ≤ Dgraph
  cap_scale : δ⁻¹ ≤ Dgraph
  endpoint_scale : Real.sqrt (n+2 : ℕ)*(Q.descendant X).side ≤ (τ/4)*Dgraph
  phase_error : 2*Real.sqrt (n+2 : ℕ)*((Q.descendant X).side/(2:ℝ)^(p-a))+
    8*δ*(Real.sqrt (n+2 : ℕ)*(Q.descendant X).side) ≤ τ/4
  frequency : 4*Real.pi*((2:ℝ)^N)^α ≤ (2:ℝ)^v*τ
  test_scale : 4*τ*((2:ℝ)^(p-a)/(Q.descendant X).side) ≤
    (⌈4*((2:ℝ)^N)^(30*σ)⌉₊:ℝ)
  F : Finset PolicyDescriptor
  masks : PolicyDescriptor → Finset (Sphere (n+2))
  J : ℕ
  i : ℕ
  separated : ∀ b ∈ F, ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
    descriptorMaskRadius N σ b/2 ≤ dist w z
  mask_scale : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask
  list_scale : (F.card:ℝ)*B*Dmask ≤ Dsymbol
  parallel : PolicyDescriptor.parallel g p ∈ F
  left_width : 2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q.descendant X).side/(2:ℝ)^(g-a))) ≤
    angularTestWidth N σ J (i+1) p
  right_width : 2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q.descendant Y).side/(2:ℝ)^(g-a))) ≤
    angularTestWidth N σ J (i+1) p
  caps : Finset (Sphere (n+2))
  partition : Sphere (n+2) → Sphere (n+2) → ℝ
  cap_control : ∀ w ∈ caps, ChartCapControl k (partition w) (w : Space (n+2)) δ capBound
  cap_nonneg : ∀ w ∈ caps, ∀ z, 0 ≤ partition w z
  partition_one : ∀ z, ∑ w ∈ caps, partition w z = 1
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def coefficient (G : JetStateGraphData n k α B) : ℝ :=
  2*11^(n+2)*((2:ℝ)^G.N)^(
    -(profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)-
    (profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)+
    PlanarFalconer.height (profileExcess (d := n+2) G.profile G.N) G.a G.p+
    (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*G.σ+4*(((n+2:ℕ):ℝ)+1)*G.lam)
public noncomputable def error (G : JetStateGraphData n k α B) (H C W T : ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(G.v-G.a)) *
    ((profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a)*
      (profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a))^2 *
    capGraphError (n+2) k H C W ((2:ℝ)^G.N) T
      (profileModelMass G.profile G.N G.p) (profileModelMass G.profile G.N G.p)
      G.capBound 1 G.Dgraph G.v G.τ G.caps.card
      ((G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (G.Q.descendant G.Y).occupiedPaths G.ρ (G.p-G.a)).card
public noncomputable abbrev symbol (G : JetStateGraphData n k α B) {K : ℕ}
    (f : DescriptorJetSymbol n K k G.F G.Dq) (A : ℝ) :=
  f.value G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
public noncomputable def childMaximum (G : JetStateGraphData n k α B) (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum n K k G.Dq (G.F.filter (fun b => G.p < descriptorAnchor b))
    G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    G.X G.Y (G.p-G.a) (profileModelMass G.profile G.N G.p) G.p G.v Ψ
 theorem symbol_parallel_test (G : JetStateGraphData n k α B) {K : ℕ}
    (f : DescriptorJetSymbol n K k G.F G.Dq) (A : ℝ)
    (X : List (Fin (n+2) → Bool)) (hX : X.length = G.a)
    (U : List (Fin (n+2) → Bool))
    (hU : U ∈ (G.Q.descendant X).occupiedPaths G.ρ (G.p-G.a)) :
    ∀ᵐ x ∂G.ρ.restrict ((G.Q.descendant X).descendant U).carrier,
    ∀ w : Sphere (n+2), G.symbol f A x w ≠ 0 →
      DyadicParallelTest (G.Q.descendant X) ((G.Q.descendant X).occupiedPaths G.ρ (G.p-G.a))
        (G.g-G.a) U w (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
        ⌈((2:ℝ)^G.N)^(PlanarFalconer.height
          (profileExcess (d := n+2) G.profile G.N) G.g G.p+
            1000*(((n+2:ℕ):ℝ)+1)*G.σ)⌉₊ := by
  filter_upwards [ae_restrict_mem ((G.Q.descendant X).descendant U).measurable] with x hx
  intro w hw
  apply descriptorListGood_parallel_test G.Q G.unit G.ρ G.profile G.N G.σ G.J (G.i+1)
    G.F G.ag G.gp G.parallel X U hX ((mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hU).1) hx w
  intro b hb
  exact descriptorJetProduct_support G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i
    G.F id G.masks (fun b => (f.jet b).order) (fun b _ => (f.jet b).vectors) x w
    (mul_ne_zero_iff.mp hw).1 b hb
 theorem coefficient_nonneg (G : JetStateGraphData n k α B) : 0 ≤ G.coefficient := by
  unfold coefficient
  positivity
 theorem error_nonneg (G : JetStateGraphData n k α B) {H C W T : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hW : 0 ≤ W) : 0 ≤ G.error H C W T := by
  have hcap := G.capBound_nonneg
  have hD := G.Dgraph_one
  have hτ := G.τ_pos
  unfold error capGraphError
  positivity
end JetStateGraphData
 theorem exists_jetState_graph_step
    (hpublished : PublishedGnomonicSurface) (n K k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ)
    :
    ∃ B A H C : ℝ, 1 ≤ B ∧ 1 ≤ A ∧ 0 ≤ H ∧ 0 < C ∧
      ∀ G : JetStateGraphData n k α B,
      IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ) →
      jetStateEnvelope n K k G.Dq G.F G.F G.Q G.ρ (fun t => G.profile (t/G.N))
        G.N G.σ G.J G.i G.masks A
        (G.ρ.restrict (G.Q.descendant G.X).carrier) (G.ρ.restrict (G.Q.descendant G.Y).carrier)
        (profileModelMass G.profile G.N G.a) (profileModelMass G.profile G.N G.a) G.a G.v Ψ ≤
      G.coefficient *
        (((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
          G.childMaximum K A Ψ) + G.error H C W T := by
  obtain ⟨B,A,hB,hA,hadm⟩ := exists_descriptorJetSymbol_admissible n K k
  obtain ⟨H,C,hH,hC,hgraph⟩ := dyadic_profile_graph_energy_step hpublished n k hn
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨B,A,H,C,hB,hA,hH,hC,?_⟩
  intro G hfinite
  let := hfinite
  let := G.regular.probability
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hQ : 0 < G.Q.side := by rw [G.unit]; norm_num
  have hMp : 0 < profileModelMass G.profile G.N G.p := by unfold profileModelMass; positivity
  have hsym (f : DescriptorJetSymbol n K k G.F G.Dq) :
      AngularAdmissible k G.Dgraph
        {z | ∀ b ∈ G.F, z ∈ descriptorEndpointGood G.Q G.ρ (fun t => G.profile (t/G.N))
          G.N G.σ G.J (G.i+1) b} (G.symbol f A) :=
    (hadm G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.F G.masks G.separated
      G.Dq G.Dmask G.Dsymbol G.Dq_nonneg G.Dmask_one G.Dsymbol_one G.mask_scale G.list_scale f).mono
      (add_nonneg G.Dq_nonneg (zero_le_one.trans G.Dsymbol_one)) G.symbol_scale (subset_refl _)
  have hchild0 : 0 ≤ ((descriptorJetBound (n+2) K)^K)^2 *
      ((descriptorJetBound (n+2) K)^K)^2 * G.childMaximum K A Ψ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (childJetStateMaximum_nonneg n K k G.Dq _ G.Q G.ρ _ G.N G.σ G.J G.i G.masks A
        G.X G.Y (G.p-G.a) _ G.p G.v Ψ)
  apply csSup_le (show (jetStateValues n K k G.Dq G.F G.F G.Q G.ρ
    (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    (G.ρ.restrict (G.Q.descendant G.X).carrier) (G.ρ.restrict (G.Q.descendant G.Y).carrier)
    (profileModelMass G.profile G.N G.a) (profileModelMass G.profile G.N G.a)
    G.a G.v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact add_nonneg (mul_nonneg G.coefficient_nonneg hchild0) (G.error_nonneg hH hC.le hW)
  · have hchild (row) (hr : row ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (G.Q.descendant G.Y).occupiedPaths G.ρ (G.p-G.a)) :
        independentAngularEnergy G.p G.v Ψ
          (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant row.1).carrier)
            (profileModelMass G.profile G.N G.p) (G.symbol f A) z.1 z.2)
          (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.Y).descendant row.2).carrier)
            (profileModelMass G.profile G.N G.p) (G.symbol g A) z.1 z.2) ≤
        ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
          G.childMaximum K A Ψ :=
      childJetStateEnergy_le G.Q hQ G.ρ (fun t => G.profile (t/G.N))
        G.N G.σ G.J G.i G.masks G.separated hAp G.ap G.X G.Y G.X_length G.Y_length
        row hr hMp G.v Ψ f g
    have hresult := hgraph G.Q G.Q G.unit G.unit G.ρ G.ρ G.N G.s G.s G.lam
      G.profile G.profile G.regular G.regular G.N_pos
      G.a G.p G.g G.g G.σ G.ap G.pN G.σ_nonneg
      G.ag G.gp G.gap G.ag G.gp G.gap G.X G.Y G.X_length G.Y_length
      G.v G.τ G.δ G.capBound 1 G.Dgraph G.τ_pos G.δ_pos G.δ_small
      G.capBound_nonneg (by norm_num) G.Dgraph_one G.cap_scale G.endpoint_scale G.phase_error
      G.frequency G.test_scale G.caps id G.partition G.cap_control G.cap_nonneg G.partition_one
      (G.symbol f A) (G.symbol g A) (hsym f).1 (hsym g).1
      (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
      (angularTestWidth G.N G.σ G.J (G.i+1) G.p) G.left_width G.right_width
      (G.symbol_parallel_test f A G.X G.X_length) (G.symbol_parallel_test g A G.Y G.Y_length)
      _ hchild0 hchild
    have hexcess : profileExcess (d := n+2) G.profile G.N =
        (fun j : ℕ => G.profile ((j:ℝ)/G.N)-((n+2:ℕ):ℝ)/2*(j:ℝ)/G.N) := rfl
    simpa only [jetStateEnergy,JetStateGraphData.symbol,JetStateGraphData.coefficient,
      JetStateGraphData.error,hexcess,min_self,add_assoc] using hresult
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyPrefixScales
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor policyDepth)
theorem policy_prefix_graph_scales {m : ℕ} (P : PolicyJetData m)
    (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hprefix : 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀) :
    let p := policyDepth P.policy P.N P.q P.a P.t₀
    P.a < p ∧ p < P.t ∧ p ≤ P.N ∧ PolicyDescriptor.parallel P.a p ∈ P.list ∧
      (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N ∧
      (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N ∧
      10*P.σ*P.N ≤ (P.t:ℝ)-p := by
  let p := policyDepth P.policy P.N P.q P.a P.t₀
  have hg := PlanarFalconer.prefix_policy_geometry P.policy P.q_pos P.base_N hwide hprefix
  have hap : P.a < p := hg.1
  have hpN : p ≤ P.N := hg.2.1.trans P.base_N
  have hpref : 2*(p:ℝ) ≤ (P.a:ℝ)+P.t₀ := by exact_mod_cast hprefix
  have hwideR : (P.a:ℝ)+100*P.q < P.t₀ := by exact_mod_cast hwide
  have hσN : 0 < P.σ*(P.N:ℝ) := mul_pos hσ (Nat.cast_pos.mpr P.N_pos)
  have hfreq : 10*P.σ*P.N < (P.t:ℝ)-p := by nlinarith
  have hpt : p < P.t := by
    have hh : (p:ℝ) < P.t := by nlinarith
    exact_mod_cast hh
  have hlong : P.longest ≤ (P.t₀-P.a)/2 := by
    apply Finset.sup_le
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).1
    rw [hleft] at hb'
    exact PlanarFalconer.policyDescriptor_length_le_half P.policy P.q_pos hb'
  have hlongR : 2*(P.longest:ℝ) ≤ (P.t₀:ℝ)-P.a := by
    have hh : P.a+2*P.longest ≤ P.t₀ := by omega
    have hhR : (P.a:ℝ)+2*P.longest ≤ P.t₀ := by exact_mod_cast hh
    linarith
  refine ⟨hap,hpt,hpN,?_,by nlinarith,by nlinarith,hfreq.le⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,hap⟩
  simpa only [hleft] using hg.2.2.2.2
theorem policy_prefix_inverse_scales {m : ℕ} (P : PolicyJetData m)
    (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N) :
    20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.a ∧
      (P.longest:ℝ) ≤ ((P.t:ℝ)-P.a)/2+P.σ*P.N := by
  have hwideR : (P.a:ℝ)+100*P.q < P.t₀ := by exact_mod_cast hwide
  have hσN : 0 ≤ P.σ*(P.N:ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hlong : P.longest ≤ (P.t₀-P.a)/2 := by
    apply Finset.sup_le
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).1
    rw [hleft] at hb'
    exact PlanarFalconer.policyDescriptor_length_le_half P.policy P.q_pos hb'
  have hlongR : 2*(P.longest:ℝ) ≤ (P.t₀:ℝ)-P.a := by
    have hh : P.a+2*P.longest ≤ P.t₀ := by omega
    have hhR : (P.a:ℝ)+2*P.longest ≤ P.t₀ := by exact_mod_cast hh
    linarith
  constructor <;> nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public structure GraphGeometry (P : PolicyJetData m) where
  p : ℕ
  g : ℕ
  ap : P.a ≤ p
  pN : p ≤ P.N
  ag : P.a ≤ g
  gp : g ≤ p
  gap : (g:ℝ)-P.a ≤ P.σ*P.N
  depth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N
  length : (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N
  frequency : 10*P.σ*P.N ≤ (P.t:ℝ)-p
  parallel : PolicyDescriptor.parallel g p ∈ P.list
public def directGeometry (P : PolicyJetData m) (d : PolicyDescriptor)
    (hd : PlanarFalconer.DirectPolicyWitness P.policy P.N P.q P.a₀ P.t₀ P.a P.t P.σ d) :
    P.GraphGeometry where
  p := descriptorAnchor d
  g := max P.a (descriptorAnchor d-descriptorLength d)
  ap := hd.anchor_gt.le
  pN := hd.anchor_lt.le.trans (P.base_right.trans P.base_N)
  ag := le_max_left _ _
  gp := hd.g_lt.le
  gap := hd.g_slack
  depth := by simpa only [Nat.cast_sub hd.anchor_gt.le] using hd.depth_scale
  length := by simpa only [longest,list,hd.maximal] using hd.length_scale
  frequency := hd.frequency_slack
  parallel := hd.companion
public noncomputable def prefixGeometry (P : PolicyJetData m) (hσ : 0 < P.σ) (hleft : P.a₀ = P.a)
    (hwide : P.a+100*P.q < P.t₀) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hprefix : 2*PlanarFalconer.policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀) :
    P.GraphGeometry := by
  have hs := policy_prefix_graph_scales P hσ hleft hwide hq hhigh hprefix
  exact {
    p := PlanarFalconer.policyDepth P.policy P.N P.q P.a P.t₀
    g := P.a
    ap := hs.1.le
    pN := hs.2.2.1
    ag := le_rfl
    gp := hs.1.le
    gap := by simpa only [sub_self] using mul_nonneg hσ.le (Nat.cast_nonneg P.N)
    depth := hs.2.2.2.2.1
    length := hs.2.2.2.2.2.1
    frequency := hs.2.2.2.2.2.2
    parallel := hs.2.2.2.1 }
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphAt
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def graphDataAt (P : PolicyJetData m) (k : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hJ : 0 < P.J) (hi : P.i+1 ≤ P.J)
    (hNlist : Classical.choose (eventual_descriptor_list_scale 3 hB hσ) ≤ P.N)
    (hNwidth : Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ) ≤ P.N)
    (geometry : P.GraphGeometry)
    (c₀ C H : ℝ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt (m+3:ℕ) ≤ C) (hH : 0 ≤ H)
    (hlarge : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (S : Finset (Sphere (m+3))) (η : Sphere (m+3) → Sphere (m+3) → ℝ)
    (hcontrol : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius P.N P.a geometry.p P.σ c₀) H)
    (hnonneg : ∀ w ∈ S, ∀ z, 0 ≤ η w z) (hone : ∀ z, ∑ w ∈ S, η w z = 1) :
    JetStateGraphData (m+1) k (20*P.σ) B := by
  let p := geometry.p
  let g := geometry.g
  let δ := policyGraphRadius P.N P.a p P.σ c₀
  let τ := policyGraphWidth P.N p P.σ
  let E := descriptorListScale B P.N P.σ P.longest P.list
  let Dsymbol := max 1 E
  let Dgraph := policyGraphScale P.N P.a p P.longest P.σ c₀ C
  have hap : P.a ≤ p := geometry.ap
  have hpN : p ≤ P.N := geometry.pN
  have hag : P.a ≤ g := geometry.ag
  have hgp : g ≤ p := geometry.gp
  have hdepth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N := geometry.depth
  have hlength : (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N := geometry.length
  have hscale :=
    policy_graph_scale_data (m+3) P.N_pos hσ hc₀ hcsmall hC hCdim
      hdepth hlength geometry.frequency hlarge hlargeπ
  have hδ := hscale.1
  have hδsmall := hscale.2.1
  have hτ := hscale.2.2.1
  have hDgraph := hscale.2.2.2.1
  have hcap := hscale.2.2.2.2.1
  have hendpoint := hscale.2.2.2.2.2.1
  have hphase := hscale.2.2.2.2.2.2.1
  have hfreq := hscale.2.2.2.2.2.2.2.1
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 3 hB hσ))
    P.N hNlist P.longest P.list P.list_card
  have hE : E ≤ descriptorDerivativeScale P.N P.σ P.longest := by
    have hh := hlist.2
    have he : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
    linarith
  have hsymbol : Dsymbol ≤ descriptorDerivativeScale P.N P.σ P.longest :=
    max_le (by linarith [hlist.1]) hE
  have hsymbolGraph : 1+Dsymbol ≤ Dgraph := policy_graph_symbol_scale hC hc₀ hsymbol
  have hside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side = (2:ℝ)^(-(P.a:ℝ)) := by
    rw [P.Q.descendant_side,P.unit,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hsmallside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side/(2:ℝ)^(g-P.a) = 1/(2:ℝ)^g := by
    rw [descendant_common_band_scale P.Q P.unit Z hZ hag,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hwidth : 2*τ+2*δ*(Real.sqrt (m+3:ℕ)*(1/(2:ℝ)^g)) ≤
      angularTestWidth P.N P.σ P.J (P.i+1) p := by
    have hh := (Classical.choose_spec (uniform_graph_parallel_width (m+3) hσ hJ))
      P.N hNwidth P.a g p (P.i+1) hag hi δ hδ.le
      (policyGraphRadius_le P.N P.a p P.σ c₀)
    simpa only [τ,policyGraphWidth_eq] using hh
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, p := p, g := g, ap := hap, pN := hpN, ag := hag, gp := hgp,
    σ := P.σ, σ_nonneg := hσ.le, gap := ?_, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length, v := P.t,
    τ := τ, δ := δ, capBound := H, Dq := 1,
    Dmask := 8*max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)),
    Dsymbol := Dsymbol, Dgraph := Dgraph,
    τ_pos := hτ, δ_pos := hδ, δ_small := hδsmall, capBound_nonneg := hH,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Dsymbol_one := le_max_left _ _,
    Dgraph_one := hDgraph, symbol_scale := hsymbolGraph, cap_scale := hcap,
    endpoint_scale := ?_, phase_error := ?_,
    frequency := by simpa only [τ,Real.rpow_natCast] using hfreq, test_scale := ?_,
    F := P.list, masks := P.masks, J := P.J, i := P.i, separated := P.separated,
    mask_scale := ?_, list_scale := le_max_right _ _, parallel := geometry.parallel,
    left_width := ?_, right_width := ?_, caps := S, partition := η,
    cap_control := hcontrol, cap_nonneg := hnonneg, partition_one := hone }
  · have hh := geometry.gap
    dsimp only [g,p]
    linarith [mul_nonneg hσ.le (Nat.cast_nonneg P.N)]
  · have hh : 1 ≤ max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    linarith
  · simpa only [hside P.X P.X_length] using hendpoint
  · rw [descendant_common_band_scale P.Q P.unit P.X P.X_length hap,
      hside P.X P.X_length]
    simpa only [δ,τ] using hphase
  · have htau : 4*τ*((2:ℝ)^(p-P.a)/(P.Q.descendant P.X).side) =
        4*((2:ℝ)^P.N)^(30*P.σ) := by
      dsimp only [τ]
      rw [P.Q.descendant_side,P.unit,P.X_length,policyGraphWidth_eq]
      have hp : (2:ℝ)^P.a*(2:ℝ)^(p-P.a) = (2:ℝ)^p := by
        rw [← pow_add,Nat.add_sub_of_le hap]
      rw [← hp]
      field_simp
    rw [htau]
    exact Nat.le_ceil _
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
  · simpa only [hsmallside P.X P.X_length] using hwidth
  · simpa only [hsmallside P.Y P.Y_length] using hwidth
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphData
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def graphData (P : PolicyJetData m) (k : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hJ : 0 < P.J) (hi : P.i+1 ≤ P.J)
    (hNlist : Classical.choose (eventual_descriptor_list_scale 3 hB hσ) ≤ P.N)
    (hNwidth : Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ) ≤ P.N)
    (d : PolicyDescriptor)
    (hd : PlanarFalconer.DirectPolicyWitness P.policy P.N P.q P.a₀ P.t₀ P.a P.t P.σ d)
    (c₀ C H : ℝ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt (m+3:ℕ) ≤ C) (hH : 0 ≤ H)
    (hlarge : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (S : Finset (Sphere (m+3))) (η : Sphere (m+3) → Sphere (m+3) → ℝ)
    (hcontrol : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius P.N P.a (descriptorAnchor d) P.σ c₀) H)
    (hnonneg : ∀ w ∈ S, ∀ z, 0 ≤ η w z) (hone : ∀ z, ∑ w ∈ S, η w z = 1) :
    JetStateGraphData (m+1) k (20*P.σ) B := by
  let p := descriptorAnchor d
  let g := max P.a (p-descriptorLength d)
  let δ := policyGraphRadius P.N P.a p P.σ c₀
  let τ := policyGraphWidth P.N p P.σ
  let E := descriptorListScale B P.N P.σ P.longest P.list
  let Dsymbol := max 1 E
  let Dgraph := policyGraphScale P.N P.a p P.longest P.σ c₀ C
  have hap : P.a ≤ p := hd.anchor_gt.le
  have hpN : p ≤ P.N := hd.anchor_lt.le.trans (P.base_right.trans P.base_N)
  have hag : P.a ≤ g := le_max_left _ _
  have hgp : g ≤ p := hd.g_lt.le
  have hσN : 0 ≤ P.σ*(P.N:ℝ) := by positivity
  have hdepth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N := by
    have hh := hd.depth_scale
    change ((p-P.a:ℕ):ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N at hh
    simpa only [Nat.cast_sub hap] using hh
  have hlength : (P.longest:ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N := by
    simpa only [p,longest,list,hd.maximal] using hd.length_scale
  have hscale :=
    policy_graph_scale_data (m+3) P.N_pos hσ hc₀ hcsmall hC hCdim
      hdepth hlength hd.frequency_slack hlarge hlargeπ
  have hδ := hscale.1
  have hδsmall := hscale.2.1
  have hτ := hscale.2.2.1
  have hDgraph := hscale.2.2.2.1
  have hcap := hscale.2.2.2.2.1
  have hendpoint := hscale.2.2.2.2.2.1
  have hphase := hscale.2.2.2.2.2.2.1
  have hfreq := hscale.2.2.2.2.2.2.2.1
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 3 hB hσ))
    P.N hNlist P.longest P.list P.list_card
  have hE : E ≤ descriptorDerivativeScale P.N P.σ P.longest := by
    have hh := hlist.2
    have he : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
    linarith
  have hsymbol : Dsymbol ≤ descriptorDerivativeScale P.N P.σ P.longest :=
    max_le (by linarith [hlist.1]) hE
  have hsymbolGraph : 1+Dsymbol ≤ Dgraph := policy_graph_symbol_scale hC hc₀ hsymbol
  have hside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side = (2:ℝ)^(-(P.a:ℝ)) := by
    rw [P.Q.descendant_side,P.unit,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hsmallside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side/(2:ℝ)^(g-P.a) = 1/(2:ℝ)^g := by
    rw [descendant_common_band_scale P.Q P.unit Z hZ hag,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hwidth : 2*τ+2*δ*(Real.sqrt (m+3:ℕ)*(1/(2:ℝ)^g)) ≤
      angularTestWidth P.N P.σ P.J (P.i+1) p := by
    have hh := (Classical.choose_spec (uniform_graph_parallel_width (m+3) hσ hJ))
      P.N hNwidth P.a g p (P.i+1) hag hi δ hδ.le
      (policyGraphRadius_le P.N P.a p P.σ c₀)
    simpa only [τ,policyGraphWidth_eq] using hh
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, p := p, g := g, ap := hap, pN := hpN, ag := hag, gp := hgp,
    σ := P.σ, σ_nonneg := hσ.le, gap := ?_, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length, v := P.t,
    τ := τ, δ := δ, capBound := H, Dq := 1,
    Dmask := 8*max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)),
    Dsymbol := Dsymbol, Dgraph := Dgraph,
    τ_pos := hτ, δ_pos := hδ, δ_small := hδsmall, capBound_nonneg := hH,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Dsymbol_one := le_max_left _ _,
    Dgraph_one := hDgraph, symbol_scale := hsymbolGraph, cap_scale := hcap,
    endpoint_scale := ?_, phase_error := ?_,
    frequency := by simpa only [τ,Real.rpow_natCast] using hfreq, test_scale := ?_,
    F := P.list, masks := P.masks, J := P.J, i := P.i, separated := P.separated,
    mask_scale := ?_, list_scale := le_max_right _ _, parallel := hd.companion,
    left_width := ?_, right_width := ?_, caps := S, partition := η,
    cap_control := hcontrol, cap_nonneg := hnonneg, partition_one := hone }
  · have hh := hd.g_slack
    dsimp only [g,p]
    linarith
  · have hh : 1 ≤ max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    linarith
  · simpa only [hside P.X P.X_length] using hendpoint
  · rw [descendant_common_band_scale P.Q P.unit P.X P.X_length hap,
      hside P.X P.X_length]
    simpa only [δ,τ] using hphase
  · have htau : 4*τ*((2:ℝ)^(p-P.a)/(P.Q.descendant P.X).side) =
        4*((2:ℝ)^P.N)^(30*P.σ) := by
      dsimp only [τ]
      rw [P.Q.descendant_side,P.unit,P.X_length,policyGraphWidth_eq]
      have hp : (2:ℝ)^P.a*(2:ℝ)^(p-P.a) = (2:ℝ)^p := by
        rw [← pow_add,Nat.add_sub_of_le hap]
      rw [← hp]
      field_simp
    rw [htau]
    exact Nat.le_ceil _
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
  · simpa only [hsmallside P.X P.X_length] using hwidth
  · simpa only [hsmallside P.Y P.Y_length] using hwidth
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DyadicRowCount
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem dyadic_row_count_le {d j : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) {R : ℝ} (hR : 0 ≤ R) (hj : (2 : ℝ)^j ≤ R) :
    ((Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card : ℝ) ≤ R^(2*d) := by
  have hc (Q : DyadicCube d) (ρ : Measure (Space d)) :
      ((Q.occupiedPaths ρ j).card : ℝ) ≤ R^d := by
    calc
      _ ≤ (2 : ℝ)^(d*j) := by exact_mod_cast Q.card_occupiedPaths_le ρ j
      _ = ((2 : ℝ)^j)^d := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ R^d := pow_le_pow_left₀ (by positivity) hj d
  rw [Finset.card_product,Nat.cast_mul]
  calc
    _ ≤ R^d*R^d := mul_le_mul (hc Q₁ μ) (hc Q₂ ν) (by positivity) (pow_nonneg hR d)
    _ = R^(2*d) := by rw [← pow_add]; congr 1; omega
theorem dyadic_row_count_at_terminal_depth {d j N : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (hj : j ≤ N) :
    ((Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card : ℝ) ≤ ((2 : ℝ)^N)^(2*d) :=
  dyadic_row_count_le Q₁ Q₂ μ ν (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphTwoErrors
section
namespace OAI
namespace Falconer
theorem graph_two_errors_absorption (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {R K S P I A B C₁ C₂ q : ℝ},
      1 ≤ R → 0 ≤ K → 0 ≤ S → 0 ≤ P → 0 ≤ I → 0 ≤ A → 0 ≤ B →
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ q →
      K ≤ A*R^d → S ≤ R^(2*d) → P*I ≤ R^(5*d) → q ≤ B*R^(-(26*σ)) →
      P*K^2*S^2*(I*(C₁*q^m+C₂*R^(-(T+(11*d : ℕ))))) ≤
        A^2*(C₁*B^m+C₂)*R^(-T) := by
  obtain ⟨m,hmin,hm⟩ := positive_power_gain_order_ge (by positivity : 0 < 26*σ) (↑(11*d : ℕ) : ℝ) T minOrder
  refine ⟨m,hmin,?_⟩
  intro R K S P I A B C₁ C₂ q hR hK hS hP hI hA hB hC₁ hC₂ hq hKbound hSbound hPI hqbound
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hcost : P*K^2*S^2*I ≤ A^2*R^(11*d) := by
    calc
      _ = (P*I)*K^2*S^2 := by ring
      _ ≤ R^(5*d)*(A*R^d)^2*(R^(2*d))^2 := by gcongr
      _ = A^2*(R^(5*d)*(R^d)^2*(R^(2*d))^2) := by ring
      _ = _ := by
        congr 1
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        omega
  have hgain : R^(11*d)*q^m ≤ B^m*R^(-T) := by
    simpa only [Real.rpow_natCast] using hm hR hB hq hqbound
  have hrad : R^(11*d)*R^(-(T+(11*d : ℕ))) = R^(-T) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hR0]
    congr 1
    ring
  calc
    _ = (P*K^2*S^2*I) * (C₁*q^m + C₂*R^(-(T+(11*d : ℕ)))) := by ring
    _ ≤ (A^2*R^(11*d)) * (C₁*q^m + C₂*R^(-(T+(11*d : ℕ)))) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = A^2 * (C₁*(R^(11*d)*q^m) + C₂*(R^(11*d)*R^(-(T+(11*d : ℕ))))) := by ring
    _ ≤ A^2 * (C₁*(B^m*R^(-T)) + C₂*R^(-T)) := by rw [hrad]; gcongr
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphEnergyError
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem capGraphError_arbitrary_power (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ m : ℕ, minOrder ≤ m ∧ ∀ {A C W H B : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ H → 0 ≤ B →
      ∀ {R P M₁ M₂ D v τ Cap Q : ℝ} {K S : ℕ},
      1 ≤ R → 0 ≤ P → 0 ≤ D → 0 < τ → 0 ≤ Cap → 0 ≤ Q →
      (K : ℝ) ≤ Cap*R^d → (S : ℝ) ≤ R^(2*d) →
      P*|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| ≤ R^(5*d) →
      16*D/((2 : ℝ)^v*τ) ≤ Q*R^(-(26*σ)) →
      P*capGraphError d m A C W R (T+(11*d : ℕ)) M₁ M₂ H B D v τ K S ≤
        Cap^2 *
          ((A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ*(4*W))*Q^m +
            (B*B)*(B*B)*C*((sphereMeasure d).real univ)^2) * R^(-T) := by
  obtain ⟨m,hmin,hm⟩ := graph_two_errors_absorption d hσ T minOrder
  refine ⟨m,hmin,?_⟩
  intro A C W H B hA hC hW hH hB R P M₁ M₂ D v τ Cap Q K S
    hR hP hD hτ hCap hQ hK hS hmass hratio
  have hmain := hm hR (Nat.cast_nonneg K) (Nat.cast_nonneg S) hP
    (abs_nonneg ((M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹))) hCap hQ
    (show 0 ≤ A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ*(4*W) by positivity)
    (show 0 ≤ (B*B)*(B*B)*C*((sphereMeasure d).real univ)^2 by positivity)
    (show 0 ≤ 16*D/((2 : ℝ)^v*τ) by positivity) hK hS hmass hratio
  convert hmain using 1
  dsimp [capGraphError]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProfileGraphBudget
section
namespace OAI
namespace Falconer
theorem graph_error_mass_cancellation {M₁ M₂ U₁ U₂ : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) :
    ((U₁/M₁)*(U₂/M₂))^2 * |(U₁⁻¹*U₁⁻¹)*(U₂⁻¹*U₂⁻¹)| =
      (M₁⁻¹)^2*(M₂⁻¹)^2 := by
  rw [abs_of_pos (by positivity)]
  field_simp
theorem profile_graph_error_weight_bound (d : ℕ) {N a p : ℕ}
    (hN : 0 < N) (m₁ m₂ : ℝ → ℝ) {v : ℝ} (hv : v ≤ N)
    (hm₁ : m₁ ((a:ℝ)/N) ≤ d) (hm₂ : m₂ ((a:ℝ)/N) ≤ d) :
    (2:ℝ)^((d:ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        |((profileModelMass m₁ N p)⁻¹*(profileModelMass m₁ N p)⁻¹)*
          ((profileModelMass m₂ N p)⁻¹*(profileModelMass m₂ N p)⁻¹)| ≤
      ((2:ℝ)^N)^(5*(d:ℝ)) := by
  have hM (m : ℝ → ℝ) (j : ℕ) : 0 < profileModelMass m N j := by
    unfold profileModelMass
    positivity
  have hR : 0 < (2:ℝ)^N := by positivity
  have hRone : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hm (m : ℝ → ℝ) : ((profileModelMass m N a)⁻¹)^2 =
      ((2:ℝ)^N)^(2*m ((a:ℝ)/N)) := by
    unfold profileModelMass
    rw [← Real.rpow_neg hR.le,← Real.rpow_natCast,← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [mul_assoc,graph_error_mass_cancellation (hM m₁ a) (hM m₂ a) (hM m₁ p) (hM m₂ p),
    hm m₁,hm m₂,← dyadic_rpow_change_base hN ((d:ℝ)*(v-a)),
    ← mul_assoc,← Real.rpow_add hR,← Real.rpow_add hR]
  apply Real.rpow_le_rpow_of_exponent_le hRone
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hfrac : (d:ℝ)*(v-a)/N ≤ d := by
    apply (div_le_iff₀ hNR).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) a]
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProfileGraphError
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem profile_graph_error_arbitrary_power (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {A C W H B : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ H → 0 ≤ B →
      ∀ (Q₁ Q₂ : DyadicCube d) (ρ₁ ρ₂ : Measure (Space d))
        (m₁ m₂ : ℝ → ℝ) (N a p : ℕ), 0 < N → a ≤ p → p ≤ N →
      m₁ ((a:ℝ)/N) ≤ d → m₂ ((a:ℝ)/N) ≤ d →
      ∀ {D v τ Cap Z : ℝ} {K : ℕ},
      0 ≤ D → v ≤ N → 0 < τ → 0 ≤ Cap → 0 ≤ Z →
      (K:ℝ) ≤ Cap*((2:ℝ)^N)^d →
      16*D/((2:ℝ)^v*τ) ≤ Z*((2:ℝ)^N)^(-(26*σ)) →
      (2:ℝ)^((d:ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError d k A C W ((2:ℝ)^N) (T+(11*d:ℕ))
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K
          (Q₁.occupiedPaths ρ₁ (p-a) ×ˢ Q₂.occupiedPaths ρ₂ (p-a)).card ≤
      Cap^2 *
        ((A*(4^k*H*B*B)*(B*B)*(sphereMeasure d).real Set.univ*(4*W))*Z^k +
          (B*B)*(B*B)*C*((sphereMeasure d).real Set.univ)^2) * ((2:ℝ)^N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := capGraphError_arbitrary_power d hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro A C W H B hA hC hW hH hB Q₁ Q₂ ρ₁ ρ₂ m₁ m₂ N a p hN hap hp
    hm₁ hm₂ D v τ Cap Z K hD hv hτ hCap hZ hK hratio
  have hmass := profile_graph_error_weight_bound d (p := p) hN m₁ m₂ hv hm₁ hm₂
  have hrows := dyadic_row_count_at_terminal_depth Q₁ Q₂ ρ₁ ρ₂
    (show p-a ≤ N by omega)
  have hmass' : (2:ℝ)^((d:ℝ)*(v-a)) *
      ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        |((profileModelMass m₁ N p)⁻¹*(profileModelMass m₁ N p)⁻¹)*
          ((profileModelMass m₂ N p)⁻¹*(profileModelMass m₂ N p)⁻¹)| ≤
        ((2:ℝ)^N)^(5*d) := by
    have he : (5:ℝ)*(d:ℝ) = ((5*d:ℕ):ℝ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [he,Real.rpow_natCast] at hmass
    exact hmass
  exact hk hA hC hW hH hB (one_le_pow₀ (by norm_num))
    (by positivity) hD hτ hCap hZ hK hrows hmass' hratio
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphError
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem policyGraphRadius_inv_bound {N a p : ℕ} {σ c₀ : ℝ}
    (hp : p ≤ N) (hσ : 0 ≤ σ) (hc₀ : 0 < c₀) :
    (policyGraphRadius N a p σ c₀)⁻¹ ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hexp : -(N:ℝ) ≤ (a:ℝ)-p+10*σ*N := by
    have hp' : (p:ℝ) ≤ N := by exact_mod_cast hp
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have hh : 0 ≤ 10*σ*(N:ℝ) := by positivity
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hexp
  have hinv : ((2:ℝ)^((a:ℝ)-p+10*σ*N))⁻¹ ≤ (2:ℝ)^N := by
    have hh := (inv_le_inv₀ (by positivity : 0 < (2:ℝ)^((a:ℝ)-p+10*σ*N))
      (by positivity : 0 < (2:ℝ)^(-(N:ℝ)))).mpr hpow
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_inv,
      Real.rpow_natCast] using hh
  have hc : c₀⁻¹ ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
    have hh := mul_le_mul_of_nonneg_left hR (show 0 ≤ c₀⁻¹+1 by positivity)
    nlinarith [inv_pos.mpr hc₀]
  have hr : (2:ℝ)^N ≤ (c₀⁻¹+1)*(2:ℝ)^N := by
    nlinarith [inv_pos.mpr hc₀,pow_pos (by norm_num : (0:ℝ) < 2) N]
  unfold policyGraphRadius
  by_cases h : c₀ ≤ (2:ℝ)^((a:ℝ)-p+10*σ*N)
  · simpa only [min_eq_left h] using hc
  · simpa only [min_eq_right (le_of_not_ge h)] using hinv.trans hr
theorem policyGraphCap_count {d N a p : ℕ} {σ c₀ : ℝ}
    (hp : p ≤ N) (hσ : 0 ≤ σ) (hc₀ : 0 < c₀) {K : ℕ}
    (hK : (K:ℝ) ≤ (4/policyGraphRadius N a p σ c₀+1)^d) :
    (K:ℝ) ≤ (4*c₀⁻¹+5)^d*((2:ℝ)^N)^d := by
  have hi := policyGraphRadius_inv_bound (a := a) hp hσ hc₀
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hδ : 0 < policyGraphRadius N a p σ c₀ :=
    lt_min hc₀ (by positivity)
  calc
    _ ≤ (4/policyGraphRadius N a p σ c₀+1)^d := hK
    _ ≤ ((4*c₀⁻¹+5)*(2:ℝ)^N)^d := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_eq_mul_inv]
      nlinarith
    _ = _ := mul_pow _ _ _
theorem exists_policy_graph_error_order (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {α B H C W Cap V : ℝ},
      0 ≤ H → 0 ≤ C → 0 ≤ W → 0 ≤ Cap → 0 ≤ V →
      ∀ G : JetStateGraphData (m+1) k α B,
      G.v ≤ G.N →
      (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) →
      16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) →
      G.error H C W (T+(11*(m+3):ℕ)) ≤
        Cap^2*((H*(4^k*G.capBound)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
          C*((sphereMeasure (m+3)).real univ)^2)*((2:ℝ)^G.N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := profile_graph_error_arbitrary_power (m+3) hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro α B H C W Cap V hH hC hW hCap hV G hv hcard hratio
  have hm : G.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) :=
    (G.regular.range _ ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr G.N_pos)).mpr
      exact_mod_cast G.ap.trans G.pN⟩).2
  have hh := hk hH hC hW G.capBound_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (G.Q.descendant G.X) (G.Q.descendant G.Y) G.ρ G.ρ G.profile G.profile
    G.N G.a G.p G.N_pos G.ap G.pN hm hm
    (zero_le_one.trans G.Dgraph_one) hv G.τ_pos hCap hV hcard hratio
  simpa only [JetStateGraphData.error,mul_one,one_mul,mul_assoc] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def graphCoefficient (P : PolicyJetData m) (p : ℕ) : ℝ :=
  2*11^(m+3)*((2:ℝ)^P.N)^(
    -(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)-
    (profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
    PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
    (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*P.σ+4*(((m+3:ℕ):ℝ)+1)*P.lam)
public noncomputable def graphChild (P : PolicyJetData m) (K L p : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum (m+1) K L 1
    (P.list.filter (fun b => p < descriptorAnchor b))
    P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
    P.X P.Y (p-P.a) (profileModelMass P.profile P.N p) p P.t Ψ
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphAtStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem exists_policy_graph_step_at
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ := 0) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ (P : PolicyJetData m), P.σ = σ → P.J = J → P.Z = Z →
      N₀ ≤ P.N → P.i+1 ≤ P.J →
      ∀ geometry : P.GraphGeometry,
      P.envelope K L Ψ ≤ P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L geometry.p Ψ)+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨k,hmin,herr⟩ := exists_policy_graph_error_order m hσ (T+1) minOrder
  obtain ⟨B,Z,H,C,hB,hZ,hH,hC,hgraph⟩ := exists_jetState_graph_step hpublished
    (m+1) K k (by omega) φ Ψ hφ hΨ hpos hzero hW hΨW hsupp
    (by positivity : 0 < 20*σ) (T+1+(11*(m+3):ℕ))
  obtain ⟨Hcap,hHcap,hcaps⟩ := exists_controlled_cap_partition (m+1) k
  let c₀ : ℝ := 1/4
  let Cgeo : ℝ := 1+4*Real.sqrt (m+3:ℕ)
  let Cap : ℝ := (4*c₀⁻¹+5)^(m+3)
  let V : ℝ := 16*Cgeo*(4+c₀⁻¹)
  let E : ℝ := Cap^2*((H*(4^k*Hcap)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
    C*((sphereMeasure (m+3)).real univ)^2)
  obtain ⟨Nerr,hNerr⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) E
  obtain ⟨Nlarge,hNlarge⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 20*σ) (40*Real.sqrt (m+3:ℕ)+4*Real.pi)
  let Nlist := Classical.choose (eventual_descriptor_list_scale 3 hB hσ)
  let Nwidth := Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ)
  refine ⟨k,Z,max (max Nerr Nlarge) (max Nlist Nwidth),hmin,hZ,?_⟩
  intro P hσP hJP hZP hN hi geometry
  have hNerrP : Nerr ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNlargeP : Nlarge ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNlistP : Nlist ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNwidthP : Nwidth ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hpJ : 0 < P.J := by simpa only [hJP] using hJ
  have hnlist : Classical.choose (eventual_descriptor_list_scale 3 hB hpσ) ≤ P.N := by
    simpa only [hσP] using hNlistP
  have hnwidth : Classical.choose (uniform_graph_parallel_width (m+3) hpσ hpJ) ≤ P.N := by
    simpa only [hσP,hJP] using hNwidthP
  have hlarge := hNlarge P.N hNlargeP
  have hlarge₁ : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ) := by
    rw [hσP]
    linarith [Real.pi_pos]
  have hlarge₂ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ) := by
    rw [hσP]
    linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hcsmall : c₀ ≤ 1/2 := by norm_num [c₀]
  have hCgeo : 1 ≤ Cgeo := by dsimp [Cgeo]; linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hCdim : 4*Real.sqrt (m+3:ℕ) ≤ Cgeo := by dsimp [Cgeo]; linarith
  have hpN : geometry.p ≤ P.N := geometry.pN
  have hscale := policy_graph_scale_data (m+3) P.N_pos hpσ hc₀ hcsmall hCgeo hCdim
    geometry.depth geometry.length geometry.frequency hlarge₁ hlarge₂
  obtain ⟨S,η,hcard,hone,hnonneg,hcontrol⟩ := hcaps
    (policyGraphRadius P.N P.a geometry.p P.σ c₀) hscale.1
    (hscale.2.1.trans (by norm_num))
  let G := P.graphDataAt k B hB hpσ hpJ hi hnlist hnwidth geometry c₀ Cgeo Hcap
    hc₀ hcsmall hCgeo hCdim hHcap hlarge₁ hlarge₂ S η hcontrol hnonneg hone
  have hGN : G.N = P.N := rfl
  have hcap : (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) :=
    policyGraphCap_count hpN hpσ.le hc₀ hcard
  have hratio : 16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) := by
    change 16*policyGraphScale P.N P.a geometry.p P.longest P.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N geometry.p P.σ) ≤ _
    simpa only [V,hσP,Real.rpow_natCast,hGN,neg_mul] using hscale.2.2.2.2.2.2.2.2
  have htN : G.v ≤ G.N := Nat.cast_le.mpr (P.base_right.trans P.base_N)
  have he := herr hH hC.le hW (show 0 ≤ Cap by dsimp [Cap]; positivity)
    (show 0 ≤ V by dsimp [V]; positivity) G htN hcap hratio
  have he' : G.error H C W (T+1+(11*(m+3):ℕ)) ≤ ((2:ℝ)^P.N)^(-T) := by
    apply he.trans
    change E*((2:ℝ)^P.N)^(-(T+1)) ≤ _
    calc
      _ ≤ ((2:ℝ)^P.N)^1*((2:ℝ)^P.N)^(-(T+1)) :=
        mul_le_mul_of_nonneg_right (hNerr P.N hNerrP) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
  have hfinite := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hW hΨW
    (fun u hu => by
      by_contra hn
      exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  rw [← hσP] at hgraph
  have hg := hgraph G hfinite
  rw [← hZP] at hg
  change P.envelope K k Ψ ≤ P.graphCoefficient geometry.p*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      P.graphChild K k geometry.p Ψ)+G.error H C W (T+1+(11*(m+3):ℕ)) at hg
  exact hg.trans (add_le_add le_rfl he')
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarError
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
 theorem originalMeasure_mass_le_one (D : JetStateFarData m B) : D.originalMeasure univ ≤ 1 := by
  let := D.regular.probability
  have hprod (Z : List (Fin (m+3) → Bool)) :
      ((D.ρ.restrict (D.Q.descendant Z).carrier).prod
        (D.ρ.restrict (D.Q.descendant Z).carrier)) univ =
      D.ρ (D.Q.descendant Z).carrier*D.ρ (D.Q.descendant Z).carrier := by
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ]
  unfold originalMeasure originalFourPointMeasure
  rw [← univ_prod_univ,Measure.prod_prod,hprod,hprod]
  have hx : D.ρ (D.Q.descendant D.X).carrier ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq (measure_univ : D.ρ univ = 1)
  have hy : D.ρ (D.Q.descendant D.Y).carrier ≤ 1 :=
    (measure_mono (subset_univ _)).trans_eq (measure_univ : D.ρ univ = 1)
  calc
    _ ≤ (1*1)*(1*1) := mul_le_mul' (mul_le_mul' hx hx) (mul_le_mul' hy hy)
    _ = 1 := by norm_num
 theorem prefactor_bound (D : JetStateFarData m B) :
    D.prefactor ≤ ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)) := by
  have ha : D.a ≤ D.N := by have := D.ah; have := D.ht; have := D.tN; omega
  have hprofile : D.profile ((D.a:ℝ)/D.N) ≤ (m+3:ℕ) :=
    (D.regular.range _ ⟨by positivity,(div_le_one (Nat.cast_pos.mpr D.N_pos)).mpr (Nat.cast_le.mpr ha)⟩).2
  have hp := profile_graph_error_weight_bound (m+3) (a := D.a) (p := D.a) D.N_pos
    D.profile D.profile (Nat.cast_le.mpr D.tN) hprofile hprofile
  have hm : profileModelMass D.profile D.N D.a ≠ 0 := by unfold profileModelMass; positivity
  have habs : |(profileModelMass D.profile D.N D.a)⁻¹*(profileModelMass D.profile D.N D.a)⁻¹*
      ((profileModelMass D.profile D.N D.a)⁻¹*(profileModelMass D.profile D.N D.a)⁻¹)| =
      (profileModelMass D.profile D.N D.a)⁻¹^4 := by
    rw [abs_of_nonneg (by unfold profileModelMass; positivity)]
    ring
  simpa only [prefactor,div_self hm,mul_one,one_mul,one_pow,habs] using hp
 theorem band_count_le (D : JetStateFarData m B) :
    2+(Finset.Icc (D.a+9) (D.h+6)).card ≤ D.N+3 := by
  rw [Nat.card_Icc]
  have := D.ht
  have := D.tN
  omega
 theorem farError_bound (D : JetStateFarData m B) (K : ℕ) {Cerr : ℝ} (hC : 0 ≤ Cerr) :
    D.farError K Cerr ≤ ENNReal.ofReal
      ((D.N+3:ℕ)*Cerr*(B^K*D.Z⁻¹)^4*
        ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss)) := by
  have hcount : (2+(Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞) ≤ (D.N+3:ℕ) := by
    exact_mod_cast D.band_count_le
  have hpf := ENNReal.ofReal_le_ofReal D.prefactor_bound
  have hc : 0 ≤ Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss) := by positivity
  calc
    D.farError K Cerr ≤ ENNReal.ofReal (((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ))) *
        (D.N+3:ℕ)*ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*1 :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' hpf hcount) le_rfl) D.originalMeasure_mass_le_one
    _ = _ := by
      rw [mul_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_sub (by positivity : 0 < (2:ℝ)^D.N),Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^D.N)]
      ring
end JetStateFarData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarErrorOrder
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem exists_far_truncation_orders (m : ℕ) {σ loss : ℝ}
    (hσ : 0 < σ) : ∃ M q : ℕ, 1 ≤ M ∧
      loss ≤ (16*σ)*(((m+2:ℕ):ℝ)/2+(q:ℝ)) ∧
      -(16*σ)*(M:ℝ)+2*(m+3) ≤ -loss := by
  obtain ⟨j,hj⟩ := exists_nat_ge ((loss+2*(m+3))/(16*σ))
  obtain ⟨q,hq⟩ := exists_nat_ge (loss/(16*σ))
  have hj' := (div_le_iff₀ (by positivity : 0 < 16*σ)).mp hj
  have hq' := (div_le_iff₀ (by positivity : 0 < 16*σ)).mp hq
  refine ⟨j+1,q,by omega,?_,?_⟩
  · have hm : 0 ≤ (16*σ)*((m+2:ℕ):ℝ)/2 := by positivity
    nlinarith
  · push_cast
    nlinarith
 theorem eventual_far_error_absorbed (m K : ℕ) {B Cerr ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ Cerr) (hε : 0 < ε) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ (D : JetStateFarData m B), N₀ ≤ D.N → 1 ≤ D.Z →
      T+5*((m+3:ℕ):ℝ)+ε ≤ D.loss →
      D.farError K Cerr ≤ ENNReal.ofReal (((2:ℝ)^D.N)^(-T)) := by
  obtain ⟨N₁,hpoly⟩ := PlanarFalconer.fixed_polynomial_subpower 1 (half_pos hε)
  obtain ⟨N₂,hconst⟩ := Regularization.fixed_constant_absorbed (half_pos hε)
    (Cerr*(B^K)^4)
  refine ⟨max 1 (max N₁ N₂),?_⟩
  intro D hN hZ hloss
  have hNpos : 1 ≤ D.N := (le_max_left _ _).trans hN
  have hp := hpoly D.N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hc := hconst D.N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hR : 1 ≤ (2:ℝ)^D.N := D.base_one
  have hRp : 0 < (2:ℝ)^D.N := by positivity
  have hpoly' : ((D.N+3:ℕ):ℝ) ≤ ((2:ℝ)^D.N)^(ε/2) := by
    apply (show ((D.N+3:ℕ):ℝ) ≤ 4*(D.N:ℝ)+1 from ?_).trans
      (by simpa only [pow_one] using hp)
    push_cast
    have hn : (1:ℝ) ≤ D.N := by exact_mod_cast hNpos
    linarith
  have hcoeff : ((D.N+3:ℕ):ℝ)*Cerr*(B^K)^4 ≤ ((2:ℝ)^D.N)^ε := by
    calc
      _ = ((D.N+3:ℕ):ℝ)*(Cerr*(B^K)^4) := by ring
      _ ≤ ((2:ℝ)^D.N)^(ε/2)*((2:ℝ)^D.N)^(ε/2) :=
        mul_le_mul hpoly' hc (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hRp]; congr 1; ring
  have hz : D.Z⁻¹ ≤ 1 := (inv_le_one₀ D.Z_pos).mpr hZ
  have hb : (B^K*D.Z⁻¹)^4 ≤ (B^K)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz
      (pow_nonneg (zero_le_one.trans hB) K)
  apply (D.farError_bound K hC).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((D.N+3:ℕ):ℝ)*Cerr*(B^K)^4 *
        ((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss) := by gcongr
    _ ≤ ((2:ℝ)^D.N)^ε*((2:ℝ)^D.N)^(5*((m+3:ℕ):ℝ)-D.loss) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((2:ℝ)^D.N)^(ε+5*((m+3:ℕ):ℝ)-D.loss) := by
      rw [← Real.rpow_add hRp]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyFarStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def nearBound (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      childJetStateMaximum (m+1) K L 1
        (P.list.filter (fun b => P.splitDepth < PlanarFalconer.descriptorAnchor b))
        P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
        P.X P.Y (P.splitDepth-P.a) (profileModelMass P.profile P.N P.splitDepth) P.splitDepth P.t Ψ)
public noncomputable def collisionTerm (P : PolicyJetData m) (w₀ : Sphere (m+3))
    (C : ℝ) (b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam))*
    (PlanarFalconer.binKernelConstant*farCollisionMaximum w₀ P.Q P.ρ
      (fun t => P.profile (t/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a))
end PolicyJetData
theorem exists_policy_far_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ (B C : ℝ) (N₀ : ℕ), 1 ≤ B ∧ 0 ≤ C ∧
      ∀ (P : PolicyJetData m), P.σ = σ → N₀ ≤ P.N →
      P.a < P.splitDepth → 1 ≤ P.Z → ∀ w₀ : Sphere (m+3),
      ENNReal.ofReal (P.envelope K L Ψ) ≤ ENNReal.ofReal (P.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
          P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b) +
        ENNReal.ofReal (((2:ℝ)^P.N)^(-T)) := by
  let loss := T+5*((m+3:ℕ):ℝ)+1
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  obtain ⟨M,q,hM,hnc,horder⟩ := exists_far_truncation_orders m (loss := loss) hσ
  refine ⟨2*M+(m+2)+1,?_⟩
  intro L hML
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hstep⟩ := exists_far_envelope_step hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  obtain ⟨Nerr,herr⟩ := eventual_far_error_absorbed m K hB hCerr (by norm_num : (0:ℝ) < 1) T
  let Nscale := PolicyJetData.farThreshold B σ hB hσ hσ1 m
  refine ⟨B,C,max Nerr Nscale,hB,hC,?_⟩
  intro P hσP hN hfar hZ w₀
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hpσ1 : P.σ ≤ 1 := by simpa only [hσP] using hσ1
  have hNscale : PolicyJetData.farThreshold B P.σ hB hpσ hpσ1 m ≤ P.N := by
    simpa only [hσP] using (le_max_right Nerr Nscale).trans hN
  let D := P.farData B hB hpσ hpσ1 hNscale hfar loss hloss
  have hncD : D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) := by
    change loss ≤ (16*P.σ)*_
    simpa only [hσP] using hnc
  have horderD : -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss := by
    change -(16*P.σ)*(M:ℝ)+2*(m+3) ≤ -loss
    simpa only [hσP] using horder
  have he := herr D ((le_max_left Nerr Nscale).trans hN) hZ
    (show T+5*((m+3:ℕ):ℝ)+1 ≤ D.loss from le_refl _)
  have hresult := (hstep D hncD horderD w₀).trans (add_le_add le_rfl he)
  change ENNReal.ofReal (P.envelope K L Ψ) ≤ _ at hresult
  exact hresult
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PolicyJetChildren
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
namespace PolicyJetData
variable {m : ℕ}
public def child (P : PolicyJetData m) (p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) : PolicyJetData m where
  Q := P.Q
  unit := P.unit
  ρ := P.ρ
  profile := P.profile
  N := P.N
  s := P.s
  lam := P.lam
  regular := P.regular
  N_pos := P.N_pos
  σ := P.σ
  J := P.J
  i := P.i
  q := P.q
  q_pos := P.q_pos
  policy := P.policy
  a₀ := P.a₀
  t₀ := P.t₀
  a := p
  t := P.t
  base_left := P.base_left.trans hap
  base_right := P.base_right
  base_N := P.base_N
  X := P.X++row.1
  Y := P.Y++row.2
  X_length := by
    rw [List.length_append,P.X_length]
    have hh := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hrow).1).1
    omega
  Y_length := by
    rw [List.length_append,P.Y_length]
    have hh := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp (Finset.mem_product.mp hrow).2).1
    omega
  masks := P.masks
  separated := fun b hb => P.separated b
    (PlanarFalconer.remainingPolicyDescriptors_mono P.policy P.N P.q P.a₀ P.t₀ hap hb)
  Z := P.Z
  Z_pos := P.Z_pos
theorem child_envelope (P : PolicyJetData m) (K L p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) (Ψ : ℝ → ℝ) :
    (P.child p hap row hrow).envelope K L Ψ =
      jetStateEnvelope (m+1) K L 1
        (P.list.filter (fun b => p < PlanarFalconer.descriptorAnchor b))
        (P.list.filter (fun b => p < PlanarFalconer.descriptorAnchor b))
        P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z
        (P.ρ.restrict ((P.Q.descendant P.X).descendant row.1).carrier)
        (P.ρ.restrict ((P.Q.descendant P.Y).descendant row.2).carrier)
        (profileModelMass P.profile P.N p) (profileModelMass P.profile P.N p) p P.t Ψ := by
  simp only [envelope,child,list,DyadicCube.descendant_append,
    PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ hap]
theorem graphChild_le (P : PolicyJetData m) (K L p : ℕ) (hap : P.a ≤ p)
    (Ψ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hchild : ∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
      (P.child p hap row hrow).envelope K L Ψ ≤ M) :
    P.graphChild K L p Ψ ≤ M := by
  apply finiteEnvelopeMaximum_le _ _ hM
  intro row hrow
  simpa only [child_envelope] using hchild row hrow
theorem nearBound_eq (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) :
    P.nearBound K L Ψ =
      ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
          profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L P.splitDepth Ψ) := rfl
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyBranchCoefficients
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def dimensionalBranchReserve (d : ℕ) (lam σ : ℝ) : ℝ := ((d:ℝ)+1)*(lam+σ)
theorem dimensionalBranchReserve_nonneg (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) : 0 ≤ dimensionalBranchReserve d lam σ := by
  unfold dimensionalBranchReserve
  positivity
theorem graph_loss_le_branch_reserve (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    (1000*((d:ℝ)+1)+32*d)*σ+4*((d:ℝ)+1)*lam ≤
      4000*(dimensionalBranchReserve d lam σ+σ) := by
  unfold dimensionalBranchReserve
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlam,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hσ]
theorem near_loss_le_branch_reserve (d : ℕ) {lam σ : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) :
    4*((d:ℝ)+1)*lam ≤ 4000*(dimensionalBranchReserve d lam σ+σ) :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ (1000*((d:ℝ)+1)+32*d)*σ)).trans
    (graph_loss_le_branch_reserve d hlam hσ)
private theorem absorbed_power_coefficient {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y z : ℝ, y ≤ z →
      C*((2:ℝ)^N)^(x+y) ≤ ((2:ℝ)^N)^(x+z+ε) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨N₀,?_⟩
  intro N hN x y z hyz
  calc
    _ ≤ ((2:ℝ)^N)^ε*((2:ℝ)^N)^(x+y) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2:ℝ)^N)^(ε+(x+y)) := (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (by linarith)
theorem eventual_policy_graph_coefficient (m K : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ → N₀ ≤ P.N →
      ∀ p : ℕ,
      P.graphCoefficient p *
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2) ≤
      ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N p-
        profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε) := by
  let C : ℝ := 2*11^(m+3)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)
  obtain ⟨N₀,hN₀⟩ := absorbed_power_coefficient hε C
  refine ⟨N₀,?_⟩
  intro P hLam hσP hN p
  have he := hN₀ P.N hN
    (-2*(profileExcess (d := m+3) P.profile P.N p-
      profileExcess (d := m+3) P.profile P.N P.a)+
      PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p)
    ((1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam)
    (4000*(dimensionalBranchReserve (m+3) lam σ+σ))
    (graph_loss_le_branch_reserve (m+3) hlam hσ)
  convert he using 1
  unfold PolicyJetData.graphCoefficient C
  rw [hLam,hσP]
  have hexp :
      -(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)-
        (profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam =
      -2*(profileExcess (d := m+3) P.profile P.N p-profileExcess (d := m+3) P.profile P.N P.a)+
        PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
        ((1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam) := by ring
  rw [hexp]
  ring
theorem eventual_policy_near_coefficient (m K : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m, P.lam = lam → N₀ ≤ P.N →
      ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
        ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
          profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2) ≤
      ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
        profileExcess (d := m+3) P.profile P.N P.a)+
        4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε) := by
  let C : ℝ := ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)
  obtain ⟨N₀,hN₀⟩ := absorbed_power_coefficient hε C
  refine ⟨N₀,?_⟩
  intro P hLam hN
  have he := hN₀ P.N hN
    (-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
      profileExcess (d := m+3) P.profile P.N P.a))
    (4*(((m+3:ℕ):ℝ)+1)*lam) (4000*(dimensionalBranchReserve (m+3) lam σ+σ))
    (near_loss_le_branch_reserve (m+3) hlam hσ)
  convert he using 1
  rw [hLam]
  dsimp [C]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphRecurrence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def directWeight (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N p-
    profileExcess (d := m+3) P.profile P.N P.a)+
    PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a p+
    4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PolicyGraphAtRecurrence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem exists_policy_graph_recurrence_at
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ → P.J = J → P.Z = Z →
      N₀ ≤ P.N → P.i+1 ≤ P.J → ∀ geometry : P.GraphGeometry,
      ∀ M : ℝ, 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ ε *
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
      P.envelope K L Ψ ≤ M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨L,Z,Ngraph,hL,hZ,hgraph⟩ := exists_policy_graph_step_at hpublished m K hσ hJ T
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp minOrder
  obtain ⟨Ncoeff,hcoeff⟩ := eventual_policy_graph_coefficient m K hlam hσ.le hε
  refine ⟨L,Z,max Ngraph Ncoeff,hL,hZ,?_⟩
  intro P hLam hσP hJP hZP hN hi geometry M hM hchildren
  let w := P.directWeight geometry.p lam σ ε
  have hw : 0 < w := by dsimp [w,PolicyJetData.directWeight]; positivity
  have hchild : P.graphChild K L geometry.p Ψ ≤ M/w := by
    apply P.graphChild_le K L geometry.p geometry.ap Ψ (div_nonneg hM hw.le)
    intro row hrow
    apply (le_div_iff₀ hw).mpr
    simpa only [w,mul_comm] using hchildren row hrow
  have hweighted : w*P.graphChild K L geometry.p Ψ ≤ M := by
    simpa only [mul_comm] using (le_div_iff₀ hw).mp hchild
  have hcost := hcoeff P hLam hσP ((le_max_right _ _).trans hN) geometry.p
  have hchild0 : 0 ≤ P.graphChild K L geometry.p Ψ :=
    childJetStateMaximum_nonneg (m+1) K L 1 _ P.Q P.ρ _ P.N P.σ P.J P.i P.masks P.Z
      P.X P.Y (geometry.p-P.a) _ geometry.p P.t Ψ
  have hg := hgraph P hσP hJP hZP ((le_max_left _ _).trans hN) hi geometry
  calc
    _ ≤ P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          P.graphChild K L geometry.p Ψ)+((2:ℝ)^P.N)^(-T) := hg
    _ = (P.graphCoefficient geometry.p*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2))*
          P.graphChild K L geometry.p Ψ+((2:ℝ)^P.N)^(-T) := by ring
    _ ≤ w*P.graphChild K L geometry.p Ψ+((2:ℝ)^P.N)^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_right hcost hchild0) le_rfl
    _ ≤ _ := add_le_add hweighted le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PolicyPrefixShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (PolicyDescriptor policyDepth)
namespace PolicyJetData
variable {m : ℕ}
theorem directWeight_shift (P : PolicyJetData m) (p : ℕ) (lam σ ε δ : ℝ) :
    ((2:ℝ)^P.N)^δ*P.directWeight p lam σ ε = P.directWeight p lam σ (ε+δ) := by
  unfold directWeight
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
  congr 1
  ring
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PolicyPositiveRecurrence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (policyDepth)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyCommonBudgets
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open PlanarFalconer (policyDepth)
public def PolicyGraphBound (m K L J : ℕ) (lam σ ε T Z : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ → P.J = J → P.Z = Z → N₀ ≤ P.N →
    P.i+1 ≤ P.J → ∀ geometry : P.GraphGeometry, ∀ M : ℝ, 0 ≤ M →
    (∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
      P.directWeight geometry.p lam σ ε *
        (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
    P.envelope K L Ψ ≤ M+((2:ℝ)^P.N)^(-T)
theorem PolicyJetData.envelope_nonneg {m : ℕ} (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) :
    0 ≤ P.envelope K L Ψ := by
  classical
  unfold envelope jetStateEnvelope
  by_cases hb : BddAbove (jetStateValues (m+1) K L 1 P.list P.list P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z
      (P.ρ.restrict (P.Q.descendant P.X).carrier)
      (P.ρ.restrict (P.Q.descendant P.Y).carrier)
      (profileModelMass P.profile P.N P.a) (profileModelMass P.profile P.N P.a) P.a P.t Ψ)
  · exact le_csSup hb (Or.inl rfl)
  · rw [csSup_of_not_bddAbove hb,Real.sSup_empty]
theorem PolicyGraphBound.weaken {m K L J N₀ : ℕ} {lam σ ε ε' T T' Z : ℝ} {Ψ : ℝ → ℝ}
    (h : PolicyGraphBound m K L J lam σ ε T Z N₀ Ψ) (he : ε ≤ ε') (hT : T' ≤ T) :
    PolicyGraphBound m K L J lam σ ε' T' Z N₀ Ψ := by
  intro P hLam hσ hJ hZ hN hi geometry M hM hchildren
  have hR : 1 ≤ (2:ℝ)^P.N := one_le_pow₀ (by norm_num)
  have hchild : ∀ row, ∀ hrow : row ∈
      (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
      P.directWeight geometry.p lam σ ε *
        (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M := by
    intro row hrow
    apply (mul_le_mul_of_nonneg_right ?_
      ((P.child geometry.p geometry.ap row hrow).envelope_nonneg K L Ψ)).trans (hchildren row hrow)
    unfold PolicyJetData.directWeight
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have herr : ((2:ℝ)^P.N)^(-T) ≤ ((2:ℝ)^P.N)^(-T') :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  exact (h P hLam hσ hJ hZ hN hi geometry M hM hchild).trans (add_le_add_right herr M)
theorem exists_policy_prefix_common_budgets
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ minOrder : ℕ, ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      PolicyGraphBound m K L J lam σ (ε/2) (T+1+ε/2) Z N₀ Ψ ∧
      ∀ (P : PolicyJetData m) (hσP : P.σ = σ), P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (hleft : P.a₀ = P.a) (hwide : P.a+100*P.q < P.t₀)
        (hq : P.σ*(P.N:ℝ) ≤ P.q) (hhigh : (P.t₀:ℝ) ≤ P.t+P.σ*P.N),
      ∀ hprefix : 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀,
      let geometry := P.prefixGeometry (by simpa only [hσP] using hσ)
        hleft hwide hq hhigh hprefix
      ∀ M : ℝ, 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ ε *
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M) →
      ∀ w₀ : Sphere (m+3),
      (2:ℝ)^(-(P.a:ℝ))*
        (∫ r in Icc ((2:ℝ)^((P.t:ℝ)-1)) ((2:ℝ)^((P.t:ℝ)+1)),
          ‖charFun (maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
            P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) r‖^2) ≤
      M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨K,hminJet,hconversion⟩ := exists_policy_scalar_conversion hgnomonic hquadratic m hσ hσ1
    (half_pos hε) lam (T+1) δ W hδ hW Ψ hΨ hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,hminJet,?_⟩
  intro minOrder
  obtain ⟨L,Z,Ng,hL,hZ,hgraph⟩ := exists_policy_graph_recurrence_at hgnomonic m K hlam hσ
    (half_pos hε) hJ (T+1+ε/2) φ Ψ hφ hΨ hpos hzero hV hΨV hsupp minOrder
  obtain ⟨Nc,hconvert⟩ := hconversion L Z (zero_lt_one.trans_le hZ)
  refine ⟨L,Z,max 1 (max Ng Nc),hL,hZ,?_,?_⟩
  · intro P hLam hσP hJP hZP hN
    exact hgraph P hLam hσP hJP hZP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  · intro P hσP hLam hJP hZP hN hi hcover hsep hcenter hleft hwide hq hhigh hprefix
    let geometry := P.prefixGeometry (by simpa only [hσP] using hσ) hleft hwide hq hhigh hprefix
    dsimp only
    intro M hM hchildren w₀
    let c : ℝ := ((2:ℝ)^P.N)^(ε/2)
    have hc : 0 < c := by dsimp [c]; positivity
    have hinverse := policy_prefix_inverse_scales P (by simpa only [hσP] using hσ)
      hleft hwide hq hhigh
    have hs := hconvert P hσP hLam hZP
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      hcover hsep hcenter hinverse.1 hinverse.2 w₀
    have hchild : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (geometry.p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (geometry.p-P.a),
        P.directWeight geometry.p lam σ (ε/2)*
          (P.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M/c := by
      intro row hrow
      apply (le_div_iff₀ hc).mpr
      have he : c*P.directWeight geometry.p lam σ (ε/2) = P.directWeight geometry.p lam σ ε := by
        dsimp [c]
        rw [P.directWeight_shift]
        congr 1
        ring
      calc
        _ = (c*P.directWeight geometry.p lam σ (ε/2))*
            (P.child geometry.p geometry.ap row hrow).envelope K L Ψ := by ring
        _ ≤ M := by rw [he]; exact hchildren row hrow
    have hg := hgraph P hLam hσP hJP hZP
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hi geometry
      (M/c) (div_nonneg hM hc.le) hchild
    have hbase : 2 ≤ (2:ℝ)^P.N := le_self_pow₀ (by norm_num) (by
      have hh : 1 ≤ P.N := (le_max_left _ _).trans hN
      omega)
    have herr : c*((2:ℝ)^P.N)^(-(T+1+ε/2))+((2:ℝ)^P.N)^(-(T+1)) ≤
        ((2:ℝ)^P.N)^(-T) := by
      have hpower : c*((2:ℝ)^P.N)^(-(T+1+ε/2)) = ((2:ℝ)^P.N)^(-(T+1)) := by
        dsimp [c]
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      rw [hpower]
      have heq : ((2:ℝ)^P.N)^(-T) = (2:ℝ)^P.N*((2:ℝ)^P.N)^(-(T+1)) := by
        symm
        calc
          _ = (((2:ℝ)^P.N)^1)*((2:ℝ)^P.N)^(-(T+1)) := by rw [Real.rpow_one]
          _ = ((2:ℝ)^P.N)^(1+(-(T+1))) := (Real.rpow_add (by positivity) _ _).symm
          _ = _ := by congr 1; ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_right hbase
        (show 0 ≤ ((2:ℝ)^P.N)^(-(T+1)) by positivity)]
    calc
      _ ≤ c*P.envelope K L Ψ+((2:ℝ)^P.N)^(-(T+1)) := hs
      _ ≤ c*(M/c+((2:ℝ)^P.N)^(-(T+1+ε/2)))+((2:ℝ)^P.N)^(-(T+1)) := by gcongr
      _ = M+(c*((2:ℝ)^P.N)^(-(T+1+ε/2))+((2:ℝ)^P.N)^(-(T+1))) := by
        rw [mul_add,mul_div_cancel₀ _ hc.ne']
        ring
      _ ≤ _ := add_le_add le_rfl herr
theorem exists_policy_positive_common_budgets
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ minOrder : ℕ, ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      PolicyGraphBound m K L J lam σ ((ε/2)/2) ((T+ε/2)+1+(ε/2)/2) Z N₀ Ψ ∧
      ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J → P.a₀ = P.a → P.t₀ = P.t → P.a+100*P.q < P.t →
      P.σ*(P.N:ℝ) ≤ P.q →
      2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) ≤ M →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        ((2:ℝ)^P.N)^ε*(positiveCollisionCount w₀ P.Q P.ρ
          (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M) →
      (∀ v, ∀ hv : v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        ∀ p, p = policyDepth P.policy P.N P.q P.a P.t → ∀ hap : P.a ≤ p,
        ∀ row, ∀ hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
        P.directWeight p lam σ ε *
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child p hap row hrow).envelope K L Ψ ≤ M) →
      P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  let δ : ℝ := 100*(((m+3:ℕ):ℝ)+1)
  let W : ℝ := 2002*(((m+3:ℕ):ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨K,hminJet,hcommon⟩ := exists_policy_prefix_common_budgets
    hgnomonic hquadratic m hlam hσ hσ1 (half_pos hε) hJ (T+ε/2) δ W hδ hW
    φ Ψ hφ hΨ hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,hminJet,?_⟩
  intro minOrder
  obtain ⟨L,Z,Nshell,hL,hZ,hgraph,hshell⟩ := hcommon minOrder
  obtain ⟨C,hC,Nband,hband⟩ := exists_policy_positive_band_bound m hσ hJ
  obtain ⟨Ncost,hcost⟩ := PlanarFalconer.fixed_linear_subpower C hC.le (half_pos hε)
  refine ⟨L,Z,max Nshell (max Nband Ncost),hL,hZ,?_,?_⟩
  · intro P hLam hσP hJP hZP hN
    exact hgraph P hLam hσP hJP hZP ((le_max_left _ _).trans hN)
  · intro P hσP hLam hJP hZP hN hi hleft hright hwide hq hprefix hcover hlo hhi w₀ M hM hfloor hlow hchildren
    let := P.regular.probability
    let R : ℝ := (2:ℝ)^P.N
    let c : ℝ := R^(ε/2)
    have hc : 0 < c := by dsimp [c,R]; positivity
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    have hsep : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (P.Q.descendant P.X).measurable),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
      exact separated_cell_distance_bounds P.Q P.unit P.a P.X P.Y
        P.X_length P.Y_length hlo hhi hx hy
    have hD : 0 ≤ M/c := div_nonneg hM hc.le
    have hlow' : ∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M/c := by
      intro v hv hg
      apply (le_div_iff₀ hc).mpr
      have hp : c ≤ R^ε := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      exact (mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg).trans
        (by simpa only [mul_comm] using hlow v hv hg)
    have hhigh' : ∀ v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)),
          ‖charFun (P.maskedLaw w₀) r‖^2) ≤ M/c+R^(-(T+ε/2)) := by
      intro v hv hg
      let P' := P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)
      have hhigh : (P'.t₀:ℝ) ≤ P'.t+P'.σ*P'.N := by
        change (P.t₀:ℝ) ≤ (v:ℝ)+P.σ*P.N
        rw [hright,hσP]
        linarith
      have hwide' : P'.a+100*P'.q < P'.t₀ := by change P.a+100*P.q < P.t₀; rwa [hright]
      have hprefix' : 2*policyDepth P'.policy P'.N P'.q P'.a P'.t₀ ≤ P'.a+P'.t₀ := by
        change 2*policyDepth P.policy P.N P.q P.a P.t₀ ≤ P.a+P.t₀
        rwa [hright]
      let geometry := P'.prefixGeometry (by change 0 < P.σ; rwa [hσP]) hleft hwide' hq hhigh hprefix'
      have hh : ∀ row, ∀ hrow : row ∈
          (P'.Q.descendant P'.X).occupiedPaths P'.ρ (geometry.p-P'.a) ×ˢ
            (P'.Q.descendant P'.Y).occupiedPaths P'.ρ (geometry.p-P'.a),
          P'.directWeight geometry.p lam σ (ε/2)*
            (P'.child geometry.p geometry.ap row hrow).envelope K L Ψ ≤ M/c := by
        intro row hrow
        apply (le_div_iff₀ hc).mpr
        have hp : geometry.p = policyDepth P.policy P.N P.q P.a P.t := by
          change policyDepth P.policy P.N P.q P.a P.t₀ = _
          rw [hright]
        have hw : c*P'.directWeight geometry.p lam σ (ε/2) = P.directWeight geometry.p lam σ ε := by
          change ((2:ℝ)^P'.N)^(ε/2)*P'.directWeight geometry.p lam σ (ε/2) = _
          rw [P'.directWeight_shift]
          have he : ε/2+ε/2 = ε := by ring
          rw [he]
          rfl
        calc
          _ = (c*P'.directWeight geometry.p lam σ (ε/2))*
              (P'.child geometry.p geometry.ap row hrow).envelope K L Ψ := by ring
          _ ≤ M := by rw [hw]; exact hchildren v hv hg geometry.p hp geometry.ap row hrow
      exact hshell P' hσP hLam hJP hZP ((le_max_left _ _).trans hN) hi hcover hsep hlo
        hleft hwide' hq hhigh hprefix' (M/c) hD hh w₀
    have hF : R^(4*(((m+3:ℕ):ℝ)+1)*P.lam) ≤ M/c := by
      apply (le_div_iff₀ hc).mpr
      calc
        _ = R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε/2) := by
          rw [hLam,← Real.rpow_add hRpos]
        _ ≤ R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) :=
          Real.rpow_le_rpow_of_exponent_le hR (by linarith)
        _ ≤ M := hfloor
    have hb := hband P hσP hJP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
      hleft hright (by omega) hcover hlo hhi w₀ (M/c) (M/c+R^(-(T+ε/2))) hD
      (by positivity) hlow' hhigh'
    have hcost' := hcost P.N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have herr : c*R^(-(T+ε/2)) = R^(-T) := by
      dsimp [c]
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
    calc
      _ ≤ C*(1+2*(P.N:ℝ))*(3*(M/c)+R^(-(T+ε/2))) := by
        apply hb.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change R^(4*(((m+3:ℕ):ℝ)+1)*P.lam)+M/c+(M/c+R^(-(T+ε/2))) ≤ _
        linarith
      _ ≤ c*(3*(M/c)+R^(-(T+ε/2))) :=
        mul_le_mul_of_nonneg_right hcost' (by positivity)
      _ = 3*M+R^(-T) := by
        rw [mul_add,herr]
        congr 1
        field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyFarCoefficients
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def farWeight (P : PolicyJetData m) (b : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
    profileExcess (d := m+3) P.profile P.N P.a)+
    4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
public noncomputable def collisionCoefficient (P : PolicyJetData m) (K : ℕ) (B C : ℝ) (b : ℕ) : ℝ :=
  C*(B^K*P.Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    PlanarFalconer.binKernelConstant.toReal*
    ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
      profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)
theorem collisionTerm_eq (P : PolicyJetData m) (K : ℕ) (B : ℝ) {C : ℝ}
    (hC : 0 ≤ C) (w₀ : Sphere (m+3)) (b : ℕ) :
    P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b =
      ENNReal.ofReal (P.collisionCoefficient K B C b)*
        farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
          P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) := by
  unfold collisionTerm collisionCoefficient
  rw [← ENNReal.ofReal_toReal PlanarFalconer.binKernelConstant_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 2
  ac_rfl
end PolicyJetData
theorem eventual_policy_far_coefficient (m K : ℕ) {B C lam σ ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m), P.lam = lam → 1 ≤ P.Z → N₀ ≤ P.N →
      ∀ b : ℕ, P.collisionCoefficient K B C b ≤ P.farWeight b lam σ ε := by
  let A : ℝ := C*(B^K)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    PlanarFalconer.binKernelConstant.toReal
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε A
  refine ⟨N₀,?_⟩
  intro P hLam hZ hN b
  have hz : P.Z⁻¹ ≤ 1 := (inv_le_one₀ P.Z_pos).mpr hZ
  have hb : 0 ≤ B^K := pow_nonneg (zero_le_one.trans hB) K
  have hpower : (B^K*P.Z⁻¹)^4 ≤ (B^K)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hb
  have hA : C*(B^K*P.Z⁻¹)^4*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
      PlanarFalconer.binKernelConstant.toReal ≤ A := by
    dsimp [A]
    gcongr
  have hloss := near_loss_le_branch_reserve (m+3) hlam hσ
  unfold PolicyJetData.collisionCoefficient PolicyJetData.farWeight
  rw [hLam]
  calc
    _ ≤ A*((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right (hN₀ P.N hN) (by positivity)
    _ = ((2:ℝ)^P.N)^(ε+(-2*(profileExcess (d := m+3) P.profile P.N b-
        profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*lam)) :=
      (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
theorem eventual_policy_collisionTerm_payment (m K : ℕ) {B C lam σ ε : ℝ}
    (hB : 1 ≤ B) (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hσ : 0 ≤ σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m), P.lam = lam → 1 ≤ P.Z → N₀ ≤ P.N →
      ∀ (w₀ : Sphere (m+3)) (b : ℕ),
      P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b ≤
        ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2)) *
          (ENNReal.ofReal (P.farWeight b lam σ ε)*
            farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
              P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a)) := by
  obtain ⟨N₀,hN₀⟩ := eventual_policy_far_coefficient m K hB hC hlam hσ (half_pos hε)
  refine ⟨N₀,?_⟩
  intro P hLam hZ hN w₀ b
  rw [P.collisionTerm_eq K B hC w₀ b,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply (hN₀ P hLam hZ hN b).trans_eq
  unfold PolicyJetData.farWeight
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.PolicyAngularBranches
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost descriptorAnchor)
namespace PolicyJetData
variable {m : ℕ}
public def branchState (P : PolicyJetData m) : BranchState := .H P.a₀ P.t₀ P.a P.t P.i
theorem branchState_valid (P : PolicyJetData m) (hat : P.a ≤ P.t)
    (hbase : (P.t₀:ℝ) ≤ P.t+P.σ*P.N) : P.branchState.Valid P.N P.σ :=
  ⟨P.base_left,hat,P.base_right,P.base_N,hbase⟩
theorem direct_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    {d : PlanarFalconer.PolicyDescriptor}
    (hd : PlanarFalconer.DirectPolicyWitness P.policy P.N P.q P.a₀ P.t₀ P.a P.t P.σ d) :
    BranchStep P.policy P.N P.q P.σ P.branchState .direct
      (.H P.a₀ P.t₀ (descriptorAnchor d) P.t P.i) := BranchStep.direct hwide hd
theorem near_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hnear : P.a < P.splitDepth) :
    BranchStep P.policy P.N P.q P.σ P.branchState .near
      (.H P.a₀ P.t₀ P.splitDepth P.t P.i) := BranchStep.near hwide hnear
theorem far_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hnear : P.a < P.splitDepth) {b : ℕ}
    (hb : b ∈ Finset.Icc (P.a+9) (P.splitDepth+6)) :
    BranchStep P.policy P.N P.q P.σ P.branchState .far (.D b P.t (P.i+1)) :=
  BranchStep.far hwide hnear hb
theorem directWeight_eq_branchExponent (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.directWeight p lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .direct
        (.H P.a₀ P.t₀ p P.t P.i)) := by
  simp only [directWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile]
theorem nearWeight_eq_branchExponent (P : PolicyJetData m) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.farWeight P.splitDepth lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .near
        (.H P.a₀ P.t₀ P.splitDepth P.t P.i)) := by
  simp only [farWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile,add_zero]
theorem farWeight_eq_branchExponent (P : PolicyJetData m) (b : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.farWeight b lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.branchState .far (.D b P.t (P.i+1))) := by
  simp only [farWeight,branchExponent,branchCost,branchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile,add_zero]
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicySuffixRecurrence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def suffixWeight (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ) : ℝ :=
  ((2:ℝ)^P.N)^(Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N
    (((m+3:ℕ):ℝ)/2) p P.t+4000*(dimensionalBranchReserve (m+3) lam σ+σ)+ε)
theorem suffixWeight_eq_branchExponent (P : PolicyJetData m) (p : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.suffixWeight p lam σ ε = ((2:ℝ)^P.N)^(PlanarFalconer.branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε (.D P.a P.t P.i) (.suffix) (.D P.a p (P.i+1))) := by
  unfold suffixWeight PlanarFalconer.branchExponent PlanarFalconer.branchCost
  simp only [PlanarFalconer.BranchState.start,PlanarFalconer.BranchState.finish,
    sub_self,mul_zero,zero_add,reduceCtorEq,ite_false,hprofile]
  rfl
end PolicyJetData
theorem exists_policy_positive_suffix_recurrence (m : ℕ) {lam σ ε : ℝ}
    (hlam : 0 ≤ lam) (hσ : 0 < σ) (hε : 0 < ε) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ P : PolicyJetData m,
      P.lam = lam → P.σ = σ → P.J = J → N₀ ≤ P.N → P.i ≤ P.J →
      P.a+100*P.q < P.t → P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (w₀ : Sphere (m+3)),
      P.positiveCount w₀ ≤ P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε *
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y).toReal := by
  obtain ⟨Ns,hs⟩ := uniform_policy_suffix_count (d := m+3) hσ hJ
  let C : ℝ := ((PlanarFalconer.bandOffsets (100*(((m+3:ℕ):ℝ)+1))).card:ℝ)*
    ((PlanarFalconer.bandOffsets 3).card:ℝ)
  obtain ⟨Nc,hc⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨max Ns Nc,?_⟩
  intro P _hLam hσP hJP hN hi hwide hside hlo w₀
  let := P.regular.probability
  have hbound := hs P.N ((le_max_left _ _).trans hN) P.Q P.unit P.ρ
    (fun u => P.profile (u/P.N)) P.policy P.q P.a (policyDepth P.policy P.N P.q P.a P.t)
    P.t P.i P.q_pos (P.base_right.trans P.base_N) hwide rfl hside
    (by simpa only [hJP] using hi) w₀ P.X P.Y P.X_length P.Y_length hlo
  rw [← hσP,← hJP] at hbound
  have ht := ENNReal.toReal_mono (by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) ENNReal.ofReal_ne_top
    · exact positiveCollisionCount_ne_top w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
        P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y) hbound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^P.N)^(
      Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
        (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*P.σ))] at ht
  have hcoeff : C*((2:ℝ)^P.N)^(
      Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
        (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*P.σ) ≤
      P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε := by
    unfold PolicyJetData.suffixWeight
    rw [hσP]
    calc
      _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(
          Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
            (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*σ) :=
        mul_le_mul_of_nonneg_right (hc P.N ((le_max_right _ _).trans hN)) (by positivity)
      _ = ((2:ℝ)^P.N)^(ε+(
          Regularization.profileDrop (fun u => P.profile (u/P.N)) P.N (((m+3:ℕ):ℝ)/2)
            (policyDepth P.policy P.N P.q P.a P.t) P.t+1000*(((m+3:ℕ):ℝ)+1)*σ)) :=
        (Real.rpow_add (by positivity) _ _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        have hr := graph_loss_le_branch_reserve (m+3) hlam hσ.le
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+3)) hσ.le]
  change _ ≤ (C*_)*_ at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PolicyPositiveBranches
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent branchCost policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public def positiveBranchState (P : PolicyJetData m) : BranchState := .D P.a P.t P.i
theorem positiveBranchState_valid (P : PolicyJetData m) (hat : P.a ≤ P.t) :
    P.positiveBranchState.Valid P.N P.σ := ⟨hat,P.base_right.trans P.base_N⟩
theorem positive_low_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    {v : ℕ} (hv : v ∈ Finset.Ioc P.a P.t) (hgap : P.σ*P.N ≤ (P.t:ℝ)-v) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .low
      (P.positiveSuccessor v ((Finset.mem_Ioc.mp hv).2.trans P.base_right) (P.i+1)).positiveBranchState :=
  BranchStep.low hwide hv hgap
theorem positive_suffix_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hside : P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .suffix
      (.D P.a (policyDepth P.policy P.N P.q P.a P.t) (P.i+1)) :=
  BranchStep.suffix hwide hside
theorem positive_high_branch (P : PolicyJetData m) (hwide : P.a+100*P.q < P.t)
    (hside : 2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t)
    (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
    {v : ℕ} (hv : v ∈ Finset.Ioc P.a P.t) (hgap : (P.t:ℝ)-v < P.σ*P.N)
    (hap : P.a ≤ policyDepth P.policy P.N P.q P.a P.t)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ
      (policyDepth P.policy P.N P.q P.a P.t-P.a) ×ˢ
        (P.Q.descendant P.Y).occupiedPaths P.ρ (policyDepth P.policy P.N P.q P.a P.t-P.a)) :
    BranchStep P.policy P.N P.q P.σ P.positiveBranchState .high
      (((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child
        (policyDepth P.policy P.N P.q P.a P.t) hap row hrow).branchState) := by
  change BranchStep P.policy P.N P.q P.σ (.D P.a P.t P.i) .high
    (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i)
  rw [hleft,hright]
  exact BranchStep.high hwide hside hv hgap
theorem directWeight_eq_high_branchExponent (P : PolicyJetData m) (p v : ℕ) (lam σ ε : ℝ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    P.directWeight p lam σ ε = ((2:ℝ)^P.N)^(branchExponent P.policy
      (dimensionalBranchReserve (m+3) lam σ) σ ε P.positiveBranchState .high
        (.H P.a P.t p v P.i)) := by
  simp only [directWeight,branchExponent,branchCost,positiveBranchState,BranchState.start,
    reduceCtorEq,ite_false,hprofile]
theorem low_branchExponent (P : PolicyJetData m) (v : ℕ) (lam σ ε : ℝ) :
    branchExponent P.policy lam σ ε P.positiveBranchState .low (.D P.a v (P.i+1)) = ε := by
  simp only [branchExponent,branchCost,positiveBranchState,BranchState.start,sub_self,
    mul_zero,zero_add,ite_true]
public def onCells (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (X Y : List (Fin (m+3) → Bool)) (hX : X.length = a) (hY : Y.length = a) : PolicyJetData m :=
  { P with
    a := a, X := X, Y := Y, X_length := hX, Y_length := hY,
    base_left := P.base_left.trans ha,
    separated := fun b hb => P.separated b
      (PlanarFalconer.remainingPolicyDescriptors_mono P.policy P.N P.q P.a₀ P.t₀ ha hb) }
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyFarSuccessors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
namespace PolicyJetData
variable {m : ℕ}
private theorem partner_lengths (P : PolicyJetData m) (a : ℕ)
    (U : List (Fin (m+3) → Bool)) (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    row.1.length = a-P.a ∧ row.2.length = a-P.a := by
  have hp := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
  exact ⟨(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.1).1,
    (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp.2).1⟩
public def farPositiveSuccessor (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) : PolicyJetData m :=
  (P.onCells a ha (U++row.1) (U++row.2)
    (by rw [List.length_append,hU,(partner_lengths P a U row hr).1]; omega)
    (by rw [List.length_append,hU,(partner_lengths P a U row hr).2]; omega)).positiveSuccessor
      P.t P.base_right (P.i+1)
theorem farPositiveSuccessor_geometry (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    let S := P.farPositiveSuccessor a ha U hU row hr
    125*(((m+3:ℕ):ℝ)+1)*(S.Q.descendant S.X).side ≤
        ‖(S.Q.descendant S.X).center-(S.Q.descendant S.Y).center‖ ∧
      ‖(S.Q.descendant S.X).center-(S.Q.descendant S.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(S.Q.descendant S.X).side := by
  intro S
  have hgeom := (Finset.mem_filter.mp hr).2
  have hlen := (partner_lengths P a U row hr).1
  have hside : ((P.Q.descendant U).descendant row.1).side =
      (P.Q.descendant U).side/(2:ℝ)^(a-P.a) := by rw [DyadicCube.descendant_side,hlen]
  change 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant (U++row.1)).side ≤
      ‖(P.Q.descendant (U++row.1)).center-(P.Q.descendant (U++row.2)).center‖ ∧
    ‖(P.Q.descendant (U++row.1)).center-(P.Q.descendant (U++row.2)).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant (U++row.1)).side
  simp only [DyadicCube.descendant_append,hside]
  rw [norm_sub_rev]
  constructor
  · convert hgeom.1 using 1; ring
  · have hp : 0 < (P.Q.descendant U).side :=
      P.Q.descendant_side_pos (by rw [P.unit]; norm_num) U
    calc
      _ ≤ 1100*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant U).side/(2:ℝ)^(a-P.a) := hgeom.2
      _ = 1100*(((m+3:ℕ):ℝ)+1)*((P.Q.descendant U).side/(2:ℝ)^(a-P.a)) := by ring
      _ ≤ _ := by gcongr; norm_num
theorem farCollisionMaximum_le_positive_successors (P : PolicyJetData m) (a : ℕ) (ha : P.a ≤ a)
    (w₀ : Sphere (m+3)) (M : ℝ)
    (hX : ∀ row, ∀ hr : row ∈ farCellPartners (P.Q.descendant P.X) P.ρ (a-P.a),
      (P.farPositiveSuccessor a ha P.X P.X_length row hr).positiveCount w₀ ≤ M)
    (hY : ∀ row, ∀ hr : row ∈ farCellPartners (P.Q.descendant P.Y) P.ρ (a-P.a),
      (P.farPositiveSuccessor a ha P.Y P.Y_length row hr).positiveCount w₀ ≤ M) :
    farCollisionMaximum w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
      P.N P.σ P.J (P.i+1) P.q a P.t P.X P.Y (a-P.a) ≤ ENNReal.ofReal M := by
  let := P.regular.probability
  unfold farCollisionMaximum
  apply Finset.sup_le
  intro z hz
  have hz' := Finset.mem_product.mp hz
  apply max_le
  · rw [← ENNReal.ofReal_toReal (positiveCollisionCount_ne_top w₀ P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q a P.t
      (P.X++z.1.1) (P.X++z.1.2))]
    exact ENNReal.ofReal_le_ofReal (hX z.1 hz'.1)
  · rw [← ENNReal.ofReal_toReal (positiveCollisionCount_ne_top w₀ P.Q P.ρ
      (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q a P.t
      (P.Y++z.2.1) (P.Y++z.2.2))]
    exact ENNReal.ofReal_le_ofReal (hY z.2 hz'.2)
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public structure PolicyContext (m : ℕ) where
  Q : DyadicCube (m+3)
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  σ : ℝ
  J : ℕ
  q : ℕ
  policy : ℕ → ℝ
  masks : PlanarFalconer.PolicyDescriptor → Finset (Sphere (m+3))
  Z : ℝ
public def PolicyJetData.context {m : ℕ} (P : PolicyJetData m) : PolicyContext m :=
  ⟨P.Q,P.ρ,P.profile,P.N,P.s,P.lam,P.σ,P.J,P.q,P.policy,P.masks,P.Z⟩
public inductive PolicyEnergy {m : ℕ} (K L : ℕ) (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) :
    PolicyContext m → PlanarFalconer.BranchState → ℝ → Prop
  | positive (P : PolicyJetData m) (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
      (lower : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
      (upper : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side) :
      PolicyEnergy K L Ψ w₀ P.context P.positiveBranchState (P.positiveCount w₀)
  | angular (P : PolicyJetData m) :
      PolicyEnergy K L Ψ w₀ P.context P.branchState (P.envelope K L Ψ)
namespace PolicyJetData
variable {m : ℕ}
theorem energy_farPositiveSuccessor (P : PolicyJetData m) (K L : ℕ)
    (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) (a : ℕ) (ha : P.a ≤ a)
    (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (a-P.a)) :
    PolicyEnergy K L Ψ w₀ P.context (.D a P.t (P.i+1))
      ((P.farPositiveSuccessor a ha U hU row hr).positiveCount w₀) := by
  have hg := P.farPositiveSuccessor_geometry a ha U hU row hr
  exact .positive (P.farPositiveSuccessor a ha U hU row hr) rfl rfl hg.1 hg.2
theorem energy_child (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3))
    (p : ℕ) (hap : P.a ≤ p)
    (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
    (hr : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
      (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a)) :
    PolicyEnergy K L Ψ w₀ P.context (.H P.a₀ P.t₀ p P.t P.i)
      ((P.child p hap row hr).envelope K L Ψ) := .angular (P.child p hap row hr)
theorem energy_positiveSuccessor (P : PolicyJetData m) (K L : ℕ)
    (Ψ : ℝ → ℝ) (w₀ : Sphere (m+3)) (v : ℕ) (hv : v ≤ P.t₀) (i : ℕ)
    (lower : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
    (upper : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side) :
    PolicyEnergy K L Ψ w₀ P.context (.D P.a v i)
      ((P.positiveSuccessor v hv i).positiveCount w₀) :=
  .positive (P.positiveSuccessor v hv i) rfl rfl lower upper
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyFarRecurrence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
theorem exists_policy_far_recurrence
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K : ℕ) {lam σ ε T : ℝ} (hlam : 0 ≤ lam)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε) (hT : 0 ≤ T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ u, 0 ≤ Ψ u)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ N₀ : ℕ,
      ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ →
      N₀ ≤ P.N → ∀ hsplit : P.a < P.splitDepth, 1 ≤ P.Z →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth lam σ ε *
          (P.child P.splitDepth hsplit.le row hrow).envelope K L Ψ ≤ M) →
      (∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b lam σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M) →
      P.envelope K L Ψ ≤ 2*M+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨L₀,hfar⟩ := exists_policy_far_step hgnomonic hquadratic m K hσ hσ1 hT
    hΨ hpos hsupp hW hΨW
  obtain ⟨Nnear,hnear⟩ := eventual_policy_near_coefficient m K hlam hσ.le hε
  obtain ⟨Npoly,hpoly⟩ := PlanarFalconer.fixed_polynomial_subpower 1 (half_pos hε)
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨B,C,Nfar,hB,hC,hstep⟩ := hfar L hL
  obtain ⟨Ncoeff,hcoeff⟩ := eventual_policy_collisionTerm_payment m K hB hC hlam hσ.le hε
  refine ⟨max 1 (max (max Nnear Npoly) (max Nfar Ncoeff)),?_⟩
  intro P hLam hσP hN hsplit hZ w₀ M hM hchildren hcollisions
  have hN1 : 1 ≤ P.N := (le_max_left _ _).trans hN
  have hNall := (le_max_right _ _).trans hN
  have hNnear : Nnear ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hNall)
  have hNpoly : Npoly ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hNall)
  have hNfar : Nfar ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans hNall)
  have hNcoeff : Ncoeff ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans hNall)
  have hweight : 0 < P.farWeight P.splitDepth lam σ ε := by
    unfold PolicyJetData.farWeight
    positivity
  have hchild : P.graphChild K L P.splitDepth Ψ ≤ M/P.farWeight P.splitDepth lam σ ε := by
    apply P.graphChild_le K L P.splitDepth hsplit.le Ψ (div_nonneg hM hweight.le)
    intro row hrow
    apply (le_div_iff₀ hweight).mpr
    simpa only [mul_comm] using hchildren row hrow
  have hweighted : P.farWeight P.splitDepth lam σ ε*P.graphChild K L P.splitDepth Ψ ≤ M := by
    simpa only [mul_comm] using (le_div_iff₀ hweight).mp hchild
  have hchild0 : 0 ≤ P.graphChild K L P.splitDepth Ψ :=
    childJetStateMaximum_nonneg (m+1) K L 1 _ P.Q P.ρ _ P.N P.σ P.J P.i P.masks P.Z
      P.X P.Y (P.splitDepth-P.a) _ P.splitDepth P.t Ψ
  have hnearM : P.nearBound K L Ψ ≤ M := by
    rw [P.nearBound_eq]
    calc
      _ = (((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ)*
          ((2:ℝ)^P.N)^(-2*(profileExcess (d := m+3) P.profile P.N P.splitDepth-
            profileExcess (d := m+3) P.profile P.N P.a)+4*(((m+3:ℕ):ℝ)+1)*P.lam)*
          (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2))*
            P.graphChild K L P.splitDepth Ψ := by ring
      _ ≤ P.farWeight P.splitDepth lam σ ε*P.graphChild K L P.splitDepth Ψ :=
        mul_le_mul_of_nonneg_right (hnear P hLam hNnear) hchild0
      _ ≤ M := hweighted
  let S := Finset.Icc (P.a+9) (P.splitDepth+6)
  have hcard : S.card ≤ P.N+3 := by
    dsimp [S]
    rw [Nat.card_Icc]
    have hh : P.splitDepth ≤ P.t := Nat.sub_le _ _
    have ht := P.base_right.trans P.base_N
    omega
  have hpoly' : ((P.N+3:ℕ):ℝ) ≤ ((2:ℝ)^P.N)^(ε/2) := by
    apply (show ((P.N+3:ℕ):ℝ) ≤ 4*(P.N:ℝ)+1 from ?_).trans
      (by simpa only [pow_one] using hpoly P.N hNpoly)
    push_cast
    have hh : (1:ℝ) ≤ P.N := by exact_mod_cast hN1
    linarith
  have hcardE : (S.card:ℝ≥0∞) ≤ ENNReal.ofReal (((2:ℝ)^P.N)^(ε/2)) := by
    have hh := ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hcard).trans hpoly')
    simpa only [ENNReal.ofReal_natCast] using hh
  have hsum : (∑ b ∈ S, P.collisionTerm w₀ (C*(B^K*P.Z⁻¹)^4) b) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ∑ _b ∈ S, ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M := by
        apply Finset.sum_le_sum
        intro b hb
        exact (hcoeff P hLam hZ hNcoeff w₀ b).trans
          (mul_le_mul' le_rfl (hcollisions b hb))
      _ = (S.card:ℝ≥0∞)*(ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M) := by simp
      _ ≤ ENNReal.ofReal (((2:ℝ)^P.N)^(ε/2))*
          (ENNReal.ofReal (((2:ℝ)^P.N)^(-ε/2))*ENNReal.ofReal M) :=
        mul_le_mul' hcardE le_rfl
      _ = ENNReal.ofReal M := by
        rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
        have hc : ((2:ℝ)^P.N)^(ε/2)*((2:ℝ)^P.N)^(-ε/2) = 1 := by
          rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]
          convert Real.rpow_zero ((2:ℝ)^P.N) using 2
          ring
        rw [hc,ENNReal.ofReal_one,one_mul]
  have hbound := (hstep P hσP hNfar hsplit hZ w₀).trans
    (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hnearM) hsum) le_rfl)
  have heq : ENNReal.ofReal M+ENNReal.ofReal M+
      ENNReal.ofReal (((2:ℝ)^P.N)^(-T)) = ENNReal.ofReal (2*M+((2:ℝ)^P.N)^(-T)) := by
    rw [← ENNReal.ofReal_add hM hM,
      ← ENNReal.ofReal_add (add_nonneg hM hM) (by positivity)]
    congr 1
    ring
  rw [heq] at hbound
  have hh := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hbound
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*M+((2:ℝ)^P.N)^(-T))] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyRecursionBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (policyDepth)
public def PolicyPositiveBound (m K L J : ℕ) (lam σ ε T Z : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.J = J → P.Z = Z → N₀ ≤ P.N →
      P.i+1 ≤ P.J → P.a₀ = P.a → P.t₀ = P.t → P.a+100*P.q < P.t →
      P.σ*(P.N:ℝ) ≤ P.q →
      2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*lam+ε) ≤ M →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        ((2:ℝ)^P.N)^ε*(positiveCollisionCount w₀ P.Q P.ρ
          (fun u => P.profile (u/P.N)) P.policy P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ M) →
      (∀ v, ∀ hv : v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        ∀ p, p = policyDepth P.policy P.N P.q P.a P.t → ∀ hap : P.a ≤ p,
        ∀ row, ∀ hrow : row ∈ (P.Q.descendant P.X).occupiedPaths P.ρ (p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (p-P.a),
        P.directWeight p lam σ ε *
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child p hap row hrow).envelope K L Ψ ≤ M) →
      P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T)
public def PolicyFarBound (m K L : ℕ) (lam σ ε T : ℝ) (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop :=
  ∀ (P : PolicyJetData m), P.lam = lam → P.σ = σ →
      N₀ ≤ P.N → ∀ hsplit : P.a < P.splitDepth, 1 ≤ P.Z →
      ∀ (w₀ : Sphere (m+3)) (M : ℝ), 0 ≤ M →
      (∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth lam σ ε *
          (P.child P.splitDepth hsplit.le row hrow).envelope K L Ψ ≤ M) →
      (∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b lam σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M) →
      P.envelope K L Ψ ≤ 2*M+((2:ℝ)^P.N)^(-T)
public def PolicySuffixBound (m J : ℕ) (lam σ ε : ℝ) (N₀ : ℕ) : Prop :=
  ∀ P : PolicyJetData m,
      P.lam = lam → P.σ = σ → P.J = J → N₀ ≤ P.N → P.i ≤ P.J →
      P.a+100*P.q < P.t → P.a+P.t < 2*policyDepth P.policy P.N P.q P.a P.t →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ∀ (w₀ : Sphere (m+3)),
      P.positiveCount w₀ ≤ P.suffixWeight (policyDepth P.policy P.N P.q P.a P.t) lam σ ε *
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a (policyDepth P.policy P.N P.q P.a P.t) P.X P.Y).toReal
public structure PolicyRecursionBounds (m K L J : ℕ) (lam σ ε T Z : ℝ)
    (N₀ : ℕ) (Ψ : ℝ → ℝ) : Prop where
  graph : PolicyGraphBound m K L J lam σ ε T Z N₀ Ψ
  positive : PolicyPositiveBound m K L J lam σ ε T Z N₀ Ψ
  far : PolicyFarBound m K L lam σ ε T N₀ Ψ
  suffix : PolicySuffixBound m J lam σ ε N₀
theorem exists_policy_recursion_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ ε T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hε : 0 < ε) (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧
      PolicyRecursionBounds m K L J lam σ ε T Z N₀ Ψ := by
  obtain ⟨K,hminJet,hpositive⟩ := exists_policy_positive_common_budgets hgnomonic hquadratic
    m hlam hσ hσ1 hε hJ T φ Ψ hφ hΨ hpos hzero hone hV hΨV hsupp minJet
  obtain ⟨L₀,hfar⟩ := exists_policy_far_recurrence hgnomonic hquadratic m K
    hlam hσ hσ1 hε hT hsmooth hpos hsupp hV hΨV
  obtain ⟨L,Z,Np,hL,hZ,hgraph,hposstep⟩ := hpositive L₀
  obtain ⟨Nf,hfarstep⟩ := hfar L hL
  obtain ⟨Ns,hsuffix⟩ := exists_policy_positive_suffix_recurrence m hlam hσ hε hJ
  let N₀ := max Np (max Nf Ns)
  refine ⟨K,L,Z,N₀,hminJet,hZ,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · have hg : PolicyGraphBound m K L J lam σ ε T Z Np Ψ :=
      hgraph.weaken (by linarith) (by linarith)
    intro P hLam hσP hJP hZP hN
    exact hg P hLam hσP hJP hZP ((le_max_left _ _).trans hN)
  · intro P hσP hLam hJP hZP hN
    exact hposstep P hσP hLam hJP hZP ((le_max_left _ _).trans hN)
  · intro P hLam hσP hN
    exact hfarstep P hLam hσP ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  · intro P hLam hσP hJP hN
    exact hsuffix P hLam hσP hJP ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyEnergySteps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep BranchLabel branchExponent policyDepth)
namespace PolicyJetData
variable {m : ℕ}
public def ChildrenBound (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ)
    (w₀ : Sphere (m+3)) (s : BranchState) (ε M : ℝ) : Prop :=
  ∀ u l, BranchStep P.policy P.N P.q P.σ s l u →
    ∀ x, PolicyEnergy K L Ψ w₀ P.context u x →
      ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε s l u)*x ≤ M
theorem positive_energy_step (P : PolicyJetData m) {K L N₀ : ℕ} {ε T : ℝ}
    {Ψ : ℝ → ℝ} (w₀ : Sphere (m+3))
    (hrec : PolicyRecursionBounds m K L P.J P.lam P.σ ε T P.Z N₀ Ψ)
    (hN : N₀ ≤ P.N) (hi : P.i+1 ≤ P.J)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t)
    (hwide : P.a+100*P.q < P.t) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hcover : ∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
      dist w c ≤ descriptorMaskRadius P.N P.σ b/2)
    (hlo : 125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖)
    (hhi : ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
      2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side)
    (M : ℝ) (hM : 0 ≤ M) (hfloor : ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam+ε) ≤ M)
    (hchildren : P.ChildrenBound K L Ψ w₀ P.positiveBranchState ε M) :
    P.positiveCount w₀ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  by_cases hside : 2*policyDepth P.policy P.N P.q P.a P.t ≤ P.a+P.t
  · apply hrec.positive P rfl rfl rfl rfl hN hi hleft hright hwide hq hside hcover
      hlo hhi w₀ M hM hfloor
    · intro v hv hgap
      have hb := hchildren _ _ (P.positive_low_branch hwide hv hgap) _
        (P.energy_positiveSuccessor K L Ψ w₀ v
          ((Finset.mem_Ioc.mp hv).2.trans P.base_right) (P.i+1) hlo hhi)
      change ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε P.positiveBranchState .low
        (.D P.a v (P.i+1)))*_ ≤ M at hb
      rw [P.low_branchExponent] at hb
      exact hb
    · intro v hv hgap p hp hap row hrow
      subst p
      have hb := hchildren _ _ (P.positive_high_branch hwide hside hleft hright hv hgap hap row hrow) _
        (PolicyEnergy.angular
          ((P.atFrequency v ((Finset.mem_Ioc.mp hv).2.trans P.base_right)).child
            (policyDepth P.policy P.N P.q P.a P.t) hap row hrow))
      change ((2:ℝ)^P.N)^(branchExponent P.policy
        (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε P.positiveBranchState .high
        (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i))*_ ≤ M at hb
      have he : branchExponent P.policy (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε
          P.positiveBranchState .high (.H P.a₀ P.t₀ (policyDepth P.policy P.N P.q P.a P.t) v P.i) =
          branchExponent P.policy (dimensionalBranchReserve (m+3) P.lam P.σ) P.σ ε
          P.positiveBranchState .high (.H P.a P.t (policyDepth P.policy P.N P.q P.a P.t) v P.i) := by
        rw [hleft,hright]
      rw [he,← P.directWeight_eq_high_branchExponent _ _ _ _ _ hprofile] at hb
      exact hb
  · have hp := (PlanarFalconer.policyDepth_interior P.policy P.q_pos
      (PlanarFalconer.policyBlocks_nonempty P.q_pos (P.base_right.trans P.base_N) hwide)).2
    have hs := P.positive_suffix_branch hwide (by omega)
    have hb := hchildren _ _ hs _
      (P.energy_positiveSuccessor K L Ψ w₀ (policyDepth P.policy P.N P.q P.a P.t)
        ((hp.trans (Nat.sub_le _ _)).trans P.base_right) (P.i+1) hlo hhi)
    simp only [positiveBranchState] at hb
    rw [← P.suffixWeight_eq_branchExponent _ _ _ _ hprofile] at hb
    have he := hrec.suffix P rfl rfl rfl hN (by omega) hwide (by omega) hlo w₀
    have hstep : P.positiveCount w₀ ≤ M := he.trans hb
    have herr : 0 ≤ ((2:ℝ)^P.N)^(-T) := by positivity
    linarith
theorem angular_energy_step (P : PolicyJetData m) {K L N₀ : ℕ} {ε T : ℝ}
    {Ψ : ℝ → ℝ} (w₀ : Sphere (m+3))
    (hrec : PolicyRecursionBounds m K L P.J P.lam P.σ ε T P.Z N₀ Ψ)
    (hN : N₀ ≤ P.N) (hi : P.i+1 ≤ P.J) (hσ : 0 < P.σ) (hZ : 1 ≤ P.Z)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hbase : (P.t₀:ℝ) ≤ P.t+P.σ*P.N)
    (hwide : P.a+100*P.q < P.t) (hq : P.σ*(P.N:ℝ) ≤ P.q)
    (hceil : ⌈10*P.σ*(P.N:ℝ)⌉₊ < P.q) (hq10 : 10*P.σ*(P.N:ℝ) ≤ P.q)
    (M : ℝ) (hM : 0 ≤ M)
    (hchildren : P.ChildrenBound K L Ψ w₀ P.branchState ε M) :
    P.envelope K L Ψ ≤ 3*M+((2:ℝ)^P.N)^(-T) := by
  by_cases hfar : P.a < P.splitDepth
  · have hnear : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ (P.splitDepth-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ (P.splitDepth-P.a),
        P.farWeight P.splitDepth P.lam P.σ ε *
          (P.child P.splitDepth hfar.le row hrow).envelope K L Ψ ≤ M := by
      intro row hrow
      rw [P.nearWeight_eq_branchExponent _ _ _ hprofile]
      exact hchildren _ _ (P.near_branch hwide hfar) _
        (P.energy_child K L Ψ w₀ P.splitDepth hfar.le row hrow)
    have hcollisions : ∀ b ∈ Finset.Icc (P.a+9) (P.splitDepth+6),
        ENNReal.ofReal (P.farWeight b P.lam P.σ ε)*
          farCollisionMaximum w₀ P.Q P.ρ (fun t => P.profile (t/P.N))
            P.policy P.N P.σ P.J (P.i+1) P.q b P.t P.X P.Y (b-P.a) ≤ ENNReal.ofReal M := by
      intro b hb
      have hab : P.a ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
      have hw : 0 < P.farWeight b P.lam P.σ ε := by unfold farWeight; positivity
      have hends (U : List (Fin (m+3) → Bool)) (hU : U.length = P.a)
          (row : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool))
          (hr : row ∈ farCellPartners (P.Q.descendant U) P.ρ (b-P.a)) :
          (P.farPositiveSuccessor b hab U hU row hr).positiveCount w₀ ≤
            M/P.farWeight b P.lam P.σ ε := by
        apply (le_div_iff₀ hw).mpr
        have he := hchildren _ _ (P.far_branch hwide hfar hb) _
          (P.energy_farPositiveSuccessor K L Ψ w₀ b hab U hU row hr)
        rw [← P.farWeight_eq_branchExponent _ _ _ _ hprofile] at he
        simpa only [mul_comm] using he
      have hmax := P.farCollisionMaximum_le_positive_successors b hab w₀
        (M/P.farWeight b P.lam P.σ ε) (hends P.X P.X_length) (hends P.Y P.Y_length)
      calc
        _ ≤ ENNReal.ofReal (P.farWeight b P.lam P.σ ε)*
            ENNReal.ofReal (M/P.farWeight b P.lam P.σ ε) := mul_le_mul' le_rfl hmax
        _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_mul hw.le,mul_div_cancel₀ _ hw.ne']
    have he := hrec.far P rfl rfl hN hfar hZ w₀ M hM hnear hcollisions
    linarith
  · obtain ⟨d,hd⟩ := PlanarFalconer.actual_direct_policy_witness P.policy hσ.le P.q_pos
      hceil hq hq10 hbase hwide (Nat.le_of_not_gt hfar)
    have hchild : ∀ row, ∀ hrow : row ∈
        (P.Q.descendant P.X).occupiedPaths P.ρ ((P.directGeometry d hd).p-P.a) ×ˢ
          (P.Q.descendant P.Y).occupiedPaths P.ρ ((P.directGeometry d hd).p-P.a),
        P.directWeight (P.directGeometry d hd).p P.lam P.σ ε *
          (P.child (P.directGeometry d hd).p (P.directGeometry d hd).ap row hrow).envelope K L Ψ ≤ M := by
      intro row hrow
      rw [P.directWeight_eq_branchExponent _ _ _ _ hprofile]
      exact hchildren _ _ (P.direct_branch hwide hd) _
        (P.energy_child K L Ψ w₀ (P.directGeometry d hd).p (P.directGeometry d hd).ap row hrow)
    have he := hrec.graph P rfl rfl rfl rfl hN hi (P.directGeometry d hd) M hM hchild
    linarith
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DimensionalBranchBounds
section
namespace OAI
namespace Falconer
open PlanarFalconer
public def DimensionalProfileLipschitz (d : ℕ) (A : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, ∀ j ≤ N, |A i-A j| ≤ (d:ℝ)*|(i:ℝ)-j|/(N:ℝ)
theorem profileExcess_dimensional_lipschitz {d N : ℕ} {Q : DyadicCube d}
    {ρ : MeasureTheory.Measure (Space d)} {profile : ℝ → ℝ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile) (hN : 0 < N) :
    DimensionalProfileLipschitz d (profileExcess (d := d) profile N) N := by
  intro i hi j hj
  exact profileExcess_lipschitz Q ρ hreg hN i j hi hj
theorem dimensional_potential_le_final_start {A : ℕ → ℝ} {d N a t f Q : ℕ}
    (hN : 0 < N) (hA : DimensionalProfileLipschitz d A N)
    (hQ : 0 < Q) (hw : a+Q ≤ t) (ht : t ≤ N) (haf : a ≤ f) (hft : f ≤ t) :
    potential A a t Q ≤ 2*A f+2*d*(Q:ℝ)/N := by
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb := potential_near_final A hQ hw haf hft (e := (d:ℝ)*(Q:ℝ)/N) ?_
  · simpa only [mul_div_assoc,mul_assoc] using hb
  intro j _ hjt hjf hfj
  have hd : |(j:ℝ)-f| ≤ (Q:ℝ) := by
    have hjR : (j:ℝ) ≤ (f:ℝ)+Q := by exact_mod_cast hjf
    have hfR : (f:ℝ) ≤ (j:ℝ)+Q := by exact_mod_cast hfj
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := (hA j (hjt.trans ht) f (hft.trans ht)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d)) hNR.le)
  have hh' := (le_abs_self (A j-A f)).trans hh
  linarith
theorem _root_.OAI.PlanarFalconer.PolicyBranch.dimensional_costs_le_final_start {d N q n : ℕ} {A : ℕ → ℝ} {sig : ℝ}
    (b : PolicyBranch A N q sig n) (hN : 0 < N) (hq : 0 < q)
    (hslack : sig*(N:ℝ) ≤ q) (hA : DimensionalProfileLipschitz d A N)
    (hinit : (b.state 0).start+10*q ≤ (b.state 0).finish) :
    ∑ j ∈ Finset.range n, branchCost A (b.state j) (b.label j) (b.state (j+1)) ≤
      2*A (b.state n).start+20*d*(q:ℝ)/N-potential A (b.state 0).start (b.state 0).finish (10*q) := by
  have hQ : 0 < 10*q := by omega
  have hfinal := BranchState.valid_depths (b.valid n le_rfl)
  by_cases hw : (b.state n).start+10*q ≤ (b.state n).finish
  · have hc := b.costs_le_potential hq hslack hw
    have hf := dimensional_potential_le_final_start hN hA hQ hw hfinal.2 (le_refl _) hfinal.1
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
    linear_combination hc+hf
  · cases n with
    | zero => exact (hw hinit).elim
    | succ n =>
      have hs := b.step n (by omega)
      have hn := hs.nested hq (b.valid n (by omega))
      have hp := hs.nonterminal
      have hpwide : (b.state n).start+10*q ≤ (b.state n).finish := by omega
      have hd := BranchState.valid_depths (b.valid n (by omega))
      have hc := (b.initialSegment n (by omega)).costs_le_potential hq hslack hpwide
      dsimp only [PlanarFalconer.PolicyBranch.initialSegment] at hc
      have hz := hs.short_cost_zero hq (b.valid n (by omega)) hslack (by omega)
      have hf := dimensional_potential_le_final_start hN hA hQ hpwide hd.2 hn.1 (hfinal.1.trans hn.2)
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hf
      rw [Finset.sum_range_succ,hz,add_zero]
      linear_combination hc+hf
theorem DimensionalProfileLipschitz.increment_le {d N i j : ℕ} {A : ℕ → ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hi : i ≤ N) (hj : j ≤ N) :
    |A i-A j| ≤ d := by
  apply (hA i hi j hj).trans
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply abs_le.mpr
  have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi
  have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr hj
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
theorem DimensionalProfileLipschitz.abs_le {d N i : ℕ} {A : ℕ → ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hzero : A 0 = 0) (hi : i ≤ N) :
    |A i| ≤ d := by
  simpa only [hzero,sub_zero] using hA.increment_le hN hi (Nat.zero_le N)
theorem DimensionalProfileLipschitz.minimum_cost_le {d N a t i : ℕ} {A : ℕ → ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N)
    (hat : a ≤ t) (ht : t ≤ N) (hi : i ≤ N) : A i-intervalMin A a t ≤ d := by
  obtain ⟨j,_,hjt,hmin⟩ := intervalMin_attained A hat
  rw [hmin]
  exact (le_abs_self _).trans (hA.increment_le hN hi (hjt.trans ht))
theorem _root_.OAI.PlanarFalconer.BranchStep.dimensional_cost_le {A : ℕ → ℝ} {d N q : ℕ} {sig : ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hq : 0 < q)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) : branchCost A s l u ≤ d := by
  have hn := h.nested hq hs
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  cases h <;> simp only [branchCost]
  · exact hA.minimum_cost_le hN hn.2 hsd.2 (hud.2.trans (le_refl _))
  · norm_num
  · exact hA.minimum_cost_le hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
  · norm_num
  · norm_num
  · exact hA.minimum_cost_le hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
theorem _root_.OAI.PlanarFalconer.BranchStep.dimensional_exponent_le {A : ℕ → ℝ} {d N q : ℕ} {lam sig eps : ℝ}
    (hA : DimensionalProfileLipschitz d A N) (hN : 0 < N) (hq : 0 < q)
    (hloss : 4000*(lam+sig) ≤ 1)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) :
    branchExponent A lam sig eps s l u ≤ 3*(d:ℝ)+1+eps := by
  have hc := h.dimensional_cost_le hA hN hq hs hu
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  have hi := abs_le.mp (hA.increment_le hN (hud.1.trans hud.2) (hsd.1.trans hsd.2))
  unfold branchExponent
  split_ifs <;> linarith
theorem _root_.OAI.PlanarFalconer.PolicyBranch.dimensional_ancestor_exponent_bound {A : ℕ → ℝ} {d N q n : ℕ} {lam sig eps : ℝ}
    (b : PolicyBranch A N q sig n) (hA : DimensionalProfileLipschitz d A N)
    (hN : 0 < N) (hq : 0 < q) (hloss : 4000*(lam+sig) ≤ 1) :
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) ≤
      (n:ℝ)*(3*(d:ℝ)+1+eps) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (3*(d:ℝ)+1+eps) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := Finset.mem_range.mp hj
      exact (b.step j hj).dimensional_exponent_le hA hN hq hloss (b.valid j hj.le)
        (b.valid (j+1) (by omega))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
theorem dimensional_source_branch_exponent {A : ℕ → ℝ} {d N n : ℕ} {lam sig kap eta : ℝ}
    (hN : 0 < N) (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (heta : 0 < eta) (hceil : ⌈10*sig*(N:ℝ)⌉₊ < sourcePolicyBlock N kap)
    (hslack : sig*(N:ℝ) ≤ sourcePolicyBlock N kap)
    (hqratio : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap)
    (hA : DimensionalProfileLipschitz d A N)
    (b : PolicyBranch A N (sourcePolicyBlock N kap) sig n)
    (hinit : (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish) :
    let eps := eta/(2*(1+20/kap+1/sig))
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) +
      (200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta := by
  dsimp only
  have hq := sourcePolicyBlock_pos hN hkap
  have hc := b.dimensional_costs_le_final_start hN hq hslack hA hinit
  have hb := source_branch_count_bounds hN hsig hkap hkap1 hceil b
  let D : ℝ := 1+20/kap+1/sig
  have hD : 0 < D := by dsimp [D]; positivity
  have heps : 0 ≤ eta/(2*D) := by positivity
  have htime : (n:ℝ)*(eta/(2*D)) ≤ eta/2 := by
    have hn : (n:ℝ) ≤ D := by dsimp [D]; linarith [hb.2.2]
    calc
      _ ≤ D*(eta/(2*D)) := mul_le_mul_of_nonneg_right hn heps
      _ = eta/2 := by field_simp
  have hloss : (branchNonlowCount b.label n:ℝ)*(4000*(lam+sig)) ≤ 80000*(lam+sig)/kap := by
    calc
      _ ≤ (20/kap)*(4000*(lam+sig)) := mul_le_mul_of_nonneg_right hb.1 (by positivity)
      _ = _ := by ring
  have hlamK : lam ≤ (lam+sig)/kap := by
    apply (le_div_iff₀ hkap).mpr
    have hh := mul_le_mul_of_nonneg_left hkap1 hlam
    linarith
  have hbudget : 0 ≤ (lam+sig)/kap := by positivity
  have hqrd := mul_le_mul_of_nonneg_left hqratio (Nat.cast_nonneg (α := ℝ) d)
  rw [branch_exponent_sum]
  dsimp only [D] at htime
  simp only [mul_div_assoc] at hc hloss ⊢
  nlinarith
theorem uniform_dimensional_source_branch_exponent {d : ℕ} {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      (∑ j ∈ Finset.range n, branchExponent A lam sig (eta/(2*(1+20/kap+1/sig)))
        (b.state j) (b.label j) (b.state (j+1))) +
        (200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta := by
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_source_ceiling_slack hsig hgap
  obtain ⟨N₂,hN₂⟩ := exists_nat_gt (1/kap)
  refine ⟨max N₁ N₂,by omega,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := by omega
  have hNR : (0:ℝ) < N := Nat.cast_pos.mpr hNp
  have hkn : 1 < kap*(N:ℝ) := by
    have hh := (div_lt_iff₀ hkap).mp (hN₂.trans_le (Nat.cast_le.mpr (show N₂ ≤ N by omega)))
    linarith
  have hq : (sourcePolicyBlock N kap:ℝ) < kap*N+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hkap.le hNR.le)
  have hqr : (sourcePolicyBlock N kap:ℝ)/(N:ℝ) ≤ 2*kap :=
    (div_le_iff₀ hNR).mpr (by linarith)
  exact dimensional_source_branch_exponent hNp hlam hsig hkap hkap1 heta
    (h₁ N (by omega)).1 (h₁ N (by omega)).2.2 hqr hA b hi
theorem dimensional_source_error_exponent {d : ℕ} {sig kap T eps n : ℝ}
    (hn : 0 ≤ n)
    (hdepth : n ≤ 20/kap+1/sig) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    -T+n*(3*(d:ℝ)+1+eps) < -10 := by
  have hstep : n*(3*(d:ℝ)+1+eps) ≤ n*(3*(d:ℝ)+2) := by nlinarith
  have hbound := mul_le_mul_of_nonneg_right hdepth
    (show 0 ≤ 3*(d:ℝ)+2 by positivity)
  linarith
theorem dimensional_uniform_source_error_branch {d : ℕ} {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      ((2:ℝ)^N)^(-T+(∑ j ∈ Finset.range n,
        branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1)))) ≤
      ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_branch_depth hsig hkap hkap1 hgap
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := hN₀.trans_le hN
  have hc := b.dimensional_ancestor_exponent_bound (eps := eps) hA hNp (sourcePolicyBlock_pos hNp hkap) hloss
  have hd := (h₀ N hN A n b hi).2.2.1
  have he := dimensional_source_error_exponent (Nat.cast_nonneg n) hd heps hT
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  linarith
theorem dimensional_uniform_source_weighted_terminal {d : ℕ} {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      b.weight lam (eta/(2*(1+20/kap+1/sig))) *
        ((2:ℝ)^N)^(200*d*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      ((2:ℝ)^N)^(2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*d*kap+10^6*(lam+sig)/kap+eta) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_dimensional_source_branch_exponent hlam hsig hkap hkap1 hgap heta
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (h₀ N hN A hA n b hi)
theorem dimensional_uniform_source_weighted_error {d : ℕ} {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : (20/kap+1/sig)*(3*(d:ℝ)+2)+10 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DimensionalProfileLipschitz d A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      b.weight lam eps*((2:ℝ)^N)^(-T) ≤ ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := dimensional_uniform_source_error_branch hsig hkap hkap1 hgap hloss heps hT
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N),add_comm]
  exact h₀ N hN A hA n b hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyTerminal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem eventual_policy_angular_terminal (m K : ℕ) {ε W : ℝ}
    (hε : 0 < ε) (hW : 0 ≤ W) (Ψ : ℝ → ℝ)
    (hΨW : ∀ u, Ψ u ≤ W) (hsupp : ∀ u, 4 < u → Ψ u = 0) :
    ∃ N₀ : ℕ, ∀ (P : PolicyJetData m) (L : ℕ), N₀ ≤ P.N →
      P.a ≤ P.N → P.t ≤ P.a+100*P.q → 1 ≤ P.Z →
      P.envelope K L Ψ ≤
        ((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam+ε) := by
  let C : ℝ := 4*W*((descriptorJetBound (m+3) K)^K)^4*
    (sphereMeasure (m+3)).real univ^2
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hε C
  refine ⟨N₀,?_⟩
  intro P L hN ha ht hZ
  have hz : P.Z⁻¹ ≤ 1 := (inv_le_one₀ P.Z_pos).mpr hZ
  have hJ : 0 ≤ (descriptorJetBound (m+3) K)^K :=
    pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) K
  have hpower : ((descriptorJetBound (m+3) K)^K*P.Z⁻¹)^4 ≤
      ((descriptorJetBound (m+3) K)^K)^4 := by
    apply pow_le_pow_left₀ (mul_nonneg hJ (inv_nonneg.mpr P.Z_pos.le))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hJ
  have hcost : 4*W*((descriptorJetBound (m+3) K)^K*P.Z⁻¹)^4*
      (sphereMeasure (m+3)).real univ^2 ≤ C := by
    dsimp [C]
    gcongr
  have htR : (P.t:ℝ) ≤ (P.a:ℝ)+100*P.q := by exact_mod_cast ht
  have hterm := profile_jetState_terminal (K := K) (L := L) (D := 1) P.list
    P.Q P.ρ P.regular P.N_pos P.σ P.J P.i P.masks P.separated P.Z_pos ha
    P.X P.Y P.X_length P.Y_length (P.t:ℝ) htR Ψ hW hΨW hsupp
  apply hterm.trans
  calc
    _ ≤ C*((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ ≤ ((2:ℝ)^P.N)^ε*
        ((2:ℝ)^P.N)^(100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam) :=
      mul_le_mul_of_nonneg_right (hN₀ P.N hN) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyEnergyInduction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (BranchState BranchStep branchExponent)
theorem PolicyEnergy.recursion_step {m K L N₀ : ℕ} {ε T : ℝ} {Ψ : ℝ → ℝ}
    (w₀ : Sphere (m+3)) (Γ : PolicyContext m)
    (hrec : PolicyRecursionBounds m K L Γ.J Γ.lam Γ.σ ε T Γ.Z N₀ Ψ)
    (hN : N₀ ≤ Γ.N) (hσ : 0 < Γ.σ) (hZ : 1 ≤ Γ.Z)
    (hprofile : Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N)
    (hcover : ∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Γ.masks b,
      dist w c ≤ descriptorMaskRadius Γ.N Γ.σ b/2)
    (hq : Γ.σ*(Γ.N:ℝ) ≤ Γ.q)
    (hceil : ⌈10*Γ.σ*(Γ.N:ℝ)⌉₊ < Γ.q) (hq10 : 10*Γ.σ*(Γ.N:ℝ) ≤ Γ.q)
    (s : BranchState) (hs : s.Valid Γ.N Γ.σ) (hi : s.index+1 ≤ Γ.J)
    (hwide : s.start+100*Γ.q < s.finish) (M : ℝ) (hM : 0 ≤ M)
    (hfloor : ((2:ℝ)^Γ.N)^(4*(((m+3:ℕ):ℝ)+1)*Γ.lam+ε) ≤ M)
    (hchildren : ∀ u l, BranchStep Γ.policy Γ.N Γ.q Γ.σ s l u →
      ∀ x, PolicyEnergy K L Ψ w₀ Γ u x →
        ((2:ℝ)^Γ.N)^(branchExponent Γ.policy
          (dimensionalBranchReserve (m+3) Γ.lam Γ.σ) Γ.σ ε s l u)*x ≤ M)
    (x : ℝ) (hx : PolicyEnergy K L Ψ w₀ Γ s x) :
    x ≤ 3*M+((2:ℝ)^Γ.N)^(-T) := by
  cases hx with
  | positive P hleft hright hlo hhi =>
    exact P.positive_energy_step w₀ hrec hN hi hprofile hleft hright hwide hq
      (fun b _ => hcover b) hlo hhi M hM hfloor hchildren
  | angular P =>
    exact P.angular_energy_step w₀ hrec hN hi hσ hZ hprofile hs.2.2.2.2
      hwide hq hceil hq10 M hM hchildren
theorem eventual_policyEnergy_terminal (m K : ℕ) {ε W : ℝ}
    (hε : 0 < ε) (hW : 0 ≤ W) (Ψ : ℝ → ℝ)
    (hΨW : ∀ u, Ψ u ≤ W) (hsupp : ∀ u, 4 < u → Ψ u = 0) :
    ∃ N₀ : ℕ, ∀ (Γ : PolicyContext m) (L : ℕ), N₀ ≤ Γ.N → 1 ≤ Γ.Z →
      ∀ (w₀ : Sphere (m+3)) (s : BranchState), s.Valid Γ.N Γ.σ →
      s.finish ≤ s.start+100*Γ.q → ∀ x, PolicyEnergy K L Ψ w₀ Γ s x →
      x ≤ ((2:ℝ)^Γ.N)^(100*((m+3:ℕ):ℝ)*Γ.q/Γ.N+4*(((m+3:ℕ):ℝ)+1)*Γ.lam+ε) := by
  obtain ⟨N₀,hterm⟩ := eventual_policy_angular_terminal m K hε hW Ψ hΨW hsupp
  refine ⟨N₀,?_⟩
  intro Γ L hN hZ w₀ s hs hw x hx
  cases hx with
  | positive P hleft hright hlo hhi =>
    let := P.regular.probability
    have hp := positiveCollisionCount_terminal w₀ P.Q P.ρ P.regular P.N_pos P.policy
      P.σ P.J P.i P.q (hs.1.trans hs.2) hs.1 hw P.X P.Y P.X_length P.Y_length
    have hpr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    rw [ENNReal.toReal_ofReal (by positivity)] at hpr
    apply hpr.trans
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    change 100*(P.q:ℝ)/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam ≤
      100*((m+3:ℕ):ℝ)*P.q/P.N+4*(((m+3:ℕ):ℝ)+1)*P.lam+ε
    have hd : (1:ℝ) ≤ (m+3:ℕ) := by exact_mod_cast (show 1 ≤ m+3 by omega)
    have hm : (100:ℝ)*P.q/P.N ≤ 100*((m+3:ℕ):ℝ)*P.q/P.N := by
      calc
        _ = 100*1*(P.q:ℝ)/P.N := by ring
        _ ≤ _ := by gcongr
    linarith
  | angular P =>
    exact hterm P L hN ((hs.2.1.trans hs.2.2.1).trans hs.2.2.2.1) hw hZ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyWeightedRecursion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (BranchState PolicyBranch sourcePolicyBlock sourceSmoothingLevels)
theorem PolicyEnergy.profile_lipschitz {m K L : ℕ} {Ψ : ℝ → ℝ}
    {w₀ : Sphere (m+3)} {Γ : PolicyContext m} {s : BranchState} {x : ℝ}
    (hx : PolicyEnergy K L Ψ w₀ Γ s x)
    (hprofile : Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N) :
    DimensionalProfileLipschitz (m+3) Γ.policy Γ.N := by
  cases hx with
  | positive P _ _ _ _ =>
    change DimensionalProfileLipschitz (m+3) P.policy P.N
    change P.policy = profileExcess (d := m+3) P.profile P.N at hprofile
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
  | angular P =>
    change DimensionalProfileLipschitz (m+3) P.policy P.N
    change P.policy = profileExcess (d := m+3) P.profile P.N at hprofile
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
theorem exists_policy_weighted_recursion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ (Γ : PolicyContext m), Γ.lam = lam → Γ.σ = σ →
      Γ.J = sourceSmoothingLevels σ κ → Γ.q = sourcePolicyBlock Γ.N κ → Γ.Z = Z →
      N₀ ≤ Γ.N → Γ.policy = profileExcess (d := m+3) Γ.profile Γ.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Γ.masks b,
        dist w c ≤ descriptorMaskRadius Γ.N Γ.σ b/2) →
      ∀ (w₀ : Sphere (m+3)) (root : BranchState), root.Valid Γ.N σ → root.index = 0 →
      root.start+100*sourcePolicyBlock Γ.N κ < root.finish →
      ∀ x, PolicyEnergy K L Ψ w₀ Γ root x →
      x ≤ 4^(sourceSmoothingLevels σ κ+1)*
        (((2:ℝ)^Γ.N)^(2*Γ.policy root.start-
          PlanarFalconer.potential Γ.policy root.start root.finish (10*sourcePolicyBlock Γ.N κ)+
          500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) lam σ+σ)/κ+η)+
          ((2:ℝ)^Γ.N)^(-10:ℝ)) := by
  let ε := η/(2*(1+20/κ+1/σ))
  let reserve := dimensionalBranchReserve (m+3) lam σ
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ η/2 := by
    dsimp [ε]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)).mpr
    have hh : 0 ≤ 20/κ+1/σ := by positivity
    nlinarith
  have hε1 : ε ≤ 1 := by linarith
  have hreserve : 0 ≤ reserve := dimensionalBranchReserve_nonneg (m+3) hlam hσ.le
  have hσ1 : σ ≤ 1 := by linarith
  have hTp : 0 ≤ T := by
    have hh : 0 < (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2) := by positivity
    linarith
  have hJ : 0 < sourceSmoothingLevels σ κ := by
    have hh := PlanarFalconer.source_smoothing_reserve hσ hκ
    have hh' : 0 < 1+20/κ+1/σ := by positivity
    exact_mod_cast (lt_trans hh' hh)
  obtain ⟨K,L,Z,Nr,hminJet,hZ,hrec⟩ := exists_policy_recursion_bounds hgnomonic hquadratic m
    hlam hσ hσ1 hε hTp hJ φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  obtain ⟨Nt,hterm⟩ := eventual_policyEnergy_terminal m K (half_pos hη) hV Ψ hΨV
    (fun u hu => by by_contra hn; exact (not_lt_of_ge (hsupp u hn).2.le) hu)
  obtain ⟨Nw,_,hweight⟩ := dimensional_uniform_source_weighted_terminal
    (d := m+3) hreserve hσ hκ hκ1 hgap hη
  obtain ⟨Ne,_,herror⟩ := dimensional_uniform_source_weighted_error
    (d := m+3) hσ hκ hκ1 hgap hloss hε1 hT
  obtain ⟨Nv,_,hvalid⟩ := PlanarFalconer.uniform_branch_successor_validity hσ hκ hgap
  obtain ⟨Nd,_,hdepth⟩ := PlanarFalconer.uniform_source_branch_depth hσ hκ hκ1 hgap
  obtain ⟨Ns,_,hslack⟩ := PlanarFalconer.uniform_source_ceiling_slack hσ hgap
  let N₀ := Nr+Nt+Nw+Ne+Nv+Nd+Ns+1
  refine ⟨K,L,Z,N₀,hminJet,hZ,by dsimp [N₀]; omega,?_⟩
  intro Γ hLam hσΓ hJG hqΓ hZΓ hN hprofile hcover w₀ root hroot hindex hwide x hx
  have hNr : Nr ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNt : Nt ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNw : Nw ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNe : Ne ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNv : Nv ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNd : Nd ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNs : Ns ≤ Γ.N := by dsimp [N₀] at hN; omega
  have hNp : 0 < Γ.N := by dsimp [N₀] at hN; omega
  have hA := hx.profile_lipschitz hprofile
  let R : ℝ := (2:ℝ)^Γ.N
  let terminal : ℝ := R^(200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N+12*reserve+η/2)
  let floor : ℝ := R^(4*(((m+3:ℕ):ℝ)+1)*lam+ε)
  let B : ℝ := R^(2*Γ.policy root.start-
    PlanarFalconer.potential Γ.policy root.start root.finish (10*sourcePolicyBlock Γ.N κ)+
    500*((m+3:ℕ):ℝ)*κ+10^6*(reserve+σ)/κ+η)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hpaid : 4*(((m+3:ℕ):ℝ)+1)*lam ≤ 12*reserve := by
    dsimp [reserve,dimensionalBranchReserve]
    nlinarith [mul_nonneg (show 0 ≤ ((m+3:ℕ):ℝ)+1 by positivity) hlam,
      mul_nonneg (show 0 ≤ ((m+3:ℕ):ℝ)+1 by positivity) hσ.le]
  have hfloorTerminal : floor ≤ terminal := by
    apply Real.rpow_le_rpow_of_exponent_le hR
    have hh : 0 ≤ 200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N := by positivity
    linarith
  have hrecΓ : PolicyRecursionBounds m K L Γ.J Γ.lam Γ.σ ε T Γ.Z Nr Ψ := by
    simpa only [hLam,hσΓ,hJG,hZΓ] using hrec
  have hind := PlanarFalconer.weighted_branch_energy_induction Γ.policy Γ.N
    (sourcePolicyBlock Γ.N κ) (sourceSmoothingLevels σ κ) σ reserve ε 3 terminal floor
    (R^(-T)) B (R^(-10:ℝ)) root (PolicyEnergy K L Ψ w₀ Γ)
    hNp (PlanarFalconer.sourcePolicyBlock_pos hNp hκ) hσ (by norm_num)
    (by dsimp [B]; positivity) (by positivity)
    (fun s u l hs hstep => (hvalid Γ.N hNv Γ.policy s u l hs hstep).1)
    (by
      intro n b hb
      have hi : (b.state 0).index = 0 := by rw [hb]; exact hindex
      have hn := (hdepth Γ.N hNd Γ.policy n b hi).2.2.1
      have hh := PlanarFalconer.source_smoothing_reserve hσ hκ
      have hn' : (n:ℝ) < sourceSmoothingLevels σ κ := by linarith
      exact (Nat.cast_lt.mp hn').le)
    (by
      intro s hs hstop y hy
      have hsΓ : s.Valid Γ.N Γ.σ := by simpa only [hσΓ] using hs
      have hstopΓ : s.finish ≤ s.start+100*Γ.q := by simpa only [hqΓ] using hstop
      have ht := hterm Γ L hNt (by simpa only [hZΓ] using hZ) w₀ s hsΓ hstopΓ y hy
      apply ht.trans
      apply Real.rpow_le_rpow_of_exponent_le hR
      rw [hLam,hqΓ]
      change 100*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N+
        4*(((m+3:ℕ):ℝ)+1)*lam+η/2 ≤ _
      have hw : 100*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N ≤
          200*((m+3:ℕ):ℝ)*(sourcePolicyBlock Γ.N κ:ℝ)/Γ.N := by
        gcongr
        norm_num
      exact add_le_add_left (add_le_add hw hpaid) (η/2))
    (by
      intro s hs hreached hw M hM hfloor hchildren y hy
      obtain ⟨n,b,hb,hsb⟩ := hreached
      have hi : (b.state 0).index = 0 := by rw [hb]; exact hindex
      have hsi := ((hdepth Γ.N hNd Γ.policy n b hi).2.2.2 n le_rfl).2
      rw [hsb] at hsi
      apply PolicyEnergy.recursion_step w₀ Γ hrecΓ hNr
        (by simpa only [hσΓ] using hσ) (by simpa only [hZΓ] using hZ) hprofile hcover
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).2.2)
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).1)
        (by simpa only [hσΓ,hqΓ] using (hslack Γ.N hNs).2.1)
        s (by simpa only [hσΓ] using hs) (by simpa only [hJG] using hsi.le)
        (by simpa only [hqΓ] using hw) M hM
        (by simpa only [floor,R,hLam] using hfloor) ?_ y hy
      intro u l hstep z hz
      have hstep' : PlanarFalconer.BranchStep Γ.policy Γ.N (sourcePolicyBlock Γ.N κ) σ s l u := by
        simpa only [hσΓ,hqΓ] using hstep
      simpa only [hσΓ,hLam,reserve,R] using hchildren u l hstep' z hz)
    (by
      intro n b hb
      have hw := hweight Γ.N hNw Γ.policy hA n b (by rw [hb]; omega)
      simpa only [hb,ε,terminal,B,R] using hw)
    (by
      intro n b hb
      apply (mul_le_mul_of_nonneg_left hfloorTerminal (b.weight_pos reserve ε).le).trans
      have hw := hweight Γ.N hNw Γ.policy hA n b (by rw [hb]; omega)
      simpa only [hb,ε,terminal,B,R] using hw)
    (by
      intro n b hb
      apply herror Γ.N hNe Γ.policy hA n b
      rw [hb]
      exact hindex)
  let b₀ : PolicyBranch Γ.policy Γ.N (sourcePolicyBlock Γ.N κ) σ 0 :=
    ⟨fun _ => root,fun _ => .low,fun _ _ => hroot,by omega⟩
  have hb := hind 0 b₀ rfl x hx
  simpa only [PolicyBranch.weight_zero,one_mul,Nat.sub_zero,B,R,reserve,
    show (3:ℝ)+1 = 4 by norm_num] using hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyRootDecay
section
namespace OAI
namespace Falconer
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyRootApplication
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def PolicyJetData.rootBound {m : ℕ} (P : PolicyJetData m) (σ κ η : ℝ) : ℝ :=
  4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(2*P.policy P.a-
      PlanarFalconer.potential P.policy P.a P.t (10*sourcePolicyBlock P.N κ)+
      500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η)+
      ((2:ℝ)^P.N)^(-10:ℝ))
theorem exists_policy_root_bounds
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ → P.Z = Z →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      P.a+100*P.q < P.t → ∀ w₀ : Sphere (m+3),
      (P.a₀ = P.a → P.t₀ = P.t →
        125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
          ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
          2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
        P.positiveCount w₀ ≤ P.rootBound σ κ η) ∧
      ((P.t₀:ℝ) ≤ P.t+P.σ*P.N → P.envelope K L Ψ ≤ P.rootBound σ κ η) := by
  obtain ⟨K,L,Z,N₀,hminJet,hZ,hN₀,hbound⟩ := exists_policy_weighted_recursion
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hminJet,hZ,hN₀,?_⟩
  intro P hLam hσP hJ hq hZP hN hi hprofile hcover hwide w₀
  have hwide' : P.a+100*sourcePolicyBlock P.N κ < P.t := by simpa only [hq] using hwide
  constructor
  · intro hleft hright hlo hhi
    have hs := P.positiveBranchState_valid (by omega : P.a ≤ P.t)
    have hb := hbound P.context hLam hσP hJ hq hZP hN hprofile hcover w₀
      P.positiveBranchState (by simpa only [PolicyJetData.context,hσP] using hs) hi hwide'
      (P.positiveCount w₀) (.positive P hleft hright hlo hhi)
    simpa only [PolicyJetData.rootBound,PolicyJetData.context,
      PolicyJetData.positiveBranchState,PlanarFalconer.BranchState.start,
      PlanarFalconer.BranchState.finish,hLam] using hb
  · intro hbase
    have hs := P.branchState_valid (by omega : P.a ≤ P.t) hbase
    have hb := hbound P.context hLam hσP hJ hq hZP hN hprofile hcover w₀
      P.branchState (by simpa only [PolicyJetData.context,hσP] using hs) hi hwide'
      (P.envelope K L Ψ) (.angular P)
    simpa only [PolicyJetData.rootBound,PolicyJetData.context,
      PolicyJetData.branchState,PlanarFalconer.BranchState.start,
      PlanarFalconer.BranchState.finish,hLam] using hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedSpatialFactors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem endpointTransform_const_mul (μ : Measure (Space d)) (M : ℝ)
    (b : Space d → Sphere d → ℂ) (c : ℂ) (r : ℝ) (w : Sphere d) :
    endpointTransform μ M (fun x w => c*b x w) r w =
      c*endpointTransform μ M b r w := by
  unfold endpointTransform
  have he : (fun x => Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) x : ℂ))*
      (c*b x w)) = fun x => c*(Complex.exp
        (Complex.I*(r : ℂ)*(inner ℝ (w : Space d) x : ℂ))*b x w) := by
    funext x
    ring
  rw [he,integral_const_mul,mul_smul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetNormalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem value_renormalize {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    {A B : ℝ} (hB : B ≠ 0) :
    f.value Q ρ m N σ J i S A =
      fun x w => ((B/A : ℝ) : ℂ)*f.value Q ρ m N σ J i S B x w := by
  funext x w
  unfold value multiplier
  simp only [Complex.ofReal_div,Complex.ofReal_inv]
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  field_simp
end DescriptorJetSymbol
theorem jetStateEnvelope_renormalize {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ≤
      (B/A)^4*jetStateEnvelope n K L D F G Q ρ m N σ J i S B μ ν M P a v Ψ := by
  have hratio : 0 ≤ B/A := div_nonneg hB.le hA.le
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*B⁻¹ := by
    have := descriptorJetBound_one_le (n+2) K
    positivity
  have henv : 0 ≤ jetStateEnvelope n K L D F G Q ρ m N σ J i S B μ ν M P a v Ψ :=
    le_csSup (jetStateValues_bddAbove Q ρ m N σ J i S hF hG hB μ ν hM hP a v Ψ) (Or.inl rfl)
  apply csSup_le (show (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl | ⟨f,g,rfl⟩
  · exact mul_nonneg (pow_nonneg hratio _) henv
  · have hf := f.value_renormalize Q ρ m N σ J i S (A := A) hB.ne'
    have hg := g.value_renormalize Q ρ m N σ J i S (A := A) hB.ne'
    have h := independentAngularEnergy_endpoint_remove_factors μ ν hM hP
      (f.value Q ρ m N σ J i S B) (g.value Q ρ m N σ J i S B)
      (f.value_measurable Q ρ m N σ J i S B) (g.value_measurable Q ρ m N σ J i S B)
      hbound hbound (f.value_norm_le Q ρ m N σ J i S hF hB)
      (g.value_norm_le Q ρ m N σ J i S hG hB)
      (fun _ => ((B/A : ℝ) : ℂ)) (fun _ => ((B/A : ℝ) : ℂ))
      measurable_const measurable_const hratio hratio
      (fun _ => by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hratio,le_refl])
      (fun _ => by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hratio,le_refl]) a v Ψ
    have hpow : (B/A)^2*(B/A)^2 = (B/A)^4 := by ring
    rw [hpow] at h
    have he : jetStateEnergy Q ρ m N σ J i S A μ ν M P a v Ψ f g ≤
        (B/A)^4*jetStateEnergy Q ρ m N σ J i S B μ ν M P a v Ψ f g := by
      unfold jetStateEnergy
      rw [hf,hg]
      simpa only [endpointTransform_const_mul] using h
    exact he.trans (mul_le_mul_of_nonneg_left
      (jetStateEnergy_le_envelope Q ρ m N σ J i S hF hG hB μ ν hM hP a v Ψ f g)
      (pow_nonneg hratio _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FlexibleAngularRoot
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
public def withNormalization (P : PolicyJetData m) (Z : ℝ) (hZ : 0 < Z) : PolicyJetData m :=
  { P with Z := Z, Z_pos := hZ }
end PolicyJetData
theorem exists_flexible_angular_root
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ k l : ℕ, k ≤ K → L ≤ l →
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      P.a+100*P.q < P.t → (P.t₀:ℝ) ≤ P.t+P.σ*P.N →
      P.envelope k l Ψ ≤ (Z/P.Z)^4*P.rootBound σ κ η := by
  obtain ⟨K,L,Z,N₀,hK,hZ,hN₀,hroot⟩ := exists_policy_root_bounds
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hK,hZ,hN₀,?_⟩
  intro k l hk hl P hLam hσP hJ hq hN hi hprofile hcover hwide hbase
  let P' := P.withNormalization Z (zero_lt_one.trans_le hZ)
  have hroot' : P'.envelope K L Ψ ≤ P.rootBound σ κ η :=
    (hroot P' hLam hσP hJ hq rfl hN hi hprofile hcover hwide
      (gnomonicChart (0 : Space (m+2)))).2 hbase
  let := P.regular.probability
  let := P'.regular.probability
  let := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hV hΨV
    (fun u hu => by by_contra hn; exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  have hmass : 0 < profileModelMass P.profile P.N P.a := by unfold profileModelMass; positivity
  have hnorm : P.envelope k l Ψ ≤ (Z/P.Z)^4*P'.envelope k l Ψ :=
    jetStateEnvelope_renormalize P.Q P.ρ (fun u => P.profile (u/P.N))
      P.N P.σ P.J P.i P.masks P.separated P.separated P.Z_pos P'.Z_pos
      _ _ hmass hmass P.a P.t Ψ
  have hbudget : P'.envelope k l Ψ ≤ P'.envelope K L Ψ :=
    jetStateEnvelope_budget_mono hk hl (by norm_num) le_rfl
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks
      P.separated P.separated P'.Z_pos _ _ hmass hmass P.a P.t Ψ
  exact hnorm.trans (mul_le_mul_of_nonneg_left (hbudget.trans hroot') (by positivity))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem independentAngularEnergy_sq_le_self {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hUC : ∀ z, ‖U z‖ ≤ C) (hVD : ∀ z, ‖V z‖ ≤ D) :
    (independentAngularEnergy a v Ψ U V)^2 ≤
      independentAngularEnergy a v Ψ U U * independentAngularEnergy a v Ψ V V := by
  have hUU := independentAngularIntegrand_integrable v Ψ U U hU hU hC hC hUC hUC
  have hVV := independentAngularIntegrand_integrable v Ψ V V hV hV hD hD hVD hVD
  have hUV := independentAngularIntegrand_integrable v Ψ U V hU hV hC hD hUC hVD
  have h := real_integral_product_sq_le (PlanarFalconer.sourceAngularShellMeasure v Ψ)
    (sphereMoment U) (sphereMoment V) (by simpa only [pow_two] using hUU)
    (by simpa only [pow_two] using hVV) hUV
  unfold independentAngularEnergy
  calc
    _ = ((2:ℝ)^((d:ℝ)*(v-a)))^2 *
        (∫ r, sphereMoment U r * sphereMoment V r
          ∂PlanarFalconer.sourceAngularShellMeasure v Ψ)^2 := mul_pow _ _ _
    _ ≤ ((2:ℝ)^((d:ℝ)*(v-a)))^2 *
        ((∫ r, (sphereMoment U r)^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) *
          (∫ r, (sphereMoment V r)^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by simp only [pow_two]; ring
 theorem independentAngularEnergy_le_self_sqrt {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hUC : ∀ z, ‖U z‖ ≤ C) (hVD : ∀ z, ‖V z‖ ≤ D) :
    independentAngularEnergy a v Ψ U V ≤
      Real.sqrt (independentAngularEnergy a v Ψ U U) *
        Real.sqrt (independentAngularEnergy a v Ψ V V) := by
  simpa only [Real.sqrt_mul (independentAngularEnergy_nonneg a v Ψ U U)] using
    Real.le_sqrt_of_sq_le (independentAngularEnergy_sq_le_self a v Ψ U V hU hV hC hD hUC hVD)
 theorem angularEnvelope_two_profile {n : ℕ}
    (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (GoodLeft GoodRight : Set (Space (n+2) × Sphere (n+2))) :
    angularEnvelope μ ν M P k D a v Ψ GoodLeft GoodRight ≤
      Real.sqrt (angularEnvelope μ μ M M k D a v Ψ GoodLeft GoodLeft) *
        Real.sqrt (angularEnvelope ν ν P P k D a v Ψ GoodRight GoodRight) := by
  apply csSup_le (angularEnergyValues_nonempty μ ν M P k D a v Ψ GoodLeft GoodRight)
  intro H hH
  rcases hH with rfl | ⟨b,c,hb,hc,rfl⟩
  · positivity
  let U := fun z : ℝ × Sphere (n+2) => endpointTransform μ M b z.1 z.2
  let V := fun z : ℝ × Sphere (n+2) => endpointTransform ν P c z.1 z.2
  have hU : Measurable U := measurable_endpointTransform μ M b hb.1.measurable
  have hV : Measurable V := measurable_endpointTransform ν P c hc.1.measurable
  have hUC (z : ℝ × Sphere (n+2)) : ‖U z‖ ≤ μ.real univ/M := by
    simpa only [one_mul] using endpointTransform_norm_le μ hM b hb.1.bound z.1 z.2
  have hVD (z : ℝ × Sphere (n+2)) : ‖V z‖ ≤ ν.real univ/P := by
    simpa only [one_mul] using endpointTransform_norm_le ν hP c hc.1.bound z.1 z.2
  have hu := admissible_energy_le_angularEnvelope μ μ hM hM k D a v Ψ GoodLeft GoodLeft b b hb hb
  have hv := admissible_energy_le_angularEnvelope ν ν hP hP k D a v Ψ GoodRight GoodRight c c hc hc
  exact (independentAngularEnergy_le_self_sqrt a v Ψ U V hU hV
    (div_nonneg measureReal_nonneg hM.le) (div_nonneg measureReal_nonneg hP.le) hUC hVD).trans
      (mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TwoPolicyEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m K L : ℕ}
public def diagonal (P : PolicyJetData m) (X : List (Fin (m+3) → Bool))
    (hX : X.length = P.a) : PolicyJetData m :=
  { P with X := X, Y := X, X_length := hX, Y_length := hX }
public noncomputable def endpoint (P : PolicyJetData m)
    (X : List (Fin (m+3) → Bool)) (f : DescriptorJetSymbol (m+1) K L P.list 1)
    (z : ℝ × Sphere (m+3)) : ℂ :=
  endpointTransform (P.ρ.restrict (P.Q.descendant X).carrier)
    (profileModelMass P.profile P.N P.a)
    (f.value P.Q P.ρ (fun t => P.profile (t/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2
public noncomputable def endpointBound (P : PolicyJetData m) (K : ℕ)
    (X : List (Fin (m+3) → Bool)) : ℝ :=
  ((descriptorJetBound (m+3) K)^K*P.Z⁻¹)*
    (P.ρ.restrict (P.Q.descendant X).carrier).real univ /
    profileModelMass P.profile P.N P.a
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FlexibleGraphChild
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def rootBoundAt (P : PolicyJetData m) (c : ℕ) (σ κ η : ℝ) : ℝ :=
  4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(2*P.policy c-
      PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
      500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η)+
      ((2:ℝ)^P.N)^(-10:ℝ))
end PolicyJetData
theorem exists_flexible_graph_child
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ k l : ℕ, k ≤ K → L ≤ l →
      ∀ P : PolicyJetData m, P.lam = lam → P.σ = σ →
      P.J = sourceSmoothingLevels σ κ → P.q = sourcePolicyBlock P.N κ →
      N₀ ≤ P.N → P.i = 0 → P.policy = profileExcess (d := m+3) P.profile P.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (P.t₀:ℝ) ≤ P.t+P.σ*P.N →
      ∀ c : ℕ, P.a ≤ c → c+100*P.q < P.t →
      P.graphChild k l c Ψ ≤ (Z/P.Z)^4*P.rootBoundAt c σ κ η := by
  obtain ⟨K,L,Z,N₀,hK,hZ,hN₀,hroot⟩ := exists_flexible_angular_root
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  refine ⟨K,L,Z,N₀,hK,hZ,hN₀,?_⟩
  intro k l hk hl P hLam hσP hJ hq hN hi hprofile hcover hbase c hac hwide
  apply P.graphChild_le k l c hac Ψ (by unfold PolicyJetData.rootBoundAt; positivity)
  intro row hrow
  have hb := hroot k l hk hl (P.child c hac row hrow)
    hLam hσP hJ hq hN hi hprofile hcover hwide hbase
  exact hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterDescriptors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
open scoped Classical
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerList (P : PolicyJetData m) (c : ℕ) : Finset PolicyDescriptor :=
  insert (.parallel 0 c) P.list
public noncomputable def outerLongest (P : PolicyJetData m) (c : ℕ) : ℕ :=
  (P.outerList c).sup descriptorLength
theorem outerList_card (P : PolicyJetData m) (c : ℕ) :
    (P.outerList c).card ≤ (P.N+1)^4 := by
  have hN := P.N_pos
  have hbase := P.list_card
  have hcard := Finset.card_insert_le (.parallel 0 c) P.list
  have hone : 1 ≤ (P.N+1)^3 := one_le_pow₀ (by omega)
  have hpow : (P.N+1)^3+1 ≤ (P.N+1)^4 := by
    calc
      _ ≤ (P.N+1)^3+(P.N+1)^3 := by omega
      _ ≤ (P.N+1)^3*(P.N+1) := by nlinarith
      _ = _ := by ring
  exact hcard.trans ((Nat.add_le_add_right hbase 1).trans hpow)
theorem outerLongest_half (P : PolicyJetData m) {c : ℕ} (hc : 2*c ≤ P.N) :
    2*P.outerLongest c ≤ P.N := by
  have hlength (b) (hb : b ∈ P.outerList c) : descriptorLength b ≤ P.N/2 := by
    obtain rfl | hb := Finset.mem_insert.mp hb
    · simp only [descriptorLength,Nat.sub_zero]
      omega
    · have hp := PlanarFalconer.policyDescriptor_twice_length P.policy P.q_pos
        (Finset.mem_filter.mp hb).1
      have hN := P.base_N
      omega
  have hsup : P.outerLongest c ≤ P.N/2 := Finset.sup_le hlength
  omega
theorem outerList_drop (P : PolicyJetData m) {c : ℕ} (hc : P.a ≤ c) :
    (P.outerList c).filter (fun b => c < descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ c := by
  rw [outerList,Finset.filter_insert]
  simp only [descriptorAnchor,lt_self_iff_false,ite_false]
  exact PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ hc
theorem outer_geometry (P : PolicyJetData m) {c : ℕ} (ha : P.a = 0) (ht : P.t = P.N)
    (hc : 4*c ≤ P.N) (hσ : 0 ≤ P.σ) (hσsmall : P.σ ≤ 1/100) :
    (c:ℝ)-P.a ≤ (P.t:ℝ)-c+2*P.σ*P.N ∧
    (P.outerLongest c:ℝ) ≤ (P.t:ℝ)-c+2*P.σ*P.N ∧
    10*P.σ*P.N ≤ (P.t:ℝ)-c := by
  have hcr : 4*(c:ℝ) ≤ P.N := by exact_mod_cast hc
  have hlong : 2*(P.outerLongest c:ℝ) ≤ P.N := by
    exact_mod_cast P.outerLongest_half (by omega : 2*c ≤ P.N)
  have hσN := mul_nonneg hσ (Nat.cast_nonneg P.N)
  have hsmall := mul_le_mul_of_nonneg_right hσsmall (Nat.cast_nonneg P.N : (0:ℝ) ≤ P.N)
  rw [ha,ht]
  push_cast
  constructor
  · nlinarith
  constructor <;> nlinarith
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.OuterGraphData
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor descriptorAnchor descriptorLength)
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerGraphData (P : PolicyJetData m) (σ : ℝ) (hσeq : P.σ = σ)
    (k : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hJ : 0 < P.J) (hi : P.i+1 ≤ P.J)
    (hNlist : Classical.choose (eventual_descriptor_list_scale 4 hB hσ) ≤ P.N)
    (hNwidth : Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ) ≤ P.N)
    (c : ℕ) (ha : P.a = 0) (ht : P.t = P.N) (hc : 4*c ≤ P.N)
    (hσsmall : P.σ ≤ 1/100)
    (hsep : ∀ b ∈ (P.outerList c), ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
      descriptorMaskRadius P.N P.σ b/2 ≤ dist w z)
    (c₀ C H : ℝ) (hc₀ : 0 < c₀) (hcsmall : c₀ ≤ 1/2)
    (hC : 1 ≤ C) (hCdim : 4*Real.sqrt (m+3:ℕ) ≤ C) (hH : 0 ≤ H)
    (hlarge : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (hlargeπ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*P.σ))
    (S : Finset (Sphere (m+3))) (η : Sphere (m+3) → Sphere (m+3) → ℝ)
    (hcontrol : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius P.N P.a c P.σ c₀) H)
    (hnonneg : ∀ w ∈ S, ∀ z, 0 ≤ η w z) (hone : ∀ z, ∑ w ∈ S, η w z = 1) :
    JetStateGraphData (m+1) k (20*σ) B := by
  let p := c
  let g : ℕ := 0
  let δ := policyGraphRadius P.N P.a p P.σ c₀
  let τ := policyGraphWidth P.N p P.σ
  let E := descriptorListScale B P.N P.σ (P.outerLongest c) (P.outerList c)
  let Dsymbol := max 1 E
  let Dgraph := policyGraphScale P.N P.a p (P.outerLongest c) P.σ c₀ C
  have hap : P.a ≤ p := by dsimp [p]; omega
  have hpN : p ≤ P.N := by dsimp [p]; omega
  have hag : P.a ≤ g := by simp only [ha,g,Nat.le_refl]
  have hgp : g ≤ p := Nat.zero_le _
  have hgeometry := P.outer_geometry ha ht hc hσ.le hσsmall
  have hdepth : (p:ℝ)-P.a ≤ (P.t:ℝ)-p+2*P.σ*P.N := hgeometry.1
  have hlength : ((P.outerLongest c):ℝ) ≤ (P.t:ℝ)-p+2*P.σ*P.N := hgeometry.2.1
  have hscale :=
    policy_graph_scale_data (m+3) P.N_pos hσ hc₀ hcsmall hC hCdim
      hdepth hlength hgeometry.2.2 hlarge hlargeπ
  have hδ := hscale.1
  have hδsmall := hscale.2.1
  have hτ := hscale.2.2.1
  have hDgraph := hscale.2.2.2.1
  have hcap := hscale.2.2.2.2.1
  have hendpoint := hscale.2.2.2.2.2.1
  have hphase := hscale.2.2.2.2.2.2.1
  have hfreq := hscale.2.2.2.2.2.2.2.1
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 4 hB hσ))
    P.N hNlist (P.outerLongest c) (P.outerList c) (P.outerList_card c)
  have hE : E ≤ descriptorDerivativeScale P.N P.σ (P.outerLongest c) := by
    have hh := hlist.2
    have he : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
    linarith
  have hsymbol : Dsymbol ≤ descriptorDerivativeScale P.N P.σ (P.outerLongest c) :=
    max_le (by linarith [hlist.1]) hE
  have hsymbolGraph : 1+Dsymbol ≤ Dgraph := policy_graph_symbol_scale hC hc₀ hsymbol
  have hside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side = (2:ℝ)^(-(P.a:ℝ)) := by
    rw [P.Q.descendant_side,P.unit,hZ,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,one_div]
  have hsmallside (Z : List (Fin (m+3) → Bool)) (hZ : Z.length = P.a) :
      (P.Q.descendant Z).side/(2:ℝ)^(g-P.a) = 1/(2:ℝ)^g := by
    rw [descendant_common_band_scale P.Q P.unit Z hZ hag,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  have hwidth : 2*τ+2*δ*(Real.sqrt (m+3:ℕ)*(1/(2:ℝ)^g)) ≤
      angularTestWidth P.N P.σ P.J (P.i+1) p := by
    have hh := (Classical.choose_spec (uniform_graph_parallel_width (m+3) hσ hJ))
      P.N hNwidth P.a g p (P.i+1) hag hi δ hδ.le
      (policyGraphRadius_le P.N P.a p P.σ c₀)
    simpa only [τ,policyGraphWidth_eq] using hh
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, p := p, g := g, ap := hap, pN := hpN, ag := hag, gp := hgp,
    σ := P.σ, σ_nonneg := hσ.le, gap := ?_, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length, v := P.t,
    τ := τ, δ := δ, capBound := H, Dq := 1,
    Dmask := 8*max 1 ((2:ℝ)^(P.outerLongest c)*((2:ℝ)^P.N)^(-50*P.σ)),
    Dsymbol := Dsymbol, Dgraph := Dgraph,
    τ_pos := hτ, δ_pos := hδ, δ_small := hδsmall, capBound_nonneg := hH,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Dsymbol_one := le_max_left _ _,
    Dgraph_one := hDgraph, symbol_scale := hsymbolGraph, cap_scale := hcap,
    endpoint_scale := ?_, phase_error := ?_,
    frequency := by simpa only [τ,Real.rpow_natCast,hσeq] using hfreq, test_scale := ?_,
    F := (P.outerList c), masks := P.masks, J := P.J, i := P.i, separated := hsep,
    mask_scale := ?_, list_scale := le_max_right _ _, parallel := Finset.mem_insert_self _ _,
    left_width := ?_, right_width := ?_, caps := S, partition := η,
    cap_control := hcontrol, cap_nonneg := hnonneg, partition_one := hone }
  · dsimp only [g]
    rw [ha,Nat.cast_zero,sub_self]
    positivity
  · have hh : 1 ≤ max 1 ((2:ℝ)^(P.outerLongest c)*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    linarith
  · simpa only [hside P.X P.X_length] using hendpoint
  · rw [descendant_common_band_scale P.Q P.unit P.X P.X_length hap,
      hside P.X P.X_length]
    simpa only [δ,τ] using hphase
  · have htau : 4*τ*((2:ℝ)^(p-P.a)/(P.Q.descendant P.X).side) =
        4*((2:ℝ)^P.N)^(30*P.σ) := by
      dsimp only [τ]
      rw [P.Q.descendant_side,P.unit,P.X_length,policyGraphWidth_eq]
      have hp : (2:ℝ)^P.a*(2:ℝ)^(p-P.a) = (2:ℝ)^p := by
        rw [← pow_add,Nat.add_sub_of_le hap]
      rw [← hp]
      field_simp
    rw [htau]
    exact Nat.le_ceil _
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
  · simpa only [hsmallside P.X P.X_length] using hwidth
  · simpa only [hsmallside P.Y P.Y_length] using hwidth
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.TwoGraphChildren
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def selfChildMaximum (G : JetStateGraphData n k α B)
    (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  childJetStateMaximum n K k G.Dq (G.F.filter (fun b => G.p < PlanarFalconer.descriptorAnchor b))
    G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A
    G.X G.X (G.p-G.a) (profileModelMass G.profile G.N G.p) G.p G.v Ψ
theorem selfChildMaximum_nonneg (G : JetStateGraphData n k α B)
    (K : ℕ) (A : ℝ) (Ψ : ℝ → ℝ) : 0 ≤ G.selfChildMaximum K A Ψ :=
  finiteEnvelopeMaximum_nonneg _ _
public noncomputable def childTransform (G : JetStateGraphData n k α B) {K : ℕ}
    (A : ℝ) (f : DescriptorJetSymbol n K k G.F G.Dq)
    (X : List (Fin (n+2) → Bool)) (z : ℝ × Sphere (n+2)) : ℂ :=
  endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant X).carrier)
    (profileModelMass G.profile G.N G.p) (G.symbol f A) z.1 z.2
 theorem child_self_energy_le (G : JetStateGraphData n k α B) {K : ℕ}
    {A : ℝ} (hA : 0 < A) (f : DescriptorJetSymbol n K k G.F G.Dq)
    (X : List (Fin (n+2) → Bool))
    (hX : X ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a))
    (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ)] :
    independentAngularEnergy G.p G.v Ψ (G.childTransform A f X) (G.childTransform A f X) ≤
      ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
        G.selfChildMaximum K A Ψ := by
  let := G.regular.probability
  exact childJetStateEnergy_le G.Q (by rw [G.unit]; norm_num) G.ρ
    (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks G.separated hA G.ap
    G.X G.X G.X_length G.X_length (X,X) (Finset.mem_product.mpr ⟨hX,hX⟩)
    (by unfold profileModelMass; positivity) G.v Ψ f f
end JetStateGraphData
theorem two_graph_child_energy_le {n K k : ℕ} {α B A : ℝ}
    (G H : JetStateGraphData n k α B) (hA : 0 < A) (hp : H.p = G.p) (hv : H.v = G.v)
    (f : DescriptorJetSymbol n K k G.F G.Dq) (g : DescriptorJetSymbol n K k H.F H.Dq)
    (X Y : List (Fin (n+2) → Bool))
    (hX : X ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a))
    (hY : Y ∈ (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a))
    (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ)] :
    independentAngularEnergy G.p G.v Ψ (G.childTransform A f X) (H.childTransform A g Y) ≤
      ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
        Real.sqrt (G.selfChildMaximum K A Ψ*H.selfChildMaximum K A Ψ) := by
  let := G.regular.probability
  let := H.regular.probability
  have hfinite : IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure H.v Ψ) := by
    rw [hv]
    infer_instance
  let := hfinite
  let μ := G.ρ.restrict ((G.Q.descendant G.X).descendant X).carrier
  let ν := H.ρ.restrict ((H.Q.descendant H.X).descendant Y).carrier
  have hM : 0 < profileModelMass G.profile G.N G.p := by unfold profileModelMass; positivity
  have hP : 0 < profileModelMass H.profile H.N H.p := by unfold profileModelMass; positivity
  have hU : Measurable (G.childTransform A f X) :=
    measurable_endpointTransform μ _ _
      (f.value_measurable G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks A)
  have hV : Measurable (H.childTransform A g Y) :=
    measurable_endpointTransform ν _ _
      (g.value_measurable H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.masks A)
  have hjet : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by
    have := descriptorJetBound_one_le (n+2) K
    positivity
  have hUbound := fun z : ℝ × Sphere (n+2) => endpointTransform_norm_le μ hM _
    (f.value_norm_le G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.masks G.separated hA) z.1 z.2
  have hVbound := fun z : ℝ × Sphere (n+2) => endpointTransform_norm_le ν hP _
    (g.value_norm_le H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.masks H.separated hA) z.1 z.2
  have hleft := G.child_self_energy_le hA f X hX Ψ
  have hright := H.child_self_energy_le hA g Y hY Ψ
  rw [hp,hv] at hright
  let C : ℝ := ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCS := independentAngularEnergy_le_self_sqrt G.p G.v Ψ _ _ hU hV
    (div_nonneg (mul_nonneg hjet measureReal_nonneg) hM.le)
    (div_nonneg (mul_nonneg hjet measureReal_nonneg) hP.le) hUbound hVbound
  apply (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hright)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
  change Real.sqrt (C*G.selfChildMaximum K A Ψ)*Real.sqrt (C*H.selfChildMaximum K A Ψ) = _
  rw [Real.sqrt_mul hC,Real.sqrt_mul hC,
    Real.sqrt_mul (G.selfChildMaximum_nonneg K A Ψ)]
  calc
    _ = (Real.sqrt C)^2*(Real.sqrt (G.selfChildMaximum K A Ψ)*
        Real.sqrt (H.selfChildMaximum K A Ψ)) := by ring
    _ = _ := by rw [Real.sq_sqrt hC]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.TwoProfileGraph
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public structure JetGraphAlignment {n k : ℕ} {α B : ℝ}
    (G H : JetStateGraphData n k α B) : Prop where
  N : H.N = G.N
  a : H.a = G.a
  p : H.p = G.p
  lam : H.lam = G.lam
  σ : H.σ = G.σ
  v : H.v = G.v
  τ : H.τ = G.τ
  δ : H.δ = G.δ
  Dgraph : H.Dgraph = G.Dgraph
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public noncomputable def twoProfileCoefficient (G H : JetStateGraphData n k α B) : ℝ :=
  2*11^(n+2)*((2:ℝ)^G.N)^(
    -(profileExcess (d := n+2) G.profile G.N G.p-profileExcess (d := n+2) G.profile G.N G.a)-
    (profileExcess (d := n+2) H.profile H.N H.p-profileExcess (d := n+2) H.profile H.N H.a)+
    min (PlanarFalconer.height (profileExcess (d := n+2) G.profile G.N) G.a G.p)
      (PlanarFalconer.height (profileExcess (d := n+2) H.profile H.N) H.a H.p)+
    (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*G.σ+4*(((n+2:ℕ):ℝ)+1)*G.lam)
public noncomputable def twoProfileError (G H : JetStateGraphData n k α B) (A C W T : ℝ) : ℝ :=
  (2:ℝ)^(((n+2:ℕ):ℝ)*(G.v-G.a))*
    ((profileModelMass G.profile G.N G.p/profileModelMass G.profile G.N G.a)*
      (profileModelMass H.profile H.N H.p/profileModelMass H.profile H.N H.a))^2*
    capGraphError (n+2) k A C W ((2:ℝ)^G.N) T
      (profileModelMass G.profile G.N G.p) (profileModelMass H.profile H.N H.p)
      G.capBound 1 G.Dgraph G.v G.τ G.caps.card
      ((G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
        (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a)).card
end JetStateGraphData
theorem exists_two_profile_graph_step
    (hpublished : PublishedGnomonicSurface) (n K k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ B Z A C : ℝ, 1 ≤ B ∧ 1 ≤ Z ∧ 0 ≤ A ∧ 0 < C ∧
      ∀ G H : JetStateGraphData n k α B, JetGraphAlignment G H →
      IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure G.v Ψ) →
      ∀ (f : DescriptorJetSymbol n K k G.F G.Dq)
        (g : DescriptorJetSymbol n K k H.F H.Dq),
      independentAngularEnergy G.a G.v Ψ
        (fun z => endpointTransform (G.ρ.restrict (G.Q.descendant G.X).carrier)
          (profileModelMass G.profile G.N G.a) (G.symbol f Z) z.1 z.2)
        (fun z => endpointTransform (H.ρ.restrict (H.Q.descendant H.X).carrier)
          (profileModelMass H.profile H.N H.a) (H.symbol g Z) z.1 z.2) ≤
      G.twoProfileCoefficient H *
        (((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
          Real.sqrt (G.selfChildMaximum K Z Ψ*H.selfChildMaximum K Z Ψ)) +
        G.twoProfileError H A C W T := by
  obtain ⟨B,Z,hB,hZ,hadm⟩ := exists_descriptorJetSymbol_admissible n K k
  obtain ⟨A,C,hA,hC,hgraph⟩ := dyadic_profile_graph_energy_step hpublished n k hn
    φ Ψ hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨B,Z,A,C,hB,hZ,hA,hC,?_⟩
  intro G H hsame hfinite f g
  let := hfinite
  let := G.regular.probability
  let := H.regular.probability
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hsymG : ChartSymbolControl k (G.symbol f Z) 1 G.Dgraph :=
    ((hadm G.Q G.ρ (fun t => G.profile (t/G.N)) G.N G.σ G.J G.i G.F G.masks G.separated
      G.Dq G.Dmask G.Dsymbol G.Dq_nonneg G.Dmask_one G.Dsymbol_one G.mask_scale G.list_scale f).mono
      (add_nonneg G.Dq_nonneg (zero_le_one.trans G.Dsymbol_one)) G.symbol_scale (subset_refl _)).1
  have hsymH : ChartSymbolControl k (H.symbol g Z) 1 G.Dgraph := by
    rw [← hsame.Dgraph]
    exact ((hadm H.Q H.ρ (fun t => H.profile (t/H.N)) H.N H.σ H.J H.i H.F H.masks H.separated
      H.Dq H.Dmask H.Dsymbol H.Dq_nonneg H.Dmask_one H.Dsymbol_one H.mask_scale H.list_scale g).mono
      (add_nonneg H.Dq_nonneg (zero_le_one.trans H.Dsymbol_one)) H.symbol_scale (subset_refl _)).1
  let E : ℝ := ((descriptorJetBound (n+2) K)^K)^2*((descriptorJetBound (n+2) K)^K)^2*
    Real.sqrt (G.selfChildMaximum K Z Ψ*H.selfChildMaximum K Z Ψ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hchild (row) (hr : row ∈ (G.Q.descendant G.X).occupiedPaths G.ρ (G.p-G.a) ×ˢ
      (H.Q.descendant H.X).occupiedPaths H.ρ (G.p-G.a)) :
      independentAngularEnergy G.p G.v Ψ
        (fun z => endpointTransform (G.ρ.restrict ((G.Q.descendant G.X).descendant row.1).carrier)
          (profileModelMass G.profile G.N G.p) (G.symbol f Z) z.1 z.2)
        (fun z => endpointTransform (H.ρ.restrict ((H.Q.descendant H.X).descendant row.2).carrier)
          (profileModelMass H.profile G.N G.p) (H.symbol g Z) z.1 z.2) ≤ E := by
    have hh := Finset.mem_product.mp hr
    have hy : row.2 ∈ (H.Q.descendant H.X).occupiedPaths H.ρ (H.p-H.a) := by
      simpa only [hsame.p,hsame.a] using hh.2
    have he := two_graph_child_energy_le G H hZpos hsame.p hsame.v f g row.1 row.2 hh.1 hy Ψ
    unfold JetStateGraphData.childTransform at he
    simpa only [hsame.p,hsame.N] using he
  have hresult := hgraph G.Q H.Q G.unit H.unit G.ρ H.ρ G.N G.s H.s G.lam
    G.profile H.profile G.regular
    (by simpa only [hsame.N,hsame.lam] using H.regular) G.N_pos
    G.a G.p G.g H.g G.σ G.ap G.pN G.σ_nonneg G.ag G.gp G.gap
    (by simpa only [hsame.a] using H.ag) (by simpa only [hsame.p] using H.gp)
    (by simpa only [hsame.a,hsame.σ,hsame.N] using H.gap)
    G.X H.X G.X_length (H.X_length.trans hsame.a)
    G.v G.τ G.δ G.capBound 1 G.Dgraph G.τ_pos G.δ_pos G.δ_small
    G.capBound_nonneg (by norm_num) G.Dgraph_one G.cap_scale G.endpoint_scale G.phase_error
    G.frequency G.test_scale G.caps id G.partition G.cap_control G.cap_nonneg G.partition_one
    (G.symbol f Z) (H.symbol g Z) hsymG hsymH
    (angularTestWidth G.N G.σ G.J (G.i+1) G.p)
    (angularTestWidth H.N H.σ H.J (H.i+1) H.p) G.left_width
    (by simpa only [hsame.τ,hsame.δ,hsame.a] using H.left_width)
    (G.symbol_parallel_test f Z G.X G.X_length)
    (by
      have ht := H.symbol_parallel_test g Z H.X H.X_length
      unfold profileExcess at ht
      simpa only [hsame.p,hsame.a,hsame.N,hsame.σ] using ht) E hE hchild
  unfold JetStateGraphData.twoProfileCoefficient JetStateGraphData.twoProfileError
  unfold profileExcess
  simpa only [hsame.N,hsame.a,hsame.p,E,add_assoc] using hresult
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.TwoGraphScales
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace JetStateGraphData
variable {n k : ℕ} {α B : ℝ}
public def withGraphScale (G : JetStateGraphData n k α B) (D : ℝ) (hD : G.Dgraph ≤ D) :
    JetStateGraphData n k α B :=
  { G with
    Dgraph := D
    Dgraph_one := G.Dgraph_one.trans hD
    symbol_scale := G.symbol_scale.trans hD
    cap_scale := G.cap_scale.trans hD
    endpoint_scale := G.endpoint_scale.trans
      (mul_le_mul_of_nonneg_left hD (div_nonneg G.τ_pos.le (by norm_num))) }
end JetStateGraphData
theorem exists_two_graph_error_order (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (T : ℝ) (minOrder : ℕ := 0) :
    ∃ k : ℕ, minOrder ≤ k ∧ ∀ {α B A C W Cap V : ℝ},
      0 ≤ A → 0 ≤ C → 0 ≤ W → 0 ≤ Cap → 0 ≤ V →
      ∀ G H : JetStateGraphData (m+1) k α B, JetGraphAlignment G H →
      G.v ≤ G.N →
      (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) →
      16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) →
      G.twoProfileError H A C W (T+(11*(m+3):ℕ)) ≤
        Cap^2*((A*(4^k*G.capBound)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
          C*((sphereMeasure (m+3)).real univ)^2)*((2:ℝ)^G.N)^(-T) := by
  obtain ⟨k,hmin,hk⟩ := profile_graph_error_arbitrary_power (m+3) hσ T minOrder
  refine ⟨k,hmin,?_⟩
  intro α B A C W Cap V hA hC hW hCap hV G H hsame hv hcard hratio
  have hG : G.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) :=
    (G.regular.range _ ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr G.N_pos)).mpr
      exact_mod_cast G.ap.trans G.pN⟩).2
  have hH : H.profile ((G.a:ℝ)/G.N) ≤ (m+3:ℕ) := by
    have hh := (H.regular.range ((H.a:ℝ)/H.N) ⟨by positivity,by
      apply (div_le_one (Nat.cast_pos.mpr H.N_pos)).mpr
      exact_mod_cast H.ap.trans H.pN⟩).2
    simpa only [hsame.a,hsame.N] using hh
  have hh := hk hA hC hW G.capBound_nonneg (by norm_num : (0:ℝ) ≤ 1)
    (G.Q.descendant G.X) (H.Q.descendant H.X) G.ρ H.ρ G.profile H.profile
    G.N G.a G.p G.N_pos G.ap G.pN hG hH
    (zero_le_one.trans G.Dgraph_one) hv G.τ_pos hCap hV hcard hratio
  simpa only [JetStateGraphData.twoProfileError,hsame.N,hsame.a,hsame.p,
    mul_one,one_mul,mul_assoc] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.OuterGraphStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def outerCoefficient (P Q : PolicyJetData m) (c : ℕ) : ℝ :=
  2*11^(m+3)*((2:ℝ)^P.N)^(
    -(profileExcess (d := m+3) P.profile P.N c-profileExcess (d := m+3) P.profile P.N P.a)-
    (profileExcess (d := m+3) Q.profile Q.N c-profileExcess (d := m+3) Q.profile Q.N Q.a)+
    min (PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) P.a c)
      (PlanarFalconer.height (profileExcess (d := m+3) Q.profile Q.N) Q.a c)+
    (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*P.σ+4*(((m+3:ℕ):ℝ)+1)*P.lam)
end PolicyJetData
theorem exists_outer_policy_graph_step
    (hpublished : PublishedGnomonicSurface) (m K : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (hσsmall : σ ≤ 1/100)
    {J : ℕ} (hJ : 0 < J) (T : ℝ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ u, Ψ u ≤ W)
    (hsupp : ∀ u, Ψ u ≠ 0 → u ∈ Ioo (1/4:ℝ) 4) (minOrder : ℕ := 0) :
    ∃ (L : ℕ) (Z : ℝ) (N₀ : ℕ), minOrder ≤ L ∧ 1 ≤ Z ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = Q.lam →
      P.σ = σ → Q.σ = σ → P.J = J → Q.J = J → P.Z = Z → Q.Z = Z →
      P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i+1 ≤ P.J → Q.i+1 ≤ Q.J →
      ∀ c : ℕ, 4*c ≤ P.N →
      (∀ b ∈ P.outerList c, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b ∈ Q.outerList c, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      P.outerCoefficient Q c*
        (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
          Real.sqrt ((P.diagonal P.X P.X_length).graphChild K L c Ψ*
            (Q.diagonal Q.X Q.X_length).graphChild K L c Ψ)) + ((2:ℝ)^P.N)^(-T) := by
  obtain ⟨k,hmin,herr⟩ := exists_two_graph_error_order m hσ (T+1) minOrder
  obtain ⟨B,Z,A,C,hB,hZ,hA,hC,hgraph⟩ := exists_two_profile_graph_step hpublished
    (m+1) K k (by omega) φ Ψ hφ hΨ hpos hzero hW hΨW hsupp
    (by positivity : 0 < 20*σ) (T+1+(11*(m+3):ℕ))
  obtain ⟨Hcap,hHcap,hcaps⟩ := exists_controlled_cap_partition (m+1) k
  let c₀ : ℝ := 1/4
  let Cgeo : ℝ := 1+4*Real.sqrt (m+3:ℕ)
  let Cap : ℝ := (4*c₀⁻¹+5)^(m+3)
  let V : ℝ := 16*Cgeo*(4+c₀⁻¹)
  let E : ℝ := Cap^2*((A*(4^k*Hcap)*(sphereMeasure (m+3)).real univ*(4*W))*V^k+
    C*((sphereMeasure (m+3)).real univ)^2)
  obtain ⟨Nerr,hNerr⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) E
  obtain ⟨Nlarge,hNlarge⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 20*σ) (40*Real.sqrt (m+3:ℕ)+4*Real.pi)
  let Nlist := Classical.choose (eventual_descriptor_list_scale 4 hB hσ)
  let Nwidth := Classical.choose (uniform_graph_parallel_width (m+3) hσ hJ)
  refine ⟨k,Z,max (max Nerr Nlarge) (max Nlist Nwidth),hmin,hZ,?_⟩
  intro P Q hNsame hLsame hσP hσQ hJP hJQ hZP hZQ haP haQ htP htQ hN hiP hiQ c hc hsepP hsepQ f g
  have hlarge := hNlarge P.N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hlarge₁ : 40*Real.sqrt (m+3:ℕ) ≤ ((2:ℝ)^P.N)^(20*σ) := by linarith [Real.pi_pos]
  have hlarge₂ : 4*Real.pi ≤ ((2:ℝ)^P.N)^(20*σ) := by linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hpσ : 0 < P.σ := by simpa only [hσP] using hσ
  have hqσ : 0 < Q.σ := by simpa only [hσQ] using hσ
  have hpJ : 0 < P.J := by simpa only [hJP] using hJ
  have hqJ : 0 < Q.J := by simpa only [hJQ] using hJ
  have hlistP : Classical.choose (eventual_descriptor_list_scale 4 hB hpσ) ≤ P.N := by
    simpa only [hσP] using (le_max_left Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hlistQ : Classical.choose (eventual_descriptor_list_scale 4 hB hqσ) ≤ Q.N := by
    simpa only [hσQ,← hNsame] using (le_max_left Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hwidthP : Classical.choose (uniform_graph_parallel_width (m+3) hpσ hpJ) ≤ P.N := by
    simpa only [hσP,hJP] using (le_max_right Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hwidthQ : Classical.choose (uniform_graph_parallel_width (m+3) hqσ hqJ) ≤ Q.N := by
    simpa only [hσQ,hJQ,← hNsame] using (le_max_right Nlist Nwidth).trans ((le_max_right _ _).trans hN)
  have hc₀ : 0 < c₀ := by norm_num [c₀]
  have hcsmall : c₀ ≤ 1/2 := by norm_num [c₀]
  have hCgeo : 1 ≤ Cgeo := by dsimp [Cgeo]; linarith [Real.sqrt_nonneg (m+3:ℕ)]
  have hCdim : 4*Real.sqrt (m+3:ℕ) ≤ Cgeo := by dsimp [Cgeo]; linarith
  have hscaleP := policy_graph_scale_data (m+3) P.N_pos hpσ hc₀ hcsmall hCgeo hCdim
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).1
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).2.1
    (P.outer_geometry haP htP hc hpσ.le (by simpa only [hσP] using hσsmall)).2.2
    (by simpa only [hσP] using hlarge₁) (by simpa only [hσP] using hlarge₂)
  have hcQ : 4*c ≤ Q.N := by simpa only [← hNsame] using hc
  have hscaleQ := policy_graph_scale_data (m+3) Q.N_pos hqσ hc₀ hcsmall hCgeo hCdim
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).1
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).2.1
    (Q.outer_geometry haQ htQ hcQ hqσ.le (by simpa only [hσQ] using hσsmall)).2.2
    (by simpa only [hσQ,← hNsame] using hlarge₁) (by simpa only [hσQ,← hNsame] using hlarge₂)
  obtain ⟨S,η,hcard,hone,hnonneg,hcontrol⟩ := hcaps
    (policyGraphRadius P.N P.a c P.σ c₀) hscaleP.1 (hscaleP.2.1.trans (by norm_num))
  have hcontrolQ : ∀ w ∈ S, ChartCapControl k (η w) (w : Space (m+3))
      (policyGraphRadius Q.N Q.a c Q.σ c₀) Hcap := by
    simpa only [← hNsame,haP,haQ,hσP,hσQ] using hcontrol
  let G₀ := P.outerGraphData σ hσP k B hB hpσ hpJ hiP hlistP hwidthP c haP htP hc
    (by simpa only [hσP] using hσsmall) hsepP c₀ Cgeo Hcap hc₀ hcsmall hCgeo hCdim hHcap
    (by simpa only [hσP] using hlarge₁) (by simpa only [hσP] using hlarge₂) S η hcontrol hnonneg hone
  let H₀ := Q.outerGraphData σ hσQ k B hB hqσ hqJ hiQ hlistQ hwidthQ c haQ htQ hcQ
    (by simpa only [hσQ] using hσsmall) hsepQ c₀ Cgeo Hcap hc₀ hcsmall hCgeo hCdim hHcap
    (by simpa only [hσQ,← hNsame] using hlarge₁) (by simpa only [hσQ,← hNsame] using hlarge₂)
    S η hcontrolQ hnonneg hone
  let D := max G₀.Dgraph H₀.Dgraph
  let G := G₀.withGraphScale D (le_max_left _ _)
  let H := H₀.withGraphScale D (le_max_right _ _)
  have hsame : JetGraphAlignment G H := {
    N := hNsame.symm, a := haQ.trans haP.symm, p := rfl, lam := hLsame.symm,
    σ := hσQ.trans hσP.symm, v := congrArg (fun n : ℕ => (n:ℝ)) (htQ.trans (hNsame.symm.trans htP.symm)),
    τ := by change policyGraphWidth Q.N c Q.σ = policyGraphWidth P.N c P.σ; rw [hNsame,hσP,hσQ]
    δ := by change policyGraphRadius Q.N Q.a c Q.σ c₀ = policyGraphRadius P.N P.a c P.σ c₀
            rw [hNsame,haP,haQ,hσP,hσQ]
    Dgraph := rfl }
  have hcap : (G.caps.card:ℝ) ≤ Cap*((2:ℝ)^G.N)^(m+3) :=
    policyGraphCap_count (by omega : c ≤ P.N) hpσ.le hc₀ hcard
  have hratioP : 16*G₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤
      V*((2:ℝ)^P.N)^(-(26*σ)) := by
    change 16*policyGraphScale P.N P.a c (P.outerLongest c) P.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    simpa only [V,hσP,Real.rpow_natCast,neg_mul] using hscaleP.2.2.2.2.2.2.2.2
  have hratioQ : 16*H₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤
      V*((2:ℝ)^P.N)^(-(26*σ)) := by
    change 16*policyGraphScale Q.N Q.a c (Q.outerLongest c) Q.σ c₀ Cgeo /
      ((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    simpa only [V,hσP,hσQ,htQ,htP,← hNsame,Real.rpow_natCast,neg_mul] using hscaleQ.2.2.2.2.2.2.2.2
  have hratio : 16*G.Dgraph/((2:ℝ)^G.v*G.τ) ≤ V*((2:ℝ)^G.N)^(-(26*σ)) := by
    change 16*max G₀.Dgraph H₀.Dgraph/((2:ℝ)^(P.t:ℝ)*policyGraphWidth P.N c P.σ) ≤ _
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    apply (div_le_iff₀ (by unfold policyGraphWidth; positivity)).mpr
    exact max_le ((div_le_iff₀ (by unfold policyGraphWidth; positivity)).mp hratioP)
      ((div_le_iff₀ (by unfold policyGraphWidth; positivity)).mp hratioQ)
  have he := herr hA hC.le hW (show 0 ≤ Cap by dsimp [Cap]; positivity)
    (show 0 ≤ V by dsimp [V]; positivity) G H hsame (by change (P.t:ℝ) ≤ P.N; rw [htP]) hcap hratio
  have he' : G.twoProfileError H A C W (T+1+(11*(m+3):ℕ)) ≤ ((2:ℝ)^P.N)^(-T) := by
    apply he.trans
    change E*((2:ℝ)^P.N)^(-(T+1)) ≤ _
    calc
      _ ≤ ((2:ℝ)^P.N)^1*((2:ℝ)^P.N)^(-(T+1)) :=
        mul_le_mul_of_nonneg_right (hNerr P.N ((le_max_left _ _).trans ((le_max_left _ _).trans hN))) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^P.N)]; congr 1; ring
  have hfinite := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hW hΨW
    (fun u hu => by by_contra hn; exact (not_lt_of_ge hu.le) (hsupp u hn).2)
  have hg := hgraph G H hsame hfinite f g
  have hchildrenP : G.selfChildMaximum K Z Ψ = (P.diagonal P.X P.X_length).graphChild K k c Ψ := by
    change childJetStateMaximum (m+1) K k 1
      ((P.outerList c).filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks Z
      P.X P.X (c-P.a) (profileModelMass P.profile P.N c) c P.t Ψ = _
    change _ = childJetStateMaximum (m+1) K k 1
      (P.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z
      P.X P.X (c-P.a) (profileModelMass P.profile P.N c) c P.t Ψ
    rw [P.outerList_drop (by omega)]
    rw [show P.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ c from
        PlanarFalconer.remainingPolicyDescriptors_drop P.policy P.N P.q P.a₀ P.t₀ (by omega),hZP]
  have hchildrenQ : H.selfChildMaximum K Z Ψ = (Q.diagonal Q.X Q.X_length).graphChild K k c Ψ := by
    change childJetStateMaximum (m+1) K k 1
      ((Q.outerList c).filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Z
      Q.X Q.X (c-Q.a) (profileModelMass Q.profile Q.N c) c Q.t Ψ = _
    change _ = childJetStateMaximum (m+1) K k 1
      (Q.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b))
      Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z
      Q.X Q.X (c-Q.a) (profileModelMass Q.profile Q.N c) c Q.t Ψ
    rw [Q.outerList_drop (by omega)]
    rw [show Q.list.filter (fun b => c < PlanarFalconer.descriptorAnchor b) =
      PlanarFalconer.remainingPolicyDescriptors Q.policy Q.N Q.q Q.a₀ Q.t₀ c from
        PlanarFalconer.remainingPolicyDescriptors_drop Q.policy Q.N Q.q Q.a₀ Q.t₀ (by omega),hZQ]
  rw [hchildrenP,hchildrenQ] at hg
  apply (le_trans ?_ (add_le_add le_rfl he'))
  convert hg using 1 <;> first | rfl | simp only [hZP,hZQ,G,H,G₀,H₀,
    JetStateGraphData.withGraphScale,PolicyJetData.outerGraphData,JetStateGraphData.symbol]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyRootCoefficient
section
namespace OAI
namespace Falconer
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def PolicyJetData.rootExponent {m : ℕ} (P : PolicyJetData m) (σ κ η : ℝ) : ℝ :=
  2*P.policy P.a-PlanarFalconer.potential P.policy P.a P.t (10*sourcePolicyBlock P.N κ)+
    500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η
theorem PolicyJetData.rootExponent_nonneg {m : ℕ} (P : PolicyJetData m)
    {σ κ η : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ) (hη : 0 ≤ η) (hlam : 0 ≤ P.lam)
    (hq : P.q = sourcePolicyBlock P.N κ)
    (hwide : P.a+100*P.q < P.t)
    (hratio : (sourcePolicyBlock P.N κ:ℝ)/P.N ≤ 2*κ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    0 ≤ P.rootExponent σ κ η := by
  have hA : DimensionalProfileLipschitz (m+3) P.policy P.N := by
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
  have hqpos := P.q_pos
  have hpot := dimensional_potential_le_final_start P.N_pos hA
    (show 0 < 10*sourcePolicyBlock P.N κ by rw [← hq]; omega)
    (show P.a+10*sourcePolicyBlock P.N κ ≤ P.t by rw [← hq]; omega)
    (P.base_right.trans P.base_N) (le_refl P.a) (show P.a ≤ P.t by omega)
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hpot
  have hcost : 20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N ≤
      500*((m+3:ℕ):ℝ)*κ := by
    calc
      _ = (20*((m+3:ℕ):ℝ))*((sourcePolicyBlock P.N κ:ℝ)/P.N) := by ring
      _ ≤ (20*((m+3:ℕ):ℝ))*(2*κ) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+3)) hκ.le]
  have hloss : 0 ≤ 10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ := by
    have hh := dimensionalBranchReserve_nonneg (m+3) hlam hσ
    positivity
  have hpot' : PlanarFalconer.potential P.policy P.a P.t (10*sourcePolicyBlock P.N κ) ≤
      2*P.policy P.a+20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N := by
    convert hpot using 1
    ring
  have hpaid := hpot'.trans (add_le_add_right hcost (2*P.policy P.a))
  unfold rootExponent
  linarith only [hpaid,hloss,hη]
theorem PolicyJetData.rootBound_le_single_power {m : ℕ} (P : PolicyJetData m)
    (σ κ η : ℝ) (he : 0 ≤ P.rootExponent σ κ η) :
    P.rootBound σ κ η ≤ (2*4^(sourceSmoothingLevels σ κ+1))*
      ((2:ℝ)^P.N)^(P.rootExponent σ κ η) := by
  have herr : ((2:ℝ)^P.N)^(-10:ℝ) ≤ ((2:ℝ)^P.N)^(P.rootExponent σ κ η) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  change 4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(P.rootExponent σ κ η)+((2:ℝ)^P.N)^(-10:ℝ)) ≤ _
  calc
    _ ≤ 4^(sourceSmoothingLevels σ κ+1)*
        (((2:ℝ)^P.N)^(P.rootExponent σ κ η)+((2:ℝ)^P.N)^(P.rootExponent σ κ η)) := by gcongr
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoRootGain
section
namespace OAI
namespace Falconer
theorem two_root_normalized_gain {R C x y : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (A B P Q H loss : ℝ)
    (hxbound : x ≤ C*R^(2*A-P+loss))
    (hybound : y ≤ C*R^(2*B-Q+loss)) :
    R^(-A-B+H)*Real.sqrt (x*y) ≤ C*R^(H-(P+Q)/2+loss) := by
  have hsqrt : Real.sqrt (x*y) ≤ C*R^((2*A-P+loss+2*B-Q+loss)/2) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    apply (mul_le_mul hxbound hybound hy (by positivity)).trans_eq
    rw [mul_pow,← Real.rpow_natCast (R^((2*A-P+loss+2*B-Q+loss)/2)) 2,
      ← Real.rpow_mul hR.le]
    norm_num only [Nat.cast_ofNat]
    have he : ((2*A-P+loss+2*B-Q+loss)/2)*(2:ℝ) =
        (2*A-P+loss)+(2*B-Q+loss) := by ring
    rw [he]
    calc
      _ = C^2*(R^(2*A-P+loss)*R^(2*B-Q+loss)) := by ring
      _ = _ := by rw [← Real.rpow_add hR]
  calc
    _ ≤ R^(-A-B+H)*(C*R^((2*A-P+loss+2*B-Q+loss)/2)) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = C*R^((-A-B+H)+((2*A-P+loss+2*B-Q+loss)/2)) := by
      calc
        _ = C*(R^(-A-B+H)*R^((2*A-P+loss+2*B-Q+loss)/2)) := by ring
        _ = _ := by rw [← Real.rpow_add hR]
    _ = _ := by congr 2; ring
theorem two_root_gain_at_entry {R C x y : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (A B P Q H loss β error : ℝ)
    (hxbound : x ≤ C*R^(2*A-P+loss))
    (hybound : y ≤ C*R^(2*B-Q+loss))
    (hentry : H-(P+Q)/2 ≤ -β+error) :
    R^(-A-B+H)*Real.sqrt (x*y) ≤ C*R^(-β+error+loss) := by
  apply (two_root_normalized_gain (zero_lt_one.trans_le hR) hC hx hy
    A B P Q H loss hxbound hybound).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterRootGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def PolicyJetData.rootExponentAt {m : ℕ} (P : PolicyJetData m)
    (c : ℕ) (σ κ η : ℝ) : ℝ :=
  2*P.policy c-PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
    500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ+η
theorem PolicyJetData.rootExponentAt_nonneg {m : ℕ} (P : PolicyJetData m) (c : ℕ)
    {σ κ η : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ) (hη : 0 ≤ η) (hlam : 0 ≤ P.lam)
    (hq : P.q = sourcePolicyBlock P.N κ)
    (hwide : c+100*P.q < P.t)
    (hratio : (sourcePolicyBlock P.N κ:ℝ)/P.N ≤ 2*κ)
    (hprofile : P.policy = profileExcess (d := m+3) P.profile P.N) :
    0 ≤ P.rootExponentAt c σ κ η := by
  have hA : DimensionalProfileLipschitz (m+3) P.policy P.N := by
    rw [hprofile]
    exact profileExcess_dimensional_lipschitz P.regular P.N_pos
  have hqpos := P.q_pos
  have hpot := dimensional_potential_le_final_start P.N_pos hA
    (show 0 < 10*sourcePolicyBlock P.N κ by rw [← hq]; omega)
    (show c+10*sourcePolicyBlock P.N κ ≤ P.t by rw [← hq]; omega)
    (P.base_right.trans P.base_N) (le_refl c) (show c ≤ P.t by omega)
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hpot
  have hcost : 20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N ≤
      500*((m+3:ℕ):ℝ)*κ := by
    calc
      _ = (20*((m+3:ℕ):ℝ))*((sourcePolicyBlock P.N κ:ℝ)/P.N) := by ring
      _ ≤ (20*((m+3:ℕ):ℝ))*(2*κ) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+3)) hκ.le]
  have hloss : 0 ≤ 10^6*(dimensionalBranchReserve (m+3) P.lam σ+σ)/κ := by
    have hh := dimensionalBranchReserve_nonneg (m+3) hlam hσ
    positivity
  have hpot' : PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ) ≤
      2*P.policy c+20*((m+3:ℕ):ℝ)*(sourcePolicyBlock P.N κ:ℝ)/P.N := by
    convert hpot using 1
    ring
  have hpaid := hpot'.trans (add_le_add_right hcost (2*P.policy c))
  unfold PolicyJetData.rootExponentAt
  linarith only [hpaid,hloss,hη]
theorem PolicyJetData.rootBoundAt_le_single_power {m : ℕ} (P : PolicyJetData m) (c : ℕ)
    (σ κ η : ℝ) (he : 0 ≤ P.rootExponentAt c σ κ η) :
    P.rootBoundAt c σ κ η ≤ (2*4^(sourceSmoothingLevels σ κ+1))*
      ((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) := by
  have herr : ((2:ℝ)^P.N)^(-10:ℝ) ≤ ((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  change 4^(sourceSmoothingLevels σ κ+1)*
    (((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)+((2:ℝ)^P.N)^(-10:ℝ)) ≤ _
  calc
    _ ≤ 4^(sourceSmoothingLevels σ κ+1)*
        (((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)+((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)) := by gcongr
    _ = _ := by ring
public noncomputable def outerRootLoss (m : ℕ) (lam σ κ η : ℝ) : ℝ :=
  500*((m+3:ℕ):ℝ)*κ+10^6*(dimensionalBranchReserve (m+3) lam σ+σ)/κ+η
public noncomputable def outerGraphLoss (m : ℕ) (lam σ : ℝ) : ℝ :=
  (1000*(((m+3:ℕ):ℝ)+1)+32*(m+3:ℕ))*σ+4*(((m+3:ℕ):ℝ)+1)*lam
theorem outer_coefficient_two_root_gain {m K : ℕ} (P Q : PolicyJetData m)
    (hN : P.N = Q.N) (hLam : P.lam = Q.lam)
    (haP : P.a = 0) (haQ : Q.a = 0)
    (hprofileP : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hprofileQ : Q.policy = profileExcess (d := m+3) Q.profile Q.N)
    (c : ℕ) (σ κ η β error C x y : ℝ) (hσP : P.σ = σ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxbound : x ≤ C*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η))
    (hybound : y ≤ C*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η))
    (hentry : min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)-
      (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
        PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))/2 ≤ -β+error) :
    P.outerCoefficient Q c*
      (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*Real.sqrt (x*y)) ≤
    (2*11^(m+3)*(((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)*C)*
      ((2:ℝ)^P.N)^(-β+error+outerRootLoss m P.lam σ κ η+outerGraphLoss m P.lam σ) := by
  let R : ℝ := (2:ℝ)^P.N
  let H := min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)
  let D : ℝ := ((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hx' : x ≤ C*R^(2*P.policy c-
      PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+outerRootLoss m P.lam σ κ η) := by
    simpa only [PolicyJetData.rootExponentAt,outerRootLoss,R,add_assoc] using hxbound
  have hy' : y ≤ C*R^(2*Q.policy c-
      PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ)+outerRootLoss m P.lam σ κ η) := by
    simpa only [PolicyJetData.rootExponentAt,← hN,← hLam,outerRootLoss,R,add_assoc] using hybound
  have hg := two_root_gain_at_entry hR hC hx hy (P.policy c) (Q.policy c)
    (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ))
    (PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))
    H (outerRootLoss m P.lam σ κ η) β error hx' hy' hentry
  have hp0 : P.policy 0 = 0 := by rw [hprofileP]; exact profileExcess_zero P.Q P.ρ P.regular
  have hq0 : Q.policy 0 = 0 := by rw [hprofileQ]; exact profileExcess_zero Q.Q Q.ρ Q.regular
  have hcoeff : P.outerCoefficient Q c =
      2*11^(m+3)*(R^(outerGraphLoss m P.lam σ)*R^(-P.policy c-Q.policy c+H)) := by
    unfold PolicyJetData.outerCoefficient outerGraphLoss
    rw [haP,haQ,← hprofileP,← hprofileQ,hp0,hq0,hσP]
    rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
    congr 2
    dsimp [H]
    ring
  rw [hcoeff]
  change (2*11^(m+3)*(R^(outerGraphLoss m P.lam σ)*R^(-P.policy c-Q.policy c+H)))*
    (D*Real.sqrt (x*y)) ≤ _
  calc
    _ = (2*11^(m+3)*D)*R^(outerGraphLoss m P.lam σ)*
      (R^(-P.policy c-Q.policy c+H)*Real.sqrt (x*y)) := by ring
    _ ≤ (2*11^(m+3)*D)*R^(outerGraphLoss m P.lam σ)*
      (C*R^(-β+error+outerRootLoss m P.lam σ κ η)) := by
      apply mul_le_mul_of_nonneg_left hg
      dsimp [D]
      positivity
    _ = (2*11^(m+3)*D*C)*(R^(outerGraphLoss m P.lam σ)*
        R^(-β+error+outerRootLoss m P.lam σ κ η)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hR)]
      congr 2
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OuterAngularBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def outerEntryExponent {m : ℕ} (P Q : PolicyJetData m) (c : ℕ) (κ : ℝ) : ℝ :=
  min (PlanarFalconer.height P.policy 0 c) (PlanarFalconer.height Q.policy 0 c)-
    (PlanarFalconer.potential P.policy c P.t (10*sourcePolicyBlock P.N κ)+
      PlanarFalconer.potential Q.policy c Q.t (10*sourcePolicyBlock Q.N κ))/2
theorem exists_uniform_outer_angular_bound
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      ∀ c : ℕ, 4*c ≤ P.N → c+100*P.q < P.N →
      (∀ b ∈ P.outerList c, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b ∈ Q.outerList c, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      ((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
        outerGraphLoss m lam σ+ε)+((2:ℝ)^P.N)^(-T) := by
  obtain ⟨K,Lr,Zr,Nr,hK,hZr,hNr,hroot⟩ := exists_flexible_graph_child
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet
  have hJ := PlanarFalconer.sourceSmoothingLevels_pos hσ hκ
  have hσsmall : σ ≤ 1/100 := by linarith
  obtain ⟨L,Z,Ng,hL,hZ,hgraph⟩ := exists_outer_policy_graph_step hgnomonic m K
    hσ hσsmall hJ T φ Ψ hφ hΨ hpos hzero hV hΨV hsupp Lr
  let C : ℝ := (Zr/Z)^4*(2*4^(sourceSmoothingLevels σ κ+1))
  let D : ℝ := 2*11^(m+3)*(((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2)*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨Nc,hNc⟩ := Regularization.fixed_constant_absorbed hε D
  obtain ⟨Nq,hNq⟩ := exists_nat_gt (1/κ)
  refine ⟨K,L,Z,max (max Nr Ng) (max Nc Nq),hK,hZ,by omega,?_⟩
  intro P Q hN hLamP hLamQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ haP haQ htP htQ
    hlarge hiP hiQ hprofileP hprofileQ hcoverP hcoverQ c hc hwide hsepP hsepQ f g
  have hNrP : Nr ≤ P.N := by omega
  have hNrQ : Nr ≤ Q.N := by omega
  have hNgP : Ng ≤ P.N := by omega
  have hNcP : Nc ≤ P.N := by omega
  have hNqP : Nq ≤ P.N := by omega
  have hNP : (0:ℝ) < P.N := Nat.cast_pos.mpr P.N_pos
  have hkn : 1 < κ*(P.N:ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp (hNq.trans_le (Nat.cast_le.mpr hNqP))
    linarith
  have hqratioP : (sourcePolicyBlock P.N κ:ℝ)/P.N ≤ 2*κ := by
    have hh : (sourcePolicyBlock P.N κ:ℝ) < κ*P.N+1 := Nat.ceil_lt_add_one (by positivity)
    exact (div_le_iff₀ hNP).mpr (by linarith)
  have hqratioQ : (sourcePolicyBlock Q.N κ:ℝ)/Q.N ≤ 2*κ := by simpa only [← hN] using hqratioP
  have hwP : c+100*P.q < P.t := by simpa only [htP] using hwide
  have hwQ : c+100*Q.q < Q.t := by simpa only [htQ,hqQ,← hN,← hqP] using hwide
  have hbaseP : (P.t₀:ℝ) ≤ P.t+P.σ*P.N := by
    rw [htP,hσP]
    exact (Nat.cast_le.mpr P.base_N).trans (le_add_of_nonneg_right (by positivity))
  have hbaseQ : (Q.t₀:ℝ) ≤ Q.t+Q.σ*Q.N := by
    rw [htQ,hσQ]
    exact (Nat.cast_le.mpr Q.base_N).trans (le_add_of_nonneg_right (by positivity))
  let Pd := P.diagonal P.X P.X_length
  let Qd := Q.diagonal Q.X Q.X_length
  have hbP := hroot K L le_rfl hL Pd hLamP hσP hJP hqP hNrP hiP hprofileP hcoverP hbaseP c
    (by change P.a ≤ c; omega) hwP
  have hbQ := hroot K L le_rfl hL Qd hLamQ hσQ hJQ hqQ hNrQ hiQ hprofileQ hcoverQ hbaseQ c
    (by change Q.a ≤ c; omega) hwQ
  have heP := P.rootExponentAt_nonneg c hσ.le hκ hη.le
    (by simpa only [hLamP] using hlam) hqP hwP hqratioP hprofileP
  have heQ := Q.rootExponentAt_nonneg c hσ.le hκ hη.le
    (by simpa only [hLamQ] using hlam) hqQ hwQ hqratioQ hprofileQ
  have hp : Pd.graphChild K L c Ψ ≤ C*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η) := by
    change Pd.graphChild K L c Ψ ≤ (Zr/P.Z)^4*P.rootBoundAt c σ κ η at hbP
    rw [hZP] at hbP
    apply hbP.trans
    calc
      _ ≤ (Zr/Z)^4*((2*4^(sourceSmoothingLevels σ κ+1))*((2:ℝ)^P.N)^(P.rootExponentAt c σ κ η)) :=
        mul_le_mul_of_nonneg_left (P.rootBoundAt_le_single_power c σ κ η heP) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hq : Qd.graphChild K L c Ψ ≤ C*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η) := by
    change Qd.graphChild K L c Ψ ≤ (Zr/Q.Z)^4*Q.rootBoundAt c σ κ η at hbQ
    rw [hZQ] at hbQ
    apply hbQ.trans
    calc
      _ ≤ (Zr/Z)^4*((2*4^(sourceSmoothingLevels σ κ+1))*((2:ℝ)^Q.N)^(Q.rootExponentAt c σ κ η)) :=
        mul_le_mul_of_nonneg_left (Q.rootBoundAt_le_single_power c σ κ η heQ) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hp0 : 0 ≤ Pd.graphChild K L c Ψ := childJetStateMaximum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  have hq0 : 0 ≤ Qd.graphChild K L c Ψ := childJetStateMaximum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ψ
  have hg := hgraph P Q hN (hLamP.trans hLamQ.symm) hσP hσQ hJP hJQ hZP hZQ
    haP haQ htP htQ hNgP (by rw [hiP,hJP]; exact hJ) (by rw [hiQ,hJQ]; exact hJ)
    c hc hsepP hsepQ f g
  have hgain := outer_coefficient_two_root_gain (K := K) P Q hN (hLamP.trans hLamQ.symm)
    haP haQ hprofileP hprofileQ c σ κ η 0 (outerEntryExponent P Q c κ) C
    (Pd.graphChild K L c Ψ) (Qd.graphChild K L c Ψ) hσP hC hp0 hq0 hp hq (by simp [outerEntryExponent])
  apply hg.trans
  apply add_le_add _ le_rfl
  apply hgain.trans
  simp only [neg_zero,zero_add,hLamP]
  change D*((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ) ≤ _
  calc
    _ ≤ ((2:ℝ)^P.N)^ε*((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ) :=
      mul_le_mul_of_nonneg_right (hNc P.N hNcP) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileEntry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem regularized_profiles_entry {d : ℕ} (hd : 0 < d)
    (Q : Fin 2 → DyadicCube d) (ρ : Fin 2 → Measure (Space d))
    (m : Fin 2 → ℝ → ℝ) (N q : ℕ) {χ β lam : ℝ}
    (hreg : ∀ i, Regularization.RegularizedProfileData (Q i) (ρ i) N
      ((d:ℝ)/2+χ) lam (m i))
    (hχ : 0 < χ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hsmall : β+((d:ℝ)+4)*lam < χ/4)
    (hN : 0 < N) (hlarge : 2*(d:ℝ) ≤ β*N) (hq : 0 < q) (hqsmall : 4*q ≤ N) :
    let A := fun i => profileExcess (d := d) (m i) N
    ∃ c : ℕ, c < N ∧ β*N/(2*(d:ℝ)) ≤ (c:ℝ) ∧ (c:ℝ) < N/4 ∧
      c+q ≤ N ∧
      (∀ i n, c ≤ n → n ≤ N → β-(d:ℝ)/N ≤ A i n) ∧
      min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) ≤
        β+((d:ℝ)+4)*lam ∧
      (∀ i, 2*β-2*(d:ℝ)/N ≤ PlanarFalconer.potential (A i) c N q) ∧
      -A 0 c-A 1 c+
        min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c)+
        ((2*A 0 c-PlanarFalconer.potential (A 0) c N q)+
          (2*A 1 c-PlanarFalconer.potential (A 1) c N q))/2 ≤
        -β+((d:ℝ)+4)*lam+2*(d:ℝ)/N := by
  apply exists_assembly_entry (fun i => profileExcess (d := d) (m i) N) N q
    (Nat.cast_pos.mpr hd) hχ hβ (by positivity) hsmall hN hlarge hq hqsmall
  · intro i
    exact profileExcess_zero (Q i) (ρ i) (hreg i)
  · intro i n hn
    simpa only [add_sub_cancel_left] using
      profileExcess_envelope (Q i) (ρ i) (hreg i) hN hn
  · intro i a b ha hb
    exact profileExcess_lipschitz (Q i) (ρ i) (hreg i) hN b a hb ha
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.OuterEntryGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (sourcePolicyBlock)
 theorem exists_policy_profile_entry {m : ℕ} (P Q : PolicyJetData m)
    {χ β lam κ : ℝ} (hχ : 0 < χ) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hsmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hN : P.N = Q.N) (hLamP : P.lam = lam) (hLamQ : Q.lam = lam)
    (hsP : P.s = (m+3:ℕ)/2+χ) (hsQ : Q.s = (m+3:ℕ)/2+χ)
    (htP : P.t = P.N) (htQ : Q.t = Q.N)
    (hprofileP : P.policy = profileExcess (d := m+3) P.profile P.N)
    (hprofileQ : Q.policy = profileExcess (d := m+3) Q.profile Q.N)
    (hqP : P.q = sourcePolicyBlock P.N κ)
    (hlarge : 2*(m+3:ℕ) ≤ β*P.N)
    (hqsmall : 400*P.q ≤ P.N) :
    ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
      β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      (∀ n, c ≤ n → n ≤ P.N → β-(m+3:ℕ)/P.N ≤ P.policy n) ∧
      (∀ n, c ≤ n → n ≤ Q.N → β-(m+3:ℕ)/Q.N ≤ Q.policy n) ∧
      outerEntryExponent P Q c κ ≤ -β+((m+3:ℕ)+4)*lam+2*(m+3:ℕ)/P.N := by
  let cubes : Fin 2 → DyadicCube (m+3) := ![P.Q,Q.Q]
  let laws : Fin 2 → Measure (Space (m+3)) := ![P.ρ,Q.ρ]
  let profiles : Fin 2 → ℝ → ℝ := ![P.profile,Q.profile]
  have hp := P.regular
  have hq := Q.regular
  rw [hsP,hLamP] at hp
  rw [hsQ,hLamQ,← hN] at hq
  have hreg : ∀ i, Regularization.RegularizedProfileData (cubes i) (laws i) P.N
      ((m+3:ℕ)/2+χ) lam (profiles i) := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  obtain ⟨c,hcN,hclo,hchi,hcq,htail,hheight,hpot,hentry⟩ :=
    regularized_profiles_entry (by omega : 0 < m+3) cubes laws profiles P.N (10*P.q)
      hreg hχ hβ hlam hsmall P.N_pos hlarge (by have := P.q_pos; omega) (by omega)
  have hc4 : 4*c < P.N := by exact_mod_cast (show 4*(c:ℝ) < P.N by linarith)
  refine ⟨c,by omega,by have := P.q_pos; omega,hclo,?_,?_,?_⟩
  · intro n hcn hn
    simpa only [profiles,Matrix.cons_val_zero,← hprofileP] using htail 0 n hcn hn
  · intro n hcn hn
    have hh := htail 1 n hcn (by omega : n ≤ P.N)
    rw [hprofileQ,← hN]
    simpa only [profiles,Matrix.cons_val_one,Matrix.cons_val_zero] using hh
  · change -profileExcess (d := m+3) P.profile P.N c-
      profileExcess (d := m+3) Q.profile P.N c+
      min (PlanarFalconer.height (profileExcess (d := m+3) P.profile P.N) 0 c)
        (PlanarFalconer.height (profileExcess (d := m+3) Q.profile P.N) 0 c)+
      ((2*profileExcess (d := m+3) P.profile P.N c-
        PlanarFalconer.potential (profileExcess (d := m+3) P.profile P.N) c P.N (10*P.q))+
        (2*profileExcess (d := m+3) Q.profile P.N c-
        PlanarFalconer.potential (profileExcess (d := m+3) Q.profile P.N) c P.N (10*P.q)))/2 ≤ _ at hentry
    unfold outerEntryExponent
    rw [hprofileP,hprofileQ,htP,htQ,← hN,← hqP]
    convert hentry using 1
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OuterAngularDecay
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem exists_uniform_outer_angular_decay
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    {χ β : ℝ} (hχ : 0 < χ) (hβ : 0 < β)
    (hκsmall : κ ≤ 1/1000) (hTβ : β/2 ≤ T)
    (hentrySmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hdecay : ((m+3:ℕ)+4)*lam+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ ≤ β/8)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ) :
    ∃ (K L : ℕ) (Z : ℝ) (N₀ : ℕ), minJet ≤ K ∧ 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.s = (m+3:ℕ)/2+χ → Q.s = (m+3:ℕ)/2+χ →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      (∀ b, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
        β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      ∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
      independentAngularEnergy P.a P.t Ψ
        (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
          (profileModelMass P.profile P.N P.a)
          (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
        (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
          (profileModelMass Q.profile Q.N Q.a)
          (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤
      ((2:ℝ)^P.N)^(-β/4) := by
  obtain ⟨K,L,Z,Nb,hK,hZ,hNb,hbound⟩ := exists_uniform_outer_angular_bound
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp minJet (by positivity : 0 < β/8)
  obtain ⟨Nmass,hNmass⟩ := exists_nat_gt (8*((m+3:ℕ):ℝ)/β)
  obtain ⟨Nq,hNq⟩ := exists_nat_gt (1/κ)
  obtain ⟨Nc,hNc⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < β/4) 2
  refine ⟨K,L,Z,max (max Nb Nmass) (max Nq Nc),hK,hZ,by omega,?_⟩
  intro P Q hN hLamP hLamQ hsP hsQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ
    haP haQ htP htQ hlarge hiP hiQ hprofileP hprofileQ hcoverP hcoverQ hsepP hsepQ
  have hNbP : Nb ≤ P.N := by omega
  have hNmP : Nmass ≤ P.N := by omega
  have hNqP : Nq ≤ P.N := by omega
  have hNcP : Nc ≤ P.N := by omega
  have hNP : (0:ℝ) < P.N := Nat.cast_pos.mpr P.N_pos
  have hmass : 8*((m+3:ℕ):ℝ) < β*P.N := by
    simpa only [mul_comm] using (div_lt_iff₀ hβ).mp (hNmass.trans_le (Nat.cast_le.mpr hNmP))
  have hmass' : 2*((m+3:ℕ):ℝ)/P.N ≤ β/4 :=
    (div_le_iff₀ hNP).mpr (by linarith)
  have hkn : 1 < κ*(P.N:ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp (hNq.trans_le (Nat.cast_le.mpr hNqP))
    linarith
  have hqr : (P.q:ℝ) ≤ 2*κ*P.N := by
    rw [hqP]
    have hh : (sourcePolicyBlock P.N κ:ℝ) < κ*P.N+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hsmallq : 400*P.q ≤ P.N := by
    have hh : 400*(P.q:ℝ) ≤ P.N := by
      have hk := mul_le_mul_of_nonneg_right hκsmall hNP.le
      linarith
    exact_mod_cast hh
  obtain ⟨c,hc,hwide,hclo,htailP,htailQ,hentry⟩ := exists_policy_profile_entry P Q
    hχ hβ hlam hentrySmall hN hLamP hLamQ hsP hsQ htP htQ hprofileP hprofileQ hqP
    (by linarith : 2*((m+3:ℕ):ℝ) ≤ β*P.N) hsmallq
  refine ⟨c,hc,hwide,hclo,?_⟩
  intro f g
  have hb := hbound P Q hN hLamP hLamQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ
    haP haQ htP htQ hNbP hiP hiQ hprofileP hprofileQ hcoverP hcoverQ
    c hc hwide (fun b _ => hsepP b) (fun b _ => hsepQ b) f g
  have hexp : outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
      outerGraphLoss m lam σ+β/8 ≤ -β/2 := by linarith
  have hR : 1 ≤ (2:ℝ)^P.N := one_le_pow₀ (by norm_num)
  calc
    _ ≤ ((2:ℝ)^P.N)^(outerEntryExponent P Q c κ+outerRootLoss m lam σ κ η+
        outerGraphLoss m lam σ+β/8)+((2:ℝ)^P.N)^(-T) := hb
    _ ≤ ((2:ℝ)^P.N)^(-β/2)+((2:ℝ)^P.N)^(-β/2) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hR hexp)
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
    _ = 2*((2:ℝ)^P.N)^(-β/2) := by ring
    _ ≤ ((2:ℝ)^P.N)^(β/4)*((2:ℝ)^P.N)^(-β/2) :=
      mul_le_mul_of_nonneg_right (hNc P.N hNcP) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.TwoProfileDerivatives
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
theorem uniform_two_profile_derivatives (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q₁ Q₂ : DyadicCube d) (ρ₁ ρ₂ : Measure (Space d)) (f₁ f₂ : ℝ → ℝ)
        (J i L : ℕ) (F G : Finset PolicyDescriptor)
        (S₁ S₂ : PolicyDescriptor → Finset (Sphere d)),
      F.card ≤ (N+1)^P → G.card ≤ (N+1)^P →
      (∀ b ∈ F, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ G, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x y k, k ≤ K → ∀ w : Space d,
        ‖iteratedFDeriv ℝ k (fun t =>
          (descriptorAmbientProduct Q₁ ρ₁ f₁ N σ J i F S₁ x t : ℂ)*
          (descriptorAmbientProduct Q₂ ρ₂ f₂ N σ J i G S₂ y t : ℂ)) w‖ ≤
          (2:ℝ)^K*(descriptorDerivativeScale N σ L)^k := by
  obtain ⟨N₀,hN₀⟩ := uniform_descriptor_global_scale d K P hσ
  refine ⟨N₀,?_⟩
  intro N hN Q₁ Q₂ ρ₁ ρ₂ f₁ f₂ J i L F G S₁ S₂ hF hG hFL hGL hsepF hsepG x y k hk w
  exact equal_scale_product_derivatives
    (zero_le_one.trans (descriptorDerivativeScale_ge_one N hσ.le L)) _ _
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q₁ ρ₁ f₁ N σ J i F S₁ x))
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q₂ ρ₂ f₂ N σ J i G S₂ y))
    (fun l hl z => hN₀ N hN Q₁ ρ₁ f₁ J i L F S₁ hF hFL hsepF x z l hl)
    (fun l hl z => hN₀ N hN Q₂ ρ₂ f₂ J i L G S₂ hG hGL hsepG y z l hl)
    k hk w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileInverseCost
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_two_profile_root_shell_cost (m k : ℕ) (A B : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F G : Finset PolicyDescriptor) (L : ℕ),
      descriptorInverseShellCost (descriptorRootSymbol (m+1) F L)
        (descriptorRootSymbol (m+1) G L) k A B 1 1 U δ W hδ hW ≤
        C*((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) := by
  let c : Fin (k+1) → ℝ := fun j => MaskJetExpansion.inverseMultiplicity (m+2) j.val
  let b : Fin (k+1) → ℝ := fun j =>
    ((|U*A j| *|U*B j| *|(1:ℝ)⁻¹| *|(1:ℝ)⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
      (spatialFourierCost (d := m+3) δ W hδ hW j.val)^2
  let C₁ : ℝ := ∑ j, c j
  let C₂ : ℝ := ∑ j, b j
  have hc (j) : 0 ≤ c j := Nat.cast_nonneg _
  have hb (j) : 0 ≤ b j := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun j _ => hc j)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨C₁^2*C₂,mul_nonneg (sq_nonneg _) hC₂,?_⟩
  intro F G L
  let f := descriptorRootSymbol (m+1) F L
  let g := descriptorRootSymbol (m+1) G L
  let I := DescriptorInverseFamilyIndex f g k
  let Q : ℝ := ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.le_add_right 1 _
  have hcard : (Fintype.card I : ℝ) ≤ C₁*Q^(2*k) := by
    have he : (Fintype.card I : ℝ) = ∑ j : Fin (k+1), c j*Q^(2*j.val) := by
      simp only [I,DescriptorInverseFamilyIndex,Fintype.card_sigma,card_descriptorInverseIndex,
        Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,c,Q]
    rw [he]
    dsimp only [C₁]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hc j)
    exact pow_le_pow_right₀ hQ (by have := j.isLt; omega)
  have hsum : (∑ z : I, b z.1) ≤ (Fintype.card I:ℝ)*C₂ := by
    calc
      _ ≤ ∑ _z : I, C₂ := Finset.sum_le_sum (fun z _ =>
        Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ z.1))
      _ = _ := by simp
  have hcost : descriptorInverseShellCost f g k A B 1 1 U δ W hδ hW ≤
      (Fintype.card I:ℝ)^2*C₂ := by
    change (Fintype.card I:ℝ)*(∑ z : I, b z.1) ≤ _
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)
  apply hcost.trans
  calc
    _ ≤ (C₁*Q^(2*k))^2*C₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC₂
    _ = (C₁^2*C₂)*Q^(4*k) := by
      rw [mul_pow,← pow_mul]
      have he : 2*k*2 = 4*k := by omega
      rw [he]
      ring
theorem eventual_two_profile_root_shell_cost (m k : ℕ) (A B : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F G : Finset PolicyDescriptor) (L : ℕ),
      F.card ≤ (N+1)^4 → G.card ≤ (N+1)^4 →
      descriptorInverseShellCost (descriptorRootSymbol (m+1) F L)
        (descriptorRootSymbol (m+1) G L) k A B 1 1 U δ W hδ hW ≤ ((2:ℝ)^N)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_two_profile_root_shell_cost m k A B U δ W hδ hW
  let H : ℝ := 1+4*(m+3:ℕ)
  obtain ⟨N₁,hN₁⟩ := PlanarFalconer.fixed_polynomial_subpower (16*k) (half_pos hε)
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed (half_pos hε) (C*H^(4*k))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN F G L hF hG
  have hx : (1:ℝ) ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hX : (1:ℝ) ≤ ((N:ℝ)+1)^4 := one_le_pow₀ hx
  have hFc : (F.card:ℝ) ≤ ((N:ℝ)+1)^4 := by exact_mod_cast hF
  have hGc : (G.card:ℝ) ≤ ((N:ℝ)+1)^4 := by exact_mod_cast hG
  have hM : (0:ℝ) ≤ (m+3:ℕ) := Nat.cast_nonneg _
  have hQ : ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ) ≤ H*((N:ℝ)+1)^4 := by
    dsimp [H]
    push_cast at hM ⊢
    calc
      _ ≤ 1+(2+((N:ℝ)+1)^4+((N:ℝ)+1)^4)*((m:ℝ)+3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hX)]
  have hp : ((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) ≤
      H^(4*k)*((N:ℝ)+1)^(16*k) := by
    calc
      _ ≤ (H*((N:ℝ)+1)^4)^(4*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by rw [mul_pow,← pow_mul]; congr 2; omega
  calc
    _ ≤ C*((1+(2+F.card+G.card)*(m+3):ℕ):ℝ)^(4*k) := hbound F G L
    _ ≤ (C*H^(4*k))*((N:ℝ)+1)^(16*k) := by
      exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)
    _ ≤ (C*H^(4*k))*(4*(N:ℝ)+1)^(16*k) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((2:ℝ)^N)^(ε/2)*((2:ℝ)^N)^(ε/2) :=
      mul_le_mul (hN₂ N ((le_max_right _ _).trans hN))
        (hN₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileInverse
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem two_profile_expansion (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3)))
    (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (x y : Space (m+3)) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) j e =
      ∑ a : DescriptorInverseIndex f g j,
        ((descriptorInverseWeight f g j N σ a*(U*A)*(V*B)*Af⁻¹*Ag⁻¹ : ℝ) : ℂ)*
          ((T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U x e *
            (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V y e) := by
  let k := descriptorInverseSeed f g
  let r := descriptorInverseRadius f g N σ
  let F₁ := f.seedMask Q₁ ρ₁ profile₁ N σ J i S₁
  let F₂ := g.seedMask Q₂ ρ₂ profile₂ N σ J i S₂
  let H := fun z => (∏ l, (f.seedJet l).scaledValue (f.seedRadius N σ l) (F₁ l x) z)*
    (∏ l, (g.seedJet l).scaledValue (g.seedRadius N σ l) (F₂ l y) z)
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (f.seedMask_smooth Q₁ ρ₁ profile₁ N σ J i S₁ l x))).mul
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (g.seedMask_smooth Q₂ ρ₂ profile₂ N σ J i S₂ l y)))
  have heq : (fun z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
      g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) =
      fun z => ((f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ)))*H z := by
    funext z
    rw [f.ambient_eq_seedProduct,g.ambient_eq_seedProduct]
    dsimp only [H,F₁,F₂]
    ring
  rw [heq,localInverseAmplitude_const_mul m j _ H hH]
  have hinv := seededJetSeparation_exact m j k r
    (fun l => (descriptorInverseRadius_pos f g hD N σ l).ne') F₁ F₂
    (f.seedMask_smooth Q₁ ρ₁ profile₁ N σ J i S₁)
    (g.seedMask_smooth Q₂ ρ₂ profile₂ N σ J i S₂) x y e
  change localInverseAmplitude m H j e = _ at hinv
  rw [hinv]
  change (f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ))*
    (∑ a : DescriptorInverseIndex f g j,
      (descriptorInverseWeight f g j N σ a : ℂ)*
        (descriptorInverseSeparation f g j Q₁ ρ₁ profile₁ N σ J i S₁).left a x e *
        (descriptorInverseSeparation f g j Q₂ ρ₂ profile₂ N σ J i S₂).right a y e) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hl := T.left_restore Q₁ ρ₁ profile₁ N σ J i S₁ hU hA a x e
  have hr := T.right_restore Q₂ ρ₂ profile₂ N σ J i S₂ hV hB a y e
  simp only [Complex.ofReal_mul]
  calc
    _ = ((Af⁻¹ : ℝ) : ℂ)*((Ag⁻¹ : ℝ) : ℂ)*
        (descriptorInverseWeight f g j N σ a : ℂ)*
        (f.spatial x*(descriptorInverseSeparation f g j Q₁ ρ₁ profile₁ N σ J i S₁).left a x e)*
        (g.spatial y*(descriptorInverseSeparation f g j Q₂ ρ₂ profile₂ N σ J i S₂).right a y e) := by ring
    _ = _ := by rw [← hl,← hr]; simp only [Complex.ofReal_mul]; ring
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.TwoProfileInverseIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_1766 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem two_profile_integration (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3)))
    (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
                g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
          ∂sphereMeasure (m+3) ∂μ.prod ν =
      ∑ a : DescriptorInverseIndex f g j, (T.coefficient N σ Af Ag U V a : ℂ) *
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW j)
          (spatialEndpointFamily μ M s ((T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
          (spatialEndpointFamily ν P s
            (fun x w => star ((T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V x w))) r := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ V
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U V a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₁ := (descriptorJetBound (m+3) (KL+2*j))^(KL+2*j)*U⁻¹
  let C₂ := (descriptorJetBound (m+3) (KR+2*j))^(KR+2*j)*V⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ V
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₁ :=
    (T.left a).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₂ :=
    (T.right a).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hV x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₁ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1766 (b a) (c a) (hb a) (hc a) hC₁ (hbB a) (hcC a) r z
  have he (z : Space (m+3) × Space (m+3)) :
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
                g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
          ∂sphereMeasure (m+3)) = ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.two_profile_expansion hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag hU hV]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun a _ => (hi a).const_mul (α a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  have hsep' := spatial_inverse_sphere_separation δ W hδ hW j hs μ ν hsep M P
    (b a) (fun x w => star (c a x w)) (hb a) (continuous_star.measurable.comp (hc a))
    hC₁ (hbB a) (fun x w => (norm_star _).le.trans (hcC a x w)) r
  simp only [star_star] at hsep'
  calc
    _ = α a*((M⁻¹*P⁻¹) • ∫ z, Z a z ∂μ.prod ν) := by
      simp only [Complex.real_smul]; ring
    _ = _ := by rw [hsep']; rfl
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileInverseIntegrable
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_1767 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
public noncomputable def twoProfilePairIntegral (_T : DescriptorInverseSymbols f g j R A B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag s : ℝ) (μ ν : Measure (Space (m+3))) (M P r : ℝ) : ℂ :=
  (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w
        ∂sphereMeasure (m+3) ∂μ.prod ν
theorem two_profile_original_term_integrable (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (scaledInverseTerm m j s r
      (fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z)) (μ.prod ν) := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q₁ ρ₁ profile₁ N σ J i S₁ U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q₂ ρ₂ profile₂ N σ J i S₂ U
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U U a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₀ := (descriptorJetBound (m+3) (K+2*j))^(K+2*j)*U⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₀ :=
    (T.left a).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₀ :=
    (T.right a).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      hsep (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₀ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1767 (b a) (c a) (hb a) (hc a) hC₀ (hbB a) (hcC a) r z
  have he : scaledInverseTerm m j s r
      (fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
        g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z) =
      fun z => ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    funext z
    unfold scaledInverseTerm
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
              g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.two_profile_expansion hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag hU hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun a _ => (hi a).const_mul (α a))
end DescriptorInverseSymbols
theorem two_profile_scaled_inverse_integrable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (fun z : Space (m+3) × Space (m+3) =>
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t)) (μ.prod ν) := by
  let V := fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
    g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z
  have hi (j : Fin (k+1)) : Integrable (scaledInverseTerm m j.val s r V) (μ.prod ν) :=
    (T j).two_profile_original_term_integrable hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
      Af Ag hU δ hδ s μ ν hsep r
  have hs : Integrable (fun z => ∑ j ∈ Finset.range (k+1),
      (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
        scaledInverseTerm m j s r V z) (μ.prod ν) := by
    apply integrable_finsetSum
    intro j hj
    exact (hi ⟨j,Finset.mem_range.mp hj⟩).const_mul _
  apply hs.congr
  filter_upwards with z
  exact (scaledWeightedInverseSum_eq_terms m k s r V z).symm
theorem two_profile_scaled_inverse_integration {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (M P r : ℝ) :
    (M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν) =
      ∑ j : Fin (k+1), (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j.val)⁻¹ : ℝ) : ℂ)*
        (T j).twoProfilePairIntegral Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ Af Ag s μ ν M P r := by
  let V := fun x y z => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af x z *
    g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag y z
  have hi (j : Fin (k+1)) : Integrable (scaledInverseTerm m j.val s r V) (μ.prod ν) :=
    (T j).two_profile_original_term_integrable hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
      Af Ag hU δ hδ s μ ν hsep r
  change (M⁻¹*P⁻¹) • (∫ z, scaledWeightedInverseSum m k s r (z.1-z.2) (V z.1 z.2) ∂μ.prod ν) = _
  simp_rw [scaledWeightedInverseSum_eq_terms,← Fin.sum_univ_eq_sum_range]
  rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,← mul_smul_comm]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoProfileInverseShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public noncomputable def twoProfileInverseNormalizedSum {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) (M P a v r : ℝ) : ℂ :=
  ∑ z : DescriptorInverseFamilyIndex f g k,
    ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
      (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
      ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ)*
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW z.1.val)
          (spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
          (spatialEndpointFamily ν P s
            (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w))) r
theorem two_profile_inverse_family_shell_integrable {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    Integrable (fun r => ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
      Af Ag U δ W hδ hW s μ ν M P a v r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  unfold twoProfileInverseNormalizedSum
  let C₀ (z : DescriptorInverseFamilyIndex f g k) :=
    (descriptorJetBound (m+3) (K+2*z.1.val))^(K+2*z.1.val)*U⁻¹
  have hC₀ (z : DescriptorInverseFamilyIndex f g k) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_sum_integrable (ι := DescriptorInverseFamilyIndex f g k) Finset.univ a v Ψ δ W hδ hW (fun (z : DescriptorInverseFamilyIndex f g k) => z.1.val)
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily ν P s
      (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w)))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable μ M s _
      (((T z.1).left z.2).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((T z.1).right z.2).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U)))
    (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*μ.real univ/M) (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*ν.real univ/P)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le μ hM s _
      (((T z.1).left z.2).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((T z.1).right z.2).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ))
    (fun z => (|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact (T z.1).normalized_coefficient_le (h := (((m+2:ℕ):ℝ)/2)) hD N σ Af Ag U hE hDE hFE hGE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
theorem two_profile_inverse_family_shell_le {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (energy : ℝ)
    (henergy : ∀ (u : DescriptorJetSymbol (m+1) (K+2*k) R F D)
      (w : DescriptorJetSymbol (m+1) (K+2*k) R G D),
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
        (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy) :
    (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (Fintype.card (DescriptorInverseFamilyIndex f g k) : ℝ)*
        ∑ z : DescriptorInverseFamilyIndex f g k,
          ((|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
            ((spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2*
              energy) := by
  unfold twoProfileInverseNormalizedSum
  let C₀ (z : DescriptorInverseFamilyIndex f g k) :=
    (descriptorJetBound (m+3) (K+2*z.1.val))^(K+2*z.1.val)*U⁻¹
  have hC₀ (z : DescriptorInverseFamilyIndex f g k) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_le (ι := DescriptorInverseFamilyIndex f g k) Finset.univ a v Ψ δ W hδ hW (fun (z : DescriptorInverseFamilyIndex f g k) => z.1.val)
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily μ M s (((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) => spatialEndpointFamily ν P s
      (fun x w => star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w)))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable μ M s _
      (((T z.1).left z.2).value_measurable Q₁ ρ₁ profile₁ N σ J i S₁ U))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((T z.1).right z.2).value_measurable Q₂ ρ₂ profile₂ N σ J i S₂ U)))
    (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*μ.real univ/M) (fun (z : DescriptorInverseFamilyIndex f g k) => C₀ z*ν.real univ/P)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le μ hM s _
      (((T z.1).left z.2).value_norm_le Q₁ ρ₁ profile₁ N σ J i S₁ hF hU))
    (fun (z : DescriptorInverseFamilyIndex f g k) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((T z.1).right z.2).value_norm_le Q₂ ρ₂ profile₂ N σ J i S₂ hG hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ))
    (fun z => (|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))
    (fun _ => energy)
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact (T z.1).normalized_coefficient_le (h := (((m+2:ℕ):ℝ)/2)) hD N σ Af Ag U hE hDE hFE hGE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
  · intro z _ ξ
    have hK : K+2*z.1.val ≤ K+2*k := by have := z.1.isLt; omega
    have hb := henergy
      ((((T z.1).left z.2).spatialFourier s ξ).relax hK le_rfl hD.le le_rfl)
      ((((T z.1).right z.2).conj.spatialFourier s ξ).relax hK le_rfl hD.le le_rfl)
    simp only [DescriptorJetSymbol.relax_value] at hb
    have hf : (((T z.1).left z.2).spatialFourier s ξ).value Q₁ ρ₁ profile₁ N σ J i S₁ U =
        fun x w => spatialFourierPhase s ξ x*((T z.1).left z.2).value Q₁ ρ₁ profile₁ N σ J i S₁ U x w := by
      funext x w
      exact DescriptorJetSymbol.spatialFourier_value _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hg : (((T z.1).right z.2).conj.spatialFourier s ξ).value Q₂ ρ₂ profile₂ N σ J i S₂ U =
        fun x w => spatialFourierPhase s ξ x*star (((T z.1).right z.2).value Q₂ ρ₂ profile₂ N σ J i S₂ U x w) := by
      funext x w
      rw [DescriptorJetSymbol.spatialFourier_value,DescriptorJetSymbol.conj_value]
    rw [hf,hg] at hb
    exact hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileInverseScalar
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem two_profile_inverse_normalized_sum_eq {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D} (k R : ℕ)
    (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P a v r : ℝ) :
    ((M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      scaledWeightedInverseSum m k s r (z.1-z.2)
        (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
          g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν)) /
      (((2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) : ℝ) : ℂ) =
      twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r := by
  rw [two_profile_scaled_inverse_integration k R A B T hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG
    Af Ag hU δ hδ s μ ν (hsep.mono fun _ hz => hz.1) M P r,Finset.sum_div]
  unfold twoProfileInverseNormalizedSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [DescriptorInverseSymbols.twoProfilePairIntegral,
    (T j).two_profile_integration hD (hA j) (hB j) Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hF hG Af Ag hU hU
      δ W hδ hW hs μ ν hsep M P r,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  ring
theorem scalar_shell_of_two_profile_inverse {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (hD : 0 < D) (hA : ∀ j, 0 < A j) (hB : ∀ j, 0 < B j)
    (Q₁ Q₂ : DyadicCube (m+3)) (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E) (hDE : D ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hGE : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    {s : ℝ} (hs : 0 < s) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0) (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (energy : ℝ)
    (henergy : ∀ (u : DescriptorJetSymbol (m+1) (K+2*k) R F D)
      (w : DescriptorJetSymbol (m+1) (K+2*k) R G D),
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
        (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy)
    (H : ℝ → ℂ) (hH : Measurable H) {ε : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖H r-(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
        scaledWeightedInverseSum m k s r (z.1-z.2)
          (fun t => f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ Af z.1 t *
            g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ Ag z.2 t) ∂μ.prod ν)‖ ≤ ε) :
    IntegrableOn (fun r => ‖H r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖H r‖^2) ≤
        2*(descriptorInverseShellCost f g k A B Af Ag U δ W hδ hW *
          energy) +
        2*(2:ℝ)^(v-a)*ε^2*(PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hi := two_profile_inverse_family_shell_integrable k R A B T hD Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU hE hDE hFE hGE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb := two_profile_inverse_family_shell_le k R A B T hD Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU hE hDE hFE hGE δ W hδ hW s μ ν hM hP a v Ψ hregime energy henergy
  have hb' : (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
        Af Ag U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      descriptorInverseShellCost f g k A B Af Ag U δ W hδ hW *
        energy := by
    apply hb.trans_eq
    unfold descriptorInverseShellCost
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  apply scalar_shell_of_stationary_approximation (m+3) a v Ψ hΨ hpos hzero hone H
    (twoProfileInverseNormalizedSum k R A B T Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
      Af Ag U δ W hδ hW s μ ν M P a v) hH hi _ hb'
  filter_upwards [herr] with r hr
  rw [← two_profile_inverse_normalized_sum_eq k R A B T hD hA hB Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂
    hF hG Af Ag hU δ W hδ hW hs μ ν hsep M P a v r]
  have he : (v-a)*(((m+3:ℕ):ℝ)-1)/2 = (v-a)*(((m+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  rw [he,mul_div_cancel₀ _ (by exact_mod_cast
    (ne_of_gt (show 0 < (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) by positivity)))]
  exact hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.EndpointWeightedDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def endpointDistanceWeight {d : ℕ} (s : ℝ)
    (B C : Space d → Space d → ℝ) (z : Space d × Space d) : ℝ :=
  (dist z.1 z.2/s)^(-(((d:ℝ)-1)/2)) *
    B z.1 (NormedSpace.normalize (z.1-z.2)) * C z.2 (NormedSpace.normalize (z.1-z.2))
public noncomputable def endpointWeightedDistance {d : ℕ} (μ ν : Measure (Space d))
    (M P s : ℝ) (B C : Space d → Space d → ℝ) : Measure ℝ :=
  ((μ.prod ν).withDensity (fun z => ENNReal.ofReal
    ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z))).map (fun z => dist z.1 z.2)
 theorem endpointDistanceWeight_measurable {d : ℕ} (s : ℝ)
    (B C : Space d → Space d → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C)) :
    Measurable (endpointDistanceWeight s B C) := by
  have hn : Measurable (fun z : Space d × Space d => NormedSpace.normalize (z.1-z.2)) := by
    unfold NormedSpace.normalize
    fun_prop
  exact (((measurable_fst.dist measurable_snd).div_const s).pow_const _).mul
    (hB.comp (measurable_fst.prodMk hn)) |>.mul (hC.comp (measurable_snd.prodMk hn))
 theorem endpointDistanceWeight_nonneg {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, 0 ≤ B x w) (hC : ∀ x w, 0 ≤ C x w) (z : Space d × Space d) :
    0 ≤ endpointDistanceWeight s B C z :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg dist_nonneg hs) _) (hB _ _)) (hC _ _)
 theorem endpointDistanceWeight_bound {d : ℕ} (hd : 1 ≤ d) {s δ : ℝ} (hδ : 0 < δ)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, B x w ∈ Icc (0:ℝ) 1) (hC : ∀ x w, C x w ∈ Icc (0:ℝ) 1)
    (z : Space d × Space d) (hz : δ ≤ dist z.1 z.2/s) :
    endpointDistanceWeight s B C z ≤ δ^(-(((d:ℝ)-1)/2)) := by
  have hr : 0 ≤ (dist z.1 z.2/s)^(-(((d:ℝ)-1)/2)) := Real.rpow_nonneg (hδ.trans_le hz).le _
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply (mul_le_of_le_one_right (mul_nonneg hr (hB _ _).1) (hC _ _).2).trans
  exact (mul_le_of_le_one_right hr (hB _ _).2).trans
    (Real.rpow_le_rpow_of_nonpos hδ hz (by linarith))
 theorem endpointWeightedDistance_finite {d : ℕ} (hd : 1 ≤ d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P s δ : ℝ} (hM : 0 < M) (hP : 0 < P) (hδ : 0 < δ)
    (B C : Space d → Space d → ℝ)
    (hB : ∀ x w, B x w ∈ Icc (0:ℝ) 1) (hC : ∀ x w, C x w ∈ Icc (0:ℝ) 1)
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) :
    IsFiniteMeasure (endpointWeightedDistance μ ν M P s B C) := by
  have hbound : ∀ᵐ z ∂μ.prod ν,
      ENNReal.ofReal ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z) ≤
        ENNReal.ofReal ((M⁻¹*P⁻¹)*δ^(-(((d:ℝ)-1)/2))) := by
    filter_upwards [hsep] with z hz
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (endpointDistanceWeight_bound hd hδ B C hB hC z hz) (by positivity))
  let := finite_withDensity_of_bounded (μ.prod ν) _ ENNReal.ofReal_lt_top hbound
  unfold endpointWeightedDistance
  infer_instance
 theorem endpointWeightedDistance_fourier (n : ℕ)
    (μ ν : Measure (Space (n+3))) {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    {s : ℝ} (hs : 0 < s) (B C : Space (n+3) → Space (n+3) → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C))
    (hB0 : ∀ x w, 0 ≤ B x w) (hC0 : ∀ x w, 0 ≤ C x w) (r : ℝ) :
    charFun (endpointWeightedDistance μ ν M P s B C) r =
      (M⁻¹*P⁻¹) • ∫ z, scaledDistanceKernel n s r
        (fun x y w => (B x w : ℂ)*(C y w : ℂ)) z ∂μ.prod ν := by
  rw [charFun_apply_real,endpointWeightedDistance,integral_map (by fun_prop) (by fun_prop)]
  have hw : Measurable (fun z => ENNReal.ofReal
      ((M⁻¹*P⁻¹)*endpointDistanceWeight s B C z)) :=
    ((endpointDistanceWeight_measurable s B C hB hC).const_mul _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (endpointDistanceWeight_nonneg hs.le B C hB0 hC0 z))]
  have he : -((((n+3:ℕ):ℝ)-1)/2) = -(((n+2:ℕ):ℝ)/2) := by push_cast; ring
  simp only [endpointDistanceWeight,scaledDistanceKernel,he,Complex.real_smul,Complex.ofReal_mul]
  push_cast
  ring_nf
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoProfileMaskedShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
 theorem exists_two_profile_masked_shell_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ k : ℕ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ L : ℕ,
      ∃ A B : Fin (k+1) → ℝ, (∀ j, 1 ≤ A j) ∧ (∀ j, 1 ≤ B j) ∧
      ∀ R E δ W C₀ : ℝ, 1 ≤ R → 1 ≤ E → E ≤ R^2 → ∀ (hδ : 0 < δ) (hW : 0 < W), 1 ≤ C₀ →
      ∀ (Q₁ Q₂ : DyadicCube (n+3)) (ρ₁ ρ₂ : Measure (Space (n+3)))
        (profile₁ profile₂ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
        (F G : Finset PolicyDescriptor) (S₁ S₂ : PolicyDescriptor → Finset (Sphere (n+3))),
      (∀ b ∈ F, ∀ w ∈ S₁ b, ∀ z ∈ S₁ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ G, ∀ w ∈ S₂ b, ∀ z ∈ S₂ b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      (∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      ∀ (μ ν : Measure (Space (n+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (M P s : ℝ), 0 < M → 0 < P → 0 < s →
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ x y l, l ≤ 2*(k+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ l (fun t =>
          (descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁ x t : ℂ)*
          (descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂ y t : ℂ)) w‖ ≤ C₀*E^l) →
      ∀ U : ℝ, 0 < U → ∀ (a v : ℝ) (Ψ : ℝ → ℝ),
      Measurable Ψ → (∀ x, 0 ≤ Ψ x) → (∀ x ≤ 0, Ψ x = 0) →
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) →
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        ∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ energy : ℝ,
      (∀ (u : DescriptorJetSymbol (n+1) (2*k) L F 1)
        (w : DescriptorJetSymbol (n+1) (2*k) L G 1),
        independentAngularEnergy a v Ψ
          (fun z => endpointTransform μ M (u.value Q₁ ρ₁ profile₁ N σ J i S₁ U) z.1 z.2)
          (fun z => endpointTransform ν P (w.value Q₂ ρ₂ profile₂ N σ J i S₂ U) z.1 z.2) ≤ energy) →
      let f := descriptorRootSymbol (n+1) F (L+2*k)
      let g := descriptorRootSymbol (n+1) G (L+2*k)
      let left := descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁
      let right := descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂
      (2:ℝ)^(-a) * (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
        ‖charFun (endpointWeightedDistance μ ν M P s left right) r‖^2) ≤
        2*(descriptorInverseShellCost f g k A B 1 1 U δ W hδ hW*energy)+
        2*(2:ℝ)^(v-a)*
          (|M⁻¹*P⁻¹| *((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C₀*R^(-T))*(μ.prod ν).real univ))^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  obtain ⟨k,A₀,hA₀,hrem⟩ := exists_integrated_scaled_inverse_order hgnomonic hquadratic n (T := T) hκ
  refine ⟨k,A₀,hA₀,?_⟩
  intro L
  choose A B hA hB hfamily using fun j : Fin (k+1) => exists_descriptorInverseSymbols n j.val L
  refine ⟨A,B,hA,hB,?_⟩
  intro R E δ W C₀ hR hE hER hδ hW hC₀ Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i F G S₁ S₂
    hsepF hsepG hFE hGE μ ν _ _ M P s hM hP hs hsep hnear hderiv U hU a v Ψ hΨ hpos hzero hone _
    hregime hfreq energy henergy
  let f := descriptorRootSymbol (n+1) F (L+2*k)
  let g := descriptorRootSymbol (n+1) G (L+2*k)
  let family (j : Fin (k+1)) : DescriptorInverseSymbols f g j.val L (A j) (B j) :=
    Classical.choice (hfamily j 0 0 (L+2*k) F G 1 f g (by norm_num) (by have := j.isLt; omega))
  let left := descriptorAmbientProduct Q₁ ρ₁ profile₁ N σ J i F S₁
  let right := descriptorAmbientProduct Q₂ ρ₂ profile₂ N σ J i G S₂
  have hleft (x t : Space (n+3)) : f.ambient Q₁ ρ₁ profile₁ N σ J i S₁ 1 x t = (left x t : ℂ) := by
    simp only [f,descriptorRootSymbol,DescriptorJetSymbol.base_ambient,inv_one,
      Complex.ofReal_one,mul_one,left]
  have hright (x t : Space (n+3)) : g.ambient Q₂ ρ₂ profile₂ N σ J i S₂ 1 x t = (right x t : ℂ) := by
    simp only [g,descriptorRootSymbol,DescriptorJetSymbol.base_ambient,inv_one,
      Complex.ofReal_one,mul_one,right]
  have hInt (r : ℝ) := two_profile_scaled_inverse_integrable k L A B family (by norm_num)
    (fun j => zero_lt_one.trans_le (hA j)) (fun j => zero_lt_one.trans_le (hB j))
    Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hsepF hsepG 1 1 hU δ hδ s μ ν
    (hsep.mono fun _ hz => hz.1) r
  have hleftB (x t) : left x t ∈ Icc (0:ℝ) 1 :=
    descriptorAmbientProduct_global_bounds Q₁ ρ₁ profile₁ N σ J i F S₁ x t
  have hrightB (x t) : right x t ∈ Icc (0:ℝ) 1 :=
    descriptorAmbientProduct_global_bounds Q₂ ρ₂ profile₂ N σ J i G S₂ x t
  have hmleft : Measurable (Function.uncurry left) := descriptorAmbientProduct_measurable _ _ _ _ _ _ _ _ _
  have hmright : Measurable (Function.uncurry right) := descriptorAmbientProduct_measurable _ _ _ _ _ _ _ _ _
  let := endpointWeightedDistance_finite (by omega : 1 ≤ n+3) μ ν hM hP hδ left right hleftB hrightB
    (hsep.mono fun _ hz => hz.1)
  have hscalar := scalar_shell_of_two_profile_inverse k L A B family (by norm_num)
    (fun j => zero_lt_one.trans_le (hA j)) (fun j => zero_lt_one.trans_le (hB j))
    Q₁ Q₂ ρ₁ ρ₂ profile₁ profile₂ N σ J i S₁ S₂ hsepF hsepG 1 1 hU hE hE hFE hGE δ W hδ hW
    hs μ ν hsep hM hP a v Ψ hΨ hpos hzero hone hregime energy
    (by
      intro u w
      exact henergy (u.relax (by omega) le_rfl (by norm_num) le_rfl)
        (w.relax (by omega) le_rfl (by norm_num) le_rfl))
    (charFun (endpointWeightedDistance μ ν M P s left right)) measurable_charFun
    (ε := |M⁻¹*P⁻¹| *((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C₀*R^(-T))*(μ.prod ν).real univ))
  have hb := hscalar (by
    filter_upwards [hfreq] with r hr
    rw [norm_sub_rev,endpointWeightedDistance_fourier n μ ν hM hP hs left right hmleft hmright
      (fun x w => (hleftB x w).1) (fun x w => (hrightB x w).1)]
    simp only [hleft,hright]
    apply hrem R E s r δ hR hE hER hs hδ μ ν (hsep.mono fun _ hz => hz.1) hnear hr
      (fun x y w => (left x w : ℂ)*(right y w : ℂ))
    · exact (hmleft.comp (measurable_fst.fst.prodMk measurable_snd)).complex_ofReal |>.mul
        (hmright.comp (measurable_fst.snd.prodMk measurable_snd)).complex_ofReal
    · intro x y
      exact (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff _ _ _ _ _ _ _ _ _ x)).mul
        (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff _ _ _ _ _ _ _ _ _ y))
    · exact zero_le_one.trans hC₀
    · intro x y w
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hleftB x w).1,
        abs_of_nonneg (hrightB y w).1]
      exact (mul_le_mul (hleftB x w).2 (hrightB y w).2 (hrightB y w).1 (by norm_num)).trans
        (by simpa only [one_mul] using hC₀)
    · exact hderiv
    · simpa only [hleft,hright] using hInt r)
  exact hb.2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterScalarConversion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def PolicyJetData.outerDistance {m : ℕ} (P Q : PolicyJetData m) (c : ℕ) : Measure ℝ :=
  endpointWeightedDistance
    (P.ρ.restrict (P.Q.descendant P.X).carrier) (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
    (profileModelMass P.profile P.N P.a) (profileModelMass Q.profile Q.N Q.a) 1
    (descriptorAmbientProduct P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i (P.outerList c) P.masks)
    (descriptorAmbientProduct Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i (Q.outerList c) Q.masks)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RegularOuterShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularRoot
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor sourcePolicyBlock sourceSmoothingLevels)
public noncomputable def descriptorNets (d N : ℕ) (σ : ℝ) : PolicyDescriptor → Finset (Sphere d) :=
  fun b => Classical.choose (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))
 theorem descriptorNets_cover (d N : ℕ) (σ : ℝ) (b : PolicyDescriptor) (w : Sphere d) :
    ∃ c ∈ descriptorNets d N σ b, dist w c ≤ descriptorMaskRadius N σ b/2 :=
  (Classical.choose_spec (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))).2.1 w
 theorem descriptorNets_separated (d N : ℕ) (σ : ℝ) (b : PolicyDescriptor) :
    ∀ w ∈ descriptorNets d N σ b, ∀ z ∈ descriptorNets d N σ b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z :=
  fun w hw z hz hne =>
    ((Classical.choose_spec (finite_separated_cap_net d (descriptorMaskRadius_pos N σ b))).1 w hw z hz hne).le
public noncomputable def regularRoot {m N : ℕ} (Q : DyadicCube (m+3)) (hQ : Q.side = 1)
    (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) {s lam σ κ Z : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile)
    (hN : 0 < N) (hκ : 0 < κ) (hZ : 0 < Z) : PolicyJetData m where
  Q := Q
  unit := hQ
  ρ := ρ
  profile := profile
  N := N
  s := s
  lam := lam
  regular := hreg
  N_pos := hN
  σ := σ
  J := sourceSmoothingLevels σ κ
  i := 0
  q := sourcePolicyBlock N κ
  q_pos := PlanarFalconer.sourcePolicyBlock_pos hN hκ
  policy := profileExcess (d := m+3) profile N
  a₀ := 0
  t₀ := N
  a := 0
  t := N
  base_left := le_rfl
  base_right := le_rfl
  base_N := le_rfl
  X := []
  Y := []
  X_length := rfl
  Y_length := rfl
  masks := descriptorNets (m+3) N σ
  separated := fun b _ => descriptorNets_separated (m+3) N σ b
  Z := Z
  Z_pos := hZ
public noncomputable def regularOuterList {d : ℕ} (profile : ℝ → ℝ) (N : ℕ) (κ : ℝ) (c : ℕ) :
    Finset PolicyDescriptor :=
  insert (.parallel 0 c) (PlanarFalconer.remainingPolicyDescriptors
    (profileExcess (d := d) profile N) N (sourcePolicyBlock N κ) 0 N 0)
 theorem regularRoot_outerList {m N : ℕ} (Q : DyadicCube (m+3)) (hQ : Q.side = 1)
    (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ) {s lam σ κ Z : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile)
    (hN : 0 < N) (hκ : 0 < κ) (hZ : 0 < Z) (c : ℕ) :
    (regularRoot Q hQ ρ profile (σ := σ) hreg hN hκ hZ).outerList c =
      regularOuterList (d := m+3) profile N κ c := rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularListRestoration
section
namespace OAI
namespace Falconer
open Set
 theorem regularOuterList_subset_valid {d N : ℕ} (profile : ℝ → ℝ) {κ : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) {c : ℕ} (hc : c ≤ N) :
    regularOuterList (d := d) profile N κ c ⊆ validDescriptors N := by
  intro b hb
  apply (mem_validDescriptors N b).mpr
  obtain rfl | hb := Finset.mem_insert.mp hb
  · exact ⟨Nat.zero_le c,hc⟩
  · exact policy_descriptor_valid _ (PlanarFalconer.sourcePolicyBlock_pos hN hκ) le_rfl
      (Finset.mem_filter.mp hb).1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularOuterMask
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def regularOuterMask (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) : Space d → Space d → ℝ :=
  descriptorAmbientProduct Q ρ (fun u => profile (u/N)) N σ
    (PlanarFalconer.sourceSmoothingLevels σ κ) 0
    (regularOuterList (d := d) profile N κ c) (descriptorNets d N σ)
theorem regularOuterMask_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) :
    Measurable (Function.uncurry (regularOuterMask Q ρ profile N σ κ c)) :=
  descriptorAmbientProduct_measurable ..
theorem regularOuterMask_bounds (Q : DyadicCube d) (ρ : Measure (Space d))
    (profile : ℝ → ℝ) (N : ℕ) (σ κ : ℝ) (c : ℕ) (x w : Space d) :
    regularOuterMask Q ρ profile N σ κ c x w ∈ Icc (0:ℝ) 1 := by
  unfold regularOuterMask descriptorAmbientProduct
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).1)
  · exact Finset.prod_le_one
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).1)
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ _ N σ _ 0 b _ x w).2)
theorem uniform_regularOuterMask_restoration {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (profile : ℝ → ℝ),
      ∀ c ≤ N, ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)) (x y : Space d),
      x ∈ Q.carrier → x ≠ y → (x,y) ∈ G →
      (x,y) ∉ allDescriptorTestBad w₀ Q ρ (fun u => profile (u/N)) N σ
        (PlanarFalconer.sourceSmoothingLevels σ κ) G →
      regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (x-y)) = 1 ∧
      regularOuterMask Q ρ profile N σ κ c x (NormedSpace.normalize (y-x)) = 1 := by
  have hJ := PlanarFalconer.sourceSmoothingLevels_pos hσ hκ
  obtain ⟨N₁,h₁⟩ := uniform_all_tests_restoration (d := d) hσ hJ
  obtain ⟨N₂,h₂⟩ := uniform_descriptorProduct_core (d := d) hσ hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hNp Q hQ ρ _ profile c hc w₀ G x y hx hxy hG hgood
  have hvalid := regularOuterList_subset_valid (d := d) profile hNp hκ hc
  constructor
  · exact h₁ N ((le_max_left _ _).trans hN) Q hQ ρ _ _ hvalid _
      (fun b _ => descriptorNets_cover d N σ b) w₀ G x y hx hxy hG hgood
  · have hh := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ _ _
      (fun b hb => (mem_validDescriptors N b).mp (hvalid hb)) _
      (fun b _ => descriptorNets_cover d N σ b) 0 x hx (normalizeToSphere w₀ (y-x)) (by
        intro b hb
        by_contra hn
        exact hgood (mem_iUnion₂.mpr ⟨b,hvalid hb,hG,hn⟩))
    rw [← descriptorAmbientProduct_sphere] at hh
    simpa only [regularOuterMask,normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hxy.symm)] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationTestBad
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem sourceClass_eq_normalized (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) (T : List ℕ) (hp : regularizationLabel Q μ N B p = T) :
    sourceClass Q μ N B p =
      normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T := by
  unfold sourceClass
  rw [hp]
public noncomputable def regularizationTestBad (w₀ : Sphere d) (Q : DyadicCube d)
    (μ : Measure (Space d)) (N B : ℕ) (t : ℝ≥0∞) (σ : ℝ) (J : ℕ)
    (p : List ℕ → CellPath d) (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  ⋃ T ∈ regularizationIndex Q μ N B t,
    (regularizationSet Q μ N B T ×ˢ univ) ∩
      allDescriptorTestBad w₀ Q (sourceClass Q μ N B (p T))
        (fun u => sourceUnitProfile Q μ N B (p T) (u/N)) N σ J G
theorem regularizationTestBad_measurable (w₀ : Sphere d) (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (N B : ℕ) (t : ℝ≥0∞) (σ : ℝ) (J : ℕ) (p : List ℕ → CellPath d)
    (hp : ∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N)
    (hQ : 0 < Q.side) {G : Set (Space d × Space d)} (hG : MeasurableSet G) :
    MeasurableSet (regularizationTestBad w₀ Q μ N B t σ J p G) := by
  apply Finset.measurableSet_biUnion
  intro T hT
  let : IsProbabilityMeasure (sourceClass Q μ N B (p T)) :=
    regularization_class_probability Q hQ μ N B (hp T hT)
  exact ((regularizationSet_measurable Q μ N B T).prod MeasurableSet.univ).inter
    (allDescriptorTestBad_measurable w₀ Q _ _ N σ J hG)
theorem uniform_regularization_test_bad_mass {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube d), Q.side = 1 →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < B → (B:ℝ) ≤ σ*(N:ℝ) →
        (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^σ →
      ∀ t : ℝ≥0∞, 0 < t → ∀ p : List ℕ → CellPath d,
      (∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N) →
      (∀ T ∈ regularizationIndex Q μ N B t, regularizationLabel Q μ N B (p T) = T) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ᵐ x ∂μ, ∀ u : Space d, ∀ r : ℝ,
        ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ J : ℕ, (μ.prod ν) (regularizationTestBad w₀ Q μ N B t σ J p G) ≤
        (2*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_source_test_bad_mass (d := d) hσ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ μ ν _ _ B hB hwidth hlarge t ht p hp hlabel w₀ G hG hcap J
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  apply retained_classes_bad_mass Q hside μ ν
    (fun P hP => (Finset.mem_filter.mp hP).1)
    (regularizationLabel Q μ N B) (regularizationIndex Q μ N B t)
    (fun T hT => (Finset.mem_filter.mp hT).1)
  · intro T hT
    exact (ht.trans_le (Finset.mem_filter.mp hT).2).ne'
  · intro T hT
    let : IsProbabilityMeasure (sourceClass Q μ N B (p T)) :=
      regularization_class_probability Q hside μ N B (hp T hT)
    exact allDescriptorTestBad_measurable w₀ Q _ _ N σ J hG
  · intro T hT
    change ((normalizedClass Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) T).prod ν)
      (allDescriptorTestBad w₀ Q (sourceClass Q μ N B (p T))
        (fun u => sourceUnitProfile Q μ N B (p T) (u/N)) N σ J G) ≤ _
    rw [← sourceClass_eq_normalized Q μ N B (p T) T (hlabel T hT)]
    apply allDescriptorTestBad_mass
    intro b hb
    exact h₀ N hN Q hQ μ B hB hwidth hlarge (p T) (hp T hT) b hb ν w₀ G hG
      ((sourceClass_absolutelyContinuous Q μ N B (p T)).ae_le hcap) J
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FinitePartitionMask
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {X ι : Type*} [MeasurableSpace X]
public noncomputable def finitePartitionMask (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ) : X → ℝ :=
  fun x => ∑ i ∈ F, (C i).indicator (w i) x
 theorem finitePartitionMask_measurable (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : ∀ i ∈ F, Measurable (w i)) :
    Measurable (finitePartitionMask F C w) :=
  Finset.measurable_sum F (fun i hi => (hw i hi).indicator (hC i hi))
omit [MeasurableSpace X] in
 theorem finitePartitionMask_on (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j))
    {i : ι} (hi : i ∈ F) {x : X} (hx : x ∈ C i) :
    finitePartitionMask F C w x = w i x := by
  classical
  unfold finitePartitionMask
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact indicator_of_mem hx _
  · intro j hj hji
    apply indicator_of_notMem
    intro hjx
    exact Set.disjoint_left.mp (hdis i hi j hj hji.symm) hx hjx
omit [MeasurableSpace X] in
 theorem finitePartitionMask_off (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    {x : X} (hx : x ∉ ⋃ i ∈ F, C i) : finitePartitionMask F C w x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact indicator_of_notMem (fun hxi => hx (mem_iUnion₂.mpr ⟨i,hi,hxi⟩)) _
omit [MeasurableSpace X] in
 theorem finitePartitionMask_bounds (F : Finset ι) (C : ι → Set X) (w : ι → X → ℝ)
    (hdis : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (C i) (C j))
    (hw : ∀ i ∈ F, ∀ x, w i x ∈ Icc (0:ℝ) 1) (x : X) :
    finitePartitionMask F C w x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ ⋃ i ∈ F, C i
  · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
    rw [finitePartitionMask_on F C w hdis hi hxi]
    exact hw i hi x
  · rw [finitePartitionMask_off F C w hx]
    exact ⟨le_rfl,zero_le_one⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.PartitionMaskedMeasure
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X ι : Type*} [MeasurableSpace X]
theorem withDensity_finset_sum (π : Measure X) (F : Finset ι) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i ∈ F, Measurable (f i)) :
    π.withDensity (fun x => ∑ i ∈ F, f i x) = ∑ i ∈ F, π.withDensity (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have he : (fun x => ∑ i ∈ insert a F, f i x) =
        f a + (fun x => ∑ i ∈ F, f i x) := by ext x; simp [ha]
    rw [he,withDensity_add_left (hf a (Finset.mem_insert_self a F)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),Finset.sum_insert ha]
theorem finitePartitionMask_weighted_measure (π : Measure X) (F : Finset ι)
    (C : ι → Set X) (w : X → ℝ) (v : ι → X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : Measurable w)
    (hv : ∀ i ∈ F, Measurable (v i))
    (hw0 : ∀ x, 0 ≤ w x) (hv0 : ∀ i ∈ F, ∀ x, 0 ≤ v i x) :
    π.withDensity (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x)) =
      ∑ i ∈ F, (π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x)) := by
  classical
  have he : (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x)) =
      (fun x => ∑ i ∈ F, (C i).indicator (fun y => ENNReal.ofReal (w y*v i y)) x) := by
    funext x
    rw [finitePartitionMask,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi
      by_cases hx : x ∈ C i <;> simp [hx]
    · intro i hi
      exact mul_nonneg (hw0 x) (indicator_nonneg (fun y _ => hv0 i hi y) x)
  rw [he,withDensity_finset_sum π F
    (fun i x => (C i).indicator (fun y => ENNReal.ofReal (w y*v i y)) x)
    (fun i hi => ((hw.mul (hv i hi)).ennreal_ofReal.indicator (hC i hi)))]
  apply Finset.sum_congr rfl
  intro i hi
  exact withDensity_indicator (hC i hi) _
theorem finitePartitionMask_weighted_map (π : Measure X) (F : Finset ι)
    (C : ι → Set X) (w : X → ℝ) (v : ι → X → ℝ) (f : X → ℝ)
    (hC : ∀ i ∈ F, MeasurableSet (C i)) (hw : Measurable w)
    (hv : ∀ i ∈ F, Measurable (v i)) (hf : Measurable f)
    (hw0 : ∀ x, 0 ≤ w x) (hv0 : ∀ i ∈ F, ∀ x, 0 ≤ v i x) :
    (π.withDensity (fun x => ENNReal.ofReal (w x * finitePartitionMask F C v x))).map f =
      ∑ i ∈ F, ((π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x))).map f := by
  rw [finitePartitionMask_weighted_measure π F C w v hC hw hv hw0 hv0,
    ← Measure.sum_coe_finset,Measure.map_sum hf.aemeasurable]
  exact Measure.sum_coe_finset F
    (fun i => ((π.restrict (C i)).withDensity (fun x => ENNReal.ofReal (w x*v i x))).map f)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FilteredEndpointDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def filteredEndpointDistance (μ ν : Measure (Space d))
    (Γ : Set (Space d × Space d)) (B C : Space d → Space d → ℝ) : Measure ℝ :=
  (((μ.prod ν).restrict Γ).withDensity (fun z => ENNReal.ofReal (endpointDistanceWeight 1 B C z))).map
    (fun z => dist z.1 z.2)
 theorem filteredEndpointDistance_product_sum {ι : Type*} [Fintype ι]
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A D : ι → Set (Space d))
    (hm : ∀ i, MeasurableSet (A i) ∧ MeasurableSet (D i))
    (hd : Pairwise fun i j => Disjoint (A i ×ˢ D i) (A j ×ˢ D j))
    (B C : Space d → Space d → ℝ) :
    filteredEndpointDistance μ ν (⋃ i, A i ×ˢ D i) B C =
      ∑ i, endpointWeightedDistance (μ.restrict (A i)) (ν.restrict (D i)) 1 1 1 B C := by
  classical
  unfold filteredEndpointDistance endpointWeightedDistance
  simp only [inv_one,one_mul]
  rw [finite_product_restriction μ ν A D hm hd,← Measure.sum_fintype,
    withDensity_sum,Measure.map_sum (by fun_prop),Measure.sum_fintype]
 theorem HasBorelProductPartition.masked_distance_sum
    {Γ : Set (Space d × Space d)} {K : ℝ} (hΓ : HasBorelProductPartition Γ K)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B C : Space d → Space d → ℝ) :
    ∃ n : ℕ, (n:ℝ) ≤ K ∧ ∃ A D : Fin n → Set (Space d),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (D i)) ∧
      filteredEndpointDistance μ ν Γ B C =
        ∑ i, endpointWeightedDistance (μ.restrict (A i)) (ν.restrict (D i)) 1 1 1 B C := by
  obtain ⟨n,hn,A,D,hm,hd,rfl⟩ := hΓ
  exact ⟨n,hn,A,D,hm,filteredEndpointDistance_product_sum μ ν A D hm hd B C⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PartitionEndpointDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type*}
public noncomputable def endpointPairMask (B C : Space d → Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  B z.1 (NormedSpace.normalize (z.1-z.2)) * C z.2 (NormedSpace.normalize (z.1-z.2))
theorem endpointPairMask_measurable (B C : Space d → Space d → ℝ)
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C)) :
    Measurable (endpointPairMask B C) := by
  have hn : Measurable (fun z : Space d × Space d => NormedSpace.normalize (z.1-z.2)) := by
    unfold NormedSpace.normalize
    fun_prop
  exact (hB.comp (measurable_fst.prodMk hn)).mul (hC.comp (measurable_snd.prodMk hn))
public noncomputable def partitionEndpointDistance (μ ν : Measure (Space d))
    (Γ : Set (Space d × Space d)) (F : Finset ι) (S T : ι → Set (Space d))
    (B C : ι → Space d → Space d → ℝ) : Measure ℝ :=
  (((μ.prod ν).restrict Γ).withDensity (fun z => ENNReal.ofReal
    ((dist z.1 z.2)^(-(((d:ℝ)-1)/2)) *
      finitePartitionMask F (fun i => S i ×ˢ T i) (fun i => endpointPairMask (B i) (C i)) z))).map
        (fun z => dist z.1 z.2)
theorem partitionEndpointDistance_eq_sum (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Γ : Set (Space d × Space d)) (_hΓ : MeasurableSet Γ)
    (F : Finset ι) (S T : ι → Set (Space d))
    (B C : ι → Space d → Space d → ℝ)
    (hS : ∀ i ∈ F, MeasurableSet (S i)) (hT : ∀ i ∈ F, MeasurableSet (T i))
    (hB : ∀ i ∈ F, Measurable (Function.uncurry (B i)))
    (hC : ∀ i ∈ F, Measurable (Function.uncurry (C i)))
    (hB0 : ∀ i ∈ F, ∀ x w, 0 ≤ B i x w) (hC0 : ∀ i ∈ F, ∀ x w, 0 ≤ C i x w) :
    partitionEndpointDistance μ ν Γ F S T B C =
      ∑ i ∈ F, filteredEndpointDistance (μ.restrict (S i)) (ν.restrict (T i)) Γ (B i) (C i) := by
  unfold partitionEndpointDistance
  rw [finitePartitionMask_weighted_map _ F _ _ _ _
    (fun i hi => (hS i hi).prod (hT i hi))
    ((measurable_fst.dist measurable_snd).pow_const _)
    (fun i hi => endpointPairMask_measurable _ _ (hB i hi) (hC i hi))
    (by fun_prop) (fun _ => Real.rpow_nonneg dist_nonneg _)
    (fun i hi z => mul_nonneg (hB0 i hi _ _) (hC0 i hi _ _))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.restrict_comm ((hS i hi).prod (hT i hi)),← Measure.prod_restrict]
  simp only [filteredEndpointDistance,endpointDistanceWeight,div_one,endpointPairMask,mul_assoc]
theorem partitionEndpointDistance_product_sum {κ : Type*} [Fintype κ]
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A D : κ → Set (Space d))
    (hm : ∀ j, MeasurableSet (A j) ∧ MeasurableSet (D j))
    (hd : Pairwise fun j k => Disjoint (A j ×ˢ D j) (A k ×ˢ D k))
    (F : Finset ι) (S T : ι → Set (Space d))
    (B C : ι → Space d → Space d → ℝ)
    (hS : ∀ i ∈ F, MeasurableSet (S i)) (hT : ∀ i ∈ F, MeasurableSet (T i))
    (hB : ∀ i ∈ F, Measurable (Function.uncurry (B i)))
    (hC : ∀ i ∈ F, Measurable (Function.uncurry (C i)))
    (hB0 : ∀ i ∈ F, ∀ x w, 0 ≤ B i x w) (hC0 : ∀ i ∈ F, ∀ x w, 0 ≤ C i x w) :
    partitionEndpointDistance μ ν (⋃ j, A j ×ˢ D j) F S T B C =
      ∑ i ∈ F, ∑ j, endpointWeightedDistance (μ.restrict (A j ∩ S i))
        (ν.restrict (D j ∩ T i)) 1 1 1 (B i) (C i) := by
  rw [partitionEndpointDistance_eq_sum μ ν _
    (MeasurableSet.iUnion (fun j => (hm j).1.prod (hm j).2)) F S T B C hS hT hB hC hB0 hC0]
  apply Finset.sum_congr rfl
  intro i _
  rw [filteredEndpointDistance_product_sum _ _ A D hm hd]
  simp only [Measure.restrict_restrict (hm _).1,Measure.restrict_restrict (hm _).2]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductPartitionMask
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ} {ι κ : Type*}
theorem product_regions_disjoint (F : Finset ι) (G : Finset κ)
    (S : ι → Set (Space d)) (T : κ → Set (Space d))
    (hS : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j))
    (hT : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (T i) (T j)) :
    ∀ i ∈ F.product G, ∀ j ∈ F.product G, i ≠ j →
      Disjoint (S i.1 ×ˢ T i.2) (S j.1 ×ˢ T j.2) := by
  intro i hi j hj hij
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_product.mp hj
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  by_cases h : i.1 = j.1
  · have hne : i.2 ≠ j.2 := fun h' => hij (Prod.ext h h')
    exact Set.disjoint_left.mp (hT i.2 hi₂ j.2 hj₂ hne) hzi.2 hzj.2
  · exact Set.disjoint_left.mp (hS i.1 hi₁ j.1 hj₁ h) hzi.1 hzj.1
public noncomputable def productPartitionMask (F : Finset ι) (G : Finset κ)
    (S : ι → Set (Space d)) (T : κ → Set (Space d))
    (B C : ι × κ → Space d → Space d → ℝ) : Space d × Space d → ℝ :=
  finitePartitionMask (F.product G) (fun i => S i.1 ×ˢ T i.2)
    (fun i => endpointPairMask (B i) (C i))
theorem productPartitionMask_measurable (F : Finset ι) (G : Finset κ)
    (S : ι → Set (Space d)) (T : κ → Set (Space d))
    (B C : ι × κ → Space d → Space d → ℝ)
    (hS : ∀ i ∈ F, MeasurableSet (S i)) (hT : ∀ i ∈ G, MeasurableSet (T i))
    (hB : ∀ i ∈ F.product G, Measurable (Function.uncurry (B i)))
    (hC : ∀ i ∈ F.product G, Measurable (Function.uncurry (C i))) :
    Measurable (productPartitionMask F G S T B C) :=
  finitePartitionMask_measurable _ _ _
    (fun i hi => (hS i.1 (Finset.mem_product.mp hi).1).prod (hT i.2 (Finset.mem_product.mp hi).2))
    (fun i hi => endpointPairMask_measurable (B i) (C i) (hB i hi) (hC i hi))
theorem productPartitionMask_bounds (F : Finset ι) (G : Finset κ)
    (S : ι → Set (Space d)) (T : κ → Set (Space d))
    (B C : ι × κ → Space d → Space d → ℝ)
    (hS : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j))
    (hT : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (T i) (T j))
    (hB : ∀ i ∈ F.product G, ∀ x w, B i x w ∈ Icc (0:ℝ) 1)
    (hC : ∀ i ∈ F.product G, ∀ x w, C i x w ∈ Icc (0:ℝ) 1)
    (z : Space d × Space d) : productPartitionMask F G S T B C z ∈ Icc (0:ℝ) 1 := by
  apply finitePartitionMask_bounds _ _ _ (product_regions_disjoint F G S T hS hT)
  intro i hi z
  have hb := hB i hi z.1 (NormedSpace.normalize (z.1-z.2))
  have hc := hC i hi z.2 (NormedSpace.normalize (z.1-z.2))
  exact ⟨mul_nonneg hb.1 hc.1,(mul_le_mul hb.2 hc.2 hc.1 zero_le_one).trans_eq (one_mul 1)⟩
theorem productPartitionMask_eq_one (F : Finset ι) (G : Finset κ)
    (S : ι → Set (Space d)) (T : κ → Set (Space d))
    (B C : ι × κ → Space d → Space d → ℝ)
    (hS : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j))
    (hT : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → Disjoint (T i) (T j))
    {z : Space d × Space d} (hzS : z.1 ∈ ⋃ i ∈ F, S i) (hzT : z.2 ∈ ⋃ i ∈ G, T i)
    (hB : ∀ i ∈ F.product G, z.1 ∈ S i.1 → z.2 ∈ T i.2 →
      B i z.1 (NormedSpace.normalize (z.1-z.2)) = 1)
    (hC : ∀ i ∈ F.product G, z.1 ∈ S i.1 → z.2 ∈ T i.2 →
      C i z.2 (NormedSpace.normalize (z.1-z.2)) = 1) :
    productPartitionMask F G S T B C z = 1 := by
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hzS
  obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hzT
  have hij : (i,j) ∈ F.product G := Finset.mem_product.mpr ⟨hi,hj⟩
  rw [productPartitionMask,finitePartitionMask_on _ _ _
    (product_regions_disjoint F G S T hS hT) hij ⟨hxi,hyj⟩]
  simp only [endpointPairMask,hB (i,j) hij hxi hyj,hC (i,j) hij hxi hyj,mul_one]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationPairMask
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def retainedRegion (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) : Set (Space d) :=
  ⋃ T ∈ regularizationIndex Q μ N B t, regularizationSet Q μ N B T
public noncomputable def sourceOuterMask (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (σ κ : ℝ) (p : CellPath d) (c : ℕ) : Space d → Space d → ℝ :=
  regularOuterMask Q (sourceClass Q μ N B p) (sourceUnitProfile Q μ N B p) N σ κ c
public noncomputable def regularizationPairMask (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (c : List ℕ × List ℕ → ℕ) : Space d × Space d → ℝ :=
  productPartitionMask (regularizationIndex Q₁ μ N B₁ t₁) (regularizationIndex Q₂ ν N B₂ t₂)
    (regularizationSet Q₁ μ N B₁) (regularizationSet Q₂ ν N B₂)
    (fun i => sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) (c i))
    (fun i => sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) (c i))
public noncomputable def regularizationPairExceptional (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (w₀ : Sphere d) (G : Set (Space d × Space d)) :
    Set (Space d × Space d) :=
  pairExceptional (retainedRegion Q₁ μ N B₁ t₁) (retainedRegion Q₂ ν N B₂ t₂)
    (regularizationTestBad w₀ Q₁ μ N B₁ t₁ σ (PlanarFalconer.sourceSmoothingLevels σ κ) p₁ G)
    (regularizationTestBad w₀ Q₂ ν N B₂ t₂ σ (PlanarFalconer.sourceSmoothingLevels σ κ) p₂
      (Prod.swap ⁻¹' G))
theorem uniform_regularizationPairMask_restoration {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      ∀ (Q₁ Q₂ : DyadicCube d), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (p₁ p₂ : List ℕ → CellPath d),
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, p₁ T ∈ regularizationLeaves Q₁ μ N) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, p₂ T ∈ regularizationLeaves Q₂ ν N) →
      ∀ c : List ℕ × List ℕ → ℕ,
      (∀ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂), c i ≤ N) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)) (z : Space d × Space d),
      z.1 ≠ z.2 → z ∈ G →
      z ∉ regularizationPairExceptional Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ w₀ G →
      regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c z = 1 := by
  obtain ⟨N₀,h₀⟩ := uniform_regularOuterMask_restoration (d := d) hσ hκ
  refine ⟨N₀,?_⟩
  intro N hN hNp Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ B₁ B₂ t₁ t₂ p₁ p₂ hp₁ hp₂ c hc w₀ G z hne hz hout
  have hside₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hside₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  obtain ⟨hret₁,hret₂,hbad₁,hbad₂⟩ := pairExceptional_outside hout
  apply productPartitionMask_eq_one _ _ _ _ _ _
    (hS := fun _ _ _ _ hne => regularizationSet_disjoint Q₁ hside₁ μ N B₁ hne)
    (hT := fun _ _ _ _ hne => regularizationSet_disjoint Q₂ hside₂ ν N B₂ hne)
    hret₁ hret₂
  · intro i hi hx hy
    have hi₁ := (Finset.mem_product.mp hi).1
    let : IsProbabilityMeasure (sourceClass Q₁ μ N B₁ (p₁ i.1)) :=
      regularization_class_probability Q₁ hside₁ μ N B₁ (hp₁ i.1 hi₁)
    have hgood : z ∉ allDescriptorTestBad w₀ Q₁ (sourceClass Q₁ μ N B₁ (p₁ i.1))
        (fun u => sourceUnitProfile Q₁ μ N B₁ (p₁ i.1) (u/N)) N σ
          (PlanarFalconer.sourceSmoothingLevels σ κ) G := by
      intro hb
      exact hbad₁ (mem_iUnion₂.mpr ⟨i.1,hi₁,⟨hx,mem_univ _⟩,hb⟩)
    exact (h₀ N hN hNp Q₁ hQ₁ _ _ (c i) (hc i hi) w₀ G z.1 z.2
      (leafUnion_subset Q₁ hside₁ _ hx) hne hz hgood).1
  · intro i hi hx hy
    have hi₂ := (Finset.mem_product.mp hi).2
    let : IsProbabilityMeasure (sourceClass Q₂ ν N B₂ (p₂ i.2)) :=
      regularization_class_probability Q₂ hside₂ ν N B₂ (hp₂ i.2 hi₂)
    have hgood : z.swap ∉ allDescriptorTestBad w₀ Q₂ (sourceClass Q₂ ν N B₂ (p₂ i.2))
        (fun u => sourceUnitProfile Q₂ ν N B₂ (p₂ i.2) (u/N)) N σ
          (PlanarFalconer.sourceSmoothingLevels σ κ) (Prod.swap ⁻¹' G) := by
      intro hb
      exact hbad₂ (mem_iUnion₂.mpr ⟨i.2,hi₂,⟨hy,mem_univ _⟩,hb⟩)
    exact (h₀ N hN hNp Q₂ hQ₂ _ _ (c i) (hc i hi) w₀ (Prod.swap ⁻¹' G) z.2 z.1
      (leafUnion_subset Q₂ hside₂ _ hy) hne.symm hz hgood).2
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationPairBounds
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem regularizationPairMask_measurable (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (c : List ℕ × List ℕ → ℕ) :
    Measurable (regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c) :=
  productPartitionMask_measurable _ _ _ _ _ _
    (fun _ _ => regularizationSet_measurable _ _ _ _ _)
    (fun _ _ => regularizationSet_measurable _ _ _ _ _)
    (fun _ _ => regularOuterMask_measurable _ _ _ _ _ _ _)
    (fun _ _ => regularOuterMask_measurable _ _ _ _ _ _ _)
theorem regularizationPairMask_bounds (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (c : List ℕ × List ℕ → ℕ) (z : Space d × Space d) :
    regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c z ∈ Icc (0:ℝ) 1 :=
  productPartitionMask_bounds _ _ _ _ _ _
    (fun _ _ _ _ hne => regularizationSet_disjoint Q₁ hQ₁ μ N B₁ hne)
    (fun _ _ _ _ hne => regularizationSet_disjoint Q₂ hQ₂ ν N B₂ hne)
    (fun _ _ => regularOuterMask_bounds _ _ _ _ _ _ _)
    (fun _ _ => regularOuterMask_bounds _ _ _ _ _ _ _) z
theorem uniform_regularizationPairExceptional_bound {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q₁ Q₂ : DyadicCube d), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (B₁ B₂ : ℕ), 0 < B₁ → 0 < B₂ →
      (B₁:ℝ) ≤ σ*N → (B₂:ℝ) ≤ σ*N →
      (2:ℝ)^(N/B₁+2) ≤ ((2:ℝ)^N)^σ → (2:ℝ)^(N/B₂+2) ≤ ((2:ℝ)^N)^σ →
      ∀ (t₁ t₂ : ℝ≥0∞), 0 < t₁ → 0 < t₂ → ∀ p₁ p₂ : List ℕ → CellPath d,
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, p₁ T ∈ regularizationLeaves Q₁ μ N) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, p₂ T ∈ regularizationLeaves Q₂ ν N) →
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, regularizationLabel Q₁ μ N B₁ (p₁ T) = T) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, regularizationLabel Q₂ ν N B₂ (p₂ T) = T) →
      ∀ (w₀ : Sphere d) (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ᵐ x ∂μ, ∀ u : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ ν G x {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      (∀ᵐ y ∂ν, ∀ u : Space d, ∀ r : ℝ, ((2:ℝ)^N)^(-1:ℝ) ≤ r → r ≤ 1 →
        originalRadialSphereLaw w₀ μ (Prod.swap ⁻¹' G) y {w : Sphere d | dist (w:Space d) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^σ*r^((d:ℝ)/2))) →
      ∀ κ : ℝ,
      (μ.prod ν) (regularizationPairExceptional Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ w₀ G) ≤
        μ (retainedRegion Q₁ μ N B₁ t₁)ᶜ + ν (retainedRegion Q₂ ν N B₂ t₂)ᶜ +
          (4*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) := by
  obtain ⟨N₀,h₀⟩ := uniform_regularization_test_bad_mass (d := d) hσ
  refine ⟨N₀,?_⟩
  intro N hN Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ B₁ B₂ hB₁ hB₂ hw₁ hw₂ hl₁ hl₂
    t₁ t₂ ht₁ ht₂ p₁ p₂ hp₁ hp₂ he₁ he₂ w₀ G hG hc₁ hc₂ κ
  have hside₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  have hm₂ := regularizationTestBad_measurable w₀ Q₂ ν N B₂ t₂ σ
    (PlanarFalconer.sourceSmoothingLevels σ κ) p₂ hp₂ hside₂ (hG.preimage measurable_swap)
  have hb₁ := h₀ N hN Q₁ hQ₁ μ ν B₁ hB₁ hw₁ hl₁ t₁ ht₁ p₁ hp₁ he₁ w₀ G hG hc₁
    (PlanarFalconer.sourceSmoothingLevels σ κ)
  have hb₂ := h₀ N hN Q₂ hQ₂ ν μ B₂ hB₂ hw₂ hl₂ t₂ ht₂ p₂ hp₂ he₂ w₀
    (Prod.swap ⁻¹' G) (hG.preimage measurable_swap) hc₂ (PlanarFalconer.sourceSmoothingLevels σ κ)
  apply (pairExceptional_mass μ ν _ _ _ _ hm₂).trans
  calc
    _ ≤ μ (retainedRegion Q₁ μ N B₁ t₁)ᶜ + ν (retainedRegion Q₂ ν N B₂ t₂)ᶜ +
        (2*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) +
        (2*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) :=
      add_le_add (add_le_add le_rfl hb₁) hb₂
    _ = _ := by
      have hn : 4*(N+1)^2 = 2*(N+1)^2+2*(N+1)^2 := by omega
      rw [hn,Nat.cast_add,add_mul]
      exact add_assoc _ _ _
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.OriginalClassDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem endpointWeightedDistance_smul (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν]
    (a b : ℝ≥0∞) (M P s : ℝ) (B C : Space d → Space d → ℝ) :
    endpointWeightedDistance (a • μ) (b • ν) M P s B C =
      (a*b) • endpointWeightedDistance μ ν M P s B C := by
  unfold endpointWeightedDistance
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    withDensity_smul_measure,_oai_Measure_map_smul _ (by fun_prop)]
namespace Regularization
theorem normalizedClass_finite (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    IsFiniteMeasure (normalizedClass Q μ L f T) := by
  by_cases hT : classMeasure Q μ L f T univ = 0
  · have hz : classMeasure Q μ L f T = 0 := Measure.measure_univ_eq_zero.mp hT
    simp only [normalizedClass,hz,smul_zero]
    infer_instance
  · let : IsProbabilityMeasure (normalizedClass Q μ L f T) := normalizedClass_probability Q μ L f T hT
    infer_instance
theorem sourceClass_finite (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (N B : ℕ) (p : CellPath d) : IsFiniteMeasure (sourceClass Q μ N B p) :=
  normalizedClass_finite Q μ _ _ _
theorem restrict_class_eq_mass_smul (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (T : List ℕ) (hT : classMeasure Q μ L f T univ ≠ 0)
    (A : Set (Space d)) (hA : MeasurableSet A) :
    μ.restrict (A ∩ leafUnion Q (classLeaves L f T)) =
      classMeasure Q μ L f T univ • (normalizedClass Q μ L f T).restrict A := by
  rw [← Measure.restrict_restrict hA]
  change (classMeasure Q μ L f T).restrict A = _
  conv_lhs => rw [classMeasure_eq_mass_smul Q μ L f T hT,Measure.restrict_smul]
theorem original_class_endpoint_distance
    (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L₁ L₂ : Finset (CellPath d)) (f₁ f₂ : CellPath d → List ℕ) (T U : List ℕ)
    (hT : classMeasure Q₁ μ L₁ f₁ T univ ≠ 0)
    (hU : classMeasure Q₂ ν L₂ f₂ U univ ≠ 0)
    (A D : Set (Space d)) (hA : MeasurableSet A) (hD : MeasurableSet D)
    (B C : Space d → Space d → ℝ) :
    endpointWeightedDistance
      (μ.restrict (A ∩ leafUnion Q₁ (classLeaves L₁ f₁ T)))
      (ν.restrict (D ∩ leafUnion Q₂ (classLeaves L₂ f₂ U))) 1 1 1 B C =
      (classMeasure Q₁ μ L₁ f₁ T univ * classMeasure Q₂ ν L₂ f₂ U univ) •
        endpointWeightedDistance ((normalizedClass Q₁ μ L₁ f₁ T).restrict A)
          ((normalizedClass Q₂ ν L₂ f₂ U).restrict D) 1 1 1 B C := by
  let : IsProbabilityMeasure (normalizedClass Q₁ μ L₁ f₁ T) :=
    normalizedClass_probability Q₁ μ L₁ f₁ T hT
  let : IsProbabilityMeasure (normalizedClass Q₂ ν L₂ f₂ U) :=
    normalizedClass_probability Q₂ ν L₂ f₂ U hU
  rw [restrict_class_eq_mass_smul Q₁ μ L₁ f₁ T hT A hA,
    restrict_class_eq_mass_smul Q₂ ν L₂ f₂ U hU D hD,
    endpointWeightedDistance_smul]
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ClassPairDistance
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal NNReal
variable {d : ℕ}
public noncomputable def classPairWeight (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (i : List ℕ × List ℕ) : ℝ≥0 :=
  (classMeasure Q₁ μ (regularizationLeaves Q₁ μ N) (regularizationLabel Q₁ μ N B₁) i.1 univ *
    classMeasure Q₂ ν (regularizationLeaves Q₂ ν N) (regularizationLabel Q₂ ν N B₂) i.2 univ).toNNReal
theorem classPairWeight_sum_le_one (Q₁ Q₂ : DyadicCube d)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) :
    (∑ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂),
      (classPairWeight Q₁ Q₂ μ ν N B₁ B₂ i : ℝ)) ≤ 1 :=
  retained_class_pair_real_mass_sum_le_one Q₁ Q₂ hQ₁ hQ₂ μ ν
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) _ _ _ _
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
theorem classPairWeight_coe (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N B₁ B₂ : ℕ) (i : List ℕ × List ℕ) :
    (classPairWeight Q₁ Q₂ μ ν N B₁ B₂ i : ℝ≥0∞) =
      classMeasure Q₁ μ (regularizationLeaves Q₁ μ N) (regularizationLabel Q₁ μ N B₁) i.1 univ *
      classMeasure Q₂ ν (regularizationLeaves Q₂ ν N) (regularizationLabel Q₂ ν N B₂) i.2 univ := by
  apply ENNReal.coe_toNNReal
  apply ENNReal.mul_ne_top
  · change μ.restrict _ univ ≠ ∞
    exact measure_ne_top _ _
  · change ν.restrict _ univ ≠ ∞
    exact measure_ne_top _ _
public noncomputable def regularizationPairDistance (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (c : List ℕ × List ℕ → ℕ)
    (Γ : Set (Space d × Space d)) : Measure ℝ :=
  partitionEndpointDistance μ ν Γ
    ((regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂))
    (fun i => regularizationSet Q₁ μ N B₁ i.1) (fun i => regularizationSet Q₂ ν N B₂ i.2)
    (fun i => sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) (c i))
    (fun i => sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) (c i))
theorem regularizationPairDistance_eq_mixture {k : ℕ}
    (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d)
    (he₁ : ∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, regularizationLabel Q₁ μ N B₁ (p₁ T) = T)
    (he₂ : ∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, regularizationLabel Q₂ ν N B₂ (p₂ T) = T)
    (c : List ℕ × List ℕ → ℕ) (A D : Fin k → Set (Space d))
    (hm : ∀ j, MeasurableSet (A j) ∧ MeasurableSet (D j))
    (hd : Pairwise fun j l => Disjoint (A j ×ˢ D j) (A l ×ˢ D l)) :
    regularizationPairDistance Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c (⋃ j, A j ×ˢ D j) =
      ∑ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂),
        classPairWeight Q₁ Q₂ μ ν N B₁ B₂ i •
          ∑ j, endpointWeightedDistance ((sourceClass Q₁ μ N B₁ (p₁ i.1)).restrict (A j))
            ((sourceClass Q₂ ν N B₂ (p₂ i.2)).restrict (D j)) 1 1 1
              (sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) (c i))
              (sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) (c i)) := by
  unfold regularizationPairDistance
  rw [partitionEndpointDistance_product_sum μ ν A D hm hd]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi₁ := (Finset.mem_product.mp hi).1
    have hi₂ := (Finset.mem_product.mp hi).2
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [regularizationSet]
    rw [original_class_endpoint_distance Q₁ Q₂ μ ν _ _ _ _ i.1 i.2
      (ht₁.trans_le (Finset.mem_filter.mp hi₁).2).ne'
      (ht₂.trans_le (Finset.mem_filter.mp hi₂).2).ne' (A j) (D j) (hm j).1 (hm j).2]
    rw [← sourceClass_eq_normalized Q₁ μ N B₁ (p₁ i.1) i.1 (he₁ i.1 hi₁),
      ← sourceClass_eq_normalized Q₂ ν N B₂ (p₂ i.2) i.2 (he₂ i.2 hi₂)]
    rw [← classPairWeight_coe Q₁ Q₂ μ ν N B₁ B₂ i]
    rfl
  · exact fun _ _ => regularizationSet_measurable _ _ _ _ _
  · exact fun _ _ => regularizationSet_measurable _ _ _ _ _
  · exact fun _ _ => regularOuterMask_measurable _ _ _ _ _ _ _
  · exact fun _ _ => regularOuterMask_measurable _ _ _ _ _ _ _
  · exact fun _ _ _ _ => (regularOuterMask_bounds _ _ _ _ _ _ _ _ _).1
  · exact fun _ _ _ _ => (regularOuterMask_bounds _ _ _ _ _ _ _ _ _).1
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationVariation
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem regularizationPairDistance_eq_masked (Q₁ Q₂ : DyadicCube d) (μ ν : Measure (Space d))
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d) (c : List ℕ × List ℕ → ℕ)
    (Γ : Set (Space d × Space d)) :
    regularizationPairDistance Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c Γ =
      (((μ.prod ν).restrict Γ).withDensity (fun z => distanceWeight (((d:ℝ)-1)/2) z *
        ENNReal.ofReal (regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c z))).map
          (fun z => dist z.1 z.2) := by
  unfold regularizationPairDistance partitionEndpointDistance
  congr 1
  congr 1
  funext z
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg _)]
  rfl
theorem distanceWeight_upper {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ)
    {π : Measure (Space d × Space d)} (hsep : ∀ᵐ z ∂π, δ ≤ dist z.1 z.2) :
    ∀ᵐ z ∂π, distanceWeight (((d:ℝ)-1)/2) z ≤ ENNReal.ofReal (δ^(-(((d:ℝ)-1)/2))) := by
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [hsep] with z hz
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hδ hz (by linarith))
theorem uniform_regularization_variation {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N →
      ∀ (Q₁ Q₂ : DyadicCube d), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (p₁ p₂ : List ℕ → CellPath d),
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, p₁ T ∈ regularizationLeaves Q₁ μ N) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, p₂ T ∈ regularizationLeaves Q₂ ν N) →
      ∀ c : List ℕ × List ℕ → ℕ,
      (∀ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂), c i ≤ N) →
      ∀ (w₀ : Sphere d) (Γ D : Set (Space d × Space d)), MeasurableSet Γ →
      ∀ (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2),
      ∃ τ : FiniteMeasure ℝ,
        (τ : Measure ℝ) = regularizationPairDistance Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c Γ ∧
        letI := finite_withDensity_of_bounded (μ.prod ν) (distanceWeight (((d:ℝ)-1)/2))
          ENNReal.ofReal_lt_top (distanceWeight_upper hd hδ hsep)
        PlanarFalconer.variationDistance
          ⟨filteredPushforward (fun z : Space d × Space d => dist z.1 z.2)
            ((μ.prod ν).withDensity (distanceWeight (((d:ℝ)-1)/2))) Γ,inferInstance⟩ τ ≤
          ENNReal.ofReal (δ^(-(((d:ℝ)-1)/2))) *
            ((μ.prod ν) D + (μ.prod ν)
              (regularizationPairExceptional Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ w₀ (Γ \ D))) := by
  obtain ⟨N₀,h₀⟩ := uniform_regularizationPairMask_restoration (d := d) hσ hκ
  refine ⟨N₀,?_⟩
  intro N hN hNp Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ B₁ B₂ t₁ t₂ p₁ p₂ hp₁ hp₂ c hc w₀ Γ D hΓ δ hδ hsep
  let w : Space d × Space d → ℝ≥0∞ := distanceWeight (((d:ℝ)-1)/2)
  let mask := regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c
  let E := regularizationPairExceptional Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ w₀ (Γ \ D)
  have hside₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hside₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  have hbound : ∀ᵐ z ∂μ.prod ν, w z ≤ ENNReal.ofReal (δ^(-(((d:ℝ)-1)/2))) :=
    distanceWeight_upper hd hδ hsep
  let := finite_withDensity_of_bounded (μ.prod ν) w ENNReal.ofReal_lt_top hbound
  have hout : ∀ᵐ z ∂μ.prod ν, z ∈ Γ → z ∉ D ∪ E → ENNReal.ofReal (mask z) = 1 := by
    filter_upwards [hsep] with z hz hΓz hgood
    have hnD : z ∉ D := fun h => hgood (Or.inl h)
    have hnE : z ∉ E := fun h => hgood (Or.inr h)
    have hne : z.1 ≠ z.2 := dist_pos.mp (hδ.trans_le hz)
    change ENNReal.ofReal (regularizationPairMask Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c z) = 1
    rw [h₀ N hN hNp Q₁ Q₂ hQ₁ hQ₂ μ ν B₁ B₂ t₁ t₂ p₁ p₂ hp₁ hp₂ c hc w₀
      (Γ \ D) z hne ⟨hΓz,hnD⟩ hnE]
    simp
  obtain ⟨τ,hτ,hvar⟩ := filtered_masked_variation_on_le
    (fun z : Space d × Space d => dist z.1 z.2) (by fun_prop) (μ.prod ν) w
    (fun z => ENNReal.ofReal (mask z))
    (by unfold w distanceWeight; fun_prop)
    ((regularizationPairMask_measurable Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c).ennreal_ofReal)
    (fun z => (ENNReal.ofReal_le_ofReal (regularizationPairMask_bounds Q₁ Q₂ hside₁ hside₂
      μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c z).2).trans_eq (by simp))
    Γ (D ∪ E) hΓ _ hbound hout
  refine ⟨τ,?_,?_⟩
  · rw [regularizationPairDistance_eq_masked]
    exact hτ
  · exact hvar.trans (mul_le_mul' le_rfl (measure_union_le _ _))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularSourceClasses
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem actual_regular_source_classes (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {s C lam : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hC : 0 ≤ C)
    (hlam : 0 < lam)
    (hball : ∀ x : Space d, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      0 < N ∧ 0 < B ∧ (B:ℝ) ≤ lam*N ∧
      (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam ∧
      (regularizationIndex Q μ N B t).card ≤ N^(4*H+2) ∧
      μ (⋃ T ∈ regularizationIndex Q μ N B t, regularizationSet Q μ N B T)ᶜ ≤
        ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^(4*H+2):ℕ)*t ∧
      ∀ T ∈ regularizationIndex Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ p ∈ L, F p = T ∧
          RegularizedProfileData Q (sourceClass Q μ N B p) N s lam
            (sourceUnitProfile Q μ N B p) := by
  classical
  obtain ⟨H,N₁,hH,hHb,hscales⟩ := PlanarFalconer.exists_bounded_regularization_control hlam
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hlam (C*(2*Real.sqrt d*Q.side)^s)
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt ((d:ℝ)/lam)
  refine ⟨H,max (max H (d+3)) (max N₁ (max N₂ N₃)),hH,hHb,?_⟩
  intro N hN
  dsimp only
  have hNH : H ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hdN : d+3 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃' : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hscale := hscales N hN₁
  have hsmall : s/(N:ℝ) ≤ lam := by
    apply (div_le_iff₀ (by exact_mod_cast hscale.1 : 0 < (N:ℝ))).mpr
    have hh : (d:ℝ)/lam < (N:ℝ) := hN₃.trans_le (by exact_mod_cast hN₃')
    have hh' := (div_lt_iff₀ hlam).mp hh
    nlinarith
  refine ⟨hscale.1,hscale.2.1,hscale.2.2.2.1,hscale.2.2.2.2,
    regularization_count_polynomial Q μ hH hNH hdN _,
    regularization_discarded_global Q hQ μ hcarry hH hNH hdN _,?_⟩
  intro T hT
  refine ⟨(Finset.mem_filter.mp hT).2,?_⟩
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
  refine ⟨p,hp,he,?_⟩
  apply sourceClass_profile_data Q hQ μ hscale.1 hscale.2.1 hs hsmall
    hscale.2.2.2.1 hscale.2.2.2.2 hp
  intro j hj
  apply sourceProfile_frostman_lower Q hQ μ hscale.1 hscale.2.1
    hscale.2.2.2.1 hscale.2.2.2.2 hp
    (retained_label_real_mass_lower Q μ (by rwa [he])) _ hj
  intro k hk P hP
  have hh := dyadic_cell_frostman_profile_bound hd Q hQ μ hC hball hscale.1 P
  rw [hP] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hconst N hN₂) (by positivity))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceRepresentatives
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem source_representatives (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) (s lam : ℝ)
    (h : ∀ T ∈ regularizationIndex Q μ N B t,
      ∃ p ∈ regularizationLeaves Q μ N, regularizationLabel Q μ N B p = T ∧
        RegularizedProfileData Q (sourceClass Q μ N B p) N s lam (sourceUnitProfile Q μ N B p)) :
    ∃ p : List ℕ → CellPath d,
      (∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N) ∧
      (∀ T ∈ regularizationIndex Q μ N B t, regularizationLabel Q μ N B (p T) = T) ∧
      (∀ T ∈ regularizationIndex Q μ N B t,
        RegularizedProfileData Q (sourceClass Q μ N B (p T)) N s lam (sourceUnitProfile Q μ N B (p T))) := by
  classical
  let p : List ℕ → CellPath d := fun T =>
    if hT : T ∈ regularizationIndex Q μ N B t then (h T hT).choose else []
  refine ⟨p,?_,?_,?_⟩
  · intro T hT
    simpa only [p,dif_pos hT] using (h T hT).choose_spec.1
  · intro T hT
    simpa only [p,dif_pos hT] using (h T hT).choose_spec.2.1
  · intro T hT
    simpa only [p,dif_pos hT] using (h T hT).choose_spec.2.2
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceFamily
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem eventual_source_family (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {s C lam : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hC : 0 ≤ C) (hlam : 0 < lam)
    (hball : ∀ x : Space d, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ H N₀ : ℕ, 0 < H ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      0 < N ∧ 0 < B ∧ (B:ℝ) ≤ lam*N ∧
      (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam ∧
      μ (retainedRegion Q μ N B t)ᶜ ≤ ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^(4*H+2):ℕ)*t ∧
      ∃ p : List ℕ → CellPath d,
        (∀ T ∈ regularizationIndex Q μ N B t, p T ∈ regularizationLeaves Q μ N) ∧
        (∀ T ∈ regularizationIndex Q μ N B t, regularizationLabel Q μ N B (p T) = T) ∧
        (∀ T ∈ regularizationIndex Q μ N B t,
          RegularizedProfileData Q (sourceClass Q μ N B (p T)) N s lam (sourceUnitProfile Q μ N B (p T))) := by
  obtain ⟨H,N₀,hH,_hHb,h₀⟩ := actual_regular_source_classes hd Q hQ μ hcarry hs hsd hC hlam hball
  refine ⟨H,N₀,hH,?_⟩
  intro N hN
  obtain ⟨hNp,hB,hw,hl,_hcount,hdiscard,hclasses⟩ := h₀ N hN
  refine ⟨hNp,hB,hw,hl,hdiscard,?_⟩
  exact source_representatives Q μ N (N/H) _ s lam (fun T hT => (hclasses T hT).2)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.AssemblyCutoff
section
namespace OAI
namespace Falconer
open Set
open scoped SchwartzMap ContDiff
theorem exists_scalar_assembly_cutoff :
    ∃ (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ), (∀ r, φ r = (Ψ r : ℂ)) ∧
      Measurable Ψ ∧ ContDiff ℝ ∞ Ψ ∧ (∀ r, 0 ≤ Ψ r) ∧
      (∀ r ≤ 0, Ψ r = 0) ∧ (∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r) ∧
      (∀ r, Ψ r ≤ 1) ∧ (∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) := by
  let Ψ := PlanarFalconer.assemblyShellBump
  let φ : 𝓢(ℝ,ℂ) :=
    (Ψ.hasCompactSupport.toSchwartzMap Ψ.contDiff).postcompCLM Complex.ofRealCLM
  have hsupp (r : ℝ) (hr : Ψ r ≠ 0) : r ∈ Ioo (1/4:ℝ) 4 := by
    have hh : dist r (5/4:ℝ) < 1 := by
      by_contra hn
      exact hr (Ψ.zero_of_le_dist (not_lt.mp hn))
    rw [Real.dist_eq,abs_lt] at hh
    constructor <;> linarith
  refine ⟨φ,Ψ,fun _ => rfl,Ψ.continuous.measurable,Ψ.contDiff,fun _ => Ψ.nonneg,?_,?_,
    fun _ => Ψ.le_one,hsupp⟩
  · intro r hr
    by_contra hn
    have hh := (hsupp r hn).1
    linarith
  · intro r hr
    have hmem : r ∈ Metric.closedBall (5/4:ℝ) Ψ.rIn := by
      change dist r (5/4:ℝ) ≤ 3/4
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hr.1,hr.2]
    rw [Ψ.one_of_mem_closedBall hmem]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.AssemblyLosses
section
namespace OAI
namespace Falconer
open Filter
theorem eventual_polynomial_decay {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      C*((N:ℝ)+1)^k*((2:ℝ)^N)^(-a) ≤ ((2:ℝ)^N)^(-a/2) := by
  obtain ⟨N₁,h₁⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < a/4) C
  obtain ⟨N₂,h₂⟩ := PlanarFalconer.fixed_polynomial_subpower k (by positivity : 0 < a/4)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have hR : 0 < (2:ℝ)^N := by positivity
  have hp : ((N:ℝ)+1)^k ≤ ((2:ℝ)^N)^(a/4) :=
    (pow_le_pow_left₀ (by positivity)
      (by nlinarith [show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N] : (N:ℝ)+1 ≤ 4*N+1) k).trans
      (h₂ N ((le_max_right _ _).trans hN))
  calc
    _ ≤ (((2:ℝ)^N)^(a/4)*((2:ℝ)^N)^(a/4))*((2:ℝ)^N)^(-a) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (h₁ N ((le_max_left _ _).trans hN)) hp (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR,← Real.rpow_add hR]; congr 1; ring
theorem eventual_partition_shell_decay {β θ : ℝ} (hβ : 0 < β) (hθ : 2*θ ≤ β/64) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, (k:ℝ) ≤ ((2:ℝ)^N)^θ →
      2*(k:ℝ)^2*((2:ℝ)^N)^(-β/16) ≤ ((2:ℝ)^N)^(-β/32) := by
  obtain ⟨N₀,h₀⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < β/64) 2
  refine ⟨N₀,?_⟩
  intro N hN k hk
  have hR : 0 < (2:ℝ)^N := by positivity
  have hR1 : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hk2 : (k:ℝ)^2 ≤ ((2:ℝ)^N)^(β/64) := by
    calc
      _ ≤ (((2:ℝ)^N)^θ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2
      _ = ((2:ℝ)^N)^(2*θ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1 hθ
  calc
    _ ≤ (((2:ℝ)^N)^(β/64)*((2:ℝ)^N)^(β/64))*((2:ℝ)^N)^(-β/16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (h₀ N hN) hk2 (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR,← Real.rpow_add hR]; congr 1; ring
theorem dyadic_scale_power (N : ℕ) (a : ℝ) : ((2:ℝ)^N)^a = (2:ℝ)^(a*(N:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm]
theorem summable_scale_decay {a : ℝ} (ha : 0 < a) :
    Summable (fun N : ℕ => ((2:ℝ)^N)^(-a)) := by
  simp_rw [dyadic_scale_power]
  exact PlanarFalconer.summable_dyadic_decay ha
theorem summable_polynomial_scale_decay {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) :
    Summable (fun N : ℕ => C*((N:ℝ)+1)^k*((2:ℝ)^N)^(-a)) := by
  obtain ⟨N₀,h₀⟩ := eventual_polynomial_decay (half_pos ha) |C| k
  apply (summable_scale_decay (show 0 < a/4 by positivity)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((N:ℝ)+1)^k),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hh := h₀ N hN
  have hR1 : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  calc
    _ ≤ |C| *((N:ℝ)+1)^k*((2:ℝ)^N)^(-(a/2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) (by positivity)
    _ ≤ _ := by
      have he : -(a/2)/2 = -(a/4) := by ring
      simpa only [he] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RestorationSeries
section
namespace OAI
namespace Falconer
open Filter
open scoped ENNReal Topology
public noncomputable def restorationError (Cw Ccap c lam σ : ℝ) (k₁ k₂ N : ℕ) : ℝ :=
  Cw * (Ccap*((2:ℝ)^N)^(-c) + 2*((2:ℝ)^N)^(-2:ℝ) +
    ((N:ℝ)+1)^k₁*((2:ℝ)^N)^(-lam) + ((N:ℝ)+1)^k₂*((2:ℝ)^N)^(-lam) +
    4*((N:ℝ)+1)^2*((2:ℝ)^N)^(-σ))
theorem restorationError_nonneg {Cw Ccap : ℝ} (hw : 0 ≤ Cw) (hcap : 0 ≤ Ccap)
    (c lam σ : ℝ) (k₁ k₂ N : ℕ) : 0 ≤ restorationError Cw Ccap c lam σ k₁ k₂ N := by
  unfold restorationError
  positivity
theorem restorationError_summable (Cw Ccap : ℝ) {c lam σ : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hσ : 0 < σ) (k₁ k₂ : ℕ) :
    Summable (restorationError Cw Ccap c lam σ k₁ k₂) := by
  have hcap := (summable_scale_decay hc).mul_left Ccap
  have hleaf := (summable_scale_decay (by norm_num : (0:ℝ) < 2)).mul_left 2
  have h₁ := summable_polynomial_scale_decay hlam 1 k₁
  have h₂ := summable_polynomial_scale_decay hlam 1 k₂
  have htest := summable_polynomial_scale_decay hσ 4 2
  change Summable (fun N : ℕ => Cw * (Ccap*((2:ℝ)^N)^(-c) + 2*((2:ℝ)^N)^(-2:ℝ) +
    ((N:ℝ)+1)^k₁*((2:ℝ)^N)^(-lam) + ((N:ℝ)+1)^k₂*((2:ℝ)^N)^(-lam) +
    4*((N:ℝ)+1)^2*((2:ℝ)^N)^(-σ)))
  simpa only [one_mul] using ((((hcap.add hleaf).add h₁).add h₂).add htest).mul_left Cw
theorem summable_of_restoration_error {f : ℕ → ℝ≥0∞} {Cw Ccap c lam σ : ℝ}
    (hw : 0 ≤ Cw) (hcap : 0 ≤ Ccap) (hc : 0 < c) (hlam : 0 < lam) (hσ : 0 < σ)
    (k₁ k₂ N₀ : ℕ)
    (hbound : ∀ N ≥ N₀, f N ≤ ENNReal.ofReal (restorationError Cw Ccap c lam σ k₁ k₂ N)) :
    Summable (fun N => (f N).toReal) := by
  apply (restorationError_summable Cw Ccap hc hlam hσ k₁ k₂).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound N hN)
  simpa only [ENNReal.toReal_ofReal (restorationError_nonneg hw hcap c lam σ k₁ k₂ N)] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.AssemblyErrorBound
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem dyadic_leaf_error (N : ℕ) :
    ((2:ℝ≥0∞)^(2*N))⁻¹ = ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ)) := by
  have hfin : ((2:ℝ≥0∞)^(2*N))⁻¹ ≠ ∞ := by simp
  rw [← ENNReal.ofReal_toReal hfin]
  congr 1
  simp only [ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  rw [Real.rpow_neg (by positivity),Real.rpow_two]
  congr 1
  rw [← pow_mul,Nat.mul_comm N 2]
theorem class_discard_numeric (N k : ℕ) (lam : ℝ) :
    ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^k:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam)) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ) + ((N:ℝ)+1)^k*((2:ℝ)^N)^(-lam)) := by
  have hp : ((N^k:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal (((N:ℝ)+1)^k) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg N)
      (show (N:ℝ) ≤ N+1 by linarith) k
  rw [dyadic_leaf_error]
  apply (add_le_add le_rfl (mul_le_mul' hp le_rfl)).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
theorem restoration_numeric_bound (N k₁ k₂ : ℕ) {Cw Ccap c lam σ : ℝ}
    (hw : 0 ≤ Cw) (hcap : 0 ≤ Ccap) {D X₁ X₂ V : ℝ≥0∞}
    (hD : D ≤ ENNReal.ofReal (Ccap*((2:ℝ)^N)^(-c)))
    (h₁ : X₁ ≤ ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^k₁:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    (h₂ : X₂ ≤ ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^k₂:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    (hV : V ≤ ENNReal.ofReal Cw * (D + (X₁ + X₂ +
      (4*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ))))) :
    V ≤ ENNReal.ofReal (restorationError Cw Ccap c lam σ k₁ k₂ N) := by
  apply hV.trans
  have ht : (4*(N+1)^2:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-σ)) =
      ENNReal.ofReal (4*((N:ℝ)+1)^2*((2:ℝ)^N)^(-σ)) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [ht,restorationError,ENNReal.ofReal_mul hw]
  apply mul_le_mul' le_rfl
  apply (add_le_add hD (add_le_add (add_le_add (h₁.trans (class_discard_numeric N k₁ lam))
    (h₂.trans (class_discard_numeric N k₂ lam))) le_rfl)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.MonotoneShellVariation
section
namespace OAI
namespace Falconer
open Filter
open scoped Topology
theorem summable_antitone_mass_increments (m : ℕ → ℝ)
    (hm : Antitone m) (hpos : ∀ n, 0 ≤ m n) :
    Summable (fun n => m n - m (n + 1)) := by
  apply summable_of_sum_range_le (fun n => sub_nonneg.mpr (hm (Nat.le_succ n)))
    (c := m 0)
  intro N
  have he : ∑ n ∈ Finset.range N, (m n - m (n + 1)) = m 0 - m N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  rw [he]
  exact sub_le_self _ (hpos N)
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
end
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MonotoneMeasureMass
section
namespace OAI
namespace Falconer
open MeasureTheory Set
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem summable_antitone_measure_decrements (α : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (α n)] (hα : Antitone α) :
    Summable (fun n => (α n - α (n + 1)).real univ) := by
  have hm : Antitone (fun n => (α n).real univ) := by
    intro i j hij
    exact ENNReal.toReal_mono (measure_ne_top (α i) univ) (hα hij univ)
  have hsum := summable_antitone_mass_increments (fun n => (α n).real univ)
    hm (fun _ => measureReal_nonneg)
  convert hsum using 1
  funext n
  rw [Measure.real, Measure.sub_apply MeasurableSet.univ (hα (Nat.le_succ n)),
    ENNReal.toReal_sub_of_le (hα (Nat.le_succ n) univ) (measure_ne_top (α n) univ)]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.MonotoneLowpass
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
theorem sourceShellLowpass_compact (n : ℕ) : HasCompactSupport (sourceShellLowpass n) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) ((2 : ℝ)^(n+1)))
  intro r hr
  apply sourceShellLowpass_zero
  have hn : ¬ |r| ≤ (2 : ℝ)^(n+1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hr
  exact le_of_lt (lt_of_not_ge hn)
public noncomputable def dyadicLowpassSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ((sourceShellLowpass_compact n).toSchwartzMap (sourceShellLowpass_smooth n)).postcompCLM
    Complex.ofRealCLM
@[simp] theorem dyadicLowpassSchwartz_apply (n : ℕ) (r : ℝ) :
    dyadicLowpassSchwartz n r = (sourceShellLowpass n r : ℂ) := rfl
public noncomputable def dyadicLowKernel (n : ℕ) : ℝ → ℂ :=
  sourceInverseKernel (dyadicLowpassSchwartz n)
theorem dyadicLowKernel_dilate (n : ℕ) (x : ℝ) :
    dyadicLowKernel n x = (2 : ℝ)^n • sourceLowKernel ((2 : ℝ)^n * x) := by
  have he : (dyadicLowpassSchwartz n : ℝ → ℂ) =
      fun r => sourceLowpassSchwartz (r / (2 : ℝ)^n) := by
    funext r
    simp only [dyadicLowpassSchwartz_apply, sourceLowpassSchwartz_apply,
      sourceShellLowpass, pow_zero, div_one]
  rw [dyadicLowKernel, he, sourceInverseKernel_dilate _ (by positivity),
    abs_of_pos (by positivity : (0 : ℝ) < 2^n)]
  rfl
theorem dyadicLowKernel_integrable (n : ℕ) : Integrable (dyadicLowKernel n) :=
  sourceInverseSchwartz_integrable _
theorem dyadicLowKernel_continuous (n : ℕ) : Continuous (dyadicLowKernel n) :=
  sourceInverseKernel_continuous _ (dyadicLowpassSchwartz n).integrable
theorem dyadicLowKernel_uniform_L1 (n : ℕ) :
    (∫ x, ‖dyadicLowKernel n x‖) = ∫ x, ‖sourceLowKernel x‖ := by
  simp_rw [dyadicLowKernel_dilate n, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2^n)]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun x => ‖sourceLowKernel x‖) ((2 : ℝ)^n), smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2^n)⁻¹)]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
public noncomputable def dyadicLowTerm (n : ℕ) (τ : FiniteMeasure ℝ) :
    Lp (α := ℝ) ℂ 1 volume :=
  (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1 (dyadicLowKernel n)
    (dyadicLowKernel_continuous n) (dyadicLowKernel_integrable n) τ).1).toLp
      (kernelMeasureConvolution (dyadicLowKernel n) τ)
theorem dyadicLowTerm_norm_le (n : ℕ) (τ : FiniteMeasure ℝ) :
    ‖dyadicLowTerm n τ‖ ≤ (τ : Measure ℝ).real univ * ∫ x, ‖sourceLowKernel x‖ := by
  have hi := (kernelMeasureConvolution_L1 (dyadicLowKernel n)
    (dyadicLowKernel_continuous n) (dyadicLowKernel_integrable n) τ).1
  rw [dyadicLowTerm, Lp.norm_toLp, _oai_eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  simpa only [dyadicLowKernel_uniform_L1] using
    (kernelMeasureConvolution_L1 (dyadicLowKernel n)
      (dyadicLowKernel_continuous n) (dyadicLowKernel_integrable n) τ).2
theorem dyadicLowTerm_test (n : ℕ) (τ : FiniteMeasure ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schwartzLpTest 1 φ (dyadicLowTerm n τ) =
      (2 * Real.pi)⁻¹ • ∫ r, sourceShellLowpass n r •
        (charFun (τ : Measure ℝ) r * 𝓕 φ (r / (2 * Real.pi))) := by
  rw [dyadicLowTerm, schwartzLpTest_toLp]
  simpa only [dyadicLowKernel, dyadicLowpassSchwartz_apply, Complex.real_smul] using
    schwartzKernelMeasureConvolution_test (dyadicLowpassSchwartz n) τ φ
theorem summable_dyadicLowTerm_decrements (α : ℕ → FiniteMeasure ℝ)
    (hα : Antitone (fun n => (α n : Measure ℝ))) :
    Summable (fun n => ‖dyadicLowTerm (n + 1)
      ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩ -
      dyadicLowTerm 0 ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩‖) := by
  let C := ∫ x, ‖sourceLowKernel x‖
  have hs := (Falconer.summable_antitone_measure_decrements
    (fun n => (α n : Measure ℝ)) hα).mul_left (2 * C)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  calc
    _ ≤ ‖dyadicLowTerm (n + 1)
        ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩‖ +
        ‖dyadicLowTerm 0 ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩‖ := norm_sub_le _ _
    _ ≤ ((α n : Measure ℝ) - α (n + 1)).real univ * C +
        ((α n : Measure ℝ) - α (n + 1)).real univ * C :=
      add_le_add (dyadicLowTerm_norm_le _ _) (dyadicLowTerm_norm_le _ _)
    _ = _ := by ring
end PlanarFalconer
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
theorem dyadicLowTerm_add (n : ℕ) (μ ν : FiniteMeasure ℝ) :
    dyadicLowTerm n (μ + ν) = dyadicLowTerm n μ + dyadicLowTerm n ν := by
  apply Lp.ext
  have hsum := (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1
    (dyadicLowKernel n) (dyadicLowKernel_continuous n)
    (dyadicLowKernel_integrable n) (μ + ν)).1).coeFn_toLp
  have hμ := (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1
    (dyadicLowKernel n) (dyadicLowKernel_continuous n)
    (dyadicLowKernel_integrable n) μ).1).coeFn_toLp
  have hν := (memLp_one_iff_integrable.mpr (kernelMeasureConvolution_L1
    (dyadicLowKernel n) (dyadicLowKernel_continuous n)
    (dyadicLowKernel_integrable n) ν).1).coeFn_toLp
  have hiμ := (kernelMeasureConvolution_prod_integrable (dyadicLowKernel n)
    (dyadicLowKernel_continuous n) (dyadicLowKernel_integrable n) μ).prod_right_ae
  have hiν := (kernelMeasureConvolution_prod_integrable (dyadicLowKernel n)
    (dyadicLowKernel_continuous n) (dyadicLowKernel_integrable n) ν).prod_right_ae
  filter_upwards [hsum, hμ, hν, Lp.coeFn_add (dyadicLowTerm n μ) (dyadicLowTerm n ν),
    hiμ, hiν] with x hxsum hxμ hxν hxadd hxintμ hxintν
  rw [hxadd]
  simp only [Pi.add_apply]
  change _ = _ at hxsum hxμ hxν
  rw [show dyadicLowTerm n (μ + ν) x = kernelMeasureConvolution (dyadicLowKernel n)
    (μ + ν) x from hxsum, show dyadicLowTerm n μ x =
    kernelMeasureConvolution (dyadicLowKernel n) μ x from hxμ,
    show dyadicLowTerm n ν x = kernelMeasureConvolution (dyadicLowKernel n) ν x from hxν]
  exact integral_add_measure hxintμ hxintν
theorem dyadicLowTerm_sub_of_le (n : ℕ) (μ ν : FiniteMeasure ℝ)
    (h : (ν : Measure ℝ) ≤ μ) :
    dyadicLowTerm n ⟨(μ : Measure ℝ) - ν, inferInstance⟩ =
      dyadicLowTerm n μ - dyadicLowTerm n ν := by
  let ξ : FiniteMeasure ℝ := ⟨(μ : Measure ℝ) - ν, inferInstance⟩
  change dyadicLowTerm n ξ = dyadicLowTerm n μ - dyadicLowTerm n ν
  apply eq_sub_iff_add_eq.mpr
  rw [← dyadicLowTerm_add]
  congr 1
  apply Subtype.ext
  exact Measure.sub_add_cancel_of_le h
theorem dyadicLowTerm_summation_by_parts (α : ℕ → FiniteMeasure ℝ)
    (hα : Antitone (fun n => (α n : Measure ℝ))) (M : ℕ) :
    (∑ j ∈ Finset.range M, (dyadicLowTerm (j + 1) (α j) - dyadicLowTerm j (α j))) =
      (∑ n ∈ Finset.range M,
        (dyadicLowTerm (n + 1) ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩ -
        dyadicLowTerm 0 ⟨(α n : Measure ℝ) - α (n + 1), inferInstance⟩)) +
      (dyadicLowTerm M (α M) - dyadicLowTerm 0 (α M)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      dyadicLowTerm_sub_of_le _ _ _ (hα (Nat.le_succ M)),
      dyadicLowTerm_sub_of_le _ _ _ (hα (Nat.le_succ M))]
    abel
end PlanarFalconer
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
theorem dyadicLowTerm_test_tendsto (τ : FiniteMeasure ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun n => schwartzLpTest 1 φ (dyadicLowTerm n τ)) atTop
      (𝓝 (∫ x, φ x ∂(τ : Measure ℝ))) := by
  simp_rw [dyadicLowTerm_test]
  have h := (sourceShellLowpass_fourier_test (τ : Measure ℝ)
    (fun r => 𝓕 φ (r / (2 * Real.pi)))
    ((𝓕 φ).integrable.comp_div (by positivity))).const_smul ((2 * Real.pi)⁻¹)
  rw [source_characteristic_schwartz_test] at h
  exact h
theorem dyadicLowTerm_band_test (n : ℕ) (τ : FiniteMeasure ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schwartzLpTest 1 φ (dyadicLowTerm (n + 1) τ - dyadicLowTerm n τ) =
      ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel n) τ x := by
  rw [map_sub, dyadicLowTerm_test, dyadicLowTerm_test]
  have hi (m : ℕ) : Integrable (fun r => sourceShellLowpass m r •
      (charFun (τ : Measure ℝ) r * 𝓕 φ (r / (2 * Real.pi)))) := by
    simpa only [dyadicLowpassSchwartz_apply, Complex.real_smul] using
      schwartz_cutoff_test_integrable (dyadicLowpassSchwartz m) φ τ
  rw [← smul_sub, ← integral_sub (hi _) (hi _)]
  simp_rw [← sub_smul]
  change (2 * Real.pi)⁻¹ • (∫ r, sourceShellBand n r •
    (charFun (τ : Measure ℝ) r * 𝓕 φ (r / (2 * Real.pi)))) = _
  simpa only [sourceShellKernel, sourceShellSchwartz_apply, Complex.real_smul] using
    (schwartzKernelMeasureConvolution_test (sourceShellSchwartz n) τ φ).symm
theorem dyadicLowTerm_tail_tendsto (α : ℕ → FiniteMeasure ℝ) (τ : FiniteMeasure ℝ)
    (hle : ∀ n, (τ : Measure ℝ) ≤ α n)
    (hmass : Tendsto (fun n => ((α n : Measure ℝ) - τ).real univ) atTop (𝓝 0))
    (k : ℕ → ℕ) :
    Tendsto (fun n => dyadicLowTerm (k n) (α n) - dyadicLowTerm (k n) τ)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun n => ((α n : Measure ℝ) - τ).real univ *
      ∫ x, ‖sourceLowKernel x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hmass.mul_const (∫ x, ‖sourceLowKernel x‖)
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [← dyadicLowTerm_sub_of_le _ _ _ (hle n)]
  exact dyadicLowTerm_norm_le _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.MonotoneShellCriterion
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology ENNReal
public noncomputable def movingShellL1Error (α τ : ℕ → FiniteMeasure ℝ) (n : ℕ) :
    Lp (α := ℝ) ℂ 1 volume :=
  shellL1Error (α n) τ n
theorem movingShellL1Error_norm_summable (α τ : ℕ → FiniteMeasure ℝ)
    (h : Summable (fun n => (variationDistance (α n) (τ (n+1))).toReal)) :
    Summable (fun n => ‖movingShellL1Error α τ n‖) := by
  exact (h.mul_right (∫ x, ‖sourceShellKernel 0 x‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => shellL1Error_norm_le (α n) τ n)
public noncomputable def monotoneVariationTerm (α : ℕ → FiniteMeasure ℝ) (n : ℕ) :
    Lp (α := ℝ) ℂ 1 volume :=
  dyadicLowTerm (n+1) ⟨(α n : Measure ℝ) - α (n+1), inferInstance⟩ -
  dyadicLowTerm 0 ⟨(α n : Measure ℝ) - α (n+1), inferInstance⟩
theorem monotone_shell_tests_tendsto (α : ℕ → FiniteMeasure ℝ)
    (τ : FiniteMeasure ℝ) (hα : Antitone (fun n => (α n : Measure ℝ)))
    (hle : ∀ n, (τ : Measure ℝ) ≤ α n)
    (hmass : Tendsto (fun n => ((α n : Measure ℝ) - τ).real univ) atTop (𝓝 0))
    (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun M => ∑ j ∈ Finset.range M,
      ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel j) (α j) x) atTop
      (𝓝 (schwartzLpTest 1 φ (∑' n, monotoneVariationTerm α n) +
        ((∫ x, φ x ∂(τ : Measure ℝ)) - schwartzLpTest 1 φ (dyadicLowTerm 0 τ)))) := by
  have hz : Summable (monotoneVariationTerm α) :=
    (summable_dyadicLowTerm_decrements α hα).of_norm
  have hvar := schwartzLpTest_sum_tendsto 1 φ (monotoneVariationTerm α) hz
  have herr := (dyadicLowTerm_tail_tendsto α τ hle hmass id).sub
    (dyadicLowTerm_tail_tendsto α τ hle hmass (fun _ => 0))
  simp only [sub_self] at herr
  have htesterr := (schwartzLpTest 1 φ).continuous.tendsto 0 |>.comp herr
  simp only [map_zero] at htesterr
  have hlast := ((dyadicLowTerm_test_tendsto τ φ).sub_const
    (schwartzLpTest 1 φ (dyadicLowTerm 0 τ))).add htesterr
  simp only [add_zero] at hlast
  have hlast' : Tendsto (fun M => schwartzLpTest 1 φ
      (dyadicLowTerm M (α M) - dyadicLowTerm 0 (α M))) atTop
      (𝓝 ((∫ x, φ x ∂(τ : Measure ℝ)) -
        schwartzLpTest 1 φ (dyadicLowTerm 0 τ))) := by
    convert hlast using 1
    funext M
    simp only [Function.comp_apply, map_sub, id_eq]
    abel
  have htotal := hvar.add hlast'
  convert htotal using 1
  funext M
  rw [← map_sum, ← map_add]
  change _ = schwartzLpTest 1 φ
    ((∑ n ∈ Finset.range M,
      (dyadicLowTerm (n+1) ⟨(α n : Measure ℝ) - α (n+1), inferInstance⟩ -
      dyadicLowTerm 0 ⟨(α n : Measure ℝ) - α (n+1), inferInstance⟩)) +
      (dyadicLowTerm M (α M) - dyadicLowTerm 0 (α M)))
  rw [← dyadicLowTerm_summation_by_parts α hα M, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (dyadicLowTerm_band_test j (α j) φ).symm
theorem monotone_shell_criterion (α τ : ℕ → FiniteMeasure ℝ)
    (μ : FiniteMeasure ℝ) (hα : Antitone (fun n => (α n : Measure ℝ)))
    (hle : ∀ n, (μ : Measure ℝ) ≤ α n)
    (hmass : Tendsto (fun n => ((α n : Measure ℝ) - μ).real univ) atTop (𝓝 0))
    (herror : Summable (fun n => (variationDistance (α n) (τ (n+1))).toReal))
    (hshell : Summable (fun n => ‖shellL2Term τ n‖)) :
    (μ : Measure ℝ) ≪ volume := by
  have he := (movingShellL1Error_norm_summable α τ herror).of_norm
  have hz := (summable_dyadicLowTerm_decrements α hα).of_norm
  let a : Lp (α := ℝ) ℂ 1 volume :=
    dyadicLowTerm 0 μ + ∑' n, movingShellL1Error α τ n - ∑' n, monotoneVariationTerm α n
  let b : Lp (α := ℝ) ℂ 2 volume := ∑' n, shellL2Term τ n
  have htests (φ : 𝓢(ℝ, ℂ)) :
      schwartzLpTest 1 φ a + schwartzLpTest 2 φ b = ∫ x, φ x ∂(μ : Measure ℝ) := by
    have hsum := (schwartzLpTest_sum_tendsto 1 φ _ he).add
      (schwartzLpTest_sum_tendsto 2 φ _ hshell.of_norm)
    have hsame (M : ℕ) :
        (∑ j ∈ Finset.range M, schwartzLpTest 1 φ (movingShellL1Error α τ j)) +
        (∑ j ∈ Finset.range M, schwartzLpTest 2 φ (shellL2Term τ j)) =
        ∑ j ∈ Finset.range M,
          ∫ x, φ x * kernelMeasureConvolution (sourceShellKernel j) (α j) x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact schwartzLpTest_shell_recombine (α j) τ φ j
    simp_rw [hsame] at hsum
    have huniq := tendsto_nhds_unique hsum (monotone_shell_tests_tendsto α μ hα hle hmass φ)
    dsimp [a, b]
    simp only [map_sub, map_add]
    change _ = _ at huniq
    linear_combination huniq
  let f : ℝ → ℂ := fun x => a x + b x
  have hf : LocallyIntegrable f volume :=
    ((Lp.memLp a).locallyIntegrable (by norm_num)).add
      ((Lp.memLp b).locallyIntegrable (by norm_num))
  apply absolutelyContinuous_of_smooth_test_density μ f hf
  intro g hg hc
  let φ : 𝓢(ℝ, ℂ) := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have ht := htests φ
  rw [schwartzLpTest_apply, schwartzLpTest_apply] at ht
  have ha := (φ.memLp_top volume).integrable_mul (Lp.memLp a)
  have hb := (φ.memLp 2 volume).integrable_mul (Lp.memLp b)
  change Integrable (fun x => φ x * a x) at ha
  change Integrable (fun x => φ x * b x) at hb
  change (∫ x, φ x ∂(μ : Measure ℝ)) = ∫ x, g x • f x
  rw [← ht, ← integral_add ha hb]
  apply integral_congr_ae
  filter_upwards with x
  change φ x * a x + φ x * b x = _
  simp only [φ, f, Complex.real_smul, mul_add]
  rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FilteredShellEndgame
section
namespace OAI
namespace Falconer
open MeasureTheory Set Filter
open scoped Topology ENNReal
theorem positive_volume_of_filtered_shells {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (ρ : Measure X) [IsFiniteMeasure ρ]
    (G : ℕ → Set X) (hG : ∀ n, MeasurableSet (G n)) (hmono : Antitone G)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hcarry : ρ (f ⁻¹' Dᶜ) = 0) (hpositive : 0 < ρ (⋂ n, G n))
    (τ : ℕ → FiniteMeasure ℝ)
    (herror : Summable (fun n =>
      (PlanarFalconer.variationDistance
        ⟨filteredPushforward f ρ (G n), inferInstance⟩ (τ (n+1))).toReal))
    (hshell : Summable (fun n => ‖PlanarFalconer.shellL2Term τ n‖)) :
    0 < volume D := by
  let α : ℕ → FiniteMeasure ℝ := fun n =>
    ⟨filteredPushforward f ρ (G n), inferInstance⟩
  let μ : FiniteMeasure ℝ := ⟨filteredPushforward f ρ (⋂ n, G n), inferInstance⟩
  have hα : Antitone (fun n => (α n : Measure ℝ)) :=
    antitone_filteredPushforward f hf ρ hmono
  have hle : ∀ n, (μ : Measure ℝ) ≤ α n := fun n =>
    filteredPushforward_mono f hf ρ (iInter_subset G n)
  have hac : (μ : Measure ℝ) ≪ volume :=
    PlanarFalconer.monotone_shell_criterion α τ μ hα hle
      (filteredPushforward_tail_mass_tendsto f hf ρ G hG hmono) herror hshell
  exact positive_volume_of_carried_measure D μ
    (filteredPushforward_positive f hf ρ hpositive)
    (filteredPushforward_carried f hf ρ _ hD hcarry) hac
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.DecayEndgame
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
private theorem summable_shift_one {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr hf
theorem positive_volume_of_same_scale_summable {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (ρ : Measure X) [IsFiniteMeasure ρ]
    (G : ℕ → Set X) (hG : ∀ n, MeasurableSet (G n)) (hmono : Antitone G)
    (D : Set ℝ) (hD : MeasurableSet D) (hcarry : ρ (f ⁻¹' Dᶜ) = 0)
    (hpositive : 0 < ρ (⋂ n, G n)) (τ : ℕ → FiniteMeasure ℝ)
    (herror : Summable (fun N => (PlanarFalconer.variationDistance
      ⟨filteredPushforward f ρ (G N),inferInstance⟩ (τ N)).toReal))
    {γ Cshell : ℝ} (hγ : 0 < γ) (hCshell : 0 < Cshell) (N₀ : ℕ)
    (hshell : ∀ N ≥ N₀, PlanarFalconer.shellEnergy (τ N) N ≤ Cshell*(2:ℝ)^(-γ*(N:ℝ))) :
    0 < volume D := by
  have hpos : 0 < ρ (⋂ n, G (n+1)) := hpositive.trans_le (measure_mono (by
    intro x hx
    exact mem_iInter.mpr (fun n => mem_iInter.mp hx (n+1))))
  apply positive_volume_of_filtered_shells f hf ρ (fun n => G (n+1)) (fun n => hG (n+1))
    (fun n k hnk => hmono (Nat.add_le_add_right hnk 1)) D hD hcarry hpos τ
  · convert summable_shift_one herror using 1
  · exact PlanarFalconer.shellL2Term_norm_summable τ hγ hCshell N₀ hshell
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FilteredClassShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped NNReal
theorem positive_shell_finite_sum {ι : Type*} (F : Finset ι)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (N : ℕ) {E : ℝ}
    (hτ : ∀ i ∈ F,
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun (τ i) r‖^2) ≤ E) :
    (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)),
      ‖charFun (∑ i ∈ F, τ i) r‖^2) ≤ (F.card:ℝ)^2*E := by
  have he (r : ℝ) : charFun (∑ i ∈ F, τ i) r = ∑ i ∈ F, charFun (τ i) r := by
    simpa using PlanarFalconer.charFun_weighted_sum F (fun _ => (1:ℝ≥0)) τ r
  simp_rw [he]
  have hi (i : ι) : IntegrableOn (fun r => ‖charFun (τ i) r‖^2)
      (Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1))) :=
    (continuous_charFun.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hb := PlanarFalconer.finite_weighted_shell_square F
    (volume.restrict (Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1))))
    (fun i r => charFun (τ i) r) (fun _ => (1:ℝ))
    (fun _ _ => zero_le_one) (fun i _ => hi i)
    (fun _ _ => continuous_charFun.aestronglyMeasurable)
    (fun i hi => by simpa using hτ i hi)
  simpa using hb
theorem shellEnergy_filter_mixture {ι : Type*} (F : Finset ι)
    (c : ι → ℝ≥0) (n N : ℕ) (τ : ι → Fin n → Measure ℝ)
    [∀ i j, IsFiniteMeasure (τ i j)] (hc : (∑ i ∈ F, (c i:ℝ)) ≤ 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ i ∈ F, ∀ j,
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun (τ i j) r‖^2) ≤ E) :
    PlanarFalconer.shellEnergy (∑ i ∈ F, c i • ∑ j, τ i j) N ≤ 2*(n:ℝ)^2*E := by
  apply PlanarFalconer.shellEnergy_weighted_sum_uniform F c (fun i => ∑ j, τ i j) N hc
    (by positivity)
  intro i hi
  rw [PlanarFalconer.shellEnergy_eq_twice_positive]
  have hh := positive_shell_finite_sum Finset.univ (τ i) N (fun j _ => hτ i hi j)
  simpa only [Finset.card_univ,Fintype.card_fin,mul_assoc] using
    mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ClassPairShell
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal NNReal
variable {d : ℕ}
theorem regularizationPairDistance_shell_le {k : ℕ} (hdim : 1 ≤ d)
    (Q₁ Q₂ : DyadicCube d) (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (σ κ : ℝ)
    (p₁ p₂ : List ℕ → CellPath d)
    (he₁ : ∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, regularizationLabel Q₁ μ N B₁ (p₁ T) = T)
    (he₂ : ∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, regularizationLabel Q₂ ν N B₂ (p₂ T) = T)
    (c : List ℕ × List ℕ → ℕ) (A D : Fin k → Set (Space d))
    (hm : ∀ j, MeasurableSet (A j) ∧ MeasurableSet (D j))
    (hd : Pairwise fun j l => Disjoint (A j ×ˢ D j) (A l ×ˢ D l))
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2)
    {E : ℝ} (hE : 0 ≤ E)
    (hlocal : ∀ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂),
      ∀ j : Fin k,
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)),
        ‖charFun (endpointWeightedDistance ((sourceClass Q₁ μ N B₁ (p₁ i.1)).restrict (A j))
          ((sourceClass Q₂ ν N B₂ (p₂ i.2)).restrict (D j)) 1 1 1
          (sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) (c i))
          (sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) (c i))) r‖^2) ≤ E) :
    PlanarFalconer.shellEnergy
      (regularizationPairDistance Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c (⋃ j, A j ×ˢ D j)) N ≤
        2*(k:ℝ)^2*E := by
  let : ∀ T, IsFiniteMeasure (sourceClass Q₁ μ N B₁ (p₁ T)) := fun _ => sourceClass_finite ..
  let : ∀ T, IsFiniteMeasure (sourceClass Q₂ ν N B₂ (p₂ T)) := fun _ => sourceClass_finite ..
  let τ := fun (i : List ℕ × List ℕ) (j : Fin k) =>
    endpointWeightedDistance ((sourceClass Q₁ μ N B₁ (p₁ i.1)).restrict (A j))
      ((sourceClass Q₂ ν N B₂ (p₂ i.2)).restrict (D j)) 1 1 1
      (sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) (c i))
      (sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) (c i))
  let : ∀ i j, IsFiniteMeasure (τ i j) := by
    intro i j
    apply endpointWeightedDistance_finite hdim _ _ zero_lt_one zero_lt_one hδ
      _ _ (fun x w => regularOuterMask_bounds _ _ _ _ _ _ _ x w)
      (fun x w => regularOuterMask_bounds _ _ _ _ _ _ _ x w)
    have hμ : (sourceClass Q₁ μ N B₁ (p₁ i.1)).restrict (A j) ≪ μ :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (sourceClass_absolutelyContinuous ..)
    have hν : (sourceClass Q₂ ν N B₂ (p₂ i.2)).restrict (D j) ≪ ν :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (sourceClass_absolutelyContinuous ..)
    filter_upwards [(hμ.prod hν).ae_le hsep] with z hz
    simpa only [div_one] using hz
  rw [regularizationPairDistance_eq_mixture Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ ht₁ ht₂ σ κ p₁ p₂ he₁ he₂ c A D hm hd]
  exact shellEnergy_filter_mixture _ (classPairWeight Q₁ Q₂ μ ν N B₁ B₂) k N τ
    (classPairWeight_sum_le_one Q₁ Q₂ hQ₁ hQ₂ μ ν N B₁ B₂ t₁ t₂) hE hlocal
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterParameters
section
namespace OAI
namespace Falconer
 theorem exists_outer_shell_parameters (m : ℕ) {χ : ℝ} (hχ : 0 < χ) :
    ∃ β κ σ lam η T : ℝ,
      0 < β ∧ 0 < κ ∧ κ ≤ 1 ∧ κ ≤ 1/1000 ∧ 0 < σ ∧ σ < κ/1000 ∧
      0 < lam ∧ lam ≤ σ ∧ 0 < η ∧ η ≤ 1 ∧
      4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1 ∧
      (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T ∧ β/2 ≤ T ∧
      β+((m+3:ℕ)+4)*lam < χ/4 ∧
      ((m+3:ℕ)+4)*lam+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ ≤ β/8 := by
  let d : ℝ := (m+3:ℕ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let β := min (χ/16) (1/16)
  have hβ : 0 < β := lt_min (by positivity) (by norm_num)
  have hβχ : β ≤ χ/16 := min_le_left _ _
  have hβ1 : β ≤ 1/16 := min_le_right _ _
  let κ := min (1/2000) (β/(32000*(d+1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκsmall : κ ≤ 1/2000 := min_le_left _ _
  have hκβ : κ*(32000*(d+1)) ≤ β :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let r : ℝ := 2*d+3
  let g : ℝ := (1000*(d+1)+32*d)+4*(d+1)+(d+4)
  have hr : 0 < r := by dsimp [r]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  let b : ℝ := min (χ/(16*(d+4))) (min (κ/2000)
    (min (1/(8000*r)) (min (β*κ/(128000000*r)) (β/(128*g)))))
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨σ,hσ,hσb⟩ := exists_between hb
  have hσχ : σ*(16*(d+4)) ≤ χ :=
    (le_div_iff₀ (by positivity)).mp (hσb.le.trans (min_le_left _ _))
  have hσrest : σ ≤ min (κ/2000)
      (min (1/(8000*r)) (min (β*κ/(128000000*r)) (β/(128*g)))) :=
    hσb.le.trans (min_le_right _ _)
  have hσκ : σ ≤ κ/2000 := hσrest.trans (min_le_left _ _)
  have hrest := hσrest.trans (min_le_right _ _)
  have hσr : σ*(8000*r) ≤ 1 := (le_div_iff₀ (by positivity)).mp (hrest.trans (min_le_left _ _))
  have hrest' := hrest.trans (min_le_right _ _)
  have hσi : σ*(128000000*r) ≤ β*κ :=
    (le_div_iff₀ (by positivity)).mp (hrest'.trans (min_le_left _ _))
  have hσg : σ*(128*g) ≤ β :=
    (le_div_iff₀ (by positivity)).mp (hrest'.trans (min_le_right _ _))
  let η := β/64
  let T := (20/κ+1/σ)*(3*d+2)+β+20
  have hsmall : β+(d+4)*σ < χ/4 := by nlinarith
  have hreserve : dimensionalBranchReserve (m+3) σ σ+σ = r*σ := by
    dsimp [dimensionalBranchReserve,r,d]
    ring
  have hbranch : 4000*(dimensionalBranchReserve (m+3) σ σ+σ) ≤ 1 := by
    rw [hreserve]
    nlinarith
  have hfirst : 500*d*κ ≤ β/64 := by nlinarith [mul_nonneg hκ.le hd]
  have hinv : 10^6*(dimensionalBranchReserve (m+3) σ σ+σ)/κ ≤ β/128 := by
    rw [hreserve]
    apply (div_le_iff₀ hκ).mpr
    nlinarith
  have hgraph : (d+4)*σ+outerGraphLoss m σ σ ≤ β/128 := by
    have he : (d+4)*σ+outerGraphLoss m σ σ = g*σ := by
      dsimp [outerGraphLoss,g,d]
      ring
    rw [he]
    nlinarith
  refine ⟨β,κ,σ,σ,η,T,hβ,hκ,by linarith,by linarith,hσ,by linarith,hσ,le_rfl,
    by dsimp [η]; positivity,by dsimp [η]; linarith,hbranch,?_,?_,hsmall,?_⟩
  · change (20/κ+1/σ)*(3*d+2)+10 < (20/κ+1/σ)*(3*d+2)+β+20
    linarith
  · change β/2 ≤ (20/κ+1/σ)*(3*d+2)+β+20
    have hnonneg : 0 ≤ (20/κ+1/σ)*(3*d+2) := by positivity
    linarith
  · change (d+4)*σ+(500*d*κ+10^6*(dimensionalBranchReserve (m+3) σ σ+σ)/κ+η)+outerGraphLoss m σ σ ≤ β/8
    dsimp [η]
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SpatialRestriction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
 theorem endpointTransform_restrict_indicator {d : ℕ} (μ : Measure (Space d))
    (M : ℝ) (b : Space d → Sphere d → ℂ) (S : Set (Space d)) (hS : MeasurableSet S)
    (r : ℝ) (w : Sphere d) :
    endpointTransform (μ.restrict S) M b r w =
      endpointTransform μ M (fun x u => S.indicator (fun _ => (1:ℂ)) x*b x u) r w := by
  unfold endpointTransform
  rw [← integral_indicator hS]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]
namespace DescriptorJetSymbol
public noncomputable def restrictSpatial {n K L : ℕ} {F : Finset PlanarFalconer.PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol n K L F D) (S : Set (Space (n+2))) (hS : MeasurableSet S) :
    DescriptorJetSymbol n K L F D :=
  f.spatialMultiplier (S.indicator (fun _ => (1:ℂ))) (measurable_const.indicator hS)
    (fun x => by by_cases hx : x ∈ S <;> simp [hx])
 theorem restrictSpatial_endpoint {n K L : ℕ} {F : Finset PlanarFalconer.PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol n K L F D) (S : Set (Space (n+2))) (hS : MeasurableSet S)
    (Q : DyadicCube (n+2)) (ρ μ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (masks : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+2)))
    (A M r : ℝ) (w : Sphere (n+2)) :
    endpointTransform μ M ((f.restrictSpatial S hS).value Q ρ profile N σ J i masks A) r w =
      endpointTransform (μ.restrict S) M (f.value Q ρ profile N σ J i masks A) r w := by
  rw [endpointTransform_restrict_indicator μ M _ S hS]
  congr 1
  funext x u
  exact f.spatialMultiplier_value _ _ _ Q ρ profile N σ J i masks A x u
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterRestrictedConversion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def PolicyJetData.outerRestrictedDistance {m : ℕ} (P Q : PolicyJetData m) (c : ℕ)
    (A₁ A₂ : Set (Space (m+3))) : Measure ℝ :=
  endpointWeightedDistance
    ((P.ρ.restrict (P.Q.descendant P.X).carrier).restrict A₁)
    ((Q.ρ.restrict (Q.Q.descendant Q.X).carrier).restrict A₂)
    (profileModelMass P.profile P.N P.a) (profileModelMass Q.profile Q.N Q.a) 1
    (descriptorAmbientProduct P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i (P.outerList c) P.masks)
    (descriptorAmbientProduct Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i (Q.outerList c) Q.masks)
theorem exists_outer_restricted_scalar_conversion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {σ ε : ℝ} (hσ : 0 < σ) (hσsmall : σ ≤ 1/100) (hε : 0 < ε)
    (T δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r)
    (hzero : ∀ r ≤ 0, Ψ r = 0) (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∃ K : ℕ, ∀ L : ℕ, ∀ Z : ℝ, 0 < Z → ∃ N₀ : ℕ,
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.σ = σ → Q.σ = σ →
      P.J = Q.J → P.i = 0 → Q.i = 0 → P.Z = Z → Q.Z = Z →
      P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N → N₀ ≤ P.N →
      ∀ c : ℕ, 2*c ≤ P.N →
      (∀ b ∈ P.outerList c, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b ∈ Q.outerList c, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (Q.ρ.restrict (Q.Q.descendant Q.X).carrier), δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (Q.ρ.restrict (Q.Q.descendant Q.X).carrier),
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      ∀ A₁ A₂ : Set (Space (m+3)), MeasurableSet A₁ → MeasurableSet A₂ →
      ∀ energy : ℝ, 0 ≤ energy →
      (∀ (f : DescriptorJetSymbol (m+1) K L (P.outerList c) 1)
        (g : DescriptorJetSymbol (m+1) K L (Q.outerList c) 1),
        independentAngularEnergy P.a P.t Ψ
          (fun z => endpointTransform (P.ρ.restrict (P.Q.descendant P.X).carrier)
            (profileModelMass P.profile P.N P.a)
            (f.value P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks P.Z) z.1 z.2)
          (fun z => endpointTransform (Q.ρ.restrict (Q.Q.descendant Q.X).carrier)
            (profileModelMass Q.profile Q.N Q.a)
            (g.value Q.Q Q.ρ (fun u => Q.profile (u/Q.N)) Q.N Q.σ Q.J Q.i Q.masks Q.Z) z.1 z.2) ≤ energy) →
      (∫ r in Icc ((2:ℝ)^((P.N:ℝ)-1)) ((2:ℝ)^((P.N:ℝ)+1)),
        ‖charFun (P.outerRestrictedDistance Q c A₁ A₂) r‖^2) ≤ ((2:ℝ)^P.N)^ε*energy+((2:ℝ)^P.N)^(-T) := by
  let accuracy := (T+2)/2
  obtain ⟨k,A₀,hA₀,horder⟩ := exists_two_profile_masked_shell_order hgnomonic hquadratic m
    (κ := 16*σ) (T := accuracy) (by positivity)
  let order := 2*(k+1)+(m+2)+1
  let C : ℝ := (2:ℝ)^order
  let Cerr : ℝ := δ^(-(((m+2:ℕ):ℝ)/2))*A₀*C
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr,C]; positivity
  obtain ⟨Nder,hder⟩ := uniform_two_profile_derivatives (m+3) order 4 hσ
  obtain ⟨Nfreq,hfreq⟩ := eventual_descriptor_pair_shell_regime (d := m+3) hσ (by linarith) hδ Ψ hΨ hsupp
  obtain ⟨Nrad,hrad⟩ := Regularization.fixed_constant_absorbed hσ 8
  obtain ⟨Ntwo,htwo⟩ := Regularization.fixed_constant_absorbed (half_pos hε) 2
  obtain ⟨Nerr,herr⟩ := eventual_scalar_shell_error_budget T hCerr
    (show 0 ≤ 4*V by positivity)
  refine ⟨2*k,?_⟩
  intro L Z hZ
  obtain ⟨A,B,hA,hB,hshell⟩ := horder L
  obtain ⟨Ncost,hcost⟩ := eventual_two_profile_root_shell_cost m k A B Z δ W hδ hW (half_pos hε)
  refine ⟨max (max Nder Nfreq) (max (max Nrad Ntwo) (max Nerr Ncost)),?_⟩
  intro P Q hN hσP hσQ hJ hiP hiQ hZP hZQ haP haQ htP htQ hlarge c hc hsepP hsepQ hsep hnear A₁ A₂ hA₁ hA₂ energy he0 henergy
  let := P.regular.probability
  let := Q.regular.probability
  let μ₀ := P.ρ.restrict (P.Q.descendant P.X).carrier
  let ν₀ := Q.ρ.restrict (Q.Q.descendant Q.X).carrier
  let μ := μ₀.restrict A₁
  let ν := ν₀.restrict A₂
  have hdom : μ.prod ν ≤ μ₀.prod ν₀ := Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hsep' : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W :=
    (ae_mono hdom) hsep
  have hnear' : ∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
      ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 :=
    (ae_mono hdom) hnear
  let ell := max (P.outerLongest c) (Q.outerLongest c)
  have hell : 2*ell ≤ P.N := by
    have hp := P.outerLongest_half hc
    have hq := Q.outerLongest_half (by omega : 2*c ≤ Q.N)
    dsimp [ell]
    omega
  have hNd : Nder ≤ P.N := by omega
  have hNf : Nfreq ≤ P.N := by omega
  have hNr : Nrad ≤ P.N := by omega
  have hNt : Ntwo ≤ P.N := by omega
  have hNe : Nerr ≤ P.N := by omega
  have hNc : Ncost ≤ P.N := by omega
  have hsp : ∀ r, 4 < r → Ψ r = 0 := by
    intro r hr
    by_contra hn
    exact (not_lt_of_ge hr.le) (hsupp r hn).2
  let := PlanarFalconer.sourceAngularShellMeasure_finite (P.N:ℝ) Ψ hV hΨV hsp
  let E := descriptorDerivativeScale P.N σ ell
  have hE : 1 ≤ E := descriptorDerivativeScale_ge_one P.N hσ.le ell
  have hEu : E ≤ ((2:ℝ)^P.N)^2 := descriptorDerivativeScale_le_square P.N ell hσ.le (by linarith) (by omega)
  have hlengthP : ∀ b ∈ P.outerList c, PlanarFalconer.descriptorLength b ≤ ell :=
    fun b hb => (Finset.le_sup hb).trans (le_max_left _ _)
  have hlengthQ : ∀ b ∈ Q.outerList c, PlanarFalconer.descriptorLength b ≤ ell :=
    fun b hb => (Finset.le_sup hb).trans (le_max_right _ _)
  have hradP : ∀ b ∈ P.outerList c, (descriptorMaskRadius P.N σ b)⁻¹ ≤ E := by
    intro b hb
    apply (descriptorMaskRadius_inv_le P.N σ b (hlengthP b hb)).trans
    exact mul_le_mul_of_nonneg_right (hrad P.N hNr) (by positivity)
  have hradQ : ∀ b ∈ Q.outerList c, (descriptorMaskRadius P.N σ b)⁻¹ ≤ E := by
    intro b hb
    apply (descriptorMaskRadius_inv_le P.N σ b (hlengthQ b hb)).trans
    exact mul_le_mul_of_nonneg_right (hrad P.N hNr) (by positivity)
  have hgap : 20*σ*(P.N:ℝ) ≤ (P.N:ℝ)-0 := by
    have hh := mul_le_mul_of_nonneg_right hσsmall (Nat.cast_nonneg (α := ℝ) P.N)
    linarith
  have hellR : (ell:ℝ) ≤ ((P.N:ℝ)-0)/2+σ*P.N := by
    have hh : 2*(ell:ℝ) ≤ P.N := by exact_mod_cast hell
    nlinarith [mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) P.N)]
  have hfreqP := hfreq P.N hNf ell 0 P.N (by omega) hgap hellR μ ν (by simpa using hsep'.mono (fun _ hz => hz.1))
  have hd := hder P.N hNd P.Q Q.Q P.ρ Q.ρ (fun u => P.profile (u/P.N))
    (fun u => Q.profile (u/Q.N)) P.J 0 ell (P.outerList c) (Q.outerList c) P.masks Q.masks
    (P.outerList_card c) (by simpa only [hN] using Q.outerList_card c)
    hlengthP hlengthQ (by simpa only [hσP] using hsepP) (by simpa only [hσQ,← hN] using hsepQ)
  have hM : profileModelMass P.profile P.N P.a = 1 := by simp [profileModelMass,haP,P.regular.zero]
  have hP : profileModelMass Q.profile Q.N Q.a = 1 := by simp [profileModelMass,haQ,Q.regular.zero]
  have hmass : (μ.prod ν).real univ ≤ 1 := by
    have hp : μ univ ≤ 1 := (Measure.restrict_le_self univ).trans
      ((Measure.restrict_le_self univ).trans (by simp))
    have hq : ν univ ≤ 1 := (Measure.restrict_le_self univ).trans
      ((Measure.restrict_le_self univ).trans (by simp))
    rw [measureReal_def]
    apply (ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞) ≠ ⊤) ?_).trans_eq (by norm_num)
    rw [← univ_prod_univ,Measure.prod_prod]
    simpa only [one_mul] using mul_le_mul hp hq (by positivity) (by positivity)
  have hb := hshell ((2:ℝ)^P.N) E δ W C (one_le_pow₀ (by norm_num)) hE hEu hδ hW
    (one_le_pow₀ (by norm_num)) P.Q Q.Q P.ρ Q.ρ (fun u => P.profile (u/P.N))
    (fun u => Q.profile (u/Q.N)) P.N σ P.J 0 (P.outerList c) (Q.outerList c) P.masks Q.masks
    (by simpa only [hσP] using hsepP) (by simpa only [hσQ,← hN] using hsepQ) hradP hradQ
    μ ν 1 1 1 zero_lt_one zero_lt_one zero_lt_one (by simpa using hsep') hnear'
    (fun x y l hl w => hd x y l hl w) Z hZ 0 P.N Ψ hΨ hpos hzero hone
    (by simpa using hfreqP.mono (fun _ hr => hr.2.2.1))
    (by simpa only [E,neg_mul] using hfreqP.mono (fun _ hr => hr.2.2.2)) energy
    (by
      intro f g
      have hh := henergy (f.restrictSpatial A₁ hA₁) (g.restrictSpatial A₂ hA₂)
      simp only [DescriptorJetSymbol.restrictSpatial_endpoint] at hh
      rw [hM,hP] at hh
      simpa only [haP,haQ,Nat.cast_zero,htP,hσP,hσQ,hJ,hiP,hiQ,hZP,hZQ,← hN] using hh)
  let err : ℝ := Cerr*((2:ℝ)^P.N)^(-accuracy)*(μ.prod ν).real univ
  have her0 : 0 ≤ err := by dsimp [err]; positivity
  have her : err ≤ Cerr*((2:ℝ)^P.N)^(-((T+2)/2)) := by
    simpa only [accuracy,mul_one] using mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ Cerr*((2:ℝ)^P.N)^(-accuracy))
  have he : 2*(2:ℝ)^(P.N:ℝ)*err^2*(PlanarFalconer.sourceAngularShellMeasure (P.N:ℝ) Ψ).real univ ≤ ((2:ℝ)^P.N)^(-T) := by
    apply (mul_le_mul_of_nonneg_left
      (PlanarFalconer.sourceAngularShellMeasure_real_mass_le (P.N:ℝ) Ψ hV hΨV hsp) (by positivity)).trans
    exact herr P.N hNe P.N err le_rfl her0 her
  have hcostP := hcost P.N hNc (P.outerList c) (Q.outerList c) (L+2*k)
    (P.outerList_card c) (by simpa only [hN] using Q.outerList_card c)
  have hcoeff : 2*descriptorInverseShellCost
      (descriptorRootSymbol (m+1) (P.outerList c) (L+2*k))
      (descriptorRootSymbol (m+1) (Q.outerList c) (L+2*k)) k A B 1 1 Z δ W hδ hW ≤ ((2:ℝ)^P.N)^ε := by
    calc
      _ ≤ ((2:ℝ)^P.N)^(ε/2)*((2:ℝ)^P.N)^(ε/2) :=
        mul_le_mul (htwo P.N hNt) hcostP (by unfold descriptorInverseShellCost; positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hb' : (∫ r in Icc ((2:ℝ)^((P.N:ℝ)-1)) ((2:ℝ)^((P.N:ℝ)+1)), ‖charFun (P.outerRestrictedDistance Q c A₁ A₂) r‖^2) ≤
      2*(descriptorInverseShellCost
        (descriptorRootSymbol (m+1) (P.outerList c) (L+2*k))
        (descriptorRootSymbol (m+1) (Q.outerList c) (L+2*k)) k A B 1 1 Z δ W hδ hW*energy)+
      2*(2:ℝ)^(P.N:ℝ)*err^2*(PlanarFalconer.sourceAngularShellMeasure (P.N:ℝ) Ψ).real univ := by
    unfold PolicyJetData.outerRestrictedDistance
    rw [hM,hP]
    simpa only [hσP,hσQ,hJ,hiP,hiQ,← hN,neg_zero,Real.rpow_zero,
      one_mul,sub_zero,inv_one,abs_one,mul_one,accuracy,err,Cerr,C,mul_assoc,μ,ν,μ₀,ν₀] using hb
  apply hb'.trans
  exact add_le_add (by nlinarith only [mul_le_mul_of_nonneg_right hcoeff he0]) he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RegularRestrictedShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
open PlanarFalconer (sourcePolicyBlock sourceSmoothingLevels)
theorem exists_regular_outer_restricted_shell
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {lam σ κ η T : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < σ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hgap : σ < κ/1000)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hloss : 4000*(dimensionalBranchReserve (m+3) lam σ+σ) ≤ 1)
    (hT : (20/κ+1/σ)*(3*((m+3:ℕ):ℝ)+2)+10 < T)
    {χ β : ℝ} (hχ : 0 < χ) (hβ : 0 < β)
    (hκsmall : κ ≤ 1/1000) (hTβ : β/2 ≤ T)
    (hentrySmall : β+((m+3:ℕ)+4)*lam < χ/4)
    (hdecay : ((m+3:ℕ)+4)*lam+outerRootLoss m lam σ κ η+outerGraphLoss m lam σ ≤ β/8)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ (Z : ℝ) (N₀ : ℕ), 1 ≤ Z ∧ 0 < N₀ ∧
      ∀ P Q : PolicyJetData m, P.N = Q.N → P.lam = lam → Q.lam = lam →
      P.s = (m+3:ℕ)/2+χ → Q.s = (m+3:ℕ)/2+χ →
      P.σ = σ → Q.σ = σ → P.J = sourceSmoothingLevels σ κ → Q.J = sourceSmoothingLevels σ κ →
      P.q = sourcePolicyBlock P.N κ → Q.q = sourcePolicyBlock Q.N κ →
      P.Z = Z → Q.Z = Z → P.a = 0 → Q.a = 0 → P.t = P.N → Q.t = Q.N →
      N₀ ≤ P.N → P.i = 0 → Q.i = 0 →
      P.policy = profileExcess (d := m+3) P.profile P.N →
      Q.policy = profileExcess (d := m+3) Q.profile Q.N →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ b, ∀ w : Sphere (m+3), ∃ c ∈ Q.masks b,
        dist w c ≤ descriptorMaskRadius Q.N Q.σ b/2) →
      (∀ b, ∀ w ∈ P.masks b, ∀ z ∈ P.masks b, w ≠ z →
        descriptorMaskRadius P.N P.σ b/2 ≤ dist w z) →
      (∀ b, ∀ w ∈ Q.masks b, ∀ z ∈ Q.masks b, w ≠ z →
        descriptorMaskRadius Q.N Q.σ b/2 ≤ dist w z) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (Q.ρ.restrict (Q.Q.descendant Q.X).carrier), δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (Q.ρ.restrict (Q.Q.descendant Q.X).carrier),
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      ∃ c : ℕ, 4*c ≤ P.N ∧ c+100*P.q < P.N ∧
        β*P.N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      ∀ A₁ A₂ : Set (Space (m+3)), MeasurableSet A₁ → MeasurableSet A₂ →
      (∫ r in Icc ((2:ℝ)^((P.N:ℝ)-1)) ((2:ℝ)^((P.N:ℝ)+1)),
        ‖charFun (P.outerRestrictedDistance Q c A₁ A₂) r‖^2) ≤ ((2:ℝ)^P.N)^(-β/16) := by
  have hσsmall : σ ≤ 1/100 := by linarith
  obtain ⟨Ks,hscalar⟩ := exists_outer_restricted_scalar_conversion hgnomonic hquadratic m hσ hσsmall
    (by positivity : 0 < β/8) (β/8) δ W hδ hW Ψ hΨ hpos hzero hone hV hΨV hsupp
  obtain ⟨K,L,Z,Na,hK,hZ,hNa,hangular⟩ := exists_uniform_outer_angular_decay
    hgnomonic hquadratic m hlam hσ hκ hκ1 hgap hη hη1 hloss hT
    hχ hβ hκsmall hTβ hentrySmall hdecay φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp Ks
  obtain ⟨Ns,hscalar⟩ := hscalar L Z (zero_lt_one.trans_le hZ)
  obtain ⟨Nc,hNc⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < β/16) 2
  refine ⟨Z,max Na (max Ns Nc),hZ,by omega,?_⟩
  intro P Q hN hLamP hLamQ hsP hsQ hσP hσQ hJP hJQ hqP hqQ hZP hZQ
    haP haQ htP htQ hlarge hiP hiQ hprofileP hprofileQ hcoverP hcoverQ hsepP hsepQ hsep hnear
  have hNaP : Na ≤ P.N := by omega
  have hNsP : Ns ≤ P.N := by omega
  have hNcP : Nc ≤ P.N := by omega
  obtain ⟨c,hc,hw,hclo,henergy⟩ := hangular P Q hN hLamP hLamQ hsP hsQ hσP hσQ hJP hJQ hqP hqQ
    hZP hZQ haP haQ htP htQ hNaP hiP hiQ hprofileP hprofileQ hcoverP hcoverQ hsepP hsepQ
  refine ⟨c,hc,hw,hclo,?_⟩
  intro A₁ A₂ hA₁ hA₂
  have hb := hscalar P Q hN hσP hσQ (hJP.trans hJQ.symm) hiP hiQ hZP hZQ
    haP haQ htP htQ hNsP c (by omega) (fun b _ => hsepP b) (fun b _ => hsepQ b)
    hsep hnear A₁ A₂ hA₁ hA₂ (((2:ℝ)^P.N)^(-β/4)) (by positivity) (by
      intro f g
      exact henergy (f.relax hK le_rfl (by norm_num) le_rfl)
        (g.relax hK le_rfl (by norm_num) le_rfl))
  calc
    _ ≤ ((2:ℝ)^P.N)^(β/8)*((2:ℝ)^P.N)^(-β/4)+((2:ℝ)^P.N)^(-(β/8)) := hb
    _ = 2*((2:ℝ)^P.N)^(-β/8) := by
      rw [← Real.rpow_add (by positivity),show β/8+-β/4 = -β/8 by ring]
      ring_nf
    _ ≤ ((2:ℝ)^P.N)^(β/16)*((2:ℝ)^P.N)^(-β/8) :=
      mul_le_mul_of_nonneg_right (hNc P.N hNcP) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RegularClassShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap ContDiff
 theorem exists_regular_class_shell
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {χ : ℝ} (hχ : 0 < χ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ lam σ κ β : ℝ, 0 < lam ∧ 0 < σ ∧ lam ≤ σ ∧ 0 < κ ∧ 0 < β ∧
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q₁ Q₂ : DyadicCube (m+3)), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (ρ₁ ρ₂ : Measure (Space (m+3))) (profile₁ profile₂ : ℝ → ℝ),
      Regularization.RegularizedProfileData Q₁ ρ₁ N ((m+3:ℕ)/2+χ) lam profile₁ →
      Regularization.RegularizedProfileData Q₂ ρ₂ N ((m+3:ℕ)/2+χ) lam profile₂ →
      ρ₁ Q₁.carrierᶜ = 0 → ρ₂ Q₂.carrierᶜ = 0 →
      (∀ᵐ z ∂ρ₁.prod ρ₂, δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂ρ₁.prod ρ₂,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      ∃ c : ℕ, 4*c ≤ N ∧ c+100*PlanarFalconer.sourcePolicyBlock N κ < N ∧
        β*N/(2*(m+3:ℕ)) ≤ (c:ℝ) ∧
      ∀ A₁ A₂ : Set (Space (m+3)), MeasurableSet A₁ → MeasurableSet A₂ →
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)),
        ‖charFun (endpointWeightedDistance (ρ₁.restrict A₁) (ρ₂.restrict A₂) 1 1 1
          (descriptorAmbientProduct Q₁ ρ₁ (fun u => profile₁ (u/N)) N σ
            (PlanarFalconer.sourceSmoothingLevels σ κ) 0 (regularOuterList (d := m+3) profile₁ N κ c)
            (descriptorNets (m+3) N σ))
          (descriptorAmbientProduct Q₂ ρ₂ (fun u => profile₂ (u/N)) N σ
            (PlanarFalconer.sourceSmoothingLevels σ κ) 0 (regularOuterList (d := m+3) profile₂ N κ c)
            (descriptorNets (m+3) N σ))) r‖^2) ≤ ((2:ℝ)^N)^(-β/16) := by
  obtain ⟨β,κ,σ,lam,η,T,hβ,hκ,hκ1,hκsmall,hσ,hgap,hlam,hlamσ,hη,hη1,hloss,hT,hTβ,hentry,hdecay⟩ :=
    exists_outer_shell_parameters m hχ
  obtain ⟨Z,N₀,hZ,hN₀,hmain⟩ := exists_regular_outer_restricted_shell hgnomonic hquadratic m
    hlam.le hσ hκ hκ1 hgap hη hη1 hloss hT hχ hβ hκsmall hTβ hentry hdecay
    φ Ψ hφ hΨ hsmooth hpos hzero hone hV hΨV hsupp δ W hδ hW
  refine ⟨lam,σ,κ,β,hlam,hσ,hlamσ,hκ,hβ,N₀,hN₀,?_⟩
  intro N hN Q₁ Q₂ hQ₁ hQ₂ ρ₁ ρ₂ profile₁ profile₂ hreg₁ hreg₂ hcarry₁ hcarry₂ hsep hnear
  have hNp : 0 < N := hN₀.trans_le hN
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  let P := regularRoot Q₁ hQ₁ ρ₁ profile₁ (σ := σ) hreg₁ hNp hκ hZp
  let Q := regularRoot Q₂ hQ₂ ρ₂ profile₂ (σ := σ) hreg₂ hNp hκ hZp
  have hρ₁ : ρ₁.restrict Q₁.carrier = ρ₁ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcarry₁)
  have hρ₂ : ρ₂.restrict Q₂.carrier = ρ₂ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcarry₂)
  have hp : P.ρ.restrict (P.Q.descendant P.X).carrier = ρ₁ := by
    simpa only [P,regularRoot,DyadicCube.descendant_nil] using hρ₁
  have hq : Q.ρ.restrict (Q.Q.descendant Q.X).carrier = ρ₂ := by
    simpa only [Q,regularRoot,DyadicCube.descendant_nil] using hρ₂
  obtain ⟨c,hc,hw,hclo,hbound⟩ := hmain P Q rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl hN rfl rfl rfl rfl
    (descriptorNets_cover (m+3) N σ) (descriptorNets_cover (m+3) N σ)
    (descriptorNets_separated (m+3) N σ) (descriptorNets_separated (m+3) N σ)
    (by rwa [hp,hq]) (by rwa [hp,hq])
  refine ⟨c,hc,hw,hclo,?_⟩
  intro A₁ A₂ hA₁ hA₂
  have hb := hbound A₁ A₂ hA₁ hA₂
  simpa only [PolicyJetData.outerRestrictedDistance,hp,hq,P,Q,regularRoot,
    PolicyJetData.outerList,PolicyJetData.list,regularOuterList,profileModelMass,
    DyadicCube.descendant_nil,hρ₁,hρ₂,
    Nat.cast_zero,zero_div,hreg₁.zero,hreg₂.zero,neg_zero,Real.rpow_zero] using hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RegularizationScalarShell
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal SchwartzMap ContDiff
theorem exists_regularization_scalar_shell
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {χ : ℝ} (hχ : 0 < χ)
    (φ : 𝓢(ℝ,ℂ)) (Ψ : ℝ → ℝ) (hφ : ∀ r, φ r = (Ψ r : ℂ))
    (hΨ : Measurable Ψ) (hsmooth : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ r, 0 ≤ Ψ r) (hzero : ∀ r ≤ 0, Ψ r = 0)
    (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ lam σ κ β : ℝ, 0 < lam ∧ 0 < σ ∧ lam ≤ σ ∧ 0 < κ ∧ 0 < β ∧
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q₁ Q₂ : DyadicCube (m+3)), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (μ ν : Measure (Space (m+3))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (B₁ B₂ : ℕ) (t₁ t₂ : ℝ≥0∞), 0 < t₁ → 0 < t₂ →
      ∀ p₁ p₂ : List ℕ → CellPath (m+3),
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁, regularizationLabel Q₁ μ N B₁ (p₁ T) = T) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂, regularizationLabel Q₂ ν N B₂ (p₂ T) = T) →
      (∀ T ∈ regularizationIndex Q₁ μ N B₁ t₁,
        RegularizedProfileData Q₁ (sourceClass Q₁ μ N B₁ (p₁ T)) N ((m+3:ℕ)/2+χ) lam
          (sourceUnitProfile Q₁ μ N B₁ (p₁ T))) →
      (∀ T ∈ regularizationIndex Q₂ ν N B₂ t₂,
        RegularizedProfileData Q₂ (sourceClass Q₂ ν N B₂ (p₂ T)) N ((m+3:ℕ)/2+χ) lam
          (sourceUnitProfile Q₂ ν N B₂ (p₂ T))) →
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      ∃ c : List ℕ × List ℕ → ℕ,
        (∀ i ∈ (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂), c i ≤ N) ∧
        ∀ (k : ℕ) (A D : Fin k → Set (Space (m+3))),
          (∀ j, MeasurableSet (A j) ∧ MeasurableSet (D j)) →
          (Pairwise fun j l => Disjoint (A j ×ˢ D j) (A l ×ˢ D l)) →
          PlanarFalconer.shellEnergy
            (regularizationPairDistance Q₁ Q₂ μ ν N B₁ B₂ t₁ t₂ σ κ p₁ p₂ c (⋃ j, A j ×ˢ D j)) N ≤
              2*(k:ℝ)^2*((2:ℝ)^N)^(-β/16) := by
  classical
  obtain ⟨lam,σ,κ,β,hlam,hσ,hlamσ,hκ,hβ,N₀,hN₀,hmain⟩ :=
    exists_regular_class_shell hgnomonic hquadratic m hχ φ Ψ hφ hΨ hsmooth
      hpos hzero hone hV hΨV hsupp δ W hδ hW
  refine ⟨lam,σ,κ,β,hlam,hσ,hlamσ,hκ,hβ,N₀,hN₀,?_⟩
  intro N hN Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ B₁ B₂ t₁ t₂ ht₁ ht₂ p₁ p₂ he₁ he₂ hreg₁ hreg₂ hsep hnear
  let I := (regularizationIndex Q₁ μ N B₁ t₁).product (regularizationIndex Q₂ ν N B₂ t₂)
  have hside₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hside₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  have hex (i : List ℕ × List ℕ) (hi : i ∈ I) :
      ∃ c : ℕ, c ≤ N ∧ ∀ A D : Set (Space (m+3)), MeasurableSet A → MeasurableSet D →
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)),
        ‖charFun (endpointWeightedDistance ((sourceClass Q₁ μ N B₁ (p₁ i.1)).restrict A)
          ((sourceClass Q₂ ν N B₂ (p₂ i.2)).restrict D) 1 1 1
          (sourceOuterMask Q₁ μ N B₁ σ κ (p₁ i.1) c)
          (sourceOuterMask Q₂ ν N B₂ σ κ (p₂ i.2) c)) r‖^2) ≤ ((2:ℝ)^N)^(-β/16) := by
    have hi₁ := (Finset.mem_product.mp hi).1
    have hi₂ := (Finset.mem_product.mp hi).2
    let : IsProbabilityMeasure (sourceClass Q₁ μ N B₁ (p₁ i.1)) := (hreg₁ i.1 hi₁).probability
    let : IsProbabilityMeasure (sourceClass Q₂ ν N B₂ (p₂ i.2)) := (hreg₂ i.2 hi₂).probability
    have hac := (sourceClass_absolutelyContinuous Q₁ μ N B₁ (p₁ i.1)).prod
      (sourceClass_absolutelyContinuous Q₂ ν N B₂ (p₂ i.2))
    obtain ⟨c,hc,_hw,_hclo,hb⟩ := hmain N hN Q₁ Q₂ hQ₁ hQ₂ _ _ _ _
      (hreg₁ i.1 hi₁) (hreg₂ i.2 hi₂)
      (sourceClass_parent Q₁ hside₁ μ N B₁ (p₁ i.1))
      (sourceClass_parent Q₂ hside₂ ν N B₂ (p₂ i.2)) (hac.ae_le hsep) (hac.ae_le hnear)
    exact ⟨c,by omega,hb⟩
  let c : List ℕ × List ℕ → ℕ := fun i => if hi : i ∈ I then (hex i hi).choose else 0
  have hc (i : List ℕ × List ℕ) (hi : i ∈ I) : c i ≤ N := by
    simpa only [c,dif_pos hi] using (hex i hi).choose_spec.1
  refine ⟨c,hc,?_⟩
  intro k A D hm hd
  apply regularizationPairDistance_shell_le (by omega) Q₁ Q₂ hside₁ hside₂ μ ν N B₁ B₂
    t₁ t₂ ht₁ ht₂ σ κ p₁ p₂ he₁ he₂ c A D hm hd hδ (hsep.mono fun _ h => h.1) (by positivity)
  intro i hi j
  have hb := (hex i hi).choose_spec.2 (A j) (D j) (hm j).1 (hm j).2
  simpa only [c,I,dif_pos hi] using hb
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.UnitPairEndgame
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open Regularization
theorem unit_pair_positive_distance
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {χ : ℝ} (hχ : 0 < χ) (hsd : (m+3:ℕ)/2+χ ≤ (m+3:ℕ))
    (Q₁ Q₂ : DyadicCube (m+3)) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (μ ν : ProbabilityMeasure (Space (m+3)))
    (hcarry₁ : (μ : Measure (Space (m+3))) Q₁.carrierᶜ = 0)
    (hcarry₂ : (ν : Measure (Space (m+3))) Q₂.carrierᶜ = 0)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hball₁ : ∀ x : Space (m+3), ∀ r > 0,
      (μ : Measure (Space (m+3))) (Metric.ball x r) ≤ ENNReal.ofReal (C₁*r^((m+3:ℕ)/2+χ)))
    (hball₂ : ∀ x : Space (m+3), ∀ r > 0,
      (ν : Measure (Space (m+3))) (Metric.ball x r) ≤ ENNReal.ofReal (C₂*r^((m+3:ℕ)/2+χ)))
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (hsep : ∀ᵐ z ∂(μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))),
      δ ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ W)
    (hnear : ∀ᵐ z : Space (m+3) × Space (m+3)
      ∂(μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))),
      ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8)
    (D : Set ℝ) (hD : MeasurableSet D)
    (hcarried : ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))))
      ((fun z => dist z.1 z.2) ⁻¹' Dᶜ) = 0)
    (hfilters : ∀ ω : ℝ, 0 < ω → ω ≤ 1 →
      ∃ Γ : ℕ → Set (Space (m+3) × Space (m+3)),
        (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
        0 < ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3)))) (⋂ N, Γ N) ∧
        (∀ N, ∀ z ∈ Γ N, z.1 ≠ z.2) ∧
        (∀ N, HasBorelProductPartition (Γ N) ((2:ℝ)^(2*(m+3:ℕ)*ω*(N:ℝ)))) ∧
        CapAvailable μ ν Γ ((m+3:ℕ)/2)) :
    0 < volume D := by
  classical
  obtain ⟨φ,Ψ,hφ,hΨ,hsmooth,hpos,hzero,hone,hΨV,hsupp⟩ := exists_scalar_assembly_cutoff
  obtain ⟨lam,σ,κ,β,hlam,hσ,hlamσ,hκ,hβ,Ns,hNs,hscalar⟩ :=
    exists_regularization_scalar_shell hgnomonic hquadratic m hχ φ Ψ hφ hΨ hsmooth
      hpos hzero hone (by norm_num : (0:ℝ) ≤ 1) hΨV hsupp δ W hδ hW
  have hside₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hside₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  have hs : (0:ℝ) ≤ (m+3:ℕ)/2+χ := by positivity
  obtain ⟨H₁,N₁,_hH₁,hfam₁⟩ := eventual_source_family (by omega) Q₁ hside₁ μ hcarry₁ hs hsd hC₁ hlam hball₁
  obtain ⟨H₂,N₂,_hH₂,hfam₂⟩ := eventual_source_family (by omega) Q₂ hside₂ ν hcarry₂ hs hsd hC₂ hlam hball₂
  let ω : ℝ := min 1 (β/(256*(m+3:ℕ)))
  have hω : 0 < ω := lt_min zero_lt_one (by positivity)
  have hω1 : ω ≤ 1 := min_le_left _ _
  have hθ : 2*(2*(m+3:ℕ)*ω) ≤ β/64 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 256*(m+3:ℕ))).mp (min_le_right 1 (β/(256*(m+3:ℕ))))
    dsimp only [ω]
    nlinarith
  obtain ⟨Γ,hΓ,hmono,hpositive,hne,hparts,hcaps⟩ := hfilters ω hω hω1
  obtain ⟨a,Ccap,ha,hCcap,Ncap,hcap⟩ := original_cap_removal μ ν Γ hcaps hne hσ
  obtain ⟨Nt,htest⟩ := uniform_regularizationPairExceptional_bound (d := m+3) hσ
  obtain ⟨Nv,hvar⟩ := uniform_regularization_variation (d := m+3) hσ hκ (by omega)
  obtain ⟨Np,hpartition⟩ := eventual_partition_shell_decay hβ hθ
  let N₀ := Ns+N₁+N₂+Ncap+Nt+Nv+Np
  let π : Measure (Space (m+3) × Space (m+3)) := (μ : Measure _).prod (ν : Measure _)
  let Cw : ℝ := δ^(-((((m+3:ℕ):ℝ)-1)/2))
  have hCw : 0 < Cw := Real.rpow_pos_of_pos hδ _
  let ρ := π.withDensity (distanceWeight ((((m+3:ℕ):ℝ)-1)/2))
  let : IsFiniteMeasure ρ := finite_withDensity_of_bounded π _ ENNReal.ofReal_lt_top
    (distanceWeight_upper (by omega) hδ (hsep.mono fun _ h => h.1))
  have happ : ∀ N ≥ N₀, ∃ τ : FiniteMeasure ℝ,
      PlanarFalconer.variationDistance
        ⟨filteredPushforward (fun z : Space (m+3) × Space (m+3) => dist z.1 z.2) ρ (Γ N),inferInstance⟩ τ ≤
          ENNReal.ofReal (restorationError Cw Ccap a lam σ (4*H₁+2) (4*H₂+2) N) ∧
      PlanarFalconer.shellEnergy τ N ≤ ((2:ℝ)^N)^(-β/32) := by
    intro N hN
    have hNsN : Ns ≤ N := by dsimp only [N₀] at hN; omega
    have hN₁ : N₁ ≤ N := by dsimp only [N₀] at hN; omega
    have hN₂ : N₂ ≤ N := by dsimp only [N₀] at hN; omega
    have hNcap : Ncap ≤ N := by dsimp only [N₀] at hN; omega
    have hNt : Nt ≤ N := by dsimp only [N₀] at hN; omega
    have hNv : Nv ≤ N := by dsimp only [N₀] at hN; omega
    have hNp : Np ≤ N := by dsimp only [N₀] at hN; omega
    let B₁ := N/H₁
    let B₂ := N/H₂
    let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
    have ht : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨hNpos,hB₁,hw₁,hl₁,hdiscard₁,p₁,hp₁,he₁,hreg₁⟩ := hfam₁ N hN₁
    obtain ⟨_hNpos,hB₂,hw₂,hl₂,hdiscard₂,p₂,hp₂,he₂,hreg₂⟩ := hfam₂ N hN₂
    have hwidth₁ : (B₁:ℝ) ≤ σ*N := hw₁.trans (mul_le_mul_of_nonneg_right hlamσ (Nat.cast_nonneg N))
    have hwidth₂ : (B₂:ℝ) ≤ σ*N := hw₂.trans (mul_le_mul_of_nonneg_right hlamσ (Nat.cast_nonneg N))
    have hR1 : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
    have hlarge₁ : (2:ℝ)^(N/B₁+2) ≤ ((2:ℝ)^N)^σ := hl₁.trans (Real.rpow_le_rpow_of_exponent_le hR1 hlamσ)
    have hlarge₂ : (2:ℝ)^(N/B₂+2) ≤ ((2:ℝ)^N)^σ := hl₂.trans (Real.rpow_le_rpow_of_exponent_le hR1 hlamσ)
    obtain ⟨c,hc,hsc⟩ := hscalar N hNsN Q₁ Q₂ hQ₁ hQ₂ μ ν B₁ B₂ t t ht ht p₁ p₂ he₁ he₂ hreg₁ hreg₂ hsep hnear
    obtain ⟨Dcap,hDcap,_hDsub,hDmass,hcaplaw⟩ := hcap N hNcap
    let w₀ : Sphere (m+3) := gnomonicChart (0 : Space (m+2))
    obtain ⟨τ,hτ,htv⟩ := hvar N hNv hNpos Q₁ Q₂ hQ₁ hQ₂ μ ν B₁ B₂ t t p₁ p₂ hp₁ hp₂ c hc w₀ (Γ N) Dcap (hΓ N)
      δ hδ (hsep.mono fun _ h => h.1)
    have hbad := htest N hNt Q₁ Q₂ hQ₁ hQ₂ μ ν B₁ B₂ hB₁ hB₂ hwidth₁ hwidth₂ hlarge₁ hlarge₂
      t t ht ht p₁ p₂ hp₁ hp₂ he₁ he₂ w₀ (Γ N \ Dcap) ((hΓ N).diff hDcap)
      (hcaplaw w₀).1 (hcaplaw w₀).2 κ
    refine ⟨τ,?_,?_⟩
    · apply restoration_numeric_bound N (4*H₁+2) (4*H₂+2) hCw.le hCcap.le hDmass hdiscard₁ hdiscard₂
      exact htv.trans (mul_le_mul' le_rfl (add_le_add le_rfl hbad))
    · obtain ⟨k,hk,A,B,hm,hdis,hΓeq⟩ := hparts N
      have hh := hsc k A B hm hdis
      rw [← hΓeq] at hh
      rw [hτ]
      apply hh.trans (hpartition N hNp k ?_)
      simpa only [dyadic_scale_power] using hk
  let τ : ℕ → FiniteMeasure ℝ := fun N => if hN : N₀ ≤ N then (happ N hN).choose else 0
  have herror : Summable (fun N => (PlanarFalconer.variationDistance
      ⟨filteredPushforward (fun z : Space (m+3) × Space (m+3) => dist z.1 z.2) ρ (Γ N),inferInstance⟩ (τ N)).toReal) := by
    apply summable_of_restoration_error hCw.le hCcap.le ha hlam hσ (4*H₁+2) (4*H₂+2) N₀
    intro N hN
    simpa only [τ,dif_pos hN] using (happ N hN).choose_spec.1
  have hshell : ∀ N ≥ N₀, PlanarFalconer.shellEnergy (τ N) N ≤ (1:ℝ)*(2:ℝ)^(-(β/32)*(N:ℝ)) := by
    intro N hN
    simpa only [τ,dif_pos hN,dyadic_scale_power,neg_div,one_mul] using (happ N hN).choose_spec.2
  have hρcarried : ρ ((fun z : Space (m+3) × Space (m+3) => dist z.1 z.2) ⁻¹' Dᶜ) = 0 :=
    withDensity_absolutelyContinuous _ _ hcarried
  have hlower : ∀ᵐ z ∂π, ENNReal.ofReal (W^(-((((m+3:ℕ):ℝ)-1)/2))) ≤
      distanceWeight ((((m+3:ℕ):ℝ)-1)/2) z := by
    filter_upwards [hsep] with z hz
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow_of_nonpos (hδ.trans_le hz.1) hz.2
    have hd : (1:ℝ) ≤ (m+3:ℕ) := by exact_mod_cast (show 1 ≤ m+3 by omega)
    linarith
  have hρpositive : 0 < ρ (⋂ N, Γ N) := withDensity_positive_of_lower π _
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hW _)) hlower _ (MeasurableSet.iInter hΓ) hpositive
  exact positive_volume_of_same_scale_summable _ (by fun_prop) ρ Γ hΓ hmono D hD hρcarried
    hρpositive τ herror (by positivity : 0 < β/32) zero_lt_one N₀ hshell
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PreparedEndgame
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem prepared_pair_positive_distance
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) (E : Set (Space (m+3))) (hE : IsCompact E)
    (p : PreparedOriginalPair E (1/8)) : 0 < volume (distanceSet E) := by
  classical
  let w : Sphere (m+3) := ⟨p.pair.direction,by
    rw [Metric.mem_sphere,dist_zero_right,p.pair.direction_unit]⟩
  let e := reverseNorthRotation w
  obtain ⟨a,ha,_hcontract,hcube⟩ := compact_projection_into_unitCube E hE
    e.toLinearIsometry.toContinuousLinearMap
  let f := scaledIsometry e a ha
  let F := pairHomeomorph f
  let μ := p.pair.left.map f.measurable.aemeasurable
  let ν := p.pair.right.map f.measurable.aemeasurable
  let E' := f '' E
  have hE' : IsCompact E' := hE.image f.continuous
  have hcarr₁ : (μ : Measure (Space (m+3))) (centeredUnitCube (m+3)).carrierᶜ = 0 := by
    change ((p.pair.left : Measure (Space (m+3))).map f) _ = 0
    rw [f.measurableEmbedding.map_apply]
    apply measure_mono_null _ (Measure.measure_compl_support (μ := (p.pair.left : Measure (Space (m+3)))))
    intro x hx hxs
    exact hx (hcube x (p.left_subset hxs))
  have hcarr₂ : (ν : Measure (Space (m+3))) (centeredUnitCube (m+3)).carrierᶜ = 0 := by
    change ((p.pair.right : Measure (Space (m+3))).map f) _ = 0
    rw [f.measurableEmbedding.map_apply]
    apply measure_mono_null _ (Measure.measure_compl_support (μ := (p.pair.right : Measure (Space (m+3)))))
    intro x hx hxs
    exact hx (hcube x (p.right_subset hxs))
  let χ := p.exponent-(m+3:ℕ)/2
  have hχ : 0 < χ := sub_pos.mpr p.exponent_gt
  have hexponent : (m+3:ℕ)/2+χ = p.exponent := by dsimp [χ]; ring
  have hsd : (m+3:ℕ)/2+χ ≤ (m+3:ℕ) := by
    rw [hexponent]
    exact frostman_exponent_le_dimension p.pair.left
      ((by positivity : (0:ℝ) ≤ (m+3:ℕ)/2).trans_lt p.exponent_gt)
      p.pair.constant_pos p.pair.left_frostman
  let C := p.pair.constant/a^p.exponent
  have hC : 0 ≤ C := le_of_lt (div_pos p.pair.constant_pos (Real.rpow_pos_of_pos ha _))
  have hf₁ : FrostmanBallBound (μ : Measure (Space (m+3))) ((m+3:ℕ)/2+χ) C := by
    rw [hexponent]
    exact scaledIsometry_frostman e a ha _ p.pair.left_frostman
  have hf₂ : FrostmanBallBound (ν : Measure (Space (m+3))) ((m+3:ℕ)/2+χ) C := by
    rw [hexponent]
    exact scaledIsometry_frostman e a ha _ p.pair.right_frostman
  have hrelmass : ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3)))) (F '' p.pair.relation) = 1 := by
    exact (homeomorph_pair_measure_image f (p.pair.left : Measure (Space (m+3)))
      (p.pair.right : Measure (Space (m+3))) p.pair.relation).trans p.pair.relation_mass
  have hrelmeas : MeasurableSet (F '' p.pair.relation) :=
    F.measurableEmbedding.measurableSet_image.mpr p.pair.relation_measurable
  have hmem := (mem_ae_iff_prob_eq_one hrelmeas).mpr hrelmass
  have hsep : ∀ᵐ z ∂(μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))),
      a*(p.pair.radius/2) ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ a*(2*p.pair.radius) := by
    filter_upwards [hmem] with z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := hz
    obtain ⟨hl,hu,_⟩ := p.pair.geometry x hxy.1 y hxy.2
    change a*(p.pair.radius/2) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ a*(2*p.pair.radius)
    rw [scaledIsometry_dist]
    exact ⟨mul_le_mul_of_nonneg_left hl ha.le,mul_le_mul_of_nonneg_left hu ha.le⟩
  have hnear : ∀ᵐ z : Space (m+3) × Space (m+3) ∂(μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))),
      ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 := by
    filter_upwards [hmem] with z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := hz
    have hh := (p.pair.geometry x hxy.1 y hxy.2).2.2.2.2
    change ‖NormedSpace.normalize (f x-f y)-
      (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8
    rw [scaledIsometry_normalize_sub,← linearIsometryEquiv_normalize_sub]
    change ‖NormedSpace.normalize (reverseNorthRotation w x-reverseNorthRotation w y)-
      (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8
    rw [reverseNorthRotation_cap_norm]
    exact hh.le
  have hcarried : ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3))))
      ((fun z : Space (m+3) × Space (m+3) => dist z.1 z.2) ⁻¹' (distanceSet E')ᶜ) = 0 := by
    have hnull : ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3)))) (F '' p.pair.relation)ᶜ = 0 := hmem
    apply measure_mono_null _ hnull
    rintro z hz ⟨⟨x,y⟩,hxy,rfl⟩
    exact hz ⟨f x,mem_image_of_mem _ (p.left_subset hxy.1),
      f y,mem_image_of_mem _ (p.right_subset hxy.2),rfl⟩
  have hfilters : ∀ ω : ℝ, 0 < ω → ω ≤ 1 →
      ∃ Γ : ℕ → Set (Space (m+3) × Space (m+3)),
        (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
        0 < ((μ : Measure (Space (m+3))).prod (ν : Measure (Space (m+3)))) (⋂ N, Γ N) ∧
        (∀ N, ∀ z ∈ Γ N, z.1 ≠ z.2) ∧
        (∀ N, HasBorelProductPartition (Γ N) ((2:ℝ)^(2*(m+3:ℕ)*ω*(N:ℝ)))) ∧
        CapAvailable μ ν Γ ((m+3:ℕ)/2) := by
    intro ω hω hω1
    obtain ⟨Γ,hΓ,hm,hpos,hsub,hparts,hcaps⟩ := p.filters ω hω hω1
    refine ⟨fun N => F '' Γ N,fun N => F.measurableEmbedding.measurableSet_image.mpr (hΓ N),
      fun i j hij => Set.image_mono (hm hij),?_,?_,?_,hcaps.scaledIsometry e a ha⟩
    · have he : (⋂ N, F '' Γ N) = F '' (⋂ N, Γ N) := by
        ext z
        obtain ⟨z,rfl⟩ := F.surjective z
        simp only [mem_iInter,F.injective.mem_set_image]
      rw [he]
      exact hpos.trans_le (homeomorph_pair_measure_image f (p.pair.left : Measure (Space (m+3)))
        (p.pair.right : Measure (Space (m+3))) (⋂ N,Γ N)).ge
    · intro N z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := hz
      change f x ≠ f y
      apply f.injective.ne
      have hh := (p.pair.geometry x (hsub N hxy).1 y (hsub N hxy).2).1
      exact dist_pos.mp ((half_pos p.pair.radius_pos).trans_le hh)
    · intro N
      exact (hparts N).homeomorph f
  apply positive_distance_of_scaledIsometry e a ha E
  exact unit_pair_positive_distance hgnomonic hquadratic m hχ hsd
    (centeredUnitCube _) (centeredUnitCube _) rfl rfl μ ν hcarr₁ hcarr₂ C C hC hC hf₁ hf₂
    (a*(p.pair.radius/2)) (a*(2*p.pair.radius))
    (mul_pos ha (half_pos p.pair.radius_pos))
    (mul_pos ha (mul_pos (by norm_num) p.pair.radius_pos)) hsep hnear
    (distanceSet E') (distanceSet_isCompact hE').measurableSet hcarried hfilters
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensionalMain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteHolder
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {ι α : Type*}
theorem finite_holder_equal (I : Finset ι) (B : Finset α) (hI : I.Nonempty)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, ∀ x ∈ B, 0 ≤ f i x) :
    (∑ x ∈ B, ∏ i ∈ I, (f i x) ^ (1/(I.card:ℝ))) ≤
      ∏ i ∈ I, (∑ x ∈ B, f i x) ^ (1/(I.card:ℝ)) := by
  classical
  let p : ℝ := 1/(I.card:ℝ)
  let M : ι → ℝ := fun i => ∑ x ∈ B, f i x
  have hcard : 0 < (I.card:ℝ) := by exact_mod_cast hI.card_pos
  have hp : 0 < p := one_div_pos.mpr hcard
  have hweights : ∑ _i ∈ I, p = 1 := by
    simp only [Finset.sum_const,nsmul_eq_mul,p]
    exact mul_one_div_cancel hcard.ne'
  have hMnonneg : ∀ i ∈ I, 0 ≤ M i := fun i hi =>
    Finset.sum_nonneg (fun x hx => hf i hi x hx)
  by_cases hM : ∀ i ∈ I, 0 < M i
  · let g : ι → α → ℝ := fun i x => f i x / M i
    have hg : ∀ i ∈ I, ∀ x ∈ B, 0 ≤ g i x :=
      fun i hi x hx => div_nonneg (hf i hi x hx) (hMnonneg i hi)
    have hgsum : ∀ i ∈ I, ∑ x ∈ B, g i x = 1 := by
      intro i hi
      simp only [g,← Finset.sum_div,M]
      exact div_self (hM i hi).ne'
    have hmean : ∀ x ∈ B, (∏ i ∈ I, (g i x)^p) ≤ ∑ i ∈ I, p*g i x := by
      intro x hx
      exact Real.geom_mean_le_arith_mean_weighted I (fun _ => p) (fun i => g i x)
        (fun _ _ => hp.le) hweights (fun i hi => hg i hi x hx)
    have hsum : (∑ x ∈ B, ∏ i ∈ I, (g i x)^p) ≤ 1 := by
      calc
        _ ≤ ∑ x ∈ B, ∑ i ∈ I, p*g i x := Finset.sum_le_sum hmean
        _ = ∑ i ∈ I, p*(∑ x ∈ B, g i x) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 1 := by
          calc
            _ = ∑ i ∈ I, p := Finset.sum_congr rfl (fun i hi => by rw [hgsum i hi,mul_one])
            _ = 1 := hweights
    have hprod : ∀ x ∈ B, (∏ i ∈ I, (f i x)^p) =
        (∏ i ∈ I, (M i)^p)*(∏ i ∈ I, (g i x)^p) := by
      intro x hx
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      change (f i x)^p = (M i)^p*(f i x/M i)^p
      rw [Real.div_rpow (hf i hi x hx) (hMnonneg i hi)]
      have hne : (M i)^p ≠ 0 := (Real.rpow_pos_of_pos (hM i hi) _).ne'
      field_simp
    change (∑ x ∈ B, ∏ i ∈ I, (f i x)^p) ≤ ∏ i ∈ I, (M i)^p
    calc
      _ = (∏ i ∈ I, (M i)^p)*(∑ x ∈ B, ∏ i ∈ I, (g i x)^p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hprod
      _ ≤ (∏ i ∈ I, (M i)^p)*1 :=
        mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg (fun i hi => Real.rpow_nonneg (hMnonneg i hi) _))
      _ = _ := mul_one _
  · push Not at hM
    obtain ⟨i,hi,hMi⟩ := hM
    have hzero : M i = 0 := le_antisymm hMi (hMnonneg i hi)
    have hrow : ∀ x ∈ B, f i x = 0 := by
      intro x hx
      apply le_antisymm _ (hf i hi x hx)
      calc
        f i x ≤ ∑ y ∈ B, f i y := Finset.single_le_sum (fun y hy => hf i hi y hy) hx
        _ = 0 := hzero
    have hleft : (∑ x ∈ B, ∏ j ∈ I, (f j x)^p) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.prod_eq_zero hi
      rw [hrow x hx,Real.zero_rpow hp.ne']
    change (∑ x ∈ B, ∏ i ∈ I, (f i x)^p) ≤ ∏ i ∈ I, (M i)^p
    rw [hleft]
    exact Finset.prod_nonneg (fun j hj => Real.rpow_nonneg (hMnonneg j hj) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LoomisWhitneyCoordinates
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {X : Type*} [Fintype X]
public abbrev eraseFinCoordinate {X : Type*} {n : ℕ} (i : Fin (n+1))
    (z : Fin (n+1) → X) : Fin n → X := fun j => z (i.succAbove j)
theorem sum_tuple_cons {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    (∑ z, f z) = ∑ x, ∑ y : Fin n → X, f (Fin.cons x y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => X)).sum_comp f]
  exact Fintype.sum_prod_type _
omit [Fintype X] in
@[simp] theorem remove_coordinate_cons_zero {n : ℕ} (x : X) (y : Fin n → X) :
    eraseFinCoordinate (0 : Fin (n+1)) (Fin.cons x y) = y := by
  ext j
  simp [eraseFinCoordinate]
omit [Fintype X] in
@[simp] theorem remove_coordinate_cons_succ {n : ℕ}
    (i : Fin (n+1)) (x : X) (y : Fin (n+1) → X) :
    eraseFinCoordinate i.succ (Fin.cons x y) = Fin.cons x (eraseFinCoordinate i y) :=
  Fin.cons_comp_succ_succAbove x y i
omit [Fintype X] in
theorem finite_holder_two_successor {n : ℕ} (B : Finset X) (f g : X → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) (hg : ∀ x ∈ B, 0 ≤ g x) :
    (∑ x ∈ B, (f x)^(1/((n+1:ℕ):ℝ))*(g x)^((n:ℝ)/(n+1:ℕ))) ≤
      (∑ x ∈ B, f x)^(1/((n+1:ℕ):ℝ))*(∑ x ∈ B, g x)^((n:ℝ)/(n+1:ℕ)) := by
  classical
  let h : Fin (n+1) → X → ℝ := Fin.cases f (fun _ => g)
  have hh : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), ∀ x ∈ B, 0 ≤ h i x := by
    intro i _ x hx
    refine Fin.cases (hf x hx) (fun _ => hg x hx) i
  have hc := finite_holder_equal Finset.univ B (by simp) h hh
  have hp (u v : ℝ) (hv : 0 ≤ v) :
      (∏ i : Fin (n+1), (Fin.cases u (fun _ => v) i)^(1/((n+1:ℕ):ℝ))) =
        u^(1/((n+1:ℕ):ℝ))*v^((n:ℝ)/(n+1:ℕ)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← Real.rpow_mul_natCast hv]
    congr 2
    push_cast
    ring
  have hleft : (∑ x ∈ B, ∏ i : Fin (n+1), h i x^(1/((n+1:ℕ):ℝ))) =
      ∑ x ∈ B, f x^(1/((n+1:ℕ):ℝ))*g x^((n:ℝ)/(n+1:ℕ)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← hp (f x) (g x) (hg x hx)]
    apply Finset.prod_congr rfl
    intro i _
    refine Fin.cases rfl (fun _ => rfl) i
  have hright : (∏ i : Fin (n+1), (∑ x ∈ B, h i x)^(1/((n+1:ℕ):ℝ))) =
      (∑ x ∈ B, f x)^(1/((n+1:ℕ):ℝ))*(∑ x ∈ B, g x)^((n:ℝ)/(n+1:ℕ)) := by
    have he : (fun i : Fin (n+1) => ∑ x ∈ B, h i x) =
        Fin.cases (∑ x ∈ B, f x) (fun _ => ∑ x ∈ B, g x) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    change (∏ i : Fin (n+1), ((fun i => ∑ x ∈ B, h i x) i)^(1/((n+1:ℕ):ℝ))) = _
    rw [he]
    exact hp _ _ (Finset.sum_nonneg hg)
  simpa only [Finset.card_univ,Fintype.card_fin,hleft,hright] using hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.WeightedLoomisStep
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {X : Type*} [Fintype X]
theorem finite_root_product_raise {ι : Type*} (I : Finset ι) {n : ℕ} (hn : 0 < n)
    (b : ι → ℝ) (hb : ∀ i ∈ I, 0 ≤ b i) :
    (∏ i ∈ I, (b i)^(1/(n:ℝ)))^((n:ℝ)/((n+1:ℕ):ℝ)) =
      ∏ i ∈ I, (b i)^(1/((n+1:ℕ):ℝ)) := by
  rw [← Real.finsetProd_rpow I _ (fun i hi => Real.rpow_nonneg (hb i hi) _) _]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Real.rpow_mul (hb i hi)]
  congr 1
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
public def FiniteWeightedLoomis (n : ℕ) (X : Type*) [Fintype X] : Prop :=
  ∀ f : Fin (n+1) → (Fin n → X) → ℝ, (∀ i z, 0 ≤ f i z) →
    (∑ z : Fin (n+1) → X, ∏ i : Fin (n+1), (f i (eraseFinCoordinate i z))^(1/(n:ℝ))) ≤
      ∏ i : Fin (n+1), (∑ y : Fin n → X, f i y)^(1/(n:ℝ))
theorem finite_weighted_loomis_step {n : ℕ} (hn : 0 < n)
    (ih : FiniteWeightedLoomis n X) : FiniteWeightedLoomis (n+1) X := by
  classical
  intro f hf
  let g : Fin (n+1) → (Fin n → X) → ℝ := fun i y => ∑ x : X, f i.succ (Fin.cons x y)
  have hg : ∀ i y, 0 ≤ g i y := fun i y => Finset.sum_nonneg (fun x _ => hf _ _)
  let H : (Fin (n+1) → X) → ℝ := fun y => ∏ i : Fin (n+1), (g i (eraseFinCoordinate i y))^(1/(n:ℝ))
  have hH : ∀ y, 0 ≤ H y := fun y => Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hg _ _) _)
  let p : ℝ := 1/((n+1:ℕ):ℝ)
  let q : ℝ := (n:ℝ)/((n+1:ℕ):ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hh : (∑ y, H y) ≤ ∏ i : Fin (n+1), (∑ z, g i z)^(1/(n:ℝ)) := ih g hg
  have hfirst :
      (∑ z : Fin (n+2) → X, ∏ i : Fin (n+2), (f i (eraseFinCoordinate i z))^p) ≤
        ∑ y : Fin (n+1) → X, (f 0 y)^p*(H y)^q := by
    rw [sum_tuple_cons,Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    have he : (∑ x : X, ∏ i : Fin (n+2), (f i (eraseFinCoordinate i (Fin.cons x y)))^p) =
        (f 0 y)^p*(∑ x : X, ∏ i : Fin (n+1), (f i.succ (Fin.cons x (eraseFinCoordinate i y)))^p) := by
      simp only [Fin.prod_univ_succ,remove_coordinate_cons_zero,remove_coordinate_cons_succ,
        Finset.mul_sum]
    rw [he]
    have hc := finite_holder_equal (Finset.univ : Finset (Fin (n+1)))
      (Finset.univ : Finset X) (by simp)
      (fun i x => f i.succ (Fin.cons x (eraseFinCoordinate i y))) (fun i _ x _ => hf _ _)
    have hr : (∏ i : Fin (n+1), (g i (eraseFinCoordinate i y))^p) = (H y)^q :=
      (finite_root_product_raise Finset.univ hn _ (fun i _ => hg _ _)).symm
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hf _ _) _)
    rw [← hr]
    simpa only [Finset.card_univ,Fintype.card_fin,p,g] using hc
  have houter := finite_holder_two_successor (n := n) (Finset.univ : Finset (Fin (n+1) → X))
    (f 0) H (fun y _ => hf _ _) (fun y _ => hH y)
  have hraise := Real.rpow_le_rpow (Finset.sum_nonneg (fun y _ => hH y)) hh hq
  have hgSum (i : Fin (n+1)) : (∑ z : Fin n → X, g i z) = ∑ y : Fin (n+1) → X, f i.succ y := by
    rw [sum_tuple_cons]
    exact Finset.sum_comm
  have hraise' : (∑ y, H y)^q ≤ ∏ i : Fin (n+1), (∑ y, f i.succ y)^p := by
    apply hraise.trans_eq
    rw [finite_root_product_raise Finset.univ hn _ (fun i _ => Finset.sum_nonneg (fun y _ => hg _ _))]
    apply Finset.prod_congr rfl
    intro i _
    rw [hgSum]
  change (∑ z : Fin (n+2) → X, ∏ i : Fin (n+2), (f i (eraseFinCoordinate i z))^p) ≤
    ∏ i : Fin (n+2), (∑ y : Fin (n+1) → X, f i y)^p
  apply hfirst.trans
  apply houter.trans
  rw [Fin.prod_univ_succ]
  exact mul_le_mul_of_nonneg_left hraise' (Real.rpow_nonneg (Finset.sum_nonneg (fun y _ => hf _ _)) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.WeightedLoomisBase
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {X : Type*} [Fintype X]
private def twoCoordinateEquiv : (Fin 2 → X) ≃ (Fin 1 → X) × (Fin 1 → X) where
  toFun z := (eraseFinCoordinate 0 z,eraseFinCoordinate 1 z)
  invFun w := Fin.cons (w.2 0) (fun _ => w.1 0)
  left_inv z := by
    funext i
    fin_cases i <;> rfl
  right_inv w := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
theorem finite_weighted_loomis_one : FiniteWeightedLoomis 1 X := by
  classical
  intro f _hf
  simp only [Nat.cast_one,div_one,Real.rpow_one]
  change (∑ z : Fin 2 → X, ∏ i : Fin 2, f i (eraseFinCoordinate i z)) ≤
    ∏ i : Fin 2, ∑ y : Fin 1 → X, f i y
  simp only [Fin.prod_univ_two]
  have he : (∑ z : Fin 2 → X, f 0 (eraseFinCoordinate 0 z)*f 1 (eraseFinCoordinate 1 z)) =
      ∑ w : (Fin 1 → X) × (Fin 1 → X), f 0 w.1*f 1 w.2 := by
    rw [← (twoCoordinateEquiv (X := X)).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    have hh := (twoCoordinateEquiv (X := X)).apply_symm_apply w
    exact congrArg (fun z : (Fin 1 → X) × (Fin 1 → X) => f 0 z.1*f 1 z.2) hh
  rw [he,Fintype.sum_prod_type]
  exact le_of_eq (by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum])
theorem finite_weighted_loomis_whitney (n : ℕ) (hn : 1 ≤ n) : FiniteWeightedLoomis n X := by
  induction n,hn using Nat.le_induction with
  | base => exact finite_weighted_loomis_one
  | succ n hn ih => exact finite_weighted_loomis_step (by omega) ih
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_13 : Prop := ∀ (k : ℕ), 13 ≤ k + 13
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_13

def H2 : Prop := OAI.Falconer._falcMilestone_13 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
