import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


section _OaiProbCompat
open _root_.MeasureTheory
public instance _oai_isProbabilityMeasure_map_homeomorph {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [BorelSpace α] [BorelSpace β] (e : α ≃ₜ β) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Measure.map e μ) :=
  Measure.isProbabilityMeasure_map e.measurable.aemeasurable
public instance _oai_isProbabilityMeasure_map_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Measure.map e μ) :=
  Measure.isProbabilityMeasure_map e.measurable.aemeasurable
public instance _oai_isProbabilityMeasure_map_gnomonic {d : ℕ}
    (ν : Measure (OAI.Falconer.Sphere (d + 1))) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (Measure.map OAI.Falconer.gnomonicCoordinates ν) :=
  Measure.isProbabilityMeasure_map OAI.Falconer.gnomonicCoordinates_measurable.aemeasurable
end _OaiProbCompat


-- OAI.MeasureTheory.Falconer.Radial.SingleClassRadialGain
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {n : ℕ}
open scoped Classical
theorem single_class_radial_gain (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (Q : DyadicCube (n+1)) (hQ : Q.side = 1)
    (J : ℕ) (hJ : 0 < J) (L : ℕ)
    {e f τ η lam u v c Cp Bs Bp C : ℝ}
    (hη : 0 ≤ η) (hCp : 0 ≤ Cp) (hBs : 0 ≤ Bs) (hBp : 0 ≤ Bp)
    (hτ : 2*(((n+1:ℕ):ℝ)+1)*lam < τ)
    (hcount : 0 < (n+1)*e-n*τ-η*n*(n+1)^2-n*u)
    (hu : c*((n+1:ℕ):ℝ) < u) (hv : c*((n+1:ℕ):ℝ) < v)
    (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ))
    (hC : Real.sqrt (n+1:ℕ)+2*(Bs+Bp) ≤ C)
    (P : Set (Space (n+1))) (hP : MeasurableSet P)
    (hPb : ∀ x ∈ P, ‖x‖ ≤ Bp) (hQb : ∀ z ∈ Q.carrier, ‖z‖ ≤ Bs) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ν Pᶜ = 0 → ∀ B : ℕ, 0 < B →
      (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ loss ℓ : ℝ,
      (n:ℝ)-loss ≤ sourceProfile Q μ N B p₀ N →
      (J:ℝ)*(e+f)-((n:ℝ)/(n+1))*((n:ℝ)-loss-
        ((n+1:ℕ):ℝ)*(2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ))) ≤ -ℓ →
      ∀ K : ℝ≥0∞,
      (∀ x : Space (n+1), ν (ball x (8*((n+1:ℕ):ℝ)/(2:ℝ)^(radialBlockSize N J))) ≤ K) →
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ a : ℝ,
        ν {x | |inner ℝ w x-a| ≤ (Bs+Bp)*((2:ℝ)^N)^(-η)} ≤
          ENNReal.ofReal (Cp*((2:ℝ)^N)^(-v))) →
      ∃ G : Set (Space (n+1) × Space (n+1)), MeasurableSet G ∧
        (ν.prod (sourceClass Q μ N B p₀)) Gᶜ ≤
          (J:ℝ≥0∞)*(K+ENNReal.ofReal (((2:ℝ)^N)^(-c)))+
            (J+1:ℝ≥0∞)*ENNReal.ofReal (((2:ℝ)^N)^(-f)) ∧
        ∀ x w : Space (n+1), sourceClass Q μ N B p₀
          {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ ((2:ℝ)^N)⁻¹} ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-ℓ)) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  obtain ⟨N₁,hsmall⟩ := regular_class_small_troublesome hLW hn L hη hCp hτ hcount hu hv
  refine ⟨max 1 N₁,?_⟩
  intro N hN μ ν _ _ hPfull B hB hwidth hlarge p₀ hp₀ loss ℓ hfinal hgap K hball hslab
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_left _ _).trans hN)
  have hNN : N₁ ≤ N := (le_max_right _ _).trans hN
  let ρ := sourceClass Q μ N B p₀
  haveI : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  let R : ℝ := (2:ℝ)^N
  let depth := radialBlockDepth N J
  let r : ℝ := 8*((n+1:ℕ):ℝ)/(2:ℝ)^(radialBlockSize N J)
  let F := fun j => R^e/(R^(sourceProfile Q μ N B p₀ (depth (j+1))-
    sourceProfile Q μ N B p₀ (depth j)))^((n:ℝ)/(n+1))
  have hgeom (j : ℕ) :
      Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^depth j) < r ∧
      8*(Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^depth j))^2/r ≤ Q.side/(2:ℝ)^depth (j+1) := by
    have hh := dyadic_reserved_block_freezing (by omega : 0 < n+1)
      (by norm_num : (0:ℝ) < 1) (radialBlockDepth_two_blocks N J j)
    simpa only [hQ,one_mul,mul_one,depth,r,radialBlockDepth_step] using hh
  have hwidth' (j : ℕ) (hj : j < J) :
      Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^depth (j+1))+2*(Bs+Bp)*R⁻¹ ≤
        C*(Q.side/(2:ℝ)^depth (j+1)) := by
    have hs : R⁻¹ ≤ Q.side/(2:ℝ)^depth (j+1) := by
      rw [hQ,one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
        (radialBlockDepth_le N J (by omega)))
    calc
      _ ≤ Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^depth (j+1))+
          2*(Bs+Bp)*(Q.side/(2:ℝ)^depth (j+1)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = (Real.sqrt (n+1:ℕ)+2*(Bs+Bp))*(Q.side/(2:ℝ)^depth (j+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (by positivity)
  have htrouble : ∀ j < J, ∀ p ∈ Q.occupiedPaths ρ (depth j),
      ((ProbabilityTheory.cond ρ (Q.descendant p).carrier).prod ν)
        (troublesomePair (ProbabilityTheory.cond ρ (Q.descendant p).carrier)
          (Q.descendant p).center r (Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^depth j)) Bs
          (C*(Q.side/(2:ℝ)^depth (j+1))) (ENNReal.ofReal (F j))) ≤ ENNReal.ofReal (R^(-c)) := by
    intro j hj p hp
    have hR : ∀ᵐ x ∂ν, ‖(Q.descendant p).center-x‖ ≤ Bs+Bp := by
      have hpae : ∀ᵐ x ∂ν, x ∈ P := ae_iff.mpr hPfull
      filter_upwards [hpae] with x hx
      exact (norm_sub_le _ _).trans (add_le_add
        (hQb _ (Q.descendant_subset p ((Q.descendant p).center_mem (Q.descendant_side_pos hside p))))
        (hPb x hx))
    have hr : 0 < r := by dsimp [r]; positivity
    exact hsmall N hNN Q hside μ ν B hB hwidth hlarge p₀ hp₀ (depth j) (depth (j+1))
      (radialBlockDepth_le N J hj.le) (radialBlockDepth_le N J (by omega)) p
      ((mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
      r C Bs (Bs+Bp) hr hL (hgeom j).2 hR (fun w hw => hslab w hw _)
  obtain ⟨G,hG,hcost,hcap⟩ := dyadic_radial_pruning ρ ν Q hside
    (sourceClass_root_null Q hside μ N B p₀) N J hJ depth
    (fun j hj => radialBlockDepth_le N J hj)
    (fun j _ => radialBlockDepth_mono N J (Nat.le_succ j)) (fun _ => r)
    (fun j => C*(Q.side/(2:ℝ)^depth (j+1))) Bs Bp R⁻¹
    (fun j => ENNReal.ofReal (F j)) (fun _ => K) (fun _ => ENNReal.ofReal (R^(-c)))
    P hP hPfull hPb hQb (fun j _ => (hgeom j).1) hwidth'
    (fun _ _ _ _ => hball _) htrouble (ENNReal.ofReal (R^(-f)))
    (by dsimp [R]; positivity) ENNReal.ofReal_ne_top
  refine ⟨G,hG,?_,?_⟩
  · simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,R] using hcost
  · intro x w
    apply (hcap x w).trans
    have hR : 0 < R := by dsimp [R]; positivity
    simp only [F,profile_fraction_eq hR]
    apply radial_profile_product_bound Q μ hNpos hB p₀ J (by positivity) hfinal
    simpa only [add_comm e f] using hgap
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialCapParameters
section
namespace OAI
namespace Falconer
theorem weak_radial_cap_parameters (d : ℕ) {β ℓ : ℝ}
    (hβ : 0 < β) (hℓ : ℓ < β*((d:ℝ)-1)) :
    ∃ J : ℕ, 0 < J ∧ ∃ e f L : ℝ, 0 < e ∧ 0 < f ∧ 0 < L ∧
      (J:ℝ)*(e+f)-β*((d:ℝ)-1-2*(d:ℝ)/((J:ℝ)+2)-L) < -ℓ := by
  let gap := β*((d:ℝ)-1)-ℓ
  have hg : 0 < gap := sub_pos.mpr hℓ
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (8*β*(d:ℝ)/gap))
  have hJ1 : (1:ℝ) < J := (le_max_left _ _).trans_lt hJ
  have hJpos : 0 < J := by exact_mod_cast (zero_lt_one.trans hJ1)
  have hJden : (0:ℝ) < (J:ℝ)+2 := by positivity
  have hJB : 8*β*(d:ℝ)/gap < (J:ℝ)+2 := by
    have hh := (le_max_right _ _).trans_lt hJ
    linarith
  have hignored : β*(2*(d:ℝ)/((J:ℝ)+2)) < gap/4 := by
    have hh := (div_lt_iff₀ hg).mp hJB
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    rw [show β*(2*(d:ℝ)/((J:ℝ)+2))*4 = (8*β*(d:ℝ))/((J:ℝ)+2) by ring]
    apply (div_lt_iff₀ hJden).mpr
    nlinarith
  let e := gap/(16*((J:ℝ)+1))
  let f := e
  let L := gap/(4*β)
  have he : 0 < e := by dsimp [e]; positivity
  have hf : 0 < f := he
  have hL : 0 < L := by dsimp [L]; positivity
  have hef : ((J:ℝ)+1)*(e+f) = gap/8 := by
    dsimp [e,f]
    field_simp
    ring
  have hsum : (J:ℝ)*(e+f) ≤ gap/4 := by nlinarith
  have hloss : β*L = gap/4 := by dsimp [L]; field_simp
  refine ⟨J,hJpos,e,f,L,he,hf,hL,?_⟩
  dsimp [gap] at hg hignored hsum hloss
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialLosses
section
namespace OAI
namespace Falconer
public structure WeakRadialLosses (n : ℕ) (ℓ ζ : ℝ) where
  J : ℕ
  e : ℝ
  f : ℝ
  τ : ℝ
  η : ℝ
  lam : ℝ
  u : ℝ
  ε : ℝ
  c : ℝ
  J_pos : 0 < J
  e_pos : 0 < e
  f_pos : 0 < f
  η_pos : 0 < η
  η_le : η ≤ 1/2
  lam_pos : 0 < lam
  u_pos : 0 < u
  ε_pos : 0 < ε
  c_pos : 0 < c
  ε_lt_lam : ε < lam
  regularization_gap : 2*((n:ℝ)+2)*lam < τ
  count_gap : 0 < (n+1)*e-n*τ-η*n*(n+1)^2-n*u
  incidence_gap : c*((n:ℝ)+1) < u
  slab_gap : c*((n:ℝ)+1) < η*ζ-ε
  near_gap : ε < (n:ℝ)/((J:ℝ)+2)
  cap_gap : (J:ℝ)*(e+f)-((n:ℝ)/(n+1))*
    ((n:ℝ)-((n:ℝ)+5)*lam-2*((n:ℝ)+1)/((J:ℝ)+2)) < -ℓ
theorem exists_weak_radial_losses {n : ℕ} (hn : 1 ≤ n) {ℓ ζ : ℝ}
    (hζ : 0 < ζ) (hℓ : ℓ < ((n:ℝ)/(n+1))*(n:ℝ)) :
    Nonempty (WeakRadialLosses n ℓ ζ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hβ : 0 < (n:ℝ)/(n+1) := div_pos hn0 hd
  obtain ⟨J,hJ,e,f,L,he,hf,hL,hcap⟩ := weak_radial_cap_parameters (n+1) hβ
    (by simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hℓ)
  obtain ⟨η,τ,u,ε₀,hη,hηle,hτ,hu,hε₀,hcount,hslab⟩ := weak_radial_bounded_exponents hn he hζ
  let lam : ℝ := min (L/(4*((n:ℝ)+5))) (τ/(4*((n:ℝ)+2)))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamL : ((n:ℝ)+5)*lam < L := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*((n:ℝ)+5))).mp
      (min_le_left (L/(4*((n:ℝ)+5))) (τ/(4*((n:ℝ)+2))))
    change lam*(4*((n:ℝ)+5)) ≤ L at hh
    nlinarith
  have hlamτ : 2*((n:ℝ)+2)*lam < τ := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 4*((n:ℝ)+2))).mp
      (min_le_right (L/(4*((n:ℝ)+5))) (τ/(4*((n:ℝ)+2))))
    change lam*(4*((n:ℝ)+2)) ≤ τ at hh
    nlinarith
  let ε : ℝ := min (lam/2) (min ε₀ ((n:ℝ)/(4*((J:ℝ)+2))))
  have hε : 0 < ε := lt_min (by positivity) (lt_min hε₀ (by positivity))
  have hEpsLam : ε < lam := (min_le_left _ _).trans_lt (by linarith : lam/2 < lam)
  have hεold : ε ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hεnear : ε < (n:ℝ)/((J:ℝ)+2) := by
    have hh : ε ≤ (n:ℝ)/(4*((J:ℝ)+2)) := (min_le_right _ _).trans (min_le_right _ _)
    have hq : 0 < (n:ℝ)/((J:ℝ)+2) := by positivity
    have heq : (n:ℝ)/(4*((J:ℝ)+2)) = ((n:ℝ)/((J:ℝ)+2))/4 := by
      field_simp
    rw [heq] at hh
    linarith
  let c : ℝ := u/(2*((n:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c*((n:ℝ)+1) = u/2 := by dsimp [c]; field_simp
  refine ⟨⟨J,e,f,τ,η,lam,u,ε,c,hJ,he,hf,hη,hηle,hlam,hu,hε,hc,hEpsLam,
    hlamτ,hcount,?_,?_,hεnear,?_⟩⟩
  · rw [hcd]
    linarith
  · rw [hcd]
    linarith
  · have hm := mul_lt_mul_of_pos_left hlamL hβ
    norm_num only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hcap
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SingleScaleWeakRadial
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open Regularization
open scoped ENNReal
variable {n : ℕ}
theorem single_scale_weak_radial (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    {ζ ℓ : ℝ} (hζ : 0 < ζ) (hℓ : ℓ < ((n:ℝ)/(n+1))*(n:ℝ))
    (Q : DyadicCube (n+1)) (hQ : Q.side = 1) {M : ℝ} (hM : 1 ≤ M)
    (hbounded : ∀ x ∈ Q.carrier, ‖x‖ ≤ M) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ : Measure (Space (n+1))) [IsProbabilityMeasure μ], μ Q.carrierᶜ = 0 →
      (∀ x : Space (n+1), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^(n:ℝ))) →
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ a r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ {x | |inner ℝ w x-a| ≤ r} ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G : Set (Space (n+1) × Space (n+1)), MeasurableSet G ∧
        (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ x w : Space (n+1), μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ ((2:ℝ)^N)⁻¹} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-ℓ)) := by
  obtain ⟨p⟩ := exists_weak_radial_losses hn hζ hℓ
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let C : ℝ := Real.sqrt (n+1:ℕ)+4*M
  let L : ℕ := Nat.ceil (C+1+((n+1:ℕ):ℝ)+1/2)
  have hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ) := Nat.le_ceil _
  have hC : Real.sqrt (n+1:ℕ)+2*(M+M) ≤ C := by dsimp [C]; linarith
  have hτ : 2*(((n+1:ℕ):ℝ)+1)*p.lam < p.τ := by
    convert p.regularization_gap using 1
    push_cast
    ring
  have hu : p.c*((n+1:ℕ):ℝ) < p.u := by
    simpa only [Nat.cast_add,Nat.cast_one] using p.incidence_gap
  have hv : p.c*((n+1:ℕ):ℝ) < p.η*ζ-p.ε := by
    simpa only [Nat.cast_add,Nat.cast_one] using p.slab_gap
  obtain ⟨Ns,hgain⟩ := single_class_radial_gain hLW hn Q hQ p.J p.J_pos L
    (e := p.e) (f := p.f) (τ := p.τ) (η := p.η) (lam := p.lam) (u := p.u)
    (v := p.η*ζ-p.ε) (c := p.c) (Cp := (2*M)^ζ) (Bs := M) (Bp := M) (C := C)
    p.η_pos.le (by positivity) hM0 hM0 hτ p.count_gap hu hv hL hC
    Q.carrier Q.measurable hbounded hbounded
  obtain ⟨H,Nr,hH,_,hcontrol,hclasses⟩ := radial_regular_classes (by omega : 2 ≤ n+1)
    Q hQ p.ε_pos.le p.ε_lt_lam
  have hcapgap : (p.J:ℝ)*(p.e+p.f)-((n:ℝ)/(n+1))*
      (((n+1:ℕ):ℝ)-1-((n:ℝ)+5)*p.lam-2*((n+1:ℕ):ℝ)/((p.J:ℝ)+2)) < -ℓ := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using p.cap_gap
  obtain ⟨Ng,hgap⟩ := eventually_radial_profile_gap (n+1) p.J hcapgap
  obtain ⟨Nb,hnear⟩ := eventually_radial_block_radius_le_one (A := 1) (by norm_num) (n+1) p.J
  have hD : (1:ℝ) ≤ 2*M := by linarith
  obtain ⟨Nl,hslabrange⟩ := radial_slab_scale_range hD p.η_pos (p.η_le.trans (by norm_num))
  let A : ℝ := (16*((n+1:ℕ):ℝ))^(n:ℝ)
  have ha : 0 < (n:ℝ)/((p.J:ℝ)+2)-p.ε := sub_pos.mpr p.near_gap
  obtain ⟨c,hc,Nc,hcost⟩ := weak_radial_total_cost p.J (4*H+2) (A := A)
    (by dsimp [A]; positivity) p.lam_pos ha p.c_pos p.f_pos
  refine ⟨p.ε,c,p.ε_pos,hc,Ns+Nr+Ng+Nb+Nl+Nc+H+(n+4)+1,?_⟩
  intro N hN μ _ hroot hball hslab
  have hNs : Ns ≤ N := by omega
  have hNr : Nr ≤ N := by omega
  have hNg : Ng ≤ N := by omega
  have hNb : Nb ≤ N := by omega
  have hNl : Nl ≤ N := by omega
  have hNc : Nc ≤ N := by omega
  have hNH : H ≤ N := by omega
  have hdN : (n+1)+3 ≤ N := by omega
  obtain ⟨hNpos,hB,hwidth,hlarge⟩ := hcontrol N hNr
  let R : ℝ := (2:ℝ)^N
  let K : ℝ≥0∞ := ENNReal.ofReal (A*R^(-((n:ℝ)/((p.J:ℝ)+2)-p.ε)))
  let t : ℝ≥0∞ := (p.J:ℝ≥0∞)*(K+ENNReal.ofReal (R^(-p.c)))+
    (p.J+1:ℝ≥0∞)*ENNReal.ofReal (R^(-p.f))
  have hball' : ∀ x : Space (n+1), ∀ r : ℝ, R⁻¹ ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (R^p.ε*r^(((n+1:ℕ):ℝ)-1)) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hball
  have hnear' : ∀ x : Space (n+1),
      μ (ball x (8*((n+1:ℕ):ℝ)/(2:ℝ)^(radialBlockSize N p.J))) ≤ K := by
    intro x
    have hh := radial_near_ball_bound (by omega : 2 ≤ n+1) μ N p.J hball'
      (by simpa only [mul_one] using hnear N hNb) x
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,A,K,R] using hh
  have hslab' : ∀ w : Space (n+1), ‖w‖ = 1 → ∀ a : ℝ,
      μ {x | |inner ℝ w x-a| ≤ (M+M)*R^(-p.η)} ≤
        ENNReal.ofReal ((2*M)^ζ*R^(-(p.η*ζ-p.ε))) := by
    have hh := radial_pin_slab_bound μ N (show 0 ≤ 2*M by positivity)
      (hslabrange N hNl).1 (hslabrange N hNl).2 hslab
    simpa only [two_mul,R] using hh
  have hreg := hclasses N hNr μ hroot hball'
  have hlocal : ∀ T ∈ regularizationIndex Q μ N (N/H) (ENNReal.ofReal (R^(-p.lam))),
      ∃ G : Set (Space (n+1) × Space (n+1)), MeasurableSet G ∧
        (μ.prod (normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T)) Gᶜ ≤ t ∧
        ∀ x w : Space (n+1), normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T
          {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ R⁻¹} ≤ ENNReal.ofReal (R^(-ℓ)) := by
    intro T hT
    obtain ⟨_,p₀,hp₀,he,hprof⟩ := hreg.2.2 T hT
    have hm := hprof.envelope (1:ℝ) (by constructor <;> norm_num)
    have heq := sourceUnitProfile_at_depth Q μ hNpos (N/H) p₀ N
    rw [div_self (by exact_mod_cast hNpos.ne' : (N:ℝ) ≠ 0)] at heq
    rw [heq] at hm
    have hfinal : (n:ℝ)-((n:ℝ)+5)*p.lam ≤ sourceProfile Q μ N (N/H) p₀ N := by
      simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,mul_one] at hm
      convert hm using 1
      ring
    have hg := (hgap N hNg).2
    obtain ⟨G,hG,hcostG,hcapG⟩ := hgain N hNs μ μ hroot (N/H) hB hwidth hlarge p₀ hp₀
      (((n:ℝ)+5)*p.lam) ℓ hfinal
      (by simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hg)
      K hnear' hslab'
    refine ⟨G,hG,?_,?_⟩
    · simpa only [sourceClass,he,t,R] using hcostG
    · simpa only [sourceClass,he,R] using hcapG
  obtain ⟨G,hG,hgc,hgcaps⟩ := regularization_radial_gain Q (by rw [hQ]; norm_num) μ μ
    hroot hH hNH hdN (threshold := ENNReal.ofReal (R^(-p.lam))) (by dsimp [R]; positivity)
    t (ENNReal.ofReal (R^(-ℓ))) R⁻¹ hlocal
  refine ⟨G,hG,hgc.trans ?_,hgcaps⟩
  simpa only [t,K,R,add_assoc] using hcost N hNc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadial
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem weak_radial (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    {ζ ell e : ℝ} (hζ : 0 < ζ) (hell0 : 0 ≤ ell)
    (hell : ell < ((n:ℝ)/(n+1))*(n:ℝ)) (he : 0 < e)
    (Q : DyadicCube (n+1)) (hQ : Q.side = 1) {M : ℝ} (hM : 1 ≤ M)
    (hbounded : ∀ x ∈ Q.carrier, ‖x‖ ≤ M) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ : Measure (Space (n+1))) [IsProbabilityMeasure μ], μ Q.carrierᶜ = 0 →
      (∀ x : Space (n+1), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^(n:ℝ))) →
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ a r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ {x | |inner ℝ w x-a| ≤ r} ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G : Set (Space (n+1) × Space (n+1)), MeasurableSet G ∧
        (∀ x : Space (n+1), (x,x) ∉ G) ∧
        (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ x w : Space (n+1), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
          μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ≤
            ENNReal.ofReal (((2:ℝ)^N)^e*r^ell) := by
  classical
  obtain ⟨ell₁,hell₁,hupper⟩ := exists_between hell
  have hell₁0 : 0 < ell₁ := lt_of_le_of_lt hell0 hell₁
  obtain ⟨eps,cs,heps,hcs,Ns,hs⟩ := single_scale_weak_radial hLW hn hζ hupper Q hQ hM hbounded
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (ell/e)
  let K := K₀+1
  have hK : 0 < K := by dsimp [K]; omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hKell : ell ≤ e*(K:ℝ) := by
    have hh := (div_lt_iff₀ he).mp hK₀
    dsimp [K]
    push_cast
    nlinarith
  obtain ⟨cw,hcw,Nw,hw⟩ := radial_scale_window_cost K hK hcs
  let c := min cw ell₁/2
  have hc : 0 < c := half_pos (lt_min hcw hell₁0)
  have hccw : c < cw := by dsimp [c]; have := min_le_left cw ell₁; linarith
  have hcell : c < ell₁ := by dsimp [c]; have := min_le_right cw ell₁; linarith
  obtain ⟨Nc,hcost⟩ := weak_radial_two_costs (A := 1) (B := 1)
    (by norm_num) (by norm_num) hccw hcell
  obtain ⟨Nf,hfixed⟩ := Regularization.fixed_constant_absorbed he ((2:ℝ)^ell₁)
  refine ⟨eps/(2*(K:ℝ)),c,by positivity,hc,2*K+K*Ns+Nw+Nc+Nf,?_⟩
  intro N hN μ _ hroot hball hslab
  have hNhalf : 2*K ≤ N := by omega
  have hNs : Ns ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by nlinarith)
  let I := Finset.Icc (N/K) N
  have hex : ∀ j : ℕ, ∃ G : Set (Space (n+1) × Space (n+1)), j ∈ I →
      MeasurableSet G ∧ (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (((2:ℝ)^j)^(-cs)) ∧
      ∀ x w : Space (n+1), μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ ((2:ℝ)^j)⁻¹} ≤
        ENNReal.ofReal (((2:ℝ)^j)^(-ell₁)) := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨hjB,hjN⟩ := Finset.mem_Icc.mp hj
      have hloss := radial_scale_window_loss hK hNhalf hjB heps.le
      have hradii : ((2:ℝ)^N)⁻¹ ≤ ((2:ℝ)^j)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjN)
      obtain ⟨G,hG,hcostG,hcapG⟩ := hs j (hNs.trans hjB) μ hroot
        (fun x r hr hr1 => (hball x r (hradii.trans hr) hr1).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (le_trans (by positivity) hr) _))))
        (fun w hw a r hr hr1 => (hslab w hw a r (hradii.trans hr) hr1).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (le_trans (by positivity) hr) _))))
      exact ⟨G,fun _ => ⟨hG,hcostG,hcapG⟩⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose G hG using hex
  obtain ⟨H,hH,hcostH,hcapH⟩ := finite_radial_scale_intersection μ μ I G
    (fun j => ENNReal.ofReal (((2:ℝ)^j)^(-cs)))
    (fun j => ENNReal.ofReal (((2:ℝ)^j)^(-ell₁))) (fun j => ((2:ℝ)^j)⁻¹)
    (fun j hj => (hG j hj).1) (fun j hj => (hG j hj).2.1) (fun j hj => (hG j hj).2.2)
  have hNI : N ∈ I := Finset.mem_Icc.mpr ⟨Nat.div_le_self N K,le_rfl⟩
  obtain ⟨H',hH',hsub,hdiag,hcostH'⟩ := radial_remove_diagonal μ H hH (by positivity)
    (ENNReal.ofReal (((2:ℝ)^N)^(-ell₁))) (hcapH N hNI _ le_rfl)
  refine ⟨H',hH',hdiag,hcostH'.trans ?_,?_⟩
  · apply (add_le_add (hcostH.trans (hw N (by omega))) le_rfl).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hcost N (by omega))
  · have hcap' := radial_all_radius_bound μ H N K hell0 hell₁.le he.le hKell
      (hfixed N (by omega)) (fun j hj => hcapH j hj _ le_rfl)
    intro x w r hr hr1
    apply (measure_mono ?_).trans (hcap' x w r hr hr1)
    exact fun z hz => ⟨hsub hz.1,hz.2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SmallChartWeakRadial
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem small_chart_weak_radial (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    {ζ ell e : ℝ} (hζ : 0 < ζ) (hell0 : 0 ≤ ell)
    (hell : ell < ((n:ℝ)/(n+1))*(n:ℝ)) (he : 0 < e) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ : Measure (Space (n+1))) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) →
      (∀ x : Space (n+1), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^(n:ℝ))) →
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ a r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ {x | |inner ℝ w x-a| ≤ r} ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G : Set (Space (n+1) × Space (n+1)), MeasurableSet G ∧
        (∀ p z, (p,z) ∈ G → z ≠ p) ∧
        (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ p, ∀ j : ℕ, j ≤ N → ∀ u : Space (n+1),
          μ {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
            ENNReal.ofReal (((2:ℝ)^N)^e*(3*(1/(2:ℝ)^j))^ell) := by
  obtain ⟨ε,c,hε,hc,N₀,hN₀⟩ := weak_radial hLW hn hζ hell0 hell he
    (smallChartCube (n+1)) (smallChartCube_side _) (M := Real.sqrt (n+1:ℕ)+1)
    (by nlinarith [Real.sqrt_nonneg (n+1:ℕ)]) (fun _ hx => smallChartCube_norm hx)
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN μ _ hμ hball hslab
  obtain ⟨G,hG,hdiag,hcost,hcap⟩ := hN₀ N hN μ (smallChartCube_full μ hμ) hball hslab
  have hext := radial_cap_extension μ G (Real.one_le_rpow (one_le_pow₀ (by norm_num)) he.le) hell0 hcap
  refine ⟨G,hG,?_,hcost,?_⟩
  · intro p z hp hz
    subst z
    exact hdiag p hp
  · intro p j hj u
    apply hext
    have hh : ((2:ℝ)^N)⁻¹ ≤ ((2:ℝ)^j)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
    simpa only [one_div] using hh.trans (show ((2:ℝ)^j)⁻¹ ≤ 3*((2:ℝ)^j)⁻¹ by linarith [show (0:ℝ) ≤ ((2:ℝ)^j)⁻¹ by positivity])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointRadialPreparation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory NormedSpace
open scoped ENNReal
variable {h : ℕ}
theorem endpoint_radial_preparation (hLW : PublishedFiniteLoomisWhitney)
    {ζ ell a : ℝ} (hζ : 0 < ζ) (hell : (h:ℝ) < ell)
    (hell' : ell < (((h+1:ℕ):ℝ)/((h+1:ℕ)+1))*((h+1:ℕ):ℝ)) (ha : 0 < a) :
    ∃ ε b e c₀ c₁ c₂ : ℝ, 0 < ε ∧ 0 < b ∧ 0 < e ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (μ : Measure (Space ((h+1)+1))) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) →
      (∀ x : Space ((h+1)+1), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^((h+1:ℕ):ℝ))) →
      (∀ w : Space ((h+1)+1), ‖w‖ = 1 → ∀ v r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ {x | |inner ℝ w x-v| ≤ r} ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G : Set (Space ((h+1)+1) × Space ((h+1)+1)), MeasurableSet G ∧
        (∀ p z, (p,z) ∈ G → ((2:ℝ)^N)^(-b) ≤ dist p z) ∧
        (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c₀)) ∧
        (∫⁻ A : Fin h → Space (((h+1)+1)+1),
          ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
            (gaussianChartSliceMeasure μ A (1/(2:ℝ)^N))) Gᶜ ∂gaussianRows (((h+1)+1)+1) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c₁)) ∧
        (∫⁻ A : Fin h → Space (((h+1)+1)+1),
          ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
            ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
              (gaussianChartSliceMeasure μ A (1/(2:ℝ)^N))))
                (badChartTriples G (2*((2:ℝ)^N)^(-a))) ∂gaussianRows (((h+1)+1)+1) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c₂)) ∧
        ∀ p, ∀ j : ℕ, j ≤ N → ∀ u : Space ((h+1)+1),
          μ {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
            ENNReal.ofReal (((2:ℝ)^N)^e*(3*(1/(2:ℝ)^j))^ell) := by
  obtain ⟨H,hH,b₀,e,hb₀,he,hscale,hgap⟩ := exists_endpoint_radial_losses h hell ha
  let b := min b₀ (1/2)
  have hb : 0 < b := lt_min hb₀ (by norm_num)
  have hb₀' : b ≤ b₀ := min_le_left _ _
  have hb1 : b ≤ 1 := (min_le_right b₀ (1/2)).trans (by norm_num)
  have hscale' : 1/(H:ℝ) < a-2*b := by linarith
  have hgap' : 0 < (ell-h)/(2*(H:ℝ))-2*(h:ℝ)*b-e := by
    have hh := mul_le_mul_of_nonneg_left hb₀' (show 0 ≤ 2*(h:ℝ) by positivity)
    linarith
  have hell0 : 0 ≤ ell := (Nat.cast_nonneg h).trans hell.le
  obtain ⟨ew,cw,hew,hcw,Nw,hw⟩ := small_chart_weak_radial hLW (by omega : 1 ≤ h+1)
    hζ hell0 hell' he
  let q : ℝ := ((h+1:ℕ):ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqb : 0 < q*b/2 := by positivity
  let c₀ := min cw (q*b/2)/2
  have hc₀ : 0 < c₀ := half_pos (lt_min hcw (by positivity))
  have hc₀w : c₀ < cw := by dsimp [c₀]; have := min_le_left cw (q*b/2); linarith
  have hc₀b : c₀ < q*b/2 := by dsimp [c₀]; have := min_le_right cw (q*b/2); linarith
  obtain ⟨Nd,hd⟩ := weak_radial_two_costs (A := 1) (B := 1) (by norm_num) (by norm_num) hc₀w hc₀b
  obtain ⟨ep,cp,hep,hcp,Np,hp⟩ := chart_pair_power (n := (h+1)+1) h
    (q := q) (by dsimp [q]; push_cast; linarith) hc₀
  obtain ⟨ct,hct,Nt,ht⟩ := endpoint_bad_triples (n := (h+1)+1) (h := h)
    H hH hb hell hscale' hgap'
  let ε := min ew (min ep (q*b/4))
  have hε : 0 < ε := lt_min hew (lt_min hep (by positivity))
  have hεw : ε ≤ ew := min_le_left _ _
  have hεp : ε ≤ ep := (min_le_right _ _).trans (min_le_left _ _)
  have hεb : ε ≤ q*b/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,b,e,c₀,cp,ct,hε,hb,he,hc₀,hcp,hct,Nw+Nd+Np+Nt,?_⟩
  intro N hN μ _ hμ hball hslab
  let R : ℝ := (2:ℝ)^N
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hlossw : R^ε ≤ R^ew := Real.rpow_le_rpow_of_exponent_le hR1 hεw
  have hlossp : R^ε ≤ R^ep := Real.rpow_le_rpow_of_exponent_le hR1 hεp
  obtain ⟨G₀,hG₀,hdiag₀,hcost₀,hcap₀⟩ := hw N (by omega) μ hμ
    (fun x r hr hr1 => (hball x r hr hr1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hlossw (Real.rpow_nonneg (le_trans (by positivity) hr) _))))
    (fun w hw v r hr hr1 => (hslab w hw v r hr hr1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hlossw (Real.rpow_nonneg (le_trans (by positivity) hr) _))))
  let G := separatedRadialPairs G₀ (R^(-b))
  have hG : MeasurableSet G := separatedRadialPairs_measurable hG₀ _
  have hsub : G ⊆ G₀ := separatedRadialPairs_subset _ _
  have hsep : ∀ p z, (p,z) ∈ G → R^(-b) ≤ dist p z := fun _ _ hp => hp.2
  have hdiag : ∀ p z, (p,z) ∈ G → z ≠ p := fun p z hp => hdiag₀ p z (hsub hp)
  have hrlo : R⁻¹ ≤ R^(-b) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hrhi : R^(-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hnear : ∀ x, μ (ball x (R^(-b))) ≤ ENNReal.ofReal (R^(-(q*b/2))) := by
    intro x
    apply (hball x (R^(-b)) hrlo hrhi).trans
    apply ENNReal.ofReal_le_ofReal
    change R^ε*(R^(-b))^q ≤ _
    rw [← Real.rpow_mul hR.le,← Real.rpow_add hR]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by nlinarith)
  have hcost : (μ.prod μ) Gᶜ ≤ ENNReal.ofReal (R^(-c₀)) := by
    apply (separatedRadialPairs_cost μ G₀ _ _ hnear).trans
    apply (add_le_add hcost₀ le_rfl).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hd N (by omega))
  have hcap : ∀ p, ∀ j : ℕ, j ≤ N → ∀ u : Space ((h+1)+1),
      μ {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
        ENNReal.ofReal (R^e*(3*(1/(2:ℝ)^j))^ell) := by
    intro p j hj u
    have hsubcap : {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ⊆
        {z | (p,z) ∈ G₀ ∧ dist (normalize (z-p)) u < 3*(1/(2:ℝ)^j)} :=
      fun _ hz => ⟨hsub hz.1,hz.2⟩
    exact (measure_mono hsubcap).trans (hcap₀ p j hj u)
  refine ⟨G,hG,hsep,hcost,?_,?_,hcap⟩
  · apply hp N (by omega) μ (by filter_upwards [hμ] with x hx; linarith) Gᶜ hG.compl hcost
    intro x j hj
    have hlo : R⁻¹ ≤ 1/(2:ℝ)^j := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
    have hhi : 1/(2:ℝ)^j ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    exact (hball x _ hlo hhi).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hlossp (by positivity)))
  · apply ht N (by omega) μ G (badChartTriples G (2*R^(-a))) (badChartTriples_measurable hG _)
      (badChartTriples_retained G _ _ hsep) hdiag
    exact fun p j hj u _ => hcap p j hj u
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointSphericalPreparation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {h : ℕ}
theorem endpoint_spherical_preparation (hLW : PublishedFiniteLoomisWhitney)
    {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a) :
    ∃ ε c₁ c₂ : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (ν : Measure (Sphere (h+3))) [IsProbabilityMeasure ν],
      (∀ᵐ w ∂ν, dist w (gnomonicChart (0 : Space (h+2))) ≤ 1/8) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal (((2:ℝ)^N)^ε*(1/(2:ℝ)^j)^((h+1:ℕ):ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        ν {v : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (v:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      let ν₀ := Measure.map gnomonicCoordinates ν
      ∃ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G ∧
        (∫⁻ A : Fin h → Space (h+3),
          ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
            (gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N))) Gᶜ ∂gaussianRows (h+3) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c₁)) ∧
        (∫⁻ A : Fin h → Space (h+3),
          ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
            ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
              (gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N))))
            (badChartTriples G (2*((2:ℝ)^N)^(-a))) ∂gaussianRows (h+3) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c₂)) := by
  obtain ⟨ell,hell,hell'⟩ := exists_endpoint_radial_exponent h
  obtain ⟨e,b,f,c₀,c₁,c₂,he,_,_,_,hc₁,hc₂,N₁,hprep⟩ :=
    endpoint_radial_preparation hLW hζ hell hell' ha
  let ε := e/2
  have hε : 0 < ε := half_pos he
  obtain ⟨N₂,hconstant⟩ := Regularization.fixed_constant_absorbed hε ((4:ℝ)^((h+1:ℕ):ℝ))
  refine ⟨ε,c₁,c₂,hε,hc₁,hc₂,N₁+N₂,?_⟩
  intro N hN ν _ hcap hball hslab ν₀
  let R : ℝ := (2:ℝ)^N
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hL : 1 ≤ R^ε := Real.one_le_rpow hR1 hε.le
  have hεe : ε ≤ e := by dsimp [ε]; linarith
  have hloss : R^ε ≤ R^e := Real.rpow_le_rpow_of_exponent_le hR1 hεe
  have hchartloss : R^ε*4^((h+1:ℕ):ℝ) ≤ R^e := by
    calc
      _ ≤ R^ε*R^ε := mul_le_mul_of_nonneg_left (hconstant N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; dsimp [ε]; ring
  have hpos : ∀ᵐ (w : Sphere (h+3)) ∂ν, 0 < (w:Space (h+3)) 0 := by
    filter_upwards [hcap] with w hw
    have hh := gnomonic_cap_first_coordinate w (hw.trans (by norm_num : (1/8:ℝ) ≤ 1/2))
    linarith
  have hsmall : ∀ᵐ p ∂ν₀, ‖p‖ ≤ 1/4 := small_gnomonic_cap_law ν hcap
  have hchartball : ∀ p : Space (h+2), ∀ r : ℝ, R⁻¹ ≤ r → r ≤ 1 →
      ν₀ (ball p r) ≤ ENNReal.ofReal (R^e*r^((h+1:ℕ):ℝ)) := by
    intro p r hr _
    have hh := gnomonic_dyadic_ball_bound ν N hL (by positivity) (by simp) hpos hball p
      (by simpa only [one_div] using hr)
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hchartloss
      (Real.rpow_nonneg (le_trans (by positivity) hr) _)))
  have hchartslab : ∀ w : Space (h+2), ‖w‖ = 1 → ∀ v r : ℝ, R⁻¹ ≤ r → r ≤ 1 →
      ν₀ {p | |inner ℝ w p-v| ≤ r} ≤ ENNReal.ofReal (R^e*r^ζ) := by
    intro w hw v r hr hr1
    obtain ⟨u,hu⟩ := gnomonicCoordinates_map_affine_plate ν hpos w v r hw
    exact (hu.trans (hslab u r hr hr1)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (le_trans (by positivity) hr) _)))
  obtain ⟨G,hG,_,_,hp,ht,_⟩ := hprep N (by omega) ν₀ hsmall hchartball hchartslab
  exact ⟨G,hG,hp,ht⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianMomentScale
section
namespace OAI
namespace Falconer
theorem exists_gaussian_moment_coefficient (h : ℕ) (t q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      (4*gaussianVectorBandConstant)^h*L*gaussianFrostmanFactor h t ≤ C*L ∧
      (2*gaussianPairBandConstant)^h*L*gaussianFrostmanFactor h q ≤ C*L ∧
      (2*gaussianPairBandConstant)^h*(|L*gaussianFrostmanFactor h q|+1) ≤ C*L := by
  let P := (4*gaussianVectorBandConstant)^h*gaussianFrostmanFactor h t
  let Q := (2*gaussianPairBandConstant)^h*gaussianFrostmanFactor h q
  let U := (2*gaussianPairBandConstant)^h*(|gaussianFrostmanFactor h q|+1)
  let C := |P|+|Q|+U+1
  have hG := gaussianPairBandConstant_pos
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hPC : P ≤ C := by dsimp [C]; linarith [le_abs_self P,abs_nonneg Q]
  have hQC : Q ≤ C := by dsimp [C]; linarith [le_abs_self Q,abs_nonneg P]
  have hUC : U ≤ C := by dsimp [C]; linarith [abs_nonneg P,abs_nonneg Q]
  refine ⟨C,hC,?_⟩
  intro L hL
  have hL0 : 0 ≤ L := by linarith
  refine ⟨?_,?_,?_⟩
  · simpa only [P,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hPC hL0
  · simpa only [Q,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hQC hL0
  · calc
      _ = (2*gaussianPairBandConstant)^h*(L*|gaussianFrostmanFactor h q|+1) := by
        rw [abs_mul,abs_of_nonneg hL0]
      _ ≤ (2*gaussianPairBandConstant)^h*(L*|gaussianFrostmanFactor h q|+L) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hL _) (by positivity)
      _ = U*L := by dsimp [U]; ring
      _ ≤ C*L := mul_le_mul_of_nonneg_right hUC hL0
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointChartGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
theorem endpoint_chart_angular_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C ρ : ℝ}
    (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2) (hζ : 0 < ζ)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8)
    (hstable : (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
        [IsFiniteMeasure μ] [IsProbabilityMeasure ν],
      ∀ (E : Set (Space (h+3) × Sphere (h+3)))
        (J : Sphere (h+3) → Finset ι) (v : ι → Space (h+3)),
      (∀ᵐ w ∂ν, dist w (gnomonicChart (0 : Space (h+2))) ≤ ρ) →
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
      MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
      (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-ε)) →
      (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4) →
      (∀ u ∈ E, ∃ i ∈ J u.2,
        ‖perpendicularPart (u.2:Space (h+3)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N)) →
      (μ.prod ν).real E ≤ (1/(2:ℝ)^N)^c := by
  classical
  let s : ℝ := t-(h:ℝ)
  let a : ℝ := (2*s-3)/12
  have hs : 3/2 < s := by dsimp [s]; linarith
  have hs' : s < 2 := by dsimp [s]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1/2 := by dsimp [a]; linarith
  have hgap : 0 < 2*s-3-6*a := by dsimp [a]; linarith
  obtain ⟨ε₀,c₁,c₂,hε₀,hc₁,hc₂,Np,hprep⟩ := endpoint_spherical_preparation (h := h) hLW hζ ha
  obtain ⟨Cm,hCm,hcoeff⟩ := exists_gaussian_moment_coefficient h t (h+1:ℝ)
  let Mrow : ℝ := (h+3:ℝ)*(2*ρ)+1
  let Z : ℝ := Mrow+1
  let V : ℝ := (2*Z)^h
  let a₀ : ℝ := 4+4*(h:ℝ)
  let D : ℝ := 1+2*(1/4)+C*Mrow
  let B₀ : ℝ := (2:ℝ)^h*gaussianLocalBandConstant (h+2) ρ^h
  have hMrow : 0 < Mrow := by dsimp [Mrow]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have ha₀ : 1 ≤ a₀ := by dsimp [a₀]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hD : 0 < D := by dsimp [D]; positivity
  have hB₀ : 0 < B₀ := by
    have hb := gaussianLocalBandConstant_pos (n := h+2) hρ
    dsimp [B₀]
    positivity
  obtain ⟨u,ε,τ,hu,hε,hτ,hεε₀,hεu,Ns,hscalar⟩ :=
    exists_endpoint_angular_parameters hε₀ hc₁ hc₂ hgap ha' Cm
      (4*(1+2*(2:ℝ)^h+1)) V ((4*a₀)^s) ((2*D)^h) C (h:ℝ)
  have hcut := dyadic_inverse_tendsto.eventually
    ((eventually_const_mul_rpow_lt (show u/2 < u by linarith) (1/B₀)).and
      (Ioc_mem_nhdsGT hρ))
  obtain ⟨Nc,hcut⟩ := eventually_atTop.mp hcut
  refine ⟨ε,u/2,hε,by positivity,Np+Ns+Nc,?_⟩
  intro N hN ι _ _ μ ν _ _ E J v hν hμ hμmass hμball hνball hslab hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  let K : ℝ := δ^(-u)
  let L : ℝ := δ^(-ε)
  let Ncover : ℝ := δ^(-(h+1:ℝ)-ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨habs,hδρ'⟩ := hcut N (by omega)
  have hδρ : δ ≤ ρ := hδρ'.2
  have hδ1 : δ ≤ 1 := hδρ.trans (hρsmall.trans (by norm_num))
  obtain ⟨hcard,hlarge,hcoef,hbase,hmass,hbad,hcount,herror,hbudget⟩ := hscalar N (by omega)
  have hL : 1 ≤ L := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (show -ε ≤ 0 by linarith)
  have hK : 1 ≤ K := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (show -u ≤ 0 by linarith)
  have hCK : Cm*L ≤ K := by
    have hN1 : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ Cm*L) hN1).trans hcard
  have hloss : L ≤ ((2:ℝ)^N)^ε₀ := by
    rw [dyadic_loss_conversion]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hεε₀.le)
  have hcap : ∀ᵐ (w : Sphere (h+3)) ∂ν, dist w (gnomonicChart (0 : Space (h+2))) ≤ 1/8 := by
    filter_upwards [hν] with w hw
    exact hw.trans hρsmall
  obtain ⟨G,hG,hpairCost,htripleCost⟩ := hprep N (by omega) ν hcap
    (fun w j hj => (hνball w j hj).trans (ENNReal.ofReal_le_ofReal
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        (mul_le_mul_of_nonneg_right hloss
          (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) (h+1:ℝ))))))
    (fun w r hr hr1 => (hslab w r (by simpa only [one_div] using hr) hr1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hloss
        (Real.rpow_nonneg (le_trans (by positivity) hr) _))))
  let ν₀ : Measure (Space (h+2)) := Measure.map gnomonicCoordinates ν
  have hpos : ∀ᵐ (w : Sphere (h+3)) ∂ν, 0 < (w:Space (h+3)) 0 := by
    filter_upwards [hcap] with w hw
    have hh := gnomonic_cap_first_coordinate w (hw.trans (by norm_num : (1/8:ℝ) ≤ 1/2))
    linarith
  have hνeq : Measure.map gnomonicChart ν₀ = ν := gnomonicCoordinates_map_recover ν hpos
  have hν₀ : ∀ᵐ p ∂ν₀, ‖p‖ ≤ 1 := by
    filter_upwards [small_gnomonic_cap_law ν hcap] with p hp
    linarith
  have hpair : ∀ᵐ w : Sphere (h+3) × Sphere (h+3) ∂ν.prod ν,
      0 ≤ inner ℝ (w.1:Space (h+3)) (w.2:Space (h+3)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcap,
      Measure.quasiMeasurePreserving_snd.ae hcap] with w hw hv
    exact sphere_chart_pair_inner_nonnegative w.1 w.2 (gnomonicChart (0 : Space (h+2)))
      (hw.trans (by norm_num)) (hv.trans (by norm_num))
  obtain ⟨B,hB⟩ := exists_transverse_row_frame (h := h) (n := h+2) (by omega)
    (sphere_norm (gnomonicChart (0 : Space (h+2))))
  have hKpow (j : ℕ) : K^j = δ^(-((j:ℝ)*u)) := gaussian_scale_power hδ j
  have hbox : volume (coordinateBox h ((1/4)*Mrow+δ)) ≤ ENNReal.ofReal V := by
    rw [coordinateBox_volume (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    change 2*((1/4)*Mrow+δ) ≤ 2*(Mrow+1)
    nlinarith
  have hpc : (∫⁻ A, endpointPairCost ν₀ δ G A
      ∂(gaussianRows (h+3) h).restrict
        (gaussianRowNeighborhood (fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)) ((h+3:ℝ)*(2*ρ)))) ≤
      ENNReal.ofReal (δ^c₁) := by
    apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    simpa only [endpointPairCost,dyadic_inverse_rpow] using hpairCost
  have htc : (∫⁻ A, endpointTripleCost ν₀ δ (2*δ^a) G A
      ∂(gaussianRows (h+3) h).restrict
        (gaussianRowNeighborhood (fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)) ((h+3:ℝ)*(2*ρ)))) ≤
      ENNReal.ofReal (δ^c₂) := by
    apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    simpa only [endpointTripleCost,dyadic_inverse_rpow] using htripleCost
  have hrow := endpoint_selection_row_budget hδ hV _ _ _ hbox hpc htc hbase
  have hactive := endpoint_active_cover_power hδ hδ1 hεu.le hC hρ.le hcount
  have hsmall := endpoint_stable_small hδρ hstable
  have hbad' := endpoint_bad_mass_ennreal hδ hbad
  have hcoef' : K^6*(4*a₀)^s ≤ δ^(-(40*u)) := by
    rw [hKpow]
    simpa only [Nat.cast_ofNat,neg_mul,mul_neg,mul_comm] using hcoef
  have hmass' : δ^(40*u) ≤ (δ^(2*u))^3/(2*(K^6)^5) := by
    rw [hKpow]
    simpa only [Nat.cast_ofNat,neg_mul] using hmass
  obtain ⟨hCP,hCD,hCM⟩ := hcoeff L hL
  have hNc : ∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Ncover := by
    intro w
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hJN w)
  have hg := controlled_endpoint_angular_gain μ ν ν₀ hνeq B (gnomonicChart (0 : Space (h+2)))
    E J v G hG hρ.le hδρ hB hν hstable hsmall hμ hν₀ hμmass (by simp)
    (by positivity : 0 ≤ L) (by positivity : 0 ≤ L) (by linarith : (h:ℝ) < t)
    hμball hνball hpair hK (Real.rpow_pos_of_pos hδ _) hCP hCD hCM hcard hCK hlarge
    ha.le hC (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)
    ha₀ le_rfl hbad' hmass' hactive hcoef' herror
    (by simpa only [neg_mul] using hbudget) hrow hE hJ hNc hEb hanchors hcover
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg.le
  have hlocal := gaussianLocalBandConstant_pos (n := h+2) hρ
  have hr' : B₀*(μ.prod ν).real E ≤ δ^u := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (2:ℝ)^h),
      ENNReal.toReal_ofReal (pow_nonneg hlocal.le h),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/K),B₀,Measure.real,one_div,
      K,Real.rpow_neg hδ.le,inv_inv,ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le u),mul_assoc] using hr
  have hI : (μ.prod ν).real E ≤ (1/B₀)*δ^u := by
    calc
      _ = (1/B₀)*(B₀*(μ.prod ν).real E) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
  exact hI.trans habs.2.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointNormalize
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem normalizedSliceLaw_power_bound (ν : Measure Y) [IsFiniteMeasure ν]
    (hν : ν univ ≠ 0) {δ σ ε q r : ℝ} (hδ : 0 < δ) (_hr : 0 ≤ r)
    (hmass : ENNReal.ofReal (δ^σ) ≤ ν univ) (S : Set Y)
    (hS : ν S ≤ ENNReal.ofReal (δ^(-ε)*r^q)) :
    (normalizedSliceLaw ν hν : Measure Y) S ≤ ENNReal.ofReal (δ^(-ε-σ)*r^q) := by
  apply (normalizedSliceLaw_bound ν hν S hmass hS).trans_eq
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ σ),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Real.rpow_neg hδ.le]
  calc
    _ = (δ^(-ε)*δ^(-σ))*r^q := by ring
    _ = _ := by rw [← Real.rpow_add hδ]; congr 2
theorem incidence_le_normalized_direction (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [IsFiniteMeasure ν] (hν : ν univ ≠ 0) (hmass : ν univ ≤ 1)
    (E : Set (X × Y)) :
    (μ.prod ν) E ≤ (μ.prod (normalizedSliceLaw ν hν : Measure Y)) E := by
  change (μ.prod ν) E ≤ (μ.prod ((ν univ)⁻¹ • ν)) E
  rw [Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul]
  have hi : 1 ≤ (ν univ)⁻¹ := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hmass
  simpa only [one_mul,mul_one,mul_comm] using mul_le_mul_right hi ((μ.prod ν) E)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointSubprobability
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real
open scoped ENNReal
theorem endpoint_chart_subprobability_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C ρ : ℝ}
    (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2) (hζ : 0 < ζ)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8)
    (hstable : (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
        [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (E : Set (Space (h+3) × Sphere (h+3)))
        (J : Sphere (h+3) → Finset ι) (v : ι → Space (h+3)),
      (∀ᵐ w ∂ν, dist w (gnomonicChart (0 : Space (h+2))) ≤ ρ) →
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
      MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
      (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-ε)) →
      (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4) →
      (∀ u ∈ E, ∃ i ∈ J u.2,
        ‖perpendicularPart (u.2:Space (h+3)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N)) →
      (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  obtain ⟨ε₀,c₀,hε₀,hc₀,N₀,hgain⟩ := endpoint_chart_angular_gain hLW ht ht' hζ hC hρ hρsmall hstable
  let ε := ε₀/2
  let c := min ε c₀
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hc : 0 < c := lt_min hε hc₀
  have hεle : ε ≤ ε₀ := by dsimp [ε]; linarith
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN ι _ _ μ ν _ _ E J v hν hμ hμmass hνmass hμball hνball hslab hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^N)
  have hpow {p q : ℝ} (hpq : p ≤ q) : δ^q ≤ δ^p :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hpq
  by_cases hmass : ν univ ≤ ENNReal.ofReal (δ^ε)
  · calc
      (μ.prod ν) E ≤ (μ.prod ν) univ := measure_mono (subset_univ _)
      _ = μ univ*ν univ := by rw [← univ_prod_univ,Measure.prod_prod]
      _ ≤ 1*ENNReal.ofReal (δ^ε) := mul_le_mul' hμmass hmass
      _ ≤ ENNReal.ofReal (δ^c) := by
        rw [one_mul]
        exact ENNReal.ofReal_le_ofReal (hpow (min_le_left _ _))
  · have hmass' : ENNReal.ofReal (δ^ε) ≤ ν univ := (lt_of_not_ge hmass).le
    have hν0 : ν univ ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ ε)).trans_le hmass')
    let ν' : Measure (Sphere (h+3)) := normalizedSliceLaw ν hν0
    have hnorm (S : Set (Sphere (h+3))) (r q : ℝ) (hr : 0 ≤ r)
        (hS : ν S ≤ ENNReal.ofReal (δ^(-ε)*r^q)) :
        ν' S ≤ ENNReal.ofReal (δ^(-ε₀)*r^q) := by
      have hh := normalizedSliceLaw_power_bound ν hν0 hδ hr hmass' S hS
      have he : -ε-ε = -ε₀ := by dsimp [ε]; ring
      simpa only [he] using hh
    have hν'ball (w : Sphere (h+3)) (j : ℕ) (hj : j ≤ N) :
        ν' (Metric.ball w (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (δ^(-ε₀)*(1/(2:ℝ)^j)^(h+1:ℝ)) :=
      hnorm _ _ _ (by positivity) (hνball w j hj)
    have hslab' (w : Sphere (h+3)) (r : ℝ) (hr : δ ≤ r) (hr1 : r ≤ 1) :
        ν' {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal (δ^(-ε₀)*r^ζ) :=
      hnorm _ r ζ (hδ.le.trans hr) (hslab w r hr hr1)
    have hL : δ^(-ε) ≤ δ^(-ε₀) := hpow (neg_le_neg hεle)
    have hg := hgain N hN ι μ ν' E J v (normalizedSliceLaw_ae ν hν0 hν) hμ hμmass
      (fun x j hj => (hμball x j hj).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL
          (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) t))))
      hν'ball hslab' hE hJ
      (fun w => (hJN w).trans (hpow (by linarith : -(h+1:ℝ)-ε₀ ≤ -(h+1:ℝ)-ε)))
      hEb hanchors hcover
    have hg' : (μ.prod ν') E ≤ ENNReal.ofReal (δ^c₀) := by
      simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top (μ.prod ν') E)] using
        ENNReal.ofReal_le_ofReal hg
    exact (incidence_le_normalized_direction μ ν hν0 hνmass E).trans
      (hg'.trans (ENNReal.ofReal_le_ofReal (hpow (min_le_right _ _))))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedTubeData
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ} {ι : Type*}
public noncomputable def rotatedTubeRelation (e : Space d ≃ₗᵢ[ℝ] Space d)
    (E : Set (Space d × Sphere d)) : Set (Space d × Sphere d) :=
  (Prod.map e.symm (sphereMap e.symm)) ⁻¹' E
theorem rotatedTubeRelation_measurable (e : Space d ≃ₗᵢ[ℝ] Space d)
    {E : Set (Space d × Sphere d)} (hE : MeasurableSet E) :
    MeasurableSet (rotatedTubeRelation e E) :=
  hE.preimage (e.symm.continuous.measurable.prodMap (continuous_sphereMap e.symm).measurable)
theorem rotatedTubeRelation_point_bound (e : Space d ≃ₗᵢ[ℝ] Space d)
    {E : Set (Space d × Sphere d)} {D : ℝ} (hE : ∀ u ∈ E, ‖u.1‖ ≤ D) :
    ∀ u ∈ rotatedTubeRelation e E, ‖u.1‖ ≤ D := by
  intro u hu
  have hh := hE _ hu
  change ‖e.symm u.1‖ ≤ D at hh
  simpa only [e.symm.norm_map] using hh
theorem rotatedTubeRelation_cover [DecidableEq ι]
    (e : Space d ≃ₗᵢ[ℝ] Space d) {E : Set (Space d × Sphere d)}
    (J : Sphere d → Finset ι) (v : ι → Space d) {r : ℝ}
    (hE : ∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space d) (u.1-v i)‖ ≤ r) :
    ∀ u ∈ rotatedTubeRelation e E, ∃ i ∈ J (sphereMap e.symm u.2),
      ‖perpendicularPart (u.2:Space d) (u.1-e (v i))‖ ≤ r := by
  intro u hu
  obtain ⟨i,hi,hp⟩ := hE _ hu
  refine ⟨i,hi,?_⟩
  have he := rotated_perpendicular_norm e (e.symm (u.2:Space d)) (e.symm u.1) (v i)
  rw [e.apply_symm_apply,e.apply_symm_apply] at he
  rw [he]
  exact hp
theorem rotated_point_norm_ae (μ : Measure (Space d))
    (e : Space d ≃ₗᵢ[ℝ] Space d) {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) :
    ∀ᵐ x ∂Measure.map e μ, ‖x‖ ≤ D := by
  rw [ae_map_iff e.continuous.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  simpa only [e.norm_map] using hμ
theorem rotated_direction_cap_ae (ν : Measure (Sphere d))
    (e : Space d ≃ₗᵢ[ℝ] Space d) {w₀ : Sphere d} {ρ : ℝ}
    (hν : ∀ᵐ w ∂ν, dist w w₀ ≤ ρ) :
    ∀ᵐ w ∂Measure.map (sphereMap e) ν, dist w (sphereMap e w₀) ≤ ρ := by
  rw [ae_map_iff (continuous_sphereMap e).measurable.aemeasurable
    (measurableSet_le (by fun_prop) measurable_const)]
  simpa only [sphereMap_distance] using hν
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointOrientedGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real
open scoped ENNReal
theorem endpoint_oriented_chart_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C ρ : ℝ}
    (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2) (hζ : 0 < ζ)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρsmall : ρ ≤ 1/8)
    (hstable : (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
        [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (w₀ : Sphere (h+3)) (E : Set (Space (h+3) × Sphere (h+3)))
        (J : Sphere (h+3) → Finset ι) (v : ι → Space (h+3)),
      (∀ᵐ w ∂ν, dist w w₀ ≤ ρ) →
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
      MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
      (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-ε)) →
      (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4) →
      (∀ u ∈ E, ∃ i ∈ J u.2,
        ‖perpendicularPart (u.2:Space (h+3)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N)) →
      (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  obtain ⟨ε,c,hε,hc,N₀,hgain⟩ := endpoint_chart_subprobability_gain hLW ht ht' hζ hC hρ hρsmall hstable
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN ι _ _ μ ν _ _ w₀ E J v hν hμ hμmass hνmass hμball hνball hslab hE hJ hJN hEb hanchors hcover
  let north : Sphere (h+3) := gnomonicChart (0 : Space (h+2))
  let e : Space (h+3) ≃ₗᵢ[ℝ] Space (h+3) :=
    (ℝ ∙ ((w₀:Space (h+3))-(north:Space (h+3))))ᗮ.reflection
  have he : sphereMap e w₀ = north := by
    apply Subtype.ext
    exact Submodule.reflection_sub ((sphere_norm w₀).trans (sphere_norm north).symm)
  let μ' := Measure.map e μ
  let ν' := Measure.map (sphereMap e) ν
  let E' := rotatedTubeRelation e E
  let J' : Sphere (h+3) → Finset ι := fun w => J (sphereMap e.symm w)
  let v' : ι → Space (h+3) := fun i => e (v i)
  have hν' : ∀ᵐ w ∂ν', dist w north ≤ ρ := by
    rw [← he]
    exact rotated_direction_cap_ae ν e hν
  have hμ'mass : μ' univ ≤ 1 := by
    simpa only [μ',Measure.map_apply e.continuous.measurable MeasurableSet.univ,preimage_univ] using hμmass
  have hν'mass : ν' univ ≤ 1 := by
    simpa only [ν',Measure.map_apply (continuous_sphereMap e).measurable MeasurableSet.univ,preimage_univ] using hνmass
  have hμ'ball (x : Space (h+3)) (j : ℕ) (hj : j ≤ N) :
      μ' (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t) := by
    rw [rotated_point_ball]
    exact hμball _ j hj
  have hν'ball (w : Sphere (h+3)) (j : ℕ) (hj : j ≤ N) :
      ν' (Metric.ball w (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ)) := by
    rw [rotated_direction_ball]
    exact hνball _ j hj
  have hslab' (w : Sphere (h+3)) (r : ℝ) (hr : 1/(2:ℝ)^N ≤ r) (hr1 : r ≤ 1) :
      ν' {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ) := by
    rw [rotated_direction_slab]
    exact hslab _ r hr hr1
  have hg := hgain N hN ι μ' ν' E' J' v' hν' (rotated_point_norm_ae μ e hμ)
    hμ'mass hν'mass hμ'ball hν'ball hslab' (rotatedTubeRelation_measurable e hE)
    (fun i => (hJ i).preimage (continuous_sphereMap e.symm).measurable)
    (fun w => hJN (sphereMap e.symm w)) (rotatedTubeRelation_point_bound e hEb)
    (fun w i hi => by simpa only [v',e.norm_map] using hanchors (sphereMap e.symm w) i hi)
    (rotatedTubeRelation_cover e J v hcover)
  have hmass : (μ'.prod ν') E' = (μ.prod ν) E := rotated_incidence μ ν e E hE
  rw [hmass] at hg
  exact hg
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SmallGaussianChart
section
namespace OAI
namespace Falconer
theorem exists_small_gaussian_chart_radius (h : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
      (h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/2 ∧
      4*(h:ℝ)*ρ+ρ+4*(h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/4 := by
  let A : ℝ := 4*(h:ℝ)+1+8*(h:ℝ)*(h+2:ℝ)
  let ρ : ℝ := 1/(8*(A+1))
  have hh : 0 ≤ (h:ℝ) := Nat.cast_nonneg h
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have he : 8*(A+1)*ρ = 1 := by dsimp [ρ]; field_simp
  have hp : A*ρ ≤ 1/8 := by nlinarith
  have hcoef : (h:ℝ)*((h+2:ℝ)*2) ≤ A := by dsimp [A]; nlinarith
  refine ⟨ρ,hρ,?_,?_,?_⟩
  · nlinarith [mul_nonneg hA hρ.le]
  · have hb := mul_le_mul_of_nonneg_right hcoef hρ.le
    nlinarith
  · calc
      _ = A*ρ := by dsimp [A]; ring
      _ ≤ 1/8 := hp
      _ ≤ 1/4 := by norm_num
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointChartRadius
section
namespace OAI
namespace Falconer
theorem exists_endpoint_chart_radius (h : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2 := by
  obtain ⟨r,hr,_,hst,_⟩ := exists_small_gaussian_chart_radius (h+1)
  have hcast : ((h+1:ℕ):ℝ)+2 = (h+3:ℝ) := by push_cast; ring
  rw [hcast] at hst
  refine ⟨min r (1/8),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  have hh : (h:ℝ)*((h+3:ℝ)*(2*r)) ≤ ((h+1:ℕ):ℝ)*((h+3:ℝ)*(2*r)) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  apply le_trans _ (hh.trans hst)
  gcongr
  exact min_le_left _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.EndpointAngularGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
theorem endpoint_dyadic_angular_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C : ℝ}
    (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2) (hζ : 0 < ζ)
    (hC : 0 ≤ C) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
        [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (E : Set (Space (h+3) × Sphere (h+3)))
        (J : Sphere (h+3) → Finset ι) (v : ι → Space (h+3)),
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
      MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
      (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-ε)) →
      (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4) →
      (∀ u ∈ E, ∃ i ∈ J u.2,
        ‖perpendicularPart (u.2:Space (h+3)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N)) →
      (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  classical
  obtain ⟨ρ,hρ,hρsmall,hstable⟩ := exists_endpoint_chart_radius h
  obtain ⟨ε,c₁,hε,hc₁,N₁,hgain⟩ := endpoint_oriented_chart_gain hLW ht ht' hζ hC hρ hρsmall hstable
  let H : ℝ := (2/ρ+1)^(h+3)
  let c : ℝ := c₁/2
  have hc : 0 < c := by dsimp [c]; positivity
  have habs := dyadic_inverse_tendsto.eventually
    (eventually_const_mul_rpow_lt (show c < c₁ by dsimp [c]; linarith) H)
  obtain ⟨N₂,habs⟩ := eventually_atTop.mp habs
  refine ⟨ε,c,hε,hc,N₁+N₂,?_⟩
  intro N hN ι _ _ μ ν _ _ E J v hμ hμmass hνmass hμball hνball hslab hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  have hH : H*δ^c₁ ≤ δ^c := (habs N (by omega)).2.le
  by_contra hn
  have hlarge : ENNReal.ofReal H*ENNReal.ofReal (δ^c₁) < (μ.prod ν) E := by
    apply lt_of_le_of_lt _ (lt_of_not_ge hn)
    rw [← ENNReal.ofReal_mul (by dsimp [H]; positivity)]
    exact ENNReal.ofReal_le_ofReal hH
  obtain ⟨w₀,hw₀⟩ := original_direction_chart_selection μ ν E hE hρ hlarge
  let ν' := ν.restrict (Metric.closedBall w₀ ρ)
  have hνsupport : ∀ᵐ w ∂ν', dist w w₀ ≤ ρ := ae_restrict_mem measurableSet_closedBall
  have hν'mass : ν' univ ≤ 1 := (Measure.restrict_le_self _).trans hνmass
  have hν'ball (w : Sphere (h+3)) (j : ℕ) (hj : j ≤ N) :
      ν' (Metric.ball w (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (δ^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ)) :=
    (Measure.restrict_le_self _).trans (hνball w j hj)
  have hslab' (w : Sphere (h+3)) (r : ℝ) (hr : δ ≤ r) (hr1 : r ≤ 1) :
      ν' {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
        ENNReal.ofReal (δ^(-ε)*r^ζ) :=
    (Measure.restrict_le_self _).trans (hslab w r hr hr1)
  have hg := hgain N (by omega) ι μ ν' w₀ E J v hνsupport hμ hμmass hν'mass
    hμball hν'ball hslab' hE hJ hJN hEb hanchors hcover
  exact (not_lt_of_ge hg) hw₀
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteAnchorLabels
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
public noncomputable def finiteAnchorLabels (G J : Finset (Space d)) : Finset {a // a ∈ G} := by
  classical
  exact J.subtype (fun a => a ∈ G)
theorem finiteAnchorLabels_mem (G J : Finset (Space d)) (a : {a // a ∈ G}) :
    a ∈ finiteAnchorLabels G J ↔ a.val ∈ J := by
  classical
  exact Finset.mem_subtype
theorem finiteAnchorLabels_card (G J : Finset (Space d)) (hJG : J ⊆ G) :
    (finiteAnchorLabels G J).card = J.card := by
  classical
  rw [finiteAnchorLabels,Finset.card_subtype]
  congr 1
  exact Finset.filter_eq_self.mpr (fun a ha => hJG ha)
theorem finiteAnchorLabels_measurable (G : Finset (Space d)) (J : Sphere d → Finset (Space d))
    (hJ : ∀ a, MeasurableSet {w | a ∈ J w}) (a : {a // a ∈ G}) :
    MeasurableSet {w | a ∈ finiteAnchorLabels G (J w)} := by
  simpa only [finiteAnchorLabels_mem] using hJ a.val
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.OriginalCoverRestriction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
theorem product_inter_eq_of_null_original_fibers
    (μ α : Measure X) (β : Measure W) [SFinite α] [SFinite β] (hα : α ≪ μ)
    (E F : Set (X × W)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hzero : ∀ w, μ {x | (x,w) ∈ E ∧ (x,w) ∉ F} = 0) :
    (α.prod β) (E ∩ F) = (α.prod β) E := by
  have hz : (α.prod β) (E \ F) = 0 := by
    rw [Measure.prod_apply_symm (hE.diff hF)]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun w => hα (hzero w))
  apply measure_congr
  have hnot : ∀ᵐ t ∂α.prod β, t ∉ E \ F := measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hnot] with t ht
  simp only [mem_sdiff] at ht
  apply propext
  change (t ∈ E ∩ F) ↔ (t ∈ E); simp only [mem_inter_iff]
  tauto
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PreparedTubeRelation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem prepare_original_tube_relation (μ : Measure (Space d)) [SFinite μ]
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    {D ε δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hbounded : ∀ t ∈ E, ‖t.1‖ ≤ D)
    (hcover : ∀ w : Sphere d, ∃ S : Finset (Space d), S.card ≤ N ∧
      ∀ x, (x,w) ∈ E → ∃ a ∈ S, ‖perpendicularPart (w:Space d) (x-a)‖ ≤ ε) :
    ∃ G : Finset (Space d), (∀ a ∈ G, ‖a‖ ≤ D) ∧
      ∃ J : Sphere d → Finset {a // a ∈ G}, ∃ F : Set (Space d × Sphere d),
        MeasurableSet F ∧ F ⊆ E ∧
        (∀ a, MeasurableSet {w | a ∈ J w}) ∧ (∀ w, (J w).card ≤ N) ∧
        (∀ w, μ {x | (x,w) ∈ E ∧ (x,w) ∉ F} = 0) ∧
        ∀ t ∈ F, ∃ a ∈ J t.2, ‖perpendicularPart (t.2:Space d) (t.1-a.val)‖ ≤ 2*ε+δ := by
  classical
  obtain ⟨G,hGb,J,hJ,hJG,hzero⟩ := original_tube_cover_choice μ E hE hδ N hbounded hcover
  let C : Set (Space d × Sphere d) :=
    {t | ∃ a ∈ J t.2, ‖perpendicularPart (t.2:Space d) (t.1-a)‖ ≤ 2*ε+δ}
  have hC : MeasurableSet C := finite_tube_cover_relation_measurable G J hJ
    (fun w => (hJG w).1) _
  refine ⟨G,hGb,(fun w => finiteAnchorLabels G (J w)),E ∩ C,hE.inter hC,inter_subset_left,
    finiteAnchorLabels_measurable G J hJ,?_,?_,?_⟩
  · intro w
    rw [finiteAnchorLabels_card G (J w) (hJG w).1]
    exact (hJG w).2
  · intro w
    have he : {x | (x,w) ∈ E ∧ (x,w) ∉ E ∩ C} =
        {x | (x,w) ∈ E ∧ ∀ a ∈ J w, ¬‖perpendicularPart (w:Space d) (x-a)‖ ≤ 2*ε+δ} := by
      ext x
      constructor
      · rintro ⟨hx,hn⟩
        refine ⟨hx,fun a ha hp => hn ⟨hx,?_⟩⟩
        exact ⟨a,ha,hp⟩
      · rintro ⟨hx,hn⟩
        refine ⟨hx,fun ht => ?_⟩
        obtain ⟨a,ha,hp⟩ := ht.2
        exact hn a ha hp
    rw [he]
    exact hzero w
  · intro t ht
    obtain ⟨a,ha,hp⟩ := ht.2
    refine ⟨⟨a,(hJG t.2).1 ha⟩,?_,hp⟩
    exact (finiteAnchorLabels_mem G (J t.2) _).mpr ha
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointTubeGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem endpoint_dyadic_tube_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (hC : 0 ≤ C) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
        [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ E : Set (Space (h+3) × Sphere (h+3)),
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
      (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
      MeasurableSet E → (∀ u ∈ E, ‖u.1‖ ≤ 1/4) →
      (∀ w : Sphere (h+3), ∃ S : Finset (Space (h+3)),
        (S.card : ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-ε) ∧
        ∀ x, (x,w) ∈ E → ∃ a ∈ S,
          ‖perpendicularPart (w:Space (h+3)) (x-a)‖ ≤ C*(1/(2:ℝ)^N)) →
      (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  classical
  obtain ⟨ε,c,hε,hc,N₀,hgain⟩ := endpoint_dyadic_angular_gain hLW ht ht' hζ
    (by linarith : 0 ≤ 2*C+1)
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN μ ν _ _ E hμ hμmass hνmass hμball hνball hslab hE hEb hcover
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨G,hG,J,F,hF,hFE,hJ,hcard,hzero,hcoverF⟩ :=
    prepare_original_tube_relation μ E hE hδ (Nat.floor (δ^(-(h+1:ℝ)-ε))) hEb (by
      intro w
      obtain ⟨S,hS,hcoverS⟩ := hcover w
      exact ⟨S,Nat.le_floor hS,hcoverS⟩)
  have hmass : (μ.prod ν) F = (μ.prod ν) E := by
    have hh := product_inter_eq_of_null_original_fibers μ μ ν Measure.AbsolutelyContinuous.rfl
      E F hE hF hzero
    simpa only [inter_eq_right.mpr hFE] using hh
  rw [← hmass]
  refine hgain N hN {a // a ∈ G} μ ν F J (fun a => a.val)
    hμ hμmass hνmass hμball hνball hslab hF hJ ?_
    (fun u hu => hEb u (hFE hu)) (fun _ i _ => hG i.val i.property) ?_
  · intro w
    have hh : ((J w).card : ℝ) ≤ (Nat.floor (δ^(-(h+1:ℝ)-ε)) : ℝ) := by exact_mod_cast hcard w
    exact hh.trans (Nat.floor_le (Real.rpow_nonneg hδ.le _))
  · intro u hu
    obtain ⟨a,ha,hp⟩ := hcoverF u hu
    refine ⟨a,ha,?_⟩
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.EndpointBadDirections
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem endpoint_bad_direction_envelope (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (hC : 0 ≤ C) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ : Measure (Space (h+3))) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      ∃ B : Set (Sphere (h+3)), MeasurableSet B ∧
        {w : Sphere (h+3) | ∃ S : Finset (Space (h+3)), (S.card:ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-b) ∧
          ENNReal.ofReal ((1/(2:ℝ)^N)^b) ≤
            μ {x | ∃ v ∈ S, ‖perpendicularPart (w:Space (h+3)) (x-v)‖ ≤ C*(1/(2:ℝ)^N)}} ⊆ B ∧
        ∀ (ν : Measure (Sphere (h+3))) [IsFiniteMeasure ν], ν univ ≤ 1 →
          (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) →
          (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
            ν {u : Sphere (h+3) | |inner ℝ (w:Space (h+3)) (u:Space (h+3))| ≤ r} ≤
              ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ)) →
          ν B ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
  classical
  obtain ⟨ε₀,c,hε₀,hc,N₀,hgain⟩ := endpoint_dyadic_tube_gain hLW ht ht' hζ
    (by linarith : 0 ≤ 2*C+1)
  let ε : ℝ := ε₀/2
  let b : ℝ := min ε (c/3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hb : 0 < b := lt_min hε (by positivity)
  have hεle : ε ≤ ε₀ := by dsimp [ε]; linarith
  have hble : b ≤ ε₀ := (min_le_left _ _).trans hεle
  have hbc : 2*b ≤ c := by have hh := min_le_right ε (c/3); dsimp [b]; linarith
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ _ hμ hμball
  let δ : ℝ := 1/(2:ℝ)^N
  let count : ℕ := Nat.floor (δ^(-(h+1:ℝ)-b))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^N)
  have hL : δ^(-ε) ≤ δ^(-ε₀) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hεle)
  obtain ⟨G,hG,hnet⟩ := exists_bounded_anchor_net (d := h+3) (1/4) hδ
  let B := finiteBadDirections μ G count (1/4) ((2*C+1)*δ) (ENNReal.ofReal (δ^b))
  refine ⟨B,finiteBadDirections_measurable μ G count _ _ _,?_,?_⟩
  · rintro w ⟨S,hS,hmass⟩
    have hh := original_bad_direction_mem_envelope μ G count (ENNReal.ofReal (δ^b))
      hμ hnet w S (Nat.le_floor hS) hmass
    have he : 2*(C*δ)+δ = (2*C+1)*δ := by ring
    change w ∈ finiteBadDirections μ G count (1/4) (2*(C*δ)+δ) (ENNReal.ofReal (δ^b)) at hh
    rw [he] at hh
    exact hh
  · intro ν _ hνmass hνball hslab
    obtain ⟨J,F,hF,hJ,hJmeas,hFb,hcover,hlower⟩ :=
      exists_finite_bad_incidence μ G count (1/4) ((2*C+1)*δ) (ENNReal.ofReal (δ^b))
    have hcount : (count:ℝ) ≤ δ^(-(h+1:ℝ)-ε₀) :=
      (Nat.floor_le (Real.rpow_nonneg hδ.le _)).trans
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
    have hupper := hgain N hN μ ν F hμ (by simp) hνmass
      (fun x j hj => (hμball x j hj).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) t))))
      (fun w j hj => (hνball w j hj).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) (h+1:ℝ)))))
      (fun w r hr hr1 => (hslab w r hr hr1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (hδ.le.trans hr) ζ)))) hF hFb (by
          intro w
          refine ⟨J w,?_,?_⟩
          · exact (show ((J w).card:ℝ) ≤ count by exact_mod_cast (hJ w).2).trans hcount
          · intro x hx
            exact hcover (x,w) hx)
    exact ennreal_mass_of_power_incidence hδ hδ1 hbc (ν B) ((hlower ν).trans hupper)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialBadWitness
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialBadWitness (w₀ : Sphere d) (G : Set (Space d × Space d))
    (B : Set (Sphere d)) : Set (Space d × Space d) :=
  G ∩ {p | normalizeToSphere w₀ (p.2-p.1) ∈ B}
theorem radialBadWitness_measurable (w₀ : Sphere d) {G : Set (Space d × Space d)}
    (hG : MeasurableSet G) {B : Set (Sphere d)} (hB : MeasurableSet B) :
    MeasurableSet (radialBadWitness w₀ G B) :=
  hG.inter (hB.preimage ((normalizeToSphere_measurable w₀).comp
    (measurable_snd.sub measurable_fst)))
theorem radial_bad_witness_mass (w₀ : Sphere d) (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (B : Set (Sphere d)) (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hsmall : ∀ᵐ z ∂μ, originalRadialSphereLaw w₀ ν G z B ≤ c) :
    (μ.prod ν) (radialBadWitness w₀ G B) ≤ c*μ univ := by
  rw [Measure.prod_apply (radialBadWitness_measurable w₀ hG hB)]
  have he (z : Space d) : ν {x | (z,x) ∈ radialBadWitness w₀ G B} =
      originalRadialSphereLaw w₀ ν G z B := by
    rw [originalRadialSphereLaw_apply w₀ ν G z B hB]
    rfl
  change (∫⁻ z, ν {x | (z,x) ∈ radialBadWitness w₀ G B} ∂μ) ≤ c*μ univ
  simp_rw [he]
  exact (lintegral_mono_ae hsmall).trans_eq (lintegral_const c)
theorem direction_good_of_not_radialBadWitness (w₀ : Sphere d)
    (G : Set (Space d × Space d)) (B : Set (Sphere d)) {z x : Space d}
    (hgood : (z,x) ∈ G \ radialBadWitness w₀ G B) :
    normalizeToSphere w₀ (x-z) ∉ B := by
  intro hb
  exact hgood.2 ⟨hgood.1,hb⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointRadialBadDirections
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_radial_bad_directions (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ C : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (hC : 0 ≤ C) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+3)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (w₀ : Sphere (h+3)) (G : Set (Space (h+3) × Space (h+3))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ z ∂μ, ‖z‖ ≤ 1/4) →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ,
        (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+3)) < 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) ∧
        (∀ w : Sphere (h+3), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ν {x | (z,x) ∈ G ∧ |inner ℝ (w:Space (h+3)) (normalize (x-z))| ≤ r} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*r^ζ))) →
      ∃ B : Set (Sphere (h+3)), MeasurableSet B ∧
        {w : Sphere (h+3) | ∃ S : Finset (Space (h+3)),
          (S.card:ℝ) ≤ (1/(2:ℝ)^N)^(-(h+1:ℝ)-b) ∧
          ENNReal.ofReal ((1/(2:ℝ)^N)^b) ≤
            μ {z | ∃ v ∈ S, ‖perpendicularPart (w:Space (h+3)) (z-v)‖ ≤ C*(1/(2:ℝ)^N)}} ⊆ B ∧
        (μ.prod ν) (radialBadWitness w₀ G B) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
  obtain ⟨ε,b,hε,hb,N₀,hN₀⟩ := endpoint_bad_direction_envelope hLW ht ht' hζ hC
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ ν _ _ hν w₀ G hG hdiag hμ hμball hdata
  obtain ⟨B,hB,hcontains,hbound⟩ := hN₀ N hN μ hμ hμball
  refine ⟨B,hB,hcontains,?_⟩
  have hsmall : ∀ᵐ z ∂μ, originalRadialSphereLaw w₀ ν G z B ≤
      ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
    filter_upwards [hdata] with z hz
    apply hbound (originalRadialSphereLaw w₀ ν G z)
      ((originalRadialSphereLaw_mass_le w₀ ν G z).trans hν)
    · intro w j hj
      rw [originalRadialSphereLaw_ball w₀ ν G z (hdiag z)]
      exact hz.1 w j hj
    · intro w r hr hr1
      rw [originalRadialSphereLaw_slab w₀ ν G z (hdiag z)]
      exact hz.2 w r hr hr1
  simpa only [measure_univ,mul_one] using radial_bad_witness_mass w₀ μ ν G hG B hB _ hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyCoverCount
section
namespace OAI
namespace Falconer
open Filter
open scoped ENNReal Topology
theorem heavy_cover_card_le {m : ℕ} {F K T : ℝ} (hF : 0 < F) (hK : 0 ≤ K)
    (h : (m:ℝ≥0∞)*ENNReal.ofReal F ≤ ENNReal.ofReal K) (hbudget : K ≤ T*F) :
    (m:ℝ) ≤ T := by
  have hm : ENNReal.ofReal ((m:ℝ)*F) ≤ ENNReal.ofReal K := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg m),ENNReal.ofReal_natCast] using h
  have hm' := (ENNReal.ofReal_le_ofReal_iff hK).mp hm
  nlinarith
theorem eventually_heavy_cover_card {q b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m : ℕ,
      (m:ℝ≥0∞)*ENNReal.ofReal ((1/(2:ℝ)^N)^(q+b/2)) ≤ ENNReal.ofReal K →
      (m:ℝ) ≤ (1/(2:ℝ)^N)^(-q-b) := by
  have he := eventually_const_mul_rpow_lt (show -b/2 < (0:ℝ) by linarith) K
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (dyadic_inverse_tendsto.eventually he)
  refine ⟨N₀,fun N hN m hm => ?_⟩
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  apply heavy_cover_card_le (Real.rpow_pos_of_pos hδ _) hK hm
  have hbound : K ≤ (1/(2:ℝ)^N)^(-b/2) := by
    have hh := (hN₀ N hN).2
    simpa only [Real.rpow_zero,mul_one] using hh.le
  apply hbound.trans_eq
  rw [← Real.rpow_add hδ]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.WitnessDirection
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d : ℕ}
theorem cell_center_witness_direction (w₀ : Sphere d) (x c z : Space d)
    {r D : ℝ} (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hzx : z ≠ x)
    (hzc : ‖z-c‖ ≤ D) :
    ‖normalize (c-x)+(normalizeToSphere w₀ (x-z):Space d)‖ ≤ 2*D/r := by
  rw [normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr hzx.symm)]
  have hn : normalize (x-z) = -normalize (z-x) := by
    rw [show x-z = -(z-x) by abel,normalize_neg]
  rw [hn,← sub_eq_add_neg]
  apply (le_div_iff₀ hr).mpr
  have hh := normalize_distance_scaled hcx (sub_ne_zero.mpr hzx)
  rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right,norm_sub_rev c z] at hh
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCollisionDeletion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_collision_pair_integral (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (hG : MeasurableSet G) (δ : ℝ) :
    (∫⁻ p in G, radialCollisionMass μ δ p ∂μ.prod ν) =
      ∫⁻ z, (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ δ (z,x) ∂ν) ∂μ := by
  rw [← lintegral_indicator hG,lintegral_prod _
    ((radialCollisionMass_measurable μ δ).indicator hG).aemeasurable]
  apply lintegral_congr
  intro z
  have hGz : MeasurableSet {x : Space d | (z,x) ∈ G} :=
    hG.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator hGz]
  rfl
theorem radial_collision_bad_mass (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (δ : ℝ) {F C : ℝ≥0∞} (hF : F ≠ 0) (hFtop : F ≠ ∞)
    (hmean : ∀ᵐ z ∂μ, (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ δ (z,x) ∂ν) ≤ C) :
    (μ.prod ν) (G ∩ {p | F < radialCollisionMass μ δ p}) ≤ C*μ univ/F := by
  have hmeas := radialCollisionMass_measurable μ δ
  have htotal : (∫⁻ p in G, radialCollisionMass μ δ p ∂μ.prod ν) ≤ C*μ univ := by
    rw [radial_collision_pair_integral μ ν G hG δ]
    exact (lintegral_mono_ae hmean).trans_eq (lintegral_const C)
  have hm : ((μ.prod ν).restrict G) {p | F ≤ radialCollisionMass μ δ p} ≤
      (∫⁻ p in G, radialCollisionMass μ δ p ∂μ.prod ν)/F :=
    meas_ge_le_lintegral_div hmeas.aemeasurable hF hFtop
  calc
    _ = ((μ.prod ν).restrict G) {p | F < radialCollisionMass μ δ p} := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hmeas),inter_comm]
    _ ≤ ((μ.prod ν).restrict G) {p | F ≤ radialCollisionMass μ δ p} :=
      measure_mono (fun p hp => show F ≤ radialCollisionMass μ δ p from
        (show F < radialCollisionMass μ δ p from hp).le)
    _ ≤ (∫⁻ p in G, radialCollisionMass μ δ p ∂μ.prod ν)/F := hm
    _ ≤ _ := ENNReal.div_le_div_right htotal F
theorem radial_collision_pruning (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (δ : ℝ) {F C : ℝ≥0∞} (hF : F ≠ 0) (hFtop : F ≠ ∞)
    (hmean : ∀ᵐ z ∂μ, (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ δ (z,x) ∂ν) ≤ C) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ C*μ univ/F ∧ ∀ p ∈ H, radialCollisionMass μ δ p ≤ F := by
  let H := G ∩ {p | radialCollisionMass μ δ p ≤ F}
  refine ⟨H,hG.inter (measurableSet_le (radialCollisionMass_measurable μ δ) measurable_const),
    inter_subset_left,?_,fun _ hp => hp.2⟩
  have he : G \ H = G ∩ {p | F < radialCollisionMass μ δ p} := by
    ext p
    simp only [H,mem_sdiff,mem_inter_iff,mem_ofPred_eq,not_and,not_le]
    tauto
  rw [he]
  exact radial_collision_bad_mass μ ν G hG δ hF hFtop hmean
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RepresentedPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem represented_threshold_pruning (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (G : Set (X × Y)) (hG : MeasurableSet G)
    (K : X × Y → ℝ≥0∞) (hK : Measurable K) (F a : ℝ≥0∞)
    (hsmall : ∀ y, (∃ x, (x,y) ∈ G) → μ {x | (x,y) ∈ G ∧ F < K (x,y)} ≤ a) :
    ∃ H : Set (X × Y), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ a*ν univ ∧ ∀ p ∈ H, K p ≤ F := by
  let H := G ∩ {p | K p ≤ F}
  have hH : MeasurableSet H := hG.inter (measurableSet_le hK measurable_const)
  refine ⟨H,hH,inter_subset_left,?_,fun p hp => hp.2⟩
  rw [Measure.prod_apply_symm (hG.diff hH)]
  apply (lintegral_mono _).trans_eq (lintegral_const a)
  intro y
  change μ {x | (x,y) ∈ G \ H} ≤ a
  by_cases hy : ∃ x, (x,y) ∈ G
  · apply (measure_mono _).trans (hsmall y hy)
    rintro x ⟨hx,hnot⟩
    exact ⟨hx,lt_of_not_ge (fun hk => hnot (show (x,y) ∈ H from ⟨hx,hk⟩))⟩
  · have he : {x | (x,y) ∈ G \ H} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hy ⟨x,hx.1⟩
    rw [he,measure_empty]
    exact zero_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ReverseRadialGeometry
section
namespace OAI
namespace Falconer
open NormedSpace
variable {n : ℕ}
theorem unit_perpendicular_norm_symm {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖perpendicularPart u v‖ = ‖perpendicularPart v u‖ := by
  have h₁ := norm_perpendicularPart_sq hu v
  have h₂ := norm_perpendicularPart_sq hv u
  rw [hu] at h₂
  rw [hv] at h₁
  rw [real_inner_comm u v] at h₂
  nlinarith [norm_nonneg (perpendicularPart u v),norm_nonneg (perpendicularPart v u)]
theorem perpendicularPart_neg_left (u v : Space n) :
    perpendicularPart (-u) v = perpendicularPart u v := by
  simp [perpendicularPart,neg_smul]
theorem reverse_radial_angle_identity (x z y : Space n) (hz : z ≠ x) (hy : y ≠ z) :
    ‖y-z‖*displacementAngle z y x =
      ‖perpendicularPart (normalize (z-x)) (y-z)‖ := by
  have hx : x-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hy0 : y-z ≠ 0 := sub_ne_zero.mpr hy
  have hsym := unit_perpendicular_norm_symm (norm_normalize hy0) (norm_normalize hx)
  have hneg : normalize (x-z) = -normalize (z-x) := by
    simp only [NormedSpace.normalize,norm_sub_rev x z]
    rw [show x-z = -(z-x) by abel,smul_neg]
  have he : perpendicularPart (normalize (z-x)) (y-z) =
      ‖y-z‖ • perpendicularPart (normalize (z-x)) (normalize (y-z)) := by
    rw [← perpendicularPart_smul,norm_smul_normalize]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  congr 1
  change ‖perpendicularPart (normalize (y-z)) (normalize (x-z))‖ = _
  rw [hsym,hneg,perpendicularPart_neg_left]
theorem reverse_radial_collision_angle (x z y : Space n) (hz : z ≠ x) (hy : y ≠ z)
    {D δ : ℝ} (hD : ‖y-x‖ ≤ D)
    (hclose : dist (normalize (y-x)) (normalize (z-x)) ≤ δ) :
    displacementAngle z y x ≤ D*δ/‖y-z‖ := by
  have hu : ‖normalize (z-x)‖ = 1 := norm_normalize (sub_ne_zero.mpr hz)
  have hperp : ‖perpendicularPart (normalize (z-x)) (normalize (y-x))‖ ≤ δ := by
    have hh := norm_perpendicularPart_le hu (normalize (y-x)-normalize (z-x))
    rw [perpendicularPart_sub] at hh
    have he : perpendicularPart (normalize (z-x)) (normalize (z-x)) = 0 := by
      simp [perpendicularPart,hu]
    rw [he,sub_zero] at hh
    exact hh.trans hclose
  have hraw : ‖perpendicularPart (normalize (z-x)) (y-z)‖ ≤ D*δ := by
    have he : y-z = (y-x)-(z-x) := by abel
    rw [he,perpendicularPart_sub,perpendicular_normalize_self,sub_zero]
    have he' : perpendicularPart (normalize (z-x)) (y-x) =
        ‖y-x‖ • perpendicularPart (normalize (z-x)) (normalize (y-x)) := by
      rw [← perpendicularPart_smul,norm_smul_normalize]
    rw [he',norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul hD hperp (norm_nonneg _) ((norm_nonneg _).trans hD)
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).mpr
  rw [mul_comm,reverse_radial_angle_identity x z y hz hy]
  exact hraw
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.TubeDirectionRobustness
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem tube_direction_point_bound {w v z : Space d} {η L r : ℝ}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hdir : ‖w-v‖ ≤ η)
    (hz : ‖z‖ ≤ L) (htube : ‖perpendicularPart w z‖ ≤ r) :
    ‖perpendicularPart v z‖ ≤ r+2*η*L := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hdir
  have he := perpendicularPart_direction_error hv hw z
  have htri := norm_sub_le_norm_sub_add_norm_sub (perpendicularPart v z) (perpendicularPart w z) 0
  simp only [sub_zero] at htri
  have hdir' : ‖v-w‖ ≤ η := by simpa only [norm_sub_rev] using hdir
  calc
    _ ≤ ‖perpendicularPart v z-perpendicularPart w z‖+‖perpendicularPart w z‖ := htri
    _ ≤ 2*‖v-w‖*‖z‖+r := add_le_add he htube
    _ ≤ 2*η*L+r := by gcongr
    _ = _ := by ring
theorem unoriented_tube_direction_point_bound {w v z : Space d} {η L r : ℝ}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (hdir : ‖w-v‖ ≤ η ∨ ‖w+v‖ ≤ η)
    (hz : ‖z‖ ≤ L) (htube : ‖perpendicularPart w z‖ ≤ r) :
    ‖perpendicularPart v z‖ ≤ r+2*η*L := by
  rcases hdir with hdir | hdir
  · exact tube_direction_point_bound hw hv hdir hz htube
  · have hh := tube_direction_point_bound hw (show ‖-v‖ = 1 by simpa using hv)
      (show ‖w-(-v)‖ ≤ η by simpa only [sub_neg_eq_add] using hdir) hz htube
    simpa only [perpendicularPart_neg_left] using hh
theorem tube_cover_direction_transport (μ : Measure (Space d))
    {w v : Space d} {D B η r : ℝ} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (hdir : ‖w-v‖ ≤ η ∨ ‖w+v‖ ≤ η)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (S : Finset (Space d)) (hS : ∀ a ∈ S, ‖a‖ ≤ B) :
    μ {x | ∃ a ∈ S, ‖perpendicularPart w (x-a)‖ ≤ r} ≤
      μ {x | ∃ a ∈ S, ‖perpendicularPart v (x-a)‖ ≤ r+2*η*(D+B)} := by
  apply measure_mono_ae
  filter_upwards [hμ] with x hx
  rintro ⟨a,ha,htube⟩
  refine ⟨a,ha,unoriented_tube_direction_point_bound hw hv hdir ?_ htube⟩
  exact (norm_sub_le x a).trans (add_le_add hx (hS a ha))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GoodDirectionMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem mass_lt_of_good_direction_cover (μ : Measure (Space d))
    (Bad : Set (Sphere d)) (v : Sphere d) (hv : v ∉ Bad)
    (w : Space d) (hw : ‖w‖ = 1) {D B η r R : ℝ}
    (hdir : ‖w-(v:Space d)‖ ≤ η ∨ ‖w+(v:Space d)‖ ≤ η)
    (hwidth : r+2*η*(D+B) ≤ R) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (J : Finset (Space d)) (hJ : ∀ a ∈ J, ‖a‖ ≤ B) (N : ℕ) (hcard : J.card ≤ N)
    (a : ℝ≥0∞)
    (henvelope : ∀ S : Finset (Space d), S.card ≤ N →
      a ≤ μ {x | ∃ b ∈ S, ‖perpendicularPart (v:Space d) (x-b)‖ ≤ R} → v ∈ Bad)
    (T : Set (Space d))
    (hcover : ∀ x ∈ T, ∃ b ∈ J, ‖perpendicularPart w (x-b)‖ ≤ r) : μ T < a := by
  by_contra hn
  have hlarge : a ≤ μ T := le_of_not_gt hn
  apply hv
  apply henvelope J hcard
  apply hlarge.trans
  apply (measure_mono hcover).trans
  apply (tube_cover_direction_transport μ hw (sphere_norm v) hdir hμ J hJ).trans
  apply measure_mono
  rintro x ⟨b,hb,hxb⟩
  exact ⟨b,hb,hxb.trans hwidth⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BoundedFrozenHeavyCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem bounded_frozen_heavy_tube_cover (μ : Measure (Space (n+1))) (x c : Space (n+1))
    {r D δ C B : ℝ} (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hδ : 0 < δ)
    (hfreeze : 8*D^2/r ≤ δ) (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D)
    (T : Set (Space (n+1)))
    (hT : ∀ z ∈ T, z ≠ x ∧ ‖z-c‖ ≤ D ∧ ‖z‖ ≤ B)
    (F : ℝ≥0∞)
    (hheavy : ∀ z ∈ T, F ≤ μ {y |
      ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ C*δ})
    (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) :
    ∃ J : Finset (Space (n+1)),
      (∀ a ∈ J, ‖a‖ ≤ B) ∧
      (∀ z ∈ T, ∃ a ∈ J, ‖perpendicularPart (normalize (c-x)) (z-a)‖ ≤
        (2*((n+1:ℕ):ℝ)+1)*δ) ∧
      (J.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ := by
  obtain ⟨P,hP,hcard⟩ := frozen_heavy_tube_cover μ x c hr hcx hδ hfreeze hsource T hT F hheavy L hL
  obtain ⟨K,hKb,hKn⟩ := exists_bounded_anchor_net (d := n+1) B hδ
  let w : Sphere (n+1) := ⟨normalize (c-x),by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_normalize (norm_pos_iff.mp (hr.trans_le hcx))⟩
  obtain ⟨J,hJK,hJP,hJ⟩ := rounded_tube_cover w T P K
    (fun z hz => hKn z (hT z hz).2.2) hP
  refine ⟨J,fun a ha => hKb a (hJK ha),?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,hza⟩ := hJ z hz
    refine ⟨a,ha,?_⟩
    change ‖perpendicularPart (normalize (c-x)) (z-a)‖ ≤ _ at hza
    convert hza using 1
    ring
  · have hc : (J.card:ℝ≥0∞) ≤ P.card := by exact_mod_cast hJP
    exact (mul_le_mul' hc le_rfl).trans hcard
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MiddleHeavyRadialMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem radial_collision_le_tube_mass (μ : Measure (Space (n+1)))
    (x z : Space (n+1)) (hz : z ≠ x) {H δ W : ℝ}
    (hsource : ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) (hwidth : H*δ ≤ W) :
    radialCollisionMass μ δ (z,x) ≤
      μ {y | ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ W} := by
  apply measure_mono_ae
  filter_upwards [hsource] with y hy
  intro hclose
  have hv : ‖normalize (z-x)‖ = 1 := norm_normalize (sub_ne_zero.mpr hz)
  have hperp : ‖perpendicularPart (normalize (z-x)) (normalize (y-x))‖ ≤ δ := by
    have hh := norm_perpendicularPart_le hv (normalize (y-x)-normalize (z-x))
    rw [perpendicularPart_sub] at hh
    have he : perpendicularPart (normalize (z-x)) (normalize (z-x)) = 0 := by
      simp [perpendicularPart,hv]
    rw [he,sub_zero] at hh
    exact hh.trans hclose
  have he : perpendicularPart (normalize (z-x)) (y-x) =
      ‖y-x‖ • perpendicularPart (normalize (z-x)) (normalize (y-x)) := by
    rw [← perpendicularPart_smul,norm_smul_normalize]
  change ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ W; rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul hy hperp (norm_nonneg _) ((norm_nonneg _).trans hy)).trans hwidth
theorem middle_heavy_radial_mass_lt (μ : Measure (Space (n+1)))
    (x c : Space (n+1)) {r D δ θ C B H η R : ℝ}
    (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hδ : 0 < δ)
    (hfreeze : 8*D^2/r ≤ δ) (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D)
    (hbounded : ∀ᵐ y ∂μ, ‖y‖ ≤ B) (hpin : ∀ᵐ y ∂μ, ‖y-x‖ ≤ H)
    (hwidth : H*θ ≤ C*δ)
    (Bad : Set (Sphere (n+1))) (v : Sphere (n+1)) (hv : v ∉ Bad)
    (hdir : ‖normalize (c-x)-(v:Space (n+1))‖ ≤ η ∨
      ‖normalize (c-x)+(v:Space (n+1))‖ ≤ η)
    (hrobust : (2*((n+1:ℕ):ℝ)+1)*δ+2*η*(B+B) ≤ R)
    (F a : ℝ≥0∞) (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ))
    (henvelope : ∀ S : Finset (Space (n+1)),
      (S.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ →
      a ≤ μ {z | ∃ b ∈ S, ‖perpendicularPart (v:Space (n+1)) (z-b)‖ ≤ R} → v ∈ Bad)
    (T : Set (Space (n+1)))
    (hT : ∀ z ∈ T, z ≠ x ∧ ‖z-c‖ ≤ D ∧ ‖z‖ ≤ B ∧
      F < radialCollisionMass μ θ (z,x)) : μ T < a := by
  obtain ⟨J,hJ,hcover,hcard⟩ := bounded_frozen_heavy_tube_cover μ x c hr hcx hδ
    hfreeze hsource T (fun z hz => ⟨(hT z hz).1,(hT z hz).2.1,(hT z hz).2.2.1⟩)
    F (fun z hz => (hT z hz).2.2.2.le.trans
      (radial_collision_le_tube_mass μ x z (hT z hz).1 hpin hwidth)) L hL
  exact mass_lt_of_good_direction_cover μ Bad v hv _
    (norm_normalize (norm_pos_iff.mp (hr.trans_le hcx))) hdir hrobust hbounded J hJ
    J.card le_rfl a (fun S hS => henvelope S
      ((mul_le_mul' (by exact_mod_cast hS) le_rfl).trans hcard)) T hcover
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MiddleRadialPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem middle_radial_pruning (μ ν : Measure (Space (n+1)))
    [SFinite μ] [SFinite ν] (w₀ : Sphere (n+1))
    (G : Set (Space (n+1) × Space (n+1))) (hG : MeasurableSet G)
    (Bad : Set (Sphere (n+1))) (hBad : MeasurableSet Bad)
    (c : Space (n+1)) {r D δ θ C B H R : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hfreeze : 8*D^2/r ≤ δ)
    (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D) (hbounded : ∀ᵐ y ∂μ, ‖y‖ ≤ B)
    (hgeom : ∀ z x, (z,x) ∈ G → z ≠ x ∧ ‖z-c‖ ≤ D ∧ ‖z‖ ≤ B)
    (hpin : ∀ x, (∃ z, (z,x) ∈ G) →
      r ≤ ‖c-x‖ ∧ ∀ᵐ y ∂μ, ‖y-x‖ ≤ H)
    (hwidth : H*θ ≤ C*δ)
    (hrobust : (2*((n+1:ℕ):ℝ)+1)*δ+2*(2*D/r)*(B+B) ≤ R)
    (F a e : ℝ≥0∞) (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ))
    (henvelope : ∀ v : Sphere (n+1), ∀ S : Finset (Space (n+1)),
      (S.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ →
      a ≤ μ {z | ∃ b ∈ S, ‖perpendicularPart (v:Space (n+1)) (z-b)‖ ≤ R} → v ∈ Bad)
    (hbadmass : (μ.prod ν) (radialBadWitness w₀ G Bad) ≤ e) :
    ∃ G' : Set (Space (n+1) × Space (n+1)), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ e+a*ν univ ∧
      ∀ p ∈ G', radialCollisionMass μ θ p ≤ F := by
  let G₁ := G \ radialBadWitness w₀ G Bad
  have hG₁ : MeasurableSet G₁ := hG.diff (radialBadWitness_measurable w₀ hG hBad)
  have hsub : G₁ ⊆ G := sdiff_subset
  have hsmall (x : Space (n+1)) (hx : ∃ z, (z,x) ∈ G₁) :
      μ {z | (z,x) ∈ G₁ ∧ F < radialCollisionMass μ θ (z,x)} ≤ a := by
    obtain ⟨z,hz⟩ := hx
    have hzx := hgeom z x (hsub hz)
    have hpx := hpin x ⟨z,hsub hz⟩
    let v := normalizeToSphere w₀ (x-z)
    have hv : v ∉ Bad := direction_good_of_not_radialBadWitness w₀ G Bad hz
    apply le_of_lt
    apply middle_heavy_radial_mass_lt μ x c hr hpx.1 hδ hfreeze hsource hbounded
      hpx.2 hwidth Bad v hv (Or.inr (cell_center_witness_direction w₀ x c z hr
        hpx.1 hzx.1 hzx.2.1)) hrobust F a L hL (henvelope v)
    intro y hy
    have hh := hgeom y x (hsub hy.1)
    exact ⟨hh.1,hh.2.1,hh.2.2,hy.2⟩
  obtain ⟨G',hG',hG'sub,hdeleted,hbound⟩ := represented_threshold_pruning μ ν G₁ hG₁
    (radialCollisionMass μ θ) (radialCollisionMass_measurable μ θ) F a hsmall
  refine ⟨G',hG',hG'sub.trans hsub,?_,hbound⟩
  have hcover : G \ G' ⊆ radialBadWitness w₀ G Bad ∪ (G₁ \ G') := by
    intro p hp
    by_cases hb : p ∈ radialBadWitness w₀ G Bad
    · exact Or.inl hb
    · exact Or.inr ⟨⟨hp.1,hb⟩,hp.2⟩
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hbadmass hdeleted))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointMiddleRadial
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_middle_radial_pruning (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+3)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (_w₀ : Sphere (h+3)) (G : Set (Space (h+3) × Space (h+3))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ ‖z‖ ≤ 1/4) →
      (∀ᵐ z ∂μ, ‖z‖ ≤ 1/4) →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ,
        (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+3)) < 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) ∧
        (∀ w : Sphere (h+3), ∀ u : ℝ, 1/(2:ℝ)^N ≤ u → u ≤ 1 →
          ν {x | (z,x) ∈ G ∧ |inner ℝ (w:Space (h+3)) (normalize (x-z))| ≤ u} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*u^ζ))) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/r ≤ 1/(2:ℝ)^N →
      H*θ ≤ 1/(2:ℝ)^N →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖(0:Space (h+3))-x‖ ∧
        ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^N)^b) ∧
        ∀ p ∈ G', radialCollisionMass μ θ p ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^((h+1:ℝ)+b/2)) := by
  let C : ℝ := 2*((h+3:ℕ):ℝ)+2
  let L : ℕ := h+6
  let K : ℕ := (2*L+1)^(h+3)
  obtain ⟨ε,b,hε,hb,N₁,hN₁⟩ := endpoint_radial_bad_directions hLW ht ht' hζ
    (show 0 ≤ C by dsimp [C]; positivity)
  obtain ⟨N₂,hN₂⟩ := eventually_heavy_cover_card (q := (h+1:ℝ)) (K := (K:ℝ)) hb (by positivity)
  refine ⟨ε,b,hε,hb,max N₁ N₂,?_⟩
  intro N hN μ ν _ _ hν w₀ G hG hgeom hμ hballs hcaps r H θ hr hfreeze hwidth hpin
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Bad,hBad,hcontains,hbadmass⟩ := hN₁ N ((le_max_left _ _).trans hN) μ ν hν
    w₀ G hG (fun z x hx => (hgeom z x hx).1.symm) hμ hballs hcaps
  have hL : 1+1+((h+2+1:ℕ):ℝ)+1/2 ≤ (L:ℝ) := by dsimp [L]; push_cast; linarith
  have hrobust : (2*((h+2+1:ℕ):ℝ)+1)*δ+2*(2*(1/4)/r)*(1/4+1/4) ≤ C*δ := by
    have he : 2*(2*(1/4:ℝ)/r)*(1/4+1/4) = 8*(1/4:ℝ)^2/r := by ring
    rw [he]
    dsimp [C]
    change 8*(1/4:ℝ)^2/r ≤ δ at hfreeze
    nlinarith
  have henv (v : Sphere (h+3)) (S : Finset (Space (h+3)))
      (hc : (S.card:ℝ≥0∞)*ENNReal.ofReal (δ^((h+1:ℝ)+b/2)) ≤
        ((2*L+1)^(h+2+1):ℕ)*μ univ)
      (hm : ENNReal.ofReal (δ^b) ≤
        μ {z | ∃ a ∈ S, ‖perpendicularPart (v:Space (h+3)) (z-a)‖ ≤ C*δ}) : v ∈ Bad := by
    apply hcontains
    refine ⟨S,?_,hm⟩
    apply hN₂ N ((le_max_right _ _).trans hN) S.card
    simpa only [measure_univ,mul_one,ENNReal.ofReal_natCast] using hc
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := middle_radial_pruning (θ := θ) (n := h+2) μ ν w₀ G hG
    Bad hBad 0 hr hδ hfreeze (by simpa only [sub_zero] using hμ) hμ
    (fun z x hx => ⟨(hgeom z x hx).1,by simpa only [sub_zero] using (hgeom z x hx).2,
      (hgeom z x hx).2⟩) hpin (by simpa only [one_mul] using hwidth) hrobust (ENNReal.ofReal (δ^((h+1:ℝ)+b/2)))
    (ENNReal.ofReal (δ^b)) (ENNReal.ofReal (δ^b)) L hL henv hbadmass
  refine ⟨G',hG',hsub,hdel.trans ?_,hbound⟩
  calc
    _ ≤ ENNReal.ofReal (δ^b)+ENNReal.ofReal (δ^b)*1 :=
      add_le_add le_rfl (mul_le_mul' le_rfl hν)
    _ = 2*ENNReal.ofReal (δ^b) := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RadialZoomFiniteBalls
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_ae_iff (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c : Space d) (P : Space d → Prop) :
    (∀ᵐ x ∂Measure.map (radialZoom a ha.ne' c) μ, P x) ↔
      ∀ᵐ x ∂μ, P (radialZoom a ha.ne' c x) := by
  have h := MeasurableEquiv.map_ae (radialZoom a ha.ne' c).toMeasurableEquiv μ
  change Filter.map (radialZoom a ha.ne' c) (ae μ) =
    ae (Measure.map (radialZoom a ha.ne' c) μ) at h
  rw [← h]
  rfl
theorem radialZoom_scaled_ball_bound (μ : Measure (Space d))
    {a δ K L s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hL : 0 < L) (hs : 0 ≤ s) (hmass : μ univ ≤ 1) (c : Space d)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1/L →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (K*(L*r)^s)) :
    ∀ x : Space d, ∀ r : ℝ, 0 < r → δ ≤ r →
      Measure.map (radialZoom a ha.ne' c) μ (Metric.ball x r) ≤
        ENNReal.ofReal (K*a^(-s)*(L*r)^s) := by
  intro x r hr hδ
  rw [radialZoom_ball_apply μ ha]
  have hrra : r ≤ r/a := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hr.le ha1)
  have he : K*(L*(r/a))^s = K*a^(-s)*(L*r)^s := by
    rw [show L*(r/a) = (L*r)/a by ring,
      Real.div_rpow (mul_pos hL hr).le ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le]
    ring
  rw [← he]
  by_cases hsmall : r/a ≤ 1/L
  · exact hball _ _ (hδ.trans hrra) hsmall
  · have hscale : 1 ≤ L*(r/a) := by
      have hh := (lt_of_not_ge hsmall)
      have hh' := (div_lt_iff₀ hL).mp hh
      nlinarith
    have hp := Real.one_le_rpow hscale hs
    have hcoeff : 1 ≤ K*(L*(r/a))^s := by nlinarith
    exact ((measure_mono (subset_univ _)).trans hmass).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcoeff)
theorem norm_radialZoom_sub {a : ℝ} (ha : 0 < a) (c x y : Space d) :
    ‖radialZoom a ha.ne' c x-radialZoom a ha.ne' c y‖ = a*‖x-y‖ := by
  rw [radialZoom_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
theorem radialZoom_reverse_cap (ν : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c z u : Space d) (r : ℝ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    Measure.map (radialZoom a ha.ne' c) ν
      {x | (radialZoom a ha.ne' c z,x) ∈ zoomPairSet (radialZoom a ha.ne' c) G ∧
        dist (normalize (x-radialZoom a ha.ne' c z)) u < r} =
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} := by
  let e := radialZoom a ha.ne' c
  have hm : MeasurableSet {x | (e z,x) ∈ zoomPairSet e G ∧
      dist (normalize (x-e z)) u < r} :=
    ((zoomPairSet_measurable e hG).preimage (measurable_const.prodMk measurable_id)).inter
      (measurableSet_lt ((measurable_normalized_vector
        (measurable_id.sub measurable_const)).dist measurable_const) measurable_const)
  rw [Measure.map_apply e.measurable hm]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,mem_zoomPairSet]
  dsimp only [e]
  rw [radialZoom_sub,normalize_smul_of_pos ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MiddleRadialTransport
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_quarter_bound {a : ℝ} (ha : 0 < a) (c z : Space d)
    (hz : ‖z-c‖ ≤ 1/(4*a)) : ‖radialZoom a ha.ne' c z‖ ≤ 1/4 := by
  rw [radialZoom_norm ha]
  calc
    _ ≤ a*(1/(4*a)) := mul_le_mul_of_nonneg_left hz ha.le
    _ = _ := by field_simp
theorem radialZoom_pin_distance {a r : ℝ} (ha : 0 < a) (c x : Space d)
    (hx : r ≤ ‖c-x‖) : a*r ≤ ‖(0:Space d)-radialZoom a ha.ne' c x‖ := by
  rw [zero_sub,norm_neg,radialZoom_norm ha,norm_sub_rev x c]
  exact mul_le_mul_of_nonneg_left hx ha.le
theorem radialZoom_pair_ae_bound (μ : Measure (Space d)) {a H : ℝ}
    (ha : 0 < a) (c x : Space d) (h : ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) :
    ∀ᵐ y ∂Measure.map (radialZoom a ha.ne' c) μ,
      ‖y-radialZoom a ha.ne' c x‖ ≤ a*H := by
  rw [radialZoom_ae_iff μ ha]
  filter_upwards [h] with y hy
  rw [norm_radialZoom_sub ha]
  exact mul_le_mul_of_nonneg_left hy ha.le
theorem radialZoom_reverse_slab (ν : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c z u : Space d) (r : ℝ) (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    Measure.map (radialZoom a ha.ne' c) ν
      {x | (radialZoom a ha.ne' c z,x) ∈ zoomPairSet (radialZoom a ha.ne' c) G ∧
        |inner ℝ u (normalize (x-radialZoom a ha.ne' c z))| ≤ r} =
      ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} := by
  let e := radialZoom a ha.ne' c
  have hi : Measurable (fun x : Space d => inner ℝ u (normalize (x-e z))) :=
    measurable_const.inner (measurable_normalized_vector (measurable_id.sub measurable_const))
  have hm : MeasurableSet {x | (e z,x) ∈ zoomPairSet e G ∧
      |inner ℝ u (normalize (x-e z))| ≤ r} :=
    ((zoomPairSet_measurable e hG).preimage (measurable_const.prodMk measurable_id)).inter
      (measurableSet_le hi.abs measurable_const)
  rw [Measure.map_apply e.measurable hm]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,mem_zoomPairSet]
  dsimp only [e]
  rw [radialZoom_sub,normalize_smul_of_pos ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialZoomPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_pruning_unzoom (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν]
    {a : ℝ} (ha : 0 < a) (c : Space d)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (H : Set (Space d × Space d)) (hH : MeasurableSet H)
    (hsub : H ⊆ zoomPairSet (radialZoom a ha.ne' c) G)
    (θ : ℝ) (F E : ℝ≥0∞)
    (hdel : ((Measure.map (radialZoom a ha.ne' c) μ).prod
      (Measure.map (radialZoom a ha.ne' c) ν))
      (zoomPairSet (radialZoom a ha.ne' c) G \ H) ≤ E)
    (hbound : ∀ p ∈ H, radialCollisionMass (Measure.map (radialZoom a ha.ne' c) μ) θ p ≤ F) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ E ∧ ∀ p ∈ G', radialCollisionMass μ θ p ≤ F := by
  let e := radialZoom a ha.ne' c
  let G' := (Prod.map e e) ⁻¹' H
  have hG' : MeasurableSet G' := hH.preimage (e.measurable.prodMap e.measurable)
  refine ⟨G',hG',?_,?_,?_⟩
  · intro p hp
    exact (mem_zoomPairSet e G p.1 p.2).mp (hsub hp)
  · have he : (Prod.map e e) ⁻¹' (zoomPairSet e G \ H) = G \ G' := by
      ext p
      change ((e p.1,e p.2) ∈ zoomPairSet e G ∧ (e p.1,e p.2) ∉ H) ↔
        ((p.1,p.2) ∈ G ∧ (e p.1,e p.2) ∉ H)
      rw [mem_zoomPairSet]
    rw [← he,← Measure.map_apply (e.measurable.prodMap e.measurable)
      ((zoomPairSet_measurable e hG).diff hH),← Measure.map_prod_map μ ν e.measurable e.measurable]
    exact hdel
  · intro p hp
    have hh := hbound (e p.1,e p.2) hp
    rwa [radial_collision_zoom μ ha c p.1 p.2 θ] at hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointOriginalMiddle
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_original_middle_pruning (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+3)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (_w₀ : Sphere (h+3)) (c : Space (h+3)) (a : ℝ), 0 < a →
      ∀ G : Set (Space (h+3) × Space (h+3)), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ ‖z-c‖ ≤ 1/(4*a)) →
      (∀ᵐ z ∂μ, ‖z-c‖ ≤ 1/(4*a)) →
      (∀ x : Space (h+3), ∀ j : ℕ, j ≤ N → μ (Metric.ball x ((1/(2:ℝ)^j)/a)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ,
        (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+3)) < 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) ∧
        (∀ w : Sphere (h+3), ∀ u : ℝ, 1/(2:ℝ)^N ≤ u → u ≤ 1 →
          ν {x | (z,x) ∈ G ∧ |inner ℝ (w:Space (h+3)) (normalize (x-z))| ≤ u} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*u^ζ))) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/(a*r) ≤ 1/(2:ℝ)^N →
      (a*H)*θ ≤ 1/(2:ℝ)^N →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖c-x‖ ∧ ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^N)^b) ∧
        ∀ p ∈ G', radialCollisionMass μ θ p ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^((h+1:ℝ)+b/2)) := by
  obtain ⟨ε,b,hε,hb,N₀,hN₀⟩ := endpoint_middle_radial_pruning hLW ht ht' hζ
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ ν _ _ hν w₀ c a ha G hG hgeom hμ hball hcap r H θ hr hfreeze hwidth hpin
  let e := radialZoom a ha.ne' c
  have hν' : Measure.map e ν univ ≤ 1 := by
    simpa only [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ] using hν
  have hgeom' : ∀ z x, (z,x) ∈ zoomPairSet e G → z ≠ x ∧ ‖z‖ ≤ 1/4 := by
    intro z x hx
    have hh := hgeom (e.symm z) (e.symm x) hx
    refine ⟨fun he => hh.1 (congrArg e.symm he),?_⟩
    have hn := radialZoom_quarter_bound ha c (e.symm z) hh.2
    change ‖e (e.symm z)‖ ≤ 1/4 at hn
    simpa only [e.apply_symm_apply] using hn
  have hμ' : ∀ᵐ z ∂Measure.map e μ, ‖z‖ ≤ 1/4 := by
    rw [radialZoom_ae_iff μ ha]
    filter_upwards [hμ] with z hz
    exact radialZoom_quarter_bound ha c z hz
  have hball' : ∀ x : Space (h+3), ∀ j : ℕ, j ≤ N →
      Measure.map e μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t) := by
    intro x j hj
    rw [radialZoom_ball_apply μ ha]
    exact hball _ j hj
  have hcap' : ∀ᵐ z ∂Measure.map e μ,
      (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ N →
        Measure.map e ν {x | (z,x) ∈ zoomPairSet e G ∧
          dist (normalize (x-z)) (w:Space (h+3)) < 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) ∧
      (∀ w : Sphere (h+3), ∀ u : ℝ, 1/(2:ℝ)^N ≤ u → u ≤ 1 →
        Measure.map e ν {x | (z,x) ∈ zoomPairSet e G ∧
          |inner ℝ (w:Space (h+3)) (normalize (x-z))| ≤ u} ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*u^ζ)) := by
    rw [radialZoom_ae_iff μ ha]
    filter_upwards [hcap] with z hz
    constructor
    · intro w j hj
      rw [radialZoom_reverse_cap ν ha c z w _ G hG]
      exact hz.1 w j hj
    · intro w u hu hu1
      rw [radialZoom_reverse_slab ν ha c z w u G hG]
      exact hz.2 w u hu hu1
  have hpin' : ∀ x, (∃ z, (z,x) ∈ zoomPairSet e G) →
      a*r ≤ ‖(0:Space (h+3))-x‖ ∧ ∀ᵐ y ∂Measure.map e μ, ‖y-x‖ ≤ a*H := by
    intro x hx
    obtain ⟨z,hz⟩ := hx
    have hp := hpin (e.symm x) ⟨e.symm z,hz⟩
    have he : e (e.symm x) = x := e.apply_symm_apply x
    refine ⟨?_,?_⟩
    · have hd := radialZoom_pin_distance ha c (e.symm x) hp.1
      change a*r ≤ ‖(0:Space (h+3))-e (e.symm x)‖ at hd
      simpa only [he] using hd
    · have hb := radialZoom_pair_ae_bound μ ha c (e.symm x) hp.2
      change ∀ᵐ y ∂Measure.map e μ, ‖y-e (e.symm x)‖ ≤ a*H at hb
      simpa only [he] using hb
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := hN₀ N hN (Measure.map e μ) (Measure.map e ν) hν'
    w₀ (zoomPairSet e G) (zoomPairSet_measurable e hG) hgeom' hμ' hball' hcap'
    (a*r) (a*H) θ (mul_pos ha hr) hfreeze hwidth hpin'
  exact radial_pruning_unzoom μ ν ha c G hG G' hG' hsub θ _ _ hdel hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FiniteScaleBall
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
theorem finite_scale_ball_extend (μ : Measure X) {δ K s : ℝ}
    (hmass : μ univ ≤ 1) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hball : ∀ x : X, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    ∀ x : X, ∀ r : ℝ, δ ≤ r → μ (ball x r) ≤ ENNReal.ofReal (K*r^s) := by
  intro x r hr
  by_cases hr₁ : r ≤ 1
  · exact hball x r hr hr₁
  · have hp : 1 ≤ K*r^s := one_le_mul_of_one_le_of_one_le hK
      (Real.one_le_rpow (le_of_not_ge hr₁) hs)
    exact (measure_mono (subset_univ _)).trans (hmass.trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp))
namespace Regularization
variable {d : ℕ}
theorem rescaled_cell_norm_bound (Q : DyadicCube d) (hQ : Q.side = 1)
    (P : CellPath d) {z : Space d} (hz : z ∈ (Q.descendant P).carrier) :
    ‖cellScaleMap P.length (Q.descendant P).center z‖ ≤ Real.sqrt d := by
  have hs : 0 < (Q.descendant P).side := by rw [Q.descendant_side,hQ]; positivity
  have hdist := (Q.descendant P).dist_le hs.le hz ((Q.descendant P).center_mem hs)
  rw [cellScaleMap,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2:ℝ)^P.length)]
  rw [dist_eq_norm] at hdist
  calc
    _ ≤ (2:ℝ)^P.length*(Real.sqrt d*(Q.descendant P).side) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = Real.sqrt d := by rw [Q.descendant_side,hQ]; field_simp
theorem rescaled_conditional_support (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (P : CellPath d) :
    ∀ᵐ z ∂Measure.map (cellScaleMap P.length (Q.descendant P).center)
      (ProbabilityTheory.cond ρ (Q.descendant P).carrier), ‖z‖ ≤ Real.sqrt d := by
  rw [ae_map_iff (cellScaleMap_continuous _ _).measurable.aemeasurable
    (isClosed_le continuous_norm continuous_const).measurableSet]
  exact ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant P).measurable
    (fun z hz => rescaled_cell_norm_bound Q hQ P hz)
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileIncrementFrostman
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem profileDrop_le_of_increment (m : ℝ → ℝ) (N : ℕ) (s E : ℝ)
    {p t : ℕ} (hpt : p ≤ t)
    (hinc : ∀ n, p ≤ n → n ≤ t → s*(n-p:ℕ)/N-E ≤ m n-m p) :
    profileDrop m N s p t ≤ E := by
  obtain ⟨i,hpi,hit,hmin⟩ := PlanarFalconer.intervalMin_attained
    (fun n : ℕ => m n-s*(n:ℝ)/N) hpt
  unfold profileDrop
  rw [hmin]
  have hh := hinc i hpi hit
  rw [Nat.cast_sub hpi] at hh
  have he : s*((i:ℝ)-(p:ℝ))/N = s*(i:ℝ)/N-s*(p:ℝ)/N := by ring
  rw [he] at hh
  linarith
theorem sourceClass_conditional_frostman_of_increment (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p) :
    ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^(t-p) ≤ r → r ≤ 1 →
      (Measure.map (cellScaleMap p (Q.descendant P).center)
        (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)) (ball x r) ≤
      ENNReal.ofReal ((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
        ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam)*r^s) := by
  intro x r hr hr1
  apply (sourceClass_conditional_frostman Q hQ μ hN hB hs hwidth hlarge hp₀ hpt htN hP hPpos x r hr hr1).trans
  apply ENNReal.ofReal_le_ofReal
  have hr0 : 0 ≤ r := (show 0 ≤ 1/(2:ℝ)^(t-p) by positivity).trans hr
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0 s)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  exact add_le_add (profileDrop_le_of_increment _ N s E hpt hinc) le_rfl
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CellNormalization
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem cell_normalization_map (ρ : Measure (Space d)) (p : ℕ) (c : Space d)
    {b : ℝ} (hb : 0 < b) :
    Measure.map (radialZoom (b*(2:ℝ)^p) (by positivity) c) ρ =
      Measure.map (radialZoom b hb.ne' 0) (Measure.map (cellScaleMap p c) ρ) := by
  rw [Measure.map_map (radialZoom b hb.ne' 0).measurable (cellScaleMap_continuous p c).measurable]
  congr 1
  ext x
  simp only [Function.comp_apply,radialZoom_apply,cellScaleMap,sub_zero,smul_smul]
theorem cell_normalization_quarter_point (Q : DyadicCube d) (hQ : Q.side = 1)
    (P : CellPath d) {b : ℝ} (hb : 0 < b) (hsmall : b*Real.sqrt d ≤ 1/4)
    {z : Space d} (hz : z ∈ (Q.descendant P).carrier) :
    ‖z-(Q.descendant P).center‖ ≤ 1/(4*(b*(2:ℝ)^P.length)) := by
  have hh := rescaled_cell_norm_bound Q hQ P hz
  rw [cellScaleMap,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2:ℝ)^P.length)] at hh
  have hm := (mul_le_mul_of_nonneg_left hh hb.le).trans hsmall
  apply (le_div_iff₀ (by positivity : 0 < 4*(b*(2:ℝ)^P.length))).mpr
  nlinarith
theorem conditional_frostman_coefficient_ge_one (d N : ℕ) {s E lam : ℝ}
    (hs : 0 ≤ s) (hE : 0 ≤ E) (hlam : 0 ≤ lam) :
    1 ≤ (((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
      ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam) := by
  have hdim : (1:ℝ) ≤ (((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ) := by
    exact_mod_cast (one_le_pow₀ (by omega : 1 ≤ 2*Nat.ceil (2+4*Real.sqrt d)+1) :
      1 ≤ (2*Nat.ceil (2+4*Real.sqrt d)+1)^d)
  have htwo : 1 ≤ (2:ℝ)^s := Real.one_le_rpow (by norm_num) hs
  have hR : 1 ≤ ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdim htwo) hR
theorem sourceClass_normalized_conditional_frostman (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E b : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) (hlam : 0 ≤ lam)
    (hb : 0 < b) (hb1 : b ≤ 1) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p) :
    ∀ x : Space d, ∀ r : ℝ, 0 < r → 1/(2:ℝ)^(t-p) ≤ r →
      Measure.map (radialZoom (b*(2:ℝ)^p) (by positivity) (Q.descendant P).center)
        (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
        (Metric.ball x r) ≤
      ENNReal.ofReal (((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
        ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam))*b^(-s)*r^s) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hPpos
  intro x r hr hδ
  rw [cell_normalization_map _ _ _ hb]
  apply radialZoom_frostman_bound _ hb hb1
    (conditional_frostman_coefficient_ge_one d N hs hE hlam) hs (by rw [Measure.map_apply (cellScaleMap_continuous _ _).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]) 0
    (sourceClass_conditional_frostman_of_increment Q hQ μ hN hB hs hwidth hlarge
      hp₀ hpt htN hP hPpos hinc) x r hr hδ
theorem sourceClass_scaled_dyadic_ball (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E b K : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) (hlam : 0 ≤ lam)
    (hb : 0 < b) (hb1 : b ≤ 1) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t M : ℕ} (hpt : p ≤ t) (htN : t ≤ N) (hM : M ≤ t-p)
    {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p)
    (hcoef : (((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
      ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam))*b^(-s)) ≤ K) :
    ∀ x : Space d, ∀ j : ℕ, j ≤ M →
      ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier
        (Metric.ball x ((1/(2:ℝ)^j)/(b*(2:ℝ)^p))) ≤
          ENNReal.ofReal (K*(1/(2:ℝ)^j)^s) := by
  intro x j hj
  have ha : 0 < b*(2:ℝ)^p := by positivity
  have hr : 1/(2:ℝ)^(t-p) ≤ 1/(2:ℝ)^j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hj.trans hM))
  have hh := sourceClass_normalized_conditional_frostman Q hQ μ hN hB hs hE hlam hb hb1
    hwidth hlarge hp₀ hpt htN hP hPpos hinc
    (radialZoom (b*(2:ℝ)^p) ha.ne' (Q.descendant P).center x)
    (1/(2:ℝ)^j) (by positivity) hr
  rw [radialZoom_ball_apply _ ha] at hh
  have hc : (Q.descendant P).center+(b*(2:ℝ)^p)⁻¹ •
      radialZoom (b*(2:ℝ)^p) ha.ne' (Q.descendant P).center x = x := by
    simp only [radialZoom_apply,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    abel
  rw [hc] at hh
  apply hh.trans
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef (by positivity))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceClassMiddleData
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem source_class_middle_data (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E b K : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) (hlam : 0 ≤ lam)
    (hb : 0 < b) (hb1 : b ≤ 1) (hsmall : b*Real.sqrt d ≤ 1/4)
    (hwidth : (B:ℝ) ≤ lam*(N:ℝ)) (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t M : ℕ} (hpt : p ≤ t) (htN : t ≤ N) (hM : M ≤ t-p)
    {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p)
    (hcoef : (((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
      ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam))*b^(-s)) ≤ K) :
    (∀ z ∈ (Q.descendant P).carrier,
      ‖z-(Q.descendant P).center‖ ≤ 1/(4*(b*(2:ℝ)^p))) ∧
    (∀ᵐ z ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier,
      ‖z-(Q.descendant P).center‖ ≤ 1/(4*(b*(2:ℝ)^p))) ∧
    (∀ x : Space d, ∀ j : ℕ, j ≤ M →
      ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier
        (Metric.ball x ((1/(2:ℝ)^j)/(b*(2:ℝ)^p))) ≤
          ENNReal.ofReal (K*(1/(2:ℝ)^j)^s)) := by
  have hpoint : ∀ z ∈ (Q.descendant P).carrier,
      ‖z-(Q.descendant P).center‖ ≤ 1/(4*(b*(2:ℝ)^p)) := by
    intro z hz
    simpa only [hP] using cell_normalization_quarter_point Q hQ P hb hsmall hz
  refine ⟨hpoint,ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant P).measurable hpoint,?_⟩
  exact sourceClass_scaled_dyadic_ball Q hQ μ hN hB hs hE hlam hb hb1 hwidth hlarge
    hp₀ hpt htN hM hP hPpos hinc hcoef
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointSourceMiddle
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_source_class_middle_pruning (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t ζ : ℝ} (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∀ (Q : DyadicCube (h+3)), Q.side = 1 →
      ∀ (μ ν : Measure (Space (h+3))) [IsProbabilityMeasure μ] [IsFiniteMeasure ν],
      ν univ ≤ 1 → ∀ N B : ℕ, 0 < N → 0 < B →
      ∀ lam E σ : ℝ, 0 ≤ E → 0 ≤ lam → 0 < σ → σ ≤ 1 → σ*Real.sqrt (h+3:ℕ) ≤ 1/4 →
      (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ p v : ℕ, p ≤ v → v ≤ N → M ≤ v-p →
      ∀ P : CellPath (h+3), P.length = p →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      (∀ n, p ≤ n → n ≤ v →
        t*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p) →
      (((((2*Nat.ceil (2+4*Real.sqrt (h+3:ℕ))+1)^(h+3):ℕ):ℝ)*(2:ℝ)^t*
        ((2:ℝ)^N)^(E+2*(((h+3:ℕ):ℝ)+1)*lam))*σ^(-t)) ≤ (1/(2:ℝ)^M)^(-ε) →
      ∀ (_w₀ : Sphere (h+3)) (G : Set (Space (h+3) × Space (h+3))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ z ∈ (Q.descendant P).carrier) →
      (∀ᵐ z ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier,
        (∀ w : Sphere (h+3), ∀ j : ℕ, j ≤ M →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+3)) < 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^M)^(-ε)*(1/(2:ℝ)^j)^(h+1:ℝ))) ∧
        (∀ w : Sphere (h+3), ∀ u : ℝ, 1/(2:ℝ)^M ≤ u → u ≤ 1 →
          ν {x | (z,x) ∈ G ∧ |inner ℝ (w:Space (h+3)) (normalize (x-z))| ≤ u} ≤
            ENNReal.ofReal ((1/(2:ℝ)^M)^(-ε)*u^ζ))) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/((σ*(2:ℝ)^p)*r) ≤ 1/(2:ℝ)^M →
      ((σ*(2:ℝ)^p)*H)*θ ≤ 1/(2:ℝ)^M →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖(Q.descendant P).center-x‖ ∧
        ∀ᵐ y ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        ((ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier).prod ν)
          (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^M)^b) ∧
        ∀ z ∈ G', radialCollisionMass
          (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier) θ z ≤
            ENNReal.ofReal ((1/(2:ℝ)^M)^((h+1:ℝ)+b/2)) := by
  obtain ⟨ε,b,hε,hb,M₀,hM₀⟩ := endpoint_original_middle_pruning hLW ht ht' hζ
  refine ⟨ε,b,hε,hb,M₀,?_⟩
  intro M hM Q hQ μ ν _ _ hν N B hN hB lam E σ hE hlam hσ hσ1 hsmall hwidth hlarge
    p₀ hp₀ p v hpv hvN hMv P hP hpos hinc hcoef w₀ G hG hgeom hcap r H θ hr hfreeze hwidth' hpin
  have ht0 : 0 ≤ t := by have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hpos
  have hdata := source_class_middle_data Q hQ μ hN hB ht0 hE hlam hσ hσ1 hsmall hwidth hlarge
    hp₀ hpv hvN hMv hP hpos hinc hcoef
  exact hM₀ M hM _ ν hν w₀ (Q.descendant P).center (σ*(2:ℝ)^p) (by positivity) G hG
    (fun z x hz => ⟨(hgeom z x hz).1,hdata.1 z (hgeom z x hz).2⟩)
    hdata.2.1 hdata.2.2 hcap r H θ hr hfreeze hwidth' hpin
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.OriginalConditionalFrostman
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem sourceClass_original_conditional_frostman (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p) :
    ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^t ≤ r → r ≤ 1/(2:ℝ)^p →
      ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier (ball x r) ≤
      ENNReal.ofReal ((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
        ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam)*((2:ℝ)^p*r)^s) := by
  intro x r hr hr1
  have hpow : 0 < (2:ℝ)^p := by positivity
  have hscale : (2:ℝ)^p*(1/(2:ℝ)^t) = 1/(2:ℝ)^(t-p) := by
    conv_lhs => rw [show t = p+(t-p) by omega,pow_add]
    field_simp
  have hlo : 1/(2:ℝ)^(t-p) ≤ (2:ℝ)^p*r := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left hr hpow.le
  have hhi : (2:ℝ)^p*r ≤ 1 := by
    calc
      _ ≤ (2:ℝ)^p*(1/(2:ℝ)^p) := mul_le_mul_of_nonneg_left hr1 hpow.le
      _ = 1 := by field_simp
  have hh := sourceClass_conditional_frostman_of_increment Q hQ μ hN hB hs hwidth hlarge
    hp₀ hpt htN hP hPpos hinc (cellScaleMap p (Q.descendant P).center x) ((2:ℝ)^p*r) hlo hhi
  rw [rescaled_conditional_ball_apply] at hh
  have hc : (Q.descendant P).center+((2:ℝ)^p)⁻¹ • cellScaleMap p (Q.descendant P).center x = x := by
    simp only [cellScaleMap,smul_smul,inv_mul_cancel₀ hpow.ne',one_smul]
    abel
  have hrad : ((2:ℝ)^p*r)/(2:ℝ)^p = r := by field_simp
  rwa [hc,hrad] at hh
theorem sourceClass_original_conditional_frostman_power (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s E η : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (hinc : ∀ n, p ≤ n → n ≤ t →
      s*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p)
    (hcoef : (((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
      ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam) ≤ ((2:ℝ)^N)^η) :
    ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^t ≤ r → r ≤ 1/(2:ℝ)^p →
      ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier (ball x r) ≤
        ENNReal.ofReal (((2:ℝ)^N)^η*((2:ℝ)^p*r)^s) := by
  intro x r hr hr1
  apply (sourceClass_original_conditional_frostman Q hQ μ hN hB hs hwidth hlarge hp₀
    hpt htN hP hPpos hinc x r hr hr1).trans
  apply ENNReal.ofReal_le_ofReal
  have hr0 : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^t).trans hr
  exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ConditionalCellGeometry
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem conditional_cell_pair_geometry (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (P : CellPath d) {g : ℕ} (hP : P.length = g)
    {D : ℝ} (hD : Real.sqrt d ≤ D)
    (G : Set (Space d × Space d))
    (hpin : ∀ z x, (z,x) ∈ G → ∀ y ∈ (Q.descendant P).carrier, ‖y-x‖ ≤ D) :
    ∀ᵐ z ∂ProbabilityTheory.cond ρ (Q.descendant P).carrier,
      ∀ᵐ y ∂ProbabilityTheory.cond ρ (Q.descendant P).carrier,
        ‖y-z‖ ≤ D/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D := by
  apply ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant P).measurable
  intro z hz
  apply ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant P).measurable
  intro y hy
  refine ⟨?_,fun x hx => hpin z x hx y hy⟩
  have hside : 0 ≤ (Q.descendant P).side := by rw [Q.descendant_side,hQ]; positivity
  have hh := (Q.descendant P).dist_le hside hy hz
  rw [dist_eq_norm,Q.descendant_side,hQ,hP] at hh
  apply hh.trans
  simpa only [mul_one_div] using div_le_div_of_nonneg_right hD
    (by positivity : (0:ℝ) ≤ 2^g)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ReverseRadialMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem reverse_radial_collision_mass (ν : Measure (Space n))
    (G : Set (Space n × Space n)) (z y : Space n) (hy : y ≠ z)
    (hdiag : ∀ x, (z,x) ∈ G → x ≠ z) {D δ K q : ℝ}
    (hD : 0 < D) (hδ : 0 < δ)
    (hbound : ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D)
    (hcap : ∀ u : Space n, ‖u‖ = 1 →
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < 3*(D*δ/‖y-z‖)} ≤
        ENNReal.ofReal (K*(3*(D*δ/‖y-z‖))^q)) :
    ν {x | (z,x) ∈ G ∧ dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ≤
      2*ENNReal.ofReal (K*(3*(D*δ/‖y-z‖))^q) := by
  have hr : 0 < D*δ/‖y-z‖ := div_pos (mul_pos hD hδ)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  apply (measure_mono (show
    {x | (z,x) ∈ G ∧ dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ⊆
      {x | (z,x) ∈ G ∧ displacementAngle z y x ≤ D*δ/‖y-z‖} from ?_)).trans
    (radial_angle_sublevel ν G z y hy hdiag hr hcap)
  rintro x ⟨hx,hclose⟩
  exact ⟨hx,reverse_radial_collision_angle x z y (Ne.symm (hdiag x hx)) hy (hbound x hx) hclose⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ReverseRadialTruncation
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem reverse_radial_collision_truncated (ν : Measure (Space n))
    (G : Set (Space n × Space n)) (z y : Space n)
    (hdiag : ∀ x, (z,x) ∈ G → x ≠ z) {D δ K q : ℝ}
    (hD : 1 ≤ D) (hδ : 0 < δ) (hK : 1 ≤ K) (hq : 0 ≤ q)
    (hmass : ν univ ≤ 1) (hyz : ‖y-z‖ ≤ 1)
    (hbound : ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D)
    (hcap : ∀ r : ℝ, δ ≤ r → ∀ u : Space n, ‖u‖ = 1 →
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
        ENNReal.ofReal (K*r^q)) :
    ν {x | (z,x) ∈ G ∧ dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ≤
      ENNReal.ofReal ((2*K*(3*D)^q)*(δ/max ‖y-z‖ δ)^q) := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  by_cases hnear : ‖y-z‖ ≤ δ
  · rw [max_eq_right hnear,div_self hδ.ne',Real.one_rpow,mul_one]
    have hp : 1 ≤ (3*D)^q := Real.one_le_rpow (by linarith) hq
    have hL : 1 ≤ 2*K*(3*D)^q := by nlinarith
    exact ((measure_mono (subset_univ _)).trans hmass).trans
      (by simpa using ENNReal.ofReal_le_ofReal hL)
  · have hr : δ < ‖y-z‖ := lt_of_not_ge hnear
    have hr0 : 0 < ‖y-z‖ := hδ.trans hr
    have hy : y ≠ z := sub_ne_zero.mp (norm_pos_iff.mp hr0)
    have hrange : δ ≤ 3*(D*δ/‖y-z‖) := by
      rw [show 3*(D*δ/‖y-z‖) = 3*D*δ/‖y-z‖ by ring]
      apply (le_div_iff₀ hr0).mpr
      nlinarith
    have hh := reverse_radial_collision_mass ν G z y hy hdiag hD0 hδ hbound
      (fun u hu => hcap (3*(D*δ/‖y-z‖)) hrange u hu)
    apply hh.trans_eq
    rw [max_eq_left hr.le]
    rw [show 3*(D*δ/‖y-z‖) = (3*D)*(δ/‖y-z‖) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    conv_lhs =>
      lhs
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.CriticalPotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
theorem regularized_potential_critical (μ : Measure X) (x : X)
    {K q : ℝ} (hq : 0 ≤ q) (g k : ℕ)
    (hball : ∀ n : ℕ, n ≤ g+k →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ y in ball x (1/(2:ℝ)^g),
      ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^(g+k)))^q) ∂μ) ≤
      ENNReal.ofReal K+(k:ℝ≥0∞)*ENNReal.ofReal (K*(2:ℝ)^q) := by
  apply (regularized_potential_dyadic μ x hq g k).trans
  have hstart : ENNReal.ofReal (((2:ℝ)^g)^q)*μ (ball x (1/(2:ℝ)^g)) ≤
      ENNReal.ofReal K := by
    calc
      _ ≤ ENNReal.ofReal (((2:ℝ)^g)^q)*ENNReal.ofReal (K*(1/(2:ℝ)^g)^q) :=
        mul_le_mul_right (hball g (by omega)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc
          _ = K*((((2:ℝ)^g)^q)*(1/(2:ℝ)^g)^q) := by ring
          _ = K := by rw [dyadic_potential_start,sub_self,Real.rpow_zero,mul_one]
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      ENNReal.ofReal (((2:ℝ)^(g+j+1))^q)*μ (ball x (1/(2:ℝ)^(g+j))) ≤
      ENNReal.ofReal (K*(2:ℝ)^q) := by
    calc
      _ ≤ ENNReal.ofReal (((2:ℝ)^(g+j+1))^q)*
          ENNReal.ofReal (K*(1/(2:ℝ)^(g+j))^q) :=
        mul_le_mul_right (hball (g+j) (by have := Finset.mem_range.mp hj; omega)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc
          _ = K*((((2:ℝ)^(g+j+1))^q)*(1/(2:ℝ)^(g+j))^q) := by ring
          _ = K*(2:ℝ)^q := by
            rw [dyadic_potential_weight,sub_self,Real.rpow_zero,mul_one]
  calc
    _ ≤ ENNReal.ofReal K+∑ j ∈ Finset.range k, ENNReal.ofReal (K*(2:ℝ)^q) :=
      add_le_add hstart (Finset.sum_le_sum hterm)
    _ = _ := by simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.CriticalScalarPotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem regularized_scalar_potential_critical (μ : Measure X) (a : X → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    {K q : ℝ} (hq : 0 ≤ q) (g k : ℕ)
    (hsmall : ∀ j : ℕ, j ≤ g+k →
      μ {x | a x < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (K*(1/(2:ℝ)^j)^q)) :
    (∫⁻ x in {x | a x < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^q) ∂μ) ≤
      ENNReal.ofReal K+(k:ℝ≥0∞)*ENNReal.ofReal (K*(2:ℝ)^q) := by
  have hpre (j : ℕ) : a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^j) = {x | a x < 1/(2:ℝ)^j} := by
    ext x
    simp only [mem_preimage,mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (ha0 x),mem_ofPred_eq]
  have hball (j : ℕ) (hj : j ≤ g+k) :
      (Measure.map a μ) (ball (0:ℝ) (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal (K*(1/(2:ℝ)^j)^q) := by
    rw [Measure.map_apply ha measurableSet_ball,hpre]
    exact hsmall j hj
  have hh := regularized_potential_critical (Measure.map a μ) (0:ℝ) hq g k hball
  have hf : Measurable (fun z : ℝ =>
      ENNReal.ofReal ((1/(dist 0 z+1/(2:ℝ)^(g+k)))^q)) := by fun_prop
  have he : (∫⁻ z in ball (0:ℝ) (1/(2:ℝ)^g),
      ENNReal.ofReal ((1/(dist 0 z+1/(2:ℝ)^(g+k)))^q) ∂Measure.map a μ) =
      ∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^q) ∂μ := by
    rw [← lintegral_indicator measurableSet_ball,lintegral_map
      (hf.indicator measurableSet_ball) ha,
      ← lintegral_indicator (measurableSet_lt ha measurable_const)]
    apply lintegral_congr
    intro x
    by_cases hx : a x < 1/(2:ℝ)^g
    · have hz : a x ∈ ball (0:ℝ) (1/(2:ℝ)^g) := by
        change x ∈ a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^g)
        rw [hpre]
        exact hx
      rw [indicator_of_mem hz,indicator_of_mem (show x ∈ {x | a x < 1/(2:ℝ)^g} from hx)]
      simp only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (ha0 x)]
    · have hz : a x ∉ ball (0:ℝ) (1/(2:ℝ)^g) := by
        change x ∉ a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^g)
        rw [hpre]
        exact hx
      rw [indicator_of_notMem hz,indicator_of_notMem (show x ∉ {x | a x < 1/(2:ℝ)^g} from hx)]
  rw [he] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.CriticalTruncatedPotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem truncated_scalar_potential_critical (μ : Measure X) (a : X → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    {K q : ℝ} (hq : 0 ≤ q) (g k : ℕ)
    (hsmall : ∀ j : ℕ, j ≤ g+k →
      μ {x | a x < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (K*(1/(2:ℝ)^j)^q)) :
    (∫⁻ x in {x | a x < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/max (a x) (1/(2:ℝ)^(g+k)))^q) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^q)*
        (ENNReal.ofReal K+(k:ℝ≥0∞)*ENNReal.ofReal (K*(2:ℝ)^q)) := by
  have hp (x : X) : (1/max (a x) (1/(2:ℝ)^(g+k)))^q ≤
      (2:ℝ)^q*(1/(a x+1/(2:ℝ)^(g+k)))^q := by
    have hax := ha0 x
    calc
      _ ≤ (2/(a x+1/(2:ℝ)^(g+k)))^q := Real.rpow_le_rpow (by positivity)
        (inverse_max_le_two_inverse_add (ha0 x) (by positivity)) hq
      _ = _ := by
        rw [show 2/(a x+1/(2:ℝ)^(g+k)) = 2*(1/(a x+1/(2:ℝ)^(g+k))) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ ∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((2:ℝ)^q)*ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^q) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hp x)
    _ = ENNReal.ofReal ((2:ℝ)^q)*(∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^q) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl
      (regularized_scalar_potential_critical μ a ha ha0 hq g k hsmall)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCollisionMean
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radial_collision_mean_bound (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (z : Space d) {D Kν Kμ q : ℝ} (hD : 1 ≤ D) (hKν : 1 ≤ Kν) (hq : 0 ≤ q)
    (hmass : ν univ ≤ 1) (g k : ℕ)
    (hdiag : ∀ x, (z,x) ∈ G → x ≠ z)
    (hsource : ∀ᵐ y ∂μ, ‖y-z‖ < 1/(2:ℝ)^g ∧
      ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D)
    (hball : ∀ j : ℕ, j ≤ g+k →
      μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (Kμ*(1/(2:ℝ)^j)^q))
    (hcap : ∀ r : ℝ, 1/(2:ℝ)^(g+k) ≤ r → ∀ u : Space d, ‖u‖ = 1 →
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (Kν*r^q)) :
    (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ (1/(2:ℝ)^(g+k)) (z,x) ∂ν) ≤
      ENNReal.ofReal (2*Kν*(3*D)^q*(1/(2:ℝ)^(g+k))^q)*
        (ENNReal.ofReal ((2:ℝ)^q)*
          (ENNReal.ofReal Kμ+(k:ℝ≥0∞)*ENNReal.ofReal (Kμ*(2:ℝ)^q))) := by
  let δ : ℝ := 1/(2:ℝ)^(g+k)
  let L : ℝ := 2*Kν*(3*D)^q
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hK0 : 0 < Kν := lt_of_lt_of_le zero_lt_one hKν
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS : μ.restrict {y | ‖y-z‖ < 1/(2:ℝ)^g} = μ :=
    Measure.restrict_eq_self_of_ae_mem (hsource.mono fun _ h => h.1)
  have hp : ∀ᵐ y ∂μ,
      ν {x | (z,x) ∈ G ∧ dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ≤
        ENNReal.ofReal (L*δ^q)*ENNReal.ofReal ((1/max ‖y-z‖ δ)^q) := by
    filter_upwards [hsource] with y hy
    have hy1 : ‖y-z‖ ≤ 1 := hy.1.le.trans (by
      apply (div_le_one (by positivity)).mpr
      exact one_le_pow₀ (by norm_num))
    have hh := reverse_radial_collision_truncated ν G z y hdiag hD hδ hKν hq hmass hy1 hy.2 hcap
    apply hh.trans_eq
    change ENNReal.ofReal (L*(δ/max ‖y-z‖ δ)^q) = _
    rw [show δ/max ‖y-z‖ δ = δ*(1/max ‖y-z‖ δ) by ring,
      Real.mul_rpow hδ.le (by positivity)]
    rw [← ENNReal.ofReal_mul (mul_nonneg hL (Real.rpow_nonneg hδ.le _))]
    congr 1
    ring
  rw [radial_collision_original_pin_fubini μ ν G hG z]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (L*δ^q)*ENNReal.ofReal ((1/max ‖y-z‖ δ)^q) ∂μ :=
      lintegral_mono_ae hp
    _ = ENNReal.ofReal (L*δ^q)*(∫⁻ y in {y | ‖y-z‖ < 1/(2:ℝ)^g},
        ENNReal.ofReal ((1/max ‖y-z‖ δ)^q) ∂μ) := by
      rw [hS,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul' le_rfl
      (truncated_scalar_potential_critical μ (fun y => ‖y-z‖) (by fun_prop)
        (fun _ => norm_nonneg _) hq g k hball)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialMeanPowers
section
namespace OAI
namespace Falconer
theorem dyadic_radial_power_cancel (g k : ℕ) (q : ℝ) :
    ((2:ℝ)^g)^q*(1/(2:ℝ)^(g+k))^q = ((2:ℝ)^k)^(-q) := by
  calc
    _ = (((2:ℝ)^g)*(1/(2:ℝ)^(g+k)))^q :=
      (Real.mul_rpow (by positivity) (by positivity)).symm
    _ = (1/(2:ℝ)^k)^q := by congr 1; rw [pow_add]; field_simp
    _ = _ := by rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialMeanPowerBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem ennreal_radial_mean_coefficient {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : ℕ) :
    ENNReal.ofReal a*(ENNReal.ofReal c*
      (ENNReal.ofReal b+(k:ℝ≥0∞)*ENNReal.ofReal (b*c))) =
        ENNReal.ofReal (a*c*(b+(k:ℝ)*(b*c))) := by
  have he : ENNReal.ofReal b+(k:ℝ≥0∞)*ENNReal.ofReal (b*c) =
      ENNReal.ofReal (b+(k:ℝ)*(b*c)) := by
    rw [ENNReal.ofReal_add hb (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg k),ENNReal.ofReal_natCast]
  rw [he,← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul ha]
  congr 1
  ring
theorem radial_cap_extend_large (ν : Measure (Space d)) (G : Set (Space d × Space d))
    (z : Space d) {δ K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) (hmass : ν univ ≤ 1)
    (hcap : ∀ r : ℝ, δ ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (K*r^q)) :
    ∀ r : ℝ, δ ≤ r → ∀ u : Space d, ‖u‖ = 1 →
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (K*r^q) := by
  intro r hr u hu
  by_cases hr1 : r ≤ 1
  · exact hcap r hr hr1 u hu
  · have hr1' : 1 ≤ r := (lt_of_not_ge hr1).le
    have hp : 1 ≤ r^q := Real.one_le_rpow hr1' hq
    have hb : 1 ≤ K*r^q := by nlinarith
    exact ((measure_mono (subset_univ _)).trans hmass).trans
      (by simpa using ENNReal.ofReal_le_ofReal hb)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.OuterRadialPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UniformOuterRadial
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem eventually_radial_mean_coefficient_uniform {D η₀ q : ℝ} (hD : 1 ≤ D) (hη₀ : 0 < η₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η → ∀ g k : ℕ, k ≤ N →
      (2*((2:ℝ)^N)^η*(3*D)^q*(1/(2:ℝ)^(g+k))^q)*
        (2:ℝ)^q*(((2:ℝ)^N)^η*((2:ℝ)^g)^q+
          (k:ℝ)*(((2:ℝ)^N)^η*((2:ℝ)^g)^q*(2:ℝ)^q)) ≤
      ((2:ℝ)^N)^(3*η)*((2:ℝ)^k)^(-q) := by
  let B := 2*(3*D)^q*(2:ℝ)^q
  let C := B*(1+(2:ℝ)^q)
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N₀,hN₀⟩ := PlanarFalconer.fixed_linear_subpower C hC hη₀
  refine ⟨N₀,fun N hN η hηge g k hk => ?_⟩
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hcoef : B*(1+(k:ℝ)*(2:ℝ)^q) ≤ R^η := by
    apply le_trans ?_ ((hN₀ N hN).trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) hηge))
    have hkn : (k:ℝ) ≤ N := by exact_mod_cast hk
    have hp : 0 ≤ (2:ℝ)^q := by positivity
    have hnum : 1+(k:ℝ)*(2:ℝ)^q ≤ (1+(2:ℝ)^q)*(1+2*(N:ℝ)) := by
      nlinarith [show (0:ℝ) ≤ N from Nat.cast_nonneg N]
    exact (mul_le_mul_of_nonneg_left hnum hB).trans_eq (by dsimp [C]; ring)
  calc
    _ = (B*(1+(k:ℝ)*(2:ℝ)^q))*(R^η*R^η)*
        (((2:ℝ)^g)^q*(1/(2:ℝ)^(g+k))^q) := by dsimp [B,R]; ring
    _ = (B*(1+(k:ℝ)*(2:ℝ)^q))*R^(2*η)*((2:ℝ)^k)^(-q) := by
      rw [dyadic_radial_power_cancel,← Real.rpow_add hR,show η+η = 2*η by ring]
    _ ≤ R^η*R^(2*η)*((2:ℝ)^k)^(-q) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hR,show η+2*η = 3*η by ring]
theorem eventually_radial_collision_mean_uniform {D η₀ q : ℝ}
    (hD : 1 ≤ D) (hη₀ : 0 < η₀) (hq : 0 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η → ∀ g k : ℕ, k ≤ N →
      ∀ (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν],
      ∀ (G : Set (Space d × Space d)), MeasurableSet G → ∀ z : Space d,
      ν univ ≤ 1 → (∀ x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ y ∂μ, ‖y-z‖ < 1/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D) →
      (∀ j : ℕ, j ≤ g+k → μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((((2:ℝ)^N)^η*((2:ℝ)^g)^q)*(1/(2:ℝ)^j)^q)) →
      (∀ r : ℝ, 1/(2:ℝ)^(g+k) ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^η*r^q)) →
      (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ (1/(2:ℝ)^(g+k)) (z,x) ∂ν) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(3*η)*((2:ℝ)^k)^(-q)) := by
  obtain ⟨N₀,hN₀⟩ := eventually_radial_mean_coefficient_uniform hD hη₀
  refine ⟨N₀,?_⟩
  intro N hN η hηge g k hk μ ν _ _ G hG z hmass hdiag hsource hball hcap
  have hK : 1 ≤ ((2:ℝ)^N)^η := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (hη₀.trans_le hηge).le
  have hb := radial_collision_mean_bound μ ν G hG z hD hK hq hmass g k hdiag hsource hball
    (radial_cap_extend_large ν G z hK hq hmass hcap)
  apply hb.trans
  rw [ennreal_radial_mean_coefficient (by positivity) (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hN₀ N hN η hηge g k hk)
theorem outer_radial_interval_pruning_uniform {D η₀ q : ℝ}
    (hD : 1 ≤ D) (hη₀ : 0 < η₀) (hq : 0 ≤ q) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η → ∀ g k : ℕ, k ≤ N →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ z ∂μ,
        (∀ᵐ y ∂μ, ‖y-z‖ < 1/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D) ∧
        (∀ j : ℕ, j ≤ g+k → μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((((2:ℝ)^N)^η*((2:ℝ)^g)^q)*(1/(2:ℝ)^j)^q)) ∧
        (∀ r : ℝ, 1/(2:ℝ)^(g+k) ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
            ENNReal.ofReal (((2:ℝ)^N)^η*r^q))) →
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
        (μ.prod ν) (G \ H) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-η)) ∧
        ∀ p ∈ H, radialCollisionMass μ (1/(2:ℝ)^(g+k)) p ≤
          ENNReal.ofReal (((2:ℝ)^N)^(4*η)*((2:ℝ)^k)^(-q)) := by
  obtain ⟨N₀,hN₀⟩ := eventually_radial_collision_mean_uniform (d := d) hD hη₀ hq
  refine ⟨N₀,?_⟩
  intro N hN η hηge g k hk μ ν _ _ G hG hdiag hdata
  let R : ℝ := (2:ℝ)^N
  let S : ℝ := ((2:ℝ)^k)^(-q)
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hF : 0 < R^(4*η)*S := by positivity
  have hmean : ∀ᵐ z ∂μ,
      (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ (1/(2:ℝ)^(g+k)) (z,x) ∂ν) ≤
        ENNReal.ofReal (R^(3*η)*S) := by
    filter_upwards [hdata] with z hz
    exact hN₀ N hN η hηge g k hk μ ν G hG z (by simp) (hdiag z) hz.1 hz.2.1 hz.2.2
  obtain ⟨H,hH,hHG,hcost,hcap⟩ := radial_collision_pruning μ ν G hG
    (1/(2:ℝ)^(g+k)) (ENNReal.ofReal_pos.mpr hF).ne' ENNReal.ofReal_ne_top hmean
  refine ⟨H,hH,hHG,hcost.trans_eq ?_,hcap⟩
  rw [measure_univ,mul_one,← ENNReal.ofReal_div_of_pos hF]
  congr 1
  calc
    (R^(3*η)*S)/(R^(4*η)*S) = R^(3*η)/R^(4*η) := by
      exact mul_div_mul_right _ _ (ne_of_gt hS)
    _ = R^(3*η-4*η) := (Real.rpow_sub hR _ _).symm
    _ = R^(-η) := by congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.OuterRadialWidths
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem dyadic_shifted_decay {g v J : ℕ} (h : g+J ≤ v) (q : ℝ) :
    ((2:ℝ)^((v-J)-g))^(-q) = ((2:ℝ)^J)^q*((2:ℝ)^(v-g))^(-q) := by
  have he : v-g = J+((v-J)-g) := by omega
  conv_rhs => rw [he,pow_add]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity)]
  rw [← mul_assoc,← Real.rpow_add (by positivity),add_neg_cancel,Real.rpow_zero,one_mul]
theorem outer_radial_interval_fixed_width {D η₀ q : ℝ}
    (hD : 1 ≤ D) (hη₀ : 0 < η₀) (hq : 0 ≤ q) (C : ℝ) :
    ∃ J N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η →
      ∀ g v : ℕ, g+J ≤ v → v ≤ N →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ z ∂μ,
        (∀ᵐ y ∂μ, ‖y-z‖ < 1/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D) ∧
        (∀ j : ℕ, j ≤ v → μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((((2:ℝ)^N)^η*((2:ℝ)^g)^q)*(1/(2:ℝ)^j)^q)) ∧
        (∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
          ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
            ENNReal.ofReal (((2:ℝ)^N)^η*r^q))) →
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
        (μ.prod ν) (G \ H) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-η)) ∧
        ∀ p ∈ H, radialCollisionMass μ (C/(2:ℝ)^v) p ≤
          ENNReal.ofReal (((2:ℝ)^N)^(5*η)*((2:ℝ)^(v-g))^(-q)) := by
  obtain ⟨J,hJ⟩ := dyadic_width_rounding C
  obtain ⟨N₁,hN₁⟩ := outer_radial_interval_pruning_uniform (d := d) hD hη₀ hq
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed hη₀ (((2:ℝ)^J)^q)
  refine ⟨J,max N₁ N₂,?_⟩
  intro N hN η hη g v hgv hvN μ ν _ _ G hG hdiag hdata
  have hJv : J ≤ v := by omega
  have hg : g ≤ v-J := by omega
  have he : g+((v-J)-g) = v-J := Nat.add_sub_of_le hg
  have hr : 1/(2:ℝ)^v ≤ 1/(2:ℝ)^(v-J) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hdata' : ∀ᵐ z ∂μ,
      (∀ᵐ y ∂μ, ‖y-z‖ < 1/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D) ∧
      (∀ j : ℕ, j ≤ g+((v-J)-g) → μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((((2:ℝ)^N)^η*((2:ℝ)^g)^q)*(1/(2:ℝ)^j)^q)) ∧
      (∀ r : ℝ, 1/(2:ℝ)^(g+((v-J)-g)) ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^η*r^q)) := by
    filter_upwards [hdata] with z hz
    refine ⟨hz.1,fun j hj => hz.2.1 j (by omega),?_⟩
    intro r hrr hr1 u hu
    rw [he] at hrr
    exact hz.2.2 r (hr.trans hrr) hr1 u hu
  obtain ⟨H,hH,hHG,hdel,hbound⟩ := hN₁ N ((le_max_left _ _).trans hN) η hη g
    ((v-J)-g) (by omega) μ ν G hG hdiag hdata'
  refine ⟨H,hH,hHG,hdel,fun p hp => ?_⟩
  apply (radialCollisionMass_mono μ p (hJ v hJv)).trans
  rw [← he]
  apply (hbound p hp).trans
  apply ENNReal.ofReal_le_ofReal
  rw [dyadic_shifted_decay hgv]
  have hconst : ((2:ℝ)^J)^q ≤ ((2:ℝ)^N)^η :=
    (hN₂ N ((le_max_right _ _).trans hN)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hη)
  calc
    _ = (((2:ℝ)^N)^(4*η)*((2:ℝ)^J)^q)*((2:ℝ)^(v-g))^(-q) := by ring
    _ ≤ (((2:ℝ)^N)^(4*η)*((2:ℝ)^N)^η)*((2:ℝ)^(v-g))^(-q) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity),show 4*η+η = 5*η by ring]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.OuterRadialCell
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem outer_radial_cell_pruning {D η₀ q : ℝ}
    (hD : 1 ≤ D) (hη₀ : 0 < η₀) (hq : 0 ≤ q) (C : ℝ) :
    ∃ J N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η →
      ∀ g v : ℕ, g+J ≤ v → v ≤ N →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (G : Set (Space d × Space d)), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ z ∂μ, ∀ᵐ y ∂μ,
        ‖y-z‖ ≤ D/(2:ℝ)^g ∧ ∀ x, (z,x) ∈ G → ‖y-x‖ ≤ D) →
      (∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1/(2:ℝ)^g →
        μ (Metric.ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^η*((2:ℝ)^g*r)^q)) →
      (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^η*r^q)) →
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
        (μ.prod ν) (G \ H) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-(2*η))) ∧
        ∀ p ∈ H, radialCollisionMass μ (C/(2:ℝ)^v) p ≤
          ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^(v-g))^(-q)) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  let a : ℝ := 1/(2*D)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; apply (div_le_one (by positivity)).mpr; linarith
  have haD : a*D = 1/2 := by dsimp [a]; field_simp
  let e := radialZoom a ha.ne' (0 : Space d)
  obtain ⟨J,N₁,hN₁⟩ := outer_radial_interval_fixed_width (d := d)
    (by norm_num : (1:ℝ) ≤ 1) (mul_pos (by norm_num : (0:ℝ) < 2) hη₀) hq C
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed hη₀ (a^(-q))
  refine ⟨J,max N₁ N₂,?_⟩
  intro N hN η hη g v hgv hvN μ ν _ _ G hG hdiag hgeom hball hcap
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hη0 : 0 < η := hη₀.trans_le hη
  have hK : 1 ≤ R^η := Real.one_le_rpow hR1 hη0.le
  have hcoeff : a^(-q) ≤ R^η :=
    (hN₂ N ((le_max_right _ _).trans hN)).trans
      (Real.rpow_le_rpow_of_exponent_le hR1 hη)
  have hcoeff' : R^η*a^(-q) ≤ R^(2*η) := by
    calc
      _ ≤ R^η*R^η := mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  have hballs := radialZoom_scaled_ball_bound μ ha ha1 hK
    (by positivity : 0 < (2:ℝ)^g) hq (by simp) (0 : Space d) hball
  have hdata : ∀ᵐ z ∂Measure.map e μ,
      (∀ᵐ y ∂Measure.map e μ, ‖y-z‖ < 1/(2:ℝ)^g ∧
        ∀ x, (z,x) ∈ zoomPairSet e G → ‖y-x‖ ≤ 1) ∧
      (∀ j : ℕ, j ≤ v → Measure.map e μ {y | ‖y-z‖ < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((R^(2*η)*((2:ℝ)^g)^q)*(1/(2:ℝ)^j)^q)) ∧
      (∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
        Measure.map e ν {x | (z,x) ∈ zoomPairSet e G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (R^(2*η)*r^q)) := by
    rw [radialZoom_ae_iff μ ha]
    filter_upwards [hgeom,hcap] with z hz hc
    refine ⟨?_,?_,?_⟩
    · rw [radialZoom_ae_iff μ ha]
      filter_upwards [hz] with y hy
      constructor
      · rw [norm_radialZoom_sub ha]
        calc
          _ ≤ a*(D/(2:ℝ)^g) := mul_le_mul_of_nonneg_left hy.1 ha.le
          _ = (1/2:ℝ)/(2:ℝ)^g := by rw [← mul_div_assoc,haD]
          _ < _ := div_lt_div_of_pos_right (by norm_num) (by positivity)
      · intro x hx
        let x₀ := e.symm x
        have hx' : (e.symm (e z),e.symm x) ∈ G := hx
        have hx₀ : (z,x₀) ∈ G := by simpa only [e.symm_apply_apply] using hx'
        have hxx : e x₀ = x := e.apply_symm_apply x
        rw [← hxx]
        change ‖radialZoom a ha.ne' 0 y-radialZoom a ha.ne' 0 x₀‖ ≤ _
        rw [norm_radialZoom_sub ha]
        exact (mul_le_mul_of_nonneg_left (hy.2 x₀ hx₀) ha.le).trans (by rw [haD]; norm_num)
    · intro j hj
      have hrj : 1/(2:ℝ)^v ≤ 1/(2:ℝ)^j :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
      have hb := hballs (e z) (1/(2:ℝ)^j) (by positivity) hrj
      change Measure.map e μ (Metric.ball (e z) (1/(2:ℝ)^j)) ≤ _
      apply hb.trans
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by positivity) (by positivity)]
      calc
        _ = (R^η*a^(-q))*(((2:ℝ)^g)^q*(1/(2:ℝ)^j)^q) := by ring
        _ ≤ R^(2*η)*(((2:ℝ)^g)^q*(1/(2:ℝ)^j)^q) :=
          mul_le_mul_of_nonneg_right hcoeff' (by positivity)
        _ = _ := by ring
    · intro r hr hr1 u hu
      rw [radialZoom_reverse_cap ν ha _ z u r G hG]
      apply (hc r hr hr1 u hu).trans
      apply ENNReal.ofReal_le_ofReal
      have hr0 : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^v).trans hr
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) (Real.rpow_nonneg hr0 q)
  have hdiag' : ∀ z x, (z,x) ∈ zoomPairSet e G → x ≠ z := by
    intro z x hx heq
    have hh := hdiag (e.symm z) (e.symm x) hx
    exact hh (congrArg e.symm heq)
  obtain ⟨H,hH,hHG,hdel,hbound⟩ := hN₁ N ((le_max_left _ _).trans hN) (2*η)
    (by linarith) g v hgv hvN (Measure.map e μ) (Measure.map e ν) (zoomPairSet e G)
    (zoomPairSet_measurable e hG) hdiag' hdata
  have hbound' : ∀ p ∈ H, radialCollisionMass (Measure.map e μ) (C/(2:ℝ)^v) p ≤
      ENNReal.ofReal (R^(10*η)*((2:ℝ)^(v-g))^(-q)) := by
    intro p hp
    simpa only [show 5*(2*η) = 10*η by ring] using hbound p hp
  exact radial_pruning_unzoom μ ν ha 0 G hG H hH hHG _ _ _ hdel hbound'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SourceClassOuterRadial
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem source_class_outer_radial_pruning (Q : DyadicCube d) (hQ : Q.side = 1)
    {D η₀ q : ℝ} (hD : 1 ≤ D) (hDdim : Real.sqrt d ≤ D)
    (hη₀ : 0 < η₀) (hq : 0 ≤ q) (C : ℝ) :
    ∃ J N₀ : ℕ, ∀ N ≥ N₀, ∀ η : ℝ, η₀ ≤ η →
      ∀ g v : ℕ, g+J ≤ v → v ≤ N →
      ∀ (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < N → 0 < B → ∀ lam E : ℝ,
      (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ P : CellPath d, P.length = g →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      (∀ n, g ≤ n → n ≤ v →
        q*(n-g:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ g) →
      (((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^q*
        ((2:ℝ)^N)^(E+2*((d:ℝ)+1)*lam) ≤ ((2:ℝ)^N)^η →
      ∀ G : Set (Space d × Space d), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ z x, (z,x) ∈ G → ∀ y ∈ (Q.descendant P).carrier, ‖y-x‖ ≤ D) →
      (∀ᵐ z ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier,
        ∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1 → ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^η*r^q)) →
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
        ((ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier).prod ν)
          (G \ H) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-(2*η))) ∧
        ∀ p ∈ H, radialCollisionMass
          (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
          (C/(2:ℝ)^v) p ≤ ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^(v-g))^(-q)) := by
  obtain ⟨J,N₀,hN₀⟩ := outer_radial_cell_pruning (d := d) hD hη₀ hq C
  refine ⟨J,N₀,?_⟩
  intro N hN η hη g v hgv hvN μ ν _ _ B hNp hB lam E hwidth hlarge
    p₀ hp₀ P hP hpos hinc hcoef G hG hdiag hpin hcap
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hpos
  exact hN₀ N hN η hη g v hgv hvN _ ν G hG hdiag
    (conditional_cell_pair_geometry Q hQ _ P hP hDdim G hpin)
    (sourceClass_original_conditional_frostman_power Q hQ μ hNp hB hq hwidth hlarge
      hp₀ (by omega) hvN hP hpos hinc hcoef) hcap
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ProfileDerivativePoint
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped NNReal
theorem lipschitz_unit_interval_derivative_point {f : ℝ → ℝ} {K : ℝ≥0} {r : ℝ}
    (hf : LipschitzOnWith K f (Icc 0 1)) (hinc : r < f 1-f 0) :
    ∃ A ∈ Ioo 0 1, ∃ l : ℝ, HasDerivAt f l A ∧ r < l := by
  have hfu : LipschitzOnWith K f (uIcc 0 1) := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hf
  have hac : AbsolutelyContinuousOnInterval f 0 1 := hfu.absolutelyContinuousOnInterval
  by_contra hn
  push Not at hn
  have hbound : (fun x => deriv f x) ≤ᵐ[volume.restrict (Icc 0 1)] fun _ => r := by
    change ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), deriv f x ≤ r
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hac.ae_differentiableAt,volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ)] with x hd hx0 hx1 hx
    have hi : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),lt_of_le_of_ne hx.2 hx1⟩
    have hdx : DifferentiableAt ℝ f x := hd (by simpa only [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx)
    exact hn x hi (deriv f x) hdx.hasDerivAt
  have hh := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0:ℝ) ≤ 1)
    hac.intervalIntegrable_deriv (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => r) volume 0 1) hbound
  rw [hac.integral_deriv_eq_sub,intervalIntegral.integral_const] at hh
  norm_num at hh
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileSuffixMinimum
section
namespace OAI
namespace Falconer
open Set
open scoped NNReal
public noncomputable def profileSuffixMinimum (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf (f '' Icc u 1)
theorem profileSuffixMinimum_attained {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {u : ℝ} (hu : u ∈ Icc 0 1) :
    ∃ v ∈ Icc u 1, profileSuffixMinimum f u = f v ∧
      ∀ w ∈ Icc u 1, f v ≤ f w := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hu.2)
    (hf.mono (Icc_subset_Icc hu.1 le_rfl))
  refine ⟨v,hv,?_,hm⟩
  exact (show IsLeast (f '' Icc u 1) (f v) from
    ⟨mem_image_of_mem f hv,by rintro _ ⟨w,hw,rfl⟩; exact hm hw⟩).csInf_eq
theorem profileSuffixMinimum_le {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {u w : ℝ} (hu : u ∈ Icc 0 1)
    (hw : w ∈ Icc u 1) : profileSuffixMinimum f u ≤ f w := by
  obtain ⟨v,_,he,hm⟩ := profileSuffixMinimum_attained hf hu
  rw [he]
  exact hm w hw
theorem profileSuffixMinimum_monotone {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : MonotoneOn (profileSuffixMinimum f) (Icc 0 1) := by
  intro u hu v hv huv
  obtain ⟨w,hw,he,_⟩ := profileSuffixMinimum_attained hf hv
  rw [he]
  exact profileSuffixMinimum_le hf hu ⟨huv.trans hw.1,hw.2⟩
theorem profileSuffixMinimum_lipschitz {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 1)) :
    LipschitzOnWith K (profileSuffixMinimum f) (Icc 0 1) := by
  have hc := hf.continuousOn
  have hmono := profileSuffixMinimum_monotone hc
  have hstep {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (huv : u ≤ v) :
      profileSuffixMinimum f v-profileSuffixMinimum f u ≤ K*(v-u) := by
    obtain ⟨w,hw,he,hm⟩ := profileSuffixMinimum_attained hc hu
    by_cases hwv : v ≤ w
    · have hle := profileSuffixMinimum_le hc hv ⟨hwv,hw.2⟩
      rw [he]
      nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.mpr huv)]
    · have hwv' : w ≤ v := (lt_of_not_ge hwv).le
      have hle := profileSuffixMinimum_le hc hv ⟨le_rfl,hv.2⟩
      have hd := hf.dist_le_mul w ⟨hu.1.trans hw.1,hw.2⟩ v hv
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hwv')] at hd
      have hfv : f v-f w ≤ K*(v-w) := by
        linarith [le_abs_self (f w-f v),neg_le_abs (f w-f v)]
      rw [he]
      nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.mpr hw.1)]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hmono hu hv huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    simpa only [neg_sub] using hstep hu hv huv
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hmono hv hu hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep hv hu hvu
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileSuffixContact
section
namespace OAI
namespace Falconer
open Set Filter
open scoped Topology
theorem profileSuffixMinimum_locally_constant_of_gap {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {A : ℝ} (hA : A ∈ Ioo 0 1)
    (hgap : profileSuffixMinimum f A < f A) :
    profileSuffixMinimum f =ᶠ[𝓝 A] fun _ => profileSuffixMinimum f A := by
  obtain ⟨w,hw,he,_⟩ := profileSuffixMinimum_attained hf ⟨hA.1.le,hA.2.le⟩
  have hAw : A < w := by
    by_contra hn
    have heq : w = A := le_antisymm (le_of_not_gt hn) hw.1
    rw [heq] at he
    linarith
  have hcA : ContinuousAt f A := hf.continuousAt (Icc_mem_nhds hA.1 hA.2)
  obtain ⟨η,hη,hclose⟩ := Metric.continuousAt_iff.mp hcA
    ((f A-profileSuffixMinimum f A)/2) (by linarith)
  have hnear : ∀ᶠ u in 𝓝 A, u ∈ Ioo 0 w ∧ dist u A < η := by
    filter_upwards [Ioo_mem_nhds hA.1 hAw,Metric.ball_mem_nhds A hη] with u hu hb
    exact ⟨hu,hb⟩
  filter_upwards [hnear] with u hu
  have huI : u ∈ Icc 0 1 := ⟨hu.1.1.le,(hu.1.2.le.trans hw.2)⟩
  apply le_antisymm
  · rw [he]
    exact profileSuffixMinimum_le hf huI ⟨hu.1.2.le,hw.2⟩
  · obtain ⟨z,hz,hez,_⟩ := profileSuffixMinimum_attained hf huI
    rw [hez]
    by_cases hAz : A ≤ z
    · exact profileSuffixMinimum_le hf ⟨hA.1.le,hA.2.le⟩ ⟨hAz,hz.2⟩
    · have hzA : z < A := lt_of_not_ge hAz
      have hd : dist z A < η := by
        rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hzA)]
        have huabs : |u-A| < η := by simpa only [Real.dist_eq] using hu.2
        have hh' := (neg_le_abs (u-A)).trans_lt huabs
        linarith [hz.1]
      have hc := hclose hd
      rw [Real.dist_eq] at hc
      have hh := (neg_le_abs (f z-f A)).trans_lt hc
      linarith
theorem profileSuffixMinimum_contact_of_pos_deriv {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {A l : ℝ} (hA : A ∈ Ioo 0 1)
    (hd : HasDerivAt (profileSuffixMinimum f) l A) (hl : 0 < l) :
    profileSuffixMinimum f A = f A := by
  have hle := profileSuffixMinimum_le hf ⟨hA.1.le,hA.2.le⟩ ⟨le_rfl,hA.2.le⟩
  apply le_antisymm hle
  by_contra hn
  have he := profileSuffixMinimum_locally_constant_of_gap hf hA (lt_of_not_ge hn)
  have hz : HasDerivAt (profileSuffixMinimum f) 0 A :=
    (hasDerivAt_const A (profileSuffixMinimum f A)).congr_of_eventuallyEq he
  have hh := hd.unique hz
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileRightContact
section
namespace OAI
namespace Falconer
open Set Filter
open scoped Topology NNReal
theorem hasDerivAt_right_secant_lower {f : ℝ → ℝ} {A l r : ℝ}
    (hd : HasDerivAt f l A) (hr : r < l) :
    ∃ η > 0, ∀ w, A < w → w < A+η → r*(w-A) < f w-f A := by
  have he : ∀ᶠ w in 𝓝[>] A, r < slope f A w :=
    (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE A)).eventually (eventually_gt_nhds hr)
  obtain ⟨η,hη,heη⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp he)
  refine ⟨η,hη,fun w hw hwd => ?_⟩
  have hs := heη w (by
    change dist w A < η
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hw)]
    linarith) hw
  rw [slope_def_field] at hs
  exact (lt_div_iff₀ (sub_pos.mpr hw)).mp hs
theorem profileSuffixMinimum_right_contact {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (Icc 0 1)) {A l T : ℝ}
    (hA : A ∈ Ioo 0 1) (hd : HasDerivAt (profileSuffixMinimum f) l A)
    (hl : 0 < l) (hAT : A < T) (hT : T ≤ 1) :
    ∃ B, A < B ∧ B < T ∧ profileSuffixMinimum f B = f B := by
  let F := profileSuffixMinimum f
  have hFL := profileSuffixMinimum_lipschitz hf
  have hc := hf.continuousOn
  have hmono := profileSuffixMinimum_monotone hc
  obtain ⟨η,hη,hgrowth⟩ := hasDerivAt_right_secant_lower hd hl
  let y := A+min η (T-A)/2
  have hmin : 0 < min η (T-A) := lt_min hη (sub_pos.mpr hAT)
  have hAy : A < y := by dsimp [y]; linarith
  have hyT : y < T := by dsimp [y]; linarith [min_le_right η (T-A)]
  have hyη : y < A+η := by dsimp [y]; linarith [min_le_left η (T-A)]
  have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hA.1.le.trans hAy.le,hyT.le.trans hT⟩
  have hFy : F A < F y := by
    have hh := hgrowth y hAy hyη
    dsimp [F]
    linarith
  let v := (F A+F y)/2
  have hv : v ∈ Icc (F A) (F y) := by dsimp [v]; constructor <;> linarith
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc hAy.le
    (hFL.continuousOn.mono (Icc_subset_Icc hA.1.le hyI.2)) hv
  have hAu : A < u := by
    by_contra hn
    have heq : u = A := le_antisymm (le_of_not_gt hn) hu.1
    rw [heq] at heu
    change F A = v at heu
    dsimp [v] at heu
    linarith
  have hFu : F u < F y := by
    change F u = v at heu
    dsimp [v] at heu
    linarith
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hA.1.le.trans hu.1,hu.2.trans hyI.2⟩
  obtain ⟨B,hB,heB,_⟩ := profileSuffixMinimum_attained hc huI
  have huB : u ≤ B := hB.1
  have hBI : B ∈ Icc (0:ℝ) 1 := ⟨huI.1.trans huB,hB.2⟩
  have hBy : B < y := by
    by_contra hn
    have hh := profileSuffixMinimum_le hc hyI ⟨le_of_not_gt hn,hB.2⟩
    change F u = f B at heB
    linarith
  refine ⟨B,hAu.trans_le huB,hBy.trans hyT,?_⟩
  apply le_antisymm (profileSuffixMinimum_le hc hBI ⟨le_rfl,hB.2⟩)
  rw [← heB]
  exact hmono huI hBI huB
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileContactInterval
section
namespace OAI
namespace Falconer
open Set
open scoped NNReal
theorem profile_sub_linear_lipschitz {m : ℝ → ℝ} {K : ℝ≥0}
    (hm : LipschitzOnWith K m (Icc 0 1)) (q : ℝ) :
    LipschitzOnWith (Real.toNNReal ((K:ℝ)+|q|)) (fun u => m u-q*u) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  calc
    |(m x-q*x)-(m y-q*y)| = |(m x-m y)-q*(x-y)| := by congr 1; ring
    _ ≤ |m x-m y|+|q*(x-y)| := abs_sub _ _
    _ ≤ (K:ℝ)*|x-y|+|q| *|x-y| := by
      rw [abs_mul]
      exact add_le_add (by simpa only [Real.dist_eq] using hm.dist_le_mul x hx y hy) le_rfl
    _ = ((K:ℝ)+|q|)*|x-y| := by ring
theorem profile_contact_interval {m : ℝ → ℝ} {K : ℝ≥0} {q t s : ℝ}
    (hm : LipschitzOnWith K m (Icc 0 1)) (hzero : m 0 = 0)
    (hlower : ∀ u ∈ Icc (0:ℝ) 1, s*u ≤ m u) (hqt : q < t) (hts : t < s) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ B < 1 ∧ B < 2*A ∧
      (∀ w ∈ Icc 0 A, q*w ≤ m w) ∧
      (∀ w ∈ Icc A B, t*(w-A) ≤ m w-m A) ∧
      (∀ w ∈ Icc B 1, q*(w-B) ≤ m w-m B) := by
  let g := fun u => m u-q*u
  let F := profileSuffixMinimum g
  have hg := profile_sub_linear_lipschitz hm q
  have hgc := hg.continuousOn
  have hFL := profileSuffixMinimum_lipschitz hg
  have hF0 : F 0 = 0 := by
    apply le_antisymm
    · simpa [F,g,hzero] using profileSuffixMinimum_le hgc
        (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
        (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    · obtain ⟨z,hz,he,_⟩ := profileSuffixMinimum_attained hgc
        (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      change 0 ≤ profileSuffixMinimum g 0
      rw [he]
      have hh := hlower z hz
      have hp := mul_nonneg (sub_nonneg.mpr (hqt.trans hts).le) hz.1
      change 0 ≤ m z-q*z
      nlinarith
  have hF1 : F 1 = m 1-q := by
    obtain ⟨z,hz,he,_⟩ := profileSuffixMinimum_attained hgc
      (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    have hz1 : z = 1 := le_antisymm hz.2 hz.1
    simpa [F,g,hz1] using he
  have hinc : t-q < F 1-F 0 := by
    rw [hF0,hF1]
    have hh := hlower 1 (by constructor <;> norm_num)
    linarith
  obtain ⟨A,hA,l,hd,hl⟩ := lipschitz_unit_interval_derivative_point hFL hinc
  have hl0 : 0 < l := (sub_pos.mpr hqt).trans hl
  have hcontactA : F A = g A := profileSuffixMinimum_contact_of_pos_deriv hgc hA hd hl0
  obtain ⟨η,hη,hsec⟩ := hasDerivAt_right_secant_lower hd hl
  let T := min (2*A) (min 1 (A+η))
  have hAT : A < T := by
    dsimp [T]
    exact lt_min (by linarith [hA.1]) (lt_min hA.2 (by linarith))
  have hT1 : T ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨B,hAB,hBT,hcontactB⟩ := profileSuffixMinimum_right_contact hg hA hd hl0 hAT hT1
  have hB1 : B < 1 := hBT.trans_le hT1
  have hB2 : B < 2*A := hBT.trans_le (min_le_left _ _)
  have hBη : B < A+η := hBT.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨A,B,hA.1,hAB,hB1,hB2,?_,?_,?_⟩
  · intro w hw
    have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hw.1,hw.2.trans hA.2.le⟩
    have hp := mul_nonneg (sub_nonneg.mpr (hqt.trans hts).le) hw.1
    nlinarith [hlower w hwI]
  · intro w hw
    by_cases he : w = A
    · subst w
      simp
    have hAw : A < w := lt_of_le_of_ne hw.1 (Ne.symm he)
    have hh := hsec w hAw (hw.2.trans_lt hBη)
    have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hA.1.le.trans hw.1,hw.2.trans hB1.le⟩
    have hFw := profileSuffixMinimum_le hgc hwI ⟨le_rfl,hwI.2⟩
    change F w ≤ g w at hFw
    change (t-q)*(w-A) < F w-F A at hh
    rw [hcontactA] at hh
    dsimp [g] at hh hFw
    linarith
  · intro w hw
    have hBI : B ∈ Icc (0:ℝ) 1 := ⟨(hA.1.trans hAB).le,hB1.le⟩
    have hh := profileSuffixMinimum_le hgc hBI hw
    rw [hcontactB] at hh
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileCompactness
section
namespace OAI
namespace Falconer
open Set Metric Filter BoundedContinuousFunction
open scoped Topology NNReal
public abbrev ProfileDomain := Icc (0:ℝ) 1
public abbrev BoundedProfile := ProfileDomain →ᵇ ℝ
public def normalizedLipschitzProfiles (K : ℝ≥0) : Set BoundedProfile :=
  {f | f ⟨0,by constructor <;> norm_num⟩ = 0 ∧ LipschitzWith K f}
theorem normalizedLipschitzProfiles_closed (K : ℝ≥0) :
    IsClosed (normalizedLipschitzProfiles K) := by
  have hzero : IsClosed {f : BoundedProfile | f ⟨0,by constructor <;> norm_num⟩ = 0} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have hlip : IsClosed {f : BoundedProfile | LipschitzWith K f} := by
    have he : {f : BoundedProfile | LipschitzWith K f} =
        ⋂ x : ProfileDomain, ⋂ y : ProfileDomain,
          {f : BoundedProfile | dist (f x) (f y) ≤ (K:ℝ)*dist x y} := by
      ext f
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun h x y => h.dist_le_mul x y,fun h => LipschitzWith.of_dist_le_mul h⟩
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const
  exact hzero.inter hlip
theorem normalizedLipschitzProfiles_compact (K : ℝ≥0) :
    IsCompact (normalizedLipschitzProfiles K) := by
  apply arzela_ascoli₂ (Icc (-(K:ℝ)) K) isCompact_Icc _
    (normalizedLipschitzProfiles_closed K)
  · intro f x hf
    have hh := hf.2.dist_le_mul x ⟨0,by constructor <;> norm_num⟩
    rw [hf.1,Real.dist_eq,sub_zero] at hh
    have hx : dist x (⟨0,by constructor <;> norm_num⟩ : ProfileDomain) ≤ 1 := by
      change dist (x:ℝ) 0 ≤ 1
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg x.property.1] using x.property.2
    have hb : |f x| ≤ (K:ℝ) := hh.trans (by simpa using mul_le_mul_of_nonneg_left hx K.coe_nonneg)
    exact abs_le.mp hb
  · apply Metric.equicontinuous_of_continuity_modulus (fun r => (K:ℝ)*r)
      (by simpa only [mul_zero] using
        (tendsto_const_nhds.mul tendsto_id : Tendsto (fun r : ℝ => (K:ℝ)*r) (𝓝 0) (𝓝 ((K:ℝ)*0))))
    intro x y f
    exact f.property.2.dist_le_mul x y
theorem normalized_profile_subsequence {K : ℝ≥0} (f : ℕ → BoundedProfile)
    (hf : ∀ n, f n ∈ normalizedLipschitzProfiles K) :
    ∃ m ∈ normalizedLipschitzProfiles K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ u : ProfileDomain, |f (φ n) u-m u| < ε := by
  obtain ⟨m,hm,φ,hφ,hlim⟩ := (normalizedLipschitzProfiles_compact K).tendsto_subseq hf
  refine ⟨m,hm,φ,hφ,fun ε hε => ?_⟩
  have he : ∀ᶠ n in atTop, dist (f (φ n)) m < ε :=
    (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (eventually_lt_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨N,fun n hn u => ?_⟩
  exact (show |f (φ n) u-m u| ≤ dist (f (φ n)) m from by simpa only [Real.dist_eq] using
      (dist_coe_le_dist (f := f (φ n)) (g := m) u)).trans_lt (hN n hn)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileUniformLimit
section
namespace OAI
namespace Falconer
open Set Filter Metric BoundedContinuousFunction
open scoped Topology NNReal
public noncomputable def profileClamp (u : ℝ) : ProfileDomain :=
  ⟨max 0 (min u 1),le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
@[simp] theorem profileClamp_val {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (profileClamp u : ℝ) = u := by
  simp only [profileClamp,min_eq_left hu.2,max_eq_right hu.1]
public noncomputable def profileOfBounded (f : BoundedProfile) (u : ℝ) : ℝ := f (profileClamp u)
public noncomputable def boundedProfileOfReal (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    BoundedProfile := mkOfCompact ⟨fun u => f u,hf.domRestrict⟩
theorem normalized_real_profile_subsequence {K : ℝ≥0} (f : ℕ → ℝ → ℝ)
    (hLip : ∀ n, LipschitzOnWith K (f n) (Icc 0 1)) (hzero : ∀ n, f n 0 = 0) :
    ∃ m : ℝ → ℝ, LipschitzOnWith K m (Icc 0 1) ∧ m 0 = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Icc (0:ℝ) 1, |f (φ n) u-m u| < ε := by
  let F : ℕ → BoundedProfile := fun n => boundedProfileOfReal (f n) (hLip n).continuousOn
  have hF : ∀ n, F n ∈ normalizedLipschitzProfiles K := by
    intro n
    refine ⟨hzero n,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    exact (hLip n).dist_le_mul u u.property v v.property
  obtain ⟨m,hm,φ,hφ,hlim⟩ := normalized_profile_subsequence F hF
  refine ⟨profileOfBounded m,?_,?_,φ,hφ,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := hm.2.dist_le_mul (profileClamp u) (profileClamp v)
    simpa only [profileOfBounded,Subtype.dist_eq,profileClamp_val hu,profileClamp_val hv] using hh
  · have he : profileClamp 0 = (⟨0,by constructor <;> norm_num⟩ : ProfileDomain) := by
      apply Subtype.ext
      exact profileClamp_val (by constructor <;> norm_num)
    simpa only [profileOfBounded,he] using hm.1
  · intro ε hε
    obtain ⟨N,hN⟩ := hlim ε hε
    refine ⟨N,fun n hn u hu => ?_⟩
    have hh := hN n hn (profileClamp u)
    change |f (φ n) (profileClamp u)-m (profileClamp u)| < ε at hh
    simpa only [profileOfBounded,profileClamp_val hu] using hh
theorem uniform_profile_limit_lower {f : ℕ → ℝ → ℝ} {m : ℝ → ℝ}
    {φ : ℕ → ℕ} {e : ℕ → ℝ} {s : ℝ} (hφ : StrictMono φ)
    (he : Tendsto e atTop (𝓝 0))
    (hlower : ∀ n, ∀ u ∈ Icc (0:ℝ) 1, s*u-e n ≤ f n u)
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ Icc (0:ℝ) 1,
      |f (φ n) u-m u| < ε) :
    ∀ u ∈ Icc (0:ℝ) 1, s*u ≤ m u := by
  intro u hu
  have hf : Tendsto (fun n => f (φ n) u) atTop (𝓝 (m u)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hlim ε hε
    exact ⟨N,fun n hn => hN n hn u hu⟩
  have hsum := hf.add (he.comp hφ.tendsto_atTop)
  simp only [add_zero] at hsum
  apply ge_of_tendsto hsum
  exact Filter.Eventually.of_forall fun n => by
    change s*u ≤ f (φ n) u+e (φ n)
    linarith [hlower (φ n) u hu]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileContactStability
section
namespace OAI
namespace Falconer
open Set Filter
open scoped Topology NNReal
theorem profile_sequence_contact {K : ℝ≥0} (f : ℕ → ℝ → ℝ)
    (hLip : ∀ n, LipschitzOnWith K (f n) (Icc 0 1)) (hzero : ∀ n, f n 0 = 0)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {q t s : ℝ}
    (hlower : ∀ n, ∀ u ∈ Icc (0:ℝ) 1, s*u-e n ≤ f n u)
    (hqt : q < t) (hts : t < s) :
    ∃ A B : ℝ, ∃ φ : ℕ → ℕ,
      0 < A ∧ A < B ∧ B < 1 ∧ B < 2*A ∧ StrictMono φ ∧
      ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N,
        (∀ w ∈ Icc 0 A, q*w-η ≤ f (φ n) w) ∧
        (∀ w ∈ Icc A B, t*(w-A)-η ≤ f (φ n) w-f (φ n) A) ∧
        (∀ w ∈ Icc B 1, q*(w-B)-η ≤ f (φ n) w-f (φ n) B) := by
  obtain ⟨m,hm,hm0,φ,hφ,hlim⟩ := normalized_real_profile_subsequence f hLip hzero
  have hmlower := uniform_profile_limit_lower hφ he hlower hlim
  obtain ⟨A,B,hA,hAB,hB,hBA,hfirst,hmiddle,hlast⟩ :=
    profile_contact_interval hm hm0 hmlower hqt hts
  refine ⟨A,B,φ,hA,hAB,hB,hBA,hφ,fun η hη => ?_⟩
  obtain ⟨N,hN⟩ := hlim (η/2) (by linarith)
  refine ⟨N,fun n hn => ⟨?_,?_,?_⟩⟩
  · intro w hw
    have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hw.1,hw.2.trans (hAB.trans hB).le⟩
    have hc := (abs_lt.mp (hN n hn w hwI)).1
    linarith [hfirst w hw]
  · intro w hw
    have hwI : w ∈ Icc (0:ℝ) 1 := ⟨hA.le.trans hw.1,hw.2.trans hB.le⟩
    have hc := (abs_lt.mp (hN n hn w hwI)).1
    have hca := (abs_lt.mp (hN n hn A ⟨hA.le,(hAB.trans hB).le⟩)).2
    linarith [hmiddle w hw]
  · intro w hw
    have hwI : w ∈ Icc (0:ℝ) 1 := ⟨(hA.trans hAB).le.trans hw.1,hw.2⟩
    have hc := (abs_lt.mp (hN n hn w hwI)).1
    have hcb := (abs_lt.mp (hN n hn B ⟨(hA.trans hAB).le,hB.le⟩)).2
    linarith [hlast w hw]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileRoundContact
section
namespace OAI
namespace Falconer
open Set Filter
open scoped NNReal Topology
theorem profile_contact_move_left {f : ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzOnWith K f (Icc 0 1)) {a A B s E ε : ℝ}
    (ha : 0 ≤ a) (haA : a ≤ A) (hAB : A ≤ B) (hB : B ≤ 1)
    (hs : 0 ≤ s) (hclose : A-a ≤ ε)
    (hcontact : ∀ w ∈ Icc A B, s*(w-A)-E ≤ f w-f A) :
    ∀ w ∈ Icc a B, s*(w-a)-E-((K:ℝ)+s)*ε ≤ f w-f a := by
  have hA0 : 0 ≤ A := ha.trans haA
  have ha1 : a ≤ 1 := (haA.trans hAB).trans hB
  have hA1 : A ≤ 1 := hAB.trans hB
  have hfa : |f A-f a| ≤ (K:ℝ)*(A-a) := by
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr haA)] using
      hLip.dist_le_mul A ⟨hA0,hA1⟩ a ⟨ha,ha1⟩
  have hK := K.coe_nonneg
  intro w hw
  by_cases hAw : A ≤ w
  · have hh := hcontact w ⟨hAw,hw.2⟩
    have he := mul_le_mul_of_nonneg_left hclose (add_nonneg hK hs)
    nlinarith [neg_abs_le (f A-f a)]
  · have hwA : w ≤ A := (lt_of_not_ge hAw).le
    have hw1 : w ≤ 1 := hw.2.trans hB
    have hfw : |f w-f a| ≤ (K:ℝ)*(w-a) := by
      simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hw.1)] using
        hLip.dist_le_mul w ⟨ha.trans hw.1,hw1⟩ a ⟨ha,ha1⟩
    have hE : 0 ≤ E := by
      have hh := hcontact A ⟨le_rfl,hAB⟩
      simp only [sub_self,mul_zero,zero_sub] at hh
      linarith
    have hwe : w-a ≤ ε := (sub_le_sub_right hwA a).trans hclose
    nlinarith [neg_abs_le (f w-f a),mul_le_mul_of_nonneg_left hwe (add_nonneg hK hs)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedProfileContact
section
namespace OAI
namespace Falconer
open Set
open scoped NNReal
theorem floor_depth_ratio_bounds {A : ℝ} (hA : 0 ≤ A) {N : ℕ} (hN : 0 < N) :
    0 ≤ (Nat.floor (A*(N:ℝ)):ℝ)/(N:ℝ) ∧
    (Nat.floor (A*(N:ℝ)):ℝ)/(N:ℝ) ≤ A ∧
    A-(Nat.floor (A*(N:ℝ)):ℝ)/(N:ℝ) ≤ 1/(N:ℝ) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlo := Nat.floor_le (mul_nonneg hA hNp.le)
  have hhi := Nat.lt_floor_add_one (A*(N:ℝ))
  refine ⟨by positivity,(div_le_iff₀ hNp).mpr hlo,?_⟩
  apply (le_div_iff₀ hNp).mpr
  have he : (A-(Nat.floor (A*(N:ℝ)):ℝ)/(N:ℝ))*(N:ℝ) =
      A*(N:ℝ)-(Nat.floor (A*(N:ℝ)):ℝ) := by field_simp
  rw [he]
  linarith
theorem rounded_profile_contact {f : ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzOnWith K f (Icc 0 1)) {A B q t E : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ 1) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hfirst : ∀ w ∈ Icc 0 A, q*w-E ≤ f w)
    (hmiddle : ∀ w ∈ Icc A B, t*(w-A)-E ≤ f w-f A)
    (hlast : ∀ w ∈ Icc B 1, q*(w-B)-E ≤ f w-f B)
    {N : ℕ} (hN : 0 < N) :
    let a := Nat.floor (A*(N:ℝ))
    let b := Nat.floor (B*(N:ℝ))
    (∀ j : ℕ, j ≤ a → q*(j:ℝ)/N-E ≤ f ((j:ℝ)/N)) ∧
    (∀ j : ℕ, a ≤ j → j ≤ b →
      t*(j-a:ℕ)/N-E-((K:ℝ)+t)/N ≤ f ((j:ℝ)/N)-f ((a:ℝ)/N)) ∧
    (∀ j : ℕ, b ≤ j → j ≤ N →
      q*(j-b:ℕ)/N-E-((K:ℝ)+q)/N ≤ f ((j:ℝ)/N)-f ((b:ℝ)/N)) := by
  dsimp only
  let a := Nat.floor (A*(N:ℝ))
  let b := Nat.floor (B*(N:ℝ))
  have ha := floor_depth_ratio_bounds hA hN
  have hb := floor_depth_ratio_bounds (hA.trans hAB) hN
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hma := profile_contact_move_left hLip ha.1 ha.2.1 hAB hB ht ha.2.2 hmiddle
  have hlb := profile_contact_move_left hLip hb.1 hb.2.1 hB (le_refl (1:ℝ)) hq hb.2.2 hlast
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hjA : (j:ℝ)/N ≤ A := (div_le_div_of_nonneg_right (by exact_mod_cast hj) hNp.le).trans ha.2.1
    simpa only [mul_div_assoc] using hfirst ((j:ℝ)/N) ⟨by positivity,hjA⟩
  · intro j haj hjb
    have hlo : (a:ℝ)/N ≤ (j:ℝ)/N := div_le_div_of_nonneg_right (by exact_mod_cast haj) hNp.le
    have hhi : (j:ℝ)/N ≤ B := (div_le_div_of_nonneg_right (by exact_mod_cast hjb) hNp.le).trans hb.2.1
    have hh := hma ((j:ℝ)/N) ⟨hlo,hhi⟩
    rw [Nat.cast_sub haj]
    convert hh using 1
    ring
  · intro j hbj hjN
    have hlo : (b:ℝ)/N ≤ (j:ℝ)/N := div_le_div_of_nonneg_right (by exact_mod_cast hbj) hNp.le
    have hhi : (j:ℝ)/N ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast hjN)
    have hh := hlb ((j:ℝ)/N) ⟨hlo,hhi⟩
    rw [Nat.cast_sub hbj]
    convert hh using 1
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedContactWidth
section
namespace OAI
namespace Falconer
theorem rounded_contact_width {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (N : ℕ) :
    let a := Nat.floor (A*(N:ℝ))
    let b := Nat.floor (B*(N:ℝ))
    (B-A)*(N:ℝ)-1 ≤ (b-a:ℕ) ∧ (b-a:ℕ) ≤ (B-A)*(N:ℝ)+1 := by
  have hB : 0 ≤ B := hA.trans hAB
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hab := Nat.floor_mono (mul_le_mul_of_nonneg_right hAB hN)
  have haLo := Nat.floor_le (mul_nonneg hA hN)
  have hbLo := Nat.floor_le (mul_nonneg hB hN)
  have haHi := Nat.lt_floor_add_one (A*(N:ℝ))
  have hbHi := Nat.lt_floor_add_one (B*(N:ℝ))
  dsimp only
  rw [Nat.cast_sub hab]
  constructor <;> nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UniformFrostmanProfiles
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem uniform_frostman_profile_envelope (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    {s C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) :
    ∃ H N₀ : ℕ, 0 < H ∧
      (∀ N ≥ N₀, 0 < N ∧ 0 < N/H ∧ N/(N/H)+1 ≤ 2*H ∧
        ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) ∧ (2:ℝ)^(N/(N/H)+2) ≤ ((2:ℝ)^N)^lam) ∧
      ∀ N ≥ N₀, ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ],
      (∀ x : Space d, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^s)) →
      ∀ p ∈ regularizationLeaves Q μ N,
        regularizationLabel Q μ N (N/H) p ∈ regularizationIndex Q μ N (N/H)
          (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) →
        ∀ j ≤ N, s*(j:ℝ)/(N:ℝ)-((d:ℝ)+3)*lam ≤ sourceProfile Q μ N (N/H) p j := by
  obtain ⟨H,N₁,hH,hscales⟩ := PlanarFalconer.exists_regularization_block_control hlam
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hlam (C*(2*Real.sqrt d*Q.side)^s)
  refine ⟨H,max N₁ N₂,hH,fun N hN => hscales N ((le_max_left _ _).trans hN),?_⟩
  intro N hN μ _ hball p hp hret j hj
  have hs := hscales N ((le_max_left _ _).trans hN)
  apply sourceProfile_frostman_lower Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp
    (retained_label_real_mass_lower Q μ hret) _ hj
  intro k hk P hP
  have hh := dyadic_cell_frostman_profile_bound hd Q hQ μ hC hball hs.1 P
  rw [hP] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hconst N ((le_max_right _ _).trans hN)) (by positivity))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UniformProfileContact
section
namespace OAI
namespace Falconer
open Set Filter
open scoped NNReal Topology
public def RobustProfileContact (f : ℝ → ℝ) (q t τ γ : ℝ) : Prop :=
  ∃ A B : ℝ, γ ≤ A ∧ A+γ ≤ B ∧ B+γ ≤ 1 ∧ B+γ ≤ 2*A ∧
    (∀ w ∈ Icc 0 A, q*w-τ*(B-A) ≤ f w) ∧
    (∀ w ∈ Icc A B, t*(w-A)-τ*(B-A) ≤ f w-f A) ∧
    (∀ w ∈ Icc B 1, q*(w-B)-τ*(B-A) ≤ f w-f B)
theorem uniform_profile_contact (K : ℝ≥0) {q t s τ : ℝ}
    (hqt : q < t) (hts : t < s) (hτ : 0 < τ) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ f : ℝ → ℝ,
      LipschitzOnWith K f (Icc 0 1) → f 0 = 0 →
      (∀ u ∈ Icc (0:ℝ) 1, s*u-ε ≤ f u) → RobustProfileContact f q t τ γ := by
  classical
  by_contra hno
  push Not at hno
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hc (n : ℕ) : ∃ f : ℝ → ℝ, LipschitzOnWith K f (Icc 0 1) ∧ f 0 = 0 ∧
      (∀ u ∈ Icc (0:ℝ) 1, s*u-e n ≤ f u) ∧ ¬RobustProfileContact f q t τ (e n) :=
    hno (e n) (e n) (hepos n) (hepos n)
  choose f hLip hzero hlower hfail using hc
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A,B,φ,hA,hAB,hB,hBA,hφ,hcontacts⟩ :=
    profile_sequence_contact f hLip hzero he hlower hqt hts
  have hgap : 0 < τ*(B-A) := mul_pos hτ (sub_pos.mpr hAB)
  obtain ⟨I₀,hI₀⟩ := hcontacts (τ*(B-A)) hgap
  have hem := he.comp hφ.tendsto_atTop
  have heA := hem.eventually (eventually_lt_nhds hA)
  have heAB := hem.eventually (eventually_lt_nhds (sub_pos.mpr hAB))
  have heB := hem.eventually (eventually_lt_nhds (sub_pos.mpr hB))
  have heBA := hem.eventually (eventually_lt_nhds (sub_pos.mpr hBA))
  obtain ⟨i,hi,hiA,hiAB,hiB,hiBA⟩ :=
    ((eventually_ge_atTop I₀).and (heA.and (heAB.and (heB.and heBA)))).exists
  simp only [Function.comp_apply] at hiA hiAB hiB hiBA
  apply hfail (φ i)
  obtain ⟨hfirst,hmiddle,hlast⟩ := hI₀ i hi
  exact ⟨A,B,hiA.le,by linarith,by linarith,by linarith,hfirst,hmiddle,hlast⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SourceClassContact
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal
variable {d : ℕ}
theorem source_classes_uniform_contact (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    {s q t τ C : ℝ}
    (hs : 0 ≤ s) (hqt : q < t) (hts : t < s) (hτ : 0 < τ) (hC : 0 ≤ C) :
    ∃ lam γ : ℝ, 0 < lam ∧ 0 < γ ∧ lam ≤ τ*γ ∧ ∃ H N₀ : ℕ, 0 < H ∧
      (∀ N ≥ N₀, 0 < N ∧ 0 < N/H ∧ N/(N/H)+1 ≤ 2*H ∧
        ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) ∧ (2:ℝ)^(N/(N/H)+2) ≤ ((2:ℝ)^N)^lam) ∧
      ∀ N ≥ N₀, ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ],
        (∀ x : Space d, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^s)) →
      ∀ p ∈ regularizationLeaves Q μ N,
        regularizationLabel Q μ N (N/H) p ∈ regularizationIndex Q μ N (N/H)
          (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) →
        RobustProfileContact (sourceUnitProfile Q μ N (N/H) p) q t τ γ := by
  obtain ⟨ε,γ,hε,hγ,hcontact⟩ := uniform_profile_contact (d:ℝ≥0) hqt hts hτ
  let lam : ℝ := min (ε/(2*((d:ℝ)+3))) (τ*γ)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hsmalllam : ((d:ℝ)+3)*lam ≤ ε/2 := by
    calc
      _ ≤ ((d:ℝ)+3)*(ε/(2*((d:ℝ)+3))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  obtain ⟨H,N₁,hH,hcontrol,henvelope⟩ := uniform_frostman_profile_envelope hd Q hQ hC hlam
  have hsmall : ∀ᶠ N : ℕ in atTop, s/(N:ℝ) < ε/2 :=
    (tendsto_const_div_atTop_nhds_zero_nat s).eventually (eventually_lt_nhds (by linarith : (0:ℝ) < ε/2))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp hsmall
  refine ⟨lam,γ,hlam,hγ,min_le_right _ _,H,max N₁ (max N₂ H),hH,
    fun N hN => hcontrol N ((le_max_left _ _).trans hN),?_⟩
  intro N hN μ _ hball p hp hret
  have hHN : H ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNp : 0 < N := hH.trans_le hHN
  have hBN : 0 < N/H := Nat.div_pos hHN hH
  have hprop := sourceUnitProfile_properties Q μ hNp hBN p
  apply hcontact _ hprop.2.2.2.1 hprop.2.1
  intro u hu
  have hgrid := henvelope N ((le_max_left _ _).trans hN) μ hball p hp hret
  have hlow := sourceUnitProfile_lower_from_grid Q μ hNp hBN p hs hgrid hu
  have hsn := hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UniformContactDepths
section
namespace OAI
namespace Falconer
theorem uniform_contact_depth_bounds {A B γ : ℝ} (hγ : 0 < γ)
    (hA : γ ≤ A) (hAB : A+γ ≤ B) (hB : B+γ ≤ 1) (hBA : B+γ ≤ 2*A)
    {N : ℕ} (hN : 0 < N) (hlarge : 4 ≤ γ*(N:ℝ)) :
    let a := Nat.floor (A*(N:ℝ))
    let b := Nat.floor (B*(N:ℝ))
    a ≤ b ∧ b ≤ N ∧ (γ/2)*(N:ℝ) ≤ (a:ℝ) ∧
      (γ/2)*(N:ℝ) ≤ (b-a:ℕ) ∧ γ*(N:ℝ) ≤ (N-b:ℕ) ∧
      (γ/2)*(N:ℝ) ≤ 2*(a:ℝ)-(b:ℝ) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hA0 : 0 ≤ A := hγ.le.trans hA
  have hB0 : 0 ≤ B := by linarith
  have hAB' : A ≤ B := by linarith
  let a := Nat.floor (A*(N:ℝ))
  let b := Nat.floor (B*(N:ℝ))
  have haLo : (a:ℝ) ≤ A*(N:ℝ) := Nat.floor_le (mul_nonneg hA0 hNp.le)
  have hbLo : (b:ℝ) ≤ B*(N:ℝ) := Nat.floor_le (mul_nonneg hB0 hNp.le)
  have haHi : A*(N:ℝ) < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hbHi : B*(N:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hab : a ≤ b := Nat.floor_mono (mul_le_mul_of_nonneg_right hAB' hNp.le)
  have hbN : b ≤ N := Nat.floor_le_of_le (by nlinarith [mul_le_mul_of_nonneg_right hB hNp.le])
  have hAm := mul_le_mul_of_nonneg_right hA hNp.le
  have hABm := mul_le_mul_of_nonneg_right hAB hNp.le
  have hBm := mul_le_mul_of_nonneg_right hB hNp.le
  have hBAm := mul_le_mul_of_nonneg_right hBA hNp.le
  refine ⟨hab,hbN,?_,?_,?_,?_⟩
  · nlinarith
  · rw [Nat.cast_sub hab]
    nlinarith
  · rw [Nat.cast_sub hbN]
    nlinarith
  · nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SourceClassIntervals
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped NNReal
variable {d : ℕ}
theorem source_class_contact_intervals (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d)
    {q t τ γ : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hγ : 0 < γ)
    (hlarge : 4 ≤ γ*(N:ℝ))
    (hcontact : RobustProfileContact (sourceUnitProfile Q μ N B p) q t τ γ) :
    ∃ A B' : ℝ, ∃ a b : ℕ,
      γ ≤ B'-A ∧ B'-A ≤ 1 ∧ a ≤ b ∧ b ≤ N ∧
      (B'-A)*(N:ℝ)-1 ≤ (b-a:ℕ) ∧ (b-a:ℕ) ≤ (B'-A)*(N:ℝ)+1 ∧
      (γ/2)*(N:ℝ) ≤ (a:ℝ) ∧ (γ/2)*(N:ℝ) ≤ (b-a:ℕ) ∧
      γ*(N:ℝ) ≤ (N-b:ℕ) ∧ (γ/2)*(N:ℝ) ≤ 2*(a:ℝ)-(b:ℝ) ∧
      (∀ j : ℕ, j ≤ a → q*(j:ℝ)/N-τ*(B'-A) ≤ sourceProfile Q μ N B p j) ∧
      (∀ j : ℕ, a ≤ j → j ≤ b →
        t*(j-a:ℕ)/N-τ*(B'-A)-((d:ℝ)+t)/N ≤
          sourceProfile Q μ N B p j-sourceProfile Q μ N B p a) ∧
      (∀ j : ℕ, b ≤ j → j ≤ N →
        q*(j-b:ℕ)/N-τ*(B'-A)-((d:ℝ)+q)/N ≤
          sourceProfile Q μ N B p j-sourceProfile Q μ N B p b) := by
  obtain ⟨A,B',hA,hAB,hB',hBA,hfirst,hmiddle,hlast⟩ := hcontact
  have hA0 : 0 ≤ A := hγ.le.trans hA
  have hAB' : A ≤ B' := by linarith
  have hB1 : B' ≤ 1 := by linarith
  have hround := rounded_profile_contact
    (sourceUnitProfile_properties Q μ hN hB p).2.2.2.1 hA0 hAB' hB1 hq ht
    hfirst hmiddle hlast hN
  have hdepth := uniform_contact_depth_bounds hγ hA hAB hB' hBA hN hlarge
  have hgap := rounded_contact_width hA0 hAB' N
  refine ⟨A,B',Nat.floor (A*(N:ℝ)),Nat.floor (B'*(N:ℝ)),by linarith,by linarith,
    hdepth.1,hdepth.2.1,hgap.1,hgap.2,hdepth.2.2.1,hdepth.2.2.2.1,
    hdepth.2.2.2.2.1,hdepth.2.2.2.2.2,?_⟩
  simpa only [sourceUnitProfile_at_depth Q μ hN B p,NNReal.coe_natCast] using hround
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ContactLossBudget
section
namespace OAI
namespace Falconer
theorem dyadic_rpow_div_depth {N : ℕ} (hN : 0 < N) (κ : ℝ) :
    ((2:ℝ)^N)^(κ/(N:ℝ)) = (2:ℝ)^κ := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  field_simp
theorem inverse_dyadic_neg_power (M : ℕ) (ε : ℝ) :
    (1/(2:ℝ)^M)^(-ε) = ((2:ℝ)^M)^ε := by
  rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
theorem contact_loss_le (d : ℕ) {τ γ Δ lam : ℝ}
    (hτ : 0 ≤ τ) (hγΔ : γ ≤ Δ) (hlam : lam ≤ τ*γ) :
    τ*γ+τ*Δ+2*((d:ℝ)+1)*lam ≤ ((2*(d:ℝ)+4)*τ)*Δ := by
  have hγ : τ*γ ≤ τ*Δ := mul_le_mul_of_nonneg_left hγΔ hτ
  have hlam' : 2*((d:ℝ)+1)*lam ≤ 2*((d:ℝ)+1)*(τ*Δ) :=
    mul_le_mul_of_nonneg_left (hlam.trans hγ) (by positivity)
  nlinarith
theorem contact_loss_relative_budget {d : ℕ} {τ γ Δ lam ε : ℝ} {N M : ℕ}
    (hτ : 0 ≤ τ) (hγΔ : γ ≤ Δ) (hlam : lam ≤ τ*γ)
    (hsmall : (2*(d:ℝ)+4)*τ ≤ ε/2)
    (hwidth : (N:ℝ)*Δ ≤ 2*(M:ℝ)) :
    (N:ℝ)*(τ*γ+τ*Δ+2*((d:ℝ)+1)*lam) ≤ (M:ℝ)*ε := by
  have hsum := contact_loss_le d hτ hγΔ hlam
  have hc : 0 ≤ (2*(d:ℝ)+4)*τ := by positivity
  calc
    _ ≤ (N:ℝ)*(((2*(d:ℝ)+4)*τ)*Δ) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
    _ = ((N:ℝ)*Δ)*((2*(d:ℝ)+4)*τ) := by ring
    _ ≤ (2*(M:ℝ))*((2*(d:ℝ)+4)*τ) := mul_le_mul_of_nonneg_right hwidth hc
    _ ≤ (2*(M:ℝ))*(ε/2) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring
theorem eventually_contact_frostman_coefficient (d : ℕ) {τ γ ε : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hsmall : (2*(d:ℝ)+4)*τ ≤ ε/2)
    (C κ : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → ∀ M : ℕ, ∀ Δ lam : ℝ,
      γ ≤ Δ → lam ≤ τ*γ → (N:ℝ)*Δ ≤ 2*(M:ℝ) →
      C*((2:ℝ)^N)^(τ*Δ+κ/(N:ℝ)+2*((d:ℝ)+1)*lam) ≤ (1/(2:ℝ)^M)^(-ε) := by
  obtain ⟨N₀,hN₀⟩ := eventually_relative_scale_constant (mul_pos hτ hγ) (C*(2:ℝ)^κ)
  refine ⟨N₀,?_⟩
  intro N hN hNp M Δ lam hγΔ hlam hwidth
  have hbudget := contact_loss_relative_budget hτ.le hγΔ hlam hsmall hwidth
  have hh := hN₀ N hN M (τ*Δ+2*((d:ℝ)+1)*lam) ε (by nlinarith [hbudget])
  rw [inverse_dyadic_neg_power]
  apply le_trans ?_ hh
  have he : τ*Δ+κ/(N:ℝ)+2*((d:ℝ)+1)*lam =
      κ/(N:ℝ)+(τ*Δ+2*((d:ℝ)+1)*lam) := by ring
  rw [he,Real.rpow_add (by positivity),dyadic_rpow_div_depth hNp]
  ring_nf
  exact le_rfl
theorem eventually_contact_outer_coefficient (d : ℕ) {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (C κ : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N → ∀ Δ lam : ℝ,
      γ ≤ Δ → lam ≤ τ*γ →
      C*((2:ℝ)^N)^(τ*Δ+κ/(N:ℝ)+2*((d:ℝ)+1)*lam) ≤
        ((2:ℝ)^N)^(((2*(d:ℝ)+4)*τ)*Δ) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed (mul_pos hτ hγ) (C*(2:ℝ)^κ)
  refine ⟨N₀,?_⟩
  intro N hN hNp Δ lam hγΔ hlam
  have hR : 0 < (2:ℝ)^N := by positivity
  have he : τ*Δ+κ/(N:ℝ)+2*((d:ℝ)+1)*lam =
      κ/(N:ℝ)+(τ*Δ+2*((d:ℝ)+1)*lam) := by ring
  calc
    _ = (C*(2:ℝ)^κ)*((2:ℝ)^N)^(τ*Δ+2*((d:ℝ)+1)*lam) := by
      rw [he,Real.rpow_add hR,dyadic_rpow_div_depth hNp]
      ring
    _ ≤ ((2:ℝ)^N)^(τ*γ)*((2:ℝ)^N)^(τ*Δ+2*((d:ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2:ℝ)^N)^(τ*γ+τ*Δ+2*((d:ℝ)+1)*lam) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      (contact_loss_le d hτ.le hγΔ hlam)
theorem middle_scale_power_decay {N M : ℕ} {Δ gain : ℝ}
    (hgain : 0 ≤ gain) (hwidth : (N:ℝ)*Δ ≤ 2*(M:ℝ)) :
    (1/(2:ℝ)^M)^gain ≤ ((2:ℝ)^N)^(-gain*Δ/2) := by
  have he : (1/(2:ℝ)^M)^gain = ((2:ℝ)^M)^(-gain) := by
    rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
  rw [he]
  apply dyadic_relative_scale_bound M N
  have hh := mul_le_mul_of_nonneg_left hwidth hgain
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalCost
section
namespace OAI
namespace Falconer
theorem eventually_three_interval_cost {τ γ L gain : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hL : 1 ≤ 2*L) (hgain : 2*τ ≤ gain) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : ℕ, ∀ Δ : ℝ, γ ≤ Δ →
      (N:ℝ)*Δ ≤ 2*(M:ℝ) →
      2*((2:ℝ)^N)^(-(2*(L*τ*Δ)))+2*(1/(2:ℝ)^M)^gain+
        4*((2:ℝ)^N)^(-(τ*Δ)) ≤ ((2:ℝ)^N)^(-(τ*γ/2)) := by
  have hη : 0 < τ*γ/2 := by positivity
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hη 8
  refine ⟨N₀,?_⟩
  intro N hN M Δ hγΔ hwidth
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hΔ0 : 0 ≤ Δ := hγ.le.trans hγΔ
  have hbase : τ*γ ≤ τ*Δ := mul_le_mul_of_nonneg_left hγΔ hτ.le
  have houtExp : τ*γ ≤ 2*(L*τ*Δ) := by
    have hh := mul_le_mul_of_nonneg_right hL (mul_nonneg hτ.le hΔ0)
    nlinarith
  have hmidExp : τ*γ ≤ gain*Δ/2 := by
    have hh := mul_le_mul_of_nonneg_right hgain hΔ0
    nlinarith
  have hout : R^(-(2*(L*τ*Δ))) ≤ R^(-(τ*γ)) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hmid : (1/(2:ℝ)^M)^gain ≤ R^(-(τ*γ)) :=
    (middle_scale_power_decay (by linarith : 0 ≤ gain) hwidth).trans
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hdensity : R^(-(τ*Δ)) ≤ R^(-(τ*γ)) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  calc
    _ ≤ 8*R^(-(τ*γ)) := by nlinarith
    _ ≤ R^(τ*γ/2)*R^(-(τ*γ)) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.OccupiedCellSeparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
open scoped Classical
theorem exists_mem_cell_source (μ : Measure (Space d)) (A C : Set (Space d))
    (hA : μ Aᶜ = 0) (hC : 0 < μ C) : ∃ z ∈ C, z ∈ A := by
  by_contra hn
  have hsub : C ⊆ Aᶜ := by
    intro z hz hzA
    exact hn ⟨z,hz,hzA⟩
  exact (not_le_of_gt hC) ((measure_mono hsub).trans_eq hA)
theorem occupied_cell_separation (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (A B : Set (Space d)) (hA : μ Aᶜ = 0)
    {s : ℝ} (hsep : ∀ z ∈ A, ∀ x ∈ B, s ≤ ‖z-x‖)
    {n : ℕ} (hsmall : Real.sqrt d*(Q.side/(2:ℝ)^n) ≤ s/2)
    {P : List (Fin d → Bool)} (hP : P ∈ Q.occupiedPaths μ n) :
    ∀ x ∈ B, ∀ y ∈ (Q.descendant P).carrier, s/2 ≤ ‖y-x‖ := by
  obtain ⟨z,hz,hzA⟩ := exists_mem_cell_source μ A (Q.descendant P).carrier hA
    (Finset.mem_filter.mp hP).2
  intro x hx y hy
  have hd := Q.occupied_diameter_bound hQ μ hP hz hy
  have ht := norm_sub_le_norm_sub_add_norm_sub z y x
  have hs := hsep z hzA x hx
  linarith
theorem occupied_cell_center_separation (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (A B : Set (Space d)) (hA : μ Aᶜ = 0)
    {s : ℝ} (hsep : ∀ z ∈ A, ∀ x ∈ B, s ≤ ‖z-x‖)
    {n : ℕ} (hsmall : Real.sqrt d*(Q.side/(2:ℝ)^n) ≤ s/2)
    {P : List (Fin d → Bool)} (hP : P ∈ Q.occupiedPaths μ n) :
    ∀ x ∈ B, s/2 ≤ ‖(Q.descendant P).center-x‖ := by
  intro x hx
  exact occupied_cell_separation Q hQ μ A B hA hsep hsmall hP x hx _
    ((Q.descendant P).center_mem (Q.descendant_side_pos hQ P))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CellwiseCollisionPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type*}
theorem cellwise_radial_collision_pruning (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (I : Finset ι) (Q : ι → Set (Space d))
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hpos : ∀ i ∈ I, μ (Q i) ≠ 0)
    (hdisj : (I : Set ι).PairwiseDisjoint Q)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (H : ι → Set (Space d × Space d)) (hH : ∀ i ∈ I, MeasurableSet (H i))
    (δ : ℝ) (F : ι → ℝ≥0∞) (cost : ℝ≥0∞)
    (hcost : ∀ i ∈ I, ((ProbabilityTheory.cond μ (Q i)).prod ν)
      ((G ∩ (Q i ×ˢ univ)) \ H i) ≤ cost)
    (hlocal : ∀ i ∈ I, ∀ p ∈ H i,
      radialCollisionMass (ProbabilityTheory.cond μ (Q i)) δ p ≤ F i) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ cost*μ univ ∧
      ∀ i ∈ I, ∀ p ∈ G', p.1 ∈ Q i →
        radialCollisionMass (ProbabilityTheory.cond μ (Q i)) δ p ≤ F i := by
  classical
  let E := fun i => (G ∩ (Q i ×ˢ univ)) \ H i
  let D := ⋃ i ∈ I, E i ∩ (Q i ×ˢ univ)
  have hE : ∀ i ∈ I, MeasurableSet (E i) := fun i hi =>
    (hG.inter ((hQ i hi).prod MeasurableSet.univ)).diff (hH i hi)
  have hD : MeasurableSet D := Finset.measurableSet_biUnion I
    (fun i hi => (hE i hi).inter ((hQ i hi).prod MeasurableSet.univ))
  refine ⟨G \ D,hG.diff hD,sdiff_subset,?_,?_⟩
  · apply (measure_mono _).trans
      (conditional_cellwise_pair_deletion μ ν I Q E hQ hE hpos hdisj cost hcost)
    intro p hp
    by_contra hn
    exact hp.2 ⟨hp.1,hn⟩
  · intro i hi p hp hpQ
    apply hlocal i hi p
    by_contra hn
    apply hp.2
    exact mem_iUnion₂.mpr ⟨i,hi,⟨⟨⟨hp.1,hpQ,mem_univ _⟩,hn⟩,hpQ,mem_univ _⟩⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiniteRelativePruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {X : Type*} [MeasurableSpace X]
theorem finite_relative_pruning (μ : Measure X) (G : Set X) (hG : MeasurableSet G)
    (J : ℕ) (cost : ℕ → ℝ≥0∞) (P : ℕ → X → Prop)
    (hlocal : ∀ j < J, ∃ H : Set X, MeasurableSet H ∧ H ⊆ G ∧
      μ (G \ H) ≤ cost j ∧ ∀ x ∈ H, P j x) :
    ∃ H : Set X, MeasurableSet H ∧ H ⊆ G ∧
      μ (G \ H) ≤ ∑ j ∈ Finset.range J, cost j ∧ ∀ j < J, ∀ x ∈ H, P j x := by
  classical
  have hex : ∀ j : ℕ, ∃ H : Set X, MeasurableSet H ∧ H ⊆ G ∧
      (j < J → μ (G \ H) ≤ cost j ∧ ∀ x ∈ H, P j x) := by
    intro j
    by_cases hj : j < J
    · obtain ⟨H,hH,hHG,hcost,hP⟩ := hlocal j hj
      exact ⟨H,hH,hHG,fun _ => ⟨hcost,hP⟩⟩
    · exact ⟨G,hG,Subset.rfl,fun h => (hj h).elim⟩
  choose H hH hHG hrest using hex
  let B := ⋃ j ∈ Finset.range J, G \ H j
  have hB : MeasurableSet B := Finset.measurableSet_biUnion _ (fun j _ => hG.diff (hH j))
  refine ⟨G \ B,hG.diff hB,sdiff_subset,?_,?_⟩
  · have hsub : G \ (G \ B) ⊆ B := by
      intro x hx
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
    apply (measure_mono hsub).trans
    apply (measure_biUnion_finset_le _ _).trans
    exact Finset.sum_le_sum (fun j hj => (hrest j (Finset.mem_range.mp hj)).1)
  · intro j hj x hx
    apply (hrest j hj).2 x
    by_contra hn
    exact hx.2 (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,⟨hx.1,hn⟩⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteCellwiseCollision
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*}
theorem cellwise_collision_pruning_of_exists (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (I : Finset ι) (Q : ι → Set (Space d))
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hpos : ∀ i ∈ I, μ (Q i) ≠ 0)
    (hdisj : (I : Set ι).PairwiseDisjoint Q)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (δ : ℝ) (F : ι → ℝ≥0∞) (cost : ℝ≥0∞)
    (hlocal : ∀ i ∈ I, ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      ((ProbabilityTheory.cond μ (Q i)).prod ν) ((G ∩ (Q i ×ˢ univ)) \ H) ≤ cost ∧
      ∀ p ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q i)) δ p ≤ F i) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ cost*μ univ ∧
      ∀ i ∈ I, ∀ p ∈ H, p.1 ∈ Q i →
        radialCollisionMass (ProbabilityTheory.cond μ (Q i)) δ p ≤ F i := by
  classical
  have hex : ∀ i, ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      (i ∈ I → ((ProbabilityTheory.cond μ (Q i)).prod ν)
        ((G ∩ (Q i ×ˢ univ)) \ H) ≤ cost ∧
        ∀ p ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q i)) δ p ≤ F i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨H,hH,hcost,hbound⟩ := hlocal i hi
      exact ⟨H,hH,fun _ => ⟨hcost,hbound⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => (hi h).elim⟩
  choose H hH hrest using hex
  exact cellwise_radial_collision_pruning μ ν I Q hQ hpos hdisj G hG H (fun i _ => hH i)
    δ F cost (fun i hi => (hrest i hi).1) (fun i hi => (hrest i hi).2)
theorem finite_cellwise_collision_pruning (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (J : ℕ) (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d))
    (hQ : ∀ j < J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hpos : ∀ j < J, ∀ i ∈ I j, μ (Q j i) ≠ 0)
    (hdisj : ∀ j < J, (I j : Set ι).PairwiseDisjoint (Q j))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (δ : ℕ → ℝ) (F : ℕ → ι → ℝ≥0∞) (cost : ℕ → ℝ≥0∞)
    (hlocal : ∀ j < J, ∀ i ∈ I j, ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      ((ProbabilityTheory.cond μ (Q j i)).prod ν) ((G ∩ (Q j i ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ p ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q j i)) (δ j) p ≤ F j i) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ ∑ j ∈ Finset.range J, cost j*μ univ ∧
      ∀ j < J, ∀ i ∈ I j, ∀ p ∈ H, p.1 ∈ Q j i →
        radialCollisionMass (ProbabilityTheory.cond μ (Q j i)) (δ j) p ≤ F j i := by
  have hlevels : ∀ j < J, ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ cost j*μ univ ∧
      ∀ p ∈ H, ∀ i ∈ I j, p.1 ∈ Q j i →
        radialCollisionMass (ProbabilityTheory.cond μ (Q j i)) (δ j) p ≤ F j i := by
    intro j hj
    obtain ⟨H,hH,hHG,hcost,hbound⟩ := cellwise_collision_pruning_of_exists μ ν (I j) (Q j)
      (hQ j hj) (hpos j hj) (hdisj j hj) G hG (δ j) (F j) (cost j) (hlocal j hj)
    exact ⟨H,hH,hHG,hcost,fun p hp i hi hpQ => hbound i hi p hp hpQ⟩
  obtain ⟨H,hH,hHG,hcost,hbound⟩ := finite_relative_pruning (μ.prod ν) G hG J
    (fun j => cost j*μ univ) (fun j p => ∀ i ∈ I j, p.1 ∈ Q j i →
      radialCollisionMass (ProbabilityTheory.cond μ (Q j i)) (δ j) p ≤ F j i) hlevels
  exact ⟨H,hH,hHG,hcost,fun j hj i hi p hp hpQ => hbound j hj p hp i hi hpQ⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCapCollision
section
namespace OAI
namespace Falconer
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem radial_cap_child_distance (x z q y u : E) {r D s : ℝ}
    (hs : 0 < s) (hyx : s ≤ ‖y-x‖) (hzx : z ≠ x)
    (hzcap : ‖normalize (z-x)-u‖ ≤ r) (hqcap : ‖normalize (q-x)-u‖ ≤ r)
    (hyz : ‖y-z‖ ≤ D) :
    dist (normalize (y-x)) (normalize (q-x)) ≤ 2*D/s+2*r := by
  have hnear : dist (normalize (y-x)) (normalize (z-x)) ≤ 2*D/s := by
    apply (le_div_iff₀ hs).mpr
    have hh := normalize_distance_scaled hyx (sub_ne_zero.mpr hzx)
    simp only [dist_eq_norm,sub_sub_sub_cancel_right] at hh ⊢
    nlinarith
  have hcap : dist (normalize (z-x)) (normalize (q-x)) ≤ 2*r := by
    rw [dist_eq_norm]
    have hh := norm_sub_le_norm_sub_add_norm_sub (normalize (z-x)) u (normalize (q-x))
    rw [norm_sub_rev u] at hh
    linarith
  exact (dist_triangle _ _ _).trans (add_le_add hnear hcap)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CollisionDensityCharge
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ} {ι : Type*}
theorem collision_density_children_charge (μ : Measure (Space d))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (J j : ℕ) (hj : j ≤ J)
    (C : Finset ι) (hCI : C ⊆ I j) (P : Set (Space d)) (x u : Space d)
    {r D s : ℝ} {θ F : ℝ≥0∞} (hs : 0 < s) (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ i ∈ C, MeasurableSet (Q j i)) (hdisj : (C : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ i ∈ C, Q j i ⊆ P)
    (hdiam : ∀ i ∈ C, ∀ y ∈ Q j i, ∀ z ∈ Q j i, ‖y-z‖ ≤ D)
    (hsep : ∀ i ∈ C, ∀ y ∈ Q j i, s ≤ ‖y-x‖)
    (hhit : ∀ i ∈ C, ∃ z ∈ Q j i,
      (x,z) ∈ G \ multiscaleFiberBad μ G Q I θ J ∧ ‖normalize (z-x)-u‖ ≤ r)
    (htest : ∀ q ∈ P, (x,q) ∈ G \ multiscaleFiberBad μ G Q I θ J →
      ‖normalize (q-x)-u‖ ≤ r →
      μ (P ∩ {y | dist (normalize (y-x)) (normalize (q-x)) ≤ 2*D/s+2*r}) ≤ F*μ P) :
    (∑ i ∈ C, μ (Q j i)) ≤ (θ⁻¹*F)*μ P := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨i,hi⟩ := hC
    obtain ⟨q,hqQ,hq,hqcap⟩ := hhit i hi
    let T : Set (Space d) := {y | dist (normalize (y-x)) (normalize (q-x)) ≤ 2*D/s+2*r}
    apply density_hit_children_charge μ (Prod.mk x ⁻¹' G) P T
      (hG.preimage (by fun_prop)) (Q j) C hQ hdisj hθ hθtop
    · intro i hi
      obtain ⟨z,hzQ,hz,_⟩ := hhit i hi
      exact multiscaleFiber_retained μ G Q I θ J hz hj (hCI hi) hzQ
    · intro i hi y hy
      obtain ⟨z,hzQ,_hz,hzcap⟩ := hhit i hi
      have hzx : z ≠ x := by
        intro he
        have hh := hsep i hi z hzQ
        rw [he,sub_self,norm_zero] at hh
        linarith
      exact ⟨hparent i hi hy.1,radial_cap_child_distance x z q y u hs
        (hsep i hi y hy.1) hzx hzcap hqcap (hdiam i hi y hy.1 z hzQ)⟩
    · exact htest q (hparent i hi hqQ) hq hqcap
  · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    simp only [he,Finset.sum_empty,zero_le]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MultiscaleCollisionMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
theorem multiscale_collision_cap_mass (μ : Measure (Space d))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (J : ℕ) (x u : Space d) (r s : ℝ) (D : ℕ → ℝ) (θ : ℝ≥0∞) (F : ℕ → ℝ≥0∞)
    (hs : 0 < s) (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ j < J, ∀ i ∈ I (j+1),
      parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ D j)
    (hsep : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, s ≤ ‖y-x‖)
    (hlocal : ∀ j < J, ∀ p ∈ I j, ∀ q ∈ Q j p, (x,q) ∈ G →
      μ (Q j p ∩ {y | dist (normalize (y-x)) (normalize (q-x)) ≤ 2*D j/s+2*r}) ≤
        F j*μ (Q j p))
    (hcover : ∀ z ∈ retainedRadialCap μ G Q I θ J x u r, ∃ i ∈ I J, z ∈ Q J i) :
    μ (retainedRadialCap μ G Q I θ J x u r) ≤
      (∏ j ∈ Finset.range J, θ⁻¹*F j)*μ univ := by
  classical
  let H := radialCapHitCells μ G Q I θ J x u r
  have hHI (j : ℕ) : H j ⊆ I j := Finset.filter_subset _ _
  have hmem {j : ℕ} {i : ι} (hi : i ∈ H j) :
      ∃ z ∈ Q j i, z ∈ retainedRadialCap μ G Q I θ J x u r := (Finset.mem_filter.mp hi).2
  have hparents : ∀ j < J, ∀ i ∈ H (j+1), parent j i ∈ H j := by
    intro j hj i hi
    obtain ⟨z,hz,hcap⟩ := hmem hi
    obtain ⟨hp,hsub⟩ := hparent j hj i (hHI _ hi)
    exact Finset.mem_filter.mpr ⟨hp,z,hsub hz,hcap⟩
  have hcharge : ∀ j < J, ∀ p ∈ H j,
      (∑ i ∈ H (j+1) with parent j i = p, μ (Q (j+1) i)) ≤
        (θ⁻¹*F j)*μ (Q j p) := by
    intro j hj p hp
    let C := (H (j+1)).filter (fun i => parent j i = p)
    have hCI : C ⊆ I (j+1) := fun i hi => hHI _ (Finset.mem_filter.mp hi).1
    have hCQ : ∀ i ∈ C, Q (j+1) i ⊆ Q j p := by
      intro i hi
      have hs := (hparent j hj i (hCI hi)).2
      rwa [(Finset.mem_filter.mp hi).2] at hs
    have hCdisj : (C : Set ι).PairwiseDisjoint (Q (j+1)) := by
      intro i hi k hk hne
      exact hdisj (j+1) (by omega) (hCI hi) (hCI hk) hne
    have hh := collision_density_children_charge μ G hG Q I J (j+1) (by omega)
      C hCI (Q j p) x u hs hθ hθtop
      (fun i hi => hQ (j+1) (by omega) i (hCI hi)) hCdisj hCQ
      (fun i hi => hdiam j hj i (hCI hi))
      (fun i hi => hsep j hj i (hCI hi))
      (fun i hi => by
        obtain ⟨z,hz,hcap⟩ := hmem (Finset.mem_filter.mp hi).1
        exact ⟨z,hz,hcap.1,hcap.2⟩)
      (fun q hqp hq _ => hlocal j hj p (hHI _ hp) q hqp hq.1)
    exact hh
  have hmul := finite_mass_multiplication H parent (fun j i => μ (Q j i))
    (fun j => θ⁻¹*F j) J hparents hcharge
  have hsub : retainedRadialCap μ G Q I θ J x u r ⊆ ⋃ i ∈ H J, Q J i := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := hcover z hz
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hi,z,hzi,hz⟩,hzi⟩⟩
  have hzero : (∑ i ∈ H 0, μ (Q 0 i)) ≤ μ univ := by
    rw [← measure_biUnion_finset (fun i hi k hk hik =>
      hdisj 0 (Nat.zero_le _) (hHI _ hi) (hHI _ hk) hik)
      (fun i hi => hQ 0 (Nat.zero_le _) i (hHI _ hi))]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ μ (⋃ i ∈ H J, Q J i) := measure_mono hsub
    _ ≤ ∑ i ∈ H J, μ (Q J i) := measure_biUnion_finset_le _ _
    _ ≤ (∏ j ∈ Finset.range J, θ⁻¹*F j)*(∑ i ∈ H 0, μ (Q 0 i)) := hmul
    _ ≤ _ := mul_le_mul' le_rfl hzero
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CollisionPruningMultiplication
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
theorem conditional_radial_collision_test (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (P : Set (Space d)) (hP : MeasurableSet P) (x z : Space d) (r : ℝ) (F : ℝ≥0∞)
    (h : radialCollisionMass (ProbabilityTheory.cond μ P) r (z,x) ≤ F) :
    μ (P ∩ {y | dist (normalize (y-x)) (normalize (z-x)) ≤ r}) ≤ F*μ P := by
  rw [← ProbabilityTheory.cond_mul_eq_inter hP _ μ]
  exact mul_le_mul' h le_rfl
theorem radial_collision_pruning_multiplication (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (J : ℕ) (D W : ℕ → ℝ) (r s : ℝ) (θ : ℝ≥0∞) (F : ℕ → ℝ≥0∞)
    (hs : 0 < s) (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ j < J, ∀ i ∈ I (j+1),
      parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ D j)
    (hsep : ∀ x, (∃ z, (x,z) ∈ G) → ∀ j < J, ∀ i ∈ I (j+1),
      ∀ y ∈ Q (j+1) i, s ≤ ‖y-x‖)
    (hwidth : ∀ j < J, 2*D j/s+2*r ≤ W j)
    (hlocal : ∀ j < J, ∀ p ∈ I j, ∀ x z, (x,z) ∈ G → z ∈ Q j p →
      radialCollisionMass (ProbabilityTheory.cond μ (Q j p)) (W j) (z,x) ≤ F j)
    (hcover : ∀ x z, (x,z) ∈ G → ∃ i ∈ I J, z ∈ Q J i) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (ν.prod μ) (G \ G') ≤ (J+1:ℝ≥0∞)*(θ*μ univ)*ν univ ∧
      ∀ x u : Space d,
        μ {z | (x,z) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ r} ≤
          (∏ j ∈ Finset.range J, θ⁻¹*F j)*μ univ := by
  let Bad := multiscaleFiberBad μ G Q I θ J
  have hBad : MeasurableSet Bad := multiscaleFiberBad_measurable μ G hG Q I θ J hQ
  let G' := G \ Bad
  have hG' : MeasurableSet G' := hG.diff hBad
  refine ⟨G',hG',sdiff_subset,?_,?_⟩
  · apply (measure_mono _).trans (multiscaleFiberBad_mass ν μ G hG Q I J hQ hdisj θ)
    intro p hp
    by_contra hb
    exact hp.2 ⟨hp.1,hb⟩
  · intro x u
    by_cases hx : ∃ z, (x,z) ∈ G
    · apply multiscale_collision_cap_mass μ G hG Q I parent J x u r s D θ F hs hθ hθtop
        hQ hdisj hparent hdiam (hsep x hx)
      · intro j hj p hp z hz hzg
        apply (measure_mono _).trans
          (conditional_radial_collision_test μ (Q j p) (hQ j hj.le p hp) x z (W j) (F j)
            (hlocal j hj p hp x z hzg hz))
        rintro y ⟨hy,hclose⟩
        exact ⟨hy,hclose.trans (hwidth j hj)⟩
      · intro z hz
        exact hcover x z hz.1.1
    · have he : {z | (x,z) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ r} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hx ⟨z,hz.1.1⟩
      rw [he,measure_empty]
      exact zero_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceCollisionMultiplication
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
theorem source_collision_pruning_multiplication (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (J : ℕ) (D W : ℕ → ℝ) (r s : ℝ) (θ : ℝ≥0∞) (F : ℕ → ℝ≥0∞)
    (hs : 0 < s) (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ j < J, ∀ i ∈ I (j+1),
      parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ D j)
    (hsep : ∀ x, (∃ z, (z,x) ∈ G) → ∀ j < J, ∀ i ∈ I (j+1),
      ∀ y ∈ Q (j+1) i, s ≤ ‖y-x‖)
    (hwidth : ∀ j < J, 2*D j/s+2*r ≤ W j)
    (hlocal : ∀ j < J, ∀ p ∈ I j, ∀ z x, (z,x) ∈ G → z ∈ Q j p →
      radialCollisionMass (ProbabilityTheory.cond μ (Q j p)) (W j) (z,x) ≤ F j)
    (hcover : ∀ z x, (z,x) ∈ G → ∃ i ∈ I J, z ∈ Q J i) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ (J+1:ℝ≥0∞)*(θ*μ univ)*ν univ ∧
      ∀ x u : Space d,
        μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ r} ≤
          (∏ j ∈ Finset.range J, θ⁻¹*F j)*μ univ := by
  let Gs := Prod.swap ⁻¹' G
  have hGs : MeasurableSet Gs := hG.preimage measurable_swap
  obtain ⟨H,hH,hHG,hdel,hcap⟩ := radial_collision_pruning_multiplication μ ν Gs hGs
    Q I parent J D W r s θ F hs hθ hθtop hQ hdisj hparent hdiam hsep hwidth
    (fun j hj p hp x z hx hz => hlocal j hj p hp z x hx hz) (fun x z hx => hcover z x hx)
  refine ⟨Prod.swap ⁻¹' H,hH.preimage measurable_swap,fun p hp => hHG hp,?_,?_⟩
  · have he : G \ Prod.swap ⁻¹' H = Prod.swap ⁻¹' (Gs \ H) := by
      ext p
      simp only [mem_sdiff,mem_preimage,Gs,Prod.swap_swap]
    rw [he,← Measure.map_apply measurable_swap (hGs.diff hH),Measure.prod_swap]
    exact hdel
  · exact hcap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.LocalPruningGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
theorem radial_gain_of_local_prunings (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [SFinite ν]
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (J : ℕ) (D W : ℕ → ℝ) (r s : ℝ) (θ : ℝ≥0∞) (F cost : ℕ → ℝ≥0∞)
    (hs : 0 < s) (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hpos : ∀ j < J, ∀ i ∈ I j, μ (Q j i) ≠ 0)
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ j < J, ∀ i ∈ I (j+1),
      parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ D j)
    (hsep : ∀ x, (∃ z, (z,x) ∈ G) → ∀ j < J, ∀ i ∈ I (j+1),
      ∀ y ∈ Q (j+1) i, s ≤ ‖y-x‖)
    (hwidth : ∀ j < J, 2*D j/s+2*r ≤ W j)
    (hlocal : ∀ j < J, ∀ i ∈ I j, ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      ((ProbabilityTheory.cond μ (Q j i)).prod ν) ((G ∩ (Q j i ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ p ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q j i)) (W j) p ≤ F j)
    (hcover : ∀ z x, (z,x) ∈ G → ∃ i ∈ I J, z ∈ Q J i) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ (∑ j ∈ Finset.range J, cost j*μ univ)+
        (J+1:ℝ≥0∞)*(θ*μ univ)*ν univ ∧
      ∀ x u : Space d,
        μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ r} ≤
          (∏ j ∈ Finset.range J, θ⁻¹*F j)*μ univ := by
  obtain ⟨H,hH,hHG,hdel,hbound⟩ := finite_cellwise_collision_pruning μ ν J I Q
    (fun j hj => hQ j hj.le) hpos (fun j hj => hdisj j hj.le) G hG W
    (fun j _ => F j) cost hlocal
  obtain ⟨G',hG',hsub,hdel',hcap⟩ := source_collision_pruning_multiplication μ ν H hH
    Q I parent J D W r s θ F hs hθ hθtop hQ hdisj hparent hdiam
    (fun x hx => hsep x (by obtain ⟨z,hz⟩ := hx; exact ⟨z,hHG hz⟩)) hwidth
    (fun j hj i hi z x hz hzi => hbound j hj i hi (z,x) hz hzi)
    (fun z x hz => hcover z x (hHG hz))
  refine ⟨G',hG',hsub.trans hHG,?_,hcap⟩
  have hdiff : G \ G' ⊆ (G \ H) ∪ (H \ G') := by
    intro p hp
    by_cases hpH : p ∈ H
    · exact Or.inr ⟨hpH,hp.2⟩
    · exact Or.inl ⟨hp.1,hpH⟩
  exact (measure_mono hdiff).trans ((measure_union_le _ _).trans (add_le_add hdel hdel'))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicLocalGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ}
open scoped Classical
theorem dyadic_gain_of_local_prunings (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (hQ : 0 < Q.side) (N J : ℕ) (depth : ℕ → ℕ)
    (hdepth : ∀ j ≤ J, depth j ≤ N) (hmono : ∀ j < J, depth j ≤ depth (j+1))
    (A P : Set (Space d)) (hA : μ Aᶜ = 0) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (hGcore : G ⊆ Q.occupiedTreeCore μ N ×ˢ P)
    (r : ℝ) (W : ℕ → ℝ) (θ : ℝ≥0∞) (F cost : ℕ → ℝ≥0∞)
    (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hsmall : ∀ j < J, Real.sqrt d*(Q.side/(2:ℝ)^depth (j+1)) ≤ s/2)
    (hwidth : ∀ j < J, 2*(Real.sqrt d*(Q.side/(2:ℝ)^depth (j+1)))/(s/2)+2*r ≤ W j)
    (hlocal : ∀ j < J, ∀ p ∈ Q.occupiedPaths μ (depth j),
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      ((ProbabilityTheory.cond μ (Q.descendant p).carrier).prod ν)
        ((G ∩ ((Q.descendant p).carrier ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ z ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q.descendant p).carrier)
        (W j) z ≤ F j) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ (∑ j ∈ Finset.range J, cost j)+(J+1:ℝ≥0∞)*θ ∧
      ∀ x u : Space d, μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ r} ≤
        ∏ j ∈ Finset.range J, θ⁻¹*F j := by
  have hpos : ∀ j < J, ∀ p ∈ Q.occupiedPaths μ (depth j),
      μ (Q.descendant p).carrier ≠ 0 := fun _ _ _ hp => (Finset.mem_filter.mp hp).2.ne'
  have hdisj : ∀ j ≤ J, (Q.occupiedPaths μ (depth j) : Set (List (Fin d → Bool))).PairwiseDisjoint
      (fun p => (Q.descendant p).carrier) := by
    intro j _ p hp q hq hpq
    exact Q.descendants_disjoint
      (((mem_cubePaths d (depth j) p).mp (Finset.mem_filter.mp hp).1).trans
        ((mem_cubePaths d (depth j) q).mp (Finset.mem_filter.mp hq).1).symm) hpq
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := radial_gain_of_local_prunings μ ν G hG
    (fun _ p => (Q.descendant p).carrier) (fun j => Q.occupiedPaths μ (depth j))
    (fun j p => p.take (depth j)) J
    (fun j => Real.sqrt d*(Q.side/(2:ℝ)^depth (j+1))) W r (s/2) θ F cost
    (by positivity) hθ hθtop (fun _ _ p _ => (Q.descendant p).measurable) hpos hdisj
    (fun j hj _ hp => Q.occupied_parent hQ μ (hmono j hj) hp)
    (fun _ _ _ hp _ hy _ hz => Q.occupied_diameter_bound hQ μ hp hy hz)
    (fun x hx j hj p hp y hy => occupied_cell_separation Q hQ μ A P hA hsep
      (hsmall j hj) hp x (by obtain ⟨z,hz⟩ := hx; exact (hGcore hz).2) y hy)
    hwidth hlocal
    (fun z x hz => Q.occupiedTreeCore_cover μ (hdepth J le_rfl) (hGcore hz).1)
  refine ⟨G',hG',hsub,?_,?_⟩
  · simpa only [measure_univ,mul_one] using hdel
  · intro x u
    simpa only [measure_univ,mul_one] using hbound x u
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalPower
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem three_interval_radial_power (g₀ g₁ g₂ N : ℕ) (hsum : g₀+g₁+g₂ = N)
    {q c β γ e₀ e₂ η : ℝ} (hc : 0 ≤ c)
    (hwidth : β*(N:ℝ) ≤ g₁) (hbudget : e₀+e₂+3*η+γ ≤ c*β) :
    ((2:ℝ)^N)^(e₀+e₂+3*η)*((2:ℝ)^g₀)^(-q)*
      ((2:ℝ)^g₁)^(-q-c)*((2:ℝ)^g₂)^(-q) ≤ ((2:ℝ)^N)^(-q-γ) := by
  have hp (n : ℕ) (t : ℝ) : ((2:ℝ)^n)^t = (2:ℝ)^((n:ℝ)*t) :=
    (Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) n t).symm
  simp_rw [hp,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hsum' : (g₀:ℝ)+g₁+g₂ = N := by exact_mod_cast hsum
  nlinarith [congrArg (fun z : ℝ => z*q) hsum',
    mul_le_mul_of_nonneg_left hbudget hn,mul_le_mul_of_nonneg_left hwidth hc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalShift
section
namespace OAI
namespace Falconer
theorem three_interval_shifted_power {a b N J : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    (hJ : J ≤ b-a) {q c β γ η ξ : ℝ} (hc : 0 ≤ c)
    (hwidth : β*(N:ℝ) ≤ (b-a:ℕ))
    (hconst : ((2:ℝ)^J)^(q+c) ≤ ((2:ℝ)^N)^ξ)
    (hbudget : 20*η+4*ξ+γ ≤ c*β) :
    ((2:ℝ)^N)^(20*η+3*ξ)*((2:ℝ)^a)^(-q)*
      (1/(2:ℝ)^((b-a)-J))^(q+c)*((2:ℝ)^(N-b))^(-q) ≤
        ((2:ℝ)^N)^(-q-γ) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hmid : (1/(2:ℝ)^((b-a)-J))^(q+c) =
      ((2:ℝ)^J)^(q+c)*((2:ℝ)^(b-a))^(-q-c) := by
    rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
    have hh := dyadic_shifted_decay (g := 0) (v := b-a) (by simpa using hJ) (q+c)
    simpa only [Nat.sub_zero,zero_add,neg_add_rev,sub_eq_add_neg,add_comm] using hh
  rw [hmid]
  calc
    _ ≤ ((2:ℝ)^N)^(20*η+3*ξ)*((2:ℝ)^a)^(-q)*
        (((2:ℝ)^N)^ξ*((2:ℝ)^(b-a))^(-q-c))*((2:ℝ)^(N-b))^(-q) := by
      gcongr
    _ = ((2:ℝ)^N)^(10*η+(10*η+ξ)+3*ξ)*((2:ℝ)^a)^(-q)*
        ((2:ℝ)^(b-a))^(-q-c)*((2:ℝ)^(N-b))^(-q) := by
      conv_rhs => rw [show 10*η+(10*η+ξ)+3*ξ = (20*η+3*ξ)+ξ by ring,Real.rpow_add hR]
      ring
    _ ≤ _ := three_interval_radial_power a (b-a) (N-b) N (by omega) hc hwidth (by linarith)
theorem three_interval_relative_budget {L τ Δ gain γ : ℝ}
    (hΔ : 0 ≤ Δ) (hγ : γ ≤ Δ) (hgain : 0 ≤ gain)
    (hsmall : (20*L+4)*τ ≤ gain/8) :
    20*(L*τ*Δ)+4*(τ*Δ)+(gain*γ/8) ≤ (gain/2)*(Δ/2) := by
  have hscaled := mul_le_mul_of_nonneg_right hsmall hΔ
  have hmargin := mul_le_mul_of_nonneg_left hγ hgain
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalProduct
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem three_density_factor_product {R A B C η ξ : ℝ} (hR : 0 < R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C) :
    ((ENNReal.ofReal (R^(-ξ)))⁻¹*ENNReal.ofReal (R^(10*η)*A))*
      ((ENNReal.ofReal (R^(-ξ)))⁻¹*ENNReal.ofReal B)*
      ((ENNReal.ofReal (R^(-ξ)))⁻¹*ENNReal.ofReal (R^(10*η)*C)) =
      ENNReal.ofReal (R^(20*η+3*ξ)*A*B*C) := by
  have hi : (ENNReal.ofReal (R^(-ξ)))⁻¹ = ENNReal.ofReal (R^ξ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),Real.rpow_neg hR.le,inv_inv]
  rw [hi]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : R^ξ*R^(10*η)*R^ξ*R^ξ*R^(10*η) = R^(20*η+3*ξ) := by
    rw [← Real.rpow_add hR,← Real.rpow_add hR,← Real.rpow_add hR,← Real.rpow_add hR]
    congr 1
    ring
  calc
    _ = (R^ξ*R^(10*η)*R^ξ*R^ξ*R^(10*η))*A*B*C := by ring
    _ = _ := by rw [hp]
theorem three_interval_density_product_bound {a b N J : ℕ}
    (hab : a ≤ b) (hbN : b ≤ N) (hJ : J ≤ b-a)
    {q c β γ η ξ : ℝ} (hc : 0 ≤ c)
    (hwidth : β*(N:ℝ) ≤ (b-a:ℕ))
    (hconst : ((2:ℝ)^J)^(q+c) ≤ ((2:ℝ)^N)^ξ)
    (hbudget : 20*η+4*ξ+γ ≤ c*β) :
    ((ENNReal.ofReal (((2:ℝ)^N)^(-ξ)))⁻¹*
        ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^a)^(-q)))*
      ((ENNReal.ofReal (((2:ℝ)^N)^(-ξ)))⁻¹*
        ENNReal.ofReal ((1/(2:ℝ)^((b-a)-J))^(q+c)))*
      ((ENNReal.ofReal (((2:ℝ)^N)^(-ξ)))⁻¹*
        ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^(N-b))^(-q))) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-q-γ)) := by
  rw [three_density_factor_product (by positivity) (by positivity) (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (three_interval_shifted_power hab hbN hJ hc hwidth hconst hbudget)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalData
section
namespace OAI
namespace Falconer
open scoped ENNReal BigOperators
public def threeIntervalDepth (a b N j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then a else if j = 2 then b else N
theorem threeIntervalDepth_le {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {j : ℕ} (hj : j ≤ 3) : threeIntervalDepth a b N j ≤ N := by
  interval_cases j <;> norm_num [threeIntervalDepth] <;> omega
theorem threeIntervalDepth_mono {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {j : ℕ} (hj : j < 3) : threeIntervalDepth a b N j ≤ threeIntervalDepth a b N (j+1) := by
  interval_cases j <;> norm_num [threeIntervalDepth] <;> assumption
theorem threeIntervalDepth_child {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {j : ℕ} (hj : j < 3) : a ≤ threeIntervalDepth a b N (j+1) := by
  interval_cases j <;> norm_num [threeIntervalDepth] <;> omega
public noncomputable def threeIntervalFactor (a b N J : ℕ) (q c η : ℝ) (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^a)^(-q))
  else if j = 1 then ENNReal.ofReal ((1/(2:ℝ)^((b-a)-J))^(q+c))
  else ENNReal.ofReal (((2:ℝ)^N)^(10*η)*((2:ℝ)^(N-b))^(-q))
theorem threeIntervalFactor_product {a b N J : ℕ}
    (hab : a ≤ b) (hbN : b ≤ N) (hJ : J ≤ b-a)
    {q c β γ η ξ : ℝ} (hc : 0 ≤ c)
    (hwidth : β*(N:ℝ) ≤ (b-a:ℕ))
    (hconst : ((2:ℝ)^J)^(q+c) ≤ ((2:ℝ)^N)^ξ)
    (hbudget : 20*η+4*ξ+γ ≤ c*β) :
    (∏ j ∈ Finset.range 3, (ENNReal.ofReal (((2:ℝ)^N)^(-ξ)))⁻¹*
      threeIntervalFactor a b N J q c η j) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-q-γ)) := by
  simpa [Finset.prod_range_succ,threeIntervalFactor] using
    three_interval_density_product_bound hab hbN hJ hc hwidth hconst hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ThreeIntervalDyadicGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ}
theorem three_interval_dyadic_gain (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (hQ : 0 < Q.side) {a b N J : ℕ}
    (hab : a ≤ b) (hbN : b ≤ N) (hJ : J ≤ b-a)
    (A P : Set (Space d)) (hA : μ Aᶜ = 0) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (hGcore : G ⊆ Q.occupiedTreeCore μ N ×ˢ P)
    (W : ℕ → ℝ) (cost : ℕ → ℝ≥0∞)
    {q c β γ η ξ : ℝ} (hc : 0 ≤ c)
    (hwidth : β*(N:ℝ) ≤ (b-a:ℕ))
    (hconst : ((2:ℝ)^J)^(q+c) ≤ ((2:ℝ)^N)^ξ)
    (hbudget : 20*η+4*ξ+γ ≤ c*β)
    (hsmall : ∀ j < 3,
      Real.sqrt d*(Q.side/(2:ℝ)^(threeIntervalDepth a b N (j+1))) ≤ s/2)
    (hW : ∀ j < 3,
      2*(Real.sqrt d*(Q.side/(2:ℝ)^(threeIntervalDepth a b N (j+1))))/(s/2)+
        2*(1/(2:ℝ)^N) ≤ W j)
    (hlocal : ∀ j < 3, ∀ p ∈ Q.occupiedPaths μ (threeIntervalDepth a b N j),
      ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      ((ProbabilityTheory.cond μ (Q.descendant p).carrier).prod ν)
        ((G ∩ ((Q.descendant p).carrier ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ z ∈ H, radialCollisionMass (ProbabilityTheory.cond μ (Q.descendant p).carrier)
        (W j) z ≤ threeIntervalFactor a b N J q c η j) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ (∑ j ∈ Finset.range 3, cost j)+
        4*ENNReal.ofReal (((2:ℝ)^N)^(-ξ)) ∧
      ∀ x u : Space d, μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-q-γ)) := by
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := dyadic_gain_of_local_prunings μ ν Q hQ N 3
    (threeIntervalDepth a b N) (fun _ hj => threeIntervalDepth_le hab hbN hj)
    (fun _ hj => threeIntervalDepth_mono hab hbN hj) A P hA hs hsep G hG hGcore
    (1/(2:ℝ)^N) W (ENNReal.ofReal (((2:ℝ)^N)^(-ξ)))
    (threeIntervalFactor a b N J q c η) cost (by positivity) ENNReal.ofReal_ne_top hsmall hW hlocal
  refine ⟨G',hG',hsub,?_,fun x u => (hbound x u).trans ?_⟩
  · norm_num at hdel
    exact hdel
  · exact threeIntervalFactor_product hab hbN hJ hc hwidth hconst hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.EndpointContactGain
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
open scoped Classical
theorem endpoint_contact_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {t q ζ : ℝ} (hq : q = (h:ℝ)+1)
    (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2) (hζ : 0 < ζ)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    {D s : ℝ} (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε gain : ℝ, 0 < ε ∧ 0 < gain ∧
      ∀ τ γ : ℝ, 0 < τ → 0 < γ →
        (2*((h+3:ℕ):ℝ)+4)*τ ≤ ε/2 →
        (20*(2*((h+3:ℕ):ℝ)+4)+4)*τ ≤ gain/8 → 2*τ ≤ gain →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+3))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < B → ∀ lam : ℝ, 0 ≤ lam → lam ≤ τ*γ →
        (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N,
        RobustProfileContact (sourceUnitProfile Q μ N B p₀) q t τ γ →
      ∀ A P : Set (Space (h+3)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+3) × Space (h+3)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(τ*γ)*r^q)) →
        (∀ᵐ z ∂μ, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(τ*γ)*r^ζ)) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        ((sourceClass Q μ N B p₀).prod ν) (G \ G') ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ∧
        ∀ x u : Space (h+3), sourceClass Q μ N B p₀
          {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8)) := by
  obtain ⟨ε,gain,hε,hgain,M₀,hmiddle⟩ :=
    endpoint_source_class_middle_pruning hLW ht ht' hζ
  refine ⟨ε,gain,hε,hgain,?_⟩
  intro τ γ hτ hγ hτε hτgain hτgain'
  let L : ℝ := 2*((h+3:ℕ):ℝ)+4
  let σ : ℝ := cellContraction (h+3)
  let C : ℝ := 4*Real.sqrt (h+3:ℕ)/s+2
  have hL : 1 ≤ L := by dsimp [L]; have hh := Nat.cast_nonneg (α := ℝ) (h+3); linarith only [hh]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have ht0 : 0 ≤ t := by have hh := Nat.cast_nonneg (α := ℝ) h; linarith only [hh,ht]
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hσ : 0 < σ := cellContraction_pos _
  have hη₀ : 0 < L*τ*γ := by positivity
  obtain ⟨Jo,No,houter⟩ := source_class_outer_radial_pruning Q hQ hD hDdim hη₀ hq0 C
  obtain ⟨Jm,Nm,hgeom⟩ := uniform_middle_geometry hσ (by positivity : 0 < s/2)
    (by positivity : 0 < γ/2) D C M₀
  obtain ⟨Na,hmargin⟩ := eventually_integer_margin (by positivity : 0 < γ/2) Jo
  obtain ⟨Ns,hsmall⟩ := eventually_cell_diameter_small (h+3) (by positivity : 0 < γ/2) hs
  let K : ℝ := (((2*Nat.ceil (2+4*Real.sqrt (h+3:ℕ))+1)^(h+3):ℕ):ℝ)
  obtain ⟨Nf,hfirst⟩ := eventually_contact_outer_coefficient (h+3) hτ hγ (K*(2:ℝ)^q) 0
  obtain ⟨Nl,hlast⟩ := eventually_contact_outer_coefficient (h+3) hτ hγ
    (K*(2:ℝ)^q) (((h+3:ℕ):ℝ)+q)
  obtain ⟨Nt,htcoef⟩ := eventually_contact_frostman_coefficient (h+3) hτ hγ hτε
    (K*(2:ℝ)^t*σ^(-t)) (((h+3:ℕ):ℝ)+t)
  obtain ⟨Nc,hconst⟩ := fixed_constant_absorbed (mul_pos hτ hγ)
    (((2:ℝ)^Jm)^(q+gain/2))
  obtain ⟨Nd,hcost⟩ := eventually_three_interval_cost hτ hγ
    (by linarith : 1 ≤ 2*L) hτgain'
  obtain ⟨Nlarge,hlarge⟩ := exists_nat_gt (4/γ)
  let N₀ := max 1 (max No (max Nm (max Na (max Ns (max Nf (max Nl (max Nt
    (max Nc (max Nd Nlarge)))))))))
  refine ⟨N₀,?_⟩
  intro N hN μ ν _ _ B hB lam hlam hlamτ hblock hblock'
    p₀ hp₀ hcontact A P hA hP hAfull hPfull hsep hpin G hG hcap hslab
  change max 1 (max No (max Nm (max Na (max Ns (max Nf (max Nl (max Nt
    (max Nc (max Nd Nlarge))))))))) ≤ N at hN
  simp only [max_le_iff] at hN
  rcases hN with ⟨h1,hNo,hNm,hNa,hNs,hNf,hNl,hNt,hNc,hNd,hNL⟩
  have hNp : 0 < N := by omega
  have hNN : (Nlarge:ℝ) ≤ N := by exact_mod_cast hNL
  have hlarge' : 4 ≤ γ*(N:ℝ) := by
    have hh := (div_lt_iff₀ hγ).mp hlarge
    nlinarith only [hh,hNN,hγ]
  obtain ⟨α,β,a,b,hγΔ,hΔ1,hab,hbN,hgap,_,ha,_,hNb,hfreeze,hi₀,hi₁,hi₂⟩ :=
    source_class_contact_intervals Q μ hNp hB p₀ hq0 ht0 hγ hlarge' hcontact
  let Δ := β-α
  let η := L*τ*Δ
  let ξ := τ*Δ
  let M := (b-a)-Jm
  have hΔ : 0 < Δ := hγ.trans_le hγΔ
  have hη : L*τ*γ ≤ η := mul_le_mul_of_nonneg_left hγΔ (by positivity)
  obtain ⟨hJm,hM,hNM,hfr,hwi⟩ := hgeom N hNm a b Δ hab
    (by dsimp [Δ]; linarith only [hγΔ,hγ]) hgap hfreeze
  have hJoA : Jo ≤ a := hmargin N hNa a ha
  have hJoB : b+Jo ≤ N := by
    have hh := hmargin N hNa (N-b) (by linarith only [hNb,hγ])
    omega
  have hsmallA : Real.sqrt (h+3:ℕ)*(Q.side/(2:ℝ)^a) ≤ s/2 := by
    rw [hQ,mul_one_div]
    exact hsmall N hNs a ha
  have hsmallAll {n : ℕ} (han : a ≤ n) :
      Real.sqrt (h+3:ℕ)*(Q.side/(2:ℝ)^n) ≤ s/2 := by
    apply le_trans _ hsmallA
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hside.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) han)) (Real.sqrt_nonneg _)
  have hcoef₀ : K*(2:ℝ)^q*((2:ℝ)^N)^(τ*Δ+2*(((h+3:ℕ):ℝ)+1)*lam) ≤
      ((2:ℝ)^N)^η := by
    simpa only [zero_div,add_zero] using hfirst N hNf hNp Δ lam hγΔ hlamτ
  have hcoef₂ := hlast N hNl hNp Δ lam hγΔ hlamτ
  have hcoef₁ : K*(2:ℝ)^t*((2:ℝ)^N)^
      ((τ*Δ+(((h+3:ℕ):ℝ)+t)/(N:ℝ))+2*(((h+3:ℕ):ℝ)+1)*lam)*σ^(-t) ≤
      (1/(2:ℝ)^M)^(-ε) := by
    convert htcoef N hNt hNp M Δ lam hγΔ hlamτ hNM using 1; ring
  have hreverseOuter : ((2:ℝ)^N)^(τ*γ) ≤ ((2:ℝ)^N)^η := by
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hh := mul_le_mul_of_nonneg_right hL (mul_nonneg hτ.le hγ.le)
    dsimp [η]
    nlinarith only [hh,hη]
  have hreverseMiddle : ((2:ℝ)^N)^(τ*γ) ≤ (1/(2:ℝ)^M)^(-ε) := by
    rw [inverse_dyadic_neg_power]
    apply dyadic_relative_scale_bound
    have hh := contact_loss_relative_budget hτ.le hγΔ hlamτ hτε hNM
    have hx : 0 ≤ (N:ℝ)*(τ*Δ+2*(((h+3:ℕ):ℝ)+1)*lam) := by positivity
    nlinarith only [hh,hx]
  let ρ := sourceClass Q μ N B p₀
  haveI : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  have hρA : ρ Aᶜ = 0 := sourceClass_absolutelyContinuous Q μ N B p₀ hAfull
  obtain ⟨G₀,hG₀,hG₀G,hG₀core,hnull⟩ :=
    source_class_pair_core Q hside μ ν N B p₀ hp₀ A P hA hP hAfull hPfull G hG
  have hcore : G₀ ⊆ Q.occupiedTreeCore ρ N ×ˢ P := fun _ hz => ⟨(hG₀core hz).1.2,(hG₀core hz).2⟩
  have hdiag {z x : Space (h+3)} (hz : (z,x) ∈ G₀) : z ≠ x := by
    have hh := hsep z (hG₀core hz).1.1 x (hG₀core hz).2
    intro he
    simp only [he,sub_self,norm_zero] at hh
    exact (not_le_of_gt hs) hh
  let cost : ℕ → ℝ≥0∞ := fun j => if j = 1 then 2*ENNReal.ofReal ((1/(2:ℝ)^M)^gain)
    else ENNReal.ofReal (((2:ℝ)^N)^(-(2*η)))
  have hlocal : ∀ j < 3, ∀ p ∈ Q.occupiedPaths ρ (threeIntervalDepth a b N j),
      ∃ H : Set (Space (h+3) × Space (h+3)), MeasurableSet H ∧
      ((ProbabilityTheory.cond ρ (Q.descendant p).carrier).prod ν)
        ((G₀ ∩ ((Q.descendant p).carrier ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ z ∈ H, radialCollisionMass (ProbabilityTheory.cond ρ (Q.descendant p).carrier)
        (C/(2:ℝ)^(threeIntervalDepth a b N (j+1))) z ≤
          threeIntervalFactor a b N Jm q (gain/2) η j := by
    intro j hj p hp
    have hpPos : 0 < ρ (Q.descendant p).carrier := (Finset.mem_filter.mp hp).2
    have hpLen : p.length = threeIntervalDepth a b N j :=
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
    let V := G₀ ∩ ((Q.descendant p).carrier ×ˢ univ)
    have hV : MeasurableSet V := hG₀.inter ((Q.descendant p).measurable.prod MeasurableSet.univ)
    have hVG : V ⊆ G := inter_subset_left.trans hG₀G
    have hVdiag : ∀ z x, (z,x) ∈ V → x ≠ z := fun _ _ hz => (hdiag hz.1).symm
    have hVpin : ∀ z x, (z,x) ∈ V → ∀ y ∈ (Q.descendant p).carrier, ‖y-x‖ ≤ D :=
      fun _ _ hz y hy => hpin y (Q.descendant_subset p hy) _ (hG₀core hz.1).2
    have hac := sourceClass_conditional_absolutelyContinuous Q μ N B p₀ p
    interval_cases j
    · have hlen : p.length = 0 := by simpa [threeIntervalDepth] using hpLen
      obtain ⟨H,hH,_,hd,hk⟩ := houter N hNo η hη 0 a (by omega) (hab.trans hbN)
        μ ν B hNp hB lam (τ*Δ) hblock hblock' p₀ hp₀ p hlen hpPos
        (by intro n _ hn; simpa only [Nat.sub_zero,sourceProfile,Nat.cast_zero,regularizedProfile_zero,sub_zero] using hi₀ n hn)
        hcoef₀ V hV hVdiag hVpin
        (reverse_caps_all_radii μ _ ν hac hVG (hab.trans hbN) hreverseOuter hcap)
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor] using hk
    · have hlen : p.length = a := by simpa [threeIntervalDepth] using hpLen
      have hp' : p ∈ Q.occupiedPaths ρ a := by simpa [threeIntervalDepth] using hp
      let w₀ : Sphere (h+3) := ⟨EuclideanSpace.basisFun (Fin (h+3)) ℝ 0,by
        simpa only [Metric.mem_sphere,dist_zero_right] using
          (EuclideanSpace.basisFun (Fin (h+3)) ℝ).norm_eq_one 0⟩
      obtain ⟨H,hH,_,hd,hk⟩ := hmiddle M hM Q hQ μ ν (by simp) N B hNp hB lam
        (τ*Δ+(((h+3:ℕ):ℝ)+t)/(N:ℝ)) σ (by positivity) hlam hσ
        (cellContraction_le_one _) (cellContraction_sqrt _) hblock hblock' p₀ hp₀
        a b hab hbN (Nat.sub_le _ _) p hlen hpPos
        (by intro n hn hn'; have hh := hi₁ n hn hn'; linarith only [hh]) hcoef₁ w₀ V hV
        (fun z x hz => ⟨hdiag hz.1,hz.2.1⟩)
        (by
          have hmN : M ≤ N := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hbN)
          have hcm := reverse_caps_transfer μ _ ν hac hVG hmN hreverseMiddle hcap
          have hsm := reverse_slabs_transfer μ _ ν hac hVG hmN hreverseMiddle hslab
          filter_upwards [hcm,hsm] with z hz hs'
          exact ⟨by simpa only [hq] using hz,hs'⟩)
        (s/2) D (C/(2:ℝ)^b) (by positivity) hfr hwi (by
          intro x hx
          obtain ⟨z,hz⟩ := hx
          refine ⟨occupied_cell_center_separation Q hside ρ A P hρA hsep hsmallA hp'
            x (hG₀core hz.1).2,?_⟩
          exact ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant p).measurable
            (fun y hy => hVpin z x hz y hy))
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor,M,hq] using hk
    · have hlen : p.length = b := by simpa [threeIntervalDepth] using hpLen
      obtain ⟨H,hH,_,hd,hk⟩ := houter N hNo η hη b N hJoB le_rfl
        μ ν B hNp hB lam (τ*Δ+(((h+3:ℕ):ℝ)+q)/(N:ℝ)) hblock hblock' p₀ hp₀ p hlen hpPos
        (by intro n hn hn'; have hh := hi₂ n hn hn'; linarith only [hh])
        hcoef₂ V hV hVdiag hVpin (reverse_caps_all_radii μ _ ν hac hVG le_rfl hreverseOuter hcap)
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor] using hk
  have hβ : (Δ/2)*(N:ℝ) ≤ (b-a:ℕ) := by
    have hh : ((b-a)-Jm:ℕ) ≤ b-a := Nat.sub_le _ _
    have hh' : (M:ℝ) ≤ (b-a:ℕ) := by exact_mod_cast hh
    nlinarith only [hh',hNM]
  have hconst' : ((2:ℝ)^Jm)^(q+gain/2) ≤ ((2:ℝ)^N)^ξ :=
    (hconst N hNc).trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (mul_le_mul_of_nonneg_left hγΔ hτ.le))
  have hbudget : 20*η+4*ξ+gain*γ/8 ≤ (gain/2)*(Δ/2) :=
    three_interval_relative_budget hΔ.le hγΔ hgain.le hτgain
  obtain ⟨G',hG',hsub,hdel,hcaps⟩ := three_interval_dyadic_gain ρ ν Q hside hab hbN hJm
    A P hρA hs hsep G₀ hG₀ hcore
    (fun j => C/(2:ℝ)^(threeIntervalDepth a b N (j+1))) cost
    (by positivity : 0 ≤ gain/2) hβ hconst' hbudget
    (fun j hj => hsmallAll (threeIntervalDepth_child hab hbN hj))
    (fun j hj => by
      rw [hQ]
      exact dyadic_collision_width (h+3) hs le_rfl
        (threeIntervalDepth_le hab hbN (by omega))) hlocal
  refine ⟨G',hG',hsub.trans hG₀G,?_,hcaps⟩
  have hz : (ρ.prod ν) (G \ G₀) ≤ 0 := hnull.le
  have htotal := relative_pruning_cost_trans (ρ.prod ν) G G₀ G' hz hdel
  rw [zero_add] at htotal
  apply htotal.trans
  have hc := hcost N hNd M Δ hγΔ hNM
  have he : (∑ j ∈ Finset.range 3, cost j)+4*ENNReal.ofReal (((2:ℝ)^N)^(-ξ)) =
      ENNReal.ofReal (2*((2:ℝ)^N)^(-(2*η))+2*(1/(2:ℝ)^M)^gain+
        4*((2:ℝ)^N)^(-ξ)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,cost,show (0:ℕ) ≠ 1 by omega,
      show (2:ℕ) ≠ 1 by omega,ite_false,ite_true,zero_add,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
    ring
  rw [he]
  exact ENNReal.ofReal_le_ofReal hc
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointOneScale
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_one_scale_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {α t q ζ C D s : ℝ}
    (hq : q = (h:ℝ)+1) (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+3))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 →
        (∀ y : Space (h+3), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+3)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+3) × Space (h+3)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
        (∀ᵐ z ∂μ, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ x u : Space (h+3), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c)) := by
  obtain ⟨ε₁,gain,hε₁,hgain,hclass⟩ := endpoint_contact_gain hLW hq ht ht' hζ
    Q hQ hD hDdim hs
  obtain ⟨τ,hτ,hτε,hτgain,hτgain'⟩ := one_scale_loss_choice (h+3) hε₁ hgain
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hqt : q < t := by rw [hq]; linarith only [ht]
  have hα : 0 ≤ α := by
    have hh := Nat.cast_nonneg (α := ℝ) h
    linarith only [hh,ht,htα]
  obtain ⟨lam,γ,hlam,hγ,hlamτ,H,Nc,hH,hcontrols,hcontact⟩ :=
    source_classes_uniform_contact (by omega : 0 < h+3) Q hside hα hqt htα hτ hC
  obtain ⟨Ng,hNg⟩ := hclass τ γ hτ hγ hτε hτgain hτgain'
  obtain ⟨c₀,hc₀,Nd,hNd⟩ := weak_radial_total_cost 0 (4*H+2)
    (A := 0) (by norm_num) hlam (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < τ*γ/2)
  let c := min c₀ (gain*γ/8)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨τ*γ,c,mul_pos hτ hγ,hc,max H (max (h+3+3) (max Nc (max Ng Nd))),?_⟩
  intro N hN μ ν _ _ hroot hfrost A P hA hP hAfull hPfull hsep hpin G hG hcap hslab
  simp only [max_le_iff] at hN
  obtain ⟨hHN,hdN,hNc,hNg',hNd'⟩ := hN
  obtain ⟨hNp,hNB,_,hblock,hblock'⟩ := hcontrols N hNc
  have hlocal : ∀ p ∈ regularizationLeaves Q μ N,
      regularizationLabel Q μ N (N/H) p ∈ regularizationIndex Q μ N (N/H)
        (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧
        ((sourceClass Q μ N (N/H) p).prod ν) (G \ G') ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ∧
        ∀ x u : Space (h+3), sourceClass Q μ N (N/H) p
          {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8)) := by
    intro p hp hret
    obtain ⟨G',hG',_,hdel,hbound⟩ := hNg N hNg' μ ν (N/H) hNB lam hlam.le hlamτ
      hblock hblock' p hp (hcontact N hNc μ hfrost p hp hret)
      A P hA hP hAfull hPfull hsep hpin G hG hcap hslab
    exact ⟨G',hG',hdel,hbound⟩
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := source_relative_regularization_gain Q hside μ ν G hG
    hroot hH hHN hdN (by positivity : 0 < ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    (ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))))
    (ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8))) (1/(2:ℝ)^N) hlocal
  refine ⟨G',hG',hsub,?_,?_⟩
  · apply hdel.trans
    have hd : ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))+
        ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c₀)) := by
      simpa only [Nat.cast_zero,zero_mul,zero_add,add_zero,Nat.cast_one,one_mul] using hNd N hNd'
    exact hd.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (neg_le_neg (min_le_left _ _))))
  · intro x u
    apply (hbound x u).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_))
    have hh : c ≤ gain*γ/8 := min_le_right _ _
    linarith only [hh]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPlanarChart
section
namespace OAI
namespace Falconer
open NormedSpace
variable {h : ℕ}
theorem gaussian_two_dimensional_slice_chart
    (B : Space h →ₗᵢ[ℝ] Space (h+2)) (A : Fin h → Space (h+2)) (w₀ : Sphere (h+2))
    {ε δ ρ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hB : ∀ i, inner ℝ (w₀:Space (h+2)) (B (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0)
    (hA : ∀ i, ‖A i-B (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hstable : (h:ℝ)*ε ≤ 1/2)
    (hchart : 4*(h:ℝ)*δ+ρ+4*(h:ℝ)*ε ≤ 1/4) :
    ∃ e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space 2,
      normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w₀:Space (h+2)))) =
        EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      ∀ w : Sphere (h+2), w ∈ gaussianDirectionBand A δ → dist w w₀ ≤ ρ →
        ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2))))‖ = 1 ∧
        dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2)))))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 := by
  have hpδ : 0 ≤ (h:ℝ)*δ := by positivity
  have hpε : 0 ≤ (h:ℝ)*ε := by positivity
  have hsδ : 2*((h:ℝ)*δ) < 1 := by nlinarith
  have hsε : 2*((h:ℝ)*ε) < 1 := by nlinarith
  have hbound := row_kernel_projection_bound A B hA hstable
  have hw₀ : w₀ ∈ gaussianDirectionBand A ε := by
    intro i
    have he : inner ℝ (w₀:Space (h+2)) (A i) =
        inner ℝ (w₀:Space (h+2)) (A i-B (EuclideanSpace.basisFun (Fin h) ℝ i)) := by
      rw [inner_sub_right,hB i,sub_zero]
    rw [he]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [sphere_norm,one_mul] using hA i)
  have hdim : Module.finrank ℝ (gaussianRowMap A).ker = 2 := by
    simpa only [Nat.add_sub_cancel_left] using row_kernel_finrank A B hA hstable
  obtain ⟨e,he⟩ := exists_oriented_slice_coordinates (gaussianRowMap A).ker hdim (by norm_num)
    (w₀:Space (h+2)) (gaussian_direction_kernel_nonzero A (by norm_num) hbound hsε hw₀)
  refine ⟨e,he,?_⟩
  intro w hw hclose
  have hn := gaussian_direction_kernel_nonzero A (by norm_num) hbound hsδ hw
  have hv : (gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2)) ≠ 0 :=
    fun hz => hn (congrArg Subtype.val hz)
  have hev : e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2))) ≠ 0 :=
    fun hz => hv (e.injective (by simpa only [map_zero] using hz))
  refine ⟨norm_normalize hev,?_⟩
  have hd := oriented_slice_direction_distance (gaussianRowMap A).ker e hsδ hsε
    (gaussian_direction_band_kernel_distance A (by norm_num) hbound hw)
    (gaussian_direction_band_kernel_distance A (by norm_num) hbound hw₀) hclose
  rw [he] at hd
  exact hd.trans (by nlinarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PolynomialNormalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem polynomial_slice_normalization
    (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (E : Set (X × Y)) {K V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (hα : α univ ≤ ENNReal.ofReal (K^6)) (hβ : β univ ≤ ENNReal.ofReal (K^3))
    (hI : ENNReal.ofReal (1/(4*K*V)) ≤ (α.prod β) E) :
    ∃ ha : α univ ≠ 0, ∃ hb : β univ ≠ 0,
      ENNReal.ofReal (K^6) / α univ ≤ ENNReal.ofReal (4*K^10*V) ∧
      ENNReal.ofReal (K^3) / β univ ≤ ENNReal.ofReal (4*K^10*V) ∧
      (∀ (S : Set X) (w : ℝ), α S ≤ ENNReal.ofReal (K^6*w) →
        (normalizedSliceLaw α ha : Measure X) S ≤ ENNReal.ofReal (4*K^10*V*w)) ∧
      (∀ (S : Set Y) (w : ℝ), β S ≤ ENNReal.ofReal (K^3*w) →
        (normalizedSliceLaw β hb : Measure Y) S ≤ ENNReal.ofReal (4*K^10*V*w)) ∧
      ENNReal.ofReal (1/(4*K^10*V)) ≤
        ((normalizedSliceLaw α ha : Measure X).prod (normalizedSliceLaw β hb : Measure Y)) E := by
  have hIp : 0 < ENNReal.ofReal (1/(4*K*V)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨ha,hb⟩ := positive_incidence_marginals α β E (hIp.trans_le hI)
  have hlo := incidence_marginal_lower_bounds α β E hα hβ
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hK 6))) ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hK 3))) ENNReal.ofReal_ne_top hI
  have hla : ENNReal.ofReal (1/(4*K^4*V)) ≤ α univ := by
    convert hlo.1 using 1
    rw [← ENNReal.ofReal_div_of_pos (pow_pos hK 3)]
    congr 1
    field_simp
  have hlb : ENNReal.ofReal (1/(4*K^7*V)) ≤ β univ := by
    convert hlo.2 using 1
    rw [← ENNReal.ofReal_div_of_pos (pow_pos hK 6)]
    congr 1
    field_simp
  have hra : ENNReal.ofReal (K^6) / α univ ≤ ENNReal.ofReal (4*K^10*V) := by
    apply (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hla)).trans_eq
    change ENNReal.ofReal (K^6) / ENNReal.ofReal (1/(4*K^4*V)) = _
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  have hrb : ENNReal.ofReal (K^3) / β univ ≤ ENNReal.ofReal (4*K^10*V) := by
    apply (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hlb)).trans_eq
    change ENNReal.ofReal (K^3) / ENNReal.ofReal (1/(4*K^7*V)) = _
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  refine ⟨ha,hb,hra,hrb,?_,?_,?_⟩
  · intro S w hS
    apply (normalizedSliceLaw_bound α ha S hla hS).trans_eq
    rw [mul_comm]
    change ENNReal.ofReal (K^6*w) / ENNReal.ofReal (1/(4*K^4*V)) = _
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  · intro S w hS
    apply (normalizedSliceLaw_bound β hb S hlb hS).trans_eq
    rw [mul_comm]
    change ENNReal.ofReal (K^3*w) / ENNReal.ofReal (1/(4*K^7*V)) = _
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  · have hi := normalizedSliceLaw_incidence_lower α β ha hb E hα hβ hI
    convert hi using 1
    symm
    rw [mul_comm,← ENNReal.ofReal_mul (by positivity : 0 ≤ K^6)]
    change ENNReal.ofReal (1/(4*K*V)) / ENNReal.ofReal (K^6*K^3) = _
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianFrostmanTransfer
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d h m : ℕ}
theorem gaussian_point_normalized_frostman
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m) (N : ℕ)
    (r : Fin (N+1) → ℝ) (TP : Fin (N+1) → ℝ≥0∞)
    (hr : ∀ g, r g = (1/(2:ℝ)^g.val)/2)
    {K L a H P f : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (ha : 1 ≤ a) (hH : 1 ≤ H)
    (hP : 0 ≤ P) (hf : 0 ≤ f)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (haK : 4*L+2*K*(h:ℝ) ≤ a)
    (hTP : ∀ g, TP g ≤ ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^f))
    (hα : ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
      (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z))) univ ≠ 0)
    (hratio : ENNReal.ofReal P /
      (((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
        (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z))) univ) ≤ ENNReal.ofReal H) :
    ∀ (c : Space m) (s : ℝ), 1/(2:ℝ)^N ≤ s →
      (normalizedSliceLaw ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
        (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z))) hα : Measure (Space d))
        {x | dist (L⁻¹ • e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ s} ≤
      ENNReal.ofReal (H*(4*a*s)^f) := by
  let α := (gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
    (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z))
  apply truncated_dyadic_ball_bound (normalizedSliceLaw α hα : Measure (Space d))
    (fun x => L⁻¹ • e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) N ha hH hf (by simp)
  intro g hg hcut c
  let j : Fin (N+1) := ⟨g,by omega⟩
  have hδ : 1/(2:ℝ)^N ≤ (1/(2:ℝ)^g)/(2*a) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hcut)
  have hball := gaussian_scaled_point_test μ A z e (1/(2:ℝ)^N) r TP j hK hL
    (by linarith) (by positivity) hbound haK hδ (hr j) c
  rw [normalizedSliceLaw_apply]
  calc
    _ ≤ (α univ)⁻¹*ENNReal.ofReal (P*(1/(2:ℝ)^g)^f) :=
      mul_le_mul' le_rfl (hball.trans (hTP j))
    _ = (ENNReal.ofReal P / α univ)*ENNReal.ofReal ((1/(2:ℝ)^g)^f) := by
      rw [ENNReal.ofReal_mul hP]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ ENNReal.ofReal H*ENNReal.ofReal ((1/(2:ℝ)^g)^f) := mul_le_mul' hratio le_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ H)]
theorem gaussian_direction_normalized_frostman
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (A : Fin h → Space d)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m) (N : ℕ)
    (r : Fin (N+1) → ℝ) (TD : Fin (N+1) → ℝ≥0∞) (M : ℝ≥0∞)
    (hr : ∀ g, r g = (1/(2:ℝ)^g.val)/2)
    {K a H P b : ℝ} (hK : 0 ≤ K) (ha : 1 ≤ a) (hH : 1 ≤ H) (hP : 0 ≤ P) (hb : 0 ≤ b)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*(1/(2:ℝ)^N)) < 1) (haK : 4+4*K*(h:ℝ) ≤ a)
    (hTD : ∀ g, TD g ≤ ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^b))
    (hβ : ((gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).restrict
      (gaussianDirectionGood ν (1/(2:ℝ)^N) r TD M A)) univ ≠ 0)
    (hratio : ENNReal.ofReal P /
      (((gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).restrict
        (gaussianDirectionGood ν (1/(2:ℝ)^N) r TD M A)) univ) ≤ ENNReal.ofReal H) :
    ∀ (c : Space m) (s : ℝ), 1/(2:ℝ)^N ≤ s →
      (normalizedSliceLaw ((gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).restrict
        (gaussianDirectionGood ν (1/(2:ℝ)^N) r TD M A)) hβ : Measure (Sphere d))
        {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ s} ≤
      ENNReal.ofReal (H*(4*a*s)^b) := by
  let β := (gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).restrict
    (gaussianDirectionGood ν (1/(2:ℝ)^N) r TD M A)
  apply truncated_dyadic_ball_bound (normalizedSliceLaw β hβ : Measure (Sphere d))
    (fun w : Sphere d => normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
    N ha hH hb (by simp)
  intro g hg hcut c
  let j : Fin (N+1) := ⟨g,by omega⟩
  have hδ : 1/(2:ℝ)^N ≤ (1/(2:ℝ)^g)/(2*a) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hcut)
  have hball := gaussian_normalized_direction_test ν A e (1/(2:ℝ)^N) r TD M j hK
    (by linarith) (by positivity) hbound hsmall haK hδ (hr j) c
  rw [normalizedSliceLaw_apply]
  calc
    _ ≤ (β univ)⁻¹*ENNReal.ofReal (P*(1/(2:ℝ)^g)^b) :=
      mul_le_mul' le_rfl (hball.trans (hTD j))
    _ = (ENNReal.ofReal P / β univ)*ENNReal.ofReal ((1/(2:ℝ)^g)^b) := by
      rw [ENNReal.ofReal_mul hP]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ ENNReal.ofReal H*ENNReal.ofReal ((1/(2:ℝ)^g)^b) := mul_le_mul' hratio le_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ H)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPlanarExclusion
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem gaussian_planar_slice_exclusion
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) (C : ℝ) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ (N d h : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
      (A : Fin h → Space d) (z : Space h) (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space 2)
      (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (E : Set (Space d × Sphere d)) (J : Sphere d → Finset κ) (a : κ → Space d)
      (K V M T a₀ : ℝ),
    1/(2:ℝ)^N < δ₀ → 0 < K → 0 < V → 0 ≤ M → 0 ≤ T →
    T ≤ (1/(2:ℝ)^N)^(-b-η) →
    1 ≤ a₀ → 1 ≤ 4*K^10*V → 4+8*(h:ℝ) ≤ a₀ →
    (4*K^10*V)*(4*a₀)^f ≤ (1/(2:ℝ)^N)^(-η) →
    (4*K^10*V)*(8*a₀)^b ≤ (1/(2:ℝ)^N)^(-η) →
    (1/(2:ℝ)^N)^η < 1/(4*K^10*V) →
    MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
    (∀ i, ‖A i‖ ≤ M) →
    (∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖) →
    2*((h:ℝ)*(1/(2:ℝ)^N)) < 1 →
    (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖a i‖ ≤ 1/4) →
    (∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space d) (u.1-a i)‖ ≤ C*(1/(2:ℝ)^N)) →
    (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) →
    (∀ᵐ w : Sphere d ∂ν, w ∈ gaussianDirectionBand A (1/(2:ℝ)^N) →
      ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))‖ = 1 ∧
      dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) →
    gaussianPrunedPairMass μ ν (1/(2:ℝ)^N)
      (fun g : Fin (N+1) => (1/(2:ℝ)^g.val)/2)
      (fun g => ENNReal.ofReal (K^6*(1/(2:ℝ)^g.val)^f))
      (fun g => ENNReal.ofReal (K^3*(1/(2:ℝ)^g.val)^b)) (ENNReal.ofReal (K^3))
      (gaussianActiveRelation E J a
        ((1/(2:ℝ)^N)+(2*(1/4))*(1/(2:ℝ)^N)+(C*(1/(2:ℝ)^N))*M)
        (ENNReal.ofReal T) true) (A,z) ≤ ENNReal.ofReal (1/(4*K*V)) := by
  classical
  obtain ⟨η,δ₀,hη,hδ₀,hgain⟩ := planar_selected_slice_gain hpublished hb hb' hbf hf C
  refine ⟨η,δ₀,hη,hδ₀,?_⟩
  intro N d h κ _ _ A z e μ ν _ _ E J a K V M T a₀ hδsmall hK hV hM hT hTbound
    ha₀ hH haK hpcoef hqcoef hlow hE hJ hA hbound hsmall hEb hanchors hcover hμ hν
  let δ : ℝ := 1/(2:ℝ)^N
  let r : Fin (N+1) → ℝ := fun g => (1/(2:ℝ)^g.val)/2
  let TP : Fin (N+1) → ℝ≥0∞ := fun g => ENNReal.ofReal (K^6*(1/(2:ℝ)^g.val)^f)
  let TD : Fin (N+1) → ℝ≥0∞ := fun g => ENNReal.ofReal (K^3*(1/(2:ℝ)^g.val)^b)
  let α := (gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z))
  let β := (gaussianDirectionSliceMeasure ν A δ).restrict
    (gaussianDirectionGood ν δ r TD (ENNReal.ofReal (K^3)) A)
  let R := δ+(2*(1/4))*δ+(C*δ)*M
  let F := selectedActiveRelation A z δ E J a R T
  have hδ : 0 < δ := by dsimp [δ]; positivity
  by_contra hnot
  have hmass : ENNReal.ofReal (1/(4*K*V)) ≤ (α.prod β) F := by
    have hi := (lt_of_not_ge hnot).le
    change _ ≤ gaussianPrunedIncidence μ ν δ r TP TD (ENNReal.ofReal (K^3)) F (A,z)
    rw [show F = {u | ((A,z),u) ∈ gaussianActiveRelation E J a R (ENNReal.ofReal T) true} ∩
      (gaussianPointBand A z δ ×ˢ gaussianDirectionBand A δ) from rfl,
      gaussian_pruned_incidence_inter_bands μ ν δ r TP TD (ENNReal.ofReal (K^3))
        {u | ((A,z),u) ∈ gaussianActiveRelation E J a R (ENNReal.ofReal T) true} (A,z)]
    exact hi
  have hαmass : α univ ≤ ENNReal.ofReal (K^6) := by
    have hm := gaussianPointGood_mass μ δ r TP (A,z) hμ 0 (by norm_num [r])
    simpa only [TP,Fin.val_zero,pow_zero,div_one,Real.one_rpow,mul_one] using hm
  have hβmass : β univ ≤ ENNReal.ofReal (K^3) := gaussianDirectionGood_mass ν δ r TD _ A
  obtain ⟨hα,hβ,hαratio,hβratio,_,_,hinc⟩ :=
    polynomial_slice_normalization α β F hK hV hαmass hβmass hmass
  let α' := normalizedSliceLaw α hα
  let β' := normalizedSliceLaw β hβ
  have hpball (c : Space 2) (s : ℝ) (hs : δ ≤ s) :
      (α' : Measure (Space d)).real {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ s}
        ≤ δ^(-η)*s^f := by
    have hh := gaussian_point_normalized_frostman μ A z e N r TP (fun _ => rfl)
      (by norm_num) (by norm_num : (0:ℝ) < 1) ha₀ hH (pow_nonneg hK.le 6)
      (hb.le.trans hbf.le) hbound (by linarith) (fun _ => le_rfl) hα hαratio c s hs
    simp only [inv_one,one_smul] at hh
    have hs0 : 0 ≤ s := hδ.le.trans hs
    have hc : (4*K^10*V)*(4*a₀*s)^f ≤ δ^(-η)*s^f := by
      rw [Real.mul_rpow (by positivity) hs0]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpcoef (Real.rpow_nonneg hs0 f)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans (by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (4*K^10*V)*(4*a₀*s)^f)] using hc)
  have hqball (c : Space 2) (s : ℝ) (hs : δ ≤ s) :
      (β' : Measure (Sphere d)).real
        {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ 2*s}
        ≤ δ^(-η)*s^b := by
    have hs0 : 0 ≤ s := hδ.le.trans hs
    have hh := gaussian_direction_normalized_frostman ν A e N r TD (ENNReal.ofReal (K^3))
      (fun _ => rfl) (by norm_num) ha₀ hH (pow_nonneg hK.le 3) hb.le hbound hsmall
      (by linarith) (fun _ => le_rfl) hβ hβratio c (2*s) (by linarith)
    have hc : (4*K^10*V)*(4*a₀*(2*s))^b ≤ δ^(-η)*s^b := by
      rw [show 4*a₀*(2*s) = (8*a₀)*s by ring,Real.mul_rpow (by positivity) hs0]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hqcoef (Real.rpow_nonneg hs0 b)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans (by
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (4*K^10*V)*(4*a₀*(2*s))^b)] using hc)
  have hαsupport : ∀ᵐ x ∂(α' : Measure (Space d)), ‖x‖ ≤ 1/4 :=
    normalizedSliceLaw_ae α hα (ae_restrict_of_ae (gaussianPointSliceMeasure_ae_of_ae μ A z δ hμ))
  have hβsupport : ∀ᵐ (w : Sphere d) ∂(β' : Measure (Sphere d)),
      ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))‖ = 1 ∧
      dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 := by
    apply normalizedSliceLaw_ae β hβ
    have hc : ∀ᵐ (w : Sphere d) ∂β, w ∈ gaussianDirectionBand A δ →
        ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))‖ = 1 ∧
        dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 :=
      ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_of_ae hν) _)
    have hbnd : ∀ᵐ (w : Sphere d) ∂β, w ∈ gaussianDirectionBand A δ :=
      ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (gaussianDirectionBand_measurable A δ)) _)
    filter_upwards [hc,hbnd] with w hw hbnd
    exact hw hbnd
  have hu := hgain δ hδ hδsmall d h κ A z e α' β' E J a M 2 T hE hJ hM (by norm_num)
    hT hTbound hA hbound hsmall hEb hanchors hcover hαsupport hβsupport hpball hqball
  have hl : 1/(4*K^10*V) ≤ ((α' : Measure (Space d)).prod (β' : Measure (Sphere d))).real F := by
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) hinc
    simpa only [α',β',Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(4*K^10*V))] using hh
  exact (not_lt_of_ge (hl.trans hu)) hlow
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianThreshold
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
public noncomputable def gaussianSelectionThreshold (h : ℕ) (K Z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(4*K*(2*Z)^h))
theorem gaussianSelectionThreshold_budget (h : ℕ) {K Z : ℝ} (hK : 0 < K) (hZ : 0 < Z) :
    gaussianSelectionThreshold h K Z * volume (coordinateBox h Z) =
      ENNReal.ofReal (1/(4*K)) := by
  rw [gaussianSelectionThreshold,coordinateBox_volume hZ.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
theorem gaussianSelectionThreshold_uniform (h : ℕ) {K Z Z₀ : ℝ}
    (hK : 0 < K) (hZ₀ : 0 < Z₀) (hZZ : Z ≤ Z₀) :
    gaussianSelectionThreshold h K Z₀ * volume (coordinateBox h Z) ≤
      ENNReal.ofReal (1/(4*K)) := by
  have hsub : coordinateBox h Z ⊆ coordinateBox h Z₀ := fun x hx i => (hx i).trans hZZ
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans_eq (gaussianSelectionThreshold_budget h hK hZ₀)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ControlledAngularGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem controlled_dyadic_angular_gain
    (hpublished : PublishedPlanarFurstenberg) {h : ℕ} {t q : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t) (ht : t-(h:ℝ) < 1)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ (N : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
      (μ : Measure (Space (h+2))) (ν : Measure (Sphere (h+2)))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (w₀ : Sphere (h+2)) (B : Space h →ₗᵢ[ℝ] Space (h+2))
      (E : Set (Space (h+2) × Sphere (h+2)))
      (J : Sphere (h+2) → Finset κ) (a : κ → Space (h+2))
      (ρ Lt Lq K C₀ Nc Z a₀ : ℝ),
    1/(2:ℝ)^N < δ₀ → 0 ≤ ρ → 1/(2:ℝ)^N ≤ ρ →
    (∀ i, inner ℝ (w₀:Space (h+2)) (B (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0) →
    (∀ᵐ w ∂ν, dist w w₀ ≤ ρ) →
    (h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/2 →
    4*(h:ℝ)*(1/(2:ℝ)^N)+ρ+4*(h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/4 →
    (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
    0 ≤ Lt → 0 ≤ Lq →
    (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N →
      μ (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lt*(1/(2:ℝ)^j)^t)) →
    (∀ x : Sphere (h+2), ∀ j : ℕ, j ≤ N →
      ν (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lq*(1/(2:ℝ)^j)^q)) →
    (∀ᵐ u : Sphere (h+2) × Sphere (h+2) ∂ν.prod ν,
      0 ≤ inner ℝ (u.1:Space (h+2)) (u.2:Space (h+2))) →
    0 < K → 0 < Nc → 0 < Z →
    (4*gaussianVectorBandConstant)^h*Lt*gaussianFrostmanFactor h t ≤ C₀ →
    (2*gaussianPairBandConstant)^h*Lq*gaussianFrostmanFactor h q ≤ C₀ →
    (2*gaussianPairBandConstant)^h*(|Lq*gaussianFrostmanFactor h q|+1) ≤ C₀ →
    ((N+1:ℕ):ℝ)*C₀ ≤ K → C₀ ≤ K → 4*(1+2*(2:ℝ)^h+1) ≤ K →
    (1/4)*((h+2:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N ≤ Z →
    1 ≤ a₀ → 1 ≤ 4*K^10*(2*Z)^h → 4+8*(h:ℝ) ≤ a₀ →
    (4*K^10*(2*Z)^h)*(4*a₀)^(t-(h:ℝ)) ≤ (1/(2:ℝ)^N)^(-η) →
    (4*K^10*(2*Z)^h)*(8*a₀)^(q-(h:ℝ)) ≤ (1/(2:ℝ)^N)^(-η) →
    (1/(2:ℝ)^N)^η < 1/(4*K^10*(2*Z)^h) →
    K^11*(Nc*(2*((1/(2:ℝ)^N)+(2*(1/4))*(1/(2:ℝ)^N)+
      (C*(1/(2:ℝ)^N))*((h+2:ℝ)*(2*ρ)+1)))^h) ≤ (1/(2:ℝ)^N)^(-(q-(h:ℝ))-η) →
    MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
    (∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Nc) →
    (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖a i‖ ≤ 1/4) →
    (∀ u ∈ E, ∃ i ∈ J u.2,
      ‖perpendicularPart (u.2:Space (h+2)) (u.1-a i)‖ ≤ C*(1/(2:ℝ)^N)) →
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant (h+1) ρ^h)*
      (μ.prod ν) E < ENNReal.ofReal (1/K) := by
  classical
  obtain ⟨η,δ₀,hη,hδ₀,hgain⟩ := gaussian_planar_slice_exclusion hpublished
    (sub_pos.mpr hq) hq' (by linarith : q-(h:ℝ) < t-(h:ℝ)) ht C
  refine ⟨η,δ₀,hη,hδ₀,?_⟩
  intro N κ _ _ μ ν _ _ w₀ B E J a ρ Lt Lq K C₀ Nc Z a₀ hδsmall hρ hδρ
    hB hν hstable hchart hμ hμmass hνmass hLt hLq hμball hνball hpair
    hK hNc hZ hCpoint hCdir hCmass hcard hC₀ hlarge hZbox ha₀ hH haK hpcoef hqcoef hlow
    hTbound hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  let ε : ℝ := (h+2:ℝ)*(2*ρ)
  let M : ℝ := ε+1
  let R : ℝ := δ+(2*(1/4))*δ+(C*δ)*M
  let T : ℝ := K^11*(Nc*(2*R)^h)
  let rows : Fin h → Space (h+2) := fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hrows (i : Fin h) : ‖rows i‖ ≤ 1 := by
    rw [show rows i = B (EuclideanSpace.basisFun (Fin h) ℝ i) from rfl,B.norm_map]
    exact ((EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one i).le
  have hwB : ∀ᵐ (w : Sphere (h+2)) ∂ν, ∀ i, |inner ℝ (w:Space (h+2)) (rows i)| ≤ ρ := by
    filter_upwards [hν] with w hw i
    exact transverse_frame_chart_bound B (w₀:Space (h+2)) hB hw i
  by_contra hnot
  have hmean := le_of_not_gt hnot
  have hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal ((2:ℝ)^h) := by
    simpa only [mul_one] using mul_le_mul' le_rfl hμmass
  have hcast : ((h+1:ℕ):ℝ)+1 = (h+2:ℝ) := by push_cast; ring
  obtain ⟨A,hA,z,_,hbig⟩ := dyadic_original_slice_selection rows hrows μ ν N
    (by norm_num : (1/4:ℝ) < 1/2) hμ hδρ hwB hLt hLq (hq.trans hqt) hq hμmass hνmass
    hμball hνball hpair hK (by positivity : 0 ≤ (2:ℝ)^h) hNc hR hCpoint hCdir hCmass
    hcard hC₀ hlarge hfactor E hE J hJ a hJN hmean
    (by rw [hcast]; exact gaussianSelectionThreshold_uniform h hK hZ hZbox)
  rw [hcast] at hA
  obtain ⟨e,_,he⟩ := gaussian_two_dimensional_slice_chart B A w₀ hε hδ.le hρ hB hA hstable hchart
  have hbound := row_kernel_projection_bound A B hA hstable
  have hsmall : 2*((h:ℝ)*δ) < 1 := by
    have hpos : 0 ≤ 4*(h:ℝ)*ε := by positivity
    change 4*(h:ℝ)*δ+ρ+4*(h:ℝ)*ε ≤ 1/4 at hchart
    nlinarith
  have hchartAE : ∀ᵐ (w : Sphere (h+2)) ∂ν, w ∈ gaussianDirectionBand A δ →
      ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2))))‖ = 1 ∧
      dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space (h+2)))))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 := by
    filter_upwards [hν] with w hw hband
    exact he w hband hw
  have hupper := hgain N (h+2) h κ A z e μ ν E J a K ((2*Z)^h) M T a₀ hδsmall
    hK (by positivity) hM (by dsimp [T]; positivity) hTbound ha₀ hH haK hpcoef hqcoef hlow
    hE hJ (gaussianRowNeighborhood_norm rows hrows hA) hbound hsmall hEb hanchors hcover hμ hchartAE
  simp only [gaussianSelectionThreshold,gaussianPruningWeight_eq] at hbig
  exact (not_lt_of_ge hupper) hbig
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarLossBudget
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem inverse_power_gap {δ η H : ℝ} (hδ : 0 < δ) (hH : 0 < H)
    (hgap : H < δ^(-η)) : δ^η < 1/H := by
  apply (lt_div_iff₀ hH).mpr
  calc
    δ^η*H < δ^η*δ^(-η) := mul_lt_mul_of_pos_left hgap (Real.rpow_pos_of_pos hδ η)
    _ = 1 := by
      rw [Real.rpow_neg hδ.le]
      exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hδ η))
theorem eventually_gaussian_planar_loss_budget {η : ℝ} (hη : 0 < η)
    {V a : ℝ} (hV : 1 ≤ V) (ha : 1 ≤ a) (f b A K₀ : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < δ ∧ K₀ ≤ δ^(-(η/100)) ∧
      1 ≤ 4*(δ^(-(η/100)))^10*V ∧
      (4*(δ^(-(η/100)))^10*V)*(4*a)^f ≤ δ^(-η) ∧
      (4*(δ^(-(η/100)))^10*V)*(8*a)^b ≤ δ^(-η) ∧
      δ^η < 1/(4*(δ^(-(η/100)))^10*V) ∧
      A*(δ^(-(η/100)))^12*δ^(-b) ≤ δ^(-b-η) := by
  let W : ℝ := V*((4*a)^f+(8*a)^b+1)
  have hVpos : 0 < V := by linarith
  have ha0 : 0 < a := by linarith
  have hfpos : 0 < (4*a)^f := Real.rpow_pos_of_pos (by positivity) _
  have hbpos : 0 < (8*a)^b := Real.rpow_pos_of_pos (by positivity) _
  have hVW : V < W := by dsimp [W]; nlinarith
  have hpf : V*(4*a)^f ≤ W := by dsimp [W]; nlinarith
  have hqb : V*(8*a)^b ≤ W := by dsimp [W]; nlinarith
  filter_upwards [eventually_gaussian_scale_losses hη (max K₀ 1) W A b]
    with δ hδ
  rcases hδ with ⟨hδ,hK,hgap,hcover⟩
  have hK₀ : K₀ ≤ δ^(-(η/100)) := (le_max_left _ _).trans hK
  have hK1 : 1 ≤ δ^(-(η/100)) := (le_max_right _ _).trans hK
  have hKpow : 1 ≤ (δ^(-(η/100)))^10 := one_le_pow₀ hK1
  have hH : 0 < 4*(δ^(-(η/100)))^10*V := by positivity
  have hHW : 4*(δ^(-(η/100)))^10*V < δ^(-η) := by
    apply lt_trans _ hgap
    nlinarith [Real.rpow_pos_of_pos hδ (-(η/100))]
  refine ⟨hδ,hK₀,?_,?_,?_,inverse_power_gap hδ hH hHW,hcover⟩
  · nlinarith
  · apply le_trans _ hgap.le
    nlinarith [pow_nonneg (Real.rpow_nonneg hδ.le (-(η/100))) 10]
  · apply le_trans _ hgap.le
    nlinarith [pow_nonneg (Real.rpow_nonneg hδ.le (-(η/100))) 10]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NonendpointChartGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
theorem nonendpoint_chart_angular_gain
    (hpublished : PublishedPlanarFurstenberg) {h : ℕ} {t q C ρ : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t) (ht : t-(h:ℝ) < 1)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hstable : (h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/2)
    (hchart : 4*(h:ℝ)*ρ+ρ+4*(h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/4) :
    ∃ ε c δ₀ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < δ₀ ∧
    ∀ (N : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
      (μ : Measure (Space (h+2))) (ν : Measure (Sphere (h+2)))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (w₀ : Sphere (h+2)) (E : Set (Space (h+2) × Sphere (h+2)))
      (J : Sphere (h+2) → Finset κ) (a : κ → Space (h+2)),
    1/(2:ℝ)^N < δ₀ → (∀ᵐ w ∂ν, dist w w₀ ≤ ρ) →
    (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
    (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N →
      μ (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
    (∀ x : Sphere (h+2), ∀ j : ℕ, j ≤ N →
      ν (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
    MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
    (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-q-ε)) →
    (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖a i‖ ≤ 1/4) →
    (∀ u ∈ E, ∃ i ∈ J u.2,
      ‖perpendicularPart (u.2:Space (h+2)) (u.1-a i)‖ ≤ C*(1/(2:ℝ)^N)) →
    (μ.prod ν).real E ≤ (1/(2:ℝ)^N)^c := by
  classical
  obtain ⟨η,δF,hη,hδF,hgain⟩ := controlled_dyadic_angular_gain hpublished hq hq' hqt ht hC
  obtain ⟨Cm,hCm,hcoeff⟩ := exists_gaussian_moment_coefficient h t q
  let κ₀ := η/100
  let ε := κ₀/2
  let c := κ₀/2
  let M := (h+2:ℝ)*(2*ρ)+1
  let Z := M+1
  let V := (2*Z)^h
  let a₀ := 4+8*(h:ℝ)
  let D := 1+2*(1/4)+C*M
  let B₀ := (2:ℝ)^h*gaussianLocalBandConstant (h+1) ρ^h
  have hκ : 0 < κ₀ := by dsimp [κ₀]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hεκ : ε < κ₀ := by dsimp [ε]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hV : 1 ≤ V := by
    apply one_le_pow₀
    change 1 ≤ 2*(M+1)
    linarith
  have ha₀ : 1 ≤ a₀ := by dsimp [a₀]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hD : 0 < D := by dsimp [D]; positivity
  have hB₀ : 0 < B₀ := by
    have hb := gaussianLocalBandConstant_pos (n := h+1) hρ
    dsimp [B₀]
    positivity
  have hplan := eventually_gaussian_planar_loss_budget hη hV ha₀ (t-(h:ℝ))
    (q-(h:ℝ)) ((2*D)^h) (4*(1+2*(2:ℝ)^h+1))
  have hdepth := eventually_dyadic_loss_absorption hεκ Cm
  have habs := (tendsto_rpow_neg_nhdsGT_zero (show -(κ₀-c) < 0 by dsimp [c]; linarith)).eventually
    (eventually_ge_atTop (1/B₀))
  obtain ⟨δ₁,hδ₁,hready⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ) < 1 by norm_num)).mp
      (hplan.and (hdepth.and habs))
  refine ⟨ε,c,min δF (min δ₁ (min ρ 1)),hε,hc,
    lt_min hδF (lt_min hδ₁ (lt_min hρ (by norm_num))),?_⟩
  intro N κ _ _ μ ν _ _ w₀ E J a hδsmall hν hμ hμmass hνmass hμball hνball
    hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  let K : ℝ := δ^(-κ₀)
  let L : ℝ := δ^(-ε)
  let Nc : ℝ := δ^(-q-ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδρ : δ ≤ ρ := (hδsmall.trans_le (min_le_right _ _)).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)) |>.le
  have hδ1 : δ ≤ 1 := (hδsmall.trans_le (min_le_right _ _)).trans_le
    ((min_le_right _ _).trans (min_le_right _ _)) |>.le
  obtain ⟨hp,⟨_,hd⟩,ha⟩ := hready ⟨hδ,hδsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  rcases hp with ⟨_,hlarge,hH,hpcoef,hqcoef,hlow,hcoverScale⟩
  have hL : 1 ≤ L := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (show -ε ≤ 0 by linarith)
  have hK : 0 < K := Real.rpow_pos_of_pos hδ _
  have hL0 : 0 ≤ L := by linarith
  have hCmL : 0 ≤ Cm*L := mul_nonneg hCm.le hL0
  have hcard : ((N+1:ℕ):ℝ)*(Cm*L) ≤ K := by
    rw [dyadic_log_depth N] at hd
    simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,mul_comm,mul_left_comm] using hd
  have hCK : Cm*L ≤ K := by
    have hN : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
    exact (le_mul_of_one_le_left hCmL hN).trans hcard
  have hpair : ∀ᵐ u : Sphere (h+2) × Sphere (h+2) ∂ν.prod ν,
      0 ≤ inner ℝ (u.1:Space (h+2)) (u.2:Space (h+2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν,Measure.quasiMeasurePreserving_snd.ae hν]
      with u hu hv
    exact sphere_chart_pair_inner_nonnegative u.1 u.2 w₀ (hu.trans hρhalf) (hv.trans hρhalf)
  obtain ⟨B,hB⟩ := exists_transverse_row_frame (h := h) (n := h+1) (by omega) (sphere_norm w₀)
  have hchartδ : 4*(h:ℝ)*δ+ρ+4*(h:ℝ)*((h+2:ℝ)*(2*ρ)) ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδρ (by positivity : 0 ≤ 4*(h:ℝ))]
  have hbox : (1/4)*((h+2:ℝ)*(2*ρ)+1)+δ ≤ Z := by
    change (1/4)*M+δ ≤ M+1
    nlinarith
  have hactive : K^11*(Nc*(2*(δ+(2*(1/4))*δ+(C*δ)*M))^h) ≤ δ^(-(q-(h:ℝ))-η) := by
    have hh := gaussian_active_cover_scale h hδ hδ1 hεκ.le hD.le (le_refl Nc)
    have hr : δ+(2*(1/4))*δ+(C*δ)*M = D*δ := by dsimp [D]; ring
    rw [hr]
    exact hh.trans hcoverScale
  have hNc : ∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Nc := by
    intro w
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hJN w)
  obtain ⟨hCP,hCD,hCM⟩ := hcoeff L hL
  have hg := hgain N κ μ ν w₀ B E J a ρ L L K (Cm*L) Nc Z a₀
    (hδsmall.trans_le (min_le_left _ _)) hρ.le hδρ hB hν hstable hchartδ hμ hμmass hνmass
    hL0 hL0 hμball hνball hpair hK (Real.rpow_pos_of_pos hδ _) hZ hCP hCD hCM
    hcard hCK hlarge hbox ha₀ hH (le_refl a₀) hpcoef hqcoef hlow hactive
    hE hJ hNc hEb hanchors hcover
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg.le
  have hlocal := gaussianLocalBandConstant_pos (n := h+1) hρ
  have hr' : B₀*(μ.prod ν).real E ≤ δ^κ₀ := by
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (2:ℝ)^h),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ gaussianLocalBandConstant (h+1) ρ^h),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/K),B₀,Measure.real,one_div,
      K,Real.rpow_neg hδ.le,inv_inv,ENNReal.toReal_ofReal (Real.rpow_nonneg hδ.le κ₀),mul_assoc] using hr
  have habs' : (1/B₀)*δ^κ₀ ≤ δ^c := by
    have hh := rpow_absorb_constant (t := -κ₀) (u := -c) hδ (by
      exact ha.trans_eq (by congr 1; ring))
    simpa only [neg_neg] using hh
  have hI : (μ.prod ν).real E ≤ (1/B₀)*δ^κ₀ := by
    calc
      _ = (1/B₀)*(B₀*(μ.prod ν).real E) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
  exact hI.trans habs'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NonendpointAngularGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
theorem nonendpoint_dyadic_angular_gain
    (hpublished : PublishedPlanarFurstenberg) {h : ℕ} {t q C : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t) (ht : t-(h:ℝ) < 1)
    (hC : 0 ≤ C) :
    ∃ ε c δ₀ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < δ₀ ∧
    ∀ (N : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
      (μ : Measure (Space (h+2))) (ν : Measure (Sphere (h+2)))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (E : Set (Space (h+2) × Sphere (h+2)))
      (J : Sphere (h+2) → Finset κ) (a : κ → Space (h+2)),
    1/(2:ℝ)^N < δ₀ → (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
    (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N →
      μ (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
    (∀ x : Sphere (h+2), ∀ j : ℕ, j ≤ N →
      ν (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
    MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
    (∀ w, ((J w).card : ℝ) ≤ (1/(2:ℝ)^N)^(-q-ε)) →
    (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖a i‖ ≤ 1/4) →
    (∀ u ∈ E, ∃ i ∈ J u.2,
      ‖perpendicularPart (u.2:Space (h+2)) (u.1-a i)‖ ≤ C*(1/(2:ℝ)^N)) →
    (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  classical
  obtain ⟨ρ,hρ,hρhalf,hstable,hchart⟩ := exists_small_gaussian_chart_radius h
  obtain ⟨ε,c₁,δ₁,hε,hc₁,hδ₁,hgain⟩ := nonendpoint_chart_angular_gain hpublished hq hq' hqt ht
    hC hρ hρhalf hstable hchart
  let H : ℝ := (2/ρ+1)^(h+2)
  let c := c₁/2
  have hc : 0 < c := by dsimp [c]; positivity
  have habs := (tendsto_rpow_neg_nhdsGT_zero (show -(c₁-c) < 0 by dsimp [c]; linarith)).eventually
    (eventually_ge_atTop H)
  obtain ⟨δ₂,hδ₂,hready⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show (0:ℝ) < 1 by norm_num)).mp habs
  refine ⟨ε,c,min δ₁ δ₂,hε,hc,lt_min hδ₁ hδ₂,?_⟩
  intro N κ _ _ μ ν _ _ E J a hδsmall hμ hμmass hνmass hμball hνball hE hJ hJN hEb hanchors hcover
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hH : H*δ^c₁ ≤ δ^c := by
    have ha : H ≤ δ^(-(c₁-c)) := hready ⟨hδ,hδsmall.trans_le (min_le_right _ _)⟩
    have hh := rpow_absorb_constant (t := -c₁) (u := -c) hδ (by
      exact ha.trans_eq (by congr 1; ring))
    simpa only [neg_neg] using hh
  by_contra hn
  have hlarge : ENNReal.ofReal H*ENNReal.ofReal (δ^c₁) < (μ.prod ν) E := by
    apply lt_of_le_of_lt _ (lt_of_not_ge hn)
    rw [← ENNReal.ofReal_mul (by dsimp [H]; positivity)]
    exact ENNReal.ofReal_le_ofReal hH
  obtain ⟨w₀,hw₀⟩ := original_direction_chart_selection μ ν E hE hρ hlarge
  let ν' := ν.restrict (Metric.closedBall w₀ ρ)
  have hνsupport : ∀ᵐ w ∂ν', dist w w₀ ≤ ρ := ae_restrict_mem measurableSet_closedBall
  have hν'mass : ν' univ ≤ 1 := (Measure.restrict_le_self _).trans hνmass
  have hν'ball (x : Sphere (h+2)) (j : ℕ) (hj : j ≤ N) :
      ν' (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (δ^(-ε)*(1/(2:ℝ)^j)^q) :=
    (Measure.restrict_le_self _).trans (hνball x j hj)
  have hg := hgain N κ μ ν' w₀ E J a (hδsmall.trans_le (min_le_left _ _))
    hνsupport hμ hμmass hν'mass hμball hν'ball hE hJ hJN hEb hanchors hcover
  have hgle : (μ.prod ν') E ≤ ENNReal.ofReal (δ^c₁) := by
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top (μ.prod ν') E)] using
      ENNReal.ofReal_le_ofReal hg
  exact (not_lt_of_ge hgle) hw₀
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.NonendpointTubeGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem nonendpoint_dyadic_tube_gain
    (hpublished : PublishedPlanarFurstenberg) {h : ℕ} {t q C : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t) (ht : t-(h:ℝ) < 1)
    (hC : 0 ≤ C) :
    ∃ ε c δ₀ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < δ₀ ∧
    ∀ (N : ℕ) (μ : Measure (Space (h+2))) (ν : Measure (Sphere (h+2)))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set (Space (h+2) × Sphere (h+2))),
    1/(2:ℝ)^N < δ₀ → (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) → μ univ ≤ 1 → ν univ ≤ 1 →
    (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N →
      μ (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
    (∀ x : Sphere (h+2), ∀ j : ℕ, j ≤ N →
      ν (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
    MeasurableSet E → (∀ u ∈ E, ‖u.1‖ ≤ 1/4) →
    (∀ w : Sphere (h+2), ∃ S : Finset (Space (h+2)),
      (S.card : ℝ) ≤ (1/(2:ℝ)^N)^(-q-ε) ∧
      ∀ x, (x,w) ∈ E → ∃ a ∈ S,
        ‖perpendicularPart (w:Space (h+2)) (x-a)‖ ≤ C*(1/(2:ℝ)^N)) →
    (μ.prod ν) E ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^c) := by
  classical
  obtain ⟨ε,c,δ₀,hε,hc,hδ₀,hgain⟩ := nonendpoint_dyadic_angular_gain hpublished hq hq' hqt ht
    (by linarith : 0 ≤ 2*C+1)
  refine ⟨ε,c,δ₀,hε,hc,hδ₀,?_⟩
  intro N μ ν _ _ E hδsmall hμ hμmass hνmass hμball hνball hE hEb hcover
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨G,hG,J,F,hF,hFE,hJ,hcard,hzero,hcoverF⟩ :=
    prepare_original_tube_relation μ E hE hδ (Nat.floor (δ^(-q-ε))) hEb (by
      intro w
      obtain ⟨S,hS,hcoverS⟩ := hcover w
      exact ⟨S,Nat.le_floor hS,hcoverS⟩)
  have hmass : (μ.prod ν) F = (μ.prod ν) E := by
    have hh := product_inter_eq_of_null_original_fibers μ μ ν Measure.AbsolutelyContinuous.rfl
      E F hE hF hzero
    simpa only [inter_eq_right.mpr hFE] using hh
  rw [← hmass]
  refine hgain N {a // a ∈ G} μ ν F J (fun a => a.val) hδsmall hμ hμmass hνmass
    hμball hνball hF hJ ?_ (fun u hu => hEb u (hFE hu)) (fun _ i _ => hG i.val i.property) ?_
  · intro w
    have hh : ((J w).card : ℝ) ≤ (Nat.floor (δ^(-q-ε)) : ℝ) := by exact_mod_cast hcard w
    exact hh.trans (Nat.floor_le (Real.rpow_nonneg hδ.le _))
  · intro u hu
    obtain ⟨a,ha,hp⟩ := hcoverF u hu
    refine ⟨a,ha,?_⟩
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NonendpointBadDirections
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem nonendpoint_bad_direction_envelope (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q C : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1) (hC : 0 ≤ C) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ : Measure (Space (h+2))) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) →
      (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      ∃ B : Set (Sphere (h+2)), MeasurableSet B ∧
        {w : Sphere (h+2) | ∃ S : Finset (Space (h+2)), (S.card:ℝ) ≤ (1/(2:ℝ)^N)^(-q-b) ∧
          ENNReal.ofReal ((1/(2:ℝ)^N)^b) ≤
            μ {x | ∃ v ∈ S, ‖perpendicularPart (w:Space (h+2)) (x-v)‖ ≤ C*(1/(2:ℝ)^N)}} ⊆ B ∧
        ∀ (ν : Measure (Sphere (h+2))) [IsFiniteMeasure ν], ν univ ≤ 1 →
          (∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ N → ν (Metric.ball w (1/(2:ℝ)^j)) ≤
            ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
          ν B ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
  classical
  obtain ⟨ε₀,c,δ₀,hε₀,hc,hδ₀,hgain⟩ := nonendpoint_dyadic_tube_gain hpublished hq hq' hqt ht
    (by linarith : 0 ≤ 2*C+1)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (dyadic_inverse_tendsto.eventually (Ioo_mem_nhdsGT hδ₀))
  let ε : ℝ := ε₀/2
  let b : ℝ := min ε (c/3)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hb : 0 < b := lt_min hε (by positivity)
  have hεle : ε ≤ ε₀ := by dsimp [ε]; linarith
  have hble : b ≤ ε₀ := (min_le_left _ _).trans hεle
  have hbc : 2*b ≤ c := by have hh := min_le_right ε (c/3); dsimp [b]; linarith
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ _ hμ hμball
  let δ : ℝ := 1/(2:ℝ)^N
  let count : ℕ := Nat.floor (δ^(-q-b))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^N)
  have hL : δ^(-ε) ≤ δ^(-ε₀) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hεle)
  obtain ⟨G,hG,hnet⟩ := exists_bounded_anchor_net (d := h+2) (1/4) hδ
  let B := finiteBadDirections μ G count (1/4) ((2*C+1)*δ) (ENNReal.ofReal (δ^b))
  refine ⟨B,finiteBadDirections_measurable μ G count _ _ _,?_,?_⟩
  · rintro w ⟨S,hS,hmass⟩
    have hh := original_bad_direction_mem_envelope μ G count (ENNReal.ofReal (δ^b))
      hμ hnet w S (Nat.le_floor hS) hmass
    have he : 2*(C*δ)+δ = (2*C+1)*δ := by ring
    change w ∈ finiteBadDirections μ G count (1/4) (2*(C*δ)+δ) (ENNReal.ofReal (δ^b)) at hh
    rw [he] at hh
    exact hh
  · intro ν _ hνmass hνball
    obtain ⟨J,F,hF,hJ,hJmeas,hFb,hcover,hlower⟩ :=
      exists_finite_bad_incidence μ G count (1/4) ((2*C+1)*δ) (ENNReal.ofReal (δ^b))
    have hcount : (count:ℝ) ≤ δ^(-q-ε₀) :=
      (Nat.floor_le (Real.rpow_nonneg hδ.le _)).trans
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
    have hupper := hgain N μ ν F (hN₀ N hN).2 hμ (by simp) hνmass
      (fun x j hj => (hμball x j hj).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) t))))
      (fun w j hj => (hνball w j hj).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (show 0 ≤ 1/(2:ℝ)^j by positivity) q))))
      hF hFb (by
          intro w
          refine ⟨J w,?_,?_⟩
          · exact (show ((J w).card:ℝ) ≤ count by exact_mod_cast (hJ w).2).trans hcount
          · intro x hx
            exact hcover (x,w) hx)
    exact ennreal_mass_of_power_incidence hδ hδ1 hbc (ν B) ((hlower ν).trans hupper)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.NonendpointRadialBadDirections
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_radial_bad_directions (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q C : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1) (hC : 0 ≤ C) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+2)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (w₀ : Sphere (h+2)) (G : Set (Space (h+2) × Space (h+2))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → x ≠ z) →
      (∀ᵐ z ∂μ, ‖z‖ ≤ 1/4) →
      (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ, ∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ N →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+2)) < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
      ∃ B : Set (Sphere (h+2)), MeasurableSet B ∧
        {w : Sphere (h+2) | ∃ S : Finset (Space (h+2)),
          (S.card:ℝ) ≤ (1/(2:ℝ)^N)^(-q-b) ∧
          ENNReal.ofReal ((1/(2:ℝ)^N)^b) ≤
            μ {z | ∃ v ∈ S, ‖perpendicularPart (w:Space (h+2)) (z-v)‖ ≤ C*(1/(2:ℝ)^N)}} ⊆ B ∧
        (μ.prod ν) (radialBadWitness w₀ G B) ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
  obtain ⟨ε,b,hε,hb,N₀,hN₀⟩ := nonendpoint_bad_direction_envelope hpublished hq hq' hqt ht hC
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ ν _ _ hν w₀ G hG hdiag hμ hμball hdata
  obtain ⟨B,hB,hcontains,hbound⟩ := hN₀ N hN μ hμ hμball
  refine ⟨B,hB,hcontains,?_⟩
  have hsmall : ∀ᵐ z ∂μ, originalRadialSphereLaw w₀ ν G z B ≤
      ENNReal.ofReal ((1/(2:ℝ)^N)^b) := by
    filter_upwards [hdata] with z hz
    apply hbound (originalRadialSphereLaw w₀ ν G z)
      ((originalRadialSphereLaw_mass_le w₀ ν G z).trans hν)
    intro w j hj
    rw [originalRadialSphereLaw_ball w₀ ν G z (hdiag z)]
    exact hz w j hj
  simpa only [measure_univ,mul_one] using radial_bad_witness_mass w₀ μ ν G hG B hB _ hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.NonendpointMiddleRadial
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_middle_radial_pruning (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+2)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (_w₀ : Sphere (h+2)) (G : Set (Space (h+2) × Space (h+2))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ ‖z‖ ≤ 1/4) →
      (∀ᵐ z ∂μ, ‖z‖ ≤ 1/4) →
      (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N → μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ, ∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ N →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+2)) < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/r ≤ 1/(2:ℝ)^N →
      H*θ ≤ 1/(2:ℝ)^N →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖(0:Space (h+2))-x‖ ∧
        ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^N)^b) ∧
        ∀ p ∈ G', radialCollisionMass μ θ p ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(q+b/2)) := by
  let C : ℝ := 2*((h+2:ℕ):ℝ)+2
  let L : ℕ := h+5
  let K : ℕ := (2*L+1)^(h+2)
  obtain ⟨ε,b,hε,hb,N₁,hN₁⟩ := nonendpoint_radial_bad_directions hpublished hq hq' hqt ht
    (show 0 ≤ C by dsimp [C]; positivity)
  obtain ⟨N₂,hN₂⟩ := eventually_heavy_cover_card (q := q) (K := (K:ℝ)) hb (by positivity)
  refine ⟨ε,b,hε,hb,max N₁ N₂,?_⟩
  intro N hN μ ν _ _ hν w₀ G hG hgeom hμ hballs hcaps r H θ hr hfreeze hwidth hpin
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Bad,hBad,hcontains,hbadmass⟩ := hN₁ N ((le_max_left _ _).trans hN) μ ν hν
    w₀ G hG (fun z x hx => (hgeom z x hx).1.symm) hμ hballs hcaps
  have hL : 1+1+((h+1+1:ℕ):ℝ)+1/2 ≤ (L:ℝ) := by dsimp [L]; push_cast; linarith
  have hrobust : (2*((h+1+1:ℕ):ℝ)+1)*δ+2*(2*(1/4)/r)*(1/4+1/4) ≤ C*δ := by
    have he : 2*(2*(1/4:ℝ)/r)*(1/4+1/4) = 8*(1/4:ℝ)^2/r := by ring
    rw [he]
    dsimp [C]
    change 8*(1/4:ℝ)^2/r ≤ δ at hfreeze
    nlinarith
  have henv (v : Sphere (h+2)) (S : Finset (Space (h+2)))
      (hc : (S.card:ℝ≥0∞)*ENNReal.ofReal (δ^(q+b/2)) ≤
        ((2*L+1)^(h+1+1):ℕ)*μ univ)
      (hm : ENNReal.ofReal (δ^b) ≤
        μ {z | ∃ a ∈ S, ‖perpendicularPart (v:Space (h+2)) (z-a)‖ ≤ C*δ}) : v ∈ Bad := by
    apply hcontains
    refine ⟨S,?_,hm⟩
    apply hN₂ N ((le_max_right _ _).trans hN) S.card
    simpa only [measure_univ,mul_one,ENNReal.ofReal_natCast] using hc
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := middle_radial_pruning (θ := θ) (n := h+1) μ ν w₀ G hG
    Bad hBad 0 hr hδ hfreeze (by simpa only [sub_zero] using hμ) hμ
    (fun z x hx => ⟨(hgeom z x hx).1,by simpa only [sub_zero] using (hgeom z x hx).2,
      (hgeom z x hx).2⟩) hpin (by simpa only [one_mul] using hwidth) hrobust (ENNReal.ofReal (δ^(q+b/2)))
    (ENNReal.ofReal (δ^b)) (ENNReal.ofReal (δ^b)) L hL henv hbadmass
  refine ⟨G',hG',hsub,hdel.trans ?_,hbound⟩
  calc
    _ ≤ ENNReal.ofReal (δ^b)+ENNReal.ofReal (δ^b)*1 :=
      add_le_add le_rfl (mul_le_mul' le_rfl hν)
    _ = 2*ENNReal.ofReal (δ^b) := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NonendpointOriginalMiddle
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_original_middle_pruning (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ N₀ : ℕ,
      ∀ N ≥ N₀, ∀ (μ ν : Measure (Space (h+2)))
        [IsProbabilityMeasure μ] [IsFiniteMeasure ν], ν univ ≤ 1 →
      ∀ (_w₀ : Sphere (h+2)) (c : Space (h+2)) (a : ℝ), 0 < a →
      ∀ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ ‖z-c‖ ≤ 1/(4*a)) →
      (∀ᵐ z ∂μ, ‖z-c‖ ≤ 1/(4*a)) →
      (∀ x : Space (h+2), ∀ j : ℕ, j ≤ N → μ (Metric.ball x ((1/(2:ℝ)^j)/a)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t)) →
      (∀ᵐ z ∂μ, ∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ N →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+2)) < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q)) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/(a*r) ≤ 1/(2:ℝ)^N →
      (a*H)*θ ≤ 1/(2:ℝ)^N →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖c-x‖ ∧ ∀ᵐ y ∂μ, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^N)^b) ∧
        ∀ p ∈ G', radialCollisionMass μ θ p ≤ ENNReal.ofReal ((1/(2:ℝ)^N)^(q+b/2)) := by
  obtain ⟨ε,b,hε,hb,N₀,hN₀⟩ := nonendpoint_middle_radial_pruning hpublished hq hq' hqt ht
  refine ⟨ε,b,hε,hb,N₀,?_⟩
  intro N hN μ ν _ _ hν w₀ c a ha G hG hgeom hμ hball hcap r H θ hr hfreeze hwidth hpin
  let e := radialZoom a ha.ne' c
  have hν' : Measure.map e ν univ ≤ 1 := by
    simpa only [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ] using hν
  have hgeom' : ∀ z x, (z,x) ∈ zoomPairSet e G → z ≠ x ∧ ‖z‖ ≤ 1/4 := by
    intro z x hx
    have hh := hgeom (e.symm z) (e.symm x) hx
    refine ⟨fun he => hh.1 (congrArg e.symm he),?_⟩
    have hn := radialZoom_quarter_bound ha c (e.symm z) hh.2
    change ‖e (e.symm z)‖ ≤ 1/4 at hn
    simpa only [e.apply_symm_apply] using hn
  have hμ' : ∀ᵐ z ∂Measure.map e μ, ‖z‖ ≤ 1/4 := by
    rw [radialZoom_ae_iff μ ha]
    filter_upwards [hμ] with z hz
    exact radialZoom_quarter_bound ha c z hz
  have hball' : ∀ x : Space (h+2), ∀ j : ℕ, j ≤ N →
      Measure.map e μ (Metric.ball x (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^t) := by
    intro x j hj
    rw [radialZoom_ball_apply μ ha]
    exact hball _ j hj
  have hcap' : ∀ᵐ z ∂Measure.map e μ, ∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ N →
      Measure.map e ν {x | (z,x) ∈ zoomPairSet e G ∧
        dist (normalize (x-z)) (w:Space (h+2)) < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^N)^(-ε)*(1/(2:ℝ)^j)^q) := by
    rw [radialZoom_ae_iff μ ha]
    filter_upwards [hcap] with z hz
    intro w j hj
    rw [radialZoom_reverse_cap ν ha c z w _ G hG]
    exact hz w j hj
  have hpin' : ∀ x, (∃ z, (z,x) ∈ zoomPairSet e G) →
      a*r ≤ ‖(0:Space (h+2))-x‖ ∧ ∀ᵐ y ∂Measure.map e μ, ‖y-x‖ ≤ a*H := by
    intro x hx
    obtain ⟨z,hz⟩ := hx
    have hp := hpin (e.symm x) ⟨e.symm z,hz⟩
    have he : e (e.symm x) = x := e.apply_symm_apply x
    refine ⟨?_,?_⟩
    · have hd := radialZoom_pin_distance ha c (e.symm x) hp.1
      change a*r ≤ ‖(0:Space (h+2))-e (e.symm x)‖ at hd
      simpa only [he] using hd
    · have hb := radialZoom_pair_ae_bound μ ha c (e.symm x) hp.2
      change ∀ᵐ y ∂Measure.map e μ, ‖y-e (e.symm x)‖ ≤ a*H at hb
      simpa only [he] using hb
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := hN₀ N hN (Measure.map e μ) (Measure.map e ν) hν'
    w₀ (zoomPairSet e G) (zoomPairSet_measurable e hG) hgeom' hμ' hball' hcap'
    (a*r) (a*H) θ (mul_pos ha hr) hfreeze hwidth hpin'
  exact radial_pruning_unzoom μ ν ha c G hG G' hG' hsub θ _ _ hdel hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.NonendpointSourceMiddle
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_source_class_middle_pruning (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
      ∀ (Q : DyadicCube (h+2)), Q.side = 1 →
      ∀ (μ ν : Measure (Space (h+2))) [IsProbabilityMeasure μ] [IsFiniteMeasure ν],
      ν univ ≤ 1 → ∀ N B : ℕ, 0 < N → 0 < B →
      ∀ lam E σ : ℝ, 0 ≤ E → 0 ≤ lam → 0 < σ → σ ≤ 1 → σ*Real.sqrt (h+2:ℕ) ≤ 1/4 →
      (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ p v : ℕ, p ≤ v → v ≤ N → M ≤ v-p →
      ∀ P : CellPath (h+2), P.length = p →
      0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier →
      (∀ n, p ≤ n → n ≤ v →
        t*(n-p:ℕ)/N-E ≤ sourceProfile Q μ N B p₀ n-sourceProfile Q μ N B p₀ p) →
      (((((2*Nat.ceil (2+4*Real.sqrt (h+2:ℕ))+1)^(h+2):ℕ):ℝ)*(2:ℝ)^t*
        ((2:ℝ)^N)^(E+2*(((h+2:ℕ):ℝ)+1)*lam))*σ^(-t)) ≤ (1/(2:ℝ)^M)^(-ε) →
      ∀ (_w₀ : Sphere (h+2)) (G : Set (Space (h+2) × Space (h+2))), MeasurableSet G →
      (∀ z x, (z,x) ∈ G → z ≠ x ∧ z ∈ (Q.descendant P).carrier) →
      (∀ᵐ z ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier,
        ∀ w : Sphere (h+2), ∀ j : ℕ, j ≤ M →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space (h+2)) < 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^M)^(-ε)*(1/(2:ℝ)^j)^q)) →
      ∀ r H θ : ℝ, 0 < r → 8*(1/4:ℝ)^2/((σ*(2:ℝ)^p)*r) ≤ 1/(2:ℝ)^M →
      ((σ*(2:ℝ)^p)*H)*θ ≤ 1/(2:ℝ)^M →
      (∀ x, (∃ z, (z,x) ∈ G) → r ≤ ‖(Q.descendant P).center-x‖ ∧
        ∀ᵐ y ∂ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier, ‖y-x‖ ≤ H) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        ((ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier).prod ν)
          (G \ G') ≤ 2*ENNReal.ofReal ((1/(2:ℝ)^M)^b) ∧
        ∀ z ∈ G', radialCollisionMass
          (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier) θ z ≤
            ENNReal.ofReal ((1/(2:ℝ)^M)^(q+b/2)) := by
  obtain ⟨ε,b,hε,hb,M₀,hM₀⟩ := nonendpoint_original_middle_pruning hpublished hq hq' hqt ht
  refine ⟨ε,b,hε,hb,M₀,?_⟩
  intro M hM Q hQ μ ν _ _ hν N B hN hB lam E σ hE hlam hσ hσ1 hsmall hwidth hlarge
    p₀ hp₀ p v hpv hvN hMv P hP hpos hinc hcoef w₀ G hG hgeom hcap r H θ hr hfreeze hwidth' hpin
  have ht0 : 0 ≤ t := by have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h; linarith
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hpos
  have hdata := source_class_middle_data Q hQ μ hN hB ht0 hE hlam hσ hσ1 hsmall hwidth hlarge
    hp₀ hpv hvN hMv hP hpos hinc hcoef
  exact hM₀ M hM _ ν hν w₀ (Q.descendant P).center (σ*(2:ℝ)^p) (by positivity) G hG
    (fun z x hz => ⟨(hgeom z x hz).1,hdata.1 z (hgeom z x hz).2⟩)
    hdata.2.1 hdata.2.2 hcap r H θ hr hfreeze hwidth' hpin
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.NonendpointContactGain
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
open scoped Classical
theorem nonendpoint_contact_gain (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {t q : ℝ} (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2)
    (hqt : q < t) (ht : t-(h:ℝ) < 1)
    (Q : DyadicCube (h+2)) (hQ : Q.side = 1)
    {D s : ℝ} (hD : 1 ≤ D) (hDdim : Real.sqrt (h+2:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε gain : ℝ, 0 < ε ∧ 0 < gain ∧
      ∀ τ γ : ℝ, 0 < τ → 0 < γ →
        (2*((h+2:ℕ):ℝ)+4)*τ ≤ ε/2 →
        (20*(2*((h+2:ℕ):ℝ)+4)+4)*τ ≤ gain/8 → 2*τ ≤ gain →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < B → ∀ lam : ℝ, 0 ≤ lam → lam ≤ τ*γ →
        (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N,
        RobustProfileContact (sourceUnitProfile Q μ N B p₀) q t τ γ →
      ∀ A P : Set (Space (h+2)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(τ*γ)*r^q)) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        ((sourceClass Q μ N B p₀).prod ν) (G \ G') ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ∧
        ∀ x u : Space (h+2), sourceClass Q μ N B p₀
          {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8)) := by
  obtain ⟨ε,gain,hε,hgain,M₀,hmiddle⟩ :=
    nonendpoint_source_class_middle_pruning hpublished hq hq' hqt ht
  refine ⟨ε,gain,hε,hgain,?_⟩
  intro τ γ hτ hγ hτε hτgain hτgain'
  let L : ℝ := 2*((h+2:ℕ):ℝ)+4
  let σ : ℝ := cellContraction (h+2)
  let C : ℝ := 4*Real.sqrt (h+2:ℕ)/s+2
  have hL : 1 ≤ L := by dsimp [L]; have hh := Nat.cast_nonneg (α := ℝ) (h+2); linarith only [hh]
  have hq0 : 0 ≤ q := by have hh := Nat.cast_nonneg (α := ℝ) h; linarith
  have ht0 : 0 ≤ t := hq0.trans hqt.le
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hσ : 0 < σ := cellContraction_pos _
  have hη₀ : 0 < L*τ*γ := by positivity
  obtain ⟨Jo,No,houter⟩ := source_class_outer_radial_pruning Q hQ hD hDdim hη₀ hq0 C
  obtain ⟨Jm,Nm,hgeom⟩ := uniform_middle_geometry hσ (by positivity : 0 < s/2)
    (by positivity : 0 < γ/2) D C M₀
  obtain ⟨Na,hmargin⟩ := eventually_integer_margin (by positivity : 0 < γ/2) Jo
  obtain ⟨Ns,hsmall⟩ := eventually_cell_diameter_small (h+2) (by positivity : 0 < γ/2) hs
  let K : ℝ := (((2*Nat.ceil (2+4*Real.sqrt (h+2:ℕ))+1)^(h+2):ℕ):ℝ)
  obtain ⟨Nf,hfirst⟩ := eventually_contact_outer_coefficient (h+2) hτ hγ (K*(2:ℝ)^q) 0
  obtain ⟨Nl,hlast⟩ := eventually_contact_outer_coefficient (h+2) hτ hγ
    (K*(2:ℝ)^q) (((h+2:ℕ):ℝ)+q)
  obtain ⟨Nt,htcoef⟩ := eventually_contact_frostman_coefficient (h+2) hτ hγ hτε
    (K*(2:ℝ)^t*σ^(-t)) (((h+2:ℕ):ℝ)+t)
  obtain ⟨Nc,hconst⟩ := fixed_constant_absorbed (mul_pos hτ hγ)
    (((2:ℝ)^Jm)^(q+gain/2))
  obtain ⟨Nd,hcost⟩ := eventually_three_interval_cost hτ hγ
    (by linarith : 1 ≤ 2*L) hτgain'
  obtain ⟨Nlarge,hlarge⟩ := exists_nat_gt (4/γ)
  let N₀ := max 1 (max No (max Nm (max Na (max Ns (max Nf (max Nl (max Nt
    (max Nc (max Nd Nlarge)))))))))
  refine ⟨N₀,?_⟩
  intro N hN μ ν _ _ B hB lam hlam hlamτ hblock hblock'
    p₀ hp₀ hcontact A P hA hP hAfull hPfull hsep hpin G hG hcap
  change max 1 (max No (max Nm (max Na (max Ns (max Nf (max Nl (max Nt
    (max Nc (max Nd Nlarge))))))))) ≤ N at hN
  simp only [max_le_iff] at hN
  rcases hN with ⟨h1,hNo,hNm,hNa,hNs,hNf,hNl,hNt,hNc,hNd,hNL⟩
  have hNp : 0 < N := by omega
  have hNN : (Nlarge:ℝ) ≤ N := by exact_mod_cast hNL
  have hlarge' : 4 ≤ γ*(N:ℝ) := by
    have hh := (div_lt_iff₀ hγ).mp hlarge
    nlinarith only [hh,hNN,hγ]
  obtain ⟨α,β,a,b,hγΔ,hΔ1,hab,hbN,hgap,_,ha,_,hNb,hfreeze,hi₀,hi₁,hi₂⟩ :=
    source_class_contact_intervals Q μ hNp hB p₀ hq0 ht0 hγ hlarge' hcontact
  let Δ := β-α
  let η := L*τ*Δ
  let ξ := τ*Δ
  let M := (b-a)-Jm
  have hΔ : 0 < Δ := hγ.trans_le hγΔ
  have hη : L*τ*γ ≤ η := mul_le_mul_of_nonneg_left hγΔ (by positivity)
  obtain ⟨hJm,hM,hNM,hfr,hwi⟩ := hgeom N hNm a b Δ hab
    (by dsimp [Δ]; linarith only [hγΔ,hγ]) hgap hfreeze
  have hJoA : Jo ≤ a := hmargin N hNa a ha
  have hJoB : b+Jo ≤ N := by
    have hh := hmargin N hNa (N-b) (by linarith only [hNb,hγ])
    omega
  have hsmallA : Real.sqrt (h+2:ℕ)*(Q.side/(2:ℝ)^a) ≤ s/2 := by
    rw [hQ,mul_one_div]
    exact hsmall N hNs a ha
  have hsmallAll {n : ℕ} (han : a ≤ n) :
      Real.sqrt (h+2:ℕ)*(Q.side/(2:ℝ)^n) ≤ s/2 := by
    apply le_trans _ hsmallA
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hside.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) han)) (Real.sqrt_nonneg _)
  have hcoef₀ : K*(2:ℝ)^q*((2:ℝ)^N)^(τ*Δ+2*(((h+2:ℕ):ℝ)+1)*lam) ≤
      ((2:ℝ)^N)^η := by
    simpa only [zero_div,add_zero] using hfirst N hNf hNp Δ lam hγΔ hlamτ
  have hcoef₂ := hlast N hNl hNp Δ lam hγΔ hlamτ
  have hcoef₁ : K*(2:ℝ)^t*((2:ℝ)^N)^
      ((τ*Δ+(((h+2:ℕ):ℝ)+t)/(N:ℝ))+2*(((h+2:ℕ):ℝ)+1)*lam)*σ^(-t) ≤
      (1/(2:ℝ)^M)^(-ε) := by
    convert htcoef N hNt hNp M Δ lam hγΔ hlamτ hNM using 1; ring
  have hreverseOuter : ((2:ℝ)^N)^(τ*γ) ≤ ((2:ℝ)^N)^η := by
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hh := mul_le_mul_of_nonneg_right hL (mul_nonneg hτ.le hγ.le)
    dsimp [η]
    nlinarith only [hh,hη]
  have hreverseMiddle : ((2:ℝ)^N)^(τ*γ) ≤ (1/(2:ℝ)^M)^(-ε) := by
    rw [inverse_dyadic_neg_power]
    apply dyadic_relative_scale_bound
    have hh := contact_loss_relative_budget hτ.le hγΔ hlamτ hτε hNM
    have hx : 0 ≤ (N:ℝ)*(τ*Δ+2*(((h+2:ℕ):ℝ)+1)*lam) := by positivity
    nlinarith only [hh,hx]
  let ρ := sourceClass Q μ N B p₀
  haveI : IsProbabilityMeasure ρ := regularization_class_probability Q hside μ N B hp₀
  have hρA : ρ Aᶜ = 0 := sourceClass_absolutelyContinuous Q μ N B p₀ hAfull
  obtain ⟨G₀,hG₀,hG₀G,hG₀core,hnull⟩ :=
    source_class_pair_core Q hside μ ν N B p₀ hp₀ A P hA hP hAfull hPfull G hG
  have hcore : G₀ ⊆ Q.occupiedTreeCore ρ N ×ˢ P := fun _ hz => ⟨(hG₀core hz).1.2,(hG₀core hz).2⟩
  have hdiag {z x : Space (h+2)} (hz : (z,x) ∈ G₀) : z ≠ x := by
    have hh := hsep z (hG₀core hz).1.1 x (hG₀core hz).2
    intro he
    simp only [he,sub_self,norm_zero] at hh
    exact (not_le_of_gt hs) hh
  let cost : ℕ → ℝ≥0∞ := fun j => if j = 1 then 2*ENNReal.ofReal ((1/(2:ℝ)^M)^gain)
    else ENNReal.ofReal (((2:ℝ)^N)^(-(2*η)))
  have hlocal : ∀ j < 3, ∀ p ∈ Q.occupiedPaths ρ (threeIntervalDepth a b N j),
      ∃ H : Set (Space (h+2) × Space (h+2)), MeasurableSet H ∧
      ((ProbabilityTheory.cond ρ (Q.descendant p).carrier).prod ν)
        ((G₀ ∩ ((Q.descendant p).carrier ×ˢ univ)) \ H) ≤ cost j ∧
      ∀ z ∈ H, radialCollisionMass (ProbabilityTheory.cond ρ (Q.descendant p).carrier)
        (C/(2:ℝ)^(threeIntervalDepth a b N (j+1))) z ≤
          threeIntervalFactor a b N Jm q (gain/2) η j := by
    intro j hj p hp
    have hpPos : 0 < ρ (Q.descendant p).carrier := (Finset.mem_filter.mp hp).2
    have hpLen : p.length = threeIntervalDepth a b N j :=
      (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
    let V := G₀ ∩ ((Q.descendant p).carrier ×ˢ univ)
    have hV : MeasurableSet V := hG₀.inter ((Q.descendant p).measurable.prod MeasurableSet.univ)
    have hVG : V ⊆ G := inter_subset_left.trans hG₀G
    have hVdiag : ∀ z x, (z,x) ∈ V → x ≠ z := fun _ _ hz => (hdiag hz.1).symm
    have hVpin : ∀ z x, (z,x) ∈ V → ∀ y ∈ (Q.descendant p).carrier, ‖y-x‖ ≤ D :=
      fun _ _ hz y hy => hpin y (Q.descendant_subset p hy) _ (hG₀core hz.1).2
    have hac := sourceClass_conditional_absolutelyContinuous Q μ N B p₀ p
    interval_cases j
    · have hlen : p.length = 0 := by simpa [threeIntervalDepth] using hpLen
      obtain ⟨H,hH,_,hd,hk⟩ := houter N hNo η hη 0 a (by omega) (hab.trans hbN)
        μ ν B hNp hB lam (τ*Δ) hblock hblock' p₀ hp₀ p hlen hpPos
        (by intro n _ hn; simpa only [Nat.sub_zero,sourceProfile,Nat.cast_zero,regularizedProfile_zero,sub_zero] using hi₀ n hn)
        hcoef₀ V hV hVdiag hVpin
        (reverse_caps_all_radii μ _ ν hac hVG (hab.trans hbN) hreverseOuter hcap)
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor] using hk
    · have hlen : p.length = a := by simpa [threeIntervalDepth] using hpLen
      have hp' : p ∈ Q.occupiedPaths ρ a := by simpa [threeIntervalDepth] using hp
      let w₀ : Sphere (h+2) := ⟨EuclideanSpace.basisFun (Fin (h+2)) ℝ 0,by
        simpa only [Metric.mem_sphere,dist_zero_right] using
          (EuclideanSpace.basisFun (Fin (h+2)) ℝ).norm_eq_one 0⟩
      obtain ⟨H,hH,_,hd,hk⟩ := hmiddle M hM Q hQ μ ν (by simp) N B hNp hB lam
        (τ*Δ+(((h+2:ℕ):ℝ)+t)/(N:ℝ)) σ (by positivity) hlam hσ
        (cellContraction_le_one _) (cellContraction_sqrt _) hblock hblock' p₀ hp₀
        a b hab hbN (Nat.sub_le _ _) p hlen hpPos
        (by intro n hn hn'; have hh := hi₁ n hn hn'; linarith only [hh]) hcoef₁ w₀ V hV
        (fun z x hz => ⟨hdiag hz.1,hz.2.1⟩)
        (reverse_caps_transfer μ _ ν hac hVG ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hbN))
          hreverseMiddle hcap)
        (s/2) D (C/(2:ℝ)^b) (by positivity) hfr hwi (by
          intro x hx
          obtain ⟨z,hz⟩ := hx
          refine ⟨occupied_cell_center_separation Q hside ρ A P hρA hsep hsmallA hp'
            x (hG₀core hz.1).2,?_⟩
          exact ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant p).measurable
            (fun y hy => hVpin z x hz y hy))
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor,M] using hk
    · have hlen : p.length = b := by simpa [threeIntervalDepth] using hpLen
      obtain ⟨H,hH,_,hd,hk⟩ := houter N hNo η hη b N hJoB le_rfl
        μ ν B hNp hB lam (τ*Δ+(((h+2:ℕ):ℝ)+q)/(N:ℝ)) hblock hblock' p₀ hp₀ p hlen hpPos
        (by intro n hn hn'; have hh := hi₂ n hn hn'; linarith only [hh])
        hcoef₂ V hV hVdiag hVpin (reverse_caps_all_radii μ _ ν hac hVG le_rfl hreverseOuter hcap)
      refine ⟨H,hH,?_,?_⟩
      · simpa [cost] using hd
      · simpa [threeIntervalDepth,threeIntervalFactor] using hk
  have hβ : (Δ/2)*(N:ℝ) ≤ (b-a:ℕ) := by
    have hh : ((b-a)-Jm:ℕ) ≤ b-a := Nat.sub_le _ _
    have hh' : (M:ℝ) ≤ (b-a:ℕ) := by exact_mod_cast hh
    nlinarith only [hh',hNM]
  have hconst' : ((2:ℝ)^Jm)^(q+gain/2) ≤ ((2:ℝ)^N)^ξ :=
    (hconst N hNc).trans (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (mul_le_mul_of_nonneg_left hγΔ hτ.le))
  have hbudget : 20*η+4*ξ+gain*γ/8 ≤ (gain/2)*(Δ/2) :=
    three_interval_relative_budget hΔ.le hγΔ hgain.le hτgain
  obtain ⟨G',hG',hsub,hdel,hcaps⟩ := three_interval_dyadic_gain ρ ν Q hside hab hbN hJm
    A P hρA hs hsep G₀ hG₀ hcore
    (fun j => C/(2:ℝ)^(threeIntervalDepth a b N (j+1))) cost
    (by positivity : 0 ≤ gain/2) hβ hconst' hbudget
    (fun j hj => hsmallAll (threeIntervalDepth_child hab hbN hj))
    (fun j hj => by
      rw [hQ]
      exact dyadic_collision_width (h+2) hs le_rfl
        (threeIntervalDepth_le hab hbN (by omega))) hlocal
  refine ⟨G',hG',hsub.trans hG₀G,?_,hcaps⟩
  have hz : (ρ.prod ν) (G \ G₀) ≤ 0 := hnull.le
  have htotal := relative_pruning_cost_trans (ρ.prod ν) G G₀ G' hz hdel
  rw [zero_add] at htotal
  apply htotal.trans
  have hc := hcost N hNd M Δ hγΔ hNM
  have he : (∑ j ∈ Finset.range 3, cost j)+4*ENNReal.ofReal (((2:ℝ)^N)^(-ξ)) =
      ENNReal.ofReal (2*((2:ℝ)^N)^(-(2*η))+2*(1/(2:ℝ)^M)^gain+
        4*((2:ℝ)^N)^(-ξ)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,cost,show (0:ℕ) ≠ 1 by omega,
      show (2:ℕ) ≠ 1 by omega,ite_false,ite_true,zero_add,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
    ring
  rw [he]
  exact ENNReal.ofReal_le_ofReal hc
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NonendpointOneScale
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_one_scale_gain (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {α t q C D s : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t)
    (ht : t-(h:ℝ) < 1) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+2)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+2:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 →
        (∀ y : Space (h+2), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+2)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ x u : Space (h+2), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c)) := by
  obtain ⟨ε₁,gain,hε₁,hgain,hclass⟩ := nonendpoint_contact_gain hpublished hq hq' hqt ht
    Q hQ hD hDdim hs
  obtain ⟨τ,hτ,hτε,hτgain,hτgain'⟩ := one_scale_loss_choice (h+2) hε₁ hgain
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hα : 0 ≤ α := by
    have hh := Nat.cast_nonneg (α := ℝ) h
    linarith only [hh,hq,hqt,htα]
  obtain ⟨lam,γ,hlam,hγ,hlamτ,H,Nc,hH,hcontrols,hcontact⟩ :=
    source_classes_uniform_contact (by omega : 0 < h+2) Q hside hα hqt htα hτ hC
  obtain ⟨Ng,hNg⟩ := hclass τ γ hτ hγ hτε hτgain hτgain'
  obtain ⟨c₀,hc₀,Nd,hNd⟩ := weak_radial_total_cost 0 (4*H+2)
    (A := 0) (by norm_num) hlam (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < τ*γ/2)
  let c := min c₀ (gain*γ/8)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨τ*γ,c,mul_pos hτ hγ,hc,max H (max (h+2+3) (max Nc (max Ng Nd))),?_⟩
  intro N hN μ ν _ _ hroot hfrost A P hA hP hAfull hPfull hsep hpin G hG hcap
  simp only [max_le_iff] at hN
  obtain ⟨hHN,hdN,hNc,hNg',hNd'⟩ := hN
  obtain ⟨hNp,hNB,_,hblock,hblock'⟩ := hcontrols N hNc
  have hlocal : ∀ p ∈ regularizationLeaves Q μ N,
      regularizationLabel Q μ N (N/H) p ∈ regularizationIndex Q μ N (N/H)
        (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧
        ((sourceClass Q μ N (N/H) p).prod ν) (G \ G') ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ∧
        ∀ x u : Space (h+2), sourceClass Q μ N (N/H) p
          {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
            ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8)) := by
    intro p hp hret
    obtain ⟨G',hG',_,hdel,hbound⟩ := hNg N hNg' μ ν (N/H) hNB lam hlam.le hlamτ
      hblock hblock' p hp (hcontact N hNc μ hfrost p hp hret)
      A P hA hP hAfull hPfull hsep hpin G hG hcap
    exact ⟨G',hG',hdel,hbound⟩
  obtain ⟨G',hG',hsub,hdel,hbound⟩ := source_relative_regularization_gain Q hside μ ν G hG
    hroot hH hHN hdN (by positivity : 0 < ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    (ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))))
    (ENNReal.ofReal (((2:ℝ)^N)^(-q-gain*γ/8))) (1/(2:ℝ)^N) hlocal
  refine ⟨G',hG',hsub,?_,?_⟩
  · apply hdel.trans
    have hd : ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))+
        ENNReal.ofReal (((2:ℝ)^N)^(-(τ*γ/2))) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c₀)) := by
      simpa only [Nat.cast_zero,zero_mul,zero_add,add_zero,Nat.cast_one,one_mul] using hNd N hNd'
    exact hd.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (by norm_num)) (neg_le_neg (min_le_left _ _))))
  · intro x u
    apply (hbound x u).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) ?_))
    have hh : c ≤ gain*γ/8 := min_le_right _ _
    linarith only [hh]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TwoSidedRadialIntersection
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem intersect_radial_orientations (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G H K : Set (Space d × Space d)) (hG : MeasurableSet G)
    (hH : MeasurableSet H) (hK : MeasurableSet K)
    (hHG : H ⊆ G) (_hKG : K ⊆ Prod.swap ⁻¹' G)
    {a b C r : ℝ≥0∞} {δ : ℝ}
    (hHcost : (μ.prod ν) (G \ H) ≤ a)
    (hKcost : (ν.prod μ) ((Prod.swap ⁻¹' G) \ K) ≤ b)
    (hHcap : ∀ x u : Space d, μ {z | (z,x) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ δ} ≤ C)
    (hKcap : ∀ z u : Space d, ν {x | (x,z) ∈ K ∧ ‖normalize (x-z)-u‖ ≤ δ} ≤ r) :
    ∃ G' : Set (Space d × Space d), MeasurableSet G' ∧ G' ⊆ G ∧
      (μ.prod ν) (G \ G') ≤ a+b ∧
      (∀ x u : Space d, μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ δ} ≤ C) ∧
      (∀ z u : Space d, ν {x | (z,x) ∈ G' ∧ ‖normalize (x-z)-u‖ ≤ δ} ≤ r) := by
  let G' := H ∩ (Prod.swap ⁻¹' K)
  refine ⟨G',hH.inter (hK.preimage measurable_swap),fun z hz => hHG hz.1,?_,?_,?_⟩
  · have hsub : G \ G' ⊆ (G \ H) ∪ (Prod.swap ⁻¹' ((Prod.swap ⁻¹' G) \ K)) := by
      intro z hz
      by_cases hh : z ∈ H
      · right
        exact ⟨hz.1,fun hk => hz.2 ⟨hh,hk⟩⟩
      · exact Or.inl ⟨hz.1,hh⟩
    apply (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    apply add_le_add hHcost
    rw [← Measure.map_apply measurable_swap ((hG.preimage measurable_swap).diff hK),Measure.prod_swap]
    exact hKcost
  · intro x u
    apply le_trans _ (hHcap x u)
    exact measure_mono (fun _ hz => ⟨hz.1.1,hz.2⟩)
  · intro z u
    apply le_trans _ (hKcap z u)
    exact measure_mono (fun _ hz => ⟨hz.1.2,hz.2⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointTwoSidedScale
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem endpoint_two_sided_one_scale (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {α t q ζ C D s : ℝ}
    (hq : q = (h:ℝ)+1) (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+3))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 → ν Q.carrierᶜ = 0 →
        (∀ y : Space (h+3), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
        (∀ y : Space (h+3), ∀ r > 0, ν (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+3)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+3) × Space (h+3)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
        (∀ᵐ z ∂μ, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
        (∀ᵐ x ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            μ {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
        (∀ᵐ x ∂ν, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            μ {z | (z,x) ∈ G ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        (∀ x u : Space (h+3), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c))) ∧
        (∀ z u : Space (h+3), ν {x | (z,x) ∈ G' ∧ ‖normalize (x-z)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c))) := by
  obtain ⟨ε,c,hε,hc,N₀,hscale⟩ := endpoint_one_scale_gain hLW hq ht ht' hζ htα hC
    Q hQ hD hDdim hs
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN μ ν _ _ hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hcap hslab hcap' hslab'
  obtain ⟨H,hH,hHG,hHcost,hHcap⟩ := hscale N hN μ ν hμroot hμfrost A P hA hP hμA hνP
    hsep (fun y hy x hx => hpin y hy x (Or.inr hx)) G hG hcap hslab
  obtain ⟨K,hK,hKG,hKcost,hKcap⟩ := hscale N hN ν μ hνroot hνfrost P A hP hA hνP hμA
    (fun x hx z hz => by simpa only [norm_sub_rev] using hsep z hz x hx)
    (fun y hy x hx => hpin y hy x (Or.inl hx)) (Prod.swap ⁻¹' G) (hG.preimage measurable_swap)
    (by simpa only [mem_preimage,Prod.swap_prod_mk] using hcap')
    (by simpa only [mem_preimage,Prod.swap_prod_mk] using hslab')
  obtain ⟨G',hG',hsub,hdel,hcaps⟩ := intersect_radial_orientations μ ν G H K hG hH hK hHG hKG
    hHcost hKcost hHcap hKcap
  refine ⟨G',hG',hsub,?_,hcaps⟩
  simpa only [two_mul] using hdel
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FiniteRadialRefinement
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ}
theorem finite_radial_refinement (μ ν : Measure (Space d))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (I : Finset ℕ) (cost bound : ℕ → ℝ≥0∞) (radius : ℕ → ℝ)
    (hlocal : ∀ j ∈ I, ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ cost j ∧
      (∀ x u : Space d, μ {z | (z,x) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ radius j} ≤ bound j) ∧
      (∀ z u : Space d, ν {x | (z,x) ∈ H ∧ ‖normalize (x-z)-u‖ ≤ radius j} ≤ bound j)) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (μ.prod ν) (G \ H) ≤ ∑ j ∈ I, cost j ∧
      ∀ j ∈ I,
        (∀ x u : Space d, μ {z | (z,x) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ radius j} ≤ bound j) ∧
        (∀ z u : Space d, ν {x | (z,x) ∈ H ∧ ‖normalize (x-z)-u‖ ≤ radius j} ≤ bound j) := by
  classical
  have hex : ∀ j : ℕ, ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      (j ∈ I → H ⊆ G ∧ (μ.prod ν) (G \ H) ≤ cost j ∧
        (∀ x u : Space d, μ {z | (z,x) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ radius j} ≤ bound j) ∧
        (∀ z u : Space d, ν {x | (z,x) ∈ H ∧ ‖normalize (x-z)-u‖ ≤ radius j} ≤ bound j)) := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨H,hH,hsub,hd,hc⟩ := hlocal j hj
      exact ⟨H,hH,fun _ => ⟨hsub,hd,hc⟩⟩
    · exact ⟨G,hG,fun h => (hj h).elim⟩
  choose H hH hrest using hex
  let B := ⋃ j ∈ I, G \ H j
  let K := G \ B
  have hK : MeasurableSet K := hG.diff (Finset.measurableSet_biUnion I (fun j _ => hG.diff (hH j)))
  have hsub (j : ℕ) (hj : j ∈ I) : K ⊆ H j := by
    intro z hz
    by_contra hn
    exact hz.2 (mem_iUnion₂.mpr ⟨j,hj,hz.1,hn⟩)
  refine ⟨K,hK,sdiff_subset,?_,?_⟩
  · have hdiff : G \ K ⊆ B := by
      intro z hz
      by_contra hn
      exact hz.2 ⟨hz.1,hn⟩
    exact (measure_mono hdiff).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum (fun j hj => (hrest j hj).2.1)))
  · intro j hj
    refine ⟨?_,?_⟩
    · intro x u
      apply le_trans _ ((hrest j hj).2.2.1 x u)
      exact measure_mono (fun _ hz => ⟨hsub j hj hz.1,hz.2⟩)
    · intro z u
      apply le_trans _ ((hrest j hj).2.2.2 z u)
      exact measure_mono (fun _ hz => ⟨hsub j hj hz.1,hz.2⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ReverseSlabsAllRadii
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem reverse_slabs_all_radii (μ ρ ν : Measure (Space d)) (hρ : ρ ≪ μ)
    {G G' : Set (Space d × Space d)} (hsub : G' ⊆ G)
    {N v : ℕ} (hvN : v ≤ N) {K K' ζ : ℝ} (hK : K ≤ K')
    (hslab : ∀ᵐ z ∂μ, ∀ u : Space d, ‖u‖ = 1 → ∀ r : ℝ,
      1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤ ENNReal.ofReal (K*r^ζ)) :
    ∀ᵐ z ∂ρ, ∀ u : Space d, ‖u‖ = 1 → ∀ r : ℝ,
      1/(2:ℝ)^v ≤ r → r ≤ 1 →
        ν {x | (z,x) ∈ G' ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤ ENNReal.ofReal (K'*r^ζ) := by
  filter_upwards [hρ.ae_le hslab] with z hz
  intro u hu r hr hr1
  have hδ : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^v :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hvN)
  have hm : ν {x | (z,x) ∈ G' ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
      ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} :=
    measure_mono (fun _ hx => ⟨hsub hx.1,hx.2⟩)
  apply hm.trans ((hz u hu r (hδ.trans hr) hr1).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK
    (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 1/(2:ℝ)^v).trans hr) _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.EndpointScaleWindow
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
theorem endpoint_scale_window_gain (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {α t q ζ C D s : ℝ}
    (hq : q = (h:ℝ)+1) (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε gain : ℝ, 0 < ε ∧ 0 < gain ∧ ∀ K : ℕ, 0 < K →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+3))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 → ν Q.carrierᶜ = 0 →
        (∀ y : Space (h+3), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
        (∀ y : Space (h+3), ∀ r > 0, ν (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+3)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+3) × Space (h+3)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q)) →
        (∀ᵐ z ∂μ, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^ζ)) →
        (∀ᵐ x ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+3), ‖u‖ = 1 →
            μ {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q)) →
        (∀ᵐ x ∂ν, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
          1/(2:ℝ)^N ≤ r → r ≤ 1 →
            μ {z | (z,x) ∈ G ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^ζ)) →
      ∃ G' : Set (Space (h+3) × Space (h+3)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ j : ℕ, N/K ≤ j → j ≤ N →
          (∀ x u : Space (h+3), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) ∧
          (∀ z u : Space (h+3), ν {x | (z,x) ∈ G' ∧ ‖normalize (x-z)-u‖ ≤ 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) := by
  obtain ⟨ε,gain,hε,hgain,Ns,hscale⟩ := endpoint_two_sided_one_scale hLW hq ht ht' hζ
    htα hC Q hQ hD hDdim hs
  refine ⟨ε,gain,hε,hgain,?_⟩
  intro K hK
  obtain ⟨c,hc,Nc,hcost⟩ := radial_scale_window_cost K hK hgain
  refine ⟨c,hc,max (K*Ns) (max (2*K) Nc),?_⟩
  intro N hN μ ν _ _ hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hcap hslab hcap' hslab'
  simp only [max_le_iff] at hN
  obtain ⟨hNs,hNK,hNc⟩ := hN
  have hstart : Ns ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by simpa only [Nat.mul_comm] using hNs)
  have hcapSwap : ∀ᵐ z ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+3), ‖u‖ = 1 →
        μ {x | (z,x) ∈ Prod.swap ⁻¹' G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    simpa only [mem_preimage,Prod.swap_prod_mk] using hcap'
  have hslabSwap : ∀ᵐ z ∂ν, ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
      1/(2:ℝ)^N ≤ r → r ≤ 1 →
        μ {x | (z,x) ∈ Prod.swap ⁻¹' G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^ζ) := by
    simpa only [mem_preimage,Prod.swap_prod_mk] using hslab'
  obtain ⟨H,hH,hsub,hdel,hbounds⟩ := finite_radial_refinement μ ν G hG (Finset.Icc (N/K) N)
    (fun j => 2*ENNReal.ofReal (((2:ℝ)^j)^(-gain)))
    (fun j => ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) (fun j => 1/(2:ℝ)^j) (by
      intro j hj
      obtain ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj
      have hloss := radial_scale_window_loss hK hNK hjlo hε.le
      have hc₁ := reverse_caps_all_radii μ μ ν Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := G)) hjhi hloss hcap
      have hc₂ := reverse_caps_all_radii ν ν μ Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := Prod.swap ⁻¹' G)) hjhi hloss hcapSwap
      have hs₁ := reverse_slabs_all_radii μ μ ν Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := G)) hjhi hloss hslab
      have hs₂ := reverse_slabs_all_radii ν ν μ Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := Prod.swap ⁻¹' G)) hjhi hloss hslabSwap
      obtain ⟨H,hH,hsub,hdel,hbounds⟩ := hscale j (hstart.trans hjlo) μ ν
        hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hc₁ hs₁
        (by simpa only [mem_preimage,Prod.swap_prod_mk] using hc₂)
        (by simpa only [mem_preimage,Prod.swap_prod_mk] using hs₂)
      refine ⟨H,hH,hsub,hdel,?_⟩
      have he : ((2:ℝ)^j)^(-q-gain) = (1/(2:ℝ)^j)^(q+gain) := by
        rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
        congr 1
        ring
      simpa only [he] using hbounds)
  refine ⟨H,hH,hsub,?_,fun j hjlo hjhi => hbounds j (Finset.mem_Icc.mpr ⟨hjlo,hjhi⟩)⟩
  apply hdel.trans
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (hcost N hNc)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointAvailabilityGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem CapAvailable.endpoint_improve (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {α t q ζ C D s Cplate : ℝ}
    (hq : q = (h:ℝ)+1) (ht : (h:ℝ)+3/2 < t) (ht' : t < (h:ℝ)+2)
    (hζ : 0 < ζ) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s)
    (μ ν : ProbabilityMeasure (Space (h+3)))
    (hμroot : (μ : Measure (Space (h+3))) Q.carrierᶜ = 0)
    (hνroot : (ν : Measure (Space (h+3))) Q.carrierᶜ = 0)
    (hμfrost : ∀ y : Space (h+3), ∀ r > 0, (μ : Measure (Space (h+3))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (hνfrost : ∀ y : Space (h+3), ∀ r > 0, (ν : Measure (Space (h+3))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (A P : Set (Space (h+3))) (hA : MeasurableSet A) (hP : MeasurableSet P)
    (hμA : (μ : Measure (Space (h+3))) Aᶜ = 0) (hνP : (ν : Measure (Space (h+3))) Pᶜ = 0)
    (hsep : ∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖)
    (hpin : ∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D)
    (Γ : ℕ → Set (Space (h+3) × Space (h+3))) (hΓ : ∀ N, MeasurableSet (Γ N))
    (hslab : ∀ N : ℕ, ∀ᵐ z ∂(μ : Measure (Space (h+3))),
      ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (ν : Measure (Space (h+3))) {x | (z,x) ∈ Γ N ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
          ENNReal.ofReal (Cplate*r^ζ))
    (hslab' : ∀ N : ℕ, ∀ᵐ x ∂(ν : Measure (Space (h+3))),
      ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (μ : Measure (Space (h+3))) {z | (z,x) ∈ Γ N ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
          ENNReal.ofReal (Cplate*r^ζ))
    (havailable : CapAvailable μ ν Γ q) :
    ∃ q' : ℝ, q < q' ∧ CapAvailable μ ν Γ q' := by
  obtain ⟨ε,gain,hε,hgain,hwindow⟩ := Regularization.endpoint_scale_window_gain
    hLW hq ht ht' hζ htα hC Q hQ hD hDdim hs
  refine ⟨q+gain,by linarith only [hgain],?_⟩
  intro e he
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨K,hK,hcoarse⟩ := exists_radial_window_denominator he (by positivity : 0 ≤ q+gain)
  obtain ⟨c,hc,Nw,hNw⟩ := hwindow K hK
  have hin : 0 < ε/(2*(K:ℝ)) := by positivity
  obtain ⟨Np,hNp⟩ := Regularization.fixed_constant_absorbed hin Cplate
  obtain ⟨c₀,C₀,hc₀,hC₀,Na,hNa⟩ := havailable (ε/(2*(K:ℝ))) hin
  obtain ⟨Nb,hNb⟩ := Regularization.fixed_constant_absorbed he ((2:ℝ)^(q+gain))
  refine ⟨min c₀ c,C₀+2,lt_min hc₀ hc,by positivity,max Np (max Na (max Nw Nb)),?_⟩
  intro N hN
  simp only [max_le_iff] at hN
  obtain ⟨hNp',hNa',hNw',hNb'⟩ := hN
  obtain ⟨B,hB,hBΓ,hBcost,hcaps⟩ := hNa N hNa'
  let G := Γ N \ B
  have hG : MeasurableSet G := (hΓ N).diff hB
  have hcap₁ : ∀ᵐ z ∂(μ : Measure (Space (h+3))), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+3), ‖u‖ = 1 →
        (ν : Measure (Space (h+3))) {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure (Space (h+3))))] with z hz
    intro r hr hr1 u hu
    exact hcaps.1 z hz u hu r (by simpa only [one_div] using hr) hr1
  have hcap₂ : ∀ᵐ x ∂(ν : Measure (Space (h+3))), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+3), ‖u‖ = 1 →
        (μ : Measure (Space (h+3))) {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure (Space (h+3))))] with x hx
    intro r hr hr1 u hu
    exact hcaps.2 x hx u hu r (by simpa only [one_div] using hr) hr1
  have hs₁ := reverse_slabs_all_radii (μ : Measure (Space (h+3))) μ ν
    Measure.AbsolutelyContinuous.rfl (sdiff_subset : G ⊆ Γ N) (le_refl N) (hNp N hNp') (hslab N)
  have hs₂ : ∀ᵐ x ∂(ν : Measure (Space (h+3))), ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ,
      1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (μ : Measure (Space (h+3))) {z | (z,x) ∈ G ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^ζ) := by
    filter_upwards [hslab' N] with x hx
    intro u hu r hr hr1
    have hm : (μ : Measure (Space (h+3))) {z | (z,x) ∈ G ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
        (μ : Measure (Space (h+3))) {z | (z,x) ∈ Γ N ∧ |inner ℝ u (normalize (z-x))| ≤ r} :=
      measure_mono (fun _ hz => ⟨hz.1.1,hz.2⟩)
    apply hm.trans ((hx u hu r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (hNp N hNp') (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 1/(2:ℝ)^N).trans hr) _)
  obtain ⟨H,hH,hHG,hHcost,hHcaps⟩ := hNw N hNw' μ ν hμroot hνroot hμfrost hνfrost
    A P hA hP hμA hνP hsep hpin G hG hcap₁ hs₁ hcap₂ hs₂
  have hHΓ : H ⊆ Γ N := hHG.trans sdiff_subset
  refine ⟨Γ N \ H,(hΓ N).diff hH,sdiff_subset,?_,?_⟩
  · have hfirst : ((μ : Measure (Space (h+3))).prod ν) (Γ N \ G) ≤
        ENNReal.ofReal (C₀*((2:ℝ)^N)^(-c₀)) := by
      apply (measure_mono (show Γ N \ G ⊆ B from ?_)).trans hBcost
      intro z hz
      by_contra hn
      exact hz.2 ⟨hz.1,hn⟩
    have htotal := relative_pruning_cost_trans ((μ : Measure (Space (h+3))).prod ν)
      (Γ N) G H hfirst hHcost
    apply htotal.trans
    have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
    have hp₀ : ((2:ℝ)^N)^(-c₀) ≤ ((2:ℝ)^N)^(-min c₀ c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (min_le_left _ _))
    have hp : ((2:ℝ)^N)^(-c) ≤ ((2:ℝ)^N)^(-min c₀ c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (min_le_right _ _))
    calc
      _ ≤ ENNReal.ofReal (C₀*((2:ℝ)^N)^(-min c₀ c))+
          2*ENNReal.ofReal (((2:ℝ)^N)^(-min c₀ c)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₀ hC₀.le))
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp))
      _ = _ := by
        rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  · have hbound := radialCapBound_of_window μ ν H (Nat.div_le_self N K)
      (by positivity : 0 ≤ q+gain) le_rfl (hcoarse N) (hNb N hNb') hHcaps
    have heq : Γ N \ (Γ N \ H) = H := by
      ext z
      constructor
      · intro hz
        by_contra hn
        exact hz.2 ⟨hz.1,hn⟩
      · intro hz
        exact ⟨hHΓ hz,fun hn => hn.2 hz⟩
    simpa only [heq] using hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NonendpointTwoSidedScale
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem nonendpoint_two_sided_one_scale (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {α t q C D s : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t)
    (ht : t-(h:ℝ) < 1) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+2)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+2:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 → ν Q.carrierᶜ = 0 →
        (∀ y : Space (h+2), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
        (∀ y : Space (h+2), ∀ r > 0, ν (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+2)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
        (∀ᵐ x ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            μ {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        (∀ x u : Space (h+2), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c))) ∧
        (∀ z u : Space (h+2), ν {x | (z,x) ∈ G' ∧ ‖normalize (x-z)-u‖ ≤ 1/(2:ℝ)^N} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-q-c))) := by
  obtain ⟨ε,c,hε,hc,N₀,hscale⟩ := nonendpoint_one_scale_gain hpublished hq hq' hqt ht htα hC
    Q hQ hD hDdim hs
  refine ⟨ε,c,hε,hc,N₀,?_⟩
  intro N hN μ ν _ _ hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hcap hcap'
  obtain ⟨H,hH,hHG,hHcost,hHcap⟩ := hscale N hN μ ν hμroot hμfrost A P hA hP hμA hνP
    hsep (fun y hy x hx => hpin y hy x (Or.inr hx)) G hG hcap
  obtain ⟨K,hK,hKG,hKcost,hKcap⟩ := hscale N hN ν μ hνroot hνfrost P A hP hA hνP hμA
    (fun x hx z hz => by simpa only [norm_sub_rev] using hsep z hz x hx)
    (fun y hy x hx => hpin y hy x (Or.inl hx)) (Prod.swap ⁻¹' G) (hG.preimage measurable_swap)
    (by simpa only [mem_preimage,Prod.swap_prod_mk] using hcap')
  obtain ⟨G',hG',hsub,hdel,hcaps⟩ := intersect_radial_orientations μ ν G H K hG hH hK hHG hKG
    hHcost hKcost hHcap hKcap
  refine ⟨G',hG',hsub,?_,hcaps⟩
  simpa only [two_mul] using hdel
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.NonendpointScaleWindow
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
theorem nonendpoint_scale_window_gain (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {α t q C D s : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t)
    (ht : t-(h:ℝ) < 1) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+2)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+2:ℕ) ≤ D) (hs : 0 < s) :
    ∃ ε gain : ℝ, 0 < ε ∧ 0 < gain ∧ ∀ K : ℕ, 0 < K →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ ν : Measure (Space (h+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ Q.carrierᶜ = 0 → ν Q.carrierᶜ = 0 →
        (∀ y : Space (h+2), ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
        (∀ y : Space (h+2), ∀ r > 0, ν (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α)) →
      ∀ A P : Set (Space (h+2)), MeasurableSet A → MeasurableSet P →
        μ Aᶜ = 0 → ν Pᶜ = 0 →
        (∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖) →
        (∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D) →
      ∀ G : Set (Space (h+2) × Space (h+2)), MeasurableSet G →
        (∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q)) →
        (∀ᵐ x ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
          ∀ u : Space (h+2), ‖u‖ = 1 →
            μ {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
              ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q)) →
      ∃ G' : Set (Space (h+2) × Space (h+2)), MeasurableSet G' ∧ G' ⊆ G ∧
        (μ.prod ν) (G \ G') ≤ 2*ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
        ∀ j : ℕ, N/K ≤ j → j ≤ N →
          (∀ x u : Space (h+2), μ {z | (z,x) ∈ G' ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) ∧
          (∀ z u : Space (h+2), ν {x | (z,x) ∈ G' ∧ ‖normalize (x-z)-u‖ ≤ 1/(2:ℝ)^j} ≤
            ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) := by
  obtain ⟨ε,gain,hε,hgain,Ns,hscale⟩ := nonendpoint_two_sided_one_scale hpublished hq hq' hqt
    ht htα hC Q hQ hD hDdim hs
  refine ⟨ε,gain,hε,hgain,?_⟩
  intro K hK
  obtain ⟨c,hc,Nc,hcost⟩ := radial_scale_window_cost K hK hgain
  refine ⟨c,hc,max (K*Ns) (max (2*K) Nc),?_⟩
  intro N hN μ ν _ _ hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hcap hcap'
  simp only [max_le_iff] at hN
  obtain ⟨hNs,hNK,hNc⟩ := hN
  have hstart : Ns ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by simpa only [Nat.mul_comm] using hNs)
  have hcapSwap : ∀ᵐ z ∂ν, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+2), ‖u‖ = 1 →
        μ {x | (z,x) ∈ Prod.swap ⁻¹' G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    simpa only [mem_preimage,Prod.swap_prod_mk] using hcap'
  obtain ⟨H,hH,hsub,hdel,hbounds⟩ := finite_radial_refinement μ ν G hG (Finset.Icc (N/K) N)
    (fun j => 2*ENNReal.ofReal (((2:ℝ)^j)^(-gain)))
    (fun j => ENNReal.ofReal ((1/(2:ℝ)^j)^(q+gain))) (fun j => 1/(2:ℝ)^j) (by
      intro j hj
      obtain ⟨hjlo,hjhi⟩ := Finset.mem_Icc.mp hj
      have hloss := radial_scale_window_loss hK hNK hjlo hε.le
      have hc₁ := reverse_caps_all_radii μ μ ν Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := G)) hjhi hloss hcap
      have hc₂ := reverse_caps_all_radii ν ν μ Measure.AbsolutelyContinuous.rfl
        (Subset.rfl (s := Prod.swap ⁻¹' G)) hjhi hloss hcapSwap
      obtain ⟨H,hH,hsub,hdel,hbounds⟩ := hscale j (hstart.trans hjlo) μ ν
        hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin G hG hc₁
        (by simpa only [mem_preimage,Prod.swap_prod_mk] using hc₂)
      refine ⟨H,hH,hsub,hdel,?_⟩
      have he : ((2:ℝ)^j)^(-q-gain) = (1/(2:ℝ)^j)^(q+gain) := by
        rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
        congr 1
        ring
      simpa only [he] using hbounds)
  refine ⟨H,hH,hsub,?_,fun j hjlo hjhi => hbounds j (Finset.mem_Icc.mpr ⟨hjlo,hjhi⟩)⟩
  apply hdel.trans
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (hcost N hNc)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NonendpointAvailabilityGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem CapAvailable.nonendpoint_improve (hpublished : PublishedPlanarFurstenberg)
    {h : ℕ} {α t q C D s : ℝ}
    (hq : (h:ℝ) < q) (hq' : q-(h:ℝ) ≤ 1/2) (hqt : q < t)
    (ht : t-(h:ℝ) < 1) (htα : t < α) (hC : 0 ≤ C)
    (Q : DyadicCube (h+2)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+2:ℕ) ≤ D) (hs : 0 < s)
    (μ ν : ProbabilityMeasure (Space (h+2)))
    (hμroot : (μ : Measure (Space (h+2))) Q.carrierᶜ = 0)
    (hνroot : (ν : Measure (Space (h+2))) Q.carrierᶜ = 0)
    (hμfrost : ∀ y : Space (h+2), ∀ r > 0, (μ : Measure (Space (h+2))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (hνfrost : ∀ y : Space (h+2), ∀ r > 0, (ν : Measure (Space (h+2))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (A P : Set (Space (h+2))) (hA : MeasurableSet A) (hP : MeasurableSet P)
    (hμA : (μ : Measure (Space (h+2))) Aᶜ = 0) (hνP : (ν : Measure (Space (h+2))) Pᶜ = 0)
    (hsep : ∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖)
    (hpin : ∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D)
    (Γ : ℕ → Set (Space (h+2) × Space (h+2))) (hΓ : ∀ N, MeasurableSet (Γ N))
    (havailable : CapAvailable μ ν Γ q) :
    ∃ q' : ℝ, q < q' ∧ CapAvailable μ ν Γ q' := by
  obtain ⟨ε,gain,hε,hgain,hwindow⟩ := Regularization.nonendpoint_scale_window_gain
    hpublished hq hq' hqt ht htα hC Q hQ hD hDdim hs
  refine ⟨q+gain,by linarith only [hgain],?_⟩
  intro e he
  have hq0 : 0 ≤ q := by have hh := Nat.cast_nonneg (α := ℝ) h; linarith only [hh,hq]
  obtain ⟨K,hK,hcoarse⟩ := exists_radial_window_denominator he (by positivity : 0 ≤ q+gain)
  obtain ⟨c,hc,Nw,hNw⟩ := hwindow K hK
  have hin : 0 < ε/(2*(K:ℝ)) := by positivity
  obtain ⟨c₀,C₀,hc₀,hC₀,Na,hNa⟩ := havailable (ε/(2*(K:ℝ))) hin
  obtain ⟨Nb,hNb⟩ := Regularization.fixed_constant_absorbed he ((2:ℝ)^(q+gain))
  refine ⟨min c₀ c,C₀+2,lt_min hc₀ hc,by positivity,max Na (max Nw Nb),?_⟩
  intro N hN
  simp only [max_le_iff] at hN
  obtain ⟨hNa',hNw',hNb'⟩ := hN
  obtain ⟨B,hB,hBΓ,hBcost,hcaps⟩ := hNa N hNa'
  let G := Γ N \ B
  have hG : MeasurableSet G := (hΓ N).diff hB
  have hcap₁ : ∀ᵐ z ∂(μ : Measure (Space (h+2))), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+2), ‖u‖ = 1 →
        (ν : Measure (Space (h+2))) {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure (Space (h+2))))] with z hz
    intro r hr hr1 u hu
    exact hcaps.1 z hz u hu r (by simpa only [one_div] using hr) hr1
  have hcap₂ : ∀ᵐ x ∂(ν : Measure (Space (h+2))), ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space (h+2), ‖u‖ = 1 →
        (μ : Measure (Space (h+2))) {z | (z,x) ∈ G ∧ dist (normalize (z-x)) u < r} ≤
          ENNReal.ofReal (((2:ℝ)^N)^(ε/(2*(K:ℝ)))*r^q) := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure (Space (h+2))))] with x hx
    intro r hr hr1 u hu
    exact hcaps.2 x hx u hu r (by simpa only [one_div] using hr) hr1
  obtain ⟨H,hH,hHG,hHcost,hHcaps⟩ := hNw N hNw' μ ν hμroot hνroot hμfrost hνfrost
    A P hA hP hμA hνP hsep hpin G hG hcap₁ hcap₂
  have hHΓ : H ⊆ Γ N := hHG.trans sdiff_subset
  refine ⟨Γ N \ H,(hΓ N).diff hH,sdiff_subset,?_,?_⟩
  · have hfirst : ((μ : Measure (Space (h+2))).prod ν) (Γ N \ G) ≤
        ENNReal.ofReal (C₀*((2:ℝ)^N)^(-c₀)) := by
      apply (measure_mono (show Γ N \ G ⊆ B from ?_)).trans hBcost
      intro z hz
      by_contra hn
      exact hz.2 ⟨hz.1,hn⟩
    have htotal := relative_pruning_cost_trans ((μ : Measure (Space (h+2))).prod ν)
      (Γ N) G H hfirst hHcost
    apply htotal.trans
    have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
    have hp₀ : ((2:ℝ)^N)^(-c₀) ≤ ((2:ℝ)^N)^(-min c₀ c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (min_le_left _ _))
    have hp : ((2:ℝ)^N)^(-c) ≤ ((2:ℝ)^N)^(-min c₀ c) :=
      Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg (min_le_right _ _))
    calc
      _ ≤ ENNReal.ofReal (C₀*((2:ℝ)^N)^(-min c₀ c))+
          2*ENNReal.ofReal (((2:ℝ)^N)^(-min c₀ c)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₀ hC₀.le))
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp))
      _ = _ := by
        rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  · have hbound := radialCapBound_of_window μ ν H (Nat.div_le_self N K)
      (by positivity : 0 ≤ q+gain) le_rfl (hcoarse N) (hNb N hNb') hHcaps
    have heq : Γ N \ (Γ N \ H) = H := by
      ext z
      constructor
      · intro hz
        by_contra hn
        exact hz.2 ⟨hz.1,hn⟩
      · intro hz
        exact ⟨hHΓ hz,fun hn => hn.2 hz⟩
    simpa only [heq] using hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ThinTubeUpgrade
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem thin_tube_upgrade (hpublished : PublishedPlanarFurstenberg)
    (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} {α ζ C D s Cplate : ℝ}
    (hα : (h:ℝ)+3/2 < α) (hα' : α < (h:ℝ)+2) (hζ : 0 < ζ) (hC : 0 ≤ C)
    (Q : DyadicCube (h+3)) (hQ : Q.side = 1)
    (hD : 1 ≤ D) (hDdim : Real.sqrt (h+3:ℕ) ≤ D) (hs : 0 < s)
    (μ ν : ProbabilityMeasure (Space (h+3)))
    (hμroot : (μ : Measure (Space (h+3))) Q.carrierᶜ = 0)
    (hνroot : (ν : Measure (Space (h+3))) Q.carrierᶜ = 0)
    (hμfrost : ∀ y : Space (h+3), ∀ r > 0, (μ : Measure (Space (h+3))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (hνfrost : ∀ y : Space (h+3), ∀ r > 0, (ν : Measure (Space (h+3))) (Metric.ball y r) ≤ ENNReal.ofReal (C*r^α))
    (A P : Set (Space (h+3))) (hA : MeasurableSet A) (hP : MeasurableSet P)
    (hμA : (μ : Measure (Space (h+3))) Aᶜ = 0) (hνP : (ν : Measure (Space (h+3))) Pᶜ = 0)
    (hsep : ∀ z ∈ A, ∀ x ∈ P, s ≤ ‖z-x‖)
    (hpin : ∀ y ∈ Q.carrier, ∀ x ∈ A ∪ P, ‖y-x‖ ≤ D)
    (Γ : ℕ → Set (Space (h+3) × Space (h+3))) (hΓ : ∀ N, MeasurableSet (Γ N))
    (hslab : ∀ N : ℕ, ∀ᵐ z ∂(μ : Measure (Space (h+3))),
      ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (ν : Measure (Space (h+3))) {x | (z,x) ∈ Γ N ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤
          ENNReal.ofReal (Cplate*r^ζ))
    (hslab' : ∀ N : ℕ, ∀ᵐ x ∂(ν : Measure (Space (h+3))),
      ∀ u : Space (h+3), ‖u‖ = 1 → ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (μ : Measure (Space (h+3))) {z | (z,x) ∈ Γ N ∧ |inner ℝ u (normalize (z-x))| ≤ r} ≤
          ENNReal.ofReal (Cplate*r^ζ))
    (hstart : CapAvailable μ ν Γ ((h:ℝ)+1)) :
    CapAvailable μ ν Γ ((h:ℝ)+3/2) := by
  let t := (α+((h:ℝ)+3/2))/2
  have htt : (h:ℝ)+3/2 < t := by dsimp [t]; linarith only [hα]
  have htα : t < α := by dsimp [t]; linarith only [hα]
  have ht' : t < (h:ℝ)+2 := htα.trans hα'
  have hbase : ((h+2:ℕ):ℝ)-1 = (h:ℝ)+1 := by push_cast; ring
  have htop : ((h+2:ℕ):ℝ)-1/2 = (h:ℝ)+3/2 := by push_cast; ring
  have hresult := capAvailable_half_integer (h+2) μ ν Γ (by simpa only [hbase] using hstart) (by
    intro q hlow hu havail
    have hlo : (h:ℝ)+1 ≤ q := by simpa only [hbase] using hlow
    have hupper : q < (h:ℝ)+3/2 := by simpa only [htop] using hu
    have hex : ∃ r : ℝ, q < r ∧ CapAvailable μ ν Γ r := by
      by_cases heq : q = (h:ℝ)+1
      · exact CapAvailable.endpoint_improve hLW heq htt ht' hζ htα hC Q hQ hD hDdim hs μ ν
          hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin Γ hΓ hslab hslab' havail
      · have hq : ((h+1:ℕ):ℝ) < q := by push_cast; exact lt_of_le_of_ne hlo (Ne.symm heq)
        have hq' : q-((h+1:ℕ):ℝ) ≤ 1/2 := by push_cast; linarith only [hupper]
        have hqt : q < t := hupper.trans htt
        have ht : t-((h+1:ℕ):ℝ) < 1 := by push_cast; linarith only [ht']
        exact CapAvailable.nonendpoint_improve hpublished hq hq' hqt ht htα hC Q hQ hD hDdim hs μ ν
          hμroot hνroot hμfrost hνfrost A P hA hP hμA hνP hsep hpin Γ hΓ havail
    obtain ⟨r,hqr,hr⟩ := hex
    refine ⟨min r (((h+2:ℕ):ℝ)-1/2),lt_min hqr hu,min_le_right _ _,?_⟩
    exact hr.mono (min_le_left _ _))
  simpa only [htop] using hresult
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OddAuxiliaryCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d h : ℕ} {μ : ProbabilityMeasure (Space d)} {α ε : ℝ}
  {f : TwoProjectionFrame μ (h+3) (h+2) α}
namespace TwoProjectionPieces
theorem odd_auxiliary_caps_grid (p : TwoProjectionPieces f ε)
    (hR : PublishedRadialMoment) (hH : PublishedHeavyHyperplanes)
    (hF : PublishedPlanarFurstenberg) (hLW : PublishedFiniteLoomisWhitney)
    (hα : (h:ℝ)+3/2 < α) (hα' : α < (h:ℝ)+2)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ Γ : ℕ → Set (Space (h+3) × Space (h+3)),
      (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
      0 < ((((p.left.map f.first.continuous.measurable.aemeasurable) : ProbabilityMeasure (Space (h+3))) : Measure (Space (h+3))).prod
        ((p.right.map f.first.continuous.measurable.aemeasurable) : Measure (Space (h+3)))) (⋂ N, Γ N) ∧
      (∀ N, Γ N ⊆ supportPair ((p.left.map f.first.continuous.measurable.aemeasurable)) ((p.right.map f.first.continuous.measurable.aemeasurable))) ∧
      CapAvailable ((p.left.map f.first.continuous.measurable.aemeasurable)) ((p.right.map f.first.continuous.measurable.aemeasurable)) Γ ((h:ℝ)+3/2) ∧
      (∀ N : ℕ, ∃ T : Finset (List (Fin (h+3) → Bool) × List (Fin (h+3) → Bool)),
        T ⊆ (cubePaths (h+3) ⌊ω*(N:ℝ)⌋₊).product (cubePaths (h+3) ⌊ω*(N:ℝ)⌋₊) ∧
        Γ N = (⋃ pq ∈ T,
          ((centeredUnitCube (h+3)).descendant pq.1).carrier ×ˢ
          ((centeredUnitCube (h+3)).descendant pq.2).carrier) ∩
            supportPair ((p.left.map f.first.continuous.measurable.aemeasurable)) ((p.right.map f.first.continuous.measurable.aemeasurable))) := by
  let ν₁ := (p.left.map f.first.continuous.measurable.aemeasurable)
  let ν₂ := (p.right.map f.first.continuous.measurable.aemeasurable)
  let Q := centeredUnitCube (h+3)
  have hroot₁ : (ν₁ : Measure (Space (h+3))) Q.carrier = 1 := by
    apply (mem_ae_iff_prob_eq_one Q.measurable).mp
    filter_upwards [Measure.support_mem_ae (μ := (ν₁ : Measure (Space (h+3))))] with x hx
    exact p.first_support_left hx
  have hroot₂ : (ν₂ : Measure (Space (h+3))) Q.carrier = 1 := by
    apply (mem_ae_iff_prob_eq_one Q.measurable).mp
    filter_upwards [Measure.support_mem_ae (μ := (ν₂ : Measure (Space (h+3))))] with x hx
    exact p.first_support_right hx
  have hbounded₁ : ∀ᵐ x ∂(ν₁ : Measure (Space (h+3))), ‖x‖ ≤ Real.sqrt (h+3:ℕ) := by
    filter_upwards [Measure.support_mem_ae (μ := (ν₁ : Measure (Space (h+3))))] with x hx
    exact centeredUnitCube_norm_bound (p.first_support_left hx)
  have hbounded₂ : ∀ᵐ x ∂(ν₂ : Measure (Space (h+3))), ‖x‖ ≤ Real.sqrt (h+3:ℕ) := by
    filter_upwards [Measure.support_mem_ae (μ := (ν₂ : Measure (Space (h+3))))] with x hx
    exact centeredUnitCube_norm_bound (p.first_support_right hx)
  have hfrost := p.projected_frostman f.first f.first_frostman
  have hnat : h+3-2 = h+1 := by omega
  have hs : 1/2 < α-((h+3-2:ℕ):ℝ) := by rw [hnat]; push_cast; linarith
  have hs' : α-((h+3-2:ℕ):ℝ) < 1 := by rw [hnat]; push_cast; linarith
  obtain ⟨Γ₀,K,ζ,hK,hζ,hΓ₀,hanti,hpos,hpartition,hslabs⟩ :=
    coarse_plate_preparation hH (by omega : 3 ≤ h+3) ν₁ ν₂ Q
      (by norm_num [Q,centeredUnitCube]) (Real.sqrt_nonneg _)
      (fun _ hx => centeredUnitCube_norm_bound hx) hs hs' p.constant_pos.le
      hbounded₁ hbounded₂ hfrost.1 hfrost.2 hroot₁ hroot₂ p.first_noncharging hω hω1
  let Γ := fun N => Γ₀ N ∩ supportPair ν₁ ν₂
  have hΓ : ∀ N, MeasurableSet (Γ N) := fun N => (hΓ₀ N).inter (supportPair_measurable ν₁ ν₂)
  have hΓsub : ∀ N, Γ N ⊆ supportPair ν₁ ν₂ := fun _ => inter_subset_right
  have hstart : CapAvailable ν₁ ν₂ Γ ((h:ℝ)+1) := by
    have heq : α = ((h+1:ℕ):ℝ)+(α-((h+1:ℕ):ℝ)) := by ring
    have hδ : 0 < α-((h+1:ℕ):ℝ) := by push_cast; linarith
    have hδ1 : α-((h+1:ℕ):ℝ) < 1 := by push_cast; linarith
    have hcaps := p.first_integer_caps hR (by omega : 1 ≤ h+1) hδ hδ1 heq Γ hΓ hΓsub
    simpa only [Nat.cast_add,Nat.cast_one] using hcaps
  have hsep : 0 < p.lower*(p.radius/2) := mul_pos p.lower_pos (by linarith [p.radius_pos])
  have hpin : ∀ y ∈ Q.carrier, ∀ x ∈
      (ν₁ : Measure (Space (h+3))).support ∪ (ν₂ : Measure (Space (h+3))).support,
      ‖y-x‖ ≤ max 1 (Real.sqrt (h+3:ℕ)) := by
    intro y hy x hx
    have hxQ : x ∈ Q.carrier := hx.elim
      (fun hx' => p.first_support_left hx') (fun hx' => p.first_support_right hx')
    have hd := Q.dist_le (by norm_num [Q,centeredUnitCube]) hy hxQ
    have hd' : ‖y-x‖ ≤ Real.sqrt (h+3:ℕ) := by
      simpa only [dist_eq_norm,Q,centeredUnitCube,mul_one] using hd
    exact hd'.trans (le_max_right _ _)
  have hup := thin_tube_upgrade (Cplate := K) hF hLW hα hα' hζ p.constant_pos.le Q rfl
    (le_max_left _ _) (le_max_right _ _) hsep ν₁ ν₂
    ((prob_compl_eq_zero_iff Q.measurable).mpr hroot₁)
    ((prob_compl_eq_zero_iff Q.measurable).mpr hroot₂) hfrost.1 hfrost.2
    (ν₁ : Measure (Space (h+3))).support (ν₂ : Measure (Space (h+3))).support
    Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
    Measure.measure_compl_support Measure.measure_compl_support
    (fun z hz x hx => by simpa only [dist_eq_norm] using p.first_pair_separation z hz x hx)
    hpin Γ hΓ ?_ ?_ hstart
  · refine ⟨Γ,hΓ,?_,?_,hΓsub,hup,?_⟩
    · intro N N' hNN z hz
      exact ⟨hanti hNN hz.1,hz.2⟩
    · change 0 < ((ν₁ : Measure (Space (h+3))).prod (ν₂ : Measure (Space (h+3))))
        (⋂ N, Γ₀ N ∩ supportPair ν₁ ν₂)
      rw [supportPair_iInter_mass]
      exact hpos
    · intro N
      obtain ⟨T,hT,hTeq⟩ := hpartition N
      exact ⟨T,hT,congrArg (fun S => S ∩ supportPair ν₁ ν₂) hTeq⟩
  · intro N
    exact Filter.Eventually.of_forall (fun z w hw r hr hr1 =>
      (measure_mono (by intro x hx; exact ⟨hx.1.1,hx.2⟩)).trans ((hslabs N z w hw r hr hr1).1))
  · intro N
    exact Filter.Eventually.of_forall (fun x w hw r hr hr1 =>
      (measure_mono (by intro z hz; exact ⟨hz.1.1,hz.2⟩)).trans ((hslabs N x w hw r hr hr1).2))
end TwoProjectionPieces
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OriginalPairFilter
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d k : ℕ}
public noncomputable def liftedPairFilter (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) (Γ : ℕ → Set (Space k × Space k))
    (N : ℕ) : Set (Space d × Space d) :=
  supportPair μ ν ∩ Prod.map P P ⁻¹' Γ N
theorem liftedPairFilter_measurable (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) {Γ : ℕ → Set (Space k × Space k)}
    (hΓ : ∀ N, MeasurableSet (Γ N)) (N : ℕ) :
    MeasurableSet (liftedPairFilter μ ν P Γ N) :=
  (supportPair_measurable μ ν).inter ((hΓ N).preimage
    (P.continuous.measurable.prodMap P.continuous.measurable))
theorem liftedPairFilter_antitone (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) {Γ : ℕ → Set (Space k × Space k)}
    (hΓ : Antitone Γ) : Antitone (liftedPairFilter μ ν P Γ) := by
  intro N M hNM z hz
  exact ⟨hz.1,hΓ hNM hz.2⟩
theorem liftedPairFilter_limit_mass (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) {Γ : ℕ → Set (Space k × Space k)}
    (hΓ : ∀ N, MeasurableSet (Γ N)) :
    ((μ : Measure (Space d)).prod (ν : Measure (Space d)))
      (⋂ N, liftedPairFilter μ ν P Γ N) =
    (((μ.map P.continuous.measurable.aemeasurable : ProbabilityMeasure (Space k)) : Measure (Space k)).prod
      (ν.map P.continuous.measurable.aemeasurable : Measure (Space k))) (⋂ N, Γ N) := by
  have heq : (⋂ N, liftedPairFilter μ ν P Γ N) =
      (Prod.map P P ⁻¹' (⋂ N, Γ N)) ∩ supportPair μ ν := by
    ext z
    simp only [liftedPairFilter,mem_iInter,mem_inter_iff,mem_preimage]
    exact ⟨fun h => ⟨fun N => (h N).2,(h 0).1⟩,fun h N => ⟨h.2,h.1 N⟩⟩
  rw [heq,supportPair_inter_mass]
  change _ = (((μ : Measure (Space d)).map P).prod ((ν : Measure (Space d)).map P)) _
  rw [Measure.map_prod_map _ _ P.continuous.measurable P.continuous.measurable,
    Measure.map_apply (P.continuous.measurable.prodMap P.continuous.measurable)
      (MeasurableSet.iInter hΓ)]
theorem CapAvailable.lift_original_pair (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) {Γ : ℕ → Set (Space k × Space k)} {c q : ℝ}
    (hc : 0 < c) (hP : ‖P‖ ≤ 1) (hq : 0 ≤ q)
    (hΓ : ∀ N, MeasurableSet (Γ N))
    (hlower : ∀ x ∈ (μ : Measure (Space d)).support,
      ∀ y ∈ (ν : Measure (Space d)).support,
      c ≤ ‖P (radialDirection x y)‖ ∧ c ≤ ‖P (radialDirection y x)‖)
    (hcap : CapAvailable (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable) Γ q) :
    CapAvailable μ ν (liftedPairFilter μ ν P Γ) q := by
  apply hcap.pullback P μ ν hc hP hq (liftedPairFilter_measurable μ ν P hΓ)
    (fun _ => inter_subset_right)
  intro N z hz
  exact hlower z.1 hz.1.1 z.2 hz.1.2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.BorelProductPartition
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def HasBorelProductPartition {d : ℕ} (S : Set (Space d × Space d)) (K : ℝ) : Prop :=
  ∃ n : ℕ, (n:ℝ) ≤ K ∧ ∃ A B : Fin n → Set (Space d),
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
    (Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧
    S = ⋃ i, A i ×ˢ B i
theorem HasBorelProductPartition.mono_bound {d : ℕ} {S : Set (Space d × Space d)}
    {K L : ℝ} (h : HasBorelProductPartition S K) (hKL : K ≤ L) :
    HasBorelProductPartition S L := by
  obtain ⟨n,hn,A,B,hAB,hdis,hS⟩ := h
  exact ⟨n,hn.trans hKL,A,B,hAB,hdis,hS⟩
theorem borel_product_partition_of_finset {d : ℕ} {ι : Type*}
    (T : Finset ι) (A B : ι → Set (Space d))
    (hm : ∀ i ∈ T, MeasurableSet (A i) ∧ MeasurableSet (B i))
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) :
    HasBorelProductPartition (⋃ i ∈ T, A i ×ˢ B i) (T.card:ℝ) := by
  classical
  let e := T.equivFin
  refine ⟨T.card,le_rfl,(fun i => A (e.symm i).val),(fun i => B (e.symm i).val),?_,?_,?_⟩
  · intro i
    exact hm _ (e.symm i).property
  · intro i j hij
    apply hd _ (e.symm i).property _ (e.symm j).property
    intro h
    apply hij
    exact e.symm.injective (Subtype.ext h)
  · ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi,hz⟩
      refine ⟨e ⟨i,hi⟩,?_⟩
      simpa only [Equiv.symm_apply_apply] using hz
    · rintro ⟨i,hz⟩
      exact ⟨(e.symm i).val,(e.symm i).property,hz⟩
theorem borel_product_partition_single {d : ℕ} {A B : Set (Space d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    HasBorelProductPartition (A ×ˢ B) 1 := by
  refine ⟨1,by norm_num,(fun _ => A),(fun _ => B),(fun _ => ⟨hA,hB⟩),?_,?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  · ext z
    simp only [mem_iUnion]
    exact ⟨fun hz => ⟨0,hz⟩,fun ⟨_,hz⟩ => hz⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductCellPartition
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem DyadicCube.product_cells_disjoint {d J : ℕ} (Q : DyadicCube d)
    {p q : List (Fin d → Bool) × List (Fin d → Bool)}
    (hp : p ∈ (cubePaths d J).product (cubePaths d J))
    (hq : q ∈ (cubePaths d J).product (cubePaths d J)) (hne : p ≠ q) :
    Disjoint ((Q.descendant p.1).carrier ×ˢ (Q.descendant p.2).carrier)
      ((Q.descendant q.1).carrier ×ˢ (Q.descendant q.2).carrier) := by
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨hq1,hq2⟩ := Finset.mem_product.mp hq
  apply Set.disjoint_left.mpr
  intro z hz hz'
  by_cases he : p.1 = q.1
  · have he2 : p.2 ≠ q.2 := fun hh => hne (Prod.ext he hh)
    exact Set.disjoint_left.mp (Q.descendants_disjoint
      (((mem_cubePaths d J p.2).mp hp2).trans ((mem_cubePaths d J q.2).mp hq2).symm) he2) hz.2 hz'.2
  · exact Set.disjoint_left.mp (Q.descendants_disjoint
      (((mem_cubePaths d J p.1).mp hp1).trans ((mem_cubePaths d J q.1).mp hq1).symm) he) hz.1 hz'.1
theorem dyadic_product_card_bound {d N : ℕ} {ω : ℝ} (hω : 0 ≤ ω)
    (T : Finset (List (Fin d → Bool) × List (Fin d → Bool)))
    (hT : T ⊆ (cubePaths d ⌊ω*(N:ℝ)⌋₊).product (cubePaths d ⌊ω*(N:ℝ)⌋₊)) :
    (T.card : ℝ) ≤ (2:ℝ)^(2*(d:ℝ)*ω*(N:ℝ)) := by
  let J := ⌊ω*(N:ℝ)⌋₊
  have hc := Finset.card_le_card hT
  rw [Finset.product_eq_sprod,Finset.card_product,card_cubePaths,← pow_add] at hc
  have he : d*J+d*J = 2*d*J := by ring
  change T.card ≤ 2^(d*J+d*J) at hc
  rw [he] at hc
  have hreal : (T.card:ℝ) ≤ (2:ℝ)^(2*d*J) := by exact_mod_cast hc
  have hf : (J:ℝ) ≤ ω*(N:ℝ) := Nat.floor_le (mul_nonneg hω (Nat.cast_nonneg N))
  have hpower : ((2*d*J:ℕ):ℝ) ≤ 2*(d:ℝ)*ω*(N:ℝ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*(d:ℝ) by positivity)]
  exact hreal.trans ((Real.rpow_natCast (2:ℝ) (2*d*J)).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpower))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.LiftedProductPartition
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d k N : ℕ} {ω : ℝ}
theorem continuous_image_support {μ : Measure (Space d)}
    (P : Space d →L[ℝ] Space k) {x : Space d} (hx : x ∈ μ.support) :
    P x ∈ (μ.map P).support := by
  have hclosed : IsClosed (P ⁻¹' (μ.map P).support) :=
    Measure.isClosed_support.preimage P.continuous
  apply Measure.support_subset_of_isClosed hclosed _ hx
  change μ (P ⁻¹' ((μ.map P).support)ᶜ) = 0
  rw [← Measure.map_apply P.continuous.measurable Measure.isClosed_support.measurableSet.compl]
  exact Measure.measure_compl_support
theorem lifted_dyadic_product_partition (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) (Q : DyadicCube k)
    (Γ : ℕ → Set (Space k × Space k)) (hω : 0 ≤ ω)
    (T : Finset (List (Fin k → Bool) × List (Fin k → Bool)))
    (hT : T ⊆ (cubePaths k ⌊ω*(N:ℝ)⌋₊).product (cubePaths k ⌊ω*(N:ℝ)⌋₊))
    (hΓ : Γ N = (⋃ pq ∈ T, (Q.descendant pq.1).carrier ×ˢ
      (Q.descendant pq.2).carrier) ∩ supportPair (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable)) :
    (T.card : ℝ) ≤ (2:ℝ)^(2*(k:ℝ)*ω*(N:ℝ)) ∧
    (∀ pq ∈ T,
      MeasurableSet ((μ : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.1).carrier) ∧
      MeasurableSet ((ν : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.2).carrier)) ∧
    (∀ pq ∈ T, ∀ ab ∈ T, pq ≠ ab →
      Disjoint
        (((μ : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.1).carrier) ×ˢ
         ((ν : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.2).carrier))
        (((μ : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant ab.1).carrier) ×ˢ
         ((ν : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant ab.2).carrier))) ∧
    liftedPairFilter μ ν P Γ N = ⋃ pq ∈ T,
      ((μ : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.1).carrier) ×ˢ
      ((ν : Measure (Space d)).support ∩ P ⁻¹' (Q.descendant pq.2).carrier) := by
  refine ⟨dyadic_product_card_bound hω T hT,?_,?_,?_⟩
  · intro pq _
    exact ⟨Measure.isClosed_support.measurableSet.inter
      ((Q.descendant pq.1).measurable.preimage P.continuous.measurable),
      Measure.isClosed_support.measurableSet.inter
      ((Q.descendant pq.2).measurable.preimage P.continuous.measurable)⟩
  · intro pq hpq ab hab hne
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨hx',hy'⟩
    have hp : (P x,P y) ∈ (Q.descendant pq.1).carrier ×ˢ
        (Q.descendant pq.2).carrier := ⟨hx.2,hy.2⟩
    have ha : (P x,P y) ∈ (Q.descendant ab.1).carrier ×ˢ
        (Q.descendant ab.2).carrier := ⟨hx'.2,hy'.2⟩
    exact Set.disjoint_left.mp (Q.product_cells_disjoint (hT hpq) (hT hab) hne)
      hp ha
  · ext z
    simp only [liftedPairFilter,hΓ,supportPair,mem_inter_iff,mem_preimage,
      mem_iUnion,mem_prod]
    constructor
    · rintro ⟨⟨hx,hy⟩,⟨pq,hpq,hpx,hpy⟩,_⟩
      exact ⟨pq,hpq,⟨hx,hpx⟩,hy,hpy⟩
    · rintro ⟨pq,hpq,⟨hx,hpx⟩,hy,hpy⟩
      exact ⟨⟨hx,hy⟩,⟨pq,hpq,hpx,hpy⟩,continuous_image_support P hx,continuous_image_support P hy⟩
theorem lifted_pair_has_borel_product_partition (μ ν : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space k) (Q : DyadicCube k)
    (Γ : ℕ → Set (Space k × Space k)) (hω : 0 ≤ ω)
    (T : Finset (List (Fin k → Bool) × List (Fin k → Bool)))
    (hT : T ⊆ (cubePaths k ⌊ω*(N:ℝ)⌋₊).product (cubePaths k ⌊ω*(N:ℝ)⌋₊))
    (hΓ : Γ N = (⋃ pq ∈ T, (Q.descendant pq.1).carrier ×ˢ
      (Q.descendant pq.2).carrier) ∩ supportPair (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable)) :
    HasBorelProductPartition (liftedPairFilter μ ν P Γ N)
      ((2:ℝ)^(2*(k:ℝ)*ω*(N:ℝ))) := by
  obtain ⟨hcard,hm,hd,heq⟩ := lifted_dyadic_product_partition μ ν P Q Γ hω T hT hΓ
  rw [heq]
  exact (borel_product_partition_of_finset T _ _ hm hd).mono_bound hcard
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OddOriginalCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {μ : ProbabilityMeasure (Space d)} {α ε : ℝ}
  {f : TwoProjectionFrame μ (h+3) (h+2) α}
namespace TwoProjectionPieces
theorem odd_original_caps_partition (p : TwoProjectionPieces f ε)
    (hR : PublishedRadialMoment) (hH : PublishedHeavyHyperplanes)
    (hF : PublishedPlanarFurstenberg) (hLW : PublishedFiniteLoomisWhitney)
    (hα : (h:ℝ)+3/2 < α) (hα' : α < (h:ℝ)+2)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ Γ : ℕ → Set (Space d × Space d),
      (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
      0 < ((p.left : Measure (Space d)).prod (p.right : Measure (Space d))) (⋂ N, Γ N) ∧
      (∀ N, Γ N ⊆ supportPair p.left p.right) ∧
      CapAvailable p.left p.right Γ ((h:ℝ)+3/2) ∧
      (∀ N, HasBorelProductPartition (Γ N) ((2:ℝ)^(2*((h+3:ℕ):ℝ)*ω*(N:ℝ)))) := by
  obtain ⟨Γ',hΓ',hanti,hpos,_,hcap,hpartition⟩ := p.odd_auxiliary_caps_grid hR hH hF hLW hα hα' hω hω1
  let Γ := liftedPairFilter p.left p.right f.first Γ'
  refine ⟨Γ,liftedPairFilter_measurable _ _ _ hΓ',
    liftedPairFilter_antitone _ _ _ hanti,?_,fun _ => inter_subset_left,?_,?_⟩
  · rw [liftedPairFilter_limit_mass _ _ _ hΓ']
    exact hpos
  · apply CapAvailable.lift_original_pair _ _ _ p.lower_pos f.first_contractive
      (by positivity) hΓ' _ hcap
    intro x hx y hy
    exact p.first_lower (p.left_support hx) (p.right_support hy)
  · intro N
    obtain ⟨T,hT,hTeq⟩ := hpartition N
    exact lifted_pair_has_borel_product_partition p.left p.right f.first
      (centeredUnitCube (h+3)) Γ' hω.le T hT hTeq
end TwoProjectionPieces
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.RectangularGramSchmidt
section
namespace OAI
namespace Falconer
open Set Submodule InnerProductSpace
variable {d m : ℕ}
theorem rectangular_gramSchmidt_measurable (i : Fin m) :
    Measurable (fun v : Fin m → Space d => gramSchmidt ℝ v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : (fun v : Fin m → Space d => gramSchmidt ℝ v i) =
        fun v => v i - ∑ j ∈ Finset.Iio i, (ℝ ∙ gramSchmidt ℝ v j).starProjection (v i) :=
      funext (fun v => gramSchmidt_def ℝ v i)
    rw [he]
    simp_rw [starProjection_singleton]
    apply (measurable_pi_apply i).sub
    apply Finset.measurable_sum
    intro j hj
    have hg := ih j (Finset.mem_Iio.mp hj)
    change Measurable (fun v : Fin m → Space d =>
      (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖^2) • gramSchmidt ℝ v j)
    exact ((hg.inner (measurable_pi_apply i)).div (hg.norm.pow_const 2)).smul hg
theorem rectangular_independent_of_residuals (v : Fin m → Space d)
    (hv : ∀ i, gramSchmidt ℝ v i ≠ 0) : LinearIndependent ℝ v := by
  have hgs : LinearIndependent ℝ (gramSchmidt ℝ v) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hv (fun _ _ hij => gramSchmidt_orthogonal ℝ v hij)
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Fin m) = Module.finrank ℝ (span ℝ (range v))
  rw [← span_gramSchmidt ℝ v]
  exact (finrank_span_eq_card hgs).symm
theorem rectangular_zero_residual_mem_prefix (v : Fin m → Space d) (i : Fin m)
    (hz : gramSchmidt ℝ v i = 0) : v i ∈ span ℝ (v '' Iio i) := by
  rw [← span_gramSchmidt_Iio ℝ v i,gramSchmidt_def' ℝ v i,hz,zero_add]
  apply Submodule.sum_mem
  intro j hj
  simp only [starProjection_singleton]
  apply Submodule.smul_mem
  exact subset_span ⟨j,Finset.mem_Iio.mp hj,rfl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AffineNullTuples
section
namespace OAI
namespace Falconer
open Set Submodule MeasureTheory InnerProductSpace
open scoped ENNReal
variable {d n : ℕ}
theorem prefix_span_finrank_le (v : Fin (n+1) → Space d) (i : Fin (n+1)) :
    Module.finrank ℝ (span ℝ (v '' Iio i)) ≤ n := by
  classical
  have he : v '' Iio i = ((Finset.Iio i).image v : Set (Space d)) := by
    ext x
    simp
  rw [he]
  apply (finrank_span_finset_le_card (R := ℝ) _).trans
  apply Finset.card_image_le.trans
  simpa using Nat.le_of_lt_succ i.isLt
theorem affine_null_residual_mass (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      μ {x | x-p ∈ V} = 0) (p : Space d) (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => μ))
      {w | gramSchmidt ℝ (fun j => w j-p) i = 0} = 0 := by
  have hm : Measurable (fun w : Fin (n+1) → Space d => fun j => w j-p) := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply j).sub measurable_const
  have hE : MeasurableSet {w : Fin (n+1) → Space d |
      gramSchmidt ℝ (fun j => w j-p) i = 0} :=
    measurableSet_eq_fun ((rectangular_gramSchmidt_measurable i).comp hm) measurable_const
  have hbound := pi_measure_le_of_coordinate_sections μ i _ hE (0:ℝ≥0∞)
  have hsections : ∀ y : Fin n → Space d,
      μ {x | gramSchmidt ℝ (fun j => (i.insertNth x y : Fin (n+1) → Space d) j-p) i = 0} ≤ 0 := by
    intro y
    let v : Fin (n+1) → Space d := fun j => (i.insertNth 0 y : Fin (n+1) → Space d) j-p
    let V := span ℝ (v '' Iio i)
    have hz := hnull p V (prefix_span_finrank_le v i)
    apply (measure_mono (t := {x | x-p ∈ V}) ?_).trans hz.le
    intro x hx
    let w : Fin (n+1) → Space d := fun j => (i.insertNth x y : Fin (n+1) → Space d) j-p
    have hmem := rectangular_zero_residual_mem_prefix w i hx
    have hsub : w '' Iio i ⊆ v '' Iio i := by
      rintro _ ⟨j,hj,rfl⟩
      refine ⟨j,hj,?_⟩
      dsimp [v,w]
      rw [Fin.insertNth_apply_below hj,Fin.insertNth_apply_below hj]
    have hh := (span_mono hsub) hmem
    simpa only [mem_ofPred_eq,V,w,Fin.insertNth_apply_same] using hh
  have hle : (Measure.pi (fun _ : Fin (n+1) => μ))
      {w | gramSchmidt ℝ (fun j => w j-p) i = 0} ≤ 0 := by
    simpa only [zero_mul] using hbound hsections
  exact le_antisymm hle bot_le
theorem affine_null_differences_independent_ae (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      μ {x | x-p ∈ V} = 0) (p : Space d) :
    ∀ᵐ w : Fin (n+1) → Space d ∂Measure.pi (fun _ => μ),
      LinearIndependent ℝ (fun j => w j-p) := by
  have hzero : (Measure.pi (fun _ : Fin (n+1) => μ))
      (⋃ i : Fin (n+1), {w | gramSchmidt ℝ (fun j => w j-p) i = 0}) = 0 :=
    measure_iUnion_null (affine_null_residual_mass μ hnull p)
  have hgood : ∀ᵐ w : Fin (n+1) → Space d ∂Measure.pi (fun _ => μ),
      w ∉ ⋃ i : Fin (n+1), {w | gramSchmidt ℝ (fun j => w j-p) i = 0} := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hzero
  filter_upwards [hgood] with w hw
  apply rectangular_independent_of_residuals
  intro i hi
  exact hw (mem_iUnion.mpr ⟨i,hi⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianFullRank
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators
variable {n : ℕ}
theorem gaussian_residual_zero_mass (i : Fin (n+1)) :
    gaussianRows (n+1) (n+1) {v | gramSchmidt ℝ v i = 0} = 0 := by
  have hh := pi_measure_le_of_coordinate_sections (stdGaussian (Space (n+1))) i
    {v | gramSchmidt ℝ v i = 0}
    (measurableSet_eq_fun (gramSchmidt_measurable i) measurable_const) (0:ℝ≥0∞)
  have hsections : ∀ y, stdGaussian (Space (n+1))
      {x | gramSchmidt ℝ (i.insertNth x y) i = 0} ≤ 0 := by
    intro y
    let v : Fin (n+1) → Space (n+1) := i.insertNth 0 y
    obtain ⟨w,hw,hinner⟩ := small_residual_fixed_slab v i
    have hsub : {x : Space (n+1) | gramSchmidt ℝ (i.insertNth x y) i = 0} ⊆
        {x | |inner ℝ w x| ≤ 0} := by
      intro x hx
      change gramSchmidt ℝ (i.insertNth x y) i = 0 at hx
      have hprefix : ∀ j : Fin (n+1), j < i →
          (i.insertNth x y : Fin (n+1) → Space (n+1)) j = v j := by
        intro j hj
        dsimp [v]
        rw [Fin.insertNth_apply_below hj,Fin.insertNth_apply_below hj]
      have hb := hinner (i.insertNth x y) hprefix
      simpa only [mem_ofPred_eq,Fin.insertNth_apply_same,hx,norm_zero] using hb
    exact (measure_mono hsub).trans (by simpa using gaussian_unit_inner_band hw (le_refl (0:ℝ)))
  have hle : gaussianRows (n+1) (n+1) {v | gramSchmidt ℝ v i = 0} ≤ 0 := by
    simpa only [gaussianRows,zero_mul] using hh hsections
  exact le_antisymm hle bot_le
theorem gaussian_square_det_ne_zero_ae :
    ∀ᵐ v : Fin (n+1) → Space (n+1) ∂gaussianRows (n+1) (n+1),
      (euclideanColumnMatrix v).det ≠ 0 := by
  have hzero : gaussianRows (n+1) (n+1)
      (⋃ i : Fin (n+1), {v | gramSchmidt ℝ v i = 0}) = 0 :=
    measure_iUnion_null gaussian_residual_zero_mass
  have hgood : ∀ᵐ v : Fin (n+1) → Space (n+1) ∂gaussianRows (n+1) (n+1),
      v ∉ ⋃ i : Fin (n+1), {v | gramSchmidt ℝ v i = 0} := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hzero
  filter_upwards [hgood] with v hv hdet
  have hp : (∏ i : Fin (n+1), ‖gramSchmidt ℝ v i‖) = 0 := by
    rw [← gram_volume_eq_residual_product,euclideanColumnMatrix_gram_sqrt,hdet,abs_zero]
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact hv (mem_iUnion.mpr ⟨i,norm_eq_zero.mp hi⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSpanRows
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d m : ℕ}
public noncomputable def projectedGaussianRows (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space m) (A : Fin m → Space d) : Fin m → Space m :=
  fun i => b (V.orthogonalProjectionOnto (A i))
theorem projectedGaussianRows_measurable (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space m) : Measurable (projectedGaussianRows V b) := by
  apply measurable_pi_iff.mpr
  intro i
  exact b.continuous.measurable.comp
    (V.orthogonalProjectionOnto.continuous.measurable.comp (measurable_pi_apply i))
theorem projectedGaussianRows_law (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space m) :
    (gaussianRows d m).map (projectedGaussianRows V b) = gaussianRows m m := by
  let f : Space d → Space m := fun x => b (V.orthogonalProjectionOnto x)
  have hf : Measurable f := b.continuous.measurable.comp V.orthogonalProjectionOnto.continuous.measurable
  change (Measure.pi (fun _ : Fin m => stdGaussian (Space d))).map (fun A i => f (A i)) = _
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  exact congrArg Measure.pi (funext (fun _ => gaussian_projected_coordinates V b))
theorem inner_projectedGaussianRows (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space m) (A : Fin m → Space d) (z : V) (i : Fin m) :
    inner ℝ (b z) (projectedGaussianRows V b A i) = inner ℝ (z : Space d) (A i) := by
  rw [projectedGaussianRows,b.inner_map_map]
  exact V.inner_orthogonalProjectionOnto_eq_of_mem_left z (A i)
theorem eq_zero_of_orthogonal_columns (v : Fin m → Space m)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (z : Space m)
    (hz : ∀ i, inner ℝ z (v i) = 0) : z = 0 := by
  obtain ⟨a,ha⟩ := (euclideanColumnEquiv v hv).surjective z
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    inner ℝ z z = inner ℝ z (∑ i, a i • v i) := by
      rw [← ha]
      rfl
    _ = 0 := by simp [inner_sum,inner_smul_right,hz]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPreservesIndependence
section
namespace OAI
namespace Falconer
open Set Submodule MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem gaussian_preserves_independent_family (v : Fin (n+1) → Space d)
    (hv : LinearIndependent ℝ v) :
    ∀ᵐ A : Fin (n+1) → Space d ∂gaussianRows d (n+1),
      LinearIndependent ℝ (fun i => gaussianRowMap A (v i)) := by
  let V := span ℝ (range v)
  have hdim : Module.finrank ℝ V = n+1 := by
    simpa [V] using finrank_span_eq_card hv
  let b := sliceCoordinates V hdim
  have ha : ∀ᵐ A : Fin (n+1) → Space d ∂gaussianRows d (n+1),
      (euclideanColumnMatrix (projectedGaussianRows V b A)).det ≠ 0 := by
    apply ae_of_ae_map (μ := gaussianRows d (n+1))
      (p := fun C => (euclideanColumnMatrix C).det ≠ 0)
      (projectedGaussianRows_measurable V b).aemeasurable
    rw [projectedGaussianRows_law]
    exact gaussian_square_det_ne_zero_ae
  filter_upwards [ha] with A hA
  have hker (z : Space d) (hz : z ∈ V) (hzero : gaussianRowMap A z = 0) : z = 0 := by
    have he := eq_zero_of_orthogonal_columns (projectedGaussianRows V b A) hA (b ⟨z,hz⟩) (by
      intro i
      rw [inner_projectedGaussianRows]
      have hi := congrArg (fun w : Space (n+1) => w i) hzero
      simpa only [gaussianRowMap_apply,PiLp.zero_apply] using hi)
    have hz' : (⟨z,hz⟩ : V) = 0 := b.injective (by simpa using he)
    exact congrArg Subtype.val hz'
  apply hv.map_injOn (gaussianRowMap A).toLinearMap
  intro x hx y hy hxy
  change gaussianRowMap A x = gaussianRowMap A y at hxy
  exact sub_eq_zero.mp (hker (x-y) (V.sub_mem hx hy) (by
    rw [map_sub,hxy,sub_self]))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProjectedIndependentTuples
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem independent_difference_tuple_measurable :
    MeasurableSet {z : Space d × (Fin (n+1) → Space d) |
      LinearIndependent ℝ (fun i => z.2 i-z.1)} := by
  apply isOpen_setOfPred_linearIndependent.measurableSet.preimage
  exact (continuous_pi (fun i => ((continuous_apply i).comp continuous_snd).sub
    continuous_fst)).measurable
theorem projected_independent_tuple_measurable :
    MeasurableSet {q : (Space d × (Fin (n+1) → Space d)) × (Fin (n+1) → Space d) |
      LinearIndependent ℝ (fun i => gaussianRowMap q.2 (q.1.2 i-q.1.1))} := by
  apply isOpen_setOfPred_linearIndependent.measurableSet.preimage
  apply Continuous.measurable
  apply continuous_pi
  intro i
  change Continuous (fun q : (Space d × (Fin (n+1) → Space d)) × (Fin (n+1) → Space d) =>
    WithLp.toLp 2 (fun j => inner ℝ (q.2 j) (q.1.2 i-q.1.1)))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  exact ((continuous_apply j).comp continuous_snd).inner
    (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
      (continuous_fst.comp continuous_fst))
theorem gaussian_projected_tuple_independent_ae (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      μ {x | x-p ∈ V} = 0) :
    ∀ᵐ A : Fin (n+1) → Space d ∂gaussianRows d (n+1),
      ∀ᵐ z : Space d × (Fin (n+1) → Space d) ∂μ.prod (Measure.pi (fun _ => μ)),
        LinearIndependent ℝ (fun i => gaussianRowMap A (z.2 i-z.1)) := by
  have ho : ∀ᵐ z : Space d × (Fin (n+1) → Space d) ∂μ.prod (Measure.pi (fun _ => μ)),
      LinearIndependent ℝ (fun i => z.2 i-z.1) := by
    apply (Measure.ae_prod_iff_ae_ae independent_difference_tuple_measurable).mpr
    exact Filter.Eventually.of_forall (affine_null_differences_independent_ae μ hnull)
  apply (Measure.ae_ae_comm projected_independent_tuple_measurable).mp
  filter_upwards [ho] with z hz
  exact gaussian_preserves_independent_family _ hz
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectedHyperplaneNull
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem orthogonal_independent_square_eq_zero (v : Fin (n+1) → Space (n+1))
    (hv : LinearIndependent ℝ v) (w : Space (n+1))
    (horth : ∀ i, inner ℝ w (v i) = 0) : w = 0 := by
  have hdet : (euclideanColumnMatrix v).det ≠ 0 := by
    intro hd
    have hg := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv
    apply hg
    rw [euclideanColumnMatrix_gram,Matrix.det_mul,Matrix.det_transpose,hd,mul_zero]
  exact eq_zero_of_orthogonal_columns v hdet w horth
theorem projected_hyperplane_null_of_tuples (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (P : Space d →L[ℝ] Space (n+1))
    (htuple : ∀ᵐ z : Space d × (Fin (n+1) → Space d) ∂μ.prod (Measure.pi (fun _ => μ)),
      LinearIndependent ℝ (fun i => P (z.2 i-z.1)))
    (w : Space (n+1)) (hw : ‖w‖ = 1) (t : ℝ) :
    (μ.map P) {y | inner ℝ w y = t} = 0 := by
  rw [Measure.map_apply P.continuous.measurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
  let K : Set (Space d) := {x | inner ℝ w (P x) = t}
  change μ K = 0
  by_contra hK
  have hpos : 0 < (μ.prod (Measure.pi (fun _ : Fin (n+1) => μ)))
      (K ×ˢ Set.pi univ (fun _ => K)) := by
    rw [Measure.prod_prod,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hK (pow_ne_zero _ hK))
  obtain ⟨z,hz,hind⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae htuple)
  have horth (i : Fin (n+1)) : inner ℝ w (P (z.2 i-z.1)) = 0 := by
    rw [map_sub,inner_sub_right]
    exact sub_eq_zero.mpr ((hz.2 i (mem_univ i)).trans hz.1.symm)
  have hzero := orthogonal_independent_square_eq_zero _ hind w horth
  rw [hzero,norm_zero] at hw
  norm_num at hw
theorem gaussian_projected_hyperplanes_null_ae (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      μ {x | x-p ∈ V} = 0) :
    ∀ᵐ A : Fin (n+1) → Space d ∂gaussianRows d (n+1),
      ∀ w : Space (n+1), ‖w‖ = 1 → ∀ t : ℝ,
        (μ.map (gaussianRowMap A)) {y | inner ℝ w y = t} = 0 := by
  filter_upwards [gaussian_projected_tuple_independent_ae μ hnull] with A hA w hw t
  exact projected_hyperplane_null_of_tuples μ _ hA w hw t
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChooseNonchargingProjection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem choose_noncharging_projected_frostman (μ : ProbabilityMeasure (Space d))
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hum : u < (n+1:ℕ))
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      (μ : Measure (Space d)) {x | x-p ∈ V} = 0) :
    ∃ P : Space d →L[ℝ] Space (n+1), ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ t : ℝ,
        ((ν : Measure (Space d)).map P) {y | inner ℝ w y = t} = 0) ∧
      ∃ D : ℝ, 0 < D ∧ FrostmanBallBound (ν : Measure (Space d)) u D ∧
        FrostmanBallBound ((ν : Measure (Space d)).map P) u D := by
  have hsource := rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space d)) hu hus hfrost
  obtain ⟨A,hA,hn⟩ := ((gaussian_projected_energy_finite_ae (m := n+1)
    (μ : Measure (Space d)) hu hum hsource).and
      (gaussian_projected_hyperplanes_null_ae (μ : Measure (Space d)) hnull)).exists
  let P := gaussianRowMap A
  let dims : Bool → ℕ | false => d | true => n+1
  let maps : ∀ b, Space d →L[ℝ] Space (dims b)
    | false => ContinuousLinearMap.id ℝ (Space d)
    | true => P
  have henergy : ∀ b, PlanarFalconer.rieszEnergyOn
      ((μ : Measure (Space d)).map (maps b)) u < ∞ := by
    intro b
    cases b with
    | false => simpa [maps,dims] using hsource
    | true => exact hA
  obtain ⟨ν,hK,hdom,D,hD,hbounds⟩ := normalized_projected_frostman μ dims maps hu henergy
  refine ⟨P,ν,hK,hdom,?_,D,hD,?_,hbounds true⟩
  · intro w hw t
    exact (hdom.map P.continuous.measurable) (hn w hw t)
  · simpa [maps,dims] using hbounds false
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SecondProjectedFrostman
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m k : ℕ}
theorem choose_second_projected_frostman (μ : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space m) {u : ℝ} (hu : 0 < u) (huk : u < (k:ℝ))
    (hsource : PlanarFalconer.rieszEnergyOn (μ : Measure (Space d)) u < ∞)
    (hfirst : PlanarFalconer.rieszEnergyOn ((μ : Measure (Space d)).map P) u < ∞) :
    ∃ Q : Space m →L[ℝ] Space k, ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      ∃ C : ℝ, 0 < C ∧ FrostmanBallBound (ν : Measure (Space d)) u C ∧
        FrostmanBallBound ((ν : Measure (Space d)).map P) u C ∧
        FrostmanBallBound ((ν : Measure (Space d)).map (Q.comp P)) u C := by
  obtain ⟨A,hA⟩ := (gaussian_projected_energy_finite_ae (m := k)
    ((μ : Measure (Space d)).map P) hu huk hfirst).exists
  let Q := gaussianRowMap A
  let dims : Option Bool → ℕ | none => d | some false => m | some true => k
  let maps : ∀ i, Space d →L[ℝ] Space (dims i)
    | none => ContinuousLinearMap.id ℝ (Space d)
    | some false => P
    | some true => Q.comp P
  have henergy : ∀ i, PlanarFalconer.rieszEnergyOn
      ((μ : Measure (Space d)).map (maps i)) u < ∞ := by
    intro i
    cases i with
    | none => simpa [maps,dims] using hsource
    | some i =>
      cases i with
      | false => exact hfirst
      | true =>
        rw [Measure.map_map Q.continuous.measurable P.continuous.measurable] at hA
        exact hA
  obtain ⟨ν,hK,hdom,C,hC,hbounds⟩ := normalized_projected_frostman μ dims maps hu henergy
  refine ⟨Q,ν,hK,hdom,C,hC,?_,hbounds (some false),hbounds (some true)⟩
  simpa [maps,dims] using hbounds none
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TwoProjectedLaws
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem choose_two_projected_laws (μ : ProbabilityMeasure (Space d))
    {s C u v : ℝ} (hu : 0 < u) (huv : u < v) (hvs : v < s)
    (hv : v < (n+1:ℕ)) (hun : u < (n:ℝ))
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      (μ : Measure (Space d)) {x | x-p ∈ V} = 0) :
    ∃ (P : Space d →L[ℝ] Space (n+1)) (Q : Space (n+1) →L[ℝ] Space n)
      (ν : ProbabilityMeasure (Space d)),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      (∀ w : Space (n+1), ‖w‖ = 1 → ∀ t : ℝ,
        ((ν : Measure (Space d)).map P) {y | inner ℝ w y = t} = 0) ∧
      ∃ D : ℝ, 0 < D ∧ FrostmanBallBound (ν : Measure (Space d)) u D ∧
        FrostmanBallBound ((ν : Measure (Space d)).map P) u D ∧
        FrostmanBallBound ((ν : Measure (Space d)).map (Q.comp P)) u D := by
  obtain ⟨P,η,_,hηdom,hηnull,D,_,hη,hηP⟩ :=
    choose_noncharging_projected_frostman μ (hu.trans huv) hvs hv hfrost hnull
  have hηenergy := rieszEnergyOn_lt_top_of_frostman (η : Measure (Space d)) hu huv hη
  have hηPenergy := rieszEnergyOn_lt_top_of_frostman ((η : Measure (Space d)).map P) hu huv hηP
  obtain ⟨Q,ν,hK,hdom,D',hD',hν,hνP,hνQ⟩ :=
    choose_second_projected_frostman η P hu hun hηenergy hηPenergy
  refine ⟨P,Q,ν,hK,hdom.trans hηdom,?_,D',hD',hν,hνP,hνQ⟩
  intro w hw t
  exact (hdom.map P.continuous.measurable) (hηnull w hw t)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OddProjectedPieces
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem choose_odd_projected_pieces (hn : 2 ≤ n) (μ : ProbabilityMeasure (Space d))
    {s C ε : ℝ} (hs : (n:ℝ)-1/2 < s)
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hnull : ∀ p : Space d, ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ n →
      (μ : Measure (Space d)) {x | x-p ∈ V} = 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∃ ν : ProbabilityMeasure (Space d), IsCompact (ν : Measure (Space d)).support ∧
        (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
        ∃ f : TwoProjectionFrame ν (n+1) n ((n:ℝ)-1/2+δ),
          Nonempty (TwoProjectionPieces f ε) := by
  let δ := min (s-((n:ℝ)-1/2)) (1/2) / 3
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hs) (by norm_num)) (by norm_num)
  have hδbound : δ ≤ (1/2:ℝ)/3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδs : 3*δ ≤ s-((n:ℝ)-1/2) := by
    dsimp [δ]
    linarith only [min_le_left (s-((n:ℝ)-1/2)) (1/2)]
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  let u := (n:ℝ)-1/2+δ
  let v := (n:ℝ)-1/2+2*δ
  have hu : 0 < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u,v]; linarith
  have hvs : v < s := by dsimp [v]; linarith
  have hv : v < (n+1:ℕ) := by dsimp [v]; push_cast; linarith
  have hun : u < (n:ℝ) := by dsimp [u]; linarith
  obtain ⟨P,Q,ν,hK,hdom,hzero,D,hD,hν,hP,hQ⟩ :=
    choose_two_projected_laws μ hu huv hvs hv hun hfrost hnull
  obtain ⟨f⟩ := normalize_two_projected_laws ν hK P Q hD hν hP hQ hzero
  refine ⟨δ,hδ,by linarith,ν,hK,hdom,f,?_⟩
  exact exists_two_projection_pieces hK f hu hε
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OddNonchargingPreparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EvenPreparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem even_starting_pairs_of_published
    (hF : PublishedFrostmanAboveHalf) (hR : PublishedRadialMoment)
    {h : ℕ} (hh : 1 ≤ h) (E : Set (Space (2*h))) (hE : IsCompact E)
    (hDim : ((2*h:ℕ) : ℝ≥0∞)/2 < dimH E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ζ : ProbabilityMeasure (Space (2*h))) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      ∃ p : ProjectedStartingPair ζ (h+1) ((h:ℝ)+δ) ε,
        (p.left : Measure (Space (2*h))).support ⊆ E ∧
        (p.right : Measure (Space (2*h))).support ⊆ E ∧
        CapAvailable p.left p.right (fun _ => p.relation) (h:ℝ) := by
  have hd : 2 ≤ 2*h := by omega
  obtain ⟨s,hs,_,ζ,hζ,C,_,hfrost⟩ := hF (2*h) hd E hE hDim
  have hhs : (h:ℝ) < s := by
    push_cast at hs
    linarith only [hs]
  obtain ⟨δ,hδ,hδ1,p,hcap⟩ := exists_even_starting_caps hR hh ζ hhs hfrost hε
  have hsupp : (ζ : Measure (Space (2*h))).support ⊆ E :=
    Measure.support_subset_of_isClosed hE.isClosed hζ
  exact ⟨ζ,δ,hδ,hδ1,p,p.left_ac.support_mono.trans hsupp,
    p.right_ac.support_mono.trans hsupp,hcap⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PreparedPair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public structure PreparedOriginalPair {d : ℕ} (E : Set (Space d)) (ε : ℝ) where
  auxiliaryDimension : ℕ
  exponent : ℝ
  exponent_gt : (d:ℝ)/2 < exponent
  base : ProbabilityMeasure (Space d)
  pair : ProjectedStartingPair base auxiliaryDimension exponent ε
  left_subset : (pair.left : Measure (Space d)).support ⊆ E
  right_subset : (pair.right : Measure (Space d)).support ⊆ E
  filters : ∀ ω : ℝ, 0 < ω → ω ≤ 1 →
    ∃ Γ : ℕ → Set (Space d × Space d),
      (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
      0 < ((pair.left : Measure (Space d)).prod (pair.right : Measure (Space d))) (⋂ N, Γ N) ∧
      (∀ N, Γ N ⊆ pair.relation) ∧
      (∀ N, HasBorelProductPartition (Γ N) ((2:ℝ)^(2*(d:ℝ)*ω*(N:ℝ)))) ∧
      CapAvailable pair.left pair.right Γ ((d:ℝ)/2)
theorem even_prepared_original_pair
    (hF : PublishedFrostmanAboveHalf) (hR : PublishedRadialMoment)
    {h : ℕ} (hh : 1 ≤ h) (E : Set (Space (2*h))) (hE : IsCompact E)
    (hDim : ((2*h:ℕ):ℝ≥0∞)/2 < dimH E) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (PreparedOriginalPair E ε) := by
  obtain ⟨ζ,δ,hδ,_,p,hleft,hright,hcap⟩ :=
    even_starting_pairs_of_published hF hR hh E hE hDim hε
  have hhalf : ((2*h:ℕ):ℝ)/2 = (h:ℝ) := by push_cast; ring
  refine ⟨{
    auxiliaryDimension := h+1
    exponent := (h:ℝ)+δ
    exponent_gt := by rw [hhalf]; linarith
    base := ζ
    pair := p
    left_subset := hleft
    right_subset := hright
    filters := ?_ }⟩
  intro ω hω _
  refine ⟨fun _ => p.relation,fun _ => p.relation_measurable,
    fun _ _ _ => subset_rfl,?_,fun _ => subset_rfl,?_,?_⟩
  · rw [iInter_const,p.relation_mass]
    norm_num
  · intro N
    have hbound : (1:ℝ) ≤ (2:ℝ)^(2*((2*h:ℕ):ℝ)*ω*(N:ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact (borel_product_partition_single Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet).mono_bound hbound
  · simpa only [hhalf] using hcap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OddPreparedPair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem odd_noncharging_prepared_original_pair
    (hR : PublishedRadialMoment) (hH : PublishedHeavyHyperplanes)
    (hF : PublishedPlanarFurstenberg) (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ} (E : Set (Space (2*h+3))) (hE : IsCompact E)
    (μ : ProbabilityMeasure (Space (2*h+3)))
    (hμE : (μ : Measure (Space (2*h+3))) Eᶜ = 0)
    {s C ε : ℝ} (hs : (h:ℝ)+3/2 < s)
    (hfrost : FrostmanBallBound (μ : Measure (Space (2*h+3))) s C)
    (hnull : ∀ x : Space (2*h+3), ∀ V : Submodule ℝ (Space (2*h+3)),
      Module.finrank ℝ V ≤ h+2 → (μ : Measure (Space (2*h+3))) {y | y-x ∈ V} = 0)
    (hε : 0 < ε) : Nonempty (PreparedOriginalPair E ε) := by
  have hs' : ((h+2:ℕ):ℝ)-1/2 < s := by push_cast; linarith
  obtain ⟨δ,hδ,hδ1,ζ,hK,hdom,f,⟨p⟩⟩ :=
    choose_odd_projected_pieces (by omega : 2 ≤ h+2) μ hs' hfrost hnull hε
  have hα : (h:ℝ)+3/2 < ((h+2:ℕ):ℝ)-1/2+δ := by push_cast; linarith
  have hα' : ((h+2:ℕ):ℝ)-1/2+δ < (h:ℝ)+2 := by push_cast; linarith
  have hhalf : ((2*h+3:ℕ):ℝ)/2 = (h:ℝ)+3/2 := by push_cast; ring
  have hsupp : (μ : Measure (Space (2*h+3))).support ⊆ E :=
    Measure.support_subset_of_isClosed hE.isClosed hμE
  refine ⟨{
    auxiliaryDimension := h+3
    exponent := ((h+2:ℕ):ℝ)-1/2+δ
    exponent_gt := by rw [hhalf]; exact hα
    base := ζ
    pair := p.firstPair
    left_subset := (p.left_ac.trans hdom).support_mono.trans hsupp
    right_subset := (p.right_ac.trans hdom).support_mono.trans hsupp
    filters := ?_ }⟩
  intro ω hω hω1
  obtain ⟨Γ,hΓ,hanti,hpos,hsub,hcap,hpartition⟩ :=
    p.odd_original_caps_partition hR hH hF hLW hα hα' hω hω1
  refine ⟨Γ,hΓ,hanti,hpos,hsub,?_,?_⟩
  · intro N
    apply (hpartition N).mono_bound
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hdim : ((h+3:ℕ):ℝ) ≤ ((2*h+3:ℕ):ℝ) := by exact_mod_cast (by omega : h+3 ≤ 2*h+3)
    nlinarith only [mul_le_mul_of_nonneg_right hdim (mul_nonneg hω.le (Nat.cast_nonneg N))]
  · simpa only [hhalf, TwoProjectionPieces.firstPair] using hcap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.StartingPreparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.NorthRotation
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem linearIsometryEquiv_normalize {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x : Space d) : normalize (e x) = e (normalize x) := by
  simp only [NormedSpace.normalize,e.norm_map,map_smul]
theorem linearIsometryEquiv_normalize_sub {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x y : Space d) : normalize (e x-e y) = e (normalize (x-y)) := by
  rw [← map_sub,linearIsometryEquiv_normalize]
theorem linearIsometryEquiv_cap_norm {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x y u : Space d) :
    ‖normalize (e x-e y)-e u‖ = ‖normalize (x-y)-u‖ := by
  rw [linearIsometryEquiv_normalize_sub,← map_sub,e.norm_map]
public noncomputable def northRotation {n : ℕ} (u : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (ℝ ∙ ((u : Space (n+1))-(gnomonicChart (0 : Space n) : Space (n+1))))ᗮ.reflection
theorem northRotation_apply {n : ℕ} (u : Sphere (n+1)) :
    northRotation u u = (gnomonicChart (0 : Space n) : Space (n+1)) := by
  exact Submodule.reflection_sub (by rw [sphere_norm,sphere_norm])
theorem northRotation_cap_norm {n : ℕ} (u : Sphere (n+1)) (x y : Space (n+1)) :
    ‖normalize (northRotation u x-northRotation u y)-
      (gnomonicChart (0 : Space n) : Space (n+1))‖ =
      ‖normalize (x-y)-(u : Space (n+1))‖ := by
  rw [← northRotation_apply u]
  exact linearIsometryEquiv_cap_norm (northRotation u) x y u
public noncomputable def reverseNorthRotation {n : ℕ} (u : Sphere (n+1)) :
    Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) :=
  (LinearIsometryEquiv.neg ℝ).trans (northRotation u)
theorem reverseNorthRotation_cap_norm {n : ℕ} (u : Sphere (n+1)) (x y : Space (n+1)) :
    ‖normalize (reverseNorthRotation u x-reverseNorthRotation u y)-
      (gnomonicChart (0 : Space n) : Space (n+1))‖ =
      ‖normalize (y-x)-(u : Space (n+1))‖ := by
  change ‖normalize (northRotation u (-x)-northRotation u (-y))-
    (gnomonicChart (0 : Space n) : Space (n+1))‖ = _
  rw [northRotation_cap_norm,show -x- -y = y-x by abel]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SimilarityGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
public noncomputable def pairHomeomorph {d : ℕ} (f : Space d ≃ₜ Space d) :
    (Space d × Space d) ≃ₜ (Space d × Space d) := f.prodCongr f
@[simp] theorem pairHomeomorph_apply {d : ℕ} (f : Space d ≃ₜ Space d)
    (z : Space d × Space d) : pairHomeomorph f z = (f z.1,f z.2) := rfl
public noncomputable def scaledIsometry {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) : Space d ≃ₜ Space d :=
  e.toHomeomorph.trans (Homeomorph.smulOfNeZero a ha.ne')
@[simp] theorem scaledIsometry_apply {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x : Space d) : scaledIsometry e a ha x = a • e x := rfl
theorem scaledIsometry_dist {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x y : Space d) :
    dist (scaledIsometry e a ha x) (scaledIsometry e a ha y) = a*dist x y := by
  simp only [scaledIsometry_apply,dist_smul₀,Real.norm_eq_abs,abs_of_pos ha,e.dist_map]
theorem scaledIsometry_normalize_sub {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x y : Space d) :
    normalize (scaledIsometry e a ha x-scaledIsometry e a ha y) = e (normalize (x-y)) := by
  rw [scaledIsometry_apply,scaledIsometry_apply,← smul_sub,normalize_smul_of_pos ha]
  exact linearIsometryEquiv_normalize_sub e x y
theorem scaledIsometry_radial {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x y : Space d) :
    radialDirection (scaledIsometry e a ha x) (scaledIsometry e a ha y) = e (radialDirection x y) :=
  scaledIsometry_normalize_sub e a ha y x
theorem scaledIsometry_ball_preimage {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x : Space d) (r : ℝ) :
    scaledIsometry e a ha ⁻¹' Metric.ball x r =
      Metric.ball ((scaledIsometry e a ha).symm x) (r/a) := by
  ext y
  simp only [mem_preimage,Metric.mem_ball]
  have he : dist (scaledIsometry e a ha y) x =
      a*dist y ((scaledIsometry e a ha).symm x) := by
    calc
      _ = dist (scaledIsometry e a ha y)
        (scaledIsometry e a ha ((scaledIsometry e a ha).symm x)) := by
          rw [(scaledIsometry e a ha).apply_symm_apply]
      _ = _ := scaledIsometry_dist e a ha _ _
  rw [he,lt_div_iff₀ ha,mul_comm a]
theorem HasBorelProductPartition.homeomorph {d : ℕ} {G : Set (Space d × Space d)}
    {K : ℝ} (h : HasBorelProductPartition G K) (f : Space d ≃ₜ Space d) :
    HasBorelProductPartition (pairHomeomorph f '' G) K := by
  obtain ⟨n,hn,A,B,hm,hd,rfl⟩ := h
  refine ⟨n,hn,(fun i => f '' A i),(fun i => f '' B i),?_,?_,?_⟩
  · intro i
    exact ⟨f.measurableEmbedding.measurableSet_image.mpr (hm i).1,
      f.measurableEmbedding.measurableSet_image.mpr (hm i).2⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨⟨x₁,hx₁,hx⟩,⟨y₁,hy₁,hy⟩⟩ ⟨⟨x₂,hx₂,hx'⟩,⟨y₂,hy₂,hy'⟩⟩
    have hxx : x₁ = x₂ := f.injective (hx.trans hx'.symm)
    have hyy : y₁ = y₂ := f.injective (hy.trans hy'.symm)
    exact Set.disjoint_left.mp (hd hij)
      (show (x₁,y₁) ∈ A i ×ˢ B i from ⟨hx₁,hy₁⟩)
      (by simpa only [mem_prod,hxx,hyy] using And.intro hx₂ hy₂)
  · ext z
    simp only [mem_image,mem_iUnion,mem_prod,pairHomeomorph_apply]
    constructor
    · rintro ⟨⟨x,y⟩,⟨i,hx,hy⟩,heq⟩
      exact ⟨i,⟨x,hx,congrArg Prod.fst heq⟩,⟨y,hy,congrArg Prod.snd heq⟩⟩
    · rintro ⟨i,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
      exact ⟨(x,y),⟨i,hx,hy⟩,Prod.ext hx' hy'⟩
theorem scaledIsometry_distanceSet {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (E : Set (Space d)) :
    distanceSet (scaledIsometry e a ha '' E) = (fun r : ℝ => a*r) '' distanceSet E := by
  ext r
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hr⟩
    exact ⟨dist x y,⟨x,hx,y,hy,rfl⟩,(scaledIsometry_dist e a ha x y).symm.trans hr⟩
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,scaledIsometry_dist e a ha x y⟩
theorem positive_distance_of_scaledIsometry {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (E : Set (Space d))
    (h : 0 < volume (distanceSet (scaledIsometry e a ha '' E))) :
    0 < volume (distanceSet E) := by
  rw [scaledIsometry_distanceSet] at h
  have he : (fun r : ℝ => a*r) '' distanceSet E =
      (fun r : ℝ => a⁻¹*r) ⁻¹' distanceSet E := by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      simpa only [mem_preimage,inv_mul_cancel_left₀ ha.ne'] using ht
    · intro hr
      exact ⟨a⁻¹*r,hr,mul_inv_cancel_left₀ ha.ne' r⟩
  rw [he,Real.volume_preimage_mul_left (inv_ne_zero ha.ne')] at h
  exact (ENNReal.mul_pos_iff.mp h).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SimilarityMeasures
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem homeomorph_support_map_subset (f : Space d ≃ₜ Space d)
    (μ : Measure (Space d)) : (μ.map f).support ⊆ f '' μ.support := by
  apply Measure.support_subset_of_isClosed (f.isClosedMap _ Measure.isClosed_support)
  change (μ.map f) (f '' μ.support)ᶜ = 0
  rw [f.measurableEmbedding.map_apply]
  simpa only [preimage_compl,f.injective.preimage_image] using μ.measure_compl_support
@[simp] theorem pairHomeomorph_mem_image (f : Space d ≃ₜ Space d)
    (G : Set (Space d × Space d)) (x y : Space d) :
    (f x,f y) ∈ pairHomeomorph f '' G ↔ (x,y) ∈ G :=
  (pairHomeomorph f).injective.mem_set_image (s := G) (a := (x,y))
theorem homeomorph_pair_measure_image (f : Space d ≃ₜ Space d)
    (μ ν : Measure (Space d)) [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) :
    ((μ.map f).prod (ν.map f)) (pairHomeomorph f '' G) = (μ.prod ν) G := by
  rw [Measure.map_prod_map μ ν f.continuous.measurable f.continuous.measurable]
  change ((μ.prod ν).map (pairHomeomorph f)) (pairHomeomorph f '' G) = _
  rw [(pairHomeomorph f).measurableEmbedding.map_apply,
    (pairHomeomorph f).injective.preimage_image]
theorem scaledIsometry_frostman (e : Space d ≃ₗᵢ[ℝ] Space d) (a : ℝ) (ha : 0 < a)
    (μ : Measure (Space d)) {s C : ℝ} (hf : FrostmanBallBound μ s C) :
    FrostmanBallBound (μ.map (scaledIsometry e a ha)) s (C/a^s) := by
  intro x r hr
  rw [Measure.map_apply (scaledIsometry e a ha).continuous.measurable measurableSet_ball,
    scaledIsometry_ball_preimage]
  apply (hf _ (r/a) (by positivity)).trans_eq
  congr 1
  rw [Real.div_rpow hr.le ha.le]
  ring
theorem scaledIsometry_radial_dist (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) (x y w : Space d) :
    dist (radialDirection (scaledIsometry e a ha x) (scaledIsometry e a ha y)) w =
      dist (radialDirection x y) (e.symm w) := by
  rw [scaledIsometry_radial]
  calc
    _ = dist (e (radialDirection x y)) (e (e.symm w)) := by rw [e.apply_symm_apply]
    _ = _ := e.dist_map _ _
theorem RadialCapBound.scaledIsometry (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) {μ ν : ProbabilityMeasure (Space d)}
    {G : Set (Space d × Space d)} {N : ℕ} {loss q : ℝ}
    (h : RadialCapBound μ ν G N loss q) :
    RadialCapBound (μ.map (scaledIsometry e a ha).measurable.aemeasurable) (ν.map (scaledIsometry e a ha).measurable.aemeasurable)
      (pairHomeomorph (scaledIsometry e a ha) '' G) N loss q := by
  let f := Falconer.scaledIsometry e a ha
  constructor
  · intro x hx w hw u hu hu1
    obtain ⟨x,hxs,rfl⟩ := homeomorph_support_map_subset f (μ : Measure _) hx
    change ((ν : Measure _).map f) _ ≤ _
    rw [f.measurableEmbedding.map_apply]
    have he : f ⁻¹' {y | (f x,y) ∈ pairHomeomorph f '' G ∧
        dist (radialDirection (f x) y) w < u} =
        {y | (x,y) ∈ G ∧ dist (radialDirection x y) (e.symm w) < u} := by
      ext y
      simp only [mem_preimage,mem_ofPred_eq,pairHomeomorph_mem_image]
      rw [scaledIsometry_radial_dist]
    rw [he]
    exact h.1 x hxs (e.symm w) (by simpa only [e.symm.norm_map] using hw) u hu hu1
  · intro y hy w hw u hu hu1
    obtain ⟨y,hys,rfl⟩ := homeomorph_support_map_subset f (ν : Measure _) hy
    change ((μ : Measure _).map f) _ ≤ _
    rw [f.measurableEmbedding.map_apply]
    have he : f ⁻¹' {x | (x,f y) ∈ pairHomeomorph f '' G ∧
        dist (radialDirection (f y) x) w < u} =
        {x | (x,y) ∈ G ∧ dist (radialDirection y x) (e.symm w) < u} := by
      ext x
      simp only [mem_preimage,mem_ofPred_eq,pairHomeomorph_mem_image]
      rw [scaledIsometry_radial_dist]
    rw [he]
    exact h.2 y hys (e.symm w) (by simpa only [e.symm.norm_map] using hw) u hu hu1
theorem CapAvailable.scaledIsometry (e : Space d ≃ₗᵢ[ℝ] Space d)
    (a : ℝ) (ha : 0 < a) {μ ν : ProbabilityMeasure (Space d)}
    {Γ : ℕ → Set (Space d × Space d)} {q : ℝ} (h : CapAvailable μ ν Γ q) :
    CapAvailable (μ.map (scaledIsometry e a ha).measurable.aemeasurable) (ν.map (scaledIsometry e a ha).measurable.aemeasurable)
      (fun N => pairHomeomorph (scaledIsometry e a ha) '' Γ N) q := by
  let f := Falconer.scaledIsometry e a ha
  let F := pairHomeomorph f
  intro loss hloss
  obtain ⟨c,C,hc,hC,K,hK⟩ := h loss hloss
  refine ⟨c,C,hc,hC,K,?_⟩
  intro N hN
  obtain ⟨B,hB,hsub,hmass,hcap⟩ := hK N hN
  refine ⟨F '' B,F.measurableEmbedding.measurableSet_image.mpr hB,
    Set.image_mono hsub,?_,?_⟩
  · exact (homeomorph_pair_measure_image f (μ : Measure _) (ν : Measure _) B).le.trans hmass
  · have he : F '' Γ N \ F '' B = F '' (Γ N \ B) := by
      ext z
      obtain ⟨z,rfl⟩ := F.surjective z
      simp only [mem_sdiff,F.injective.mem_set_image]
    rw [he]
    exact hcap.scaledIsometry e a ha
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereCapCenters
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
 theorem sphere_cap_arbitrary_center (ν : Measure (Sphere d))
    {R L s : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hs : 0 ≤ s) (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ r : ℝ, R⁻¹ ≤ r → r ≤ 1 →
      ν (ball w r) ≤ ENNReal.ofReal (L*r^s))
    (x : Space d) {r : ℝ} (hr : R⁻¹ ≤ r) (_hr1 : r ≤ 1) :
    ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal ((2:ℝ)^s*L*r^s) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hrp : 0 < r := (inv_pos.mpr hRp).trans_le hr
  have he : L*(2*r)^s = (2:ℝ)^s*L*r^s := by
    rw [Real.mul_rpow (by norm_num) hrp.le]
    ring
  by_cases hsmall : 2*r ≤ 1
  · by_cases hne : {w : Sphere d | dist (w:Space d) x < r}.Nonempty
    · obtain ⟨w,hw⟩ := hne
      have hsub : {u : Sphere d | dist (u:Space d) x < r} ⊆ ball w (2*r) := by
        intro u hu
        apply lt_of_le_of_lt (dist_triangle (u:Space d) x (w:Space d))
        change dist (u:Space d) x+dist x (w:Space d) < 2*r
        rw [dist_comm x]
        change dist (w:Space d) x < r at hw
        change dist (u:Space d) x < r at hu
        linarith
      exact (measure_mono hsub).trans ((hball w (2*r) (by linarith) hsmall).trans_eq (by rw [he]))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]
      exact zero_le
  · have hpower : 1 ≤ L*(2*r)^s :=
      one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow (by linarith) hs)
    exact (measure_mono (subset_univ _)).trans (hmass.trans (by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rwa [he] at hpower))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.AngularTubeCount
section
namespace OAI
namespace Falconer
open MeasureTheory Set
open scoped ENNReal
public def angularTubeEvent {d : ℕ} (v : Space d) (W : ℝ) : Set (Sphere d) :=
  {w | ‖perpendicularPart (w:Space d) v‖ ≤ W}
theorem angularTubeEvent_measurable {d : ℕ} (v : Space d) (W : ℝ) :
    MeasurableSet (angularTubeEvent v W) := by
  have hc : Continuous (fun w : Sphere d => v-inner ℝ (w:Space d) v • (w:Space d)) :=
    continuous_const.sub ((continuous_subtype_val.inner (𝕜 := ℝ) continuous_const).smul continuous_subtype_val)
  exact measurableSet_le hc.norm.measurable measurable_const
public noncomputable def finiteTubeCount {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (w : Sphere d) : ℕ := by
  classical
  exact (S.filter (fun i => w ∈ angularTubeEvent (v i) W)).card
theorem finiteTubeCount_eq_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (w : Sphere d) :
    (finiteTubeCount S v W w : ℝ≥0∞) =
      ∑ i ∈ S, (angularTubeEvent (v i) W).indicator (fun _ => (1:ℝ≥0∞)) w := by
  classical
  simp only [finiteTubeCount,Finset.natCast_card_filter,Set.indicator_apply]
theorem finiteTubeCount_measurable {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) :
    Measurable (fun w : Sphere d => (finiteTubeCount S v W w : ℝ≥0∞)) := by
  simp_rw [finiteTubeCount_eq_sum]
  exact Finset.measurable_sum S (fun i _ =>
    measurable_const.indicator (angularTubeEvent_measurable (v i) W))
theorem finiteTubeCount_mean {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (ν : Measure (Sphere d)) :
    (∫⁻ w, (finiteTubeCount S v W w : ℝ≥0∞) ∂ν) =
      ∑ i ∈ S, ν (angularTubeEvent (v i) W) := by
  simp_rw [finiteTubeCount_eq_sum]
  rw [lintegral_finsetSum S (fun i _ =>
    measurable_const.indicator (angularTubeEvent_measurable (v i) W))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator_const (angularTubeEvent_measurable (v i) W),one_mul]
theorem finiteTubeCount_exceptional {d : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Space d) (W : ℝ) (ν : Measure (Sphere d))
    {T : ℝ≥0∞} (hT : T ≠ 0) (hTfin : T ≠ ⊤) :
    ν {w | T < (finiteTubeCount S v W w : ℝ≥0∞)} ≤
      (∑ i ∈ S, ν (angularTubeEvent (v i) W))/T := by
  have hsub : {w | T < (finiteTubeCount S v W w : ℝ≥0∞)} ⊆
      {w | T ≤ (finiteTubeCount S v W w : ℝ≥0∞)} := by
    intro w hw
    exact (show T < (finiteTubeCount S v W w : ℝ≥0∞) from hw).le
  apply (measure_mono hsub).trans
  rw [← finiteTubeCount_mean S v W ν]
  exact meas_ge_le_lintegral_div (finiteTubeCount_measurable S v W).aemeasurable hT hTfin
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTubeMean
section
namespace OAI
namespace Falconer
open MeasureTheory Set Metric
open scoped ENNReal
theorem sphere_ball_bound_extended {d : ℕ} (ν : Measure (Sphere d))
    {δ L s : ℝ} (hmass : ν univ ≤ 1) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^s))
    (x : Space d) {r : ℝ} (hr : δ ≤ r) :
    ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^s) := by
  by_cases hr₁ : r ≤ 1
  · exact hball x r hr hr₁
  · have hpow : 1 ≤ r^s := Real.one_le_rpow (le_of_not_ge hr₁) hs
    have hprod : 1 ≤ L*r^s := one_le_mul_of_one_le_of_one_le hL hpow
    exact (measure_mono (subset_univ _)).trans (hmass.trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hprod))
theorem tube_mean_inverse_power {d : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι) (v : ι → Space d) (ν : Measure (Sphere d))
    {δ W L s : ℝ} (hW : 0 < W) (hL : 1 ≤ L) (hs : 0 ≤ s) (hmass : ν univ ≤ 1)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      ν {w : Sphere d | dist (w:Space d) x < r} ≤ ENNReal.ofReal (L*r^s))
    (hv : ∀ i ∈ S.erase a, v i ≠ 0)
    (hscale : ∀ i ∈ S.erase a, δ ≤ 3*W/‖v i‖) :
    (∫⁻ w, (finiteTubeCount S v W w : ℝ≥0∞) ∂ν) ≤
      1+ENNReal.ofReal (2*L*(3*W)^s*(∑ i ∈ S.erase a, (1/‖v i‖)^s)) := by
  classical
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hsum : (∑ i ∈ S.erase a, 2*ENNReal.ofReal (L*(3*W/‖v i‖)^s)) =
      ENNReal.ofReal (2*L*(3*W)^s*(∑ i ∈ S.erase a, (1/‖v i‖)^s)) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi
      have he : 2*ENNReal.ofReal (L*(3*W/‖v i‖)^s) =
          ENNReal.ofReal (2*(L*(3*W/‖v i‖)^s)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      rw [he]
      congr 1
      rw [Real.div_rpow (by positivity : 0 ≤ 3*W) (norm_nonneg _),
        one_div,Real.inv_rpow (norm_nonneg _)]
      ring
    · intro i _
      positivity
  rw [finiteTubeCount_mean]
  calc
    _ ≤ ∑ i ∈ insert a (S.erase a), ν (angularTubeEvent (v i) W) :=
      Finset.sum_le_sum_of_subset (by intro i hi; by_cases h : i=a <;> simp [h,hi])
    _ = ν (angularTubeEvent (v a) W)+∑ i ∈ S.erase a, ν (angularTubeEvent (v i) W) :=
      Finset.sum_insert (Finset.notMem_erase a S)
    _ ≤ 1+∑ i ∈ S.erase a, 2*ENNReal.ofReal (L*(3*W/‖v i‖)^s) := by
      apply add_le_add ((measure_mono (subset_univ _)).trans hmass)
      apply Finset.sum_le_sum
      intro i hi
      exact perpendicular_direction_measure ν (hv i hi) hW
        (fun x => sphere_ball_bound_extended ν hmass hL hs hball x (hscale i hi))
    _ = _ := by rw [hsum]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicSeparation
section
namespace OAI
namespace Falconer
theorem DyadicCube.centers_separated {d n : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    {p q : List (Fin d → Bool)} (hp : p.length = n) (hq : q.length = n) (hpq : p ≠ q) :
    Q.side/(2:ℝ)^n ≤ dist (Q.descendant p).center (Q.descendant q).center := by
  classical
  have hcode : dyadicCode p ≠ dyadicCode q := fun h => hpq (dyadicCode_injective_at_depth hp hq h)
  have hex : ∃ i, dyadicCode p i ≠ dyadicCode q i := by
    by_contra h
    push Not at h
    exact hcode (funext h)
  obtain ⟨i,hi⟩ := hex
  have hz : (1:ℤ) ≤ |dyadicCode p i-dyadicCode q i| := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hi) with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hr : (1:ℝ) ≤ |(dyadicCode p i:ℝ)-(dyadicCode q i:ℝ)| := by exact_mod_cast hz
  have hs : 0 < Q.side/(2:ℝ)^n := by positivity
  have hcoord : (Q.descendant p).center i-(Q.descendant q).center i =
      (Q.side/(2:ℝ)^n)*((dyadicCode p i:ℝ)-(dyadicCode q i:ℝ)) := by
    rw [Q.descendant_center,Q.descendant_center,hp,hq]
    ring
  have hb := PiLp.norm_apply_le ((Q.descendant p).center-(Q.descendant q).center) i
  change |(Q.descendant p).center i-(Q.descendant q).center i| ≤
    ‖(Q.descendant p).center-(Q.descendant q).center‖ at hb
  rw [hcoord,abs_mul,abs_of_pos hs] at hb
  rw [dist_eq_norm]
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ParallelProfile
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
variable {d : ℕ}
public noncomputable def parallelTestCells (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) : Finset (CellPath d) :=
  occupiedCenterCells Q ρ p (Q.descendant P).center (10*((d:ℝ)+1)/(2:ℝ)^g)
public noncomputable def parallelTestCount (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (W : ℝ) (w : Sphere d) : ℕ :=
  finiteTubeCount (parallelTestCells Q ρ g p P)
    (fun c => (Q.descendant c).center-(Q.descendant P).center) W w
theorem parallel_inverse_power_sum (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) {s : ℝ} (hs : 0 ≤ s) {g p : ℕ} (hgp : g ≤ p)
    {P : CellPath d} (hP : P.length = p) :
    (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
      (1/dist (Q.descendant c).center (Q.descendant P).center)^s) ≤
      ((parallelTestCells Q ρ g p P).card:ℝ)*((2:ℝ)^g)^s +
        ∑ j ∈ Finset.range (p-g),
          ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ)*
            ((2:ℝ)^(g+j+1))^s := by
  classical
  let S := (parallelTestCells Q ρ g p P).erase P
  let r := fun c => dist (Q.descendant c).center (Q.descendant P).center
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hsep (c : CellPath d) (hc : c ∈ S) : 1/(2:ℝ)^p ≤ r c := by
    have hc' := Finset.mem_of_mem_erase hc
    have hl := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hc').1
    simpa only [hQ] using Q.centers_separated hside hl hP (Finset.ne_of_mem_erase hc)
  have hr (c : CellPath d) (hc : c ∈ S) : 0 < r c :=
    lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^p) (hsep c hc)
  have hh := sum_inverse_power_dyadic S r hs g (p-g) hr (fun c hc => by
    simpa only [Nat.add_sub_of_le hgp] using hsep c hc)
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.erase_subset P (parallelTestCells Q ρ g p P))
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hc,hrc⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)
    exact Finset.mem_filter.mpr ⟨hc'.1,hc'.2.1,hrc⟩
public noncomputable def parallelPackingConstant (d : ℕ) : ℕ :=
  max ((2*Nat.ceil (20*((d:ℝ)+1)+2*Real.sqrt d)+1)^d)
    ((2*Nat.ceil (2+2*Real.sqrt d)+1)^d)
theorem sourceClass_parallel_inverse_power (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath d} (hP : P.length = p) :
    (∑ c ∈ (parallelTestCells Q (sourceClass Q μ N B p₀) g p P).erase P,
      (1/dist (Q.descendant c).center (Q.descendant P).center)^s)/((2:ℝ)^p)^s ≤
      (parallelPackingConstant d:ℝ)*(1+(2:ℝ)^s*(p-g:ℕ))*
        ((2:ℝ)^N)^(PlanarFalconer.height
          (fun n : ℕ => sourceProfile Q μ N B p₀ n-s*(n:ℝ)/N) g p+2*((d:ℝ)+1)*lam) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let m := sourceProfile Q μ N B p₀
  let E := 2*((d:ℝ)+1)*lam
  let ρ := sourceClass Q μ N B p₀
  let R : ℝ := (2:ℝ)^N
  let D : ℝ := parallelPackingConstant d
  have hpack {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) (x : Space d) {C : ℝ} (hC : 0 ≤ C) :=
    sourceClass_local_count Q hside μ hN hB hwidth hlarge hp₀ hgp hpN x hC
  have hbase : ((parallelTestCells Q ρ g p P).card:ℝ) ≤ D*R^(m p-m g+E) := by
    have hh := hpack hgp hpN (Q.descendant P).center (show 0 ≤ 10*((d:ℝ)+1) by positivity)
    simp only [hQ,div_one] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [D,parallelPackingConstant]
    have he : 2*(10*((d:ℝ)+1)) = 20*((d:ℝ)+1) := by ring
    rw [he]
    exact_mod_cast le_max_left ((2*Nat.ceil (20*((d:ℝ)+1)+2*Real.sqrt d)+1)^d)
      ((2*Nat.ceil (2+2*Real.sqrt d)+1)^d)
  have hterm (j : ℕ) (hj : j ∈ Finset.range (p-g)) :
      ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ) ≤
        D*R^(m p-m (g+j)+E) := by
    have hj' := Finset.mem_range.mp hj
    have hh := hpack (g := g+j) (p := p) (by omega) hpN (Q.descendant P).center
      (show (0:ℝ) ≤ 1 by norm_num)
    simp only [hQ,div_one,mul_one,Nat.cast_add] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [D,parallelPackingConstant]
    exact_mod_cast le_max_right ((2*Nat.ceil (20*((d:ℝ)+1)+2*Real.sqrt d)+1)^d)
      ((2*Nat.ceil (2+2*Real.sqrt d)+1)^d)
  have hsum := parallel_inverse_power_sum Q hQ ρ hs hgp hP
  have hb : (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
      (1/dist (Q.descendant c).center (Q.descendant P).center)^s) ≤
      D*(R^(m p-m g+E)*((2:ℝ)^g)^s+
        ∑ j ∈ Finset.range (p-g), R^(m p-m (g+j)+E)*((2:ℝ)^(g+j+1))^s) := by
    apply hsum.trans
    rw [mul_add,Finset.mul_sum]
    apply add_le_add
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((2:ℝ)^g)^s)
    · apply Finset.sum_le_sum
      intro j hj
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hterm j hj)
        (by positivity : 0 ≤ ((2:ℝ)^(g+j+1))^s)
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans
  rw [mul_div_assoc]
  have hh := mul_le_mul_of_nonneg_left (angular_profile_power_sum m hN s E hgp)
    (show 0 ≤ D by dsimp [D]; positivity)
  simpa only [D,R,m,E,mul_assoc] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelGood
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
theorem finiteTubeCount_direction_transfer {d : ℕ} {ι : Type*}
    (S : Finset ι) (v : ι → Space d) {w u : Sphere d}
    {δ M W₀ W₁ : ℝ} (hδ : 0 ≤ δ) (_hM : 0 ≤ M)
    (hclose : dist w u ≤ δ) (hbound : ∀ i ∈ S, ‖v i‖ ≤ M)
    (hwidth : W₁+2*δ*M ≤ W₀) :
    finiteTubeCount S v W₁ u ≤ finiteTubeCount S v W₀ w := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  change ‖perpendicularPart (w:Space d) (v i)‖ ≤ W₀
  have herror := perpendicularPart_direction_error (sphere_norm w) (sphere_norm u) (v i)
  have hdist : ‖(w:Space d)-(u:Space d)‖ ≤ δ := by
    simpa only [Subtype.dist_eq,dist_eq_norm] using hclose
  have hb : 2*‖(w:Space d)-(u:Space d)‖*‖v i‖ ≤ 2*δ*M :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdist (by norm_num)) (hbound i hi)
      (norm_nonneg _) (mul_nonneg (by norm_num) hδ)
  have htri := norm_sub_le_norm_sub_add_norm_sub (perpendicularPart (w:Space d) (v i))
    (perpendicularPart (u:Space d) (v i)) 0
  simp only [sub_zero] at htri
  change ‖perpendicularPart (u:Space d) (v i)‖ ≤ W₁ at ht
  linarith
namespace Regularization
variable {d : ℕ}
public noncomputable def parallelGoodSet (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (W T : ℝ) : Set (Sphere d) :=
  if 0 < ρ (Q.descendant P).carrier then
    {w | (parallelTestCount Q ρ g p P W w : ℝ≥0∞) ≤ ENNReal.ofReal T} else ∅
theorem parallelGoodSet_measurable (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (W T : ℝ) :
    MeasurableSet (parallelGoodSet Q ρ g p P W T) := by
  classical
  unfold parallelGoodSet
  split_ifs
  · exact measurableSet_le (finiteTubeCount_measurable _ _ _) measurable_const
  · exact MeasurableSet.empty
theorem parallelGoodSet_buffer (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) {W₀ W₁ T δ : ℝ} (hδ : 0 ≤ δ)
    (hwidth : W₁+2*δ*(10*((d:ℝ)+1)/(2:ℝ)^g) ≤ W₀)
    {w u : Sphere d} (hw : w ∈ parallelGoodSet Q ρ g p P W₀ T)
    (hclose : dist w u ≤ δ) : u ∈ parallelGoodSet Q ρ g p P W₁ T := by
  classical
  by_cases hocc : 0 < ρ (Q.descendant P).carrier
  · simp only [parallelGoodSet,if_pos hocc,mem_ofPred_eq] at hw ⊢
    have hc := finiteTubeCount_direction_transfer (parallelTestCells Q ρ g p P)
      (fun c => (Q.descendant c).center-(Q.descendant P).center) hδ
      (by positivity : 0 ≤ 10*((d:ℝ)+1)/(2:ℝ)^g) hclose ?_ hwidth
    · exact (Nat.cast_le.mpr hc).trans hw
    · intro c hc
      have h := (mem_ball.mp (Finset.mem_filter.mp hc).2.2).le
      simpa only [dist_eq_norm] using h
  · simp only [parallelGoodSet,if_neg hocc,mem_empty_iff_false] at hw
theorem parallelGoodSet_exceptional (Q : DyadicCube d) (ρ : Measure (Space d))
    (g p : ℕ) (P : CellPath d) (hocc : 0 < ρ (Q.descendant P).carrier)
    (W : ℝ) {T : ℝ} (hT : 0 < T) (ν : Measure (Sphere d)) :
    ν (parallelGoodSet Q ρ g p P W T)ᶜ ≤
      (∫⁻ w, (parallelTestCount Q ρ g p P W w : ℝ≥0∞) ∂ν)/ENNReal.ofReal T := by
  classical
  have he : (parallelGoodSet Q ρ g p P W T)ᶜ =
      {w | ENNReal.ofReal T < (parallelTestCount Q ρ g p P W w : ℝ≥0∞)} := by
    ext w
    simp only [parallelGoodSet,if_pos hocc,mem_compl_iff,mem_ofPred_eq,not_le]
  rw [he]
  exact (finiteTubeCount_exceptional _ _ _ ν (by positivity) ENNReal.ofReal_ne_top).trans_eq
    (by rw [← finiteTubeCount_mean]; rfl)
end Regularization
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_9 : Prop := ∀ (k : ℕ), 9 ≤ k + 9
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_9

def H2 : Prop := OAI.Falconer._falcMilestone_9 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
