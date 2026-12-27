import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "A smooth three-torus diffeomorphism with simple
Lebesgue spectrum" (2026), repo https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, path lean/OAI/Dynamics/ThreeTorus,
license Apache-2.0.
Statement wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum credited to
@biondadave; reduction R1 also adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6.
This closed atomic reduction tree packages the 35-module (1.66 MB) formal proof of
`exists_physical_basis` together with a direct bridge to `R1.H1` into 4 reductions and 5 leaf
proofs (each <= 420 KB).
-/


-- === MOD: OAI.Dynamics.ThreeTorus.PacketStates ===
section

namespace OAI

/-! Closed finite packet states, canonical densities, residue reindexing, anchors, reflection, clipping, and state tracking. -/

section

/-! Concrete finite-packet input data and the support bookkeeping used by
iteration. Field regularity is inherited from literal amplitudes. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

public def core (i : ι) : Set ℝ := tsupport (F.A₀ i 0)

lemma core_subset (i : ι) : F.core i ⊆ Icc F.l F.u :=
  closure_minimal ((F.support_lift i 0).trans Ioc_subset_Icc_self) isClosed_Icc

lemma core_compact (i : ι) : IsCompact (F.core i) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (F.core_subset i)

lemma support_subset_core (hmod : F.SpareIndependent) (i : ι) (a : UnitAddCircle) :
    support (F.A₀ i a) ⊆ F.core i := by
  intro x hx
  apply subset_tsupport _
  intro hz
  apply hx
  apply norm_eq_zero.mp
  rw [hmod.1 i a x,hz,norm_zero]

lemma amplitude_bound [Finite ι] : ∃ B : ℝ, 0 ≤ B ∧ ∀ i p, ‖F.A i p‖^2 ≤ B := by
  classical
  have hb i := (isCompact_range ((F.continuous_amplitude i).norm.pow 2)).isBounded.exists_norm_le
  choose B hB using hb
  obtain ⟨C,hC⟩ := (Set.finite_range B).isCompact.isBounded.exists_norm_le
  refine ⟨max C 0,le_max_right _ _,fun i p => ?_⟩
  have h₁ := hB i _ (mem_range_self p)
  have h₂ := hC _ (mem_range_self i)
  exact (le_abs_self _).trans (h₁.trans ((le_abs_self _).trans (h₂.trans (le_max_left _ _))))

/-- Adding an integral carrier changes no temporal eigenfrequency modulo one. -/
public def carrier (c : ℤ) : PassagePackets ι := { F with
  V := fun x => (c:ℝ)+F.V x
  periodic := fun x => by dsimp; rw [F.periodic x]
  smooth_speed := contDiff_const.add F.smooth_speed
  positive_deriv := fun x hx => by
    simpa only [deriv_const_add] using F.positive_deriv x hx }

lemma carrier_spare (c : ℤ) (hmod : F.SpareIndependent) :
    (F.carrier c).SpareIndependent := hmod

lemma carrier_circle (c : ℤ) (x : ℝ) :
    ((F.carrier c).V x:UnitAddCircle) = (F.V x:UnitAddCircle) := by
  change (((c:ℝ)+F.V x:ℝ):UnitAddCircle) = _
  rw [AddCircle.coe_add]
  have hc : ((c:ℝ):UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨c,by simp⟩
  rw [hc,zero_add]

/-- Scalar cutoffs with arbitrarily small support tracking error exist for
EVERY sufficiently large carrier.  Choosing the carrier is therefore still
compatible with the signal-law and normalized-index error bounds. -/
theorem tracked_cutoffs [Finite ι] (hi : Injective F.m)
    (hmod : F.SpareIndependent) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c : ℕ in atTop, 0 < c ∧ ∃ χ : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        (∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i, |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < η) ∧
        ∀ (C : Set ℝ) a s, stationaryWeight C
          (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s = 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  have hv : Continuous F.periodic.lift := by
    apply Continuous.quotient_lift
    exact F.smooth_speed.continuous
  filter_upwards [eventually_integral_speed_separation F.m F.periodic.lift F.nonzero hv] with c hc
  have hzero i : 0 ∉ (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i := by
    rintro ⟨x,_hx,he⟩
    exact hc.2.1 i (x:UnitAddCircle) he
  have hsep : Pairwise (fun i j => Disjoint
      ((fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i)
      ((fun x => (F.m j:ℝ)*((c:ℝ)+F.V x)) '' F.core j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro s ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (hi (hc.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  obtain ⟨χ,hχ,hd⟩ := tracked_frequency_cutoffs F.m (fun x => (c:ℝ)+F.V x) F.core
    (continuous_const.add F.smooth_speed.continuous) F.core_compact hzero hsep hη
  exact ⟨hc.1,χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,
    (hχ i).2.2.2.1,(hχ i).2.2.2.2.2.1,fun C a s =>
      (hχ i).2.2.2.2.2.2 C (F.A₀ i a) (F.support_subset_core hmod i a) s⟩,hd⟩

end PassagePackets
end ThreeTorus
end
end

section

/-! Canonical smooth density of a literal passage-state packet.  These are
computed from the actual amplitude and speed; no spectral property is a field. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma continuous_density_unique {p q : UnitAddCircle → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z)
    (he : AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (p z)) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (q z))) : p = q := by
  apply (Continuous.ae_eq_iff_eq AddCircle.haarAddCircle hp hq).mp
  have hh := (withDensity_eq_iff_of_sigmaFinite
    hp.measurable.ennreal_ofReal.aemeasurable hq.measurable.ennreal_ofReal.aemeasurable).mp he
  filter_upwards [hh] with z hz
  have hh := congrArg ENNReal.toReal hz
  simpa only [ENNReal.toReal_ofReal (hp0 z), ENNReal.toReal_ofReal (hq0 z)] using hh

lemma fold_density_nonzero {q : ℝ → ℝ} {z : UnitAddCircle}
    (hz : foldCircleDensity q z ≠ 0) : ∃ s : ℝ, (s:UnitAddCircle) = z ∧ q s ≠ 0 := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  rw [foldCircleDensity_coe_all] at hz
  have hk : ∃ k : ℤ, q (x+k) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hz (by simp only [hh,tsum_zero])
  obtain ⟨k,hk⟩ := hk
  refine ⟨x+k,?_,hk⟩
  rw [AddCircle.coe_add]
  have he : ((k:ℝ):UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨k,by simp⟩
  rw [he,add_zero]

lemma foldCircleDensity_finsetSum_eq {ι : Type*} (S : Finset ι) (q : ι → ℝ → ℝ)
    (hq : ∀ i ∈ S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (q i))
    (hc : ∀ i ∈ S, HasCompactSupport (q i)) :
    foldCircleDensity (fun x => ∑ i ∈ S, q i x) =
      fun z => ∑ i ∈ S, foldCircleDensity (q i) z := by
  have hqS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∑ i ∈ S, q i x) := ContDiff.sum hq
  have hcS : HasCompactSupport (fun x => ∑ i ∈ S, q i x) := by
    exact (congrArg HasCompactSupport (funext fun point => Finset.sum_apply point _ _)).mp (HasCompactSupport.finset_sum hc)
  apply (Continuous.ae_eq_iff_eq AddCircle.haarAddCircle
    (continuous_of_continuous_lift (foldCircleDensity_smooth_lift hqS hcS).continuous)
    (continuous_finsetSum _ (fun i hi => continuous_of_continuous_lift
      (foldCircleDensity_smooth_lift (hq i hi) (hc i hi)).continuous))).mp
  exact foldCircleDensity_finsetSum_ae S q
    (fun i hi => (hq i hi).continuous.measurable)
    (fun i hi => (hq i hi).continuous.integrable_of_hasCompactSupport (hc i hi))

namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

public def weight (i : ι) : ℝ → ℝ :=
  stationaryWeight (Icc (F.l-F.R) (F.u+F.R)) (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i 0)

public def density (i : ι) : UnitAddCircle → ℝ := foldCircleDensity (F.weight i)

lemma weight_nonneg (i : ι) (s : ℝ) : 0 ≤ F.weight i s :=
  branchDensity_nonneg (fun _ => sq_nonneg _) s

lemma density_nonneg (i : ι) (z : UnitAddCircle) : 0 ≤ F.density i z :=
  foldCircleDensity_nonneg (F.weight_nonneg i) z

lemma smooth_zero_lift (i : ι) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F.A₀ i 0) := by
  simpa only [Function.comp_def, AddCircle.coe_zero] using
    (F.smooth_lift i).comp (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => (x,(0:ℝ))) from contDiff_id.prodMk contDiff_const)

lemma weight_regular (i : ι) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F.weight i) ∧ HasCompactSupport (F.weight i) := by
  let q := fun x => ‖F.A₀ i 0 x‖^2
  have hqs : tsupport q ⊆ F.core i := by
    apply closure_mono
    intro x hx hz
    exact hx (by simp [q,hz])
  have hqc : HasCompactSupport q := (F.core_compact i).of_isClosed_subset isClosed_closure hqs
  have hs : tsupport q ⊆ Ioo (F.l-F.R) (F.u+F.R) := by
    intro x hx
    have hh := F.core_subset i (hqs hx)
    constructor <;> linarith [F.Rpos,hh.1,hh.2]
  have has : support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) := by
    intro x hx
    have hh := F.support_lift i 0 hx
    constructor <;> linarith [F.Rpos,hh.1,hh.2]
  have hb := scaled_speed_good_branch (F.nonzero i) F.Rpos F.smooth_speed F.positive_deriv
  have he := stationaryWeight_change_branch Ioo_subset_Icc_self hb.1 has
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (stationaryWeight _ _ _) ∧ HasCompactSupport (stationaryWeight _ _ _)
  rw [he]
  exact ⟨branchDensity_smooth (contDiff_const.mul F.smooth_speed) isOpen_Ioo
    (hb.1.mono Ioo_subset_Icc_self) hb.2 ((F.smooth_zero_lift i).norm_sq (𝕜 := ℂ)) hqc hs,
    branchDensity_compact (continuous_const.mul F.smooth_speed.continuous) hqc⟩

lemma density_smooth (i : ι) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : ℝ => F.density i (x:UnitAddCircle)) :=
  foldCircleDensity_smooth_lift (F.weight_regular i).1 (F.weight_regular i).2

lemma density_continuous (i : ι) : Continuous (F.density i) :=
  continuous_of_continuous_lift (F.density_smooth i).continuous

lemma speed_continuous : Continuous F.periodic.lift := by
  apply Continuous.quotient_lift
  exact F.smooth_speed.continuous

/-- The canonical density is the spectral measure of the actual angular packet. -/
theorem density_spectral (hmod : F.SpareIndependent) (i : ι) :
    packetSpectralMeasure (fun u => (F.periodic.lift u:UnitAddCircle)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (F.density i z)) := by
  have hb := scaled_speed_good_branch (F.nonzero i) F.Rpos F.smooth_speed F.positive_deriv
  have hs : support (F.A₀ i 0) ⊆ Ioo (F.l-F.R) (F.u+F.R) := by
    intro x hx
    have hh := F.support_lift i 0 hx
    constructor <;> linarith [F.Rpos,hh.1,hh.2]
  have he := oldPacket_spectralDensity_of_modulus (m := F.m i) (c := 0) (v := F.periodic.lift)
    (F.continuous_amplitude i) (F.smooth_zero_lift i).continuous (hmod.2 i)
    (F.lift_matches i 0) ((F.support_lift i 0).trans (by
      intro x hx; exact ⟨lt_of_le_of_lt F.lo hx.1, hx.2.trans F.uo⟩)) hs
    F.speed_continuous.measurable F.smooth_speed (fun _ _ => rfl)
    isOpen_Ioo Ioo_subset_Icc_self hb.1 hb.2
  simpa only [Int.cast_zero,sub_zero,density,weight] using he

lemma density_marginal (hmod : F.SpareIndependent) (i : ι) :
    foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
      (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂AddCircle.haarAddCircle) = F.density i := by
  congr 1
  funext s
  simp [stationaryWeight_modulus_independent (hmod.1 i),weight]

lemma density_carrier (hmod : F.SpareIndependent) (c : ℤ) (i : ι) :
    (F.carrier c).density i = F.density i := by
  apply continuous_density_unique ((F.carrier c).density_continuous i) (F.density_continuous i)
    ((F.carrier c).density_nonneg i) (F.density_nonneg i)
  rw [← (F.carrier c).density_spectral (F.carrier_spare c hmod) i,← F.density_spectral hmod i]
  congr 1
  funext z
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  exact F.carrier_circle c x

/-- A nonzero density value is realized on the true old amplitude support,
not merely in the convex hull of its frequency range. -/
lemma density_support (i : ι) {z : UnitAddCircle} (hz : F.density i z ≠ 0) :
    ∃ x ∈ support (F.A₀ i 0), ((F.m i:ℝ)*F.V x:UnitAddCircle) = z := by
  obtain ⟨s,hs,hq⟩ := fold_density_nonzero hz
  have hy : s ∈ (fun x => (F.m i:ℝ)*F.V x) '' Icc (F.l-F.R) (F.u+F.R) := by
    by_contra hh
    exact hq (by simp [weight,stationaryWeight,branchDensity,hh])
  let x := invFunOn (fun x => (F.m i:ℝ)*F.V x) (Icc (F.l-F.R) (F.u+F.R)) s
  have hx := invFunOn_pos hy
  refine ⟨x,?_,?_⟩
  · intro hz
    change F.A₀ i 0 (invFunOn (fun x => (F.m i:ℝ)*F.V x)
      (Icc (F.l-F.R) (F.u+F.R)) s) = 0 at hz
    exact hq (by simp [weight,stationaryWeight,branchDensity,hy,hz])
  · exact (congrArg (fun t : ℝ => (t:UnitAddCircle)) hx.2).trans hs

end PassagePackets
end ThreeTorus
end
end

section

/-! Exact identification of the canonical density of an iterated packet state
with the literal finite density already controlled by the passage estimates. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma exactRetainedPacketDensity_nonneg (I : Set ℝ) (J : ℝ → ℝ) (ψ : UnitAddCircle → ℝ)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ) (n : ℕ) (z : UnitAddCircle) :
    0 ≤ exactRetainedPacketDensity I J ψ χ m H A S n z := by
  apply foldCircleDensity_nonneg
  intro t
  apply Finset.sum_nonneg
  intro j _hj
  exact unfoldedModeDensity_nonneg
    (circleDensityLift_nonneg (retainedCircleWeight_nonneg ψ χ _ n j) 0) (Nat.cast_nonneg n) j t

lemma exactRetainedPacketDensity_singleton (I : Set ℝ) (J : ℝ → ℝ) (ψ : UnitAddCircle → ℝ)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (j : ℤ) (n : ℕ) :
    exactRetainedPacketDensity I J ψ χ m H A {j} n =
      foldCircleDensity (unfoldedModeDensity I J (invFunOn J I) (deriv J)
        (circleDensityLift 0 (retainedCircleWeight ψ χ
          (fun n j => exactPassageCoeff m (H n) A j) n j)) n j) := by
  simp only [exactRetainedPacketDensity,Finset.sum_singleton]

lemma exactRetainedPacketDensity_sum_singletons
    {I : Set ℝ} {J : ℝ → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {S : Finset ℤ} {n : ℕ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hc : HasCompactSupport ψ₀)
    (he : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = ψ₀ x)
    (hs : tsupport ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ : CylinderSmooth χ.uncurry)
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (hn : 0 < n) (hS : ∀ j ∈ S, j ≠ 0) :
    exactRetainedPacketDensity I J ψ χ m H A S n =
      fun z => ∑ j ∈ S, exactRetainedPacketDensity I J ψ χ m H A {j} n z := by
  unfold exactRetainedPacketDensity
  simp only [Finset.sum_singleton]
  simp_rw [retainedWeight_lift_eq χ m H A n _ he (hs.trans inter_subset_left)]
  apply foldCircleDensity_finsetSum_eq
  · intro j _hj
    exact unfoldedModeDensity_smooth hJ hIo hinj hd
      (realRetainedWeight_smooth hψ hχ hHl hH hA n j)
      (realRetainedWeight_compact hc χ m H A n j)
      ((realRetainedWeight_support ψ₀ χ m H A n j).trans (hs.trans inter_subset_right)) n j
  · intro j hj
    exact unfoldedModeDensity_compact hJ.continuous
      (realRetainedWeight_compact hc χ m H A n j)
      (by exact_mod_cast hn.ne') (by exact_mod_cast hS j hj)

lemma exactRetainedPacketDensity_filtered_singletons
    {I : Set ℝ} {J : ℝ → ℝ} {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ}
    {χ : ℝ → UnitAddCircle → ℝ} {m : ℤ}
    {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ} {S : Finset ℤ} {n : ℕ}
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J) (hIo : IsOpen I)
    (hinj : InjOn J I) (hd : ∀ x ∈ I, deriv J x ≠ 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀) (hc : HasCompactSupport ψ₀)
    (he : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = ψ₀ x)
    (hs : tsupport ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχ : CylinderSmooth χ.uncurry)
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (hn : 0 < n) (hS : ∀ j ∈ S, j ≠ 0) (E : ℤ → Prop) [DecidablePred E] :
    exactRetainedPacketDensity I J ψ χ m H A (S.filter E) n =
      fun z => ∑ j : ↥S, if E j.val then
        exactRetainedPacketDensity I J ψ χ m H A {j.val} n z else 0 := by
  rw [exactRetainedPacketDensity_sum_singletons hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (fun j hj => hS j (Finset.mem_filter.mp hj).1)]
  funext z
  rw [Finset.sum_filter]
  exact (Finset.sum_coe_sort S (fun j => if E j then
    exactRetainedPacketDensity I J ψ χ m H A {j} n z else 0)).symm

/-- Pointwise, not just a.e., identity of a literal output packet's canonical
density. The hypotheses below are only smooth lifts and the displayed literal
coefficient/speed identities; no new spectral law is assumed. -/
theorem literal_packet_canonical_density {ι : Type*} (F : PassagePackets ι)
    (hmod : F.SpareIndependent) (i : ι)
    {I : Set ℝ} {J : UnitAddCircle → ℝ} {J₀ : ℝ → ℝ}
    {ψ : UnitAddCircle → ℝ} {ψ₀ : ℝ → ℝ} {χ : ℝ → UnitAddCircle → ℝ}
    {m j : ℤ} {n : ℕ} {H : ℕ → UnitAddCircle → UnitAddCircle} {Hl : ℕ → ℝ → ℝ}
    {A : UnitAddCircle × UnitAddCircle → ℂ}
    (hm : F.m i = j) (hamp : F.A i = retainedAmplitude ψ χ m H A n j)
    (hspeed : ∀ a, (F.periodic.lift a:UnitAddCircle) = (((1+J a/n)/n:ℝ):UnitAddCircle))
    (hJc : Continuous J) (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J₀)
    (hJe : ∀ x ∈ I, J (x:UnitAddCircle) = J₀ x)
    (hIo : IsOpen I) (hinj : InjOn J₀ I) (hd : ∀ x ∈ I, deriv J₀ x ≠ 0)
    (hψc : Continuous ψ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₀)
    (hc : HasCompactSupport ψ₀)
    (he : ∀ x ∈ Ioc (0:ℝ) (0+1), ψ (x:UnitAddCircle) = ψ₀ x)
    (hs : tsupport ψ₀ ⊆ Ioc (0:ℝ) (0+1) ∩ I)
    (hχc : Continuous χ.uncurry) (hχ : CylinderSmooth χ.uncurry)
    (hHc : ∀ n, Continuous (H n))
    (hHl : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n))
    (hH : ∀ n (t : ℝ), H n (t:UnitAddCircle) = (Hl n t:UnitAddCircle))
    (hAc : Continuous A)
    (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A (p.1,p.2)))
    (hn : 0 < n) :
    F.density i = exactRetainedPacketDensity I J₀ ψ χ m H A {j} n := by
  have hj : j ≠ 0 := hm ▸ F.nonzero i
  have hps := exactRetainedPacketDensity_smooth_lift (m := m) hJ hIo hinj hd hψ hc he hs hχ hHl hH hA hn
    (S := {j}) (fun k hk => by simpa only [Finset.mem_singleton.mp hk] using hj)
  apply continuous_density_unique (F.density_continuous i)
    (continuous_of_continuous_lift hps.continuous) (F.density_nonneg i)
    (exactRetainedPacketDensity_nonneg I J₀ ψ χ m H A {j} n)
  rw [← F.density_spectral hmod i,hm,hamp,show
    (fun a => (F.periodic.lift a:UnitAddCircle)) =
      (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)) from funext hspeed,
    exactRetainedPacketDensity_singleton]
  exact retainedAmplitude_spectralDensity hψc hχc hHc hAc
    (fun x hx hp => (hs (subset_tsupport ψ₀ (by rwa [he x hx] at hp))).2)
    hJc.measurable hJ hJe hIo hinj hd hn hj

end ThreeTorus
end
end

section

/-! The residue slices are slices of the actual retained angular list, not
independently fabricated Fourier arrays. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma sum_residue_rename {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (S T : Finset ℤ) (Q h : ℤ) (hQ : Q ≠ 0)
    (hS : ∀ k, k ∉ S → f (h+k*Q) = 0) (hT : ∀ j, j ∉ T → f j = 0) :
    ∑ k ∈ S, f (h+k*Q) = ∑ j ∈ T.filter (fun j => j % Q = h % Q), f j := by
  classical
  let a : ℤ → ℤ := fun k => h+k*Q
  have hai : Injective a := fun x y he => mul_right_cancel₀ hQ (add_left_cancel he)
  let F : ℤ → M := fun j => if j % Q = h % Q then f j else 0
  have hFa k : F (a k) = f (a k) := by simp [F,a,Int.add_mul_emod_self_right]
  have hSa j (hj : j ∉ S.image a) : F j = 0 := by
    dsimp only [F]
    split_ifs with he
    · let k := j/Q-h/Q
      have hk : a k = j := by
        dsimp [a,k]
        have hh := Int.emod_add_ediv_mul h Q
        have hj' := Int.emod_add_ediv_mul j Q
        rw [he] at hj'
        nlinarith
      have hkS : k ∉ S := fun hks => hj (hk ▸ Finset.mem_image.mpr ⟨k,hks,rfl⟩)
      rw [← hk]
      exact hS k hkS
    · rfl
  have hTF j (hj : j ∉ T) : F j = 0 := by simp [F,hT j hj]
  calc
    ∑ k ∈ S, f (a k) = ∑ k ∈ S, F (a k) := by simp_rw [hFa]
    _ = ∑ j ∈ S.image a, F j := (Finset.sum_image hai.injOn).symm
    _ = ∑ j ∈ T, F j := sum_eq_of_zero_off F (S.image a) T hSa hTF
    _ = _ := (Finset.sum_filter _ f).symm

lemma exactRetainedPacketDensity_residue_rename
    (I : Set ℝ) (J₀ : ℝ → ℝ) (ψ : UnitAddCircle → ℝ)
    (χ : ℝ → UnitAddCircle → ℝ) (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S T : Finset ℤ) (n : ℕ)
    (Q h : ℤ) (hQ : Q ≠ 0)
    (hS : ∀ k, k ∉ S → ∀ a, χ (((h+k*Q:ℤ):ℝ)/n) a = 0)
    (hT : ∀ j, j ∉ T → ∀ a, χ ((j:ℝ)/n) a = 0) :
    foldCircleDensity (fun t => ∑ k ∈ S,
      unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
        (circleDensityLift 0 (retainedCircleWeight ψ χ
          (fun n j => exactPassageCoeff m (H n) A j) n (h+k*Q)))
        n ((h+k*Q:ℤ):ℝ) t) =
      exactRetainedPacketDensity I J₀ ψ χ m H A (T.filter (fun j => j % Q = h % Q)) n := by
  unfold exactRetainedPacketDensity
  congr 1
  funext t
  apply sum_residue_rename
    (fun j : ℤ => unfoldedModeDensity I J₀ (invFunOn J₀ I) (deriv J₀)
      (circleDensityLift 0 (retainedCircleWeight ψ χ
        (fun n j => exactPassageCoeff m (H n) A j) n j)) n (j:ℝ) t) S T Q h hQ
  · intro k hk
    have hz := hS k hk
    simp only [Int.cast_add,Int.cast_mul] at hz
    simp [unfoldedModeDensity,scaledBranchKernel,branchDensity,
      circleDensityLift,retainedCircleWeight,hz]
  · intro j hj
    simp [unfoldedModeDensity,scaledBranchKernel,branchDensity,
      circleDensityLift,retainedCircleWeight,hT j hj]

end ThreeTorus
end
end

section

/-! Neutral refresh splits the literal next angular list, simultaneously for
all residues, with total error independent of the number of residue tests. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

lemma foldCircleDensity_const_mul (w : ℝ → ℝ) (c : ℝ) :
    foldCircleDensity (fun s => c*w s) = fun z => c*foldCircleDensity w z := by
  funext z
  induction z using Quotient.inductionOn with | h x =>
    simp only [foldCircleDensity_coe_all,tsum_mul_left]

theorem exact_neutral_residue_refresh
    {A : UnitAddCircle × UnitAddCircle → ℂ} {A₀ : UnitAddCircle → ℝ → ℂ}
    {Pr V : ℝ → ℝ} {m : ℤ} {Δ : ℕ → ℝ} {H : ℕ → UnitAddCircle → UnitAddCircle}
    {o l u R : ℝ}
    (hm : m ≠ 0)
    (hH : ∀ n (x : ℝ), H n (x : UnitAddCircle) = ((n:ℝ)*(Pr x+Δ n*x) : UnitAddCircle))
    (hA : ∀ a x, x ∈ Ioc o (o+1) → A ((x : UnitAddCircle),a) = A₀ a x)
    (hA₀ : ∀ a, ContDiff ℝ 2 (A₀ a)) (hAc : Continuous A₀.uncurry)
    (hAd : Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ p.1) p.2))
    (hAr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ a, support (A₀ a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pr)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (hPV : deriv Pr = V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : 0 ∉ (fun x => (m:ℝ)*V x) '' Icc l u)
    (hHc : ∀ n, Continuous (H n)) (hAcont : Continuous A) (hΔt : Tendsto Δ atTop (𝓝 0))
    {v : UnitAddCircle → ℝ} (hv : Measurable v) (hVe : ∀ x : ℝ, v (x:UnitAddCircle) = V x)
    {B : ℝ} (hB : 0 ≤ B) (hAb : ∀ p, ‖A p‖^2 ≤ B)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ℝ → UnitAddCircle → ℝ}
    (hχc : Continuous χ.uncurry) (hcχ : HasCompactSupport χ.uncurry) (hzχ : ∀ a, χ 0 a = 0)
    (hχ : ∀ s a, 0 ≤ χ s a ∧ χ s a ≤ 1)
    (hχW : ∀ s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s ≠ 0 → χ s a = 1)
    {Q : ℕ} (hQ : 0 < Q) :
    let pold := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
      (fun x => (m:ℝ)*V x) (A₀ a) s ∂AddCircle.haarAddCircle)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ β : ℝ,
      ∀ T : ℕ → Finset ℤ,
      (∀ n, 0 < n → ∀ j ∈ T n, j ≠ 0) →
      (∀ n, 0 < n → ∀ j ∉ T n, ∀ a, χ ((j:ℝ)/n) a = 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
        (∑ h : Fin Q, ∫ z,
          |exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal c L β)
            (neutralCircleCutoff c) χ m H A
            ((T n).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
            (Q:ℝ)⁻¹*pold z| ∂AddCircle.haarAddCircle) < C/L+4*δ*B+η := by
  classical
  dsimp only
  let ψ := neutralCircleCutoff c
  let W := fun s a => stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x) (A₀ a) s
  let pold := foldCircleDensity (fun s => ∫ a, W s a ∂AddCircle.haarAddCircle)
  let pcut := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
    (fun x => (m:ℝ)*V x) (fun x => (ψ a:ℂ)*A₀ a x) s ∂AddCircle.haarAddCircle)
  let F := stationaryCutoffLift (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
    (fun p : ℝ × ℝ => A₀ (p.2:UnitAddCircle) p.1) c.ψ
  have hψc := continuous_neutralCircleCutoff c
  have hψs : tsupport c.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
    intro x hx
    have hh := c.ψ_support hx
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
  have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), c.ψ x = ψ (x:UnitAddCircle) := by
    intro x hx
    exact (lawPsi_eq c hδ ⟨hx.1.le,by simpa using hx.2⟩).symm
  have hcut : (∫ z, |pcut z-pold z| ∂AddCircle.haarAddCircle) ≤ B*(4*δ) := by
    have hs₁ : ∀ a, support (A₀ a) ⊆ Ioc o (o+1) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨lt_of_le_of_lt hlo hh.1,hh.2.trans huo⟩
    have hs₂ : ∀ a, support (A₀ a) ⊆ Ioo (l-R) (u+R) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hb := oldStationaryMarginal_cutoff_l1 hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _ => hVe x) isOpen_Ioo Ioo_subset_Icc_self
      (scaled_speed_good_branch hm hR hV hdV).1 (scaled_speed_good_branch hm hR hV hdV).2
      hψc (neutralCircleCutoff_bounds c hδ) hB hAb
    exact hb.trans (mul_le_mul_of_nonneg_left (neutralCircleCutoff_error c hδ hδ') hB)
  have hmarg : (fun s => ∫ a, F (a,s)) = fun s => ∫ a,
      stationaryWeight (Icc (l-R) (u+R)) (fun x => (m:ℝ)*V x)
        (fun x => (ψ a:ℂ)*A₀ a x) s ∂AddCircle.haarAddCircle := by
    funext s
    exact stationaryCutoffLift_marginal heψ
      (fun x hx => (hψs (subset_tsupport c.ψ hx)).1) _ _ s
  have hsp (h : Fin Q) := exact_neutral_circle_spectral_estimate hm hH hA hA₀ hAc hAd hAr
    hsupp hlo huo hlu hR hPr hV hPV hdV h0 hHc hAcont hΔt isOpen_Ioo
    c.ψ_smooth c.ψ_compact hψs heψ hψc hχc hcχ hzχ
    (neutralCircleCutoff_bounds c hδ) hχ hχW hQ (h.val:ℤ)
  choose C hC hrest using hsp
  refine ⟨∑ h, C h,Finset.sum_nonneg (fun h _ => hC h),?_⟩
  intro L hL β T hTN hTZ η hη
  have hJs := neutralJitterReal_smooth c L β
  have hJc := continuous_neutralJitter c L β
  have heJ : ∀ a ∈ Ioo δ (1-δ), neutralJitterReal c L β a = L*a+β :=
    fun a ha => neutralJitterReal_affine c hδ L β ⟨ha.1.le,ha.2.le⟩
  have hJinj : InjOn (neutralJitterReal c L β) (Ioo δ (1-δ)) := by
    intro a ha b hb hab
    rw [heJ a ha,heJ b hb] at hab
    nlinarith
  have hJd : ∀ a ∈ Ioo δ (1-δ), deriv (neutralJitterReal c L β) a ≠ 0 := by
    intro a ha
    rw [neutralJitterReal_deriv c hδ L β ha]
    exact hL.ne'
  choose S hSN hST ht using fun h => hrest h L hL β (neutralJitterReal c L β)
    (neutralJitter c L β) heJ hJs hJc.measurable (fun x _ => neutralJitter_coe c L β x)
  have hpcuti : Integrable pcut AddCircle.haarAddCircle := by
    have hreg := exact_cutoff_weight_regular hm hR hV hdV hAr
      (fun a => (hsupp a).trans Ioc_subset_Icc_self) c.ψ_smooth c.ψ_compact h0
    have hi := compact_slice_integral_regular
      ((hreg.1.comp (contDiff_snd.prodMk contDiff_fst)).continuous)
      (hreg.2.1.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))
    dsimp only [pcut]
    rw [← hmarg]
    exact integrable_foldCircleDensity hi.1.measurable hi.2
  have hpoldi : Integrable pold AddCircle.haarAddCircle := by
    have hs₁ : ∀ a, support (A₀ a) ⊆ Ioc o (o+1) := fun a x hx =>
      ⟨lt_of_le_of_lt hlo (hsupp a hx).1,(hsupp a hx).2.trans huo⟩
    have hs₂ : ∀ a, support (A₀ a) ⊆ Ioo (l-R) (u+R) := by
      intro a x hx
      have hh := hsupp a hx
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    exact (oldStationaryMarginal_map hAcont hAc hA hs₁ hs₂ hv hV
      (fun x _ => hVe x) isOpen_Ioo Ioo_subset_Icc_self
      (scaled_speed_good_branch hm hR hV hdV).1 (scaled_speed_good_branch hm hR hV hdV).2).1
  have hQr : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have hQz : (Q:ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hqpos : 0 < (Q:ℝ)⁻¹ := inv_pos.mpr hQr
  have hsall := (Filter.eventually_all).mpr (fun h => ht h (η/Q) (div_pos hη hQr))
  filter_upwards [hsall,eventually_gt_atTop (0:ℕ)] with n hnsp hn
  have hp (h : Fin Q) := exactRetainedPacketDensity_integrable (m := m) hJs isOpen_Ioo hJinj hJd
    hψc hχc hHc hAcont hn
    (fun j (hj : j ∈ (T n).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) =>
      hTN n hn j (Finset.mem_filter.mp hj).1)
  have hps (h : Fin Q) :
      (∫ z, |exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal c L β)
        ψ χ m H A ((T n).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
        (Q:ℝ)⁻¹*pcut z| ∂AddCircle.haarAddCircle) < C h/L+η/Q := by
    have he := exactRetainedPacketDensity_residue_rename (Ioo δ (1-δ))
      (neutralJitterReal c L β) ψ χ m H A (S h n) (T n) n (Q:ℤ) (h.val:ℤ) hQz
      (hST h n hn) (hTZ n hn)
    have hh := hnsp h
    rw [he,foldCircleDensity_const_mul,hmarg] at hh
    exact hh
  have hcscale : (∫ z, |(Q:ℝ)⁻¹*pcut z-(Q:ℝ)⁻¹*pold z|
      ∂AddCircle.haarAddCircle) ≤ (Q:ℝ)⁻¹*(B*(4*δ)) := by
    simp_rw [← mul_sub,abs_mul,abs_of_pos hqpos]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcut hqpos.le
  have hfinal (h : Fin Q) :
      (∫ z, |exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal c L β)
        ψ χ m H A ((T n).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
        (Q:ℝ)⁻¹*pold z| ∂AddCircle.haarAddCircle) < C h/L+(4*δ*B+η)/Q := by
    have hh := integral_abs_sub_triangle (hp h)
      (hpcuti.const_mul (Q:ℝ)⁻¹) (hpoldi.const_mul (Q:ℝ)⁻¹)
    have hs := hps h
    calc
      _ ≤ _ := hh
      _ < C h/L+η/Q+(Q:ℝ)⁻¹*(B*(4*δ)) := add_lt_add_of_lt_of_le hs hcscale
      _ = _ := by ring
  calc
    _ < ∑ h : Fin Q, (C h/L+(4*δ*B+η)/Q) := by
      apply Finset.sum_lt_sum
      · exact fun h _ => (hfinal h).le
      · exact ⟨⟨0,hQ⟩,Finset.mem_univ _,hfinal ⟨0,hQ⟩⟩
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_div]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

end ThreeTorus
end
end

section

/-! The simultaneous neutral passage with an actual integer-rounded common
primitive. Its complete geometry and all spectral estimates are supplied by
one and the same sequence of smooth Haar-preserving maps. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators
namespace ThreeTorus

/-- The jitter, all packet lists and all cutoffs are fixed before the final
passage integer. No primitive, convergence, or spectral data are assumed. -/
theorem exists_simultaneous_neutral_residue_passage {ι : Type*} [Fintype ι]
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} {A₀ : ι → UnitAddCircle → ℝ → ℂ}
    {V : ℝ → ℝ} {m : ι → ℤ} {o l u R : ℝ}
    (hm : ∀ i, m i ≠ 0)
    (hA : ∀ i a x, x ∈ Ioc o (o+1) → A i ((x : UnitAddCircle),a) = A₀ i a x)
    (hA₀ : ∀ i a, ContDiff ℝ 2 (A₀ i a)) (hAc : ∀ i, Continuous (A₀ i).uncurry)
    (hAd : ∀ i, Continuous (fun p : UnitAddCircle × ℝ => deriv (A₀ i p.1) p.2))
    (hAr : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ => A₀ i (p.2 : UnitAddCircle) p.1))
    (hsupp : ∀ i a, support (A₀ i a) ⊆ Ioc l u)
    (hlo : o ≤ l) (huo : u ≤ o+1) (hlu : l ≤ u) (hR : 0 < R)
    (hp : Periodic V 1) (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hdV : ∀ x ∈ Icc (l-2*R) (u+2*R), 0 < deriv V x)
    (h0 : ∀ i, 0 ∉ (fun x => (m i:ℝ)*V x) '' Icc l u)
    (hAcont : ∀ i, Continuous (A i))
    (hAs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => A i (p.1,p.2)))
    {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i) (hAb : ∀ i p, ‖A i p‖^2 ≤ B i)
    {δ : ℝ} (c : LawCutoffs δ) (hδ : 0 < δ) (hδ' : δ < 1/8)
    {χ : ι → ℝ → UnitAddCircle → ℝ}
    (hχs : ∀ i, CylinderSmooth (χ i).uncurry)
    (hχc : ∀ i, Continuous (χ i).uncurry) (hcχ : ∀ i, HasCompactSupport (χ i).uncurry)
    (hzχ : ∀ i a, χ i 0 a = 0) (hχ : ∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1)
    (hχW : ∀ i s a, stationaryWeight (Icc (l-R) (u+R)) (fun x => (m i:ℝ)*V x)
      (A₀ i a) s ≠ 0 → χ i s a = 1)
    {Q : ℕ} (hQ : 0 < Q) :
    ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, V t)+Δ n*x):UnitAddCircle)) ∧
      ∃ C Cq : ι → ℝ, (∀ i, 0 ≤ C i) ∧ (∀ i, 0 ≤ Cq i) ∧ ∀ L : ℝ, 0 < L → ∀ β : ℝ,
        let ψ := neutralCircleCutoff c
        let J := neutralJitter c L β
        let J₀ := neutralJitterReal c L β
        let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
        (∀ n, Smooth (torusPassage (H n) (σ n)) ∧
          Smooth (torusPassage (H n) (σ n)).symm ∧
          MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
        (∀ n, 0 < n → ∀ x : Cover,
          torusPassage (H n) (σ n) (project x) =
            project (passageFamily V J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
          (torusPassage (H n) (σ n)).symm (project x) =
            project (passageFamily V J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
        (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
          TendstoUniformlyOn
            (fun (n : ℕ) x => iteratedFDeriv ℝ d (passageFamily V J₀ r ((n:ℝ)⁻¹,Δ n)) x)
            (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*V (y 1),y 1,y 2]) x)
            atTop K) ∧
        ∃ S : ℕ → ι → Finset ℤ,
          (∀ n, 0 < n → ∀ i j, j ∈ S n i → j ≠ 0) ∧
          (∀ n, 0 < n → ∀ i j, j ∉ S n i → ∀ a, χ i ((j:ℝ)/n) a = 0) ∧
          (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
            0 < n ∧ ∀ i,
            let f := retainedPassage (m i) (H n) (A i) (S n i) (fun j => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i) (S n i) n
            let pold := foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (l-R) (u+R))
              (fun x => (m i:ℝ)*V x) (A₀ i a) s ∂AddCircle.haarAddCircle)
            (∫ x : TripleTorus, ‖packet (m i) (A i) x-f (passageChart (H n) x)‖^2 ∂tripleVolume) <
              8*δ*B i+η ∧
            (∫ z, |p z-pold z| ∂AddCircle.haarAddCircle) < C i/L+4*δ*B i+η ∧
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p x) ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
            (∀ j u a, ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,a)‖ =
              ‖retainedAmplitude ψ (χ i) (m i) H (A i) n j (u,0)‖) ∧
            (∑ h : Fin Q, ∫ z,
              |exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (χ i) (m i) H (A i)
                ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
                (Q:ℝ)⁻¹*pold z| ∂AddCircle.haarAddCircle) < Cq i/L+4*δ*B i+η := by
  classical
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,hgeo⟩ := exists_rounded_primitive_family hp hV
  have hPr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ t in 0..x, V t) :=
    contDiff_real_primitive hV
  have hPV : deriv (fun x => ∫ t in 0..x, V t) = V := deriv_real_primitive hV.continuous
  have hv : Continuous hp.lift := by
    apply Continuous.quotient_lift
    exact hV.continuous
  have heV (x : ℝ) : hp.lift (x:UnitAddCircle) = V x := rfl
  have hneutral i := exact_neutral_passage (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt (hAs i)
    hv.measurable heV (hB i) (hAb i) c hδ hδ' (hχs i) (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i)
  choose C hC hrest using hneutral
  have hresidue i := exact_neutral_residue_refresh (hm i) hHe (hA i) (hA₀ i) (hAc i) (hAd i)
    (hAr i) (hsupp i) hlo huo hlu hR hPr hV hPV hdV (h0 i) hHc (hAcont i) hΔt
    hv.measurable heV (hB i) (hAb i) c hδ hδ' (hχc i) (hcχ i) (hzχ i) (hχ i) (hχW i) hQ
  choose Cq hCq hres using hresidue
  refine ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,Cq,hC,hCq,?_⟩
  intro L hL β
  dsimp only
  obtain ⟨hg,hgraph,hlimit⟩ := hgeo (neutralJitterReal c L β)
    (neutralJitterReal_periodic c L β) (neutralJitterReal_smooth c L β)
  refine ⟨hg,hgraph,hlimit,?_⟩
  choose S hSN hST hgood using fun i => hrest i L hL β
  obtain ⟨T,hTN,hTE⟩ := cylinder_cutoff_exact_indices χ hcχ hzχ
  have hTZ n (hn : 0 < n) i j (hj : j ∉ T n i) a : χ i ((j:ℝ)/n) a = 0 := by
    by_contra hh
    exact hj ((hTE n hn i j).mpr ⟨a,hh⟩)
  refine ⟨T,fun n _ i => hTN n i,hTZ,hTE,?_⟩
  intro η hη
  have hgall := (Filter.eventually_all).mpr (fun i => hgood i η hη)
  have hqall := (Filter.eventually_all).mpr (fun i => hres i L hL β (fun n => T n i)
    (fun n _ => hTN n i) (fun n hn => hTZ n hn i) η hη)
  filter_upwards [eventually_gt_atTop (0:ℕ),hgall,hqall] with n hn hall hq
  refine ⟨hn,fun i => ?_⟩
  have ef := retainedPassage_eq_of_cover (m i) (H n) (A i) (S i n) (T n i)
    (fun j => χ i ((j:ℝ)/n)) (neutralCircleCutoff c) (hST i n hn) (hTZ n hn i)
  have ep := exactRetainedPacketDensity_eq_of_cover (Ioo δ (1-δ))
    (neutralJitterReal c L β) (neutralCircleCutoff c) (χ i) (m i) H (A i)
    (S i n) (T n i) n (hST i n hn) (hTZ n hn i)
  have hh := hall i
  dsimp only at hh
  rw [ef,ep] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,hq i⟩

end ThreeTorus
end
end

section

/-! An unconditional neutral refresh on the concrete iterable packet class.
All cutoffs, carrier, broad jitter and rounded geometry are constructed, in
that order. The new state uses the literal coefficients and its canonical
spectra, not abstract model arrays. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Full neutral state producer. Both approximation errors may be arbitrarily
small. The same output state has all actual spectral moments, exactly disjoint
angular indices, and the residue refresh statement. -/
theorem eventually_neutral_state_family {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {Q : ℕ} (hQ : 0 < Q) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ c : ℕ in atTop, 0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
      ∃ χ : ι → ℝ → ℝ, ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ 0 < L ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i,
          |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ψ := neutralCircleCutoff cut
      let J := neutralJitter cut L 0
      let J₀ := neutralJitterReal cut L 0
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          (∀ i,
            let f := retainedPassage (F.m i) (H n) (F.A i) (S n i) (fun j _ => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s)
              (F.m i) H (F.A i) (S n i) n
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-f (passageChart (H n) x)‖^2
              ∂tripleVolume) < ε ∧
            (∫ z, |p z-F.density i z| ∂AddCircle.haarAddCircle) < ε ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
            (∑ h : Fin Q, ∫ z,
              |exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s) (F.m i) H (F.A i)
                ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
                  (Q:ℝ)⁻¹*F.density i z| ∂AddCircle.haarAddCircle) < ε) ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            Injective G.m ∧ G.SpareIndependent ∧
            G.V = (fun x => (1+J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude ψ (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) n i.2.val) ∧
            (∀ i, G.density i = exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
              (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) {i.2.val} n) ∧
            (∀ i (E : ℤ → Prop) [DecidablePred E],
              exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
                (fun s _ => χ i s) (F.m i) H (F.A i) ((S n i).filter E) n =
              fun z => ∑ j : ↥(S n i), if E j.val then G.density ⟨i,j⟩ z else 0) := by
  classical
  obtain ⟨B,hB,hAB⟩ := F.amplitude_bound
  have hden : 0 < 32*(B+1) := by positivity
  obtain ⟨δ,hδ,hδhi⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/8) (div_pos hε hden))
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδB : 8*δ*B < ε/4 := by
    have hh := (lt_div_iff₀ hden).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  let cut := lawCutoffs δ hδ hδ'
  filter_upwards [F.tracked_cutoffs hi hmod hτ,
    eventually_integral_speed_separation F.m F.periodic.lift F.nonzero F.speed_continuous] with c hc hsep
  obtain ⟨hcp,χ,hχ,hdisj⟩ := hc
  let Fc := F.carrier (c:ℤ)
  let X : ι → ℝ → UnitAddCircle → ℝ := fun i s _ => χ i s
  have hXs i : CylinderSmooth (X i).uncurry := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => χ i p.1)
    exact (hχ i).1.comp contDiff_fst
  have hXc i : Continuous (X i).uncurry := (hχ i).1.continuous.comp continuous_fst
  have hXcompact i : HasCompactSupport (X i).uncurry := compactSupport_frequency_cylinder (hχ i).2.1
  have hXzero i (a : UnitAddCircle) : X i 0 a = 0 := (hχ i).2.2.1
  have hXbound i s (a : UnitAddCircle) : 0 ≤ X i s a ∧ X i s a ≤ 1 := (hχ i).2.2.2.1 s
  have hXW i s a : stationaryWeight (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x => (Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0 → X i s a = 1 := by
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using
      (hχ i).2.2.2.2.2 (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i : 0 ∉ (fun x => (Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u := by
    rintro ⟨x,_hx,he⟩
    apply hsep.2.1 i (x:UnitAddCircle)
    change (F.m i:ℝ)*((c:ℝ)+F.V x) = 0
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using he
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,Cq,_hC,_hCq,hrest⟩ :=
    exists_simultaneous_neutral_residue_passage Fc.nonzero Fc.lift_matches Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.smooth_lift Fc.support_lift Fc.lo Fc.uo Fc.lu Fc.Rpos
      Fc.periodic Fc.smooth_speed Fc.positive_deriv hzero Fc.continuous_amplitude Fc.smooth_amplitude
      (B := fun _ => B) (fun _ => hB) hAB cut hδ hδ' hXs hXc hXcompact hXzero hXbound hXW hQ
  have hsmall : 0 < ε/4 := by positivity
  have hCT i : ∀ᶠ L : ℝ in atTop, C i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  have hCqT i : ∀ᶠ L : ℝ in atTop, Cq i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  obtain ⟨L,hL,hCL,hCqL⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((Filter.eventually_all).mpr hCT).and ((Filter.eventually_all).mpr hCqT))).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ := hrest L hL 0
  have hTE' n (hn : 0 < n) i j : j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
    simpa only [X,exists_const] using hTE n hn i j
  have hSd n (hn : 0 < n) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact Set.disjoint_left.mp (hdisj hij)
      (subset_tsupport _ ((hTE' n hn i k).mp hki)) (subset_tsupport _ ((hTE' n hn j k).mp hkj))
  refine ⟨hcp,δ,cut,L,χ,Δ,H,hδ,hδ',hL,?_,hdisj,hΔ,hΔt,hHc,?_,?_,?_,?_,S,hSd,hTE',?_⟩
  · exact fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1,(hχ i).2.2.2.2.1⟩
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hHe
  · exact hgeo
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hgraph
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hlimit
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  refine ⟨hn0,?_,?_⟩
  · intro i
    have hh := hn.2 i
    dsimp only at hh ⊢
    have hPM := (Fc.density_marginal (F.carrier_spare (c:ℤ) hmod) i).trans
      (F.density_carrier hmod (c:ℤ) i)
    rw [hPM] at hh
    refine ⟨lt_trans hh.1 (by linarith), lt_trans hh.2.1 (by linarith [hCL i]),
      hh.2.2.2.1,lt_trans hh.2.2.2.2.2 (by linarith [hCqL i])⟩
  · let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, Fc.V t)+Δ n*x)
    have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
      contDiff_const.mul ((contDiff_real_primitive Fc.smooth_speed).add (contDiff_const.mul contDiff_id))
    have hJs := neutralJitterReal_smooth cut L 0
    have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (neutralJitterReal cut L 0) x := by
      rw [neutralJitterReal_deriv cut hδ L 0 hx]
      exact hL
    obtain ⟨G,hGm,hGA,_hGA₀,hGV,_hGo,_hGl,_hGu,hGmod⟩ := literal_output_packets
      F.m F.A H Hl X (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
      hXs hXc hHc hHl hHe cut hδ hδ' (neutralJitterReal_periodic cut L 0) hJs hJd hn0
    have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
      intro x hx
      rw [neutralCircleCutoff_coe]
      exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
        (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
    have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
      intro x hx
      have hh := cut.ψ_support hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
    have hJinj : InjOn (neutralJitterReal cut L 0) (Ioo δ (1-δ)) := by
      intro x hx y hy he
      rw [neutralJitterReal_affine cut hδ L 0 ⟨hx.1.le,hx.2.le⟩,
        neutralJitterReal_affine cut hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
      nlinarith
    have hGden (i : PassageOutputIndex (S n)) : G.density i =
        exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0) (neutralCircleCutoff cut)
          (X i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
      apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
        (continuous_neutralJitter cut L 0) hJs (fun _ _ => rfl) isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
        heψ hsψ (hXc i.1) (hXs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
        (F.smooth_amplitude i.1) hn0
      intro a
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      change (G.V x:UnitAddCircle) = _
      rw [hGV]
      rfl
    refine ⟨G,?_,hGmod,hGV,hGm,hGA,hGden,?_⟩
    · have he : G.m = fun i : PassageOutputIndex (S n) => i.2.val := funext hGm
      rw [he]
      exact output_index_injective (hSd n hn0)
    · intro i E inst
      simp_rw [hGden]
      exact exactRetainedPacketDensity_filtered_singletons hJs isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hXs i)
        hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) E

end ThreeTorus
end
end

section

/-! The anchor carrier can be fixed BEFORE all accuracy parameters and the
signal law. The source's order of choices is implemented literally. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma tracked_cutoffs_fixed_carrier {ι : Type*} [Finite ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {c : ℕ}
    (hc : 0 < c ∧ (∀ i x, (F.m i:ℝ)*((c:ℝ)+F.periodic.lift x) ≠ 0) ∧
      ∀ i j x y, (F.m i:ℝ)*((c:ℝ)+F.periodic.lift x) =
        (F.m j:ℝ)*((c:ℝ)+F.periodic.lift y) → F.m i = F.m j)
    {η : ℝ} (hη : 0 < η) :
    0 < c ∧ ∃ χ : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        (∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i, |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < η) ∧
        ∀ (C : Set ℝ) a s, stationaryWeight C
          (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s = 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  have hzero i : 0 ∉ (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i := by
    rintro ⟨x,_hx,he⟩
    exact hc.2.1 i (x:UnitAddCircle) he
  have hsep : Pairwise (fun i j => Disjoint
      ((fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i)
      ((fun x => (F.m j:ℝ)*((c:ℝ)+F.V x)) '' F.core j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro s ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (hi (hc.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  obtain ⟨χ,hχ,hd⟩ := tracked_frequency_cutoffs F.m (fun x => (c:ℝ)+F.V x) F.core
    (continuous_const.add F.smooth_speed.continuous) F.core_compact hzero hsep hη
  exact ⟨hc.1,χ,fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,
    (hχ i).2.2.2.1,(hχ i).2.2.2.2.2.1,fun C a s =>
      (hχ i).2.2.2.2.2.2 C (F.A₀ i a) (F.support_subset_core hmod i a) s⟩,hd⟩

theorem eventually_neutral_anchor_family {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    :
    ∀ᶠ c : ℕ in atTop, ∀ Q : ℕ, 0 < Q → ∀ ε τ κ : ℝ, 0 < ε → 0 < τ → 0 < κ →
      0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
      ∃ χ : ι → ℝ → ℝ, ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ 0 < L ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i,
          |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ψ := neutralCircleCutoff cut
      let J := neutralJitter cut L 0
      let J₀ := neutralJitterReal cut L 0
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          (∀ i,
            let f := retainedPassage (F.m i) (H n) (F.A i) (S n i) (fun j _ => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s)
              (F.m i) H (F.A i) (S n i) n
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-f (passageChart (H n) x)‖^2
              ∂tripleVolume) < ε ∧
            (∫ z, |p z-F.density i z| ∂AddCircle.haarAddCircle) < ε ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle) ∧
            (∑ h : Fin Q, ∫ z,
              |exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s) (F.m i) H (F.A i)
                ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n z-
                  (Q:ℝ)⁻¹*F.density i z| ∂AddCircle.haarAddCircle) < ε) ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            Injective G.m ∧ G.SpareIndependent ∧
            G.V = (fun x => (1+J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude ψ (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) n i.2.val) ∧
            (∀ i, G.density i = exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
              (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) {i.2.val} n) ∧
            (∀ i (E : ℤ → Prop) [DecidablePred E],
              exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
                (fun s _ => χ i s) (F.m i) H (F.A i) ((S n i).filter E) n =
              fun z => ∑ j : ↥(S n i), if E j.val then G.density ⟨i,j⟩ z else 0) := by
  classical
  filter_upwards [eventually_integral_speed_separation F.m F.periodic.lift F.nonzero F.speed_continuous] with c hsep
  intro Q hQ ε τ κ hε hτ hκ
  obtain ⟨B,hB,hAB⟩ := F.amplitude_bound
  have hden : 0 < 32*(B+1) := by positivity
  obtain ⟨δ,hδ,hδall⟩ := exists_between (lt_min
    (lt_min (by norm_num : (0:ℝ)<1/8) (div_pos hε hden)) hκ)
  have hδhi := hδall.trans_le (min_le_left _ _)
  have hδκ := hδall.trans_le (min_le_right _ _)
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδB : 8*δ*B < ε/4 := by
    have hh := (lt_div_iff₀ hden).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  let cut := lawCutoffs δ hδ hδ'
  obtain ⟨hcp,χ,hχ,hdisj⟩ := tracked_cutoffs_fixed_carrier F hi hmod hsep hτ
  let Fc := F.carrier (c:ℤ)
  let X : ι → ℝ → UnitAddCircle → ℝ := fun i s _ => χ i s
  have hXs i : CylinderSmooth (X i).uncurry := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => χ i p.1)
    exact (hχ i).1.comp contDiff_fst
  have hXc i : Continuous (X i).uncurry := (hχ i).1.continuous.comp continuous_fst
  have hXcompact i : HasCompactSupport (X i).uncurry := compactSupport_frequency_cylinder (hχ i).2.1
  have hXzero i (a : UnitAddCircle) : X i 0 a = 0 := (hχ i).2.2.1
  have hXbound i s (a : UnitAddCircle) : 0 ≤ X i s a ∧ X i s a ≤ 1 := (hχ i).2.2.2.1 s
  have hXW i s a : stationaryWeight (Icc (Fc.l-Fc.R) (Fc.u+Fc.R))
      (fun x => (Fc.m i:ℝ)*Fc.V x) (Fc.A₀ i a) s ≠ 0 → X i s a = 1 := by
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using
      (hχ i).2.2.2.2.2 (Icc (F.l-F.R) (F.u+F.R)) a s
  have hzero i : 0 ∉ (fun x => (Fc.m i:ℝ)*Fc.V x) '' Icc Fc.l Fc.u := by
    rintro ⟨x,_hx,he⟩
    apply hsep.2.1 i (x:UnitAddCircle)
    change (F.m i:ℝ)*((c:ℝ)+F.V x) = 0
    simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using he
  obtain ⟨Δ,H,hΔ,hΔt,hHc,hHe,C,Cq,_hC,_hCq,hrest⟩ :=
    exists_simultaneous_neutral_residue_passage Fc.nonzero Fc.lift_matches Fc.two Fc.continuous_lift
      Fc.continuous_deriv Fc.smooth_lift Fc.support_lift Fc.lo Fc.uo Fc.lu Fc.Rpos
      Fc.periodic Fc.smooth_speed Fc.positive_deriv hzero Fc.continuous_amplitude Fc.smooth_amplitude
      (B := fun _ => B) (fun _ => hB) hAB cut hδ hδ' hXs hXc hXcompact hXzero hXbound hXW hQ
  have hsmall : 0 < ε/4 := by positivity
  have hCT i : ∀ᶠ L : ℝ in atTop, C i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  have hCqT i : ∀ᶠ L : ℝ in atTop, Cq i/L < ε/4 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds hsmall)
  obtain ⟨L,hL,hCL,hCqL⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((Filter.eventually_all).mpr hCT).and ((Filter.eventually_all).mpr hCqT))).exists
  obtain ⟨hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ := hrest L hL 0
  have hTE' n (hn : 0 < n) i j : j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
    simpa only [X,exists_const] using hTE n hn i j
  have hSd n (hn : 0 < n) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact Set.disjoint_left.mp (hdisj hij)
      (subset_tsupport _ ((hTE' n hn i k).mp hki)) (subset_tsupport _ ((hTE' n hn j k).mp hkj))
  refine ⟨hcp,δ,cut,L,χ,Δ,H,hδ,hδ',hδκ,hL,?_,hdisj,hΔ,hΔt,hHc,?_,?_,?_,?_,S,hSd,hTE',?_⟩
  · exact fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1,(hχ i).2.2.2.2.1⟩
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hHe
  · exact hgeo
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hgraph
  · simpa only [Fc,PassagePackets.carrier,Int.cast_natCast] using hlimit
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  refine ⟨hn0,?_,?_⟩
  · intro i
    have hh := hn.2 i
    dsimp only at hh ⊢
    have hPM := (Fc.density_marginal (F.carrier_spare (c:ℤ) hmod) i).trans
      (F.density_carrier hmod (c:ℤ) i)
    rw [hPM] at hh
    refine ⟨lt_trans hh.1 (by linarith), lt_trans hh.2.1 (by linarith [hCL i]),
      hh.2.2.2.1,lt_trans hh.2.2.2.2.2 (by linarith [hCqL i])⟩
  · let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, Fc.V t)+Δ n*x)
    have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
      contDiff_const.mul ((contDiff_real_primitive Fc.smooth_speed).add (contDiff_const.mul contDiff_id))
    have hJs := neutralJitterReal_smooth cut L 0
    have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (neutralJitterReal cut L 0) x := by
      rw [neutralJitterReal_deriv cut hδ L 0 hx]
      exact hL
    obtain ⟨G,hGm,hGA,_hGA₀,hGV,_hGo,_hGl,_hGu,hGmod⟩ := literal_output_packets
      F.m F.A H Hl X (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
      hXs hXc hHc hHl hHe cut hδ hδ' (neutralJitterReal_periodic cut L 0) hJs hJd hn0
    have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
      intro x hx
      rw [neutralCircleCutoff_coe]
      exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
        (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
    have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
      intro x hx
      have hh := cut.ψ_support hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
    have hJinj : InjOn (neutralJitterReal cut L 0) (Ioo δ (1-δ)) := by
      intro x hx y hy he
      rw [neutralJitterReal_affine cut hδ L 0 ⟨hx.1.le,hx.2.le⟩,
        neutralJitterReal_affine cut hδ L 0 ⟨hy.1.le,hy.2.le⟩] at he
      nlinarith
    have hGden (i : PassageOutputIndex (S n)) : G.density i =
        exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0) (neutralCircleCutoff cut)
          (X i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
      apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
        (continuous_neutralJitter cut L 0) hJs (fun _ _ => rfl) isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
        heψ hsψ (hXc i.1) (hXs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
        (F.smooth_amplitude i.1) hn0
      intro a
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      change (G.V x:UnitAddCircle) = _
      rw [hGV]
      rfl
    refine ⟨G,?_,hGmod,hGV,hGm,hGA,hGden,?_⟩
    · have he : G.m = fun i : PassageOutputIndex (S n) => i.2.val := funext hGm
      rw [he]
      exact output_index_injective (hSd n hn0)
    · intro i E inst
      simp_rw [hGden]
      exact exactRetainedPacketDensity_filtered_singletons hJs isOpen_Ioo hJinj
        (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hXs i)
        hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) E

end ThreeTorus
end
end

section

/-! Conjugation symmetry survives the literal retained coefficients. Smooth
cutoffs can be made reflection-compatible by a product, without losing the
already constructed exact disjointness of their supports. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

public def pairedCylinderCutoff {ι : Type*} (τ : ι → ι)
    (χ : ι → ℝ → UnitAddCircle → ℝ) (i : ι) (s : ℝ) (a : UnitAddCircle) : ℝ :=
  χ i s a * χ (τ i) (-s) a

lemma pairedCylinderCutoff_reflect {ι : Type*} {τ : ι → ι}
    (hτ : Involutive τ) (χ : ι → ℝ → UnitAddCircle → ℝ) (i : ι) (s : ℝ) (a : UnitAddCircle) :
    pairedCylinderCutoff τ χ (τ i) s a = pairedCylinderCutoff τ χ i (-s) a := by
  simp only [pairedCylinderCutoff,hτ i,neg_neg,mul_comm]

lemma pairedCylinderCutoff_smooth {ι : Type*} (τ : ι → ι)
    {χ : ι → ℝ → UnitAddCircle → ℝ} (hχ : ∀ i, CylinderSmooth (χ i).uncurry) (i : ι) :
    CylinderSmooth (pairedCylinderCutoff τ χ i).uncurry := by
  change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × ℝ => χ i p.1 (p.2:UnitAddCircle) * χ (τ i) (-p.1) (p.2:UnitAddCircle))
  exact (hχ i).mul ((hχ (τ i)).comp (contDiff_fst.neg.prodMk contDiff_snd))

lemma pairedCylinderCutoff_tsupport {ι : Type*} (τ : ι → ι)
    (χ : ι → ℝ → UnitAddCircle → ℝ) (i : ι) :
    tsupport (pairedCylinderCutoff τ χ i).uncurry ⊆ tsupport (χ i).uncurry :=
  tsupport_mul_subset_left

lemma pairedCylinderCutoff_compact {ι : Type*} (τ : ι → ι)
    {χ : ι → ℝ → UnitAddCircle → ℝ} (hχ : ∀ i, HasCompactSupport (χ i).uncurry) (i : ι) :
    HasCompactSupport (pairedCylinderCutoff τ χ i).uncurry :=
  (hχ i).mul_right

lemma pairedCylinderCutoff_disjoint {ι : Type*} (τ : ι → ι)
    {χ : ι → ℝ → UnitAddCircle → ℝ}
    (hd : Pairwise (fun i j => Disjoint (tsupport (χ i).uncurry) (tsupport (χ j).uncurry))) :
    Pairwise (fun i j => Disjoint (tsupport (pairedCylinderCutoff τ χ i).uncurry)
      (tsupport (pairedCylinderCutoff τ χ j).uncurry)) := by
  intro i j hij
  exact (hd hij).mono (pairedCylinderCutoff_tsupport τ χ i) (pairedCylinderCutoff_tsupport τ χ j)

lemma pairedCylinderCutoff_bounds {ι : Type*} (τ : ι → ι)
    {χ : ι → ℝ → UnitAddCircle → ℝ} (hχ : ∀ i s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1)
    (i : ι) (s : ℝ) (a : UnitAddCircle) :
    0 ≤ pairedCylinderCutoff τ χ i s a ∧ pairedCylinderCutoff τ χ i s a ≤ 1 := by
  refine ⟨mul_nonneg (hχ i s a).1 (hχ (τ i) (-s) a).1,?_⟩
  exact (mul_le_mul (hχ i s a).2 (hχ (τ i) (-s) a).2 (hχ (τ i) (-s) a).1 zero_le_one).trans
    (by norm_num)

lemma pairedCylinderCutoff_one {ι : Type*} (τ : ι → ι)
    {χ : ι → ℝ → UnitAddCircle → ℝ} {K : ι → Set (ℝ × UnitAddCircle)}
    (hK : ∀ i p, p ∈ K i → (-p.1,p.2) ∈ K (τ i))
    (hχ : ∀ i p, p ∈ K i → (χ i).uncurry =ᶠ[𝓝 p] 1)
    (i : ι) (p : ℝ × UnitAddCircle) (hp : p ∈ K i) :
    (pairedCylinderCutoff τ χ i).uncurry =ᶠ[𝓝 p] 1 := by
  have he₁ := hχ i p hp
  have he₂ := (hχ (τ i) (-p.1,p.2) (hK i p hp)).comp_tendsto
    ((continuous_fst.neg.prodMk continuous_snd).tendsto p)
  filter_upwards [he₁,he₂] with q hq₁ hq₂
  change χ i q.1 q.2 * χ (τ i) (-q.1) q.2 = 1
  change χ i q.1 q.2 = 1 at hq₁
  change χ (τ i) (-q.1) q.2 = 1 at hq₂
  rw [hq₁,hq₂,one_mul]

lemma symmetric_exact_indices {ι : Type*} {τ : ι → ι}
    {χ : ι → ℝ → UnitAddCircle → ℝ}
    (hc : ∀ i, HasCompactSupport (χ i).uncurry) (hz : ∀ i a, χ i 0 a = 0)
    (hsym : ∀ i s a, χ (τ i) s a = χ i (-s) a) :
    ∃ S : ℕ → ι → Finset ℤ,
      (∀ n i j, j ∈ S n i → j ≠ 0) ∧
      (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ ∃ a, χ i ((j:ℝ)/n) a ≠ 0) ∧
      ∀ n, 0 < n → ∀ i j, j ∈ S n (τ i) ↔ -j ∈ S n i := by
  obtain ⟨S,hS0,hS⟩ := cylinder_cutoff_exact_indices χ hc hz
  refine ⟨S,hS0,hS,?_⟩
  intro n hn i j
  rw [hS n hn (τ i) j,hS n hn i (-j)]
  simp only [hsym,Int.cast_neg,neg_div]

lemma retainedAmplitude_reflect (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (n : ℕ) (j : ℤ) (p : UnitAddCircle × UnitAddCircle) :
    retainedAmplitude ψ (fun s a => χ (-s) a) (-m) H (fun x => conj (A x)) n j p =
      conj (retainedAmplitude ψ χ m H A n (-j) p) := by
  simp only [retainedAmplitude,exactPassageCoeff_neg,Int.cast_neg,neg_div,map_mul,
    Complex.conj_ofReal,fourier_neg]

lemma packet_reflect (m : ℤ) (A : UnitAddCircle × UnitAddCircle → ℂ) (x : TripleTorus) :
    packet (-m) (fun p => conj (A p)) x = conj (packet m A x) := by
  simp only [packet,map_mul,fourier_neg]

lemma retainedPassage_reflect (ψ : UnitAddCircle → ℝ) (χ : ℝ → UnitAddCircle → ℝ)
    (m : ℤ) (H : ℕ → UnitAddCircle → UnitAddCircle)
    (A : UnitAddCircle × UnitAddCircle → ℂ) (S : Finset ℤ) (n : ℕ) (x : TripleTorus) :
    retainedPassage (-m) (H n) (fun p => conj (A p)) (S.image Neg.neg)
      (fun j a => χ (-(j:ℝ)/n) a) ψ x =
      conj (retainedPassage m (H n) A S (fun j => χ ((j:ℝ)/n)) ψ x) := by
  classical
  have he : (fun (j : ℤ) a => χ (-(j:ℝ)/n) a) =
      (fun (j : ℤ) a => (fun s a => χ (-s) a) ((j:ℝ)/n) a) := by
    funext j a
    rw [neg_div]
  rw [he]
  change (∑ j ∈ S.image Neg.neg,
    packet j (retainedAmplitude ψ (fun s a => χ (-s) a) (-m) H
      (fun p => conj (A p)) n j) x) =
        conj (∑ j ∈ S, packet j (retainedAmplitude ψ χ m H A n j) x)
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h),map_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  have ha : retainedAmplitude ψ (fun s a => χ (-s) a) (-m) H (fun p => conj (A p)) n (-j) =
      fun p => conj (retainedAmplitude ψ χ m H A n j p) := by
    funext p
    simpa only [neg_neg] using retainedAmplitude_reflect ψ χ m H A n (-j) p
  rw [ha,packet_reflect]

end ThreeTorus
end
end

section

/-! Actual conjugation data, invariant cutoff choices, and canonical spectral
reflection. No symmetry of an approximate model is substituted for reality of
the packets. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

/-- The entire increasing good arc, including its relation to the lifted
support interval. The excluded length is exactly `2*δ`. -/
public def GoodArc (δ : ℝ) : Prop :=
  F.o = 0 ∧ δ < F.l ∧ F.u < 1-δ ∧
    ∀ x ∈ Ioo δ (1-δ), 0 < deriv F.V x

public structure Reflection (τ : ι → ι) : Prop where
  index : ∀ i, F.m (τ i) = -F.m i
  amplitude : ∀ i p, F.A (τ i) p = conj (F.A i p)
  lift : ∀ i a x, F.A₀ (τ i) a x = conj (F.A₀ i a x)

variable {F}

lemma Reflection.involutive {τ : ι → ι} (h : F.Reflection τ) (hi : Injective F.m) :
    Involutive τ := fun i => hi (by rw [h.index,h.index,neg_neg])

lemma Reflection.core {τ : ι → ι} (h : F.Reflection τ) (i : ι) :
    F.core (τ i) = F.core i := by
  unfold PassagePackets.core tsupport
  congr 1
  ext x
  simp only [mem_support,h.lift,map_ne_zero]

lemma Reflection.weight {τ : ι → ι} (h : F.Reflection τ) (i : ι) (s : ℝ) :
    F.weight (τ i) s = F.weight i (-s) := by
  have hinj := (scaled_speed_good_branch (F.nonzero i) F.Rpos F.smooth_speed F.positive_deriv).1
  have ha : F.A₀ (τ i) 0 = fun x => conj (F.A₀ i 0 x) := funext (h.lift i 0)
  simp only [PassagePackets.weight,h.index,ha,Int.cast_neg,neg_mul]
  exact stationaryWeight_reflect hinj _ s

end PassagePackets

lemma foldCircleDensity_reflect (q : ℝ → ℝ) (z : UnitAddCircle) :
    foldCircleDensity (fun s => q (-s)) z = foldCircleDensity q (-z) := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  rw [← AddCircle.coe_neg,foldCircleDensity_coe_all,foldCircleDensity_coe_all]
  calc
    (∑' k : ℤ, q (-(x+k))) = ∑' k : ℤ, q (-x+(-k:ℤ)) := by
      apply tsum_congr
      intro k
      congr 1
      simp only [Int.cast_neg]
      ring
    _ = ∑' k : ℤ, q (-x+k) := (Equiv.neg ℤ).tsum_eq (fun k => q (-x+k))

lemma PassagePackets.Reflection.density {ι : Type*} {F : PassagePackets ι}
    {τ : ι → ι} (h : F.Reflection τ) (i : ι) (z : UnitAddCircle) :
    F.density (τ i) z = F.density i (-z) := by
  unfold PassagePackets.density
  rw [show F.weight (τ i) = (fun s => F.weight i (-s)) from funext (h.weight i)]
  exact foldCircleDensity_reflect _ z

/-- Reflection-compatible, exactly disjoint cutoffs with the full tracking
and stationary identity used by the actual neutral and signal producers. -/
theorem tracked_symmetric_cutoffs_fixed_carrier {ι : Type*} [Finite ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {τ : ι → ι} (hr : F.Reflection τ) {c : ℕ}
    (hc : 0 < c ∧ (∀ i x, (F.m i:ℝ)*((c:ℝ)+F.periodic.lift x) ≠ 0) ∧
      ∀ i j x y, (F.m i:ℝ)*((c:ℝ)+F.periodic.lift x) =
        (F.m j:ℝ)*((c:ℝ)+F.periodic.lift y) → F.m i = F.m j)
    {η : ℝ} (hη : 0 < η) :
    0 < c ∧ ∃ χ : ι → ℝ → ℝ,
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        (∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i, |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < η) ∧
        ∀ (C : Set ℝ) a s, stationaryWeight C
          (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s = 1) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ i s, χ (τ i) s = χ i (-s)) := by
  have hzero i : 0 ∉ (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i := by
    rintro ⟨x,_hx,he⟩
    exact hc.2.1 i (x:UnitAddCircle) he
  have hsep : Pairwise (fun i j => Disjoint
      ((fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) '' F.core i)
      ((fun x => (F.m j:ℝ)*((c:ℝ)+F.V x)) '' F.core j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro s ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (hi (hc.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  obtain ⟨χ,hχ,hd⟩ := tracked_frequency_cutoffs F.m (fun x => (c:ℝ)+F.V x) F.core
    (continuous_const.add F.smooth_speed.continuous) F.core_compact hzero hsep hη
  let ψ : ι → ℝ → ℝ := fun i s => χ i s*χ (τ i) (-s)
  have hsub i : tsupport (ψ i) ⊆ tsupport (χ i) := tsupport_mul_subset_left
  refine ⟨hc.1,ψ,fun i => ⟨(hχ i).1.mul ((hχ (τ i)).1.comp contDiff_neg),
    (hχ i).2.1.mul_right,?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [ψ,(hχ i).2.2.1,zero_mul]
  · intro s
    exact ⟨mul_nonneg ((hχ i).2.2.2.1 s).1 ((hχ (τ i)).2.2.2.1 (-s)).1,
      (mul_le_mul ((hχ i).2.2.2.1 s).2 ((hχ (τ i)).2.2.2.1 (-s)).2
        ((hχ (τ i)).2.2.2.1 (-s)).1 zero_le_one).trans (by norm_num)⟩
  · intro s hs
    exact (hχ i).2.2.2.2.2.1 s (hsub i hs)
  · intro C a s hs
    have hsi := stationaryWeight_support_subset (F.support_subset_core hmod i a) hs
    obtain ⟨x,hx,hxs⟩ := hsi
    have hre : -s ∈ (fun x => (F.m (τ i):ℝ)*((c:ℝ)+F.V x)) '' F.core (τ i) := by
      refine ⟨x,(hr.core i).symm ▸ hx,?_⟩
      simp only [hr.index,Int.cast_neg,neg_mul,hxs]
    have hleft := (hχ i).2.2.2.2.2.2 C (F.A₀ i a) (F.support_subset_core hmod i a) s hs
    have hright := ((hχ (τ i)).2.2.2.2.1 (-s) hre).self_of_nhds
    change χ (τ i) (-s) = 1 at hright
    simp only [ψ,hleft,hright,one_mul]
  · intro i j hij
    exact (hd hij).mono (hsub i) (hsub j)
  · intro i s
    simp only [ψ,hr.involutive hi i,neg_neg,mul_comm]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace PassagePackets
variable {ι κ : Type*} (F : PassagePackets ι)

public def cylinderCore (i : ι) : Set (ℝ × UnitAddCircle) :=
  tsupport (fun p : ℝ × UnitAddCircle => F.A₀ i p.2 p.1)

lemma cylinderCore_subset (i : ι) : F.cylinderCore i ⊆ Icc F.l F.u ×ˢ univ := by
  apply closure_minimal
  · intro p hp
    exact ⟨⟨(F.support_lift i p.2 hp).1.le,(F.support_lift i p.2 hp).2⟩,mem_univ _⟩
  · exact isClosed_Icc.prod isClosed_univ

lemma cylinderCore_compact (i : ι) : IsCompact (F.cylinderCore i) :=
  (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _) (F.cylinderCore_subset i)

lemma support_subset_cylinderCore (i : ι) (a : UnitAddCircle) {x : ℝ}
    (hx : x ∈ support (F.A₀ i a)) : (x,a) ∈ F.cylinderCore i := subset_tsupport _ hx

lemma reflection_cylinderCore {τ : ι → ι} (hr : F.Reflection τ) (i : ι) :
    F.cylinderCore (τ i) = F.cylinderCore i := by
  unfold cylinderCore tsupport
  congr 1
  ext p
  simp only [mem_support,hr.lift,map_ne_zero]

/-- Multiply the literal torus amplitudes by smooth disjoint cylinder
cutoffs and retain their actual lifts. All passage regularity is derived. -/
public def clipped (q : κ → ι) (χ : κ → ℝ × UnitAddCircle → ℝ)
    (hχ : ∀ k, CylinderSmooth (χ k)) (hc : ∀ k, HasCompactSupport (χ k))
    (hs : ∀ k, support (χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) : PassagePackets κ where
  m := fun k => F.m (q k)
  nonzero := fun k => F.nonzero (q k)
  A := fun k p => (cylinderTorusCutoff (χ k) p:ℂ)*F.A (q k) p
  A₀ := fun k a x => (χ k (x,a):ℂ)*F.A₀ (q k) a x
  o := F.o
  l := F.l
  u := F.u
  R := F.R
  lo := F.lo
  uo := F.uo
  lu := F.lu
  Rpos := F.Rpos
  lift_matches := by
    intro k a x hx
    rw [cylinderTorusCutoff_eq (hs k) hx,F.lift_matches (q k) a x hx]
  two := by
    intro k a
    have hh := (cylinder_smooth_regular (hχ k)).1 a
    exact ((Complex.ofRealCLM.contDiff.comp hh).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).mul (F.two (q k) a)
  continuous_lift := by
    intro k
    exact (Complex.continuous_ofReal.comp ((hχ k).continuous.comp continuous_swap)).mul
      (F.continuous_lift (q k))
  continuous_deriv := by
    intro k
    have he (p : UnitAddCircle × ℝ) :
        deriv (fun x => (χ k (x,p.1):ℂ)*F.A₀ (q k) p.1 x) p.2 =
          Complex.ofReal (deriv (fun x => χ k (x,p.1)) p.2)*F.A₀ (q k) p.1 p.2 +
          (χ k (p.2,p.1):ℂ)*deriv (F.A₀ (q k) p.1) p.2 := by
      have hχd := ((cylinder_smooth_regular (hχ k)).1 p.1).differentiable (by simp) p.2
      have hFd := (F.two (q k) p.1).differentiable (by norm_num) p.2
      have hx : HasDerivAt (fun x => (χ k (x,p.1):ℂ))
          (Complex.ofReal (deriv (fun x => χ k (x,p.1)) p.2)) p.2 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hχd.hasDerivAt
      exact (hx.mul hFd.hasDerivAt).deriv
    simp_rw [he]
    exact ((Complex.continuous_ofReal.comp ((cylinder_smooth_regular (hχ k)).2.2.comp continuous_swap)).mul
      (F.continuous_lift (q k))).add
      ((Complex.continuous_ofReal.comp ((hχ k).continuous.comp continuous_swap)).mul (F.continuous_deriv (q k)))
  smooth_lift := fun k => (Complex.ofRealCLM.contDiff.comp (hχ k)).mul (F.smooth_lift (q k))
  support_lift := by
    intro k a x hx
    apply F.support_lift (q k) a
    intro hz
    exact hx (by simp [hz])
  continuous_amplitude := fun k => (Complex.continuous_ofReal.comp
    (cylinderTorusCutoff_continuous (hχ k) (hc k))).mul (F.continuous_amplitude (q k))
  smooth_amplitude := fun k => (Complex.ofRealCLM.contDiff.comp
    (cylinderTorusCutoff_smooth (hχ k) (hc k))).mul (F.smooth_amplitude (q k))
  V := F.V
  periodic := F.periodic
  smooth_speed := F.smooth_speed
  positive_deriv := F.positive_deriv

lemma clipped_core_subset (q : κ → ι) (χ : κ → ℝ × UnitAddCircle → ℝ)
    (hχ : ∀ k, CylinderSmooth (χ k)) (hc : ∀ k, HasCompactSupport (χ k))
    (hs : ∀ k, support (χ k) ⊆ Ioo F.o (F.o+1) ×ˢ univ) (k : κ) :
    (F.clipped q χ hχ hc hs).cylinderCore k ⊆ tsupport (χ k) := by
  apply closure_minimal
  · intro p hp
    apply subset_tsupport
    intro hz
    exact hp (by simp [clipped,hz])
  · exact isClosed_tsupport _

end PassagePackets
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- First of the two neutral separations: equal angular modes are separated
using the ACTUAL two-dimensional compact coefficient supports. In particular
no spare-independence or injectivity of the old mode list is assumed. -/
theorem first_separation_cutoffs {ι : Type*} [Finite ι]
    (F : PassagePackets ι)
    (hd : ∀ i j, i ≠ j → F.m i = F.m j → Disjoint (F.cylinderCore i) (F.cylinderCore j))
    (τ : ι → ι) (hτ : Involutive τ) (hr : F.Reflection τ) :
    ∃ c : ℕ, 0 < c ∧ (∀ x : ℝ, (c:ℝ)+F.V x ≠ 0) ∧
      ∃ χ : ι → ℝ → UnitAddCircle → ℝ,
        (∀ i, CylinderSmooth (χ i).uncurry ∧ HasCompactSupport (χ i).uncurry ∧
          (∀ a, χ i 0 a = 0) ∧ (∀ s a, 0 ≤ χ i s a ∧ χ i s a ≤ 1) ∧
          ∀ (C : Set ℝ) a s, stationaryWeight C
            (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → χ i s a = 1) ∧
        Pairwise (fun i j => Disjoint (tsupport (χ i).uncurry) (tsupport (χ j).uncurry)) ∧
        (∀ i s a, χ (τ i) s a = χ i (-s) a) := by
  classical
  let m : Option ι → ℤ := fun i => i.elim 1 F.m
  have hm (i : Option ι) : m i ≠ 0 := by
    cases i with
    | none => norm_num [m]
    | some i => exact F.nonzero i
  obtain ⟨c,hc,hc0,hsep⟩ := exists_integral_speed_separation m F.periodic.lift hm F.speed_continuous
  let V : ℝ → ℝ := fun x => (c:ℝ)+F.V x
  have h0 (x : ℝ) : V x ≠ 0 := by simpa [m,V] using hc0 none (x:UnitAddCircle)
  have hV : Continuous V := continuous_const.add F.smooth_speed.continuous
  have hi : InjOn V (Icc F.l F.u) := by
    apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hV.continuousOn
    intro x hx
    have hx' := interior_subset hx
    dsimp [V]
    rw [deriv_const_add]
    exact F.positive_deriv x ⟨by linarith [hx'.1,F.Rpos],by linarith [hx'.2,F.Rpos]⟩
  let E (i : ι) := stationaryImage (F.m i) V (F.cylinderCore i)
  have hEc i : IsCompact (E i) := stationaryImage_compact hV (F.cylinderCore_compact i)
  have hEd : Pairwise (Disjoint on E) := by
    intro i j hij
    by_cases he : F.m i = F.m j
    · change Disjoint (stationaryImage (F.m i) V (F.cylinderCore i))
        (stationaryImage (F.m j) V (F.cylinderCore j))
      rw [← he]
      exact stationaryImage_disjoint_same (F.nonzero i) hi
        (F.cylinderCore_subset i) (F.cylinderCore_subset j) (hd i j hij he)
    · apply stationaryImage_disjoint_distinct
      intro p hp q hq h
      exact he (hsep (some i) (some j) (p.1:UnitAddCircle) (q.1:UnitAddCircle) h)
  let U : Set (ℝ × UnitAddCircle) := {p | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hEU i : E i ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact mul_ne_zero (by exact_mod_cast F.nonzero i) (h0 p.1)
  obtain ⟨ξ,hξ,hξd⟩ := finite_disjoint_cylinder_cutoffs E (fun _ => U) hEc (fun _ => hU) hEU hEd
  let χ : ι → ℝ → UnitAddCircle → ℝ := fun i s a => ξ i (s,a)*ξ (τ i) (-s,a)
  have hsub i : tsupport (χ i).uncurry ⊆ tsupport (ξ i) := tsupport_mul_subset_left
  have hre i {s : ℝ} {a : UnitAddCircle} (hs : (s,a) ∈ E i) : (-s,a) ∈ E (τ i) := by
    obtain ⟨p,hp,he⟩ := hs
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp only at he1 he2
    refine ⟨p,(F.reflection_cylinderCore hr i).symm ▸ hp,?_⟩
    apply Prod.ext
    · change (F.m (τ i):ℝ)*V p.1 = -s
      rw [hr.index,Int.cast_neg,neg_mul,he1]
    · exact he2
  have hsE (i : ι) (C : Set ℝ) (a : UnitAddCircle) (s : ℝ)
      (hs : stationaryWeight C (fun x => (F.m i:ℝ)*V x) (F.A₀ i a) s ≠ 0) :
      (s,a) ∈ E i := by
    obtain ⟨x,hx,hxs⟩ := stationaryWeight_support_subset
      (show support (F.A₀ i a) ⊆ {x | (x,a) ∈ F.cylinderCore i} from
        fun x hx => F.support_subset_cylinderCore i a hx) hs
    exact ⟨(x,a),hx,Prod.ext hxs rfl⟩
  refine ⟨c,hc,h0,χ,fun i => ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (hξ i).1.mul ((hξ (τ i)).1.comp (contDiff_fst.neg.prodMk contDiff_snd))
  · exact (hξ i).2.1.mul_right
  · intro a
    have hz : ξ i (0,a) = 0 := by
      by_contra hh
      exact (hξ i).2.2.1 (subset_tsupport _ hh) rfl
    simp [χ,hz]
  · intro s a
    exact ⟨mul_nonneg ((hξ i).2.2.2.1 (s,a)).1 ((hξ (τ i)).2.2.2.1 (-s,a)).1,
      (mul_le_mul ((hξ i).2.2.2.1 (s,a)).2 ((hξ (τ i)).2.2.2.1 (-s,a)).2
        ((hξ (τ i)).2.2.2.1 (-s,a)).1 zero_le_one).trans (by norm_num)⟩
  · intro C a s hs
    have hs' := hsE i C a s hs
    have h1 := ((hξ i).2.2.2.2 (s,a) hs').self_of_nhds
    have h2 := ((hξ (τ i)).2.2.2.2 (-s,a) (hre i hs')).self_of_nhds
    change ξ i (s,a) = 1 at h1
    change ξ (τ i) (-s,a) = 1 at h2
    simp only [χ,h1,h2,one_mul]
  · intro i j hij
    exact (hξd hij).mono (hsub i) (hsub j)
  · intro i s a
    simp only [χ,hτ i,neg_neg,mul_comm]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

public def marginalWeight (i : ι) (s : ℝ) : ℝ :=
  ∫ a, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
    (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂AddCircle.haarAddCircle

public def marginalDensity (i : ι) : UnitAddCircle → ℝ := foldCircleDensity (F.marginalWeight i)

lemma marginalWeight_regular (i : ι) : Continuous (F.marginalWeight i) ∧
    HasCompactSupport (F.marginalWeight i) := by
  let w : ℝ × UnitAddCircle → ℝ := fun p => stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
    (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i p.2) p.1
  have hb := scaled_speed_good_branch (F.nonzero i) F.Rpos F.smooth_speed F.positive_deriv
  have hw := stationaryWeight_signed_compact_continuous (contDiff_const.mul F.smooth_speed)
    (F.continuous_lift i) (fun a => (F.support_lift i a).trans Ioc_subset_Icc_self) F.Rpos hb.1 hb.2
  have hc : Continuous (F.marginalWeight i) := by
    have hh : Continuous (uncurry (fun (s : ℝ) (a : UnitAddCircle) => w (s,a))) := hw.1
    change Continuous (fun s => ∫ a, w (s,a) ∂AddCircle.haarAddCircle)
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (X := ℝ) (Y := UnitAddCircle)
        (μ := AddCircle.haarAddCircle) hh isCompact_univ
  refine ⟨hc, (hw.2.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) ?_⟩
  apply closure_minimal ?_ (hw.2.image continuous_fst).isClosed
  intro s hs
  by_contra hn
  have hz (a : UnitAddCircle) : w (s,a) = 0 := by
    by_contra hh
    exact hn ⟨(s,a),subset_tsupport w hh,rfl⟩
  apply hs
  simp only [marginalWeight,show ∀ a, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
    (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i a) s = 0 from hz,integral_zero]

lemma marginalDensity_nonneg (i : ι) (z : UnitAddCircle) : 0 ≤ F.marginalDensity i z :=
  foldCircleDensity_nonneg (fun s => integral_nonneg (fun _a => branchDensity_nonneg
    (fun _ => sq_nonneg _) s)) z

lemma marginalDensity_measurable (i : ι) : Measurable (F.marginalDensity i) :=
  measurable_foldCircleDensity (F.marginalWeight_regular i).1.measurable

lemma marginalDensity_integrable (i : ι) : Integrable (F.marginalDensity i) AddCircle.haarAddCircle :=
  integrable_foldCircleDensity (F.marginalWeight_regular i).1.measurable
    ((F.marginalWeight_regular i).1.integrable_of_hasCompactSupport (F.marginalWeight_regular i).2)

/-- The actual old packet spectrum, without spare independence. -/
theorem marginalDensity_spectral (i : ι) :
    packetSpectralMeasure (fun u => (F.periodic.lift u:UnitAddCircle)) (F.m i) (F.A i) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (F.marginalDensity i z)) := by
  have hb := scaled_speed_good_branch (F.nonzero i) F.Rpos F.smooth_speed F.positive_deriv
  have hs a : support (F.A₀ i a) ⊆ Ioo (F.l-F.R) (F.u+F.R) := by
    intro x hx
    have hh := F.support_lift i a hx
    constructor <;> linarith [F.Rpos,hh.1,hh.2]
  have he := oldPacket_spectralDensity (m := F.m i) (c := 0) (v := F.periodic.lift)
    (F.continuous_amplitude i) (F.continuous_lift i) (F.lift_matches i)
    (fun a => (F.support_lift i a).trans (by
      intro x hx; exact ⟨lt_of_le_of_lt F.lo hx.1,hx.2.trans F.uo⟩)) hs
    F.speed_continuous.measurable F.smooth_speed (fun _ _ => rfl) isOpen_Ioo Ioo_subset_Icc_self hb.1 hb.2
  change _ = AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal
    (foldCircleDensity (fun s => ∫ a, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
      (fun x => (F.m i:ℝ)*F.V x) (F.A₀ i a) s ∂AddCircle.haarAddCircle) z))
  simpa only [Int.cast_zero,sub_zero] using he

lemma marginalDensity_carrier (c : ℤ) (i : ι) :
    (F.carrier c).marginalDensity i =ᵐ[AddCircle.haarAddCircle] F.marginalDensity i := by
  have he : AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal ((F.carrier c).marginalDensity i z)) =
      AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (F.marginalDensity i z)) := by
    rw [← (F.carrier c).marginalDensity_spectral i,← F.marginalDensity_spectral i]
    congr 1
    funext z
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
    exact F.carrier_circle c x
  have h := (withDensity_eq_iff_of_sigmaFinite
    ((F.carrier c).marginalDensity_measurable i).ennreal_ofReal.aemeasurable
    (F.marginalDensity_measurable i).ennreal_ofReal.aemeasurable).mp he
  filter_upwards [h] with z hz
  have hh := congrArg ENNReal.toReal hz
  simpa only [ENNReal.toReal_ofReal ((F.carrier c).marginalDensity_nonneg i z),
    ENNReal.toReal_ofReal (F.marginalDensity_nonneg i z)] using hh

lemma marginalDensity_eq (hmod : F.SpareIndependent) (i : ι) :
    F.marginalDensity i = F.density i := F.density_marginal hmod i

end PassagePackets
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

lemma weight_integrable (i : ι) : Integrable (F.weight i) :=
  (F.weight_regular i).1.continuous.integrable_of_hasCompactSupport (F.weight_regular i).2

lemma density_mass (i : ι) :
    (∫ z, F.density i z ∂AddCircle.haarAddCircle) = ∫ s, F.weight i s :=
  integral_foldCircleDensity (F.weight_regular i).1.continuous.measurable (F.weight_integrable i)

lemma weight_mass_carrier (hmod : F.SpareIndependent) (c : ℤ) (i : ι) :
    (∫ s, (F.carrier c).weight i s) = ∫ s, F.weight i s := by
  rw [← (F.carrier c).density_mass i,F.density_carrier hmod c i,F.density_mass i]

lemma weight_mass_bound [Finite ι] : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, (∫ s, F.weight i s) ≤ B := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => ∫ s, F.weight i s)).isCompact.isBounded.exists_norm_le
  exact ⟨max B 0,le_max_right _ _,fun i => (le_abs_self _).trans
    ((hB _ (mem_range_self i)).trans (le_max_left _ _))⟩

end PassagePackets
end ThreeTorus
end
end

section

/-! Signal transmission on actual iterable packet states. The common prime
modulus and strength bound are fixed before every later finite index type,
scale, state, cutoff, error budget and passage integer. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_signal_state_family
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε τ : ℝ, 0 < ε → 0 < τ →
      ∀ᶠ c : ℕ in atTop, 0 < c ∧
      ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ χ : ι → ℝ → ℝ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
        χ i 0 = 0 ∧ (∀ s, 0 ≤ χ i s ∧ χ i s ≤ 1) ∧
        ∀ s ∈ tsupport (χ i), ∃ x ∈ F.core i,
          |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ) ∧
      Pairwise (fun i j => Disjoint (tsupport (χ i)) (tsupport (χ j))) ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ρ := signalJitter α γ d (signalPrimeProduct L) B c
      let ψ := neutralCircleCutoff cut
      let J := quantileCircleJitter ρ cut
      let J₀ := lawJitter ρ cut
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
      (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ e : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ e
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ e (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ,
        (∀ n, 0 < n → Pairwise (fun i j => Disjoint (S n i) (S n j))) ∧
        (∀ n, 0 < n → ∀ i j, j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0) ∧
        ∀ᶠ n : ℕ in atTop, 0 < n ∧
          (∀ i,
            let f := retainedPassage (F.m i) (H n) (F.A i) (S n i) (fun j _ => χ i ((j:ℝ)/n)) ψ
            let p := exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ (fun s _ => χ i s)
              (F.m i) H (F.A i) (S n i) n
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-f (passageChart (H n) x)‖^2
              ∂tripleVolume) < ε ∧
            (∫ z, |p z-F.density i z*signalCircleModel (signalPrimeProduct L) γ B d
              (F.m i) ((n:ℤ) • z)| ∂AddCircle.haarAddCircle) < ε ∧
            (∀ k : ℤ, (∫ x : TripleTorus, starRingEnd ℂ (f x)*f (twistIter (σ n) k x) ∂tripleVolume) =
              ∫ z, (p z:ℂ)*fourier k z ∂AddCircle.haarAddCircle)) ∧
          ∃ G : PassagePackets (PassageOutputIndex (S n)),
            Injective G.m ∧ G.SpareIndependent ∧
            G.V = (fun x => (1+J₀ x/n)/n) ∧
            (∀ i, G.m i = i.2.val) ∧
            (∀ i, G.A i = retainedAmplitude ψ (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) n i.2.val) ∧
            (∀ i, G.density i = exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
              (fun s _ => χ i.1 s) (F.m i.1) H (F.A i.1) {i.2.val} n) ∧
            (∀ i (E : ℤ → Prop) [DecidablePred E],
              exactRetainedPacketDensity (Ioo δ (1-δ)) J₀ ψ
                (fun s _ => χ i s) (F.m i) H (F.A i) ((S n i).filter E) n =
              fun z => ∑ j : ↥(S n i), if E j.val then G.density ⟨i,j⟩ z else 0) := by
  classical
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hγ⟩ := exists_actual_signal_family hb hbD hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hsignal⟩ := hγ γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod B hB hm ε τ hε hτ
  obtain ⟨M,hM,hAM⟩ := F.amplitude_bound
  obtain ⟨W,hW,hWM⟩ := F.weight_mass_bound
  let K := M+W+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hMK : M ≤ K := by dsimp [K]; linarith
  have hWK : W ≤ K := by dsimp [K]; linarith
  let ε₀ := ε/(8*K)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  obtain ⟨δ,hδ,hδhi⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/8)
    (div_pos hε (show 0 < 32*K by positivity)))
  have hδ' : δ < 1/8 := hδhi.trans_le (min_le_left _ _)
  have hδK : 32*δ*K < ε := by
    have hh := (lt_div_iff₀ (show 0 < 32*K by positivity)).mp (hδhi.trans_le (min_le_right _ _))
    nlinarith
  have hδM : 8*δ*M < ε/4 := by nlinarith [mul_le_mul_of_nonneg_left hMK hδ.le]
  have hε₀K : ε₀*K = ε/8 := by dsimp [ε₀]; field_simp
  have hcoef : 0 ≤ 4*δ+ε₀ := by positivity
  have hCK : K*(4*δ+ε₀) < ε/4 := by nlinarith
  let cut := lawCutoffs δ hδ hδ'
  have hsignal' := hsignal ι B hB F.m hm F.A F.A₀ F.V F.o F.l F.u F.R
    F.lift_matches F.two F.continuous_lift F.continuous_deriv F.smooth_lift F.support_lift
    F.lo F.uo F.lu F.Rpos F.periodic F.smooth_speed F.positive_deriv
    F.continuous_amplitude F.smooth_amplitude hmod.1 hmod.2 ε₀ hε₀
  filter_upwards [F.tracked_cutoffs hi hmod hτ,hsignal'] with c hc hs
  obtain ⟨hcp,χ,hχ,hdisj⟩ := hc
  let Fc := F.carrier (c:ℤ)
  let X : ι → ℝ → UnitAddCircle → ℝ := fun i s _ => χ i s
  have hXs i : CylinderSmooth (X i).uncurry := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => χ i p.1)
    exact (hχ i).1.comp contDiff_fst
  have hXc i : Continuous (X i).uncurry := (hχ i).1.continuous.comp continuous_fst
  have hXcompact i : HasCompactSupport (X i).uncurry := compactSupport_frequency_cylinder (hχ i).2.1
  have hXzero i (a : UnitAddCircle) : X i 0 a = 0 := (hχ i).2.2.1
  have hXbound i s (a : UnitAddCircle) : 0 ≤ X i s a ∧ X i s a ≤ 1 := (hχ i).2.2.2.1 s
  have hXW i s a : stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
      (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i a) s ≠ 0 → X i s a = 1 :=
    (hχ i).2.2.2.2.2 _ a s
  obtain ⟨hρs,hρi,hρp,hρm,Δ,H,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,hSN,_hST,hTE,hgood⟩ :=
    hs.2.2 δ cut hδ hδ' X hXs hXc hXcompact hXzero hXbound hXW
  have hTE' n (hn : 0 < n) i j : j ∈ S n i ↔ χ i ((j:ℝ)/n) ≠ 0 := by
    simpa only [X,exists_const] using hTE n hn i j
  have hSd n (hn : 0 < n) : Pairwise (fun i j => Disjoint (S n i) (S n j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact Set.disjoint_left.mp (hdisj hij)
      (subset_tsupport _ ((hTE' n hn i k).mp hki)) (subset_tsupport _ ((hTE' n hn j k).mp hkj))
  refine ⟨hcp,δ,cut,χ,Δ,H,hδ,hδ',?_,hdisj,hΔ,hΔt,hHc,hHe,hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,hSd,hTE',?_⟩
  · exact fun i => ⟨(hχ i).1,(hχ i).2.1,(hχ i).2.2.1,(hχ i).2.2.2.1,(hχ i).2.2.2.2.1⟩
  have hsmall : 0 < ε/4 := by positivity
  filter_upwards [hgood (ε/4) hsmall] with n hn
  have hn0 := hn.1
  refine ⟨hn0,?_,?_⟩
  · intro i
    have hh := hn.2 i
    dsimp only at hh ⊢
    have hden : foldCircleDensity (stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
        (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i 0)) = F.density i := by
      simpa only [Fc,PassagePackets.carrier,Int.cast_natCast,PassagePackets.density,
        PassagePackets.weight] using F.density_carrier hmod (c:ℤ) i
    have hmass : (∫ s, stationaryWeight (Icc (F.l-F.R) (F.u+F.R))
        (fun x => (F.m i:ℝ)*((c:ℝ)+F.V x)) (F.A₀ i 0) s)*(4*δ+ε₀) < ε/4 := by
      have he := F.weight_mass_carrier hmod (c:ℤ) i
      dsimp only [PassagePackets.weight,PassagePackets.carrier] at he
      simp only [Int.cast_natCast] at he
      rw [he]
      exact (mul_le_mul_of_nonneg_right ((hWM i).trans hWK) hcoef).trans_lt hCK
    have hAint : Integrable (fun u : UnitAddCircle => ‖F.A i (u,0)‖^2) AddCircle.haarAddCircle :=
      (((F.continuous_amplitude i).comp (continuous_id.prodMk continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hMint : (∫ u, ‖F.A i (u,0)‖^2 ∂AddCircle.haarAddCircle) ≤ M := by
      calc
        _ ≤ ∫ _u : UnitAddCircle, M ∂AddCircle.haarAddCircle := integral_mono hAint (integrable_const _) (fun u => hAM i (u,0))
        _ = M := by simp
    rw [hden] at hh
    refine ⟨lt_trans hh.1 ?_,lt_trans hh.2.1 (by linarith),hh.2.2.2.1⟩
    have hhM := mul_le_mul_of_nonneg_left hMint (show 0 ≤ 8*δ by positivity)
    linarith
  · let ρ := signalJitter α γ d (signalPrimeProduct L) B c
    let Hl (n : ℕ) (x : ℝ) := (n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x)
    have hHl n : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hl n) :=
      contDiff_const.mul ((contDiff_real_primitive (contDiff_const.add F.smooth_speed)).add
        (contDiff_const.mul contDiff_id))
    have hJs := lawJitter_smooth cut hρs hρi hρp hρm
    have hJd x (hx : x ∈ Ioo δ (1-δ)) : 0 < deriv (lawJitter ρ cut) x := by
      obtain ⟨he,hp⟩ := lawJitter_deriv_pos cut hρs hρi hρp hρm hδ hx
      rwa [he.deriv]
    obtain ⟨G,hGm,hGA,_hGA₀,hGV,_hGo,_hGl,_hGu,hGmod⟩ := literal_output_packets
      F.m F.A H Hl X (S n) (hSN n hn0) F.continuous_amplitude F.smooth_amplitude
      hXs hXc hHc hHl hHe cut hδ hδ' (periodize_periodic _) hJs hJd hn0
    have heψ : ∀ x ∈ Ioc (0:ℝ) (0+1), neutralCircleCutoff cut (x:UnitAddCircle) = cut.ψ x := by
      intro x hx
      rw [neutralCircleCutoff_coe]
      exact periodize_eq_on_unit ((subset_tsupport cut.ψ).trans
        (cut.ψ_support.trans (by intro z hz; constructor <;> linarith [hz.1,hz.2]))) ⟨hx.1.le,by simpa using hx.2⟩
    have hsψ : tsupport cut.ψ ⊆ Ioc (0:ℝ) (0+1) ∩ Ioo δ (1-δ) := by
      intro x hx
      have hh := cut.ψ_support hx
      exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,hh⟩
    have hGden (i : PassageOutputIndex (S n)) : G.density i =
        exactRetainedPacketDensity (Ioo δ (1-δ)) (lawJitter ρ cut) (neutralCircleCutoff cut)
          (X i.1) (F.m i.1) H (F.A i.1) {i.2.val} n := by
      apply literal_packet_canonical_density G hGmod i (hGm i) (hGA i) ?_
        (continuous_quantileCircleJitter cut hρs hρi hρp hρm) hJs (fun _ _ => rfl)
        isOpen_Ioo (lawJitter_injOn cut hρs.continuous hρi hρp hρm hδ)
        (fun x hx => (hJd x hx).ne') (continuous_neutralCircleCutoff cut) cut.ψ_smooth cut.ψ_compact
        heψ hsψ (hXc i.1) (hXs i.1) hHc hHl hHe (F.continuous_amplitude i.1)
        (F.smooth_amplitude i.1) hn0
      intro a
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
      change (G.V x:UnitAddCircle) = _
      rw [hGV]
      rfl
    refine ⟨G,?_,hGmod,hGV,hGm,hGA,hGden,?_⟩
    · have he : G.m = fun i : PassageOutputIndex (S n) => i.2.val := funext hGm
      rw [he]
      exact output_index_injective (hSd n hn0)
    · intro i E inst
      simp_rw [hGden]
      exact exactRetainedPacketDensity_filtered_singletons hJs isOpen_Ioo (lawJitter_injOn cut hρs.continuous hρi hρp hρm hδ)
        (fun x hx => (hJd x hx).ne') cut.ψ_smooth cut.ψ_compact heψ hsψ (hXs i)
        hHl hHe (F.smooth_amplitude i) hn0 (hSN n hn0 i) E

end ThreeTorus
end
end

section

/-! Support tracking for the actual next packets. Canonical density support
is linked to a genuine old-amplitude point; the same point controls both
normalized angular indices and temporal frequencies. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

namespace PassagePackets
variable {ι : Type*} (F : PassagePackets ι)

lemma speed_bound : ∃ P : ℝ, 0 ≤ P ∧ ∀ x, |F.V x| ≤ P := by
  obtain ⟨P,hP⟩ := (isCompact_range F.speed_continuous).isBounded.exists_norm_le
  exact ⟨max P 0,le_max_right _ _,fun x =>
    (hP _ (mem_range_self (x:UnitAddCircle))).trans (le_max_left _ _)⟩

lemma angular_bound [Finite ι] : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, |(F.m i:ℝ)| ≤ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (F.m i:ℝ))).isCompact.isBounded.exists_norm_le
  exact ⟨max M 0,le_max_right _ _,fun i => (hM _ (mem_range_self i)).trans (le_max_left _ _)⟩

end PassagePackets

lemma periodic_real_bound {J : ℝ → ℝ} (hs : Continuous J) (hp : Periodic J 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |J x| ≤ B := by
  have hc : Continuous hp.lift := by
    apply Continuous.quotient_lift
    exact hs
  obtain ⟨B,hB⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact ⟨max B 0,le_max_right _ _,fun x =>
    (hB _ (mem_range_self (x:UnitAddCircle))).trans (le_max_left _ _)⟩

/-- The tracked frequency cutoff already controls every retained index, including
zero-amplitude packets. The temporal inequality holds for every new speed point. -/
theorem literal_output_tracking {ι : Type*} {F : PassagePackets ι}
    {S : ι → Finset ℤ} {G : PassagePackets (PassageOutputIndex S)}
    {χ : ι → ℝ → ℝ} {c n : ℕ} {B D P M Q τ : ℝ} {J : ℝ → ℝ}
    (hc : 0 < c) (hn : 0 < n) (hB : 0 < B)
    (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D) (hP : ∀ x, |F.V x| ≤ P)
    (hM : ∀ i, |(F.m i:ℝ)| ≤ M) (hQ : ∀ x, |J x| ≤ Q)
    (hS : ∀ i j, j ∈ S i → χ i ((j:ℝ)/n) ≠ 0)
    (hχ : ∀ i s, s ∈ tsupport (χ i) → ∃ x ∈ F.core i,
      |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ)
    (hm : ∀ i, G.m i = i.2.val) (hV : G.V = fun x => (1+J x/n)/n) :
    ∀ i, ∃ x ∈ F.core i.1,
      |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| ≤ D*P/c+τ/((c:ℝ)*B) ∧
      ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
        ((F.m i.1:ℝ)*F.V x:UnitAddCircle) ≤ τ+(M*((c:ℝ)+P)+τ)*Q/n := by
  intro i
  obtain ⟨x,hx,htrack⟩ := hχ i.1 _ (subset_tsupport _ (hS i.1 i.2.val i.2.property))
  have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have hs := passage_retained_size hcR.le (hP x) htrack.le
  have hsM : |(i.2.val:ℝ)/n| ≤ M*((c:ℝ)+P)+τ := hs.trans (by
    gcongr
    exact hM i.1)
  refine ⟨x,hx,?_,?_⟩
  · rw [hm i]
    have heq : (i.2.val:ℝ)/((n:ℝ)*c*B) = ((i.2.val:ℝ)/n)/((c:ℝ)*B) := by ring
    rw [heq]
    exact passage_index_drift hcR hB (hD i.1) (hP x) htrack.le
  · intro y
    rw [hm i,hV]
    have heq : (i.2.val:ℝ)*((1+J y/n)/n) = (i.2.val:ℝ)/n+((i.2.val:ℝ)/n)*J y/n := by ring
    rw [heq]
    have ht := passage_temporal_drift (J := J y) (c := (c:ℤ)) hn (by
      simpa only [Int.cast_natCast] using htrack.le)
    apply ht.trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul hsM (hQ y) (abs_nonneg _) ((abs_nonneg _).trans hsM)) hnR.le)

/-- Every nonzero output density is close to an OLD support point. This uses
literal angular indices and speed, not weak convergence of the densities. -/
theorem canonical_output_tracking {ι : Type*} {F : PassagePackets ι}
    {S : ι → Finset ℤ} {G : PassagePackets (PassageOutputIndex S)}
    {χ : ι → ℝ → ℝ} {c n : ℕ} {B D P M Q τ : ℝ} {J : ℝ → ℝ}
    (hc : 0 < c) (hn : 0 < n) (hB : 0 < B)
    (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D) (hP : ∀ x, |F.V x| ≤ P)
    (hM : ∀ i, |(F.m i:ℝ)| ≤ M) (hQ : ∀ x, |J x| ≤ Q)
    (hS : ∀ i j, j ∈ S i → χ i ((j:ℝ)/n) ≠ 0)
    (hχ : ∀ i s, s ∈ tsupport (χ i) → ∃ x ∈ F.core i,
      |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ)
    (hm : ∀ i, G.m i = i.2.val) (hV : G.V = fun x => (1+J x/n)/n) :
    ∀ i z, G.density i z ≠ 0 → ∃ x ∈ F.core i.1,
      |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| ≤ D*P/c+τ/((c:ℝ)*B) ∧
      dist z ((F.m i.1:ℝ)*F.V x:UnitAddCircle) ≤ τ+(M*((c:ℝ)+P)+τ)*Q/n := by
  intro i z hz
  obtain ⟨x,hx,hidx,ht⟩ := literal_output_tracking hc hn hB hD hP hM hQ hS hχ hm hV i
  obtain ⟨y,_hy,he⟩ := G.density_support i hz
  exact ⟨x,hx,hidx,he ▸ ht y⟩

/-- Large carrier first, small cutoff enlargement second, and final integer
last. The bounded jitter only affects this LAST choice. -/
lemma support_drift_budgets {D P M B e : ℝ} (hB : 0 < B) (he : 0 < e) :
    ∀ᶠ c : ℕ in atTop, 0 < c ∧ ∀ τ : ℝ, 0 < τ → τ < e/2 →
      D*P/c+τ/((c:ℝ)*B) < e ∧
      ∀ Q : ℝ, ∀ᶠ n : ℕ in atTop, 0 < n ∧ τ+(M*((c:ℝ)+P)+τ)*Q/n < e := by
  have hlim : Tendsto (fun c : ℕ => D*P/(c:ℝ)+(e/2)/((c:ℝ)*B)) atTop (𝓝 0) := by
    have hc := tendsto_natCast_atTop_atTop (R := ℝ)
    have h₁ : Tendsto (fun c : ℕ => D*P/(c:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hc
    have h₂ : Tendsto (fun c : ℕ => (e/2)/((c:ℝ)*B)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hc.atTop_mul_const hB)
    simpa using h₁.add h₂
  filter_upwards [eventually_gt_atTop (0:ℕ),hlim.eventually (gt_mem_nhds he)] with c hc hh
  refine ⟨hc,fun τ _hτ hτe => ⟨?_,?_⟩⟩
  · have hcR : 0 < (c:ℝ) := by exact_mod_cast hc
    exact (add_le_add_right (div_le_div_of_nonneg_right hτe.le (mul_pos hcR hB).le) _).trans_lt hh
  · intro Q
    have hlimn : Tendsto (fun n : ℕ => τ+(M*((c:ℝ)+P)+τ)*Q/(n:ℝ)) atTop (𝓝 τ) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
          Tendsto (fun n : ℕ => (M*((c:ℝ)+P)+τ)*Q/(n:ℝ)) atTop (𝓝 0))
    exact (eventually_gt_atTop (0:ℕ)).and (hlimn.eventually (gt_mem_nhds (by linarith)))

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PhysicalJets ===
section

namespace OAI

/-! Finite passage geometry families, physical charts, and all-jet bounds. -/

section

/-! Bookkeeping for an ACTUAL geometric passage family. All fields are produced
by the unconditional neutral/signal theorems, not assumed as a main theorem
interface. This keeps the geometric data attached during finite iteration. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public structure PassageGeometryFamily (V : ℝ → ℝ) where
  c : ℕ
  c_pos : 0 < c
  Δ : ℕ → ℝ
  H : ℕ → UnitAddCircle → UnitAddCircle
  J : UnitAddCircle → ℝ
  J₀ : ℝ → ℝ
  Jmatch : ∀ x : ℝ, J (x:UnitAddCircle) = J₀ x
  Jcontinuous : Continuous J
  delta_bound : ∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹
  delta_tendsto : Tendsto Δ atTop (𝓝 0)
  Hcontinuous : ∀ n, Continuous (H n)
  Hformula : ∀ n (x : ℝ), H n (x:UnitAddCircle) =
    ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+V t)+Δ n*x):UnitAddCircle)
  geometry : ∀ n : ℕ, let σ := fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)
    Smooth (torusPassage (H n) σ) ∧ Smooth (torusPassage (H n) σ).symm ∧
      MeasurePreserving (torusPassage (H n) σ) μ μ
  graph : ∀ n, 0 < n → ∀ x : Cover,
    torusPassage (H n) (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle)) (project x) =
      project (passageFamily (fun t => (c:ℝ)+V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
    (torusPassage (H n) (fun a => (((1+J a/n)/n:ℝ):UnitAddCircle))).symm (project x) =
      project (passageFamily (fun t => (c:ℝ)+V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)
  convergence : ∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
    TendstoUniformlyOn
      (fun (n : ℕ) x => iteratedFDeriv ℝ d
        (passageFamily (fun t => (c:ℝ)+V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
      (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+V (y 1)),y 1,y 2]) x)
      atTop K

namespace PassageGeometryFamily
variable {V : ℝ → ℝ} (g : PassageGeometryFamily V)
public def sigma (n : ℕ) (a : UnitAddCircle) : UnitAddCircle := (((1+g.J a/n)/n:ℝ):UnitAddCircle)
public def scale (B : ℝ) (n : ℕ) : ℝ := (n:ℝ)*g.c*B
lemma scale_pos {B : ℝ} (hB : 0 < B) {n : ℕ} (hn : 0 < n) : 0 < g.scale B n := by
  unfold scale
  exact mul_pos (mul_pos (by exact_mod_cast hn) (by exact_mod_cast g.c_pos)) hB
lemma sigma_continuous (n : ℕ) : Continuous (g.sigma n) :=
  (AddCircle.continuous_mk' 1).comp ((continuous_const.add (g.Jcontinuous.div_const _)).div_const _)
end PassageGeometryFamily

/-- The linked support displacement of an actual next state. The old support
point is shared by the index and every temporal comparison. -/
public def StateTracks {ι κ : Type*} (F : PassagePackets ι) (G : PassagePackets κ)
    (parent : κ → ι) (B B' η : ℝ) : Prop :=
  ∀ i, ∃ x ∈ F.core (parent i),
    |(G.m i:ℝ)/B'-(F.m (parent i):ℝ)/B| < η ∧
    ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
      ((F.m (parent i):ℝ)*F.V x:UnitAddCircle) < η

lemma StateTracks.density {ι κ : Type*} {F : PassagePackets ι} {G : PassagePackets κ}
    {parent : κ → ι} {B B' η : ℝ} (h : StateTracks F G parent B B' η) :
    ∀ j z, G.density j z ≠ 0 → ∃ x ∈ F.core (parent j),
      |(G.m j:ℝ)/B'-(F.m (parent j):ℝ)/B| < η ∧
      dist z ((F.m (parent j):ℝ)*F.V x:UnitAddCircle) < η := by
  intro j z hz
  obtain ⟨x,hx,ha,ht⟩ := h j
  obtain ⟨y,_hy,he⟩ := G.density_support j hz
  exact ⟨x,hx,ha,he ▸ ht y⟩

lemma StateTracks.mono {ι κ : Type*} {F : PassagePackets ι} {G : PassagePackets κ}
    {parent : κ → ι} {B B' η η' : ℝ} (h : StateTracks F G parent B B' η) (hh : η ≤ η') :
    StateTracks F G parent B B' η' := by
  intro i
  obtain ⟨x,hx,ha,ht⟩ := h i
  exact ⟨x,hx,ha.trans_le hh,fun y => (ht y).trans_le hh⟩

lemma StateTracks.trans {ι κ ν : Type*} {F : PassagePackets ι} {G : PassagePackets κ}
    {K : PassagePackets ν} {p : κ → ι} {q : ν → κ} {B B' B'' η η' : ℝ}
    (h : StateTracks F G p B B' η) (h' : StateTracks G K q B' B'' η') :
    StateTracks F K (p ∘ q) B B'' (η+η') := by
  intro i
  obtain ⟨x,hx,ha,ht⟩ := h (q i)
  obtain ⟨y,_hy,hb,hs⟩ := h' i
  refine ⟨x,hx,?_,?_⟩
  · have hh := (abs_sub_le ((K.m i:ℝ)/B'') ((G.m (q i):ℝ)/B') ((F.m (p (q i)):ℝ)/B))
    calc
      _ ≤ |(K.m i:ℝ)/B''-(G.m (q i):ℝ)/B'|+|(G.m (q i):ℝ)/B'-(F.m (p (q i)):ℝ)/B| := hh
      _ < η'+η := add_lt_add hb ha
      _ = η+η' := add_comm _ _
  · intro z
    calc
      _ ≤ dist ((K.m i:ℝ)*K.V z:UnitAddCircle) ((G.m (q i):ℝ)*G.V y:UnitAddCircle)+
        dist ((G.m (q i):ℝ)*G.V y:UnitAddCircle) ((F.m (p (q i)):ℝ)*F.V x:UnitAddCircle) := dist_triangle _ _ _
      _ < η'+η := add_lt_add (hs z) (ht y)
      _ = η+η' := add_comm _ _

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

namespace PassageGeometryFamily
variable {V : ℝ → ℝ} (g : PassageGeometryFamily V)

/-- Smoothness of the retained speed recovers smoothness of the actual jitter;
no additional regularity hypothesis on a passage is needed. -/
lemma smooth_jitter_of_output {ι : Type*} (G : PassagePackets ι) {n : ℕ}
    (hn : 0 < n) (hG : G.V = fun x => (1+g.J₀ x/n)/n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀ := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have he : g.J₀ = fun x => (n:ℝ)*((n:ℝ)*G.V x-1) := by
    funext x
    rw [hG]
    field_simp
    ring
  rw [he]
  exact contDiff_const.mul ((contDiff_const.mul G.smooth_speed).sub contDiff_const)

/-- The integer carrier contributes only a deck translation. Removing it
makes the limit the literal old twist lift, including at derivative order 0. -/
public def correctedFamily (r : ℝ) (p : ℝ × ℝ) (x : Cover) : Cover :=
  passageFamily (fun t => (g.c:ℝ)+V t) g.J₀ r p x - ![r*(g.c:ℝ),0,0]

lemma correctedFamily_zero (r : ℝ) : g.correctedFamily r (0,0) =
    fun x : Cover => ![x 0+r*V (x 1),x 1,x 2] := by
  funext x
  rw [correctedFamily,passageFamily_zero]
  ext i
  fin_cases i <;> simp
  ring

lemma correctedFamily_smooth (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀) (r : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : (ℝ × ℝ) × Cover => g.correctedFamily r p.1 p.2) :=
  (smooth_passageFamily (contDiff_const.add hV) hJ r).sub contDiff_const

/-- Every spatial jet still converges after an arbitrary fixed smooth change
of physical coordinates. Both signs of the map use this same theorem. -/
lemma physical_jets_tendsto (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀)
    {A B : Cover → Cover} (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (r : ℝ) {K : Set Cover} (hK : IsCompact K) (d : ℕ) :
    TendstoUniformlyOn
      (fun (n : ℕ) x => iteratedFDeriv ℝ d
        (fun y => B (g.correctedFamily r ((n:ℝ)⁻¹,g.Δ n) (A y))) x)
      (fun x => iteratedFDeriv ℝ d
        (fun y => B ![A y 0+r*V (A y 1),A y 1,A y 2]) x) atTop K := by
  have hs := hB.comp ((g.correctedFamily_smooth hV hJ r).comp
    (contDiff_fst.prodMk (hA.comp contDiff_snd)))
  have ht := smooth_parameter_jets_tendsto hs (0,0) hK d
  have he (x : Cover) : g.correctedFamily r (0,0) (A x) =
      ![A x 0+r*V (A x 1),A x 1,A x 2] := congrFun (g.correctedFamily_zero r) (A x)
  change TendstoUniformlyOn
    (fun a x => iteratedFDeriv ℝ d (fun y => B (g.correctedFamily r a (A y))) x)
    (fun x => iteratedFDeriv ℝ d (fun y => B (g.correctedFamily r (0,0) (A y))) x)
    (𝓝 (0,0)) K at ht
  simp only [he] at ht
  exact fun U hU => (passage_parameters_tendsto g.delta_bound).eventually (ht U hU)

/-- Any finite list of physical smooth seminorm restrictions can be imposed
before selecting the passage integer, simultaneously for map and inverse. -/
lemma eventually_physical_jets {ι : Type*} [Fintype ι]
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hJ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g.J₀)
    {A B : Cover → Cover} (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A)
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (r : ι → ℝ) (K : ι → Set Cover) (hK : ∀ i, IsCompact (K i)) (d : ι → ℕ)
    (ε : ι → ℝ) (he : ∀ i, 0 < ε i) :
    ∀ᶠ n : ℕ in atTop, ∀ i x, x ∈ K i →
      dist (iteratedFDeriv ℝ (d i)
        (fun y => B (g.correctedFamily (r i) ((n:ℝ)⁻¹,g.Δ n) (A y))) x)
        (iteratedFDeriv ℝ (d i)
          (fun y => B ![A y 0+r i*V (A y 1),A y 1,A y 2]) x) < ε i := by
  apply eventually_all.2
  intro i
  simpa only [dist_comm] using (Metric.tendstoUniformlyOn_iff.1 (g.physical_jets_tendsto hV hJ hA hB
    (r i) (hK i) (d i))) (ε i) (he i)

end PassageGeometryFamily
end ThreeTorus
end
end

section

/-! Global smooth cover charts with independently chosen deck representatives
for the two signs. This makes the corrected physical passage lift compatible
with further coordinate changes, rather than losing the integer carrier. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public def tripleProject (x : Cover) : TripleTorus := torusTriple (project x)

public def coverTwist (V : ℝ → ℝ) (r : ℝ) (x : Cover) : Cover :=
  ![x 0+r*V (x 1),x 1,x 2]

public def coverChart (h : ℝ → ℝ) (x : Cover) : Cover := ![x 1,x 2,x 0-h (x 1)]
public def coverChartInv (h : ℝ → ℝ) (x : Cover) : Cover := ![x 2+h (x 0),x 0,x 1]

public def coverDeck (k : ℤ) (x : Cover) : Cover := ![x 0+(k:ℝ),x 1,x 2]

lemma smooth_coverChart {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coverChart h) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [coverChart] <;> fun_prop

lemma smooth_coverChartInv {h : ℝ → ℝ}
    (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coverChartInv h) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [coverChartInv] <;> fun_prop

lemma smooth_coverDeck (k : ℤ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coverDeck k) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [coverDeck] <;> fun_prop

lemma tripleProject_coverDeck (k : ℤ) (x : Cover) : tripleProject (coverDeck k x) = tripleProject x := by
  change (((x 0+(k:ℝ):ℝ):UnitAddCircle),(x 1:UnitAddCircle),(x 2:UnitAddCircle)) = _
  rw [AddCircle.coe_add]
  have hz : ((k:ℝ):UnitAddCircle) = 0 := by
    rw [← mul_one (k:ℝ),← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [hz,add_zero]
  rfl

lemma coverChart_graph {h : ℝ → ℝ} {H : UnitAddCircle → UnitAddCircle}
    (hH : ∀ x : ℝ, H (x:UnitAddCircle) = (h x:UnitAddCircle)) (x : Cover) :
    tripleProject (coverChart h x) = passageChart H (tripleProject x) := by
  change ((x 1:UnitAddCircle),(x 2:UnitAddCircle),((x 0-h (x 1):ℝ):UnitAddCircle)) =
    ((x 1:UnitAddCircle),(x 2:UnitAddCircle),(x 0:UnitAddCircle)+(-H (x 1:UnitAddCircle)))
  rw [AddCircle.coe_sub,hH,sub_eq_add_neg]

lemma coverChartInv_graph {h : ℝ → ℝ} {H : UnitAddCircle → UnitAddCircle}
    (hH : ∀ x : ℝ, H (x:UnitAddCircle) = (h x:UnitAddCircle)) (x : Cover) :
    tripleProject (coverChartInv h x) = (passageChart H).symm (tripleProject x) := by
  change (((x 2+h (x 0):ℝ):UnitAddCircle),(x 0:UnitAddCircle),(x 1:UnitAddCircle)) =
    ((x 2:UnitAddCircle)-(-H (x 0:UnitAddCircle)),(x 0:UnitAddCircle),(x 1:UnitAddCircle))
  rw [AddCircle.coe_add,hH,sub_neg_eq_add]

public structure PhysicalFrame where
  chart : Equiv.Perm TripleTorus
  forward : Cover → Cover
  backward : ℤ → Cover → Cover
  forward_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) forward
  backward_smooth : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (backward k)
  forward_graph : ∀ x, tripleProject (forward x) = chart (tripleProject x)
  backward_graph : ∀ k x, tripleProject (backward k x) = chart.symm (tripleProject x)

namespace PhysicalFrame

public def ident : PhysicalFrame where
  chart := Equiv.refl _
  forward := id
  backward := fun _ => id
  forward_smooth := contDiff_id
  backward_smooth := fun _ => contDiff_id
  forward_graph := fun _ => rfl
  backward_graph := fun _ _ => rfl

public def mapLift (F : PhysicalFrame) (V : ℝ → ℝ) (k : ℤ) : Cover → Cover :=
  F.backward k ∘ coverTwist V (k:ℝ) ∘ F.forward

lemma mapLift_smooth (F : PhysicalFrame) {V : ℝ → ℝ}
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (k : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F.mapLift V k) := by
  apply (F.backward_smooth k).comp
  apply ContDiff.comp _ F.forward_smooth
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [coverTwist] <;> fun_prop

end PhysicalFrame

namespace PassageGeometryFamily
variable {V : ℝ → ℝ} (g : PassageGeometryFamily V)

public def primitive (n : ℕ) (x : ℝ) : ℝ := ∫ t in 0..x, (n:ℝ)*((g.c:ℝ)+V t+g.Δ n)

lemma primitive_smooth (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g.primitive n) :=
  contDiff_real_primitive (contDiff_const.mul ((contDiff_const.add hV).add contDiff_const))

lemma primitive_matches (hV : Continuous V) (n : ℕ) (x : ℝ) :
    g.H n (x:UnitAddCircle) = (g.primitive n x:UnitAddCircle) := by
  rw [g.Hformula,primitive,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun t => (g.c:ℝ)+V t) (g := fun _ => g.Δ n) ((continuous_const.add hV : Continuous (fun t => (g.c:ℝ)+V t)).intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x)]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (g.Δ n) x]

lemma chart_twist_chartInv (hV : Continuous V) {n : ℕ} (hn : 0 < n) (r : ℝ) (x : Cover) :
    coverChartInv (g.primitive n) (coverTwist (fun a => (1+g.J₀ a/n)/n) r
      (coverChart (g.primitive n) x)) =
      passageFamily (fun t => (g.c:ℝ)+V t) g.J₀ r ((n:ℝ)⁻¹,g.Δ n) x := by
  have hi := passageFamily_increment (v := fun t => (g.c:ℝ)+V t) (J := g.J₀) (continuous_const.add hV) hn (g.Δ n) r (x 1) (x 2)
  have he (a : ℝ) : (1+g.J₀ a/n)/n = (n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ a := by
    simp only [div_eq_mul_inv]
    ring
  have hs : r*((n:ℝ)⁻¹+(n:ℝ)⁻¹^2*g.J₀ (x 2)) =
      r*(n:ℝ)⁻¹*(1+(n:ℝ)⁻¹*g.J₀ (x 2)) := by ring
  ext i
  fin_cases i
  · dsimp [coverChartInv,coverChart,coverTwist,passageFamily,primitive]
    rw [he]
    linarith [hi]
  · dsimp [coverChartInv,coverChart,coverTwist,passageFamily]
    rw [he,hs]
  · rfl

end PassageGeometryFamily

namespace PhysicalFrame

public def next (F : PhysicalFrame) {V : ℝ → ℝ} (g : PassageGeometryFamily V)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) (n : ℕ) : PhysicalFrame where
  chart := F.chart.trans (passageChart (g.H n))
  forward := coverChart (g.primitive n) ∘ F.forward
  backward := fun k => F.backward k ∘ coverDeck (-k*(g.c:ℤ)) ∘ coverChartInv (g.primitive n)
  forward_smooth := (smooth_coverChart (g.primitive_smooth hV n)).comp F.forward_smooth
  backward_smooth := fun k => (F.backward_smooth k).comp ((smooth_coverDeck _).comp
    (smooth_coverChartInv (g.primitive_smooth hV n)))
  forward_graph := by
    intro x
    dsimp only [Function.comp_apply,Equiv.trans_apply]
    rw [coverChart_graph (g.primitive_matches hV.continuous n),F.forward_graph]
  backward_graph := by
    intro k x
    dsimp only [Function.comp_apply,Equiv.symm_trans_apply]
    rw [F.backward_graph,tripleProject_coverDeck,coverChartInv_graph (g.primitive_matches hV.continuous n)]

lemma next_mapLift (F : PhysicalFrame) {V : ℝ → ℝ} (g : PassageGeometryFamily V)
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (F.next g hV n).mapLift (fun a => (1+g.J₀ a/n)/n) k =
      fun x => F.backward k (g.correctedFamily (k:ℝ) ((n:ℝ)⁻¹,g.Δ n) (F.forward x)) := by
  funext x
  change F.backward k (coverDeck (-k*(g.c:ℤ))
    (coverChartInv (g.primitive n) (coverTwist _ (k:ℝ) (coverChart (g.primitive n) (F.forward x))))) = _
  rw [g.chart_twist_chartInv hV.continuous hn]
  congr 1
  ext i
  fin_cases i <;> simp [coverDeck,PassageGeometryFamily.correctedFamily,sub_eq_add_neg]

end PhysicalFrame
end ThreeTorus
end
end

section

/-! Finite summation and composition estimates in the original physical L².
These let the literal per-packet passages be assembled without replacing their
vectors by independent spectral models. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public def physicalError (f g : TripleTorus → ℂ) : ℝ :=
  ∫ x, ‖f x-g x‖^2 ∂tripleVolume

lemma physicalError_integrable {f g : TripleTorus → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => ‖f x-g x‖^2) tripleVolume :=
  ((hf.sub hg).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma physicalError_nonneg (f g : TripleTorus → ℂ) : 0 ≤ physicalError f g :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma physicalError_chart {H : UnitAddCircle → UnitAddCircle} (hH : Measurable H)
    (f g : TripleTorus → ℂ) :
    physicalError (f ∘ passageChart H) (g ∘ passageChart H) = physicalError f g :=
  integral_passageChart hH (fun x => ‖f x-g x‖^2)

lemma physicalError_triangle {f g h : TripleTorus → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    physicalError f h ≤ 2*physicalError f g+2*physicalError g h := by
  have hp x : ‖f x-h x‖^2 ≤ 2*‖f x-g x‖^2+2*‖g x-h x‖^2 := by
    have hn : ‖f x-h x‖^2 ≤ (‖f x-g x‖+‖g x-h x‖)^2 := by
      gcongr
      simpa only [dist_eq_norm] using dist_triangle (f x) (g x) (h x)
    nlinarith [sq_nonneg (‖f x-g x‖-‖g x-h x‖)]
  unfold physicalError
  calc
    _ ≤ ∫ x, 2*‖f x-g x‖^2+2*‖g x-h x‖^2 ∂tripleVolume :=
      integral_mono (physicalError_integrable hf hh)
        (((physicalError_integrable hf hg).const_mul 2).add ((physicalError_integrable hg hh).const_mul 2)) hp
    _ = _ := by
      rw [integral_add ((physicalError_integrable hf hg).const_mul 2)
        ((physicalError_integrable hg hh).const_mul 2),integral_const_mul,integral_const_mul]

lemma physicalError_sum {ι : Type*} [Fintype ι] {f g : ι → TripleTorus → ℂ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    physicalError (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) ≤
      (Fintype.card ι:ℝ)*(∑ i, physicalError (f i) (g i)) := by
  have he x : (∑ i, f i x)-(∑ i, g i x) = ∑ i, (f i x-g i x) :=
    (Finset.sum_sub_distrib _ _).symm
  have hp x : ‖(∑ i, f i x)-(∑ i, g i x)‖^2 ≤
      (Fintype.card ι:ℝ)*(∑ i, ‖f i x-g i x‖^2) := by
    rw [he]
    calc
      _ ≤ (∑ i, ‖f i x-g i x‖)^2 := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ _ := by simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i x-g i x‖))
  unfold physicalError
  calc
    _ ≤ ∫ x, (Fintype.card ι:ℝ)*(∑ i, ‖f i x-g i x‖^2) ∂tripleVolume :=
      integral_mono
        (physicalError_integrable (continuous_finsetSum _ (fun i _ => hf i))
          (continuous_finsetSum _ (fun i _ => hg i)))
        ((integrable_finsetSum _ (fun i _ => physicalError_integrable (hf i) (hg i))).const_mul _) hp
    _ = _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => physicalError_integrable (hf i) (hg i))]

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.BlockMoments ===
section

namespace OAI

/-! Finite-color moment laws, binomial estimates, and phase expansion. -/

section
noncomputable section
open scoped BigOperators
namespace ThreeTorus

lemma binomial_quadratic_remainder (n : ℕ) (y : ℝ) :
    |(1+y)^n-1-(n:ℝ)*y| ≤ (n:ℝ)^2/2*y^2*(1+|y|)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 ≤ |y| := abs_nonneg y
    have hp : 1 ≤ (1+|y|)^(n+1) := one_le_pow₀ (by linarith)
    have hid : (1+y)^(n+1)-1-((n+1:ℕ):ℝ)*y =
        (1+y)*((1+y)^n-1-(n:ℝ)*y)+(n:ℝ)*y^2 := by
      rw [pow_succ]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(1+y)*((1+y)^n-1-(n:ℝ)*y)|+|(n:ℝ)*y^2| := abs_add_le _ _
      _ = |1+y| *|(1+y)^n-1-(n:ℝ)*y|+(n:ℝ)*y^2 := by
        rw [abs_mul, show |(n:ℝ)*y^2| = (n:ℝ)*y^2 from
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
      _ ≤ (1+|y|)*((n:ℝ)^2/2*y^2*(1+|y|)^n)+(n:ℝ)*y^2 := by
        gcongr
        simpa only [abs_one] using abs_add_le (1:ℝ) y
      _ = (n:ℝ)^2/2*y^2*(1+|y|)^(n+1)+(n:ℝ)*y^2 := by rw [pow_succ]; ring
      _ ≤ ((n+1:ℕ):ℝ)^2/2*y^2*(1+|y|)^(n+1) := by
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hp (mul_nonneg hn (sq_nonneg y))
        have hz : 0 ≤ y^2*(1+|y|)^(n+1) := by positivity
        push_cast
        nlinarith

lemma binomial_exponential_remainder (n : ℕ) (y : ℝ) :
    |(1+y)^n-1-(n:ℝ)*y| ≤ ((n:ℝ)*|y|)^2/2*Real.exp ((n:ℝ)*|y|) := by
  have he : (1+|y|)^n ≤ Real.exp ((n:ℝ)*|y|) := by
    calc
      _ ≤ (Real.exp |y|)^n := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp |y|]
      _ = _ := by rw [← Real.exp_nat_mul]
  calc
    _ ≤ (n:ℝ)^2/2*y^2*(1+|y|)^n := binomial_quadratic_remainder n y
    _ ≤ (n:ℝ)^2/2*y^2*Real.exp ((n:ℝ)*|y|) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [mul_pow,sq_abs]; ring

end ThreeTorus
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology ComplexConjugate
namespace ThreeTorus

public abbrev phaseHaar : Measure UnitAddCircle := AddCircle.haarAddCircle
public abbrev phaseProduct (n : ℕ) : Measure (Fin n → UnitAddCircle) :=
  Measure.pi (fun _ => phaseHaar)

private lemma integrable_circle {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f phaseHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public def blockFactor (ell : ℝ) (a : ℂ) (z : UnitAddCircle) : ℝ :=
  1+2*ell*(a*conj (fourier 1 z)).re

public def blockFactorC (ell : ℝ) (a : ℂ) (z : UnitAddCircle) : ℂ :=
  1+(ell:ℂ)*a*fourier (-1) z+(ell:ℂ)*conj a*fourier 1 z

lemma blockFactor_cast (ell : ℝ) (a : ℂ) (z : UnitAddCircle) :
    (blockFactor ell a z : ℂ) = blockFactorC ell a z := by
  rw [blockFactorC, fourier_neg]
  apply Complex.ext <;> simp [blockFactor, mul_re, mul_im] <;> ring

lemma continuous_blockFactor (ell : ℝ) (a : ℂ) : Continuous (blockFactor ell a) := by
  unfold blockFactor
  fun_prop

lemma continuous_blockFactorC (ell : ℝ) (a : ℂ) : Continuous (blockFactorC ell a) := by
  unfold blockFactorC
  fun_prop

lemma blockFactor_bounds {ell : ℝ} (hell : 0 ≤ ell) (a : ℂ) (z : UnitAddCircle) :
    1-2*ell*‖a‖ ≤ blockFactor ell a z ∧ blockFactor ell a z ≤ 1+2*ell*‖a‖ := by
  have hz : ‖fourier 1 z‖ = 1 := Circle.norm_coe _
  have he : |(a*conj (fourier 1 z)).re| ≤ ‖a‖ := by
    simpa only [norm_mul, norm_conj, hz, mul_one] using abs_re_le_norm (a*conj (fourier 1 z))
  obtain ⟨hl,hr⟩ := abs_le.mp he
  change 1-2*ell*‖a‖ ≤ 1+2*ell*(a*conj (fourier 1 z)).re ∧ 1+2*ell*(a*conj (fourier 1 z)).re ≤ 1+2*ell*‖a‖
  constructor <;> nlinarith

lemma integral_phase_character (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z ∂phaseHaar) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    exact integral_eq_zero_of_add_right_eq_neg (μ := phaseHaar)
      (fourier_add_half_inv_index hk (by norm_num))

lemma integral_character_blockFactorC (ell : ℝ) (a : ℂ) (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z * blockFactorC ell a z ∂phaseHaar) =
      (if k = 0 then 1 else 0)+(ell:ℂ)*a*(if k = 1 then 1 else 0)+
        (ell:ℂ)*conj a*(if k = -1 then 1 else 0) := by
  have he (z : UnitAddCircle) : fourier k z*blockFactorC ell a z =
      fourier k z+(ell:ℂ)*a*fourier (k-1) z+(ell:ℂ)*conj a*fourier (k+1) z := by
    rw [show k-1 = k+(-1) by omega, fourier_add, fourier_add]
    dsimp [blockFactorC]
    ring
  simp_rw [he]
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
  · simp only [integral_phase_character, sub_eq_zero, add_eq_zero_iff_eq_neg]
  all_goals
    apply integrable_circle
    fun_prop

lemma integral_blockFactorC (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactorC ell a z ∂phaseHaar) = 1 := by
  simpa using integral_character_blockFactorC ell a 0

lemma integral_blockFactor (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactor ell a z ∂phaseHaar) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [blockFactor_cast]
  exact integral_blockFactorC ell a

lemma integral_blockFactorC_mul (ell : ℝ) (a b : ℂ) :
    (∫ z, blockFactorC ell a z * blockFactorC ell b z ∂phaseHaar) =
      1+(ell:ℂ)^2*(a*conj b+conj a*b) := by
  have he (z : UnitAddCircle) : blockFactorC ell a z*blockFactorC ell b z =
      blockFactorC ell b z + ((ell:ℂ)*a)*(fourier (-1) z*blockFactorC ell b z) +
        ((ell:ℂ)*conj a)*(fourier 1 z*blockFactorC ell b z) := by
    dsimp [blockFactorC]; ring
  simp_rw [he]
  rw [integral_add,integral_add,integral_const_mul,integral_const_mul]
  · rw [integral_blockFactorC,integral_character_blockFactorC,integral_character_blockFactorC]
    norm_num
    ring
  all_goals
    apply integrable_circle
    unfold blockFactorC
    fun_prop

lemma integral_blockFactor_mul (ell : ℝ) (a b : ℂ) :
    (∫ z, blockFactor ell a z * blockFactor ell b z ∂phaseHaar) =
      1+2*ell^2*(a*conj b).re := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_mul, blockFactor_cast]
  rw [integral_blockFactorC_mul]
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

public def blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) (z : Fin n → UnitAddCircle) : ℝ :=
  ∏ i, blockFactor ell a (z i)

lemma integral_blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) :
    (∫ z, blockProduct n ell a z ∂phaseProduct n) = 1 := by
  unfold blockProduct
  rw [integral_fintype_prod_eq_pow]
  simp only [integral_blockFactor,one_pow]

lemma integral_blockProduct_mul (n : ℕ) (ell : ℝ) (a b : ℂ) :
    (∫ z, blockProduct n ell a z*blockProduct n ell b z ∂phaseProduct n) =
      (1+2*ell^2*(a*conj b).re)^n := by
  unfold blockProduct
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_pow (fun z => blockFactor ell a z*blockFactor ell b z),
    integral_blockFactor_mul,Fintype.card_fin]

lemma blockProduct_nonneg (n : ℕ) {ell : ℝ} (hell : 0 ≤ ell) (a : ℂ)
    (ha : 2*ell*‖a‖ ≤ 1) (z : Fin n → UnitAddCircle) : 0 ≤ blockProduct n ell a z := by
  apply Finset.prod_nonneg
  intro i _
  linarith [(blockFactor_bounds hell a (z i)).1]

lemma square_root_polynomial_bound {x : ℝ} (hx : 0 ≤ x) :
    1+(x-1)/2-(x-1)^2 ≤ Real.sqrt x := by
  have hs := Real.sq_sqrt hx
  have hp : 0 ≤ (Real.sqrt x-1)^2*((Real.sqrt x)^2+2*Real.sqrt x+1/2) := by positivity
  nlinarith [Real.sqrt_nonneg x]

lemma continuous_blockProduct (n : ℕ) (ell : ℝ) (a : ℂ) :
    Continuous (blockProduct n ell a) := by
  unfold blockProduct blockFactor
  fun_prop

private lemma integrable_phaseProduct {n : ℕ} {f : (Fin n → UnitAddCircle) → ℝ}
    (hf : Continuous f) : Integrable f (phaseProduct n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public def blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ)
    (z : Fin n → UnitAddCircle) : ℝ := ∑ r, t r * blockProduct n ell (a r) z

lemma continuous_blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    Continuous (blockMixture t a n ell) := by
  unfold blockMixture
  apply continuous_finsetSum
  intro r _
  exact continuous_const.mul (continuous_blockProduct n ell (a r))

lemma integral_blockMixture {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    (∫ z, blockMixture t a n ell z ∂phaseProduct n) = ∑ r, t r := by
  unfold blockMixture
  rw [integral_finsetSum]
  · simp only [integral_const_mul,integral_blockProduct,mul_one]
  · intro r _
    exact (integrable_phaseProduct (continuous_blockProduct n ell (a r))).const_mul (t r)

lemma integral_blockMixture_sq {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) (n : ℕ) (ell : ℝ) :
    (∫ z, (blockMixture t a n ell z)^2 ∂phaseProduct n) =
      ∑ r, ∑ s, t r*t s*(1+2*ell^2*(a r*conj (a s)).re)^n := by
  have he (z : Fin n → UnitAddCircle) : (blockMixture t a n ell z)^2 =
      ∑ r, ∑ s, (t r*t s)*(blockProduct n ell (a r) z*blockProduct n ell (a s) z) := by
    simp only [blockMixture,pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    rw [integral_finsetSum]
    · simp only [integral_const_mul,integral_blockProduct_mul]
    · intro s _
      apply integrable_phaseProduct
      exact continuous_const.mul ((continuous_blockProduct n ell (a r)).mul (continuous_blockProduct n ell (a s)))
  · intro r _
    apply integrable_phaseProduct
    apply continuous_finsetSum
    intro s _
    exact continuous_const.mul ((continuous_blockProduct n ell (a r)).mul (continuous_blockProduct n ell (a s)))

lemma integral_blockMixture_variance {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    (n : ℕ) (ell : ℝ) (ht : ∑ r, t r = 1) :
    (∫ z, (blockMixture t a n ell z-1)^2 ∂phaseProduct n) =
      (∑ r, ∑ s, t r*t s*(1+2*ell^2*(a r*conj (a s)).re)^n)-1 := by
  have hc := continuous_blockMixture t a n ell
  have hi := integrable_phaseProduct hc
  have hi2 := integrable_phaseProduct (hc.pow 2)
  simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2-2*x+1 by intro x; ring]
  have hd : Integrable (fun z => (blockMixture t a n ell z)^2-2*blockMixture t a n ell z) (phaseProduct n) := hi2.sub (hi.const_mul 2)
  rw [integral_add hd (integrable_const (1:ℝ)),
    integral_sub (f := fun z => (blockMixture t a n ell z)^2) (g := fun z => 2*blockMixture t a n ell z) hi2 (hi.const_mul 2), integral_const_mul,
    integral_blockMixture_sq,integral_blockMixture,ht]
  simp
  ring

lemma blockMixture_nonneg {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) {ell : ℝ}
    (hell : 0 ≤ ell) (ht : ∀ r, 0 ≤ t r) (ha : ∀ r, 2*ell*‖a r‖ ≤ 1)
    (z : Fin n → UnitAddCircle) : 0 ≤ blockMixture t a n ell z := by
  exact Finset.sum_nonneg (fun r _ => mul_nonneg (ht r) (blockProduct_nonneg n hell (a r) (ha r) z))

end ThreeTorus
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate
namespace ThreeTorus

lemma weighted_complex_cross {m : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ) :
    (∑ r, ∑ s, t r*t s*(a r*conj (a s)).re) = ‖∑ r, (t r:ℂ)*a r‖^2 := by
  rw [← Complex.ofReal_re (‖∑ r, (t r:ℂ)*a r‖^2), Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

lemma block_pair_bound {n : ℕ} {ell delta : ℝ} (_hd : 0 ≤ delta)
    (hn : (n:ℝ)*ell^2 ≤ delta) {a b : ℂ} (ha : ‖a‖ ≤ 3) (hb : ‖b‖ ≤ 3) :
    (1+2*ell^2*(a*conj b).re)^n ≤ 1+2*(n:ℝ)*ell^2*(a*conj b).re+
      162*Real.exp (18*delta)*delta^2 := by
  have hnorm : |(a*conj b).re| ≤ 9 := by
    calc
      _ ≤ ‖a*conj b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖*‖b‖ := by rw [norm_mul,Complex.norm_conj]
      _ ≤ 3*3 := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hy : (n:ℝ)*|2*ell^2*(a*conj b).re| ≤ 18*delta := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*ell^2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (n:ℝ)*ell^2 by positivity)]
  have he := binomial_exponential_remainder n (2*ell^2*(a*conj b).re)
  have hr : ((n:ℝ)*|2*ell^2*(a*conj b).re|)^2/2*
      Real.exp ((n:ℝ)*|2*ell^2*(a*conj b).re|) ≤ 162*Real.exp (18*delta)*delta^2 := by
    calc
      _ ≤ (18*delta)^2/2*Real.exp (18*delta) := by gcongr
      _ = _ := by ring
  have hle := le_trans (le_abs_self _) (le_trans he hr)
  linarith

lemma blockMixture_variance_bound {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    {ell delta : ℝ} (ht0 : ∀ r, 0 ≤ t r) (ht : ∑ r, t r = 1)
    (ha : ∀ r, ‖a r‖ ≤ 3) (hd : 0 ≤ delta) (hn : (n:ℝ)*ell^2 ≤ delta) :
    (∫ z, (blockMixture t a n ell z-1)^2 ∂phaseProduct n) ≤
      2*delta*‖∑ r, (t r:ℂ)*a r‖^2+162*Real.exp (18*delta)*delta^2 := by
  rw [integral_blockMixture_variance t a n ell ht]
  have he := fun r s => mul_le_mul_of_nonneg_left
    (block_pair_bound hd hn (ha r) (ha s)) (mul_nonneg (ht0 r) (ht0 s))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun s _ => he r s))
  have hmass : (∑ r, ∑ s, t r*t s) = 1 := by
    simp only [← Finset.mul_sum,ht,mul_one]
  have hid : (∑ r, ∑ s, t r*t s*(1+2*(n:ℝ)*ell^2*(a r*conj (a s)).re+
      162*Real.exp (18*delta)*delta^2)) =
      1+2*(n:ℝ)*ell^2*‖∑ r, (t r:ℂ)*a r‖^2+162*Real.exp (18*delta)*delta^2 := by
    rw [← weighted_complex_cross t a]
    have hid' (r s : Fin m) : t r*t s*(1+2*(n:ℝ)*ell^2*(a r*conj (a s)).re+
        162*Real.exp (18*delta)*delta^2) =
        t r*t s + (2*(n:ℝ)*ell^2)*(t r*t s*(a r*conj (a s)).re)+
        (t r*t s)*(162*Real.exp (18*delta)*delta^2) := by ring
    simp_rw [hid',Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    simp only [ht,hmass]
    ring
  rw [hid] at hs
  have hn' := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖∑ r, (t r:ℂ)*a r‖)
  linarith

lemma blockMixture_hellinger_bound {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    {ell delta : ℝ} (hell : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (ht0 : ∀ r, 0 ≤ t r) (ht : ∑ r, t r = 1)
    (ha : ∀ r, ‖a r‖ ≤ 3) (hd : 0 ≤ delta) (hn : (n:ℝ)*ell^2 ≤ delta) :
    1-2*delta*‖∑ r, (t r:ℂ)*a r‖^2-162*Real.exp (18*delta)*delta^2 ≤
      ∫ z, Real.sqrt (blockMixture t a n ell z) ∂phaseProduct n := by
  have hc := continuous_blockMixture t a n ell
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := phaseProduct n)
  have hiv := ((hc.sub (continuous_const (y := (1:ℝ)))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseProduct n)
  have his := (Real.continuous_sqrt.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseProduct n)
  have hp (z : Fin n → UnitAddCircle) : 0 ≤ blockMixture t a n ell z :=
    blockMixture_nonneg t a hell ht0 (fun r => by nlinarith [ha r]) z
  have hl := integral_mono
    (((integrable_const (1:ℝ)).add ((hi.sub (integrable_const (1:ℝ))).div_const 2)).sub hiv)
    his (fun z => square_root_polynomial_bound (hp z))
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Function.comp_apply] at hl
  have he : (∫ z, 1+(blockMixture t a n ell z-1)/2-
      (blockMixture t a n ell z-1)^2 ∂phaseProduct n) =
      1-(∫ z, (blockMixture t a n ell z-1)^2 ∂phaseProduct n) := by
    rw [integral_sub (f := fun z => 1+(blockMixture t a n ell z-1)/2)
      (g := fun z => (blockMixture t a n ell z-1)^2) ((integrable_const (1:ℝ)).add
      ((hi.sub (integrable_const (1:ℝ))).div_const 2)) hiv,
      integral_add (f := fun _ => (1:ℝ)) (g := fun z => (blockMixture t a n ell z-1)/2) (integrable_const (1:ℝ)) ((hi.sub (integrable_const (1:ℝ))).div_const 2),
      integral_div,integral_sub (f := blockMixture t a n ell) (g := fun _ => (1:ℝ)) hi (integrable_const (1:ℝ)),integral_blockMixture,ht]
    simp
  rw [he] at hl
  linarith [blockMixture_variance_bound t a ht0 ht ha hd hn]

lemma block_hellinger_numerical_constant {delta : ℝ} (_hd0 : 0 ≤ delta) (hd : delta ≤ 1/100) :
    2*delta^2+162*Real.exp (18*delta)*delta^2*Real.sqrt 2 ≤ 300*delta^2 := by
  have he : Real.exp (18*delta) ≤ 50/41 := by
    calc
      _ ≤ Real.exp (18/100) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1/(1-18/100) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hs : Real.sqrt 2 ≤ (3:ℝ)/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]
  have hb : 162*Real.exp (18*delta)*delta^2*Real.sqrt 2 ≤
      162*(50/41)*delta^2*(3/2) := by gcongr
  nlinarith [sq_nonneg delta]

end ThreeTorus

noncomputable section
open MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
variable {X : Type*} [MeasurableSpace X] {mu : Measure X} [SigmaFinite mu]

/-- Tensor density on an n-fold product probability space. -/
public def weightedProduct (h : X → ℝ) (n : ℕ) (z : Fin n → X) : ℝ := ∏ i, h (z i)

lemma weightedProduct_one_factor (h : X → ℝ) (g : X → ℂ) {n : ℕ} (i : Fin n)
    (hh : (∫ x, h x ∂mu) = 1) :
    (∫ z, (weightedProduct h n z:ℂ)*g (z i) ∂Measure.pi (fun _ : Fin n => mu)) =
      ∫ x, (h x:ℂ)*g x ∂mu := by
  classical
  have he (z : Fin n → X) : (weightedProduct h n z:ℂ)*g (z i) =
      ∏ k, ((h (z k):ℂ)*(if k=i then g (z k) else 1)) := by
    rw [Finset.prod_mul_distrib]
    simp [weightedProduct]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (fun k x => (h x:ℂ)*(if k=i then g x else 1))]
  have hi (k : Fin n) : (∫ x, (h x:ℂ)*(if k=i then g x else 1) ∂mu) =
      if k=i then ∫ x, (h x:ℂ)*g x ∂mu else 1 := by
    split_ifs <;> simp [integral_complex_ofReal,hh]
  simp_rw [hi]
  simp

lemma weightedProduct_two_centered (h : X → ℝ) (f : X → ℂ) {n : ℕ} (i j : Fin n)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j))
        ∂Measure.pi (fun _ : Fin n => mu)) =
      if i=j then ∫ x, (h x:ℂ)*f x*conj (f x) ∂mu else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    simpa only [mul_assoc] using weightedProduct_one_factor h (fun x => f x*conj (f x)) i hh
  · rw [if_neg hij]
    have he (z : Fin n → X) : (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)) =
        ∏ k, ((h (z k):ℂ)*(if k=i then f (z k) else 1)*(if k=j then conj (f (z k)) else 1)) := by
      rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
      simp [weightedProduct]
    simp_rw [he]
    rw [integral_fintype_prod_eq_prod (fun k x => (h x:ℂ)*(if k=i then f x else 1)*(if k=j then conj (f x) else 1))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [hij] using hf

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure mu]

omit [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma continuous_weightedProduct (h : X → ℝ) (hc : Continuous h) (n : ℕ) :
    Continuous (weightedProduct h n) := by
  unfold weightedProduct
  fun_prop

lemma integral_weightedProduct_centered_sum (h : X → ℝ) (f : X → ℂ) (n : ℕ)
    (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, (weightedProduct h n z:ℂ)*(∑ i, f (z i))
      ∂Measure.pi (fun _ : Fin n => mu)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · simp only [weightedProduct_one_factor h f _ hh,hf,Finset.sum_const_zero]
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (Complex.continuous_ofReal.comp (continuous_weightedProduct h hc n)).mul
      (fc.comp (continuous_apply i))

lemma integral_weightedProduct_centered_sq (h : X → ℝ) (f : X → ℂ) (n : ℕ)
    (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ z, weightedProduct h n z*‖∑ i, f (z i)‖^2
      ∂Measure.pi (fun _ : Fin n => mu)) =
        (n:ℝ) * ∫ x, h x*‖f x‖^2 ∂mu := by
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  have he (z : Fin n → X) : (↑(weightedProduct h n z*‖∑ i, f (z i)‖^2):ℂ) =
      ∑ i, ∑ j, (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)) := by
    push_cast
    rw [← Complex.mul_conj',map_sum]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hi (i j : Fin n) : Integrable
      (fun z => (weightedProduct h n z:ℂ)*f (z i)*conj (f (z j)))
      (Measure.pi (fun _ : Fin n => mu)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((Complex.continuous_ofReal.comp (continuous_weightedProduct h hc n)).mul
      (fc.comp (continuous_apply i))).mul (Complex.continuous_conj.comp (fc.comp (continuous_apply j)))
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hi _ j),weightedProduct_two_centered h f _ _ hh hf]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  push_cast
  rw [mul_assoc,Complex.mul_conj']

end ThreeTorus

noncomputable section
open MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma integral_weighted_norm_sub_sq {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {mu : Measure X} [IsFiniteMeasure mu]
    (h : X → ℝ) (f : X → ℂ) (c : ℂ) (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = c) :
    (∫ x, h x*‖f x-c‖^2 ∂mu) = (∫ x, h x*‖f x‖^2 ∂mu)-‖c‖^2 := by
  have intC {g : X → ℂ} (hg : Continuous g) : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (↑(h x*‖f x-c‖^2):ℂ) =
      (↑(h x*‖f x‖^2):ℂ) - ((h x:ℂ)*f x)*conj c -
      conj ((h x:ℂ)*f x)*c + (h x:ℂ)*(c*conj c) := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj',map_sub,map_mul,Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_add,integral_sub,integral_sub,integral_mul_const,integral_mul_const,
    integral_mul_const,integral_conj,hf,integral_complex_ofReal,integral_complex_ofReal,hh]
  · simp only [mul_comm (conj c) c,Complex.mul_conj']
    push_cast
    ring
  all_goals apply intC; fun_prop

lemma integral_block_centered (ell : ℝ) (a : ℂ) :
    (∫ z, (blockFactor ell a z:ℂ)*(fourier 1 z-(ell:ℂ)*a) ∂phaseHaar) = 0 := by
  have hi := integrable_circle (continuous_blockFactorC ell a)
  simp_rw [blockFactor_cast,mul_sub]
  rw [integral_sub (by apply integrable_circle; unfold blockFactorC; fun_prop) (hi.mul_const _),integral_mul_const]
  have he := integral_character_blockFactorC ell a 1
  norm_num at he
  rw [show (∫ z, blockFactorC ell a z*fourier 1 z ∂phaseHaar) = (ell:ℂ)*a by
    simpa [mul_comm] using he,integral_blockFactorC]
  ring

lemma integral_block_centered_sq (ell : ℝ) (a : ℂ) :
    (∫ z, blockFactor ell a z*‖fourier 1 z-(ell:ℂ)*a‖^2 ∂phaseHaar) =
      1-ell^2*‖a‖^2 := by
  have he := integral_character_blockFactorC ell a 1
  have hm : (∫ z, (blockFactor ell a z:ℂ)*fourier 1 z ∂phaseHaar) = (ell:ℂ)*a := by
    simp_rw [blockFactor_cast]
    simpa [mul_comm] using he
  rw [integral_weighted_norm_sub_sq (blockFactor ell a) (fourier 1) ((ell:ℂ)*a)
    (continuous_blockFactor ell a) ((fourier 1).continuous) (integral_blockFactor ell a) hm]
  simp only [fourier_apply,norm_mul,Circle.norm_coe,one_pow,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_blockFactor]

lemma integral_block_sum_centered (ell : ℝ) (a : ℂ) (n : ℕ) :
    (∫ z, (blockProduct n ell a z:ℂ)*(∑ i, (fourier 1 (z i)-(ell:ℂ)*a))
      ∂phaseProduct n) = 0 := by
  exact integral_weightedProduct_centered_sum (blockFactor ell a)
    (fun z => fourier 1 z-(ell:ℂ)*a) n (continuous_blockFactor ell a)
    (((fourier 1).continuous).sub continuous_const) (integral_blockFactor ell a)
    (integral_block_centered ell a)

lemma integral_block_sum_centered_sq (ell : ℝ) (a : ℂ) (n : ℕ) :
    (∫ z, blockProduct n ell a z*‖∑ i, (fourier 1 (z i)-(ell:ℂ)*a)‖^2
      ∂phaseProduct n) = (n:ℝ)*(1-ell^2*‖a‖^2) := by
  change (∫ z, weightedProduct (blockFactor ell a) n z*‖∑ i, (fourier 1 (z i)-(ell:ℂ)*a)‖^2
      ∂phaseProduct n) = _
  rw [integral_weightedProduct_centered_sq (blockFactor ell a)
    (fun z => fourier 1 z-(ell:ℂ)*a) n (continuous_blockFactor ell a)
    (((fourier 1).continuous).sub continuous_const) (integral_blockFactor ell a)
    (integral_block_centered ell a),integral_block_centered_sq]

public def blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) (z : Fin n → UnitAddCircle) : ℂ :=
  ((n:ℂ)*(ell:ℂ))⁻¹ * ∑ i, (fourier 1 (z i)-(ell:ℂ)*a)

lemma continuous_blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) :
    Continuous (blockEstimatorNoise n ell a) := by
  unfold blockEstimatorNoise
  fun_prop

lemma integral_blockEstimatorNoise (n : ℕ) (ell : ℝ) (a : ℂ) :
    (∫ z, (blockProduct n ell a z:ℂ)*blockEstimatorNoise n ell a z ∂phaseProduct n) = 0 := by
  unfold blockEstimatorNoise
  simp_rw [mul_left_comm (blockProduct n ell a _:ℂ)]
  rw [integral_const_mul,integral_block_sum_centered,mul_zero]

lemma integral_blockEstimatorNoise_sq {n : ℕ} (ell : ℝ) (a : ℂ)
    (hn : n ≠ 0) (he : ell ≠ 0) :
    (∫ z, blockProduct n ell a z*‖blockEstimatorNoise n ell a z‖^2 ∂phaseProduct n) =
      (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) := by
  simp only [blockEstimatorNoise,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,inv_pow,sq_abs]
  simp_rw [mul_left_comm (blockProduct n ell a _) ]
  rw [integral_const_mul,integral_block_sum_centered_sq]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

lemma integral_weighted_norm_add_centered {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {mu : Measure X} [IsFiniteMeasure mu]
    (h : X → ℝ) (f : X → ℂ) (c : ℂ) (hc : Continuous h) (fc : Continuous f)
    (hh : (∫ x, h x ∂mu) = 1) (hf : (∫ x, (h x:ℂ)*f x ∂mu) = 0) :
    (∫ x, h x*‖c+f x‖^2 ∂mu) = ‖c‖^2+(∫ x, h x*‖f x‖^2 ∂mu) := by
  have intC {g : X → ℂ} (hg : Continuous g) : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid (x : X) : (↑(h x*‖c+f x‖^2):ℂ) =
      (h x:ℂ)*(c*conj c)+((h x:ℂ)*f x)*conj c+
      conj ((h x:ℂ)*f x)*c+(↑(h x*‖f x‖^2):ℂ) := by
    push_cast
    rw [← Complex.mul_conj',← Complex.mul_conj',map_add,map_mul,Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp_rw [hid]
  rw [integral_add,integral_add,integral_add,integral_mul_const,integral_mul_const,
    integral_mul_const,integral_conj,hf,integral_complex_ofReal,hh]
  · simp [Complex.mul_conj']
  all_goals apply intC; fun_prop

lemma block_estimator_previous_error {n : ℕ} (ell : ℝ) (a c : ℂ)
    (hn : n ≠ 0) (he : ell ≠ 0) :
    (∫ z, blockProduct n ell a z * ‖c+blockEstimatorNoise n ell a z‖^2 ∂phaseProduct n) =
      ‖c‖^2 + (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) := by
  rw [integral_weighted_norm_add_centered (blockProduct n ell a)
    (blockEstimatorNoise n ell a) c (continuous_blockProduct n ell a)
    (continuous_blockEstimatorNoise n ell a) (integral_blockProduct n ell a)
    (integral_blockEstimatorNoise n ell a),integral_blockEstimatorNoise_sq ell a hn he]

lemma block_estimator_variance_bound {n : ℕ} {ell delta : ℝ} (a : ℂ)
    (hd : 0 < delta) (hn : delta/2 ≤ (n:ℝ)*ell^2) :
    (1-ell^2*‖a‖^2)/((n:ℝ)*ell^2) ≤ 2/delta := by
  have hm : 0 < (n:ℝ)*ell^2 := by linarith
  rw [div_le_div_iff₀ hm hd]
  nlinarith [mul_nonneg (sq_nonneg ell) (sq_nonneg ‖a‖)]

end ThreeTorus

/-! Finite phase tests.  These are integral tests,
not a claim that a one-dimensional diagonal has product distribution. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace FourierTransform
namespace ThreeTorus

lemma circle_fourierCoeff_realIntegral (f : UnitAddCircle → ℂ) (n : ℤ) :
    fourierCoeff f n = ∫ v : ℝ, 𝐞 (-(v*(n : ℝ))) •
      (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => f (x : UnitAddCircle)) v := by
  rw [fourierCoeff_eq_intervalIntegral f n 0]
  simp only [div_one, one_smul, zero_add]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : v ∈ Ioc (0 : ℝ) 1
  · simp only [indicator_of_mem hv, fourier_coe_apply, Circle.smul_def,
      Real.fourierChar_apply, Int.cast_neg, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
    congr 2
    ring
  · simp only [indicator_of_notMem hv, smul_zero]

lemma circle_fourierCoeff_tendsto (f : UnitAddCircle → ℂ) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  change Tendsto (fun n : ℤ => fourierCoeff f n) cofinite (𝓝 0)
  simp_rw [circle_fourierCoeff_realIntegral]
  exact (Real.tendsto_integral_exp_smul_cocompact _).comp Int.tendsto_coe_cofinite

/-- A quantitative last-nonzero-frequency estimate. It admits an arbitrary
additional lower bound at each successive choice of L. -/
lemma separated_frequency_large {n : ℕ} {R D : ℤ} {L ν : Fin n → ℤ}
    (hL : ∀ i, 0 ≤ L i) (hν : ν ≠ 0) (hD : ∀ i, |ν i| ≤ D)
    (hgap : ∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) :
    R < |∑ i, ν i * L i| := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun i => ν i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hh
    apply hν
    ext i
    have : i ∉ s := fun hi => hh ⟨i,hi⟩
    simpa [s] using this
  let j := s.max' hs
  have hj : ν j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hmax (i : Fin n) (hi : j < i) : ν i = 0 := by
    by_contra hh
    have := Finset.le_max' s i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
    exact (not_le_of_gt hi) this
  let t := Finset.univ.filter (fun i : Fin n => i < j)
  have ht : t ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne, Finset.mem_univ i⟩
  have he : (∑ i ∈ Finset.univ.erase j, ν i * L i) = ∑ i ∈ t, ν i * L i := by
    symm
    apply Finset.sum_subset ht
    intro i hi hn
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hij' : ¬ i < j := by simpa [t] using hn
    rw [hmax i (lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm hij)), zero_mul]
  have hsum : (∑ i, ν i * L i) = (∑ i ∈ t, ν i * L i) + ν j * L j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),he]
  have hb : |∑ i ∈ t, ν i * L i| ≤ D * ∑ i ∈ t, L i := by
    calc
      _ ≤ ∑ i ∈ t, |ν i * L i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, D * L i := by
        apply Finset.sum_le_sum
        intro i _hi
        rw [abs_mul,abs_of_nonneg (hL i)]
        exact mul_le_mul_of_nonneg_right (hD i) (hL i)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hj1 : 1 ≤ |ν j| := by have := abs_pos.mpr hj; omega
  have hm : L j ≤ |ν j * L j| := by
    rw [abs_mul,abs_of_nonneg (hL j)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hj1 (hL j)
  have ha := abs_add_le (-(∑ i ∈ t, ν i * L i)) (∑ i, ν i * L i)
  rw [hsum, neg_add_cancel_left, abs_neg] at ha
  have hg := hgap j
  change R + D * ∑ i ∈ t, L i < L j at hg
  rw [hsum]
  omega

/-- Uniform Riemann--Lebesgue bounds for a finite coefficient list. -/
lemma finite_fourierCoeff_bound {ι : Type*} [Finite ι] (c : ι → UnitAddCircle → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℤ, 0 ≤ R ∧ ∀ k : ℤ, R < |k| → ∀ i, ‖fourierCoeff (c i) k‖ < ε := by
  have hh : ∀ᶠ k : ℤ in cofinite, ∀ i, ‖fourierCoeff (c i) k‖ < ε := by
    rw [Filter.eventually_all]
    intro i
    have ht := (circle_fourierCoeff_tendsto (c i)).norm
    exact ht.eventually (gt_mem_nhds (by simpa using hε))
  have hs : {k : ℤ | ¬ ∀ i, ‖fourierCoeff (c i) k‖ < ε}.Finite :=
    Filter.eventually_cofinite.mp hh
  obtain ⟨R,hR⟩ := (hs.image (fun k => |k|)).bddAbove
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  intro k hk
  by_contra hn
  have hb : |k| ≤ R := hR ⟨k,hn,rfl⟩
  omega

local instance : MeasureSpace UnitAddCircle := ⟨phaseHaar⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure phaseHaar)

lemma phase_integral_mFourier {n : ℕ} (ν : Fin n → ℤ) :
    (∫ y : UnitAddTorus (Fin n), UnitAddTorus.mFourier ν y) =
      if ν = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin n))) 0 ν
  simpa only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one,
    eq_comm] using! h

lemma mFourier_diagonal {n : ℕ} (ν L : Fin n → ℤ) (z : UnitAddCircle) :
    UnitAddTorus.mFourier ν (fun i => L i • z) = fourier (∑ i, ν i * L i) z := by
  classical
  have h (s : Finset (Fin n)) :
      (∏ i ∈ s, fourier (ν i) (L i • z)) = fourier (∑ i ∈ s, ν i * L i) z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, fourier_add,ih]
      congr 1
      simp only [fourier_apply,smul_smul]
  exact h Finset.univ

/-- A finite Laurent expression, with coefficients depending measurably on
its original circle variable. -/
public def phaseTest {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (z : UnitAddCircle) (y : UnitAddTorus (Fin n)) : ℂ :=
  ∑ i, c i z * UnitAddTorus.mFourier (ν i) y

lemma integral_phaseTest_independent {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (hc : ∀ i, Integrable (c i) phaseHaar) :
    (∫ z, ∫ y, phaseTest c ν z y ∂volume ∂phaseHaar) =
      ∑ i, if ν i = 0 then ∫ z, c i z ∂phaseHaar else 0 := by
  classical
  have hm (i : ι) : Integrable (UnitAddTorus.mFourier (ν i)) :=
    (UnitAddTorus.mFourier (ν i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (z : UnitAddCircle) : (∫ y, phaseTest c ν z y) =
      ∑ i, if ν i = 0 then c i z else 0 := by
    simp only [phaseTest]
    rw [integral_finsetSum _ (fun i _ => (hm i).const_mul (c i z))]
    simp_rw [integral_const_mul,phase_integral_mFourier]
    apply Finset.sum_congr rfl
    intro i _hi
    split_ifs <;> simp
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _hi
    split_ifs <;> simp
  · intro i _hi
    split_ifs
    · exact hc i
    · exact integrable_zero _ _ _

lemma integral_phaseTest_diagonal {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ)
    (hc : ∀ i, Integrable (c i) phaseHaar) (L : Fin n → ℤ) :
    (∫ z, phaseTest c ν z (fun i => L i • z) ∂phaseHaar) =
      ∑ i, fourierCoeff (c i) (-(∑ j, ν i j * L j)) := by
  simp only [phaseTest,mFourier_diagonal]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _hi
    simp only [fourierCoeff,neg_neg,smul_eq_mul,mul_comm]
  · intro i _hi
    simpa only [smul_eq_mul,mul_comm] using
      (hc i).fourier_smul (∑ j, ν i j * L j)

/-- All of a finite family of phase tests are accurate for every sufficiently
separated positive frequency tuple.  Thus the gaps can be strengthened during
a geometric construction without invalidating earlier tests. -/
lemma finite_phase_test_bounds {κ ι : Type*} [Fintype κ] [Fintype ι] {n : ℕ}
    (c : κ → ι → UnitAddCircle → ℂ) (ν : κ → ι → Fin n → ℤ)
    (hc : ∀ k i, Integrable (c k i) phaseHaar) {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ∀ k, ‖(∫ z, phaseTest (c k) (ν k) z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, phaseTest (c k) (ν k) z y ∂volume ∂phaseHaar)‖ < ε := by
  classical
  let η : ℝ := ε / (Fintype.card ι + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  obtain ⟨R,hR,hbound⟩ := finite_fourierCoeff_bound
    (fun a : κ × ι => c a.1 a.2) hη
  obtain ⟨D,hD⟩ := (Set.finite_range
    (fun a : κ × ι × Fin n => |ν a.1 a.2.1 a.2.2|)).bddAbove
  have hd (k : κ) (i : ι) (j : Fin n) : |ν k i j| ≤ max 0 D :=
    (hD (Set.mem_range_self (k,i,j))).trans (le_max_right _ _)
  refine ⟨R,max 0 D,hR,le_max_left _ _,?_⟩
  intro L hL hgap k
  rw [integral_phaseTest_diagonal _ _ (hc k),
    integral_phaseTest_independent _ _ (hc k), ← Finset.sum_sub_distrib]
  have hi (i : ι) :
      ‖fourierCoeff (c k i) (-(∑ j, ν k i j * L j)) -
        (if ν k i = 0 then ∫ z, c k i z ∂phaseHaar else 0)‖ ≤ η := by
    by_cases hn : ν k i = 0
    · simpa [hn, fourierCoeff] using hη.le
    · rw [if_neg hn,sub_zero]
      apply (hbound _ ?_ (k,i)).le
      rw [abs_neg]
      exact separated_frequency_large hL hn (hd k i) hgap
  calc
    _ ≤ ∑ i, ‖fourierCoeff (c k i) (-(∑ j, ν k i j * L j)) -
        (if ν k i = 0 then ∫ z, c k i z ∂phaseHaar else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, η := Finset.sum_le_sum (fun i _ => hi i)
    _ = (Fintype.card ι : ℝ) * η := by simp
    _ < ε := by
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).2
      nlinarith

/-- The recursive choices allow any finite lower bound depending on the
already selected frequencies. -/
public def phaseFrequencies (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) : ℕ → ℤ :=
  Nat.strongRec fun j prev =>
    max 0 (max (B j (fun i => prev i i.isLt))
      (R + D * ∑ i : Fin j, prev i i.isLt)) + 1

lemma phaseFrequencies_eq (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    phaseFrequencies R D B j = max 0
      (max (B j (fun i => phaseFrequencies R D B i))
        (R + D * ∑ i : Fin j, phaseFrequencies R D B i)) + 1 := by
  unfold phaseFrequencies
  rw [Nat.strongRec_eq]

lemma sum_fin_lt_eq_prefix {n : ℕ} (L : ℕ → ℤ) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (· < j), L (i : Fin n)) =
      ∑ i : Fin j, L i := by
  classical
  apply Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi i' hi' he
    exact Fin.ext (Fin.mk.inj he)
  · intro i _hi
    refine ⟨⟨i.val, i.isLt.trans j.isLt⟩,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩
    · rfl
  · intro i hi
    rfl

lemma phaseFrequencies_pos (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    0 < phaseFrequencies R D B j := by
  rw [phaseFrequencies_eq]
  have := le_max_left (0 : ℤ)
    (max (B j (fun i => phaseFrequencies R D B i))
      (R + D * ∑ i : Fin j, phaseFrequencies R D B i))
  omega

lemma phaseFrequencies_lower (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) (j : ℕ) :
    B j (fun i => phaseFrequencies R D B i) < phaseFrequencies R D B j := by
  rw [phaseFrequencies_eq]
  have := (le_max_left (B j (fun i => phaseFrequencies R D B i))
    (R + D * ∑ i : Fin j, phaseFrequencies R D B i)).trans (le_max_right 0 _)
  omega

lemma phaseFrequencies_gap (R D : ℤ) (B : (j : ℕ) → (Fin j → ℤ) → ℤ)
    {n : ℕ} (j : Fin n) :
    R + D * ∑ i ∈ Finset.univ.filter (· < j), phaseFrequencies R D B (i : Fin n) <
      phaseFrequencies R D B j := by
  rw [sum_fin_lt_eq_prefix,phaseFrequencies_eq R D B j]
  have := (le_max_right (B j (fun i => phaseFrequencies R D B i))
    (R + D * ∑ i : Fin j, phaseFrequencies R D B i)).trans (le_max_right 0 _)
  omega

/-- Source Lemma `phase-tests`, including arbitrary lower bounds at each
successive frequency choice. -/
theorem finite_phase_tests {κ ι : Type*} [Fintype κ] [Fintype ι] {n : ℕ}
    (c : κ → ι → UnitAddCircle → ℂ) (ν : κ → ι → Fin n → ℤ)
    (hc : ∀ k i, Integrable (c k i) phaseHaar) {ε : ℝ} (hε : 0 < ε)
    (B : (j : ℕ) → (Fin j → ℤ) → ℤ) :
    ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
      (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
      ∀ k, ‖(∫ z, phaseTest (c k) (ν k) z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, phaseTest (c k) (ν k) z y ∂volume ∂phaseHaar)‖ < ε := by
  obtain ⟨R,D,_hR,_hD,h⟩ := finite_phase_test_bounds c ν hc hε
  refine ⟨fun j => phaseFrequencies R D B j,?_,?_,?_⟩
  · exact fun j => phaseFrequencies_pos R D B j
  · exact fun j => phaseFrequencies_lower R D B j
  · exact h _ (fun j => (phaseFrequencies_pos R D B j).le)
      (fun j => phaseFrequencies_gap R D B j)

end ThreeTorus
end
end
end
end
end
end
end

section

/-! The two tests are actual finite Laurent expressions. Their expansions
do not assume phase independence. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- A bounded measurable coefficient on the temporal circle. -/
public def CircleBounded (f : UnitAddCircle → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ C

lemma CircleBounded.integrable {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    Integrable f phaseHaar := by
  obtain ⟨hm,C,_hC,hb⟩ := hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)

lemma CircleBounded.const (c : ℂ) : CircleBounded (fun _ => c) :=
  ⟨measurable_const,‖c‖,norm_nonneg c,fun _ => le_rfl⟩

lemma CircleBounded.add {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z+g z) := by
  obtain ⟨hf,C,hC,hfB⟩ := hf
  obtain ⟨hg,D,hD,hgB⟩ := hg
  exact ⟨hf.add hg,C+D,add_nonneg hC hD,fun z =>
    (norm_add_le _ _).trans (add_le_add (hfB z) (hgB z))⟩

lemma CircleBounded.mul {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z*g z) := by
  obtain ⟨hf,C,hC,hfB⟩ := hf
  obtain ⟨hg,D,hD,hgB⟩ := hg
  refine ⟨hf.mul hg,C*D,mul_nonneg hC hD,fun z => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hfB z) (hgB z) (norm_nonneg _) hC

lemma CircleBounded.conj {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => conj (f z)) := by
  obtain ⟨hf,C,hC,hB⟩ := hf
  exact ⟨Complex.continuous_conj.measurable.comp hf,C,hC,fun z => by simpa using hB z⟩

lemma CircleBounded.continuous {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    CircleBounded f := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable,max 0 C,le_max_left _ _,fun z =>
    (hC z (mem_univ z)).trans (le_max_right _ _)⟩

/-- An actual finite expansion; every coefficient is proved measurable and
bounded. The finite coefficient type can vary with the expression. -/
public def PhaseLaurent {n : ℕ} (F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι), letI := fi
    ∃ (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ),
      (∀ i, CircleBounded (c i)) ∧ ∀ z y, F z y = phaseTest c ν z y

lemma PhaseLaurent.coeff {n : ℕ} {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    PhaseLaurent (fun z (_ : Fin n → UnitAddCircle) => f z) := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => 0,fun _ => hf,?_⟩
  intro z y
  simp [phaseTest,UnitAddTorus.mFourier_zero]

lemma PhaseLaurent.character {n : ℕ} (ν : Fin n → ℤ) :
    PhaseLaurent (fun (_ : UnitAddCircle) y => UnitAddTorus.mFourier ν y) := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => ν,fun _ => CircleBounded.const 1,?_⟩
  intro z y
  simp [phaseTest]

lemma PhaseLaurent.add {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y+G z y) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  obtain ⟨κ,fk,d,μ,hd,hG⟩ := hG
  let _ := fi
  let _ := fk
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim ν μ,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact hc i
    | inr i => exact hd i
  · intro z y
    dsimp only
    rw [hF,hG]
    simp [phaseTest,Fintype.sum_sum_type]

lemma PhaseLaurent.mul {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y*G z y) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  obtain ⟨κ,fk,d,μ,hd,hG⟩ := hG
  let _ := fi
  let _ := fk
  refine ⟨ι × κ,inferInstance,fun i z => c i.1 z*d i.2 z,
    fun i => ν i.1+μ i.2,fun i => (hc i.1).mul (hd i.2),?_⟩
  intro z y
  dsimp only
  rw [hF,hG]
  simp only [phaseTest,Fintype.sum_prod_type,UnitAddTorus.mFourier_add,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma PhaseLaurent.conj {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => conj (F z y)) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  refine ⟨ι,inferInstance,fun i z => conj (c i z),fun i => -ν i,
    fun i => (hc i).conj,?_⟩
  intro z y
  dsimp only
  rw [hF]
  simp [phaseTest,UnitAddTorus.mFourier_neg]

lemma PhaseLaurent.neg {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => -F z y) := by
  simpa only [neg_one_mul] using (PhaseLaurent.coeff (CircleBounded.const (-1))).mul hF

lemma PhaseLaurent.sub {n : ℕ} {F G : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (hG : PhaseLaurent G) : PhaseLaurent (fun z y => F z y-G z y) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

lemma PhaseLaurent.sum {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : ∀ i ∈ S, PhaseLaurent (F i)) :
    PhaseLaurent (fun z y => ∑ i ∈ S, F i z y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (PhaseLaurent.coeff (n := n) (CircleBounded.const 0))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.prod {n : ℕ} {ι : Type*} (S : Finset ι)
    {F : ι → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : ∀ i ∈ S, PhaseLaurent (F i)) :
    PhaseLaurent (fun z y => ∏ i ∈ S, F i z y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (PhaseLaurent.coeff (n := n) (CircleBounded.const 1))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i S)).mul
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.norm_sq {n : ℕ} {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) : PhaseLaurent (fun z y => (‖F z y‖^2:ℝ)) := by
  simpa only [Complex.mul_conj',Complex.ofReal_pow] using hF.mul hF.conj

local instance : MeasureSpace UnitAddCircle := ⟨phaseHaar⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure phaseHaar)

lemma PhaseLaurent.bounds {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ} (hF : PhaseLaurent F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ‖(∫ z, F z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  obtain ⟨R,D,hR,hD,h⟩ := finite_phase_test_bounds
    (κ := Unit) (fun _ => c) (fun _ => ν) (fun _ i => (hc i).integrable) hε
  refine ⟨R,D,hR,hD,fun L hL hgap => ?_⟩
  simpa only [hF] using! h L hL hgap ()

lemma PhaseLaurent.finite_bounds {κ : Type*} [Fintype κ] {n : ℕ}
    {F : κ → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : ∀ k, PhaseLaurent (F k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R D : ℤ, 0 ≤ R ∧ 0 ≤ D ∧ ∀ L : Fin n → ℤ,
      (∀ i, 0 ≤ L i) →
      (∀ j, R + D * ∑ i ∈ Finset.univ.filter (· < j), L i < L j) →
      ∀ k, ‖(∫ z, F k z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F k z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  classical
  choose R D hR hD h using fun k => (hF k).bounds hε
  refine ⟨∑ k, R k,∑ k, D k,Finset.sum_nonneg (fun k _ => hR k),
    Finset.sum_nonneg (fun k _ => hD k),?_⟩
  intro L hL hgap k
  apply h k L hL
  intro j
  apply lt_of_le_of_lt _ (hgap j)
  apply add_le_add
  · exact Finset.single_le_sum (fun i _ => hR i) (Finset.mem_univ k)
  · apply mul_le_mul_of_nonneg_right
    · exact Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ k)
    · exact Finset.sum_nonneg (fun i _ => hL i)

/-- Compatible averaging for any finite collection of expressions assembled
from the actual fixed pre-block data, with all forward construction bounds. -/
theorem PhaseLaurent.finite_tests {κ : Type*} [Fintype κ] {n : ℕ}
    {F : κ → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : ∀ k, PhaseLaurent (F k)) {ε : ℝ} (hε : 0 < ε)
    (B : (j : ℕ) → (Fin j → ℤ) → ℤ) :
    ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
      (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
      ∀ k, ‖(∫ z, F k z (fun i => L i • z) ∂phaseHaar) -
        (∫ z, ∫ y, F k z y ∂phaseProduct n ∂phaseHaar)‖ < ε := by
  obtain ⟨R,D,_hR,_hD,h⟩ := PhaseLaurent.finite_bounds hF hε
  refine ⟨fun j => phaseFrequencies R D B j,?_,?_,?_⟩
  · exact fun j => phaseFrequencies_pos R D B j
  · exact fun j => phaseFrequencies_lower R D B j
  · exact h _ (fun j => (phaseFrequencies_pos R D B j).le)
      (fun j => phaseFrequencies_gap R D B j)

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PredictionModels ===
section

namespace OAI

/-! Block tests, diagonal predictions, centering, and stability of finite-color models. -/

section

/-! Actual Laurent tests for source 04, using the fixed pre-block densities,
centering function and previous estimator. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma PhaseLaurent.coordinate {n : ℕ} (i : Fin n) :
    PhaseLaurent (fun (_ : UnitAddCircle) y => fourier 1 (y i)) := by
  simpa only [UnitAddTorus.mFourier_single] using
    PhaseLaurent.character (Pi.single i 1)

lemma PhaseLaurent.blockFactor {n : ℕ} {a : UnitAddCircle → ℂ}
    (ha : CircleBounded a) (ell : ℝ) (i : Fin n) :
    PhaseLaurent (fun z y => (blockFactor ell (a z) (y i) : ℂ)) := by
  have hZ := PhaseLaurent.coordinate i
  have ha' := PhaseLaurent.coeff (n := n) ha
  have hl := PhaseLaurent.coeff (n := n) (CircleBounded.const (ell : ℂ))
  have h1 := PhaseLaurent.coeff (n := n) (CircleBounded.const 1)
  simpa only [blockFactor_cast,blockFactorC,fourier_neg] using
    (h1.add ((hl.mul ha').mul hZ.conj)).add ((hl.mul ha'.conj).mul hZ)

lemma PhaseLaurent.blockProduct {n : ℕ} {a : UnitAddCircle → ℂ}
    (ha : CircleBounded a) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockProduct n ell (a z) y : ℂ)) := by
  simpa only [ThreeTorus.blockProduct,Complex.ofReal_prod] using
    PhaseLaurent.prod Finset.univ (fun i _ => PhaseLaurent.blockFactor ha ell i)

lemma CircleBounded.neg {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => -f z) := by
  simpa only [neg_one_mul] using (CircleBounded.const (-1)).mul hf

lemma CircleBounded.sub {f g : UnitAddCircle → ℂ} (hf : CircleBounded f)
    (hg : CircleBounded g) : CircleBounded (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma circleBounded_ofReal {f : UnitAddCircle → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ z, |f z| ≤ C) :
    CircleBounded (fun z => (f z : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp hf,C,hC,?_⟩
  intro z
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hB z

public def blockTotal {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (z : UnitAddCircle) : ℝ :=
  ∑ r, p r z

public def blockWeights {m : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (r : Fin m) (z : UnitAddCircle) : ℝ := p r z / blockTotal p z

public def blockTagMean {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (z : UnitAddCircle) : ℂ := ∑ r, (blockWeights p r z : ℂ)*b r

lemma blockTotal_nonneg {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (z : UnitAddCircle) : 0 ≤ blockTotal p z :=
  Finset.sum_nonneg (fun r _ => hp r z)

lemma continuous_blockTotal {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) : Continuous (blockTotal p) := by
  exact continuous_finsetSum _ (fun r _ => hp r)

lemma blockWeights_bounds {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (r : Fin m) (z : UnitAddCircle) :
    0 ≤ blockWeights p r z ∧ blockWeights p r z ≤ 1 := by
  have htot := blockTotal_nonneg hp z
  have hr : p r z ≤ blockTotal p z :=
    Finset.single_le_sum (fun r _ => hp r z) (Finset.mem_univ r)
  refine ⟨div_nonneg (hp r z) htot,?_⟩
  by_cases h : blockTotal p z = 0
  · simp [blockWeights,h]
  · exact (div_le_one (lt_of_le_of_ne htot (Ne.symm h))).2 hr

lemma sum_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    {z : UnitAddCircle} (h : blockTotal p z ≠ 0) : ∑ r, blockWeights p r z = 1 := by
  simp only [blockWeights,← Finset.sum_div]
  exact div_self h

lemma circleBounded_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (r : Fin m) :
    CircleBounded (fun z => (blockWeights p r z : ℂ)) := by
  apply circleBounded_ofReal ((hc r).measurable.div (continuous_blockTotal hc).measurable)
    (by norm_num : (0:ℝ) ≤ 1)
  intro z
  change |blockWeights p r z| ≤ 1
  rw [abs_of_nonneg (blockWeights_bounds hp r z).1]
  exact (blockWeights_bounds hp r z).2

/-- The exact polynomial lower bound, not the non-polynomial square root. -/
public def blockSqrtTest {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  let R := blockMixture (fun r => blockWeights p r z) (fun r => b r-q z) n ell y
  Real.sqrt (blockTotal p z) * (1+(R-1)/2-(R-1)^2)

public def blockPhaseEstimator (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℂ :=
  q z+((n:ℂ)*(ell:ℂ))⁻¹*∑ i, fourier 1 (y i)

public def blockErrorTest {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q A : UnitAddCircle → ℂ) (k n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  ∑ r, p r z * blockProduct n ell (b r-q z) y *
    ‖A z+blockPhaseEstimator q n ell z y-((k:ℂ)+1)*b r‖^2

lemma phaseLaurent_blockMixture {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockMixture (fun r => blockWeights p r z)
      (fun r => b r-q z) n ell y : ℂ)) := by
  have hr (r : Fin m) := (PhaseLaurent.coeff (n := n) (circleBounded_blockWeights hp hc r)).mul
    (PhaseLaurent.blockProduct ((CircleBounded.const (b r)).sub hq) ell)
  simpa only [blockMixture,Complex.ofReal_sum,Complex.ofReal_mul] using
    PhaseLaurent.sum Finset.univ (fun r _ => hr r)

lemma phaseLaurent_blockSqrtTest {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockSqrtTest p b q n ell z y : ℂ)) := by
  have hR := phaseLaurent_blockMixture (n := n) hp hc b hq ell
  have h1 := PhaseLaurent.coeff (n := n) (CircleBounded.const 1)
  have hp' : CircleBounded (fun z => (Real.sqrt (blockTotal p z) : ℂ)) :=
    CircleBounded.continuous (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_blockTotal hc)))
  have hR1 := hR.sub h1
  have hhalf := PhaseLaurent.coeff (n := n) (CircleBounded.const (1/2))
  convert (PhaseLaurent.coeff hp').mul ((h1.add (hR1.mul hhalf)).sub (hR1.mul hR1)) using 1
  ext z y
  simp only [blockSqrtTest,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

lemma phaseLaurent_blockPhaseEstimator {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : CircleBounded q) (ell : ℝ) : PhaseLaurent (blockPhaseEstimator q n ell) := by
  exact (PhaseLaurent.coeff hq).add
    ((PhaseLaurent.coeff (CircleBounded.const (((n:ℂ)*(ell:ℂ))⁻¹))).mul
      (PhaseLaurent.sum Finset.univ (fun i _ => PhaseLaurent.coordinate i)))

lemma phaseLaurent_blockErrorTest {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q A : UnitAddCircle → ℂ}
    (hq : CircleBounded q) (hA : CircleBounded A) (k : ℕ) (ell : ℝ) :
    PhaseLaurent (fun z y => (blockErrorTest p b q A k n ell z y : ℂ)) := by
  have hr (r : Fin m) :=
    ((PhaseLaurent.coeff (n := n) (CircleBounded.continuous
      (Complex.continuous_ofReal.comp (hc r)))).mul
      (PhaseLaurent.blockProduct ((CircleBounded.const (b r)).sub hq) ell)).mul
      (((PhaseLaurent.coeff hA).add (phaseLaurent_blockPhaseEstimator hq ell)).sub
        (PhaseLaurent.coeff (CircleBounded.const (((k:ℂ)+1)*b r)))).norm_sq
  simpa only [blockErrorTest,Complex.ofReal_sum,Complex.ofReal_mul,Function.comp_apply] using
    PhaseLaurent.sum Finset.univ (fun r _ => hr r)

end ThreeTorus
end
end

section

/-! Transfer of the two actual block tests to a common temporal diagonal. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma CircleBounded.sum {ι : Type*} (S : Finset ι)
    {f : ι → UnitAddCircle → ℂ} (hf : ∀ i ∈ S, CircleBounded (f i)) :
    CircleBounded (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CircleBounded.const 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma PhaseLaurent.diagonal_bounded {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) (L : Fin n → ℤ) :
    CircleBounded (fun z => F z (fun i => L i • z)) := by
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  simp only [hF,phaseTest]
  apply CircleBounded.sum
  intro i _
  apply (hc i).mul (CircleBounded.continuous ?_)
  exact (UnitAddTorus.mFourier (ν i)).continuous.comp (by fun_prop)

lemma integral_phaseTest_pointwise {ι : Type*} [Fintype ι] {n : ℕ}
    (c : ι → UnitAddCircle → ℂ) (ν : ι → Fin n → ℤ) (z : UnitAddCircle) :
    (∫ y, phaseTest c ν z y ∂phaseProduct n) =
      ∑ i, if ν i = 0 then c i z else 0 := by
  classical
  have hm (i : ι) : Integrable (UnitAddTorus.mFourier (ν i)) (phaseProduct n) :=
    (UnitAddTorus.mFourier (ν i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [phaseTest]
  rw [integral_finsetSum _ (fun i _ => (hm i).const_mul (c i z))]
  simp_rw [integral_const_mul]
  have hν (i : ι) : (∫ y, UnitAddTorus.mFourier (ν i) y ∂phaseProduct n) =
      if ν i = 0 then 1 else 0 := by
    simpa only using! phase_integral_mFourier (ν i)
  simp_rw [hν]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma PhaseLaurent.independent_bounded {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℂ}
    (hF : PhaseLaurent F) :
    CircleBounded (fun z => ∫ y, F z y ∂phaseProduct n) := by
  classical
  obtain ⟨ι,fi,c,ν,hc,hF⟩ := hF
  let _ := fi
  simp only [hF,integral_phaseTest_pointwise]
  apply CircleBounded.sum
  intro i _
  split_ifs
  · exact hc i
  · exact CircleBounded.const 0

lemma PhaseLaurent.diagonal_integrable_real {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℝ}
    (hF : PhaseLaurent (fun z y => (F z y : ℂ))) (L : Fin n → ℤ) :
    Integrable (fun z => F z (fun i => L i • z)) phaseHaar := by
  simpa only [RCLike.ofReal_re] using! (hF.diagonal_bounded L).integrable.re

lemma PhaseLaurent.independent_integrable_real {n : ℕ}
    {F : UnitAddCircle → (Fin n → UnitAddCircle) → ℝ}
    (hF : PhaseLaurent (fun z y => (F z y : ℂ))) :
    Integrable (fun z => ∫ y, F z y ∂phaseProduct n) phaseHaar := by
  simpa only [integral_complex_ofReal,RCLike.ofReal_re] using! hF.independent_bounded.integrable.re

lemma blockMixture_polynomial_integral {m n : ℕ} (t : Fin m → ℝ) (a : Fin m → ℂ)
    (ell : ℝ) (ht : ∑ r, t r = 1) :
    (∫ y, 1+(blockMixture t a n ell y-1)/2-
      (blockMixture t a n ell y-1)^2 ∂phaseProduct n) =
      1-(∫ y, (blockMixture t a n ell y-1)^2 ∂phaseProduct n) := by
  have hc := continuous_blockMixture t a n ell
  have hi := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseProduct n)
  have hiv := ((hc.sub (continuous_const (y := (1:ℝ)))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseProduct n)
  rw [integral_sub (f := fun y => 1+(blockMixture t a n ell y-1)/2)
    (g := fun y => (blockMixture t a n ell y-1)^2) ((integrable_const (1:ℝ)).add
    ((hi.sub (integrable_const (1:ℝ))).div_const 2)) hiv,
    integral_add (f := fun _ => (1:ℝ)) (g := fun y => (blockMixture t a n ell y-1)/2)
    (integrable_const (1:ℝ)) ((hi.sub (integrable_const (1:ℝ))).div_const 2),
    integral_div,integral_sub (f := blockMixture t a n ell) (g := fun _ => (1:ℝ))
    hi (integrable_const (1:ℝ)),integral_blockMixture,ht]
  simp

lemma blockTagMean_centered {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (b : Fin m → ℂ) (q : UnitAddCircle → ℂ) {z : UnitAddCircle}
    (h : blockTotal p z ≠ 0) :
    (∑ r, (blockWeights p r z : ℂ)*(b r-q z)) = blockTagMean p b z-q z := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,blockTagMean]
  have hs : (∑ r, (blockWeights p r z : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,sum_blockWeights h]
    rfl
  rw [hs,one_mul]

lemma blockSqrtTest_independent_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ha : ∀ r z, ‖b r-q z‖ ≤ 3) {ell delta : ℝ}
    (hd : 0 ≤ delta) (hn : (n:ℝ)*ell^2 ≤ delta) (z : UnitAddCircle) :
    Real.sqrt (blockTotal p z) * (1-2*delta*‖blockTagMean p b z-q z‖^2-
      162*Real.exp (18*delta)*delta^2) ≤
      ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n := by
  simp only [blockSqrtTest]
  rw [integral_const_mul]
  by_cases hz : blockTotal p z = 0
  · simp [hz]
  rw [blockMixture_polynomial_integral _ _ ell (sum_blockWeights hz)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := blockMixture_variance_bound (n := n) (fun r => blockWeights p r z)
    (fun r => b r-q z) (fun r => (blockWeights_bounds hp r z).1)
    (sum_blockWeights hz) (fun r => ha r z) hd hn
  rw [blockTagMean_centered b q hz] at h
  linarith

lemma blockPhaseEstimator_noise {n : ℕ} (q : UnitAddCircle → ℂ) (ell : ℝ)
    (b : ℂ) (hn : n ≠ 0) (he : ell ≠ 0) (z : UnitAddCircle)
    (y : Fin n → UnitAddCircle) :
    blockPhaseEstimator q n ell z y = b+blockEstimatorNoise n ell (b-q z) y := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he' : (ell:ℂ) ≠ 0 := by exact_mod_cast he
  simp only [blockPhaseEstimator,blockEstimatorNoise,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

lemma blockErrorTest_independent_exact {m n : ℕ} (p : Fin m → UnitAddCircle → ℝ)
    (b : Fin m → ℂ) (q A : UnitAddCircle → ℂ) (k : ℕ) (ell : ℝ)
    (hn : n ≠ 0) (he : ell ≠ 0) (z : UnitAddCircle) :
    (∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n) =
      ∑ r, p r z * (‖A z-(k:ℂ)*b r‖^2+
        (1-ell^2*‖b r-q z‖^2)/((n:ℝ)*ell^2)) := by
  simp only [blockErrorTest]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r _
    simp_rw [mul_assoc,integral_const_mul,blockPhaseEstimator_noise q ell (b r) hn he]
    have heq (y : Fin n → UnitAddCircle) :
        A z+(b r+blockEstimatorNoise n ell (b r-q z) y)-((k:ℂ)+1)*b r =
          (A z-(k:ℂ)*b r)+blockEstimatorNoise n ell (b r-q z) y := by ring
    simp_rw [heq]
    rw [block_estimator_previous_error ell (b r-q z) (A z-(k:ℂ)*b r) hn he]
  · intro r _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.mul
    · exact continuous_const.mul (continuous_blockProduct n ell (b r-q z))
    · apply Continuous.pow
      apply Continuous.norm
      unfold blockPhaseEstimator
      fun_prop

lemma CircleBounded.norm_sq {f : UnitAddCircle → ℂ} (hf : CircleBounded f) :
    CircleBounded (fun z => (‖f z‖^2:ℝ)) := by
  simpa only [Complex.mul_conj',Complex.ofReal_pow] using hf.mul hf.conj

lemma integrable_real_of_circleBounded {f : UnitAddCircle → ℝ}
    (hf : CircleBounded (fun z => (f z : ℂ))) : Integrable f phaseHaar := by
  simpa only [RCLike.ofReal_re] using! hf.integrable.re

lemma circleBounded_blockTagMean {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) :
    CircleBounded (blockTagMean p b) :=
  CircleBounded.sum Finset.univ (fun r _ =>
    (circleBounded_blockWeights hp hc r).mul (CircleBounded.const (b r)))

lemma integral_sqrt_le_sqrt_two {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z) (hmass : (∫ z, p z ∂phaseHaar) ≤ 2) :
    (∫ z, Real.sqrt (p z) ∂phaseHaar) ≤ Real.sqrt 2 := by
  let sIntegral := ∫ z, Real.sqrt (p z) ∂phaseHaar
  have hs := Real.continuous_sqrt.comp hp
  have hi := hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseHaar)
  have his := hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := phaseHaar)
  have hnon := integral_nonneg (μ := phaseHaar)
    (f := fun z : UnitAddCircle => (Real.sqrt (p z)-sIntegral)^2)
    (fun z => sq_nonneg (Real.sqrt (p z)-sIntegral))
  have heq (z : UnitAddCircle) : (Real.sqrt (p z)-sIntegral)^2 = p z-2*sIntegral*Real.sqrt (p z)+sIntegral^2 := by
    nlinarith [Real.sq_sqrt (hp0 z)]
  simp_rw [heq] at hnon
  erw [integral_add (hi.sub (his.const_mul (2*sIntegral))) (integrable_const _),
    integral_sub hi (his.const_mul (2*sIntegral)),integral_const_mul] at hnon
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hnon
  have hI : 0 ≤ sIntegral := integral_nonneg (fun z => Real.sqrt_nonneg (p z))
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp2 := Real.sqrt_nonneg (2:ℝ)
  change sIntegral ≤ Real.sqrt 2
  change 0 ≤ (∫ z, p z ∂phaseHaar)-2*sIntegral*sIntegral+sIntegral^2 at hnon
  nlinarith

lemma blockSqrtTest_integral_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q : UnitAddCircle → ℂ} (hq : CircleBounded q) (ha : ∀ r z, ‖b r-q z‖ ≤ 3)
    {ell delta : ℝ} (hd : 0 ≤ delta) (hd1 : delta ≤ 1/100)
    (hn : (n:ℝ)*ell^2 ≤ delta) (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta) :
    (∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2 ≤
      ∫ z, ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n ∂phaseHaar := by
  let C := 162*Real.exp (18*delta)*delta^2
  have hs : CircleBounded (fun z => (Real.sqrt (blockTotal p z):ℂ)) :=
    CircleBounded.continuous (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_blockTotal hc)))
  have he : CircleBounded (fun z =>
      ((Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_mul] using
      hs.mul ((circleBounded_blockTagMean hp hc b).sub hq).norm_sq
  have his := integrable_real_of_circleBounded hs
  have hie := integrable_real_of_circleBounded he
  have hilower := (his.sub (hie.const_mul (2*delta))).sub (his.const_mul C)
  have hiP := (phaseLaurent_blockSqrtTest (n := n) hp hc b hq ell).independent_integrable_real
  have hbound := integral_mono hilower hiP (fun z => ?_)
  · simp only [Pi.sub_apply] at hbound
    erw [integral_sub (his.sub (hie.const_mul (2*delta))) (his.const_mul C),
      integral_sub his (hie.const_mul (2*delta)),integral_const_mul,integral_const_mul] at hbound
    have hfirst := mul_le_mul_of_nonneg_left hcenter (by positivity : 0 ≤ 2*delta)
    have hmass' := integral_sqrt_le_sqrt_two (continuous_blockTotal hc)
      (blockTotal_nonneg hp) hmass
    have hsecond := mul_le_mul_of_nonneg_left hmass' (by dsimp [C]; positivity : 0 ≤ C)
    have hconstant := block_hellinger_numerical_constant hd hd1
    dsimp [C] at hbound hsecond
    nlinarith
  · dsimp only [Pi.sub_apply]
    dsimp [C]
    nlinarith only [blockSqrtTest_independent_bound hp b q ha hd hn z]

public def blockPreviousError {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (A : UnitAddCircle → ℂ) (k : ℕ) (z : UnitAddCircle) : ℝ :=
  ∑ r, p r z*‖A z-(k:ℂ)*b r‖^2

lemma integrable_blockPreviousError {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {A : UnitAddCircle → ℂ}
    (hA : CircleBounded A) (k : ℕ) : Integrable (blockPreviousError p b A k) phaseHaar := by
  apply integrable_real_of_circleBounded
  have hr (r : Fin m) := (CircleBounded.continuous (Complex.continuous_ofReal.comp (hc r))).mul
    (hA.sub (CircleBounded.const ((k:ℂ)*b r))).norm_sq
  simpa only [blockPreviousError,Complex.ofReal_sum,Complex.ofReal_mul,Function.comp_apply] using
    CircleBounded.sum Finset.univ (fun r _ => hr r)

lemma blockErrorTest_integral_bound {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {q A : UnitAddCircle → ℂ} (hq : CircleBounded q) (hA : CircleBounded A) (k : ℕ)
    {ell delta : ℝ} (hd : 0 < delta) (hn : delta/2 ≤ (n:ℝ)*ell^2)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2) :
    (∫ z, ∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n ∂phaseHaar) ≤
      (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta := by
  have hn0 : n ≠ 0 := by intro h; simp only [h,Nat.cast_zero,zero_mul] at hn; linarith
  have he0 : ell ≠ 0 := by intro h; simp only [h,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at hn; linarith
  have bound (z : UnitAddCircle) :
      (∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n) ≤
        blockPreviousError p b A k z+blockTotal p z*(2/delta) := by
    rw [blockErrorTest_independent_exact p b q A k ell hn0 he0 z]
    simp only [blockPreviousError,blockTotal,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    have h := mul_le_mul_of_nonneg_left
      (block_estimator_variance_bound (b r-q z) hd hn) (hp r z)
    nlinarith
  have hiP := (phaseLaurent_blockErrorTest (n := n) hc b hq hA k ell).independent_integrable_real
  have hiE := integrable_blockPreviousError hc b hA k
  have hit := (continuous_blockTotal hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := phaseHaar)
  have h := integral_mono hiP (hiE.add (hit.mul_const (2/delta))) bound
  simp only [Pi.add_apply] at h
  erw [integral_add hiE (hit.mul_const (2/delta)),integral_mul_const] at h
  have hm := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ 2/delta)
  have heq : (2:ℝ)*(2/delta) = 4/delta := by ring
  linarith

end ThreeTorus
end
end

section

/-! Exact finite-frequency model step for source 04.  Both phase tests are
selected simultaneously from the actual pre-block data; no probability law
for the whole diagonal is assumed. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

public def blockModelDensity {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (q : UnitAddCircle → ℂ) (n : ℕ) (ell : ℝ)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) : ℝ :=
  ∑ r, p r z*blockProduct n ell (b r-q z) y

lemma blockTotal_mul_blockWeights {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (r : Fin m) (z : UnitAddCircle) :
    blockTotal p z*blockWeights p r z = p r z := by
  have hr : p r z ≤ blockTotal p z :=
    Finset.single_le_sum (fun r _ => hp r z) (Finset.mem_univ r)
  by_cases ht : blockTotal p z = 0
  · have hz : p r z = 0 := le_antisymm (ht ▸ hr) (hp r z)
    simp [ht,hz]
  · dsimp [blockWeights]
    field_simp

lemma blockModelDensity_eq {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ell : ℝ) (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    blockModelDensity p b q n ell z y = blockTotal p z *
      blockMixture (fun r => blockWeights p r z) (fun r => b r-q z) n ell y := by
  simp only [blockModelDensity,blockMixture,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_assoc,blockTotal_mul_blockWeights hp r z]

lemma blockModelDensity_nonneg {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ha : ∀ r z, ‖b r-q z‖ ≤ 3) {ell : ℝ} (hell : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    0 ≤ blockModelDensity p b q n ell z y := by
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg (hp r z)
  exact blockProduct_nonneg n hell (b r-q z) (by nlinarith [ha r z]) y

lemma blockSqrtTest_le_model_sqrt {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) (q : UnitAddCircle → ℂ)
    (ha : ∀ r z, ‖b r-q z‖ ≤ 3) {ell : ℝ} (hell : 0 ≤ ell) (hs : 6*ell ≤ 1)
    (z : UnitAddCircle) (y : Fin n → UnitAddCircle) :
    blockSqrtTest p b q n ell z y ≤ Real.sqrt (blockModelDensity p b q n ell z y) := by
  rw [blockModelDensity_eq hp b q ell z y,Real.sqrt_mul (blockTotal_nonneg hp z)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply square_root_polynomial_bound
  exact blockMixture_nonneg (fun r => blockWeights p r z) (fun r => b r-q z)
    hell (fun r => (blockWeights_bounds hp r z).1) (fun r => by nlinarith [ha r z]) y

lemma continuous_blockModel_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {q : UnitAddCircle → ℂ}
    (hq : Continuous q) (ell : ℝ) (L : Fin n → ℤ) :
    Continuous (fun z => blockModelDensity p b q n ell z (fun i => L i • z)) := by
  unfold blockModelDensity blockProduct blockFactor
  fun_prop

/-- The exact Hellinger and previous-estimator estimates of source 04 on
one common actual diagonal, with arbitrary successive geometric lower bounds.
This is the analytic model step, not the geometric prediction proposition. -/
theorem block_model_diagonal {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    (hb : ∀ r, ‖b r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : CircleBounded A) (k : ℕ)
    {ell delta eta : ℝ} (hell : 0 < ell) (hs : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) ≤ delta)
    (heta : 0 < eta) (B : (j : ℕ) → (Fin j → ℤ) → ℤ) :
    ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
      (∀ j : Fin n, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j) ∧
      ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-eta ≤
        ∫ z, Real.sqrt (blockModelDensity p b q n ell z (fun i => L i • z)) ∂phaseHaar) ∧
      ((∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar) ≤
        (∫ z, blockPreviousError p b A k z ∂phaseHaar)+4/delta+eta) := by
  have hqb := CircleBounded.continuous hq
  have ha (r : Fin m) (z : UnitAddCircle) : ‖b r-q z‖ ≤ 3 := by
    calc
      _ ≤ ‖b r‖+‖q z‖ := norm_sub_le _ _
      _ ≤ 1+2 := add_le_add (hb r) (hqB z)
      _ = 3 := by norm_num
  let F : Bool → UnitAddCircle → (Fin n → UnitAddCircle) → ℂ := fun t z y =>
    if t then (blockErrorTest p b q A k n ell z y : ℂ) else (blockSqrtTest p b q n ell z y : ℂ)
  have hF (t : Bool) : PhaseLaurent (F t) := by
    cases t with
    | false => exact phaseLaurent_blockSqrtTest hp hc b hqb ell
    | true => exact phaseLaurent_blockErrorTest hc b hqb hA k ell
  obtain ⟨L,hL,hB,htest⟩ := PhaseLaurent.finite_tests hF heta B
  have hS : |(∫ z, blockSqrtTest p b q n ell z (fun i => L i • z) ∂phaseHaar)-
      (∫ z, ∫ y, blockSqrtTest p b q n ell z y ∂phaseProduct n ∂phaseHaar)| < eta := by
    have h := htest false
    change ‖(∫ z, (blockSqrtTest p b q n ell z (fun i => L i • z):ℂ) ∂phaseHaar)-
      (∫ z, ∫ y, (blockSqrtTest p b q n ell z y:ℂ) ∂phaseProduct n ∂phaseHaar)‖ < eta at h
    simpa only [integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  have hE : |(∫ z, blockErrorTest p b q A k n ell z (fun i => L i • z) ∂phaseHaar)-
      (∫ z, ∫ y, blockErrorTest p b q A k n ell z y ∂phaseProduct n ∂phaseHaar)| < eta := by
    have h := htest true
    change ‖(∫ z, (blockErrorTest p b q A k n ell z (fun i => L i • z):ℂ) ∂phaseHaar)-
      (∫ z, ∫ y, (blockErrorTest p b q A k n ell z y:ℂ) ∂phaseProduct n ∂phaseHaar)‖ < eta at h
    simpa only [integral_complex_ofReal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h
  refine ⟨L,hL,hB,?_,?_⟩
  · have his := (phaseLaurent_blockSqrtTest (n := n) hp hc b hqb ell).diagonal_integrable_real L
    have him := (Real.continuous_sqrt.comp (continuous_blockModel_diagonal hc b hq ell L)).integrable_of_hasCompactSupport
       (HasCompactSupport.of_compactSpace _) (μ := phaseHaar)
    have hm := integral_mono his him (fun z => blockSqrtTest_le_model_sqrt hp b q ha hell.le hs z _)
    dsimp only [Function.comp_def] at hm
    have hpS := blockSqrtTest_integral_bound (n := n) hp hc b hqb ha hd.le hd1 hn1 hmass hcenter
    have hlow := (abs_lt.mp hS).1
    linarith
  · have hpE := blockErrorTest_integral_bound (n := n) hp hc b hqb hA k hd hn0 hmass
    have hhigh := (abs_lt.mp hE).2
    linarith

end ThreeTorus
end
end

section

/-! Explicit smooth centering of the actual pre-block tag field.  Positive
regularization avoids any regularity assumption on the quotient at its zero set. -/
noncomputable section
open MeasureTheory Complex Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

public def blockNumerator {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (z : UnitAddCircle) : ℂ := ∑ r, (p r z:ℂ)*b r

public def blockCenter {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (epsilon : ℝ) (z : UnitAddCircle) : ℂ :=
  blockNumerator p b z / (blockTotal p z+epsilon:ℝ)

lemma blockNumerator_norm {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    (z : UnitAddCircle) : ‖blockNumerator p b z‖ ≤ blockTotal p z := by
  calc
    _ ≤ ∑ r, ‖(p r z:ℂ)*b r‖ := norm_sum_le _ _
    _ ≤ ∑ r, p r z := Finset.sum_le_sum (fun r _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp r z)]
      simpa using mul_le_mul_of_nonneg_left (hb r) (hp r z))
    _ = _ := rfl

lemma blockTagMean_eq {m : ℕ} (p : Fin m → UnitAddCircle → ℝ) (b : Fin m → ℂ)
    (z : UnitAddCircle) : blockTagMean p b z = blockNumerator p b z/(blockTotal p z:ℂ) := by
  unfold blockTagMean blockWeights blockNumerator
  simp_rw [Complex.ofReal_div,div_mul_eq_mul_div]
  rw [Finset.sum_div]

lemma blockTagMean_norm {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    (z : UnitAddCircle) : ‖blockTagMean p b z‖ ≤ 1 := by
  rw [blockTagMean_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (blockTotal_nonneg hp z)]
  by_cases ht : blockTotal p z = 0
  · simp [ht]
  · exact (div_le_one₀ (lt_of_le_of_ne (blockTotal_nonneg hp z) (Ne.symm ht))).2
      (blockNumerator_norm hp hb z)

lemma blockCenter_norm {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    {epsilon : ℝ} (he : 0 < epsilon) (z : UnitAddCircle) :
    ‖blockCenter p b epsilon z‖ ≤ 1 := by
  have ht := blockTotal_nonneg hp z
  have hte : 0 < blockTotal p z+epsilon := by linarith
  rw [blockCenter,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hte.le]
  apply (div_le_one₀ hte).2
  exact (blockNumerator_norm hp hb z).trans (by linarith)

lemma blockCenter_error_eq {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (b : Fin m → ℂ) {epsilon : ℝ} (he : 0 < epsilon)
    (z : UnitAddCircle) : blockTagMean p b z-blockCenter p b epsilon z =
      blockTagMean p b z*(epsilon/(blockTotal p z+epsilon):ℝ) := by
  have ht := blockTotal_nonneg hp z
  have hte : (blockTotal p z+epsilon:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < blockTotal p z+epsilon by linarith))
  by_cases hz : blockTotal p z = 0
  · have hnum : blockNumerator p b z = 0 := by
      unfold blockNumerator
      apply Finset.sum_eq_zero
      intro r _
      have hr := Finset.single_le_sum (fun r _ => hp r z) (Finset.mem_univ r)
      change p r z ≤ blockTotal p z at hr
      have hpz : p r z = 0 := le_antisymm (hz ▸ hr) (hp r z)
      simp [hpz]
    simp [blockTagMean_eq,blockCenter,hnum]
  · have hz' : (blockTotal p z:ℂ) ≠ 0 := by exact_mod_cast hz
    rw [blockTagMean_eq,blockCenter]
    push_cast
    field_simp
    ring

lemma blockCenter_error_bound {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1)
    {epsilon : ℝ} (he : 0 < epsilon) (z : UnitAddCircle) :
    ‖blockTagMean p b z-blockCenter p b epsilon z‖ ≤ epsilon/(blockTotal p z+epsilon) := by
  rw [blockCenter_error_eq hp b he z,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg he.le (add_nonneg (blockTotal_nonneg hp z) he.le))]
  simpa using mul_le_mul_of_nonneg_right (blockTagMean_norm hp hb z)
    (div_nonneg he.le (add_nonneg (blockTotal_nonneg hp z) he.le))

lemma sqrt_weighted_regularization_bound {t epsilon : ℝ} (ht : 0 ≤ t) (he : 0 < epsilon)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ epsilon/(t+epsilon)) :
    Real.sqrt t*x^2 ≤ Real.sqrt epsilon/2 := by
  have hte : 0 < t+epsilon := by linarith
  have hratio : epsilon/(t+epsilon) ≤ 1 := (div_le_one₀ hte).2 (by linarith)
  have hx1 : x ≤ 1 := hx.trans hratio
  have hx2 : x^2 ≤ x := by nlinarith
  have hs := Real.sqrt_nonneg t
  have he' := Real.sqrt_nonneg epsilon
  have hs2 := Real.sq_sqrt ht
  have he2 := Real.sq_sqrt he.le
  have hprod : Real.sqrt t*epsilon ≤ Real.sqrt epsilon/2*(t+epsilon) := by
    nlinarith [mul_nonneg he' (sq_nonneg (Real.sqrt t-Real.sqrt epsilon))]
  calc
    _ ≤ Real.sqrt t*x := mul_le_mul_of_nonneg_left hx2 hs
    _ ≤ Real.sqrt t*(epsilon/(t+epsilon)) := mul_le_mul_of_nonneg_left hx hs
    _ = (Real.sqrt t*epsilon)/(t+epsilon) := by ring
    _ ≤ Real.sqrt epsilon/2 := (div_le_iff₀ hte).2 hprod

lemma continuous_blockNumerator {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) : Continuous (blockNumerator p b) := by
  unfold blockNumerator
  fun_prop

lemma continuous_blockCenter {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ)
    {epsilon : ℝ} (he : 0 < epsilon) : Continuous (blockCenter p b epsilon) := by
  apply (continuous_blockNumerator hc b).div
    (Complex.continuous_ofReal.comp ((continuous_blockTotal hc).add continuous_const))
  intro z
  dsimp only [Function.comp_def,Pi.add_apply]
  exact_mod_cast (ne_of_gt (show 0 < blockTotal p z+epsilon from add_pos_of_nonneg_of_pos
    (blockTotal_nonneg hp z) he))

lemma blockCenter_integral_error {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) {b : Fin m → ℂ}
    (hb : ∀ r, ‖b r‖ ≤ 1) {epsilon : ℝ} (he : 0 < epsilon) :
    (∫ z, Real.sqrt (blockTotal p z)*
      ‖blockTagMean p b z-blockCenter p b epsilon z‖^2 ∂phaseHaar) ≤ Real.sqrt epsilon/2 := by
  have hs : CircleBounded (fun z => (Real.sqrt (blockTotal p z):ℂ)) :=
    CircleBounded.continuous (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_blockTotal hc)))
  have hec := ((circleBounded_blockTagMean hp hc b).sub
    (CircleBounded.continuous (continuous_blockCenter hp hc b he))).norm_sq
  have hi : Integrable (fun z => Real.sqrt (blockTotal p z)*
      ‖blockTagMean p b z-blockCenter p b epsilon z‖^2) phaseHaar := by
    apply integrable_real_of_circleBounded
    simpa only [Complex.ofReal_mul] using hs.mul hec
  have hi' := integral_mono hi (integrable_const (Real.sqrt epsilon/2))
    (fun z => sqrt_weighted_regularization_bound (blockTotal_nonneg hp z) he
        (norm_nonneg _) (blockCenter_error_bound hp hb he z))
  simpa only [integral_const,probReal_univ,one_smul] using hi'

lemma exists_block_center {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) {b : Fin m → ℂ}
    (hb : ∀ r, ‖b r‖ ≤ 1) {delta : ℝ} (hd : 0 < delta) :
    ∃ q : UnitAddCircle → ℂ, Continuous q ∧ (∀ z, ‖q z‖ ≤ 1) ∧
      (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) < delta := by
  have hd2 : 0 < delta^2 := sq_pos_of_pos hd
  refine ⟨blockCenter p b (delta^2),continuous_blockCenter hp hc b hd2,
    blockCenter_norm hp hb hd2, ?_⟩
  have h := blockCenter_integral_error hp hc hb hd2
  rw [Real.sqrt_sq hd.le] at h
  linarith

/-- The regularized center is genuinely smooth as a circle function whenever
its finite color densities are smooth; no regularity of beta is needed at zeros. -/
lemma contDiff_blockCenter_lift {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z)
    (hs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p r (x : UnitAddCircle)))
    (b : Fin m → ℂ) {epsilon : ℝ} (he : 0 < epsilon) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => blockCenter p b epsilon (x : UnitAddCircle)) := by
  have ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => blockTotal p (x : UnitAddCircle)) := by
    unfold blockTotal
    exact ContDiff.sum (fun r _ => hs r)
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => blockNumerator p b (x : UnitAddCircle)) := by
    unfold blockNumerator
    exact ContDiff.sum (fun r _ => (Complex.ofRealCLM.contDiff.comp (hs r)).mul contDiff_const)
  have hf := (ht.add contDiff_const).inv (fun x =>
    ne_of_gt (add_pos_of_nonneg_of_pos (blockTotal_nonneg hp (x : UnitAddCircle)) he))
  convert hf.smul hn using 1
  ext x
  simp [blockCenter,div_eq_mul_inv,mul_comm]

lemma blockTotal_reflection {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (e : Equiv.Perm (Fin m)) (hp : ∀ r z, p (e r) (-z) = p r z)
    (z : UnitAddCircle) : blockTotal p (-z) = blockTotal p z := by
  unfold blockTotal
  rw [← Equiv.sum_comp e (fun r => p r (-z))]
  simp only [hp]

lemma blockNumerator_reflection {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    {b : Fin m → ℂ} (e : Equiv.Perm (Fin m))
    (hp : ∀ r z, p (e r) (-z) = p r z) (hb : ∀ r, b (e r) = conj (b r))
    (z : UnitAddCircle) : blockNumerator p b (-z) = conj (blockNumerator p b z) := by
  unfold blockNumerator
  rw [← Equiv.sum_comp e (fun r => (p r (-z):ℂ)*b r)]
  simp only [hp,hb,map_sum,map_mul,Complex.conj_ofReal]

lemma blockCenter_reflection {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    {b : Fin m → ℂ} (e : Equiv.Perm (Fin m))
    (hp : ∀ r z, p (e r) (-z) = p r z) (hb : ∀ r, b (e r) = conj (b r))
    (epsilon : ℝ) (z : UnitAddCircle) :
    blockCenter p b epsilon (-z) = conj (blockCenter p b epsilon z) := by
  simp only [blockCenter,blockTotal_reflection e hp,
    blockNumerator_reflection e hp hb,map_div₀,Complex.conj_ofReal]

/-- Source 04 centering with its smoothness, norm, and conjugation requirements.
The explicit center even has norm at most one (the source permits two). -/
theorem exists_smooth_symmetric_block_center {m : ℕ}
    {p : Fin m → UnitAddCircle → ℝ} (hp : ∀ r z, 0 ≤ p r z)
    (hc : ∀ r, Continuous (p r))
    (hs : ∀ r, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => p r (x : UnitAddCircle)))
    {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1) (e : Equiv.Perm (Fin m))
    (hpr : ∀ r z, p (e r) (-z) = p r z) (hbr : ∀ r, b (e r) = conj (b r))
    {delta : ℝ} (hd : 0 < delta) :
    ∃ q : UnitAddCircle → ℂ, Continuous q ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x : UnitAddCircle)) ∧
      (∀ z, ‖q z‖ ≤ 2) ∧ (∀ z, q (-z) = conj (q z)) ∧
      (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p b z-q z‖^2 ∂phaseHaar) < delta := by
  have he : 0 < delta^2 := sq_pos_of_pos hd
  refine ⟨blockCenter p b (delta^2),continuous_blockCenter hp hc b he,
    contDiff_blockCenter_lift hp hs b he,?_,blockCenter_reflection e hpr hbr (delta^2),?_⟩
  · intro z
    exact (blockCenter_norm hp hb he z).trans (by norm_num)
  · have h := blockCenter_integral_error hp hc hb he
    rw [Real.sqrt_sq hd.le] at h
    linarith

end ThreeTorus
end
end

section

/-! Quantitative passage from the fixed pre-block model to actual color
 densities, source 04:239--286 and 409--437. No geometric approximation oracle
 is introduced: these are deterministic L1 stability estimates. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

public def colorL1Distance {m : ℕ} (p g : Fin m → UnitAddCircle → ℝ) : ℝ :=
  ∑ r, ∫ z, |p r z-g r z| ∂phaseHaar

lemma colorL1Distance_nonneg {m : ℕ} (p g : Fin m → UnitAddCircle → ℝ) :
    0 ≤ colorL1Distance p g :=
  Finset.sum_nonneg (fun _r _ => integral_nonneg (fun _ => abs_nonneg _))

lemma continuous_circle_integrable {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    Integrable f phaseHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_sqrt_le_sqrt_integral {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hp0 : ∀ z, 0 ≤ p z) :
    (∫ z, Real.sqrt (p z) ∂phaseHaar) ≤ Real.sqrt (∫ z, p z ∂phaseHaar) := by
  let sIntegral := ∫ z, Real.sqrt (p z) ∂phaseHaar
  have hi := continuous_circle_integrable hp
  have his := continuous_circle_integrable (Real.continuous_sqrt.comp hp)
  have hnon := integral_nonneg (μ := phaseHaar)
    (f := fun z : UnitAddCircle => (Real.sqrt (p z)-sIntegral)^2)
    (fun z => sq_nonneg (Real.sqrt (p z)-sIntegral))
  have heq (z : UnitAddCircle) : (Real.sqrt (p z)-sIntegral)^2 =
      p z-2*sIntegral*Real.sqrt (p z)+sIntegral^2 := by
    nlinarith [Real.sq_sqrt (hp0 z)]
  simp_rw [heq] at hnon
  erw [integral_add (hi.sub (his.const_mul (2*sIntegral))) (integrable_const _),
    integral_sub hi (his.const_mul (2*sIntegral)),integral_const_mul] at hnon
  simp only [integral_const,probReal_univ,one_smul] at hnon
  have hm : 0 ≤ ∫ z, p z ∂phaseHaar := integral_nonneg hp0
  have hs := Real.sqrt_nonneg (∫ z, p z ∂phaseHaar)
  have hsq := Real.sq_sqrt hm
  change sIntegral ≤ _
  change 0 ≤ (∫ z, p z ∂phaseHaar)-2*sIntegral*sIntegral+sIntegral^2 at hnon
  nlinarith

lemma sqrt_le_sqrt_add_sqrt_error {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hab : a-b ≤ e) : Real.sqrt a ≤ Real.sqrt b+Real.sqrt e := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hse := Real.sq_sqrt he
  have hna := Real.sqrt_nonneg a
  have hnb := Real.sqrt_nonneg b
  have hne := Real.sqrt_nonneg e
  nlinarith [mul_nonneg hnb hne]

/-- Total Hellinger loss is bounded by the square root of total color L1 loss. -/
theorem color_hellinger_stability {m : ℕ} {p g : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hg : ∀ r z, 0 ≤ g r z)
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r)) :
    (∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar) ≤
      (∫ z, Real.sqrt (blockTotal g z) ∂phaseHaar)+Real.sqrt (colorL1Distance p g) := by
  let E : UnitAddCircle → ℝ := fun z => ∑ r, |p r z-g r z|
  have hE : Continuous E := by unfold E; fun_prop
  have hE0 : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg (fun r _ => abs_nonneg _)
  have hEt : (∫ z, E z ∂phaseHaar) = colorL1Distance p g := by
    exact integral_finsetSum _ (fun r _ => continuous_circle_integrable ((hcp r).sub (hcg r)).abs)
  have hi := integral_mono
    (continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcp)))
    ((continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcg))).add
      (continuous_circle_integrable (Real.continuous_sqrt.comp hE)))
    (fun z => sqrt_le_sqrt_add_sqrt_error (blockTotal_nonneg hp z)
      (blockTotal_nonneg hg z) (hE0 z) (by
        unfold blockTotal
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum (fun r _ => le_abs_self _)))
  erw [integral_add
    (continuous_circle_integrable (Real.continuous_sqrt.comp (continuous_blockTotal hcg)))
    (continuous_circle_integrable (Real.continuous_sqrt.comp hE))] at hi
  have hsq := integral_sqrt_le_sqrt_integral hE hE0
  rw [hEt] at hsq
  dsimp only [Function.comp_def] at hi
  linarith

/-- Bounded weights transfer the model prediction integral to actual densities. -/
theorem color_weighted_stability {m : ℕ} {p g w : Fin m → UnitAddCircle → ℝ}
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r))
    (hcw : ∀ r, Continuous (w r)) {W : ℝ}
    (hw : ∀ r z, 0 ≤ w r z ∧ w r z ≤ W) :
    (∑ r, ∫ z, g r z*w r z ∂phaseHaar) ≤
      (∑ r, ∫ z, p r z*w r z ∂phaseHaar)+W*colorL1Distance p g := by
  have h (r : Fin m) : (∫ z, g r z*w r z ∂phaseHaar) ≤
      (∫ z, p r z*w r z ∂phaseHaar)+W*(∫ z, |p r z-g r z| ∂phaseHaar) := by
    have hpoint (z : UnitAddCircle) : g r z*w r z ≤
        p r z*w r z+W*|p r z-g r z| := by
      have h1 : (g r z-p r z)*w r z ≤ |p r z-g r z| * w r z := by
        apply mul_le_mul_of_nonneg_right _ (hw r z).1
        simpa only [abs_sub_comm] using le_abs_self (g r z-p r z)
      have h2 := mul_le_mul_of_nonneg_left (hw r z).2 (abs_nonneg (p r z-g r z))
      nlinarith
    have hi := integral_mono (continuous_circle_integrable ((hcg r).mul (hcw r)))
      (continuous_circle_integrable (((hcp r).mul (hcw r)).add
        (continuous_const.mul (((hcp r).sub (hcg r)).abs)))) hpoint
    erw [integral_add (continuous_circle_integrable ((hcp r).mul (hcw r)))
      (continuous_circle_integrable (continuous_const.mul (((hcp r).sub (hcg r)).abs))),
      integral_const_mul] at hi
    exact hi
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => h r)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,colorL1Distance] using hs

lemma colorL1Distance_triangle {m : ℕ} {p g h : Fin m → UnitAddCircle → ℝ}
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r))
    (hch : ∀ r, Continuous (h r)) :
    colorL1Distance p h ≤ colorL1Distance p g+colorL1Distance g h := by
  have hh (r : Fin m) : (∫ z, |p r z-h r z| ∂phaseHaar) ≤
      (∫ z, |p r z-g r z| ∂phaseHaar)+(∫ z, |g r z-h r z| ∂phaseHaar) := by
    have hi := integral_mono (continuous_circle_integrable (((hcp r).sub (hch r)).abs))
      (continuous_circle_integrable ((((hcp r).sub (hcg r)).abs).add
        (((hcg r).sub (hch r)).abs))) (fun z => abs_sub_le (p r z) (g r z) (h r z))
    erw [integral_add (continuous_circle_integrable (((hcp r).sub (hcg r)).abs))
      (continuous_circle_integrable (((hcg r).sub (hch r)).abs))] at hi
    exact hi
  simpa only [colorL1Distance,Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun r _ => hh r)

lemma colorL1Distance_mul_bound {m : ℕ} {p g f : Fin m → UnitAddCircle → ℝ}
    (hcp : ∀ r, Continuous (p r)) (hcg : ∀ r, Continuous (g r))
    (hcf : ∀ r, Continuous (f r)) {M : ℝ} (hM : ∀ r z, |f r z| ≤ M) :
    colorL1Distance (fun r z => p r z*f r z) (fun r z => g r z*f r z) ≤
      M*colorL1Distance p g := by
  have hh (r : Fin m) : (∫ z, |p r z*f r z-g r z*f r z| ∂phaseHaar) ≤
      M*(∫ z, |p r z-g r z| ∂phaseHaar) := by
    have hi := integral_mono
      (continuous_circle_integrable ((((hcp r).mul (hcf r)).sub ((hcg r).mul (hcf r))).abs))
      (continuous_circle_integrable (continuous_const.mul (((hcp r).sub (hcg r)).abs)))
      (fun z => by
        change |p r z*f r z-g r z*f r z| ≤ M*|p r z-g r z|
        rw [← sub_mul,abs_mul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM r z) (abs_nonneg _))
    erw [integral_const_mul] at hi
    exact hi
  simpa only [colorL1Distance,Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun r _ => hh r)

/-- The geometric amplification is finite and fixed before choosing any anchor
accuracy, even when the block length is very large. -/
lemma finite_error_propagation {E : ℕ → ℝ} {M t : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t)
    (h0 : E 0 ≤ t) (hstep : ∀ i, E (i+1) ≤ M*E i+t) (n : ℕ) :
    E n ≤ ((n:ℝ)+1)*M^n*t := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hMn : 1 ≤ M^(n+1) := one_le_pow₀ hM
    have hM0 : 0 ≤ M := le_trans (by norm_num) hM
    have hMul := mul_le_mul_of_nonneg_left ih hM0
    have htn := mul_le_mul_of_nonneg_right hMn ht
    have heq : M*(((n:ℝ)+1)*M^n*t) = ((n:ℝ)+1)*M^(n+1)*t := by
      rw [pow_succ]; ring
    rw [heq] at hMul
    have hs := hstep n
    push_cast
    nlinarith

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.TrackedPackets ===
section

namespace OAI

/-! Refresh and residue estimates, physical aggregates, tracked producers, pair/color aggregates, and colored states. -/

section

/-! Deterministic refresh--transmit estimate (03-signals, equation
`signal-refresh-error`).  Residues are the residues of the ACTUAL refreshed
indices, and the coefficient comparison is only required on their support.
No independence of the phase variable is used. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma sum_fibers_univ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) (p : ι → ℝ) :
    ∑ h, ∑ i, (if r i = h then p i else 0) = ∑ i, p i := by
  classical
  rw [Finset.sum_comm]
  simp

lemma sum_selected_fibers {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) (p : ι → ℝ) (H : Finset κ) :
    ∑ h ∈ H, ∑ i, (if r i = h then p i else 0) =
      ∑ i, if r i ∈ H then p i else 0 := by
  classical
  rw [Finset.sum_comm]
  congr 1
  ext i
  simp

lemma residue_total_error {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r : ι → κ) (p : ι → ℝ) (q : ℝ) :
    |(∑ i, p i)-q| ≤
      ∑ h, |(∑ i, if r i = h then p i else 0)-q/Fintype.card κ| := by
  classical
  have hc : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ i, p i)-q =
      ∑ h, ((∑ i, if r i = h then p i else 0)-q/Fintype.card κ) := by
    rw [Finset.sum_sub_distrib,sum_fibers_univ]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  rw [he]
  exact Finset.abs_sum_le_sum_abs _ _

lemma residue_selected_error {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) (p : ι → ℝ) (q : ℝ) (H : Finset κ) :
    |(∑ i, if r i ∈ H then p i else 0)-(H.card:ℝ)/Fintype.card κ*q| ≤
      ∑ h, |(∑ i, if r i = h then p i else 0)-q/Fintype.card κ| := by
  classical
  have he : (∑ i, if r i ∈ H then p i else 0)-(H.card:ℝ)/Fintype.card κ*q =
      ∑ h ∈ H, ((∑ i, if r i = h then p i else 0)-q/Fintype.card κ) := by
    rw [Finset.sum_sub_distrib,sum_selected_fibers]
    simp only [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_univ_sum_of_nonneg (fun h => abs_nonneg _))

lemma selected_coefficient_error {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (r : ι → κ) (H : Finset κ) (p : ι → ℝ) (c : ι → ℂ) (a : ℂ) {ρ : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hρ : 0 ≤ ρ)
    (hmatch : ∀ i, p i ≠ 0 → ‖c i-a‖ ≤ ρ) :
    ‖(∑ i, if r i ∈ H then (p i:ℂ)*c i else 0)-
      ((∑ i, if r i ∈ H then p i else 0):ℝ)*a‖ ≤ ρ*(∑ i, p i) := by
  classical
  have he : (∑ i, if r i ∈ H then (p i:ℂ)*c i else 0)-
      ((∑ i, if r i ∈ H then p i else 0):ℝ)*a =
      ∑ i, if r i ∈ H then (p i:ℂ)*(c i-a) else 0 := by
    simp only [Complex.ofReal_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r i ∈ H
    · simp only [if_pos h]
      ring
    · simp only [if_neg h,Complex.ofReal_zero,zero_mul,sub_zero]
  rw [he,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases h : r i ∈ H
  · simp only [if_pos h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    by_cases hz : p i = 0
    · simp only [hz,zero_mul,mul_zero,le_refl]
    · simpa only [mul_comm ρ] using mul_le_mul_of_nonneg_left (hmatch i hz) (hp i)
  · simp only [if_neg h,norm_zero]
    exact mul_nonneg hρ (hp i)

/-- Pointwise colored version, before integrating. The exact fraction is the
fraction of selected refreshed residue classes. -/
lemma refresh_transmit_pointwise {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (r : ι → κ) (H : Finset κ) (p : ι → ℝ) (c : ι → ℂ) (a e : ℂ)
    (q : ℝ) {γ ρ A : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hp : ∀ i, 0 ≤ p i) (he : ‖e‖ ≤ 1) (ha : ‖a‖ ≤ A)
    (hmatch : ∀ i, p i ≠ 0 → ‖c i-a‖ ≤ ρ) :
    |(∑ i, p i)+2*γ*(e*(∑ i, if r i ∈ H then (p i:ℂ)*c i else 0)).re-
      q*(1+2*(γ*(H.card:ℝ)/Fintype.card κ)*(e*a).re)| ≤
      (1+2*γ*A)*(∑ h, |(∑ i, if r i = h then p i else 0)-q/Fintype.card κ|)+
      2*γ*ρ*(∑ i, p i) := by
  classical
  let t := ∑ i, p i
  let s := ∑ i, if r i ∈ H then p i else 0
  let v := ∑ i, if r i ∈ H then (p i:ℂ)*c i else 0
  let u : ℝ := (H.card:ℝ)/Fintype.card κ
  let E := ∑ h, |(∑ i, if r i = h then p i else 0)-q/Fintype.card κ|
  have hEt : |t-q| ≤ E := residue_total_error r p q
  have hEs : |s-u*q| ≤ E := residue_selected_error r p q H
  have hv : ‖v-(s:ℂ)*a‖ ≤ ρ*t := selected_coefficient_error r H p c a hp hρ hmatch
  have her : |(e*(v-(s:ℂ)*a)).re| ≤ ρ*t := calc
    _ ≤ ‖e*(v-(s:ℂ)*a)‖ := Complex.abs_re_le_norm _
    _ = ‖e‖*‖v-(s:ℂ)*a‖ := norm_mul _ _
    _ ≤ 1*‖v-(s:ℂ)*a‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ρ*t := by simpa only [one_mul] using hv
  have hea : |(e*a).re| ≤ A := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using ha))
  have hcoef : |(e*(v-(s:ℂ)*a)).re+(s-u*q)*(e*a).re| ≤ ρ*t+E*A := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add her (mul_le_mul hEs hea (abs_nonneg _) (Finset.sum_nonneg (fun h _ => abs_nonneg _)))
  have heq : t+2*γ*(e*v).re-q*(1+2*(γ*(H.card:ℝ)/Fintype.card κ)*(e*a).re) =
      (t-q)+2*γ*((e*(v-(s:ℂ)*a)).re+(s-u*q)*(e*a).re) := by
    simp only [mul_sub,Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    dsimp [u]
    ring
  change |t+2*γ*(e*v).re-q*(1+2*(γ*(H.card:ℝ)/Fintype.card κ)*(e*a).re)| ≤ _
  rw [heq]
  calc
    _ ≤ |t-q|+|2*γ*((e*(v-(s:ℂ)*a)).re+(s-u*q)*(e*a).re)| := abs_add_le _ _
    _ = |t-q|+2*γ*|(e*(v-(s:ℂ)*a)).re+(s-u*q)*(e*a).re| := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hγ)]
    _ ≤ E+2*γ*(ρ*t+E*A) := add_le_add hEt
      (mul_le_mul_of_nonneg_left hcoef (mul_nonneg (by norm_num) hγ))
    _ = _ := by dsimp [E,t]; ring

/-- Summed residue discrepancy, for one color. -/
public def refreshResidueError {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) (p : ι → UnitAddCircle → ℝ) (q : UnitAddCircle → ℝ) (z : UnitAddCircle) : ℝ :=
  ∑ h, |(∑ i, if r i = h then p i z else 0)-q z/Fintype.card κ|

public def refreshSignalAggregate {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (r : ι → κ) (H : Finset κ) (p : ι → UnitAddCircle → ℝ) (c : ι → ℂ)
    (γ : ℝ) (e : UnitAddCircle → ℂ) (z : UnitAddCircle) : ℝ :=
  (∑ i, p i z)+2*γ*(e z*(∑ i, if r i ∈ H then (p i z:ℂ)*c i else 0)).re

lemma continuous_refreshResidueError {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) {p : ι → UnitAddCircle → ℝ} {q : UnitAddCircle → ℝ}
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) : Continuous (refreshResidueError r p q) := by
  unfold refreshResidueError
  apply continuous_finsetSum
  intro h _
  apply Continuous.abs
  apply Continuous.sub _ (hq.div_const _)
  apply continuous_finsetSum
  intro i _
  split_ifs <;> first | exact hp i | exact continuous_const

lemma continuous_refreshSignalAggregate {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (r : ι → κ) (H : Finset κ) {p : ι → UnitAddCircle → ℝ} (c : ι → ℂ)
    (γ : ℝ) {e : UnitAddCircle → ℂ} (hp : ∀ i, Continuous (p i)) (he : Continuous e) :
    Continuous (refreshSignalAggregate r H p c γ e) := by
  unfold refreshSignalAggregate
  apply Continuous.add (continuous_finsetSum _ (fun i _ => hp i))
  apply Continuous.const_mul
  apply Complex.continuous_re.comp
  apply he.mul
  apply continuous_finsetSum
  intro i _
  split_ifs <;> first | exact (Complex.continuous_ofReal.comp (hp i)).mul_const _ | exact continuous_const

/-- Exact manuscript constant, for the actual selected residue family. Here
`g` is any final transmission density; its L1 mismatch with the explicit
signal aggregate is retained as `T`, not silently dropped. -/
theorem refresh_transmit_L1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ]
    (r : ι → κ) (H : Finset κ) {p : ι → UnitAddCircle → ℝ} (c : ι → ℂ)
    {a e : UnitAddCircle → ℂ} {q g : UnitAddCircle → ℝ} {γ ρ A : ℝ}
    (hp : ∀ i, Continuous (p i)) (ha : Continuous a) (he : Continuous e)
    (hq : Continuous q) (hg : Continuous g)
    (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hp0 : ∀ i z, 0 ≤ p i z)
    (he1 : ∀ z, ‖e z‖ ≤ 1) (haA : ∀ z, ‖a z‖ ≤ A)
    (hmatch : ∀ i z, p i z ≠ 0 → ‖c i-a z‖ ≤ ρ) :
    (∫ z, |g z-q z*(1+2*(γ*(H.card:ℝ)/Fintype.card κ)*(e z*a z).re)| ∂phaseHaar) ≤
      (∫ z, |g z-refreshSignalAggregate r H p c γ e z| ∂phaseHaar)+
      (1+2*γ*A)*(∫ z, refreshResidueError r p q z ∂phaseHaar)+
      2*γ*ρ*((∫ z, |q z| ∂phaseHaar)+(∫ z, refreshResidueError r p q z ∂phaseHaar)) := by
  let E := refreshResidueError r p q
  let t := fun z => ∑ i, p i z
  let model := refreshSignalAggregate r H p c γ e
  let target := fun z => q z*(1+2*(γ*(H.card:ℝ)/Fintype.card κ)*(e z*a z).re)
  have hEc : Continuous E := continuous_refreshResidueError r hp hq
  have htc : Continuous t := continuous_finsetSum _ (fun i _ => hp i)
  have hmc : Continuous model := continuous_refreshSignalAggregate r H c γ hp he
  have htar : Continuous target := by
    exact hq.mul (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp (he.mul ha))))
  have hE := continuous_circle_integrable hEc
  have ht := continuous_circle_integrable htc
  have hm := continuous_circle_integrable hmc
  have htarget := continuous_circle_integrable htar
  have htq : (∫ z, t z ∂phaseHaar) ≤ (∫ z, |q z| ∂phaseHaar)+(∫ z, E z ∂phaseHaar) := by
    have hb z : t z ≤ |q z|+E z := by
      have hh := residue_total_error r (fun i => p i z) (q z)
      change |t z-q z| ≤ E z at hh
      linarith [le_abs_self (t z-q z),le_abs_self (q z)]
    have hh := integral_mono ht ((continuous_circle_integrable hq).abs.add hE) hb
    dsimp only [Pi.add_apply] at hh
    rwa [integral_add (continuous_circle_integrable hq).abs hE] at hh
  have hpoint z : |model z-target z| ≤ (1+2*γ*A)*E z+2*γ*ρ*t z :=
    refresh_transmit_pointwise r H (fun i => p i z) c (a z) (e z) (q z) hγ hρ
      (fun i => hp0 i z) (he1 z) (haA z) (fun i => hmatch i z)
  have hb := integral_mono (hm.sub htarget).abs
    ((hE.const_mul (1+2*γ*A)).add (ht.const_mul (2*γ*ρ))) hpoint
  dsimp only [Pi.add_apply,Pi.sub_apply] at hb
  rw [integral_add (hE.const_mul (1+2*γ*A)) (ht.const_mul (2*γ*ρ)),
    integral_const_mul,integral_const_mul] at hb
  have htq' := mul_le_mul_of_nonneg_left htq
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hγ) hρ)
  have htri := integral_abs_sub_triangle (continuous_circle_integrable hg) hm htarget
  change (∫ z, |g z-target z| ∂phaseHaar) ≤
    (∫ z, |g z-model z| ∂phaseHaar)+(1+2*γ*A)*(∫ z, E z ∂phaseHaar)+
    2*γ*ρ*((∫ z, |q z| ∂phaseHaar)+(∫ z, E z ∂phaseHaar))
  linarith

end ThreeTorus
end
end

section

/-! Exact arithmetic conversion of refreshed integer residues to the unit
fraction used in the signal. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

 public def signalResidue (P : ℕ) [NeZero P] (j : ℤ) : Fin P :=
  ⟨(j:ZMod P).val,ZMod.val_lt _⟩

lemma signalResidue_eq_iff (P : ℕ) [NeZero P] (j : ℤ) (h : Fin P) :
    signalResidue P j = h ↔ j % (P:ℤ) = (h.val:ℤ) % (P:ℤ) := by
  have hmod : (h.val:ℤ) % (P:ℤ) = h.val := Int.emod_eq_of_lt
    (by exact_mod_cast (Nat.zero_le h.val)) (by exact_mod_cast h.isLt)
  rw [hmod,Fin.ext_iff]
  constructor
  · intro hh
    have he := congrArg (fun n : ℕ => (n:ℤ)) hh
    change ((j:ZMod P).val:ℤ) = h.val at he
    rwa [ZMod.val_intCast] at he
  · intro hh
    have he : ((j:ZMod P).val:ℤ) = h.val := by rwa [ZMod.val_intCast]
    exact_mod_cast he

public def signalUnitResidues (P : ℕ) [NeZero P] : Finset (Fin P) := by
  classical
  exact Finset.univ.filter (fun h => IsUnit (h.val:ZMod P))

lemma mem_signalUnitResidues (P : ℕ) [NeZero P] (h : Fin P) :
    h ∈ signalUnitResidues P ↔ IsUnit (h.val:ZMod P) := by
  classical
  simp [signalUnitResidues]

lemma signalResidue_mem_units (P : ℕ) [NeZero P] (j : ℤ) :
    signalResidue P j ∈ signalUnitResidues P ↔ IsUnit (j:ZMod P) := by
  rw [mem_signalUnitResidues]
  change IsUnit (((j:ZMod P).val:ℕ):ZMod P) ↔ _
  simp

lemma signalUnitResidues_card_pos (P : ℕ) [NeZero P] :
    0 < (signalUnitResidues P).card := by
  apply Finset.card_pos.mpr
  refine ⟨signalResidue P 1,?_⟩
  rw [signalResidue_mem_units]
  simpa only [Int.cast_one] using (isUnit_one : IsUnit (1:ZMod P))

/-- The selected finite residue classes are exactly the source unit group. -/
lemma signalUnitResidues_card (P : ℕ) [NeZero P] :
    (signalUnitResidues P).card = Fintype.card (ZMod P)ˣ := by
  classical
  let f : (ZMod P)ˣ → ↥(signalUnitResidues P) := fun u =>
    ⟨⟨(u:ZMod P).val,ZMod.val_lt _⟩,by
      rw [mem_signalUnitResidues]
      simpa only [ZMod.natCast_zmod_val] using u.isUnit⟩
  have hf : Bijective f := by
    constructor
    · intro u v he
      apply Units.ext
      apply ZMod.val_injective P
      exact congrArg (fun x : ↥(signalUnitResidues P) => x.val.val) he
    · intro h
      have hu := (mem_signalUnitResidues P h.val).mp h.property
      refine ⟨hu.unit,Subtype.ext (Fin.ext ?_)⟩
      change (hu.unit:ZMod P).val = h.val.val
      rw [hu.unit_spec,ZMod.val_natCast_of_lt h.val.isLt]
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

/-- The source's exact positive strength after residue refresh. -/
public def refreshedStrength (P : ℕ) [NeZero P] (γ : ℝ) : ℝ :=
  γ*((signalUnitResidues P).card:ℝ)/P

lemma refreshedStrength_eq_unit_fraction (P : ℕ) [NeZero P] (γ : ℝ) :
    refreshedStrength P γ = γ*(Fintype.card (ZMod P)ˣ:ℝ)/P := by
  rw [refreshedStrength,signalUnitResidues_card]

lemma refreshedStrength_pos (P : ℕ) [NeZero P] {γ : ℝ} (hγ : 0 < γ) :
    0 < refreshedStrength P γ := by
  unfold refreshedStrength
  exact div_pos (mul_pos hγ (by exact_mod_cast signalUnitResidues_card_pos P))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P))

lemma refreshedStrength_le (P : ℕ) [NeZero P] {γ : ℝ} (hγ : 0 ≤ γ) :
    refreshedStrength P γ ≤ γ := by
  have hP : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  rw [refreshedStrength,div_le_iff₀ hP]
  have hh : (signalUnitResidues P).card ≤ P := by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ (s := signalUnitResidues P))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hγ

lemma signal_sum_aggregate {ι : Type*} [Fintype ι] (P : ℕ) [NeZero P]
    (γ B : ℝ) (d : ℝ → ℂ) (m : ι → ℤ) (p : ι → UnitAddCircle → ℝ)
    (N : ℤ) (z : UnitAddCircle) :
    (∑ i, p i z*signalCircleModel P γ B d (m i) (N • z)) =
      refreshSignalAggregate (fun i => signalResidue P (m i)) (signalUnitResidues P)
        p (fun i => d ((m i:ℝ)/B)) γ (fun z => fourier (-1) (N • z)) z := by
  classical
  unfold refreshSignalAggregate signalCircleModel
  simp only [mul_add,mul_one,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum,Complex.re_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : IsUnit (m i:ZMod P)
  · have hh := (signalResidue_mem_units P (m i)).mpr hu
    simp only [if_pos hu,if_pos hh,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  · have hh : signalResidue P (m i) ∉ signalUnitResidues P :=
      fun h => hu ((signalResidue_mem_units P (m i)).mp h)
    simp [hu,hh]

end ThreeTorus
end
end

section

/-! Physical vectors and spectral densities grouped by their actual source
packet. No spectral data is chosen independently of the literal amplitudes. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

 public def outputVector {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (i : ι) (x : TripleTorus) : ℂ :=
  ∑ j : ↥(S i), packet (G.m ⟨i,j⟩) (G.A ⟨i,j⟩) x

 public def outputDensity {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (i : ι) (z : UnitAddCircle) : ℝ :=
  ∑ j : ↥(S i), G.density ⟨i,j⟩ z

lemma continuous_outputDensity {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (i : ι) : Continuous (outputDensity G i) :=
  continuous_finsetSum _ (fun _ _ => G.density_continuous _)

lemma outputDensity_nonneg {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (i : ι) (z : UnitAddCircle) :
    0 ≤ outputDensity G i z := Finset.sum_nonneg (fun _ _ => G.density_nonneg _ z)

lemma continuous_outputVector {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (i : ι) : Continuous (outputVector G i) := by
  apply continuous_finsetSum
  intro j _
  exact continuous_packet (G.continuous_amplitude ⟨i,j⟩)

lemma outputVector_eq_retained {ι : Type*} {S : ι → Finset ℤ}
    (F : PassagePackets ι) (G : PassagePackets (PassageOutputIndex S))
    (ψ : UnitAddCircle → ℝ) (χ : ι → ℝ → UnitAddCircle → ℝ)
    (H : ℕ → UnitAddCircle → UnitAddCircle) (n : ℕ)
    (hm : ∀ i, G.m i = i.2.val)
    (hA : ∀ i, G.A i = retainedAmplitude ψ (χ i.1) (F.m i.1) H (F.A i.1) n i.2.val)
    (i : ι) :
    outputVector G i = retainedPassage (F.m i) (H n) (F.A i) (S i)
      (fun j => χ i ((j:ℝ)/n)) ψ := by
  funext x
  unfold outputVector
  simp_rw [hm,hA]
  exact Finset.sum_coe_sort (S i) (fun j =>
    packet j (retainedAmplitude ψ (χ i) (F.m i) H (F.A i) n j) x)

lemma outputVector_spectral_moment {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S))
    (hi : Injective G.m) (hmod : G.SpareIndependent) (i : ι) (k : ℤ) :
    (∫ x : TripleTorus, starRingEnd ℂ (outputVector G i x)*
      outputVector G i (twistIter (fun a => (G.periodic.lift a:UnitAddCircle)) k x) ∂tripleVolume) =
      ∫ z, (outputDensity G i z:ℂ)*fourier k z ∂AddCircle.haarAddCircle := by
  have hφ : Continuous (fun a => (G.periodic.lift a:UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).comp G.speed_continuous
  have hc := disjoint_packet_list_correlation (fun j : ↥(S i) => G.m ⟨i,j⟩)
    (fun j => G.A ⟨i,j⟩) (fun j => G.continuous_amplitude ⟨i,j⟩) hφ
    (fun a b hab he => (hab (by simpa using hi he)).elim) k
  rw [show (∫ x : TripleTorus, starRingEnd ℂ (outputVector G i x)*
      outputVector G i (twistIter (fun a => (G.periodic.lift a:UnitAddCircle)) k x) ∂tripleVolume) =
    ∑ j : ↥(S i), ∫ z, fourier k z ∂packetSpectralMeasure
      (fun a => (G.periodic.lift a:UnitAddCircle)) (G.m ⟨i,j⟩) (G.A ⟨i,j⟩) from hc]
  simp_rw [G.density_spectral hmod]
  simp_rw [moment_withDensity_real (G.density_continuous _).measurable (G.density_nonneg _) (fourier k)]
  unfold outputDensity
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  have hint (j : ↥(S i)) : Integrable (fun z => (G.density ⟨i,j⟩ z:ℂ)*fourier k z)
      AddCircle.haarAddCircle :=
    (((Complex.continuous_ofReal.comp (G.density_continuous ⟨i,j⟩)).mul (fourier k).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (integral_finsetSum _ (fun j _ => hint j)).symm

/-- L1 error of a finite sum, with continuity discharging integrability. -/
lemma integral_abs_sum_sub_le {ι : Type*} [Fintype ι]
    {p q : ι → UnitAddCircle → ℝ} (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i)) :
    (∫ z, |(∑ i, p i z)-(∑ i, q i z)| ∂phaseHaar) ≤
      ∑ i, ∫ z, |p i z-q i z| ∂phaseHaar := by
  have he z : (∑ i, p i z)-(∑ i, q i z) = ∑ i, (p i z-q i z) :=
    (Finset.sum_sub_distrib (s := Finset.univ) (fun i => p i z) (fun i => q i z)).symm
  simp_rw [he]
  have hint (i : ι) : Integrable (fun z => |p i z-q i z|) phaseHaar :=
    continuous_circle_integrable ((hp i).sub (hq i)).abs
  calc
    _ ≤ ∫ z, ∑ i, |p i z-q i z| ∂phaseHaar := integral_mono
      (continuous_circle_integrable (continuous_finsetSum _ (fun i _ => (hp i).sub (hq i))).abs)
      (integrable_finsetSum _ (fun i _ => hint i))
      (fun z => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := integral_finsetSum _ (fun i _ => hint i)

end ThreeTorus
end
end

section

/-! Actual transmission with support-linked tracking and its smooth geometric
family. Its positive strength precedes every later finite literal packet list. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_signal_tracked_family
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ α : ℝ, ∃ L : ℕ, ∃ γ₀ : ℝ,
      0 < α ∧ α < b/2 ∧ 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ c : ℕ, 0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let ρ := signalJitter α γ d (signalPrimeProduct L) B c
      let J := quantileCircleJitter ρ cut
      let J₀ := lawJitter ρ cut
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧ Integrable ρ ∧
      (∀ y, 0 < ρ y) ∧ (∫ y, ρ y = 1) ∧
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ e : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ e
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ e (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z*signalCircleModel
              (signalPrimeProduct L) γ B d (F.m i) ((n:ℤ) • z)| ∂phaseHaar) < ε) ∧
          (∀ i, ∃ x ∈ F.core i.1,
            |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| < η ∧
            ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
              ((F.m i.1:ℝ)*F.V x:UnitAddCircle) < η) := by
  classical
  obtain ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,hfamily⟩ := exists_signal_state_family hb hbD hd hdc hdr hd0 hds
  refine ⟨α,L,γ₀,hα,hαb,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hstate⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod B hB hm ε η hε hη
  obtain ⟨P,_hP,hPV⟩ := F.speed_bound
  obtain ⟨M,_hM,hMm⟩ := F.angular_bound
  have hD i : |(F.m i:ℝ)/B| ≤ M/B := by
    rw [abs_div,abs_of_pos hB]
    exact div_le_div_of_nonneg_right (hMm i) hB.le
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτη : τ < η/2 := by dsimp [τ]; linarith
  obtain ⟨c,hc,hbud⟩ := ((hstate ι F hi hmod B hB hm ε τ hε hτ).and
    (support_drift_budgets (D := M/B) (P := P) (M := M) hB hη)).exists
  obtain ⟨hcp,δ,cut,χ,Δ,H,hδ,hδ',hχ,_hχd,hΔ,hΔt,hHc,hHe,
    hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc
  have hb := hbud.2 τ hτ hτη
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (lawJitter_smooth cut hρs hρi hρp hρm).continuous
    (periodize_periodic _)
  refine ⟨c,hcp,δ,cut,Δ,H,hδ,hδ',hΔ,hΔt,hHc,hHe,hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,?_⟩
  filter_upwards [hgood,hb.2 R] with n hn hnb
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup⟩ := hn
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,?_⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ))
        (lawJitter (signalJitter α γ d (signalPrimeProduct L) B c) cut)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro i
    obtain ⟨x,hx,ha,ht⟩ := literal_output_tracking hcp hnp hB hD hPV hMm hRJ
      (fun i j hj => (hS n hnp i j).mp hj) (fun i => (hχ i).2.2.2.2) hGm hGV i
    exact ⟨x,hx,ha.trans_lt hb.1,fun y => (ht y).trans_lt hnb.2⟩

end ThreeTorus
end
end

section

/-! The actual neutral refresh, including arbitrarily small linked angular
and temporal drift. Constants are chosen in the manuscript order: carrier,
then broad jitter, and last the passage integer. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

theorem exists_neutral_tracked_family {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {B D ε η : ℝ} (hB : 0 < B) (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D)
    (hε : 0 < ε) (hη : 0 < η) {Q : ℕ} [NeZero Q] (hQ : 0 < Q) :
    ∃ c : ℕ, 0 < c ∧ ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
      ∃ Δ : ℕ → ℝ, ∃ H : ℕ → UnitAddCircle → UnitAddCircle,
      0 < δ ∧ δ < 1/8 ∧ 0 < L ∧
      (∀ n, 0 < n → |Δ n| ≤ (n:ℝ)⁻¹) ∧ Tendsto Δ atTop (𝓝 0) ∧
      (∀ n, Continuous (H n)) ∧
      (∀ n (x : ℝ), H n (x:UnitAddCircle) =
        ((n:ℝ)*((∫ t in 0..x, (c:ℝ)+F.V t)+Δ n*x):UnitAddCircle)) ∧
      let J := neutralJitter cut L 0
      let J₀ := neutralJitterReal cut L 0
      let σ := fun (n : ℕ) a => (((1+J a/n)/n:ℝ):UnitAddCircle)
      (∀ n, Smooth (torusPassage (H n) (σ n)) ∧ Smooth (torusPassage (H n) (σ n)).symm ∧
        MeasurePreserving (torusPassage (H n) (σ n)) μ μ) ∧
      (∀ n, 0 < n → ∀ x : Cover,
        torusPassage (H n) (σ n) (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ 1 ((n:ℝ)⁻¹,Δ n) x) ∧
        (torusPassage (H n) (σ n)).symm (project x) =
          project (passageFamily (fun t => (c:ℝ)+F.V t) J₀ (-1) ((n:ℝ)⁻¹,Δ n) x)) ∧
      (∀ r : ℝ, ∀ K : Set Cover, IsCompact K → ∀ d : ℕ,
        TendstoUniformlyOn
          (fun (n : ℕ) x => iteratedFDeriv ℝ d
            (passageFamily (fun t => (c:ℝ)+F.V t) J₀ r ((n:ℝ)⁻¹,Δ n)) x)
          (fun x => iteratedFDeriv ℝ d (fun y : Cover => ![y 0+r*((c:ℝ)+F.V (y 1)),y 1,y 2]) x)
          atTop K) ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε ∧
            (∑ h : Fin Q, ∫ z,
              |(∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0)-
                  (Q:ℝ)⁻¹*F.density i z| ∂phaseHaar) < ε) ∧
          (∀ i, ∃ x ∈ F.core i.1,
            |(G.m i:ℝ)/((n:ℝ)*c*B)-(F.m i.1:ℝ)/B| < η ∧
            ∀ y, dist ((G.m i:ℝ)*G.V y:UnitAddCircle)
              ((F.m i.1:ℝ)*F.V x:UnitAddCircle) < η) := by
  classical
  obtain ⟨P,_hP,hPV⟩ := F.speed_bound
  obtain ⟨M,_hM,hMm⟩ := F.angular_bound
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτη : τ < η/2 := by dsimp [τ]; linarith
  obtain ⟨c,hc,hbud⟩ := ((eventually_neutral_state_family F hi hmod hQ hε hτ).and
    (support_drift_budgets (D := D) (P := P) (M := M) hB hη)).exists
  obtain ⟨hcp,δ,cut,L,χ,Δ,H,hδ,hδ',hL,hχ,_hχd,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc
  have hb := hbud.2 τ hτ hτη
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (neutralJitterReal_smooth cut L 0).continuous
    (neutralJitterReal_periodic cut L 0)
  refine ⟨c,hcp,δ,cut,L,Δ,H,hδ,hδ',hL,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,?_⟩
  filter_upwards [hgood,hb.2 R] with n hn hnb
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup⟩ := hn
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,?_⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hr (h : Fin Q) : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i)
          ((S n i).filter (fun j => j % (Q:ℤ) = (h.val:ℤ) % (Q:ℤ))) n =
        (fun z => ∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0) := by
      rw [hgroup]
      funext z
      apply Finset.sum_congr rfl
      intro j _
      simp only [signalResidue_eq_iff Q]
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    simp_rw [hr] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.2⟩
  · intro i
    obtain ⟨x,hx,ha,ht⟩ := literal_output_tracking hcp hnp hB hD hPV hMm hRJ
      (fun i j hj => (hS n hnp i j).mp hj) (fun i => (hχ i).2.2.2.2) hGm hGV i
    exact ⟨x,hx,ha.trans_lt hb.1,fun y => (ht y).trans_lt hnb.2⟩

end ThreeTorus
end
end

section

/-! Unconditional constructors of the tracked geometric state data. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

theorem exists_neutral_geometry_state {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {B D ε η : ℝ} (hB : 0 < B) (hD : ∀ i, |(F.m i:ℝ)/B| ≤ D)
    (hε : 0 < ε) (hη : 0 < η) {Q : ℕ} [NeZero Q] (hQ : 0 < Q) :
    ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
        Injective G.m ∧ G.SpareIndependent ∧
        G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
        (∀ i,
          (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
            outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
          (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε ∧
          (∑ h : Fin Q, ∫ z,
            |(∑ j : ↥(S n i), if signalResidue Q j.val = h then G.density ⟨i,j⟩ z else 0)-
              (Q:ℝ)⁻¹*F.density i z| ∂phaseHaar) < ε) ∧
        StateTracks F G Sigma.fst B (g.scale B n) η := by
  obtain ⟨c,hc,δ,cut,L,Δ,H,_hδ,_hδ',_hL,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit,S,hgood⟩ :=
    exists_neutral_tracked_family F hi hmod hB hD hε hη hQ
  let g : PassageGeometryFamily F.V :=
    ⟨c,hc,Δ,H,neutralJitter cut L 0,neutralJitterReal cut L 0,(fun _ => rfl),
      continuous_neutralJitter cut L 0,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  exact ⟨g,S,hgood⟩

theorem exists_signal_geometry_state
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ B : ℝ, 0 < B →
      (∀ i, b ≤ |(F.m i:ℝ)/B|) →
      ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z*signalCircleModel
              (signalPrimeProduct L) γ B d (F.m i) ((n:ℤ) • z)| ∂phaseHaar) < ε) ∧
          StateTracks F G Sigma.fst B (g.scale B n) η := by
  obtain ⟨α,L,γ₀,_hα,_hαb,hL,hLD,hγ₀,hfamily⟩ := exists_signal_tracked_family hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hstate⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod B hB hm ε η hε hη
  obtain ⟨c,hc,δ,cut,Δ,H,_hδ,_hδ',hΔ,hΔt,hHc,hHe,
    hρs,hρi,hρp,hρm,hgeo,hgraph,hlimit,S,hgood⟩ := hstate ι F hi hmod B hB hm ε η hε hη
  let ρ := signalJitter α γ d (signalPrimeProduct L) B c
  let g : PassageGeometryFamily F.V :=
    ⟨c,hc,Δ,H,quantileCircleJitter ρ cut,lawJitter ρ cut,(fun _ => rfl),
      continuous_quantileCircleJitter cut hρs hρi hρp hρm,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  exact ⟨g,S,hgood⟩

end ThreeTorus
end
end

section

/-! The continuity step in actual refresh--transmit. These estimates are
pointwise on genuine packet supports and require no independence hypothesis. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

lemma normalized_band_under_drift {x y b D e : ℝ}
    (hlo : b+e ≤ |x|) (hhi : |x| ≤ D-e) (hxy : |y-x| < e) :
    b < |y| ∧ |y| < D := by
  have hh := abs_abs_sub_abs_le_abs_sub y x
  have ha := abs_lt.mp (hh.trans_lt hxy)
  constructor <;> linarith

theorem coefficient_match_drift_budget {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {d : ℝ → ℂ} (hd : Continuous d) (hdc : HasCompactSupport d)
    (a : ι → UnitAddCircle → ℂ) (ha : ∀ i, Continuous (a i))
    {B ω e : ℝ} (he : 0 < e)
    (hmatch : ∀ i x, x ∈ F.core i →
      ‖d ((F.m i:ℝ)/B)-a i ((F.m i:ℝ)*F.V x:UnitAddCircle)‖ ≤ ω) :
    ∃ η : ℝ, 0 < η ∧ ∀ (κ : Type*) (G : PassagePackets κ) (parent : κ → ι) (B' : ℝ),
      (∀ j z, G.density j z ≠ 0 → ∃ x ∈ F.core (parent j),
        |(G.m j:ℝ)/B'-(F.m (parent j):ℝ)/B| < η ∧
        dist z ((F.m (parent j):ℝ)*F.V x:UnitAddCircle) < η) →
      ∀ j z, G.density j z ≠ 0 → ‖d ((G.m j:ℝ)/B')-a (parent j) z‖ ≤ ω+e := by
  obtain ⟨η₁,hη₁,hU₁⟩ := Metric.uniformContinuous_iff.mp
    (hdc.uniformContinuous_of_continuous hd) (e/2) (half_pos he)
  have hau : UniformContinuous (fun z => fun i => a i z) := uniformContinuous_pi.mpr
    (fun i => CompactSpace.uniformContinuous_of_continuous (ha i))
  obtain ⟨η₂,hη₂,hU₂⟩ := Metric.uniformContinuous_iff.mp hau (e/2) (half_pos he)
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro κ G parent B' htrack j z hz
  obtain ⟨x,hx,hidx,ht⟩ := htrack j z hz
  have h₁ : dist (d ((G.m j:ℝ)/B')) (d ((F.m (parent j):ℝ)/B)) < e/2 :=
    hU₁ (by simpa only [Real.dist_eq] using hidx.trans_le (min_le_left _ _))
  have h₂ : dist (a (parent j) ((F.m (parent j):ℝ)*F.V x:UnitAddCircle))
      (a (parent j) z) < e/2 := by
    apply (dist_le_pi_dist (fun i => a i ((F.m (parent j):ℝ)*F.V x:UnitAddCircle))
      (fun i => a i z) (parent j)).trans_lt
    exact hU₂ (by rw [dist_comm]; exact ht.trans_le (min_le_right _ _))
  have hm := hmatch (parent j) x hx
  rw [← dist_eq_norm] at hm ⊢
  have hh := (dist_triangle (d ((G.m j:ℝ)/B')) (d ((F.m (parent j):ℝ)/B))
    (a (parent j) z)).trans (add_le_add le_rfl
      (dist_triangle (d ((F.m (parent j):ℝ)/B))
        (a (parent j) ((F.m (parent j):ℝ)*F.V x:UnitAddCircle)) (a (parent j) z)))
  linarith

end ThreeTorus
end
end

section

/-! Actual two-passage sums, still expressed in their literal final packet state. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

 public def pairOutputVector {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (i : ι) (x : TripleTorus) : ℂ :=
  ∑ j : ↥(S i), outputVector K ⟨i,j⟩ x

 public def pairOutputDensity {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (i : ι) (z : UnitAddCircle) : ℝ :=
  ∑ j : ↥(S i), outputDensity K ⟨i,j⟩ z

lemma continuous_pairOutputVector {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (i : ι) : Continuous (pairOutputVector K i) :=
  continuous_finsetSum _ (fun _ _ => continuous_outputVector K _)

lemma continuous_pairOutputDensity {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (i : ι) : Continuous (pairOutputDensity K i) :=
  continuous_finsetSum _ (fun _ _ => continuous_outputDensity K _)

lemma transmission_sum_budget {ι : Type*} [Fintype ι] (S : ι → Finset ℤ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i : ι,
      (Fintype.card ↥(S i):ℝ)*e < τ ∧ (Fintype.card ↥(S i):ℝ)^2*e < τ := by
  classical
  let J : ℝ := Fintype.card (PassageOutputIndex S)
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  obtain ⟨e,he,heb⟩ := exists_pos_mul_lt hτ (J^2+J+1)
  refine ⟨e,he,fun i => ?_⟩
  have hcard : (Fintype.card ↥(S i):ℝ) ≤ J := by
    dsimp [J]
    exact_mod_cast (Fintype.card_le_of_injective (f := fun j : ↥(S i) => (⟨i,j⟩ : PassageOutputIndex S))
      (fun _ _ h => by simpa using h))
  have hcard0 : (0:ℝ) ≤ Fintype.card ↥(S i) := Nat.cast_nonneg _
  have hs : (Fintype.card ↥(S i):ℝ)^2 ≤ J^2 := by gcongr
  constructor <;> nlinarith

lemma transmission_pair_physical {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S))
    (K : PassagePackets (PassageOutputIndex T))
    {H : UnitAddCircle → UnitAddCircle} (hH : Continuous H)
    {e τ : ℝ} (i : ι)
    (he : ∀ j, physicalError (packet (G.m j) (G.A j)) (outputVector K j ∘ passageChart H) < e)
    (hτ : (Fintype.card ↥(S i):ℝ)^2*e < τ) :
    physicalError (outputVector G i) (pairOutputVector K i ∘ passageChart H) < τ := by
  have hsum := physicalError_sum
    (fun j : ↥(S i) => continuous_packet (m := G.m ⟨i,j⟩) (G.continuous_amplitude ⟨i,j⟩))
    (fun j => (continuous_outputVector K ⟨i,j⟩).comp (continuous_passageChart hH))
  change physicalError (outputVector G i) (pairOutputVector K i ∘ passageChart H) ≤ _ at hsum
  have hb : (∑ j : ↥(S i), physicalError (packet (G.m ⟨i,j⟩) (G.A ⟨i,j⟩))
      (outputVector K ⟨i,j⟩ ∘ passageChart H)) ≤ (Fintype.card ↥(S i):ℝ)*e := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (he ⟨i,j⟩).le))
  apply hsum.trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  simpa only [sq,mul_assoc] using hτ

lemma transmission_pair_density {ι : Type*} {S : ι → Finset ℤ}
    {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T))
    (q : PassageOutputIndex S → UnitAddCircle → ℝ) (hq : ∀ j, Continuous (q j))
    {e τ : ℝ} (i : ι)
    (he : ∀ j, (∫ z, |outputDensity K j z-q j z| ∂phaseHaar) < e)
    (hτ : (Fintype.card ↥(S i):ℝ)*e < τ) :
    (∫ z, |pairOutputDensity K i z-(∑ j : ↥(S i), q ⟨i,j⟩ z)| ∂phaseHaar) < τ := by
  apply (integral_abs_sum_sub_le (fun j : ↥(S i) => continuous_outputDensity K ⟨i,j⟩)
    (fun j => hq ⟨i,j⟩)).trans_lt
  apply lt_of_le_of_lt _ hτ
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => (he ⟨i,j⟩).le))

/-- Budget choice independent of passage integers and all future packet lists. -/
lemma refresh_pair_error_budgets {γ ω A M ε : ℝ}
    (hγ : 0 ≤ γ) (hω : 0 ≤ ω) (hA : 0 ≤ A) (_hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ κ r t : ℝ, 0 < κ ∧ 0 < r ∧ 0 < t ∧ 2*r+2*t < ε ∧
      ∀ m E T : ℝ, 0 ≤ m → m ≤ M → 0 ≤ E → E < r → T < t →
        T+(1+2*γ*A)*E+2*γ*(ω+κ)*(m+E) < 2*γ*ω*m+ε := by
  obtain ⟨κ,hκ,hκb⟩ := exists_pos_mul_lt (show 0 < ε/4 by positivity) (2*γ*M)
  obtain ⟨r₀,hr₀,hrb⟩ := exists_pos_mul_lt (show 0 < ε/4 by positivity)
    (1+2*γ*A+2*γ*(ω+κ))
  let r := min r₀ (ε/16)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr : r ≤ r₀ := min_le_left _ _
  have hre : r ≤ ε/16 := min_le_right _ _
  refine ⟨κ,r,ε/16,hκ,hr,by positivity,by linarith,?_⟩
  intro m E T hm hmM _hE hEr hT
  have hc : 0 ≤ 1+2*γ*A+2*γ*(ω+κ) := by positivity
  have hEb : (1+2*γ*A+2*γ*(ω+κ))*E < ε/4 :=
    (mul_le_mul_of_nonneg_left (hEr.le.trans hrr) hc).trans_lt hrb
  have hmb : 2*γ*κ*m < ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hmM (show 0 ≤ 2*γ*κ by positivity)
    nlinarith
  nlinarith

end ThreeTorus
end
end

section

/-! Refresh then transmission on actual packet states (03-signals, 329--456).
The second passage integer remains arbitrarily large after the first exact
state is fixed. Neither a residue-balancing oracle nor independent model
spectral densities are assumed. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
universe u

lemma finite_circle_coefficients_bound {ι : Type*} [Fintype ι]
    (a : ι → UnitAddCircle → ℂ) (ha : ∀ i, Continuous (a i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i z, ‖a i z‖ ≤ A := by
  have hc : Continuous (fun z => fun i => a i z) := continuous_pi ha
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max A 0,le_max_right _ _,fun i z =>
    (norm_le_pi_norm (fun i => a i z) i).trans ((hA z (mem_univ z)).trans (le_max_left _ _))⟩

lemma refresh_residue_integral_eq {ι : Type*} {S : ι → Finset ℤ}
    (G : PassagePackets (PassageOutputIndex S)) (q : UnitAddCircle → ℝ)
    (hq : Continuous q) (P : ℕ) [NeZero P]
    (hm : ∀ j, G.m j = j.2.val) (i : ι) :
    (∫ z, refreshResidueError (fun j : ↥(S i) => signalResidue P (G.m ⟨i,j⟩))
      (fun j => G.density ⟨i,j⟩) q z ∂phaseHaar) =
      ∑ h : Fin P, ∫ z,
        |(∑ j : ↥(S i), if signalResidue P j.val = h then G.density ⟨i,j⟩ z else 0)-
          (P:ℝ)⁻¹*q z| ∂phaseHaar := by
  classical
  unfold refreshResidueError
  simp_rw [hm,Fintype.card_fin,div_eq_mul_inv,mul_comm (q _) ((P:ℝ)⁻¹)]
  apply integral_finsetSum
  intro h _
  apply continuous_circle_integrable
  apply Continuous.abs
  apply Continuous.sub _ (hq.const_mul _)
  apply continuous_finsetSum
  intro j _
  split_ifs <;> first | exact G.density_continuous _ | exact continuous_const

/-- Actual refresh/transmit state, with the exact positive strength fixed before
all data and error budgets. Each input packet can carry its original color's
continuous coefficient; finite color grouping is by summation. -/
theorem exists_refresh_transmit_state
    {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (ι : Type u) [Fintype ι], ∀ (F : PassagePackets ι),
      Injective F.m → F.SpareIndependent → ∀ B : ℝ, 0 < B →
      ∀ margin : ℝ, 0 < margin →
      (∀ i, b+margin ≤ |(F.m i:ℝ)/B| ∧ |(F.m i:ℝ)/B| ≤ D-margin) →
      ∀ (a : ι → UnitAddCircle → ℂ), (∀ i, Continuous (a i)) →
      ∀ ω : ℝ, 0 ≤ ω →
      (∀ i x, x ∈ F.core i →
        ‖d ((F.m i:ℝ)/B)-a i ((F.m i:ℝ)*F.V x:UnitAddCircle)‖ ≤ ω) →
      ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ g : PassageGeometryFamily F.V, ∃ S : ℕ → ι → Finset ℤ,
        ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          ∃ g' : PassageGeometryFamily G.V,
          ∃ T : ℕ → PassageOutputIndex (S n) → Finset ℤ,
          ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∃ K : PassagePackets (PassageOutputIndex (T N)),
            Injective K.m ∧ K.SpareIndependent ∧
            K.V = (fun x => (1+g'.J₀ x/N)/N) ∧ (∀ i, K.m i = i.2.val) ∧
            (∀ i,
              physicalError (packet (F.m i) (F.A i))
                (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) < ε ∧
              (∫ z, |pairOutputDensity K i z-F.density i z*
                (1+2*refreshedStrength (signalPrimeProduct L) γ*
                  (fourier (-1) ((N:ℤ) • z)*a i z).re)| ∂phaseHaar) <
                2*γ*ω*(∫ z, |F.density i z| ∂phaseHaar)+ε) ∧
            StateTracks F K (Sigma.fst ∘ Sigma.fst) B (g'.scale (g.scale B n) N) η := by
  classical
  obtain ⟨L,γ₀,hL,hLD,hγ₀,hfamily⟩ := exists_signal_geometry_state.{u} hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγp hγs
  obtain ⟨hdb,hsignal⟩ := hfamily γ hγp hγs
  refine ⟨hdb,?_⟩
  intro ι inst F hi hmod B hB margin hmargin hband a ha ω hω hmatch ε η hε hη
  obtain ⟨A,hA,haA⟩ := finite_circle_coefficients_bound a ha
  obtain ⟨M₀,hM₀⟩ := (Set.finite_range (fun i => ∫ z, |F.density i z| ∂phaseHaar)).isCompact.isBounded.exists_norm_le
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hmass i : (∫ z, |F.density i z| ∂phaseHaar) ≤ M :=
    (le_abs_self _).trans ((hM₀ _ (mem_range_self i)).trans (le_max_left _ _))
  obtain ⟨κ,r,t,hκ,hr,ht,hphys,hbud⟩ := refresh_pair_error_budgets hγp.le hω hA hM hε
  obtain ⟨η₀,hη₀,hcoeff⟩ := coefficient_match_drift_budget F hd.continuous hdc a ha hκ hmatch
  let η₁ := min η₀ (min margin (η/2))
  have hη₁ : 0 < η₁ := lt_min hη₀ (lt_min hmargin (half_pos hη))
  have hη₁₀ : η₁ ≤ η₀ := min_le_left _ _
  have hη₁m : η₁ ≤ margin := (min_le_right _ _).trans (min_le_left _ _)
  have hη₁η : η₁ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,S,hrefresh⟩ := exists_neutral_geometry_state F hi hmod hB
    (fun i => (hband i).2.trans (by linarith : D-margin ≤ D)) hr hη₁
    (signalPrimeProduct_pos L)
  refine ⟨g,S,?_⟩
  filter_upwards [hrefresh] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,hGerror,hGtrack⟩ := hn
  have hB' := g.scale_pos hB hnp
  have hGband j : b ≤ |(G.m j:ℝ)/g.scale B n| := by
    obtain ⟨x,_hx,ha',_ht'⟩ := hGtrack j
    exact (normalized_band_under_drift (hband j.1).1 (hband j.1).2
      (ha'.trans_le hη₁m)).1.le
  have hcm := hcoeff (PassageOutputIndex (S n)) G Sigma.fst (g.scale B n)
    ((hGtrack.mono hη₁₀).density)
  obtain ⟨e,he,heb⟩ := transmission_sum_budget (S n) ht
  obtain ⟨g',T,htransmit⟩ := hsignal (PassageOutputIndex (S n)) G hGi hGmod
    (g.scale B n) hB' hGband e (η/2) he (half_pos hη)
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,g',T,?_⟩
  filter_upwards [htransmit] with N hN
  obtain ⟨hNp,K,hKi,hKmod,hKV,hKm,hKerror,hKtrack⟩ := hN
  refine ⟨hNp,K,hKi,hKmod,hKV,hKm,?_,?_⟩
  · intro i
    constructor
    · have hsecond := transmission_pair_physical G K (g'.Hcontinuous N) i
        (fun j => (hKerror j).1) (heb i).2
      have hsecond' : physicalError (outputVector G i ∘ passageChart (g.H n))
          (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) < t := by
        change physicalError (outputVector G i ∘ passageChart (g.H n))
          ((pairOutputVector K i ∘ passageChart (g'.H N)) ∘ passageChart (g.H n)) < t
        rwa [physicalError_chart (g.Hcontinuous n).measurable]
      have hfirst : physicalError (packet (F.m i) (F.A i))
          (outputVector G i ∘ passageChart (g.H n)) < r := (hGerror i).1
      have hh := physicalError_triangle (continuous_packet (m := F.m i) (F.continuous_amplitude i))
        ((continuous_outputVector G i).comp (continuous_passageChart (g.Hcontinuous n)))
        (((continuous_pairOutputVector K i).comp (continuous_passageChart (g'.Hcontinuous N))).comp
          (continuous_passageChart (g.Hcontinuous n)))
      change physicalError (packet (F.m i) (F.A i))
        (pairOutputVector K i ∘ passageChart (g'.H N) ∘ passageChart (g.H n)) ≤ _ at hh
      simp only [Function.comp_assoc] at hh
      linarith
    · let p : ↥(S n i) → UnitAddCircle → ℝ := fun j => G.density ⟨i,j⟩
      let rr : ↥(S n i) → Fin (signalPrimeProduct L) :=
        fun j => signalResidue (signalPrimeProduct L) (G.m ⟨i,j⟩)
      let cc : ↥(S n i) → ℂ := fun j => d ((G.m ⟨i,j⟩:ℝ)/g.scale B n)
      let ee : UnitAddCircle → ℂ := fun z => fourier (-1) ((N:ℤ) • z)
      have hee : Continuous ee := (fourier (-1)).continuous.comp (continuous_zsmul (N:ℤ))
      have hT := transmission_pair_density K
        (fun j z => G.density j z*signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m j) ((N:ℤ) • z))
        (fun j => (G.density_continuous j).mul
          ((continuous_signalCircleModel _ _ _ _ _).comp (continuous_zsmul (N:ℤ)))) i
        (fun j => (hKerror j).2) (heb i).1
      have hmodel : (fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z*
        signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m ⟨i,j⟩) ((N:ℤ) • z)) =
          refreshSignalAggregate rr (signalUnitResidues (signalPrimeProduct L)) p cc γ ee := by
        funext z
        exact signal_sum_aggregate _ _ _ _ _ _ _ _
      rw [show (∫ z, |pairOutputDensity K i z-(∑ j : ↥(S n i), G.density ⟨i,j⟩ z*
        signalCircleModel (signalPrimeProduct L) γ (g.scale B n) d (G.m ⟨i,j⟩) ((N:ℤ) • z))| ∂phaseHaar) =
        ∫ z, |pairOutputDensity K i z-refreshSignalAggregate rr
          (signalUnitResidues (signalPrimeProduct L)) p cc γ ee z| ∂phaseHaar by rw [← hmodel]] at hT
      have hE : (∫ z, refreshResidueError rr p (F.density i) z ∂phaseHaar) < r := by
        rw [refresh_residue_integral_eq G (F.density i) (F.density_continuous i) _ hGm i]
        exact (hGerror i).2.2
      have hbound := refresh_transmit_L1 rr (signalUnitResidues (signalPrimeProduct L)) cc
        (fun j => G.density_continuous ⟨i,j⟩) (ha i) hee (F.density_continuous i)
        (continuous_pairOutputDensity K i) hγp.le (by positivity : 0 ≤ ω+κ)
        (fun j z => G.density_nonneg ⟨i,j⟩ z)
        (fun z => by simpa only [ee,fourier_apply,Circle.norm_coe] using (le_refl (1:ℝ)))
        (haA i) (fun j z hj => hcm ⟨i,j⟩ z hj)
      simp only [Fintype.card_fin] at hbound
      change _ ≤ _ at hbound
      apply hbound.trans_lt
      exact hbud _ _ _ (integral_nonneg (fun _ => abs_nonneg _)) (hmass i)
        (integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))) hE hT
  · exact (hGtrack.trans hKtrack).mono (by linarith)

end ThreeTorus
end
end

section

/-! Literal color sums in the concrete packet state. Colors are labels, not
new independent spectral data. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

variable {ι R : Type*} [Fintype ι] [DecidableEq R]

public def colorVector (F : PassagePackets ι) (c : ι → R) (r : R) (x : TripleTorus) : ℂ :=
  ∑ i, if c i = r then packet (F.m i) (F.A i) x else 0

public def colorDensity (F : PassagePackets ι) (c : ι → R) (r : R) (z : UnitAddCircle) : ℝ :=
  ∑ i, if c i = r then F.density i z else 0

lemma continuous_colorVector (F : PassagePackets ι) (c : ι → R) (r : R) :
    Continuous (colorVector F c r) := by
  apply continuous_finsetSum
  intro i _
  split_ifs <;> first | exact continuous_packet (F.continuous_amplitude i) | exact continuous_const

lemma continuous_colorDensity (F : PassagePackets ι) (c : ι → R) (r : R) :
    Continuous (colorDensity F c r) := by
  apply continuous_finsetSum
  intro i _
  split_ifs <;> first | exact F.density_continuous i | exact continuous_const

lemma colorDensity_nonneg (F : PassagePackets ι) (c : ι → R) (r : R) (z : UnitAddCircle) :
    0 ≤ colorDensity F c r z := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> first | exact F.density_nonneg i z | exact le_refl _

lemma colorDensity_mass (F : PassagePackets ι) (c : ι → R) (r : R) :
    (∫ z, colorDensity F c r z ∂phaseHaar) =
      ∑ i, if c i = r then ∫ z, F.density i z ∂phaseHaar else 0 := by
  unfold colorDensity
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  · intro i _
    split_ifs <;> first | exact continuous_circle_integrable (F.density_continuous i) | exact (integrable_zero UnitAddCircle ℝ phaseHaar)

lemma colorVector_pair {S : ι → Finset ℤ} {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (c : ι → R) (r : R) (x : TripleTorus) :
    colorVector K (c ∘ Sigma.fst ∘ Sigma.fst) r x =
      ∑ i, if c i = r then pairOutputVector K i x else 0 := by
  unfold colorVector pairOutputVector outputVector
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = r
  · simp only [Function.comp_apply,h,ite_true]
  · simp only [Function.comp_apply,h,ite_false,Finset.sum_const_zero]

lemma colorDensity_pair {S : ι → Finset ℤ} {T : PassageOutputIndex S → Finset ℤ}
    (K : PassagePackets (PassageOutputIndex T)) (c : ι → R) (r : R) (z : UnitAddCircle) :
    colorDensity K (c ∘ Sigma.fst ∘ Sigma.fst) r z =
      ∑ i, if c i = r then pairOutputDensity K i z else 0 := by
  unfold colorDensity pairOutputDensity outputDensity
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = r
  · simp only [Function.comp_apply,h,ite_true]
  · simp only [Function.comp_apply,h,ite_false,Finset.sum_const_zero]

lemma colored_physical_bound {f g : ι → TripleTorus → ℂ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (c : ι → R) (r : R) {e ε : ℝ} (he : 0 ≤ e)
    (h : ∀ i, physicalError (f i) (g i) ≤ e)
    (hε : (Fintype.card ι:ℝ)^2*e < ε) :
    physicalError (fun x => ∑ i, if c i = r then f i x else 0)
      (fun x => ∑ i, if c i = r then g i x else 0) < ε := by
  have hf' i : Continuous (fun x => if c i = r then f i x else 0) := by
    split_ifs <;> first | exact hf i | exact continuous_const
  have hg' i : Continuous (fun x => if c i = r then g i x else 0) := by
    split_ifs <;> first | exact hg i | exact continuous_const
  have hb i : physicalError (fun x => if c i = r then f i x else 0)
      (fun x => if c i = r then g i x else 0) ≤ e := by
    split_ifs <;> first | exact h i | simpa [physicalError] using he
  apply (physicalError_sum hf' hg').trans_lt
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
    (show (0:ℝ) ≤ Fintype.card ι from Nat.cast_nonneg _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  apply hh.trans_lt
  simpa only [sq,mul_assoc] using hε

lemma colored_density_bound {p q : ι → UnitAddCircle → ℝ}
    (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i))
    (c : ι → R) (r : R) (mass : ι → ℝ) {e γ ω : ℝ} (he : 0 ≤ e)
    (h : ∀ i, (∫ z, |p i z-q i z| ∂phaseHaar) ≤ γ*ω*mass i+e) :
    (∫ z, |(∑ i, if c i = r then p i z else 0)-(∑ i, if c i = r then q i z else 0)| ∂phaseHaar) ≤
      γ*ω*(∑ i, if c i = r then mass i else 0)+(Fintype.card ι:ℝ)*e := by
  have hp' i : Continuous (fun z => if c i = r then p i z else 0) := by
    split_ifs <;> first | exact hp i | exact continuous_const
  have hq' i : Continuous (fun z => if c i = r then q i z else 0) := by
    split_ifs <;> first | exact hq i | exact continuous_const
  apply (integral_abs_sum_sub_le hp' hq').trans
  calc
    _ ≤ ∑ i, (γ*ω*(if c i = r then mass i else 0)+e) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> first | exact h i | simpa using he
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp

/-- Aggregate the SAME literal two-passage output state, without changing its
colors or choosing spectral densities independently. -/
theorem color_pair_errors {S : ι → Finset ℤ} {T : PassageOutputIndex S → Finset ℤ}
    (F : PassagePackets ι) (K : PassagePackets (PassageOutputIndex T))
    (c : ι → R) (a : R → UnitAddCircle → ℂ) (ha : ∀ r, Continuous (a r))
    {H H' : UnitAddCircle → UnitAddCircle} (hH : Continuous H) (hH' : Continuous H')
    (N : ℕ) (ell : ℝ) {γ ω e ε : ℝ} (he : 0 < e)
    (hε : (Fintype.card ι:ℝ)*e < ε) (hε' : (Fintype.card ι:ℝ)^2*e < ε)
    (h : ∀ i,
      physicalError (packet (F.m i) (F.A i))
        (pairOutputVector K i ∘ passageChart H' ∘ passageChart H) < e ∧
      (∫ z, |pairOutputDensity K i z-F.density i z*
        (1+2*ell*(fourier (-1) ((N:ℤ) • z)*a (c i) z).re)| ∂phaseHaar) <
          2*γ*ω*(∫ z, |F.density i z| ∂phaseHaar)+e) :
    ∀ r,
      physicalError (colorVector F c r)
        (colorVector K (c ∘ Sigma.fst ∘ Sigma.fst) r ∘ passageChart H' ∘ passageChart H) < ε ∧
      (∫ z, |colorDensity K (c ∘ Sigma.fst ∘ Sigma.fst) r z-colorDensity F c r z*
        (1+2*ell*(fourier (-1) ((N:ℤ) • z)*a r z).re)| ∂phaseHaar) <
          2*γ*ω*(∫ z, colorDensity F c r z ∂phaseHaar)+ε := by
  intro r
  constructor
  · have hh := colored_physical_bound
      (fun i => continuous_packet (m := F.m i) (F.continuous_amplitude i))
      (fun i => ((continuous_pairOutputVector K i).comp (continuous_passageChart hH')).comp
        (continuous_passageChart hH)) c r he.le (fun i => (h i).1.le) hε'
    change physicalError (colorVector F c r) _ < ε at hh
    have heq : (colorVector K (c ∘ Sigma.fst ∘ Sigma.fst) r ∘ passageChart H' ∘ passageChart H) =
        (fun x => ∑ i, if c i = r then pairOutputVector K i ((passageChart H') ((passageChart H) x)) else 0) := by
      funext x
      exact colorVector_pair K c r _
    rw [heq]
    exact hh
  · let q (i : ι) (z : UnitAddCircle) := F.density i z*
      (1+2*ell*(fourier (-1) ((N:ℤ) • z)*a (c i) z).re)
    have hq i : Continuous (q i) := (F.density_continuous i).mul
      (continuous_const.add (Continuous.const_mul
        (Complex.continuous_re.comp (((fourier (-1)).continuous.comp (continuous_zsmul (N:ℤ))).mul
          (ha (c i)))) _))
    have hh := colored_density_bound (fun i => continuous_pairOutputDensity K i) hq c r
      (fun i => ∫ z, F.density i z ∂phaseHaar) he.le
      (γ := 2*γ) (ω := ω) (fun i => by
        simpa only [q,abs_of_nonneg (F.density_nonneg i _)] using (h i).2.le)
    have hsum z : (∑ i, if c i = r then q i z else 0) = colorDensity F c r z*
        (1+2*ell*(fourier (-1) ((N:ℤ) • z)*a r z).re) := by
      unfold colorDensity
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : c i = r <;> simp only [q,hi,ite_true,ite_false,zero_mul]
    simp_rw [hsum,← colorDensity_pair] at hh
    rw [← colorDensity_mass] at hh
    linarith

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Uniform continuity controls the entire next packet core, so this estimate
can be used as the input hypothesis of a subsequent actual passage. -/
theorem core_coefficient_drift_budget {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {d : ℝ → ℂ} (hd : Continuous d) (hdc : HasCompactSupport d)
    (a : ι → UnitAddCircle → ℂ) (ha : ∀ i, Continuous (a i))
    {B ω e : ℝ} (he : 0 < e)
    (hmatch : ∀ i x, x ∈ F.core i →
      ‖d ((F.m i:ℝ)/B)-a i ((F.m i:ℝ)*F.V x:UnitAddCircle)‖ ≤ ω) :
    ∃ η : ℝ, 0 < η ∧ ∀ (κ : Type*) (G : PassagePackets κ) (parent : κ → ι) (B' : ℝ),
      StateTracks F G parent B B' η →
      ∀ j y, ‖d ((G.m j:ℝ)/B')-a (parent j) ((G.m j:ℝ)*G.V y:UnitAddCircle)‖ ≤ ω+e := by
  obtain ⟨η₁,hη₁,hU₁⟩ := Metric.uniformContinuous_iff.mp
    (hdc.uniformContinuous_of_continuous hd) (e/2) (half_pos he)
  have hau : UniformContinuous (fun z => fun i => a i z) := uniformContinuous_pi.mpr
    (fun i => CompactSpace.uniformContinuous_of_continuous (ha i))
  obtain ⟨η₂,hη₂,hU₂⟩ := Metric.uniformContinuous_iff.mp hau (e/2) (half_pos he)
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,?_⟩
  intro κ G parent B' htrack j y
  obtain ⟨x,hx,hidx,ht⟩ := htrack j
  have h₁ : dist (d ((G.m j:ℝ)/B')) (d ((F.m (parent j):ℝ)/B)) < e/2 :=
    hU₁ (by simpa only [Real.dist_eq] using hidx.trans_le (min_le_left _ _))
  have h₂ : dist (a (parent j) ((F.m (parent j):ℝ)*F.V x:UnitAddCircle))
      (a (parent j) ((G.m j:ℝ)*G.V y:UnitAddCircle)) < e/2 := by
    apply (dist_le_pi_dist (fun i => a i ((F.m (parent j):ℝ)*F.V x:UnitAddCircle))
      (fun i => a i ((G.m j:ℝ)*G.V y:UnitAddCircle)) (parent j)).trans_lt
    exact hU₂ (by rw [dist_comm]; exact (ht y).trans_le (min_le_right _ _))
  have hm := hmatch (parent j) x hx
  rw [← dist_eq_norm] at hm ⊢
  have hh := (dist_triangle (d ((G.m j:ℝ)/B')) (d ((F.m (parent j):ℝ)/B))
    (a (parent j) ((G.m j:ℝ)*G.V y:UnitAddCircle))).trans (add_le_add le_rfl
      (dist_triangle (d ((F.m (parent j):ℝ)/B))
        (a (parent j) ((F.m (parent j):ℝ)*F.V x:UnitAddCircle))
        (a (parent j) ((G.m j:ℝ)*G.V y:UnitAddCircle))))
  linarith

lemma StateTracks.band_margin {ι κ : Type*} {F : PassagePackets ι} {G : PassagePackets κ}
    {parent : κ → ι} {B B' η b D μ : ℝ} (h : StateTracks F G parent B B' η)
    (hb : ∀ i, b+μ ≤ |(F.m i:ℝ)/B| ∧ |(F.m i:ℝ)/B| ≤ D-μ) (hη : η ≤ μ/2) :
    ∀ i, b+μ/2 ≤ |(G.m i:ℝ)/B'| ∧ |(G.m i:ℝ)/B'| ≤ D-μ/2 := by
  intro i
  obtain ⟨x,_hx,ha,_ht⟩ := h i
  have hh := abs_lt.mp ((abs_abs_sub_abs_le_abs_sub ((G.m i:ℝ)/B')
    ((F.m (parent i):ℝ)/B)).trans_lt ha)
  have hi := hb (parent i)
  constructor <;> linarith [hi.1,hi.2,hh.1,hh.2]

end ThreeTorus
end
end

section

/-! A finite colored state and a pair record containing the two ACTUAL
smooth volume-preserving passage families. The existence theorem is derived
from the concrete neutral/signal producers, not supplied as an oracle. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

public structure ColoredState (R : Type) where
  Index : Type
  finite : Fintype Index
  packets : PassagePackets Index
  injective : Injective packets.m
  spare : packets.SpareIndependent
  color : Index → R
  scale : ℝ
  scale_pos : 0 < scale

public instance {R : Type} (C : ColoredState R) : Fintype C.Index := C.finite

namespace ColoredState
variable {R : Type} [DecidableEq R] (C : ColoredState R)
public def density (r : R) : UnitAddCircle → ℝ := colorDensity C.packets C.color r
public def vector (r : R) : TripleTorus → ℂ := colorVector C.packets C.color r
lemma density_continuous (r : R) : Continuous (C.density r) :=
  continuous_colorDensity C.packets C.color r
lemma vector_continuous (r : R) : Continuous (C.vector r) :=
  continuous_colorVector C.packets C.color r
lemma density_nonneg (r : R) (z : UnitAddCircle) : 0 ≤ C.density r z :=
  colorDensity_nonneg C.packets C.color r z

public def InBand (b D margin : ℝ) : Prop :=
  ∀ i, b+margin ≤ |(C.packets.m i:ℝ)/C.scale| ∧
    |(C.packets.m i:ℝ)/C.scale| ≤ D-margin

public def Matches (d : ℝ → ℂ) (a : R → UnitAddCircle → ℂ) (ω : ℝ) : Prop :=
  ∀ i x, x ∈ C.packets.core i →
    ‖d ((C.packets.m i:ℝ)/C.scale)-a (C.color i)
      ((C.packets.m i:ℝ)*C.packets.V x:UnitAddCircle)‖ ≤ ω
end ColoredState

/-- A pair retaining real passage geometry, not merely a density transition. -/
public structure ColoredPair {R : Type} (C : ColoredState R) (N : ℕ) where
  refresh : PassageGeometryFamily C.packets.V
  indices : C.Index → Finset ℤ
  n : ℕ
  n_pos : 0 < n
  middle : PassagePackets (PassageOutputIndex indices)
  middle_injective : Injective middle.m
  middle_spare : middle.SpareIndependent
  middle_speed : middle.V = fun x => (1+refresh.J₀ x/n)/n
  middle_index : ∀ i, middle.m i = i.2.val
  transmit : PassageGeometryFamily middle.V
  indices' : PassageOutputIndex indices → Finset ℤ
  N_pos : 0 < N
  final : PassagePackets (PassageOutputIndex indices')
  final_injective : Injective final.m
  final_spare : final.SpareIndependent
  final_speed : final.V = fun x => (1+transmit.J₀ x/N)/N
  final_index : ∀ i, final.m i = i.2.val

namespace ColoredPair
variable {R : Type} {C : ColoredState R} {N : ℕ} (s : ColoredPair C N)
public def output : ColoredState R where
  Index := PassageOutputIndex s.indices'
  finite := inferInstance
  packets := s.final
  injective := s.final_injective
  spare := s.final_spare
  color := C.color ∘ Sigma.fst ∘ Sigma.fst
  scale := s.transmit.scale (s.refresh.scale C.scale s.n) N
  scale_pos := s.transmit.scale_pos (s.refresh.scale_pos C.scale_pos s.n_pos) s.N_pos

public def chart : Equiv.Perm TripleTorus :=
  (passageChart (s.refresh.H s.n)).trans (passageChart (s.transmit.H N))
lemma chart_apply (x : TripleTorus) : s.chart x =
    passageChart (s.transmit.H N) (passageChart (s.refresh.H s.n) x) := rfl
lemma chart_continuous : Continuous s.chart :=
  (continuous_passageChart (s.transmit.Hcontinuous N)).comp
    (continuous_passageChart (s.refresh.Hcontinuous s.n))
lemma chart_preserves : MeasurePreserving s.chart tripleVolume tripleVolume :=
  (measurePreserving_passageChart (s.transmit.Hcontinuous N).measurable).comp
    (measurePreserving_passageChart (s.refresh.Hcontinuous s.n).measurable)

public def Tracks (η : ℝ) : Prop :=
  StateTracks C.packets s.final (Sigma.fst ∘ Sigma.fst) C.scale s.output.scale η
end ColoredPair

public def colorFactor {R : Type} (a : R → UnitAddCircle → ℂ) (ell : ℝ) (N : ℤ)
    (r : R) (z : UnitAddCircle) : ℝ :=
  1+2*ell*(fourier (-1) (N • z)*a r z).re

lemma continuous_colorFactor {R : Type} {a : R → UnitAddCircle → ℂ}
    (ha : ∀ r, Continuous (a r)) (ell : ℝ) (N : ℤ) (r : R) :
    Continuous (colorFactor a ell N r) :=
  continuous_const.add ((Complex.continuous_re.comp
    (((fourier (-1)).continuous.comp (continuous_zsmul N)).mul (ha r))).const_mul _)

lemma finite_card_error_budget (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ (Fintype.card ι:ℝ)*e < ε ∧ (Fintype.card ι:ℝ)^2*e < ε := by
  let k : ℝ := Fintype.card ι
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hp : 0 < k^2+k+1 := by positivity
  refine ⟨ε/(k^2+k+1),div_pos hε hp,?_,?_⟩
  · have h := (div_lt_iff₀ hp).2 (show k*ε < ε*(k^2+k+1) by nlinarith [sq_nonneg k])
    simpa only [mul_div_assoc] using h
  · have h := (div_lt_iff₀ hp).2 (show k^2*ε < ε*(k^2+k+1) by nlinarith)
    simpa only [mul_div_assoc] using h

/-- Color errors are as small as desired apart from the explicit coefficient
mismatch. Every sufficiently large transmission integer is still available. -/
theorem exists_colored_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
      ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
      ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧ ∀ r,
        physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
        (∫ z, |s.output.density r z-C.density r z*
          colorFactor a (refreshedStrength (signalPrimeProduct L) γ) (N:ℤ) r z| ∂phaseHaar) <
            2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε := by
  classical
  obtain ⟨L,γ₀,hL,hLD,hγ₀,hfamily⟩ := exists_refresh_transmit_state hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγ hγs
  obtain ⟨hsmall,hpair⟩ := hfamily γ hγ hγs
  refine ⟨hsmall,?_⟩
  intro R inst C margin hmargin hband a ha ω hω hmatch ε η hε hη
  obtain ⟨e,he,hecard,hecard2⟩ := finite_card_error_budget C.Index hε
  obtain ⟨g,S,hG⟩ := hpair C.Index C.packets C.injective C.spare C.scale C.scale_pos
    margin hmargin hband (fun i => a (C.color i)) (fun i => ha (C.color i))
    ω hω hmatch e η he hη
  obtain ⟨n,hn⟩ := hG.exists
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,g',T,hK⟩ := hn
  filter_upwards [hK] with N hN
  obtain ⟨hNp,K,hKi,hKmod,hKV,hKm,herror,htrack⟩ := hN
  let s : ColoredPair C N :=
    ⟨g,S n,n,hnp,G,hGi,hGmod,hGV,hGm,g',T N,hNp,K,hKi,hKmod,hKV,hKm⟩
  refine ⟨s,htrack,?_⟩
  exact color_pair_errors C.packets K C.color a ha (g.Hcontinuous n) (g'.Hcontinuous N)
    N (refreshedStrength (signalPrimeProduct L) γ) he hecard hecard2 herror

end ThreeTorus
end
end

end OAI
end


namespace OAI.ThreeTorus
public def _milestoneProp_3 : Prop := ∀ (R : Type) (C : OAI.ThreeTorus.ColoredState R), 0 < C.scale
end OAI.ThreeTorus

namespace OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop := OAI.ThreeTorus._milestoneProp_3

def H2 : Prop := OAI.ThreeTorus._milestoneProp_3 → OAI.ThreeTorus._banachTarget

theorem main : H1 → H2 → OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1
