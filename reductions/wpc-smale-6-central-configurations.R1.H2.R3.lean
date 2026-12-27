import OMAReductions.R_wpc_smale_6_central_configurations_R1

/-!
# Smale's sixth problem via angular rigidity and an intermediate radius

Credit: @ihor-sokoliuk

Theorem 3.2 of Cors, Hall and Roberts, Uniqueness results for co-circular
central configurations for power-law potentials, DOI 10.1016/j.physd.2014.05.003,
gives the classical angular uniqueness result (repository manuscript)
https://upcommons.upc.edu/server/api/core/bitstreams/f095ead9-5206-43eb-84c5-30f8a2d9db22/content .

On a circle about the mass centre, dividing each force equation by the
corresponding radial vector and taking imaginary parts gives scalar
equations for the angles. A possible particle at the centre contributes
no tangential force. Within each strict order the angular uniqueness
step fixes all differences, so a finite code suffices for every such case.

Outside this family, use the mass centre as origin and put a farthest
particle at 1. Another particle then has radius strictly between zero and
one. The second step asks for literal finiteness in this bounded gauge.
-/

open Finset Real
open OMA.S_wpc_smale_6_central_configurations
namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3

/-- Uniqueness of solutions of a scalar angular balance equation in one
strict order, up to adding the same angle. The centre particle is excluded
from S. On each of the two intervals of signed differences the kernel is
strictly decreasing, allowing comparison at a maximal displacement. -/
def H1 : Prop :=
  let K (t : ℝ) := sin t / ‖Complex.exp ((t:ℂ) * Complex.I) - 1‖ ^ 3
  ∀ (n : ℕ) (m : Fin n → ℝ) (S : Finset (Fin n)) (x y : Fin n → ℝ),
    (∀ i, 0 < m i) →
    (∀ i ∈ S, (∑ j ∈ S.erase i, m j * K (x j - x i)) = 0) →
    (∀ i ∈ S, (∑ j ∈ S.erase i, m j * K (y j - y i)) = 0) →
    (∀ i ∈ S, -π < x i ∧ x i ≤ π) → (∀ i ∈ S, -π < y i ∧ y i ≤ π) →
    (∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j) →
    (∀ i ∈ S, ∀ j ∈ S, x i < x j ↔ y i < y j) →
    ∃ c : ℝ, ∀ i ∈ S, x i = y i + c

/-- The residual configurations have mass centre zero, maximal radius one
with a designated particle at 1, and a particle at strictly intermediate radius. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p, IsCentralConfiguration m p →
      centreOfMass m p = 0 → p a = 1 → (∀ i, ‖p i‖ ≤ 1) →
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) → p ∈ T

/-- Recentring and dividing by a nonzero displacement preserves centrality.
The new real multiplier is the old one times the cube of its length. -/
theorem normalize {n : ℕ} {m : Fin n → ℝ} {q : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 3 ≤ n) (hq : IsCentralConfiguration m q)
    {u : ℂ} (hu : u ≠ 0) :
    let p (i : Fin n) := (q i - centreOfMass m q) / u
    centreOfMass m p = 0 ∧ IsCentralConfiguration m p := by
  intro p
  have hj : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have hmass : (∑ i, m i) ≠ 0 := (Finset.sum_pos (fun i _ => hm i) hj).ne'
  have hcent : centreOfMass m p = 0 := by
    have hw : ∑ i, m i • (q i - centreOfMass m q) = 0 := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
      rw [centreOfMass,smul_smul,mul_inv_cancel₀ hmass,one_smul,sub_self]
    unfold centreOfMass
    simp only [p, ← smul_div_assoc, ← Finset.sum_div,hw,zero_div,smul_zero]
  refine ⟨hcent,?_,?_⟩
  · intro i j h
    apply hq.1
    have e := (div_left_inj' hu).mp h
    linear_combination e
  · obtain ⟨_,l,hl⟩ := hq
    refine ⟨‖u‖^3*l,?_⟩
    intro i
    rw [hcent,sub_zero]
    calc
      _ = ∑ j ∈ univ.erase i, ‖u‖^3 •
            (((m j / ‖q j - q i‖ ^ 3) • (q j - q i)) / u) := by
        apply Finset.sum_congr rfl
        intro j _
        have hdiff : p j-p i = (q j-q i)/u := by
          dsimp only [p]
          rw [← sub_div]
          ring
        rw [hdiff,norm_div,div_pow,div_div_eq_mul_div,smul_div_assoc,smul_smul]
        rw [show m j * ‖u‖^3 / ‖q j-q i‖^3 = ‖u‖^3 * (m j / ‖q j-q i‖^3) by ring]
      _ = (‖u‖^3*l) • p i := by
        rw [← Finset.smul_sum,← Finset.sum_div,hl,smul_div_assoc,smul_smul]

/-- Every configuration outside the shell has such a normalized representative. -/
theorem residual {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hn : 3 ≤ n)
    {q : Fin n → ℂ} (hq : IsCentralConfiguration m q)
    (bad : ¬ ∃ r : ℝ, 0 < r ∧ ∀ i, q i = centreOfMass m q ∨ ‖q i - centreOfMass m q‖ = r) :
    ∃ (a : Fin n) (p : Fin n → ℂ), IsCentralConfiguration m p ∧
      centreOfMass m p = 0 ∧ p a = 1 ∧ (∀ i, ‖p i‖ ≤ 1) ∧
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) ∧
      ∃ u v : ℂ, u ≠ 0 ∧ ∀ i, q i = u * p i + v := by
  classical
  let c := centreOfMass m q
  have hj : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image univ (fun i => ‖q i-c‖) hj
  let u := q a-c
  have high (i : Fin n) : ‖q i-c‖ ≤ ‖u‖ := ha i (mem_univ _)
  have hu : u ≠ 0 := by
    intro h
    apply bad
    refine ⟨1,one_pos,fun i => Or.inl ?_⟩
    have hz := high i
    rw [h,norm_zero] at hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  have hpos := norm_pos_iff.mpr hu
  have miss : ¬∀ i, q i = c ∨ ‖q i-c‖ = ‖u‖ := fun e => bad ⟨‖u‖,hpos,e⟩
  push Not at miss
  obtain ⟨i,hi,hne⟩ := miss
  let p (j : Fin n) := (q j-c)/u
  have hp := normalize hm hn hq hu
  refine ⟨a,p,hp.2,hp.1,div_self hu,?_,⟨i,?_,?_⟩,u,c,hu,?_⟩
  · intro j
    dsimp only [p]
    rw [norm_div]
    exact (div_le_one hpos).mpr (high j)
  · exact norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hi) hu)
  · dsimp only [p]
    rw [norm_div]
    exact (div_lt_one hpos).mpr ((high i).lt_of_ne hne)
  · intro j
    dsimp only [p]
    field_simp
    ring

/-- The angular step suffices on any single positive radius, with the
possibility of an extra particle at the mass centre. -/
theorem one_radius (h : H1) {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    let Shell (q : Fin n → ℂ) :=
      ∃ r : ℝ, 0 < r ∧ ∀ i, q i = centreOfMass m q ∨ ‖q i - centreOfMass m q‖ = r
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q → Shell q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  classical
  intro Shell
  let phase (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
  let kernel (x : ℝ) := sin x / ‖phase x - 1‖ ^ 3
  let outer (q : Fin n → ℂ) := Finset.univ.filter fun i => q i ≠ centreOfMass m q
  let angle (q : Fin n → ℂ) (i : Fin n) := Complex.arg (q i - centreOfMass m q)
  let code (q : Fin n → ℂ) : Finset (Fin n) × (Fin n → Fin n → Bool) :=
    (outer q, fun i j => decide (angle q i < angle q j))
  let Balanced (S : Finset (Fin n)) (x : Fin n → ℝ) :=
    ∀ i ∈ S, (∑ j ∈ S.erase i, m j * kernel (x j - x i)) = 0
  have phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

  have phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
    simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

  have phase_sub (x y : ℝ) : phase (x-y) * phase y = phase x := by
    rw [← phase_add,sub_add_cancel]

  -- One term of the tangential projection.
  have projected (r m x y : ℝ) (hr : 0 < r)
      (u z : ℂ) (hu : u = (r:ℂ) * phase x) (hz : z = (r:ℂ) * phase y - u) :
      r^3 * ((((m / ‖z‖^3) • z) / u).im) = m * kernel (y-x) := by
    have hnu : ‖u‖ = r := by rw [hu,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one]
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hnu]; exact hr.ne')
    have hd : z = (phase (y-x)-1)*u := by
      rw [hz, hu]
      linear_combination -(r:ℂ) * phase_sub y x
    have hn : ‖z‖ = ‖phase (y-x)-1‖ * r := by rw [hd,norm_mul,hnu]
    have hd' : z/u = phase (y-x)-1 := by rw [hd,mul_div_cancel_right₀ _ hne]
    rw [smul_div_assoc,hd',Complex.smul_im,smul_eq_mul,Complex.sub_im,
      Complex.one_im,sub_zero,hn,mul_pow,
      show (phase (y-x)).im = sin (y-x) from Complex.exp_ofReal_mul_I_im _]
    change r ^ 3 * (m / (‖phase (y-x)-1‖ ^ 3 * r^3) * sin (y-x)) =
      m * (sin (y-x) / ‖phase (y-x)-1‖ ^ 3)
    rw [div_mul_eq_div_div]
    field_simp


  have on_shell {q : Fin n → ℂ} (h : Shell q) :
      ∃ r : ℝ, 0 < r ∧ ∀ i ∈ outer q,
        q i - centreOfMass m q = (r:ℂ) * phase (angle q i) := by
    obtain ⟨r,hr,he⟩ := h
    refine ⟨r,hr,?_⟩
    intro i hi
    have hn := (he i).resolve_left (Finset.mem_filter.mp hi).2
    rw [← hn]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm

  have balanced_of_shell {q : Fin n → ℂ}
      (hc : IsCentralConfiguration m q) (hs : Shell q) :
      Balanced (outer q) (angle q) := by
    obtain ⟨_,l,hl⟩ := hc
    obtain ⟨r,hr,he⟩ := on_shell hs
    intro i hi
    let u := q i - centreOfMass m q
    have hu : u ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hi).2
    let term (j : Fin n) := (m j / ‖q j - q i‖ ^ 3) • (q j - q i)
    have hz : (∑ j ∈ univ.erase i, term j / u).im = 0 := by
      rw [← Finset.sum_div,show (∑ j ∈ univ.erase i, term j) = l • u from hl i,
        smul_div_assoc,div_self hu,Complex.smul_im,Complex.one_im,smul_zero]
    rw [Complex.im_sum] at hz
    have hsub : (outer q).erase i ⊆ univ.erase i :=
      Finset.erase_subset_erase i (Finset.subset_univ _)
    have hz' : (∑ j ∈ (outer q).erase i, (term j / u).im) = 0 := by
      refine Eq.trans (Finset.sum_subset hsub ?_) hz
      intro j hj ho
      have hne := (Finset.mem_erase.mp hj).1
      have hcen : q j = centreOfMass m q := by
        by_contra hn
        exact ho (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hn⟩⟩)
      have hj' : q j - q i = -u := by rw [hcen]; exact (neg_sub _ _).symm
      dsimp only [term]
      rw [smul_div_assoc,hj',neg_div,div_self hu,Complex.smul_im,Complex.neg_im,
        Complex.one_im,neg_zero,smul_zero]
    calc
      _ = ∑ j ∈ (outer q).erase i, r^3 * (term j / u).im := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (projected r (m j) (angle q i) (angle q j) hr u
          (q j - q i) (he i hi) (by
            rw [← he j (Finset.mem_erase.mp hj).2]
            dsimp [u]
            ring)).symm
      _ = 0 := by rw [← Finset.mul_sum,hz',mul_zero]

  have same_code
      {q p : Fin n → ℂ} (hq : IsCentralConfiguration m q) (hp : IsCentralConfiguration m p)
      (sq : Shell q) (sp : Shell p) (hcode : code q = code p) :
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
    have ho : outer q = outer p := congrArg Prod.fst hcode
    have order : ∀ i ∈ outer q, ∀ j ∈ outer q,
        angle q i < angle q j ↔ angle p i < angle p j := by
      intro i _ j _
      have h := congrArg (fun v => v.2 i j) hcode
      simpa [code] using h
    obtain ⟨r,hr,hqr⟩ := on_shell sq
    obtain ⟨s,hs,hps⟩ := on_shell sp
    have inj : ∀ i ∈ outer q, ∀ j ∈ outer q, angle q i = angle q j → i = j := by
      intro i hi j hj e
      have eq := hqr i hi
      rw [e,← hqr j hj] at eq
      apply hq.1
      linear_combination eq
    have bp := balanced_of_shell hp sp
    rw [← ho] at bp
    obtain ⟨c,hc⟩ := h n m (outer q) (angle q) (angle p) hm (balanced_of_shell hq sq) bp
      (fun i _ => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩)
      (fun i _ => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩) inj order
    let a : ℂ := r * phase c / (s:ℂ)
    have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
      (norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero))) hs'
    refine ⟨a,centreOfMass m q - a * centreOfMass m p,ha,?_⟩
    intro i
    have hdiff : q i - centreOfMass m q = a * (p i - centreOfMass m p) := by
      by_cases hi : i ∈ outer q
      · rw [hqr i hi,hc i hi,hps i (ho ▸ hi),phase_add]
        unfold a
        field_simp
      · have hip : i ∉ outer p := ho ▸ hi
        simp only [outer,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hi hip
        rw [hi,hip,sub_self,sub_self,mul_zero]
    linear_combination hdiff
  let C := {v : Finset (Fin n) × (Fin n → Fin n → Bool) //
    ∃ p, IsCentralConfiguration m p ∧ Shell p ∧ code p = v}
  have aux : ∀ v : C, ∃ p, IsCentralConfiguration m p ∧ Shell p ∧ code p = v.val :=
    fun v => v.property
  choose repr hrepr using aux
  let hfin := Set.finite_range repr
  refine ⟨hfin.toFinset,?_⟩
  intro q hq hs
  let v : C := ⟨code q,q,hq,hs,rfl⟩
  exact ⟨repr v, hfin.mem_toFinset.mpr ⟨v,rfl⟩,
    same_code hq (hrepr v).1 hs (hrepr v).2.1 (hrepr v).2.2.symm⟩

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1.H2 := by
  classical
  intro h₁ h₂ n m hm hn
  obtain ⟨T,hT⟩ := one_radius h₁ m hm
  choose R hR using h₂ n m hm hn
  refine ⟨T ∪ univ.biUnion R,?_⟩
  intro q hq
  by_cases hs : ∃ r : ℝ, 0 < r ∧ ∀ i, q i = centreOfMass m q ∨ ‖q i - centreOfMass m q‖ = r
  · obtain ⟨p,hp,e⟩ := hT q hq hs
    exact ⟨p,mem_union_left _ hp,e⟩
  · obtain ⟨a,p,hp,hc,ha,hmax,hi,e⟩ := residual hm hn hq hs
    exact ⟨p,mem_union_right _ (mem_biUnion.mpr
      ⟨a,mem_univ _,hR a p hp hc ha hmax hi⟩),e⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3
