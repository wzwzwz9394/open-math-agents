import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1

/-!
# Finite-interval rigidity via a quartic lower bound for approximants

-- Credit: @kumagi
For the CKSTT quintic NLS problem, compare Killip and Vişan, APDE 5 (2012),
Theorems 1.8, 6.1 and 7.1. The estimates below are finite-interval
hypotheses, not invocations of their maximal-lifespan results. In particular
the localization in the assigned step is only at one tolerance at a time.

Write K for the integral of 1/N. Even mass concentration on arbitrary sets
of volume O(N⁻³) forces any uniformly close approximant to pay a quartic
cost at least cK. Absorb the small multiple of K, control the scale and
then the tenth-power integral. No measurable choice of the sets is needed.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R2

open MeasureTheory Set NLSCritical

lemma young_error (u v : ℂ) (b δ : ℝ) (hb : 0 < b)
    (hd : ‖u-v‖ ≤ δ) (hs : δ^2 ≤ b) :
    b * ‖u‖^2 ≤ ‖v‖^4 + 3*b^2 := by
  have h : ‖u‖ ≤ δ + ‖v‖ := (norm_le_norm_sub_add u v).trans (by linarith)
  have hh : ‖u‖^2 ≤ (δ+‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hx : ‖u‖^2 ≤ 2*b + 2*‖v‖^2 := by nlinarith [sq_nonneg (δ-‖v‖)]
  nlinarith [mul_le_mul_of_nonneg_left hx hb.le, sq_nonneg (‖v‖^2-b)]

lemma quartic_slice {X : Type} [MeasureSpace X]
    (u v : X → ℂ) (S : Set X) (N m B a δ : ℝ) (hN : 1 ≤ N)
    (ha : 0 < a) (hab : 6*a*B ≤ m) (hd : δ^2 ≤ a)
    (hs : MeasurableSet S) (hf : volume S < ⊤)
    (hv : volume.real S ≤ B/N^3) (hu : IntegrableOn (fun x => ‖u x‖^2) S)
    (hm : m/N^2 ≤ ∫ x in S, ‖u x‖^2)
    (hi : Integrable (fun x => ‖v x‖^4)) (he : ∀ x, ‖u x-v x‖ ≤ δ) :
    (a*m/2) * (1/N) ≤ ∫ x, ‖v x‖^4 := by
  have pn : 0 < N := by linarith
  have han : a ≤ a*N := by nlinarith
  have hconst : IntegrableOn (fun _ : X => 3*(a*N)^2) S :=
    integrableOn_const hf.ne
  have hcompare : (∫ x in S, a*N * ‖u x‖^2) ≤
      ∫ x in S, (‖v x‖^4 + 3*(a*N)^2) :=
    setIntegral_mono_on (hu.const_mul _) (hi.integrableOn.add hconst) hs
      (fun x _ => young_error _ _ _ δ (by positivity) (he x) (hd.trans han))
  rw [integral_const_mul, integral_add hi.integrableOn hconst, setIntegral_const,
    smul_eq_mul] at hcompare
  have hsub : (∫ x in S, ‖v x‖^4) ≤ ∫ x, ‖v x‖^4 :=
    setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => by positivity)
  have bound : a*N*(m/N^2) ≤ (∫ x, ‖v x‖^4) + (B/N^3)*(3*(a*N)^2) :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans
      (hcompare.trans (add_le_add hsub (mul_le_mul_of_nonneg_right hv (by positivity))))
  have hcost : (a*m/2) * (1/N) + (B/N^3)*(3*(a*N)^2) ≤ a*N*(m/N^2) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hab ha.le]
  exact le_of_add_le_add_right (hcost.trans bound)

lemma absorb {X : Type} [MeasureSpace X] (u v : ℝ → X → ℂ)
    (l : ℝ) (N : ℝ → ℝ) (m B a δ C : ℝ)
    (hc : ContinuousOn N (Icc (-l) l)) (hN : ∀ t ∈ Icc (-l) l, 1 ≤ N t)
    (ha : 0 < a) (hm : 0 < m) (hab : 6*a*B ≤ m) (hd : δ^2 ≤ a) (hd' : δ ≤ a*m/4)
    (mass : ∀ t ∈ Icc (-l) l, ∃ S : Set X, MeasurableSet S ∧ volume S < ⊤ ∧
      volume.real S ≤ B/(N t)^3 ∧ IntegrableOn (fun x => ‖u t x‖^2) S ∧
      m/(N t)^2 ≤ ∫ x in S, ‖u t x‖^2)
    (approx : ∀ t ∈ Icc (-l) l, ∀ x, ‖u t x - v t x‖ ≤ δ)
    (slice : ∀ t ∈ Icc (-l) l, Integrable (fun x => ‖v t x‖^4))
    (time : IntegrableOn (fun t => ∫ x, ‖v t x‖^4) (Icc (-l) l))
    (mor : (∫ t in Icc (-l) l, ∫ x, ‖v t x‖^4) ≤ C + δ * (∫ t in Icc (-l) l, 1/N t)) :
    (∫ t in Icc (-l) l, 1/N t) ≤ C / (a*m/4) := by
  have ik : IntegrableOn (fun t => 1/N t) (Icc (-l) l) :=
    (continuousOn_const.div hc (fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hN t ht)))).integrableOn_Icc
  have pk : 0 ≤ ∫ t in Icc (-l) l, 1/N t :=
    setIntegral_nonneg measurableSet_Icc (fun t ht => one_div_nonneg.mpr (by linarith [hN t ht]))
  have lower : (a*m/2) * (∫ t in Icc (-l) l, 1/N t) ≤ ∫ t in Icc (-l) l, ∫ x, ‖v t x‖^4 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (ik.const_mul _) time measurableSet_Icc ?_
    intro t ht
    obtain ⟨S,hs,hf,hv,hu,hmu⟩ := mass t ht
    exact quartic_slice (u t) (v t) S (N t) m B a δ (hN t ht) ha hab hd hs hf hv hu hmu
      (slice t ht) (approx t ht)
  apply (le_div_iff₀ (by positivity : 0 < a*m/4)).mpr
  linarith only [lower, mor, mul_le_mul_of_nonneg_right hd' pk]

lemma scale_cost (l : ℝ) (N : ℝ → ℝ) (P K : ℝ)
    (hc : ContinuousOn N (Icc (-l) l)) (hN : ∀ t ∈ Icc (-l) l, 1 ≤ N t)
    (hp : 0 < P) (hmax : ∀ t ∈ Icc (-l) l, N t ≤ P)
    (hk : (∫ t in Icc (-l) l, 1/N t) ≤ K) :
    (∫ t in Icc (-l) l, (N t)^2) ≤ P^3 * K := by
  have ik : IntegrableOn (fun t => 1/N t) (Icc (-l) l) :=
    (continuousOn_const.div hc (fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hN t ht)))).integrableOn_Icc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ P^3))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hc.pow 2).integrableOn_Icc (ik.const_mul _) measurableSet_Icc ?_
  intro t ht
  have h : 0 < N t := by linarith [hN t ht]
  calc
    _ = (N t)^3 * (1/N t) := by field_simp
    _ ≤ _ := by gcongr; exact hmax t ht

/-- Single-time inverse localization, with initial energy bounds.
Only mass in a small set is requested, not a spacetime estimate. -/
def H1 : Prop :=
  ∀ E : ℝ, 0 < E → ∃ ε > 0, ∀ η > 0, η ≤ ε → ∀ R : ℝ, 0 < R →
    ∃ m > 0, ∃ B > 0, ∀ l > 0, ∀ s : LocalSchwartzSolution l,
      E/2 ≤ energy (s.u 0) → energy (s.u 0) ≤ E + η →
      ∀ t ∈ Icc (-l) l, ∀ z : EuclideanSpace ℝ (Fin 3), ∀ n : ℝ, 1 ≤ n →
        (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R/n ≤ ‖y-z‖},
          ((1/2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖^2) +
          (1/6) * ‖s.u t y‖^6) ≤ η) →
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ n/R ∨ R*n ≤ ‖ξ‖},
          ‖ξ‖^2 * ‖FourierTransform.fourier (s.u t) ξ‖^2 ≤ η) →
        ∃ S : Set (EuclideanSpace ℝ (Fin 3)), MeasurableSet S ∧ volume S < ⊤ ∧
          volume.real S ≤ B/n^3 ∧ IntegrableOn (fun y => ‖s.u t y‖^2) S ∧
          m/n^2 ≤ ∫ y in S, ‖s.u t y‖^2

/-- Approximate interaction Morawetz. A high-pass piece is a candidate
for v, with its low-pass error bounded in the uniform norm. -/
def H2 : Prop :=
  ∀ E : ℝ, 0 < E → ∃ ε > 0, ∀ η > 0, η ≤ ε → ∀ R : ℝ, 0 < R →
    ∀ δ > 0, ∃ C > 0,
      ∀ l > 0, ∀ s : LocalSchwartzSolution l,
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), ∀ N : ℝ → ℝ,
        E/2 ≤ energy (s.u 0) → energy (s.u 0) ≤ E + η →
        ContinuousOn N (Icc (-l) l) → (∀ t ∈ Icc (-l) l, 1 ≤ N t) →
        (∃ t₀ ∈ Icc (-l) l, N t₀ = 1) →
        (∀ t ∈ Icc (-l) l,
          ∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N t ≤ ‖y - x t‖},
            ((1/2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖^2) +
            (1/6) * ‖s.u t y‖^6) ≤ η) →
        (∀ t ∈ Icc (-l) l,
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t/R ∨ R*N t ≤ ‖ξ‖},
            ‖ξ‖^2 * ‖FourierTransform.fourier (s.u t) ξ‖^2 ≤ η) →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ,
          (∀ t ∈ Icc (-l) l, ∀ y, ‖s.u t y - v t y‖ ≤ δ) ∧
          (∀ t ∈ Icc (-l) l, Integrable (fun y => ‖v t y‖^4)) ∧
          IntegrableOn (fun t => ∫ y, ‖v t y‖^4) (Icc (-l) l) ∧
          (∫ t in Icc (-l) l, ∫ y, ‖v t y‖^4) ≤ C + δ * (∫ t in Icc (-l) l, 1/N t)

/-- No rapid cascade when the inverse scale integral is bounded. -/
def H3 : Prop :=
  ∀ E : ℝ, 0 < E → ∃ ε > 0, ∀ η > 0, η ≤ ε → ∀ R : ℝ, 0 < R →
    ∀ K > 0, ∃ P > 0,
      ∀ l > 0, ∀ s : LocalSchwartzSolution l,
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), ∀ N : ℝ → ℝ,
        E/2 ≤ energy (s.u 0) → energy (s.u 0) ≤ E + η →
        ContinuousOn N (Icc (-l) l) → (∀ t ∈ Icc (-l) l, 1 ≤ N t) →
        (∃ t₀ ∈ Icc (-l) l, N t₀ = 1) →
        (∀ t ∈ Icc (-l) l,
          ∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N t ≤ ‖y - x t‖},
            ((1/2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖^2) +
            (1/6) * ‖s.u t y‖^6) ≤ η) →
        (∀ t ∈ Icc (-l) l,
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t/R ∨ R*N t ≤ ‖ξ‖},
            ‖ξ‖^2 * ‖FourierTransform.fourier (s.u t) ξ‖^2 ≤ η) →
        (∫ t in Icc (-l) l, 1/N t) ≤ K → ∀ t ∈ Icc (-l) l, N t ≤ P

/-- The local spacetime cost is controlled by characteristic time. -/
def H4 : Prop :=
  ∀ E : ℝ, 0 < E → ∃ ε > 0, ∀ η > 0, η ≤ ε → ∀ R : ℝ, 0 < R →
    ∃ D > 0,
      ∀ l > 0, ∀ s : LocalSchwartzSolution l,
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), ∀ N : ℝ → ℝ,
        E/2 ≤ energy (s.u 0) → energy (s.u 0) ≤ E + η →
        ContinuousOn N (Icc (-l) l) → (∀ t ∈ Icc (-l) l, 1 ≤ N t) →
        (∃ t₀ ∈ Icc (-l) l, N t₀ = 1) →
        (∀ t ∈ Icc (-l) l,
          ∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N t ≤ ‖y - x t‖},
            ((1/2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖^2) +
            (1/6) * ‖s.u t y‖^6) ≤ η) →
        (∀ t ∈ Icc (-l) l,
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t/R ∨ R*N t ≤ ‖ξ‖},
            ‖ξ‖^2 * ‖FourierTransform.fourier (s.u t) ξ‖^2 ≤ η) →
        L10_local l s.u ≤ D * (1 + ∫ t in Icc (-l) l, (N t)^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 E hE hyp
  obtain ⟨R,hR,large⟩ := hyp
  obtain ⟨e₁,he₁,mass⟩ := h1 E hE
  obtain ⟨e₂,he₂,mor⟩ := h2 E hE
  obtain ⟨e₃,he₃,scale⟩ := h3 E hE
  obtain ⟨e₄,he₄,cost⟩ := h4 E hE
  let η := min (min e₁ e₂) (min e₃ e₄)
  have hη : 0 < η := by unfold η; positivity
  have hη₁₂ : η ≤ min e₁ e₂ := min_le_left _ _
  have hη₃₄ : η ≤ min e₃ e₄ := min_le_right _ _
  obtain ⟨m,hm,B,hB,hmass⟩ := mass η hη (hη₁₂.trans (min_le_left _ _)) (R η) (hR η hη)
  let a := m / (6*B)
  have ha : 0 < a := by unfold a; positivity
  have hab : 6*a*B ≤ m := by unfold a; apply le_of_eq; field_simp
  let δ := min (min a 1) (a*m/4)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ min a 1 := min_le_left _ _
  have hd2 : δ^2 ≤ a := by
    have h := hd1.trans (min_le_right _ _)
    exact le_trans (by nlinarith : δ^2 ≤ δ) (hd1.trans (min_le_left _ _))
  obtain ⟨C,hC,hmor⟩ := mor η hη (hη₁₂.trans (min_le_right _ _)) (R η) (hR η hη) δ hd
  let K := C / (a*m/4)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨P,hP,hscale⟩ := scale η hη (hη₃₄.trans (min_le_left _ _)) (R η) (hR η hη) K hK
  obtain ⟨D,hD,hcost⟩ := cost η hη (hη₃₄.trans (min_le_right _ _)) (R η) (hR η hη)
  obtain ⟨l,hl,s,x,N,lo,hi,big,hc,hn,hmin,hx,hf⟩ := large η hη (D*(1+P^3*K)+1)
  obtain ⟨v,verr,vs,vt,vb⟩ := hmor l hl s x N lo hi hc hn hmin hx hf
  have small : (∫ t in Icc (-l) l, 1/N t) ≤ K :=
    absorb s.u v l N m B a δ C hc hn ha hm hab hd2 (min_le_right _ _)
      (fun t ht => hmass l hl s lo hi t ht (x t) (N t) (hn t ht) (hx t ht) (hf t ht))
      verr vs vt vb
  have bounded := hscale l hl s x N lo hi hc hn hmin hx hf small
  have tc := scale_cost l N P K hc hn hP bounded small
  have up := hcost l hl s x N lo hi hc hn hmin hx hf
  exact False.elim ((not_lt_of_ge (up.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right tc 1) hD.le)))
    (lt_of_lt_of_le (lt_add_one _) big))

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R2
